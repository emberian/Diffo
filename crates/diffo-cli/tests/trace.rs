//! Exercise the public CLI with independent state per request on persistent
//! processes. An update has no visible result until a later read.
use std::fs;
use std::io::Write;
use std::process::{Command, Stdio};

use diffo_core::finding::Finding;
use serde_json::{Value, json};
use tempfile::TempDir;

const WORKER: &str = r#"
import sys, json, os
lean = sys.argv[1] == 'lean'
mutant = os.getenv('DIFFO_MUTANT_ID') if lean else None
def reply(req):
    op = req['op']
    if op == 'describe': return {'restrictions':[]}
    if op == 'check': return {'holds':{}}
    if op == 'seeds': return {'samples':[json.load(open('seed.json'))]}
    if op == 'echo' or op == 'run': return {'ok':req['value']}
    if op == 'check_q': return {'q':'holds'}
    v = req['value']['record']
    tag = int(v['init']['record']['case']['int'])
    ops = v['steps']['list']
    state = 0
    answers, checks = [], []
    for i, item in enumerate(ops):
        n = int(item['record']['n']['int'])
        if n == 0:
            if lean and state and tag in (4,5):
                answers.append({'rejected': 'type' if tag == 4 else 'precondition'})
                break
            seen = state + (1 if lean and state and tag != 9 else 0)
        else:
            seen = 0
            if mutant != '1': state += n
        if mutant == '2': seen += 1
        answers.append({'ok':{'int':str(seen)}})
        original = model = True
        if state and n == 0:
            if tag == 2 or (tag in (0,6) and state < 2): original = False
            if tag == 3: model = False
        if tag == 8 and i == 0: original = model = False
        checks.append(None if tag == 1 else {'original':original, 'model':model})
    if op == 'run_trace':
        if lean and (tag == 7 or mutant == '4'): answers.pop()
        return {'steps':answers}
    assert op == 'check_trace_q' and lean
    size = len(req['outputs'])
    assert size <= len(checks)
    return {'checks':checks[:size] if tag != 10 else []}
for line in sys.stdin:
    print(json.dumps(reply(json.loads(line))), flush=True)
"#;

fn input(case: usize, ns: &[usize]) -> Value {
    let ops: Vec<_> = ns
        .iter()
        .map(|n| {
            json!({"record":{"n":{"int":n.to_string()},
        "extra":{"record":{"bytes":{"bytes":"aabbccdd"}}}}})
        })
        .collect();
    json!({"record":{"init":{"record":{"case":{"int":case.to_string()},"padding":{"int":"42"}}},
        "steps":{"list":ops}}})
}

fn target() -> TempDir {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("worker.py"), WORKER).unwrap();
    fs::write(
        dir.path().join("diffo.toml"),
        r#"
[original]
repo = "original"
commit = "1111111111111111111111111111111111111111"
run = ["python3", "worker.py", "driver"]
[lean]
repo = "model"
commit = "2222222222222222222222222222222222222222"
run = ["python3", "worker.py", "lean"]
[generators]
primary = ["python3", "worker.py", "generator"]
[[unit]]
name = "state"
theorem = "T.state"
trace = true
[[unit]]
name = "plain"
theorem = "T.plain"
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("compare.toml"),
        r#"
[comparison]
values = "exact"
errors = "exact"
[declared_errors]
state = []
plain = []
"#,
    )
    .unwrap();
    dir
}

fn command(dir: &TempDir, verb: &str) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_diffo"));
    cmd.env_remove("DIFFO_MUTANT_ID")
        .arg(verb)
        .arg("--target")
        .arg(dir.path());
    cmd
}

fn submit(dir: &TempDir, unit: &str, cases: &[usize]) -> Vec<Value> {
    let mut child = command(dir, "submit")
        .args(["--unit", unit, "--jsonl"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    for &case in cases {
        writeln!(
            child.stdin.as_mut().unwrap(),
            "{}",
            input(case, &[0, 5, 0, 3, 0])
        )
        .unwrap();
    }
    let out = child.wait_with_output().unwrap();
    let rows: Vec<_> = String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    assert_eq!(rows.len(), cases.len());
    rows
}

#[test]
fn first_observation_has_all_six_reasons_and_no_cross_request_state() {
    let dir = target();
    let rows = submit(&dir, "state", &[1, 2, 3, 4, 5, 6, 9, 8]);
    for (i, reason) in [
        "no_theorem",
        "false_of_original",
        "another_copy",
        "unrepresented_input",
        "leaves_out",
        "too_weak",
    ]
    .iter()
    .enumerate()
    {
        assert_eq!(rows[i]["first_divergence_step"], 2, "{}", rows[i]);
        assert_eq!(rows[i]["refined_reason"], *reason);
        assert_eq!(rows[i]["initial_steps"], 5);
    }
    assert_eq!(rows[5]["q_row"], "holds");
    assert_eq!(rows[6]["verdict"], "agree");
    assert!(rows[6].get("first_divergence_step").is_none());
    assert_eq!(rows[7]["verdict"], "q_failure");
    assert_eq!(rows[7]["first_divergence_step"], 0);
    let plain = &submit(&dir, "plain", &[4])[0];
    assert_eq!(plain["verdict"], "agree");
    assert!(plain.get("initial_steps").is_none());
}

#[test]
fn incomplete_trace_or_q_reply_is_an_incident() {
    let dir = target();
    let rows = submit(&dir, "state", &[7, 10]);
    assert_eq!(rows[0]["incident"]["reason"], "unexpected_outcome");
    assert_eq!(rows[1]["incident"]["reason"], "unexpected_q_reply");
}

#[test]
fn shrinking_preserves_q_when_a_smaller_counterexample_breaks_it() {
    let dir = target();
    fs::write(
        dir.path().join("seed.json"),
        input(6, &[0, 0, 0, 29, 4, 0, 8, 1, 0]).to_string(),
    )
    .unwrap();
    let out = command(&dir, "run")
        .args(["--unit", "state", "--count", "0", "--output"])
        .arg(dir.path().join("runs"))
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let finding = Finding::load(&dir.path().join("findings/0001-state-value_mismatch")).unwrap();
    let report = serde_json::to_value(finding).unwrap();
    assert_eq!(report["initial_steps"], 9);
    assert_eq!(report["initial_first_divergence_step"], 5);
    assert_eq!(report["minimized_steps"], 2);
    assert_eq!(report["first_divergence_step"], 1);
    assert_eq!(report["refined_reason"], "too_weak");
    assert_eq!(report["q_row"], "holds");
    let v = &report["input"]["record"];
    assert_eq!(v["init"]["record"]["padding"]["int"], "0");
    let ops = &v["steps"]["list"];
    assert_eq!(ops[0]["record"]["n"]["int"], "2");
    assert_eq!(ops[0]["record"]["extra"]["record"]["bytes"]["bytes"], "");
}

#[test]
fn qualification_requires_delayed_detection_and_enforces_the_rate_floor() {
    let dir = target();
    fs::write(
        dir.path().join("adapter-fixtures.json"),
        json!({
            "probes":[{"unit":"state","theorem":"T.state","value":input(9,&[3,0])}]
        })
        .to_string(),
    )
    .unwrap();
    for (ids, pass) in [
        (vec![1], true),
        (vec![2], false),
        (vec![1, 3], false),
        (vec![1, 4], false),
    ] {
        let errors: Vec<_> = ids
            .iter()
            .map(|id| json!({"name":format!("m{id}"),"mutant_id":id}))
            .collect();
        fs::write(
            dir.path().join("planted-errors.json"),
            json!({"required":0.1,"errors":errors}).to_string(),
        )
        .unwrap();
        let out = command(&dir, "check-adapter").output().unwrap();
        assert_eq!(out.status.code(), Some(if pass { 0 } else { 1 }), "{out:?}");
    }
}
