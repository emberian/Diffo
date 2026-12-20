"""Run after build.sh. Exercise a real campaign, replay and delayed mutants."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from generator import SEEDS

HERE = Path(__file__).resolve().parent
DIFFO = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parents[1] / "target/debug/diffo"


def invoke(target, command, *args, value=None, mutant=None):
    env = os.environ.copy()
    env.pop("DIFFO_MUTANT_ID", None)
    if mutant is not None:
        env["DIFFO_MUTANT_ID"] = str(mutant)
    out = subprocess.run([DIFFO, command, "--target", target, *args],
                         input=json.dumps(value) if value else None,
                         capture_output=value is not None, text=True, check=True, env=env)
    if value:
        return json.loads(out.stdout)


def submit(value, mutant=None):
    return invoke(HERE, "submit", "--unit", "account", value=value, mutant=mutant)


def campaign():
    # Keep the user's runs and hand-edited finding documents untouched.
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp)
        for name in ("diffo.toml", "compare.toml", "rust-driver", "lean-adapter", "generator.py"):
            (target / name).symlink_to(HERE / name)
        invoke(target, "run", "--unit", "account", "--count", "100", "--seed", "17",
               "--output", target / "runs")
        summary = json.loads((target / "runs/primary/account.summary.json").read_text())
        assert not summary["incidents"] and summary["classified"] == 105
        (finding,) = summary["findings"].values()
        reduction = finding["reduction"]
        assert reduction["status"] == "reduced"
        (path,) = (target / "findings").glob("*/finding.json")
        report = json.loads(path.read_text())
        assert report["input"] == reduction["witness"]["value"]
        assert report["initial_steps"] >= 8 and report["minimized_steps"] == 2
        assert report["first_divergence_step"] == 1 and report["refined_reason"] == "leaves_out"
        return report, reduction["attempts"]


def main():
    invoke(HERE, "check-adapter")
    report, attempts = campaign()
    assert campaign() == (report, attempts)
    witness = report["input"]
    assert submit(witness)["refined_reason"] == "leaves_out"
    for op in witness["record"]["steps"]["list"]:
        one = {"record": {"init": witness["record"]["init"], "steps": {"list": [op]}}}
        assert submit(one)["verdict"] == "agree"
    for seed, mutant, reason in [(1, 1, "false_of_original"), (1, 5, "too_weak"),
                                 (2, 2, "false_of_original"), (3, 4, "too_weak")]:
        row = submit(SEEDS[seed], mutant)
        assert row["first_divergence_step"] == 1 and row["refined_reason"] == reason
    print(f"Repeated {report['initial_steps']} to 2 steps in {attempts} attempts. "
          "Singleton controls and four delayed mutants verified.")


if __name__ == "__main__":
    main()
