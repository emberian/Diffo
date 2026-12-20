//! One Agave TransactionContext per operation. Only the account persists.
use std::io::{self, BufRead};

use diffo_core::message::{Answer, Trace, TraceAnswer};
use diffo_core::value::Value;
use serde_json::{Value as Json, json};
use solana_account::AccountSharedData;
use solana_pubkey::Pubkey;
use solana_transaction_context::{
    instruction_accounts::InstructionAccount, transaction::TransactionContext,
};

fn key(tag: u8) -> Pubkey {
    let mut bytes = [0; 32];
    bytes[0] = tag;
    Pubkey::new_from_array(bytes)
}

fn initial(balance: u64, token: bool) -> AccountSharedData {
    let mut data = vec![0; 170];
    if token {
        data[0] = 11;
        data[32] = 12;
        data[108] = 1; // initialized
        data[165..].copy_from_slice(&[2, 7, 0, 0, 0]); // Account, ImmutableOwner, length 0
    }
    data[64..72].copy_from_slice(&balance.to_le_bytes());
    AccountSharedData::new_with_data(10_000_000, data, &key(1))
}

fn field<'a>(v: &'a Value, name: &str, count: usize) -> Option<&'a Value> {
    let Value::Record(fields) = v else {
        return None;
    };
    if fields.len() != count {
        return None;
    }
    fields.iter().find(|(k, _)| *k == name).map(|(_, v)| v)
}

fn number(v: &Value) -> Option<u64> {
    let Value::Int(n) = v else { return None };
    n.try_into().ok()
}

fn step(account: AccountSharedData, op: &Value) -> Option<(AccountSharedData, Value)> {
    let Value::Str(kind) = field(op, "kind", 3)? else {
        return None;
    };
    let program = u8::try_from(number(field(op, "program", 3)?)?).ok()?;
    let amount = number(field(op, "amount", 3)?)?;
    let writable = matches!(kind.as_str(), "credit" | "assign");
    // The model key has little-endian words (42, 0, 0, 1).
    let mut account_key = key(42).to_bytes();
    account_key[24] = 1;
    let mut context = TransactionContext::new(
        vec![
            (key(program), AccountSharedData::default()),
            (Pubkey::new_from_array(account_key), account),
        ],
        Default::default(),
        2,
        2,
        1,
    );
    context
        .configure_top_level_instruction_for_tests(
            0,
            vec![InstructionAccount::new(1, false, writable)],
            vec![],
        )
        .unwrap();
    context.push().unwrap();
    let observation = {
        let ix = context.get_current_instruction_context().unwrap();
        let mut a = ix.try_borrow_instruction_account(0).unwrap();
        let balance = u64::from_le_bytes(a.get_data()[64..72].try_into().unwrap());
        match kind.as_str() {
            "read" => Value::Tuple(vec![
                Value::Int(balance.into()),
                Value::Int(a.get_owner().to_bytes()[0].into()),
                Value::Bytes(a.get_data().to_vec()),
            ]),
            "assign" => Value::Str(match a.set_owner(key(2).as_ref()) {
                Ok(()) => "ok".into(),
                Err(e) => format!("{e:?}"),
            }),
            "credit" | "readonly" | "stage" => {
                let status = match a.get_data_mut() {
                    Err(e) => format!("{e:?}"),
                    Ok(data) => match balance.checked_add(amount) {
                        None => "Overflow".into(),
                        Some(next) => {
                            data[64..72].copy_from_slice(&next.to_le_bytes());
                            "ok".into()
                        }
                    },
                };
                // The stage probe compares only persistence on a subsequent read.
                if kind == "stage" {
                    Value::None
                } else {
                    Value::Str(status)
                }
            }
            _ => return None,
        }
    };
    context.pop().unwrap();
    let mut accounts = context.deconstruct_without_keys().unwrap();
    Some((accounts.pop().unwrap(), observation))
}

fn handle(req: Json) -> Option<Json> {
    let value: Value = serde_json::from_value(req.get("value")?.clone()).ok()?;
    if req["op"] == "echo" {
        return Some(json!({"ok":value}));
    }
    if req["op"] != "run_trace" || req["theorem"] != "AccountTrace.step_spec" {
        return None;
    }
    let trace = Trace::parse(&value)?;
    let balance = number(field(trace.init, "balance", 2)?)?;
    let Value::Bool(token) = field(trace.init, "token", 2)? else {
        return None;
    };
    let mut account = initial(balance, *token);
    let mut steps = Vec::new();
    for op in trace.steps {
        let Some((next, obs)) = step(account, op) else {
            steps.push(Answer::Rejected("precondition".into()));
            break;
        };
        account = next;
        steps.push(Answer::Ok(obs));
    }
    Some(json!(TraceAnswer { steps }))
}

fn main() {
    for line in io::stdin().lock().lines().map_while(Result::ok) {
        let reply = serde_json::from_str(&line)
            .ok()
            .and_then(handle)
            .unwrap_or_else(|| json!({"protocol_error":"invalid account request"}));
        println!("{reply}");
    }
}
