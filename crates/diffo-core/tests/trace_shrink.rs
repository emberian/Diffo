use diffo_core::{message::Trace, shrink::shrink_trace, value::Value};

fn int(n: usize) -> Value {
    Value::Int(n.into())
}

#[test]
fn deletion_and_value_reduction_reach_a_joint_fixed_point() {
    let begin = Value::Tuple(vec![Value::Bytes(vec![1, 2, 3]), int(42)]);
    let end = Value::List(vec![int(100)]);
    let initial = Trace {
        init: &int(9),
        steps: &[Value::None, begin, Value::None, Value::None, end, int(50)],
    };
    let minimize = || {
        let mut attempts = vec![];
        let result = shrink_trace(initial, 4, |value| {
            attempts.push(value.clone());
            let candidate = Trace::parse(value).unwrap();
            // The extraneous middle step is needed until init is reduced.
            let has_middle = candidate.init == &int(0) || candidate.steps.contains(&Value::None);
            let has_begin = candidate.steps.iter().any(|v| {
                matches!(v, Value::Tuple(xs)
                if xs.len() == 2 && matches!(&xs[0], Value::Bytes(bs) if !bs.is_empty()))
            });
            let last = candidate.steps.iter().position(|v| {
                matches!(v, Value::List(xs)
                if xs.len() == 1 && xs[0] != int(0))
            });
            Ok::<_, ()>(last.filter(|_| has_middle && has_begin))
        })
        .unwrap();
        (attempts, result)
    };
    let (attempts, result) = minimize();
    assert_eq!(
        Trace::parse(&attempts[0]).unwrap().steps,
        &initial.steps[..5]
    );
    assert_eq!(
        result,
        Trace {
            init: &int(0),
            steps: &[
                Value::Tuple(vec![Value::Bytes(vec![1]), int(0)]),
                Value::List(vec![int(1)])
            ],
        }
        .value()
    );
    assert_eq!(minimize(), (attempts, result));
}

#[test]
fn truncation_requires_replay_and_a_worker_error_interrupts_immediately() {
    let initial = Trace {
        init: &int(0),
        steps: &[int(1), int(2), int(3)],
    };
    let mut attempts = vec![];
    let result = shrink_trace(initial, 1, |value| {
        attempts.push(value.clone());
        if attempts.len() == 1 {
            Ok(None)
        } else {
            Err("stopped")
        }
    });
    assert_eq!(result, Err("stopped"));
    assert_eq!(attempts.len(), 2);
    assert_eq!(Trace::parse(&attempts[0]).unwrap().steps, &[int(1), int(2)]);
    assert_eq!(Trace::parse(&attempts[1]).unwrap().steps, &[int(2), int(3)]);
}
