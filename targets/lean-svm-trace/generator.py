"""Deterministic account lifecycle sequences for the Agave / Lean comparison."""
import json
import random
import sys

MAX = (1 << 64) - 1
KINDS = ("credit", "read", "readonly", "stage", "assign")


def op(kind, amount=0, program=1):
    return {"record": {"kind": {"str": kind}, "program": {"int": str(program)},
                       "amount": {"int": str(amount)}}}


def trace(*steps, balance=0, token=True):
    init = {"record": {"balance": {"int": str(balance)}, "token": {"bool": token}}}
    return {"record": {"init": init, "steps": {"list": steps}}}


READ = op("read")
SEEDS = [
    trace(READ, op("stage", 9), READ, op("credit", 1), op("readonly", 6),
          op("credit", 5, 2), op("credit", MAX), READ, op("assign")),
    trace(op("credit", 12), READ, balance=30),
    trace(op("stage", 55), READ, balance=7),
    trace(op("assign"), op("credit", 5), op("credit", 6, 2), READ, token=False),
    trace(op("assign"), op("credit", 7), READ),
]


def draw(rng):
    steps = []
    for _ in range(rng.randint(8, 10)):
        kind = rng.choice(KINDS + ("credit", "read"))
        amount = rng.choice((0, 1, MAX, rng.getrandbits(64)))
        steps.append(op(kind, amount, rng.choice((1, 1, 2))))
    return trace(*steps, token=rng.choice((False, True)))


def in_domain(value):
    try:
        rec = value["record"]
        init = rec["init"]["record"]
        steps = rec["steps"]["list"]
        return (set(rec) == {"init", "steps"} and set(init) == {"balance", "token"}
                and 0 <= int(init["balance"]["int"]) <= MAX
                and isinstance(init["token"]["bool"], bool)
                and 1 <= len(steps) <= 64
                and all(set(s) == {"kind", "amount", "program"} and s["kind"]["str"] in KINDS
                        and 0 <= int(s["amount"]["int"]) <= MAX
                        and 0 <= int(s["program"]["int"]) <= 255
                        for s in (item["record"] for item in steps)))
    except (KeyError, ValueError, TypeError):
        return False


def handle(req):
    if req.get("unit") != "account":
        return {"protocol_error": "unknown unit"}
    action = req["op"]
    if action == "describe":
        return {"restrictions": [{"id": "account_domain", "kind": "budget",
                                  "source": "generator.py:in_domain"}]}
    if action == "check":
        return {"holds": {"account_domain": in_domain(req["value"])}}
    if action == "seeds":
        return {"samples": SEEDS}
    if action == "generate":
        rng = random.Random(req["seed"])
        return {"samples": [draw(rng) for _ in range(req["count"])]}
    if action == "fuzz":
        return {"sample": draw(random.Random(bytes.fromhex(req["data"])))}
    return {"protocol_error": "unknown action"}


if __name__ == "__main__":
    for line in sys.stdin:
        print(json.dumps(handle(json.loads(line))), flush=True)
