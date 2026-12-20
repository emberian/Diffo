//! Value shrinking: structural test-case reduction over tagged values,
//! with the acceptance predicate left to the caller.
//!
//! The split is the pilot's, minus the I/O. This module walks a value's atoms
//! and produces one candidate at a time; the caller decides, with its
//! workers, whether a candidate is kept. Nothing here blocks on a process.
//! The pilot's `try_atom` asks the generator's `check`, both sides' `run`,
//! `check_q` where the table wants it, and `classify`; the shrinker only
//! hears `accept`, `reject`, or `incident`.
//!
//! # The caller's predicate
//!
//! Before shrinking, the caller settles the pilot's statuses that never
//! enter the loop, from data only it has:
//!
//! - `quarantined`: the original's fingerprint is in the caller's quarantine
//!   set (the pilot hashes the row's JSON; the caller may hash anything).
//! - `infrastructure`: the generator's `check` of the original failed to
//!   answer — a worker failure, not a result about the theorem.
//! - `outside_restrictions`: a restriction of kind `documented` or `budget`
//!   does not hold of the original. Ids and kinds come from the generator's
//!   `describe`, restricted to the unit.
//! - `not_a_public_output`: the original's verdict is
//!   `covered_setup_rejection` — the original refused the input at setup, so
//!   there is no public output whose reduction could mean anything.
//!
//! Then, for each candidate [`Shrinker::next_candidate`] produces, the
//! pilot's acceptance test, in its order:
//!
//! ```text
//! Before any worker request: skip the candidate when it fails the caller's
//!   input gate or is in the caller's quarantine set — the pilot's try_atom
//!   returns there, before counting anything. Answer reject.
//! GeneratorRequest::Check { unit, value }
//!   -> a Holds reply whose key set is not exactly the applicable
//!      restriction ids is not an answer but the pilot's incident
//!      (invalid_restriction_check), which aborts the whole shrink;
//!   -> otherwise the bits must equal the original's exactly: every
//!      applicable restriction id, true and false alike.
//! Request::Run to the original and to Lean;
//!   Request::CheckQ when neither side rejected.
//! classify(...) -> keep the candidate only when (finding_class, q)
//!   equals the original's.
//! ```
//!
//! The shrinker needs none of that: [`Shrinker::accept`] and
//! [`Shrinker::reject`] are its whole vocabulary, plus
//! [`Shrinker::incident`]. A worker failure at any point aborts the shrink
//! the way the pilot's does — the loop stops and reports what it had
//! reached, an [`Outcome::Interrupted`], with no verdict about the theorem.
//!
//! # Candidate order
//!
//! Within one pass, fields are visited in the caller's order (the pilot's
//! `FIELDS[unit]`), each field's atom offering its own moves; the record's
//! own field order on the wire is kept when a candidate is built, as the
//! pilot's dict update keeps it. For an integer atom, exactly the pilot's
//! order: `none` first when the field is optional, then `0`, then the
//! powers-of-two descent — subtract `2^shift` from the magnitude, starting
//! at the magnitude's top bit and walking down; each acceptance re-bases the
//! magnitude on the accepted value and the descent keeps walking smaller
//! shifts, so a large magnitude moves toward zero while still reaching a
//! boundary such as `2^63` rather than stopping at `2^64`. Nonzero finite
//! floats try a zero of the same sign. Signed zeros, NaNs, infinities,
//! booleans and `none` offer no further moves. A list or tuple tries dropping the
//! last element, then keeps the first half of what remains — the ladder
//! re-based on each acceptance, stepped down on each rejection — and then
//! the empty collection; text and bytes try the empty value first, then the
//! same halving ladder over prefixes. Aligned buffers can also lose whole
//! words. Nested records are visited in wire order under each top-level field.
//!
//! When a pass ends and something was kept, the pass restarts from the
//! first field against the updated best — the pilot's `while changed`
//! loop — and the shrink stops after the first pass that keeps nothing.
//!
//! # Attempts
//!
//! [`Shrinker::attempts`] counts the candidates produced — one per answer a
//! [`Shrinker::next_candidate`] call owes. The pilot's `attempts` counts a
//! candidate only from the point its workers see it: `try_atom` checks the
//! input gate and the quarantine set first and returns before
//! `attempts += 1`, so a candidate the caller skips at its gate is not a
//! pilot attempt, though this shrinker counts it. Moves the shrinker never
//! emits — a descent step past the magnitude's top bit, the pilot's
//! `k > 0` guard — are not attempts in either. For target A's recorded
//! units the two counts agree, because shrinking never raises an integer's
//! magnitude and so no candidate can newly violate the 256-bit budget; a
//! caller whose gate can still fire (the `search` budget can, through a
//! stop moved past the start) keeps its own count of gated candidates to
//! reproduce a pilot attempt count exactly.
//!
//! # Statuses
//!
//! [`Outcome`] names the two statuses the pilot's loop itself can reach:
//! `reduced` and `interrupted`. The other pilot statuses are caller-side
//! decisions, listed above; the shrinker exposes what they need —
//! [`Shrinker::best`] is the witness reached so far, and the original's
//! restriction bits and verdict come from the caller's own `check` and
//! observation of the original.

use std::collections::BTreeSet;

use num_bigint::{BigInt, BigUint, Sign};

use crate::value::{Float, Value};

/// A resumable candidate generator for one value's shrink.
///
/// Constructed with the original value, the order to visit a record's
/// fields in, and which of those fields may be `{"none": null}`; the field
/// list must name exactly the record's fields, once each. A non-record
/// value shrinks as one atom, with no field list. See the [module](self)
/// documentation for the caller's protocol and the pilot's statuses.
pub struct Shrinker {
    best: Value,
    /// Where each visited atom lives: a record field by name, or the value
    /// itself.
    slots: Vec<Slot>,
    optional: BTreeSet<String>,
    /// Where the walk stands.
    at: At,
    /// A candidate was kept in the current pass, so the pass restarts.
    changed: bool,
    attempts: u64,
    /// The candidate `next_candidate` produced, until it is answered.
    candidate: Option<Value>,
    /// The walk ended without an incident: the value is fully shrunk.
    finished: bool,
    /// The caller reported an incident: the shrink stopped where it stood.
    aborted: bool,
}

#[derive(Clone)]
enum Segment {
    Field(String),
    Index(usize),
}

struct Slot {
    path: Vec<Segment>,
}

fn is_optional(path: &[Segment], optional: &BTreeSet<String>) -> bool {
    matches!(path.last(), Some(Segment::Field(name)) if optional.contains(name))
}

fn collect_value_slots(
    value: &Value,
    path: Vec<Segment>,
    optional: &BTreeSet<String>,
    descend_sequences: bool,
    slots: &mut Vec<Slot>,
) {
    match value {
        Value::Record(fields) => {
            if is_optional(&path, optional) {
                slots.push(Slot { path: path.clone() });
            }
            for (name, field) in fields.iter() {
                let mut child = path.clone();
                child.push(Segment::Field(name.into()));
                collect_value_slots(field, child, optional, descend_sequences, slots);
            }
        }
        Value::List(items) | Value::Tuple(items) if descend_sequences => {
            slots.push(Slot { path: path.clone() });
            for (i, item) in items.iter().enumerate() {
                let mut child = path.clone();
                child.push(Segment::Index(i));
                collect_value_slots(item, child, optional, true, slots);
            }
        }
        _ => slots.push(Slot { path }),
    }
}

/// Where the walk stands: about to enter a slot, inside a slot's moves, or
/// done.
enum At {
    Entry(usize),
    Stage(usize, Stage),
    Done,
}

/// One move within a slot's visit.
#[derive(Clone)]
enum Stage {
    /// The field is optional: try `none` first, as the pilot does.
    OptionalNone,
    /// An integer: try zero before the descent, as the pilot does.
    IntZero,
    FloatZero,
    /// An integer's powers-of-two descent: subtract `1 << shift` from the
    /// magnitude, from the top bit down, re-based on each acceptance.
    IntDescent {
        magnitude: BigUint,
        negative: bool,
        shift: u64,
    },
    /// A list or tuple: drop the last element.
    DropLast,
    /// A list, tuple, string, or bytes: keep the first `take` items or
    /// characters — the halving ladder.
    HalvePrefix {
        take: usize,
    },
    /// Aligned 8-byte / 16-byte word-chunk deletion on multi-word byte streams
    /// (such as VM instruction bytecode), preserving 8-byte alignment and
    /// trailing terminators that pure prefix halving would cut off.
    DropAlignedChunk {
        width: usize,
        offset: usize,
    },
    /// An empty collection: `[]`, `""`, or empty bytes.
    Empty,
}

/// What the shrink made of the value, in the pilot's words.
///
/// The pilot's other statuses — `quarantined`, `infrastructure`,
/// `outside_restrictions`, `not_a_public_output` — are decided by the caller
/// before shrinking; see the [module](self) documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// No candidate kept the signature, and the best value survives.
    Reduced {
        attempts: u64,
        /// The smallest value that still produces the original's verdict.
        witness: Value,
    },
    /// A worker failed mid-shrink. This says nothing about the theorem.
    Interrupted {
        attempts: u64,
        /// The best value reached before the incident.
        witness_so_far: Value,
    },
}

impl Shrinker {
    /// Starts a shrink from `initial`.
    ///
    /// `fields` is the order to visit a record's fields in — the pilot's
    /// `FIELDS[unit]` — and must name exactly the record's fields, once
    /// each; `optional` names the fields that may hold `{"none": null}` (the
    /// pilot's `OPTIONAL`; names the value does not have are ignored, as the
    /// pilot's one `OPTIONAL` set spans every unit). A non-record value
    /// shrinks as one atom and takes an empty `fields`.
    pub fn new(initial: Value, fields: &[&str], optional: &[&str]) -> Result<Shrinker, String> {
        let optional: BTreeSet<String> = optional.iter().map(|name| name.to_string()).collect();
        let slots = match &initial {
            Value::Record(record_fields) => {
                if fields.len() != record_fields.len() {
                    return Err(format!(
                        "the field list names {} fields, the record has {}",
                        fields.len(),
                        record_fields.len(),
                    ));
                }
                let mut seen_top = BTreeSet::new();
                let mut slots = Vec::with_capacity(fields.len());
                for &name in fields {
                    if !seen_top.insert(name) {
                        return Err(format!("the field list repeats {name:?}"));
                    }
                    let Some((_, sub_val)) = record_fields.iter().find(|(key, _)| *key == name)
                    else {
                        return Err(format!("the record has no field {name:?}"));
                    };
                    collect_value_slots(
                        sub_val,
                        vec![Segment::Field(name.into())],
                        &optional,
                        false,
                        &mut slots,
                    );
                }
                slots
            }
            _ => {
                if !fields.is_empty() {
                    return Err(
                        "a non-record value shrinks as one atom: the field list must be empty"
                            .to_string(),
                    );
                }
                vec![Slot { path: Vec::new() }]
            }
        };
        Ok(Self::from_slots(initial, slots, optional))
    }

    fn from_slots(initial: Value, slots: Vec<Slot>, optional: BTreeSet<String>) -> Self {
        Self {
            best: initial,
            slots,
            optional,
            at: At::Entry(0),
            changed: false,
            attempts: 0,
            candidate: None,
            finished: false,
            aborted: false,
        }
    }

    /// The next candidate to put to the predicate, or `None` when the value
    /// is fully shrunk. Counts one attempt.
    ///
    /// The candidate is a value in the message format, built from the best
    /// value so far; the caller answers with [`Shrinker::accept`],
    /// [`Shrinker::reject`], or — on a worker failure —
    /// [`Shrinker::incident`].
    pub fn next_candidate(&mut self) -> Option<&Value> {
        debug_assert!(
            self.candidate.is_none(),
            "answer the pending candidate before asking for the next one"
        );
        if self.finished || self.aborted {
            return None;
        }
        loop {
            let (index, stage) = match &self.at {
                At::Done => {
                    self.finished = true;
                    return None;
                }
                At::Entry(index) => (*index, None),
                At::Stage(index, stage) => (*index, Some(stage.clone())),
            };
            if stage.is_none() && index == self.slots.len() {
                // The pass is over: restart it if something was kept, else stop.
                if self.changed {
                    self.changed = false;
                    self.at = At::Entry(0);
                } else {
                    self.at = At::Done;
                }
                continue;
            }
            let Some(atom) = atom_of(&self.best, &self.slots[index]) else {
                self.at = At::Entry(index + 1);
                continue;
            };
            let Some(stage) =
                stage.or_else(|| entry_stage(atom, &self.optional, &self.slots[index]))
            else {
                self.at = At::Entry(index + 1);
                continue;
            };
            match candidate_for(atom, &stage) {
                Some(candidate) => {
                    self.at = At::Stage(index, stage);
                    self.candidate = Some(self.rebuild(index, candidate));
                    self.attempts += 1;
                    return Some(self.candidate.as_ref().expect("just stored"));
                }
                None => {
                    // A move with no candidate here — a descent step past the
                    // magnitude's top bit — is skipped without an attempt,
                    // exactly as the pilot's `k > 0` guard skips it.
                    self.at = reject_stage(atom, index, stage);
                }
            }
        }
    }

    /// The candidate just produced kept the original's verdict.
    pub fn accept(&mut self) {
        let candidate = self
            .candidate
            .take()
            .expect("accept without a candidate to answer");
        self.best = candidate;
        self.changed = true;
        let (index, stage) = self.take_stage();
        self.at = match stage {
            Stage::IntDescent { shift, .. } => {
                // Re-base the descent on the accepted value and keep walking
                // smaller shifts within the same visit, as the pilot does.
                let accepted = atom_of(&self.best, &self.slots[index])
                    .expect("accepted slot exists in rebuilt best value");
                let Value::Int(k) = accepted else {
                    unreachable!("an accepted descent candidate is an integer");
                };
                let magnitude = k.magnitude().clone();
                let negative = k.sign() == Sign::Minus;
                if shift == 0 {
                    At::Entry(index + 1)
                } else {
                    At::Stage(
                        index,
                        Stage::IntDescent {
                            magnitude,
                            negative,
                            shift: shift - 1,
                        },
                    )
                }
            }
            Stage::HalvePrefix { take } => after_halve(
                atom_of(&self.best, &self.slots[index])
                    .expect("accepted slot exists in rebuilt best value"),
                index,
                take,
            ),
            Stage::DropAlignedChunk { width, offset } => {
                let accepted = atom_of(&self.best, &self.slots[index])
                    .expect("accepted slot exists in rebuilt best value");
                let Value::Bytes(bytes) = accepted else {
                    unreachable!("an accepted aligned-chunk candidate is bytes");
                };
                let new_len = bytes.len();
                if new_len > width && offset + width <= new_len {
                    At::Stage(index, Stage::DropAlignedChunk { width, offset })
                } else if width == 16 && new_len >= 16 && new_len.is_multiple_of(8) {
                    At::Stage(
                        index,
                        Stage::DropAlignedChunk {
                            width: 8,
                            offset: 0,
                        },
                    )
                } else {
                    At::Entry(index + 1)
                }
            }
            // `none`, zero, a dropped tail, and the empty collection are each
            // single moves; the next move comes with the next field, or with
            // the restarted pass.
            _ => At::Entry(index + 1),
        };
    }

    /// The candidate just produced did not keep the original's verdict.
    pub fn reject(&mut self) {
        self.candidate = None;
        let (index, stage) = self.take_stage();
        let atom = atom_of(&self.best, &self.slots[index])
            .expect("rejected slot exists in unchanged best value");
        self.at = reject_stage(atom, index, stage);
    }

    /// A worker failed on the candidate just produced. The shrink stops
    /// where it stood, an [`Outcome::Interrupted`], like the pilot's.
    pub fn incident(&mut self) {
        self.candidate = None;
        self.aborted = true;
    }

    /// The best value so far: the original until a candidate is accepted.
    pub fn best(&self) -> &Value {
        &self.best
    }

    /// How many candidates the predicate was asked about.
    pub fn attempts(&self) -> u64 {
        self.attempts
    }

    /// What the shrink reached, once [`Shrinker::next_candidate`] has said
    /// the walk is over or [`Shrinker::incident`] has aborted it.
    pub fn outcome(&self) -> Option<Outcome> {
        if self.aborted {
            Some(Outcome::Interrupted {
                attempts: self.attempts,
                witness_so_far: self.best.clone(),
            })
        } else if self.finished {
            Some(Outcome::Reduced {
                attempts: self.attempts,
                witness: self.best.clone(),
            })
        } else {
            None
        }
    }

    /// Takes the stage out, leaving `Done` until the caller's answer is
    /// applied.
    fn take_stage(&mut self) -> (usize, Stage) {
        match std::mem::replace(&mut self.at, At::Done) {
            At::Stage(index, stage) => (index, stage),
            _ => unreachable!("answering a candidate implies a visit in progress"),
        }
    }

    /// Builds the full candidate value: the atom, or the record with the
    /// atom in its field path, in each record's own wire order.
    fn rebuild(&self, index: usize, atom: Value) -> Value {
        rebuild_at(&self.best, &self.slots[index].path, &atom)
    }
}

fn rebuild_at(current: &Value, path: &[Segment], atom: &Value) -> Value {
    let Some((head, tail)) = path.split_first() else {
        return atom.clone();
    };
    if let Segment::Index(i) = head {
        let mut rebuilt = current.clone();
        let (Value::Tuple(items) | Value::List(items)) = &mut rebuilt else {
            unreachable!("index into sequence");
        };
        items[*i] = rebuild_at(&items[*i], tail, atom);
        return rebuilt;
    }
    let (Value::Record(fields), Segment::Field(head)) = (current, head) else {
        unreachable!("field of record");
    };
    let rebuilt = fields
        .iter()
        .map(|(key, value)| {
            let value = if key == head.as_str() {
                rebuild_at(value, tail, atom)
            } else {
                value.clone()
            };
            (key.to_string(), value)
        })
        .collect();
    Value::record(rebuilt).expect("rebuilding keeps the unique keys")
}

/// The atom a slot's visit looks at: a record field's value (possibly nested),
/// or the whole value itself. Returns `None` if an ancestor optional record
/// was already collapsed to `none`.
fn atom_of<'a>(best: &'a Value, slot: &'a Slot) -> Option<&'a Value> {
    let mut cur = best;
    for segment in &slot.path {
        cur = match (cur, segment) {
            (Value::Record(fields), Segment::Field(name)) => {
                fields.iter().find(|(key, _)| key == name)?.1
            }
            (Value::List(items) | Value::Tuple(items), Segment::Index(i)) => items.get(*i)?,
            _ => return None,
        };
    }
    Some(cur)
}

/// What shape an atom is, for choosing its moves.
#[derive(Clone)]
enum Shape {
    None_,
    Bool,
    Float(Float),
    Record,
    IntZero,
    /// A nonzero integer: magnitude and sign, for the descent.
    Int {
        magnitude: BigUint,
        negative: bool,
    },
    /// A list or tuple, with its length.
    Items(usize),
    /// Text, with its length in characters.
    Text(usize),
    /// Bytes, with its length.
    Bytes(usize),
}

impl Shape {
    fn of(atom: &Value) -> Shape {
        match atom {
            Value::None => Shape::None_,
            Value::Bool(_) => Shape::Bool,
            Value::Float(x) => Shape::Float(*x),
            Value::Record(_) => Shape::Record,
            Value::Int(n) if n.sign() == Sign::NoSign => Shape::IntZero,
            Value::Int(n) => Shape::Int {
                magnitude: n.magnitude().clone(),
                negative: n.sign() == Sign::Minus,
            },
            Value::List(items) => Shape::Items(items.len()),
            Value::Tuple(items) => Shape::Items(items.len()),
            Value::Str(text) => Shape::Text(text.chars().count()),
            Value::Bytes(bytes) => Shape::Bytes(bytes.len()),
        }
    }
}

/// A slot's first move: `none` when the field is optional, then the atom's
/// own moves. `None` when the atom has nothing smaller.
fn entry_stage(atom: &Value, optional: &BTreeSet<String>, slot: &Slot) -> Option<Stage> {
    let shape_optional = is_optional(&slot.path, optional);
    if shape_optional && !matches!(atom, Value::None) {
        return Some(Stage::OptionalNone);
    }
    plain_stage(&Shape::of(atom))
}

/// The moves an atom has besides the optional `none`: the pilot asks for
/// ints only, its targets having no other atoms.
fn plain_stage(shape: &Shape) -> Option<Stage> {
    match shape {
        Shape::Int { .. } => Some(Stage::IntZero),
        Shape::Float(x) if x.get().is_finite() && x.get() != 0.0 => Some(Stage::FloatZero),
        Shape::Items(len) if *len >= 2 => Some(Stage::DropLast),
        Shape::Items(1) => Some(Stage::Empty),
        Shape::Text(len) | Shape::Bytes(len) if *len >= 1 => Some(Stage::Empty),
        _ => None,
    }
}

/// The candidate a move produces, or `None` for a move with no candidate
/// here (a descent step past the magnitude's top bit).
fn candidate_for(atom: &Value, stage: &Stage) -> Option<Value> {
    match stage {
        Stage::OptionalNone => Some(Value::None),
        Stage::IntZero => Some(Value::Int(BigInt::from(0))),
        Stage::FloatZero => {
            let Value::Float(x) = atom else {
                unreachable!("FloatZero follows a finite nonzero float");
            };
            Some(Value::Float(Float::new(0.0_f64.copysign(x.get()))))
        }
        Stage::IntDescent {
            magnitude,
            negative,
            shift,
        } => {
            // The pilot's guard: `k = mag - (1 << shift)` is asked only when
            // it is still positive.
            if *shift >= magnitude.bits() {
                return None;
            }
            let k = magnitude - (BigUint::from(1u8) << *shift);
            if k.bits() == 0 {
                return None;
            }
            let sign = if *negative { Sign::Minus } else { Sign::Plus };
            Some(Value::Int(BigInt::from_biguint(sign, k)))
        }
        Stage::DropLast => match atom {
            Value::List(items) => Some(Value::List(items[..items.len() - 1].to_vec())),
            Value::Tuple(items) => Some(Value::Tuple(items[..items.len() - 1].to_vec())),
            _ => unreachable!("DropLast follows a list or tuple"),
        },
        Stage::HalvePrefix { take } => match atom {
            Value::List(items) => Some(Value::List(items[..*take].to_vec())),
            Value::Tuple(items) => Some(Value::Tuple(items[..*take].to_vec())),
            Value::Str(text) => Some(Value::Str(text.chars().take(*take).collect())),
            Value::Bytes(bytes) => Some(Value::Bytes(bytes[..*take].to_vec())),
            _ => unreachable!("HalvePrefix follows a sequence, text, or bytes"),
        },
        Stage::DropAlignedChunk { width, offset } => match atom {
            Value::Bytes(bytes) if bytes.len() > *width && *offset + *width <= bytes.len() => {
                let mut shortened = Vec::with_capacity(bytes.len() - *width);
                shortened.extend_from_slice(&bytes[..*offset]);
                shortened.extend_from_slice(&bytes[*offset + *width..]);
                Some(Value::Bytes(shortened))
            }
            Value::Bytes(_) => None,
            _ => unreachable!("DropAlignedChunk follows bytes"),
        },
        Stage::Empty => match atom {
            Value::List(_) => Some(Value::List(Vec::new())),
            Value::Tuple(_) => Some(Value::Tuple(Vec::new())),
            Value::Str(_) => Some(Value::Str(String::new())),
            Value::Bytes(_) => Some(Value::Bytes(Vec::new())),
            _ => unreachable!("Empty follows a sequence, text, or bytes"),
        },
    }
}

/// Where the halving ladder goes next: down another halving, or — when it
/// has run out — to the next field. A list or tuple still owes the empty
/// collection after its ladder; text and bytes tried empty before theirs.
fn after_halve(atom: &Value, index: usize, take: usize) -> At {
    let shorter = take.div_ceil(2);
    if shorter == take {
        match Shape::of(atom) {
            Shape::Items(_) => At::Stage(index, Stage::Empty),
            Shape::Bytes(len) if len >= 24 && len.is_multiple_of(8) => At::Stage(
                index,
                Stage::DropAlignedChunk {
                    width: 16,
                    offset: 0,
                },
            ),
            Shape::Bytes(len) if len >= 16 && len.is_multiple_of(8) => At::Stage(
                index,
                Stage::DropAlignedChunk {
                    width: 8,
                    offset: 0,
                },
            ),
            _ => At::Entry(index + 1),
        }
    } else {
        At::Stage(index, Stage::HalvePrefix { take: shorter })
    }
}

/// The next position after a rejected candidate — or after a move that has
/// no candidate here: the next move within the visit, or the next field.
fn reject_stage(atom: &Value, index: usize, stage: Stage) -> At {
    let next_slot = || At::Entry(index + 1);
    let shape = Shape::of(atom);
    match stage {
        Stage::OptionalNone => {
            plain_stage(&shape).map_or(next_slot(), |stage| At::Stage(index, stage))
        }
        Stage::FloatZero => next_slot(),
        Stage::IntZero => match shape {
            Shape::Int {
                magnitude,
                negative,
            } => {
                let shift = magnitude.bits() - 1;
                At::Stage(
                    index,
                    Stage::IntDescent {
                        magnitude,
                        negative,
                        shift,
                    },
                )
            }
            _ => unreachable!("IntZero follows a nonzero integer"),
        },
        Stage::IntDescent {
            magnitude,
            negative,
            shift,
        } => {
            if shift == 0 {
                next_slot()
            } else {
                At::Stage(
                    index,
                    Stage::IntDescent {
                        magnitude,
                        negative,
                        shift: shift - 1,
                    },
                )
            }
        }
        Stage::DropLast => {
            // One below the halving ladder keeps a prefix the ladder cannot
            // name for short collections, so the ladder starts at four.
            match shape {
                Shape::Items(len) if len >= 4 => At::Stage(
                    index,
                    Stage::HalvePrefix {
                        take: len.div_ceil(2),
                    },
                ),
                _ => At::Stage(index, Stage::Empty),
            }
        }
        Stage::HalvePrefix { take } => after_halve(atom, index, take),
        Stage::DropAlignedChunk { width, offset } => match shape {
            Shape::Bytes(len) => {
                let next_offset = offset + 8;
                if len > width && next_offset + width <= len {
                    At::Stage(
                        index,
                        Stage::DropAlignedChunk {
                            width,
                            offset: next_offset,
                        },
                    )
                } else if width == 16 && len >= 16 && len.is_multiple_of(8) {
                    At::Stage(
                        index,
                        Stage::DropAlignedChunk {
                            width: 8,
                            offset: 0,
                        },
                    )
                } else {
                    next_slot()
                }
            }
            _ => unreachable!("DropAlignedChunk follows bytes"),
        },
        Stage::Empty => match shape {
            // Text tries empty first, so the halving ladder follows it.
            Shape::Text(len) | Shape::Bytes(len) if len >= 2 => At::Stage(
                index,
                Stage::HalvePrefix {
                    take: len.div_ceil(2),
                },
            ),
            _ => next_slot(),
        },
    }
}

/// Run a structural pass with the same candidate order and optional fields
/// as the stateless campaign. A predicate error interrupts the entire walk.
pub(crate) fn shrink_value<E>(
    value: &Value,
    optional: &BTreeSet<String>,
    keep: impl FnMut(&Value) -> Result<bool, E>,
) -> Result<Value, E> {
    let fields: Vec<_> = match value {
        Value::Record(fields) => fields.iter().map(|(k, _)| k).collect(),
        _ => vec![],
    };
    let optional: Vec<_> = fields
        .iter()
        .copied()
        .filter(|k| optional.contains(*k))
        .collect();
    let shrinker = Shrinker::new(value.clone(), &fields, &optional).expect("record's own fields");
    walk(shrinker, keep)
}

fn shrink_part<E>(value: &Value, keep: impl FnMut(&Value) -> Result<bool, E>) -> Result<Value, E> {
    // Operations are often tuples. Preserve the stateless sequence-as-atom
    // order elsewhere, but also try simplifying each surviving element here.
    let mut slots = Vec::new();
    let optional = BTreeSet::new();
    collect_value_slots(value, vec![], &optional, true, &mut slots);
    walk(Shrinker::from_slots(value.clone(), slots, optional), keep)
}

fn walk<E>(
    mut shrinker: Shrinker,
    mut keep: impl FnMut(&Value) -> Result<bool, E>,
) -> Result<Value, E> {
    while let Some(candidate) = shrinker.next_candidate() {
        if keep(candidate)? {
            shrinker.accept();
        } else {
            shrinker.reject();
        }
    }
    Ok(shrinker.best().clone())
}

/// Minimize a localized trace. Every change, including suffix truncation,
/// must be replayed from init. Return the new first discrepancy on success,
/// None on a different signature, or Err to interrupt on infrastructure failure.
pub fn shrink_trace<E>(
    trace: crate::message::Trace<'_>,
    mut first: usize,
    mut replay: impl FnMut(&Value) -> Result<Option<usize>, E>,
) -> Result<Value, E> {
    use crate::message::Trace;
    let mut init = trace.init.clone();
    let mut steps = trace.steps.to_vec();
    let mut try_trace = |init: &Value, steps: &[Value], first: &mut usize| -> Result<bool, E> {
        if let Some(i) = replay(&Trace { init, steps }.value())? {
            assert!(i < steps.len(), "replay returned a nonexistent transition");
            *first = i;
            return Ok(true);
        }
        Ok(false)
    };
    assert!(first < steps.len(), "first divergence outside the trace");
    'passes: loop {
        // Truncate again if deleting or simplifying moved the discrepancy.
        while first + 1 < steps.len() {
            let end = first + 1;
            if !try_trace(&init, &steps[..end], &mut first)? {
                break;
            }
            steps.truncate(end);
        }

        // ddmin the prefix, preserving the triggering operation. Start
        // with the whole prefix and refine rejected chunks down to singletons.
        let mut width = first;
        while width > 0 {
            for start in (0..first).step_by(width) {
                let mut shorter = steps.clone();
                shorter.drain(start..(start + width).min(first));
                if try_trace(&init, &shorter, &mut first)? {
                    steps = shorter;
                    continue 'passes;
                }
            }
            width = if width == 1 { 0 } else { width.div_ceil(2) };
        }

        // A later edit may unlock an earlier field or another deletion.
        let simpler = shrink_part(&init, |v| try_trace(v, &steps, &mut first))?;
        let mut changed = simpler != init;
        init = simpler;
        for i in 0..steps.len() {
            let atom = steps[i].clone();
            steps[i] = shrink_part(&atom, |v| {
                steps[i] = v.clone();
                try_trace(&init, &steps, &mut first)
            })?;
            changed |= steps[i] != atom;
        }
        if !changed {
            return Ok(Trace {
                init: &init,
                steps: &steps,
            }
            .value());
        }
    }
}
