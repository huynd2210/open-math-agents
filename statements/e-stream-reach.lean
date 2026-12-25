import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Relation

/-!
# Directed reachability in semi-streaming with polylogarithmically many passes

Source: https://arxiv.org/abs/2611.05061
Model conventions: TCS500, TCS-6556
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Streams.lean#L58
Credit: @huynd2210
-/

namespace OMA.S_e_stream_reach

abbrev Bits := List Bool

/-- Binary integers and a self-delimiting encoding for stream items. -/
def binary (n : ℕ) : Bits :=
  (List.range (n.log2 + 1)).reverse.map n.testBit

def item (n : ℕ) : Bits :=
  let w := binary n
  List.replicate w.length true ++ (false :: w)

/-- One finite control, a read-only input stream and one binary work tape.
A fixed number of tapes and any fixed finite alphabet can be encoded in
tracks of a single tape with constant space overhead. -/
structure Action (q : ℕ) where
  next : Fin (q + 1)
  write : Bool
  move : Option Bool
  advance : Bool
  emit : Option Bool

/-- The transition sees just the state, current input bit (none at the end),
current work bit, the left boundary flag, and one fresh private coin.
Returning none requests termination. -/
abbrev Machine (q : ℕ) :=
  Fin (q + 1) → Option Bool → Bool → Bool → Bool → Option (Action q)

structure Config (q : ℕ) where
  state : Fin (q + 1)
  tape : ℕ → Bool
  head : ℕ
  peak : ℕ
  cursor : ℕ
  passes : ℕ
  output : Bits
  done : Bool

variable {q : ℕ}

/-- Only an advance at the end marker can rewind the stream. Once final
output begins, the machine cannot start another pass. The transition table
cannot inspect the bookkeeping fields or read the output. -/
def step (M : Machine q) (input : Bits) (s : Config q) (coin : Bool) : Config q :=
  if s.done then s else
  let x := input[s.cursor]?
  match M s.state x (s.tape s.head) (decide (s.head = 0)) coin with
  | none => { s with done := x.isNone }
  | some a =>
    let h := match a.move with
      | none => s.head
      | some false => s.head - 1
      | some true => s.head + 1
    let rewind := x.isNone && a.advance && s.output.isEmpty
    let out := if x.isNone && !rewind then a.emit.toList ++ s.output else s.output
    { state := a.next
      tape := Function.update s.tape s.head a.write
      head := h
      peak := max s.peak (h + 1)
      cursor := if rewind then 0 else if a.advance && x.isSome then s.cursor + 1 else s.cursor
      passes := if rewind then s.passes + 1 else s.passes
      output := out
      done := false }

def run {t : ℕ} (M : Machine q) (input : Bits) (coins : Fin t → Bool) : Config q :=
  let init : Config q := ⟨0, fun _ => false, 0, 1, 0, 1, [], false⟩
  (List.ofFn coins).foldl (step M input) init

/-- On each fixed input, termination on every coin history gives a finite
execution tree by finite branching. Padding shorter runs with ignored bits
preserves probabilities. Peak space and pass count are monotone, so their
final values bound every intermediate step, even on incorrect runs. -/
def Meets (M : Machine q) (input : Bits) (space passes : ℕ)
    (wellFormed correct : Bits → Prop) : Prop :=
  ∃ t : ℕ,
    (∀ coins : Fin t → Bool,
      let r := run M input coins
      r.done = true ∧ r.passes ≤ passes ∧
        q.log2 + 1 + r.peak + r.output.length ≤ space ∧ wellFormed r.output.reverse) ∧
    2 * 2 ^ t ≤ 3 * Nat.card {coins : Fin t → Bool // correct (run M input coins).output.reverse}

abbrev Edges (n : ℕ) := List (Fin n × Fin n)

/-- A read-only header gives the public parameters. Each pass scans the
same encoding in the same order. No writable stream is available. -/
def stream {n : ℕ} (s t : Fin n) (es : Edges n) : Bits :=
  [n, s.val, t.val].flatMap item ++ es.flatMap (fun e => item e.1.val ++ item e.2.val)

def Reachable {n : ℕ} (s t : Fin n) (es : Edges n) : Prop :=
  Relation.ReflTransGen (fun u v => (u, v) ∈ es) s t

/-- Each duplicate-free list of non-loop arcs defines one graph with one
adversarial ordering. It is fixed before sampling the machine's private bits. -/
theorem main :
    ∃ (q : ℕ) (M : Machine q) (C a b : ℕ), 0 < C ∧
      ∀ (n : ℕ) (s t : Fin n) (es : Edges n),
        2 ≤ n → s ≠ t → es.Nodup → (∀ e ∈ es, e.1 ≠ e.2) →
        let L := (n + 1).log2 + 1
        Meets M (stream s t es) (C * n * L ^ a) (C * L ^ b)
          (fun out => ∃ bit : Bool, out = [bit])
          (fun out => ∃ bit : Bool, out = [bit] ∧ (bit = true ↔ Reachable s t es)) := by
  sorry

end OMA.S_e_stream_reach
