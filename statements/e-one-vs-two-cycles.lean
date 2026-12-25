import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Partrec
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Pairing

/-!
# One cycle versus two cycles in massively parallel computation

Source: https://arxiv.org/abs/2001.02191
Model: TCS500, TCS-6505, https://vaclavrozhon.github.io/TCS500/
See https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/MPCWords.lean#L109
Credit: @huynd2210
-/

namespace OMA.S_e_one_vs_two_cycles

noncomputable section

/-- Edges are presented in arbitrary order, with either orientation.
The permutation hides the cyclic order. For two cycles, wrap at both
the midpoint and the end. Vertex names in memory are one-based. -/
abbrev Edge := ℕ × ℕ

def undirected (e : Edge) : Edge := (min e.1 e.2, max e.1 e.2)

def cycleEdges {n : ℕ} (one : Bool) (π : Equiv.Perm (Fin n)) : List Edge :=
  (List.finRange n).map fun i =>
    let j := if one then (i.val + 1) % n else
      if i.val + 1 = n / 2 then 0 else if i.val + 1 = n then n / 2 else i.val + 1
    let next : Fin n := ⟨j % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    undirected ((π i).val + 1, (π next).val + 1)

def legal {n p : ℕ} (cap : ℕ) (one : Bool) (π : Equiv.Perm (Fin n))
    (input : Fin p → List Edge) : Prop :=
  (∀ i, 2 * (input i).length ≤ cap) ∧
  ((List.ofFn input).flatten.map undirected).Perm (cycleEdges one π)

/-- A finite word program. Arguments to operations are literal cell indices
unless otherwise indicated. Indirect addresses and public tape positions
can themselves consist of a sequence of words. -/
inductive Op where
  | plus | minus | times | quot | rem | band | bor | xor | shl | shr

def Op.apply (w x y : ℕ) : Op → Option ℕ
  | .plus => some (x + y)
  | .minus => some (x + 2^w - y)
  | .times => some (x * y)
  | .quot => if y = 0 then none else some (x / y)
  | .rem => if y = 0 then none else some (x % y)
  | .band => some (x &&& y)
  | .bor => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .shl => some (if y ≥ w then 0 else x <<< y)
  | .shr => some (x >>> y)

inductive Command where
  | const (d v : ℕ)
  | parameter (d field : ℕ) (chunk : Option ℕ)
  | copy (d a : ℕ)
  | complement (d a : ℕ)
  | calc (op : Op) (d a b : ℕ)
  | branch (a b yes no : ℕ)
  | jump (target : ℕ)
  | header (d pointer : ℕ)
  | fetch (d pointer : ℕ) (size : Option ℕ)
  | store (pointer : ℕ) (size : Option ℕ) (src : ℕ)
  | privateDraw (d : ℕ)
  | sharedDraw (d fromCell lenCell : ℕ)
  | transmit (toCell fromCell lenCell : ℕ)
  | finish (lengthCell : ℕ) (answer : Option Bool)

abbrev Program := List Command
abbrev Tape := ℕ → Bool
abbrev Frame := ℕ × List ℕ

/-- Frame boundaries are supplied by delivery. An ordinary write clears
the header tag. The tag is not an extra writable bit. -/
abbrev Cell := ℕ × Bool

structure Processor where
  ip : ℕ
  cells : ℕ → Cell
  outbox : List Frame
  room : ℕ

structure Report where
  keep : List ℕ
  outgoing : List Frame
  decision : Option Bool

structure Context where
  code : Program
  width : ℕ
  count : ℕ
  params : List ℕ
  publicCoin : Tape
  privateCoin : Tape

/-- Outgoing frames take space from the high end of memory, including
one word for the destination. A read or write beyond the remaining
capacity fails. All writes are reduced to the specified word width. -/
def tick (c : Context) (t : ℕ) (s : Processor) : Option (Sum Report Processor) := do
  let w := c.width
  let read := fun j => if j < s.room then some (s.cells j).1 else none
  let block := fun a k => if a + k ≤ s.room then
      some ((List.range k).map fun u => (s.cells (a + u)).1) else none
  let locate := fun a (len : Option ℕ) => do
    let v ← read a
    match len with
    | none => pure v
    | some l =>
      let arr ← block v (← read l)
      pure (arr.foldl (fun u b => u * 2^w + b) 0)
  let step := { s with ip := s.ip + 1 }
  let write := fun j (v : ℕ) => if j < s.room then
      some (Sum.inr (α := Report) { step with cells := fun a => if a = j then (v % 2^w, false) else s.cells a })
    else none
  match ← c.code[s.ip]? with
  | .const d v => write d v
  | .parameter d f k =>
    let off ← match k with
      | none => some 0
      | some a => read a
    write d (c.params.getD f 0 >>> (w * off))
  | .copy d a => write d (← read a)
  | .complement d a => write d (2^w - 1 - (← read a))
  | .calc op d a b => write d (← op.apply w (← read a) (← read b))
  | .branch a b y z => pure (.inr { s with ip := if (← read a) < (← read b) then y else z })
  | .jump j => pure (.inr { s with ip := j })
  | .header d a =>
    let j ← read a
    guard (j < s.room)
    write d (s.cells j).2.toNat
  | .fetch d ptr len => write d (← read (← locate ptr len))
  | .store ptr len a => write (← locate ptr len) (← read a)
  | .privateDraw d => write d (c.privateCoin t).toNat
  | .sharedDraw d a l => write d (c.publicCoin (← locate a (some l))).toNat
  | .transmit a b l =>
    let dest ← read a
    let k ← read l
    guard (1 ≤ dest ∧ dest ≤ c.count ∧ k + 1 ≤ s.room)
    let msg ← block (← read b) k
    pure (.inr { step with outbox := s.outbox ++ [(dest, msg)], room := s.room - (k + 1) })
  | .finish a ans =>
    let saved ← block 0 (← read a)
    pure (.inl ⟨saved, s.outbox, ans⟩)

/-- A fuel witness records termination, without charging local time. -/
def execute (c : Context) : ℕ → ℕ → Processor → Option Report
  | 0, _, _ => none
  | fuel + 1, t, s => do
    match ← tick c t s with
    | .inl r => pure r
    | .inr u => execute c fuel (t + 1) u

structure Memory where
  data : List Cell
  retained : ℕ

structure Network where
  program : Program
  n : ℕ
  h : ℕ
  B : ℕ
  width : ℕ
  cap : ℕ

/-- Even tape positions form one persistent public tape. Disjoint odd
positions supply the independent per-round, per-processor private tapes. -/
def localRun (net : Network) (p i round : ℕ) (ω : Tape) (s : Memory) : Option Report := by
  classical
  let params := [net.n, p, net.h, net.B, i + 1, s.retained, s.data.length]
  let pub := fun j => ω (2 * j)
  let priv := fun j => ω (2 * Nat.pair round (Nat.pair i j) + 1)
  let c : Context := ⟨net.program, net.width, p, params, pub, priv⟩
  let start : Processor := ⟨0, fun j => s.data.getD j (0, false), [], net.cap⟩
  let f := fun fuel => execute c fuel 0 start
  exact if h : ∃ t, (f t).isSome then f (Nat.find h) else none

/-- Deliver in sender order, preserving each sender's order. The address
word becomes the sender label at the receiver. -/
def deliver {p : ℕ} (reports : Fin p → Report) (i : Fin p) : Memory :=
  let saved := (reports i).keep
  let inbox := (List.finRange p).flatMap fun j =>
    (reports j).outgoing.flatMap fun msg =>
      if msg.1 = i.val + 1 then
        (j.val + 1, true) :: msg.2.map (fun x => (x, false))
      else []
  ⟨saved.map (fun x => (x, false)) ++ inbox, saved.length⟩

/-- A successful round requires all local computations to finish and
all saved words and incoming frames together to fit. -/
def roundStep {p : ℕ} (net : Network) (ω : Tape) (r : ℕ) (state : Fin p → Memory) :
    Option ((Fin p → Memory) × (Fin p → Option Bool)) := by
  classical
  let f := fun i : Fin p => localRun net p i.val r ω (state i)
  exact if h : ∀ i, (f i).isSome then
    let reports := fun i => (f i).get (h i)
    let nextState := deliver reports
    if ∀ i, (nextState i).data.length ≤ net.cap then
      some (nextState, fun i => (reports i).decision)
    else none
  else none

/-- The first decision by machine one ends the computation. A missing
answer, nontermination or resource violation returns none. -/
def simulate {p : ℕ} (net : Network) (first : Fin p) (ω : Tape) :
    ℕ → ℕ → (Fin p → Memory) → Option Bool
  | 0, _, _ => none
  | fuel + 1, r, state => do
    let (fresh, decisions) ← roundStep net ω r state
    match decisions first with
    | some ans => pure ans
    | none => simulate net first ω fuel (r + 1) fresh

def initial (L : List Edge) : Memory :=
  ⟨L.flatMap (fun e => [(e.1, false), (e.2, false)]), 2 * L.length⟩

/-- On total runs the answer depends on a finite prefix of fair bits:
each terminating trace queries finitely many positions, and compactness
of the binary tape space supplies a common finite bound. Thus cylinder
counting gives the exact probability, including equality at the cutoff. -/
def reliable (h n : ℕ) (good : Tape → Prop) : Prop := by
  classical
  exact ∃ m : ℕ,
    let hits := Finset.univ.filter fun s : Fin m → Bool =>
      ∀ ω : Tape, (∀ i : Fin m, ω i.val = s i) → good ω
    (2^m - hits.card) * n^h ≤ 2^m

def solves (P : Program) (δ : ℚ) (K B : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  Computable B ∧ ∀ h : ℕ, 1 ≤ h → 4 ≤ K h ∧ 2 ≤ B h ∧
    ∀ n : ℕ, 6 ≤ n → Even n →
      let cap := K h * ⌈(n : ℝ)^(δ : ℝ)⌉₊
      let p := max 1 ⌈(n : ℝ)^(1 - (δ : ℝ))⌉₊
      let w := B h * ⌈Real.logb 2 ((n : ℝ) + 2)⌉₊
      let net : Network := ⟨P, n, h, B h, w, cap⟩
      let first : Fin p := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left ..)⟩
      ∀ (one : Bool) (π : Equiv.Perm (Fin n)) (input : Fin p → List Edge),
        legal cap one π input →
          let answer := fun ω => simulate net first ω (T h n) 0 (fun i => initial (input i))
          (∀ ω, (answer ω).isSome) ∧ reliable h n (fun ω => answer ω = some one)

/-- A lower bound on every valid worst-case round budget is equivalent
to the same lower bound on the least such budget. The program and word
width rule are uniform over sizes and positive confidence parameters. -/
theorem main : ∀ (δ : ℚ) (P : Program) (K B : ℕ → ℕ) (T : ℕ → ℕ → ℕ),
    0 < δ → δ < 1 → solves P δ K B T →
    ∀ h : ℕ, 1 ≤ h → ∃ (c : ℝ) (N : ℕ), 0 < c ∧
      ∀ n : ℕ, N ≤ n → 6 ≤ n → Even n → c * Real.logb 2 n ≤ (T h n : ℝ) := by
  sorry

end

end OMA.S_e_one_vs_two_cycles
