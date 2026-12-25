import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log

/-!
# Computational threshold for order-three tensor PCA

Source: https://vaclavrozhon.github.io/TCS500/ (TCS-6657, k = 3)
Reference: https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Continuous.lean#L51
Credit: @huynd2210
-/

namespace OMA.S_g_tensor_pca_threshold

open MeasureTheory ProbabilityTheory

noncomputable section

abbrev Bits := List Bool

/-- A bit machine with an endmarked read-only input and
one binary work tape. A fixed number of tapes and any finite alphabet
can be simulated on this model with polynomial overhead. -/
inductive Instruction (q : ℕ) where
  | halt
  | go (next : Fin (q + 1)) (readMove workMove : Option Bool) (write : Bool) (emit : Option Bool)

inductive Symbol where
  | left | data (bit : Bool) | right

/-- The transition sees the state, input symbol, work bit, left boundary
flag and a fresh independent coin. A step may append one output bit. -/
abbrev Machine (q : ℕ) :=
  Fin (q + 1) → Symbol → Bool → Bool → Bool → Instruction q

structure Config (q : ℕ) where
  state : Fin (q + 1)
  input : ℕ
  head : ℕ
  tape : ℕ → Bool
  output : Bits
  done : Bool

def move (i : ℕ) : Option Bool → ℕ
  | none => i
  | some true => i + 1
  | some false => i - 1

def readAt (x : Bits) : ℕ → Symbol
  | 0 => .left
  | i + 1 => match x[i]? with
    | none => .right
    | some b => .data b

def step {q : ℕ} (M : Machine q) (x : Bits) (s : Config q) (coin : Bool) : Config q :=
  if s.done then s else
  match M s.state (readAt x s.input) (s.tape s.head) (decide (s.head = 0)) coin with
  | .halt => { s with done := true }
  | .go next r w b out =>
    ⟨next, min (x.length + 1) (move s.input r), move s.head w,
      Function.update s.tape s.head b, out.toList ++ s.output, false⟩

/-- Exactly t fair bits suffice to simulate t steps. After a halt the remaining
bits are ignored. The output is stored in reverse order during execution. -/
def run {q t : ℕ} (M : Machine q) (x : Bits) (coins : Fin t → Bool) : Option Bits :=
  let init : Config q := ⟨0, 0, 0, fun _ => false, [], false⟩
  let s := (List.ofFn coins).foldl (step M x) init
  if s.done then some s.output.reverse else none

def unary (n : ℕ) : Bits := List.replicate n true ++ [false]

/-- Exactly m binary digits, least significant first. -/
def digits (m x : ℕ) : Bits :=
  List.ofFn fun i : Fin m => x.testBit i.val

def naturalCode (x : ℕ) : Bits :=
  let m := x.log2 + 1
  unary m ++ digits m x

/-- Canonical reduced fractions, with a sign bit and self-delimited binary
numerator magnitude and denominator. Reduction takes polynomial bit time. -/
def outputCode {n : ℕ} (w : Fin n → ℚ) : Bits :=
  (List.ofFn w).flatMap fun r =>
    decide (r.num < 0) :: (naturalCode r.num.natAbs ++ naturalCode r.den)

abbrev Tensor (n : ℕ) := Fin n × Fin n × Fin n → ℝ

/-- Clip first, then take the floor (also for negative entries). The common
denominator is implicit. The positive endpoint has numerator 2^(2b). -/
def rounded (b : ℕ) (x : ℝ) : Bits :=
  let D := (2 : ℝ)^b
  let z : ℤ := ⌊D * max (-D) (min x D)⌋
  decide (z < 0) :: digits (2*b + 1) z.natAbs

/-- One complete cubic array in lexicographic order, including repeated indices. -/
def observation {n : ℕ} (Y : Tensor n) : Bits :=
  let b := ⌈30 * Real.logb 2 n⌉₊
  naturalCode n ++ ((List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).flatMap fun k => rounded b (Y (i, j, k)))

def normV {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i)^2)

def signal {n : ℕ} (ε : ℚ) (v : Fin n → ℝ) (Z : Tensor n) : Tensor n :=
  fun (i, j, k) => (n : ℝ)^((3 : ℝ)/4 - (ε : ℝ)) * v i * v j * v k + Z (i, j, k)

def recovers {n : ℕ} (c : ℝ) (v : Fin n → ℝ) (out : Option Bits) : Prop :=
  ∃ w : Fin n → ℚ, out = some (outputCode w) ∧
    0 < normV (fun i => (w i : ℝ)) ∧
    c * normV (fun i => (w i : ℝ)) ≤ |∑ i, (w i : ℝ) * v i|

/-- Independent standard normals for the hidden direction and all ordered
noise entries. Normalizing the first array gives the uniform sphere law
(the event of a zero Gaussian vector is null for n ≥ 2). -/
def law (n : ℕ) : Measure ((Fin n → ℝ) × Tensor n) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin n × Fin n × Fin n => gaussianReal 0 1)

def success {q : ℕ} (M : Machine q) (ε : ℚ) (c : ℝ) (n t : ℕ) : ℝ :=
  (∑ coins : Fin t → Bool, (law n).real {sample |
    let v := fun i => sample.1 i / normV sample.1
    let x := observation (signal ε v sample.2)
    recovers c v (run M x coins)}) / (2 : ℝ)^t

def bounded {q : ℕ} (M : Machine q) (B a : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (Y : Tensor n) (coins : Fin (B * n^a) → Bool),
    ∃ out : Bits, run M (observation Y) coins = some out

/-- As on the desk, c ranges over real correlations. It suffices equivalently
to use rational thresholds as on the card, since a smaller positive rational
threshold can only increase the success probability. -/
theorem main : ∀ (ε : ℚ) (c : ℝ), 0 < ε → ε < 1 / 4 → 0 < c → c < 1 →
    ∀ (q : ℕ) (M : Machine q) (B a : ℕ), 1 ≤ B → 1 ≤ a → bounded M B a →
      ∀ N : ℕ, 2 ≤ N → ∃ n : ℕ, N ≤ n ∧ success M ε c n (B * n^a) < 2 / 3 := by
  sorry

end

end OMA.S_g_tensor_pca_threshold
