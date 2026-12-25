import Mathlib.Computability.Partrec
import Mathlib.Data.Real.Basic

/-!
# Can two timed languages be separated by a deterministic timed automaton?

Source: https://arxiv.org/abs/2601.04902 (conclusion, finite words)
For inputs with silent steps: https://arxiv.org/abs/2004.12868 (Sections 1, 2 and 4)
Credit: @huynd2210

Every name is a natural number. The finite lists below mention only finitely
many locations, clocks and letters. Unmentioned clocks have no effect. Any
extra letters of a separator can be removed by deleting their transitions.
-/

namespace OMA.S_deterministic_separability_timed

abbrev Valuation := ℕ → ℝ
abbrev Word := List (ℕ × ℝ)

/-- Test x, or x minus y, against the integer a minus b. -/
abbrev Atom := ℕ × Option ℕ × ℕ × ℕ × ℕ

def test (v : Valuation) (atom : Atom) : Prop :=
  let (x, y, op, a, b) := atom
  let z := v x - (match y with | none => 0 | some j => v j)
  let c := (a : ℝ) - (b : ℝ)
  match op with
  | 0 => z < c
  | 1 => z ≤ c
  | 2 => z = c
  | 3 => z ≥ c
  | _ => z > c

/-- Boolean clock constraints in disjunctive normal form. All five comparisons
are available, so negations can be pushed into the atoms and eliminated. -/
abbrev Guard := List (List Atom)

def Enabled (v : Valuation) (g : Guard) : Prop :=
  ∃ clause ∈ g, ∀ atom ∈ clause, test v atom

/-- Source, optional label, guard, reset set, destination. -/
abbrev Rule := ℕ × Option ℕ × Guard × List ℕ × ℕ
abbrev Automaton := List ℕ × List ℕ × List Rule

def reset (v : Valuation) (xs : List ℕ) : Valuation :=
  fun i => if i ∈ xs then 0 else v i

def record (label : Option ℕ) (t : ℝ) (w : Word) : Word :=
  match label with
  | none => w
  | some a => (a, t) :: w

/-- A finite accepting run from a location, absolute time and valuation.
Time elapses before the guard is tested. A silent step consumes time and
performs its resets but leaves no letter in the projected timed word. -/
inductive Run (A : Automaton) : ℕ → ℝ → Valuation → Word → Prop where
  | stop (p : ℕ) (t : ℝ) (v : Valuation) (final : p ∈ A.2.1) : Run A p t v []
  | step (p q : ℕ) (t d : ℝ) (v : Valuation) (label : Option ℕ)
      (g : Guard) (xs : List ℕ) (w : Word)
      (rule : (p, label, g, xs, q) ∈ A.2.2) (delay : 0 ≤ d)
      (guard : Enabled (fun i => v i + d) g)
      (tail : Run A q (t + d) (reset (fun i => v i + d) xs) w) :
      Run A p t v (record label (t + d) w)

def Accepts (A : Automaton) (w : Word) : Prop :=
  ∃ p ∈ A.1, Run A p 0 (fun _ => 0) w

/-- No silent steps. Overlapping guards at the same location and letter
must agree on both the reset set and destination. -/
def Deterministic (S : Automaton) : Prop :=
  (∃ p, S.1 = [p]) ∧ (∀ r ∈ S.2.2, r.2.1 ≠ none) ∧
    ∀ (p a q q' : ℕ) (g g' : Guard) (xs xs' : List ℕ) (v : Valuation),
      (p, some a, g, xs, q) ∈ S.2.2 → (p, some a, g', xs', q') ∈ S.2.2 →
      (∀ i, 0 ≤ v i) → Enabled v g → Enabled v g' →
      q = q' ∧ ∀ i, i ∈ xs ↔ i ∈ xs'

def Separable (A B : Automaton) : Prop :=
  ∃ S : Automaton, Deterministic S ∧
    (∀ w, Accepts A w → Accepts S w) ∧ (∀ w, Accepts B w → ¬ Accepts S w)

/-- The decision procedure is uniform. Neither the number of clocks nor
the largest guard constant of the separator is bounded in advance. -/
theorem main :
    ∃ algorithm : Automaton × Automaton → Bool, Computable algorithm ∧
      ∀ A B, algorithm (A, B) = true ↔ Separable A B := by
  sorry

end OMA.S_deterministic_separability_timed
