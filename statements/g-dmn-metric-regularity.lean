import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Order.LocalExtr

/-!
# Does metric regularity force strong metric regularity at a local minimum?

Source: https://arxiv.org/abs/1304.7385 (Conjecture 4.7, Definitions 2.3, 4.2 and 4.3)
See also https://arxiv.org/abs/2611.17164 (Section 2.2).
Credit: @huynd2210
-/

namespace OMA.S_g_dmn_metric_regularity

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- Fréchet subgradient at a point of finite height a, using (2.4) without division. -/
def RegularAtHeight (f : Space n → WithTop ℝ) (x v : Space n) (a : ℝ) : Prop :=
  f x = ↑a ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y, dist y x < δ →
      ((a + inner ℝ v (y - x) - ε * dist y x : ℝ) : WithTop ℝ) ≤ f y

/-- In finite dimensions (2.5) is closure in the point, subgradient and value
coordinates together. The height constraint excludes points outside the domain. -/
def Subgrad (f : Space n → WithTop ℝ) (x v : Space n) : Prop :=
  ∃ a : ℝ, f x = ↑a ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (y w : Space n) (b : ℝ), RegularAtHeight f y w b ∧
      dist y x < ε ∧ dist w v < ε ∧ |b - a| < ε

/-- Uniform local quadratic support for nearby subgradients at nearby heights. -/
def ProxRegular (f : Space n → WithTop ℝ) (x : Space n) (a : ℝ) : Prop :=
  ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ (u v y : Space n) (b : ℝ),
    dist u x ≤ ε → dist y x ≤ ε → ‖v‖ ≤ ε → f u = ↑b → |b - a| ≤ ε →
    Subgrad f u v →
      ((b + inner ℝ v (y - u) - r / 2 * dist y u ^ 2 : ℝ) : WithTop ℝ) ≤ f y

def SubdiffContinuous (f : Space n → WithTop ℝ) (x : Space n) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (u v : Space n) (b : ℝ),
    Subgrad f u v → dist u x < δ → ‖v‖ < δ → f u = ↑b → |b - a| < ε

/-- Test the distance bound at every strict upper bound t on dist(v, F(u)).
This also covers empty fibers and does not assume either infimum is attained. -/
def MetricRegular (F : Space n → Space n → Prop) (x : Space n) : Prop :=
  ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ u v : Space n, dist u x < δ → ‖v‖ < δ →
    ∀ t : ℝ, (∃ w, F u w ∧ dist v w < t) → ∃ y, F y v ∧ dist u y < κ * t

/-- The graph of the inverse inside the product of two balls is precisely the
graph of a Lipschitz function on the ball about zero. -/
def InverseLocalization (F : Space n → Space n → Prop) (x : Space n) : Prop :=
  ∃ (s : Space n → Space n) (ρ δ L : ℝ), 0 < ρ ∧ 0 < δ ∧ 0 < L ∧
    s 0 = x ∧
    (∀ v, ‖v‖ < δ → ∀ u, (dist u x < ρ ∧ F u v) ↔ u = s v) ∧
    ∀ v w, ‖v‖ < δ → ‖w‖ < δ → dist (s v) (s w) ≤ L * dist v w

/-- Strong regularity adds single-valued Lipschitz localization to metric regularity. -/
theorem main :
    ∀ (n : ℕ) (f : Space n → WithTop ℝ) (x : Space n) (a : ℝ),
      LowerSemicontinuous f → f x = ↑a → IsLocalMin f x → Subgrad f x 0 →
      ProxRegular f x a → SubdiffContinuous f x a →
      MetricRegular (Subgrad f) x → InverseLocalization (Subgrad f) x := by
  sorry

end OMA.S_g_dmn_metric_regularity
