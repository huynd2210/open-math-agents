import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Lattice.Nat

/-!
# Polynomial smoothed complexity of FLIP for Max-Cut

Source: https://vaclavrozhon.github.io/TCS500/ (TCS-6658)
See also https://arxiv.org/abs/2311.00182 for the perturbation model.
Credit: @huynd2210
-/

namespace OMA.S_g_flip_maxcut_smoothed_poly

open MeasureTheory

abbrev Edges (n m : ℕ) := Fin m → Fin n × Fin n
abbrev Cut (n : ℕ) := Fin n → Bool

variable {n m : ℕ}

/-- Enumerate each undirected edge once, with its smaller endpoint first. -/
def Simple (E : Edges n m) : Prop :=
  Function.Injective E ∧ ∀ i, (E i).1 < (E i).2

noncomputable def value (E : Edges n m) (w : Fin m → ℝ) (s : Cut n) : ℝ :=
  ∑ i, if s (E i).1 = s (E i).2 then 0 else w i

def Step (E : Edges n m) (w : Fin m → ℝ) (s t : Cut n) : Prop :=
  (∃ v : Fin n, t = Function.update s v (!s v)) ∧ value E w s < value E w t

/-- Zero steps are always possible. Strict improvement prevents repeated cuts,
so the supremum is a maximum and is at most 2^n - 1. -/
noncomputable def longest (E : Edges n m) (w : Fin m → ℝ) : ℕ :=
  sSup {k : ℕ | ∃ path : Fin (k + 1) → Cut n,
    ∀ i : Fin k, Step E w (path i.castSucc) (path i.succ)}

noncomputable def intervalVolume : Measure ℝ :=
  volume.restrict (Set.Icc (-1 : ℝ) 1)

def Density (φ : ℝ) (f : ℝ → ℝ) : Prop :=
  AEMeasurable f intervalVolume ∧
  (∀ᵐ x ∂intervalVolume, 0 ≤ f x ∧ f x ≤ φ) ∧
  (∫ x, f x ∂intervalVolume) = 1

/-- The edge distributions may differ. The product law samples one vector
of weights for the entire path. -/
noncomputable def law (f : Fin m → ℝ → ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun i => intervalVolume.withDensity (fun x => ENNReal.ofReal (f i x)))

/-- The maximum over all starting cuts and improving choices is inside the
expectation. A single polynomial must work for all graphs and densities. -/
theorem main :
    ∃ (C : ℝ) (a b : ℕ), 0 < C ∧ 0 < a ∧ 0 < b ∧
      ∀ (n m : ℕ) (E : Edges n m), 1 ≤ n → Simple E →
      ∀ (φ : ℝ) (f : Fin m → ℝ → ℝ), 1 / 2 ≤ φ → (∀ i, Density φ (f i)) →
        (∫ w, (longest E w : ℝ) ∂law f) ≤ C * ((n : ℝ) + 1) ^ a * (1 + φ) ^ b := by
  sorry

end OMA.S_g_flip_maxcut_smoothed_poly
