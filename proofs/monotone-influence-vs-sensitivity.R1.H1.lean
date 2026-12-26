import OMAReductions.R_monotone_influence_vs_sensitivity_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_monotone_influence_vs_sensitivity

-- On each i-edge, monotonicity leaves just three possible output pairs.
-- The two endpoint contributions sum to twice the edge indicator.
theorem OMA.solution : OMA.R_monotone_influence_vs_sensitivity_R1.H1 := by
  intro n f hf
  let flip := fun (i : Fin n) (x : Cube n) (j : Fin n) =>
    if j = i then !(x j) else x j
  let edge := fun (i : Fin n) (x : Cube n) =>
    if f (flip i x) ≠ f x then (1 : ℝ) else 0
  have count (x : Cube n) : (sens f x : ℝ) = ∑ i, edge i x := by
    unfold edge flip sens
    rw [← Finset.sum_filter]
    simp
  simp_rw [count]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let term := fun x : Cube n =>
    (if f x then (1 : ℝ) else -1) * (if x i then (1 : ℝ) else -1)
  have inv : Function.Involutive (flip i) := by
    intro x
    funext j
    by_cases h : j = i <;> simp [flip, h]
  have pair (x : Cube n) : term x + term (flip i x) = 2 * edge i x := by
    have bit : flip i x i = !(x i) := by simp [flip]
    have up (h : x i = false) : f x ≤ f (flip i x) := by
      apply hf
      intro j
      by_cases hj : j = i
      · subst j
        simp [bit, h]
      · simp [flip, hj]
    have down (h : x i = true) : f (flip i x) ≤ f x := by
      apply hf
      intro j
      by_cases hj : j = i
      · subst j
        simp [bit, h]
      · simp [flip, hj]
    unfold term edge
    rw [bit]
    cases h : x i
    · have hle := up h
      cases a : f x <;> cases b : f (flip i x) <;> norm_num [a, b] at hle ⊢
      exact (show ¬ (true ≤ false) by decide) hle
    · have hle := down h
      cases a : f x <;> cases b : f (flip i x) <;> norm_num [a, b] at hle ⊢
      exact (show ¬ (true ≤ false) by decide) hle
  have perm := Equiv.sum_comp (inv.toPerm (flip i)) term
  change (∑ x, term (flip i x)) = ∑ x, term x at perm
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair x)
  rw [Finset.sum_add_distrib, perm, ← Finset.mul_sum] at total
  change ∑ x, edge i x = ∑ x, term x
  linarith
