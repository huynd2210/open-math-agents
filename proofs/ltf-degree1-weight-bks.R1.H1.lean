import OMAReductions.R_ltf_degree1_weight_bks_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_ltf_degree1_weight_bks

-- Preserve the convention that a tie has output +1. Perturb each zero
-- weight by ε and increase the bias by (n+1)ε, dominating all these changes.
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_ltf_degree1_weight_bks_R1.H1 := by
  intro n w b
  let score := fun x : Bits n => b + ∑ i, w i * sign (x i)
  let K : ℝ := 2 * n + 1
  have hk : 0 < K := by unfold K; positivity
  have margin (s : Finset (Bits n)) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, score x < 0 → K * ε < -score x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨e, he, hs⟩ := ih
      by_cases h : score a < 0
      · obtain ⟨u, hu, hu'⟩ := exists_between (div_pos (neg_pos.mpr h) hk)
        refine ⟨min e u, lt_min he hu, ?_⟩
        intro x hx hneg
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [mul_comm]
          exact (lt_div_iff₀ hk).mp ((min_le_right e u).trans_lt hu')
        · exact (mul_le_mul_of_nonneg_left (min_le_left e u) hk.le).trans_lt (hs x hx hneg)
      · refine ⟨e, he, ?_⟩
        intro x hx hneg
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (h hneg).elim
        · exact hs x hx hneg
  obtain ⟨ε, hε, hm⟩ := margin Finset.univ
  let u := fun i => if w i = 0 then ε else w i
  let a := b + ((n : ℝ) + 1) * ε
  have hu (i : Fin n) : u i ≠ 0 := by
    unfold u
    split
    · exact hε.ne'
    · assumption
  let t := fun x : Bits n => a + ∑ i, u i * sign (x i)
  have strict (x : Bits n) :
      (0 < t x ∧ out w b x = 1) ∨ (t x < 0 ∧ out w b x = -1) := by
    let Δ := fun i => u i * sign (x i) - w i * sign (x i)
    have bound (i : Fin n) : -ε ≤ Δ i ∧ Δ i ≤ ε := by
      unfold Δ u sign
      by_cases h : w i = 0 <;> cases hx : x i <;> constructor <;> simp [h] <;> linarith
    have low := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bound i).1)
    have high := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bound i).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at low high
    have eq : t x = score x + ((n : ℝ) + 1) * ε + ∑ i, Δ i := by
      unfold t score a Δ
      rw [Finset.sum_sub_distrib]
      ring
    change (0 < t x ∧ (if 0 ≤ score x then (1 : ℝ) else -1) = 1) ∨
      (t x < 0 ∧ (if 0 ≤ score x then (1 : ℝ) else -1) = -1)
    by_cases h : 0 ≤ score x
    · exact Or.inl ⟨by linarith, if_pos h⟩
    · have hsmall := hm x (Finset.mem_univ _) (lt_of_not_ge h)
      unfold K at hsmall
      exact Or.inr ⟨by linarith, if_neg h⟩

  -- A global sign change normalizes the bias. Independent flips of
  -- coordinates normalize the weights and only change Fourier signs.
  let q : ℝ := if a < 0 then -1 else 1
  have hq : q = -1 ∨ q = 1 := by unfold q; split <;> simp
  have ha : 0 ≤ q * a := by
    unfold q
    split <;> linarith
  let r := fun i => if q * u i < 0 then (-1 : ℝ) else 1
  let v := fun i => q * u i * r i
  let flip := fun (x : Bits n) i => if q * u i < 0 then !(x i) else x i
  have inv : Function.Involutive flip := by
    intro x
    funext i
    by_cases h : q * u i < 0 <;> simp [flip, h]
  have hs (x : Bits n) (i : Fin n) : sign (flip x i) = r i * sign (x i) := by
    unfold flip r sign
    by_cases h : q * u i < 0 <;> cases hx : x i <;> simp [h]
  have eval (x : Bits n) :
      q * a + ∑ i, v i * sign (x i) = q * t (flip x) := by
    unfold t
    rw [mul_add q a (∑ i, u i * sign (flip x i)), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hs]
    unfold v
    ring
  have pos (i : Fin n) : 0 < v i := by
    have hn : q * u i ≠ 0 := mul_ne_zero (by rcases hq with h|h <;> simp [h]) (hu i)
    unfold v r
    split
    · linarith
    · rw [mul_one]
      exact lt_of_le_of_ne (by linarith) (Ne.symm hn)
  have outputs (x : Bits n) : out v (q * a) x = q * out w b (flip x) := by
    change (if 0 ≤ q * a + ∑ i, v i * sign (x i) then (1 : ℝ) else -1) = _
    rw [eval]
    change (if 0 ≤ q * t (flip x) then (1 : ℝ) else -1) = q * out w b (flip x)
    rcases strict (flip x) with ⟨h, e⟩ | ⟨h, e⟩ <;>
      rcases hq with hq|hq <;> rw [e, hq] <;> split <;> linarith
  refine ⟨v, q * a, ha, pos, ?_, ?_⟩
  · intro x
    rw [eval]
    apply mul_ne_zero
    · rcases hq with h|h <;> simp [h]
    · rcases strict (flip x) with h | h
      · exact h.1.ne'
      · exact h.1.ne
  · have square (c : ℝ) (hc : c = -1 ∨ c = 1) (g : Bits n → ℝ) :
        (∑ x, c * g (flip x)) ^ 2 = (∑ x, g x) ^ 2 := by
      have perm := Equiv.sum_comp (inv.toPerm flip) g
      change ∑ x, g (flip x) = ∑ x, g x at perm
      rw [← Finset.mul_sum, perm]
      rcases hc with h|h <;> rw [h] <;> ring
    congr 1
    · simp_rw [outputs]
      exact square q hq (out w b)
    · apply Finset.sum_congr rfl
      intro i _
      have hr : r i = -1 ∨ r i = 1 := by unfold r; split <;> simp
      have hc : q * r i = -1 ∨ q * r i = 1 := by
        rcases hq with h|h <;> rcases hr with k|k <;> simp [h,k]
      have hterm (x : Bits n) : out v (q * a) x * sign (x i) =
          q * r i * (out w b (flip x) * sign (flip x i)) := by
        rw [outputs, hs]
        rcases hr with h|h <;> rw [h] <;> ring
      simp_rw [hterm]
      exact square _ hc (fun x => out w b x * sign (x i))
