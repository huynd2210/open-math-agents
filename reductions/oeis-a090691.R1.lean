import OMAStatements.S_oeis_a090691

/-!
# An odd-step frequency test for the 5x - 1 map

Source: https://oeis.org/A090691
Credit: @huynd2210

The seed 50 of the displayed sequence reaches 1. The conjecture asks for
some positive seed. For 9 we separate avoidance of 1 from an odd-frequency
condition at arbitrarily late cutoffs. The two conditions do not require
any estimate of the size of the iterates.

Off the basin of 1 an odd input is at least 9. On an odd step the ratio is
therefore at least 44/9, whose seventh power exceeds 2^16. All steps are
counted, including the forced halving immediately after an odd step.
-/

namespace OMA.R_oeis_a090691_R1
open OMA.S_oeis_a090691

/-- The selected orbit never enters the cycle of 1. -/
def H1 : Prop := ∀ n : ℕ, step^[n] 9 ≠ 1

/-- The proportion of odd inputs reaches 7/23 along a subsequence. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    7*n ≤ 23 * ∑ i ∈ Finset.range n, (if step^[i] 9 % 2 = 0 then 0 else 1)

lemma listed_seed : step^[32] 50 = 1 := by decide

lemma odd_lower {x : ℕ} (ha : ∀ n : ℕ, step^[n] x ≠ 1)
    (n : ℕ) (ho : step^[n] x % 2 ≠ 0) : 9 ≤ step^[n] x := by
  have ht (k : ℕ) : step^[k] (step^[n] x) ≠ 1 := by
    rw [← Function.iterate_add_apply]
    exact ha _
  by_contra! h
  have hc : step^[n] x = 1 ∨ step^[n] x = 3 ∨ step^[n] x = 5 ∨ step^[n] x = 7 := by omega
  rcases hc with h1 | h3 | h5 | h7
  · exact ha n h1
  · apply ht 18; rw [h3]; decide
  · apply ht 22; rw [h5]; decide
  · apply ht 16; rw [h7]; decide

lemma odd_gain (y : ℕ) (hy : 9 ≤ y) : (2^23+1) * y^7 ≤ 2^7 * (5*y-1)^7 := by
  have hx : 44*y ≤ 9*(5*y-1) := by omega
  have hpow := Nat.pow_le_pow_left hx 7
  rw [mul_pow, mul_pow] at hpow
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^7 by decide)
  calc
    _ = (9^7 * (2^23+1)) * y^7 := by ring
    _ ≤ (2^7 * 44^7) * y^7 := Nat.mul_le_mul_right _ (by decide)
    _ = 2^7 * (44^7 * y^7) := by ring
    _ ≤ 2^7 * (9^7 * (5*y-1)^7) := Nat.mul_le_mul_left _ hpow
    _ = _ := by ring

lemma growth (x : ℕ) (hx : 1 ≤ x) (ha : ∀ n : ℕ, step^[n] x ≠ 1) (n : ℕ) :
    (2^23+1)^(∑ i ∈ Finset.range n, (if step^[i] x % 2 = 0 then 0 else 1 : ℕ)) ≤
      2^(7*n) * (step^[n] x)^7 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_zero, one_mul, Function.iterate_zero_apply]
    exact Nat.one_le_pow _ _ hx
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add, pow_add, Function.iterate_succ_apply']
    by_cases h : step^[n] x % 2 = 0
    · rw [if_pos h, pow_zero, mul_one, step, if_pos h, mul_assoc, ← mul_pow,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
      exact ih
    · rw [if_neg h, pow_one, step, if_neg h, mul_assoc]
      exact (Nat.mul_le_mul_right _ ih).trans (by
        rw [mul_assoc, mul_comm ((step^[n] x)^7)]
        exact Nat.mul_le_mul_left _ (odd_gain _ (odd_lower ha n h)))

lemma gain (q m : ℕ) : q^m * (q+m) ≤ q * (q+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ q^m * (q+m) * (q+1) := by nlinarith [Nat.zero_le (q^m * m)]
      _ ≤ _ := by rw [← mul_assoc q ((q+1)^m)]; exact Nat.mul_le_mul_right _ ih


/-- A repeated state bounds the entire trajectory by its finite prefix. -/
lemma escape (f : ℕ → ℕ) (x : ℕ) (hu : ∀ b : ℕ, ∃ n : ℕ, b < f^[n] x) :
    Filter.Tendsto (fun n => f^[n] x) Filter.atTop Filter.atTop := by
  apply Function.Injective.nat_tendsto_atTop
  have nr (i j : ℕ) (hij : i < j) (he : f^[i] x = f^[j] x) : False := by
    let B := (Finset.range j).sup fun k => f^[k] x
    have bd (n : ℕ) : f^[n] x ≤ B := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases h : n < j
        · exact Finset.le_sup (f := fun k => f^[k] x) (Finset.mem_range.mpr h)
        have eq : f^[n] x = f^[n-j+i] x := by
          calc
            _ = f^[n-j+j] x := by rw [Nat.sub_add_cancel (by omega : j ≤ n)]
            _ = _ := by rw [Function.iterate_add_apply, ← he, Function.iterate_add_apply]
        rw [eq]
        exact ih _ (by omega)
    obtain ⟨n, hn⟩ := hu B
    exact (bd n).not_gt hn
  intro i j h
  exact le_antisymm (le_of_not_gt fun e => nr j i e h.symm) (le_of_not_gt fun e => nr i j e h)

/-- Quantitative version at a single cutoff. -/
lemma lower_at (x : ℕ) (hx : 1 ≤ x) (ha : ∀ n : ℕ, step^[n] x ≠ 1)
    (n m : ℕ) (hm : m = ∑ i ∈ Finset.range n, (if step^[i] x % 2 = 0 then 0 else 1 : ℕ))
    (hf : 7*n ≤ 23*m) : 2^23 + m ≤ 2^23 * (step^[n] x)^7 := by
  have hh : (2^23+1)^m ≤ 2^(7*n) * (step^[n] x)^7 := hm.symm ▸ growth x hx ha n
  have le : (2:ℕ)^(7*n) ≤ (2^23)^m := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hf
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2^23 : ℕ)^m from Nat.pow_pos (by decide))
  calc
    _ ≤ 2^23 * (2^23+1)^m := gain _ _
    _ ≤ 2^23 * ((2^23)^m * (step^[n] x)^7) :=
      Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_right _ le))
    _ = _ := by ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090691.main := by
  intro ha hf
  refine ⟨9, by decide, escape step 9 ?_⟩
  intro b
  obtain ⟨n, hn, h⟩ := hf (23 * (2^23 * b^7 + 1))
  have hl := lower_at 9 (by decide) ha n _ rfl h
  refine ⟨n, ?_⟩
  by_contra! hle
  have := Nat.mul_le_mul_left (2^23) (Nat.pow_le_pow_left hle 7)
  omega

end OMA.R_oeis_a090691_R1
