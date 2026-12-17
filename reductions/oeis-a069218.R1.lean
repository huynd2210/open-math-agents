import OMAStatements.S_oeis_a069218
import Mathlib

/-!
# Peak and divisor restrictions for the Collatz-Fibonacci orbit
Source: https://oeis.org/A069218
Credit: @huynd2210

For each adjacent pair x,y put M = x*y^2. The next pair y,z with
d*z = x+y satisfies d^2*M' = 4*M + y*(x-y)^2. The error is strictly
positive along this orbit. Consequently a returning word must have
product of divisors strictly greater than 2 to the power of its length.
We only have to test such returns at a maximum of a putative period.

The pair viewpoint and the coprimality invariant also appear in
@Draconna's desk notes. The restriction below uses a multiplicative
weight and does not enumerate short cycles.
-/

namespace OMA.R_oeis_a069218_R1
open OMA.S_oeis_a069218 Filter Finset

lemma sum_eq (s : ℕ) :
    (if 3 ∣ s then 3 else if 2 ∣ s then 2 else 1) * step s = s := by
  unfold step
  split_ifs with h g
  · exact Nat.mul_div_cancel' h
  · exact Nat.mul_div_cancel' g
  · exact one_mul _

lemma pair_data (n : ℕ) : 0 < a (n+1) ∧ 2 ≤ a (n+2) ∧
    4 ≤ a (n+2) + a (n+1) ∧ (a (n+1)).Coprime (a (n+2)) ∧
    a (n+1) < 3*a (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hx,hy,hs,hc,_⟩ := ih
    have hz : 2 ≤ a (n+3) ∧ a (n+2) < 3*a (n+3) := by
      rw [a, step]
      split_ifs <;> omega
    have hd : a (n+3) ∣ a (n+2) + a (n+1) := by
      rw [a]
      exact ⟨_, (sum_eq _).symm.trans (mul_comm _ _)⟩
    exact ⟨lt_of_lt_of_le (by decide : 0 < 2) hy, hz.1, show 4 ≤ a (n+3) + a (n+2) by omega, Nat.Coprime.of_dvd_right hd
      (Nat.coprime_self_add_right.mpr hc.symm), hz.2⟩

lemma mass_step (n : ℕ) :
    4*(a (n+1)*a (n+2)^2) <
      (if 3 ∣ a (n+2)+a (n+1) then 3 else
        if 2 ∣ a (n+2)+a (n+1) then 2 else 1)^2 * (a (n+2)*a (n+3)^2) := by
  obtain ⟨_,hy,_,hc,_⟩ := pair_data n
  have hn : a (n+1) ≠ a (n+2) := by
    intro he
    rw [he, Nat.Coprime, Nat.gcd_self] at hc
    omega
  have h : 4*a (n+1)*a (n+2) < (a (n+2)+a (n+1))^2 := by
    have q : 0 < ((a (n+1) : ℤ) - a (n+2))^2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hn))
    zify
    nlinarith
  rw [show a (n+3) = step (a (n+2)+a (n+1)) by rw [a], mul_left_comm _ (a (n+2)), ← mul_pow, sum_eq]
  convert Nat.mul_lt_mul_of_pos_left h (show 0 < a (n+2) by omega) using 1
  ring

lemma heavy (i k : ℕ) (hk : 0 < k)
    (hx : a (i+k+1) = a (i+1)) (hy : a (i+k+2) = a (i+2)) :
    2^k < ∏ j ∈ range k, (if 3 ∣ a (i+j+2)+a (i+j+1) then 3 else
      if 2 ∣ a (i+j+2)+a (i+j+1) then 2 else 1) := by
  let M := fun u => a (u+1)*a (u+2)^2
  let D := fun j => if 3 ∣ a (i+j+2)+a (i+j+1) then 3 else
      if 2 ∣ a (i+j+2)+a (i+j+1) then 2 else 1
  have bound (r : ℕ) :
      4^(r+1)*M i < (∏ j ∈ range (r+1), D j)^2*M (i+(r+1)) := by
    induction r with
    | zero => simpa [M,D] using mass_step i
    | succ r ih =>
      have h : 4*M (i+(r+1)) < (D (r+1))^2*M (i+(r+1)+1) := mass_step _
      rw [prod_range_succ, mul_pow, mul_assoc, ← Nat.add_assoc, pow_succ' 4 (r+1), mul_assoc]
      calc
        _ < 4*((∏ j ∈ range (r+1), D j)^2*M (i+(r+1))) :=
          Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = (∏ j ∈ range (r+1), D j)^2 * (4*M (i+(r+1))) := mul_left_comm _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ h.le
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have H := bound r
  have E : M (i+(r+1)) = M i := by unfold M; rw [hx,hy]
  rw [E, show 4^(r+1) = (2^(r+1))^2 by rw [← pow_mul, mul_comm (r+1), pow_mul]; rfl] at H
  exact lt_of_not_ge (fun h => H.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)))

lemma escape_of_injective (h : Function.Injective (fun i => (a (i+1),a (i+2)))) :
    Tendsto a atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply tendsto_atTop.2
  intro b
  let S := (Set.Iic (3*b)) ×ˢ (Set.Iic b)
  have hf : S.Finite := (Set.finite_Iic _).prod (Set.finite_Iic _)
  have ht := hf.preimage (h.injOn)
  obtain ⟨N,hN⟩ := ht.bddAbove
  filter_upwards [eventually_ge_atTop (N+1)] with i hi
  by_contra! hsmall
  have hp := (pair_data i).2.2.2.2
  have hb : i ≤ N := hN (show (a (i+1),a (i+2)) ∈ S from
    ⟨show a (i+1) ≤ 3*b by omega,show a (i+2) ≤ b by omega⟩)
  omega

lemma repeats {i k : ℕ} (hx : a (i+k+1) = a (i+1)) (hy : a (i+k+2) = a (i+2)) :
    ∀ n : ℕ, i+1 ≤ n → a (n+k) = a n := by
  have both (t : ℕ) :
      a (i+k+t+1) = a (i+t+1) ∧ a (i+k+t+2) = a (i+t+2) := by
    induction t with
    | zero => exact ⟨hx,hy⟩
    | succ t ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc i t]
      refine ⟨ih.2, ?_⟩
      change a (i+k+t+3) = a (i+t+3)
      rw [a, show a (i+t+3) = step (a (i+t+2)+a (i+t+1)) by rw [a], ih.1, ih.2]
  intro n hn
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  rw [show n+k = i+k+t+1 by omega, show n = i+t+1 by omega]
  exact (both t).1

lemma period_max {i k : ℕ} (hk : 0 < k)
    (h : ∀ n : ℕ, i+1 ≤ n → a (n+k) = a n) :
    ∃ m : ℕ, i+1 ≤ m ∧ ∀ j : ℕ, i+1 ≤ j → a j ≤ a (m+2) := by
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (range k)
    (fun s => a (i+1+s)) ⟨0,mem_range.mpr hk⟩
  let m := i+1+r+k+k-2
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  have hm : a (m+2) = a (i+1+r) := by
    rw [show m+2 = i+1+r+k+k by dsimp [m]; omega, h _ (by omega), h _ (by omega)]
  intro j hj
  rw [hm]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj' : j < i+1+k
    · have h' := hmax (j-(i+1)) (mem_range.mpr (by omega))
      rwa [Nat.add_sub_of_le hj] at h'
    · have e := h (j-k) (by omega)
      rw [Nat.sub_add_cancel (by omega : k ≤ j)] at e
      rw [e]
      exact ih (j-k) (by omega) (by omega)

/-- No return at a period maximum followed by halving. -/
def H1 : Prop := ∀ m k : ℕ, 0 < m → 0 < k →
    a (m+1) < a (m+2) → a (m+2) = a (m+1) + a m →
    ¬ 2 ∣ a (m+2) → ¬ 3 ∣ a (m+2) →
    2 * a (m+3) = a (m+2) + a (m+1) →
    (∀ j : ℕ, m ≤ j → j ≤ m+k+2 → a j ≤ a (m+2)) →
    2^k < (∏ j ∈ range k, (if 3 ∣ a (m+j+2)+a (m+j+1) then 3 else
      if 2 ∣ a (m+j+2)+a (m+j+1) then 2 else 1)) →
    a (m+k+1) = a (m+1) → a (m+k+2) ≠ a (m+2)

/-- No return at a period maximum followed by division by three. -/
def H2 : Prop := ∀ m k : ℕ, 0 < m → 0 < k →
    a (m+1) < a (m+2) → a (m+2) = a (m+1) + a m →
    ¬ 2 ∣ a (m+2) → ¬ 3 ∣ a (m+2) →
    3 * a (m+3) = a (m+2) + a (m+1) →
    (∀ j : ℕ, m ≤ j → j ≤ m+k+2 → a j ≤ a (m+2)) →
    2^k < (∏ j ∈ range k, (if 3 ∣ a (m+j+2)+a (m+j+1) then 3 else
      if 2 ∣ a (m+j+2)+a (m+j+1) then 2 else 1)) →
    a (m+k+1) = a (m+1) → a (m+k+2) ≠ a (m+2)

lemma no_return (h₁ : H1) (h₂ : H2) (i k : ℕ) (hk : 0 < k)
    (hx : a (i+k+1) = a (i+1)) (hy : a (i+k+2) = a (i+2)) : False := by
  have hp := repeats hx hy
  obtain ⟨m, hm, hmax⟩ := period_max hk hp
  have hprev := hmax m hm
  have hbefore := hmax (m+1) (by omega)
  have hafter := hmax (m+3) (by omega)
  obtain ⟨hpos,hy2,_,hc,_⟩ := pair_data m
  have hlt : a (m+1) < a (m+2) := by
    refine lt_of_le_of_ne hbefore ?_
    intro e
    rw [e, Nat.Coprime, Nat.gcd_self] at hc
    omega
  have hrec : a (m+2) = step (a (m+1) + a m) := by
    cases m with
    | zero => omega
    | succ t => exact show a (t+3) = _ by rw [a]
  have pre : a (m+2) = a (m+1)+a m ∧ ¬ 2 ∣ a (m+2) ∧ ¬ 3 ∣ a (m+2) := by
    unfold step at hrec
    split_ifs at hrec <;> omega
  have post : 2*a (m+3) = a (m+2)+a (m+1) ∨ 3*a (m+3) = a (m+2)+a (m+1) := by
    have e : a (m+3) = step (a (m+2)+a (m+1)) := by rw [a]
    unfold step at e
    split_ifs at e <;> omega
  have rx : a (m+k+1) = a (m+1) := by
    rw [show m+k+1 = m+1+k by omega]; exact hp _ (by omega)
  have ry : a (m+k+2) = a (m+2) := by
    rw [show m+k+2 = m+2+k by omega]; exact hp _ (by omega)
  have hw := heavy m k hk rx ry
  have hmax' : ∀ j : ℕ, m ≤ j → j ≤ m+k+2 → a j ≤ a (m+2) :=
    fun j hj _ => hmax j (hm.trans hj)
  rcases post with he|he
  · exact h₁ m k (by omega) hk hlt pre.1 pre.2.1 pre.2.2 he hmax' hw rx ry
  · exact h₂ m k (by omega) hk hlt pre.1 pre.2.1 pre.2.2 he hmax' hw rx ry

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069218.main := by
  intro h₁ h₂
  apply escape_of_injective
  intro i j he
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
    exact (no_return h₁ h₂ i k (by omega) hx.symm hy.symm).elim
  · exact h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
    exact (no_return h₁ h₂ j k (by omega) hx hy).elim

/-- A sufficient frequency test. Arbitrarily late prefixes with
product of divisors at most 2^n suffice, even without any exponential
margin. This need not hold on every prefix. -/
theorem of_light_prefixes (h : ∀ B : ℕ, ∃ n ≥ B,
    (∏ j ∈ range n, (if 3 ∣ a (j+2)+a (j+1) then 3 else
      if 2 ∣ a (j+2)+a (j+1) then 2 else 1)) ≤ 2^n) :
    Tendsto a atTop atTop := by
  let M := fun u => a (u+1)*a (u+2)^2
  let D := fun j => if 3 ∣ a (j+2)+a (j+1) then 3 else
      if 2 ∣ a (j+2)+a (j+1) then 2 else 1
  let P := fun n => (∏ j ∈ range n, D j)^2
  let W := fun n => P n * M n
  have grow (n : ℕ) : 4*W n + P n ≤ W (n+1) := by
    have e : P (n+1) = P n * D n ^ 2 := by simp only [P,prod_range_succ,mul_pow]
    have hstep : 4*M n + 1 ≤ D n ^ 2 * M (n+1) := mass_step n
    unfold W
    rw [e, mul_assoc (P n)]
    convert Nat.mul_le_mul_left (P n) hstep using 1
    ring
  have lower (n : ℕ) : 4^n ≤ W n := by
    induction n with
    | zero => simp [W,P,M,a]
    | succ n ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 4 ih).trans ((Nat.le_add_right _ _).trans (grow n))
  have unbounded (C : ℕ) (hc : ∀ n : ℕ, M n ≤ C) : False := by
    have up (n : ℕ) : W n ≤ C * P n := by
      rw [mul_comm C]; exact Nat.mul_le_mul_left _ (hc n)
    have rate (n : ℕ) : n*4^n ≤ 4*C*W n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have e := (lower n).trans (up n)
        calc
          _ = 4*(n*4^n)+4*4^n := by rw [pow_succ]; ring
          _ ≤ 4*(4*C*W n)+4*(C*P n) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ e)
          _ = 4*C*(4*W n + P n) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (grow n)
    obtain ⟨n,hn,hs⟩ := h (4*C*C+1)
    have hP : P n ≤ 4^n := by
      have hh := Nat.pow_le_pow_left hs 2
      rw [← pow_mul, mul_comm n, pow_mul] at hh
      exact hh
    have e := (rate n).trans (Nat.mul_le_mul_left (4*C)
      ((up n).trans (Nat.mul_le_mul_left C hP)))
    rw [← mul_assoc] at e
    exact (Nat.mul_lt_mul_of_pos_right hn (pow_pos (by decide : 0 < 4) n)).not_ge e
  have no (i k : ℕ) (hk : 0 < k)
      (hx : a (i+k+1) = a (i+1)) (hy : a (i+k+2) = a (i+2)) : False := by
    obtain ⟨m,_,hm⟩ := period_max hk (repeats hx hy)
    obtain ⟨r,_,hr⟩ := Finset.exists_max_image (range (i+1)) a ⟨0,mem_range.mpr (by omega)⟩
    let B := max (a r) (a (m+2))
    have hb (j : ℕ) : a j ≤ B := by
      by_cases hj : i+1 ≤ j
      · exact le_max_of_le_right (hm _ hj)
      · exact le_max_of_le_left (hr _ (mem_range.mpr (by omega)))
    exact unbounded (B*B^2) (fun n => Nat.mul_le_mul (hb _) (Nat.pow_le_pow_left (hb _) _))
  apply escape_of_injective
  intro i j he
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  rcases lt_trichotomy i j with ht|ht|ht
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht.le
    exact (no i k (by omega) hx.symm hy.symm).elim
  · exact ht
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht.le
    exact (no j k (by omega) hx hy).elim

end OMA.R_oeis_a069218_R1
