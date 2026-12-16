import OMAReductions.R_oeis_a258037_R1
import Mathlib

/-!
# Weighted bounds and a local test for gaps between positive prime differences
Source: https://oeis.org/A258037
Credit: @huynd2210

For each a > 0 we find a selected index in (a,6a+1]. The point of the
factor six is that (3*2)^6 > 9*4^6. Positive-order differences at zero
are odd, so a stretch of nonpositive differences gives a gain of one
over the trivial bound zero. Propagating that gain through the difference
table gives a contradiction to positivity of the prime at the far end.
-/

namespace OMA.R_oeis_a258037_R1_H2_R1
open Finset OMA.S_oeis_a258037

private lemma nth_prime_le_pow (i : ℕ) : Nat.nth Nat.Prime i ≤ 2 * 2^i := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    obtain ⟨p, hp, hlt, hle⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime i)
        (Nat.prime_nth_prime i).ne_zero
    have hnext : Nat.nth Nat.Prime (i + 1) ≤ p := by
      by_contra! h
      exact (not_le_of_gt hlt) (Nat.le_nth_of_lt_nth_succ h hp)
    calc
      Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := hnext.trans hle
      _ ≤ 2 * (2 * 2^i) := Nat.mul_le_mul_left 2 ih
      _ = 2 * 2^(i + 1) := by rw [pow_succ]; ring

lemma dif_bound (n i : ℕ) :
    |(fwdDiff 1)^[n] (fun j : ℕ => (Nat.nth Nat.Prime j : ℤ)) i| ≤
      2 * 2^i * 3^n := by
  induction n generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, mul_one, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast nth_prime_le_pow i
  | succ n ih =>
    rw [Function.iterate_succ_apply', fwdDiff]
    let a := (fwdDiff 1)^[n] (fun j : ℕ => (Nat.nth Nat.Prime j : ℤ)) (i + 1)
    let b := (fwdDiff 1)^[n] (fun j : ℕ => (Nat.nth Nat.Prime j : ℤ)) i
    calc
      |a - b| ≤ |a| + |b| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
      _ ≤ 2 * 2^(i + 1) * 3^n + 2 * 2^i * 3^n := add_le_add (ih (i + 1)) (ih i)
      _ = 2 * 2^i * 3^(n + 1) := by rw [pow_succ 2, pow_succ 3]; ring

lemma dif_nonzero (n : ℕ) (hn : 0 < n) :
    (fwdDiff 1)^[n] (fun j : ℕ => (Nat.nth Nat.Prime j : ℤ)) 0 ≠ 0 := by
  let f : ℕ → ℤ := fun j => Nat.nth Nat.Prime j
  have hodd (i : ℕ) (hi : 0 < i) : f i % 2 = 1 := by
    have hlow := Nat.add_two_le_nth_prime i
    have h := (Nat.prime_nth_prime i).mod_two_eq_one_iff_ne_two.mpr (by omega)
    dsimp [f]
    exact_mod_cast h
  have hzero : f 0 = 2 := by simp [f, Nat.nth_prime_zero_eq_two]
  have hpar (k : ℕ) :
      ((fwdDiff 1)^[k + 1] f 0) % 2 = 1 ∧
        ∀ i : ℕ, 0 < i → ((fwdDiff 1)^[k + 1] f i) % 2 = 0 := by
    induction k with
    | zero =>
      simp only [Nat.zero_add, Function.iterate_one, fwdDiff]
      constructor
      · have ho := hodd 1 (by decide)
        omega
      · intro i hi
        have ha := hodd (i + 1) (by omega)
        have hb := hodd i hi
        omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [fwdDiff]
      constructor
      · have ha := ih.2 1 (by decide)
        have hb := ih.1
        change ((fwdDiff 1)^[k+1] f 1 - (fwdDiff 1)^[k+1] f 0) % 2 = 1
        omega
      · intro i hi
        have ha := ih.2 (i + 1) (by omega)
        have hb := ih.2 i hi
        omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hp := (hpar k).1
  change (fwdDiff 1)^[k + 1] f 0 ≠ 0
  omega


lemma at_origin (n : ℕ) :
    primeDifference (n+1) =
      (fwdDiff 1)^[n] (fun j : ℕ => (Nat.nth Nat.Prime j : ℤ)) 0 := by
  rw [primeDifference, fwdDiff_iter_eq_sum_shift, ← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hil : i ≤ n := by simpa using hi
  simp only [Nat.add_sub_cancel, show n+1-(n-i)-1 = i by omega,
    Nat.choose_symm hil, nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Nat.cast_id, Int.cast_id]
  ring

/-- At each step to the right an entry is the sum of two entries
in the preceding column. The added 2^i obeys this same rule. -/
lemma transport (f : ℕ → ℤ) (N : ℕ) (B : ℤ)
    (initial : ∀ n ≤ N, (3 : ℤ)^n * ((fwdDiff 1)^[n] f 0 + 1) ≤ B)
    (i n : ℕ) (h : i+n ≤ N) :
    (3 : ℤ)^(i+n) * ((fwdDiff 1)^[n] f i + 2^i) ≤ 4^i * B := by
  induction i generalizing n with
  | zero => simpa using initial n (by omega)
  | succ i ih =>
    have h1 := ih n (by omega)
    have h2 := ih (n+1) (by omega)
    rw [Function.iterate_succ_apply', fwdDiff, ← Nat.add_assoc, pow_succ] at h2
    rw [show i+1+n = i+n+1 by omega, pow_succ, pow_succ, pow_succ]
    linear_combination 3*h1 + h2

theorem positive_near (a : ℕ) (ha : 0 < a) :
    ∃ k : ℕ, a < k ∧ k ≤ 6*a+1 ∧ inA258037 k := by
  let f : ℕ → ℤ := fun i => Nat.nth Nat.Prime i
  by_contra absent
  have init (n : ℕ) (hn : n ≤ 6*a) :
      (3 : ℤ)^n * ((fwdDiff 1)^[n] f 0 + 1) ≤ 9^a := by
    by_cases h : n < a
    · have hbd : (fwdDiff 1)^[n] f 0 ≤ 2*(3:ℤ)^n := by
        simpa [f] using (le_abs_self _).trans (dif_bound n 0)
      have hp : (1:ℤ) ≤ 3^n := one_le_pow₀ (by decide)
      calc
        _ ≤ (3:ℤ)^n * (3 * 3^n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 9^(n+1) := by
          rw [pow_succ, show (9:ℤ) = 3*3 by decide, mul_pow]
          nlinarith
        _ ≤ 9^a := pow_le_pow_right₀ (by decide) h
    · have neg : (fwdDiff 1)^[n] f 0 < 0 := by
        refine lt_of_le_of_ne (le_of_not_gt ?_) (dif_nonzero n (by omega))
        intro pos
        exact absent ⟨n+1,by omega,by omega,by omega,by rw [at_origin]; exact pos⟩
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)).trans (by positivity)
  have ht := transport f (6*a) (9^a) init (6*a) 0 (by omega)
  rw [Nat.add_zero, Function.iterate_zero_apply] at ht
  have hf : 0 ≤ f (6*a) := by unfold f; positivity
  have lo : (3:ℤ)^(6*a)*2^(6*a) ≤ 4^(6*a)*9^a :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ht
  rw [← mul_pow, pow_mul, pow_mul, ← mul_pow] at lo
  exact (pow_lt_pow_left₀ (by norm_num : (4:ℤ)^6 * 9 < (3*2)^6)
    (by norm_num) ha.ne').not_ge lo



/-- Bertrand started at the fourth prime leaves a fixed margin below 2^i. -/
private lemma margin (i : ℕ) (hi : 3 ≤ i) :
    8 * Nat.nth Nat.Prime i ≤ 7 * 2^i := by
  induction i, hi using Nat.le_induction with
  | base => rw [Nat.nth_prime_three_eq_seven]; decide
  | succ i _ ih =>
    obtain ⟨p,hp,hlt,hle⟩ :=
      Nat.exists_prime_lt_and_le_two_mul _ (Nat.prime_nth_prime i).ne_zero
    have hnext : Nat.nth Nat.Prime (i+1) ≤ p := by
      by_contra! h
      exact (not_le_of_gt hlt) (Nat.le_nth_of_lt_nth_succ h hp)
    rw [pow_succ]
    omega

/-- A companion bound in the opposite direction. Thus the signs keep
changing, and neither sign can disappear for an arbitrarily large ratio of indices. -/
theorem negative_near (a : ℕ) (ha : 0 < a) :
    ∃ k : ℕ, a < k ∧ k ≤ 6*a+7 ∧ primeDifference k < 0 := by
  let f : ℕ → ℤ := fun i => Nat.nth Nat.Prime i
  have negation (n i : ℕ) : (fwdDiff 1)^[n] (-f) i = -((fwdDiff 1)^[n] f i) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
        ih (i+1), ih i]
      ring
  by_contra absent
  let N := 6*a+6
  have init (n : ℕ) (hn : n ≤ N) :
      (3 : ℤ)^n * ((fwdDiff 1)^[n] (-f) 0 + 1) ≤ 9^a := by
    rw [negation]
    by_cases h : n < a
    · have hbd : -((fwdDiff 1)^[n] f 0) ≤ 2*(3:ℤ)^n := by
        simpa [f] using (neg_le_abs _).trans (dif_bound n 0)
      have hp : (1:ℤ) ≤ 3^n := one_le_pow₀ (by decide)
      calc
        _ ≤ (3:ℤ)^n * (3 * 3^n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 9^(n+1) := by
          rw [pow_succ, show (9:ℤ) = 3*3 by decide, mul_pow]
          nlinarith
        _ ≤ 9^a := pow_le_pow_right₀ (by decide) h
    · have pos : 0 < (fwdDiff 1)^[n] f 0 := by
        refine lt_of_le_of_ne (le_of_not_gt ?_) (dif_nonzero n (by omega)).symm
        intro neg
        exact absent ⟨n+1,by omega,by omega,by rw [at_origin]; exact neg⟩
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)).trans (by positivity)
  have ht := transport (-f) N (9^a) init N 0 (by omega)
  rw [Nat.add_zero, Function.iterate_zero_apply, Pi.neg_apply] at ht
  have hf : 8*f N ≤ 7*(2:ℤ)^N := by
    dsimp [f]
    exact_mod_cast margin N (by omega)
  have lo : (3:ℤ)^N*2^N ≤ 8*(4^N*9^a) := by
    have ht' := mul_le_mul_of_nonneg_left hf (show 0 ≤ (3:ℤ)^N by positivity)
    linarith
  have strict : (4^6*9:ℤ)^a < (6^6:ℤ)^a :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) ha.ne'
  rw [← mul_pow, show (3:ℤ)*2 = 6 by decide, show N = 6*a+6 by rfl,
    pow_add, pow_add, pow_mul, pow_mul] at lo
  rw [mul_pow] at strict
  have hpos : 0 ≤ (6^6:ℤ)^a := by positivity
  linarith



theorem gap_bound {a b : ℕ} (h : consecutiveTerms a b) : b ≤ 6*a+1 := by
  obtain ⟨k,hk,hb,hs⟩ := positive_near a h.1.1
  by_contra! hbig
  exact h.2.2.2 k hk (by omega) hs

/-- Equality of order, varying starting point: the two succeeding
orders at zero are the slope and the second difference of these cells. -/
lemma next_two (n : ℕ) :
    let d := (fwdDiff 1)^[n] (fun j : ℕ => (Nat.nth Nat.Prime j : ℤ))
    primeDifference (n+2) = d 1 - d 0 ∧
    primeDifference (n+3) = d 2 - 2*d 1 + d 0 := by
  intro d
  rw [at_origin (n+1), at_origin (n+2), Function.iterate_succ_apply' _ (n+1),
    Function.iterate_succ_apply' _ n]
  change d 1 - d 0 = d 1 - d 0 ∧ d 2 - d 1 - (d 1 - d 0) = d 2 - 2*d 1 + d 0
  exact ⟨rfl, by ring⟩

/-- No three unselected positions in a row past the initial window.
For the converse we need existence of a later term, proved quantitatively above. -/
lemma windows_iff : OMA.R_oeis_a258037_R1.H2 ↔
    ∀ n : ℕ, 57 ≤ n → 0 < primeDifference (n+1) ∨
      0 < primeDifference (n+2) ∨ 0 < primeDifference (n+3) := by
  classical
  constructor
  · intro gaps n hn
    by_contra! bad
    have hex : ∃ k, n < k ∧ inA258037 k := by
      obtain ⟨k,hk,_,ha⟩ := positive_near n (by omega)
      exact ⟨k,hk,ha⟩
    let b := Nat.find hex
    have hb : n < b ∧ inA258037 b := Nat.find_spec hex
    have far : n+3 < b := by
      have hpos := hb.2.2
      by_contra! close
      rcases show b = n+1 ∨ b = n+2 ∨ b = n+3 by omega with h|h|h <;> rw [h] at hpos <;> omega
    let s := (range (n+1)).filter inA258037
    have hne : s.Nonempty := by
      refine ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl,?_⟩⟩
      rw [at_origin 0]
      simp [Nat.nth_prime_zero_eq_two]
    let a := s.max' hne
    obtain ⟨ha,hsel⟩ := mem_filter.mp (show a ∈ s from max'_mem s hne)
    have hle := mem_range.mp ha
    have hc : consecutiveTerms a b := by
      refine ⟨hsel,hb.2,by omega,?_⟩
      intro k hak hkb hgood
      by_cases hkn : k ≤ n
      · exact hak.not_ge (le_max' s k (mem_filter.mpr ⟨mem_range.mpr (by omega),hgood⟩))
      · exact Nat.find_min hex hkb ⟨by omega,hgood⟩
    have := gaps a b hc (by omega)
    omega
  · intro win a b h hb
    obtain ⟨_,_,hab,hgap⟩ := h
    by_contra! bad
    rcases win (b-4) (by omega) with h|h|h
    · exact hgap (b-4+1) (by omega) (by omega) ⟨by omega,h⟩
    · exact hgap (b-4+2) (by omega) (by omega) ⟨by omega,h⟩
    · exact hgap (b-4+3) (by omega) (by omega) ⟨by omega,h⟩



/-- The first drop is no larger than the magnitude of the initial value. -/
def H1 : Prop :=
  ∀ n : ℕ, 57 ≤ n →
    let d := (fwdDiff 1)^[n] (fun j : ℕ => (Nat.nth Nat.Prime j : ℤ))
    d 0 < 0 → d 1 < d 0 → 2*d 0 ≤ d 1 → 2*d 1 < d 2 + d 0

/-- The first drop is larger than the magnitude of the initial value. -/
def H2 : Prop :=
  ∀ n : ℕ, 57 ≤ n →
    let d := (fwdDiff 1)^[n] (fun j : ℕ => (Nat.nth Nat.Prime j : ℤ))
    d 0 < 0 → d 1 < 2*d 0 → 2*d 1 < d 2 + d 0

theorem main : H1 → H2 → OMA.R_oeis_a258037_R1.H2 := by
  intro small large
  apply windows_iff.mpr
  intro n hn
  obtain ⟨e1,e2⟩ := next_two n
  rw [at_origin n,e1,e2]
  have z := dif_nonzero n (by omega)
  have z' := dif_nonzero (n+1) (by omega)
  rw [← at_origin, e1] at z'
  have hs := small n hn
  have hl := large n hn
  dsimp only at hs hl
  omega

theorem necessary : OMA.R_oeis_a258037_R1.H2 → H1 ∧ H2 := by
  intro h
  constructor <;> intro n hn <;> have hw := windows_iff.mp h n hn <;>
    obtain ⟨e1,e2⟩ := next_two n <;> rw [at_origin n,e1,e2] at hw <;>
    dsimp only <;> omega


end OMA.R_oeis_a258037_R1_H2_R1
