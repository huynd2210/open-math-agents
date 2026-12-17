import OMAStatements.S_oeis_a093492
import Mathlib

/-!
# Divisor symmetry from congruences and high moments
Source: https://oeis.org/A093492
Credit: @huynd2210

For each width K, take centers n = ((2K)!)² t. The residual forms n/r ± 1
have no prime divisor ≤ 2K, and any two are coprime. We restrict to
squarefree values so their divisor counts are determined by ω, the number
of distinct prime factors.

H1 asks only for congruences between ω values on a sieved set. H2 is an
unrestricted moment estimate on the differences, with no congruences or
squarefree conditions. With X = 2^(2^m) the modulus m is on the scale of
log log X. We use a high moment so that even one nonzero multiple of m
at every candidate would exceed the allowed total. Both estimates remain
hypotheses.
-/

namespace OMA.R_oeis_a093492_R1

open OMA.S_oeis_a093492 Finset

/-- A lower bound along a subsequence for squarefree modular collisions. -/
def H1 : Prop :=
  ∀ K : ℕ, 0 < K → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    let X : ℕ := 2 ^ (2 ^ m)
    let u := fun t r : ℕ => (2*K).factorial ^ 2 * t / r
    X < m ^ K * ((Icc 1 X).filter fun t =>
      ∀ r ∈ Icc 1 K, Squarefree (u t r - 1) ∧ Squarefree (u t r + 1) ∧
        m ∣ Nat.dist (u t r - 1).primeFactors.card (u t r + 1).primeFactors.card).card

/-- A moment estimate averaged over the entire interval, without a sieve. -/
def H2 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    let X : ℕ := 2 ^ (2 ^ m)
    let u := fun t r : ℕ => (2*K).factorial ^ 2 * t / r
    (∑ t ∈ Icc 1 X, ∑ r ∈ Icc 1 K,
      Nat.dist (u t r - 1).primeFactors.card (u t r + 1).primeFactors.card ^ (4*K)) ≤
      X * m ^ (3*K)

theorem extract {X m K : ℕ} (hm : 0 < m) (S : Finset ℕ) (D : ℕ → ℕ → ℕ)
    (hs : S ⊆ Icc 1 X) (hsize : X < m ^ K * S.card)
    (hd : ∀ t ∈ S, ∀ r ∈ Icc 1 K, m ∣ D t r)
    (hbound : (∑ t ∈ Icc 1 X, ∑ r ∈ Icc 1 K, D t r ^ (4*K)) ≤ X * m ^ (3*K)) :
    ∃ t ∈ S, ∀ r ∈ Icc 1 K, D t r = 0 := by
  by_contra! h
  apply (Nat.not_lt_of_ge hbound)
  calc
    X * m ^ (3*K) < m ^ K * S.card * m ^ (3*K) :=
      Nat.mul_lt_mul_of_pos_right hsize (pow_pos hm _)
    _ = ∑ _t ∈ S, m ^ (4*K) := by
      rw [sum_const, smul_eq_mul, show 4*K = K + 3*K by omega, pow_add]
      ring
    _ ≤ ∑ t ∈ S, ∑ r ∈ Icc 1 K, D t r ^ (4*K) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨r, hr, hne⟩ := h t ht
      exact (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
        (hd t ht r hr)) _).trans (single_le_sum (f := fun i => D t i ^ (4*K))
          (fun _ _ => Nat.zero_le _) hr)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

theorem tau_sqfree {a : ℕ} (ha : Squarefree a) :
    a.divisors.card = 2 ^ a.primeFactors.card := by
  rw [Nat.card_divisors ha.ne_zero]
  calc
    _ = ∏ _p ∈ a.primeFactors, (2 : ℕ) := by
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_eq_one_of_squarefree ha (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := prod_const _

/-- Every residual factor avoids every divisor up to 2K. -/
theorem rough {K t n r : ℕ} (ht : 0 < t) (hn : n = (2*K).factorial ^ 2 * t)
    (hr : 0 < r) (hrK : r ≤ K) :
    r ∣ n ∧ r ≤ n ∧ ∀ d : ℕ, 0 < d → d ≤ 2*K →
      d.Coprime (n/r - 1) ∧ d.Coprime (n/r + 1) := by
  have hrF := Nat.dvd_factorial hr (show r ≤ 2*K by omega)
  have hrn : r ∣ n := by
    rw [hn, sq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrF _) _
  have hnpos : 0 < n := by
    rw [hn]
    exact Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) ht
  have hrle := Nat.le_of_dvd hnpos hrn
  refine ⟨hrn, hrle, fun d hd hdk => ?_⟩
  have hdq : d ∣ n / r := by
    rw [Nat.dvd_div_iff_mul_dvd hrn, hn, sq]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul hrF (Nat.dvd_factorial hd hdk)) _
  have hq : 1 ≤ n / r := Nat.div_pos hrle hr
  exact ⟨Nat.Coprime.of_dvd_left hdq ((Nat.coprime_self_sub_right hq).mpr (by simp)),
    Nat.Coprime.of_dvd_left hdq (Nat.coprime_self_add_right.mpr (by simp))⟩

/-- Two distinct shifted integers have coprime residual factors, since
their difference is small. This applies to either choice of signs. -/
theorem separated {K t n r a s b : ℕ}
    (ht : 0 < t) (hn : n = (2*K).factorial ^ 2 * t)
    (hr : 0 < r) (hrK : r ≤ K) (ha : a = n/r - 1 ∨ a = n/r + 1)
    (hs : 0 < s) (hsK : s ≤ K) (hb : b = n/s - 1 ∨ b = n/s + 1)
    (hlt : r*a < s*b) : a.Coprime b := by
  obtain ⟨hrn, _, hrough⟩ := rough ht hn hr hrK
  obtain ⟨hsn, _, _⟩ := rough ht hn hs hsK
  have lower : n - r ≤ r*a := by
    rcases ha with e|e
    · rw [e, Nat.mul_sub, Nat.mul_div_cancel' hrn, mul_one]
    · rw [e, Nat.mul_add, Nat.mul_div_cancel' hrn]; omega
  have upper : s*b ≤ n + s := by
    rcases hb with e|e
    · rw [e, Nat.mul_sub, Nat.mul_div_cancel' hsn]; omega
    · rw [e, Nat.mul_add, Nat.mul_div_cancel' hsn, mul_one]
  have hc : (s*b - r*a).Coprime a := by
    have h := hrough (s*b - r*a) (by omega) (by omega)
    rcases ha with e|e
    · subst a; exact h.1
    · subst a; exact h.2
  have hd : a.gcd b ∣ s*b - r*a := Nat.dvd_sub
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.gcd_dvd_left _ _))

theorem tied {K t n r : ℕ} (ht : 0 < t) (hn : n = (2*K).factorial ^ 2 * t)
    (hr : 0 < r) (hrK : r ≤ K) (ha : Squarefree (n/r - 1))
    (hb : Squarefree (n/r + 1))
    (he : (n/r - 1).primeFactors.card = (n/r + 1).primeFactors.card) :
    (n-r).divisors.card = (n+r).divisors.card := by
  obtain ⟨hrn, _, h⟩ := rough ht hn hr hrK
  obtain ⟨hc, hd⟩ := h r hr (by omega)
  rw [show n-r = r * (n/r - 1) by rw [Nat.mul_sub, Nat.mul_div_cancel' hrn, mul_one],
    show n+r = r * (n/r + 1) by rw [Nat.mul_add, Nat.mul_div_cancel' hrn, mul_one],
    hc.card_divisors_mul, hd.card_divisors_mul, tau_sqfree ha, tau_sqfree hb, he]

theorem pin {n K : ℕ} (hK : K < n)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ K → (n-r).divisors.card = (n+r).divisors.card) :
    ∃ k : ℕ, K ≤ k ∧ HasDivisorSymmetry n k := by
  let S := (range n).filter fun k =>
    ∀ r : ℕ, 1 ≤ r → r ≤ k → (n-r).divisors.card = (n+r).divisors.card
  have hk : K ∈ S := mem_filter.mpr ⟨mem_range.mpr hK, h⟩
  have hs : S.Nonempty := ⟨K, hk⟩
  let k := S.max' hs
  obtain ⟨hkn, hm⟩ := mem_filter.mp (show k ∈ S from S.max'_mem hs)
  have hl := mem_range.mp hkn
  refine ⟨k, le_max' S K hk, hl, hm, ?_⟩
  by_cases e : k+1 = n
  · exact Or.inl e
  right
  intro he
  have hx : k+1 ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), fun r hr hrk => ?_⟩
    rcases Nat.eq_or_lt_of_le hrk with rfl|hle
    · exact he
    · exact hm r hr (by omega)
  exact (Nat.not_succ_le_self k) (le_max' S _ hx)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a093492.main := by
  intro hits moments B
  let K := B + 1
  have hK : 0 < K := Nat.succ_pos B
  obtain ⟨N, hN⟩ := moments K hK
  obtain ⟨m, hm, hsize⟩ := hits K hK (N+1)
  let X : ℕ := 2 ^ (2 ^ m)
  let u := fun t r : ℕ => (2*K).factorial ^ 2 * t / r
  let D := fun t r : ℕ =>
    Nat.dist (u t r - 1).primeFactors.card (u t r + 1).primeFactors.card
  let S := (Icc 1 X).filter fun t =>
    ∀ r ∈ Icc 1 K, Squarefree (u t r - 1) ∧ Squarefree (u t r + 1) ∧ m ∣ D t r
  obtain ⟨t, ht, hzero⟩ := extract (K := K) (X := X) (m := m) (by omega) S D
    (filter_subset _ _) hsize (fun _ hx _ hr => ((mem_filter.mp hx).2 _ hr).2.2)
    (hN m (by omega))
  obtain ⟨htx, hsf⟩ := mem_filter.mp ht
  have htpos := (mem_Icc.mp htx).1
  let n := (2*K).factorial ^ 2 * t
  have hl : K < n := by
    have hF := Nat.le_of_dvd (Nat.factorial_pos (2*K))
      (Nat.dvd_factorial (show 0 < 2*K by omega) le_rfl)
    exact lt_of_lt_of_le (show K < (2*K).factorial ^ 2 by nlinarith)
      (Nat.le_mul_of_pos_right _ htpos)
  obtain ⟨k, hk, hp⟩ := pin hl (fun r hr hrK => by
    have hmem := mem_Icc.mpr (And.intro hr hrK)
    have h := hsf r hmem
    exact tied htpos rfl hr hrK h.1 h.2.1 (Nat.eq_of_dist_eq_zero (hzero r hmem)))
  exact ⟨n, k, hk, hp⟩

end OMA.R_oeis_a093492_R1
