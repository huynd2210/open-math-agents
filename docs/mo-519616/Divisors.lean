module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Divisor subset sums one below the number
MathOverflow 519616 and the odd abundant number question in OEIS A125225.
-/
public section

open scoped BigOperators

namespace Density

def Good (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ n.divisors ∧ (∑ d ∈ S, d) + 1 = n

theorem witness {n p : ℕ} (hn : Good n) (hp : p.Prime) (hd : p ∣ n) :
    ∃ T ∈ (n / p).divisors.powerset, p ∣ (∑ d ∈ T, d) + 1 := by
  obtain ⟨S, hS, hsum⟩ := hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨m, hm⟩ := hd
  have hm0 : m ≠ 0 := by
    intro h
    apply hn0
    simp [hm, h]
  have hquot : n / p = m := by rw [hm, Nat.mul_div_cancel_left _ hp.pos]
  let T := S.filter fun d => ¬ p ∣ d
  let U := S.filter fun d => p ∣ d
  have hT : T ⊆ m.divisors := by
    intro d hdT
    obtain ⟨hdS, hpd⟩ := Finset.mem_filter.mp hdT
    obtain ⟨a, ha⟩ := Nat.dvd_of_mem_divisors (hS hdS)
    have hpda : p ∣ d * a := by rw [← ha]; exact ⟨m, hm⟩
    have hpa : p ∣ a := (hp.dvd_mul.mp hpda).resolve_left hpd
    obtain ⟨b, hb⟩ := hpa
    have heq : p * m = p * (d * b) := by
      calc
        p * m = n := hm.symm
        _ = d * a := ha
        _ = p * (d * b) := by rw [hb, mul_left_comm]
    exact Nat.mem_divisors.mpr ⟨⟨b, Nat.eq_of_mul_eq_mul_left hp.pos heq⟩, hm0⟩
  have hU : p ∣ ∑ d ∈ U, d :=
    Finset.dvd_sum fun _ hdU => (Finset.mem_filter.mp hdU).2
  have hpartition : (∑ d ∈ U, d) + (∑ d ∈ T, d) = ∑ d ∈ S, d :=
    Finset.sum_filter_add_sum_filter_not S (fun d => p ∣ d) id
  have hall : p ∣ (∑ d ∈ U, d) + ((∑ d ∈ T, d) + 1) := by
    rw [← Nat.add_assoc, hpartition, hsum]
    exact ⟨m, hm⟩
  exact ⟨T, Finset.mem_powerset.mpr (by simpa only [hquot] using hT), (Nat.dvd_add_iff_right hU).mpr hall⟩

theorem sum_bound {m : ℕ} {T : Finset ℕ} (ht : T ∈ m.divisors.powerset) :
    (∑ d ∈ T, d) + 1 ≤ m ^ 2 + 1 := by
  have hT := Finset.mem_powerset.mp ht
  have hinterval : T ⊆ Finset.Icc 1 m := by
    intro d hd
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors (hT hd), Nat.divisor_le (hT hd)⟩
  have hcard : T.card ≤ m := by
    simpa using Finset.card_le_card hinterval
  apply Nat.add_le_add_right
  calc
    (∑ d ∈ T, d) ≤ ∑ _d ∈ T, m :=
      Finset.sum_le_sum fun d hd => Nat.divisor_le (hT hd)
    _ = T.card * m := by simp
    _ ≤ m ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right m hcard


theorem sigma945 : (∑ d ∈ Nat.divisors 945, d) = 1920 := by
  rw [show 945 = 27 * 35 by rfl, Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 27 35)]
  decide +kernel

/-- Every prime larger than 1921 gives a counterexample to the question in A125225. -/
theorem family (p : ℕ) (hp : p.Prime) (h : 1921 < p) :
    Odd (945*p) ∧ Nat.Abundant (945*p) ∧ ¬ Good (945*p) := by
  have hc : Nat.Coprime 945 p :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 945) hd
      omega)).symm
  refine ⟨(by decide : Odd 945).mul (hp.odd_of_ne_two (by omega)), ?_, ?_⟩
  · rw [Nat.abundant_iff_sum_divisors, hc.sum_divisors_mul, sigma945,
      Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.sum_properDivisors_eq_one_iff_prime.mpr hp]
    omega
  · intro hn
    obtain ⟨T, ht, hd⟩ := witness hn hp (dvd_mul_left p 945)
    rw [Nat.mul_div_cancel _ hp.pos] at ht
    have hl := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) (Finset.mem_powerset.mp ht)
    rw [sigma945] at hl
    have := Nat.le_of_dvd (Nat.succ_pos _) hd
    omega

theorem infinitely_many : {n : ℕ | Odd n ∧ Nat.Abundant n ∧ ¬ Good n}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (n+1922)
  exact ⟨945*p, family p pr (by omega), by omega⟩

theorem example_1824795 : Odd 1824795 ∧ Nat.Abundant 1824795 ∧ ¬ Good 1824795 :=
  family 1931 (by norm_num) (by decide)

#print axioms infinitely_many
#print axioms example_1824795

open Finset

def large (Y z : ℕ) : Finset ℕ := z.primeFactors.filter (fun p => Y < p)

theorem large_card {Y z K : ℕ} (hy : 1 < Y) (hz : 0 < z) (hk : z < Y^K) :
    (large Y z).card ≤ K := by
  have hs : large Y z ⊆ z.primeFactors := filter_subset _ _
  have hprod : Y^(large Y z).card ≤ z := calc
    _ = ∏ _p ∈ large Y z, Y := by simp
    _ ≤ ∏ p ∈ large Y z, p := by
      exact prod_le_prod' (fun p hp => (mem_filter.mp hp).2.le)
    _ ≤ ∏ p ∈ z.primeFactors, p :=
      prod_le_prod_of_subset_of_one_le hs (fun _ _ => Nat.zero_le _)
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    _ ≤ z := Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd z)
  exact ((Nat.pow_lt_pow_iff_right hy).mp (hprod.trans_lt hk)).le

def candidates (m Y : ℕ) : Finset ℕ :=
  m.divisors.powerset.biUnion fun T =>
    (large Y ((∑ d ∈ T, d) + 1)).image (fun p => m*p)

theorem candidates_card {m N Y L K : ℕ} (hm : m ≤ N)
    (hy : 1 < Y) (hk : N^2+1 < Y^K) (hl : m.divisors.card ≤ L) :
    (candidates m Y).card ≤ 2^L*K := by
  unfold candidates
  refine (card_biUnion_le_card_mul _ _ K ?_).trans ?_
  · intro T ht
    refine card_image_le.trans (large_card hy (Nat.succ_pos _) ?_)
    exact (sum_bound ht).trans_lt ((Nat.add_le_add_right (Nat.pow_le_pow_left hm 2) 1).trans_lt hk)
  · rw [card_powerset]
    exact Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide) hl)

open scoped Classical in
noncomputable def solutions (N : ℕ) := (Icc 1 N).filter Good

def smooth (N Y : ℕ) := (Icc 1 N).filter fun n => large Y n = ∅
def exceptional (N L : ℕ) := (Icc 1 N).filter fun n => L < n.divisors.card

/-- Finite counting estimate with independent smoothness and divisor-count cutoffs. -/
theorem count (N Y L K : ℕ) (hy : 1 < Y) (hk : N^2+1 < Y^K) :
    (solutions N).card ≤ (smooth N Y).card + (exceptional N L).card +
      N / Y * (2^L*K) := by
  classical
  let M := (Icc 1 (N/Y)).filter fun m => m.divisors.card ≤ L
  have hs : solutions N ⊆ (smooth N Y ∪ exceptional N L) ∪
      M.biUnion (fun m => candidates m Y) := by
    intro n hn
    obtain ⟨hi,hg⟩ := mem_filter.mp hn
    obtain ⟨hn1,hnN⟩ := mem_Icc.mp hi
    by_cases h : large Y n = ∅
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    by_cases hE : L < n.divisors.card
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hE⟩))
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨hpf,hpy⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨T,ht,hT⟩ := witness hg pr hd
    have he := Nat.div_mul_cancel hd
    have hm : n/p ∈ M := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd hn1 hd) pr.pos
      · apply (Nat.le_div_iff_mul_le (by omega : 0 < Y)).mpr
        exact (Nat.mul_le_mul_left (n/p) hpy.le).trans (he.le.trans hnN)
      · exact (card_le_card (Nat.divisors_subset_of_dvd (by omega : n ≠ 0)
          (Nat.div_dvd_of_dvd hd))).trans (by omega)
    refine mem_union_right _ (mem_biUnion.mpr ⟨n/p, hm, mem_biUnion.mpr ⟨T, ht, ?_⟩⟩)
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,hT,Nat.succ_ne_zero _⟩,hpy⟩, he⟩
  have hm : M.card ≤ N/Y := by
    simpa using (card_le_card (show M ⊆ Icc 1 (N/Y) from filter_subset _ _))
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_union_le _ _) ?_))
  refine (card_biUnion_le_card_mul _ _ (2^L*K) ?_).trans (Nat.mul_le_mul_right _ hm)
  intro m h
  obtain ⟨hi,hl⟩ := mem_filter.mp h
  exact candidates_card ((mem_Icc.mp hi).2.trans (Nat.div_le_self _ _)) hy hk hl

#print axioms count


open Filter Topology

/-- Transfer from smooth-number and divisor-tail estimates to natural density.
The accompanying note proves the three asymptotic inputs for explicit cutoffs. -/
theorem density_of_estimates (Y L K : ℕ → ℕ)
    (hcut : ∀ᶠ n in atTop, 1 < Y n ∧ n^2+1 < Y n ^ K n)
    (hs : Tendsto (fun n => ((smooth n (Y n)).card : ℝ) / n) atTop (𝓝 0))
    (he : Tendsto (fun n => ((exceptional n (L n)).card : ℝ) / n) atTop (𝓝 0))
    (hr : Tendsto (fun n => (2:ℝ)^L n * K n / Y n) atTop (𝓝 0)) :
    Tendsto (fun n => ((solutions n).card : ℝ) / n) atTop (𝓝 0) := by
  have ht := (hs.add he).add hr
  simp only [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hcut, eventually_gt_atTop 0] with n hc hn
  obtain ⟨hy,hk⟩ := hc
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hy' : 0 < (Y n : ℝ) := by exact_mod_cast (show 0 < Y n by omega)
  have hdiv : ((n / Y n : ℕ) : ℝ) * Y n ≤ n := by exact_mod_cast Nat.div_mul_le_self n (Y n)
  have h : ((solutions n).card : ℝ) ≤
      (smooth n (Y n)).card + (exceptional n (L n)).card +
      ((n / Y n : ℕ) : ℝ) * ((2:ℝ)^L n * K n) := by
    exact_mod_cast count n (Y n) (L n) (K n) hy hk
  apply (div_le_div_of_nonneg_right h hn'.le).trans
  rw [add_div, add_div]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ hn' hy']
  calc
    _ = ((n / Y n : ℕ) : ℝ) * Y n * ((2:ℝ)^L n * K n) := by ring
    _ ≤ _ := by rw [mul_comm ((2:ℝ)^L n * K n)]; exact mul_le_mul_of_nonneg_right hdiv (by positivity)

#print axioms density_of_estimates


end Density
