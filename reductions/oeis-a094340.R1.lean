import OMAStatements.S_oeis_a094340
import Mathlib

/-!
# Greedy divisors and the coverage of their complementary quotients
Source: https://oeis.org/A094340 and https://oeis.org/A094339
Credit: @huynd2210

A094340 coverage implies the companion A094339 rearrangement conjecture.
In fact, while m is missing, every visit of the partial sums to 0 modulo m
consumes a different positive integer strictly below m, unless it inserts m.
This gives a finite certificate for coverage of a prefix. It also shows
that cofinality of the quotients for divisibility by itself implies the
rearrangement conjecture. The additional condition for exact coverage is
closure of the quotient range under deleting one prime factor.
-/

namespace OMA.R_oeis_a094340_R1

open OMA.S_oeis_a094340 Finset

/-- Arbitrarily large factorials divide attained quotients. -/
def H1 : Prop := ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ k.factorial ∣ a n

/-- The attained values are closed under removal of one prime factor. -/
def H2 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → p ∣ a n → ∃ j : ℕ, 1 ≤ j ∧ a j = a n / p

theorem append_step (n : ℕ) :
    prefixA094339 (n+1) = prefixA094339 n ++ [a094339 (n+1)] := by
  cases n with
  | zero => simp [prefixA094339, a094339]
  | succ n => simp only [a094339, prefixA094339, List.getLastD_concat]

theorem next_eq {n : ℕ} (hn : 1 ≤ n) :
    a094339 (n+1) =
      sInf {d : ℕ | 1 ≤ d ∧ d ∉ prefixA094339 n ∧ d ∣ (prefixA094339 n).sum} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp only [a094339, prefixA094339, List.getLastD_concat]

theorem valid {n : ℕ} (hn : 1 ≤ n) :
    0 < (prefixA094339 n).sum ∧ 1 ≤ a094339 (n+1) ∧
    a094339 (n+1) ∉ prefixA094339 n ∧ a094339 (n+1) ∣ (prefixA094339 n).sum := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [next_eq le_rfl]
    exact ⟨by simp [prefixA094339], Nat.sInf_mem (s :=
      {d : ℕ | 1 ≤ d ∧ d ∉ prefixA094339 1 ∧ d ∣ (prefixA094339 1).sum})
      ⟨1, by simp [prefixA094339]⟩⟩
  | succ n hn ih =>
    have hsum : (prefixA094339 (n+1)).sum = (prefixA094339 n).sum + a094339 (n+1) := by
      rw [append_step n, List.sum_append, List.sum_singleton]
    have hpos : 0 < (prefixA094339 (n+1)).sum := by omega
    have hfresh : (prefixA094339 (n+1)).sum ∉ prefixA094339 (n+1) := by
      intro h
      rw [append_step n] at h
      rcases List.mem_append.mp h with h | h
      · have hb := List.le_sum_of_mem h
        rw [← append_step n] at hb
        omega
      · rw [List.mem_singleton, ← append_step n] at h
        omega
    refine ⟨hpos, ?_⟩
    rw [next_eq (by omega : 1 ≤ n+1)]
    exact Nat.sInf_mem (s := {d : ℕ | 1 ≤ d ∧ d ∉ prefixA094339 (n+1) ∧
      d ∣ (prefixA094339 (n+1)).sum}) ⟨_, hpos, hfresh, dvd_refl _⟩

theorem mem_prefix {x n : ℕ} :
    x ∈ prefixA094339 n ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ a094339 j = x := by
  induction n with
  | zero => simp [prefixA094339]
  | succ n ih =>
    rw [append_step n, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨j,hj,hjn,e⟩|e)
      · exact ⟨j,hj,by omega,e⟩
      · exact ⟨n+1,by omega,le_rfl,e.symm⟩
    · rintro ⟨j,hj,hjn,e⟩
      rcases Nat.eq_or_lt_of_le hjn with rfl|h
      · exact Or.inr e.symm
      · exact Or.inl ⟨j,hj,by omega,e⟩

theorem distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a094339 i ≠ a094339 j := by
  cases j with
  | zero => omega
  | succ j =>
    intro h
    exact (valid (by omega : 1 ≤ j)).2.2.1 (mem_prefix.mpr ⟨i, hi, by omega, h⟩)

theorem quotient_spec {n : ℕ} (hn : 1 ≤ n) :
    0 < a n ∧ a094339 (n+1) * a n = (prefixA094339 n).sum := by
  obtain ⟨hs, _, _, hd⟩ := valid hn
  have he : a094339 (n+1) * a n = (prefixA094339 n).sum := Nat.mul_div_cancel' hd
  refine ⟨Nat.pos_of_ne_zero fun h => ?_, he⟩
  rw [h, mul_zero] at he
  omega

/-- A finite certificate involving partial sums only. -/
theorem visits {m N : ℕ} (hm : 1 ≤ m) (T : Finset ℕ) (hc : m ≤ T.card)
    (ht : ∀ i ∈ T, 1 ≤ i ∧ i ≤ N ∧ m ∣ (prefixA094339 i).sum) :
    m ∈ prefixA094339 (N+1) := by
  by_contra h
  have hmiss : ∀ j ≤ N+1, m ∉ prefixA094339 j := by
    intro j hj he
    obtain ⟨k,hk,hkj,e⟩ := mem_prefix.mp he
    exact h (mem_prefix.mpr ⟨k,hk,hkj.trans hj,e⟩)
  have hc' : T.card ≤ (Ico 1 m).card := by
    apply card_le_card_of_injOn (fun i => a094339 (i+1))
    · intro i hi
      obtain ⟨hi1,hiN,hdiv⟩ := ht i hi
      have hle : a094339 (i+1) ≤ m := by
        rw [next_eq hi1]
        exact Nat.sInf_le (s := {d : ℕ | 1 ≤ d ∧ d ∉ prefixA094339 i ∧
          d ∣ (prefixA094339 i).sum}) ⟨hm,hmiss _ (by omega),hdiv⟩
      exact mem_Ico.mpr ⟨(valid hi1).2.1, lt_of_le_of_ne hle fun e =>
        h (mem_prefix.mpr ⟨i+1,by omega,by omega,e⟩)⟩
    · intro i _ j _ he
      rcases lt_trichotomy i j with hij|e|hji
      · exact False.elim (distinct (Nat.succ_pos i) (Nat.succ_lt_succ hij) he)
      · exact e
      · exact False.elim (distinct (Nat.succ_pos j) (Nat.succ_lt_succ hji) he.symm)
  rw [Nat.card_Ico] at hc'
  omega

theorem visits_of_quotients {m N : ℕ} (hm : 1 ≤ m) (T : Finset ℕ) (hc : m ≤ T.card)
    (ht : ∀ i ∈ T, 1 ≤ i ∧ i ≤ N ∧ m ∣ a i) :
    m ∈ prefixA094339 (N+1) := by
  apply visits hm T hc
  intro i hi
  obtain ⟨hi1,hiN,hd⟩ := ht i hi
  rw [← (quotient_spec hi1).2]
  exact ⟨hi1,hiN,dvd_mul_of_dvd_right hd _⟩

theorem frequent (h : H1) {m : ℕ} (hm : 1 ≤ m) :
    {n : ℕ | 1 ≤ n ∧ m ∣ a n}.Infinite := by
  intro hf
  obtain ⟨B,hB⟩ := (hf.image a).bddAbove
  let k := B + m
  have hk : 0 < k := by omega
  obtain ⟨n, hn, hd⟩ := h k
  have hm' : m ∣ a n := (Nat.dvd_factorial hm (by omega : m ≤ k)).trans hd
  have hle : a n ≤ B := hB ⟨n, ⟨hn,hm'⟩, rfl⟩
  have hkn := Nat.le_of_dvd (quotient_spec hn).1 ((Nat.dvd_factorial hk le_rfl).trans hd)
  omega

/-- Recurrence to 0 modulo every positive integer by the partial sums
is equivalent to the companion rearrangement conjecture. -/
theorem recurrence_iff :
    (∀ m : ℕ, 1 ≤ m → {i : ℕ | 1 ≤ i ∧ m ∣ (prefixA094339 i).sum}.Infinite) ↔
      ∀ m : ℕ, 1 ≤ m → ∃! n : ℕ, 1 ≤ n ∧ a094339 n = m := by
  constructor
  · intro h m hm
    obtain ⟨T, ht, hc⟩ := (h m hm).exists_subset_card_eq m
    have hne : T.Nonempty := card_pos.mp (by omega)
    have hmT := visits (N := T.max' hne) hm T hc.ge (by
      intro i hi
      exact ⟨(ht hi).1, le_max' T _ hi, (ht hi).2⟩)
    obtain ⟨n,hn,_,e⟩ := mem_prefix.mp hmT
    refine ⟨n, ⟨hn,e⟩, ?_⟩
    rintro j ⟨hj, he⟩
    rcases lt_trichotomy j n with hlt|heq|hgt
    · exact False.elim (distinct hj hlt (he.trans e.symm))
    · exact heq
    · exact False.elim (distinct hn hgt (e.trans he.symm))
  · intro h m hm hf
    obtain ⟨B,hB⟩ := hf.bddAbove
    let L := (prefixA094339 (B+2)).sum
    obtain ⟨j, ⟨hj, e⟩, _⟩ := h (m*(L+1)) (Nat.mul_pos hm (Nat.succ_pos _))
    have hj' : B+2 < j := by
      by_contra! hle
      have hmem : m*(L+1) ∈ prefixA094339 (B+2) := mem_prefix.mpr ⟨j,hj,hle,e⟩
      have hsmall : m*(L+1) ≤ L := List.le_sum_of_mem hmem
      have := Nat.le_mul_of_pos_left (L+1) hm
      omega
    cases j with
    | zero => omega
    | succ i =>
      have hd : m ∣ (prefixA094339 i).sum := by
        have hdiv := (valid (by omega : 1 ≤ i)).2.2.2
        rw [e] at hdiv
        exact (dvd_mul_right _ _).trans hdiv
      have hi : i ≤ B := hB ⟨by omega, hd⟩
      omega

theorem permutation (h : H1) (m : ℕ) (hm : 1 ≤ m) :
    ∃! n : ℕ, 1 ≤ n ∧ a094339 n = m := by
  refine recurrence_iff.mp (fun d hd => (frequent h hd).mono ?_) m hm
  intro i hi
  refine ⟨hi.1, ?_⟩
  rw [← (quotient_spec hi.1).2]
  exact dvd_mul_of_dvd_right hi.2 _

theorem necessary (h : type_of% @OMA.S_oeis_a094340.main) : H1 ∧ H2 := by
  constructor
  · intro k
    obtain ⟨n, hn, e⟩ := h k.factorial (Nat.factorial_pos k)
    exact ⟨n, hn, e.symm ▸ dvd_refl _⟩
  · intro n p hn hp hd
    exact h _ (Nat.div_pos (Nat.le_of_dvd (quotient_spec hn).1 hd) hp.pos)

/-- The companion conjecture follows even without any prime removal hypothesis. -/
theorem companion (h : type_of% @OMA.S_oeis_a094340.main) :
    ∀ m : ℕ, 1 ≤ m → ∃! n : ℕ, 1 ≤ n ∧ a094339 n = m :=
  fun _ hm => permutation (necessary h).1 _ hm

theorem descend (h : H2) {m : ℕ} (u : ℕ) (hu : 0 < u)
    (n : ℕ) (hn : 1 ≤ n) (he : a n = m*u) :
    ∃ j : ℕ, 1 ≤ j ∧ a j = m := by
  induction u using Nat.strong_induction_on generalizing n with
  | h u ih =>
    by_cases h1 : u = 1
    · exact ⟨n, hn, by simpa [h1] using he⟩
    obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨j,hj,hj'⟩ := h n p hn hp (he.symm ▸ dvd_mul_of_dvd_right hpu m)
    refine ih (u/p) (Nat.div_lt_self hu hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hu hpu) hp.pos) j hj ?_
    rw [hj', he, Nat.mul_div_assoc _ hpu]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094340.main := by
  intro hc hd m hm
  obtain ⟨n,hn,hnm⟩ := hc m
  obtain ⟨u,he⟩ := (Nat.dvd_factorial hm le_rfl).trans hnm
  have hp := (quotient_spec hn).1
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [he,e,mul_zero] at hp; omega)
  exact descend hd u hu n hn he

end OMA.R_oeis_a094340_R1
