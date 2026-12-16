import OMAReductions.R_oeis_a035095_R1
import Mathlib

/-!
# Descent for the greatest prime factor in A035095
Source: https://oeis.org/A035095
Credit: @huynd2210

For a prime q > 2, a failure at q requires the first prime in the progression
to have the form 2*q*r*s+1 with another prime r > q. We show that ruling out
such first occurrences is equivalent to two smaller-prime tests, for s = 1
and s ≥ 2. In particular a bound of 2*q*(q+2) suffices for the characterization.
The sibling Wagstaff bound already implies the entire original conjecture.
-/

namespace OMA.R_oeis_a035095_R1_H1_R1
open OMA.S_oeis_a035095


lemma mod_iff {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    p % q = 1 ↔ q ∣ p-1 := by
  rw [← Nat.modEq_iff_dvd' hp.one_lt.le]
  change p % q = 1 ↔ 1 % q = p % q
  rw [Nat.mod_eq_of_lt hq.one_lt, eq_comm]

lemma least {n q : ℕ} (hn : Nat.nth Nat.Prime n = q) :
    (a n).Prime ∧ q ∣ a n - 1 ∧ ∀ p : ℕ, p.Prime → q ∣ p-1 → a n ≤ p := by
  subst q
  have hq := Nat.prime_nth_prime n
  obtain ⟨p,hp,_,hr⟩ := Nat.exists_prime_gt_modEq_one 0 hq.ne_zero
  have hex : {p : ℕ | p.Prime ∧ p % Nat.nth Nat.Prime n = 1}.Nonempty :=
    ⟨p,hp,Eq.trans (show p % Nat.nth Nat.Prime n = 1 % Nat.nth Nat.Prime n from hr) (Nat.mod_eq_of_lt hq.one_lt)⟩
  have ha : (a n).Prime ∧ a n % Nat.nth Nat.Prime n = 1 := Nat.sInf_mem hex
  refine ⟨ha.1,(mod_iff hq ha.1).mp ha.2,?_⟩
  intro t ht hd
  exact csInf_le (OrderBot.bddBelow _) (show t ∈ {p : ℕ | p.Prime ∧ p % Nat.nth Nat.Prime n = 1}
    from ⟨ht,(mod_iff hq ht).mpr hd⟩)

lemma characterization {n q : ℕ} (hn : Nat.nth Nat.Prime n = q) :
    a n = smallestPrimeWithGpf q ↔ ∀ r : ℕ, r.Prime → r ∣ a n - 1 → r ≤ q := by
  obtain ⟨ha,hd,hmin⟩ := least hn
  have hq : q.Prime := hn ▸ Nat.prime_nth_prime n
  let S := {p : ℕ | p.Prime ∧ IsGreatestPrimeFactor q (p-1)}
  change a n = sInf S ↔ _
  constructor
  · intro h
    have hex : S.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty.mp he,Nat.sInf_empty] at h
      exact ha.ne_zero h
    have hmem : a n ∈ S := h.symm ▸ Nat.sInf_mem hex
    exact hmem.2.2.2
  · intro h
    have hmem : a n ∈ S := ⟨ha,hq,hd,h⟩
    have hs : sInf S ∈ S := Nat.sInf_mem ⟨_,hmem⟩
    exact le_antisymm (hmin _ hs.1 hs.2.2.1) (csInf_le (OrderBot.bddBelow _) hmem)

lemma two_case {n : ℕ} (hn : Nat.nth Nat.Prime n = 2) :
    a n = smallestPrimeWithGpf 2 := by
  apply (characterization hn).mpr
  obtain ⟨ha,_,hmin⟩ := least hn
  have h3 := hmin 3 (by decide) (by decide)
  intro r _ hd
  have := Nat.le_of_dvd (show 0 < a n-1 by have := ha.two_le; omega) hd
  omega


lemma obstruction {q p r : ℕ} (hq : q.Prime) (hp : p.Prime) (hr : r.Prime)
    (h2 : 2 < q) (hle : q < r) (hdq : q ∣ p-1) (hdr : r ∣ p-1) :
    q+2 ≤ r ∧ ∃ s : ℕ, 0 < s ∧ p = 2*q*r*s+1 := by
  have hr2 : 2 < r := h2.trans hle
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hqp : q ≤ p - 1 := Nat.le_of_dvd hp1 hdq
  have hp2 : 2 < p := by omega
  obtain ⟨a, ha⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hr.odd_of_ne_two (by omega)
  refine ⟨by omega, ?_⟩
  have hd2 : 2 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨c, by omega⟩
  have coprime_of_distinct {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
      (hne : x ≠ y) : x.Coprime y := by
    exact (Nat.coprime_primes hx hy).2 hne
  have h2q : Nat.Coprime 2 q := coprime_of_distinct Nat.prime_two hq (by omega)
  have h2r : Nat.Coprime 2 r := coprime_of_distinct Nat.prime_two hr (by omega)
  have hqr : q.Coprime r := coprime_of_distinct hq hr (by omega)
  have h2qr : (2 * q).Coprime r := by
    exact h2r.mul_left hqr
  have hd : 2*q*r ∣ p - 1 :=
    h2qr.mul_dvd_of_dvd_of_dvd (h2q.mul_dvd_of_dvd_of_dvd hd2 hdq) hdr
  obtain ⟨s, hs⟩ := hd
  have hspos : 0 < s := by
    by_contra! hz
    have hs0 : s = 0 := by omega
    simp [hs0] at hs
    omega
  exact ⟨s, hspos, by omega⟩


/-- If the two minima differ, the first one has a very specific shape. -/
lemma failure (n : ℕ) {q : ℕ} (hn : Nat.nth Nat.Prime n = q)
    (h : a n ≠ smallestPrimeWithGpf q) :
    2 < q ∧ ∃ r s : ℕ, r.Prime ∧ q+2 ≤ r ∧ 0 < s ∧ a n = 2*q*r*s+1 := by
  have hq : q.Prime := hn ▸ Nat.prime_nth_prime n
  have h2 : 2 < q := by
    rcases hq.two_le.eq_or_lt with h' | h'
    · rw [← h'] at hn h
      exact False.elim (h (two_case hn))
    · exact h'
  have bad := mt (characterization hn).mpr h
  push Not at bad
  obtain ⟨r,hr,hdr,hrq⟩ := bad
  obtain ⟨hp,hdq,_⟩ := least hn
  obtain ⟨hgap,s,hs,eq⟩ := obstruction hq hp hr h2 hrq hdq hdr
  exact ⟨h2,r,s,hr,hgap,hs,eq⟩

/-- Almost twice the Wagstaff bound already suffices at each individual index. -/
theorem relaxed (n : ℕ) {q : ℕ} (hn : Nat.nth Nat.Prime n = q)
    (bound : a n ≤ 2*q*(q+2)) : a n = smallestPrimeWithGpf q := by
  by_contra bad
  obtain ⟨_,r,s,_,hr,hs,eq⟩ := failure n hn bad
  have h1 := Nat.mul_le_mul_left (2*q) hr
  have h2 : 2*q*r ≤ 2*q*r*s := by simpa using Nat.mul_le_mul_left (2*q*r) (show 1 ≤ s from hs)
  omega

theorem wagstaff_suffices : OMA.R_oeis_a035095_R1.H2 → OMA.R_oeis_a035095_R1.H1 := by
  intro h n
  apply relaxed n rfl
  have := (Nat.prime_nth_prime n).two_le
  exact (h n).trans (by nlinarith)

/-- Any offending prime forces a smaller progression prime if the characterization holds. -/
theorem descent (all : OMA.R_oeis_a035095_R1.H1) {q r s : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hlt : q < r) (hp : (2*q*r*s+1).Prime) :
    ∃ k : ℕ, k < 2*r*s ∧ (k*q+1).Prime := by
  let n := Nat.count Nat.Prime q
  have hn : Nat.nth Nat.Prime n = q := Nat.nth_count hq
  have he : a n = smallestPrimeWithGpf q := by simpa only [hn] using all n
  obtain ⟨ha,hd,hmin⟩ := least hn
  have hle : a n ≤ 2*q*r*s+1 := hmin _ hp ⟨2*r*s,by rw [Nat.add_sub_cancel]; ring⟩
  have hne : a n ≠ 2*q*r*s+1 := by
    intro eq
    exact hlt.not_ge ((characterization hn).mp he r hr
      ⟨2*q*s,by rw [eq,Nat.add_sub_cancel]; ring⟩)
  obtain ⟨k,hk⟩ := hd
  have ek : k*q+1 = a n := by rw [mul_comm k, ← hk, Nat.sub_add_cancel ha.one_lt.le]
  refine ⟨k,?_,ek.symm ▸ ha⟩
  by_contra! h
  have h' := Nat.mul_le_mul_right q h
  rw [show 2*r*s*q = 2*q*r*s by ring] at h'
  omega



/-- Descent for the product of the two odd primes alone, with the factor two. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → 2 < q → r.Prime → q < r → (2*q*r+1).Prime →
    ∃ k : ℕ, k < 2*r ∧ (k*q+1).Prime

/-- Descent when the predecessor has an additional factor. -/
def H2 : Prop :=
  ∀ q r s : ℕ, q.Prime → 2 < q → r.Prime → q < r → 2 ≤ s → (2*q*r*s+1).Prime →
    ∃ k : ℕ, k < 2*r*s ∧ (k*q+1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a035095_R1.H1 := by
  intro small large n
  let q := Nat.nth Nat.Prime n
  have hq : q.Prime := Nat.prime_nth_prime n
  by_contra bad
  obtain ⟨h2,r,s,hr,hgap,hs,eq⟩ := failure n (q := q) rfl bad
  obtain ⟨ha,_,hmin⟩ := least (n := n) (q := q) rfl
  rw [eq] at ha
  have ex : ∃ k : ℕ, k < 2*r*s ∧ (k*q+1).Prime := by
    by_cases h : s = 1
    · rw [h,mul_one] at ha ⊢
      exact small q r hq h2 hr (by omega) ha
    · exact large q r s hq h2 hr (by omega) (by omega) ha
  obtain ⟨k,hk,hp⟩ := ex
  have le := hmin _ hp ⟨k,by rw [Nat.add_sub_cancel,mul_comm]⟩
  have lt := Nat.mul_lt_mul_of_pos_right hk hq.pos
  rw [show 2*r*s*q = 2*q*r*s by ring] at lt
  omega

theorem necessary : OMA.R_oeis_a035095_R1.H1 → H1 ∧ H2 := by
  intro all
  constructor
  · intro q r hq _ hr hlt hp
    simpa only [mul_one] using descent all (s := 1) hq hr hlt (by simpa only [mul_one] using hp)
  · intro q r s hq _ hr hlt _ hp
    exact descent all hq hr hlt hp


end OMA.R_oeis_a035095_R1_H1_R1
