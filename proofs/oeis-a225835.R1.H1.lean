import OMAReductions.R_oeis_a225835_R1
import Mathlib

-- Source: https://oeis.org/A225835
-- Credit: @huynd2210
-- A single gap argument replaces the finite prime case split.
-- Write u = p+q, t = q-p. Then u(c*t-u) = t^2-4.
-- For p ≤ 500 and c ≥ 24, the integer c*t-u can only be 0 or 1.

private lemma gap (p q c : ℕ) (hp : 2 ≤ p) (hb : p ≤ 500) (hc : 24 ≤ c)
    (h : (c+2)*p^2 = (c-2)*q^2+4) : p+1 = c ∧ q = c+1 := by
  have he : c*p^2 + 2*p^2 + 2*q^2 = c*q^2 + 4 := by
    rw [add_mul, Nat.sub_mul] at h
    have := Nat.mul_le_mul_right (q^2) (show 2 ≤ c by omega)
    omega
  have hq : p < q := by
    by_contra! hle
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hle 2)
    nlinarith
  let u := p+q
  let t := q-p
  have ht : q = p+t := by dsimp [t]; omega
  have hu : u = 2*p+t := by dsimp [u]; omega
  have e : u*(c*t)+4 = u*u+t*t := by
    rw [hu]
    rw [ht] at he
    nlinarith
  have h1 : (c-1)*t < u := by
    rw [Nat.sub_mul, one_mul]
    have := Nat.mul_le_mul_right t (show 1 ≤ c by omega)
    by_contra! hn
    have ht' : 0 < t := by omega
    nlinarith [Nat.mul_le_mul_left u (show u+t ≤ c*t by omega)]
  have lo : 23*t < u :=
    lt_of_le_of_lt (Nat.mul_le_mul_right t (by omega : 23 ≤ c-1)) h1
  have hi : t*t < 2*u := by
    have : t ≤ 45 := by omega
    nlinarith
  have h2 : u ≤ c*t := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul_left u (show c*t+1 ≤ u by omega)]
  have h3 : c*t < u+2 := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul_left u hn]
  have eq : c*t = u := by
    by_contra hn
    have e' : c*t = u+1 := by omega
    rw [e'] at e
    by_cases htc : t ≤ c
    · nlinarith [Nat.mul_le_mul_right t htc]
    · nlinarith [Nat.mul_le_mul_right t (show c+1 ≤ t by omega)]
  rw [eq] at e
  have h4 : t = 2 := by nlinarith
  rw [h4] at eq
  omega

theorem OMA.solution : OMA.R_oeis_a225835_R1.H1 := by
  intro p q hb hp hq
  constructor
  · intro h
    obtain ⟨_,rfl⟩ := gap p q 24 hp.two_le (by omega) (by decide) (by norm_num; omega)
    exact (by decide : ¬ Nat.Prime 25) hq
  · intro h
    have e := (gap p q 28 hp.two_le (by omega) (by decide) (by norm_num; omega)).1
    rw [show p = 27 by omega] at hp
    exact (by decide : ¬ Nat.Prime 27) hp
