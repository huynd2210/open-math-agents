import OMAStatements.S_oeis_a069199
import Mathlib

/-!
# Branch counts and divergence for the Collatz-Fibonacci recurrence
Source: https://oeis.org/A069199
Credit: @huynd2210

For each transition (x,y) ↦ (y,(x+y)/d), the integer potential x*y²
is multiplied by at least 4/d². This gives bounds on every finite
window, including a restriction on returns. For this recurrence,
unboundedness alone forces escape to infinity because bounded terms
have bounded neighbours and a repeated pair traps the orbit.

The two visit-count estimates below are sufficient and remain open.
Only the initial pair (1,7) is considered in the final statement.
-/

namespace OMA.R_oeis_a069199_R1

open OMA.S_oeis_a069199 Finset Filter

/-- On arbitrarily long prefixes of length 20t, at least 5t transitions
use the undivided sum. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ t : ℕ, B < t ∧
    5*t ≤ ((range (20*t)).filter (fun i =>
      ¬ 3 ∣ a (i+2)+a (i+1) ∧ ¬ 2 ∣ a (i+2)+a (i+1))).card

/-- On all sufficiently long such prefixes, at most 8t transitions
take the division-by-three branch. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, B < t →
    ((range (20*t)).filter (fun i => 3 ∣ a (i+2)+a (i+1))).card ≤ 8*t

theorem bounds (s : ℕ) : s ≤ 3 * step s ∧ step s ≤ s := by
  unfold step
  split
  · omega
  · split <;> omega

theorem positive (i : ℕ) : 0 < a (i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      rw [a]
      have := ih k (by omega)
      have := bounds (a (k+2)+a (k+1))
      omega

theorem coprime (i : ℕ) : (a (i+1)).Coprime (a (i+2)) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hd : step (a (i+2)+a (i+1)) ∣ a (i+2)+a (i+1) := by
      unfold step
      split
      next h => exact Nat.div_dvd_of_dvd h
      next =>
        split
        next h => exact Nat.div_dvd_of_dvd h
        next => exact dvd_refl _
    rw [show i+1+2 = i+3 by omega,a]
    apply Nat.coprime_of_dvd'
    intro k _ h₁ h₂
    have hh := (Nat.dvd_add_iff_right h₁).mpr (dvd_trans h₂ hd)
    rw [← ih.gcd_eq_one]
    exact Nat.dvd_gcd hh h₁

theorem recurrence (n : ℕ) : a (n+3) = step (a (n+2)+a (n+1)) := by rw [a]

theorem same_future {i j : ℕ}
    (h : (a (i+1),a (i+2)) = (a (j+1),a (j+2))) (k : ℕ) :
    (a (i+k+1),a (i+k+2)) = (a (j+k+1),a (j+k+2)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨hl,hr⟩ := Prod.mk.inj ih
    change (a (i+k+2),a (i+k+3)) = (a (j+k+2),a (j+k+3))
    rw [recurrence (i+k),recurrence (j+k),hl,hr]

theorem no_return (hu : ∀ B : ℕ, ∃ n : ℕ, B < a n) {i j : ℕ} (hij : i < j)
    (h : (a (i+1),a (i+2)) = (a (j+1),a (j+2))) : False := by
  let B := (range (j+1)).sup a
  have hb (n : ℕ) : a n ≤ B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ j
      · exact le_sup (mem_range.mpr (by omega : n < j+1))
      have he := (Prod.mk.inj (same_future h (n-(j+1)))).1
      rw [show j+(n-(j+1))+1 = n by omega] at he
      rw [← he]
      exact ih _ (by omega)
  obtain ⟨n,hn⟩ := hu B
  exact (hb n).not_gt hn

theorem escape (hu : ∀ B : ℕ, ∃ n : ℕ, B < a n) : type_of% @OMA.S_oeis_a069199.main := by
  let F : ℕ → ℕ × ℕ := fun i => (a (i+1),a (i+2))
  have hi : Function.Injective F := by
    intro i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (no_return hu hij he).elim
    · exact hij
    · exact (no_return hu hij he.symm).elim
  apply (tendsto_add_atTop_iff_nat 3).mp
  apply tendsto_atTop.2
  intro b
  let T := range (3*b+1) ×ˢ range (3*b+1)
  have hs : (F ⁻¹' (T : Set (ℕ × ℕ))).Finite := T.finite_toSet.preimage hi.injOn
  obtain ⟨N,hN⟩ := hs.bddAbove
  apply eventually_atTop.2
  refine ⟨N+1,?_⟩
  intro i hi'
  by_contra! h
  have hb : a (i+2)+a (i+1) ≤ 3*a (i+3) := by
    rw [recurrence i]
    exact (bounds _).1
  have ht : i ≤ N := hN (show i ∈ F ⁻¹' (T : Set (ℕ × ℕ)) from
    mem_product.mpr ⟨mem_range.mpr (by dsimp [F]; omega), mem_range.mpr (by dsimp [F]; omega)⟩)
  omega

private theorem append_count (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((range (n+1)).filter p).card = ((range n).filter p).card + if p n then 1 else 0 := by
  rw [range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

private theorem scale (x y : ℕ) :
    4 * (x*y^2) ≤ y * (x+y)^2 := by
  have hh : 4*x*y ≤ (x+y)^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
  calc
    _ = y * (4*x*y) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

/-- U counts undivided steps and T counts divisions by three.
This estimate is valid on every window of length n starting at r. -/
theorem window (r n : ℕ) :
    let s := fun i : ℕ => a (r+i+2)+a (r+i+1)
    let U := ((range n).filter (fun i => ¬ 3 ∣ s i ∧ ¬ 2 ∣ s i)).card
    let T := ((range n).filter (fun i => 3 ∣ s i)).card
    4^(U+T) * (a (r+1)*a (r+2)^2) ≤ 9^T * (a (r+n+1)*a (r+n+2)^2) := by
  let s := fun i : ℕ => a (r+i+2)+a (r+i+1)
  let U := fun k : ℕ => ((range k).filter (fun i => ¬ 3 ∣ s i ∧ ¬ 2 ∣ s i)).card
  let T := fun k : ℕ => ((range k).filter (fun i => 3 ∣ s i)).card
  let V := fun i : ℕ => a (r+i+1)*a (r+i+2)^2
  change 4^(U n+T n) * V 0 ≤ 9^(T n) * V n
  induction n with
  | zero => simp [U,T]
  | succ n ih =>
    have hu : U (n+1) = U n + if ¬ 3 ∣ s n ∧ ¬ 2 ∣ s n then 1 else 0 :=
      append_count _ _
    have ht : T (n+1) = T n + if 3 ∣ s n then 1 else 0 := append_count _ _
    have hb : 4*V n ≤ a (r+n+2) * (s n)^2 := by
      unfold V s
      rw [add_comm (a (r+n+2))]
      exact scale _ _
    have hv : V (n+1) = a (r+n+2) * (step (s n))^2 := by
      change a (r+n+2)*a (r+n+3)^2 = _
      rw [recurrence (r+n)]
    rw [hu,ht]
    by_cases h3 : 3 ∣ s n
    · have he : step (s n) * 3 = s n := by
        rw [step,if_pos h3,mul_comm,Nat.mul_div_cancel' h3]
      have hx : 4*V n ≤ 9*V (n+1) := by
        rw [hv]
        calc
          _ ≤ _ := hb
          _ = a (r+n+2)*(step (s n)*3)^2 := by rw [he]
          _ = _ := by ring
      simp only [h3,not_true_eq_false,false_and,if_false,if_true,Nat.add_zero,
        ← Nat.add_assoc,pow_succ]
      calc
        _ = 4*(4^(U n+T n)*V 0) := by ring
        _ ≤ 4*(9^(T n)*V n) := Nat.mul_le_mul_left _ ih
        _ = 9^(T n)*(4*V n) := by ring
        _ ≤ 9^(T n)*(9*V (n+1)) := Nat.mul_le_mul_left _ hx
        _ = _ := by ring
    · by_cases h2 : 2 ∣ s n
      · have he : 2 * step (s n) = s n := by
          rw [step,if_neg h3,if_pos h2,Nat.mul_div_cancel' h2]
        have hx : V n ≤ V (n+1) := by
          apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
          rw [hv]
          calc
            _ ≤ _ := hb
            _ = a (r+n+2)*(2*step (s n))^2 := by rw [he]
            _ = _ := by ring
        simp only [h2,h3,not_true_eq_false,and_false,if_false,Nat.add_zero]
        exact ih.trans (Nat.mul_le_mul_left _ hx)
      · have hx : 4*V n ≤ V (n+1) := by
          rw [hv,step,if_neg h3,if_neg h2]
          exact hb
        simp only [h3,h2,not_false_eq_true,and_self,if_true,if_false,Nat.add_zero]
        rw [show U n+1+T n = U n+T n+1 by omega,pow_succ]
        calc
          _ = 4*(4^(U n+T n)*V 0) := by ring
          _ ≤ 4*(9^(T n)*V n) := Nat.mul_le_mul_left _ ih
          _ = 9^(T n)*(4*V n) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hx

private theorem balance {U T X Y t : ℕ} (h : 4^(U+T)*X ≤ 9^T*Y)
    (hu : 5*t ≤ U) (ht : T ≤ 8*t) : 3^t*X ≤ 2^t*Y := by
  let k := 8*t-T
  have he : T+k = 8*t := Nat.add_sub_of_le ht
  have hh : 4^(13*t)*X ≤ 9^(8*t)*Y := by
    calc
      _ ≤ 4^(U+T+k)*X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 4^k * (4^(U+T)*X) := by rw [pow_add]; ring
      _ ≤ 9^k * (9^T*Y) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) k) h
      _ = _ := by rw [← he,pow_add]; ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^(8*t) by positivity)
  have hc : (9^(8*t))*3^t ≤ (2:ℕ)^t * 4^(13*t) := by
    rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) t
  calc
    _ = 9^(8*t)*3^t * X := by ring
    _ ≤ 2^t * 4^(13*t) * X := Nat.mul_le_mul_right _ hc
    _ = 2^t * (4^(13*t)*X) := by ring
    _ ≤ 2^t * (9^(8*t)*Y) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

/-- A window with this imbalance grows the potential by a factor
of at least (3/2)^t, so cannot return to its starting pair for t > 0. -/
theorem growth (r n t : ℕ)
    (hu : 5*t ≤ ((range n).filter (fun i =>
      ¬ 3 ∣ a (r+i+2)+a (r+i+1) ∧ ¬ 2 ∣ a (r+i+2)+a (r+i+1))).card)
    (ht : ((range n).filter (fun i =>
      3 ∣ a (r+i+2)+a (r+i+1))).card ≤ 8*t) :
    3^t * (a (r+1)*a (r+2)^2) ≤ 2^t * (a (r+n+1)*a (r+n+2)^2) :=
  balance (window r n) hu ht

theorem return_constraint (r n : ℕ)
    (hr : a (r+n+1) = a (r+1)) (hs : a (r+n+2) = a (r+2)) :
    let s := fun i : ℕ => a (r+i+2)+a (r+i+1)
    let U := ((range n).filter (fun i => ¬ 3 ∣ s i ∧ ¬ 2 ∣ s i)).card
    let T := ((range n).filter (fun i => 3 ∣ s i)).card
    4^(U+T) ≤ 9^T := by
  have h := window r n
  dsimp only at h
  rw [hr,hs] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos (positive r) (pow_pos (positive (r+1)) _))

private theorem bernoulli (t : ℕ) : (t+2)*2^t ≤ 2*3^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.zero_le (t*2^t)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069199.main := by
  rintro h₁ ⟨B,h₂⟩
  apply escape
  intro b
  obtain ⟨t,ht,hu⟩ := h₁ (B+2*b^3)
  have hd := h₂ t (by omega)
  have h := growth 0 (20*t) t (by simpa only [Nat.zero_add] using hu)
    (by simpa only [Nat.zero_add] using hd)
  simp only [Nat.zero_add] at h
  by_contra! hsmall
  have he : a (20*t+1)*a (20*t+2)^2 ≤ b^3 := by
    rw [show b^3 = b*b^2 by ring]
    exact Nat.mul_le_mul (hsmall _) (Nat.pow_le_pow_left (hsmall _) _)
  have hx : 3^t ≤ 2^t*b^3 :=
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (positive 0) (pow_pos (positive 1) _))).trans
      (h.trans (Nat.mul_le_mul_left _ he))
  have hlt : 2*b^3 < t+2 := by omega
  have hy := Nat.mul_lt_mul_of_pos_right hlt (show 0 < 2^t by positivity)
  nlinarith only [hy,bernoulli t,hx]

end OMA.R_oeis_a069199_R1
