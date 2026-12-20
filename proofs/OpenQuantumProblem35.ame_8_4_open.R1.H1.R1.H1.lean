import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1

-- Step OpenQuantumProblem35.ame_8_4_open.R1.H1.R1.H1
-- Single-ququart Z/4Z Heisenberg-Weyl to 2-qubit F_2^2-Pauli orthogonal basis expansion.

namespace OQP35BasisAux

open scoped BigOperators

private def bitXor4 (x u : Fin 4) : Fin 4 :=
  ⟨((x.1 / 2 + u.1 / 2) % 2) * 2 + (x.1 % 2 + u.1 % 2) % 2, by omega⟩

private def bitDot4 (v x : Fin 4) : ℕ :=
  (v.1 / 2) * (x.1 / 2) + (v.1 % 2) * (x.1 % 2)

private def shift4 (x a : Fin 4) : Fin 4 :=
  ⟨(x.1 + a.1) % 4, Nat.mod_lt _ (by decide)⟩

private noncomputable def wPhase (b x : Fin 4) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((b.1 * x.1 : ℕ) : ℂ) / (4 : ℂ))

private lemma bitXor4_eq_iff (x y u : Fin 4) :
    y = bitXor4 x u ↔ u = bitXor4 x y := by
  fin_cases x <;> fin_cases y <;> fin_cases u <;> decide

private lemma bitXor4_self_cancel (x y : Fin 4) :
    bitXor4 x (bitXor4 x y) = y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma bitXor4_zero_right (x : Fin 4) :
    bitXor4 x 0 = x := by
  fin_cases x <;> decide

private lemma bitXor4_eq_self_iff (x u : Fin 4) :
    bitXor4 x u = x ↔ u = 0 := by
  fin_cases x <;> fin_cases u <;> decide

private lemma shift4_eq_self_iff (x a : Fin 4) :
    x = shift4 x a ↔ a = 0 := by
  fin_cases x <;> fin_cases a <;> decide

private lemma walsh_orth (z x : Fin 4) :
    ∑ v : Fin 4, (-1 : ℂ) ^ bitDot4 v z * (-1 : ℂ) ^ bitDot4 v x =
      if z = x then (4 : ℂ) else 0 := by
  fin_cases z <;> fin_cases x <;>
    simp [Fin.sum_univ_four, bitDot4] <;> norm_num

private lemma walsh_sum_nontriv (v : Fin 4) (hv : v.1 ≠ 0) :
    ∑ x : Fin 4, (-1 : ℂ) ^ bitDot4 v x = 0 := by
  fin_cases v
  · exact absurd rfl hv
  · simp [Fin.sum_univ_four, bitDot4]
  · simp [Fin.sum_univ_four, bitDot4]
  · simp [Fin.sum_univ_four, bitDot4]

private lemma wPhase_pow (b x : Fin 4) :
    wPhase b x = (Complex.exp (2 * Real.pi * Complex.I * (b.1 : ℂ) / (4 : ℂ))) ^ x.1 := by
  unfold wPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma wPhase_zero (x : Fin 4) : wPhase 0 x = 1 := by
  unfold wPhase
  simp

private lemma wPhase_sum_nontriv (b : Fin 4) (hb : b.1 ≠ 0) :
    ∑ x : Fin 4, wPhase b x = 0 := by
  simp_rw [wPhase_pow]
  rw [Fin.sum_univ_four]
  have hb_cases : b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 := by omega
  rcases hb_cases with h1 | h2 | h3
  · rw [h1]
    have hω : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (4 : ℂ)) = Complex.I := by
      have harg : 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (4 : ℂ) =
          (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
    rw [hω]
    change Complex.I ^ 0 + Complex.I ^ 1 + Complex.I ^ 2 + Complex.I ^ 3 = 0
    ring_nf
    simp [Complex.I_sq]
  · rw [h2]
    have hω : Complex.exp (2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / (4 : ℂ)) = -1 := by
      have harg : 2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / (4 : ℂ) =
          (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    rw [hω]
    change (-1 : ℂ) ^ 0 + (-1 : ℂ) ^ 1 + (-1 : ℂ) ^ 2 + (-1 : ℂ) ^ 3 = 0
    norm_num
  · rw [h3]
    have hω : Complex.exp (2 * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / (4 : ℂ)) = -Complex.I := by
      have harg : 2 * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / (4 : ℂ) =
          (Real.pi : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
      ring
    rw [hω]
    change (-Complex.I) ^ 0 + (-Complex.I) ^ 1 + (-Complex.I) ^ 2 + (-Complex.I) ^ 3 = 0
    ring_nf
    simp [Complex.I_sq]
    ring

end OQP35BasisAux

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1.H1 := by
  intro a b
  let c : Fin 4 → Fin 4 → ℂ := fun u v =>
    (1 / 4 : ℂ) * ∑ z : Fin 4,
      if OQP35BasisAux.bitXor4 z u = OQP35BasisAux.shift4 z a then
        (-1 : ℂ) ^ OQP35BasisAux.bitDot4 v z * OQP35BasisAux.wPhase b z
      else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · -- Traceless condition: (a ≠ 0 ∨ b ≠ 0) → c 0 0 = 0
    intro hab
    dsimp only [c]
    have h00 : ∀ z : Fin 4, OQP35BasisAux.bitDot4 0 z = 0 := fun _ => by
      simp [OQP35BasisAux.bitDot4]
    simp only [OQP35BasisAux.bitXor4_zero_right, h00, pow_zero, one_mul]
    by_cases ha : a.1 = 0
    · have hb : b.1 ≠ 0 := by rcases hab with h | h; exact absurd ha h; exact h
      have ha0 : a = 0 := Fin.ext ha
      subst ha0
      have hsh : ∀ z : Fin 4, OQP35BasisAux.shift4 z 0 = z :=
        fun z => ((OQP35BasisAux.shift4_eq_self_iff z 0).mpr rfl).symm
      simp only [hsh, ↓reduceIte, OQP35BasisAux.wPhase_sum_nontriv b hb, mul_zero]
    · have hne : ∀ z : Fin 4, z ≠ OQP35BasisAux.shift4 z a := by
        intro z hz
        have := (OQP35BasisAux.shift4_eq_self_iff z a).mp hz
        exact ha (congrArg Fin.val this)
      simp [hne]
  · -- Identity preservation: a = 0 → b = 0 → (u ≠ 0 ∨ v ≠ 0) → c u v = 0
    intro ha hb u v huv
    have ha0 : a = 0 := Fin.ext ha
    have hb0 : b = 0 := Fin.ext hb
    subst ha0; subst hb0
    dsimp only [c]
    have hsh : ∀ z : Fin 4, OQP35BasisAux.shift4 z 0 = z :=
      fun z => ((OQP35BasisAux.shift4_eq_self_iff z 0).mpr rfl).symm
    simp only [hsh, OQP35BasisAux.wPhase_zero, mul_one]
    by_cases hu : u.1 = 0
    · have hv : v.1 ≠ 0 := by rcases huv with h | h; exact absurd hu h; exact h
      have hu0 : u = 0 := Fin.ext hu
      subst hu0
      simp only [OQP35BasisAux.bitXor4_zero_right, ↓reduceIte,
        OQP35BasisAux.walsh_sum_nontriv v hv, mul_zero]
    · have hne : ∀ z : Fin 4, OQP35BasisAux.bitXor4 z u ≠ z := by
        intro z hz
        have := (OQP35BasisAux.bitXor4_eq_self_iff z u).mp hz
        exact hu (congrArg Fin.val this)
      simp [hne]
  · -- Basis expansion identity
    intro x y
    let u₀ := OQP35BasisAux.bitXor4 x y
    change (if y = OQP35BasisAux.shift4 x a then OQP35BasisAux.wPhase b x else 0) =
      ∑ u : Fin 4, ∑ v : Fin 4,
        c u v * (if y = OQP35BasisAux.bitXor4 x u then (-1 : ℂ) ^ OQP35BasisAux.bitDot4 v x else 0)
    rw [Finset.sum_eq_single u₀]
    · have hyu0 : y = OQP35BasisAux.bitXor4 x u₀ := (OQP35BasisAux.bitXor4_eq_iff x y u₀).mpr rfl
      simp only [hyu0, ↓reduceIte]
      dsimp only [c]
      calc
        (if OQP35BasisAux.bitXor4 x u₀ = OQP35BasisAux.shift4 x a then OQP35BasisAux.wPhase b x else 0)
            = (1 / 4 : ℂ) * ∑ z : Fin 4,
                (if OQP35BasisAux.bitXor4 z u₀ = OQP35BasisAux.shift4 z a then
                  OQP35BasisAux.wPhase b z * (if z = x then (4 : ℂ) else 0)
                else 0) := by
              rw [Finset.sum_eq_single x]
              · simp only [↓reduceIte]
                split_ifs <;> ring
              · intro z _ hzx
                simp [hzx]
              · intro h; exact absurd (Finset.mem_univ x) h
        _ = (1 / 4 : ℂ) * ∑ z : Fin 4, ∑ v : Fin 4,
              (if OQP35BasisAux.bitXor4 z u₀ = OQP35BasisAux.shift4 z a then
                (-1 : ℂ) ^ OQP35BasisAux.bitDot4 v z * OQP35BasisAux.wPhase b z
              else 0) * (-1 : ℂ) ^ OQP35BasisAux.bitDot4 v x := by
              congr 1
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases hzu : OQP35BasisAux.bitXor4 z u₀ = OQP35BasisAux.shift4 z a
              · simp only [hzu, ↓reduceIte]
                rw [← OQP35BasisAux.walsh_orth z x, Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => by ring
              · simp [hzu]
        _ = ∑ v : Fin 4,
              ((1 / 4 : ℂ) * ∑ z : Fin 4,
                if OQP35BasisAux.bitXor4 z u₀ = OQP35BasisAux.shift4 z a then
                  (-1 : ℂ) ^ OQP35BasisAux.bitDot4 v z * OQP35BasisAux.wPhase b z
                else 0) * (-1 : ℂ) ^ OQP35BasisAux.bitDot4 v x := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_mul, ← mul_assoc]
    · intro u _ hu
      have hne : y ≠ OQP35BasisAux.bitXor4 x u := by
        intro heq
        exact hu ((OQP35BasisAux.bitXor4_eq_iff x y u).mp heq)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ u₀) h
