import OMAStatements.S_mo_326138

/-!
# A path criterion for the modified Pascal triangle

Source: https://mathoverflow.net/questions/326138
Credit: @huynd2210

Each path starts with weight 1. Leaving a cell of value x multiplies its
weight by sqfPart(x) / x. Equal weights from different paths are retained
with multiplicity. There are at most 2^r paths to any cell of row r, so
those of weight at most 1/2^r contribute a total at most 1. The other
paths split into those with no loss and those with a nontrivial loss.

The two bounds are also necessary, see 'necessary' below.
-/

namespace OMA.R_mo_326138_R1
open OMA.S_mo_326138

lemma sqf_zero : sqfPart 0 = 0 := by simp [sqfPart]

lemma first_cell (xs : List ℕ) :
    (nextRow xs)[0]?.getD 0 = sqfPart (xs[0]?.getD 0) := by
  cases xs <;> simp [nextRow, sqf_zero]

lemma later_cell (xs : List ℕ) (j : ℕ) :
    (nextRow xs)[j+1]?.getD 0 =
      sqfPart (xs[j]?.getD 0) + sqfPart (xs[j+1]?.getD 0) := by
  induction j generalizing xs with
  | zero =>
    match xs with
    | [] => simp [nextRow, sqf_zero]
    | [_] => simp [nextRow, List.zipWith, sqf_zero]
    | _ :: _ :: _ => simp [nextRow, List.zipWith]
  | succ j ih =>
    match xs with
    | [] => simp [nextRow, sqf_zero]
    | [_] => simp [nextRow, List.zipWith, sqf_zero]
    | _ :: b :: ys => exact ih (b :: ys)

lemma sum_scale (l : List ℚ) (c : ℚ) :
    (l.map (fun x => c*x)).sum = c*l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

lemma through_cell {l : List ℚ} {x : ℕ} {M : ℚ}
    (h : l.sum ≤ (x:ℚ) ∧ (x:ℚ) ≤ M*l.sum) :
    let l' := l.map (fun w => ((sqfPart x : ℚ) / x) * w)
    l'.sum ≤ (sqfPart x:ℚ) ∧ (sqfPart x:ℚ) ≤ M*l'.sum := by
  dsimp only
  rw [sum_scale]
  have hp : (0:ℚ) ≤ (sqfPart x:ℚ) / x := by positivity
  have he : (sqfPart x:ℚ) / x * x = (sqfPart x : ℚ) := by
    by_cases hz : x = 0
    · simp [hz,sqf_zero]
    exact div_mul_cancel₀ _ (by exact_mod_cast hz)
  constructor
  · exact (mul_le_mul_of_nonneg_left h.1 hp).trans_eq he
  · rw [mul_left_comm M]
    exact he.ge.trans (mul_le_mul_of_nonneg_left h.2 hp)

/-- Separate unit paths, intermediate weights and the automatically bounded tail. -/
lemma split_mass (l : List ℚ) (r : ℕ) (hn : ∀ w ∈ l, 0 ≤ w) :
    let c := (l.count 1 : ℚ)
    let b := (l.map (fun w => if w ≠ 1 ∧ 1 / (2:ℚ)^r < w then w else 0)).sum
    c ≤ l.sum ∧ b ≤ l.sum ∧ l.sum ≤ c + b + (l.length : ℚ) / 2^r := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have hw := hn w (by simp)
    specialize ih (fun z hz => hn z (by simp [hz]))
    dsimp only at ih ⊢
    rw [List.sum_cons, List.count_cons, List.map_cons, List.sum_cons, List.length_cons]
    have hp : (0:ℚ) < 1 / 2^r := by positivity
    by_cases he : w = 1
    · subst w
      simp only [beq_self_eq_true, if_true, ne_eq, not_true_eq_false, false_and,
        if_false, Nat.cast_add, Nat.cast_one, add_div]
      constructor
      · linarith [ih.1]
      constructor <;> linarith [ih.2.1, ih.2.2]
    · have hne : (w == 1) = false := by simp [he]
      simp only [hne, Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_zero,
        Nat.cast_one, add_div, he, ne_eq, not_false_eq_true, true_and]
      split <;> constructor <;> first | linarith [ih.1] | constructor <;> linarith [ih.2.1, ih.2.2]

lemma path_bounds (seed : List ℕ) :
  let push := fun (r j : ℕ) (l : List ℚ) =>
    let x := (row seed r)[j]?.getD 0
    l.map (fun w => ((sqfPart x : ℚ) / x) * w)
  let paths : ℕ → ℕ → List ℚ := Nat.rec
    (motive := fun _ => ℕ → List ℚ)
    (fun j => if 0 < seed[j]?.getD 0 then [1] else [])
    (fun r prev j => match j with
      | 0 => push r 0 (prev 0)
      | i+1 => push r i (prev i) ++ push r (i+1) (prev (i+1)))
  ∀ r j : ℕ,
    let l := paths r j
    let x := (row seed r)[j]?.getD 0
    l.length ≤ 2^r ∧ (∀ w ∈ l, 0 ≤ w) ∧
      l.sum ≤ (x:ℚ) ∧ (x:ℚ) ≤ (seed.sum:ℚ) * l.sum := by
  intro push paths r
  induction r with
  | zero =>
    intro j
    let x := seed[j]?.getD 0
    have le : x ≤ seed.sum := by
      unfold x
      cases h : seed[j]? with
      | none => exact Nat.zero_le _
      | some a => exact List.le_sum_of_mem (List.mem_iff_getElem?.mpr ⟨j,h⟩)
    by_cases h : 0 < x
    · have h₁ : (1:ℚ) ≤ x := by exact_mod_cast h
      have h₂ : (x:ℚ) ≤ seed.sum := by exact_mod_cast le
      change (if 0 < x then [1] else ([] : List ℚ)).length ≤ _ ∧ _
      simpa [paths, row, show 0 < seed[j]?.getD 0 from h, x] using
        (show (1:ℚ) ≤ (seed[j]?.getD 0 : ℕ) ∧ ((seed[j]?.getD 0 : ℕ):ℚ) ≤ seed.sum from ⟨h₁,h₂⟩)
    · have hx : seed[j]?.getD 0 = 0 := Nat.eq_zero_of_not_pos h
      simp [paths, row, hx]
  | succ r ih =>
    have step (i : ℕ) :
        let v := push r i (paths r i)
        let y := sqfPart ((row seed r)[i]?.getD 0)
        v.length ≤ 2^r ∧ (∀ w ∈ v, 0 ≤ w) ∧ v.sum ≤ (y:ℚ) ∧
          (y:ℚ) ≤ (seed.sum:ℚ) * v.sum := by
      obtain ⟨hlen,hnon,hx⟩ := ih i
      refine ⟨by simpa only [push,List.length_map] using hlen, ?_, through_cell hx⟩
      intro w hw
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      exact mul_nonneg (by positivity) (hnon z hz)
    intro j
    cases j with
    | zero =>
      have hh := step 0
      rw [row,first_cell]
      exact ⟨hh.1.trans (by rw [pow_succ]; omega),hh.2⟩
    | succ i =>
      obtain ⟨la,ha,ca,da⟩ := step i
      obtain ⟨lb,hb,cb,db⟩ := step (i+1)
      let A := push r i (paths r i)
      let B := push r (i+1) (paths r (i+1))
      change (A ++ B).length ≤ 2^(r+1) ∧ (∀ w ∈ A ++ B, 0 ≤ w) ∧
        (A ++ B).sum ≤ (((row seed (r+1))[i+1]?.getD 0 : ℕ):ℚ) ∧
        (((row seed (r+1))[i+1]?.getD 0 : ℕ):ℚ) ≤ (seed.sum:ℚ) * (A ++ B).sum
      rw [row,later_cell,List.length_append,pow_succ,List.sum_append,Nat.cast_add,mul_add]
      refine ⟨?_,?_,add_le_add ca cb,add_le_add da db⟩
      · simpa only [Nat.mul_two] using Nat.add_le_add la lb
      · intro w hw
        exact (List.mem_append.mp hw).elim (ha w) (hb w)

/-- Uniformly bound the number of paths reaching a cell without loss. -/
def H1 : Prop :=
  ∀ seed : List ℕ, seed ≠ [] → (∀ x ∈ seed, 0 < x) →
  let push := fun (r j : ℕ) (l : List ℚ) =>
    let x := (row seed r)[j]?.getD 0
    l.map (fun w => ((sqfPart x : ℚ) / x) * w)
  let paths : ℕ → ℕ → List ℚ := Nat.rec
    (motive := fun _ => ℕ → List ℚ)
    (fun j => if 0 < seed[j]?.getD 0 then [1] else [])
    (fun r prev j => match j with
      | 0 => push r 0 (prev 0)
      | i+1 => push r i (prev i) ++ push r (i+1) (prev (i+1)))
  ∃ K : ℚ, ∀ r j : ℕ, ((paths r j).count 1 : ℚ) ≤ K

/-- Only bound the mass of paths that lost some weight but retain more
than the reciprocal of the total binary path bound. -/
def H2 : Prop :=
  ∀ seed : List ℕ, seed ≠ [] → (∀ x ∈ seed, 0 < x) →
  let push := fun (r j : ℕ) (l : List ℚ) =>
    let x := (row seed r)[j]?.getD 0
    l.map (fun w => ((sqfPart x : ℚ) / x) * w)
  let paths : ℕ → ℕ → List ℚ := Nat.rec
    (motive := fun _ => ℕ → List ℚ)
    (fun j => if 0 < seed[j]?.getD 0 then [1] else [])
    (fun r prev j => match j with
      | 0 => push r 0 (prev 0)
      | i+1 => push r i (prev i) ++ push r (i+1) (prev (i+1)))
  ∃ K : ℚ, ∀ r j : ℕ,
    ((paths r j).map (fun w => if w ≠ 1 ∧ 1 / (2:ℚ)^r < w then w else 0)).sum ≤ K

lemma necessary (h : type_of% @OMA.S_mo_326138.main) : H1 ∧ H2 := by
  constructor
  · intro seed hne hp
    obtain ⟨m,hm⟩ := h seed hne hp
    refine ⟨m,?_⟩
    intro r j
    obtain ⟨_,hn,ha,_⟩ := path_bounds seed r j
    refine (split_mass _ r hn).1.trans (ha.trans ?_)
    have hl : (row seed r)[j]?.getD 0 ≤ m := by
      cases h' : (row seed r)[j]? with
      | none => exact Nat.zero_le _
      | some a => exact (hm r a (List.mem_iff_getElem?.mpr ⟨j,h'⟩)).le
    exact_mod_cast hl
  · intro seed hne hp
    obtain ⟨m,hm⟩ := h seed hne hp
    refine ⟨m,?_⟩
    intro r j
    obtain ⟨_,hn,ha,_⟩ := path_bounds seed r j
    refine (split_mass _ r hn).2.1.trans (ha.trans ?_)
    have hl : (row seed r)[j]?.getD 0 ≤ m := by
      cases h' : (row seed r)[j]? with
      | none => exact Nat.zero_le _
      | some a => exact (hm r a (List.mem_iff_getElem?.mpr ⟨j,h'⟩)).le
    exact_mod_cast hl

theorem main : H1 → H2 → type_of% @OMA.S_mo_326138.main := by
  intro one mid seed hne hp
  obtain ⟨A,hA⟩ := one seed hne hp
  obtain ⟨B,hB⟩ := mid seed hne hp
  obtain ⟨m,hm⟩ := exists_nat_gt ((seed.sum:ℚ) * (A+B+1))
  refine ⟨m,?_⟩
  intro r x hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨hlen,hn,_,hb⟩ := path_bounds seed r j
  have he := (split_mass _ r hn).2.2
  have tail {l : List ℚ} (hl : l.length ≤ 2^r) :
      (l.length : ℚ) / 2^r ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (2:ℚ)^r)).mpr
    exact_mod_cast hl
  have mass := he.trans (add_le_add (add_le_add (hA r j) (hB r j)) (tail hlen))
  have top := hb.trans (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _))
  have ht := top.trans_lt hm
  rw [hj] at ht
  change (x:ℚ) < m at ht
  exact_mod_cast ht

end OMA.R_mo_326138_R1
