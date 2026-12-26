import OMAReductions.R_decision_tree_vs_block_sensitivity_R1
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi

open OMA.S_decision_tree_vs_block_sensitivity

-- Query a finite set of coordinates on the subcube where the others
-- have prescribed values. In particular every function has a tree.
theorem treeExists {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    ∀ z : Fin n → Bool, ∃ t : DTree n, ∀ x : Fin n → Bool,
      (∀ j, j ∉ S → x j = z j) → t.eval x = f x := by
  induction S using Finset.induction_on with
  | empty =>
    intro z
    refine ⟨.leaf (f z), fun x h => ?_⟩
    have e : x = z := funext fun j => h j (by simp)
    rw [e]
    rfl
  | @insert i S hi ih =>
    intro z
    obtain ⟨l, hl⟩ := ih (Function.update z i false)
    obtain ⟨r, hr⟩ := ih (Function.update z i true)
    refine ⟨.node i l r, fun x h => ?_⟩
    have agree (b : Bool) (hx : x i = b) (j : Fin n) (hj : j ∉ S) :
        x j = Function.update z i b j := by
      by_cases hji : j = i
      · subst j
        simp [hx]
      · rw [Function.update_of_ne hji]
        exact h j (by simp [hji, hj])
    cases hx : x i
    · simpa [DTree.eval, hx] using hl x (agree false hx)
    · simpa [DTree.eval, hx] using hr x (agree true hx)

-- Each sensitive block consumes at least one distinct coordinate.
theorem blocksBound {n k : ℕ} {f : (Fin n → Bool) → Bool}
    (x : Fin n → Bool) (B : Fin k → Finset (Fin n))
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (sen : ∀ i, f (flip x (B i)) ≠ f x) : k ≤ n := by
  have hn (i : Fin k) : (B i).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    apply sen i
    apply congrArg f
    funext j
    simp [he, OMA.S_decision_tree_vs_block_sensitivity.flip]
  let g := fun i => (hn i).choose
  have hg (i) : g i ∈ B i := (hn i).choose_spec
  have inj : Function.Injective g := by
    intro i j e
    by_contra h
    exact Finset.disjoint_left.mp (dis i j h) (hg i) (e.symm ▸ hg j)
  simpa using Fintype.card_le_of_injective g inj

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_decision_tree_vs_block_sensitivity_R1.H1 := by
  classical
  intro n f
  let I := fun i : Fin n => ∃ x, f (flip x {i}) ≠ f x
  let m := Fintype.card {i // I i}
  let e : Fin m ≃ {i // I i} := (Fintype.equivFin _).symm
  let a := fun j => (e j).val
  have ha : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  let project := fun (x : Fin n → Bool) (j : Fin m) => x (a j)
  let extend := fun (y : Fin m → Bool) (i : Fin n) =>
    if h : I i then y (e.symm ⟨i,h⟩) else false
  have projected (y : Fin m → Bool) : project (extend y) = y := by
    funext j
    simp [project, extend, a, (e j).property]
  have same (x y : Fin n → Bool) (h : project x = project y) : f x = f y := by
    have aux (S : Finset (Fin n)) : ∀ z : Fin n → Bool,
        project z = project y → (∀ j, j ∉ S → z j = y j) → f z = f y := by
      induction S using Finset.induction_on with
      | empty =>
        intro z _ hz
        exact congrArg f (funext fun j => hz j (by simp))
      | @insert i S hi ih =>
        intro z hp hz
        by_cases hit : z i = y i
        · apply ih z hp
          intro j hj
          by_cases hji : j = i
          · exact hji.symm ▸ hit
          · exact hz j (by simp [hji, hj])
        have hni : ¬ I i := by
          intro hI
          have he := congrFun hp (e.symm ⟨i,hI⟩)
          apply hit
          simpa [project, a] using he
        have hfix : f (flip z {i}) = f z := by
          by_contra hn
          exact hni ⟨z, hn⟩
        rw [← hfix]
        apply ih
        · refine Eq.trans ?_ hp
          funext j
          have hji : a j ≠ i := fun hj => hni (hj ▸ (e j).property)
          simp [project, OMA.S_decision_tree_vs_block_sensitivity.flip, hji]
        · intro j hj
          by_cases hji : j = i
          · subst j
            simp only [OMA.S_decision_tree_vs_block_sensitivity.flip, Finset.mem_singleton, if_true]
            cases h1 : z i <;> cases h2 : y i <;> simp [h1, h2] at hit ⊢
          · simp [OMA.S_decision_tree_vs_block_sensitivity.flip, hji, hz j (by simp [hji, hj])]
    exact aux Finset.univ x h (by simp)
  -- Complementing the outputs, if necessary, makes the zero input false.
  let norm : Bool → Bool := fun b => if f (fun _ => false) then !b else b
  have inv : Function.Involutive norm := by
    intro b
    cases hv : f (fun _ => false) <;> simp [norm, hv]
  let g := fun y => norm (f (extend y))
  have eq (x) : g (project x) = norm (f x) := congrArg norm (same _ _ (projected _))
  refine ⟨m, g, ?_, ?_, ?_, ?_⟩
  · have hz := eq (fun _ => false)
    change g (fun _ => false) = _ at hz
    rw [hz]
    cases hv : f (fun _ => false) <;> simp [norm, hv]
  · intro j
    obtain ⟨x, hx⟩ := (e j).property
    have he : flip (project x) {j} = project (flip x {a j}) := by
      funext k
      simp [project, OMA.S_decision_tree_vs_block_sensitivity.flip, ha.eq_iff]
    refine ⟨project x, ?_⟩
    rw [he, eq, eq]
    exact fun h => hx (inv.injective h)
  · have lift (t : DTree m) : ∃ T : DTree n, T.depth = t.depth ∧
        ∀ x, T.eval x = norm (t.eval (project x)) := by
      induction t with
      | leaf b => exact ⟨.leaf (norm b), rfl, fun _ => rfl⟩
      | node i l r hl hr =>
        obtain ⟨L, hL, el⟩ := hl
        obtain ⟨R, hR, er⟩ := hr
        refine ⟨.node (a i) L R, by simp [DTree.depth, hL, hR], ?_⟩
        intro x
        simp only [DTree.eval, el, er]
        change (if x (a i) then _ else _) = norm (if x (a i) then _ else _)
        split <;> rfl
    unfold D
    apply Nat.sInf_le
    obtain ⟨t, ht⟩ := treeExists g Finset.univ (fun _ => false)
    have mem := Nat.sInf_mem (s := {d | ∃ t : DTree m, t.depth ≤ d ∧ ∀ x, t.eval x = g x})
      ⟨t.depth, t, le_rfl, fun x => ht x (by simp)⟩
    obtain ⟨t', hmin, hval⟩ := mem
    obtain ⟨T, hd, he⟩ := lift t'
    refine ⟨T, hd.le.trans hmin, fun x => ?_⟩
    rw [he, hval, eq, inv (f x)]
  · unfold bs
    apply csSup_le
    · exact ⟨0, fun _ => false, fun _ => ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rintro k ⟨x, B, dis, sen⟩
    apply le_csSup
    · refine ⟨n, ?_⟩
      rintro l ⟨y, C, hd, hs⟩
      exact blocksBound y C hd hs
    refine ⟨extend x, fun i => (B i).image a, ?_, ?_⟩
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hw
      exact Finset.disjoint_left.mp (dis i j hij) hu (ha he ▸ hv)
    · intro i
      have hp : project (flip (extend x) ((B i).image a)) = flip x (B i) := by
        funext j
        have h := congrFun (projected x) j
        change extend x (a j) = x j at h
        simp [project, OMA.S_decision_tree_vs_block_sensitivity.flip, h, ha.mem_finset_image]
      intro h
      apply sen i
      rw [← hp, eq, h]
