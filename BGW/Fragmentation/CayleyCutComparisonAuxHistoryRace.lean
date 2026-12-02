/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialResidual
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Probability of a fixed sequence of finite exponential races with fresh activations. -/

@[expose] public section

namespace BGW.Fragmentation.CayleyCutComparisonAux.HistoryRace

open MeasureTheory ProbabilityTheory BGW.Probability Set
open scoped ENNReal BigOperators

noncomputable section

universe u

private abbrev iidClocks (L : Type*) [Fintype L] (lam : ℝ) : Measure (L → ℝ) :=
  Measure.pi fun _ => expMeasure lam

private def clockAfter {L : Type u} [DecidableEq L] (A : Finset L) (w : A)
    (c : L → ℝ) (i : {i : L // i ≠ w.val}) : ℝ :=
  if i.val ∈ A then c i.val - c w.val else c i.val

private theorem fixed_race_update {L : Type u} [Fintype L] [DecidableEq L]
    (A : Finset L) (w : A) {lam : ℝ} (hlam : 0 < lam) :
    ((iidClocks L lam).restrict {c | (fun j : A => c j.val) ∈ clockWins w}).map
      (clockAfter A w) = (A.card : ℝ≥0∞)⁻¹ • iidClocks {i : L // i ≠ w.val} lam := by
  classical
  let R := {i : L // i ≠ w.val}
  let Ai := {j : A // j ≠ w}
  let Ao := {j : L // j ∉ A}
  let p (i : R) := i.val ∈ A
  let ea : Ai ≃ Subtype p :=
    ⟨fun j => ⟨⟨j.val.val, fun eq => j.property (Subtype.ext eq)⟩, j.val.property⟩,
      fun i => ⟨⟨i.val.val, i.property⟩, fun eq => i.val.property (congrArg Subtype.val eq)⟩,
      fun _ => rfl, fun _ => rfl⟩
  let eo : Ao ≃ {i : R // ¬p i} :=
    ⟨fun j => ⟨⟨j.val, fun eq => j.property (eq.symm ▸ w.property)⟩, j.property⟩,
      fun i => ⟨i.val.val, i.property⟩, fun _ => rfl, fun _ => rfl⟩
  let splitAll := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ) (fun j => j ∈ A)
  let splitReduced := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : R => ℝ) p
  let assemble (z : (Ai → ℝ) × (Ao → ℝ)) : R → ℝ :=
    splitReduced.symm
      (MeasurableEquiv.piCongrLeft (fun _ : Subtype p => ℝ) ea z.1,
        MeasurableEquiv.piCongrLeft (fun _ : {i : R // ¬p i} => ℝ) eo z.2)
  let _ := isProbabilityMeasure_expMeasure hlam
  let P (X : Type u) [Fintype X] := iidClocks X lam
  have ha := measurePreserving_piCongrLeft (fun _ : Subtype p => expMeasure lam) ea
  have ho := measurePreserving_piCongrLeft (fun _ : {i : R // ¬p i} => expMeasure lam) eo
  have hs := measurePreserving_piEquivPiSubtypeProd (fun _ : R => expMeasure lam) p
  have hassemble : MeasurePreserving assemble ((P Ai).prod (P Ao)) (P R) :=
    (hs.symm splitReduced).comp (ha.prod ho)
  let W : Set ((A → ℝ) × (Ao → ℝ)) := clockWins w ×ˢ univ
  have hW : MeasurableSet W := (measurableSet_clockWins w).prod MeasurableSet.univ
  have hsplit : ((P L).restrict {c | (fun j : A => c j.val) ∈ clockWins w}).map splitAll =
      ((P A).restrict (clockWins w)).prod (P Ao) := by
    have he : {c | (fun j : A => c j.val) ∈ clockWins w} = splitAll ⁻¹' W := by
      ext c
      simp only [W, mem_preimage, mem_prod, mem_univ, and_true]
      rfl
    have hm : (P L).map splitAll = (P A).prod (P Ao) := by
      rw [(measurePreserving_piEquivPiSubtypeProd (fun _ : L => expMeasure lam)
        (fun j => j ∈ A)).map_eq]
      apply congrArg₂ Measure.prod <;> congr 1; exact Subsingleton.elim _ _
    rw [he, ← Measure.restrict_map splitAll.measurable hW, hm]
    change ((P A).prod (P Ao)).restrict (clockWins w ×ˢ univ) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  let g (t : A → ℝ) (j : Ai) := t j.val - t w
  have hg : Measurable g := Measurable.of_eval fun j =>
    (measurable_pi_apply j.val).sub (measurable_pi_apply w)
  let C := ENNReal.ofReal (lam / ∑ _ : A, lam)
  have hCard : 0 < A.card := Finset.card_pos.mpr ⟨w.val, w.property⟩
  have hRate : 0 < ∑ _ : A, lam := by
    let _ : Nonempty A := ⟨w⟩
    exact Finset.sum_pos (fun _ _ => hlam) Finset.univ_nonempty
  have hC : C = (A.card : ℝ≥0∞)⁻¹ := by
    have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast hCard.ne'
    unfold C
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
    have he : lam / ((A.card : ℝ) * lam) = (A.card : ℝ)⁻¹ := by
      field_simp [hlam.ne', hcard]
    rw [he, ← one_div, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, one_div]
  have hgmap : ((P A).restrict (clockWins w)).map g = C • P Ai := by
    let _ := isProbabilityMeasure_expMeasure hRate
    change ((P A).restrict (clockWins w)).map (Prod.snd ∘ winnerResidual w) = _
    rw [← Measure.map_map measurable_snd (measurable_winnerResidual w)]
    rw [independent_exponential_winner_residual_law (fun _ : A => lam) (fun _ => hlam) w,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, measure_univ,
      one_smul]
    congr 1
    congr 1; exact Subsingleton.elim _ _
  have he : clockAfter A w = assemble ∘ Prod.map g id ∘ splitAll := by
    funext c i
    by_cases hi : p i
    · change i.val ∈ A at hi
      simp [clockAfter, assemble, splitReduced, splitAll, p, hi, ea, g,
        MeasurableEquiv.coe_piCongrLeft]
      rfl
    · change i.val ∉ A at hi
      simp [clockAfter, assemble, splitReduced, splitAll, p, hi, eo,
        MeasurableEquiv.coe_piCongrLeft]
      rfl
  rw [he, ← Function.comp_assoc,
    ← Measure.map_map (hassemble.measurable.comp (hg.prodMap measurable_id)) splitAll.measurable,
    hsplit,
    ← Measure.map_map hassemble.measurable (hg.prodMap measurable_id), ← Measure.map_prod_map,
    hgmap, Measure.map_id, Measure.prod_smul_left,
    Measure.map_smul _ hassemble.measurable.aemeasurable, hassemble.map_eq, hC]
  all_goals first | exact hg | exact measurable_id

/-- A finite race with a designated winning coordinate. -/
abbrev Race {L : Type u} := Σ A : Finset L, A

private def completeVector {L : Type u} [DecidableEq L] (w : L)
    (r : {i : L // i ≠ w} → ℝ) (i : L) : ℝ :=
  if hi : i ≠ w then r ⟨i, hi⟩ else 0

/-- The nonwinning residual clocks after one designated jump. -/
@[no_expose] def afterRace {L : Type u} [DecidableEq L] (a : Race (L := L)) :
    (L → ℝ) → L → ℝ :=
  completeVector a.2.val ∘ clockAfter a.1 a.2

/-- Source vectors realizing all designated winners of a prescribed sequence. -/
def recipeSet {L : Type u} [DecidableEq L] : List (Race (L := L)) → Set (L → ℝ)
  | [] => univ
  | a :: as => {c | (fun j : a.1 => c j.val) ∈ clockWins a.2 ∧ afterRace a c ∈ recipeSet as}

private theorem measurable_completeVector {L : Type u} [DecidableEq L] (w : L) :
    Measurable (completeVector w) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun c : ({j : L // j ≠ w} → ℝ) =>
    if hi : i ≠ w then c ⟨i, hi⟩ else (0 : ℝ))
  by_cases hi : i ≠ w
  · simp only [dite_eq_left hi]
    exact measurable_pi_apply _
  · simp only [dite_eq_right hi]
    exact measurable_const

private theorem measurable_clockAfter {L : Type u} [DecidableEq L] (A : Finset L) (w : A) :
    Measurable (clockAfter A w) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun c : L → ℝ => if i.val ∈ A then c i.val - c w.val else c i.val)
  by_cases hi : i.val ∈ A
  · simp only [ite_eq_left hi]
    exact (measurable_pi_apply i.val).sub (measurable_pi_apply w.val)
  · simp only [ite_eq_right hi]
    exact measurable_pi_apply _

private theorem measurableSet_recipeSet {L : Type u} [DecidableEq L]
    (as : List (Race (L := L))) : MeasurableSet (recipeSet as) := by
  induction as with
  | nil => exact MeasurableSet.univ
  | cons a as ih =>
    exact ((measurableSet_clockWins a.2).preimage
      (Measurable.of_eval fun j => measurable_pi_apply (j : a.1).val)).inter
        (ih.preimage ((measurable_completeVector _).comp (measurable_clockAfter _ _)))

/-- A prescribed sequence only reads coordinates that are active in some race. -/
theorem recipeSet_congr {L : Type u} [DecidableEq L] (as : List (Race (L := L))) :
    ∀ c d : L → ℝ, (∀ a ∈ as, ∀ j ∈ a.1, c j = d j) →
      (c ∈ recipeSet as ↔ d ∈ recipeSet as) := by
  induction as with
  | nil => simp [recipeSet]
  | cons a as ih =>
    intro c d h
    change ((fun j : a.1 => c j.val) ∈ clockWins a.2 ∧ afterRace a c ∈ recipeSet as) ↔
      ((fun j : a.1 => d j.val) ∈ clockWins a.2 ∧ afterRace a d ∈ recipeSet as)
    have hfirst : (fun j : a.1 => c j.val) = (fun j : a.1 => d j.val) :=
      funext fun j => h a List.mem_cons_self _ j.property
    rw [hfirst]
    refine and_congr_right (fun _ => ih _ _ fun b hb j hj => ?_)
    have hcd := h b (List.mem_cons_of_mem _ hb) j hj
    have hw := h a List.mem_cons_self a.2.val a.2.property
    simp [afterRace, completeVector, clockAfter, hcd, hw]

/-- A sequence that never reactivates a past winner has probability equal to the product
of its inverse active-set sizes. -/
theorem measure_recipeSet {L : Type u} [Fintype L] [DecidableEq L] {lam : ℝ}
    (hlam : 0 < lam) (as : List (Race (L := L)))
    (hf : as.Pairwise fun a b => a.2.val ∉ b.1) :
    (Measure.pi fun _ : L => expMeasure lam) (recipeSet as) =
      (as.map fun a => (a.1.card : ℝ≥0∞)⁻¹).prod := by
  classical
  let _ := isProbabilityMeasure_expMeasure hlam
  induction as with
  | nil => exact measure_univ
  | cons a as ih =>
    obtain ⟨hf, has⟩ := List.pairwise_cons.mp hf
    let W : Set (L → ℝ) := {c | (fun j : a.1 => c j.val) ∈ clockWins a.2}
    let Y := completeVector a.2.val ⁻¹' recipeSet as
    have hY : MeasurableSet Y :=
      (measurableSet_recipeSet as).preimage (measurable_completeVector _)
    have hweq : recipeSet (a :: as) = clockAfter a.1 a.2 ⁻¹' Y ∩ W := by
      ext c
      exact and_comm
    have hrest : iidClocks {j : L // j ≠ a.2.val} lam Y = iidClocks L lam (recipeSet as) := by
      let F (c : L → ℝ) (j : {j : L // j ≠ a.2.val}) := c j.val
      have hF : Measurable F := Measurable.of_eval fun j => measurable_pi_apply j.val
      have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : L => expMeasure lam)
        (fun j => j ≠ a.2.val)
      let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ) (fun j => j ≠ a.2.val)
      have hmap : (iidClocks L lam).map F = iidClocks {j : L // j ≠ a.2.val} lam := by
        change (iidClocks L lam).map (Prod.fst ∘ E) = _
        rw [← Measure.map_map measurable_fst E.measurable, hsplit.map_eq,
          Measure.map_fst_prod, measure_univ, one_smul]
      have hpre : F ⁻¹' Y = recipeSet as := by
        ext c
        change completeVector a.2.val (F c) ∈ recipeSet as ↔ c ∈ recipeSet as
        exact recipeSet_congr as _ _ (fun b hb j hj => by
          have hne : j ≠ a.2.val := fun h => hf b hb (h ▸ hj)
          simp [completeVector, hne, F])
      rw [← hmap, Measure.map_apply hF hY, hpre]
    change iidClocks L lam (recipeSet (a :: as)) = _
    rw [hweq, ← Measure.restrict_apply (hY.preimage (measurable_clockAfter _ _)),
      ← Measure.map_apply (measurable_clockAfter _ _) hY, fixed_race_update a.1 a.2 hlam,
      Measure.smul_apply, smul_eq_mul, hrest, ih has]
    rfl

/-- Inactive coordinates keep their source values at this jump. -/
theorem afterRace_of_not_mem {L : Type u} [DecidableEq L] (a : Race (L := L))
    (c : L → ℝ) {j : L} (hj : j ∉ a.1) :
    afterRace a c j = c j := by
  have hn : j ≠ a.2.val := fun h => hj (h.symm ▸ a.2.property)
  simp [afterRace, completeVector, clockAfter, hn, hj]

/-- A continuing coordinate is reduced by the winning holding time. -/
theorem afterRace_of_mem {L : Type u} [DecidableEq L] (a : Race (L := L))
    (c : L → ℝ) {j : L} (hj : j ∈ a.1) (hne : j ≠ a.2.val) :
    afterRace a c j = c j - c a.2.val := by
  simp [afterRace, completeVector, clockAfter, hne, hj]

/-- Prescribed sequences on disjoint coordinates can be checked independently. -/
theorem recipeSet_append {L : Type u} [DecidableEq L]
    (as bs : List (Race (L := L)))
    (hd : ∀ a ∈ as, ∀ b ∈ bs, Disjoint a.1 b.1) (c : L → ℝ) :
    c ∈ recipeSet (as ++ bs) ↔ c ∈ recipeSet as ∧ c ∈ recipeSet bs := by
  induction as generalizing c with
  | nil => simp [recipeSet]
  | cons a as ih =>
    change (_ ∧ afterRace a c ∈ recipeSet (as ++ bs)) ↔
      (_ ∧ afterRace a c ∈ recipeSet as) ∧ c ∈ recipeSet bs
    rw [ih (fun a ha => hd a (List.mem_cons_of_mem _ ha)), and_assoc]
    have h := recipeSet_congr bs (afterRace a c) c fun b hb _ hj =>
      afterRace_of_not_mem a c fun h => Finset.disjoint_left.mp (hd a (by simp) b hb) h hj
    exact and_congr_right (fun _ => and_congr_right (fun _ => h))

end

end BGW.Fragmentation.CayleyCutComparisonAux.HistoryRace
