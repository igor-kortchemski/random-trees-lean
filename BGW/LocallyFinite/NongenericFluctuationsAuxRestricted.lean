/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
import all BGW.LocallyFinite.NongenericLocationAuxUniqueness
import Mathlib.MeasureTheory.Measure.Real

/-! Private unique-maximum restriction for `NongenericFluctuations`. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericFluctuations

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal
open BGW.Probability.WordStatistics
open BGW.StableTrees.LeafConditioning

noncomputable section

variable {μ : Measure ℕ}

private def uniqueDegreeWord (ds : List ℕ) : Prop :=
  ds.countP (fun d => d = listMaxDegree ds) = 1

private def uniqueMaxTreeEvent : Set Tree :=
  finiteTreeEvent fun t : PlaneTree => t.maximalVertices.card = 1

private def uniqueMaxCountsEvent (n : ℕ) : Set (Fin n → ℕ) :=
  {ω | uniqueDegreeWord (List.ofFn ω)}

private lemma uniqueDegreeWord_perm {ds es : List ℕ} (h : ds.Perm es) :
    uniqueDegreeWord ds ↔ uniqueDegreeWord es := by
  simp only [uniqueDegreeWord, listMaxDegree_perm h, h.countP_eq]

private lemma uniqueDegreeWord_tree (t : PlaneTree) :
    t.maximalVertices.card = 1 ↔ uniqueDegreeWord t.degrees := by
  rw [uniqueDegreeWord, maximalVertices_card_eq_count, PlaneTree.maxDegree]

private lemma finiteDegreeEvent_inter_unique {q : PlaneTree → Prop} {Q : List ℕ → Prop}
    (hq : ∀ t, q t ↔ Q t.degrees) :
    finiteTreeEvent q ∩ uniqueMaxTreeEvent =
      finiteDegreeEvent (fun ds => Q ds ∧ uniqueDegreeWord ds) := by
  ext T
  constructor
  · rintro ⟨⟨t, rfl, ht⟩, hu⟩
    rw [uniqueMaxTreeEvent, toLocallyFinite_mem_finiteTreeEvent_iff] at hu
    exact ⟨t, rfl, (hq t).1 ht, (uniqueDegreeWord_tree t).1 hu⟩
  · rintro ⟨t, rfl, ht, hu⟩
    refine ⟨⟨t, rfl, (hq t).2 ht⟩, ?_⟩
    rw [uniqueMaxTreeEvent, toLocallyFinite_mem_finiteTreeEvent_iff]
    exact (uniqueDegreeWord_tree t).2 hu

private lemma tree_bridge_unique [IsProbabilityMeasure μ] (n : ℕ) :
    ((bienaymeLaw μ)[|sizeEvent n]).real uniqueMaxTreeEvent =
      (bridgeCountsLaw μ n).real (uniqueMaxCountsEvent n) := by
  have hset : uniqueMaxTreeEvent = finiteDegreeEvent uniqueDegreeWord := by
    ext T
    constructor
    · rintro ⟨t, rfl, ht⟩
      exact ⟨t, rfl, (uniqueDegreeWord_tree t).1 ht⟩
    · rintro ⟨t, rfl, ht⟩
      exact ⟨t, rfl, (uniqueDegreeWord_tree t).2 ht⟩
  rw [hset]
  simpa only [uniqueMaxCountsEvent, bridgeCountsLaw, measureReal_def] using
    congrArg ENNReal.toReal
      (bridge_degree_permutation_event μ uniqueDegreeWord
        (fun _ _ h => uniqueDegreeWord_perm h)).symm

private lemma tree_bridge_inter_unique [IsProbabilityMeasure μ] {n : ℕ}
    {q : PlaneTree → Prop} {Q : List ℕ → Prop} (hq : ∀ t, q t ↔ Q t.degrees)
    (hperm : ∀ ds es : List ℕ, ds.Perm es → (Q ds ↔ Q es)) :
    ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent q ∩ uniqueMaxTreeEvent) =
      (bridgeCountsLaw μ n).real
        ({ω | Q (List.ofFn ω)} ∩ uniqueMaxCountsEvent n) := by
  rw [finiteDegreeEvent_inter_unique hq]
  have hset : {ω | Q (List.ofFn ω)} ∩ uniqueMaxCountsEvent n =
      {ω | Q (List.ofFn ω) ∧ uniqueDegreeWord (List.ofFn ω)} := by
    ext ω
    rfl
  rw [hset]
  simpa only [uniqueMaxCountsEvent, bridgeCountsLaw, Set.mem_inter_iff,
    Set.mem_ofPred_eq, measureReal_def] using
    congrArg ENNReal.toReal
      (bridge_degree_permutation_event μ (fun ds => Q ds ∧ uniqueDegreeWord ds)
        (fun _ _ h => and_congr (hperm _ _ h) (uniqueDegreeWord_perm h))).symm

private lemma dist_measureReal_le_two_mul_one_sub_unique
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (P : Measure Ω) (Q : Measure Θ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A U : Set Ω) (E V : Set Θ) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hres : P.real (A ∩ U) = Q.real (E ∩ V)) (hu : P.real U = Q.real V)
    (hresrev : Q.real (E ∩ V) = P.real (A ∩ U)) (hurev : Q.real V = P.real U) :
    dist (P.real A) (Q.real E) ≤ 2 * (1 - P.real U) := by
  have hA := measureReal_inter_add_sdiff (μ := P) (s := A) hU
  have hE := measureReal_inter_add_sdiff (μ := Q) (s := E) hV
  have hErev := measureReal_inter_add_sdiff (μ := Q) (s := E) hV
  rw [hresrev] at hErev
  have hPU : P.real (A \ U) ≤ 1 - P.real U := by
    calc
      P.real (A \ U) ≤ P.real Uᶜ := measureReal_mono (fun _ h => h.2)
      _ = 1 - P.real U := by simp [measureReal_compl hU]
  have hQV : Q.real (E \ V) ≤ 1 - P.real U := by
    calc
      Q.real (E \ V) ≤ Q.real Vᶜ := measureReal_mono (fun _ h => h.2)
      _ = 1 - P.real U := by simp [measureReal_compl hV, hu]
  have hQVrev : Q.real (E \ V) ≤ 1 - P.real U := by
    calc
      Q.real (E \ V) ≤ Q.real Vᶜ := measureReal_mono (fun _ h => h.2)
      _ = 1 - P.real U := by simp [measureReal_compl hV, hurev]
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [measureReal_nonneg (μ := P) (s := A \ U),
      measureReal_nonneg (μ := Q) (s := E \ V)]
  · linarith only [hA, hErev, hPU, hQVrev,
      measureReal_nonneg (μ := P) (s := A \ U),
      measureReal_nonneg (μ := Q) (s := E \ V)]


end

end BGW.LocallyFinite.NongenericFluctuations
