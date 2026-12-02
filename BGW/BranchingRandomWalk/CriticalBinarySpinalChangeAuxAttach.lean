/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.Independence.InfinitePi
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxSelection

/-!
# Independent sibling fields for the assembled critical binary spine

Once the marked litters are fixed, the stopped data are fixed. Distinct active sibling
subtrees use disjoint coordinates of the independent background field.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.LocallyFinite BGW.Probability

private theorem binarySpinal_take_sibling_append (spine : ℕ → ℕ) (k j : ℕ) (v : Address) :
    ((binarySpinalSpineAddress spine k ++ [j]) ++ v).take (k + 1) =
      binarySpinalSpineAddress spine k ++ [j] := by
  apply List.take_left'
  simp [binarySpinal_length_spineAddress]

private theorem binarySpinal_take_later_sibling (spine : ℕ → ℕ) {k l : ℕ} (hkl : k < l)
    (j : ℕ) (v : Address) :
    ((binarySpinalSpineAddress spine l ++ [j]) ++ v).take (k + 1) =
      binarySpinalSpineAddress spine k ++ [spine k] := by
  rw [List.append_assoc, List.take_append_of_le_length
    (by simpa only [binarySpinal_length_spineAddress] using Nat.succ_le_of_lt hkl),
    binarySpinal_take_spineAddress spine hkl, binarySpinalSpineAddress]

private theorem binarySpinal_spinalField_sibling (seq : ℕ → BinarySpinalMarkedStep) (ω : ReproductionField)
    (k j : ℕ) (hj : j ≠ (seq k).2) (v : Address) :
    binarySpinalField seq ω ((binarySpinalSpineAddress (fun i => (seq i).2) k ++ [j]) ++ v) =
      ω ((binarySpinalSpineAddress (fun i => (seq i).2) k ++ [j]) ++ v) := by
  let s : ℕ → ℕ := fun i => (seq i).2
  let a := (binarySpinalSpineAddress s k ++ [j]) ++ v
  apply ite_eq_right
  intro h
  have hle : k + 1 ≤ a.length := by simp [a, binarySpinal_length_spineAddress]
  have ht : a.take (k + 1) = (binarySpinalSpineAddress s a.length).take (k + 1) :=
    congrArg (List.take (k + 1)) h
  rw [binarySpinal_take_spineAddress s hle, binarySpinalSpineAddress] at ht
  rw [show a.take (k + 1) = _ from binarySpinal_take_sibling_append s k j v] at ht
  exact hj (by simpa only [List.append_right_inj, List.cons.injEq, and_true] using ht)

private theorem binarySpinal_sibling_address_injective (spine : ℕ → ℕ) (A : Set (ℕ × ℕ))
    (hA : ∀ kj ∈ A, kj.2 ≠ spine kj.1) :
    Function.Injective (fun p : A × Address =>
      (binarySpinalSpineAddress spine p.1.val.1 ++ [p.1.val.2]) ++ p.2) := by
  rintro ⟨⟨⟨k, j⟩, hk⟩, u⟩ ⟨⟨⟨l, i⟩, hl⟩, v⟩ h
  change (binarySpinalSpineAddress spine k ++ [j]) ++ u =
    (binarySpinalSpineAddress spine l ++ [i]) ++ v at h
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have ht := congrArg (List.take (k + 1)) h
    rw [binarySpinal_take_sibling_append, binarySpinal_take_later_sibling spine hkl] at ht
    exact (hA (k, j) hk (by simpa only [List.append_right_inj, List.cons.injEq, and_true]
      using ht)).elim
  · simp only [List.append_assoc, List.singleton_append, List.append_right_inj,
      List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · have ht := congrArg (List.take (l + 1)) h.symm
    rw [binarySpinal_take_sibling_append, binarySpinal_take_later_sibling spine hlk] at ht
    exact (hA (l, i) hl (by simpa only [List.append_right_inj, List.cons.injEq, and_true]
      using ht)).elim

private theorem binarySpinal_original_siblings_law (spine : ℕ → ℕ) (A : Set (ℕ × ℕ))
    (hA : ∀ kj ∈ A, kj.2 ≠ spine kj.1) :
    (fieldLaw sharedShiftCriticalBinaryLaw).map
      (fun ω (kj : A) (v : Address) =>
        ω ((binarySpinalSpineAddress spine kj.val.1 ++ [kj.val.2]) ++ v)) =
    Measure.infinitePi (fun _ : A => fieldLaw sharedShiftCriticalBinaryLaw) := by
  let a (p : A × Address) :=
    (binarySpinalSpineAddress spine p.1.val.1 ++ [p.1.val.2]) ++ p.2
  let F (ω : ReproductionField) (p : A × Address) := ω (a p)
  let e := MeasurableEquiv.curry A Address Reproduction
  have hF : Measurable F := Measurable.of_eval fun p => measurable_pi_apply (a p)
  change (fieldLaw sharedShiftCriticalBinaryLaw).map (e ∘ F) = _
  rw [← Measure.map_map e.measurable hF]
  have hmap : (fieldLaw sharedShiftCriticalBinaryLaw).map F =
      Measure.infinitePi fun _ : A × Address => sharedShiftCriticalBinaryLaw :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Address =>
      sharedShiftCriticalBinaryLaw) (binarySpinal_sibling_address_injective spine A hA)
  rw [hmap]
  exact Measure.infinitePi_map_curry (fun (_ : A) (_ : Address) => sharedShiftCriticalBinaryLaw)

private def binarySpinal_completeSiblingFields (A : Set (ℕ × ℕ)) (f : A → ReproductionField) :
    (ℕ × ℕ) → ReproductionField :=
  fun i => if hi : i ∈ A then f ⟨i, hi⟩ else binarySpinal_criticalEmptyField

private theorem measurable_binarySpinal_completeSiblingFields (A : Set (ℕ × ℕ)) :
    Measurable (binarySpinal_completeSiblingFields A) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ A
  · simpa only [binarySpinal_completeSiblingFields, dite_eq_left hi] using
      (measurable_pi_apply (⟨i, hi⟩ : A) :
        Measurable (fun f : A → ReproductionField => f ⟨i, hi⟩))
  · simp only [binarySpinal_completeSiblingFields, dite_eq_right hi]
    exact measurable_const

private theorem binarySpinal_completeSiblingFields_law (A : Set (ℕ × ℕ)) :
    (Measure.infinitePi (fun _ : A => fieldLaw sharedShiftCriticalBinaryLaw)).map
        (binarySpinal_completeSiblingFields A) =
      Measure.infinitePi (fun i => if i ∈ A then fieldLaw sharedShiftCriticalBinaryLaw
        else Measure.dirac binarySpinal_criticalEmptyField) := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let _ : ∀ i : ℕ × ℕ, IsProbabilityMeasure
      (if i ∈ A then μ else Measure.dirac binarySpinal_criticalEmptyField) := fun _ => by
    split_ifs <;> infer_instance
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_binarySpinal_completeSiblingFields A)
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases ho : ∀ i ∈ s, i ∉ A → binarySpinal_criticalEmptyField ∈ t i
  · let sa : Finset A := s.subtype (· ∈ A)
    have heq : binarySpinal_completeSiblingFields A ⁻¹' ((s : Set (ℕ × ℕ)).pi t) =
        (sa : Set A).pi (fun i => t i.val) := by
      ext f
      constructor
      · intro hf i hi
        have h := hf i.val (Finset.mem_subtype.mp hi)
        simpa only [binarySpinal_completeSiblingFields, dite_eq_left i.property] using h
      · intro hf i hi
        by_cases ha : i ∈ A
        · simpa only [binarySpinal_completeSiblingFields, dite_eq_left ha] using
            hf ⟨i, ha⟩ (Finset.mem_subtype.mpr hi)
        · simpa only [binarySpinal_completeSiblingFields, dite_eq_right ha] using ho i hi ha
    rw [heq, Measure.infinitePi_pi _ (fun i _ => ht i.val)]
    change (∏ i ∈ s.subtype (· ∈ A), μ (t i.val)) = _
    rw [Finset.prod_subtype_eq_prod_filter (s := s) (fun i : ℕ × ℕ => μ (t i)),
      Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases ha : i ∈ A
    · simp [ha, μ]
    · simp [ha, Measure.dirac_apply' _ (ht i), ho i hi ha]
  · push Not at ho
    obtain ⟨i, hi, ha, ht'⟩ := ho
    have hempty : binarySpinal_completeSiblingFields A ⁻¹' ((s : Set (ℕ × ℕ)).pi t) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have h := hf i hi
      exact ht' (by simpa only [binarySpinal_completeSiblingFields, dite_eq_right ha] using h)
    rw [hempty, measure_empty]
    symm
    exact Finset.prod_eq_zero hi (by simp [ha, Measure.dirac_apply' _ (ht i), ht'])

private def binarySpinalStoppedDataFromSteps (L x : ℝ) (seq : ℕ → BinarySpinalMarkedStep) :
    binarySpinal_CriticalStoppedSpineData :=
  binarySpinal_criticalStoppedSpineData L x (binarySpinalAssemble (seq, binarySpinal_criticalEmptyField))

private theorem binarySpinalStoppedDataFromSteps_eq (L x : ℝ) (seq : ℕ → BinarySpinalMarkedStep)
    (ω : ReproductionField) :
    binarySpinal_criticalStoppedSpineData L x (binarySpinalAssemble (seq, ω)) =
      binarySpinalStoppedDataFromSteps L x seq := by
  have hTime (f : ReproductionField) :
      binarySpinal_criticalUpperSpineTime L x (binarySpinalAssemble (seq, f)) =
        sInf {n | L < walkPositions x (fun k => binarySpinalMarkedIncrement (seq k)) n} := by
    unfold binarySpinal_criticalUpperSpineTime binarySpinal_criticalMarkedPosition
    congr 1
    ext n
    change L < position x (binarySpinalField seq f)
      (binarySpinal_criticalSpineAddress (fun k => (seq k).2) n) ↔ _
    rw [← binarySpinalSpineAddress_eq_criticalSpineAddress, binarySpinal_position_spine]
    rfl
  have he (f : ReproductionField) (n : ℕ) :
      (binarySpinalAssemble (seq, f)).1
        (binarySpinal_criticalSpineAddress (binarySpinalAssemble (seq, f)).2 n) = (seq n).1 := by
    rw [← binarySpinalSpineAddress_eq_criticalSpineAddress]
    change binarySpinalField seq f (binarySpinalSpineAddress (fun k => (seq k).2) n) = _
    simp [binarySpinalField, binarySpinal_length_spineAddress]
  unfold binarySpinalStoppedDataFromSteps binarySpinal_criticalStoppedSpineData
  simp_rw [hTime, he]
  rfl

private theorem binarySpinalOffSpineFields_givenSteps (L x : ℝ) (seq : ℕ → BinarySpinalMarkedStep) :
    let d := binarySpinalStoppedDataFromSteps L x seq
    (fieldLaw sharedShiftCriticalBinaryLaw).map
      (fun ω => binarySpinal_criticalOffSpineFields L x (binarySpinalAssemble (seq, ω))) =
      binarySpinal_criticalOffSpineProductLaw d := by
  intro d
  let s : ℕ → ℕ := fun i => (seq i).2
  let A : Set (ℕ × ℕ) := {kj | binarySpinal_criticalOffSpineSibling d kj}
  let g (ω : ReproductionField) (kj : A) (v : Address) :=
    ω ((binarySpinalSpineAddress s kj.val.1 ++ [kj.val.2]) ++ v)
  have hg : Measurable g := Measurable.of_eval fun kj => Measurable.of_eval fun v =>
    measurable_pi_apply ((binarySpinalSpineAddress s kj.val.1 ++ [kj.val.2]) ++ v)
  have hA (kj : ℕ × ℕ) (hk : kj ∈ A) : kj.2 ≠ s kj.1 := by
    have h := hk.2.2.1
    change kj.2 ≠ (if kj.1 < d.1 then s kj.1 else 0) at h
    rwa [ite_eq_left hk.1] at h
  have he (ω : ReproductionField) :
      binarySpinal_criticalOffSpineFields L x (binarySpinalAssemble (seq, ω)) =
        binarySpinal_completeSiblingFields A (g ω) := by
    funext kj
    unfold binarySpinal_criticalOffSpineFields
    rw [binarySpinalStoppedDataFromSteps_eq]
    by_cases hk : kj ∈ A
    · simp only [binarySpinal_completeSiblingFields, dite_eq_left hk,
        ite_eq_left (show binarySpinal_criticalOffSpineSibling
          (binarySpinalStoppedDataFromSteps L x seq) kj from hk)]
      funext v
      rw [binarySpinal_criticalDescendantField_apply, ← binarySpinalSpineAddress_eq_criticalSpineAddress]
      exact binarySpinal_spinalField_sibling seq ω kj.1 kj.2 (hA kj hk) v
    · simp only [binarySpinal_completeSiblingFields, dite_eq_right hk,
        ite_eq_right (show ¬binarySpinal_criticalOffSpineSibling
          (binarySpinalStoppedDataFromSteps L x seq) kj from hk)]
  simp_rw [he]
  change (fieldLaw sharedShiftCriticalBinaryLaw).map (binarySpinal_completeSiblingFields A ∘ g) = _
  rw [← Measure.map_map (measurable_binarySpinal_completeSiblingFields A) hg,
    binarySpinal_original_siblings_law s A hA]
  exact binarySpinal_completeSiblingFields_law A

private theorem binarySpinal_assembled_offSpine_attach (L x : ℝ) (P : Measure (ℕ → BinarySpinalMarkedStep)) :
    let Q := (P.prod (fieldLaw sharedShiftCriticalBinaryLaw)).map binarySpinalAssemble
    Q.map (fun m => (binarySpinal_criticalStoppedSpineData L x m,
        binarySpinal_criticalOffSpineFields L x m)) =
      (Q.map (binarySpinal_criticalStoppedSpineData L x)).bind binarySpinal_criticalOffSpineAttachLaw := by
  intro Q
  let D := binarySpinalStoppedDataFromSteps L x
  have hD : Measurable D := ((binarySpinal_measurable_criticalStoppedSpineData L x).comp
    measurable_binarySpinalAssemble).comp (measurable_id.prodMk measurable_const)
  have hattach := binarySpinal_measurable_criticalOffSpineAttachLaw
  have hjoint := (binarySpinal_measurable_criticalStoppedSpineData L x).prodMk
    (binarySpinal_measurable_criticalOffSpineFields L x)
  have hdm : Q.map (binarySpinal_criticalStoppedSpineData L x) = P.map D := by
    dsimp only [Q]
    rw [Measure.map_map (binarySpinal_measurable_criticalStoppedSpineData L x)
      measurable_binarySpinalAssemble]
    have he : binarySpinal_criticalStoppedSpineData L x ∘ binarySpinalAssemble =
        D ∘ (Prod.fst : (ℕ → BinarySpinalMarkedStep) × ReproductionField →
          (ℕ → BinarySpinalMarkedStep)) :=
      funext fun p => binarySpinalStoppedDataFromSteps_eq L x p.1 p.2
    rw [he, ← Measure.map_map hD measurable_fst, measurePreserving_fst.map_eq]
  rw [hdm]
  refine Measure.ext fun B hB => ?_
  dsimp only [Q]
  rw [Measure.map_map hjoint measurable_binarySpinalAssemble]
  have hfun : Measurable (fun a : binarySpinal_CriticalStoppedSpineData =>
      binarySpinal_criticalOffSpineAttachLaw a B) := (Measure.measurable_coe hB).comp hattach
  rw [Measure.map_apply (hjoint.comp measurable_binarySpinalAssemble) hB,
    Measure.prod_apply ((hjoint.comp measurable_binarySpinalAssemble) hB),
    Measure.bind_apply hB hattach.aemeasurable,
    lintegral_map hfun hD]
  refine lintegral_congr fun seq => ?_
  let f (ω : ReproductionField) := binarySpinal_criticalOffSpineFields L x (binarySpinalAssemble (seq, ω))
  have hf : Measurable f := ((binarySpinal_measurable_criticalOffSpineFields L x).comp
    measurable_binarySpinalAssemble).comp (measurable_const.prodMk measurable_id)
  unfold binarySpinal_criticalOffSpineAttachLaw
  rw [← binarySpinalOffSpineFields_givenSteps L x seq, Measure.map_map (measurable_prodMk_left) hf,
    Measure.map_apply ((measurable_prodMk_left).comp hf) hB]
  congr 1
  ext ω
  change (binarySpinal_criticalStoppedSpineData L x (binarySpinalAssemble (seq, ω)), f ω) ∈ B ↔
    (D seq, f ω) ∈ B
  rw [binarySpinalStoppedDataFromSteps_eq]

end BGW.BranchingRandomWalk
