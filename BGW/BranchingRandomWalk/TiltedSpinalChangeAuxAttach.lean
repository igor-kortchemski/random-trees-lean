/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import Mathlib.Probability.Independence.InfinitePi
import BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxLaw
import BGW.BranchingRandomWalk.TiltedSpinalChangeAuxSelection

/-!
# Independent sibling fields for the assembled tilted spine

Once the marked litters are fixed, the stopped data are fixed. Distinct active sibling subtrees
use disjoint coordinates of the independent background field, so every raw off-spine coordinate
keeps the original field law, whatever the law of the marked litters.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.LocallyFinite BGW.Probability

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {ρ : ℝ}

private theorem tsc_take_sibling_append (spine : ℕ → ℕ) (k j : ℕ) (v : Address) :
    ((criticalSpineAddress spine k ++ [j]) ++ v).take (k + 1) =
      criticalSpineAddress spine k ++ [j] := by
  apply List.take_left'
  simp

private theorem tsc_take_later_sibling (spine : ℕ → ℕ) {k l : ℕ} (hkl : k < l)
    (j : ℕ) (v : Address) :
    ((criticalSpineAddress spine l ++ [j]) ++ v).take (k + 1) =
      criticalSpineAddress spine k ++ [spine k] := by
  rw [List.append_assoc, List.take_append_of_le_length
    (by simpa only [length_criticalSpineAddress] using Nat.succ_le_of_lt hkl),
    take_criticalSpineAddress spine hkl, criticalSpineAddress_succ]

private theorem tsc_spinalField_sibling (seq : ℕ → TscMarkedStep) (ω : ReproductionField)
    (k j : ℕ) (hj : j ≠ (seq k).2) (v : Address) :
    tscSpinalField seq ω ((criticalSpineAddress (fun i => (seq i).2) k ++ [j]) ++ v) =
      ω ((criticalSpineAddress (fun i => (seq i).2) k ++ [j]) ++ v) := by
  let s : ℕ → ℕ := fun i => (seq i).2
  let a := (criticalSpineAddress s k ++ [j]) ++ v
  apply ite_eq_right
  intro h
  have hle : k + 1 ≤ a.length := by simp [a]
  have ht : a.take (k + 1) = (criticalSpineAddress s a.length).take (k + 1) :=
    congrArg (List.take (k + 1)) h
  rw [take_criticalSpineAddress s hle, criticalSpineAddress_succ] at ht
  rw [show a.take (k + 1) = _ from tsc_take_sibling_append s k j v] at ht
  exact hj (by simpa only [List.append_right_inj, List.cons.injEq, and_true] using ht)

private theorem tsc_sibling_address_injective (spine : ℕ → ℕ) (A : Set (ℕ × ℕ))
    (hA : ∀ kj ∈ A, kj.2 ≠ spine kj.1) :
    Function.Injective (fun p : A × Address =>
      (criticalSpineAddress spine p.1.val.1 ++ [p.1.val.2]) ++ p.2) := by
  rintro ⟨⟨⟨k, j⟩, hk⟩, u⟩ ⟨⟨⟨l, i⟩, hl⟩, v⟩ h
  change (criticalSpineAddress spine k ++ [j]) ++ u =
    (criticalSpineAddress spine l ++ [i]) ++ v at h
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have ht := congrArg (List.take (k + 1)) h
    rw [tsc_take_sibling_append, tsc_take_later_sibling spine hkl] at ht
    exact (hA (k, j) hk (by simpa only [List.append_right_inj, List.cons.injEq, and_true]
      using ht)).elim
  · simp only [List.append_assoc, List.singleton_append, List.append_right_inj,
      List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · have ht := congrArg (List.take (l + 1)) h.symm
    rw [tsc_take_sibling_append, tsc_take_later_sibling spine hlk] at ht
    exact (hA (l, i) hl (by simpa only [List.append_right_inj, List.cons.injEq, and_true]
      using ht)).elim

private theorem tsc_original_siblings_law (spine : ℕ → ℕ) (A : Set (ℕ × ℕ))
    (hA : ∀ kj ∈ A, kj.2 ≠ spine kj.1) :
    (fieldLaw R).map
      (fun ω (kj : A) (v : Address) =>
        ω ((criticalSpineAddress spine kj.val.1 ++ [kj.val.2]) ++ v)) =
    Measure.infinitePi (fun _ : A => fieldLaw R) := by
  let a (p : A × Address) :=
    (criticalSpineAddress spine p.1.val.1 ++ [p.1.val.2]) ++ p.2
  let F (ω : ReproductionField) (p : A × Address) := ω (a p)
  let e := MeasurableEquiv.curry A Address Reproduction
  have hF : Measurable F := Measurable.of_eval fun p => measurable_pi_apply (a p)
  change (fieldLaw R).map (e ∘ F) = _
  rw [← Measure.map_map e.measurable hF]
  have hmap : (fieldLaw R).map F = Measure.infinitePi fun _ : A × Address => R :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Address => R)
      (tsc_sibling_address_injective spine A hA)
  rw [hmap]
  exact Measure.infinitePi_map_curry (fun (_ : A) (_ : Address) => R)

private def tsc_completeSiblingFields (A : Set (ℕ × ℕ)) (f : A → ReproductionField) :
    (ℕ × ℕ) → ReproductionField :=
  fun i => if hi : i ∈ A then f ⟨i, hi⟩ else criticalEmptyField

private theorem measurable_tsc_completeSiblingFields (A : Set (ℕ × ℕ)) :
    Measurable (tsc_completeSiblingFields A) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ A
  · simpa only [tsc_completeSiblingFields, dite_eq_left hi] using
      (measurable_pi_apply (⟨i, hi⟩ : A) :
        Measurable (fun f : A → ReproductionField => f ⟨i, hi⟩))
  · simp only [tsc_completeSiblingFields, dite_eq_right hi]
    exact measurable_const

private theorem tsc_completeSiblingFields_law (A : Set (ℕ × ℕ)) :
    (Measure.infinitePi (fun _ : A => fieldLaw R)).map (tsc_completeSiblingFields A) =
      Measure.infinitePi (fun i => if i ∈ A then fieldLaw R
        else Measure.dirac criticalEmptyField) := by
  let μ := fieldLaw R
  let _ : ∀ i : ℕ × ℕ, IsProbabilityMeasure
      (if i ∈ A then μ else Measure.dirac criticalEmptyField) := fun _ => by
    split_ifs <;> infer_instance
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_tsc_completeSiblingFields A)
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases ho : ∀ i ∈ s, i ∉ A → criticalEmptyField ∈ t i
  · let sa : Finset A := s.subtype (· ∈ A)
    have heq : tsc_completeSiblingFields A ⁻¹' ((s : Set (ℕ × ℕ)).pi t) =
        (sa : Set A).pi (fun i => t i.val) := by
      ext f
      constructor
      · intro hf i hi
        have h := hf i.val (Finset.mem_subtype.mp hi)
        simpa only [tsc_completeSiblingFields, dite_eq_left i.property] using h
      · intro hf i hi
        by_cases ha : i ∈ A
        · simpa only [tsc_completeSiblingFields, dite_eq_left ha] using
            hf ⟨i, ha⟩ (Finset.mem_subtype.mpr hi)
        · simpa only [tsc_completeSiblingFields, dite_eq_right ha] using ho i hi ha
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
    have hempty : tsc_completeSiblingFields A ⁻¹' ((s : Set (ℕ × ℕ)).pi t) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have h := hf i hi
      exact ht' (by simpa only [tsc_completeSiblingFields, dite_eq_right ha] using h)
    rw [hempty, measure_empty]
    symm
    exact Finset.prod_eq_zero hi (by simp [ha, Measure.dirac_apply' _ (ht i), ht'])

private def tscStoppedDataFromSteps (L x : ℝ) (seq : ℕ → TscMarkedStep) :
    CriticalStoppedSpineData :=
  criticalStoppedSpineData L x (tscAssemble (seq, criticalEmptyField))

private theorem tscStoppedDataFromSteps_eq (L x : ℝ) (seq : ℕ → TscMarkedStep)
    (ω : ReproductionField) :
    criticalStoppedSpineData L x (tscAssemble (seq, ω)) = tscStoppedDataFromSteps L x seq := by
  have hTime (f : ReproductionField) :
      criticalUpperSpineTime L x (tscAssemble (seq, f)) =
        sInf {n | L < walkPositions x (fun k => tscMarkedIncrement (seq k)) n} := by
    unfold criticalUpperSpineTime criticalMarkedPosition
    congr 1
    ext n
    change L < position x (tscSpinalField seq f)
      (criticalSpineAddress (fun k => (seq k).2) n) ↔ _
    rw [tsc_position_spine]
    rfl
  have he (f : ReproductionField) (n : ℕ) :
      (tscAssemble (seq, f)).1 (criticalSpineAddress (tscAssemble (seq, f)).2 n) =
        (seq n).1 := by
    change tscSpinalField seq f (criticalSpineAddress (fun k => (seq k).2) n) = _
    simp [tscSpinalField]
  unfold tscStoppedDataFromSteps criticalStoppedSpineData
  simp_rw [hTime, he]
  rfl

private theorem tscOffSpineFields_givenSteps (L x : ℝ) (seq : ℕ → TscMarkedStep) :
    let d := tscStoppedDataFromSteps L x seq
    (fieldLaw R).map (fun ω => criticalOffSpineFields L x (tscAssemble (seq, ω))) =
      tscOffSpineProductLaw R d := by
  intro d
  let s : ℕ → ℕ := fun i => (seq i).2
  let A : Set (ℕ × ℕ) := {kj | criticalOffSpineSibling d kj}
  let g (ω : ReproductionField) (kj : A) (v : Address) :=
    ω ((criticalSpineAddress s kj.val.1 ++ [kj.val.2]) ++ v)
  have hg : Measurable g := Measurable.of_eval fun kj => Measurable.of_eval fun v =>
    measurable_pi_apply ((criticalSpineAddress s kj.val.1 ++ [kj.val.2]) ++ v)
  have hA (kj : ℕ × ℕ) (hk : kj ∈ A) : kj.2 ≠ s kj.1 := by
    have h := hk.2.2.1
    change kj.2 ≠ (if kj.1 < d.1 then s kj.1 else 0) at h
    rwa [ite_eq_left hk.1] at h
  have he (ω : ReproductionField) :
      criticalOffSpineFields L x (tscAssemble (seq, ω)) =
        tsc_completeSiblingFields A (g ω) := by
    funext kj
    unfold criticalOffSpineFields
    rw [tscStoppedDataFromSteps_eq]
    by_cases hk : kj ∈ A
    · simp only [tsc_completeSiblingFields, dite_eq_left hk,
        ite_eq_left (show criticalOffSpineSibling (tscStoppedDataFromSteps L x seq) kj from hk)]
      funext v
      rw [criticalDescendantField_apply]
      exact tsc_spinalField_sibling seq ω kj.1 kj.2 (hA kj hk) v
    · simp only [tsc_completeSiblingFields, dite_eq_right hk,
        ite_eq_right (show ¬criticalOffSpineSibling (tscStoppedDataFromSteps L x seq) kj
          from hk)]
  simp_rw [he]
  change (fieldLaw R).map (tsc_completeSiblingFields A ∘ g) = _
  rw [← Measure.map_map (measurable_tsc_completeSiblingFields A) hg,
    tsc_original_siblings_law s A hA]
  exact tsc_completeSiblingFields_law A

private theorem tsc_assembled_offSpine_attach (L x : ℝ) (P : Measure (ℕ → TscMarkedStep)) :
    let Q := (P.prod (fieldLaw R)).map tscAssemble
    Q.map (fun m => (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      (Q.map (criticalStoppedSpineData L x)).bind (tscOffSpineAttachLaw R) := by
  intro Q
  let D := tscStoppedDataFromSteps L x
  have hD : Measurable D := ((measurable_criticalStoppedSpineData L x).comp
    measurable_tscAssemble).comp (measurable_id.prodMk measurable_const)
  have hattach := tscProof_measurable_offSpineAttachLaw R
  have hjoint := (measurable_criticalStoppedSpineData L x).prodMk
    (measurable_criticalOffSpineFields L x)
  have hdm : Q.map (criticalStoppedSpineData L x) = P.map D := by
    dsimp only [Q]
    rw [Measure.map_map (measurable_criticalStoppedSpineData L x) measurable_tscAssemble]
    have he : criticalStoppedSpineData L x ∘ tscAssemble =
        D ∘ (Prod.fst : (ℕ → TscMarkedStep) × ReproductionField → (ℕ → TscMarkedStep)) :=
      funext fun p => tscStoppedDataFromSteps_eq L x p.1 p.2
    rw [he, ← Measure.map_map hD measurable_fst, measurePreserving_fst.map_eq]
  rw [hdm]
  refine Measure.ext fun B hB => ?_
  dsimp only [Q]
  rw [Measure.map_map hjoint measurable_tscAssemble]
  have hfun : Measurable (fun a : CriticalStoppedSpineData =>
      tscOffSpineAttachLaw R a B) := (Measure.measurable_coe hB).comp hattach
  rw [Measure.map_apply (hjoint.comp measurable_tscAssemble) hB,
    Measure.prod_apply ((hjoint.comp measurable_tscAssemble) hB),
    Measure.bind_apply hB hattach.aemeasurable,
    lintegral_map hfun hD]
  refine lintegral_congr fun seq => ?_
  let f (ω : ReproductionField) := criticalOffSpineFields L x (tscAssemble (seq, ω))
  have hf : Measurable f := ((measurable_criticalOffSpineFields L x).comp
    measurable_tscAssemble).comp (measurable_const.prodMk measurable_id)
  unfold tscOffSpineAttachLaw
  rw [← tscOffSpineFields_givenSteps L x seq, Measure.map_map (measurable_prodMk_left) hf,
    Measure.map_apply ((measurable_prodMk_left).comp hf) hB]
  congr 1
  ext ω
  change (criticalStoppedSpineData L x (tscAssemble (seq, ω)), f ω) ∈ B ↔ (D seq, f ω) ∈ B
  rw [tscStoppedDataFromSteps_eq]

/-- Raw off-spine attachment for the assembled law. It needs no crossing hypothesis. -/
private theorem tsc_tiltedLaw_offSpine_attach (hI : exponentialIntensity R ρ = 1) (L x : ℝ) :
    (tscTiltedLaw R ρ hI).map (fun m =>
        (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      ((tscTiltedLaw R ρ hI).map (criticalStoppedSpineData L x)).bind
        (tscOffSpineAttachLaw R) := by
  let _ := tscMarkedStepLaw_probability hI
  exact tsc_assembled_offSpine_attach L x (Measure.infinitePi fun _ : ℕ => tscMarkedStepLaw R ρ)

end BGW.BranchingRandomWalk
