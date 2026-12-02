/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxData
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxIteration
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxDepth
import Mathlib.Data.List.GetD

/-!
# Joint laws of all addressed ladder data
-/

public section

noncomputable section

open BGW.LocallyFinite Filter Function MeasureTheory ProbabilityTheory
open scoped Classical

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private abbrev FieldSample := ReproductionField × (Address → ReproductionField)

private def emptyField : ReproductionField := fun _ => (0, fun _ => 0)

private def activeIndex (I : Finset Address) : Set ℕ :=
  {j | 1 ≤ j ∧ j - 1 < (I.sort (· ≤ ·)).length}

private def lineRoots (I : Finset Address) (j : activeIndex I) : Address :=
  (I.sort (· ≤ ·)).get ⟨j.val - 1, j.property.2⟩

private theorem lineRoots_injective (I : Finset Address) :
    Injective (lineRoots I) := by
  intro i j h
  have hfin := (Finset.sort_nodup I (· ≤ ·)).injective_get h
  have he : i.val - 1 = j.val - 1 := congrArg Fin.val hfin
  exact Subtype.ext (by have hi := i.property.1; have hj := j.property.1; omega)

private def lineObs (I : Finset Address) : Set (Set Address × ReproductionField) :=
  {x | x.1 = ↑I}

private theorem measurableSet_lineObs (I : Finset Address) : MeasurableSet (lineObs I) :=
  measurable_fst (measurableSet_singleton _)

private def sampleCell (I : Finset Address) : Set FieldSample :=
  (firstLineObservation ∘ Prod.fst) ⁻¹' lineObs I

private def childSample (I : Finset Address) (p : FieldSample) (j : ℕ) : FieldSample :=
  (padArray (activeIndex I) (firstLineFreshFields (lineRoots I) p.1) emptyField j,
     fun u => p.2 (j :: u))

private theorem measurable_childSample (I : Finset Address) : Measurable (childSample I) := by
  apply Measurable.of_eval
  intro j
  refine Measurable.prodMk ?_ (Measurable.of_eval fun u =>
    (measurable_pi_apply (j :: u)).comp measurable_snd)
  by_cases h : j ∈ activeIndex I
  · simp only [padArray, dite_eq_left h]
    exact (measurable_pi_apply (⟨j, h⟩ : activeIndex I)).comp
      ((measurable_firstLineFreshFields (lineRoots I)).comp measurable_fst)
  · simp only [padArray, dite_eq_right h]
    exact measurable_const

private def branchDatum (I : Finset Address) (j : ℕ) (p : FieldSample) (u : Address) :
    LadderDatum :=
  if j ∈ activeIndex I then selectedDatum p u else rawDatum (p.2 u) []

private theorem branchDatum_eq (I : Finset Address) (p : FieldSample) (hp : p ∈ sampleCell I)
    (j : ℕ) (u : Address) : selectedDatum p (j :: u) = branchDatum I j (childSample I p j) u := by
  have hline : criticalStoppedLine 0 p.1 = (I : Set Address) := hp
  have hsorted : ladderChildrenList p.1 [] = I.sort (· ≤ ·) := by
    unfold ladderChildrenList
    rw [ladderChildren_root, hline, dite_eq_left I.finite_toSet, Finset.finite_toSet_toFinset]
  by_cases hj : j ∈ activeIndex I
  · have hmem : lineRoots I ⟨j, hj⟩ ∈ criticalStoppedLine 0 p.1 := by
      rw [hline]
      exact (Finset.mem_sort _).mp (List.get_mem _ _)
    have haddr : (ladderChildrenList p.1 []).getD (j - 1) [] = lineRoots I ⟨j, hj⟩ := by
      rw [hsorted, List.getD_eq_getElem _ _ hj.2]
      rfl
    simp only [branchDatum, ite_eq_left hj, childSample, padArray, dite_eq_left hj,
      firstLineFreshFields, ite_eq_left hmem]
    rw [← haddr]
    exact selectedDatum_cons_active p j u hj.1 (hsorted.symm ▸ hj.2)
  · simp only [branchDatum, ite_eq_right hj, childSample]
    apply selectedDatum_cons_inactive
    rwa [hsorted]

/-- The one-step product law on each finite observed line gives the all-address joint law,
including the fixed fillers assigned to absent branches. -/
theorem selectedDatum_laws
    (hm : ∀ u, Measurable (fun p => selectedDatum p u)) :
    let P := fieldLaw sharedShiftCriticalBinaryLaw
    let Q := Measure.infinitePi (fun _ : Address => P)
    let μ := P.prod Q
    iIndepFun (fun u p => selectedDatum p u) μ ∧
      ∀ u, μ.map (fun p => selectedDatum p u) = μ.map (fun p => rawDatum p.1 []) := by
  intro P Q μ
  let H (ω : ReproductionField) := rawDatum ω []
  let ρ := P.map H
  have hroot (w : FieldSample) : selectedDatum w [] = H w.1 := by
    simp [selectedDatum, H, rawAddress, address]
  have hmH : Measurable H := by
    let f : ReproductionField → FieldSample := fun ω => (ω, fun _ => emptyField)
    have h := (hm []).comp (measurable_id.prodMk (measurable_const (a := fun _ => emptyField)))
    rw [show H = (fun p => selectedDatum p []) ∘ f from
      funext fun ω => (hroot (f ω)).symm]
    exact h
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hmH.aemeasurable).2 inferInstance
  have hfst : μ.map Prod.fst = P := by
    change (P.prod Q).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hr : μ.map (fun w => selectedDatum w []) = ρ := by
    simp_rw [hroot]
    change μ.map (H ∘ Prod.fst) = _
    rw [← Measure.map_map hmH measurable_fst, hfst]
  have hcover : ∀ᵐ w ∂μ, w ∈ ⋃ I : Finset Address, sampleCell I := by
    have h : ∀ᵐ ω ∂P, (criticalStoppedLine 0 ω).Finite :=
      ae_criticalStoppedLine_finite.mono fun _ hω => hω 0
    rw [← hfst] at h
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with w hw
    exact Set.mem_iUnion.mpr ⟨hw.toFinset, hw.coe_toFinset.symm⟩
  have hdis : Pairwise (Disjoint on sampleCell) := by
    intro I J hIJ
    apply Set.disjoint_left.mpr
    intro w hI hJ
    exact hIJ (Finset.coe_injective ((show criticalStoppedLine 0 w.1 = ↑I from hI).symm.trans hJ))
  have hmc (I : Finset Address) : MeasurableSet (sampleCell I) :=
    (measurableSet_lineObs I).preimage (measurable_firstLineObservation.comp measurable_fst)
  let ν (I : Finset Address) (j : ℕ) :=
    (if j ∈ activeIndex I then P else Measure.dirac emptyField).prod Q
  let hν (I : Finset Address) (j : ℕ) : IsProbabilityMeasure (ν I j) := by
    unfold ν
    split <;> infer_instance
  have hjoint (I : Finset Address) :
      (μ.restrict (sampleCell I)).map (fun w => (selectedDatum w [], childSample I w)) =
      ((μ.restrict (sampleCell I)).map (fun w => selectedDatum w [])).prod
        (Measure.infinitePi (ν I)) := by
    let C := firstLineObservation ⁻¹' lineObs I
    let O : (Set Address × ReproductionField) → LadderDatum := H ∘ Prod.snd
    let G (w : FieldSample) := (firstLineObservation w.1, childSample I w)
    have hO : Measurable O := hmH.comp measurable_snd
    have hG : Measurable G :=
      (measurable_firstLineObservation.comp measurable_fst).prodMk (measurable_childSample I)
    have hc : μ.restrict (sampleCell I) = (P.restrict C).prod Q := by
      change (P.prod Q).restrict (sampleCell I) = _
      have he : sampleCell I = C ×ˢ (Set.univ : Set (Address → ReproductionField)) := by
        ext p
        simp [sampleCell, C]
      rw [he, ← Measure.restrict_prod_eq_prod_univ]
    have hlaw : ((P.restrict C).prod Q).map G =
        ((P.restrict C).map firstLineObservation).prod (Measure.infinitePi (ν I)) := by
      refine firstLine_childSamples (lineRoots I) (lineRoots_injective I)
        (lineObs I) (measurableSet_lineObs I) ?_
      intro x hx j
      change x.1 = ↑I at hx
      rw [hx]
      exact (Finset.mem_sort _).mp (List.get_mem _ _)
    have he (w : FieldSample) : selectedDatum w [] = O (firstLineObservation w.1) := by
      rw [hroot]
      exact (rawDatum_observation w.1).symm
    simp_rw [he]
    change (μ.restrict (sampleCell I)).map (Prod.map O id ∘ G) =
      ((μ.restrict (sampleCell I)).map (O ∘ firstLineObservation ∘ Prod.fst)).prod _
    rw [hc, ← Measure.map_map (hO.prodMap measurable_id) hG, hlaw,
      ← Measure.map_prod_map _ _ hO measurable_id, Measure.map_id,
      ← Measure.map_map hO (measurable_firstLineObservation.comp measurable_fst),
      ← Measure.map_map measurable_firstLineObservation measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmb (I : Finset Address) (j : ℕ) (u : Address) :
      Measurable (fun w => branchDatum I j w u) := by
    by_cases h : j ∈ activeIndex I
    · simpa only [branchDatum, ite_eq_left h] using hm u
    · simp only [branchDatum, ite_eq_right h]
      exact hmH.comp ((measurable_pi_apply u).comp measurable_snd)
  have hbranch (n : ℕ)
      (hn : μ.map (fun w (u : DepthAddress n) => selectedDatum w u.val) =
        Measure.infinitePi (fun _ : DepthAddress n => ρ)) (I : Finset Address) (j : ℕ) :
      (ν I j).map (fun w (u : DepthAddress n) => branchDatum I j w u.val) =
        Measure.infinitePi (fun _ : DepthAddress n => ρ) := by
    by_cases h : j ∈ activeIndex I
    · simpa only [ν, branchDatum, ite_eq_left h] using hn
    · let f (z : Address → ReproductionField) := fun u : DepthAddress n => z u.val
      have hf : Measurable f := Measurable.of_eval fun u => measurable_pi_apply u.val
      have hmap : Q.map f = Measure.infinitePi (fun _ : DepthAddress n => P) :=
        Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
      simp only [ν, branchDatum, ite_eq_right h]
      change ((Measure.dirac emptyField).prod Q).map
        ((fun x (u : DepthAddress n) => H (x u)) ∘ f ∘ Prod.snd) = _
      have hH : Measurable
          (fun (x : DepthAddress n → ReproductionField) (u : DepthAddress n) => H (x u)) :=
        Measurable.of_eval fun u => hmH.comp (measurable_pi_apply u)
      rw [← Measure.map_map hH (hf.comp measurable_snd), ← Measure.map_map hf measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, hmap,
        Measure.infinitePi_map_pi _ (fun _ => hmH)]
  have hdepth := depthLaw_of_childLaws μ ρ sampleCell hmc hdis hcover selectedDatum hm hr
    childSample measurable_childSample ν hjoint branchDatum hmb branchDatum_eq hbranch
  obtain ⟨hind, hsame⟩ := independent_of_depthLaw μ ρ selectedDatum hm hdepth
  simpa only [hroot] using And.intro hind (fun u => (hsame u).trans (hsame []).symm)

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
