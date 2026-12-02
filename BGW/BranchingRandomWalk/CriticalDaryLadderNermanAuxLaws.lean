/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxExploration
public import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxRaw
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxDepth
public import BGW.BranchingRandomWalk.CriticalDaryStoppedLine
import Mathlib.Data.List.GetD
import Mathlib.Probability.Independence.Integration

/-! # Bounded-depth joint laws from d-ary fresh fields -/

public section
noncomputable section

open BGW.LocallyFinite Filter Function MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open AddressedNermanRatio
open AddressedNermanRatio.BranchingProcess
namespace CriticalDaryLadderNermanAux

open BGW.LocallyFinite Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

private theorem map_zip_infinitePi {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ι → Measure A) (ν : ι → Measure B)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
      (fun z i => (z.1 i, z.2 i)) = Measure.infinitePi (fun i => (μ i).prod (ν i)) := by
  let F : ((ι → A) × (ι → B)) → ι → A × B := fun z i => (z.1 i, z.2 i)
  have hm : Measurable F := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hs : MeasurableSet ((s : Set ι).pi t) :=
    .pi s.countable_toSet fun i _ => ht i
  change _ = ∏ i ∈ s, ((μ i).prod (ν i)) (t i)
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  let G (i : ι) (x : A) := ν i (Prod.mk x ⁻¹' t i)
  have hG (i : ι) : Measurable (G i) := measurable_measure_prodMk_left (ht i)
  have hsection (x : ι → A) :
      Prod.mk x ⁻¹' (F ⁻¹' (s : Set ι).pi t) =
        (s : Set ι).pi (fun i => Prod.mk (x i) ⁻¹' t i) := rfl
  simp_rw [hsection, Measure.infinitePi_pi ν
    (fun i _ => measurable_prodMk_left (ht i))]
  have hind : iIndepFun (fun i (x : ι → A) => G i (x i)) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi hG
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
    (fun i => (hG i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.prod_apply (ht i), ← Measure.infinitePi_map_eval μ i,
    lintegral_map (hG i) (measurable_pi_apply i)]

open scoped Classical in
/-- Extend a coordinate family from a subset by using a constant on its complement. -/
private def padArray {ι A : Type*} (C : Set ι) (z : C → A) (a : A) : ι → A :=
  fun i => if hi : i ∈ C then z ⟨i, hi⟩ else a

private theorem measurable_padArray {ι A : Type*} [MeasurableSpace A] (C : Set ι) (a : A) :
    Measurable (fun z : C → A => padArray C z a) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ C
  · simpa only [padArray, dite_eq_left hi] using
      (measurable_pi_apply (⟨i, hi⟩ : C) : Measurable (fun z : C → A => z ⟨i, hi⟩))
  · simpa only [padArray, dite_eq_right hi] using
      (measurable_const : Measurable (fun _ : C → A => a))

open scoped Classical in
private theorem map_padArray {ι A : Type*} [MeasurableSpace A] (P : Measure A)
    [IsProbabilityMeasure P] (C : Set ι) (a : A) :
    (Measure.infinitePi fun _ : C => P).map (fun z => padArray C z a) =
      Measure.infinitePi (fun i : ι => if i ∈ C then P else Measure.dirac a) := by
  let f (i : ι) (x : A) := if i ∈ C then x else a
  have hf (i : ι) : Measurable (f i) := by
    by_cases hi : i ∈ C
    · rw [show f i = id from funext fun x => ite_eq_left hi]
      exact measurable_id
    · simpa only [f, ite_eq_right hi] using (measurable_const : Measurable (fun _ : A => a))
  rw [← Measure.infinitePi_map_restrict' (I := C) (μ := fun _ : ι => P),
    Measure.map_map (measurable_padArray C a) (Measurable.of_eval fun _ => measurable_pi_apply _)]
  have he : (fun z => padArray C z a) ∘ C.domRestrict = (fun (z : ι → A) i => f i (z i)) := by
    funext z i
    by_cases hi : i ∈ C <;> simp [padArray, f, hi]
  rw [he, Measure.infinitePi_map_pi _ hf]
  congr 1
  funext i
  by_cases hi : i ∈ C <;> simp [f, hi]

private theorem map_cons_fillers (P : Measure ReproductionField) [IsProbabilityMeasure P] :
    (Measure.infinitePi (fun _ : Address => P)).map (fun f i u => f (i :: u)) =
      Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : Address => P)) := by
  let J (f : Address → ReproductionField) :=
    fun z : ℕ × Address => f (z.1 :: z.2)
  let c := MeasurableEquiv.curry ℕ Address ReproductionField
  have hJ : Measurable J := Measurable.of_eval fun _ => measurable_pi_apply _
  change (Measure.infinitePi (fun _ : Address => P)).map (c ∘ J) = _
  rw [← Measure.map_map c.measurable hJ]
  have hj : (Measure.infinitePi (fun _ : Address => P)).map J =
      Measure.infinitePi (fun _ : ℕ × Address => P) := by
    apply Measure.map_infinitePi_infinitePi_of_inj
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
  rw [hj]
  exact Measure.infinitePi_map_curry fun (_ : ℕ) (_ : Address) => P

open scoped Classical in
/-- The d-ary child samples on a fixed observed line. -/
private theorem daryFirstLine_childSamples (d : ℕ) (hd : 2 ≤ d) {C : Set ℕ}
    (roots : C → Address) (hi : Function.Injective roots)
    (B : Set (Set Address × ReproductionField))
    (hB : MeasurableSet B) (hroots : ∀ x ∈ B, ∀ j, roots j ∈ x.1) :
    let P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
    let Q := Measure.infinitePi (fun _ : Address => P)
    let E := firstLineObservation ⁻¹' B
    ((P.restrict E).prod Q).map (fun (z : ReproductionField × (Address → ReproductionField)) =>
      (firstLineObservation z.1, fun j : ℕ =>
        (padArray C (firstLineFreshFields roots z.1) (fun _ => (0, fun _ => 0)) j,
          fun u : Address => z.2 (j :: u)))) =
      ((P.restrict E).map firstLineObservation).prod
        (Measure.infinitePi fun j : ℕ =>
          (if j ∈ C then P else Measure.dirac (fun _ => (0, fun _ => 0))).prod Q) := by
  classical
  intro P Q E
  let E' := {ω : ReproductionField | ∀ j, roots j ∈ criticalStoppedLine 0 ω}
  let O := firstLineObservation
  let F := firstLineFreshFields roots
  let A := fun ω => (O ω, F ω)
  let R := Measure.infinitePi (fun _ : C => P)
  let e : ReproductionField := fun _ => (0, fun _ => 0)
  let pad := fun x : C → ReproductionField => padArray C x e
  have hmO : Measurable O := measurable_firstLineObservation
  have hmA : Measurable A := hmO.prodMk (measurable_firstLineFreshFields roots)
  have hEE' : E ⊆ E' := fun ω h => hroots (O ω) h
  have hadd : E = E' ∩ A ⁻¹' (B ×ˢ (Set.univ : Set (C → ReproductionField))) := by
    ext ω
    exact ⟨fun h => ⟨hEE' h, h, Set.mem_univ _⟩, fun h => h.2.1⟩
  have hj : (P.restrict E).map A = ((P.restrict E).map O).prod R := by
    rw [hadd, Set.inter_comm E',
      ← Measure.restrict_restrict ((hB.prod MeasurableSet.univ).preimage hmA)]
    rw [← Measure.restrict_map hmA (hB.prod MeasurableSet.univ),
      (daryFirstLine_freshCopies_of_ae (sharedShiftCriticalDaryLaw d hd)
      (ae_criticalDaryTotalSurvivingProgeny_ne_top d hd 0) roots hi).2.2, ←
        Measure.restrict_prod_eq_prod_univ]
    have he : (P.restrict E' |>.restrict (A ⁻¹' (B ×ˢ Set.univ))).map O =
        ((P.restrict E').map O).restrict B := by
      rw [show A ⁻¹' (B ×ˢ (Set.univ : Set (C → ReproductionField))) = O ⁻¹' B by
        ext w
        simp [A]]
      exact (Measure.restrict_map hmO hB).symm
    rw [he]
  let zip (p : (ℕ → ReproductionField) × (ℕ → Address → ReproductionField)) :=
    fun j => (p.1 j, p.2 j)
  let L (f : Address → ReproductionField) (j : ℕ) (u : Address) := f (j :: u)
  let eassoc := @MeasurableEquiv.prodAssoc
    (Set Address × ReproductionField) (C → ReproductionField) (ℕ → Address → ReproductionField)
    _ _ _
  have hL : Measurable L :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  have hZ : Measurable zip := Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have hmPad : Measurable pad := measurable_padArray C e
  change (((P.restrict E).prod Q).map
    (Prod.map id (zip ∘ Prod.map pad id) ∘ eassoc ∘ Prod.map A L)) = _
  rw [← Measure.map_map (measurable_id.prodMap (hZ.comp (hmPad.prodMap measurable_id)))
    (eassoc.measurable.comp (hmA.prodMap hL)),
    ← Measure.map_map eassoc.measurable (hmA.prodMap hL),
    ← Measure.map_prod_map _ _ hmA hL, hj, map_cons_fillers,
    Measure.prodAssoc_prod,
    ← Measure.map_prod_map _ _ measurable_id (hZ.comp (hmPad.prodMap measurable_id)),
    Measure.map_id, ← Measure.map_map hZ (hmPad.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hmPad measurable_id, Measure.map_id, map_padArray]
  let hinst (j : ℕ) :
      IsProbabilityMeasure (if j ∈ C then P else Measure.dirac e) := by split <;> infer_instance
  exact congrArg (((P.restrict E).map O).prod)
    (map_zip_infinitePi (fun j : ℕ => if j ∈ C then P else Measure.dirac e) (fun _ => Q))


private def daryEmptyField : ReproductionField := fun _ => (0, fun _ => 0)

/-- The child indices `1, …, |I|` that carry a fresh copy for the finite line `I`. -/
private def daryActiveIndex (I : Finset Address) : Set ℕ :=
  {j | 1 ≤ j ∧ j - 1 < (I.sort (· ≤ ·)).length}

/-- The `j`-th address of the finite line `I` in increasing order, for an active index `j`. -/
private def daryLineRoots (I : Finset Address) (j : daryActiveIndex I) : Address :=
  (I.sort (· ≤ ·)).get ⟨j.val - 1, j.property.2⟩

private theorem daryLineRoots_injective (I : Finset Address) :
    Injective (daryLineRoots I) := by
  intro i j h
  have hfin := (Finset.sort_nodup I (· ≤ ·)).injective_get h
  have he : i.val - 1 = j.val - 1 := congrArg Fin.val hfin
  exact Subtype.ext (by have hi := i.property.1; have hj := j.property.1; omega)

private def lineObs (I : Finset Address) : Set (Set Address × ReproductionField) :=
  {x | x.1 = ↑I}

private theorem measurableSet_lineObs (I : Finset Address) : MeasurableSet (lineObs I) :=
  measurable_fst (measurableSet_singleton _)

/-- The samples whose original field has first line exactly `I`. -/
private def darySampleCell (I : Finset Address) : Set LadderSample :=
  (firstLineObservation ∘ Prod.fst) ⁻¹' lineObs I

/-- The sample attached to child index `j`: the fresh copy below the `j`-th line address when `j`
is active (the empty field otherwise), with the fresh fields shifted below `j`. -/
private def daryChildSample (I : Finset Address) (p : LadderSample) (j : ℕ) : LadderSample :=
  (padArray (daryActiveIndex I) (firstLineFreshFields (daryLineRoots I) p.1) daryEmptyField j,
     fun u => p.2 (j :: u))

private theorem measurable_daryChildSample (I : Finset Address) : Measurable (daryChildSample I) :=
  by
  apply Measurable.of_eval
  intro j
  refine Measurable.prodMk ?_ (Measurable.of_eval fun u =>
    (measurable_pi_apply (j :: u)).comp measurable_snd)
  by_cases h : j ∈ daryActiveIndex I
  · simp only [padArray, dite_eq_left h]
    exact (measurable_pi_apply (⟨j, h⟩ : daryActiveIndex I)).comp
      ((measurable_firstLineFreshFields (daryLineRoots I)).comp measurable_fst)
  · simp only [padArray, dite_eq_right h]
    exact measurable_const

/-- Branch data at child index `j`: the sample data for an active index, the root datum of the
fresh field otherwise. -/
private def daryBranchDatum {D : Type*} (data : LadderSample → Address → D)
    (rootData : ReproductionField → D) (I : Finset Address) (j : ℕ)
    (p : LadderSample) (u : Address) : D :=
  if j ∈ daryActiveIndex I then data p u else rootData (p.2 u)

/-- All-address joint laws from d-ary stopped-line fresh copies. -/
private theorem darySelectedLaws (d : ℕ) (hd : 2 ≤ d) {D : Type*} [MeasurableSpace D]
    (data : LadderSample → Address → D) (rootData : ReproductionField → D)
    (hm : ∀ u, Measurable (fun p => data p u))
    (hroot : ∀ p, data p [] = rootData p.1)
    (hobs : ∀ ω, rootData (firstLineObservation ω).2 = rootData ω)
    (hrec : ∀ (I : Finset Address) (w : LadderSample), w ∈ darySampleCell I →
      ∀ j u, data w (j :: u) =
        daryBranchDatum data rootData I j (daryChildSample I w j) u) :
    let P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
    let Q := Measure.infinitePi (fun _ : Address => P)
    let μ := P.prod Q
    iIndepFun (fun u p => data p u) μ ∧
      ∀ u, μ.map (fun p => data p u) = μ.map (fun p => rootData p.1) := by
  intro P Q μ
  let H (ω : ReproductionField) := rootData ω
  let ρ := P.map H
  have hroot (w : LadderSample) : data w [] = H w.1 := hroot w
  have hmH : Measurable H := by
    let f : ReproductionField → LadderSample := fun ω => (ω, fun _ => daryEmptyField)
    have h := (hm []).comp (measurable_id.prodMk (measurable_const (a := fun _ => daryEmptyField)))
    rw [show H = (fun p => data p []) ∘ f from
      funext fun ω => (hroot (f ω)).symm]
    exact h
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hmH.aemeasurable).2 inferInstance
  have hfst : μ.map Prod.fst = P := by
    change (P.prod Q).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hr : μ.map (fun w => data w []) = ρ := by
    simp_rw [hroot]
    change μ.map (H ∘ Prod.fst) = _
    rw [← Measure.map_map hmH measurable_fst, hfst]
  have hcover : ∀ᵐ w ∂μ, w ∈ ⋃ I : Finset Address, darySampleCell I := by
    have h : ∀ᵐ ω ∂P, (criticalStoppedLine 0 ω).Finite :=
      (ae_criticalDaryStoppedLine_finite d hd).mono fun _ hω => hω 0
    rw [← hfst] at h
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with w hw
    exact Set.mem_iUnion.mpr ⟨hw.toFinset, hw.coe_toFinset.symm⟩
  have hdis : Pairwise (Disjoint on darySampleCell) := by
    intro I J hIJ
    apply Set.disjoint_left.mpr
    intro w hI hJ
    exact hIJ (Finset.coe_injective ((show criticalStoppedLine 0 w.1 = ↑I from hI).symm.trans hJ))
  have hmc (I : Finset Address) : MeasurableSet (darySampleCell I) :=
    (measurableSet_lineObs I).preimage (measurable_firstLineObservation.comp measurable_fst)
  let ν (I : Finset Address) (j : ℕ) :=
    (if j ∈ daryActiveIndex I then P else Measure.dirac daryEmptyField).prod Q
  let hν (I : Finset Address) (j : ℕ) : IsProbabilityMeasure (ν I j) := by
    unfold ν
    split <;> infer_instance
  have hjoint (I : Finset Address) :
      (μ.restrict (darySampleCell I)).map (fun w => (data w [], daryChildSample I w)) =
      ((μ.restrict (darySampleCell I)).map (fun w => data w [])).prod
        (Measure.infinitePi (ν I)) := by
    let C := firstLineObservation ⁻¹' lineObs I
    let O : (Set Address × ReproductionField) → D := H ∘ Prod.snd
    let G (w : LadderSample) := (firstLineObservation w.1, daryChildSample I w)
    have hO : Measurable O := hmH.comp measurable_snd
    have hG : Measurable G :=
      (measurable_firstLineObservation.comp measurable_fst).prodMk (measurable_daryChildSample I)
    have hc : μ.restrict (darySampleCell I) = (P.restrict C).prod Q := by
      change (P.prod Q).restrict (darySampleCell I) = _
      have he : darySampleCell I = C ×ˢ (Set.univ : Set (Address → ReproductionField)) := by
        ext p
        simp [darySampleCell, C]
      rw [he, ← Measure.restrict_prod_eq_prod_univ]
    have hlaw : ((P.restrict C).prod Q).map G =
        ((P.restrict C).map firstLineObservation).prod (Measure.infinitePi (ν I)) := by
      refine daryFirstLine_childSamples d hd (daryLineRoots I) (daryLineRoots_injective I)
        (lineObs I) (measurableSet_lineObs I) ?_
      intro x hx j
      change x.1 = ↑I at hx
      rw [hx]
      exact (Finset.mem_sort _).mp (List.get_mem _ _)
    have he (w : LadderSample) : data w [] = O (firstLineObservation w.1) := by
      rw [hroot]
      exact (hobs w.1).symm
    simp_rw [he]
    change (μ.restrict (darySampleCell I)).map (Prod.map O id ∘ G) =
      ((μ.restrict (darySampleCell I)).map (O ∘ firstLineObservation ∘ Prod.fst)).prod _
    rw [hc, ← Measure.map_map (hO.prodMap measurable_id) hG, hlaw,
      ← Measure.map_prod_map _ _ hO measurable_id, Measure.map_id,
      ← Measure.map_map hO (measurable_firstLineObservation.comp measurable_fst),
      ← Measure.map_map measurable_firstLineObservation measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmb (I : Finset Address) (j : ℕ) (u : Address) :
      Measurable (fun w => daryBranchDatum data rootData I j w u) := by
    by_cases h : j ∈ daryActiveIndex I
    · simpa only [daryBranchDatum, ite_eq_left h] using hm u
    · simp only [daryBranchDatum, ite_eq_right h]
      exact hmH.comp ((measurable_pi_apply u).comp measurable_snd)
  have hbranch (n : ℕ)
      (hn : μ.map (fun w (u : DepthAddress n) => data w u.val) =
        Measure.infinitePi (fun _ : DepthAddress n => ρ)) (I : Finset Address) (j : ℕ) :
      (ν I j).map (fun w (u : DepthAddress n) => daryBranchDatum data rootData I j w u.val) =
        Measure.infinitePi (fun _ : DepthAddress n => ρ) := by
    by_cases h : j ∈ daryActiveIndex I
    · simpa only [ν, daryBranchDatum, ite_eq_left h] using hn
    · let f (z : Address → ReproductionField) := fun u : DepthAddress n => z u.val
      have hf : Measurable f := Measurable.of_eval fun u => measurable_pi_apply u.val
      have hmap : Q.map f = Measure.infinitePi (fun _ : DepthAddress n => P) :=
        Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
      simp only [ν, daryBranchDatum, ite_eq_right h]
      change ((Measure.dirac daryEmptyField).prod Q).map
        ((fun x (u : DepthAddress n) => H (x u)) ∘ f ∘ Prod.snd) = _
      have hH : Measurable
          (fun (x : DepthAddress n → ReproductionField) (u : DepthAddress n) => H (x u)) :=
        Measurable.of_eval fun u => hmH.comp (measurable_pi_apply u)
      rw [← Measure.map_map hH (hf.comp measurable_snd), ← Measure.map_map hf measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, hmap,
        Measure.infinitePi_map_pi _ (fun _ => hmH)]
  have hdepth := depthLaw_of_childLaws μ ρ darySampleCell hmc hdis hcover data hm hr
    daryChildSample measurable_daryChildSample ν hjoint (daryBranchDatum data rootData) hmb hrec
      hbranch
  obtain ⟨hind, hsame⟩ := independent_of_depthLaw μ ρ data hm hdepth
  simpa only [hroot] using And.intro hind (fun u => (hsame u).trans (hsame []).symm)



/-- The one-step child law for the concrete d-ary selected data. -/
private theorem darySelectedJointDatum_rec (d : ℕ) (I : Finset Address)
    (p : LadderSample) (hp : p ∈ darySampleCell I) (j : ℕ) (u : Address) :
    darySelectedJointDatum d p (j :: u) =
      daryBranchDatum (darySelectedJointDatum d) (fun ω => daryRawJointDatum d ω []) I j
        (daryChildSample I p j) u := by
  have hline : criticalStoppedLine 0 p.1 = (I : Set Address) := hp
  have hsorted : ladderChildrenList p.1 [] = I.sort (· ≤ ·) := by
    unfold ladderChildrenList
    rw [ladderChildren_root, hline, dite_eq_left I.finite_toSet, Finset.finite_toSet_toFinset]
  by_cases hj : j ∈ daryActiveIndex I
  · have hmem : daryLineRoots I ⟨j, hj⟩ ∈ criticalStoppedLine 0 p.1 := by
      rw [hline]
      exact (Finset.mem_sort _).mp (List.get_mem _ _)
    have haddr : (ladderChildrenList p.1 []).getD (j - 1) [] = daryLineRoots I ⟨j, hj⟩ := by
      rw [hsorted, List.getD_eq_getElem _ _ hj.2]
      rfl
    simp only [daryBranchDatum, ite_eq_left hj, daryChildSample, padArray, dite_eq_left hj,
      firstLineFreshFields, ite_eq_left hmem]
    rw [← haddr]
    exact darySelectedJointDatum_cons_active d p j u hj.1 (hsorted.symm ▸ hj.2)
  · simp only [daryBranchDatum, ite_eq_right hj, daryChildSample]
    apply darySelectedJointDatum_cons_inactive
    rwa [hsorted]

/-- Joint laws of the concrete selected d-ary reproduction and three characteristics. -/
theorem darySelectedJointDatum_laws (d : ℕ) (hd : 2 ≤ d)
    (hm : ∀ u, Measurable (fun p => darySelectedJointDatum d p u)) :
    let P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
    let Q := Measure.infinitePi (fun _ : Address => P)
    let μ := P.prod Q
    iIndepFun (fun u p => darySelectedJointDatum d p u) μ ∧
      ∀ u, μ.map (fun p => darySelectedJointDatum d p u) =
        μ.map (fun p => daryRawJointDatum d p.1 []) := by
  apply darySelectedLaws d hd (darySelectedJointDatum d)
    (fun ω => daryRawJointDatum d ω []) hm
  · intro p
    simp [darySelectedJointDatum, rawAddress, address]
  · exact daryRawJointDatum_observation d
  · exact darySelectedJointDatum_rec d

end CriticalDaryLadderNermanAux
end BGW.BranchingRandomWalk
