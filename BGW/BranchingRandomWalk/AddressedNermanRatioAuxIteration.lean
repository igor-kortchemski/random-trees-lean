/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxExploration
import Mathlib.Probability.Independence.Integration

/-!
# Child samples after observing the first strict lower line

A child sample consists of the fresh endpoint field and the fillers at the
corresponding new-address prefix. On each fixed finite-line event the child
samples have a product law independent of the interior observation.
-/

public section

noncomputable section

open BGW.LocallyFinite Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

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
@[expose] def padArray {ι A : Type*} (C : Set ι) (z : C → A) (a : A) : ι → A :=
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
/-- The child samples grouped by their new child index on a fixed observed line. -/
theorem firstLine_childSamples {C : Set ℕ} (roots : C → Address)
    (hi : Function.Injective roots) (B : Set (Set Address × ReproductionField))
    (hB : MeasurableSet B) (hroots : ∀ x ∈ B, ∀ j, roots j ∈ x.1) :
    let P := fieldLaw sharedShiftCriticalBinaryLaw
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
      (firstLine_freshCopies roots hi).2.2, ← Measure.restrict_prod_eq_prod_univ]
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

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
