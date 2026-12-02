/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Conditional sums on product spaces

A countable-endpoint Radon–Nikodym identity for conditioning a product law on the sum of a
prefix-dependent quantity and an independent residual quantity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BGW.Probability.BridgeConvergence

/-- Conditioning a product law on a total integer endpoint gives the residual-to-full endpoint
point-mass ratio as density on the first coordinate. -/
theorem map_conditioned_sum_withDensity_aux {α β δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (G : α → δ) (Y : β → ℤ) (q : δ → ℤ)
    (hG : Measurable G) (hY : Measurable Y) (hq : Measurable q) {m : ℤ}
    (hm : (P.prod Q) {z | q (G z.1) + Y z.2 = m} ≠ 0) :
    Measure.map (fun z => G z.1)
        ((P.prod Q)[|{z | q (G z.1) + Y z.2 = m}]) =
      (Measure.map G P).withDensity (fun x => ENNReal.ofReal
        (((Measure.map Y Q) {m - q x}).toReal /
          ((Measure.map (fun z => q (G z.1) + Y z.2) (P.prod Q)) {m}).toReal)) := by
  let E : Set (α × β) := {z | q (G z.1) + Y z.2 = m}
  let D : ℝ≥0∞ := (P.prod Q) E
  have htot : Measurable (fun z : α × β => q (G z.1) + Y z.2) :=
    ((hq.comp hG).comp measurable_fst).add (hY.comp measurable_snd)
  have hE : MeasurableSet E := measurableSet_singleton m |>.preimage htot
  have hD0 : D ≠ 0 := hm
  have hDtop : D ≠ ⊤ := measure_ne_top _ _
  have hDpos : 0 < D.toReal := ENNReal.toReal_pos hD0 hDtop
  have hmapY (z : ℤ) : Measure.map Y Q {z} = Q (Y ⁻¹' {z}) :=
    Measure.map_apply hY (measurableSet_singleton z)
  have hmapT : (Measure.map (fun z => q (G z.1) + Y z.2) (P.prod Q)) {m} = D :=
    Measure.map_apply htot (measurableSet_singleton m)
  have hdenEq (x : δ) : ENNReal.ofReal
      (((Measure.map Y Q) {m - q x}).toReal /
        ((Measure.map (fun z => q (G z.1) + Y z.2) (P.prod Q)) {m}).toReal) =
      Q (Y ⁻¹' {m - q x}) / D := by
    rw [hmapY, hmapT, ENNReal.ofReal_div_of_pos hDpos,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal hDtop]
  have hnum : Measurable (fun x : δ => Q (Y ⁻¹' {m - q x})) := by
    rw [show (fun x : δ => Q (Y ⁻¹' {m - q x})) =
        (fun z : ℤ => Q (Y ⁻¹' {z})) ∘ (fun x => m - q x) from rfl]
    exact (measurable_of_countable _).comp (measurable_const.sub hq)
  have hden : Measurable (fun x : δ => ENNReal.ofReal
      (((Measure.map Y Q) {m - q x}).toReal /
        ((Measure.map (fun z => q (G z.1) + Y z.2) (P.prod Q)) {m}).toReal)) := by
    simp_rw [hdenEq]
    exact hnum.div_const _
  have hGleft : Measurable (fun z : α × β => G z.1) := hG.comp measurable_fst
  ext A hA
  have hGA : MeasurableSet (G ⁻¹' A) := hG hA
  have hGAleft : MeasurableSet ((fun z : α × β => G z.1) ⁻¹' A) := hGleft hA
  have hnumprod : (P.prod Q) (E ∩ (fun z => G z.1) ⁻¹' A) =
      ∫⁻ x in G ⁻¹' A, Q (Y ⁻¹' {m - q (G x)}) ∂P := by
    rw [Measure.prod_apply (hE.inter hGAleft), ← lintegral_indicator hGA]
    apply lintegral_congr
    intro x
    by_cases hx : G x ∈ A
    · have hx' : x ∈ G ⁻¹' A := hx
      simp only [Set.indicator, hx', ↓reduceIte]
      apply congrArg Q
      ext y
      simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, hx, and_true]
      omega
    · have hx' : x ∉ G ⁻¹' A := hx
      simp only [Set.indicator, hx', ↓reduceIte]
      have hs : Prod.mk x ⁻¹' (E ∩ (fun z => G z.1) ⁻¹' A) = ∅ := by
        ext y
        simp [E, hx]
      rw [hs, measure_empty]
  rw [Measure.map_apply hGleft hA, cond_apply' hGAleft,
    withDensity_apply _ hA, Measure.restrict_map hG hA,
    lintegral_map hden hG]
  change D⁻¹ * (P.prod Q) (E ∩ (fun z => G z.1) ⁻¹' A) = _
  simp_rw [hdenEq]
  rw [hnumprod]
  simp_rw [div_eq_mul_inv]
  have hnumG : Measurable (fun x : α => Q (Y ⁻¹' {m - q (G x)})) := hnum.comp hG
  rw [lintegral_mul_const'' _ hnumG.aemeasurable.restrict, mul_comm]

/-- A measurable equivalence transports conditioning and its event. -/
theorem map_cond_measurableEquiv_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (P : Measure α) (E : Set α) (hE : MeasurableSet E) :
    Measure.map e (P[|E]) = (Measure.map e P)[|e '' E] := by
  have hE' : MeasurableSet (e '' E) := e.measurableSet_image.mpr hE
  ext A hA
  rw [Measure.map_apply e.measurable hA, cond_apply' (e.measurable hA),
    cond_apply' hA, Measure.map_apply e.measurable hE',
    Measure.map_apply e.measurable (hE'.inter hA)]
  simp only [MeasurableEquiv.preimage_image, Set.preimage_inter]

end BGW.Probability.BridgeConvergence
