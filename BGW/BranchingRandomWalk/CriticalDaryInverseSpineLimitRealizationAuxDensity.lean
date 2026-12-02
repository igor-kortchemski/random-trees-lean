/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxStoppedData
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxParameters
public import BGW.BranchingRandomWalk.CriticalDaryReverseExitFiniteExits

/-! # Inverting the stopped density on the all-hit event -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

local instance daryInverseSpineDensity_address : MeasurableSpace Address := ⊤

private theorem stoppedDensity_zero_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} (hx : 0 ≤ x) (hxL : x
  < L)
    (ω : ReproductionField) :
    positiveStoppedDensity _d₀ _hd₀ L x ω = 0 ↔ ω ∉ highBarrierHitEvent L x := by
  have hweight (u : Address) (h : criticalUpperExit L x ω u) :
      0 < ENNReal.ofReal (positiveStartWeight (sharedShiftCriticalTilt _d₀)
        (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt _d₀) * y else 0)
        (position x ω u)) := by
    rw [positiveStartWeight_eq _d₀ _hd₀]
    exact ENNReal.ofReal_pos.mpr (startWeight_pos _d₀ _hd₀
      ((hx.trans hxL.le).trans h.2.2.le))
  have hzero : positiveStoppedDensity _d₀ _hd₀ L x ω = 0 ↔
      ∀ u, ¬criticalUpperExit L x ω u := by
    rw [positiveStoppedDensity, BGW.BranchingRandomWalk.positiveStoppedDensity,
      mul_eq_zero, ENNReal.inv_eq_zero,
      or_iff_right ENNReal.ofReal_ne_top, ENNReal.tsum_eq_zero]
    apply forall_congr'
    intro u
    by_cases h : criticalUpperExit L x ω u <;> simp [h, (fun hh => (hweight u hh).ne')]
  rw [hzero]
  change _ ↔ ¬absorbedAtLevel L x ω ≠ 0
  rw [not_not, absorbedAtLevel, ENNReal.tsum_eq_zero]
  constructor
  · intro h n
    simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hpath
    exact h u ⟨((mem_generation _ _ _).mp hu).1, hpath⟩
  · intro h u hu
    specialize h u.length
    simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    exact h ((mem_generation _ _ _).mpr ⟨hu.1, rfl⟩) hu.2

private theorem ae_overshoot_pos (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (ω : ReproductionField) :
    ∀ᵐ z ∂highBarrierOvershootMeasure L x ω, 0 < z := by
  rw [highBarrierOvershootMeasure, Measure.ae_sum_iff]
  intro n
  apply ae_finsetSum_measure_iff.mpr
  intro u hu
  exact (ae_dirac_iff (by exact measurableSet_Ioi)).mpr
    (sub_pos.mpr (Finset.mem_filter.mp hu).2.2)

/-- Exact affine renewal decomposition before removing the finite-barrier correction. -/
private theorem stoppedDensity_renewal (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} (hL : 0 < L) (ω :
  ReproductionField) :
    let μ := highBarrierOvershootMeasure L x ω
    let B := ∫⁻ z, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ * z)) ∂μ
    let D := ∫⁻ z, ENNReal.ofReal (z * Real.exp (sharedShiftCriticalTilt _d₀ * z)) ∂μ
    positiveStoppedDensity _d₀ _hd₀ L x ω =
      (ENNReal.ofReal (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x))⁻¹ *
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ * L)) *
        (ENNReal.ofReal (1 + criticalDaryHighBarrierCR _d₀ * L) * B + ENNReal.ofReal
          (criticalDaryHighBarrierCR _d₀) *
          D) := by
  intro μ B D
  have hC : 0 < criticalDaryHighBarrierCR _d₀ := by
    have hs := rate_pos _d₀ _hd₀
    unfold criticalDaryHighBarrierCR
    positivity
  let e (z : ℝ) := Real.exp (sharedShiftCriticalTilt _d₀ * z)
  have he : Measurable e := by dsimp [e]; fun_prop
  let B' (z : ℝ) := ENNReal.ofReal (1 + criticalDaryHighBarrierCR _d₀ * L) * ENNReal.ofReal (e z)
  let D' (z : ℝ) := ENNReal.ofReal (criticalDaryHighBarrierCR _d₀) * ENNReal.ofReal (z * e z)
  have hB : Measurable B' := measurable_const.mul he.ennreal_ofReal
  have hD : Measurable D' := measurable_const.mul (measurable_id.mul he).ennreal_ofReal
  have hsplit : (fun z => ENNReal.ofReal (criticalDaryHighBarrierStartWeight _d₀ _hd₀ (L + z)))
    =ᵐ[μ]
      fun z => ENNReal.ofReal (e L) * (B' z + D' z) := by
    filter_upwards [ae_overshoot_pos _d₀ _hd₀ L x ω] with z hz
    rw [criticalDaryHighBarrierStartWeight_eq _d₀ _hd₀ (add_nonneg hL.le hz.le)]
    have hA : 0 ≤ 1 + criticalDaryHighBarrierCR _d₀ * L := by positivity
    dsimp only [B', D', e]
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_add (mul_nonneg hA (Real.exp_nonneg _))
        (mul_nonneg hC.le (mul_nonneg hz.le (Real.exp_nonneg _))),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [mul_add (sharedShiftCriticalTilt _d₀), Real.exp_add]
    unfold criticalDaryHighBarrierCR sharedShiftCriticalTilt
    ring
  rw [positiveStoppedDensity_eq_lintegral _d₀ _hd₀, mul_assoc]
  congr 1
  change (∫⁻ z, ENNReal.ofReal (criticalDaryHighBarrierStartWeight _d₀ _hd₀ (L + z)) ∂μ) = _
  rw [lintegral_congr_ae hsplit,
    lintegral_const_mul _ (f := fun z => B' z + D' z) (hB.add hD),
    lintegral_add_left hB]
  dsimp only [B', D', B, D, e]
  rw [lintegral_const_mul _ he.ennreal_ofReal,
    lintegral_const_mul _ (f := fun z => ENNReal.ofReal (z * e z))
      (measurable_id.mul he).ennreal_ofReal]

/-- Sum the public stopped selection over its disjoint address fibers to identify the concrete
trimmed laws used by the integration formulas. -/
private theorem stopped_trimmed_density (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} (hx : 0 ≤ x) (hxL : x <
  L) :
    ((criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x).map Prod.fst).trim
      (criticalUpperLineMeasurableSpace_le L x)
      = ((fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)).trim (criticalUpperLineMeasurableSpace_le
        L
        x)
        ).withDensity (positiveStoppedDensity _d₀ _hd₀ L x) := by
  classical
  let hle := criticalUpperLineMeasurableSpace_le L x
  refine @Measure.ext ReproductionField (criticalUpperLineMeasurableSpace L x) _ _ fun A hA => ?_
  let addr (m : CriticalMarkedField) := criticalSpineAddress m.2 (criticalUpperSpineTime L x m)
  have hm : Measurable addr := by
    have h : Measurable (fun p : ℕ × CriticalMarkedField => criticalSpineAddress p.2.2 p.1) :=
      measurable_from_prod_countable_right fun n => measurable_spineAddress _d₀ _hd₀ n
    exact h.comp ((measurable_criticalUpperSpineTime L x).prodMk measurable_id)
  let E (u : Address) := {m : CriticalMarkedField | m.1 ∈ A ∧ addr m = u}
  have hE (u) : MeasurableSet (E u) :=
    (measurable_fst (hle A hA)).inter (measurableSet_eq_fun hm measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint E) :=
    fun _ _ hn => Set.disjoint_left.mpr fun _ hi hj => hn (hi.2.symm.trans hj.2)
  have hcover : Prod.fst ⁻¹' A = ⋃ u, E u := by ext m; simp [E]
  let term (u : Address) (ω : ReproductionField) : ℝ≥0∞ :=
    (ENNReal.ofReal (positiveStartWeight (sharedShiftCriticalTilt _d₀)
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt _d₀) * y else 0) x))⁻¹ *
      (if criticalUpperExit L x ω u then ENNReal.ofReal
        (positiveStartWeight (sharedShiftCriticalTilt _d₀)
          (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt _d₀) * y else 0)
          (position x ω u)) else 0)
  have hterm (u) : Measurable (term u) := by
    have hB : MeasurableSet {ω | criticalUpperExit L x ω u} := by
      change MeasurableSet ({ω | Present (tree ω) u} ∩
        ({ω | ∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L} ∩
          {ω | L < position x ω u}))
      apply ((measurableSet_present u).preimage measurable_tree).inter
      apply MeasurableSet.inter _ (measurableSet_lt measurable_const (measurable_position x u))
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_Icc.preimage (measurable_position x (u.take k))
    let v (y : ℝ) := (1 + (1 + sharedShiftCriticalRate _d₀) * y / 2) *
      Real.exp (sharedShiftCriticalTilt _d₀ * y)
    have hv : Measurable v := by dsimp [v]; fun_prop
    have he : term u = fun ω => (ENNReal.ofReal (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x))⁻¹ *
        (if criticalUpperExit L x ω u then ENNReal.ofReal (v (position x ω u)) else 0) := by
      funext ω
      by_cases h : criticalUpperExit L x ω u
      · simp only [term, h, ite_eq_left, v, positiveStartWeight_eq _d₀ _hd₀]
        rw [criticalDaryHighBarrierStartWeight_eq _d₀ _hd₀
          ((hx.trans hxL.le).trans h.2.2.le)]
        congr 2
        unfold criticalDaryHighBarrierCR
        ring
      · simp [term, h]
    rw [he]
    exact measurable_const.mul (Measurable.ite hB
      (hv.comp (measurable_position x u)).ennreal_ofReal measurable_const)
  rw [trim_measurableSet_eq hle hA, Measure.map_apply measurable_fst (hle A hA),
    hcover, measure_iUnion hdis hE, withDensity_apply _ hA,
    setLIntegral_trim hle (measurable_positiveStoppedDensity _d₀ _hd₀ L x) hA]
  simp_rw [positiveStoppedDensity, BGW.BranchingRandomWalk.positiveStoppedDensity,
    ← ENNReal.tsum_mul_left]
  change _ = ∫⁻ ω in A, ∑' u, term u ω ∂fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)
  rw [lintegral_tsum (fun u => (hterm u).aemeasurable)]
  apply tsum_congr
  intro u
  rw [criticalDaryPositiveMarkedFieldLaw_eq]
  exact positiveMarkedFieldLaw_stopped_spine_selection
    (sharedShiftCriticalDaryLaw _d₀ _hd₀) (sharedShiftCriticalTilt _d₀)
    (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).intensity_eq
    (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt _d₀) * y else 0)
    (criticalDary_laplaceLaw_killedHarmonic _d₀ _hd₀)
    (criticalDary_tiltedWalkCrossing _d₀ _hd₀) hx hxL u A hA

private theorem lintegral_inverse_stoppedDensity (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} (hx : 0 ≤ x)
  (hxL : x < L)
    (F : ReproductionField → ℝ≥0∞) (hF : Measurable[criticalUpperLineMeasurableSpace L x] F) :
    (∫⁻ ω in highBarrierHitEvent L x, F ω ∂fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)) =
      ∫⁻ m, F m.1 / positiveStoppedDensity _d₀ _hd₀ L x m.1 ∂criticalDaryPositiveMarkedFieldLaw _d₀
        _hd₀ x := by
  let D := positiveStoppedDensity _d₀ _hd₀ L x
  let P := fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)
  let Q := criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x
  let _ := criticalDaryPositiveMarkedFieldLaw_probability _d₀ _hd₀ hx
  let hle := criticalUpperLineMeasurableSpace_le L x
  have hD := measurable_positiveStoppedDensity _d₀ _hd₀ L x
  have hD' : Measurable D := hD.mono hle le_rfl
  have hDiv : Measurable[criticalUpperLineMeasurableSpace L x] (fun ω => F ω / D ω) := hF.div hD
  have heq := stopped_trimmed_density _d₀ _hd₀ hx hxL
  have hI : (∫⁻ ω, D ω ∂P) = 1 := by
    rw [← lintegral_trim hle hD]
    have huniv := withDensity_apply (μ := P.trim hle) D MeasurableSet.univ
    rw [Measure.restrict_univ] at huniv
    rw [← huniv, ← heq]
    rw [trim_measurableSet_eq hle .univ, Measure.map_apply measurable_fst .univ]
    exact measure_univ
  have hf := ae_lt_top hD' (hI.trans_ne ENNReal.one_ne_top)
  have hH : MeasurableSet (highBarrierHitEvent L x) := by
    have he : highBarrierHitEvent L x = {ω | D ω ≠ 0} := by
      ext ω
      change ω ∈ highBarrierHitEvent L x ↔ D ω ≠ 0
      simpa only [not_not] using (stoppedDensity_zero_iff _d₀ _hd₀ hx hxL ω).not.symm
    rw [he]
    exact (measurableSet_eq_fun hD' measurable_const).compl
  have hmap := lintegral_map (μ := Q) (g := Prod.fst) (f := fun ω => F ω / D ω)
    (hDiv.mono hle le_rfl) measurable_fst
  rw [← lintegral_indicator hH, ← hmap,
    ← lintegral_trim hle hDiv, heq, lintegral_withDensity_eq_lintegral_mul _ hD hDiv,
    lintegral_trim hle (hD.mul hDiv)]
  apply lintegral_congr_ae
  filter_upwards [hf] with ω hfin
  by_cases h : ω ∈ highBarrierHitEvent L x
  · have hne : D ω ≠ 0 := fun hz => (stoppedDensity_zero_iff _d₀ _hd₀ hx hxL ω).mp hz h
    simp only [Set.indicator_of_mem h, Pi.mul_apply, div_eq_mul_inv]
    change F ω = D ω * (F ω * (D ω)⁻¹)
    rw [mul_left_comm, ENNReal.mul_inv_cancel hne hfin.ne, mul_one]
  · have hz := (stoppedDensity_zero_iff _d₀ _hd₀ hx hxL ω).mpr h
    simp [Set.indicator_of_notMem h, hz, D]

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
