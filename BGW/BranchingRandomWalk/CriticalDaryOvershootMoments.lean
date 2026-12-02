/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.TiltedSpinalChange
public import BGW.BranchingRandomWalk.PositiveSpinalChange
public import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitFiniteComputations
public import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitInverseLaw
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitFiniteComputations
public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitFiniteComputations
public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitReverseCoordinates
public import Mathlib.Topology.Algebra.Support

import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxMoments
import BGW.BranchingRandomWalk.CriticalUndershoot
import BGW.BranchingRandomWalk.CriticalDaryOvershootMomentsAuxUpper
import BGW.BranchingRandomWalk.CriticalDaryOvershootMomentsAuxLimit
import BGW.BranchingRandomWalk.CriticalDaryOvershootMomentsAuxLaplace

/-!
# Critical `d`-ary overshoot moments

Exponential exit-sum bounds for the critical deterministic `d`-ary branching random walk.

Following [AidekonHuZindy2013], the fieldwise and annealed overshoot moments support fixed-start
estimates, a conditional higher-exponential bound, and a finite higher-exponential moment under
the biased inverse-spine law. All barrier normalizations use the original coordinates and all
probabilistic moment conclusions remain in `ℝ≥0∞`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open scoped BGW.BranchingRandomWalk

/-! ## I3 ownership check -/

example (d : ℕ) : criticalDaryHighBarrierCR d = (1 + sharedShiftCriticalRate d) / 2 := by
  rfl

/-! ## Exponential exit-sum moments -/

/-- The critical `d`-ary fieldwise overshoot moment at exponent `(1+ε) * ρ`. At `d = 0` the
law-free tilt totalizes to one, and at `d = 1` it is zero. At `ε = -1` this is the total overshoot
mass, possibly `⊤`. For `L < 0`, only the root can contribute, exactly when `L < x`. Only the
explicit tilt depends on `d`; the overshoot carrier is the reused law-free first-strict-exit
measure. -/
def criticalDaryHighBarrierFieldwiseExponentialMoment
    (d : ℕ) (ε L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d * z))
    ∂highBarrierOvershootMeasure L x ω

/-- Its unconditioned expectation under the critical `d`-ary field. -/
def criticalDaryHighBarrierExponentialMoment (d : ℕ) (hd : 2 ≤ d) (ε L x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x ω
    ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)

private theorem daryOvershoot_measurable_tsum_sum {β ι : Type*} [MeasurableSpace β]
    [Countable ι] (s : ℕ → β → Finset ι) (F : β → ι → ℝ≥0∞)
    (hmem : ∀ n u, MeasurableSet {b | u ∈ s n b})
    (hF : ∀ u, Measurable fun b => F b u) :
    Measurable (fun b => ∑' n, ∑ u ∈ s n b, F b u) := by
  classical
  have heq (b : β) (n : ℕ) : (∑ u ∈ s n b, F b u) =
      ∑' u : ι, if u ∈ s n b then F b u else 0 := by
    symm
    calc
      _ = ∑ u ∈ s n b, if u ∈ s n b then F b u else 0 :=
        tsum_eq_sum (by intro u hu; exact ite_eq_right hu)
      _ = _ := by simp
  simp_rw [heq]
  exact Measurable.tsum fun n => Measurable.tsum fun u =>
    Measurable.ite (hmem n u) (hF u) measurable_const


private theorem daryOvershoot_criticalDaryHighBarrierFieldwiseExponentialMoment_eq_tsum (d : ℕ)
    (ε L x : ℝ)
    (ω : ReproductionField) :
    criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x ω =
      ∑' n : ℕ, ∑ u ∈ (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
          L < position x ω u),
        ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d *
          (position x ω u - L))) := by
  simp only [criticalDaryHighBarrierFieldwiseExponentialMoment, highBarrierOvershootMeasure,
    lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_dirac]


private theorem daryOvershoot_highBarrierOvershootMeasure_univ (L x : ℝ)
    (ω : ReproductionField) :
    highBarrierOvershootMeasure L x ω Set.univ = absorbedAtLevel L x ω := by
  classical
  simp [highBarrierOvershootMeasure, absorbedAtLevel, Measure.sum_apply,
    Measure.finsetSum_apply]


/-- The defining lintegral for the fieldwise exponential overshoot moment. -/
theorem criticalDaryHighBarrierFieldwiseExponentialMoment_eq_lintegral
    (d : ℕ) (ε L x : ℝ) (ω : ReproductionField) :
    criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x ω =
      ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d * z))
        ∂highBarrierOvershootMeasure L x ω := by
  rfl



/-- The defining lintegral for the annealed critical `d`-ary overshoot moment. -/
theorem criticalDaryHighBarrierExponentialMoment_eq_lintegral
    (d : ℕ) (hd : 2 ≤ d) (ε L x : ℝ) :
    criticalDaryHighBarrierExponentialMoment d hd ε L x =
      ∫⁻ ω, criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x ω
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  rfl



/-- The fieldwise exponential overshoot moment is measurable in the reproduction field. -/
theorem measurable_criticalDaryHighBarrierFieldwiseExponentialMoment
    (d : ℕ) (ε L x : ℝ) :
    Measurable (criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x) := by
  change Measurable (fun ω => criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x ω)
  simp_rw [daryOvershoot_criticalDaryHighBarrierFieldwiseExponentialMoment_eq_tsum]
  apply daryOvershoot_measurable_tsum_sum
  · intro n u
    have hgen : MeasurableSet {ω : ReproductionField | u ∈ generation (tree ω) n} :=
      (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp measurable_tree)
    have hpath : MeasurableSet {ω : ReproductionField |
        ∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L} := by
      rw [show {ω : ReproductionField |
          ∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L} =
          ⋂ k : Fin u.length, {ω | position x ω (u.take k.val) ∈ Set.Icc 0 L} by
        ext ω
        simp [Fin.forall_iff]]
      exact MeasurableSet.iInter fun k =>
        measurableSet_Icc.preimage (measurable_position x (u.take k.val))
    simpa only [Set.ofPred_mem_eq, Finset.mem_filter, Set.ofPred_and] using
      hgen.inter (hpath.inter
        (measurableSet_lt measurable_const (measurable_position x u)))
  · intro u
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_position x u).sub measurable_const)))



/-- The fieldwise moment vanishes exactly when there is no first strict upper exit. -/
theorem criticalDaryHighBarrierFieldwiseExponentialMoment_eq_zero_iff
    (d : ℕ) (ε L x : ℝ) (ω : ReproductionField) :
    criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x ω = 0 ↔
      ω ∉ highBarrierHitEvent L x := by
  have hm : Measurable (fun z : ℝ =>
      ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d * z))) := by
    fun_prop
  have hp : 0 < criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x ω ↔
      ω ∈ highBarrierHitEvent L x := by
    rw [criticalDaryHighBarrierFieldwiseExponentialMoment, lintegral_pos_iff_support hm]
    have hs : Function.support (fun z : ℝ =>
        ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d * z))) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [hs, pos_iff_ne_zero, daryOvershoot_highBarrierOvershootMeasure_univ]
    rfl
  simpa [pos_iff_ne_zero] using not_congr hp



/-- The annealed moment is its integral restricted to the first-strict-exit event. -/
theorem criticalDaryHighBarrierExponentialMoment_eq_setLIntegral
    (d : ℕ) (hd : 2 ≤ d) (ε L x : ℝ) :
    criticalDaryHighBarrierExponentialMoment d hd ε L x =
      ∫⁻ ω in highBarrierHitEvent L x,
        criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x ω
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  have hset : MeasurableSet (highBarrierHitEvent L x) :=
    (measurableSet_eq_fun ((measurable_absorbedAtLevel L).comp
      (measurable_const.prodMk measurable_id)) measurable_const).compl
  have hzero : (∫⁻ ω in (highBarrierHitEvent L x)ᶜ,
      criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x ω
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hset.compl] with ω hω
    exact (criticalDaryHighBarrierFieldwiseExponentialMoment_eq_zero_iff d ε L x ω).mpr hω
  unfold criticalDaryHighBarrierExponentialMoment
  rw [← lintegral_add_compl (μ := fieldLaw (sharedShiftCriticalDaryLaw d hd)) _ hset,
    hzero, add_zero]



/-- At a root-only upper exit, the fieldwise moment is evaluation at the root overshoot. -/
theorem criticalDaryHighBarrierFieldwiseExponentialMoment_of_root_absorbed
    (d : ℕ) {ε L x : ℝ} (hLx : L < x) (ω : ReproductionField) :
    criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x ω =
      ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d * (x - L))) := by
  simp [criticalDaryHighBarrierFieldwiseExponentialMoment,
    highBarrierOvershootMeasure_of_root_absorbed hLx]



/-- At a root-only upper exit, the annealed moment has the same exact value. -/
theorem criticalDaryHighBarrierExponentialMoment_of_root_absorbed
    (d : ℕ) (hd : 2 ≤ d) {ε L x : ℝ} (hLx : L < x) :
    criticalDaryHighBarrierExponentialMoment d hd ε L x =
      ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d * (x - L))) := by
  simp [criticalDaryHighBarrierExponentialMoment,
    criticalDaryHighBarrierFieldwiseExponentialMoment_of_root_absorbed d hLx]



private theorem daryOvershoot_first_moment_scaled_eq (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) :
    ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * L)) *
        criticalDaryHighBarrierExponentialMoment d hd 0 L x =
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * L)) *
        (∫⁻ ω, ∑' n, ∑ u ∈ CriticalDaryProgenyEstimatesAux.testedGeneration ω
          (CriticalDaryProgenyEstimatesAux.ExitAt (Set.Icc 0 L) (Set.Ioi L) x ω) n,
          CriticalDaryProgenyEstimatesAux.upperWeight (sharedShiftCriticalTilt d)
          (1 - sharedShiftCriticalTilt d) L (position x ω u)
          ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) := by
  classical
  congr 1
  unfold criticalDaryHighBarrierExponentialMoment
  apply lintegral_congr
  intro ω
  rw [daryOvershoot_criticalDaryHighBarrierFieldwiseExponentialMoment_eq_tsum]
  apply tsum_congr
  intro n
  unfold CriticalDaryProgenyEstimatesAux.testedGeneration
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro u _
    unfold CriticalDaryProgenyEstimatesAux.ExitAt
    simp
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hfinal : L < position x ω u := hu'.2.2
    have hnot : position x ω u ∉ Set.Icc (0 : ℝ) L := by
      intro hmem
      exact (not_lt_of_ge hmem.2) hfinal
    simp [CriticalDaryProgenyEstimatesAux.upperWeight,
      CriticalDaryProgenyEstimatesAux.upperBoundary,
      hfinal, hnot]

/-! ## Unconditioned fixed-start estimates -/

/-- The first-exponential-weight estimate `momentshl0` in [AidekonHuZindy2013], in original
coordinates, for `0 ≤ x ≤ L` and `1 ≤ ρ * L`, including `x = L`. For `d ≥ 2`,
`ρ > 0` makes the last condition nonvacuous by taking `L` large.
The finite extended constant
is independent of `L` and `x`
at fixed `d`. -/
theorem criticalDaryHighBarrierFirstExponentialMoment_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ L x : ℝ,
      0 ≤ x → x ≤ L → 1 ≤ sharedShiftCriticalTilt d * L →
      (ENNReal.ofReal (L * Real.exp (sharedShiftCriticalTilt d * L))) *
        criticalDaryHighBarrierExponentialMoment d hd 0 L x ≤
          C * ENNReal.ofReal ((1 + x) * Real.exp (sharedShiftCriticalTilt d * x)) := by
  refine ⟨ENNReal.ofReal (sharedShiftCriticalTilt d)⁻¹,
    ENNReal.ofReal_lt_top, fun L x hx hxL hLρ => ?_⟩
  have hL : 0 < L := by
    by_contra! h
    have hnonpos : sharedShiftCriticalTilt d * L ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos.le h
    linarith
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hρone : sharedShiftCriticalTilt d ≤ 1 := by
    exact (criticalDaryLaw_isCriticalLaw d hd).params.rho_le_one
  have hbound := (CriticalDaryOvershootMoments.weightedUpperExit_total_le
    (criticalDaryLaw_isCriticalLaw d hd).count (x := x)
    (CriticalDaryProgenyEstimatesAux.upperWeight (sharedShiftCriticalTilt d)
      (1 - sharedShiftCriticalTilt d) L)
    (CriticalDaryProgenyEstimatesAux.measurable_upperWeight _ _ _)
    (fun z hz => CriticalDaryProgenyEstimatesAux.upperWeight_step
      (criticalDaryLaw_isCriticalLaw d hd) hz)).trans
    (CriticalDaryProgenyEstimatesAux.upperWeight_le
      (criticalDaryLaw_isCriticalLaw d hd).params ⟨hx, hxL⟩ hLρ)
  have hscaled : ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * L)) *
      criticalDaryHighBarrierExponentialMoment d hd 0 L x ≤
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * L)) *
        ENNReal.ofReal ((1 + sharedShiftCriticalTilt d * x) *
          Real.exp (sharedShiftCriticalTilt d * (x - L)) / (sharedShiftCriticalTilt d * L)) := by
    rw [daryOvershoot_first_moment_scaled_eq]
    exact mul_le_mul_right hbound _
  have hfactor : ENNReal.ofReal (L * Real.exp (sharedShiftCriticalTilt d * L)) *
      criticalDaryHighBarrierExponentialMoment d hd 0 L x =
      ENNReal.ofReal L * (ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * L)) *
        criticalDaryHighBarrierExponentialMoment d hd 0 L x) := by
    rw [ENNReal.ofReal_mul hL.le]
    ac_rfl
  have hscale : ENNReal.ofReal L *
      (ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * L)) *
        ENNReal.ofReal ((1 + sharedShiftCriticalTilt d * x) *
          Real.exp (sharedShiftCriticalTilt d * (x - L)) / (sharedShiftCriticalTilt d * L))) =
      ENNReal.ofReal ((1 + sharedShiftCriticalTilt d * x) *
        Real.exp (sharedShiftCriticalTilt d * x) / sharedShiftCriticalTilt d) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hL.le]
    congr 1
    calc
      _ = (1 + sharedShiftCriticalTilt d * x) *
          (Real.exp (sharedShiftCriticalTilt d * L) *
            Real.exp (sharedShiftCriticalTilt d * (x - L))) / sharedShiftCriticalTilt d := by
        field_simp [hL.ne', hρ.ne']
      _ = _ := by
        rw [← Real.exp_add]
        ring_nf
  have hfinal : ENNReal.ofReal ((1 + sharedShiftCriticalTilt d * x) *
      Real.exp (sharedShiftCriticalTilt d * x) / sharedShiftCriticalTilt d) ≤
      ENNReal.ofReal (sharedShiftCriticalTilt d)⁻¹ *
        ENNReal.ofReal ((1 + x) * Real.exp (sharedShiftCriticalTilt d * x)) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρ.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv, mul_comm (sharedShiftCriticalTilt d)⁻¹]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hρone) hx]) (Real.exp_nonneg _))
      (inv_nonneg.mpr hρ.le)
  rw [hfactor]
  exact (mul_le_mul_right hscaled _).trans_eq hscale |>.trans hfinal



private theorem daryOvershoot_higher_moment_le (d : ℕ) (hd : 2 ≤ d) {L x : ℝ}
    (hx : x ∈ Set.Icc 0 L)
      (hLρ : 1 ≤ sharedShiftCriticalTilt d * L) :
    criticalDaryHighBarrierExponentialMoment d hd
          ((1 - sharedShiftCriticalTilt d) / (2 * sharedShiftCriticalTilt d)) L x ≤
        2 * ENNReal.ofReal ((1 + sharedShiftCriticalTilt d * x) *
          Real.exp (sharedShiftCriticalTilt d * (x - L)) / (sharedShiftCriticalTilt d * L)) := by
    classical
    have hρ := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
    have hexp : (1 + (1 - sharedShiftCriticalTilt d) /
        (2 * sharedShiftCriticalTilt d)) * sharedShiftCriticalTilt d =
        sharedShiftCriticalTilt d + (1 - sharedShiftCriticalTilt d) / 2 := by
      field_simp [hρ.ne']
    have hbound := CriticalDaryOvershootMoments.weightedUpperExit_total_le
      (criticalDaryLaw_isCriticalLaw d hd).count (x := x)
      (CriticalDaryOvershootMoments.higherUpperWeight d L)
      (CriticalDaryOvershootMoments.measurable_higherUpperWeight d L)
      (fun _ => CriticalDaryOvershootMoments.higherUpperWeight_step d hd)
    have heq : criticalDaryHighBarrierExponentialMoment d hd
        ((1 - sharedShiftCriticalTilt d) / (2 * sharedShiftCriticalTilt d)) L x =
        ∫⁻ ω, ∑' n, ∑ u ∈ CriticalDaryProgenyEstimatesAux.testedGeneration ω
          (CriticalDaryProgenyEstimatesAux.ExitAt (Set.Icc 0 L) (Set.Ioi L) x ω) n,
          CriticalDaryOvershootMoments.higherUpperWeight d L (position x ω u)
          ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
      unfold criticalDaryHighBarrierExponentialMoment
      apply lintegral_congr
      intro ω
      rw [daryOvershoot_criticalDaryHighBarrierFieldwiseExponentialMoment_eq_tsum]
      apply tsum_congr
      intro n
      unfold CriticalDaryProgenyEstimatesAux.testedGeneration
      apply Finset.sum_congr
      · apply Finset.filter_congr
        intro u _
        simp [CriticalDaryProgenyEstimatesAux.ExitAt]
      · intro u hu
        have hfinal := (Finset.mem_filter.mp hu).2.2
        rw [CriticalDaryOvershootMoments.higherUpperWeight_of_exit (d := d) hfinal, hexp]
    rw [heq]
    refine hbound.trans ?_
    rw [CriticalDaryOvershootMoments.higherUpperWeight_of_mem (d := d) hx]
    exact mul_le_mul_right (CriticalDaryProgenyEstimatesAux.upperWeight_le
      (criticalDaryLaw_isCriticalLaw d hd).params hx hLρ) 2


/-- At the origin, for `1 ≤ ρ * L`, a sufficiently small higher exponent satisfies the `last8`
estimate in [AidekonHuZindy2013]. -/
theorem criticalDaryHighBarrierHigherExponentialMoment_zero_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ L : ℝ,
      1 ≤ sharedShiftCriticalTilt d * L →
      (ENNReal.ofReal (L * Real.exp (sharedShiftCriticalTilt d * L))) *
        criticalDaryHighBarrierExponentialMoment d hd ε L 0 ≤ C := by
  refine ⟨(1 - sharedShiftCriticalTilt d) / (2 * sharedShiftCriticalTilt d),
    div_pos (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
      (mul_pos two_pos (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos),
    2 * ENNReal.ofReal ((1 + sharedShiftCriticalTilt d * 0) *
      Real.exp (sharedShiftCriticalTilt d * 0) / sharedShiftCriticalTilt d),
    ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, fun L hLρ => ?_⟩
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hL : 0 < L := by
    by_contra! h
    have hnonpos : sharedShiftCriticalTilt d * L ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hρ.le h
    linarith
  have hzero : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  refine (mul_le_mul_right (daryOvershoot_higher_moment_le d hd hzero hLρ) _).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  calc
    _ = (1 + sharedShiftCriticalTilt d * 0) *
        (Real.exp (sharedShiftCriticalTilt d * L) *
          Real.exp (sharedShiftCriticalTilt d * (0 - L))) /
          sharedShiftCriticalTilt d := by
      field_simp [hL.ne', hρ.ne']
    _ = _ := by
      rw [← Real.exp_add]
      congr 3
      ring



/-- For every fixed nonnegative start, the unconditioned higher-exponential exit sum in
[AidekonHuZindy2013] is `O_{d,x} (exp (-ρ * L) / L)`. AHZ's `momentshl0` is the general-start
first-weight estimate and `last8` is the origin higher-weight estimate. This fixed-start
higher-weight extension uses weighted generation induction with the d-ary tilted Laplace
residual at the upper exit, controlling the higher terminal weight by the first-weight upper-exit
potential. The stopped positive-walk transform gives an alternative argument. -/
theorem eventually_criticalDaryHighBarrierExponentialMoment_le
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ L : ℝ in atTop,
        (ENNReal.ofReal (L * Real.exp (sharedShiftCriticalTilt d * L))) *
          criticalDaryHighBarrierExponentialMoment d hd ε L x ≤ C := by
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  refine ⟨(1 - sharedShiftCriticalTilt d) / (2 * sharedShiftCriticalTilt d),
    div_pos (criticalDaryLaw_isCriticalLaw d hd).params.a_pos (by positivity),
    2 * ENNReal.ofReal ((1 + sharedShiftCriticalTilt d * x) *
      Real.exp (sharedShiftCriticalTilt d * x) / sharedShiftCriticalTilt d),
    ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop (sharedShiftCriticalTilt d)⁻¹] with
    L hxL hLρ
  have hL : 0 < L := (inv_pos.mpr hρ).trans_le hLρ
  have hLρ' : 1 ≤ sharedShiftCriticalTilt d * L := by
    simpa [hρ.ne'] using mul_le_mul_of_nonneg_left hLρ hρ.le
  refine (mul_le_mul_right (daryOvershoot_higher_moment_le d hd ⟨hx, hxL⟩ hLρ') _).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  calc
    _ = (1 + sharedShiftCriticalTilt d * x) *
        (Real.exp (sharedShiftCriticalTilt d * L) *
          Real.exp (sharedShiftCriticalTilt d * (x - L))) /
          sharedShiftCriticalTilt d := by
      field_simp [hL.ne', hρ.ne']
    _ = _ := by
      rw [← Real.exp_add]
      congr 3
      ring

/-! ## The two moment conclusions -/



private theorem daryOvershoot_eventually_scaled_hittingProbability_pos
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℝ in atTop,
      B ≤ (L * Real.exp (sharedShiftCriticalTilt d * L)) *
        criticalDaryHighBarrierHittingProbability d hd L x := by
  have hstart : 0 < criticalDaryHighBarrierStartWeight d hd x := by
    rw [criticalDaryHighBarrierStartWeight_eq d hd hx]
    apply mul_pos
    · have hCR : 0 < criticalDaryHighBarrierCR d := by
        have ha := (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
        have ht := sharedShiftCriticalTilt_eq d
        unfold criticalDaryHighBarrierCR
        nlinarith
      nlinarith [mul_nonneg hCR.le hx]
    · exact Real.exp_pos _
  have htarget : 0 < criticalDaryHighBarrierStartWeight d hd x *
      criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ) :=
    mul_pos hstart (criticalDaryHighBarrierLaplace_zero_pos d hd)
  let B : ℝ := criticalDaryHighBarrierStartWeight d hd x *
    criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ) / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hbelow := (tendsto_order.1
    (tendsto_criticalDaryHighBarrierHittingProbability d hd hx)).1 B
      (by simpa [B] using htarget)
  exact ⟨B, hB, hbelow.mono fun _ hL => hL.le⟩

/-! ## I3 asymptotics and the two moment conclusions -/

/-- The eventual conditional higher-exponential bound. Numerator, denominator and bound remain in
`ℝ≥0∞`; the denominator is the all-hit probability under the critical `d`-ary field. For
`0 ≤ x`, `criticalDaryHighBarrierHittingProbability_pos` makes this denominator positive.
Extended nonnegative division
introduces no zero-denominator `⊤`. -/
theorem eventually_criticalDaryHighBarrierOvershootMoment_le
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ L : ℝ in atTop,
        (∫⁻ ω in highBarrierHitEvent L x,
          ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d * z))
            ∂highBarrierOvershootMeasure L x ω
          ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) /
            fieldLaw (sharedShiftCriticalDaryLaw d hd) (highBarrierHitEvent L x) ≤ C := by
  obtain ⟨ε, hε, C, hC, hbound⟩ :=
    eventually_criticalDaryHighBarrierExponentialMoment_le d hd hx
  obtain ⟨B, hB, hbelow⟩ := daryOvershoot_eventually_scaled_hittingProbability_pos d hd hx
  refine ⟨ε, hε, C / ENNReal.ofReal B,
    ENNReal.div_lt_top hC.ne (ENNReal.ofReal_pos.mpr hB).ne', ?_⟩
  filter_upwards [hbound, hbelow, eventually_gt_atTop (0 : ℝ)] with L hLe hLhit hL
  let A : ℝ := L * Real.exp (sharedShiftCriticalTilt d * L)
  have hA : 0 < A := mul_pos hL (Real.exp_pos _)
  have hden : ENNReal.ofReal B ≤ ENNReal.ofReal A *
      fieldLaw (sharedShiftCriticalDaryLaw d hd) (highBarrierHitEvent L x) := by
    have hle : B ≤ A * ((fieldLaw (sharedShiftCriticalDaryLaw d hd))
        (highBarrierHitEvent L x)).toReal := hLhit
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by
      rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  have hmoment : (∫⁻ ω in highBarrierHitEvent L x,
      ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d * z))
        ∂highBarrierOvershootMeasure L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) =
      criticalDaryHighBarrierExponentialMoment d hd ε L x := by
    rw [criticalDaryHighBarrierExponentialMoment_eq_setLIntegral]
    rfl
  rw [hmoment]
  calc
    criticalDaryHighBarrierExponentialMoment d hd ε L x /
        fieldLaw (sharedShiftCriticalDaryLaw d hd) (highBarrierHitEvent L x) =
      (ENNReal.ofReal A * criticalDaryHighBarrierExponentialMoment d hd ε L x) /
        (ENNReal.ofReal A * fieldLaw (sharedShiftCriticalDaryLaw d hd)
          (highBarrierHitEvent L x)) := by
        symm
        exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hA).ne'
          ENNReal.ofReal_ne_top
    _ ≤ C / (ENNReal.ofReal A * fieldLaw (sharedShiftCriticalDaryLaw d hd)
        (highBarrierHitEvent L x)) :=
      ENNReal.div_le_div_right (by simpa [A] using hLe) _
    _ ≤ C / ENNReal.ofReal B := ENNReal.div_le_div_left hden _



private theorem daryOvershoot_jointLaplaceENNReal_char (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (f : ℝ → ℝ) :
    criticalDaryHighBarrierJointLaplaceENNReal d hd L x f =
      ∫⁻ ω in highBarrierHitEvent L x,
        if highBarrierLaplaceMass L x f ω = ⊤ then 0
        else ENNReal.ofReal (Real.exp (-(highBarrierLaplaceMass L x f ω).toReal))
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) :=
  CriticalDaryOvershootMoments.jointLaplaceENNReal_eq (sharedShiftCriticalDaryLaw d hd) L x f

private theorem daryOvershoot_jointLaplace_toReal_char (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (f : ℝ → ℝ) :
    criticalDaryHighBarrierJointLaplace d hd L x f =
      (∫⁻ ω in highBarrierHitEvent L x,
        if highBarrierLaplaceMass L x f ω = ⊤ then 0
        else ENNReal.ofReal (Real.exp (-(highBarrierLaplaceMass L x f ω).toReal))
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)).toReal :=
  CriticalDaryOvershootMoments.jointLaplace_eq_toReal (sharedShiftCriticalDaryLaw d hd) L x f

/-- Compact truncation and passage to I3's full conditional limit give a finite higher
exponential moment under the same `𝓡⁻¹`-biased law. The three hypotheses are respectively its
probability, support, and conditional-Laplace limit interface. The proof uses the private
`CriticalDaryOvershootMomentsAuxLaplace` characterizations of the arbitrary-test joint transform
and pointwise Laplace evaluator; it does not rely on I3's private comparison helper. -/
theorem criticalDaryHighBarrierInverseSpineBiasedLaw_exponentialMoment_finite
    (d : ℕ) (hd : 2 ≤ d) (Q : Measure CriticalHighBarrierInverseSpineSample)
    (hprob : IsProbabilityMeasure (criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q))
    (hsupport : ∀ᵐ p ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q,
      p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1)
    (hlimit : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      (∀ y, 0 ≤ f y) →
      Tendsto (fun L : ℝ => criticalDaryHighBarrierConditionalLaplace d hd L 0 f) atTop
        (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
          ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q))) :
    ∃ ε : ℝ, 0 < ε ∧
      (∫⁻ p, ∫⁻ z,
        ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d * z))
        ∂p.1.1 ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q) < ⊤ := by
  classical
  obtain ⟨ε, hε, C, hC, hbound⟩ :=
    eventually_criticalDaryHighBarrierOvershootMoment_le d hd (x := 0) le_rfl
  let a : ℝ := (1 + ε / 2) * sharedShiftCriticalTilt d
  let b : ℝ := (1 + ε) * sharedShiftCriticalTilt d
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (|a| + b))
  let P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  have ha : 0 < a := mul_pos (by positivity)
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hb : 0 < b := mul_pos (by positivity)
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hab : a ≤ b := by
    dsimp [a, b]
    nlinarith [(criticalDaryLaw_isCriticalLaw d hd).params.rho_pos]
  have hKC : K < ⊤ := ENNReal.ofReal_lt_top
  have hν : Measurable fun p : CriticalHighBarrierInverseSpineSample => p.1.1 :=
    measurable_fst.comp measurable_fst
  have hmeasMass (L : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
      Measurable (highBarrierLaplaceMass L 0 f) :=
    CriticalDaryOvershootMoments.measurable_highBarrierLaplaceMass L 0 f hf
  have hhit0 : ∀ᶠ L : ℝ in atTop, P (highBarrierHitEvent L 0) ≠ 0 := by
    obtain ⟨B, hB, hbelow⟩ := daryOvershoot_eventually_scaled_hittingProbability_pos d hd le_rfl
    filter_upwards [hbelow] with L hL hzero
    have hp : criticalDaryHighBarrierHittingProbability d hd L 0 = 0 := by
      simp [criticalDaryHighBarrierHittingProbability, P, hzero]
    rw [hp, mul_zero] at hL
    exact (not_le_of_gt hB hL)
  have hupper (n : ℕ) (t : ℝ) (ht : 0 < t) : ∀ᶠ L : ℝ in atTop,
      1 - criticalDaryHighBarrierConditionalLaplace d hd L 0
          (fun z => t * unitRampExponentialCutoff a n z) ≤
        t * (K * C).toReal := by
    filter_upwards [hbound, hhit0] with L hm hH0
    let H := highBarrierHitEvent L 0
    let M : ReproductionField → ℝ≥0∞ :=
      criticalDaryHighBarrierFieldwiseExponentialMoment d ε L 0
    let w : ReproductionField → ℝ≥0∞ := fun ω => K * M ω
    let f : ℝ → ℝ := unitRampExponentialCutoff a n
    let v : ReproductionField → ℝ := highBarrierLaplaceValue L 0 (fun z => t * f z)
    have hfmeas : Measurable f := (unitRampExponentialCutoff_continuous a n).measurable
    have hmass : Measurable (highBarrierLaplaceMass L 0 (fun z => t * f z)) :=
      hmeasMass L _ ((measurable_const.mul hfmeas))
    have hvval (ω : ReproductionField) : v ω =
        if highBarrierLaplaceMass L 0 (fun z => t * f z) ω = ⊤ then 0
        else Real.exp (-(highBarrierLaplaceMass L 0 (fun z => t * f z) ω).toReal) :=
      CriticalDaryOvershootMoments.highBarrierLaplaceValue_eq L 0 (fun z => t * f z) ω
    have hv : Measurable v := by
      rw [show v = (fun ω => if highBarrierLaplaceMass L 0 (fun z => t * f z) ω = ⊤
        then 0 else Real.exp (-(highBarrierLaplaceMass L 0 (fun z => t * f z) ω).toReal))
        from funext hvval]
      exact Measurable.ite (measurableSet_eq_fun hmass measurable_const)
        measurable_const (Real.measurable_exp.comp hmass.ennreal_toReal.neg)
    have hv0 (ω : ReproductionField) : 0 ≤ v ω := by
      rw [hvval]
      split_ifs
      · exact le_rfl
      · exact Real.exp_nonneg _
    have hv1 (ω : ReproductionField) : v ω ≤ 1 := by
      rw [hvval]
      split_ifs
      · exact zero_le_one
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
    have hmoment : (∫⁻ ω in H, w ω ∂P) / P H ≤ K * C := by
      change (∫⁻ ω in H,
        K * criticalDaryHighBarrierFieldwiseExponentialMoment d ε L 0 ω ∂P) / P H ≤ K * C
      rw [lintegral_const_mul' _ _ hKC.ne, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    have hvw (ω : ReproductionField) :
        ENNReal.ofReal (1 - v ω) ≤ ENNReal.ofReal t * w ω := by
      have hcut : highBarrierLaplaceMass L 0 (fun z => t * f z) ω ≤
          ENNReal.ofReal t *
            (K * criticalDaryHighBarrierFieldwiseExponentialMoment d ε L 0 ω) := by
        calc
          highBarrierLaplaceMass L 0 (fun z => t * f z) ω =
              ENNReal.ofReal t * ∫⁻ z, ENNReal.ofReal (f z)
                ∂highBarrierOvershootMeasure L 0 ω := by
              rw [CriticalDaryOvershootMoments.highBarrierLaplaceMass_eq_lintegral]
              simp_rw [ENNReal.ofReal_mul ht.le]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal t *
            (K * criticalDaryHighBarrierFieldwiseExponentialMoment d ε L 0 ω) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [criticalDaryHighBarrierFieldwiseExponentialMoment,
                ← lintegral_const_mul' _ _ hKC.ne]
              apply lintegral_mono
              intro z
              change ENNReal.ofReal (f z) ≤ ENNReal.ofReal (Real.exp (|a| + b)) *
                ENNReal.ofReal (Real.exp (b * z))
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (unitRampExponentialCutoff_le_exp ha.le hab n z)
      by_cases htop : highBarrierLaplaceMass L 0 (fun z => t * f z) ω = ⊤
      · have hright : ENNReal.ofReal t *
          (K * criticalDaryHighBarrierFieldwiseExponentialMoment d ε L 0 ω) = ⊤ :=
          top_unique (htop ▸ hcut)
        rw [hvval]
        simp [htop, w, M, hright]
      · calc
          ENNReal.ofReal (1 - v ω) ≤ ENNReal.ofReal
              (highBarrierLaplaceMass L 0 (fun z => t * f z) ω).toReal := by
            apply ENNReal.ofReal_le_ofReal
            have h := Real.add_one_le_exp
              (-(highBarrierLaplaceMass L 0 (fun z => t * f z) ω).toReal)
            rw [hvval]
            simp only [htop, ↓reduceIte]
            nlinarith
          _ = highBarrierLaplaceMass L 0 (fun z => t * f z) ω :=
            ENNReal.ofReal_toReal htop
          _ ≤ ENNReal.ofReal t * w ω := by simpa [w, M] using hcut
    simpa only [criticalDaryHighBarrierConditionalLaplace,
      daryOvershoot_jointLaplace_toReal_char, criticalDaryHighBarrierHittingProbability,
      criticalDaryHighBarrierJointLaplaceENNReal, CriticalDaryOvershootMoments.ofReal_highBarrierLaplaceValue_eq,
      H, v, f, P] using
      conditional_one_sub_ratio_le_of_pointwise H hv hv0 hv1 ht hH0
        (ENNReal.mul_lt_top hKC hC) hmoment hvw
  have hpre (n : ℕ) :
      (∫⁻ p, ∫⁻ z, ENNReal.ofReal (unitRampExponentialCutoff a n z)
        ∂p.1.1 ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q) ≤ K * C := by
    let ν := criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q
    let m : CriticalHighBarrierInverseSpineSample → ℝ :=
      fun p => ∫ z, unitRampExponentialCutoff a n z ∂p.1.1
    have hm : AEMeasurable m ν := kernel_aemeasurable_compact_integral hν
      (unitRampExponentialCutoff_continuous a n)
      (unitRampExponentialCutoff_compactSupport a n)
      (unitRampExponentialCutoff_nonneg a n) (hsupport.mono fun p hp => hp.2)
    have hm0 : ∀ p, 0 ≤ m p := fun p => integral_nonneg
      (unitRampExponentialCutoff_nonneg a n)
    change (∫⁻ p, ∫⁻ z, ENNReal.ofReal (unitRampExponentialCutoff a n z)
      ∂p.1.1 ∂ν) ≤ K * C
    have hboundm : (∫⁻ p, ENNReal.ofReal (m p) ∂ν) ≤ ENNReal.ofReal (K * C).toReal := by
      apply nonneg_lintegral_ofReal_le_of_laplace_bound hm hm0
      intro t ht
      change 1 - (∫ p, Real.exp (-t * ∫ z, unitRampExponentialCutoff a n z ∂p.1.1)
        ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q) ≤ t * (K * C).toReal
      have hh := (hlimit (fun z => t * unitRampExponentialCutoff a n z)
        (continuous_const.mul (unitRampExponentialCutoff_continuous a n))
        (unitRampExponentialCutoff_compactSupport a n).mul_left
        (fun z => mul_nonneg ht.le (unitRampExponentialCutoff_nonneg a n z))).const_sub 1
      have heq : (∫ p, Real.exp (-∫ z, t * unitRampExponentialCutoff a n z ∂p.1.1)
          ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q) =
          ∫ p, Real.exp (-t * ∫ z, unitRampExponentialCutoff a n z ∂p.1.1)
            ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q := by
        apply integral_congr_ae
        filter_upwards with p
        congr 2
        rw [integral_const_mul, neg_mul]
      rw [heq] at hh
      refine le_of_tendsto hh ?_
      simpa only [criticalDaryHighBarrierConditionalLaplace, criticalDaryHighBarrierJointLaplace,
        criticalDaryHighBarrierHittingProbability, P] using hupper n t ht
    calc
      (∫⁻ p, ∫⁻ z, ENNReal.ofReal (unitRampExponentialCutoff a n z) ∂p.1.1 ∂ν) =
          ∫⁻ p, ENNReal.ofReal (m p) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hsupport] with p hp
        let _ : IsLocallyFiniteMeasure p.1.1 := hp.2
        exact (ofReal_integral_eq_lintegral_ofReal
          ((unitRampExponentialCutoff_continuous a n).integrable_of_hasCompactSupport
            (unitRampExponentialCutoff_compactSupport a n))
          (Eventually.of_forall (unitRampExponentialCutoff_nonneg a n))).symm
      _ ≤ ENNReal.ofReal (K * C).toReal := hboundm
      _ = K * C := ENNReal.ofReal_toReal (ENNReal.mul_ne_top hKC.ne hC.ne)
  let G : ℕ → CriticalHighBarrierInverseSpineSample → ℝ≥0∞ := fun n p =>
    ∫⁻ z, ENNReal.ofReal (unitRampExponentialCutoff a n z) ∂p.1.1
  have hgm (n : ℕ) : Measurable (G n) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
      (unitRampExponentialCutoff_continuous a n).measurable)).comp hν
  have hmono : ∀ p, Monotone fun n => G n p := by
    intro p n m hnm
    apply lintegral_mono
    intro z
    exact ENNReal.ofReal_le_ofReal (unitRampExponentialCutoff_mono hnm z)
  have hGlim : (∀ᵐ p ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q,
      Tendsto (fun n => G n p) atTop (𝓝 (∫⁻ z,
        ENNReal.ofReal (Real.exp (a * z)) ∂p.1.1))) := by
    filter_upwards [hsupport] with p hp
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact (ENNReal.measurable_ofReal.comp
        (unitRampExponentialCutoff_continuous a n).measurable).aemeasurable
    · exact Eventually.of_forall fun z _ _ hnm => ENNReal.ofReal_le_ofReal
        (unitRampExponentialCutoff_mono hnm z)
    · have hz : ∀ z ∈ Set.Ioi (0 : ℝ),
          Tendsto (fun n => ENNReal.ofReal (unitRampExponentialCutoff a n z)) atTop
            (𝓝 (ENNReal.ofReal (Real.exp (a * z)))) := by
        intro z hz
        apply Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [unitRampExponentialCutoff_tendsto (a := a) z hz] with n hn
        rw [hn]
      have hae : (∀ᵐ z ∂p.1.1, z ∈ Set.Ioi (0 : ℝ)) := by
        have hset : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := by
          ext z
          simp
        rw [ae_iff]
        change p.1.1 (Set.Ioi 0)ᶜ = 0
        rw [hset]
        exact hp.1
      filter_upwards [hae] with z hzmem
      exact hz z hzmem
  have hlimG := lintegral_tendsto_of_tendsto_of_monotone
    (μ := criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q)
    (fun n => (hgm n).aemeasurable)
    (Eventually.of_forall hmono) hGlim
  refine ⟨ε / 2, by positivity, ?_⟩
  change (∫⁻ p, ∫⁻ z, ENNReal.ofReal (Real.exp (a * z))
    ∂p.1.1 ∂criticalDaryHighBarrierInverseSpineBiasedLaw d hd Q) < ⊤
  exact (le_of_tendsto hlimG (Eventually.of_forall fun n => by simpa [G] using hpre n)).trans_lt
    (ENNReal.mul_lt_top hKC hC)



end BGW.BranchingRandomWalk
