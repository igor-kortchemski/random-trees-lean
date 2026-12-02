/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitInverseLaw
public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitFiniteComputations
import BGW.BranchingRandomWalk.CriticalUndershoot
import all BGW.BranchingRandomWalk.CriticalBinaryOvershootMomentsAuxUpper
import all BGW.BranchingRandomWalk.CriticalBinaryOvershootMomentsAuxLimit
public import Mathlib.Topology.Algebra.Support

/-!
# Critical binary overshoot moments

Exponential exit-sum bounds for the critical binary branching random walk.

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

/-! ## Exponential exit-sum moments -/

/-- The fieldwise overshoot moment at exponent `(1+ε) * ρ`. -/
@[expose] def highBarrierExponentialMoment (ε L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * criticalBinaryTilt * z))
    ∂highBarrierOvershootMeasure L x ω

/-- Its unconditioned expectation under the critical binary field. -/
@[expose] def criticalHighBarrierExponentialMoment (ε L x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, highBarrierExponentialMoment ε L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw

private theorem binaryOvershoot_measurable_tsum_sum {β ι : Type*} [MeasurableSpace β]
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

private theorem binaryOvershoot_highBarrierExponentialMoment_eq_tsum (ε L x : ℝ)
    (ω : ReproductionField) :
    highBarrierExponentialMoment ε L x ω =
      ∑' n : ℕ, ∑ u ∈ (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
          L < position x ω u),
        ENNReal.ofReal (Real.exp ((1 + ε) * criticalBinaryTilt *
          (position x ω u - L))) := by
  simp only [highBarrierExponentialMoment, highBarrierOvershootMeasure,
    lintegral_sum_measure, lintegral_finsetSum_measure, lintegral_dirac]

private theorem binaryOvershoot_highBarrierOvershootMeasure_univ (L x : ℝ)
    (ω : ReproductionField) :
    highBarrierOvershootMeasure L x ω Set.univ = absorbedAtLevel L x ω := by
  classical
  simp [highBarrierOvershootMeasure, absorbedAtLevel, Measure.sum_apply,
    Measure.finsetSum_apply]

/-- The defining lintegral for the fieldwise exponential overshoot moment. -/
theorem highBarrierExponentialMoment_eq_lintegral (ε L x : ℝ)
    (ω : ReproductionField) :
    highBarrierExponentialMoment ε L x ω =
      ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * criticalBinaryTilt * z))
        ∂highBarrierOvershootMeasure L x ω := by
  rfl

/-- The defining lintegral for the annealed critical binary overshoot moment. -/
theorem criticalHighBarrierExponentialMoment_eq_lintegral (ε L x : ℝ) :
    criticalHighBarrierExponentialMoment ε L x =
      ∫⁻ ω, highBarrierExponentialMoment ε L x ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  rfl

/-- The fieldwise exponential overshoot moment is measurable in the reproduction field. -/
theorem measurable_highBarrierExponentialMoment (ε L x : ℝ) :
    Measurable (highBarrierExponentialMoment ε L x) := by
  change Measurable (fun ω => highBarrierExponentialMoment ε L x ω)
  simp_rw [binaryOvershoot_highBarrierExponentialMoment_eq_tsum]
  apply binaryOvershoot_measurable_tsum_sum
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

/-- The fieldwise overshoot moment vanishes exactly off the high-barrier hitting event. -/
theorem highBarrierExponentialMoment_eq_zero_iff (ε L x : ℝ)
    (ω : ReproductionField) :
    highBarrierExponentialMoment ε L x ω = 0 ↔
      ω ∉ highBarrierHitEvent L x := by
  have hm : Measurable (fun z : ℝ =>
      ENNReal.ofReal (Real.exp ((1 + ε) * criticalBinaryTilt * z))) := by
    fun_prop
  have hp : 0 < highBarrierExponentialMoment ε L x ω ↔
      ω ∈ highBarrierHitEvent L x := by
    rw [highBarrierExponentialMoment, lintegral_pos_iff_support hm]
    have hs : Function.support (fun z : ℝ =>
        ENNReal.ofReal (Real.exp ((1 + ε) * criticalBinaryTilt * z))) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [hs, pos_iff_ne_zero, binaryOvershoot_highBarrierOvershootMeasure_univ]
    rfl
  simpa [pos_iff_ne_zero] using not_congr hp

/-- Restricting the annealed moment to the hitting event leaves its value unchanged. -/
theorem criticalHighBarrierExponentialMoment_eq_setLIntegral (ε L x : ℝ) :
    criticalHighBarrierExponentialMoment ε L x =
      ∫⁻ ω in highBarrierHitEvent L x, highBarrierExponentialMoment ε L x ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  have hset : MeasurableSet (highBarrierHitEvent L x) :=
    (measurableSet_eq_fun ((measurable_absorbedAtLevel L).comp
      (measurable_const.prodMk measurable_id)) measurable_const).compl
  have hzero : (∫⁻ ω in (highBarrierHitEvent L x)ᶜ,
      highBarrierExponentialMoment ε L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem hset.compl] with ω hω
    exact (highBarrierExponentialMoment_eq_zero_iff ε L x ω).mpr hω
  unfold criticalHighBarrierExponentialMoment
  rw [← lintegral_add_compl (μ := fieldLaw sharedShiftCriticalBinaryLaw) _ hset,
    hzero, add_zero]

/-- At a root-only upper exit, the fieldwise moment is evaluation at the root overshoot. -/
theorem highBarrierExponentialMoment_of_root_absorbed {ε L x : ℝ}
    (hLx : L < x) (ω : ReproductionField) :
    highBarrierExponentialMoment ε L x ω =
      ENNReal.ofReal (Real.exp ((1 + ε) * criticalBinaryTilt * (x - L))) := by
  simp [highBarrierExponentialMoment, highBarrierOvershootMeasure_of_root_absorbed hLx]

/-- At a root-only upper exit, the unconditioned moment has the same exact value. -/
theorem criticalHighBarrierExponentialMoment_of_root_absorbed {ε L x : ℝ}
    (hLx : L < x) :
    criticalHighBarrierExponentialMoment ε L x =
      ENNReal.ofReal (Real.exp ((1 + ε) * criticalBinaryTilt * (x - L))) := by
  simp [criticalHighBarrierExponentialMoment,
    highBarrierExponentialMoment_of_root_absorbed hLx]

private theorem binaryOvershoot_first_moment_scaled_eq (L x : ℝ) :
    ENNReal.ofReal (Real.exp (criticalBinaryTilt * L)) *
        criticalHighBarrierExponentialMoment 0 L x =
      ENNReal.ofReal (Real.exp (criticalBinaryTilt * L)) *
        (∫⁻ ω, ∑' n, ∑ u ∈ CriticalProgenyMoments.testedGeneration ω
          (CriticalProgenyMoments.ExitAt (Set.Icc 0 L) (Set.Ioi L)
            (fun _ _ _ => True) x ω) n,
          CriticalProgenyMoments.upperWeight L (position x ω u)
          ∂fieldLaw sharedShiftCriticalBinaryLaw) := by
  classical
  congr 1
  unfold criticalHighBarrierExponentialMoment
  apply lintegral_congr
  intro ω
  rw [binaryOvershoot_highBarrierExponentialMoment_eq_tsum]
  apply tsum_congr
  intro n
  unfold CriticalProgenyMoments.testedGeneration
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro u _
    unfold CriticalProgenyMoments.ExitAt
    simp
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hfinal : L < position x ω u := hu'.2.2.1
    have hnot : position x ω u ∉ Set.Icc (0 : ℝ) L := by
      intro hmem
      exact (not_lt_of_ge hmem.2) hfinal
    simp [CriticalProgenyMoments.upperWeight, CriticalProgenyMoments.upperBoundary,
      hfinal, hnot, criticalBinaryTilt]

/-! ## Unconditioned fixed-start estimates -/

/-- The first-exponential-weight estimate `momentshl0` in [AidekonHuZindy2013], in original
coordinates, for `0 ≤ x ≤ L` and `1 ≤ criticalBinaryTilt * L`, including `x = L`. The finite
extended constant is independent of `L` and `x`. -/
theorem criticalHighBarrierFirstExponentialMoment_le :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ L x : ℝ,
      0 ≤ x → x ≤ L → 1 ≤ criticalBinaryTilt * L →
      (ENNReal.ofReal (L * Real.exp (criticalBinaryTilt * L))) *
        criticalHighBarrierExponentialMoment 0 L x ≤
          C * ENNReal.ofReal ((1 + x) * Real.exp (criticalBinaryTilt * x)) := by
  refine ⟨ENNReal.ofReal criticalBinaryTilt⁻¹,
    ENNReal.ofReal_lt_top, fun L x hx hxL hLρ => ?_⟩
  have hL : 0 < L := by
    by_contra! h
    have hnonpos : criticalBinaryTilt * L ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos criticalBinaryTilt_pos.le h
    linarith
  have hρ : 0 < criticalBinaryTilt := criticalBinaryTilt_pos
  have hρone : criticalBinaryTilt ≤ 1 := by
    exact (sharedShiftCriticalTilt_lt_one (d := 2) (by norm_num)).le
  have hbound := (CriticalProgenyMoments.weightedUpperExit_total_le (x := x)
    (CriticalProgenyMoments.upperWeight L) (CriticalProgenyMoments.measurable_upperWeight L)
    (fun _ => CriticalProgenyMoments.upperWeight_step)).trans
    (CriticalProgenyMoments.upperWeight_le ⟨hx, hxL⟩ hLρ)
  have hscaled : ENNReal.ofReal (Real.exp (criticalBinaryTilt * L)) *
      criticalHighBarrierExponentialMoment 0 L x ≤
      ENNReal.ofReal (Real.exp (criticalBinaryTilt * L)) *
        ENNReal.ofReal ((1 + criticalBinaryTilt * x) *
          Real.exp (criticalBinaryTilt * (x - L)) / (criticalBinaryTilt * L)) := by
    rw [binaryOvershoot_first_moment_scaled_eq]
    exact mul_le_mul_right hbound _
  have hfactor : ENNReal.ofReal (L * Real.exp (criticalBinaryTilt * L)) *
      criticalHighBarrierExponentialMoment 0 L x =
      ENNReal.ofReal L * (ENNReal.ofReal (Real.exp (criticalBinaryTilt * L)) *
        criticalHighBarrierExponentialMoment 0 L x) := by
    rw [ENNReal.ofReal_mul hL.le]
    ac_rfl
  have hscale : ENNReal.ofReal L *
      (ENNReal.ofReal (Real.exp (criticalBinaryTilt * L)) *
        ENNReal.ofReal ((1 + criticalBinaryTilt * x) *
          Real.exp (criticalBinaryTilt * (x - L)) / (criticalBinaryTilt * L))) =
      ENNReal.ofReal ((1 + criticalBinaryTilt * x) *
        Real.exp (criticalBinaryTilt * x) / criticalBinaryTilt) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hL.le]
    congr 1
    calc
      _ = (1 + criticalBinaryTilt * x) *
          (Real.exp (criticalBinaryTilt * L) *
            Real.exp (criticalBinaryTilt * (x - L))) / criticalBinaryTilt := by
        field_simp [hL.ne', hρ.ne']
      _ = _ := by
        rw [← Real.exp_add]
        ring_nf
  have hfinal : ENNReal.ofReal ((1 + criticalBinaryTilt * x) *
      Real.exp (criticalBinaryTilt * x) / criticalBinaryTilt) ≤
      ENNReal.ofReal criticalBinaryTilt⁻¹ *
        ENNReal.ofReal ((1 + x) * Real.exp (criticalBinaryTilt * x)) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρ.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv, mul_comm criticalBinaryTilt⁻¹]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hρone) hx]) (Real.exp_nonneg _))
      (inv_nonneg.mpr hρ.le)
  rw [hfactor]
  exact (mul_le_mul_right hscaled _).trans_eq hscale |>.trans hfinal

private theorem binaryOvershoot_higher_moment_le {L x : ℝ} (hx : x ∈ Set.Icc 0 L)
      (hLρ : 1 ≤ criticalBinaryTilt * L) :
    criticalHighBarrierExponentialMoment
          (CriticalProgenyMoments.a / (2 * criticalBinaryTilt)) L x ≤
        2 * ENNReal.ofReal ((1 + criticalBinaryTilt * x) *
          Real.exp (criticalBinaryTilt * (x - L)) / (criticalBinaryTilt * L)) := by
    classical
    have hρ := criticalBinaryTilt_pos
    have hexp : (1 + CriticalProgenyMoments.a / (2 * criticalBinaryTilt)) * criticalBinaryTilt =
        criticalBinaryTilt + CriticalProgenyMoments.a / 2 := by
      field_simp [hρ.ne']
    have hbound := CriticalProgenyMoments.weightedUpperExit_total_le (x := x)
      (CriticalProgenyMoments.higherUpperWeight L)
      (CriticalProgenyMoments.measurable_higherUpperWeight L)
      (fun _ => CriticalProgenyMoments.higherUpperWeight_step)
    have heq : criticalHighBarrierExponentialMoment
        (CriticalProgenyMoments.a / (2 * criticalBinaryTilt)) L x =
        ∫⁻ ω, ∑' n, ∑ u ∈ CriticalProgenyMoments.testedGeneration ω
          (CriticalProgenyMoments.ExitAt (Set.Icc 0 L) (Set.Ioi L)
            (fun _ _ _ => True) x ω) n,
          CriticalProgenyMoments.higherUpperWeight L (position x ω u)
          ∂fieldLaw sharedShiftCriticalBinaryLaw := by
      unfold criticalHighBarrierExponentialMoment
      apply lintegral_congr
      intro ω
      rw [binaryOvershoot_highBarrierExponentialMoment_eq_tsum]
      apply tsum_congr
      intro n
      unfold CriticalProgenyMoments.testedGeneration
      apply Finset.sum_congr
      · apply Finset.filter_congr
        intro u _
        simp [CriticalProgenyMoments.ExitAt]
      · intro u hu
        have hfinal := (Finset.mem_filter.mp hu).2.2.1
        rw [CriticalProgenyMoments.higherUpperWeight_of_exit hfinal, hexp]
        rfl
    rw [heq]
    refine hbound.trans ?_
    rw [CriticalProgenyMoments.higherUpperWeight_of_mem hx]
    exact mul_le_mul_right (CriticalProgenyMoments.upperWeight_le hx hLρ) 2

/-- At the origin, for `1 ≤ criticalBinaryTilt * L`, a sufficiently small higher exponent
satisfies the `last8` estimate in [AidekonHuZindy2013]. -/
theorem criticalHighBarrierHigherExponentialMoment_zero_le :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ L : ℝ,
      1 ≤ criticalBinaryTilt * L →
      (ENNReal.ofReal (L * Real.exp (criticalBinaryTilt * L))) *
        criticalHighBarrierExponentialMoment ε L 0 ≤ C := by
  refine ⟨CriticalProgenyMoments.a / (2 * criticalBinaryTilt),
    div_pos CriticalProgenyMoments.a_pos (mul_pos two_pos criticalBinaryTilt_pos),
    2 * ENNReal.ofReal ((1 + criticalBinaryTilt * 0) *
      Real.exp (criticalBinaryTilt * 0) / criticalBinaryTilt),
    ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, fun L hLρ => ?_⟩
  have hρ : 0 < criticalBinaryTilt := criticalBinaryTilt_pos
  have hL : 0 < L := by
    by_contra! h
    have hnonpos : criticalBinaryTilt * L ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hρ.le h
    linarith
  have hzero : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  refine (mul_le_mul_right (binaryOvershoot_higher_moment_le hzero hLρ) _).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  calc
    _ = (1 + criticalBinaryTilt * 0) *
        (Real.exp (criticalBinaryTilt * L) * Real.exp (criticalBinaryTilt * (0 - L))) /
          criticalBinaryTilt := by
      field_simp [hL.ne', hρ.ne']
    _ = _ := by
      rw [← Real.exp_add]
      congr 3
      ring

/-- For every fixed nonnegative start, the unconditioned higher-exponential exit sum in
[AidekonHuZindy2013] is `O_x (exp (-ρ * L) / L)`. The tilted binary step has an exponential
residual at the upper exit, so the higher terminal weight is controlled by the same
upper-exit potential as the first weight. -/
theorem eventually_criticalHighBarrierExponentialMoment_le {x : ℝ} (hx : 0 ≤ x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ L : ℝ in atTop,
        (ENNReal.ofReal (L * Real.exp (criticalBinaryTilt * L))) *
          criticalHighBarrierExponentialMoment ε L x ≤ C := by
  have hρ : 0 < criticalBinaryTilt := criticalBinaryTilt_pos
  refine ⟨CriticalProgenyMoments.a / (2 * criticalBinaryTilt),
    div_pos CriticalProgenyMoments.a_pos (by positivity),
    2 * ENNReal.ofReal ((1 + criticalBinaryTilt * x) *
      Real.exp (criticalBinaryTilt * x) / criticalBinaryTilt),
    ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop criticalBinaryTilt⁻¹] with
    L hxL hLρ
  have hL : 0 < L := (inv_pos.mpr hρ).trans_le hLρ
  have hLρ' : 1 ≤ criticalBinaryTilt * L := by
    simpa [hρ.ne'] using mul_le_mul_of_nonneg_left hLρ hρ.le
  refine (mul_le_mul_right (binaryOvershoot_higher_moment_le ⟨hx, hxL⟩ hLρ') _).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  calc
    _ = (1 + criticalBinaryTilt * x) *
        (Real.exp (criticalBinaryTilt * L) * Real.exp (criticalBinaryTilt * (x - L))) /
          criticalBinaryTilt := by
      field_simp [hL.ne', hρ.ne']
    _ = _ := by
      rw [← Real.exp_add]
      congr 3
      ring

/-! ## The two moment conclusions -/

/-- The eventual conditional higher-exponential bound. Numerator,
denominator and bound all remain in `ℝ≥0∞`. -/
theorem eventually_criticalHighBarrierOvershootMoment_le {x : ℝ} (hx : 0 ≤ x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ L : ℝ in atTop,
        (∫⁻ ω in highBarrierHitEvent L x,
          ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 2 * z))
            ∂highBarrierOvershootMeasure L x ω
          ∂fieldLaw sharedShiftCriticalBinaryLaw) /
            fieldLaw sharedShiftCriticalBinaryLaw (highBarrierHitEvent L x) ≤ C := by
  obtain ⟨ε, hε, C, hC, hbound⟩ :=
    eventually_criticalHighBarrierExponentialMoment_le hx
  have hstart : 0 < criticalHighBarrierStartWeight x :=
    criticalHighBarrierStartWeight_pos hx
  have htarget : 0 < criticalHighBarrierStartWeight x *
      criticalHighBarrierLaplace (0 : ℝ → ℝ) :=
    mul_pos hstart criticalHighBarrierLaplace_zero_pos
  let B : ℝ := criticalHighBarrierStartWeight x *
    criticalHighBarrierLaplace (0 : ℝ → ℝ) / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hbelow := (tendsto_order.1
    (tendsto_criticalHighBarrierHittingProbability hx)).1 B (by simpa [B] using htarget)
  refine ⟨ε, hε, C / ENNReal.ofReal B,
    ENNReal.div_lt_top hC.ne (ENNReal.ofReal_pos.mpr hB).ne', ?_⟩
  filter_upwards [hbound, hbelow, eventually_gt_atTop (0 : ℝ)] with L hLe hLhit hL
  let A : ℝ := L * Real.exp (criticalBinaryTilt * L)
  have hA : 0 < A := mul_pos hL (Real.exp_pos _)
  have hden : ENNReal.ofReal B ≤ ENNReal.ofReal A *
      fieldLaw sharedShiftCriticalBinaryLaw (highBarrierHitEvent L x) := by
    have hle : B ≤ A * ((fieldLaw sharedShiftCriticalBinaryLaw)
        (highBarrierHitEvent L x)).toReal := hLhit.le
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by
      rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  have hmoment : (∫⁻ ω in highBarrierHitEvent L x,
      ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 2 * z))
        ∂highBarrierOvershootMeasure L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      criticalHighBarrierExponentialMoment ε L x := by
    rw [criticalHighBarrierExponentialMoment_eq_setLIntegral]
    rfl
  rw [hmoment]
  calc
    criticalHighBarrierExponentialMoment ε L x /
        fieldLaw sharedShiftCriticalBinaryLaw (highBarrierHitEvent L x) =
      (ENNReal.ofReal A * criticalHighBarrierExponentialMoment ε L x) /
        (ENNReal.ofReal A * fieldLaw sharedShiftCriticalBinaryLaw
          (highBarrierHitEvent L x)) := by
        symm
        exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hA).ne'
          ENNReal.ofReal_ne_top
    _ ≤ C / (ENNReal.ofReal A * fieldLaw sharedShiftCriticalBinaryLaw
        (highBarrierHitEvent L x)) :=
      ENNReal.div_le_div_right (by simpa [A] using hLe) _
    _ ≤ C / ENNReal.ofReal B := ENNReal.div_le_div_left hden _

/-- Compact truncation and passage to I3's full conditional limit give a finite higher
exponential moment under the same `𝓡⁻¹`-biased law. -/
theorem criticalHighBarrierInverseSpineBiasedLaw_exponentialMoment_finite
    (Q : Measure CriticalHighBarrierInverseSpineSample)
    (hprob : IsProbabilityMeasure (criticalHighBarrierInverseSpineBiasedLaw Q))
    (hsupport : ∀ᵐ p ∂criticalHighBarrierInverseSpineBiasedLaw Q,
      p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1)
    (hlimit : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      (∀ y, 0 ≤ f y) →
      Tendsto (fun L : ℝ => criticalHighBarrierConditionalLaplace L 0 f) atTop
        (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
          ∂criticalHighBarrierInverseSpineBiasedLaw Q))) :
    ∃ ε : ℝ, 0 < ε ∧
      (∫⁻ p, ∫⁻ z,
        ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 2 * z))
        ∂p.1.1 ∂criticalHighBarrierInverseSpineBiasedLaw Q) < ⊤ :=
by
  classical
  obtain ⟨ε, hε, C, hC, hbound⟩ :=
    eventually_criticalHighBarrierOvershootMoment_le (x := 0) le_rfl
  let a : ℝ := (1 + ε / 2) * criticalBinaryTilt
  let b : ℝ := (1 + ε) * criticalBinaryTilt
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (|a| + b))
  let P := fieldLaw sharedShiftCriticalBinaryLaw
  have ha : 0 < a := mul_pos (by positivity) criticalBinaryTilt_pos
  have hb : 0 < b := mul_pos (by positivity) criticalBinaryTilt_pos
  have hab : a ≤ b := by
    dsimp [a, b]
    nlinarith [criticalBinaryTilt_pos]
  have hKC : K < ⊤ := ENNReal.ofReal_lt_top
  have hν : Measurable fun p : CriticalHighBarrierInverseSpineSample => p.1.1 :=
    measurable_fst.comp measurable_fst
  have hmeasMass (L : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
      Measurable (highBarrierLaplaceMass L 0 f) := by
    classical
    unfold highBarrierLaplaceMass laplaceMassOfMeasure
    simp only [highBarrierOvershootMeasure, lintegral_sum_measure,
      lintegral_finsetSum_measure, lintegral_dirac]
    apply binaryOvershoot_measurable_tsum_sum
    · intro n u
      have hgen : MeasurableSet {ω : ReproductionField |
          u ∈ generation (tree ω) n} :=
        (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
          ((measurable_generation n).comp measurable_tree)
      have hpath : MeasurableSet {ω : ReproductionField |
          ∀ k < u.length, position 0 ω (u.take k) ∈ Set.Icc 0 L} := by
        rw [show {ω : ReproductionField |
            ∀ k < u.length, position 0 ω (u.take k) ∈ Set.Icc 0 L} =
            ⋂ k : Fin u.length, {ω | position 0 ω (u.take k.val) ∈ Set.Icc 0 L} by
          ext ω
          simp [Fin.forall_iff]]
        exact MeasurableSet.iInter fun k =>
          measurableSet_Icc.preimage (measurable_position 0 (u.take k.val))
      have hhit : MeasurableSet {ω : ReproductionField | L < position 0 ω u} :=
        measurableSet_lt measurable_const (measurable_position 0 u)
      simpa only [Set.ofPred_mem_eq, Finset.mem_filter, Set.ofPred_and] using
        hgen.inter (hpath.inter hhit)
    · intro u
      exact ENNReal.measurable_ofReal.comp (hf.comp
        ((measurable_position 0 u).sub measurable_const))
  have hhit0 : ∀ᶠ L : ℝ in atTop, P (highBarrierHitEvent L 0) ≠ 0 := by
    have htarget : 0 < criticalHighBarrierStartWeight 0 *
        criticalHighBarrierLaplace (0 : ℝ → ℝ) :=
      mul_pos (criticalHighBarrierStartWeight_pos le_rfl) criticalHighBarrierLaplace_zero_pos
    have hev := (tendsto_order.1
      (tendsto_criticalHighBarrierHittingProbability (x := 0) le_rfl)).1 0 htarget
    filter_upwards [hev] with L hL hzero
    have hp : criticalHighBarrierHittingProbability L 0 = 0 := by
      simp [criticalHighBarrierHittingProbability, P, hzero]
    rw [hp, mul_zero] at hL
    exact (lt_irrefl 0 hL)
  have hupper (n : ℕ) (t : ℝ) (ht : 0 < t) : ∀ᶠ L : ℝ in atTop,
      1 - criticalHighBarrierConditionalLaplace L 0
          (fun z => t * binaryUnitRampExponentialCutoff a n z) ≤
        t * (K * C).toReal := by
    filter_upwards [hbound, hhit0] with L hm hH0
    let H := highBarrierHitEvent L 0
    let M : ReproductionField → ℝ≥0∞ := highBarrierExponentialMoment ε L 0
    let w : ReproductionField → ℝ≥0∞ := fun ω => K * M ω
    let f : ℝ → ℝ := binaryUnitRampExponentialCutoff a n
    let v : ReproductionField → ℝ := highBarrierLaplaceValue L 0 (fun z => t * f z)
    have hfmeas : Measurable f := (binaryUnitRampExponentialCutoff_continuous a n).measurable
    have hmass : Measurable (highBarrierLaplaceMass L 0 (fun z => t * f z)) :=
      hmeasMass L _ ((measurable_const.mul hfmeas))
    have hv : Measurable v := by
      change Measurable (fun ω => if highBarrierLaplaceMass L 0 (fun z => t * f z) ω = ⊤
        then 0 else Real.exp (-(highBarrierLaplaceMass L 0 (fun z => t * f z) ω).toReal))
      exact Measurable.ite (measurableSet_eq_fun hmass measurable_const)
        measurable_const (Real.measurable_exp.comp hmass.ennreal_toReal.neg)
    have hvval (ω : ReproductionField) : v ω =
        if highBarrierLaplaceMass L 0 (fun z => t * f z) ω = ⊤ then 0
        else Real.exp (-(highBarrierLaplaceMass L 0 (fun z => t * f z) ω).toReal) := rfl
    have hv0 (ω : ReproductionField) : 0 ≤ v ω := by
      change 0 ≤ if highBarrierLaplaceMass L 0 (fun z => t * f z) ω = ⊤
        then 0 else Real.exp (-(highBarrierLaplaceMass L 0 (fun z => t * f z) ω).toReal)
      split_ifs
      · exact le_rfl
      · exact Real.exp_nonneg _
    have hv1 (ω : ReproductionField) : v ω ≤ 1 := by
      change (if highBarrierLaplaceMass L 0 (fun z => t * f z) ω = ⊤
        then 0 else Real.exp (-(highBarrierLaplaceMass L 0 (fun z => t * f z) ω).toReal)) ≤ 1
      split_ifs
      · exact zero_le_one
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
    have hmoment : (∫⁻ ω in H, w ω ∂P) / P H ≤ K * C := by
      change (∫⁻ ω in H, K * highBarrierExponentialMoment ε L 0 ω ∂P) / P H ≤ K * C
      rw [lintegral_const_mul' _ _ hKC.ne, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    have hvw (ω : ReproductionField) :
        ENNReal.ofReal (1 - v ω) ≤ ENNReal.ofReal t * w ω := by
      have hcut : highBarrierLaplaceMass L 0 (fun z => t * f z) ω ≤
          ENNReal.ofReal t * (K * highBarrierExponentialMoment ε L 0 ω) := by
        calc
          highBarrierLaplaceMass L 0 (fun z => t * f z) ω =
              ENNReal.ofReal t * ∫⁻ z, ENNReal.ofReal (f z)
                ∂highBarrierOvershootMeasure L 0 ω := by
              unfold highBarrierLaplaceMass laplaceMassOfMeasure
              simp_rw [ENNReal.ofReal_mul ht.le]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal t * (K * highBarrierExponentialMoment ε L 0 ω) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [highBarrierExponentialMoment, ← lintegral_const_mul' _ _ hKC.ne]
              apply lintegral_mono
              intro z
              change ENNReal.ofReal (f z) ≤ ENNReal.ofReal (Real.exp (|a| + b)) *
                ENNReal.ofReal (Real.exp (b * z))
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (binaryUnitRampExponentialCutoff_le_exp ha.le hab n z)
      by_cases htop : highBarrierLaplaceMass L 0 (fun z => t * f z) ω = ⊤
      · have hright : ENNReal.ofReal t * (K * highBarrierExponentialMoment ε L 0 ω) = ⊤ :=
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
    simpa only [criticalHighBarrierConditionalLaplace, criticalHighBarrierJointLaplace,
      criticalHighBarrierHittingProbability, criticalHighBarrierJointLaplaceENNReal,
      H, v, f, P] using
      binaryConditional_one_sub_ratio_le_of_pointwise H hv hv0 hv1 ht hH0
        (ENNReal.mul_lt_top hKC hC) hmoment hvw
  have hpre (n : ℕ) :
      (∫⁻ p, ∫⁻ z, ENNReal.ofReal (binaryUnitRampExponentialCutoff a n z)
        ∂p.1.1 ∂criticalHighBarrierInverseSpineBiasedLaw Q) ≤ K * C := by
    let ν := criticalHighBarrierInverseSpineBiasedLaw Q
    let m : CriticalHighBarrierInverseSpineSample → ℝ :=
      fun p => ∫ z, binaryUnitRampExponentialCutoff a n z ∂p.1.1
    have hm : AEMeasurable m ν := binaryKernel_aemeasurable_compact_integral hν
      (binaryUnitRampExponentialCutoff_continuous a n)
      (binaryUnitRampExponentialCutoff_compactSupport a n)
      (binaryUnitRampExponentialCutoff_nonneg a n) (hsupport.mono fun p hp => hp.2)
    have hm0 : ∀ p, 0 ≤ m p := fun p => integral_nonneg
      (binaryUnitRampExponentialCutoff_nonneg a n)
    change (∫⁻ p, ∫⁻ z, ENNReal.ofReal (binaryUnitRampExponentialCutoff a n z)
      ∂p.1.1 ∂ν) ≤ K * C
    have hboundm : (∫⁻ p, ENNReal.ofReal (m p) ∂ν) ≤ ENNReal.ofReal (K * C).toReal := by
      apply binaryNonneg_lintegral_ofReal_le_of_laplace_bound hm hm0
      intro t ht
      change 1 - (∫ p, Real.exp (-t * ∫ z, binaryUnitRampExponentialCutoff a n z ∂p.1.1)
        ∂criticalHighBarrierInverseSpineBiasedLaw Q) ≤ t * (K * C).toReal
      have hh := (hlimit (fun z => t * binaryUnitRampExponentialCutoff a n z)
        (continuous_const.mul (binaryUnitRampExponentialCutoff_continuous a n))
        (binaryUnitRampExponentialCutoff_compactSupport a n).mul_left
        (fun z => mul_nonneg ht.le (binaryUnitRampExponentialCutoff_nonneg a n z))).const_sub 1
      have heq : (∫ p, Real.exp (-∫ z, t * binaryUnitRampExponentialCutoff a n z ∂p.1.1)
          ∂criticalHighBarrierInverseSpineBiasedLaw Q) =
          ∫ p, Real.exp (-t * ∫ z, binaryUnitRampExponentialCutoff a n z ∂p.1.1)
            ∂criticalHighBarrierInverseSpineBiasedLaw Q := by
        apply integral_congr_ae
        filter_upwards with p
        congr 2
        rw [integral_const_mul, neg_mul]
      rw [heq] at hh
      refine le_of_tendsto hh ?_
      simpa only [criticalHighBarrierConditionalLaplace, criticalHighBarrierJointLaplace,
        criticalHighBarrierHittingProbability, P] using hupper n t ht
    calc
      (∫⁻ p, ∫⁻ z, ENNReal.ofReal (binaryUnitRampExponentialCutoff a n z) ∂p.1.1 ∂ν) =
          ∫⁻ p, ENNReal.ofReal (m p) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hsupport] with p hp
        let _ : IsLocallyFiniteMeasure p.1.1 := hp.2
        exact (ofReal_integral_eq_lintegral_ofReal
          ((binaryUnitRampExponentialCutoff_continuous a n).integrable_of_hasCompactSupport
            (binaryUnitRampExponentialCutoff_compactSupport a n))
          (Eventually.of_forall (binaryUnitRampExponentialCutoff_nonneg a n))).symm
      _ ≤ ENNReal.ofReal (K * C).toReal := hboundm
      _ = K * C := ENNReal.ofReal_toReal (ENNReal.mul_ne_top hKC.ne hC.ne)
  let G : ℕ → CriticalHighBarrierInverseSpineSample → ℝ≥0∞ := fun n p =>
    ∫⁻ z, ENNReal.ofReal (binaryUnitRampExponentialCutoff a n z) ∂p.1.1
  have hgm (n : ℕ) : Measurable (G n) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
      (binaryUnitRampExponentialCutoff_continuous a n).measurable)).comp hν
  have hmono : ∀ p, Monotone fun n => G n p := by
    intro p n m hnm
    apply lintegral_mono
    intro z
    exact ENNReal.ofReal_le_ofReal (binaryUnitRampExponentialCutoff_mono hnm z)
  have hGlim : (∀ᵐ p ∂criticalHighBarrierInverseSpineBiasedLaw Q,
      Tendsto (fun n => G n p) atTop (𝓝 (∫⁻ z,
        ENNReal.ofReal (Real.exp (a * z)) ∂p.1.1))) := by
    filter_upwards [hsupport] with p hp
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact (ENNReal.measurable_ofReal.comp
        (binaryUnitRampExponentialCutoff_continuous a n).measurable).aemeasurable
    · exact Eventually.of_forall fun z _ _ hnm => ENNReal.ofReal_le_ofReal
        (binaryUnitRampExponentialCutoff_mono hnm z)
    · have hz : ∀ z ∈ Set.Ioi (0 : ℝ),
          Tendsto (fun n => ENNReal.ofReal (binaryUnitRampExponentialCutoff a n z)) atTop
            (𝓝 (ENNReal.ofReal (Real.exp (a * z)))) := by
        intro z hz
        apply Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [binaryUnitRampExponentialCutoff_tendsto (a := a) z hz] with n hn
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
    (μ := criticalHighBarrierInverseSpineBiasedLaw Q)
    (fun n => (hgm n).aemeasurable)
    (Eventually.of_forall hmono) hGlim
  refine ⟨ε / 2, by positivity, ?_⟩
  change (∫⁻ p, ∫⁻ z, ENNReal.ofReal (Real.exp (a * z))
    ∂p.1.1 ∂criticalHighBarrierInverseSpineBiasedLaw Q) < ⊤
  exact (le_of_tendsto hlimG (Eventually.of_forall fun n => by simpa [G] using hpre n)).trans_lt
    (ENNReal.mul_lt_top hKC hC)

end BGW.BranchingRandomWalk
