/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHBasic
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHLarge
import all BGW.StableTrees.StableJumpCompensation
import BGW.StableTrees.StableProcessNoNegativeJumps
import BGW.StableTrees.ExhaustionTransport
import BGW.Skorokhod.JumpMatching
import BGW.Skorokhod.StepApprox

/-!
# Stable jump-square summability for critical-drift squares

Predictable compensation gives finite expected small-jump square mass. Finitely many unit-large
jumps and spectral positivity complete the compact-horizon argument.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Topology
open BGW.Skorokhod

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquaresH

open BGW.StableTrees

private noncomputable def unitRestrict (f : DLoc) : D 1 ℝ := DLoc.restrict 1 f

private theorem unitRestrict_eq_restrict (f : DLoc) :
    unitRestrict f = DLoc.restrict 1 f := rfl

private theorem leftLim_unitRestrict (f : DLoc) (t : unitInterval) :
    Function.leftLim (unitRestrict f) t = Function.leftLim f.1 (Exhaustion.unitTime t) := by
  exact Exhaustion.leftLim_restrict_unit f t

private noncomputable def truncatedSquareKernel : (ℝ≥0 × DLoc) × ℝ → ℝ≥0∞ :=
  fun q => (Iic (1 : ℝ≥0)).indicator
    (fun _ => (Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (x ^ 2)) q.2) q.1.1

private theorem truncatedSquareKernel_rhs (α : ℝ) :
    (∫⁻ _f : DLoc, ∫⁻ s : ℝ≥0, ∫⁻ x : ℝ,
        truncatedSquareKernel ((s, _f), x) ∂(stableLevyMeasure α) ∂lebNN
      ∂(stableLocalLaw α : Measure DLoc)) =
      ∫⁻ x : ℝ, (Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (x ^ 2)) x
        ∂(stableLevyMeasure α) := by
  let C := ∫⁻ x : ℝ, (Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (x ^ 2)) x
    ∂(stableLevyMeasure α)
  have hs (f : DLoc) (s : ℝ≥0) :
      (∫⁻ x : ℝ, truncatedSquareKernel ((s, f), x) ∂(stableLevyMeasure α)) =
        (Iic (1 : ℝ≥0)).indicator (fun _ => C) s := by
    by_cases h : s ≤ 1 <;> simp [truncatedSquareKernel, h, C]
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Iic, setLIntegral_const]
  have hmass : (lebNN : Measure ℝ≥0) (Iic 1) = 1 := BGW.StableTrees.lebNN_Iic 1
  simp only [lintegral_const, measure_univ, hmass, mul_one]
  rfl

private theorem truncatedSquareKernel_integral_lt_top {α : ℝ} (hα : 1 < α ∧ α < 2) :
    (∫⁻ x : ℝ, (Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (x ^ 2)) x
      ∂(stableLevyMeasure α)) < ∞ := by
  have hc := BGW.Probability.Stable.levyConst_pos hα.1 hα.2
  have hp : IntegrableOn (fun x : ℝ =>
      BGW.Probability.Stable.levyConst α * x ^ (1 - α)) (Ioc (0 : ℝ) 1) := by
    exact (integrableOn_Ioc_iff_integrableOn_Ioo).2
      (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith : (-1 : ℝ) < 1 - α)).const_mul _)
  have hp0 : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      0 ≤ BGW.Probability.Stable.levyConst α * x ^ (1 - α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg hc.le (Real.rpow_nonneg hx.1.le _)
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal
      (BGW.Probability.Stable.levyConst α * x ^ (-1 - α))) := by fun_prop
  have hi : Measurable ((Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (x ^ 2))) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).indicator measurableSet_Ioc
  rw [stableLevyMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hi]
  simp only [Pi.mul_apply]
  have hprod (x : ℝ) :
      ENNReal.ofReal (BGW.Probability.Stable.levyConst α * x ^ (-1 - α)) *
          (Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (x ^ 2)) x =
        (Ioc (0 : ℝ) 1).indicator (fun x =>
          ENNReal.ofReal (BGW.Probability.Stable.levyConst α * x ^ (-1 - α)) *
            ENNReal.ofReal (x ^ 2)) x :=
    (Set.indicator_mul_right (Ioc (0 : ℝ) 1)
      (fun x => ENNReal.ofReal (BGW.Probability.Stable.levyConst α * x ^ (-1 - α)))
      (fun x => ENNReal.ofReal (x ^ 2))).symm
  simp_rw [hprod]
  rw [lintegral_indicator measurableSet_Ioc]
  rw [Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Ioc (0 : ℝ) 1 ∩ Ioi 0 = Ioc 0 1 := inter_eq_left.mpr fun x hx => hx.1
  rw [hsub]
  calc
    _ = ∫⁻ x : ℝ in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (BGW.Probability.Stable.levyConst α * x ^ (1 - α)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.rpow_nonneg hx.1.le _))]
      congr 1
      have hx0 : (0 : ℝ) < x := hx.1
      rw [← Real.rpow_natCast x 2, mul_assoc, ← Real.rpow_add hx0]
      congr 2
      ring
    _ = ENNReal.ofReal (∫ x : ℝ in Ioc (0 : ℝ) 1,
        BGW.Probability.Stable.levyConst α * x ^ (1 - α)) :=
      (ofReal_integral_eq_lintegral_ofReal hp hp0).symm
    _ < ∞ := ENNReal.ofReal_lt_top

private theorem measurable_time_predictable_aux :
    Measurable[DLoc.filtration.predictable] (Prod.fst : ℝ≥0 × DLoc → ℝ≥0) := by
  apply measurable_of_Ioi
  intro s
  have he : (Prod.fst : ℝ≥0 × DLoc → ℝ≥0) ⁻¹' Ioi s = Ioi s ×ˢ univ := by
    ext p
    exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  rw [he]
  exact measurableSet_predictable_Ioi_prod MeasurableSet.univ

private theorem measurable_truncatedSquareKernel_predictable :
    @Measurable _ _ (DLoc.filtration.predictable.prod inferInstance) _
      truncatedSquareKernel := by
  have hm : @Measurable _ _ (DLoc.filtration.predictable.prod inferInstance) _
      (fun q : (ℝ≥0 × DLoc) × ℝ =>
        (Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (x ^ 2)) q.2) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).indicator
      (measurableSet_Ioc.preimage measurable_snd)
  apply hm.indicator
  exact measurableSet_le (measurable_time_predictable_aux.comp measurable_fst) measurable_const

private theorem expected_truncatedSquareKernel_lt_top {α : ℝ} (hα : 1 < α ∧ α < 2) :
    (∫⁻ f : DLoc, ∫⁻ p : ℝ≥0 × ℝ,
        truncatedSquareKernel ((p.1, f), p.2) ∂(physicalJumpMeasure f)
      ∂(stableLocalLaw α : Measure DLoc)) < ∞ := by
  calc
    _ = ∫⁻ _f : DLoc, ∫⁻ s : ℝ≥0, ∫⁻ x : ℝ,
        truncatedSquareKernel ((s, _f), x) ∂(stableLevyMeasure α) ∂lebNN
        ∂(stableLocalLaw α : Measure DLoc) :=
      physicalJump_compensation_predictable hα measurable_truncatedSquareKernel_predictable
    _ = _ := truncatedSquareKernel_rhs α
    _ < ∞ := truncatedSquareKernel_integral_lt_top hα


private theorem marked_integral_eq_physical (f : DLoc) :
    (∫⁻ q, truncatedSquareKernel q ∂BGW.StableTrees.markedJumpMeasure f) =
      ∫⁻ p : ℝ≥0 × ℝ, truncatedSquareKernel ((p.1, f), p.2)
        ∂(physicalJumpMeasure f) := by
  rw [BGW.StableTrees.markedJumpMeasure_eq_map,
    @lintegral_map (ℝ≥0 × ℝ) ((ℝ≥0 × DLoc) × ℝ) inferInstance
      (DLoc.filtration.predictable.prod inferInstance) (physicalJumpMeasure f)
      truncatedSquareKernel (fun p : ℝ≥0 × ℝ => BGW.StableTrees.attachPath (f, p))
      measurable_truncatedSquareKernel_predictable
      (BGW.StableTrees.measurable_attachPath_fixed f)]
  rfl

private theorem ae_truncatedSquareKernel_lt_top {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw α : Measure DLoc),
      (∫⁻ p : ℝ≥0 × ℝ, truncatedSquareKernel ((p.1, f), p.2)
        ∂(physicalJumpMeasure f)) < ∞ := by
  have hm : Measurable (fun f : DLoc =>
      ∫⁻ q, truncatedSquareKernel q ∂BGW.StableTrees.markedJumpMeasure f) :=
    (Measure.measurable_lintegral measurable_truncatedSquareKernel_predictable).comp
      BGW.StableTrees.measurable_markedJumpMeasure
  have hint : (∫⁻ f : DLoc, ∫⁻ q, truncatedSquareKernel q
      ∂BGW.StableTrees.markedJumpMeasure f ∂(stableLocalLaw α : Measure DLoc)) =
      ∫⁻ f : DLoc, ∫⁻ p : ℝ≥0 × ℝ, truncatedSquareKernel ((p.1, f), p.2)
        ∂(physicalJumpMeasure f) ∂(stableLocalLaw α : Measure DLoc) := by
    apply lintegral_congr_ae
    exact ae_of_all _ marked_integral_eq_physical
  have htop : (∫⁻ f : DLoc, ∫⁻ q, truncatedSquareKernel q
      ∂BGW.StableTrees.markedJumpMeasure f ∂(stableLocalLaw α : Measure DLoc)) < ∞ := by
    rw [hint]
    exact expected_truncatedSquareKernel_lt_top hα
  filter_upwards [ae_lt_top hm htop.ne] with f hf
  rw [← marked_integral_eq_physical]
  exact hf

private theorem physical_truncated_eq_small {f : DLoc}
    (hf : ∀ s : ℝ≥0, Function.leftLim f.1 s ≤ f.1 s) :
    (∫⁻ p : ℝ≥0 × ℝ, truncatedSquareKernel ((p.1, f), p.2)
        ∂(physicalJumpMeasure f)) =
      ∑' t : unitInterval,
        ENNReal.ofReal (jumpTerm (fun x => |x| ≤ 1) (unitRestrict f) t) := by
  classical
  have hdecomp : (∫⁻ p : ℝ≥0 × ℝ, truncatedSquareKernel ((p.1, f), p.2)
        ∂(physicalJumpMeasure f)) =
      ∑' s : physicalJumpSet f,
        if (s : ℝ≥0) ≤ 1 ∧ physicalJumpSize f s ∈ Ioc (0 : ℝ) 1 then
          ENNReal.ofReal (physicalJumpSize f s ^ 2) else 0 := by
    simp only [physicalJumpMeasure, lintegral_sum_measure, lintegral_dirac]
    apply tsum_congr
    intro s
    simp only [truncatedSquareKernel, Set.indicator_apply]
    split_ifs <;> simp_all
  rw [hdecomp]
  let i : Function.support (fun t : unitInterval =>
      ENNReal.ofReal (jumpTerm (fun x => |x| ≤ 1) (unitRestrict f) t)) →
      physicalJumpSet f := fun t => ⟨Exhaustion.unitTime t.1, by
        have ht : pathJump (unitRestrict f) t.1 ≠ 0 := by
          intro hz
          apply t.2
          simp [jumpTerm, hz]
        have htpos : 0 < pathJump (unitRestrict f) t.1 :=
          lt_of_le_of_ne (sub_nonneg.mpr (by
            rw [leftLim_unitRestrict]
            exact hf (Exhaustion.unitTime t.1))) (Ne.symm ht)
        rw [mem_physicalJumpSet]
        have heq : physicalJumpSize f (Exhaustion.unitTime t.1) =
            pathJump (unitRestrict f) t.1 := by
          rw [physicalJumpSize, pathJump, leftLim_unitRestrict]
          rfl
        rw [heq]
        exact htpos ⟩
  have hi : Function.Injective i := by
    intro m n hmn
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [i] at hmn
    have hmn' := congrArg Subtype.val hmn
    exact congrArg (fun s : ℝ≥0 => (s : ℝ)) hmn'
  apply tsum_eq_tsum_of_ne_zero_bij i hi
  · intro s hs
    have htime : (s : ℝ≥0) ≤ 1 := by
      by_contra h
      exact hs (by simp [h])
    have hmark : physicalJumpSize f s ∈ Ioc (0 : ℝ) 1 := by
      by_contra h
      exact hs (by simp [htime, h])
    let t : unitInterval := ⟨(s : ℝ≥0), s.1.2, htime⟩
    have heq : physicalJumpSize f s = pathJump (unitRestrict f) t := by
      rw [physicalJumpSize, pathJump, leftLim_unitRestrict]
      rfl
    have ht : ENNReal.ofReal (jumpTerm (fun x => |x| ≤ 1)
        (unitRestrict f) t) ≠ 0 := by
      unfold jumpTerm
      rw [← heq]
      simp [abs_of_pos hmark.1, hmark.2, hmark.1.ne']
    refine ⟨⟨t, ht⟩, ?_⟩
    apply Subtype.ext
    rfl
  · intro t
    have ht : pathJump (unitRestrict f) t.1 ≠ 0 := by
      intro hz
      apply t.2
      simp [jumpTerm, hz]
    have habs : |pathJump (unitRestrict f) t.1| ≤ 1 := by
      by_contra h
      apply t.2
      simp [jumpTerm, h]
    have heq : physicalJumpSize f (Exhaustion.unitTime t.1) =
        pathJump (unitRestrict f) t.1 := by
      rw [physicalJumpSize, pathJump, leftLim_unitRestrict]
      rfl
    have hpos : 0 < pathJump (unitRestrict f) t.1 :=
      lt_of_le_of_ne (sub_nonneg.mpr (by
        rw [leftLim_unitRestrict]
        exact hf (Exhaustion.unitTime t.1))) (Ne.symm ht)
    have htime : Exhaustion.unitTime t.1 ≤ 1 := t.1.2.2
    have hmark : physicalJumpSize f (Exhaustion.unitTime t.1) ∈ Ioc (0 : ℝ) 1 := by
      rw [heq]
      exact ⟨hpos, by simpa only [abs_of_nonneg hpos.le] using habs⟩
    simp only [i]
    rw [heq]
    split_ifs <;> simp_all [jumpTerm, abs_of_nonneg hpos.le]

private theorem summable_restrict_small_of_physical_lt_top {f : DLoc}
    (hfin : (∫⁻ p : ℝ≥0 × ℝ, truncatedSquareKernel ((p.1, f), p.2)
      ∂(physicalJumpMeasure f)) < ∞)
    (hf : ∀ s : ℝ≥0, Function.leftLim f.1 s ≤ f.1 s) :
    Summable (jumpTerm (fun x => |x| ≤ 1) (unitRestrict f)) := by
  apply (summable_jumpTerm_iff (P := fun x => |x| ≤ 1) (unitRestrict f)).mpr
  rw [← tsum_ofReal_jumpTerm_eq_covered (P := fun x => |x| ≤ 1) (unitRestrict f)]
  rw [← physical_truncated_eq_small hf]
  exact hfin.ne

private theorem summable_pathJump_sq_ae_stableProcessLaw_aux {α : ℝ}
    (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f : D 1 ℝ ∂(stableProcessLaw α 1 : Measure (D 1 ℝ)),
      Summable (fun t : unitInterval => pathJump f t ^ 2) := by
  have hlaw : (stableLocalLaw α : Measure DLoc).map unitRestrict =
      (stableProcessLaw α 1 : Measure (D 1 ℝ)) := by
    rw [show unitRestrict = DLoc.restrict (1 : ℝ≥0) from by
      funext f
      exact unitRestrict_eq_restrict f]
    exact map_restrict_stableLocalLaw (θ := α) (T := (1 : ℝ≥0))
      ⟨hα.1, hα.2.le⟩ (by exact zero_lt_one)
  rw [← hlaw]
  have hsmall : ∀ᵐ f : DLoc ∂(stableLocalLaw α : Measure DLoc),
      Summable (jumpTerm (fun x => |x| ≤ 1) (unitRestrict f)) := by
    filter_upwards [ae_truncatedSquareKernel_lt_top hα,
      ae_leftLim_le_stableLocalLaw ⟨hα.1, hα.2.le⟩] with f hfin hf
    exact summable_restrict_small_of_physical_lt_top hfin hf
  have hmapped : ∀ᵐ g : D 1 ℝ ∂((stableLocalLaw α : Measure DLoc).map unitRestrict),
      Summable (jumpTerm (fun x => |x| ≤ 1) g) := by
    apply (ae_map_iff (show Measurable unitRestrict from by
      rw [show unitRestrict = DLoc.restrict (1 : ℝ≥0) from by
        funext f
        exact unitRestrict_eq_restrict f]
      exact DLoc.measurable_restrict (1 : ℝ≥0)).aemeasurable
      (measurableSet_summable_jumpTerm (measurableSet_le continuous_abs.measurable
        measurable_const))).mpr
    exact hsmall
  filter_upwards [hmapped] with g hg
  have hlarge : Summable (largeTerm 1 g) := by
    have hfin : {t : unitInterval | largeTerm 1 g t ≠ 0}.Finite := by
      apply (finite_setOf_jump_gt g zero_lt_one).subset
      intro t ht
      change largeTerm 1 g t ≠ 0 at ht
      have hl : 1 < |pathJump g t| := by
        by_contra h
        apply ht
        simp [largeTerm, h]
      simpa [Real.dist_eq, pathJump, abs_sub_comm] using hl
    apply summable_of_ne_finset_zero (s := hfin.toFinset)
    intro t ht
    by_contra hne
    exact ht (hfin.mem_toFinset.mpr hne)
  apply (hlarge.add hg).congr
  intro t
  by_cases h : 1 < |pathJump g t| <;>
    simp [largeTerm, jumpTerm, h, not_lt.mp]

end BGW.Probability.BridgeConvergence.CriticalDriftSquaresH
