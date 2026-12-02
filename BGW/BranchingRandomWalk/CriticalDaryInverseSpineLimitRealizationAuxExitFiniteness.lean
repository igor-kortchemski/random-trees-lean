/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMeasures
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxTree
import BGW.BranchingRandomWalk.CriticalDaryReverseExitWindowFunctionals
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWeightedExit
import BGW.BranchingRandomWalk.CriticalUndershoot

/-! # Finite-exit estimates for the realization -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite
open BGW.BranchingRandomWalk
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
open BGW.BranchingRandomWalk.CriticalDaryOvershootMoments

/-- Expected nonkilled exponential exit mass, using the general deterministic-litter exit
recursion rather than the binary `Fin 2` specialization. -/
private theorem lintegral_nonkilled_exp_le (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) :
    (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * y))
      ∂nonkilledHighBarrierOvershootMeasure L x ω
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) ≤
    ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * (x - L))) := by
  let R := sharedShiftCriticalDaryLaw d hd
  let ρ := sharedShiftCriticalTilt d
  let F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (ρ * (z - L)))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hstep : ∀ z ∈ Iic L, (∫⁻ u, F (z + u) ∂intensity R) ≤ F z := by
    intro z _hz
    have h := (criticalDaryLaw_isCriticalLaw d hd).lintegral_step
      (z - L) (g := fun _ => (1 : ℝ≥0∞)) measurable_const
    have hfun : (fun u => F (z + u)) = fun u =>
        ENNReal.ofReal (Real.exp (ρ * ((z - L) + u))) := by
      funext u
      dsimp only [F]
      congr 2
      ring
    rw [hfun]
    dsimp only [F]
    let _ : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt d)) :=
      laplaceLaw_probability (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
    calc
      _ = ENNReal.ofReal (Real.exp (ρ * (z - L))) *
          ∫⁻ u, (1 : ℝ≥0∞) ∂laplaceLaw (1 - sharedShiftCriticalTilt d) := by
        simpa only [mul_one, R, ρ, criticalDaryStepLaw] using h
      _ ≤ _ := by simp
  have hb : (∫⁻ ω, ∑' n, ∑ u ∈ testedGeneration ω
      (ExitAt (Iic L) (Ioi L) x ω) n, F (position x ω u) ∂fieldLaw R) ≤ F x := by
    have hm (n : ℕ) : Measurable (weightedUpperExitCount (Iic L) (Ioi L) F n x) := by
      simpa only [Function.comp_def, id_eq] using
        ((measurable_weightedUpperExitCount measurableSet_Iic measurableSet_Ioi hF n).comp
          (show Measurable (fun ω : ReproductionField => (x, ω)) from
            measurable_const.prodMk measurable_id))
    simp_rw [← iSup_weightedUpperExitCount]
    rw [lintegral_iSup hm (fun _ _ hnm ω => weightedUpperExitCount_mono _ _ _ _ _ hnm)]
    exact iSup_le fun n => by
      apply lintegral_weightedUpperExitCount_le (criticalDaryLaw_isCriticalLaw d hd).count
        measurableSet_Iic measurableSet_Ioi hF (fun _ _ => le_rfl) hstep
      intro y hybox hyexit
      exact (not_lt_of_ge hybox hyexit).elim
  have hnon (ω : ReproductionField) (n : ℕ) :
      testedGeneration ω (ExitAt (Iic L) (Ioi L) x ω) n =
        (generation (tree ω) n).filter (fun u =>
          (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) := by
    ext u
    simp [testedGeneration, ExitAt]
  simp_rw [hnon] at hb
  have hg : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (ρ * y))) := by fun_prop
  refine le_trans ?_ hb
  apply le_of_eq
  apply lintegral_congr
  intro ω
  exact lintegral_nonkilledHighBarrierOvershootMeasure _ _ _ _ hg

end BGW.BranchingRandomWalk.CriticalProgenyMoments

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem finite_reverseWindowDataSibling (_d₀ : ℕ) (__hd₀ : 2 ≤ _d₀)
    (K : ℕ) (d : CriticalReverseWindowStoppedData) (hd : d.1 = K) :
    {kj : ℕ × ℕ | criticalReverseWindowDataSibling K d kj}.Finite := by
  let N := ∑ k ∈ Finset.range K, (d.2.2 k).1.1
  have hfin : (Set.Iio K ×ˢ Set.Iic N).Finite :=
    (Set.finite_Iio K).prod (Set.finite_Iic N)
  apply hfin.subset
  rintro ⟨k, j⟩ hkj
  have hkj' := (criticalReverseWindowOffSpineSibling_iff d (k, j)).mp
    ((criticalReverseWindowDataSibling_iff K d (k, j)).mp hkj).1
  have hk : k < K := by simpa [hd] using hkj'.1
  have hj : j ≤ (d.2.2 k).1.1 := hkj'.2.2.2.2
  have hkN : (d.2.2 k).1.1 ≤ N := by
    dsimp only [N]
    exact Finset.single_le_sum (f := fun k => (d.2.2 k).1.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  exact ⟨hk, hj.trans hkN⟩

end BGW.BranchingRandomWalk
