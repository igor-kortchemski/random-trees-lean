/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingale

/-! Narrow consumer of the critical binary derivative-martingale interface. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

example (ω : ReproductionField) : criticalDerivativeMartingale 0 ω = 0 := by
  simp [criticalDerivativeMartingale, generation, position]

example (n : ℕ) (ω : ReproductionField) (h : generation (tree ω) n = ∅) :
    criticalDerivativeMartingale n ω = 0 := by
  simp [criticalDerivativeMartingale, h]

example (x : ℝ) (hx : x < 0) : 0 < -(x * Real.exp (criticalBinaryTilt * x)) := by
  exact neg_pos.mpr (mul_neg_of_neg_of_pos hx (Real.exp_pos _))

example (x : ℝ) (hx : 0 < x) : -(x * Real.exp (criticalBinaryTilt * x)) < 0 := by
  exact neg_neg_of_pos (mul_pos hx (Real.exp_pos _))

private noncomputable def criticalBinaryDerivativeFixtureField : ReproductionField :=
  fun u => (2, fun _ => if u = [] then -1 else 0)

private theorem criticalBinaryDerivative_fixture_value : criticalDerivativeMartingale 1 criticalBinaryDerivativeFixtureField =
    2 * Real.exp (-criticalBinaryTilt) := by
  have hset : (Finset.range 2).biUnion (fun j => ({[j + 1]} : Finset Address)) =
      {[1], [2]} := by decide
  simp [criticalDerivativeMartingale, generation, degree_prune, tree,
    criticalBinaryDerivativeFixtureField]
  rw [hset]
  norm_num [position, criticalBinaryDerivativeFixtureField]
  ring

example : criticalDerivativeMartingale 1 criticalBinaryDerivativeFixtureField =
    2 * Real.exp (-criticalBinaryTilt) := criticalBinaryDerivative_fixture_value

example : 0 < criticalDerivativeMartingale 1 criticalBinaryDerivativeFixtureField := by
  rw [criticalBinaryDerivative_fixture_value]
  positivity

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    (generation (tree ω) 0).Nonempty ∧ (generation (tree ω) 1).Nonempty ∧
      ∀ n : ℕ, (generation (tree ω) n).Nonempty := by
  filter_upwards [ae_criticalBinary_generation_nonempty] with ω hω
  exact ⟨hω 0, hω 1, hω⟩

example :
    ∃ δ : ℝ, 0 < δ ∧
      MemLp (fun r : Reproduction => (r.1 : ℝ)) (Real.toNNReal (1 + δ))
        sharedShiftCriticalBinaryLaw ∧
      MemLp (fun r : Reproduction => (r.1 : ℝ)) 3 sharedShiftCriticalBinaryLaw ∧
      ∃ M : ℝ≥0, ∀ t ∈ Set.Icc (-δ) (criticalBinaryTilt + δ),
        exponentialIntensity sharedShiftCriticalBinaryLaw t ≤ (M : ℝ≥0∞) := by
  obtain ⟨δ, hδ, M, hM⟩ := criticalBinary_exponentialMoment_bounded
  exact ⟨δ, hδ, criticalBinary_offspring_memLp _, criticalBinary_offspring_memLp _, M, hM⟩

example (x : ℝ) : x ∈ criticalBinaryStepLaw.support := by
  rw [criticalBinaryStepLaw_support]
  trivial

example : ((1 / 2 : ℚ) : ℝ) ∈ criticalBinaryStepLaw.support := by
  rw [criticalBinaryStepLaw_support]
  trivial

example : letI : IsProbabilityMeasure criticalBinaryStepLaw :=
    criticalBinaryStepLaw_probability
  IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability

example : exponentialIntensity sharedShiftCriticalBinaryLaw criticalBinaryTilt = 1 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure criticalBinaryRate) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  have hm : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hmgt : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by rw [hm]; norm_num
  simpa only [criticalBinaryRate, criticalBinaryTilt, sharedShiftCriticalBinaryLaw, hm,
    ENNReal.toReal_ofNat] using exponentialIntensity_sharedShiftLaw_criticalTilt
      (Measure.dirac (2 : ℕ)) hmgt

example : HasDerivAt (fun t => Real.log
    (exponentialIntensity sharedShiftCriticalBinaryLaw t).toReal) 0 criticalBinaryTilt := by
  have hρ : -criticalBinaryRate < criticalBinaryTilt ∧ criticalBinaryTilt < 1 :=
    ⟨neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt (by norm_num),
      sharedShiftCriticalTilt_lt_one (by norm_num)⟩
  have hm : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hlog (t : ℝ) (ht : -criticalBinaryRate < t ∧ t < 1) :
      sharedShiftPsi 2 criticalBinaryRate t = Real.log
        (exponentialIntensity sharedShiftCriticalBinaryLaw t).toReal := by
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    let _ : IsProbabilityMeasure (expMeasure criticalBinaryRate) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
    simpa only [criticalBinaryRate, sharedShiftCriticalBinaryLaw, hm, ENNReal.toReal_ofNat]
      using sharedShiftPsi_eq_log_exponentialIntensity (μ := Measure.dirac (2 : ℕ))
        (sharedShiftCriticalRate_pos (by norm_num)) (by rw [hm]; norm_num)
        (by rw [hm]; norm_num) ht
  apply hasDerivAt_sharedShiftPsi_criticalBinaryTilt.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht
  exact (hlog t ht).symm

example : HasDerivAt (sharedShiftPsi 2 criticalBinaryRate) 0 criticalBinaryTilt := by
  exact hasDerivAt_sharedShiftPsi_criticalBinaryTilt

example :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n : ℕ => criticalDerivativeMartingale n ω) atTop
        (𝓝 (criticalDerivativeMartingaleLimit ω)) :=
  ae_tendsto_criticalDerivativeMartingale

example :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, 0 < criticalDerivativeMartingaleLimit ω :=
  ae_criticalDerivativeMartingaleLimit_pos

example :
    ¬Integrable criticalDerivativeMartingaleLimit (fieldLaw sharedShiftCriticalBinaryLaw) :=
  criticalDerivativeMartingaleLimit_not_integrable

example : (∫⁻ ω, ENNReal.ofReal (criticalDerivativeMartingaleLimit ω)
    ∂fieldLaw sharedShiftCriticalBinaryLaw) = ⊤ := by
  by_contra hfinite
  apply criticalDerivativeMartingaleLimit_not_integrable
  refine (integrable_toReal_of_lintegral_ne_top
    measurable_criticalDerivativeMartingaleLimit.ennreal_ofReal.aemeasurable hfinite).congr ?_
  filter_upwards [ae_criticalDerivativeMartingaleLimit_pos] with ω hω
  exact ENNReal.toReal_ofReal hω.le

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    ∃ ε > 0, ∀ᶠ n in atTop, ε < criticalDerivativeMartingale n ω := by
  filter_upwards [ae_tendsto_criticalDerivativeMartingale, ae_criticalDerivativeMartingaleLimit_pos]
    with ω hlim hpos
  exact ⟨criticalDerivativeMartingaleLimit ω / 2, half_pos hpos,
    hlim.eventually_const_lt (half_lt_self hpos)⟩

private theorem ae_criticalBinaryDerivative_sibling_difference_nonlattice (h : ℝ) (_hh : 0 < h) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      position 0 ω [2] - position 0 ω [1] ∉ Set.range (fun z : ℤ => h * (z : ℝ)) := by
  let a := criticalBinaryRate
  let ξ := expMeasure a
  let D : Reproduction → ℝ := fun r => r.2 1 - r.2 0
  let C : (ℕ → ℝ) → ℝ × ℝ := fun f => (f 0, f 1)
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  let S : Set ℝ := Set.range (fun z : ℤ => h * (z : ℝ))
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure ξ := by
    dsimp [ξ, a, criticalBinaryRate]
    exact isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hC : Measurable C := by dsimp [C]; fun_prop
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hSc : S.Countable := Set.countable_range _
  have hSm : MeasurableSet S := hSc.measurableSet
  have hsub : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := by fun_prop
  have hroot : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => D (ω [])) =
      (ξ.prod ξ).map (fun p => p.1 - p.2) := by
    rw [show (fun ω : ReproductionField => D (ω [])) = D ∘ (fun ω => ω []) from rfl,
      ← Measure.map_map hD (measurable_pi_apply []), fieldLaw_map_root]
    change (sharedShiftLaw (Measure.dirac 2) (expMeasure 1) ξ).map D = _
    rw [sharedShiftLaw]
    change Measure.map D (Measure.map T
      (((Measure.dirac (2 : ℕ)).prod (expMeasure 1)).prod
        (Measure.infinitePi fun _ : ℕ => ξ))) = _
    rw [Measure.map_map hD hT]
    rw [show D ∘ T = (fun p : ℝ × ℝ => p.1 - p.2) ∘ C ∘ Prod.snd by
      funext p
      simp only [Function.comp_apply, D, T, C]
      ring]
    rw [← Measure.map_map hsub (hC.comp measurable_snd),
      ← Measure.map_map hC measurable_snd]
    simp only [Measure.map_snd_prod, measure_univ, one_smul]
    rw [Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1)]
  have hvol : ((volume : Measure ℝ).prod volume)
      ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' S) = 0 := by
    rw [Measure.measure_prod_null (hsub hSm)]
    filter_upwards [] with x
    exact (hSc.preimage (fun y z hyz => by linarith)).measure_zero volume
  have hac : (ξ.prod ξ) ≪ (volume : Measure ℝ).prod volume := by
    exact (withDensity_absolutelyContinuous _ _).prod (withDensity_absolutelyContinuous _ _)
  have hnull : ((ξ.prod ξ).map (fun p => p.1 - p.2)) S = 0 := by
    rw [Measure.map_apply hsub hSm]
    exact hac hvol
  have hdiff : ∀ᵐ x ∂(ξ.prod ξ).map (fun p => p.1 - p.2), x ∉ S := by
    rw [ae_iff]
    simp only [Classical.not_not]
    change ((ξ.prod ξ).map (fun p => p.1 - p.2)) S = 0
    exact hnull
  rw [← hroot] at hdiff
  simp only [position_cons, position_nil, Nat.reduceSub, zero_add]
  change ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, D (ω []) ∉ S
  exact ae_of_ae_map (hD.comp (measurable_pi_apply [])).aemeasurable hdiff

end BGW.BranchingRandomWalk
