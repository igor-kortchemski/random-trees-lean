/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingale

/-! Narrow consumer of the critical `d`-ary derivative-martingale interface. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

example (d : ℕ) (hd : 2 ≤ d) (ω : ReproductionField) :
    criticalDaryDerivativeMartingale d hd 0 ω = 0 := by
  simp [criticalDaryDerivativeMartingale, generation, position]

example (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (ω : ReproductionField)
    (h : generation (tree ω) n = ∅) : criticalDaryDerivativeMartingale d hd n ω = 0 := by
  simp [criticalDaryDerivativeMartingale, h]

private noncomputable def criticalDaryDerivativeFixtureField (d : ℕ) : ReproductionField :=
  fun u => (d, fun _ => if u = [] then -1 else 0)

example : sharedShiftCriticalTilt 3 = 1 + Real.sqrt 6 - 3 := by
  norm_num [sharedShiftCriticalTilt]

example : sharedShiftCriticalRate 3 = 5 - 2 * Real.sqrt 6 := by
  norm_num [sharedShiftCriticalRate]

private theorem criticalDaryDerivative_fixture_value (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryDerivativeMartingale d hd 1 (criticalDaryDerivativeFixtureField d) =
      d * Real.exp (-sharedShiftCriticalTilt d) := by
  simp only [criticalDaryDerivativeMartingale, generation, degree_tree,
    criticalDaryDerivativeFixtureField]
  rw [Finset.sum_biUnion]
  · simp [position_cons, position_nil, criticalDaryDerivativeFixtureField]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have ha' : a = [i + 1] := by simpa using ha
    have hb' : a = [j + 1] := by simpa using hb
    have heq : [i + 1] = [j + 1] := ha'.symm.trans hb'
    exact hij (Nat.add_right_cancel (List.cons.inj heq).1)

example (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryDerivativeMartingale d hd 1 (criticalDaryDerivativeFixtureField d) =
      d * Real.exp (-sharedShiftCriticalTilt d) := criticalDaryDerivative_fixture_value d hd

example (d : ℕ) (hd : 2 ≤ d) :
    0 < criticalDaryDerivativeMartingale d hd 1 (criticalDaryDerivativeFixtureField d) := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [criticalDaryDerivative_fixture_value d hd]
  positivity

example :
    ∃ δ : ℝ, 0 < δ ∧
      MemLp (fun r : Reproduction => (r.1 : ℝ)) (Real.toNNReal (1 + δ))
        (sharedShiftCriticalDaryLaw 3 (by omega)) ∧
      MemLp (fun r : Reproduction => (r.1 : ℝ)) 3
        (sharedShiftCriticalDaryLaw 3 (by omega)) ∧
      ∃ M : ℝ≥0, ∀ t ∈ Set.Icc (-δ) (sharedShiftCriticalTilt 3 + δ),
        exponentialIntensity (sharedShiftCriticalDaryLaw 3 (by omega)) t ≤ (M : ℝ≥0∞) := by
  obtain ⟨δ, hδ, M, hM⟩ := criticalDary_exponentialMoment_bounded 3 (by omega)
  exact ⟨δ, hδ, criticalDary_offspring_memLp _ _ _, criticalDary_offspring_memLp _ _ _, M, hM⟩

example (x : ℝ) : x ∈ (criticalDaryStepLaw 3 (by omega)).support := by
  rw [criticalDaryStepLaw_support]
  trivial

example : exponentialIntensity (sharedShiftCriticalDaryLaw 3 (by omega))
    (sharedShiftCriticalTilt 3) = 1 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 3)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  have hm : offspringMean (Measure.dirac (3 : ℕ)) = 3 := by simp [offspringMean]
  simpa only [sharedShiftCriticalDaryLaw, hm, Nat.cast_ofNat] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac (3 : ℕ))
      (by simp [offspringMean])

example : HasDerivAt (fun t => Real.log
    (exponentialIntensity (sharedShiftCriticalDaryLaw 3 (by omega)) t).toReal) 0
      (sharedShiftCriticalTilt 3) := by
  have hmean : 1 < (3 : ℝ≥0∞).toReal := by norm_num
  have hρ : -sharedShiftCriticalRate 3 < sharedShiftCriticalTilt 3 ∧
      sharedShiftCriticalTilt 3 < 1 :=
    ⟨neg_sharedShiftCriticalRate_lt_sharedShiftCriticalTilt hmean,
      sharedShiftCriticalTilt_lt_one hmean⟩
  have hm : offspringMean (Measure.dirac (3 : ℕ)) = 3 := by simp [offspringMean]
  have hlog (t : ℝ) (ht : -sharedShiftCriticalRate 3 < t ∧ t < 1) :
      sharedShiftPsi 3 (sharedShiftCriticalRate 3) t = Real.log
        (exponentialIntensity (sharedShiftCriticalDaryLaw 3 (by omega)) t).toReal := by
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 3)) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hmean)
    simpa only [sharedShiftCriticalDaryLaw, hm, Nat.cast_ofNat] using
      sharedShiftPsi_eq_log_exponentialIntensity (μ := Measure.dirac (3 : ℕ))
        (sharedShiftCriticalRate_pos hmean) (by rw [hm]; positivity)
        (by rw [hm]; exact ENNReal.ofNat_ne_top) ht
  apply hasDerivAt_sharedShiftPsi_criticalDaryTilt 3 (by omega) |>.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht
  exact (hlog t ht).symm

example : HasDerivAt (sharedShiftPsi 3 (sharedShiftCriticalRate 3))
    (1 / (1 - (1 / 2 : ℝ)) - 1 / (sharedShiftCriticalRate 3 + (1 / 2 : ℝ))) (1 / 2 : ℝ) := by
  apply hasDerivAt_sharedShiftPsi_criticalDary 3 (by omega)
  have hlam : 0 < sharedShiftCriticalRate 3 := sharedShiftCriticalRate_pos (by norm_num)
  exact ⟨by linarith [hlam], by norm_num⟩

example : Measurable (criticalDaryDerivativeMartingaleLimit 3 (by omega)) :=
  measurable_criticalDaryDerivativeMartingaleLimit 3 (by omega)

example (n : ℕ) : Measurable (criticalDaryDerivativeMartingale 3 (by omega) n) :=
  measurable_criticalDaryDerivativeMartingale 3 (by omega) n

/-! The main declaration is outside this single import's public closure. These are its binary
target types with the `CriticalBinaryField` and `CriticalBinaryRate` bodies unfolded. -/

private theorem criticalDaryDerivative_law_two :
    sharedShiftCriticalDaryLaw 2 (by omega) = sharedShiftCriticalBinaryLaw :=
  sharedShiftCriticalDaryLaw_two

private theorem criticalDaryDerivative_step_two :
    criticalDaryStepLaw 2 (by omega) =
      tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) := by
  simp only [criticalDaryStepLaw, criticalDaryDerivative_law_two]
  norm_num only [Nat.cast_ofNat]

private theorem criticalDaryDerivative_martingale_two :
    criticalDaryDerivativeMartingale 2 (by omega) = fun n ω =>
      -(∑ u ∈ generation (tree ω) n, position 0 ω u *
        Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u)) := by
  rfl

private theorem criticalDaryDerivative_limit_two :
    criticalDaryDerivativeMartingaleLimit 2 (by omega) = fun ω =>
      limUnder atTop (fun n : ℕ => -(∑ u ∈ generation (tree ω) n, position 0 ω u *
        Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u))) := by
  rfl

example : IsProbabilityMeasure sharedShiftCriticalBinaryLaw := by
  rw [← criticalDaryDerivative_law_two]
  let _ := sharedShiftCriticalDaryLaw_probability 2 (by omega)
  infer_instance

example : IsProbabilityMeasure
    (tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2)) := by
  rw [← criticalDaryDerivative_step_two]
  exact criticalDaryStepLaw_probability 2 (by omega)

example :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∀ n : ℕ, (generation (tree ω) n).Nonempty := by
  have h := ae_criticalDary_generation_nonempty 2 (by omega)
  simpa only [criticalDaryDerivative_law_two] using h

example (p : ℝ≥0) : MemLp (fun r : Reproduction => (r.1 : ℝ)) p
    sharedShiftCriticalBinaryLaw := by
  have h := criticalDary_offspring_memLp 2 (by omega) p
  simpa only [criticalDaryDerivative_law_two] using h

example : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0,
    ∀ t ∈ Set.Icc (-δ) (sharedShiftCriticalTilt 2 + δ),
      exponentialIntensity sharedShiftCriticalBinaryLaw t ≤ (M : ℝ≥0∞) := by
  have h := criticalDary_exponentialMoment_bounded 2 (by omega)
  norm_num only [Nat.cast_ofNat] at h ⊢
  simpa only [criticalDaryDerivative_law_two] using h

example : (tiltedStepLaw sharedShiftCriticalBinaryLaw
    (sharedShiftCriticalTilt 2)).support = Set.univ := by
  rw [← criticalDaryDerivative_step_two]
  exact criticalDaryStepLaw_support 2 (by omega)

example : HasDerivAt (sharedShiftPsi 2 (sharedShiftCriticalRate 2))
    0 (sharedShiftCriticalTilt 2) := by
  exact hasDerivAt_sharedShiftPsi_criticalDaryTilt 2 (by omega)

example : criticalDaryDerivativeMartingale 2 (by omega) = fun n ω =>
    -(∑ u ∈ generation (tree ω) n, position 0 ω u *
      Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u)) :=
  criticalDaryDerivative_martingale_two

example : criticalDaryDerivativeMartingaleLimit 2 (by omega) = fun ω =>
    limUnder atTop (fun n : ℕ => -(∑ u ∈ generation (tree ω) n, position 0 ω u *
      Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u))) :=
  criticalDaryDerivative_limit_two

example (n : ℕ) : Measurable (fun ω : ReproductionField =>
    -(∑ u ∈ generation (tree ω) n, position 0 ω u *
      Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u))) := by
  have h := measurable_criticalDaryDerivativeMartingale 2 (by omega) n
  rwa [criticalDaryDerivative_martingale_two] at h

example : Measurable (fun ω : ReproductionField =>
    limUnder atTop (fun n : ℕ => -(∑ u ∈ generation (tree ω) n, position 0 ω u *
      Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u)))) := by
  have h := measurable_criticalDaryDerivativeMartingaleLimit 2 (by omega)
  rwa [criticalDaryDerivative_limit_two] at h

example {t : ℝ} (ht : -sharedShiftCriticalRate 2 < t ∧ t < 1) :
    HasDerivAt (sharedShiftPsi 2 (sharedShiftCriticalRate 2))
      (1 / (1 - t) - 1 / (sharedShiftCriticalRate 2 + t)) t := by
  exact hasDerivAt_sharedShiftPsi_criticalDary 2 (by omega) ht

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    Tendsto (fun n : ℕ => -(∑ u ∈ generation (tree ω) n, position 0 ω u *
      Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u))) atTop
    (𝓝 (limUnder atTop (fun n : ℕ => -(∑ u ∈ generation (tree ω) n, position 0 ω u *
      Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u))))) := by
  have h := ae_tendsto_criticalDaryDerivativeMartingale 2 (by omega)
  simp only [criticalDaryDerivative_law_two, criticalDaryDerivative_martingale_two, criticalDaryDerivative_limit_two] at h
  exact h

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    0 < limUnder atTop (fun n : ℕ => -(∑ u ∈ generation (tree ω) n, position 0 ω u *
      Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u))) := by
  have h := ae_criticalDaryDerivativeMartingaleLimit_pos 2 (by omega)
  simp only [criticalDaryDerivative_law_two, criticalDaryDerivative_limit_two] at h
  exact h

example : ¬Integrable (fun ω : ReproductionField =>
    limUnder atTop (fun n : ℕ => -(∑ u ∈ generation (tree ω) n, position 0 ω u *
      Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u))))
    (fieldLaw sharedShiftCriticalBinaryLaw) := by
  have h := criticalDaryDerivativeMartingaleLimit_not_integrable 2 (by omega)
  simp only [criticalDaryDerivative_law_two, criticalDaryDerivative_limit_two] at h
  exact h

example :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)),
      Tendsto (fun n : ℕ => criticalDaryDerivativeMartingale 3 (by omega) n ω) atTop
        (𝓝 (criticalDaryDerivativeMartingaleLimit 3 (by omega) ω)) :=
  ae_tendsto_criticalDaryDerivativeMartingale 3 (by omega)

example :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)),
      0 < criticalDaryDerivativeMartingaleLimit 3 (by omega) ω :=
  ae_criticalDaryDerivativeMartingaleLimit_pos 3 (by omega)

example : ¬Integrable (criticalDaryDerivativeMartingaleLimit 3 (by omega))
    (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))) :=
  criticalDaryDerivativeMartingaleLimit_not_integrable 3 (by omega)

example : (∫⁻ ω, ENNReal.ofReal (criticalDaryDerivativeMartingaleLimit 3 (by omega) ω)
    ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))) = ⊤ := by
  by_contra hfinite
  apply criticalDaryDerivativeMartingaleLimit_not_integrable 3 (by omega)
  refine (integrable_toReal_of_lintegral_ne_top
    (measurable_criticalDaryDerivativeMartingaleLimit 3 (by omega)).ennreal_ofReal.aemeasurable
      hfinite).congr ?_
  filter_upwards [ae_criticalDaryDerivativeMartingaleLimit_pos 3 (by omega)] with ω hω
  exact ENNReal.toReal_ofReal hω.le

example : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)),
    ∃ ε > 0, ∀ᶠ n in atTop, ε < criticalDaryDerivativeMartingale 3 (by omega) n ω := by
  filter_upwards [ae_tendsto_criticalDaryDerivativeMartingale 3 (by omega),
    ae_criticalDaryDerivativeMartingaleLimit_pos 3 (by omega)] with ω hlim hpos
  exact ⟨criticalDaryDerivativeMartingaleLimit 3 (by omega) ω / 2, half_pos hpos,
    hlim.eventually_const_lt (half_lt_self hpos)⟩

end BGW.BranchingRandomWalk

open scoped BGW.BranchingRandomWalk

example (d : ℕ) (hd : 2 ≤ d) :
    (BGW.BranchingRandomWalk.fieldLaw
      (BGW.BranchingRandomWalk.sharedShiftCriticalDaryLaw d hd)) Set.univ = 1 := by
  exact measure_univ

example (d : ℕ) (hd : 2 ≤ d) :
    (BGW.BranchingRandomWalk.criticalDaryStepLaw d hd) Set.univ = 1 := by
  let _ := BGW.BranchingRandomWalk.criticalDaryStepLaw_probability d hd
  exact measure_univ
