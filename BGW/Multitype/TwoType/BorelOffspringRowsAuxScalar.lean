/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRows
import BGW.Probability.BridgeConvergence.TriangularGaussianLLT
import all BGW.Probability.BridgeConvergence.TiltedA2
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Scalar local limits for [FerayKortchemski2018]

The moving Borel rows are exponential tilts of their limiting row. The triangular
Gaussian estimate can be used with an arbitrary size sequence tending to infinity.
-/

open Filter MeasureTheory ProbabilityTheory
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open scoped ENNReal NNReal Topology BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem row_variance_pos (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < stepVariance (rowPMF p) := by
  simpa only [variance] using variance_pos hp0 hp1

private theorem normalizer_row_pos {p : ℝ≥0} (hp : 0 < p) (n k : ℕ) (hn : 0 < n) :
    0 < normalizer (row p) n k := by
  classical
  let x : Bridge n k := ⟨fun i => if i = ⟨0, hn⟩ then k else 0, by simp⟩
  unfold normalizer
  refine Finset.sum_pos' (fun _ _ => zero_le) ⟨x, Finset.mem_univ _, ?_⟩
  exact Finset.prod_pos fun i _ => row_pos hp _

private noncomputable def logTilt (p q : ℝ≥0) : ℝ := Real.log (tilt p / tilt q)

private theorem logTilt_tendsto {p : ℕ → ℝ≥0} {q : ℝ≥0}
    (hq : 0 < q) (h : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n => logTilt (p n) q) atTop (𝓝 0) := by
  have hq' := (tilt_pos hq).ne'
  have ht := (continuous_tilt.tendsto q).comp h |>.div_const (tilt q)
  rw [div_self hq'] at ht
  simpa [logTilt, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp ht

private theorem row_tilt_term {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    Real.exp (logTilt p q * (k : ℝ)) * (row q k : ℝ) =
      Real.exp ((p : ℝ) - q) * (row p k : ℝ) := by
  rw [coe_row, coe_row, mul_comm (logTilt p q), Real.exp_nat_mul, logTilt,
    Real.exp_log (div_pos (tilt_pos hp) (tilt_pos hq)), Real.exp_sub,
    Real.exp_neg (p : ℝ), ← mul_assoc, div_pow]
  unfold tilt
  field_simp [(tilt_pos hq).ne', Real.exp_ne_zero]
  rw [Real.exp_neg (q : ℝ)]
  field_simp
  rw [Real.exp_neg]
  simp only [div_eq_mul_inv]

private theorem row_tilt_sum {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q)
    (hp1 : p < 1) (hq1 : q < 1) :
    Summable (fun k : ℕ => Real.exp (logTilt p q * (k : ℝ)) * (rowPMF q k).toReal) := by
  simp_rw [rowPMF_real q hq1, row_tilt_term hp hq]
  exact (row_summable p hp1).mul_left _

private theorem rowPMF_eq_tilt {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q)
    (hp1 : p < 1) (hq1 : q < 1) :
    rowPMF p = tiltedStepLaw (rowPMF q) (logTilt p q) (row_tilt_sum hp hq hp1 hq1) := by
  ext k
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [tiltedStepLaw_apply_toReal, rowPMF_real p hp1, rowPMF_real q hq1,
    row_tilt_term hp hq, tiltMass]
  simp_rw [rowPMF_real q hq1, row_tilt_term hp hq, tsum_mul_left]
  have h : ∑' j, (row p j : ℝ) = 1 := by
    have he := congrArg ENNReal.toReal (row_prob p hp1)
    simpa only [ENNReal.toReal_one, ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top),
      ENNReal.coe_toReal] using he
  rw [h, mul_one, mul_comm, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

private theorem sumMeasureZ_row_atom (p : ℝ≥0) (hp : p < 1) (n k : ℕ) :
    (sumMeasureZ (rowPMF p) n {(k : ℤ)}).toReal = (normalizer (row p) n k : ℝ) := by
  have ht : stepTotalMass (row p) = 1 := row_prob p hp
  have h0 : stepTotalMass (row p) ≠ 0 := by simp [ht]
  have h1 : stepTotalMass (row p) ≠ ⊤ := by simp [ht]
  have he : normalizedStepLaw (row p) h0 h1 = rowPMF p := by
    ext j
    simp [ht]
    exact (rowPMF_apply p hp j).symm
  rw [sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  have hs : (fun x : Fin n → ℕ => ∑ i, (x i : ℤ)) ⁻¹' {(k : ℤ)} = sumEvent n k := by
    ext x
    simp [sumEvent, ← Nat.cast_sum]
  rw [hs, ← he]
  change (iidStepMeasure (row p) h0 h1 n (sumEvent n k)).toReal = _
  rw [iidStepMeasure_sumEvent, ht, one_pow, div_one, ENNReal.coe_toReal]

/-- Change the size parameter in the triangular Gaussian estimate. On a subsequence
of counterexamples one can extend the tilt sequence along strictly increasing sizes. -/
private theorem gaussianLLT_sizes (q : ℝ≥0) (hq0 : 0 < q) (hq1 : q < 1)
    (p : ℕ → ℝ≥0) (hp0 : ∀ j, 0 < p j) (hp1 : ∀ j, p j < 1)
    (hp : Tendsto p atTop (𝓝 q)) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hvar : stepVariance (rowPMF q) = σ ^ 2)
    {d T ε : ℝ} (hd : 0 < d) (hdT : d ≤ T) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ k : ℕ, d * (m j : ℝ) ≤ (k : ℝ) →
      (k : ℝ) ≤ T * (m j : ℝ) →
      ∀ z : ℤ, |triangularLLTError (fun _ => rowPMF (p j)) σ (m j) k z| < ε := by
  classical
  by_contra! hn
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop hn
  obtain ⟨g, hg, hmg⟩ := strictMono_subseq_of_tendsto_atTop (hm.comp hf.tendsto_atTop)
  let j := f ∘ g
  let size := m ∘ j
  have hj : StrictMono j := hf.comp hg
  have hsize : StrictMono size := hmg
  let θ := Function.extend size (fun a => logTilt (p (j a)) q) (fun _ => 0)
  have hθapp (a : ℕ) : θ (size a) = logTilt (p (j a)) q :=
    hsize.injective.extend_apply _ _ _
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have hsmall := (logTilt_tendsto hq0 (hp.comp hj.tendsto_atTop))
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hsmall e he)
    filter_upwards [eventually_ge_atTop (size a)] with n hn'
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      rw [hθapp]
      exact ha b (hsize.le_iff_le.mp hn')
    · rw [show θ n = 0 from Function.extend_apply' _ _ _ h, dist_self]
      exact he
  have hθsum (n : ℕ) : Summable (fun k : ℕ =>
      Real.exp (θ n * (k : ℝ)) * (rowPMF q k).toReal) := by
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      rw [hθapp]
      exact row_tilt_sum (hp0 _) hq0 (hp1 _) hq1
    · rw [show θ n = 0 from Function.extend_apply' _ _ _ h]
      simp only [zero_mul, Real.exp_zero, one_mul, rowPMF_real q hq1]
      exact row_summable q hq1
  have hLLT := triangularGaussianLLT (rowPMF q) θ
    (rowPMF_pos hq0 hq1 0).ne' (rowPMF_pos hq0 hq1 1).ne'
    (row_hasExp q hq1) hθ hθsum hσ hvar hd hdT ε hε
  obtain ⟨a, ha⟩ := (hsize.tendsto_atTop.eventually hLLT).exists
  obtain ⟨k, hk₁, hk₂, z, hz⟩ := hbad (g a)
  have ht := ha k hk₁ hk₂ z
  have he (x : ℝ) (hx : x = logTilt (p (j a)) q)
      (hs : Summable (fun k : ℕ => Real.exp (x * (k : ℝ)) * (rowPMF q k).toReal)) :
      tiltedStepLaw (rowPMF q) x hs = rowPMF (p (j a)) := by
    subst x
    exact (rowPMF_eq_tilt (hp0 _) hq0 (hp1 _) hq1).symm
  have hrow : movingStepLaw (rowPMF q) θ hθsum (size a) =
      rowPMF (p (j a)) :=
    he _ (hθapp a) _
  simp only [triangularLLTError, hrow] at ht
  exact (not_lt_of_ge hz) ht

end BGW.Multitype.TwoType.LongCycleFactorization
