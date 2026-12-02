/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.BridgeConvergence.ArbitraryWeights
import all BGW.Probability.BridgeConvergence.LargeEndpointLLTAuxFourier
import BGW.ContinuumTrees.BrownianD
import BGW.ContinuumTrees.BrownianBridgeUniqueMinimum
import BGW.Skorokhod.VervaatComparison
import BGW.Skorokhod.VervaatContinuity

/-!
# Matching row tilts and Brownian-bridge Vervaat continuity
-/

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex BGW.Skorokhod BGW.ContinuumTrees
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

private theorem stepMean_tilted_normalizedTiltAt (w : ℕ → ℝ≥0) (G : ℂ → ℂ) (ρ : ℝ)
    (q : ℝ≥0) (hq : 0 < q) (hqρ : (q : ℝ) < ρ) (hqG : 0 < (G (q : ℂ)).re)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z) {b : ℝ} (hb : 0 < b)
    (hs : Summable (fun k : ℕ =>
      Real.exp (Real.log b * (k : ℝ)) * (normalizedTiltAt w q hq0 hqtop k).toReal)) :
    stepMean (tiltedStepLaw (normalizedTiltAt w q hq0 hqtop) (Real.log b) hs) =
      tiltMean w ((q : ℝ) * b) := by
  rw [stepMean_tilt_eq_natPower _ hb hs, tiltMean]
  let M := (G (q : ℂ)).re
  have hatom (k : ℕ) : (normalizedTiltAt w q hq0 hqtop k).toReal * b ^ k =
      ((w k : ℝ) * ((q : ℝ) * b) ^ k) / M := by
    rw [normalizedTiltAt_apply w G ρ q hq hqρ hqG hq0 hqtop hPGF, mul_pow]
    ring
  have hfirst (k : ℕ) : (k : ℝ) * (normalizedTiltAt w q hq0 hqtop k).toReal * b ^ k =
      ((k : ℝ) * (w k : ℝ) * ((q : ℝ) * b) ^ k) / M := by
    rw [mul_assoc, hatom]
    ring
  simp_rw [hatom, hfirst, div_eq_mul_inv, tsum_mul_right]
  have hM : M ≠ 0 := ne_of_gt hqG
  rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc M⁻¹, inv_mul_cancel₀ hM, one_mul]

private theorem exists_weightedBridge_rowTilts (w : ℕ → ℝ≥0) (G : ℂ → ℂ)
    (ρ c α : ℝ) (q : ℝ≥0) (hc : 0 < c) (hα : 0 < α) (hq : 0 < q) (hqρ : (q : ℝ) < ρ)
    (hqG : 0 < (G (q : ℂ)).re)
    (hq0 : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ 0)
    (hqtop : WeightedBridge.stepTotalMass (WeightedBridge.tilt w 1 q) ≠ ∞)
    (x : ℕ → ℕ) (hΔ : DeltaAnalyticAtRadius G ρ)
    (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ z : ℂ, ‖z‖ < ρ → G z = weightPGF w z)
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    let μ := normalizedTiltAt w q hq0 hqtop
    let H := normalizedComplexPGF G q
    let R := ρ / (q : ℝ)
    let C := c * (q : ℝ) ^ (-α) / (G (q : ℂ)).re
    0 < C ∧ DeltaAnalyticAtRadius H R ∧ AlgebraicSingularityAtRadius H R C α ∧
      (∀ z : ℂ, ‖z‖ < R → H z = complexStepPGF μ z) ∧
      ∃ (b : ℕ → ℝ) (hθ : ∀ n, Summable (fun k : ℕ =>
        Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)),
        (∀ᶠ n in atTop, 0 < b n ∧ b n < R) ∧
          ∀ᶠ n in atTop, stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) =
            (x n : ℝ) / (n : ℝ) := by
  dsimp only
  have hqR : (0 : ℝ) < q := hq
  have hqnorm : ‖(q : ℂ)‖ < ρ := by simpa [Complex.norm_real] using hqρ
  have him : (G (q : ℂ)).im = 0 := by
    rw [hPGF _ hqnorm, weightPGF]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_tsum,
      Complex.ofReal_im]
  have hC : 0 < c * (q : ℝ) ^ (-α) / (G (q : ℂ)).re :=
    div_pos (mul_pos hc (Real.rpow_pos_of_pos hqR _)) hqG
  have hΔ' := deltaAnalyticAtRadius_normalizedComplexPGF G ρ q hq hΔ
  have hG' := algebraicSingularityAtRadius_normalizedComplexPGF
    G ρ c α q hq hqG.ne' him hG
  have hPGF' := normalizedComplexPGF_complexStepPGF w G ρ q hq hqρ hqG hq0 hqtop hPGF
  obtain ⟨b, hb, hmatch⟩ := exists_eventually_tilt_mean w G ρ c α q hc hα hqR hqρ
    hG hPGF x (hx.eventually_gt_atTop (leastPositiveDegree w : ℝ))
  have hb' (n : ℕ) : 0 < b n ∧ b n < ρ / (q : ℝ) :=
    ⟨(hb n).1, (lt_div_iff₀ hqR).2 (by simpa [mul_comm] using (hb n).2)⟩
  have hF := (complexStepPGF_radius (normalizedTiltAt w q hq0 hqtop)
    (normalizedComplexPGF G q) _ _ α hC hα hΔ' hG' hPGF').1
  have hθ (n : ℕ) : Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (normalizedTiltAt w q hq0 hqtop k).toReal) := by
    have hnorm : ‖(b n : ℂ)‖ < ρ / (q : ℝ) := by
      simpa [Complex.norm_real, Real.norm_of_nonneg (hb' n).1.le] using (hb' n).2
    have hs := (Complex.hasSum_re (hF (b n : ℂ) hnorm)).summable
    refine hs.congr fun k => ?_
    rw [exp_log_mul_natCast (hb' n).1, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  refine ⟨hC, hΔ', hG', hPGF', b, hθ, Eventually.of_forall hb', ?_⟩
  filter_upwards [hmatch] with n hn
  exact (stepMean_tilted_normalizedTiltAt w G ρ q hq hqρ hqG hq0 hqtop hPGF
    (hb' n).1 (hθ n)).trans hn

private theorem bridgeD_one_ae_continuousAt_vervaatD :
    ∀ᵐ f ∂(BrownianD.bridgeD 1 : Measure (D 1 ℝ)), ContinuousAt vervaatD f := by
  rw [BrownianD.coe_bridgeD]
  simp only [NNReal.coe_one, one_smul]
  rw [ae_map_iff measurable_ofContinuous.aemeasurable (measurableSet_of_continuousAt vervaatD)]
  filter_upwards [BrownianBridge.ae_endpoints, BrownianBridge.ae_existsUnique_isMin,
    BrownianBridge.ae_firstMinimum_mem_Ioo] with g he huniq hint
  let f := ofContinuous (T := 1) g
  have hc : Continuous f := g.continuous
  have hl (t : unitInterval) : Function.leftLim f t = f t :=
    hc.continuousAt.continuousWithinAt.leftLim_eq
  have hmin (t : unitInterval)
      (ht : min (Function.leftLim f t) (f t) = ⨅ s, f s) : ∀ s, g t ≤ g s := by
    rw [hl, min_self] at ht
    intro s
    change f t ≤ f s
    exact ht.trans_le (ciInf_le (isBounded_range f).bddBelow s)
  obtain ⟨t, _, ht⟩ := huniq
  have hunique (s : unitInterval)
      (hs : min (Function.leftLim f s) (f s) = ⨅ u, f u) : s = vervaatTime f :=
    (ht s (hmin s hs)).trans (ht _ (hmin _ (min_leftLim_vervaatTime f))).symm
  have hint' : 0 < (vervaatTime f : ℝ) ∧ (vervaatTime f : ℝ) < 1 := by
    change 0 < (vervaatTime (ofContinuous g) : ℝ) ∧ (vervaatTime (ofContinuous g) : ℝ) < 1
    rw [vervaatTime_ofContinuous]
    exact hint
  exact (continuousAt_vervaatD (f := f) he.1 hc.continuousAt hunique hint' hc.continuousAt).1

end BGW.Probability.BridgeConvergence
