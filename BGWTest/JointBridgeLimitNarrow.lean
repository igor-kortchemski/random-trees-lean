/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.JointBridgeLimit
import BGW.Multitype.TwoType.JointBridgeLimitAux
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussian
import BGW.StableTrees.StableProcessBrownian
import BGW.StableTrees.StableProcessLimits
import BGW.Probability.SkorokhodRepresentation
import all BGW.ContinuumTrees.BridgeConvergence.TriangularMoments
import all BGW.Probability.BridgeConvergence.TiltedA2
import Mathlib.Probability.Distributions.Geometric

/-! # Ordinary two-coordinate bridge consumer checks -/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal
open scoped BGW.Multitype.TwoType

namespace BGW.Multitype.TwoType

open BGW.Skorokhod
open BGW.Probability.BridgeConvergence BGW.Probability.RealWalk
open BGW.ContinuumTrees.BrownianD

private def t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
private noncomputable def tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
private def t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

private def p1 : TwoCoordinateBridge 2 2 1 := ⟨![(0, 0), (2, 1)], by decide⟩
private def p3 : TwoCoordinateBridge 2 2 1 := ⟨![(1, 0), (1, 1)], by decide⟩

private def x₁ : ℕ → ℕ × ℕ := fun i =>
  (extendIncrements (fun k => (p1.val k).1) i,
    extendIncrements (fun k => (p1.val k).2) i)

private def x₃ : ℕ → ℕ × ℕ := fun i =>
  (extendIncrements (fun k => (p3.val k).1) i,
    extendIncrements (fun k => (p3.val k).2) i)

@[simp] private theorem x₁_zero : x₁ 0 = (0, 0) := by
  norm_num [x₁, extendIncrements, p1]

@[simp] private theorem x₁_one : x₁ 1 = (2, 1) := by
  norm_num [x₁, extendIncrements, p1]

@[simp] private theorem x₃_zero : x₃ 0 = (1, 0) := by
  norm_num [x₃, extendIncrements, p3]

@[simp] private theorem x₃_one : x₃ 1 = (1, 1) := by
  norm_num [x₃, extendIncrements, p3]

example : rawEndpoint 2 x₁ = (2, -1) := by
  norm_num [rawEndpoint, Finset.sum_range_succ]

example (d : ℝ) : hiddenCenteredPath 2 2 d x₁ t₀ = 0 := by
  norm_num [hiddenCenteredPath, movingWalkPath, driftPath, linearPath,
    realStepPath_apply, partialSum, ofContinuous, coe_mk, t₀]

example (d : ℝ) : hiddenCenteredPath 2 2 d x₁ t₁ = 0 := by
  norm_num [hiddenCenteredPath, movingWalkPath, driftPath, linearPath,
    realStepPath_apply, partialSum, ofContinuous, coe_mk, t₁, Finset.sum_range_succ]

example (d : ℝ) : hiddenCenteredPath 2 2 d x₁ tHalf = -1 / d := by
  simp only [hiddenCenteredPath, movingWalkPath, driftPath, linearPath,
    realStepPath_apply, partialSum, ofContinuous, coe_mk, ContinuousMap.coe_mk]
  norm_num [tHalf]
  ring

example (c : ℝ) : ordinaryResidualPath 2 c x₁ tHalf = -1 / c := by
  norm_num [ordinaryResidualPath, realStepPath_apply, partialSum, tHalf]

example : residualCenteredPath 2 2 2 3 x₁ tHalf = 0 := by
  norm_num [residualCenteredPath, ordinaryResidualPath, hiddenCenteredPath,
    movingWalkPath, driftPath, linearPath, realStepPath_apply, partialSum, ofContinuous,
    coe_mk, tHalf]

example (d c : ℝ) (hd : d ≠ 0) (hc : c ≠ 0) :
    residualCenteredPath 2 2 d c x₁ tHalf = 0 := by
  norm_num [residualCenteredPath, ordinaryResidualPath, hiddenCenteredPath,
    movingWalkPath, driftPath, linearPath, realStepPath_apply, partialSum, ofContinuous,
    coe_mk, tHalf]
  field_simp
  norm_num

example : (hiddenCenteredPath 2 2 2 x₃ t₀, hiddenCenteredPath 2 2 2 x₃ tHalf,
    hiddenCenteredPath 2 2 2 x₃ t₁) = (0, 0, 0) := by
  norm_num [hiddenCenteredPath, movingWalkPath, driftPath, linearPath, realStepPath_apply,
    partialSum, ofContinuous, coe_mk, t₀, tHalf, t₁, Finset.sum_range_succ]

example (c : ℝ) : (residualCenteredPath 2 2 2 c x₃ t₀,
    residualCenteredPath 2 2 2 c x₃ tHalf,
    residualCenteredPath 2 2 2 c x₃ t₁) = (0, -1 / c, -1 / c) := by
  norm_num [residualCenteredPath, ordinaryResidualPath, hiddenCenteredPath, movingWalkPath,
    driftPath, linearPath, realStepPath_apply, partialSum, ofContinuous, coe_mk,
    t₀, tHalf, t₁, Finset.sum_range_succ]

example : clockPath 2 1 x₁ tHalf = -1 / 2 := by
  rw [clockPath_eq_hidden_add 2 1 (by omega) 2 (by norm_num) x₁ tHalf]
  norm_num [hiddenCenteredPath, movingWalkPath, driftPath, linearPath, realStepPath_apply,
    partialSum, ofContinuous, coe_mk, tHalf]

example : clockPath 1 1 (fun _ => (0, 0)) tHalf = -1 / 2 := by
  norm_num [clockPath, driftPath, linearPath, realStepPath_apply, partialSum,
    ofContinuous, coe_mk, tHalf]

example : (0 / (1 : ℝ)) * hiddenCenteredPath 1 2 0 (fun _ => (0, 0)) tHalf +
    (tHalf : ℝ) / 1 = 1 / 2 := by
  norm_num [tHalf]

example : ordinaryResidualPath 2 3 x₁ tHalf =
    residualCenteredPath 2 2 2 3 x₁ tHalf + (2 / 3) * hiddenCenteredPath 2 2 2 x₁ tHalf := by
  convert residualPath_eq_add_hiddenPath 2 2 2 3 x₁ tHalf using 2; norm_num

example : ordinaryResidualPath 2 3 x₃ tHalf =
    residualCenteredPath 2 2 2 3 x₃ tHalf + (2 / 3) * hiddenCenteredPath 2 2 2 x₃ tHalf := by
  convert residualPath_eq_add_hiddenPath 2 2 2 3 x₃ tHalf using 2; norm_num

private theorem normalizer_one (v : ℕ → ℝ≥0) (j : ℕ) :
    BGW.Probability.WeightedBridge.normalizer v 1 j = v j := by
  let p : BGW.Probability.WeightedBridge.Bridge 1 j := ⟨![j], by simp⟩
  have : Unique (BGW.Probability.WeightedBridge.Bridge 1 j) :=
    { default := p
      uniq := fun q => by
        apply Subtype.ext
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simpa [p] using q.property }
  have hdefault : (default : BGW.Probability.WeightedBridge.Bridge 1 j) = p :=
    Subsingleton.elim _ _
  rw [BGW.Probability.WeightedBridge.normalizer, Fintype.sum_unique, hdefault]
  simp [BGW.Probability.WeightedBridge.weight, p]

private theorem normalizer_two_one (v : ℕ → ℝ≥0) :
    BGW.Probability.WeightedBridge.normalizer v 2 1 = v 0 * v 1 + v 1 * v 0 := by
  classical
  let p : BGW.Probability.WeightedBridge.Bridge 2 1 := ⟨![0, 1], by decide⟩
  let q : BGW.Probability.WeightedBridge.Bridge 2 1 := ⟨![1, 0], by decide⟩
  have huniv : (Finset.univ : Finset (BGW.Probability.WeightedBridge.Bridge 2 1)) =
      {p, q} := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hr : (r.val 0 = 0 ∧ r.val 1 = 1) ∨ (r.val 0 = 1 ∧ r.val 1 = 0) := by
      have h := r.property
      simp [Fin.sum_univ_succ] at h
      omega
    rcases hr with hr | hr
    · left
      apply Subtype.ext
      funext i
      fin_cases i
      · simpa [p] using hr.1
      · simpa [p] using hr.2
    · right
      apply Subtype.ext
      funext i
      fin_cases i
      · simpa [q] using hr.1
      · simpa [q] using hr.2
  have hpq : p ≠ q := by
    intro h
    have hi := congrArg (fun x : BGW.Probability.WeightedBridge.Bridge 2 1 => x.val 0) h
    simp [p, q] at hi
  rw [BGW.Probability.WeightedBridge.normalizer, huniv,
    Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
  simp [BGW.Probability.WeightedBridge.weight, p, q, Fin.prod_univ_succ]

private def wConcrete : VertexType → ℕ → ℝ≥0
  | .even, 0 => 1
  | .even, 1 => 2
  | .even, 2 => 3
  | .even, _ + 3 => 0
  | .odd, 0 => 1
  | .odd, 1 => 2
  | .odd, _ + 2 => 0

example : twoCoordinateWeight wConcrete p1 = 12 := by
  simp [twoCoordinateWeight, twoCoordinateStepWeight, p1, wConcrete, normalizer_two_one,
    Fin.prod_univ_succ]
  norm_num

example : twoCoordinateWeight wConcrete p3 = 8 := by
  simp [twoCoordinateWeight, twoCoordinateStepWeight, p3, wConcrete, normalizer_one,
    Fin.prod_univ_succ]
  norm_num

example : 0 < twoCoordinateNormalizer wConcrete 2 2 1 := by
  classical
  have hp : 0 < twoCoordinateWeight wConcrete p1 := by
    simp [twoCoordinateWeight, twoCoordinateStepWeight, p1, wConcrete, normalizer_two_one,
      Fin.prod_univ_succ]
  exact hp.trans_le (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p1))

example (w : VertexType → ℕ → ℝ≥0) : ¬0 < twoCoordinateNormalizer w 0 0 1 := by
  simp [twoCoordinateNormalizer_empty_of_ne_zero w (a := 0) (b := 1) (Or.inr one_ne_zero)]

example (w : VertexType → ℕ → ℝ≥0) :
    0 < twoCoordinateNormalizer w 0 0 0 ∧ ¬0 < (0 : ℕ) := by
  simp [twoCoordinateNormalizer_empty]

example : ((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath 0) = bridgeD 1 := by
  rw [independentBridge_add_law]
  congr 1
  apply NNReal.coe_injective
  change Real.sqrt (1 + (0 : ℝ) ^ 2) = 1
  norm_num

section GeometricFixture

open ProbabilityTheory Set
open scoped BigOperators

private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem half_ne_zero : half ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  norm_num [half] at h'

private noncomputable def geom : PMF ℕ := (geometricMeasure half).toPMF

private theorem geom_apply (j : ℕ) :
    geom j = ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
  rw [geom, Measure.toPMF_apply, geometricMeasure_singleton half_ne_zero, pow_succ]
  norm_num [half]

private theorem geom_real (j : ℕ) : (geom j).toReal = (1 / 2 : ℝ) ^ j * (1 / 2) := by
  rw [geom_apply, ENNReal.toReal_ofReal (by positivity), pow_succ]

private theorem geom_ne_zero (j : ℕ) : geom j ≠ 0 := by
  rw [geom_apply]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private theorem geom_firstMoment :
    HasSum (fun j : ℕ => (j : ℝ) * (geom j).toReal) 1 := by
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num)).mul_right (1 / 2)
  norm_num at hs
  convert hs using 1
  funext j
  rw [geom_real]
  ring

private theorem geom_secondMoment :
    HasSum (fun j : ℕ => (j : ℝ) ^ 2 * (geom j).toReal) 3 := by
  have hs := (hasSum_sq_mul_geometric_of_norm_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num)).mul_right (1 / 2)
  norm_num at hs
  convert hs using 1
  funext j
  rw [geom_real]
  ring

private theorem geom_mean : stepMean geom = 1 := geom_firstMoment.tsum_eq

private theorem geom_var : stepVariance geom = 2 := by
  rw [stepVariance, geom_mean, show stepSecondMoment geom = 3 from geom_secondMoment.tsum_eq]
  norm_num

private theorem geom_exp : ∃ a : ℝ, HasExponentialMomentNeighborhood geom a := by
  refine ⟨Real.log 2 / 2, ⟨by positivity, ?_⟩⟩
  intro θ hθ
  have hθ' : θ < Real.log 2 := by linarith [hθ.2, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hexp : Real.exp θ < 2 := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hθ'
  have hs := (summable_geometric_of_lt_one (r := Real.exp θ * (1 / 2))
    (by positivity) (by linarith)).mul_right (1 / 2)
  convert hs using 1
  funext j
  rw [geom_real, mul_comm θ, Real.exp_nat_mul, mul_pow, mul_assoc]

private theorem geom_zero_tilt_sum (j : ℕ) :
    Summable (fun l : ℕ => Real.exp ((fun _ : ℕ => (0 : ℝ)) j * (l : ℝ)) *
      (geom l).toReal) := by
  obtain ⟨a, ha, hs⟩ := geom_exp
  exact hs 0 ⟨by linarith, ha.le⟩

private theorem geom_zero_tilt :
    movingStepLaw geom (fun _ => 0) geom_zero_tilt_sum = fun _ => geom := by
  funext j
  exact tiltedStepLaw_zero geom (geom_zero_tilt_sum j)

private theorem geom_normalizer_pos (j m : ℕ) (hj : 0 < j) :
    0 < BGW.Probability.WeightedBridge.normalizer (stepWeights geom) j m := by
  classical
  let i₀ : Fin j := ⟨0, hj⟩
  let b : BGW.Probability.WeightedBridge.Bridge j m :=
    ⟨fun i => if i = i₀ then m else 0, by simp⟩
  apply bot_lt_iff_ne_bot.mpr
  change _ ≠ 0
  intro he
  have hz := (BGW.Probability.WeightedBridge.normalizer_eq_zero_iff _ _ _).mp he b
  have hp : 0 < BGW.Probability.WeightedBridge.weight (stepWeights geom) b := by
    unfold BGW.Probability.WeightedBridge.weight
    apply Finset.prod_pos
    intro i _
    exact ENNReal.toNNReal_pos (geom_ne_zero _) (PMF.apply_ne_top _ _)
  exact hp.ne' hz

private theorem geom_normalizer_diag (j : ℕ) :
    0 < BGW.Probability.WeightedBridge.normalizer (stepWeights geom) j j := by
  cases j with
  | zero => simp
  | succ j => exact geom_normalizer_pos _ _ j.succ_pos

private theorem geom_normalizer_pred (j : ℕ) :
    0 < BGW.Probability.WeightedBridge.normalizer (stepWeights geom) j (j - 1) := by
  cases j with
  | zero => simp
  | succ j => exact geom_normalizer_pos _ _ j.succ_pos

-- Index by the positive white endpoint K, with K = j + 1.
private def geomK (j : ℕ) : ℕ := j + 1
private def geomN (j : ℕ) : ℕ := geomK j + 1
private def geomSize (j : ℕ) : ℕ := 2 * geomK j + 1
private noncomputable def geomScale (j : ℕ) : ℝ := Real.sqrt (2 * (j : ℝ))
private noncomputable def geomDb (j : ℕ) : ℝ := geomScale (geomN j)
private noncomputable def geomDc (j : ℕ) : ℝ := geomScale (geomK j)
private noncomputable def geomWeights (_ : ℕ) (_ : VertexType) : ℕ → ℝ≥0 :=
  stepWeights geom

private theorem geomN_pos (j : ℕ) : 0 < geomN j := by simp [geomN]

private theorem geom_cell_pos (j : ℕ) :
    0 < twoCoordinateNormalizer (geomWeights j) (geomN j) (geomN j) (geomN j - 1) := by
  rw [twoCoordinateNormalizer_eq_mul]
  exact mul_pos (geom_normalizer_diag _) (geom_normalizer_pred _)

private theorem geom_bulkNorm : bulkNorm (Real.sqrt 2) = geomScale := by
  funext j
  simp [bulkNorm, geomScale, Real.sq_sqrt, mul_comm]

private theorem geomK_inf : Tendsto geomK atTop atTop := tendsto_add_atTop_nat 1

private theorem geomN_inf : Tendsto geomN atTop atTop :=
  (tendsto_add_atTop_nat 1).comp geomK_inf

private theorem geomScale_inf : Tendsto geomScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))

private theorem geom_K_ratio :
    Tendsto (fun j => (geomN j : ℝ) / (geomK j : ℝ)) atTop (𝓝 1) := by
  have h := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp geomK_inf)
  have h' := h.const_add (1 : ℝ)
  rw [add_zero] at h'
  apply h'.congr
  intro j
  have hj : (geomK j : ℝ) ≠ 0 := by positivity [show 0 < geomK j by simp [geomK]]
  dsimp [geomN]
  push_cast
  field_simp

private theorem geom_alpha :
    Tendsto (fun j => geomDb j / geomDc j) atTop (𝓝 1) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp geom_K_ratio
  rw [Real.sqrt_one] at h
  apply h.congr
  intro j
  change √((geomN j : ℝ) / geomK j) = √(2 * (geomN j : ℝ)) / √(2 * (geomK j : ℝ))
  rw [← Real.sqrt_div (by positivity)]
  have hj : (geomK j : ℝ) ≠ 0 := by positivity [show 0 < geomK j by simp [geomK]]
  congr 1
  field_simp

private theorem geomDb_div_N :
    Tendsto (fun j => geomDb j / (geomN j : ℝ)) atTop (𝓝 0) := by
  have hi := (tendsto_inv_atTop_zero.comp (geomScale_inf.comp geomN_inf)).const_mul (2 : ℝ)
  rw [mul_zero] at hi
  apply hi.congr
  intro j
  have hj : (geomN j : ℝ) ≠ 0 := by exact_mod_cast (geomN_pos j).ne'
  have hd : 0 < geomDb j := Real.sqrt_pos.mpr (by positivity)
  have hsq : geomDb j ^ 2 = 2 * (geomN j : ℝ) := Real.sq_sqrt (by positivity)
  change 2 * (geomDb j)⁻¹ = geomDb j / (geomN j : ℝ)
  field_simp
  nlinarith

private theorem geomDb_div_K :
    Tendsto (fun j => geomDb j / (geomK j : ℝ)) atTop (𝓝 0) := by
  have ht := geomDb_div_N.mul geom_K_ratio
  rw [zero_mul] at ht
  apply ht.congr
  intro j
  have hj : (geomN j : ℝ) ≠ 0 := by exact_mod_cast (geomN_pos j).ne'
  field_simp

example : Tendsto (fun j => (2 * (geomN j : ℝ)) / (2 * (geomSize j : ℝ)))
    atTop (𝓝 (1 / 2 : ℝ)) := by
  have hi := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp geomK_inf)
  have h := (hi.const_add 1).div ((hi.const_add 2)) (by norm_num : (2 : ℝ) + 0 ≠ 0)
  simp only [add_zero] at h
  apply h.congr
  intro j
  have hj : (geomK j : ℝ) ≠ 0 := by positivity [show 0 < geomK j by simp [geomK]]
  have hs : (0 : ℝ) < geomSize j := by exact_mod_cast (show 0 < geomSize j by simp [geomSize])
  change (1 + (geomK j : ℝ)⁻¹) / (2 + (geomK j : ℝ)⁻¹) = _
  have hd : (2 : ℝ) + (geomK j : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [geomSize, geomN, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  field_simp

private theorem geom_sigma_pos : 0 < Real.sqrt 2 := by positivity

private theorem geom_sigma_var : stepVariance geom = (Real.sqrt 2) ^ 2 := by
  rw [geom_var, Real.sq_sqrt (by norm_num)]

private theorem geomScale_eq (j : ℕ) :
    geomScale j = Real.sqrt 2 * Real.sqrt (j : ℝ) := by
  rw [geomScale, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

private theorem geom_sumMeasureZ (k : ℕ) (z : ℤ) :
    (sumMeasureZ geom k {z}).toReal =
      if z < 0 then 0 else
        (BGW.Probability.WeightedBridge.normalizer (stepWeights geom) k z.toNat : ℝ) := by
  have hm : Measurable (fun (ω : ℕ → ℕ) (i : Fin k) => ω i.val) :=
    JointBridgeLimitAux.measurable_prefix k
  rw [sumMeasureZ_eq_map_sum, ← natIidLaw_map_prefix,
    Measure.map_map (measurable_of_countable _) hm,
    Measure.map_apply ((measurable_of_countable _).comp hm) (measurableSet_singleton _)]
  have he : (fun (x : Fin k → ℕ) => ∑ i, (x i : ℤ)) ∘
        (fun (ω : ℕ → ℕ) (i : Fin k) => ω i.val) ⁻¹' {z} =
        {x | ((∑ i ∈ Finset.range k, x i : ℕ) : ℤ) = z} := by
    ext x
    simp [← Nat.cast_sum, Fin.sum_univ_eq_sum_range]
  rw [he, JointBridgeLimitAux.iid_prefix_sum]
  split_ifs <;> simp

private theorem geom_row_llt {δ T ε : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ,
      δ * (j : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ T * (j : ℝ) →
      ∀ z : ℤ, |geomScale j * (if z < 0 then 0 else
        (BGW.Probability.WeightedBridge.normalizer (stepWeights geom) k z.toNat : ℝ)) -
        normalDensity ((k : ℝ) / j) (((z : ℝ) - k) / geomScale j)| < ε := by
  have h : UniformTriangularGaussianLLT
      (movingStepLaw geom (fun _ => 0) geom_zero_tilt_sum) (Real.sqrt 2) :=
    triangularGaussianLLT geom (fun _ => 0) (geom_ne_zero 0) (geom_ne_zero 1)
      geom_exp tendsto_const_nhds geom_zero_tilt_sum geom_sigma_pos geom_sigma_var
  rw [geom_zero_tilt] at h
  filter_upwards [h hδ hδT (ε / Real.sqrt 2) (by positivity), eventually_ge_atTop 1]
    with j hj hj₁ k hk hk' z
  have he := hj k hk hk' z
  have hs : |Real.sqrt 2 * triangularLLTError (fun _ => geom) (Real.sqrt 2) j k z| < ε := by
    rw [abs_mul, abs_of_pos geom_sigma_pos]
    exact (mul_lt_mul_of_pos_left he geom_sigma_pos).trans_eq
      (mul_div_cancel₀ _ geom_sigma_pos.ne')
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hσ := geom_sigma_pos.ne'
  have hS : Real.sqrt (j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hjr).ne'
  simp only [triangularLLTError, geom_mean, mul_one] at hs
  have hd := normalDensity_mul_sq geom_sigma_pos ((k : ℝ) / j)
    (((z : ℝ) - k) / geomScale j)
  rw [show (Real.sqrt 2) ^ 2 * ((k : ℝ) / j) = (Real.sqrt 2) ^ 2 * k / j by ring,
    show Real.sqrt 2 * (((z : ℝ) - k) / geomScale j) =
      ((z : ℝ) - k) / Real.sqrt j by rw [geomScale_eq]; field_simp] at hd
  rw [hd, geom_sumMeasureZ, mul_sub, ← mul_assoc, ← geomScale_eq, mul_div_cancel₀ _ hσ] at hs
  exact hs

private theorem geom_llt_black :
    UniformRowNormalizerGaussianLLT (fun _ => geom) geomN
      (fun j => (geomN j : ℝ) / geomN j) geomDb := by
  intro δ ε hδ hε
  by_cases hd : δ ≤ 2
  · filter_upwards [geomN_inf.eventually (geom_row_llt hδ hd hε)] with j hj k hk hk' z
    have hn : (geomN j : ℝ) ≠ 0 := by exact_mod_cast (geomN_pos j).ne'
    simpa only [div_self hn, mul_one, geomDb] using hj k hk hk' z
  · exact Eventually.of_forall fun j k hk hk' z => by
      have hn : (0 : ℝ) < geomN j := by exact_mod_cast geomN_pos j
      exact False.elim (hd (le_of_mul_le_mul_right (hk.trans hk') hn))

-- Gaussian densities vary uniformly in the variance on a compact positive interval.
private theorem geom_density_uniform {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ d > 0, ∀ v ∈ Icc a 4, ∀ w ∈ Icc a 4, |v - w| < d → ∀ x : ℝ,
      |normalDensity v x - normalDensity w x| < ε := by
  let s := Real.sqrt (2 * Real.pi * a)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have ht : Tendsto (fun R : ℝ => Real.exp (-R / 8)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have h : Tendsto (fun R : ℝ => R / 8) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    rw [show (fun R : ℝ => -R / 8) = (fun R : ℝ => -(R / 8)) by
      funext R
      rw [neg_div]]
    exact tendsto_neg_atTop_atBot.comp h
  obtain ⟨R, hR, htail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 2 * s)))).exists
  let Q := Icc a (4 : ℝ) ×ˢ Icc (-R) R
  have hcont : ContinuousOn (fun p : ℝ × ℝ => normalDensity p.1 p.2) Q := by
    intro p hp
    have hv : 0 < p.1 := ha.trans_le hp.1.1
    have he := ((continuousAt_snd.pow 2).neg.div
      (continuousAt_const.mul continuousAt_fst) (by positivity : 2 * p.1 ≠ 0)).rexp
    exact (he.div ((continuousAt_const.mul continuousAt_fst).sqrt)
      (by positivity [Real.pi_pos] : Real.sqrt (2 * Real.pi * p.1) ≠ 0)).continuousWithinAt
  obtain ⟨d, hd, hc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨d, hd, fun v hv w hw hdist x => ?_⟩
  by_cases hx : |x| ≤ R
  · apply hc (v, x) ⟨hv, abs_le.mp hx⟩ (w, x) ⟨hw, abs_le.mp hx⟩
    simpa [Prod.dist_eq, Real.dist_eq] using hdist
  · have hsmall (u : ℝ) (hu : u ∈ Icc a 4) : |normalDensity u x| < ε / 2 := by
      have hu₀ := ha.trans_le hu.1
      have hs₁ : s ≤ Real.sqrt (2 * Real.pi * u) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu.1 (by positivity [Real.pi_pos]))
      have hx' : R ≤ x ^ 2 := by
        have hx₁ : 1 ≤ |x| := hR.trans (le_of_lt (lt_of_not_ge hx))
        nlinarith [abs_nonneg x, sq_abs x]
      have he : -x ^ 2 / (2 * u) ≤ -R / 8 := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * u)).2
        nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hu.2)]
      rw [normalDensity, abs_of_nonneg (by positivity)]
      apply (div_lt_iff₀ (by positivity)).2
      exact ((Real.exp_le_exp.mpr he).trans_lt htail).trans_le
        (mul_le_mul_of_nonneg_left hs₁ (half_pos hε).le)
    calc
      _ ≤ |normalDensity v x| + |normalDensity w x| := abs_sub _ _
      _ < ε := by linarith [hsmall v hv, hsmall w hw]

private theorem geom_llt_white :
    UniformRowNormalizerGaussianLLT (fun _ => geom) geomN
      (fun j => (geomN j : ℝ) / geomN j) geomDc := by
  intro δ ε hδ hε
  by_cases hd : δ ≤ 2
  · obtain ⟨d, hd₀, hclose⟩ := geom_density_uniform hδ (half_pos hε)
    have hsmall : Tendsto (fun j => 2 * (geomK j : ℝ)⁻¹) atTop (𝓝 (2 * 0)) :=
      (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp geomK_inf)).const_mul (2 : ℝ)
    rw [mul_zero] at hsmall
    have hrow := geom_row_llt (T := 4) hδ (hd.trans (by norm_num)) (half_pos hε)
    filter_upwards [geomK_inf.eventually hrow,
      hsmall.eventually (gt_mem_nhds hd₀)] with j hj hj' k hk hk' z
    have hK : (1 : ℝ) ≤ geomK j := by exact_mod_cast (show 1 ≤ geomK j by simp [geomK])
    have hK₀ : (0 : ℝ) < geomK j := by linarith
    have hN₀ : (0 : ℝ) < geomN j := by exact_mod_cast geomN_pos j
    have hN : (geomN j : ℝ) = (geomK j : ℝ) + 1 := by simp [geomN]
    have hl : δ * (geomK j : ℝ) ≤ k :=
      (mul_le_mul_of_nonneg_left (by linarith) hδ.le).trans hk
    have hu : (k : ℝ) ≤ 4 * (geomK j : ℝ) := by linarith
    have hdv : (k : ℝ) / geomK j - (k : ℝ) / geomN j =
        ((k : ℝ) / geomN j) / geomK j := by
      field_simp
      rw [hN]
      ring
    have hv : (k : ℝ) / geomK j ∈ Icc δ 4 :=
      ⟨(le_div_iff₀ hK₀).2 hl, (div_le_iff₀ hK₀).2 hu⟩
    have hw : (k : ℝ) / geomN j ∈ Icc δ 4 :=
      ⟨(le_div_iff₀ hN₀).2 hk, (div_le_iff₀ hN₀).2 (by linarith)⟩
    have hdist : |(k : ℝ) / geomK j - (k : ℝ) / geomN j| < d := by
      rw [hdv, abs_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_right ((div_le_iff₀ hN₀).2 hk') hK₀.le).trans_lt
        (by simpa only [div_eq_mul_inv] using hj')
    have hllt := hj k hl hu z
    have hdiff := hclose _ hv _ hw hdist (((z : ℝ) - k) / geomDc j)
    simp only [div_self hN₀.ne', mul_one, geomDc] at hdiff ⊢
    exact (abs_sub_le _ _ _).trans_lt
      (by simpa only [add_halves] using add_lt_add hllt hdiff)
  · exact Eventually.of_forall fun j k hk hk' z => by
      have hn : (0 : ℝ) < geomN j := by exact_mod_cast geomN_pos j
      exact False.elim (hd (le_of_mul_le_mul_right (hk.trans hk') hn))

private theorem geom_black_endpoint :
    Tendsto (fun j : ℕ => ((j : ℝ) -
      (j : ℝ) * stepMean (movingStepLaw geom (fun _ => 0) geom_zero_tilt_sum j)) /
      Real.sqrt (j : ℝ)) atTop (𝓝 0) := by
  rw [geom_zero_tilt]
  simp [geom_mean]

private theorem geom_white_endpoint :
    Tendsto (fun j => (((j - 1 : ℕ) : ℝ) -
      (j : ℝ) * stepMean (movingStepLaw geom (fun _ => 0) geom_zero_tilt_sum j)) /
      Real.sqrt (j : ℝ)) atTop (𝓝 0) := by
  have ht := (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).neg
  rw [neg_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [geom_zero_tilt]
  simp [geom_mean, Nat.cast_sub hj, div_eq_mul_inv]

private theorem geom_walk_black :
    Tendsto (fun j => (natIidLaw geom).map (movingWalkPath (geomN j) (geomDb j) (geomN j)))
      atTop (𝓝 (wienerD 1 1)) := by
  have ht := movingWalkLaw_tendsto geom (fun _ => 0) id geom_exp tendsto_const_nhds
    geom_zero_tilt_sum geom_sigma_pos geom_sigma_var geom_black_endpoint
  have hdrift : driftPath 0 = id := by
    funext f
    apply BGW.Skorokhod.ext
    intro t
    simp [driftPath, linearPath, ofContinuous, coe_mk]
  have hid : (wienerD 1 1).map id = wienerD 1 1 :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [geom_zero_tilt, geom_bulkNorm, zero_div, hdrift, hid] at ht
  exact ht.comp geomN_inf

private theorem geom_critical : BGW.StableTrees.IsCritical geom := by
  rw [BGW.StableTrees.IsCritical, ← ENNReal.ofReal_one, ← geom_firstMoment.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) geom_firstMoment.summable]
  congr 1
  funext j
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

private theorem geom_memLp : MemLp (fun j : ℕ => (j : ℝ)) 2 geom.toMeasure := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
  apply integrable_pmf_of_summable
  have hnorm (j : ℕ) : ‖(j : ℝ) ^ 2‖ = (j : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (j : ℝ))]
  simpa only [hnorm, mul_comm] using geom_secondMoment.summable

private theorem geom_stepLaw_sq :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂BGW.StableTrees.stepLaw geom = 2 := by
  have h3 : Summable (fun j : ℕ => (j : ℝ) ^ 3 * (geom j).toReal) := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one 3
      (r := (1 / 2 : ℝ)) (by norm_num)).mul_right (1 / 2)
    convert h using 1
    funext j
    rw [geom_real]
    ring
  have hc := integral_centeredRealLaw_sq geom h3
  change ∫ x, x ^ 2 ∂(centeredRealLaw geom : Measure ℝ) = stepVariance geom at hc
  change (∫ x, x ^ 2 ∂(geom.toMeasure.map (fun j : ℕ => (j : ℝ) - stepMean geom))) =
    stepVariance geom at hc
  rw [geom_var, geom_mean, integral_map (measurable_of_countable _).aemeasurable
    (measurable_id'.pow_const 2).aestronglyMeasurable] at hc
  change (∫ z : ℤ, (z : ℝ) ^ 2 ∂(geom.toMeasure.map (fun j : ℕ => (j : ℤ) - 1))) = 2
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one] using hc

private theorem geom_centered_iid :
    (natIidLaw geom : Measure (ℕ → ℕ)).map
      (fun (ω : ℕ → ℕ) (i : ℕ) => (ω i : ℝ) - 1) =
      (iidLaw (BGW.StableTrees.realOffspringStepLaw geom) : Measure (ℕ → ℝ)) := by
  have he : (BGW.StableTrees.realOffspringStepLaw geom : Measure ℝ) =
      geom.toMeasure.map (fun j : ℕ => (j : ℝ) - 1) := by
    change Measure.map (fun z : ℤ => (z : ℝ))
      (geom.toMeasure.map (fun j : ℕ => (j : ℤ) - 1)) = _
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    funext j
    simp
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => geom.toMeasure)
    (f := fun _ (j : ℕ) => (j : ℝ) - 1) (fun _ => measurable_of_countable _) |>.trans
      (by simp only [coe_iidLaw, he])

private theorem geom_measurable_mul {T : ℝ} (c : ℝ) : Measurable (mulPath (T := T) c) :=
  D.measurable_postcomp ⟨fun x => c * x, continuous_const.mul continuous_id⟩

private theorem geom_mul_limit {T : ℝ} (hT : 0 ≤ T)
    {P : ℕ → ProbabilityMeasure (D T ℝ)} {Q : ProbabilityMeasure (D T ℝ)} {c : ℕ → ℝ}
    (hPQ : Tendsto P atTop (𝓝 Q)) (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun j => (P j).map (mulPath (c j))) atTop (𝓝 Q) := by
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hPQ
  let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have ht := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto V
    (g := fun j ω => mulPath (c j) (X j ω)) (f := Y)
    (fun j => (geom_measurable_mul (c j)).comp (hXm j)) hYm (by
      filter_upwards [hXY] with ω hω
      exact tendsto_mulPath_one hT hω hc)
  have hleft (j : ℕ) : V.map (fun ω => mulPath (c j) (X j ω)) = (P j).map (mulPath (c j)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [← hXlaw j, Measure.map_map (geom_measurable_mul (c j)) (hXm j)]
    rfl
  have hright : V.map Y = Q := ProbabilityMeasure.toMeasure_injective (by
    rw [ProbabilityMeasure.toMeasure_map, ← hYlaw]
    rfl)
  simpa only [hleft, hright] using ht

private theorem geom_wiener_rescale (T : ℝ) :
    (wienerD (NNReal.sqrt 2) T).map (mulPath (Real.sqrt 2)⁻¹) = wienerD 1 T := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, coe_wienerD, coe_wienerD]
  unfold wienerPathLaw
  have hm (c : ℝ) : Measurable (fun ω : ℝ≥0 → ℝ => c • brownianPath T ω) :=
    by fun_prop
  change Measure.map _ (Measure.map ofContinuous (Measure.map _ _)) =
    Measure.map ofContinuous (Measure.map _ _)
  rw [Measure.map_map BGW.Skorokhod.measurable_ofContinuous (hm _),
    Measure.map_map (geom_measurable_mul _) (BGW.Skorokhod.measurable_ofContinuous.comp (hm _)),
    Measure.map_map BGW.Skorokhod.measurable_ofContinuous (hm _)]
  congr 1
  funext ω
  apply BGW.Skorokhod.ext
  intro t
  have hσ := geom_sigma_pos.ne'
  change (Real.sqrt 2)⁻¹ * (((NNReal.sqrt 2 : ℝ≥0) : ℝ) * brownianPath T ω t) =
    ((1 : ℝ≥0) : ℝ) * brownianPath T ω t
  rw [Real.coe_sqrt, NNReal.coe_ofNat, NNReal.coe_one, ← mul_assoc, inv_mul_cancel₀ hσ]

private theorem geom_walk_white :
    Tendsto (fun j => (natIidLaw geom).map
      (fun ω => realStepPath 2 (geomN j) (geomDc j) (fun i => (ω i : ℝ) - stepMean geom)))
      atTop (𝓝 (wienerD 1 2)) := by
  have hne : geom 1 ≠ 1 := by rw [geom_apply]; norm_num
  have ht := BGW.StableTrees.tendsto_stepPathLaw_wienerD_of_finiteVariance
    geom_critical hne geom_memLp (show (0 : ℝ) < 2 by norm_num)
  simp only [geom_stepLaw_sq, div_self geom_sigma_pos.ne', one_mul] at ht
  have hf : Continuous (mulPath (T := 2) (Real.sqrt 2)⁻¹) :=
    D.continuous_postcomp ⟨fun x => (Real.sqrt 2)⁻¹ * x, continuous_const.mul continuous_id⟩
  have ht' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (ht.comp geomN_inf) hf
  rw [geom_wiener_rescale] at ht'
  have h := geom_mul_limit (show (0 : ℝ) ≤ 2 by norm_num) ht' geom_alpha
  apply h.congr
  intro j
  apply ProbabilityMeasure.toMeasure_injective
  let ctr (ω : ℕ → ℕ) (i : ℕ) : ℝ := (ω i : ℝ) - 1
  have hctr : Measurable ctr := Measurable.of_eval fun i =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ) - 1)).comp (measurable_pi_apply i)
  simp only [ProbabilityMeasure.toMeasure_map, Function.comp_apply,
    BGW.StableTrees.coe_stepPathLaw, geom_mean]
  rw [← geom_centered_iid, Measure.map_map (measurable_realStepPath _ _ _) hctr,
    Measure.map_map hf.measurable ((measurable_realStepPath _ _ _).comp hctr),
    Measure.map_map (geom_measurable_mul _) (hf.measurable.comp
      ((measurable_realStepPath _ _ _).comp hctr))]
  congr 1
  funext ω
  apply BGW.Skorokhod.ext
  intro t
  have hn : (0 : ℝ) < geomN j := by exact_mod_cast geomN_pos j
  have hk : (0 : ℝ) < geomK j := by exact_mod_cast (show 0 < geomK j by simp [geomK])
  have hs := (Real.sqrt_pos.mpr hn).ne'
  have hc : geomDc j ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hb : geomDb j = Real.sqrt 2 * Real.sqrt (geomN j : ℝ) := geomScale_eq _
  simp only [Function.comp_apply, mulPath, coe_mk, realStepPath_apply]
  rw [hb]
  field_simp [geom_sigma_pos.ne']
  ring

private theorem geom_black_terminal {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ j in atTop,
      (movingBridgeLaw geom (fun _ => geomN j) (fun _ => geomDb j) (geomN j)
        (geom_normalizer_diag _) : Measure (D 1 ℝ))
        (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  obtain ⟨δ, hδ, h⟩ := movingBridge_terminalWindow geom (fun _ => 0) id
    (geom_ne_zero 0) (geom_ne_zero 1) geom_exp tendsto_const_nhds geom_zero_tilt_sum
    geom_sigma_pos geom_sigma_var geom_black_endpoint geom_normalizer_diag hε hη
  rw [geom_bulkNorm] at h
  exact ⟨δ, hδ, geomN_inf.eventually h⟩

private theorem geom_white_terminal {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ j in atTop,
      (movingBridgeLaw geom (fun _ => geomN j - 1) (fun _ => geomDc j) (geomN j)
        (geom_normalizer_pred _) : Measure (D 1 ℝ))
        (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  obtain ⟨δ, hδ, h⟩ := movingBridge_terminalWindow geom (fun _ => 0) (fun j => j - 1)
    (geom_ne_zero 0) (geom_ne_zero 1) geom_exp tendsto_const_nhds geom_zero_tilt_sum
    geom_sigma_pos geom_sigma_var geom_white_endpoint geom_normalizer_pred (half_pos hε) hη
  rw [geom_bulkNorm] at h
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [geomN_inf.eventually h,
    geom_alpha.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with j hj hj'
  have hn : (0 : ℝ) < geomN j := by exact_mod_cast geomN_pos j
  have hk : (0 : ℝ) < geomK j := by exact_mod_cast (show 0 < geomK j by simp [geomK])
  have hb : geomDb j ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hmap := movingBridgeLaw_map_mulPath geom (fun j => j - 1) geomScale
    (fun _ => geomDc j) (geom_normalizer_pred (geomN j)) hb
  change ((movingBridgeLaw geom (fun j => j - 1) geomScale (geomN j)
      (geom_normalizer_pred _)).map (mulPath (geomDb j / geomDc j))) = _ at hmap
  change (movingBridgeLaw geom (fun j => j - 1) (fun _ => geomDc j) (geomN j)
    (geom_normalizer_pred _) : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η
  rw [← hmap, ProbabilityMeasure.toMeasure_map, Measure.map_apply (geom_measurable_mul _)
    (measurableSet_windowExceed (by linarith [hδ.2]) (by linarith [hδ.1]))]
  refine (measure_mono ?_).trans_lt hj
  intro f hf
  obtain ⟨t, ht, hex⟩ := hf
  refine ⟨t, ht, lt_of_not_ge (fun hh => ?_)⟩
  change ε < |(geomDb j / geomDc j) * f t| at hex
  have hratio : 0 ≤ geomDb j / geomDc j := by
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg hratio] at hex
  have hbnd := mul_le_mul hj'.le hh (abs_nonneg (f t)) (by norm_num : (0 : ℝ) ≤ 2)
  linarith

private theorem geomDb_pos (j : ℕ) : 0 < geomDb j := by
  have hn : (0 : ℝ) < geomN j := by exact_mod_cast geomN_pos j
  exact Real.sqrt_pos.mpr (by positivity)

private theorem geom_mesh :
    Tendsto (fun j => (geomN j : ℝ) / ((geomN j : ℝ) * geomDb j)) atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp (geomScale_inf.comp geomN_inf)).congr
  intro j
  have hn : (geomN j : ℝ) ≠ 0 := by exact_mod_cast (geomN_pos j).ne'
  have hd := (geomDb_pos j).ne'
  change (geomDb j)⁻¹ = _
  field_simp

private theorem geom_recombination :
    Tendsto (fun j => (geomN j : ℝ) * geomDb j / ((geomN j : ℝ) * geomDc j))
      atTop (𝓝 1) := by
  apply geom_alpha.congr
  intro j
  have hn : (geomN j : ℝ) ≠ 0 := by exact_mod_cast (geomN_pos j).ne'
  exact (mul_div_mul_left _ _ hn).symm

private theorem geom_joint_walk :
    Tendsto (jointWalkLaw (fun _ => geom) (fun _ => geom) geomN geomN geomDb geomDc)
      atTop (𝓝 (((wienerD 1 1).prod (wienerD 1 1)).map (fun p => pairedPath p.1 p.2))) := by
  apply jointWalkLaw_tendsto (K := geomK) _ _ _ _ _ _
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall geomDb_pos)
    (geomScale_inf.comp geomK_inf) geomDb_div_N
  · exact Eventually.of_forall fun j => by
      have hn : (geomN j : ℝ) ≠ 0 := by exact_mod_cast (geomN_pos j).ne'
      change stepMean geom = (geomN j : ℝ) / geomN j
      rw [geom_mean, div_self hn]
  · exact Eventually.of_forall fun j => by
      rw [geom_var]
      exact Real.sq_sqrt (by positivity)
  · exact geom_walk_black
  · exact geom_walk_white

private theorem geom_joint_bridge :
    Tendsto (fun j => jointBridgeLaw geomWeights geomN geomN geomDb geomDc j
      (geomN_pos j) (geom_cell_pos j)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  have hw (j : ℕ) : geomWeights j .even = stepWeights geom ∧
      geomWeights j .odd = stepWeights geom := ⟨rfl, rfl⟩
  have hA := Eventually.of_forall (f := atTop) geomN_pos
  have hDb := Eventually.of_forall (f := atTop) geomDb_pos
  have hDc := geomScale_inf.comp geomK_inf
  have hterm {ε η : ℝ} :=
    jointBridgeLaw_terminalWindow (fun _ => geom) (fun _ => geom) geomWeights
      geomN geomN geomDb geomDc geomN_pos geom_cell_pos hw hA hDb hDc geomDb_div_N
      geom_black_terminal geom_white_terminal (ε := ε) (η := η)
  apply jointBridgeLaw_tendsto (fun _ => geom) (fun _ => geom) geomWeights
    geomN geomN geomDb geomDc geomN_pos geom_cell_pos hw geomN_inf hA hDb hDc geomDb_div_N
    geom_mesh geom_joint_walk geom_llt_black geom_llt_white
  · intro ε η hε hη
    obtain ⟨δ, hδ, h⟩ := hterm hε hη
    exact ⟨δ, hδ, h.mono fun _ hj => hj.1⟩
  · intro ε η hε hη
    obtain ⟨δ, hδ, h⟩ := hterm hε hη
    exact ⟨δ, hδ, h.mono fun _ hj => hj.2⟩

example : Tendsto (fun j => ordinaryResidualLaw geomWeights geomN geomN geomDc j
    (geomN_pos j) (geom_cell_pos j)) atTop
    (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath 1))) :=
  ordinaryResidualLaw_tendsto geomWeights geomN geomN geomDb geomDc 1
    geomN_pos geom_cell_pos geom_joint_bridge geom_recombination

example : Tendsto (fun j => (ordinaryResidualLaw geomWeights geomN geomN geomDc j
    (geomN_pos j) (geom_cell_pos j)).map (mulPath (Real.sqrt 2)⁻¹))
    atTop (𝓝 (bridgeD 1)) := by
  have h := ordinaryResidualLaw_normalized_tendsto geomWeights geomN geomN geomDb geomDc 1
    geomN_pos geom_cell_pos geom_joint_bridge geom_recombination
  norm_num at h
  exact h

example : Tendsto (fun j => ordinaryResidualClockLaw geomWeights geomN geomN geomK geomDc j
    (geomN_pos j) (geom_cell_pos j)) atTop
    (𝓝 ((((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath 1)).prod
      (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ))) :=
  ordinaryJointClock_tendsto geomWeights geomN geomN geomK geomDb geomDc 1 geomN_pos geom_cell_pos
    (Eventually.of_forall fun _ => rfl) geomK_inf (Eventually.of_forall geomDb_pos)
    geomDb_div_K geom_joint_bridge geom_recombination

end GeometricFixture

end BGW.Multitype.TwoType
