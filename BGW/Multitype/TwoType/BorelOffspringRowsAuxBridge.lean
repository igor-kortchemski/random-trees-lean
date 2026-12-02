/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRows
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxLLT
import BGW.Multitype.TwoType.JointBridgeLimit
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussian
import BGW.StableTrees.StableProcessLimits
import BGW.Skorokhod.PathWindowInf
import BGW.Probability.SkorokhodRepresentation

/-!
Private joint-bridge inputs for moving [FerayKortchemski2018] rows. The exponential-tilt
description supplies
uniform local limits and scalar bridge controls after arbitrary fixed count shifts.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.Skorokhod BGW.ContinuumTrees.BrownianD
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open scoped ENNReal NNReal Topology BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization


private noncomputable def rowTiltA (p q : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (Real.exp ((q : ℝ) - p))

private noncomputable def rowTiltB (p q : ℝ≥0) : ℝ≥0 := Real.toNNReal (tilt p / tilt q)

private theorem rowTiltA_pos (p q : ℝ≥0) : 0 < rowTiltA p q := by
  exact Real.toNNReal_pos.mpr (Real.exp_pos _)

private theorem rowTiltB_pos {p q : ℝ≥0} (hp : 0 < p) (hq : 0 < q) : 0 < rowTiltB p q := by
  exact Real.toNNReal_pos.mpr (div_pos (tilt_pos hp) (tilt_pos hq))

private theorem row_eq_tilt (p q : ℝ≥0) (hp0 : 0 < p) (hq0 : 0 < q) :
    row p = _root_.BGW.Probability.WeightedBridge.tilt (row q) (rowTiltA p q) (rowTiltB p q) := by
  funext k
  apply NNReal.coe_injective
  simp only [_root_.BGW.Probability.WeightedBridge.tilt, coe_row, NNReal.coe_mul, NNReal.coe_pow,
    rowTiltA, rowTiltB,
    Real.coe_toNNReal _ (Real.exp_nonneg _),
    Real.coe_toNNReal _ (div_nonneg (tilt_pos hp0).le (tilt_pos hq0).le)]
  rw [div_pow, Real.exp_sub, Real.exp_neg]
  unfold tilt
  field_simp [(tilt_pos hq0).ne', Real.exp_ne_zero]
  ring
  have he : Real.exp (q : ℝ) * Real.exp (-(q : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    ↑p ^ k * (Real.exp ↑p)⁻¹ ^ k = ↑p ^ k * (Real.exp ↑p)⁻¹ ^ k *
        (Real.exp ↑q * Real.exp (-↑q)) := by rw [he, mul_one]
    _ = ↑p ^ k * Real.exp ↑q * Real.exp (-↑p) ^ k * Real.exp (-↑q) := by
      rw [Real.exp_neg]
      ring_nf
      simp only [Real.exp_neg]
      ac_rfl

private theorem stepWeights_row (p : ℝ≥0) (hp : p < 1) : stepWeights (rowPMF p) = row p := by
  funext k
  simp [stepWeights, rowPMF_apply p hp]

private theorem movingBridgeLaw_row_tilt (p q : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (P : ℕ) (B : ℕ → ℝ) (n : ℕ)
    (hpp : 0 < normalizer (stepWeights (rowPMF p)) n P)
    (hqp : 0 < normalizer (stepWeights (rowPMF q)) n P) :
    movingBridgeLaw (rowPMF p) (fun _ => P) B n hpp =
      movingBridgeLaw (rowPMF q) (fun _ => P) B n hqp := by
  have ha := rowTiltA_pos p q
  have hb := rowTiltB_pos hp0 hq0
  have hw : stepWeights (rowPMF p) = _root_.BGW.Probability.WeightedBridge.tilt
      (stepWeights (rowPMF q))
      (rowTiltA p q) (rowTiltB p q) := by
    rw [stepWeights_row p hp1, stepWeights_row q hq1, row_eq_tilt p q hp0 hq0]
  have hlaw := _root_.BGW.Probability.WeightedBridge.law_tilt
    (stepWeights (rowPMF q)) ha hb n P hqp
  have hpp' : 0 < normalizer
      (_root_.BGW.Probability.WeightedBridge.tilt (stepWeights (rowPMF q))
        (rowTiltA p q) (rowTiltB p q)) n P := by
    rw [← hw]
    exact hpp
  have hlaw0 : law (stepWeights (rowPMF p)) n P hpp = law
      (_root_.BGW.Probability.WeightedBridge.tilt (stepWeights (rowPMF q))
        (rowTiltA p q) (rowTiltB p q)) n P hpp' := by
    congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [movingBridgeLaw, hlaw0.trans hlaw]

private theorem tiltedStepLaw_congr_angle (μ : PMF ℕ) {x y : ℝ} (h : x = y)
    (hx : Summable (fun k : ℕ => Real.exp (x * (k : ℝ)) * (μ k).toReal))
    (hy : Summable (fun k : ℕ => Real.exp (y * (k : ℝ)) * (μ k).toReal)) :
    tiltedStepLaw μ x hx = tiltedStepLaw μ y hy := by
  subst y
  rfl

private theorem movingBridgeLaw_congr_endpoint (μ : PMF ℕ) {m m' : ℕ → ℕ}
    {n : ℕ} (h : m n = m' n) (B : ℕ → ℝ)
    (hp : 0 < normalizer (stepWeights μ) n (m n))
    (hp' : 0 < normalizer (stepWeights μ) n (m' n)) :
    movingBridgeLaw μ m B n hp = movingBridgeLaw μ m' B n hp' := by
  let G : {x : ℕ // 0 < normalizer (stepWeights μ) n x} → ProbabilityMeasure
      (BGW.Skorokhod.D 1 ℝ) := fun a =>
    movingBridgeLaw μ (fun _ => a.1) B n a.2
  have hs : (⟨m n, hp⟩ : {x : ℕ // 0 < normalizer (stepWeights μ) n x}) = ⟨m' n, hp'⟩ :=
    Subtype.ext h
  unfold movingBridgeLaw
  simpa only [G, movingBridgeLaw] using congrArg G hs

private theorem tendsto_floor_mean_endpoint (μ : PMF ℕ) (hmean : 0 ≤ stepMean μ) :
    Tendsto (fun n : ℕ => (((⌊(n : ℝ) * stepMean μ⌋₊ : ℕ) : ℝ) -
      (n : ℝ) * stepMean μ) / Real.sqrt n) atTop (𝓝 0) := by
  let F : ℕ → ℝ := fun n => (((⌊(n : ℝ) * stepMean μ⌋₊ : ℕ) : ℝ) -
    (n : ℝ) * stepMean μ) / Real.sqrt n
  have hinv : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hbound (n : ℕ) : |F n| ≤ 1 / Real.sqrt n := by
    have hx : 0 ≤ (n : ℝ) * stepMean μ := mul_nonneg (Nat.cast_nonneg _) hmean
    have hl := Nat.floor_le hx
    have hu := Nat.lt_floor_add_one ((n : ℝ) * stepMean μ)
    have ha : |((⌊(n : ℝ) * stepMean μ⌋₊ : ℕ) : ℝ) -
      (n : ℝ) * stepMean μ| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    dsimp [F]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right ha (Real.sqrt_nonneg _)
  have habs : Tendsto (fun n => |F n|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound hinv
  simpa only [F] using (tendsto_zero_iff_abs_tendsto_zero F).2 habs

private theorem row_sumMeasureZ_if (p : ℝ≥0) (hp : p < 1) (n : ℕ) (z : ℤ) :
    (sumMeasureZ (rowPMF p) n {z}).toReal = if z < 0 then 0 else
      (normalizer (row p) n z.toNat : ℝ) := by
  by_cases hz : z < 0
  · simp only [hz, ite_eq_left]
    rw [sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)]
    have hempty : (fun (x : Fin n → ℕ) => ∑ i, (x i : ℤ)) ⁻¹' {z} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h
      have hnonneg : 0 ≤ ∑ i, (x i : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
      omega
    rw [hempty]
    simp
  · rw [ite_eq_right hz, show z = (z.toNat : ℤ) by omega, sumMeasureZ_row_atom p hp]
    simp only [Int.toNat_natCast]

private theorem normalDensity_uniform {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ d > 0, ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, |v - w| < d → ∀ x : ℝ,
      |normalDensity v x - normalDensity w x| < ε := by
  have hb : 0 < b := ha.trans_le hab
  let s := Real.sqrt (2 * Real.pi * a)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have ht : Tendsto (fun R : ℝ => Real.exp (-R / (8 * b))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have h : Tendsto (fun R : ℝ => R / (8 * b)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    rw [show (fun R : ℝ => -R / (8 * b)) = (fun R : ℝ => -(R / (8 * b))) by
      funext R
      rw [neg_div]]
    exact tendsto_neg_atTop_atBot.comp h
  obtain ⟨R, hR, htail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 2 * s)))).exists
  let Q := Icc a b ×ˢ Icc (-R) R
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
  · have hsmall (u : ℝ) (hu : u ∈ Icc a b) : |normalDensity u x| < ε / 2 := by
      have hu₀ := ha.trans_le hu.1
      have hs₁ : s ≤ Real.sqrt (2 * Real.pi * u) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu.1 (by positivity [Real.pi_pos]))
      have hx' : R ≤ x ^ 2 := by
        have hx₁ : 1 ≤ |x| := hR.trans (le_of_lt (lt_of_not_ge hx))
        nlinarith [abs_nonneg x, sq_abs x]
      have he : -x ^ 2 / (2 * u) ≤ -R / (8 * b) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hu.2),
          mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hab)]
      rw [normalDensity, abs_of_nonneg (by positivity)]
      apply (div_lt_iff₀ (by positivity)).2
      exact ((Real.exp_le_exp.mpr he).trans_lt htail).trans_le
        (mul_le_mul_of_nonneg_left hs₁ (half_pos hε).le)
    calc
      _ ≤ |normalDensity v x| + |normalDensity w x| := abs_sub _ _
      _ < ε := by linarith [hsmall v hv, hsmall w hw]

private theorem scaled_row_error (p : ℝ≥0) (hp : p < 1) {σ D s : ℝ}
    (hσ : 0 < σ) (J k : ℕ) (z : ℤ) (hJ : 0 < J) (hD : D = s * σ * Real.sqrt J) :
    (D / Real.sqrt J) * triangularLLTError (fun _ => rowPMF p) σ J k z =
      D * (if z < 0 then 0 else (normalizer (row p) k z.toNat : ℝ)) -
        s * normalDensity ((k : ℝ) / J)
          (((z : ℝ) - k * stepMean (rowPMF p)) / (σ * Real.sqrt J)) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsqrt : Real.sqrt (J : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hJr).ne'
  let x := ((z : ℝ) - k * stepMean (rowPMF p)) / (σ * Real.sqrt J)
  have hd := normalDensity_mul_sq hσ ((k : ℝ) / J) x
  have hσx : σ * x = ((z : ℝ) - k * stepMean (rowPMF p)) / Real.sqrt J := by
    dsimp [x]
    field_simp
  rw [hσx] at hd
  rw [show σ ^ 2 * ((k : ℝ) / J) = σ ^ 2 * (k : ℝ) / J by ring] at hd
  simp only [triangularLLTError, row_sumMeasureZ_if p hp, hD]
  rw [mul_sub, hd]
  dsimp [x] at *
  field_simp

private theorem scaled_density_mem {δ s t v : ℝ} (hδ : 0 < δ) (ht0 : 0 < t)
    (hse : 3 / 4 < s ∧ s < 5 / 4) (hte : 3 / 4 < t ∧ t < 5 / 4)
    (hv4 : δ / 4 ≤ v) (hv8 : v ≤ 8) : s ^ 2 * v * t ∈ Set.Icc (δ / 256) 16 := by
  have hs2 : (3 / 4 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith only [hse.1, hse.2]
  have hs2U : s ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith only [hse.1, hse.2]
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) < δ / 4).le.trans hv4
  constructor
  · calc
      δ / 256 ≤ 27 * δ / 256 := by nlinarith only [hδ.le]
      _ = (3 / 4 : ℝ) ^ 2 * (δ / 4) * (3 / 4) := by ring
      _ ≤ (3 / 4 : ℝ) ^ 2 * v * (3 / 4) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 3 / 4)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ((3 / 4 : ℝ)))
        exact hv4
      _ ≤ s ^ 2 * v * (3 / 4) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 3 / 4)
        apply mul_le_mul_of_nonneg_right _ hv0
        exact hs2
      _ ≤ s ^ 2 * v * t := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg s) hv0)
        exact hte.1.le
  · calc
      s ^ 2 * v * t ≤ (5 / 4 : ℝ) ^ 2 * v * t := by
        apply mul_le_mul_of_nonneg_right _ ht0.le
        apply mul_le_mul_of_nonneg_right _ hv0
        exact hs2U
      _ ≤ (5 / 4 : ℝ) ^ 2 * 8 * t := by
        apply mul_le_mul_of_nonneg_right _ ht0.le
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ((5 / 4 : ℝ)))
        exact hv8
      _ ≤ (5 / 4 : ℝ) ^ 2 * 8 * (5 / 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hte.2.le
      _ ≤ 16 := by norm_num

private theorem scaled_factor_abs_lt_twenty {s t η : ℝ} (hη : 0 < η)
    (hsn : |s - 1| < η) (htn : |t - 1| < η) (hse : 3 / 4 < s ∧ s < 5 / 4) :
    |s ^ 2 * t - 1| < 20 * η := by
  have hst : s ^ 2 * |t - 1| < 2 * η := by
    calc
      s ^ 2 * |t - 1| ≤ 2 * |t - 1| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        nlinarith
      _ < 2 * η := mul_lt_mul_of_pos_left htn (by norm_num)
  have hss : |s - 1| * |s + 1| < 3 * η := by
    have hs1b : |s + 1| ≤ 9 / 4 := by
      rw [abs_of_pos (by linarith)]
      linarith [hse.2]
    calc
      |s - 1| * |s + 1| ≤ |s - 1| * (9 / 4) :=
        mul_le_mul_of_nonneg_left hs1b (abs_nonneg _)
      _ < η * (9 / 4) := mul_lt_mul_of_pos_right hsn (by norm_num)
      _ ≤ 3 * η := by nlinarith [hη]
  calc
    |s ^ 2 * t - 1| = |s ^ 2 * (t - 1) + (s - 1) * (s+ 1)| := by
      congr 1
      ring
    _ ≤ |s ^ 2 * (t - 1)| + |(s - 1) * (s + 1)| := abs_add_le _ _
    _ = s ^ 2 * |t - 1| + |s - 1| * |s + 1| := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg s)]
    _ < 2 * η + 3 * η := add_lt_add hst hss
    _ = 5 * η := by ring
    _ < 20 * η := by nlinarith [hη]

private theorem row_uniformLLT (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : Tendsto p atTop (𝓝 q)) (L J : ℕ → ℕ) (M D : ℕ → ℝ)
    (hM : ∀ n, stepMean (rowPMF (p n)) = M n)
    (hL : Tendsto L atTop atTop) (hJ : Tendsto J atTop atTop)
    (hJL : Tendsto (fun n => (J n : ℝ) / L n) atTop (𝓝 1))
    (σ : ℝ) (hσ : 0 < σ) (hvar : stepVariance (rowPMF q) = σ ^ 2)
    (hs : Tendsto (fun n => D n / (σ * Real.sqrt (J n))) atTop (𝓝 1))
    (hD : ∀ n, D n = (D n / (σ * Real.sqrt (J n))) * σ * Real.sqrt (J n)) :
    UniformRowNormalizerGaussianLLT (fun n => rowPMF (p n)) L M D := by
  intro δ ε hδ hε
  by_cases hδ2 : δ ≤ 2
  · let s : ℕ → ℝ := fun n => D n / (σ * Real.sqrt (J n))
    let t : ℕ → ℝ := fun n => (J n : ℝ) / L n
    have hs1 : Tendsto s atTop (𝓝 1) := hs
    have ht1 : Tendsto t atTop (𝓝 1) := hJL
    obtain ⟨d, hd, hclose⟩ := normalDensity_uniform (a := δ / 256) (b := 16)
      (by positivity) (by linarith) (show 0 < ε / 4 by positivity)
    let η := min (1 / 4 : ℝ) (d / 400)
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη4 : η ≤ 1 / 4 := min_le_left _ _
    have hηd : 400 * η ≤ d := by
      have := min_le_right (1 / 4 : ℝ) (d / 400)
      dsimp [η]
      linarith
    have hbase := gaussianLLT_sizes q hq0 hq1 p hp0 hp1 hp J hJ hσ hvar
      (show 0 < δ / 2 by positivity) (show δ / 2 ≤ 4 by linarith)
      (show 0 < ε / (6 * (σ + 1)) by positivity)
    filter_upwards [hbase, hs1.eventually (Metric.ball_mem_nhds 1 hη),
      ht1.eventually (Metric.ball_mem_nhds 1 hη), hL.eventually_gt_atTop 0,
      hJ.eventually_gt_atTop 0,
      hs1.eventually (Metric.ball_mem_nhds 1 (show 0 < 1 / 4 by norm_num)),
      ht1.eventually (Metric.ball_mem_nhds 1 (show 0 < 1 / 4 by norm_num))]
      with n hn hsη htη hLn hJn hs4 ht4
    intro k hk hk' z
    have hJr : (0 : ℝ) < J n := by exact_mod_cast hJn
    have hLr : (0 : ℝ) < L n := by exact_mod_cast hLn
    have hsn : |s n - 1| < η := by simpa [s, Real.dist_eq] using hsη
    have htn : |t n - 1| < η := by simpa [t, Real.dist_eq] using htη
    have hsn4 : |s n - 1| < 1 / 4 := by simpa [s, Real.dist_eq] using hs4
    have htn4 : |t n - 1| < 1 / 4 := by simpa [t, Real.dist_eq] using ht4
    have hs0 : 0 < s n := by have := (abs_lt.mp hsn4).1; linarith
    have ht0 : 0 < t n := by have := (abs_lt.mp htn4).1; linarith
    have hLJ : (3 / 4 : ℝ) < (J n : ℝ) / L n ∧ (J n : ℝ) / L n < 5 / 4 := by
      change (3 / 4 : ℝ) < t n ∧ t n < 5 / 4
      constructor <;> linarith [abs_lt.mp htn4]
    have hkJ0 : δ / 2 * (J n : ℝ) ≤ k := by
      have hlow : (3 / 4 : ℝ) * L n ≤ J n := (le_div_iff₀ hLr).mp hLJ.1.le
      have hhigh : (J n : ℝ) ≤ (5 / 4 : ℝ) * L n := (div_le_iff₀ hLr).mp hLJ.2.le
      have hhigh2 : (J n : ℝ) ≤ 2 * L n := by nlinarith
      calc
        δ / 2 * (J n : ℝ) ≤ δ / 2 * (2 * L n) :=
          mul_le_mul_of_nonneg_left hhigh2 (by positivity)
        _ = δ * (L n : ℝ) := by ring
        _ ≤ k := hk
    have hkJ1 : (k : ℝ) ≤ 4 * J n := by
      have hlow : (3 / 4 : ℝ) * L n ≤ J n := (le_div_iff₀ hLr).mp hLJ.1.le
      have hhigh : (J n : ℝ) ≤ (5 / 4 : ℝ) * L n := (div_le_iff₀ hLr).mp hLJ.2.le
      calc
        (k : ℝ) ≤ 2 * L n := hk'
        _ ≤ 4 * J n := by nlinarith
    have he := hn k hkJ0 hkJ1 z
    let v := (k : ℝ) / J n
    let w := s n ^ 2 * v * t n
    have hv : v ∈ Icc (δ / 256) 16 := by
      constructor
      · dsimp [v]
        apply (le_div_iff₀ hJr).2
        nlinarith
      · dsimp [v]
        apply (div_le_iff₀ hJr).2
        nlinarith
    have hse : 3 / 4 < s n ∧ s n < 5 / 4 := by constructor <;> linarith [abs_lt.mp hsn4]
    have hte : 3 / 4 < t n ∧ t n < 5 / 4 := by constructor <;> linarith [abs_lt.mp htn4]
    have hv4 : δ / 4 ≤ v := by
      dsimp [v]
      apply (le_div_iff₀ hJr).2
      nlinarith
    have hv8 : v ≤ 8 := by
      dsimp [v]
      apply (div_le_iff₀ hJr).2
      nlinarith
    have hw : w ∈ Icc (δ / 256) 16 := scaled_density_mem hδ ht0 hse hte hv4 hv8
    have hfac : |s n ^ 2 * t n - 1| < 20 * η :=
      scaled_factor_abs_lt_twenty hη hsn htn hse
    have hvw : |v - w| < d := by
      rw [show v - w = v * (1 - s n ^ 2 * t n) by ring, abs_mul,
        abs_sub_comm (1 : ℝ) (s n ^ 2 * t n)]
      have hvb : |v| ≤ 16 := by
        rw [abs_of_nonneg (by dsimp [v]; positivity)]
        exact hv.2
      calc
        |v| * |s n ^ 2 * t n - 1| ≤ 16 * |s n ^ 2 * t n - 1| :=
          mul_le_mul_of_nonneg_right hvb (abs_nonneg _)
        _ < 16 * (20 * η) := mul_lt_mul_of_pos_left hfac (by norm_num : (0 : ℝ) < 16)
        _ ≤ d := by nlinarith
    have hclose' := hclose v hv w hw hvw
      (((z : ℝ) - k * stepMean (rowPMF (p n))) / (σ * Real.sqrt (J n)))
    have hsqrt : Real.sqrt (J n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hJr).ne'
    have hsc := scaled_row_error (p n) (hp1 n) hσ (J n) k z hJn (hD n)
    let x := ((z : ℝ) - k * stepMean (rowPMF (p n))) / (σ * Real.sqrt (J n))
    have htarget : normalDensity ((k : ℝ) / L n)
        (((z : ℝ) - k * M n) / D n) = s n * normalDensity w x := by
      have hdens := normalDensity_mul_sq hs0 (v * t n) (x / s n)
      have hD0 : D n ≠ 0 := by rw [hD n]; positivity
      have hsx : s n * (x / s n) = x := mul_div_cancel₀ _ hs0.ne'
      rw [hsx] at hdens
      have hxD : x / s n = ((z : ℝ) - k * M n) / D n := by
        dsimp [x, s]
        rw [hM n, hD n]
        field_simp
      have hvt : v * t n = (k : ℝ) / L n := by
        dsimp [v, t]
        field_simp
      rw [hxD, hvt] at hdens
      dsimp [w]
      rw [show s n ^ 2 * v * t n = s n ^ 2 * (v * t n) by ring, hvt, mul_comm (s n)]
      exact (div_eq_iff hs0.ne').mp hdens.symm
    rw [htarget]
    have ha : |D n / Real.sqrt (J n)| ≤ 2 * (σ + 1) := by
      rw [show D n / Real.sqrt (J n) = s n * σ by
        dsimp [s]
        field_simp]
      rw [abs_mul, abs_of_pos hσ, abs_of_pos hs0]
      calc
        s n * σ ≤ (5 / 4) * σ := mul_le_mul_of_nonneg_right hse.2.le hσ.le
        _ ≤ 2 * σ := mul_le_mul_of_nonneg_right (by norm_num) hσ.le
        _ ≤ 2 * (σ + 1) := by
          rw [mul_add, mul_one]
          exact le_add_of_nonneg_right (by norm_num)
    calc
      |D n * (if z < 0 then 0 else
          (normalizer (stepWeights (rowPMF (p n))) k z.toNat : ℝ)) -
          s n * normalDensity w x| =
          |(D n / Real.sqrt (J n)) * triangularLLTError
              (fun _ => rowPMF (p n)) σ (J n) k z +
            s n * (normalDensity v x - normalDensity w x)| := by
              rw [stepWeights_row _ (hp1 n), hsc]
              dsimp [v, w, x]
              congr 1
              ring
      _ ≤ |(D n / Real.sqrt (J n)) * triangularLLTError
              (fun _ => rowPMF (p n)) σ (J n) k z| +
            |s n * (normalDensity v x - normalDensity w x)| := abs_add_le _ _
      _ = |D n / Real.sqrt (J n)| * |triangularLLTError
              (fun _ => rowPMF (p n)) σ (J n) k z| +
            |s n| * |normalDensity v x - normalDensity w x| := by rw [abs_mul, abs_mul]
      _ < ε / 3 + (5 / 4) * (ε / 4) := by
        have h₁ : |D n / Real.sqrt (J n)| * |triangularLLTError
            (fun _ => rowPMF (p n)) σ (J n) k z| < ε / 3 := by
          calc
            _ ≤ 2 * (σ + 1) * |triangularLLTError
                (fun _ => rowPMF (p n)) σ (J n) k z| := by gcongr
            _ < 2 * (σ + 1) * (ε / (6 * (σ + 1))) := by gcongr
            _ = ε / 3 := by field_simp; norm_num
        have h₂ : |s n| * |normalDensity v x - normalDensity w x| <
            (5 / 4) * (ε / 4) := by
          have hsabs : |s n| < 5 / 4 := by simpa only [abs_of_pos hs0] using hse.2
          calc
            |s n| * |normalDensity v x - normalDensity w x| ≤ |s n| * (ε / 4) :=
              mul_le_mul_of_nonneg_left hclose'.le (abs_nonneg _)
            _ < (5 / 4) * (ε / 4) := mul_lt_mul_of_pos_right hsabs (by positivity)
        exact add_lt_add h₁ h₂
      _ < ε := by linarith
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    intro k hk hk' z
    have hLr : (0 : ℝ) < L n := by exact_mod_cast hn
    exact False.elim (hδ2 (le_of_mul_le_mul_right (hk.trans hk') hLr))

private theorem variance_old (p : ℝ≥0) :
    stepVariance (rowPMF p) = variance p := rfl

private theorem row_uniformLLT_variance (p r : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : Tendsto p atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 q))
    (L J : ℕ → ℕ) (M : ℕ → ℝ)
    (hM : ∀ n, stepMean (rowPMF (p n)) = M n)
    (hL : Tendsto L atTop atTop) (hJ : Tendsto J atTop atTop)
    (hJL : Tendsto (fun n => (J n : ℝ) / L n) atTop (𝓝 1)) :
    UniformRowNormalizerGaussianLLT (fun n => rowPMF (p n)) L M
      (fun n => Real.sqrt (variance (r n) * (J n : ℝ))) := by
  let σ := Real.sqrt (variance q)
  let D : ℕ → ℝ := fun n => Real.sqrt (variance (r n) * (J n : ℝ))
  let θ : ℕ → ℝ := fun n => logTilt (r n) q
  have hσ : 0 < σ := Real.sqrt_pos.mpr (variance_pos hq0 hq1)
  have hvar : stepVariance (rowPMF q) = σ ^ 2 := by
    rw [variance_old]
    exact (Real.sq_sqrt (variance_pos hq0 hq1).le).symm
  have hθ : Tendsto θ atTop (𝓝 0) := logTilt_tendsto hq0 hr
  have hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) *
      (rowPMF q k).toReal) := fun n => row_tilt_sum (hr0 n) hq0 (hr1 n) hq1
  have hmoving (n : ℕ) : movingStepLaw (rowPMF q) θ hθsum n = rowPMF (r n) := by
    change tiltedStepLaw (rowPMF q) (logTilt (r n) q) (hθsum n) = rowPMF (r n)
    exact (rowPMF_eq_tilt (hr0 n) hq0 (hr1 n) hq1).symm
  have hscaleEq (n : ℕ) : bulkNorm (Real.sqrt (stepVariance
      (movingStepLaw (rowPMF q) θ hθsum n))) (J n) = D n := by
    rw [hmoving, variance_old]
    dsimp [D, bulkNorm]
    rw [Real.sq_sqrt (variance_pos (hr0 n) (hr1 n)).le]
    ring
  have hscale0 := tendsto_bulkNorm_div_movingVariance (rowPMF q) θ
    (row_hasExp q hq1) hθ hθsum hσ hvar
  have hscale : Tendsto (fun n => D n / (σ * Real.sqrt (J n))) atTop (𝓝 1) := by
    have hi := hscale0.inv₀ one_ne_zero
    simp only [inv_one] at hi
    apply hi.congr'
    have hvpos (n : ℕ) : 0 < variance (r n) := variance_pos (hr0 n) (hr1 n)
    filter_upwards [Filter.eventually_gt_atTop 0, hJ.eventually_gt_atTop 0] with n hn hnJ
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hnJR : (0 : ℝ) < J n := by exact_mod_cast hnJ
    have hnum : bulkNorm (Real.sqrt (stepVariance
        (movingStepLaw (rowPMF q) θ hθsum n))) n = Real.sqrt (variance (r n)) * Real.sqrt n := by
      rw [hmoving n, variance_old,
        bulkNorm_eq_mul_sqrt (Real.sqrt_pos.mpr (by
          simpa only [variance_old] using hvpos n))]
    have hout : D n = Real.sqrt (variance (r n)) * Real.sqrt (J n) := by
      dsimp [D]
      rw [Real.sqrt_mul (hvpos n).le, mul_comm]
    rw [inv_div, hnum, bulkNorm_eq_mul_sqrt hσ, hout]
    have hn0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    have hnJ0 : Real.sqrt (J n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnJR).ne'
    field_simp [hn0, hnJ0, hσ.ne']
  have hD (n : ℕ) : D n = (D n / (σ * Real.sqrt (J n))) * σ * Real.sqrt (J n) := by
    by_cases hz : σ * Real.sqrt (J n : ℝ) = 0
    · have hs0 : Real.sqrt (J n : ℝ) = 0 := (mul_eq_zero.mp hz).resolve_left hσ.ne'
      have hJ0 : J n = 0 := by
        have := Real.sqrt_eq_zero'.mp hs0
        exact_mod_cast (le_antisymm this (Nat.cast_nonneg (J n)))
      simp [D, hJ0]
    · rw [show D n / (σ * Real.sqrt (J n)) * σ * Real.sqrt (J n) =
        D n / (σ * Real.sqrt (J n)) * (σ * Real.sqrt (J n)) by ring,
        div_mul_cancel₀ _ hz]
  simpa only [σ, D] using row_uniformLLT p q hp0 hp1 hq0 hq1 hp L J M D
    hM hL hJ hJL σ hσ hvar hscale hD

/-- The positive limiting parameter premise is retained, although the proof derives
positivity from `hσ` and `hvar`. -/
private theorem row_scale_ratio {ι : Type*} [Preorder ι] (r : ι → ℝ≥0) (q : ℝ≥0)
    (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n < 1) (_hq0 : 0 < q) (hq1 : q < 1)
    (hr : Tendsto r atTop (𝓝 q)) (J : ι → ℕ) (hJ : Tendsto J atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hvar : stepVariance (rowPMF q) = σ ^ 2) :
    Tendsto (fun n => bulkNorm σ (J n) /
      Real.sqrt (variance (r n) * (J n : ℝ))) atTop (𝓝 1) := by
  have hqR : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hpR : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (q : ℝ)) := NNReal.tendsto_coe.2 hr
  have hden : (1 : ℝ) - q ≠ 0 := by linarith
  have hvlim : Tendsto (fun n => variance (r n)) atTop (𝓝 (variance q)) := by
    have h := hpR.div ((tendsto_const_nhds.sub hpR).pow 3) (pow_ne_zero 3 hden)
    rw [← variance_eq hq1] at h
    apply h.congr'
    filter_upwards with n
    exact (variance_eq (hr1 n)).symm
  have hroot : Real.sqrt (variance q) = σ := by
    rw [← variance_old q, hvar, Real.sqrt_sq hσ.le]
  have hs := hvlim.sqrt
  rw [hroot] at hs
  have h := (tendsto_const_nhds (x := σ)).div hs hσ.ne'
  rw [div_self hσ.ne'] at h
  apply h.congr'
  filter_upwards [hJ.eventually_gt_atTop 0] with n hnJ
  have hnJR : (0 : ℝ) < J n := by exact_mod_cast hnJ
  have hvpos : 0 < variance (r n) := variance_pos (hr0 n) (hr1 n)
  rw [bulkNorm_eq_mul_sqrt hσ,
    Real.sqrt_mul hvpos.le]
  field_simp [hσ.ne', hnJR.ne', (Real.sqrt_pos.mpr hvpos).ne']
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hvpos).ne'

private theorem row_movingBridge_tendsto (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (P J : ℕ → ℕ) (hJ : Tendsto J atTop atTop) (σ : ℝ) (hσ : 0 < σ)
    (hvar : stepVariance (rowPMF q) = σ ^ 2) (Δ : ℕ → ℝ)
    (hscale : Tendsto (fun n => bulkNorm σ (J n) / Δ n) atTop (𝓝 1))
    (hend : Tendsto (fun n => ((P n : ℝ) - (J n : ℝ) *
      stepMean (rowPMF (p n))) / Real.sqrt (J n)) atTop (𝓝 0))
    (hpos : ∀ n, 0 < normalizer (stepWeights (rowPMF (p n))) (J n) (P n)) :
    Tendsto (fun n => movingBridgeLaw (rowPMF (p n)) (fun _ => P n) (fun _ => Δ n) (J n)
      (hpos n)) atTop (𝓝 (bridgeD 1)) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨g, hg, hsize'⟩ := strictMono_subseq_of_tendsto_atTop (hJ.comp hf)
  let j := f ∘ g
  let size := J ∘ j
  have hj : Tendsto j atTop atTop := hf.comp hg.tendsto_atTop
  have hsize : StrictMono size := hsize'
  let θ := Function.extend size (fun a => logTilt (p (j a)) q) (fun _ => 0)
  let E := Function.extend size (P ∘ j)
    (fun n => ⌊(n : ℝ) * stepMean (rowPMF q)⌋₊)
  have hθapp (a : ℕ) : θ (size a) = logTilt (p (j a)) q :=
    hsize.injective.extend_apply _ _ _
  have hEapp (a : ℕ) : E (size a) = P (j a) := hsize.injective.extend_apply _ _ _
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have hsmall := logTilt_tendsto hq0 (hp.comp hj)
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
  have hθsum (n : ℕ) : Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) *
      (rowPMF q k).toReal) := by
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      rw [hθapp]
      exact row_tilt_sum (hp0 _) hq0 (hp1 _) hq1
    · rw [show θ n = 0 from Function.extend_apply' _ _ _ h]
      simp only [zero_mul, Real.exp_zero, one_mul, rowPMF_real q hq1]
      exact row_summable q hq1
  have hmoving (a : ℕ) : movingStepLaw (rowPMF q) θ hθsum (size a) =
      rowPMF (p (j a)) := by
    change tiltedStepLaw (rowPMF q) (θ (size a)) (hθsum (size a)) = rowPMF (p (j a))
    exact (tiltedStepLaw_congr_angle (rowPMF q) (hθapp a) (hθsum (size a))
      (row_tilt_sum (hp0 _) hq0 (hp1 _) hq1)).trans
      (rowPMF_eq_tilt (hp0 _) hq0 (hp1 _) hq1).symm
  have hzero (n : ℕ) (hn : ¬∃ a, size a = n) :
      movingStepLaw (rowPMF q) θ hθsum n = rowPMF q := by
    have hz : θ n = 0 := Function.extend_apply' _ _ _ hn
    change tiltedStepLaw (rowPMF q) (θ n) (hθsum n) = rowPMF q
    exact (tiltedStepLaw_congr_angle (rowPMF q) hz (hθsum n) (by
      simpa only [zero_mul, Real.exp_zero, one_mul, rowPMF_real q hq1] using
        row_summable q hq1)).trans (tiltedStepLaw_zero _ _)
  have hendRange : Tendsto (fun a => ((E (size a) : ℝ) - (size a : ℝ) *
      stepMean (movingStepLaw (rowPMF q) θ hθsum (size a))) / Real.sqrt (size a))
      atTop (𝓝 0) := by
    apply (hend.comp hj).congr'
    filter_upwards with a
    simp only [Function.comp_def, size]
    rw [show E (J (j a)) = P (j a) from hEapp a,
      show movingStepLaw (rowPMF q) θ hθsum (J (j a)) = rowPMF (p (j a)) from hmoving a]
  have hendOther : Tendsto (fun n : ℕ =>
    (((⌊(n : ℝ) * stepMean (rowPMF q)⌋₊ : ℕ) : ℝ) -
      (n : ℝ) * stepMean (rowPMF q)) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_floor_mean_endpoint _ (stepMean_nonneg _)
  have hend' : Tendsto (fun n => ((E n : ℝ) - (n : ℝ) *
      stepMean (movingStepLaw (rowPMF q) θ hθsum n)) / Real.sqrt n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hendRange e he)
    have hOther := Metric.tendsto_nhds.1 hendOther e he
    filter_upwards [eventually_ge_atTop (size a), hOther] with n hn hn'
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      exact ha b (hsize.le_iff_le.mp hn)
    · have hE : E n = ⌊(n : ℝ) * stepMean (rowPMF q)⌋₊ :=
        Function.extend_apply' _ _ _ h
      rw [hE, hzero n h]
      exact hn'
  have hposq (n : ℕ) : 0 < normalizer (stepWeights (rowPMF q)) n (E n) := by
    by_cases h : ∃ a, size a = n
    · obtain ⟨a, rfl⟩ := h
      rw [hEapp]
      have hp' : 0 < normalizer (stepWeights (rowPMF (p (j a)))) (size a) (P (j a)) :=
        hpos (j a)
      rw [stepWeights_row _ (hp1 _), row_eq_tilt (p (j a)) q (hp0 _) hq0] at hp'
      rw [stepWeights_row q hq1]
      exact (normalizer_tilt_pos_iff _ (rowTiltA_pos _ _) (rowTiltB_pos (hp0 _) hq0) _ _).mp hp'
    · have hE : E n = ⌊(n : ℝ) * stepMean (rowPMF q)⌋₊ := Function.extend_apply' _ _ _ h
      rw [hE, stepWeights_row q hq1]
      by_cases hn : n = 0
      · subst n
        simp
      · exact normalizer_row_pos hq0 _ _ (Nat.pos_of_ne_zero hn)
  have hbase := bulkMovingBridge_tendsto (rowPMF q) θ E
    (ne_of_gt (rowPMF_pos hq0 hq1 0)) (ne_of_gt (rowPMF_pos hq0 hq1 1))
    (row_hasExp q hq1) hθ hθsum hσ hvar hend' hposq
  have hcomp := hbase.comp hsize.tendsto_atTop
  have hscale' := hscale.comp hj
  have hmap := tendsto_map_mulPath hcomp hscale'
  refine ⟨g, ?_⟩
  apply hmap.congr'
  filter_upwards [hsize.tendsto_atTop.eventually_gt_atTop 0] with a ha
  have hB : bulkNorm σ (size a) ≠ 0 := by
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < size a := by exact_mod_cast ha
    positivity
  have hs := movingBridgeLaw_map_mulPath (rowPMF q) E (bulkNorm σ)
    (fun _ => Δ (j a)) (hposq (size a)) hB
  have ht := movingBridgeLaw_row_tilt (p (j a)) q (hp0 _) (hp1 _) hq0 hq1
    (P (j a)) (fun _ => Δ (j a)) (size a)
    (by simpa only [Function.comp_def, size] using hpos (j a))
    (by simpa only [hEapp] using hposq (size a))
  dsimp only [Function.comp_def, size] at hs ⊢
  have heq := movingBridgeLaw_congr_endpoint (rowPMF q) (m := E)
    (m' := fun _ => P (j a)) (show E (J (j a)) = P (j a) from hEapp a)
    (fun _ => Δ (j a)) (hposq (size a)) (by
      rw [← hEapp a]
      simpa only [size, Function.comp_def] using hposq (size a))
  exact hs.trans heq |>.trans ht.symm

private noncomputable def negAbsMap : C(ℝ, ℝ) := ⟨fun x => -|x|, by fun_prop⟩

private noncomputable def absWindowSup {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (f : BGW.Skorokhod.D 1 ℝ) : ℝ :=
  -windowInf (D.postcomp negAbsMap f) hc0 hc1 le_rfl

private theorem absWindowSup_exceed {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (f : BGW.Skorokhod.D 1 ℝ) (r : ℝ) :
    r < absWindowSup hc0 hc1 f ↔ f ∈ windowExceed c r := by
  let g := D.postcomp negAbsMap f
  let _ : Nonempty (Set.Icc c (1 : ℝ)) := ⟨⟨c, le_rfl, hc1⟩⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ x y : Set.Icc (0 : ℝ) 1, dist (g x) (g y) ≤ C := by
    rw [← Metric.isBounded_range_iff]
    exact isBounded_range g
  let u₀ : Set.Icc (0 : ℝ) 1 := ⟨c, hc0, hc1⟩
  have hb : BddBelow (Set.range fun u : Set.Icc c 1 => g ⟨u, hc0.trans u.2.1,
      u.2.2⟩) := by
    refine ⟨g u₀ - C, ?_⟩
    rintro _ ⟨u, rfl⟩
    have he := hC u₀ ⟨u, hc0.trans u.2.1, u.2.2⟩
    rw [Real.dist_eq, abs_le] at he
    linarith [he.1]
  constructor
  · intro hr
    obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (show windowInf g hc0 hc1 le_rfl < -r by
      exact lt_neg.mp hr)
    refine ⟨⟨u, hc0.trans u.2.1, u.2.2⟩, u.2.1, ?_⟩
    exact neg_lt_neg_iff.mp hu
  · rintro ⟨t, ht, habs⟩
    apply lt_neg.mpr
    calc
      windowInf g hc0 hc1 le_rfl ≤ g t := by
        let u : Set.Icc c 1 := ⟨t, ht, t.2.2⟩
        exact ciInf_le hb u
      _ < -r := by exact neg_lt_neg habs

private theorem measurable_absWindowSup {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Measurable (absWindowSup hc0 hc1) := by
  apply measurable_of_Ioi
  intro r
  change MeasurableSet {f | r < absWindowSup hc0 hc1 f}
  rw [show {f | r < absWindowSup hc0 hc1 f} = windowExceed c r from
    Set.ext fun f => absWindowSup_exceed hc0 hc1 f r]
  exact measurableSet_windowExceed hc0 hc1

private theorem continuousAt_absWindowSup {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {f : BGW.Skorokhod.D 1 ℝ} (hf : Continuous f) :
    ContinuousAt (absWindowSup hc0 hc1) f := by
  apply ContinuousAt.neg
  have hout := continuousAt_windowInf hc0 hc1 le_rfl (f := D.postcomp negAbsMap f)
    (by
      change ContinuousAt (fun t : Set.Icc (0 : ℝ) 1 => -|f t|) ⟨c, hc0, hc1⟩
      fun_prop)
    (Or.inl rfl)
  exact hout.comp (D.continuous_postcomp negAbsMap).continuousAt

private noncomputable def terminalRamp (ε x : ℝ) : ℝ := max 0 (min 1 (2 * x / ε - 1))

private theorem continuous_terminalRamp (ε : ℝ) : Continuous (terminalRamp ε) := by
  unfold terminalRamp
  fun_prop

private theorem terminalRamp_nonneg (ε x : ℝ) : 0 ≤ terminalRamp ε x := le_max_left _ _

private theorem terminalRamp_le_one (ε x : ℝ) : terminalRamp ε x ≤ 1 := by
  exact max_le (by norm_num) (min_le_left _ _)

private theorem terminalRamp_eq_one {ε x : ℝ} (hε : 0 < ε) (hx : ε < x) :
    terminalRamp ε x = 1 := by
  have hdiv : 2 ≤ 2 * x / ε := (le_div_iff₀ hε).2 (by linarith)
  have h : 1 ≤ 2 * x / ε - 1 := by linarith
  simp [terminalRamp, min_eq_left h]

private theorem terminalRamp_eq_zero {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ ε / 2) :
    terminalRamp ε x = 0 := by
  have hdiv : 2 * x / ε ≤ 1 := (div_le_iff₀ hε).2 (by linarith)
  have h : 2 * x / ε - 1 ≤ 0 := by linarith
  rw [terminalRamp, show min 1 (2 * x / ε - 1) = 2 * x / ε - 1 from
    min_eq_right (by linarith), max_eq_left h]

private theorem integrable_terminalRamp_absWindowSup (μ : Measure (BGW.Skorokhod.D 1 ℝ))
    [IsFiniteMeasure μ] {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Integrable (fun f => terminalRamp ε (absWindowSup hc0 hc1 f)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((continuous_terminalRamp ε).measurable.comp
      (measurable_absWindowSup hc0 hc1)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro f
  rw [Real.norm_eq_abs, abs_of_nonneg (terminalRamp_nonneg _ _)]
  exact terminalRamp_le_one _ _

private theorem row_movingBridge_terminal (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (P J : ℕ → ℕ) (hJ : Tendsto J atTop atTop) (σ : ℝ) (hσ : 0 < σ)
    (hvar : stepVariance (rowPMF q) = σ ^ 2) (Δ : ℕ → ℝ)
    (hscale : Tendsto (fun n => bulkNorm σ (J n) / Δ n) atTop (𝓝 1))
    (hend : Tendsto (fun n => ((P n : ℝ) - (J n : ℝ) *
      stepMean (rowPMF (p n))) / Real.sqrt (J n)) atTop (𝓝 0))
    (hpos : ∀ n, 0 < normalizer (stepWeights (rowPMF (p n))) (J n) (P n))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingBridgeLaw (rowPMF (p n)) (fun _ => P n) (fun _ => Δ n) (J n) (hpos n) :
        Measure (BGW.Skorokhod.D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  have hlim := row_movingBridge_tendsto p q hp0 hp1 hq0 hq1 hp P J hJ σ hσ hvar Δ
    hscale hend hpos
  obtain ⟨δ, hδ, hsmall⟩ := brownianBridge_terminalWindow (half_pos hε) (half_pos hη)
  let c := 1 - δ
  have hc0 : 0 ≤ c := sub_nonneg.mpr hδ.2.le
  have hc1 : c ≤ 1 := sub_le_self _ hδ.1.le
  let G : BGW.Skorokhod.D 1 ℝ → ℝ := fun f => terminalRamp ε (absWindowSup hc0 hc1 f)
  have hGm : Measurable G := (continuous_terminalRamp ε).measurable.comp
    (measurable_absWindowSup hc0 hc1)
  have hG0 (f) : 0 ≤ G f := terminalRamp_nonneg _ _
  have hG1 (f) : G f ≤ 1 := terminalRamp_le_one _ _
  have hGint (μ : Measure (BGW.Skorokhod.D 1 ℝ)) [IsFiniteMeasure μ] : Integrable G μ :=
    integrable_terminalRamp_absWindowSup μ hc0 hc1
  have hQreal : (bridgeD 1 : Measure (BGW.Skorokhod.D 1 ℝ)).real
      (windowExceed c (ε / 2)) < η / 2 := by
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hsmall
  have hQbound : (∫ f, G f ∂(bridgeD 1 : Measure (BGW.Skorokhod.D 1 ℝ))) < η / 2 := by
    apply lt_of_le_of_lt _ hQreal
    rw [← integral_indicator_one (measurableSet_windowExceed hc0 hc1)]
    have hi : Integrable ((windowExceed c (ε / 2)).indicator (fun _ : BGW.Skorokhod.D 1 ℝ =>
        (1 : ℝ))) (bridgeD 1 : Measure (BGW.Skorokhod.D 1 ℝ)) :=
      (integrable_indicator_iff (measurableSet_windowExceed hc0 hc1)).mpr
        (integrable_const (1 : ℝ)).integrableOn
    apply integral_mono (hGint _) hi
    exact fun f : BGW.Skorokhod.D 1 ℝ => by
        by_cases hf : f ∈ windowExceed c (ε / 2)
        · change G f ≤ (windowExceed c (ε / 2)).indicator (fun _ : BGW.Skorokhod.D 1 ℝ =>
            (1 : ℝ)) f
          rw [Set.indicator_of_mem hf]
          exact hG1 f
        · have hle : absWindowSup hc0 hc1 f ≤ ε / 2 := by
            by_contra! hn
            exact hf ((absWindowSup_exceed hc0 hc1 f (ε / 2)).mp (by linarith))
          change G f ≤ (windowExceed c (ε / 2)).indicator (fun _ : BGW.Skorokhod.D 1 ℝ =>
            (1 : ℝ)) f
          rw [Set.indicator_of_notMem hf]
          exact (terminalRamp_eq_zero hε hle).le
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hlim
  have hrange : MeasurableSet (Set.range (ofContinuous :
      C(Set.Icc (0 : ℝ) 1, ℝ) → BGW.Skorokhod.D 1 ℝ)) :=
    MeasureTheory.measurableSet_range_of_continuous_injective
      (lipschitzWith_one_ofContinuous.continuous) (by
        intro f g h
        exact ContinuousMap.ext fun t => by
          simpa [ofContinuous] using congrArg (fun q : BGW.Skorokhod.D 1 ℝ => q t) h)
  have hYrange : ∀ᵐ ω ∂(volume : Measure unitInterval), Y ω ∈ Set.range (ofContinuous :
      C(Set.Icc (0 : ℝ) 1, ℝ) → BGW.Skorokhod.D 1 ℝ) := by
    have hQ := ae_mem_range_ofContinuous_bridgeD 1
    rw [← hYlaw] at hQ
    exact (ae_map_iff hYm.aemeasurable hrange).mp hQ
  have hconv : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => G (X n ω)) atTop (𝓝 (G (Y ω))) := by
    filter_upwards [hXY, hYrange] with ω hω hY
    obtain ⟨f, hf⟩ := hY
    rw [← hf] at hω ⊢
    exact (continuous_terminalRamp ε).continuousAt.tendsto.comp
      ((continuousAt_absWindowSup hc0 hc1 f.continuous).tendsto.comp hω)
  have hint : Tendsto (fun n => ∫ ω, G (X n ω) ∂volume) atTop
      (𝓝 (∫ ω, G (Y ω) ∂volume)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun n => (hGm.comp (hXm n)).aestronglyMeasurable
    · refine ⟨1, Eventually.of_forall fun n => ?_⟩
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]
        exact hG1 _
    · exact hconv
  have htarget : (∫ ω, G (Y ω) ∂volume) =
      ∫ f, G f ∂(bridgeD 1 : Measure (BGW.Skorokhod.D 1 ℝ)) := by
    rw [← hYlaw, integral_map hYm.aemeasurable hGm.aestronglyMeasurable]
  rw [htarget] at hint
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hint.eventually (gt_mem_nhds hQbound)] with n hn
  apply (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr
  apply lt_of_le_of_lt _ (hn.trans (by linarith : η / 2 < η))
  change (movingBridgeLaw (rowPMF (p n)) (fun _ => P n) (fun _ => Δ n) (J n) (hpos n) :
    Measure (BGW.Skorokhod.D 1 ℝ)).real (windowExceed c ε) ≤ _
  calc
    _ = ∫ f : BGW.Skorokhod.D 1 ℝ, (windowExceed c ε).indicator (fun _ => (1 : ℝ)) f
        ∂(movingBridgeLaw (rowPMF (p n)) (fun _ => P n) (fun _ => Δ n) (J n) (hpos n) :
          Measure (BGW.Skorokhod.D 1 ℝ)) := by
          symm
          exact integral_indicator_one (measurableSet_windowExceed hc0 hc1)
    _ ≤ ∫ f : BGW.Skorokhod.D 1 ℝ, G f ∂(movingBridgeLaw (rowPMF (p n))
        (fun _ => P n) (fun _ => Δ n) (J n) (hpos n) : Measure _) := by
          have hi : Integrable ((windowExceed c ε).indicator
              (fun _ : BGW.Skorokhod.D 1 ℝ => (1 : ℝ)))
              (movingBridgeLaw (rowPMF (p n)) (fun _ => P n) (fun _ => Δ n) (J n)
                (hpos n) : Measure (BGW.Skorokhod.D 1 ℝ)) :=
            (integrable_indicator_iff (measurableSet_windowExceed hc0 hc1)).mpr
              (integrable_const (1 : ℝ)).integrableOn
          apply integral_mono hi (hGint _)
          exact fun f : BGW.Skorokhod.D 1 ℝ => by
              by_cases hf : f ∈ windowExceed c ε
              · have hgt : ε < absWindowSup hc0 hc1 f :=
                  (absWindowSup_exceed hc0 hc1 f ε).mpr hf
                change (windowExceed c ε).indicator (fun _ : BGW.Skorokhod.D 1 ℝ =>
                  (1 : ℝ)) f ≤ G f
                rw [Set.indicator_of_mem hf]
                exact (terminalRamp_eq_one hε hgt).ge
              · change (windowExceed c ε).indicator (fun _ : BGW.Skorokhod.D 1 ℝ =>
                  (1 : ℝ)) f ≤ G f
                rw [Set.indicator_of_notMem hf]
                exact hG0 f
    _ = ∫ ω, G (X n ω) ∂volume := by
          rw [← hXlaw n, integral_map (hXm n).aemeasurable hGm.aestronglyMeasurable]


end BGW.Multitype.TwoType.LongCycleFactorization
