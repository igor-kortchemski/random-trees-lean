/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.GeneratingFunctionSource
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxEstimates
import all BGW.StableTrees.Attraction.BoundaryGaussianLLTAuxSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Monotone density at the radius and the boundary variance asymptotics

A monotone density theorem at zero turns the slowly varying expansion of the generating function
into the asymptotics `ε D ε / R ε → α` and `ε Q ε / D ε → α - 1`. Together with a two-atom lower
bound for the tilted variance, they identify `(α - 1) (m - M) / ε` with the tilted variance
`V` as the tilt tends to the radius, in both variance cases, and give the uniform third-moment and
variance bounds used by the local limit theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction BGW.Analysis.RegularVariation

/-! ### A monotone density theorem at zero -/

private theorem bd_tendsto_slope (ρ : ℝ) :
    Tendsto (fun d : ℝ => (d ^ ρ - 1) / (d - 1)) (𝓝[>] 1) (𝓝 ρ) := by
  have h := Real.hasDerivAt_rpow_const (x := 1) (p := ρ) (Or.inl one_ne_zero)
  have h2 := hasDerivAt_iff_tendsto_slope.mp h
  simp only [Real.one_rpow, mul_one] at h2
  refine (h2.mono_left (nhdsWithin_mono _ (fun d (hd : 1 < d) => ne_of_gt hd))).congr
    (fun d => ?_)
  simp [slope_def_field]

private theorem bd_U_eq {y r d : ℝ} (hr : r ≠ 0) :
    (y / r - 1) / (d - 1) = (y - r) / ((d - 1) * r) := by
  rw [div_sub_one hr, div_div, mul_comm r (d - 1)]

private theorem bd_L_eq {y r d : ℝ} (hr : r ≠ 0) :
    d * (1 - y / r) / (d - 1) = d * (r - y) / ((d - 1) * r) := by
  rw [one_sub_div hr, mul_div_assoc', div_div, mul_comm r (d - 1)]

private theorem bd_f_eq {x r d : ℝ} (hd : d - 1 ≠ 0) :
    x / r = (d - 1) * x / ((d - 1) * r) := by
  rw [mul_div_mul_left x r hd]

private theorem bd_md_zero {R D : ℝ → ℝ} {ρ : ℝ}
    (hRv : ∀ c : ℝ, 0 < c → Tendsto (fun ε => R (c * ε) / R ε) (𝓝[>] 0) (𝓝 (c ^ ρ)))
    (hsand : ∀ d : ℝ, 1 < d → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      min ((R (d * ε) / R ε - 1) / (d - 1)) (d * (1 - R (ε / d) / R ε) / (d - 1)) ≤
          ε * D ε / R ε ∧
        ε * D ε / R ε ≤
          max ((R (d * ε) / R ε - 1) / (d - 1)) (d * (1 - R (ε / d) / R ε) / (d - 1))) :
    Tendsto (fun ε => ε * D ε / R ε) (𝓝[>] 0) (𝓝 ρ) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hU := bd_tendsto_slope ρ
  have hL : Tendsto (fun d : ℝ => d * (1 - d⁻¹ ^ ρ) / (d - 1)) (𝓝[>] 1) (𝓝 ρ) := by
    have h' : Tendsto (fun d : ℝ => 1 - (d ^ (1 - ρ) - 1) / (d - 1)) (𝓝[>] 1)
        (𝓝 (1 - (1 - ρ))) := tendsto_const_nhds.sub (bd_tendsto_slope (1 - ρ))
    rw [sub_sub_cancel] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d (hd : 1 < d)
    have hd0 : 0 < d := by linarith
    have hd1 : d - 1 ≠ 0 := (sub_pos.mpr hd).ne'
    have hdρ : d ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hd0 ρ).ne'
    rw [Real.inv_rpow hd0.le, Real.rpow_sub hd0, Real.rpow_one]
    field_simp
    ring
  have hev1 : ∀ᶠ d in 𝓝[>] (1 : ℝ), 1 < d := self_mem_nhdsWithin
  obtain ⟨d, hd1, hdU, hdL⟩ := (hev1.and ((hU.eventually
    (Metric.ball_mem_nhds ρ (half_pos hη))).and (hL.eventually
    (Metric.ball_mem_nhds ρ (half_pos hη))))).exists
  have hd : 1 < d := hd1
  have hRd := hRv d (by linarith)
  have hRd' := hRv d⁻¹ (inv_pos.mpr (by linarith))
  have hUε : Tendsto (fun ε => (R (d * ε) / R ε - 1) / (d - 1)) (𝓝[>] 0)
      (𝓝 ((d ^ ρ - 1) / (d - 1))) := (hRd.sub_const 1).div_const _
  have hLε : Tendsto (fun ε => d * (1 - R (ε / d) / R ε) / (d - 1)) (𝓝[>] 0)
      (𝓝 (d * (1 - d⁻¹ ^ ρ) / (d - 1))) := by
    have h' : Tendsto (fun ε => R (ε / d) / R ε) (𝓝[>] 0) (𝓝 (d⁻¹ ^ ρ)) :=
      hRd'.congr (fun ε => by rw [div_eq_inv_mul ε d])
    exact ((tendsto_const_nhds.sub h').const_mul d).div_const _
  filter_upwards [hsand d hd, hUε.eventually (Metric.ball_mem_nhds _ (half_pos hη)),
    hLε.eventually (Metric.ball_mem_nhds _ (half_pos hη))] with ε hs hu hl
  simp only [Real.dist_eq] at hu hl hdU hdL ⊢
  have hu1 := abs_lt.mp hu
  have hl1 := abs_lt.mp hl
  have hdU1 := abs_lt.mp hdU
  have hdL1 := abs_lt.mp hdL
  have hmin : ρ - η < min ((R (d * ε) / R ε - 1) / (d - 1))
      (d * (1 - R (ε / d) / R ε) / (d - 1)) := lt_min (by linarith) (by linarith)
  have hmax : max ((R (d * ε) / R ε - 1) / (d - 1))
      (d * (1 - R (ε / d) / R ε) / (d - 1)) < ρ + η := max_lt (by linarith) (by linarith)
  rw [abs_lt]
  constructor <;> linarith [hs.1, hs.2]

private theorem bd_md_zero_incr {R D : ℝ → ℝ} {ρ : ℝ}
    (hRpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R ε)
    (hRv : ∀ c : ℝ, 0 < c → Tendsto (fun ε => R (c * ε) / R ε) (𝓝[>] 0) (𝓝 (c ^ ρ)))
    (hsand : ∀ d : ℝ, 1 < d → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (d - 1) * ε * D ε ≤ R (d * ε) - R ε ∧ d * (R ε - R (ε / d)) ≤ (d - 1) * ε * D ε) :
    Tendsto (fun ε => ε * D ε / R ε) (𝓝[>] 0) (𝓝 ρ) := by
  refine bd_md_zero hRv (fun d hd => ?_)
  filter_upwards [hsand d hd, hRpos] with ε hs hR
  have hd1 : d - 1 ≠ 0 := (sub_pos.mpr hd).ne'
  have hpos : 0 < (d - 1) * R ε := mul_pos (sub_pos.mpr hd) hR
  rw [bd_U_eq hR.ne', bd_L_eq hR.ne', bd_f_eq (x := ε * D ε) (r := R ε) hd1]
  constructor
  · exact min_le_of_right_le (div_le_div_of_nonneg_right (by linarith [hs.2]) hpos.le)
  · exact le_max_of_le_left (div_le_div_of_nonneg_right (by linarith [hs.1]) hpos.le)

private theorem bd_md_zero_decr {R D : ℝ → ℝ} {ρ : ℝ}
    (hRpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R ε)
    (hRv : ∀ c : ℝ, 0 < c → Tendsto (fun ε => R (c * ε) / R ε) (𝓝[>] 0) (𝓝 (c ^ ρ)))
    (hsand : ∀ d : ℝ, 1 < d → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      R (d * ε) - R ε ≤ (d - 1) * ε * D ε ∧ (d - 1) * ε * D ε ≤ d * (R ε - R (ε / d))) :
    Tendsto (fun ε => ε * D ε / R ε) (𝓝[>] 0) (𝓝 ρ) := by
  refine bd_md_zero hRv (fun d hd => ?_)
  filter_upwards [hsand d hd, hRpos] with ε hs hR
  have hd1 : d - 1 ≠ 0 := (sub_pos.mpr hd).ne'
  have hpos : 0 < (d - 1) * R ε := mul_pos (sub_pos.mpr hd) hR
  rw [bd_U_eq hR.ne', bd_L_eq hR.ne', bd_f_eq (x := ε * D ε) (r := R ε) hd1]
  constructor
  · exact min_le_of_left_le (div_le_div_of_nonneg_right (by linarith [hs.1]) hpos.le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right (by linarith [hs.2]) hpos.le)

private theorem bd_cmul_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun ε : ℝ => c * ε) := by fun_prop
    have h := (hcont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_pos hc hε

private theorem bd_exists_s0 {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ ε, 0 < ε → ε < s₀ → P ε := by
  obtain ⟨s₀, hs₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨s₀, hs₀, fun ε h0 h1 => hsub ⟨h0, h1⟩⟩

/-! ### Links with the integer law -/

section Links

variable (μ : PMF ℕ)

private theorem bd_summable_mom1
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure μ)) :
    Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal) := by
  rw [stepIntegerMeasure, integrable_map_measure (by fun_prop)
    (measurable_of_countable _).aemeasurable] at hint
  rw [← Measure.sum_smul_dirac μ.toMeasure] at hint
  have hs := hint.summable_of_dirac
  simpa only [Function.comp_apply, id_eq, Int.cast_natCast, Real.norm_natCast, mul_comm,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hs

private theorem bd_integrable_sq_iff :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ) ↔
      Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) := by
  rw [stepIntegerMeasure, integrable_map_measure (by fun_prop)
    (measurable_of_countable _).aemeasurable, integrable_pmf_iff]
  have hfun : ∀ k : ℕ, (μ k).toReal *
      ‖((fun z : ℤ => (z : ℝ) ^ 2) ∘ (fun k : ℕ => (k : ℤ))) k‖ =
        (k : ℝ) ^ 2 * (μ k).toReal := by
    intro k
    simp only [Function.comp_apply, Int.cast_natCast]
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  exact ⟨fun h => h.congr hfun, fun h => h.congr (fun k => (hfun k).symm)⟩

private theorem bd_mean_eq (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    mean (stepIntegerMeasure μ) = stepMean μ :=
  (stepMean_eq_randomWalkMean_of_summable μ hm1).symm

private theorem bd_mean_nonneg : 0 ≤ stepMean μ :=
  tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg

private theorem bd_gf_eq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    generatingFunction (stepIntegerMeasure μ) s = bdZ μ 0 s := by
  have hint : Integrable (fun k : ℕ => s ^ ((k : ℕ) : ℤ)) μ.toMeasure := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    filter_upwards with k
    rw [zpow_natCast, Real.norm_of_nonneg (pow_nonneg hs0 k)]
    exact pow_le_one₀ hs0 hs1.le
  unfold generatingFunction stepIntegerMeasure
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, PMF.integral_eq_tsum _ _ hint]
  unfold bdZ
  exact tsum_congr fun k => by rw [zpow_natCast, smul_eq_mul]; ring

private theorem bd_hnat : stepIntegerMeasure μ {z : ℤ | z < 0} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.of_discrete)]
  have h : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < 0} = ∅ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    change ¬ ((k : ℤ) < 0)
    omega
  rw [h, measure_empty]

private theorem bd_isProb : IsProbabilityMeasure (stepIntegerMeasure μ) := by
  unfold stepIntegerMeasure
  infer_instance

end Links

/-! ### Asymptotics at the radius -/

section Asymp

variable (μ : PMF ℕ) {α : ℝ} {L : ℝ → ℝ}

/-- The tilted mean at `b`. -/
private noncomputable def bdM (b : ℝ) : ℝ := bdZ μ 1 b / bdZ μ 0 b

/-- The tilted variance at `b`. -/
private noncomputable def bdV (b : ℝ) : ℝ :=
  bdZ μ 2 b / bdZ μ 0 b - (bdZ μ 1 b / bdZ μ 0 b) ^ 2

private theorem bd_R_eq_L (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    bdR μ ε = ε ^ α * L (1 / ε) := by
  have hexp := hgf.expansion (1 - ε) ⟨by linarith, by linarith⟩
  rw [bd_gf_eq μ (by linarith) (by linarith), bd_Z0_eq μ hm1 h0.le h1.le,
    bd_mean_eq μ hm1, sub_sub_cancel] at hexp
  linarith

private theorem bd_R_pos (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < bdR μ ε := by
  have hne : ∀ᶠ x in atTop, L x ≠ 0 := by
    have h2 := (hgf.slowlyVarying 2 two_pos).eventually (eventually_ne_nhds one_ne_zero)
    filter_upwards [h2] with x hx h0
    apply hx
    rw [h0, div_zero]
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually hne,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε hε01
  have hR0 := bd_R_nonneg μ hε01.1.le hε01.2.le
  rw [bd_R_eq_L μ hgf hm1 hε01.1 hε01.2, one_div] at hR0 ⊢
  exact lt_of_le_of_ne hR0 (mul_ne_zero (Real.rpow_pos_of_pos hε01.1 α).ne' hε).symm

private theorem bd_R_regvar (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε => bdR μ (c * ε) / bdR μ ε) (𝓝[>] 0) (𝓝 (c ^ α)) := by
  have hL := (hgf.slowlyVarying c⁻¹ (inv_pos.mpr hc)).comp tendsto_inv_nhdsGT_zero
  have h := hL.const_mul (c ^ α)
  rw [mul_one] at h
  refine h.congr' ?_
  have hm : (0 : ℝ) < min 1 (1 / c) := lt_min one_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
  have hcε1 : c * ε < 1 := by
    have h' := hε.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hc] at h'
    linarith
  have hcε0 : 0 < c * ε := mul_pos hc hε0
  have hεα : ε ^ α ≠ 0 := (Real.rpow_pos_of_pos hε0 α).ne'
  simp only [Function.comp_apply]
  rw [bd_R_eq_L μ hgf hm1 hcε0 hcε1, bd_R_eq_L μ hgf hm1 hε0 hε1,
    Real.mul_rpow hc.le hε0.le, one_div, one_div, mul_inv]
  have key : c ^ α * ε ^ α * L (c⁻¹ * ε⁻¹) / (ε ^ α * L ε⁻¹) =
      c ^ α * (L (c⁻¹ * ε⁻¹) / L ε⁻¹) := by
    rw [mul_comm (c ^ α) (ε ^ α), mul_assoc, mul_div_mul_left _ _ hεα, mul_div_assoc]
  exact key.symm

private theorem bd_A1 (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    Tendsto (fun ε => ε * bdD μ ε / bdR μ ε) (𝓝[>] 0) (𝓝 α) := by
  refine bd_md_zero_incr (bd_R_pos μ hgf hm1) (fun c hc => bd_R_regvar μ hgf hm1 hc)
    (fun d hd => ?_)
  have hd0 : 0 < d := by linarith
  have hd0' : d ≠ 0 := hd0.ne'
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / d by positivity)]
    with ε (hε : 0 < ε) hεd
  have hdε : d * ε ≤ 1 := by
    have h' := hεd.2
    rw [lt_div_iff₀ hd0] at h'
    linarith
  have hs1 := bd_R_sandwich μ hm1 hε hd.le hdε
  have hεd0 : 0 < ε / d := div_pos hε hd0
  have hdd : d * (ε / d) = ε := by field_simp
  have hs2 := bd_R_sandwich μ hm1 hεd0 hd.le (by rw [hdd]; nlinarith)
  rw [hdd] at hs2
  refine ⟨hs1.1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hs2.2 hd0.le
  calc d * (bdR μ ε - bdR μ (ε / d)) ≤ d * ((d - 1) * (ε / d) * bdD μ ε) := hmul
    _ = (d - 1) * ε * bdD μ ε := by
      rw [show d * ((d - 1) * (ε / d) * bdD μ ε) = (d - 1) * (d * (ε / d)) * bdD μ ε by ring,
        hdd]

private theorem bd_D_pos (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < bdD μ ε := by
  filter_upwards [(bd_A1 μ hgf hm1).eventually (lt_mem_nhds (by linarith : (0 : ℝ) < α)),
    bd_R_pos μ hgf hm1, self_mem_nhdsWithin] with ε hf hR (hε : 0 < ε)
  exact (mul_pos_iff_of_pos_left hε).mp ((div_pos_iff_of_pos_right hR).mp hf)

private theorem bd_D_regvar (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε => bdD μ (c * ε) / bdD μ ε) (𝓝[>] 0) (𝓝 (c ^ (α - 1))) := by
  have hA := bd_A1 μ hgf hm1
  have hAc := hA.comp (bd_cmul_tendsto hc)
  have hα0 : α ≠ 0 := by linarith
  have hlim := ((hAc.div hA hα0).mul (bd_R_regvar μ hgf hm1 hc)).div_const c
  rw [div_self hα0, one_mul, ← Real.rpow_sub_one hc.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [bd_R_pos μ hgf hm1, (bd_cmul_tendsto hc).eventually (bd_R_pos μ hgf hm1),
    bd_D_pos μ hgf hα hm1, self_mem_nhdsWithin] with ε hR hRc hD (hε : 0 < ε)
  have h1 := hR.ne'
  have h2 := hRc.ne'
  have h3 := hD.ne'
  have h4 := hε.ne'
  have h5 := hc.ne'
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp

private theorem bd_A2 (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    Tendsto (fun ε => ε * bdQ μ ε / bdD μ ε) (𝓝[>] 0) (𝓝 (α - 1)) := by
  refine bd_md_zero_decr (bd_D_pos μ hgf hα hm1) (fun c hc => bd_D_regvar μ hgf hα hm1 hc)
    (fun d hd => ?_)
  have hd0 : 0 < d := by linarith
  have hd0' : d ≠ 0 := hd0.ne'
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / d by positivity)]
    with ε (hε : 0 < ε) hεd
  have hdε : d * ε < 1 := by
    have h' := hεd.2
    rw [lt_div_iff₀ hd0] at h'
    linarith
  have hs1 := bd_D_sandwich μ hm1 hε hd.le hdε
  have hεd0 : 0 < ε / d := div_pos hε hd0
  have hdd : d * (ε / d) = ε := by field_simp
  have hs2 := bd_D_sandwich μ hm1 hεd0 hd.le (by rw [hdd]; nlinarith)
  rw [hdd] at hs2
  refine ⟨hs1.2, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hs2.1 hd0.le
  calc (d - 1) * ε * bdQ μ ε = d * ((d - 1) * (ε / d) * bdQ μ ε) := by
        rw [show d * ((d - 1) * (ε / d) * bdQ μ ε) = (d - 1) * (d * (ε / d)) * bdQ μ ε by ring,
          hdd]
    _ ≤ d * (bdD μ ε - bdD μ (ε / d)) := hmul

private theorem bd_Q_pos (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < bdQ μ ε := by
  filter_upwards [(bd_A2 μ hgf hα hm1).eventually (lt_mem_nhds (sub_pos.mpr hα)),
    bd_D_pos μ hgf hα hm1, self_mem_nhdsWithin] with ε hf hD (hε : 0 < ε)
  exact (mul_pos_iff_of_pos_left hε).mp ((div_pos_iff_of_pos_right hD).mp hf)

/-- The ratio `ρ ε = (α - 1) D ε / (ε Q ε)` tends to one. -/
private theorem bd_PQ (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    Tendsto (fun ε => (α - 1) * bdD μ ε / (ε * bdQ μ ε)) (𝓝[>] 0) (𝓝 1) := by
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => α - 1) (𝓝[>] 0) (𝓝 (α - 1))).div
    (bd_A2 μ hgf hα hm1) hα1
  rw [div_self hα1] at h
  exact h.congr (fun ε => div_div_eq_mul_div _ _ _)

/-- Uniform lower bounds for the tilted variance near the radius. -/
private theorem bd_lower_bounds (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0) :
    ∃ v₀ c₂ : ℝ, 0 < v₀ ∧ 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ε ≤ 1 / (2 * stepMean μ + 2) →
      1 / 2 ≤ bdZ μ 0 (1 - ε) ∧ v₀ ≤ bdV μ (1 - ε) ∧ c₂ * bdQ μ ε ≤ bdV μ (1 - ε) := by
  have hm0 : 0 ≤ stepMean μ := bd_mean_nonneg μ
  have haj : 0 < (μ j).toReal := ENNReal.toReal_pos hj (μ.apply_ne_top j)
  have hak : 0 < (μ k).toReal := ENNReal.toReal_pos hk (μ.apply_ne_top k)
  set v₀ := min ((μ j).toReal * (1 / 2) ^ j) ((μ k).toReal * (1 / 2) ^ k) / 2 with hv₀
  have hv₀pos : 0 < v₀ := by
    rw [hv₀]
    exact div_pos (lt_min (by positivity) (by positivity)) two_pos
  refine ⟨v₀, min (1 / 8) (v₀ / (32 * stepMean μ ^ 2 + 1)), hv₀pos,
    lt_min (by norm_num) (by positivity), fun ε hε0 hε2 hεm => ?_⟩
  have hb0 : 0 < 1 - ε := by linarith
  have hb1 : 1 - ε < 1 := by linarith
  have hZ0pos := bd_Z0_pos μ hb0 hb1
  have hZ01 := bd_Z0_le_one μ hb0.le hb1
  have hZ0half : 1 / 2 ≤ bdZ μ 0 (1 - ε) := by
    rw [bd_Z0_eq μ hm1 hε0.le (by linarith)]
    have hR := bd_R_nonneg μ hε0.le (by linarith : ε ≤ 1)
    have hmε : stepMean μ * ε ≤ 1 / 2 := by
      have h' : stepMean μ * ε ≤ stepMean μ * (1 / (2 * stepMean μ + 2)) :=
        mul_le_mul_of_nonneg_left hεm hm0
      have h'' : stepMean μ * (1 / (2 * stepMean μ + 2)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      linarith
    linarith
  have hVv : v₀ ≤ bdV μ (1 - ε) := by
    have h := bd_var_lower μ hb0 hb1 hjk
    have hj' : (μ j).toReal * (1 / 2) ^ j ≤ (μ j).toReal * (1 - ε) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) j) haj.le
    have hk' : (μ k).toReal * (1 / 2) ^ k ≤ (μ k).toReal * (1 - ε) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) k) hak.le
    have hmin := min_le_min hj' hk'
    unfold bdV
    rw [hv₀]
    linarith
  refine ⟨hZ0half, hVv, ?_⟩
  have hQ0 := bd_Q_nonneg μ (by linarith : ε ≤ 1)
  have hZ1 := bd_Z1_nonneg μ hb0.le
  have hZ1m := bd_Z1_le μ hm1 hb0.le hb1
  have hZ2 := bd_Z2_eq μ hε0 (by linarith)
  have hVQ : bdQ μ ε / 4 - 4 * stepMean μ ^ 2 ≤ bdV μ (1 - ε) := by
    unfold bdV
    have h1 : bdQ μ ε / 4 ≤ bdZ μ 2 (1 - ε) / bdZ μ 0 (1 - ε) := by
      rw [le_div_iff₀ hZ0pos, hZ2]
      have h14 : 1 / 4 ≤ (1 - ε) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hZ01 hQ0, mul_le_mul_of_nonneg_right h14 hQ0]
    have h2 : (bdZ μ 1 (1 - ε) / bdZ μ 0 (1 - ε)) ^ 2 ≤ 4 * stepMean μ ^ 2 := by
      have hM : bdZ μ 1 (1 - ε) / bdZ μ 0 (1 - ε) ≤ 2 * stepMean μ := by
        rw [div_le_iff₀ hZ0pos]
        nlinarith
      have hM0 : 0 ≤ bdZ μ 1 (1 - ε) / bdZ μ 0 (1 - ε) := div_nonneg hZ1 hZ0pos.le
      nlinarith
    linarith
  by_cases hQ : 32 * stepMean μ ^ 2 ≤ bdQ μ ε
  · calc min (1 / 8) (v₀ / (32 * stepMean μ ^ 2 + 1)) * bdQ μ ε ≤ 1 / 8 * bdQ μ ε :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hQ0
      _ ≤ bdQ μ ε / 4 - 4 * stepMean μ ^ 2 := by linarith
      _ ≤ _ := hVQ
  · push Not at hQ
    calc min (1 / 8) (v₀ / (32 * stepMean μ ^ 2 + 1)) * bdQ μ ε ≤
          v₀ / (32 * stepMean μ ^ 2 + 1) * bdQ μ ε :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hQ0
      _ ≤ v₀ / (32 * stepMean μ ^ 2 + 1) * (32 * stepMean μ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = v₀ := by field_simp
      _ ≤ _ := hVv

private theorem bd_Z0_tendsto (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    Tendsto (fun ε => bdZ μ 0 (1 - ε)) (𝓝[>] 0) (𝓝 1) := by
  have hD := bd_D_tendsto μ hm1
  have hR : Tendsto (bdR μ) (𝓝[>] 0) (𝓝 0) := by
    have hεD : Tendsto (fun ε => ε * bdD μ ε) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuous_id.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul hD
      simpa using h
    refine squeeze_zero' ?_ ?_ hεD
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      exact bd_R_nonneg μ hε.1.le hε.2.le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      exact bd_R_le μ hm1 hε.1.le hε.2.le
  have hlin : Tendsto (fun ε : ℝ => 1 - stepMean μ * ε) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ => 1 - stepMean μ * ε) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have h := hlin.add hR
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  exact (bd_Z0_eq μ hm1 hε.1.le hε.2.le).symm

private theorem bd_Z1_tendsto (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    Tendsto (fun ε => bdZ μ 1 (1 - ε)) (𝓝[>] 0) (𝓝 (stepMean μ)) := by
  have hD := bd_D_tendsto μ hm1
  have hlin : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ => 1 - ε) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have h := hlin.mul ((tendsto_const_nhds : Tendsto (fun _ : ℝ => stepMean μ) (𝓝[>] 0)
    (𝓝 (stepMean μ))).sub hD)
  rw [one_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  exact (bd_Z1_eq μ hm1 hε.1.le hε.2.le).symm

private theorem bd_Rdiv_tendsto (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal) :
    Tendsto (fun ε => bdR μ ε / ε) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (bd_D_tendsto μ hm1)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    exact div_nonneg (bd_R_nonneg μ hε.1.le hε.2.le) hε.1.le
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    rw [div_le_iff₀ hε.1, mul_comm]
    exact bd_R_le μ hm1 hε.1.le hε.2.le

/-- **Core of the scale theorem.** As the tilt tends to the radius,
`(α - 1) (m - M) / (ε V) → 1`. -/
private theorem bd_G1C (hgf : IsGeneratingFunctionStable (stepIntegerMeasure μ) α L)
    (hα : 1 < α) (hm1 : Summable fun k : ℕ => (k : ℝ) * (μ k).toReal)
    {j k : ℕ} (hjk : j ≠ k) (hj : μ j ≠ 0) (hk : μ k ≠ 0) :
    Tendsto (fun ε => (α - 1) * (stepMean μ - bdM μ (1 - ε)) / (ε * bdV μ (1 - ε)))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨v₀, c₂, hv₀, hc₂, hlow⟩ := bd_lower_bounds μ hm1 hjk hj hk
  have hm0 : 0 ≤ stepMean μ := bd_mean_nonneg μ
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min (1 / 2) (1 / (2 * stepMean μ + 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (by positivity : (0 : ℝ) < 1 / (2 * stepMean μ + 2)))] with ε hε using hε.2
  set κ : ℝ → ℝ := fun ε => ((α - 1) * (stepMean μ - stepMean μ ^ 2) +
    (α - 1) * stepMean μ * (bdR μ ε / ε)) /
    bdZ μ 0 (1 - ε) - bdZ μ 1 (1 - ε) / bdZ μ 0 (1 - ε) +
      (bdZ μ 1 (1 - ε) / bdZ μ 0 (1 - ε)) ^ 2 with hκ
  have hκlim : Tendsto κ (𝓝[>] 0)
      (𝓝 ((α - 1) * (stepMean μ - stepMean μ ^ 2) - stepMean μ + stepMean μ ^ 2)) := by
    have hZ0 := bd_Z0_tendsto μ hm1
    have hZ1 := bd_Z1_tendsto μ hm1
    have hRd := bd_Rdiv_tendsto μ hm1
    have hM := hZ1.div hZ0 one_ne_zero
    have hc : Tendsto (fun _ : ℝ => (α - 1) * (stepMean μ - stepMean μ ^ 2)) (𝓝[>] 0)
        (𝓝 ((α - 1) * (stepMean μ - stepMean μ ^ 2))) := tendsto_const_nhds
    have h := (((hc.add (hRd.const_mul ((α - 1) * stepMean μ))).div hZ0
      one_ne_zero).sub hM).add (hM.pow 2)
    simp only [mul_zero, add_zero, div_one] at h
    exact h
  set ρ : ℝ → ℝ := fun ε => (α - 1) * bdD μ ε / (ε * bdQ μ ε) with hρ
  have hρlim := bd_PQ μ hgf hα hm1
  -- the main identity
  have hid : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (α - 1) * (stepMean μ - bdM μ (1 - ε)) / (ε * bdV μ (1 - ε)) - 1 =
        (1 - ε) * bdQ μ ε / (bdZ μ 0 (1 - ε) * bdV μ (1 - ε)) * (ρ ε - 1 + ε) +
          κ ε / bdV μ (1 - ε) := by
    filter_upwards [hsmall, self_mem_nhdsWithin, bd_Q_pos μ hgf hα hm1] with ε hε (hε0 : 0 < ε)
      hQ
    have hε2 : ε ≤ 1 / 2 := hε.le.trans (min_le_left _ _)
    have hεm : ε ≤ 1 / (2 * stepMean μ + 2) := hε.le.trans (min_le_right _ _)
    obtain ⟨hZhalf, hVv, -⟩ := hlow ε hε0 hε2 hεm
    have hZ0 : bdZ μ 0 (1 - ε) ≠ 0 := by linarith
    have hV : bdV μ (1 - ε) ≠ 0 := by linarith
    have hεne : ε ≠ 0 := hε0.ne'
    have hQne : bdQ μ ε ≠ 0 := hQ.ne'
    have hmz : stepMean μ * bdZ μ 0 (1 - ε) - bdZ μ 1 (1 - ε) =
        (1 - ε) * bdD μ ε + ε * (stepMean μ - stepMean μ ^ 2) + stepMean μ * bdR μ ε := by
      rw [bd_Z0_eq μ hm1 hε0.le (by linarith), bd_Z1_eq μ hm1 hε0.le (by linarith)]
      ring
    have hV' : bdV μ (1 - ε) = ((1 - ε) ^ 2 * bdQ μ ε + bdZ μ 1 (1 - ε)) / bdZ μ 0 (1 - ε) -
        (bdZ μ 1 (1 - ε) / bdZ μ 0 (1 - ε)) ^ 2 := by
      unfold bdV
      rw [bd_Z2_eq μ hε0 (by linarith)]
    have hMeq : stepMean μ - bdM μ (1 - ε) =
        (stepMean μ * bdZ μ 0 (1 - ε) - bdZ μ 1 (1 - ε)) / bdZ μ 0 (1 - ε) := by
      unfold bdM
      field_simp
    have hXV : (α - 1) * (stepMean μ - bdM μ (1 - ε)) - ε * bdV μ (1 - ε) =
        ε * ((1 - ε) * bdQ μ ε * (ρ ε - 1 + ε) / bdZ μ 0 (1 - ε) + κ ε) := by
      rw [hMeq, hmz, hV']
      simp only [hρ, hκ]
      field_simp
      ring
    rw [div_sub_one (mul_ne_zero hεne hV), hXV]
    field_simp
  -- bounding the error
  have hκV : Tendsto (fun ε => κ ε / bdV μ (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
    rcases (@IsGeneratingFunctionStable.le_two _ _ _ (bd_isProb μ) hgf (bd_hnat μ)).lt_or_eq with
        h2 | h2
    · have hns : ¬ Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) := by
        intro hs
        have := @IsGeneratingFunctionStable.eq_two_of_integrable_sq _ _ _ (bd_isProb μ) hgf
          (bd_hnat μ) ((bd_integrable_sq_iff μ).mpr hs)
        linarith
      have hQtop := bd_Q_tendsto_atTop μ hm1 hns
      have hVtop : Tendsto (fun ε => bdV μ (1 - ε)) (𝓝[>] 0) atTop := by
        have h' := hQtop.const_mul_atTop hc₂
        refine tendsto_atTop_mono' _ ?_ h'
        filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
        exact (hlow ε hε0 (hε.le.trans (min_le_left _ _)) (hε.le.trans (min_le_right _ _))).2.2
      exact hκlim.div_atTop hVtop
    · have hκ0 : Tendsto κ (𝓝[>] 0) (𝓝 0) := by
        rw [h2] at hκlim
        convert hκlim using 2
        ring
      have hb : Tendsto (fun ε => ‖κ ε‖ / v₀) (𝓝[>] 0) (𝓝 0) := by
        simpa using hκ0.norm.div_const v₀
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
      have hVv := (hlow ε hε0 (hε.le.trans (min_le_left _ _))
        (hε.le.trans (min_le_right _ _))).2.1
      rw [norm_div, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ bdV μ (1 - ε))]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hv₀ hVv
  have hρ0 : Tendsto (fun ε => ρ ε - 1 + ε) (𝓝[>] 0) (𝓝 0) := by
    have h := (hρlim.sub_const 1).add ((continuous_id.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    simpa using h
  have hfirst : Tendsto (fun ε => (1 - ε) * bdQ μ ε / (bdZ μ 0 (1 - ε) * bdV μ (1 - ε)) *
      (ρ ε - 1 + ε)) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun ε => 2 / c₂ * ‖ρ ε - 1 + ε‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using hρ0.norm.const_mul (2 / c₂)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
    obtain ⟨hZhalf, hVv, hVQ⟩ := hlow ε hε0 (hε.le.trans (min_le_left _ _))
      (hε.le.trans (min_le_right _ _))
    have hQ0 := bd_Q_nonneg μ (by linarith [hε.trans_le (min_le_left _ _)] : ε ≤ 1)
    have hVpos : 0 < bdV μ (1 - ε) := by linarith
    have hε1 : 1 - ε ≤ 1 := by linarith
    have hε1' : 0 ≤ 1 - ε := by linarith [hε.trans_le (min_le_left _ _)]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hZpos : 0 < bdZ μ 0 (1 - ε) := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hε1' hQ0) (mul_pos hZpos hVpos).le),
      div_le_iff₀ (mul_pos hZpos hVpos)]
    have hq : (1 - ε) * bdQ μ ε ≤ bdQ μ ε := mul_le_of_le_one_left hQ0 hε1
    have hq2 : c₂ * bdQ μ ε ≤ bdV μ (1 - ε) := hVQ
    have hz : 1 ≤ 2 * bdZ μ 0 (1 - ε) := by linarith
    calc (1 - ε) * bdQ μ ε ≤ bdQ μ ε := hq
      _ ≤ 2 / c₂ * (bdZ μ 0 (1 - ε) * bdV μ (1 - ε)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₂]
        nlinarith [mul_le_mul_of_nonneg_left hz hVpos.le]
  have hsum := hfirst.add hκV
  rw [add_zero] at hsum
  have hfin := (hsum.congr' (hid.mono fun ε h => h.symm)).add_const 1
  simpa using hfin

end Asymp

end BGW.Probability.BridgeConvergence
