/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.Norming
import all BGW.StableTrees.Attraction.GeneratingFunctionSourceAux
import BGW.StableTrees.Attraction.TailTransfer
import all BGW.StableTrees.Attraction.GeneratingFunctionSourceAuxScale

/-!
# Attraction from a probability generating function

This module translates the probability-generating-function hypothesis used in the source
into the canonical stable-attraction interface. It also identifies the printed finite- and
infinite-variance normings with the library's canonical norming.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-! ### §A. The generating-function hypothesis -/

namespace BGW.StableTrees.Attraction

open BGW.Probability.RandomWalk (mean variance)
open BGW.Analysis.RegularVariation (SlowlyVarying)
open LaplaceExpansion (centeredLaplace)

/-- The generating function `G(s) = E[s^ξ] = ∫ s ^ z dν(z)` of an integer law, with integer
powers. On natural support and `s ∈ [0, 1]` it is the probability generating function; outside
that range it is a totalized value with no asserted meaning. The Bochner-zero convention gives
`G(s) = 0` when the integrand is nonintegrable. -/
noncomputable def generatingFunction (ν : Measure ℤ) (s : ℝ) : ℝ :=
  ∫ z, s ^ z ∂ν
/-- A probability law has `G(1) = 1`. -/
@[simp]
theorem generatingFunction_one (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    generatingFunction ν 1 = 1 := by
  simp [generatingFunction]

/-- The source's domain-of-attraction hypothesis ([KortchemskiMarzouk2021], eq. (attraction)):
`L` is slowly varying and `G(s) = 1 - m + m s + (1 - s)^α L(1/(1 - s))` for every `s ∈ (0, 1)`,
where `m = mean ν`. The mean is the Bochner value, hence `0` when the first moment is
nonintegrable; for probability laws with natural support, `.integrable` excludes this case when
`1 < α` (so nonintegrability implies `α ≤ 1`). For the optional printed endpoint `s = 0`,
setting `L 1 := generatingFunction ν 0 - 1 + mean ν` recovers the equation and changes no tail
condition.
Natural support, integrability and the index range are not part of this predicate. -/
structure IsGeneratingFunctionStable (ν : Measure ℤ) (α : ℝ) (L : ℝ → ℝ) : Prop where
  /-- The factor is ratio slowly varying. -/
  slowlyVarying : SlowlyVarying L
  /-- The generating-function expansion holds at every `s ∈ (0, 1)`. -/
  expansion : ∀ s ∈ Ioo (0 : ℝ) 1, generatingFunction ν s =
    1 - mean ν + mean ν * s + (1 - s) ^ α * L (1 / (1 - s))

/-- The centered Laplace transform is the generating function at `e^{-s}`, recentred:
`E[e^{-s(ξ - m)}] = e^{s m} G(e^{-s})`. Each Bochner integral is `0` when its integrand is
nonintegrable. This holds for every integer law and every `s`. -/
theorem centeredLaplace_eq_generatingFunction (ν : Measure ℤ) (s : ℝ) :
    centeredLaplace ν s = Real.exp (s * mean ν) * generatingFunction ν (Real.exp (-s)) := by
  rw [LaplaceExpansion.centeredLaplace_eq]
  unfold generatingFunction
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simpa [zsmul_eq_mul, mul_comm] using
    (Real.expMonoidHom.map_zpow (Multiplicative.ofAdd (-s)) z)

namespace IsGeneratingFunctionStable

variable {ν : Measure ℤ} {α : ℝ} {L : ℝ → ℝ}
/-- The expansion determines `L` on `(1, ∞)`: `L(x) = x^α (G(1 - 1/x) - 1 + m/x)`. -/
theorem slowFactor_eq (hgf : IsGeneratingFunctionStable ν α L) {x : ℝ} (hx : 1 < x) :
    L x = x ^ α * (generatingFunction ν (1 - x⁻¹) - 1 + mean ν * x⁻¹) := by
  have hx0 : 0 < x := by linarith
  have hs : 1 - x⁻¹ ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · simpa only [sub_pos] using (inv_lt_one₀ hx0).2 hx
    · exact sub_lt_self _ (inv_pos.2 hx0)
  have h := hgf.expansion (1 - x⁻¹) hs
  have hsub : 1 - (1 - x⁻¹) = x⁻¹ := by ring
  have harg : 1 / (1 - (1 - x⁻¹)) = x := by
    rw [hsub]
    simp
  rw [hsub] at h
  simp only [one_div, inv_inv] at h
  rw [Real.inv_rpow hx0.le] at h
  have hxi : x ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  calc
    L x = x ^ α * ((x ^ α)⁻¹ * L x) := by field_simp
    _ = x ^ α * (generatingFunction ν (1 - x⁻¹) - 1 + mean ν * x⁻¹) := by
      rw [h]
      field_simp
      ring

private theorem eventually_slowFactor_ne_zero (hgf : IsGeneratingFunctionStable ν α L) :
    ∀ᶠ x : ℝ in atTop, L x ≠ 0 := by
  have h := hgf.slowlyVarying 1 one_pos
  have hp : ∀ᶠ x in atTop, 0 < L (1 * x) / L x :=
    h.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hp] with x hx
  intro hzero
  simp [hzero] at hx

private theorem factorial_nonneg {ν : Measure ℤ} (hnat : ν {z : ℤ | z < 0} = 0) :
    0 ≤ᵐ[ν] fun z : ℤ => (z : ℝ) * ((z : ℝ) - 1) / 2 := by
  filter_upwards [GeneratingFunctionSourceAux.ae_natural hnat] with z hz
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  simp only [Int.cast_natCast]
  cases k with
  | zero => simp
  | succ k =>
    norm_num [Nat.cast_succ]
    positivity

private theorem tendsto_remainder_div_sq_atTop_of_not_integrable_sq {ν : Measure ℤ}
    [IsProbabilityMeasure ν] (hnat : ν {z : ℤ | z < 0} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    Tendsto (fun x : ℝ => ∫ z : ℤ,
      (((1 - x⁻¹) ^ z - 1 + x⁻¹ * (z : ℝ)) / (x⁻¹) ^ 2) ∂ν) atTop atTop := by
  let F : ℝ → ℤ → ℝ := fun x z =>
    ((1 - x⁻¹) ^ z - 1 + x⁻¹ * (z : ℝ)) / (x⁻¹) ^ 2
  let K : ℤ → ℝ := fun z => (z : ℝ) * ((z : ℝ) - 1) / 2
  have hx : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  have hxi : ∀ᶠ x : ℝ in atTop, Integrable (F x) ν := by
    filter_upwards [hx] with x hx
    have hx0 : 0 < x := by linarith
    have hs : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact sub_nonneg.2 ((inv_le_one₀ hx0).2 hx.le)
      · exact sub_le_self _ (inv_nonneg.2 hx0.le)
    exact ((GeneratingFunctionSourceAux.integrable_zpow_of_natural hnat hs).sub
      (integrable_const 1)).add (hint.const_mul x⁻¹) |>.div_const ((x⁻¹) ^ 2)
  have hxn : ∀ᶠ x : ℝ in atTop, 0 ≤ᵐ[ν] F x := by
    filter_upwards [hx] with x hx
    have hx0 : 0 < x := by linarith
    have hu0 : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
    have hu1 : x⁻¹ ≤ 1 := (inv_le_one₀ hx0).2 hx.le
    filter_upwards [GeneratingFunctionSourceAux.ae_natural hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simp only [F, zpow_natCast, Int.cast_natCast]
    have hb := GeneratingFunctionSourceAux.one_sub_pow_remainder_bounds hu0 hu1 k
    have hb0 : 0 ≤ (1 - x⁻¹) ^ k - 1 + x⁻¹ * (k : ℝ) := by
      simpa only [mul_comm] using hb.1
    exact div_nonneg hb0 (sq_nonneg _)
  have hpoint : ∀ᵐ z : ℤ ∂ν, Tendsto (fun x : ℝ => F x z) atTop (𝓝 (K z)) := by
    have hu : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hu0 : ∀ᶠ x : ℝ in atTop, x⁻¹ ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact inv_ne_zero hx.ne'
    filter_upwards [GeneratingFunctionSourceAux.ae_natural hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simpa only [F, K, zpow_natCast, Int.cast_natCast, mul_comm] using
      GeneratingFunctionSourceAux.tendsto_one_sub_pow_remainder_div_sq hu hu0 k
  have hfatou : (∫⁻ z : ℤ, ENNReal.ofReal (K z) ∂ν) ≤
      liminf (fun x : ℝ => ∫⁻ z : ℤ, ENNReal.ofReal (F x z) ∂ν) atTop := by
    calc
      _ = ∫⁻ z : ℤ, liminf (fun x : ℝ => ENNReal.ofReal (F x z)) atTop ∂ν :=
        lintegral_congr_ae (hpoint.mono fun z hz => (ENNReal.tendsto_ofReal hz).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le fun x => by fun_prop
  by_contra hnot
  rw [tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  have hfreq : ∃ᶠ x : ℝ in atTop, (∫ z, F x z ∂ν) < M :=
    (frequently_atTop.2 hM).and_eventually (hx.and (hxi.and hxn)) |>.mono
      fun x hx => hx.1
  have hbound : liminf (fun x : ℝ => ∫⁻ z : ℤ, ENNReal.ofReal (F x z) ∂ν) atTop ≤
      ENNReal.ofReal M := by
    apply liminf_le_of_frequently_le'
    apply (hfreq.and_eventually (hxi.and hxn)).mono
    intro x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hx.2.1 hx.2.2]
    exact ENNReal.ofReal_le_ofReal hx.1.le
  have hKtop : (∫⁻ z : ℤ, ENNReal.ofReal (K z) ∂ν) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfatou.trans hbound)
  have hKi : Integrable K ν := by
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (factorial_nonneg hnat)).2 ?_⟩
    exact lt_top_iff_ne_top.2 hKtop
  apply hsq
  convert (hKi.const_mul 2).add hint using 1
  funext z
  dsimp [K]
  ring

private theorem slowFactor_div_rpow_eq_remainder {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) {x : ℝ} (hx : 1 < x) :
    L x / x ^ (α - 2) = ∫ z : ℤ,
      (((1 - x⁻¹) ^ z - 1 + x⁻¹ * (z : ℝ)) / (x⁻¹) ^ 2) ∂ν := by
  have hx0 : 0 < x := by linarith
  have hs : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.2 ((inv_le_one₀ hx0).2 hx.le)
    · exact sub_le_self _ (inv_nonneg.2 hx0.le)
  have hrem : (∫ z : ℤ, (1 - x⁻¹) ^ z ∂ν) - 1 + mean ν * x⁻¹ =
      ∫ z : ℤ, ((1 - x⁻¹) ^ z - 1 + x⁻¹ * (z : ℝ)) ∂ν := by
    convert GeneratingFunctionSourceAux.remainder_eq_integral hnat hint hs using 1 <;> ring_nf
  rw [hgf.slowFactor_eq hx, generatingFunction, hrem, integral_div]
  have hpow : x ^ α / x ^ (α - 2) = x ^ (2 : ℝ) := by
    rw [← Real.rpow_sub hx0]
    congr 1
    ring
  set I := ∫ z : ℤ, ((1 - x⁻¹) ^ z - 1 + x⁻¹ * (z : ℝ)) ∂ν
  calc
    x ^ α * I / x ^ (α - 2) = I * (x ^ α / x ^ (α - 2)) := by ring
    _ = I * x ^ (2 : ℝ) := by rw [hpow]
    _ = I / (x⁻¹) ^ 2 := by
      rw [Real.rpow_two]
      field_simp
private theorem factorialMoment_pos {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    0 < ∫ z : ℤ, (z : ℝ) * ((z : ℝ) - 1) / 2 ∂ν := by
  have hn : 0 ≤ ∫ z : ℤ, (z : ℝ) * ((z : ℝ) - 1) / 2 ∂ν :=
    integral_nonneg_of_ae (factorial_nonneg hnat)
  apply lt_of_le_of_ne hn
  intro hzero
  have hi : Integrable (fun z : ℤ => (z : ℝ) * ((z : ℝ) - 1) / 2) ν := by
    convert (hsq.sub hint).div_const 2 using 1
    funext z
    simp only [Pi.sub_apply]
    ring
  have hz := (integral_eq_zero_iff_of_nonneg_ae (factorial_nonneg hnat) hi).1 hzero.symm
  have hrem : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      (∫ z : ℤ, s ^ z ∂ν) - 1 + mean ν * (1 - s) = 0 := by
    intro s hs
    rw [GeneratingFunctionSourceAux.remainder_eq_integral hnat hint hs]
    have heq : (fun z : ℤ => s ^ z - 1 + (1 - s) * (z : ℝ)) =ᵐ[ν] 0 := by
      filter_upwards [hz, GeneratingFunctionSourceAux.ae_natural hnat] with z hz hznat
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hznat
      simp only [Int.cast_natCast] at hz
      simp only [Pi.zero_apply, zpow_natCast, Int.cast_natCast]
      have hk : k = 0 ∨ k = 1 := by
        have hk' : (k : ℝ) * ((k : ℝ) - 1) = 0 := by
          have h := congrArg (fun y : ℝ => y * 2) hz
          norm_num at h ⊢
          exact h
        rcases mul_eq_zero.mp hk' with hk0 | hk1
        · exact Or.inl (by exact_mod_cast hk0)
        · exact Or.inr (by exact_mod_cast sub_eq_zero.mp hk1)
      rcases hk with rfl | rfl <;> simp
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae heq
  have hLzero : ∀ᶠ x : ℝ in atTop, L x = 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [hgf.slowFactor_eq hx]
    have hs : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 := by
      have hx0 : 0 < x := by linarith
      exact ⟨sub_nonneg.2 ((inv_le_one₀ hx0).2 hx.le),
        sub_le_self _ (inv_nonneg.2 hx0.le)⟩
    rw [generatingFunction]
    have hrem' : (∫ z : ℤ, (1 - x⁻¹) ^ z ∂ν) - 1 + mean ν * x⁻¹ = 0 := by
      convert hrem _ hs using 1
      ring_nf
    rw [hrem', mul_zero]
  obtain ⟨x, hx0, hx⟩ := (hLzero.and (eventually_slowFactor_ne_zero hgf)).exists
  exact hx hx0

private theorem index_eq_two_of_integrable_sq_aux {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) : α = 2 := by
  let U : ℝ → ℝ := fun x => x ^ (α - 2)
  have hU : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying U (α - 2) := by
    constructor
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact Real.rpow_pos_of_pos hx _
    · intro c hc
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp [U]
      rw [Real.mul_rpow hc.le hx.le,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne']
  have hu : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hu0 : ∀ᶠ x : ℝ in atTop, 0 < x⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact inv_pos.2 hx
  have hu1 : ∀ᶠ x : ℝ in atTop, x⁻¹ ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (inv_le_one₀ (by linarith)).2 hx
  have hR := GeneratingFunctionSourceAux.tendsto_integral_remainder_div_sq hnat hsq hu hu0 hu1
  have hC := factorialMoment_pos hgf hnat hint hsq
  have hlink : ∀ᶠ x : ℝ in atTop, L x / U x = ∫ z : ℤ,
      (((1 - x⁻¹) ^ z - 1 + x⁻¹ * (z : ℝ)) / (x⁻¹) ^ 2) ∂ν := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact slowFactor_div_rpow_eq_remainder hgf hnat hint hx
  have hlim : Tendsto (fun x => L x / U x) atTop
      (𝓝 (∫ z : ℤ, (z : ℝ) * ((z : ℝ) - 1) / 2 ∂ν)) :=
    hR.congr' (hlink.mono fun x hx => hx.symm)
  have hreg := BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying.of_ratio
    hU hC hlim
  have hreg0 : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying L 0 := by
    constructor
    · exact hreg.1
    · intro c hc
      simpa using hgf.slowlyVarying c hc
  have heq := tendsto_nhds_unique (hreg.2 2 (by norm_num)) (hreg0.2 2 (by norm_num))
  have he : α - 2 = 0 := by
    apply (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).1
    simpa using heq
  linarith

private noncomputable def slowTail (L : ℝ → ℝ) : ℝ → ℝ :=
  (Ioi 1).piecewise L (fun _ => 1)

private theorem slowTail_data {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) :
    Measurable (slowTail L) ∧ (∀ x, 0 < x → 0 ≤ slowTail L x) ∧
      SlowlyVarying (slowTail L) := by
  have hcont : ContinuousOn L (Ioi 1) := by
    have hG : ContinuousOn (fun x : ℝ => generatingFunction ν (1 - x⁻¹)) (Ioi 1) := by
      have hi : ContinuousOn (fun x : ℝ => 1 - x⁻¹) (Ioi 1) :=
        continuousOn_const.sub (continuousOn_id.inv₀ fun x hx =>
          ne_of_gt (lt_trans zero_lt_one hx))
      apply GeneratingFunctionSourceAux.continuousOn_integral_zpow hnat |>.comp hi
      intro x hx
      change 1 < x at hx
      exact ⟨sub_pos.2 ((inv_lt_one₀ (by linarith)).2 hx),
        sub_lt_self _ (inv_pos.2 (by linarith))⟩
    have hiInv : ContinuousOn (fun x : ℝ => x⁻¹) (Ioi 1) := by
      exact continuousOn_id.inv₀ fun x hx => ne_of_gt (lt_trans zero_lt_one hx)
    have hpow : ContinuousOn (fun x : ℝ => x ^ α) (Ioi 1) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (lt_trans zero_lt_one hx))
    have hright : ContinuousOn (fun x : ℝ => x ^ α *
        (generatingFunction ν (1 - x⁻¹) - 1 + mean ν * x⁻¹)) (Ioi 1) :=
      hpow.mul ((hG.sub continuousOn_const).add (continuousOn_const.mul hiInv))
    exact hright.congr fun x hx => hgf.slowFactor_eq hx
  have hmeas : Measurable (slowTail L) := by
    exact hcont.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hnn : ∀ x, 0 < x → 0 ≤ slowTail L x := by
    intro x hx
    by_cases hx1 : 1 < x
    · have hs : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.2 ((inv_le_one₀ hx).2 hx1.le), sub_le_self _ (inv_nonneg.2 hx.le)⟩
      simp only [slowTail, Set.piecewise, show x ∈ Ioi (1 : ℝ) from hx1, ↓reduceIte]
      rw [hgf.slowFactor_eq hx1]
      have hrem : 0 ≤ generatingFunction ν (1 - x⁻¹) - 1 + mean ν * x⁻¹ := by
        unfold generatingFunction
        convert GeneratingFunctionSourceAux.remainder_nonneg hnat hint hs using 1
        ring_nf
      exact mul_nonneg (Real.rpow_nonneg hx.le _) hrem
    · simp [slowTail, hx1]
  have hslow : SlowlyVarying (slowTail L) := by
    intro c hc
    apply (hgf.slowlyVarying c hc).congr'
    filter_upwards [eventually_gt_atTop (max 1 c⁻¹)] with x hx
    have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
    have hcx : 1 < c * x := by
      have hxc : c⁻¹ < x := (le_max_right _ _).trans_lt hx
      rw [inv_eq_one_div] at hxc
      have hcx' := (div_lt_iff₀ hc).1 hxc
      simpa only [mul_comm] using hcx'
    simp [slowTail, Set.piecewise, show x ∈ Ioi (1 : ℝ) from hx1,
      show c * x ∈ Ioi (1 : ℝ) from hcx]
  exact ⟨hmeas, hnn, hslow⟩

private theorem tendsto_mean_remainder_atTop_of_not_integrable {ν : Measure ℤ}
    [IsProbabilityMeasure ν] (hnat : ν {z : ℤ | z < 0} = 0)
    (hint : ¬ Integrable (fun z : ℤ => (z : ℝ)) ν) :
    Tendsto (fun x : ℝ => x * (1 - generatingFunction ν (1 - x⁻¹))) atTop atTop := by
  let F : ℝ → ℤ → ℝ := fun x z => (1 - (1 - x⁻¹) ^ z) / x⁻¹
  let K : ℤ → ℝ := fun z => (z : ℝ)
  have hx : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  have hxi : ∀ᶠ x : ℝ in atTop, Integrable (F x) ν := by
    filter_upwards [hx] with x hx
    have hx0 : 0 < x := by linarith
    have hs : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 ((inv_le_one₀ hx0).2 hx.le), sub_le_self _ (inv_nonneg.2 hx0.le)⟩
    exact ((integrable_const 1).sub
      (GeneratingFunctionSourceAux.integrable_zpow_of_natural hnat hs)).div_const x⁻¹
  have hxn : ∀ᶠ x : ℝ in atTop, 0 ≤ᵐ[ν] F x := by
    filter_upwards [hx] with x hx
    have hx0 : 0 < x := by linarith
    have hi : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
    filter_upwards [GeneratingFunctionSourceAux.ae_natural hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simp only [F, zpow_natCast]
    exact div_nonneg (sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2
      ((inv_le_one₀ hx0).2 hx.le)) (sub_le_self _ hi))) hi
  have hpoint : ∀ᵐ z : ℤ ∂ν, Tendsto (fun x : ℝ => F x z) atTop (𝓝 (K z)) := by
    have hu : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hu0 : ∀ᶠ x : ℝ in atTop, x⁻¹ ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact inv_ne_zero hx.ne'
    filter_upwards [GeneratingFunctionSourceAux.ae_natural hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simpa only [F, K, zpow_natCast, Int.cast_natCast] using
      GeneratingFunctionSourceAux.tendsto_one_sub_pow_div hu hu0 k
  have hfatou : (∫⁻ z : ℤ, ENNReal.ofReal (K z) ∂ν) ≤
      liminf (fun x : ℝ => ∫⁻ z : ℤ, ENNReal.ofReal (F x z) ∂ν) atTop := by
    calc
      _ = ∫⁻ z : ℤ, liminf (fun x : ℝ => ENNReal.ofReal (F x z)) atTop ∂ν :=
        lintegral_congr_ae (hpoint.mono fun z hz => (ENNReal.tendsto_ofReal hz).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le fun x => by fun_prop
  have hdiv : Tendsto (fun x : ℝ => ∫ z, F x z ∂ν) atTop atTop := by
    by_contra hnot
    rw [tendsto_atTop_atTop] at hnot
    push Not at hnot
    obtain ⟨M, hM⟩ := hnot
    have hfreq : ∃ᶠ x : ℝ in atTop, (∫ z, F x z ∂ν) < M :=
      (frequently_atTop.2 hM).and_eventually (hx.and (hxi.and hxn)) |>.mono
        fun x hx => hx.1
    have hbound : liminf (fun x : ℝ => ∫⁻ z : ℤ, ENNReal.ofReal (F x z) ∂ν) atTop ≤
        ENNReal.ofReal M := by
      apply liminf_le_of_frequently_le'
      apply (hfreq.and_eventually (hxi.and hxn)).mono
      intro x hx
      rw [← ofReal_integral_eq_lintegral_ofReal hx.2.1 hx.2.2]
      exact ENNReal.ofReal_le_ofReal hx.1.le
    have hKtop : (∫⁻ z : ℤ, ENNReal.ofReal (K z) ∂ν) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfatou.trans hbound)
    apply hint
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal ?_).2 (lt_top_iff_ne_top.2 hKtop)⟩
    filter_upwards [GeneratingFunctionSourceAux.ae_natural hnat] with z hz
    change (0 : ℝ) ≤ (z : ℝ)
    exact_mod_cast hz
  apply hdiv.congr'
  filter_upwards [hx] with x hx
  have hx0 : 0 < x := by linarith
  have hs : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 ((inv_le_one₀ hx0).2 hx.le), sub_le_self _ (inv_nonneg.2 hx0.le)⟩
  have hi := GeneratingFunctionSourceAux.integrable_zpow_of_natural hnat hs
  dsimp only [F]
  rw [integral_div, integral_sub (integrable_const 1) hi]
  simp only [integral_const, probReal_univ, one_smul, generatingFunction]
  field_simp
private theorem slowNegTail_data {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0)
    (hmean : mean ν = 0) :
    Measurable (slowTail (-L)) ∧ (∀ x, 0 < x → 0 ≤ slowTail (-L) x) ∧
      SlowlyVarying (slowTail (-L)) := by
  have hform : ∀ x : ℝ, 1 < x → -L x =
      x ^ α * (1 - generatingFunction ν (1 - x⁻¹)) := by
    intro x hx
    rw [hgf.slowFactor_eq hx, hmean]
    ring
  have hcont : ContinuousOn (-L) (Ioi 1) := by
    have hi : ContinuousOn (fun x : ℝ => 1 - x⁻¹) (Ioi 1) :=
      continuousOn_const.sub (continuousOn_id.inv₀ fun x hx =>
        ne_of_gt (lt_trans zero_lt_one hx))
    have hG : ContinuousOn (fun x : ℝ => generatingFunction ν (1 - x⁻¹)) (Ioi 1) := by
      apply GeneratingFunctionSourceAux.continuousOn_integral_zpow hnat |>.comp hi
      intro x hx
      change 1 < x at hx
      exact ⟨sub_pos.2 ((inv_lt_one₀ (by linarith)).2 hx),
        sub_lt_self _ (inv_pos.2 (by linarith))⟩
    have hpow : ContinuousOn (fun x : ℝ => x ^ α) (Ioi 1) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (lt_trans zero_lt_one hx))
    have hright : ContinuousOn (fun x : ℝ =>
        x ^ α * (1 - generatingFunction ν (1 - x⁻¹))) (Ioi 1) :=
      hpow.mul (continuousOn_const.sub hG)
    exact hright.congr fun x hx => hform x hx
  have hmeas : Measurable (slowTail (-L)) :=
    hcont.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hnn : ∀ x, 0 < x → 0 ≤ slowTail (-L) x := by
    intro x hx
    by_cases hx1 : 1 < x
    · have hs : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.2 ((inv_le_one₀ hx).2 hx1.le), sub_le_self _ (inv_nonneg.2 hx.le)⟩
      simp only [slowTail, Set.piecewise, show x ∈ Ioi (1 : ℝ) from hx1, ↓reduceIte]
      change (0 : ℝ) ≤ -(L x)
      rw [hform x hx1]
      exact mul_nonneg (Real.rpow_nonneg hx.le _)
        (sub_nonneg.2 (GeneratingFunctionSourceAux.integral_zpow_mem_Icc hnat hs).2)
    · simp [slowTail, hx1]
  have hslow : SlowlyVarying (slowTail (-L)) := by
    intro c hc
    apply (hgf.slowlyVarying c hc).congr'
    filter_upwards [eventually_gt_atTop (max 1 c⁻¹)] with x hx
    have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
    have hcx : 1 < c * x := by
      have hxc : c⁻¹ < x := (le_max_right _ _).trans_lt hx
      rw [inv_eq_one_div] at hxc
      have hcx' := (div_lt_iff₀ hc).1 hxc
      simpa only [mul_comm] using hcx'
    simp only [slowTail, Set.piecewise, show x ∈ Ioi (1 : ℝ) from hx1,
      show c * x ∈ Ioi (1 : ℝ) from hcx, Pi.neg_apply, ↓reduceIte]
    ring
  exact ⟨hmeas, hnn, hslow⟩

/-- For `α > 1` the expansion forces a finite mean: otherwise `|L(x)| / x^{α-1} → ∞`, which is
impossible for a slowly varying function. -/
theorem integrable [IsProbabilityMeasure ν] (hgf : IsGeneratingFunctionStable ν α L)
    (hnat : ν {z : ℤ | z < 0} = 0) (hα : 1 < α) :
    Integrable (fun z : ℤ => (z : ℝ)) ν := by
  by_contra hint
  have hmean : mean ν = 0 := integral_undef hint
  have hQ := tendsto_mean_remainder_atTop_of_not_integrable hnat hint
  obtain ⟨hmeas, hnn, hslow⟩ := slowNegTail_data hgf hnat hmean
  have hzero := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_neg_mul_tendsto_zero
    hmeas hnn hslow (show 0 < α - 1 by linarith)
  have hzero' : Tendsto (fun x : ℝ => x * (1 - generatingFunction ν (1 - x⁻¹)))
      atTop (𝓝 0) := by
    apply hzero.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hform : -L x = x ^ α * (1 - generatingFunction ν (1 - x⁻¹)) := by
      rw [hgf.slowFactor_eq hx, hmean]
      ring
    simp only [slowTail, Set.piecewise, show x ∈ Ioi (1 : ℝ) from hx, ↓reduceIte]
    change x ^ (-(α - 1)) * (-(L x)) = x * (1 - generatingFunction ν (1 - x⁻¹))
    rw [hform, ← mul_assoc, ← Real.rpow_add hx0,
      show -(α - 1) + α = 1 by ring, Real.rpow_one]
  obtain ⟨x, hx1, hx0⟩ := ((hQ.eventually_gt_atTop 1).and
    (hzero'.eventually (Iio_mem_nhds zero_lt_one))).exists
  linarith

private theorem integrable_of_integrable_sq {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    Integrable (fun z : ℤ => (z : ℝ)) ν := by
  apply Integrable.mono (hsq.add (integrable_const 1)) (by fun_prop)
  filter_upwards with z
  change |(z : ℝ)| ≤ |(z : ℝ) ^ 2 + 1|
  have hsq1 : 0 ≤ (z : ℝ) ^ 2 + 1 := by positivity
  rw [abs_of_nonneg hsq1]
  apply abs_le.2
  constructor <;> nlinarith [sq_nonneg ((z : ℝ) + 1), sq_nonneg ((z : ℝ) - 1)]

/-- The index of an expansion on natural support is at most `2`: with finite first moment,
`G(1-u) - 1 + mu ≥ c u²` for small `u` unless `ξ ∈ {0, 1}` (where `L ≡ 0` on `(1, ∞)`), so
`L(x) ≥ c x^{α-2}`. -/
theorem le_two [IsProbabilityMeasure ν] (hgf : IsGeneratingFunctionStable ν α L)
    (hnat : ν {z : ℤ | z < 0} = 0) :
    α ≤ 2 := by
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν
  · have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_of_integrable_sq hsq
    exact (index_eq_two_of_integrable_sq_aux hgf hnat hint hsq).le
  by_contra hα
  have hα2 : 2 < α := lt_of_not_ge hα
  have hint := hgf.integrable hnat (by linarith)
  obtain ⟨hmeas, hnn, hslow⟩ := slowTail_data hgf hnat hint
  have hzero := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_neg_mul_tendsto_zero
    hmeas hnn hslow (show 0 < α - 2 by linarith)
  have hRinf := tendsto_remainder_div_sq_atTop_of_not_integrable_sq hnat hint hsq
  have heq : ∀ᶠ x : ℝ in atTop, x ^ (-(α - 2)) * slowTail L x = ∫ z : ℤ,
      (((1 - x⁻¹) ^ z - 1 + x⁻¹ * (z : ℝ)) / (x⁻¹) ^ 2) ∂ν := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have h := slowFactor_div_rpow_eq_remainder hgf hnat hint hx
    simp only [slowTail, Set.piecewise, show x ∈ Ioi (1 : ℝ) from hx, ↓reduceIte]
    rw [← h, Real.rpow_neg hx0.le]
    simp only [div_eq_inv_mul, mul_comm]
  have hzero' : Tendsto (fun x : ℝ => ∫ z : ℤ,
      (((1 - x⁻¹) ^ z - 1 + x⁻¹ * (z : ℝ)) / (x⁻¹) ^ 2) ∂ν) atTop (𝓝 0) :=
    hzero.congr' heq
  obtain ⟨x, hx1, hx0⟩ := ((hRinf.eventually_gt_atTop 1).and
    (hzero'.eventually (Iio_mem_nhds zero_lt_one))).exists
  linarith

/-- Finite variance forces the Gaussian index ([KortchemskiMarzouk2021], `:609`: "which implies
`α = 2`"). -/
theorem eq_two_of_integrable_sq [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    α = 2 := by
  exact index_eq_two_of_integrable_sq_aux hgf hnat
    (integrable_of_integrable_sq hsq) hsq
/-- With finite variance, `L` has the finite limit `ℓ = (σ² + m² - m)/2`, i.e.
`σ² = 2ℓ + m - m²` ([KortchemskiMarzouk2021], `:609`, `:835`–`:837`). -/
theorem tendsto_of_integrable_sq [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    Tendsto L atTop (𝓝 ((variance ν + mean ν ^ 2 - mean ν) / 2)) := by
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_of_integrable_sq hsq
  have hα := hgf.eq_two_of_integrable_sq hnat hsq
  subst α
  have hu : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hu0 : ∀ᶠ x : ℝ in atTop, 0 < x⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact inv_pos.2 hx
  have hu1 : ∀ᶠ x : ℝ in atTop, x⁻¹ ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (inv_le_one₀ (by linarith)).2 hx
  have hR := GeneratingFunctionSourceAux.tendsto_integral_remainder_div_sq hnat hsq hu hu0 hu1
  rw [GeneratingFunctionSourceAux.factorialMoment_eq hint hsq] at hR
  apply hR.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simpa only [sub_self, Real.rpow_zero, div_one] using
    (slowFactor_div_rpow_eq_remainder hgf hnat hint hx).symm

/-- At index `2` with infinite variance, `L → ∞` ([KortchemskiMarzouk2021], `:648`). -/
theorem tendsto_atTop_of_not_integrable_sq [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν 2 L) (hnat : ν {z : ℤ | z < 0} = 0)
    (hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    Tendsto L atTop atTop := by
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := hgf.integrable hnat (by norm_num)
  have hR := tendsto_remainder_div_sq_atTop_of_not_integrable_sq hnat hint hsq
  apply hR.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simpa only [sub_self, Real.rpow_zero, div_one] using
    (slowFactor_div_rpow_eq_remainder hgf hnat hint hx).symm

end IsGeneratingFunctionStable

/-! ### §B. Printed norming and attraction -/

/-- **Finite-variance printed norming.** With finite variance, `norming_of_integrable_sq` and
`Real.sqrt_mul` identify the canonical norming with the source's `r_n = √(n σ²/2)`, for every
index argument. The value is `0` when `n = 0` or the variance is zero. -/
theorem norming_eq_sqrt_variance {ν : Measure ℤ}
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) (θ : ℝ) (n : ℕ) :
    norming ν θ n = Real.sqrt (n * variance ν / 2) := by
  rw [norming_of_integrable_sq hsq]
  have hvar : 0 ≤ variance ν := integral_nonneg fun z => sq_nonneg ((z : ℝ) - mean ν)
  rw [← Real.sqrt_mul hvar]
  congr 1
  ring
namespace IsGeneratingFunctionStable

variable {ν : Measure ℤ} {α : ℝ} {L : ℝ → ℝ}

/-- **The printed relation without `α`.** Since `x^α / L(x) = 1/(G(1 - 1/x) - 1 + m/x)` on
`(1, ∞)`, a divergent sequence satisfies `r_n^α ∼ n L(r_n)` if and only if
`n (G(1 - 1/r_n) - 1 + m/r_n) → 1`. -/
theorem rpow_isEquivalent_iff (hgf : IsGeneratingFunctionStable ν α L) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) :
    Asymptotics.IsEquivalent atTop (fun n => r n ^ α) (fun n => (n : ℝ) * L (r n)) ↔
      Tendsto (fun n : ℕ => (n : ℝ) *
        (generatingFunction ν (1 - (r n)⁻¹) - 1 + mean ν * (r n)⁻¹)) atTop (𝓝 1) := by
  have hr1 : ∀ᶠ n in atTop, 1 < r n := hr.eventually_gt_atTop 1
  have hLne : ∀ᶠ x in atTop, L x ≠ 0 := by
    have h := hgf.slowlyVarying 1 one_pos
    have hp : ∀ᶠ x in atTop, 0 < L (1 * x) / L x :=
      h.eventually (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hp] with x hx
    intro hzero
    simp [hzero] at hx
  have hden : ∀ᶠ n : ℕ in atTop, (n : ℝ) * L (r n) ≠ 0 := by
    filter_upwards [hr.eventually hLne, eventually_ne_atTop 0] with n hLn hn
    exact mul_ne_zero (Nat.cast_ne_zero.2 hn) hLn
  rw [Asymptotics.isEquivalent_iff_tendsto_one hden]
  have heq : (fun n => r n ^ α / ((n : ℝ) * L (r n))) =ᶠ[atTop]
      (fun n : ℕ => ((n : ℝ) *
        (generatingFunction ν (1 - (r n)⁻¹) - 1 + mean ν * (r n)⁻¹))⁻¹) := by
    filter_upwards [hr1] with n hn
    rw [hgf.slowFactor_eq hn]
    have hrpow : r n ^ (α : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith) _).ne'
    field_simp
  constructor
  · intro h
    have hi : Tendsto (fun n => (r n ^ α / ((n : ℝ) * L (r n)))⁻¹)
        atTop (𝓝 1) := by simpa only [Pi.div_apply, inv_one] using h.inv₀ one_ne_zero
    apply hi.congr'
    filter_upwards [heq] with n hn
    rw [hn, inv_inv]
  · intro h
    have hi := h.inv₀ one_ne_zero
    rw [inv_one] at hi
    apply hi.congr'
    exact heq.symm

/-- **Centered one-step Laplace limit** from the expansion. With infinite variance and a
divergent printed norming `r_n^α ∼ n L(r_n)`, for every `λ > 0`,
`n (E[e^{-λ(ξ - m)/r_n}] - 1) → λ^α`. -/
theorem tendsto_centeredLaplace [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0) (hα : 1 < α)
    (hsq : α = 2 → ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    (hrL : Asymptotics.IsEquivalent atTop (fun n => r n ^ α) (fun n => (n : ℝ) * L (r n)))
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ => (n : ℝ) * (centeredLaplace ν (lam / r n) - 1)) atTop
      (𝓝 (lam ^ α)) := by
  have hint := hgf.integrable hnat hα
  obtain ⟨hmeas, hnn, hslow⟩ := slowTail_data hgf hnat hint
  have hr1 : ∀ᶠ n in atTop, 1 < r n := hr.eventually_gt_atTop 1
  have hden : ∀ᶠ n : ℕ in atTop, (n : ℝ) * L (r n) ≠ 0 := by
    filter_upwards [hr.eventually (eventually_slowFactor_ne_zero hgf),
      eventually_ne_atTop 0] with n hLn hn
    exact mul_ne_zero (Nat.cast_ne_zero.2 hn) hLn
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one hden).1 hrL
  have hscale : Tendsto (fun n : ℕ => (n : ℝ) * L (r n) / r n ^ α) atTop (𝓝 1) := by
    have hi := hratio.inv₀ one_ne_zero
    rw [inv_one] at hi
    apply hi.congr'
    filter_upwards [hden] with n hn
    exact inv_div _ _
  have htail : Tendsto (fun n : ℕ => r n ^ (α - 2) / L (r n)) atTop (𝓝 0) := by
    by_cases hα2 : α = 2
    · subst α
      have htop := (hgf.tendsto_atTop_of_not_integrable_sq hnat (hsq rfl)).comp hr
      simpa only [Function.comp_def, sub_self, Real.rpow_zero, one_div] using
        tendsto_inv_atTop_zero.comp htop
    · have hαlt : α < 2 := lt_of_le_of_ne (hgf.le_two hnat) hα2
      have hmeas' : Measurable (fun x => (slowTail L x)⁻¹) := hmeas.inv
      have hnn' : ∀ x, 0 < x → 0 ≤ (slowTail L x)⁻¹ :=
        fun x hx => inv_nonneg.2 (hnn x hx)
      have hslow' : SlowlyVarying (fun x => (slowTail L x)⁻¹) := by
        intro c hc
        have hi := (hslow c hc).inv₀ one_ne_zero
        rw [inv_one] at hi
        apply hi.congr'
        filter_upwards [eventually_gt_atTop (max 1 c⁻¹)] with x hx
        have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
        have hcx : 1 < c * x := by
          have hxc : c⁻¹ < x := (le_max_right _ _).trans_lt hx
          rw [inv_eq_one_div] at hxc
          have hcx' := (div_lt_iff₀ hc).1 hxc
          simpa only [mul_comm] using hcx'
        simp only [slowTail, Set.piecewise, show x ∈ Ioi (1 : ℝ) from hx1,
          show c * x ∈ Ioi (1 : ℝ) from hcx, ↓reduceIte]
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ring
      have hzero := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_neg_mul_tendsto_zero
        hmeas' hnn' hslow' (show 0 < 2 - α by linarith)
      apply (hzero.comp hr).congr'
      filter_upwards [hr1] with n hn
      simp only [Function.comp_def]
      simp only [slowTail, Set.piecewise, show r n ∈ Ioi (1 : ℝ) from hn, ↓reduceIte]
      rw [show -(2 - α) = α - 2 by ring, div_eq_mul_inv]
  have hquad : Tendsto (fun n : ℕ => (n : ℝ) / (r n) ^ 2) atTop (𝓝 0) := by
    have h := hscale.mul htail
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hden, hr.eventually_gt_atTop 0] with n hn hr0
    have hpow : r n ^ (2 : ℝ) * r n ^ (α - 2) = r n ^ α := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    have hrpow : r n ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
    have hLn : L (r n) ≠ 0 := (mul_ne_zero_iff.1 hn).2
    rw [Real.rpow_two] at hpow
    field_simp [hLn, hrpow]
    calc
      _ = (n : ℝ) * (r n ^ (α - 2) * (r n) ^ 2) := by ring
      _ = (n : ℝ) * r n ^ α := by
        rw [mul_comm (r n ^ (α - 2)) ((r n) ^ 2), hpow]
  have hu : Tendsto (fun n : ℕ => lam / r n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have hm : 0 ≤ mean ν := GeneratingFunctionSourceAux.mean_nonneg hnat
  have hu0 : ∀ᶠ n in atTop, 0 < lam / r n := by
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    exact div_pos hlam hn
  have hu1 : ∀ᶠ n in atTop, lam / r n < 1 := hu.eventually (Iio_mem_nhds zero_lt_one)
  have hum : ∀ᶠ n in atTop, (lam / r n) * mean ν ≤ 1 := by
    have h := hu.mul_const (mean ν)
    rw [zero_mul] at h
    filter_upwards [h.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    exact hn.le
  have huniform : Tendsto (fun n : ℕ => L ((lam / r n)⁻¹) / L (r n)) atTop (𝓝 1) := by
    have h := TailTransfer.slow_ratio_tendsto hmeas hnn hslow
      (show 0 < lam⁻¹ by positivity) hr (tendsto_const_nhds (x := lam⁻¹))
    apply h.congr'
    filter_upwards [hr1, hu0, hu1] with n hn hun hun1
    simp only [slowTail, Set.piecewise, show r n ∈ Ioi (1 : ℝ) from hn, ↓reduceIte]
    have hrl : 1 < (lam⁻¹ * r n) := by
      have hrl' : 1 < r n / lam := (one_lt_div hlam).2 ((div_lt_one (by linarith)).1 hun1)
      convert hrl' using 1
      field_simp
    simp only [show lam⁻¹ * r n ∈ Ioi (1 : ℝ) from hrl, ↓reduceIte]
    congr 2
    field_simp
  let D : ℕ → ℝ := fun n => generatingFunction ν (1 - lam / r n) - 1 + mean ν * (lam / r n)
  have hD : ∀ᶠ n in atTop, D n = (lam / r n) ^ α * L ((lam / r n)⁻¹) := by
    filter_upwards [hu0, hu1] with n hu0 hu1
    have hs : 1 - lam / r n ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.2 hu1, sub_lt_self _ hu0⟩
    have h := hgf.expansion (1 - lam / r n) hs
    dsimp [D]
    rw [h]
    ring_nf
  have herror : Tendsto (fun n : ℕ => (n : ℝ) *
      (centeredLaplace ν (lam / r n) - 1 - D n)) atTop (𝓝 0) := by
    have hmajor : Tendsto (fun n : ℕ => (mean ν + 2 * mean ν ^ 2) * lam ^ 2 *
        ((n : ℝ) / (r n) ^ 2)) atTop (𝓝 0) := by
      simpa using hquad.const_mul ((mean ν + 2 * mean ν ^ 2) * lam ^ 2)
    apply squeeze_zero_norm' _ hmajor
    filter_upwards [hu0, hu1, hum, hr1] with n hu0 hu1 hum hrn
    have hb := GeneratingFunctionSourceAux.centered_real_remainder_error hnat hint hu0.le hu1.le hum
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    calc
      (n : ℝ) * |centeredLaplace ν (lam / r n) - 1 - D n| ≤
          (n : ℝ) * ((mean ν + 2 * mean ν ^ 2) * (lam / r n) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        convert hb using 1
        rfl
      _ = (mean ν + 2 * mean ν ^ 2) * lam ^ 2 * ((n : ℝ) / (r n) ^ 2) := by
        have hr0 : 0 < r n := by linarith
        field_simp
  have hlim := (hscale.mul huniform).const_mul (lam ^ α)
  have hfinal := hlim.add herror
  simp only [mul_one, add_zero] at hfinal
  apply hfinal.congr'
  filter_upwards [hD, hden, hr1] with n hD hn hrn
  have hr0 : 0 < r n := by linarith
  have hexp : D n = (lam / r n) ^ α * L ((lam / r n)⁻¹) := hD
  have hmain : (n : ℝ) * D n = lam ^ α *
      ((n : ℝ) * L (r n) / r n ^ α * (L ((lam / r n)⁻¹) / L (r n))) := by
    have hrpow : r n ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
    have hLn : L (r n) ≠ 0 := (mul_ne_zero_iff.1 hn).2
    rw [hexp, Real.div_rpow hlam.le hr0.le]
    field_simp [hLn, hrpow]
  calc
    _ = (n : ℝ) * D n + (n : ℝ) * (centeredLaplace ν (lam / r n) - 1 - D n) := by
      rw [hmain]
    _ = _ := by ring

/-- **Attraction with the printed norming** (infinite variance): `(S_n - n m)/r_n` converges to
the spectrally positive `α`-stable law with Laplace exponent `λ^α`. -/
theorem isStableAttracted [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0) (hα : 1 < α)
    (hsq : α = 2 → ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    (hrL : Asymptotics.IsEquivalent atTop (fun n => r n ^ α) (fun n => (n : ℝ) * L (r n))) :
    IsStableAttracted ν α (mean ν) r := by
  have hstep : ν {z : ℤ | z < -1} = 0 := by
    apply measure_mono_null _ hnat
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    omega
  apply CanonicalAttraction.isStableAttracted_of_centered_one_step_limit
    ⟨hα, hgf.le_two hnat⟩ hstep (hgf.integrable hnat hα)
    (hr.eventually_gt_atTop 0)
  intro lam hlam
  exact hgf.tendsto_centeredLaplace hnat hα hsq hr hrL hlam
/-- **Printed and canonical norming agree** (infinite variance): `norming ν α n / r_n → 1`.
-/
theorem tendsto_norming_div [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0) (hα : 1 < α)
    (hsq : α = 2 → ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    (hrL : Asymptotics.IsEquivalent atTop (fun n => r n ^ α) (fun n => (n : ℝ) * L (r n))) :
    Tendsto (fun n => norming ν α n / r n) atTop (𝓝 1) := by
  have hstep : ν {z : ℤ | z < -1} = 0 := by
    apply measure_mono_null _ hnat
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    omega
  exact Norming.norming_isEquivalent ν hstep (hgf.integrable hnat hα)
    (hgf.isStableAttracted hnat hα hsq hr hrL)

private theorem defect_pos {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) {x : ℝ} (hx : 1 < x) :
    0 < generatingFunction ν (1 - x⁻¹) - 1 + mean ν * x⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hs : 1 - x⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 ((inv_le_one₀ hx0).2 hx.le), sub_le_self _ (inv_nonneg.2 hx0.le)⟩
  have hn := GeneratingFunctionSourceAux.remainder_nonneg hnat hint hs
  have hn' : 0 ≤ generatingFunction ν (1 - x⁻¹) - 1 + mean ν * x⁻¹ := by
    unfold generatingFunction
    convert hn using 1
    ring_nf
  apply lt_of_le_of_ne hn'
  intro hzero
  have heq0 : generatingFunction ν (1 - x⁻¹) - 1 + mean ν * x⁻¹ = 0 := hzero.symm
  rw [generatingFunction] at heq0
  rw [show (∫ z : ℤ, (1 - x⁻¹) ^ z ∂ν) - 1 + mean ν * x⁻¹ =
      ∫ z : ℤ, ((1 - x⁻¹) ^ z - 1 + x⁻¹ * (z : ℝ)) ∂ν by
    convert GeneratingFunctionSourceAux.remainder_eq_integral hnat hint hs using 1 <;>
      ring_nf] at heq0
  have hnz : (fun z : ℤ => (1 - x⁻¹) ^ z - 1 + x⁻¹ * (z : ℝ)) =ᵐ[ν] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).1 heq0
    · filter_upwards [GeneratingFunctionSourceAux.ae_natural hnat] with z hz
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      simp only [zpow_natCast, Int.cast_natCast]
      have h := GeneratingFunctionSourceAux.one_sub_pow_remainder_bounds
        (inv_nonneg.2 hx0.le) ((inv_le_one₀ hx0).2 hx.le) k
      change 0 ≤ (1 - x⁻¹) ^ k - 1 + x⁻¹ * (k : ℝ)
      simpa only [mul_comm] using h.1
    · exact (((GeneratingFunctionSourceAux.integrable_zpow_of_natural hnat hs).sub
        (integrable_const 1)).add (hint.const_mul _))
  have hsmall : ∀ᵐ z : ℤ ∂ν, z = 0 ∨ z = 1 := by
    filter_upwards [hnz, GeneratingFunctionSourceAux.ae_natural hnat] with z hz hzn
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hzn
    simp only [Pi.zero_apply, zpow_natCast, Int.cast_natCast] at hz
    by_cases hk0 : k = 0
    · exact Or.inl (by exact_mod_cast hk0)
    by_cases hk1 : k = 1
    · exact Or.inr (by exact_mod_cast hk1)
    exfalso
    have hp := GeneratingFunctionSourceAux.one_sub_pow_remainder_pos (inv_pos.2 hx0)
      ((inv_lt_one₀ hx0).2 hx) (show 2 ≤ k by omega)
    exact hp.ne' (by simpa only [mul_comm] using hz)
  have hLa : ∀ᶠ y : ℝ in atTop, L y = 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have heq : (fun z : ℤ => (1 - y⁻¹) ^ z - 1 + y⁻¹ * (z : ℝ)) =ᵐ[ν] 0 := by
      filter_upwards [hsmall] with z hz
      rcases hz with rfl | rfl <;> simp
    rw [hgf.slowFactor_eq hy, generatingFunction]
    have hsy : 1 - y⁻¹ ∈ Icc (0 : ℝ) 1 := by
      have hy0 : 0 < y := by linarith
      exact ⟨sub_nonneg.2 ((inv_le_one₀ hy0).2 hy.le),
        sub_le_self _ (inv_nonneg.2 hy0.le)⟩
    rw [show (∫ z : ℤ, (1 - y⁻¹) ^ z ∂ν) - 1 + mean ν * y⁻¹ =
        ∫ z : ℤ, ((1 - y⁻¹) ^ z - 1 + y⁻¹ * (z : ℝ)) ∂ν by
      convert GeneratingFunctionSourceAux.remainder_eq_integral hnat hint hsy using 1 <;> ring_nf]
    simp only [integral_congr_ae heq, Pi.zero_apply, integral_zero, mul_zero]
  obtain ⟨y, hy0, hy⟩ := (hLa.and (eventually_slowFactor_ne_zero hgf)).exists
  exact hy hy0

/-- **The printed relation is satisfiable** (infinite variance): the canonical norming diverges
and satisfies `norming_n^α ∼ n L(norming_n)`, so a sequence as in the source exists. -/
theorem norming_rpow_isEquivalent [IsProbabilityMeasure ν]
    (hgf : IsGeneratingFunctionStable ν α L) (hnat : ν {z : ℤ | z < 0} = 0) (hα : 1 < α)
    (hsq : α = 2 → ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    Tendsto (norming ν α) atTop atTop ∧
      Asymptotics.IsEquivalent atTop (fun n => norming ν α n ^ α)
        (fun n => (n : ℝ) * L (norming ν α n)) := by
  have hint := hgf.integrable hnat hα
  let φ : ℝ → ℝ := fun x => x ^ α / L x
  let D : ℝ → ℝ := fun x => generatingFunction ν (1 - x⁻¹) - 1 + mean ν * x⁻¹
  have hform : ∀ x : ℝ, 1 < x → φ x = (D x)⁻¹ := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hD := (defect_pos hgf hnat hint hx).ne'
    dsimp [φ, D]
    rw [hgf.slowFactor_eq hx]
    have hrpow : x ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    field_simp
  have hG : ContinuousOn (fun x : ℝ => generatingFunction ν (1 - x⁻¹)) (Ioi 1) := by
    have hi : ContinuousOn (fun x : ℝ => 1 - x⁻¹) (Ioi 1) :=
      continuousOn_const.sub (continuousOn_id.inv₀ fun x hx =>
        ne_of_gt (lt_trans zero_lt_one hx))
    apply GeneratingFunctionSourceAux.continuousOn_integral_zpow hnat |>.comp hi
    intro x hx
    change 1 < x at hx
    exact ⟨sub_pos.2 ((inv_lt_one₀ (by linarith)).2 hx),
      sub_lt_self _ (inv_pos.2 (by linarith))⟩
  have hiInv : ContinuousOn (fun x : ℝ => x⁻¹) (Ioi 1) := by
    exact continuousOn_id.inv₀ fun x hx => ne_of_gt (lt_trans zero_lt_one hx)
  have hcont : ContinuousOn φ (Ioi 1) := by
    have hDcont : ContinuousOn D (Ioi 1) :=
      (hG.sub continuousOn_const).add (continuousOn_const.mul hiInv)
    have hinv := hDcont.inv₀ fun x hx => (defect_pos hgf hnat hint hx).ne'
    exact hinv.congr fun x hx => hform x hx
  have htop : Tendsto φ atTop atTop := by
    have hlim : Tendsto D atTop (𝓝 0) := by
      have h := (GeneratingFunctionSourceAux.tendsto_integral_zpow_one_sub_one hnat).sub_const 1
      have hi := (tendsto_const_nhds (x := mean ν)).mul tendsto_inv_atTop_zero
      simpa only [sub_self, mul_zero, add_zero, D, generatingFunction] using h.add hi
    have hgt : Tendsto D atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hlim, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact defect_pos hgf hnat hint hx
    have hi := hgt.inv_tendsto_nhdsGT_zero
    apply hi.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (hform x hx).symm
  obtain ⟨r, hr, hr2, hreq⟩ :=
    GeneratingFunctionSourceAuxScale.exists_scale_roots hcont htop
  have hrL : Asymptotics.IsEquivalent atTop (fun n => r n ^ α)
      (fun n => (n : ℝ) * L (r n)) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    apply tendsto_const_nhds.congr'
    filter_upwards [hreq] with n hn
    have hn1 : 1 < r n := lt_of_lt_of_le one_lt_two (hr2 n)
    have hpos : L (r n) > 0 := by
      have hrpow : 0 < r n ^ (α : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hL := hgf.slowFactor_eq hn1
      have hD := defect_pos hgf hnat hint hn1
      nlinarith
    dsimp [φ] at hn
    rw [div_eq_iff hpos.ne'] at hn
    have hrpow : r n ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    change 1 = r n ^ α / ((n : ℝ) * L (r n))
    rw [hn]
    symm
    exact div_self (by rw [← hn]; exact hrpow)
  have hstep : ν {z : ℤ | z < -1} = 0 := by
    apply measure_mono_null _ hnat
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    omega
  have hatt := hgf.isStableAttracted hnat hα hsq hr hrL
  have hcan := Norming.locallimit_i ν hstep hint ⟨r, hatt⟩
  have hA := TransformConvergence.tendsto_atTop ν hcan
  refine ⟨hA, ?_⟩
  have hratio := hgf.tendsto_norming_div hnat hα hsq hr hrL
  obtain ⟨hmeas, hnn, hslow⟩ := slowTail_data hgf hnat hint
  have hrL' : Asymptotics.IsEquivalent atTop (fun n => r n ^ α)
      (fun n => (n : ℝ) * slowTail L (r n)) := by
    apply hrL.congr_right
    filter_upwards with n
    simp only [slowTail, Set.piecewise,
      show r n ∈ Ioi (1 : ℝ) from lt_of_lt_of_le one_lt_two (hr2 n), ↓reduceIte]
  have hout := GeneratingFunctionSourceAuxScale.transfer_scale_relation hmeas hnn hslow hr hA
    hratio hrL'
  apply hout.congr_right
  filter_upwards [hA.eventually_gt_atTop 1] with n hn
  simp only [slowTail, Set.piecewise, show norming ν α n ∈ Ioi (1 : ℝ) from hn, ↓reduceIte]

end IsGeneratingFunctionStable

end BGW.StableTrees.Attraction
