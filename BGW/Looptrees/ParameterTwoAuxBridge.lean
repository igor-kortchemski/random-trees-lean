/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExcursionLocalTransfer
import BGW.StableTrees.StableBridgeClosed
import BGW.StableTrees.Scalar.DensityNonneg
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Quantitative reverse bridge transfer

At a fixed strict horizon the reverse prefix of the excursion viewed from a uniform time is
dominated by the stable process law with a bounded factor as the index tends to two.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees.LooptreeBrownianLimit

private theorem uniformly_bounded_stableDensity :
    ∃ M : ℝ, ∀ θ ∈ Icc (3 / 2 : ℝ) 2, ∀ x, Scalar.stableDensity θ x ≤ M := by
  let θ₀ : ℝ := 3 / 2
  let G (u : ℝ) := ‖Scalar.stableCF θ₀ u‖ +
    (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) u
  have h₀ : 1 < θ₀ ∧ θ₀ ≤ 2 := by norm_num [θ₀]
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1) :=
    integrableOn_const (isCompact_Icc.measure_lt_top (μ := volume)).ne
  have hG : Integrable G :=
    (Scalar.integrable_stableCF h₀).norm.add (hI.integrable_indicator measurableSet_Icc)
  refine ⟨(1 / (2 * Real.pi)) * ∫ u, G u, ?_⟩
  intro θ hθ x
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨by linarith [hθ.1], hθ.2⟩
  refine (le_abs_self _).trans ((Scalar.abs_stableDensity_le x).trans ?_)
  refine mul_le_mul_of_nonneg_left
    (integral_mono (Scalar.integrable_stableCF hθ').norm hG fun u => ?_) (by positivity)
  by_cases hu : u ∈ Icc (-1 : ℝ) 1
  · exact (Scalar.norm_stableCF_le_one hθ' u).trans (by
      simp only [G, indicator_of_mem hu]
      linarith [norm_nonneg (Scalar.stableCF θ₀ u)])
  have habs : 1 ≤ |u| := by
    by_contra! h
    exact hu ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  simp only [G, indicator_of_notMem hu, add_zero]
  rw [Scalar.norm_stableCF (by linarith [hθ'.1]), Scalar.norm_stableCF (by norm_num [θ₀])]
  apply Real.exp_le_exp.mpr
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi * θ₀ / 2 by dsimp [θ₀]; positivity)
    (show Real.pi * θ / 2 ≤ Real.pi by nlinarith [Real.pi_pos, hθ.2])
    (show Real.pi * θ₀ / 2 ≤ Real.pi * θ / 2 by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ.1 Real.pi_pos.le)
        (by norm_num))
  exact (mul_le_mul_of_nonneg_right hcos (Real.rpow_nonneg (abs_nonneg _) _)).trans
    (mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_exponent_le habs hθ.1)
      (Scalar.cos_pi_mul_div_two_neg h₀).le)

private theorem eventually_bridgePrefixWeight_le {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    ∃ C : ℝ, ∀ᶠ θ in 𝓝[<] 2, ∀ f, bridgePrefixWeight θ a ha f ≤ C := by
  obtain ⟨M, hM⟩ := uniformly_bounded_stableDensity
  let g (θ : ℝ) := Real.Gamma (1 / θ + 1) * Real.sin (Real.pi / θ) / Real.pi
  have hg : ContinuousAt g 2 := by
    have harg : ContinuousAt (fun θ : ℝ => 1 / θ + 1) 2 := by fun_prop (disch := norm_num)
    have hGamma : ContinuousAt Real.Gamma ((1 : ℝ) / 2 + 1) :=
      (Real.hasDerivAt_Gamma_of_pos (by norm_num)).continuousAt
    have hs : ContinuousAt (fun θ : ℝ => Real.sin (Real.pi / θ)) 2 := by
      fun_prop (disch := norm_num)
    have hΓ : ContinuousAt (fun θ : ℝ => Real.Gamma (1 / θ + 1)) 2 :=
      hGamma.comp (f := fun θ : ℝ => 1 / θ + 1) (g := Real.Gamma) harg
    exact (hΓ.mul hs).div_const _
  have htwo : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hgp : 0 < g 2 := by
    simpa only [Scalar.stableDensity_zero htwo] using Scalar.stableDensity_zero_pos htwo
  let C (θ : ℝ) := (1 - a) ^ (-1 / θ) * M / g θ
  have hC : ContinuousAt C 2 := by
    have hpow : ContinuousAt (fun θ : ℝ => (1 - a) ^ (-1 / θ)) 2 :=
      continuousAt_const.rpow (by fun_prop (disch := norm_num))
        (Or.inl (sub_ne_zero.mpr ha1.ne'))
    exact (hpow.mul continuousAt_const).div hg hgp.ne'
  refine ⟨C 2 + 1, ?_⟩
  filter_upwards [(hC.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (show C 2 < C 2 + 1 by linarith), self_mem_nhdsWithin,
    (eventually_gt_nhds (by norm_num : (3 / 2 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with θ hθ hθ₂ hθ₁ f
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨by linarith, le_of_lt hθ₂⟩
  apply le_trans ?_ hθ.le
  rw [bridgePrefixWeight, stableDensityAt, Scalar.stableDensity_zero hθ']
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hM θ ⟨hθ₁.le, hθ'.2⟩ _) (Real.rpow_nonneg (by linarith) _))
    (by rw [← Scalar.stableDensity_zero hθ']; exact (Scalar.stableDensity_zero_pos hθ').le)

/-- The reversed window at a uniform excursion time transfers process events with vanishing
probability to excursion events with vanishing probability. -/
public theorem tendsto_measure_reverse_excursion_prefix_at_two {a : ℝ} (ha : 0 < a)
    (ha1 : a < 1) (A : ℝ → Set (D a ℝ))
    (hA : Tendsto (fun θ => (stableProcessLaw θ a : Measure (D a ℝ)) (A θ))
      (𝓝[<] 2) (𝓝 0)) :
    Tendsto (fun θ => ((levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval))
      {p | restrict (E := ℝ) ha1.le (reverseBridge (excursionCyclicShift p.2 p.1)) ∈ A θ})
      (𝓝[<] 2) (𝓝 0) := by
  obtain ⟨C, hC⟩ := eventually_bridgePrefixWeight_le ha.le ha1
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hA
    (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim) (Eventually.of_forall fun _ => by exact zero_le) ?_
  filter_upwards [hC, self_mem_nhdsWithin,
    (eventually_gt_nhds (one_lt_two : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with θ hθC hθ₂ hθ₁
  have hθ : 1 < θ ∧ θ ≤ 2 := ⟨hθ₁, (show θ < 2 from hθ₂).le⟩
  let P := (levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval)
  let F := fun p : D 1 ℝ × unitInterval => excursionCyclicShift p.2 p.1
  have hF : Measurable F := measurable_excursionCyclicShift_uncurry
  let R := restrict (E := ℝ) ha1.le
  have hR : Measurable R := BGW.Skorokhod.measurable_restrict ha1.le
  have hmap : P.map (R ∘ reverseBridge ∘ F) =
      bridgePrefixLaw θ a ha.le (stableProcessLaw θ a) := by
    rw [← Measure.map_map hR (measurable_reverseBridge.comp hF),
      ← Measure.map_map measurable_reverseBridge hF, map_excursionCyclicShift_levyExcLaw_prod hθ,
      map_reverseBridge_stableBridgeLaw hθ, map_restrict_stableBridgeLaw hθ ha ha1]
  have hle : P.map (R ∘ reverseBridge ∘ F) ≤
      ENNReal.ofReal C • (stableProcessLaw θ a : Measure (D a ℝ)) := by
    rw [hmap, bridgePrefixLaw, ← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun f => ENNReal.ofReal_le_ofReal (hθC f))
  exact (Measure.le_map_apply (μ := P)
    (hR.comp (measurable_reverseBridge.comp hF)).aemeasurable (A θ)).trans
    (by simpa using hle (A θ))

end BGW.Looptrees.LooptreeBrownianLimit
