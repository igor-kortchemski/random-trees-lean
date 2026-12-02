/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowBounds
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxInner
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxBias
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxComparison
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Scaled joint transforms and finite-window approximation -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

private def jointLaplace (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  match κ with
  | none => criticalDaryHighBarrierJointLaplace _d₀ _hd₀ L x f
  | some c => criticalDaryHighBarrierGoodJointLaplace _d₀ _hd₀ c L x f

private def normalizedJoint (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (x : ℝ) (f : ℝ → ℝ) (L : ℝ) :
  ℝ
  :=
  (L * Real.exp (sharedShiftCriticalTilt _d₀ * L) * jointLaplace _d₀ _hd₀ κ L x f) *
    (criticalDaryHighBarrierCR _d₀ / criticalDaryHighBarrierStartWeight _d₀ _hd₀ x)

private def finiteMean (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (x : ℝ) (f : ℝ → ℝ) (K : ℕ) (L :
  ℝ) :
  ℝ :=
  ∫ m in markedStrictAboveHistoryEvent L x K,
    criticalDaryFiniteWindowFunctional _d₀ _hd₀ κ L K f (markedStrictAboveReverseExit L x K m)
    ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x

private def infiniteMean (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (x : ℝ) (f : ℝ → ℝ) (K : ℕ) (L :
  ℝ)
  : ℝ :=
  ∫ m in markedStrictAboveHistoryEvent L x K,
    criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ L K f (markedStrictAboveReverseExit L x K m)
    ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x

private theorem mean_error_le (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) {x L : ℝ} (hx : 0 ≤ x) (hL
  : 0
  < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    |finiteMean _d₀ _hd₀ κ x f K L - infiniteMean _d₀ _hd₀ κ x f K L| ≤ 1 /
      (sharedShiftCriticalTilt _d₀
      * L) := by
  let _ := criticalDaryPositiveMarkedFieldLaw_probability _d₀ _hd₀ hx
  let μ := (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x).restrict (markedStrictAboveHistoryEvent L
    x K)
  let z := markedStrictAboveReverseExit L x K
  let F := fun m => criticalDaryFiniteWindowFunctional _d₀ _hd₀ κ L K f (z m)
  let G := fun m => criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ L K f (z m)
  have hz := measurable_markedStrictAboveReverseExit L x K
  have hF : Measurable F := (measurable_criticalDaryFiniteWindowFunctional _d₀ _hd₀ κ L K f hf).comp
    hz
  have hG : Measurable G := (measurable_criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ L K f
    hf).comp hz
  have hd (m) : ‖F m - G m‖ ≤ 1 / (sharedShiftCriticalTilt _d₀ * L) :=
    critical_reverseWindowFunctionalError_le_any _d₀ _hd₀ κ L hL K f hf (z m)
  have hGI : Integrable G μ := by
    refine Integrable.of_bound hG.aestronglyMeasurable 1 (ae_of_all _ fun m => ?_)
    change |criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ L K f (z m)| ≤ 1
    rw [infiniteWindowFunctional_eq_of_pos _d₀ _hd₀ κ hL K f hf]
    exact abs_infiniteWindowFunctional_le_one _d₀ _hd₀ κ K f (z m)
  have hDI : Integrable (fun m => F m - G m) μ :=
    Integrable.of_bound (hF.sub hG).aestronglyMeasurable _ (ae_of_all _ hd)
  have hFI : Integrable F μ := (hDI.add hGI).congr
    (ae_of_all _ fun m => sub_add_cancel (F m) (G m))
  change |(∫ m, F m ∂μ) - ∫ m, G m ∂μ| ≤ _
  rw [← integral_sub hFI hGI]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hd)
  have hμ : μ.real Set.univ ≤ 1 := by
    rw [measureReal_restrict_apply_univ]
    exact measureReal_le_one
  exact h.trans (mul_le_of_le_one_right (by
    have ht : 0 < sharedShiftCriticalTilt _d₀ := (criticalDaryLaw_isCriticalLaw _d₀
      _hd₀).params.rho_pos
    positivity) hμ)

private theorem finiteMean_tendsto_of_infiniteMean (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) {x : ℝ}
  (hx : 0 ≤ x)
    (f : ℝ → ℝ) (hf : Measurable f) (K : ℕ) {a : ℝ}
    (ha : Tendsto (infiniteMean _d₀ _hd₀ κ x f K) atTop (𝓝 a)) :
    Tendsto (finiteMean _d₀ _hd₀ κ x f K) atTop (𝓝 a) := by
  have ht : 0 < sharedShiftCriticalTilt _d₀ := (criticalDaryLaw_isCriticalLaw _d₀
    _hd₀).params.rho_pos
  have hd : Tendsto (fun L => finiteMean _d₀ _hd₀ κ x f K L - infiniteMean _d₀ _hd₀ κ x f K L)
    atTop (𝓝
    0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    refine squeeze_zero' (g := fun L : ℝ => 1 / (sharedShiftCriticalTilt _d₀ * L))
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop ht))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact mean_error_le _d₀ _hd₀ κ hx hL K f hf
  simpa using hd.add ha

private def finiteWindowComparison (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : Prop :=
  ∀ (κ : Option ℝ), (∀ c, κ = some c → 1 ≤ c) → ∀ {x : ℝ}, 0 ≤ x →
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ L : ℝ in atTop,
      |normalizedJoint _d₀ _hd₀ κ x f L - finiteMean _d₀ _hd₀ κ x f K L| < ε

/-- Removing the additive one in the affine renewal function changes the finite ratio by
at most the reciprocal of the linear renewal term. -/
private theorem affine_ratio_error (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {A B D C L : ℝ} (hA : A ∈ Set.Icc 0 1)
    (hB : 1 ≤ B) (hD : 0 ≤ D) (hC : 0 < C) (hL : 0 < L) :
    |A / ((1 + 1 / (C * L)) * B + D / L) - A / (B + D / L)| ≤ 1 / (C * L) := by
  let J := B + D / L
  let t := 1 / (C * L)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hBJ : B ≤ J := le_add_of_nonneg_right (div_nonneg hD hL.le)
  have hJ : 1 ≤ J := hB.trans hBJ
  have hJp : 0 < J := zero_lt_one.trans_le hJ
  have hBt := mul_nonneg (zero_le_one.trans hB) ht
  have hJt : 0 < J + B * t := by linarith
  have he : (1 + 1 / (C * L)) * B + D / L = J + B * t := by dsimp [J, t]; ring
  rw [he]
  change |A / (J + B * t) - A / J| ≤ t
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    (div_le_div_of_nonneg_left hA.1 hJp (le_add_of_nonneg_right hBt)))]
  change A / J - A / (J + B * t) ≤ t
  rw [div_sub_div _ _ hJp.ne' hJt.ne', div_le_iff₀ (mul_pos hJp hJt)]
  have hAB : A * B ≤ J := (mul_le_of_le_one_left (zero_le_one.trans hB) hA.2).trans hBJ
  have hd : J ≤ J * (J + B * t) :=
    le_mul_of_one_le_right hJp.le (hJ.trans (le_add_of_nonneg_right hBt))
  calc
    A * (J + B * t) - J * A = t * (A * B) := by ring
    _ ≤ t * (J * (J + B * t)) := mul_le_mul_of_nonneg_left (hAB.trans hd) ht

private def truncationBound (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : Prop :=
  ∀ (κ : Option ℝ), (∀ c, κ = some c → 1 ≤ c) → ∀ {x : ℝ}, 0 ≤ x →
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
    ∀ K : ℕ, 1 ≤ K → ∀ᶠ L : ℝ in atTop,
      |normalizedJoint _d₀ _hd₀ κ x f L - finiteMean _d₀ _hd₀ κ x f K L| ≤
        windowErrorProbability _d₀ _hd₀ x K L + 1 / (criticalDaryHighBarrierCR _d₀ * L)

private theorem finiteWindowComparison_of_truncationBound (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (h :
  truncationBound _d₀ _hd₀) :
    finiteWindowComparison _d₀ _hd₀ := by
  intro κ hκ x hx f hf hc hn ε hε
  have he : 0 < ε / 2 := by positivity
  have hL : Tendsto (fun L : ℝ => 1 / (criticalDaryHighBarrierCR _d₀ * L)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (criticalDaryHighBarrierCR_pos _d₀
      _hd₀))
  filter_upwards [small_window_errors _d₀ _hd₀ hx he, eventually_ge_atTop (1 : ℕ)] with K hK hK'
  filter_upwards [hK, h κ hκ hx f hf hc hn K hK', hL.eventually (Iio_mem_nhds he)]
    with L hbad hcmp herr
  change 1 / (criticalDaryHighBarrierCR _d₀ * L) < ε / 2 at herr
  linarith

private theorem scaled_jointLimit_of_windowComparison (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hcmp :
  finiteWindowComparison _d₀ _hd₀)
    (κ : Option ℝ) (hκ : ∀ c, κ = some c → 1 ≤ c) {x : ℝ} (hx : 0 ≤ x)
    (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y)
    {a : ℕ → ℝ} {b : ℝ} (hi : ∀ K, Tendsto (infiniteMean _d₀ _hd₀ κ x f K) atTop (𝓝 (a K)))
    (ho : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun L : ℝ =>
      L * Real.exp (sharedShiftCriticalTilt _d₀ * L) * jointLaplace _d₀ _hd₀ κ L x f) atTop
      (𝓝 (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x * (b / criticalDaryHighBarrierCR _d₀))) :=
        by
  have hlim : Tendsto (normalizedJoint _d₀ _hd₀ κ x f) atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h3 : 0 < ε / 3 := by positivity
    obtain ⟨K, he, hk⟩ := ((hcmp κ hκ hx f hf hc hn _ h3).and
      (Metric.tendsto_nhds.mp ho _ h3)).exists
    have hK := finiteMean_tendsto_of_infiniteMean _d₀ _hd₀ κ hx f hf.measurable K (hi K)
    filter_upwards [he, Metric.tendsto_nhds.mp hK _ h3] with L hL ha
    calc
      dist _ _ ≤ dist _ (finiteMean _d₀ _hd₀ κ x f K L) + dist (finiteMean _d₀ _hd₀ κ x f K L) b :=
        dist_triangle _ _ _
      _ ≤ dist _ (finiteMean _d₀ _hd₀ κ x f K L) + (dist (finiteMean _d₀ _hd₀ κ x f K L) (a K) +
        dist
        (a K) b) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ < ε := by rw [Real.dist_eq (normalizedJoint _d₀ _hd₀ κ x f L)]; linarith
  have hw := (startWeight_pos _d₀ _hd₀ hx).ne'
  have hC := (criticalDaryHighBarrierCR_pos _d₀ _hd₀).ne'
  convert hlim.mul_const (criticalDaryHighBarrierStartWeight _d₀ _hd₀ x / criticalDaryHighBarrierCR
    _d₀) using 1
  · funext L
    dsimp [normalizedJoint]
    field_simp
  · ring_nf

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
