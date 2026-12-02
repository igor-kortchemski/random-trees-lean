/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericInvariance
public import BGW.Probability.RealWalk
import all BGW.LocallyFinite.NongenericLocationAuxConcentration
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mean of the negative part for the non-generic walk

Uniform integrability of iid coordinate families and of their averages gives Vitali convergence.
For a centered iid walk, the expected positive part of its average tends to zero, hence the
expected negative part tends to the drift magnitude.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Probability.RealWalk
open BGW.Probability.WordStatistics

noncomputable section

private theorem uniformIntegrable_iid_coordinates (ν : ProbabilityMeasure ℝ)
    (hint : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) :
    UniformIntegrable (fun _i (ω : ℕ → ℝ) => ω ‹_›) 1 (iidLaw ν) := by
  have hint0 : MemLp (fun ω : ℕ → ℝ => ω 0) 1 (iidLaw ν) := by
    apply memLp_one_iff_integrable.2
    have h : Integrable (fun x : ℝ => x)
        (Measure.map (fun ω : ℕ → ℝ => ω 0) (iidLaw ν : Measure (ℕ → ℝ))) := by
      rw [map_coord ν 0]
      exact hint
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).1 h
  exact MemLp.uniformIntegrable_of_identDistrib (j := 0) (by norm_num) (by norm_num) hint0
    (fun i => ⟨(measurable_pi_apply i).aemeasurable,
      (measurable_pi_apply 0).aemeasurable, (map_coord ν i).trans (map_coord ν 0).symm⟩)

private theorem integral_coord (ν : ProbabilityMeasure ℝ) (i : ℕ) :
    ∫ ω : ℕ → ℝ, ω i ∂(iidLaw ν) = ∫ x, x ∂(ν : Measure ℝ) := by
  have hmap := integral_map (μ := (iidLaw ν : Measure (ℕ → ℝ)))
    (φ := fun ω : ℕ → ℝ => ω i) (f := id)
    (measurable_pi_apply i).aemeasurable stronglyMeasurable_id.aestronglyMeasurable
  rw [map_coord ν i] at hmap
  simpa only [id_eq] using hmap.symm

private theorem integrable_coord (ν : ProbabilityMeasure ℝ)
    (hint : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) (i : ℕ) :
    Integrable (fun ω : ℕ → ℝ => ω i) (iidLaw ν) := by
  have h : Integrable (fun x : ℝ => x)
      (Measure.map (fun ω : ℕ → ℝ => ω i) (iidLaw ν : Measure (ℕ → ℝ))) := by
    rw [map_coord ν i]
    exact hint
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).1 h

private theorem integrable_average (ν : ProbabilityMeasure ℝ)
    (hint : Integrable (fun x : ℝ => x) (ν : Measure ℝ)) (n : ℕ) :
    Integrable (fun ω : ℕ → ℝ => partialSum ω n / (n : ℝ)) (iidLaw ν) := by
  change Integrable (fun ω : ℕ → ℝ => (∑ i ∈ Finset.range n, ω i) / (n : ℝ))
    (iidLaw ν)
  exact (integrable_finsetSum _ fun i _ => integrable_coord ν hint i).div_const _

private theorem tendsto_integral_positive_part_average (ν : ProbabilityMeasure ℝ)
    (hint : Integrable (fun x : ℝ => x) (ν : Measure ℝ))
    (hmean : ∫ x, x ∂(ν : Measure ℝ) ≤ 0) :
    Tendsto (fun n : ℕ => ∫ ω : ℕ → ℝ, max (partialSum ω n / (n : ℝ)) 0
      ∂(iidLaw ν : Measure (ℕ → ℝ))) atTop (𝓝 0) := by
  let P : Measure (ℕ → ℝ) := iidLaw ν
  let c : ℝ := ∫ x, x ∂(ν : Measure ℝ)
  have hcoord (i : ℕ) :
      IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω : ℕ → ℝ => ω 0) P P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (map_coord ν i).trans (map_coord ν 0).symm⟩
  have hae := strong_law_ae_real (fun i (ω : ℕ → ℝ) => ω i)
    (integrable_coord ν hint 0) (fun _ _ hne => (iIndepFun_coord ν).indepFun hne) hcoord
  have hlim : ∀ᵐ ω : ℕ → ℝ ∂P, Tendsto (fun n : ℕ => partialSum ω n / (n : ℝ))
      atTop (𝓝 c) := by
    filter_upwards [hae] with ω hω
    simpa only [partialSum, integral_coord ν 0, c] using hω
  let f : ℕ → (ℕ → ℝ) → ℝ := fun n ω => partialSum ω n / (n : ℝ)
  have hf (n : ℕ) : AEStronglyMeasurable (f n) P := by
    exact (measurable_partialSum n).div_const _ |>.aestronglyMeasurable
  have hfg : TendstoInMeasure P f atTop (fun _ => c) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => hf n) (g := fun _ => c)
    simpa only [f] using hlim
  have hUI : UnifIntegrable f 1 P := by
    have h := uniformIntegrable_average_real (μ := P) (p := 1) (by norm_num)
      (uniformIntegrable_iid_coordinates ν hint)
    convert h.1 using 1 with n
    ext ω
    simp [f, partialSum]
  have hLp : Tendsto (fun n => eLpNorm (f n - fun _ => c) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by norm_num) hf
      (memLp_const c) hUI hfg
  have habs : Tendsto (fun n => ∫ ω, |f n ω - c| ∂P) atTop (𝓝 0) := by
    have heq (n : ℕ) : ENNReal.ofReal (∫ ω, |f n ω - c| ∂P) =
        eLpNorm (f n - fun _ => c) 1 P := by
      have hmn : AEStronglyMeasurable (f n - fun _ => c) P := (hf n).sub aestronglyMeasurable_const
      rw [eLpNorm_one_eq_lintegral_enorm hmn]
      have hfi := (integrable_average ν hint n).sub (integrable_const c)
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        ofReal_integral_norm_eq_lintegral_enorm hfi
    have ht := (ENNReal.tendsto_toReal (by simp)).comp hLp
    apply ht.congr'
    filter_upwards [] with n
    change ENNReal.toReal (eLpNorm (f n - fun _ => c) 1 P) = _
    rw [← heq n, ENNReal.toReal_ofReal (integral_nonneg fun ω => abs_nonneg _)]
  apply squeeze_zero (fun n => integral_nonneg fun ω => le_max_right _ _) (fun n => ?_) habs
  apply integral_mono_of_nonneg (Eventually.of_forall fun ω => le_max_right _ _)
    ((integrable_average ν hint n).sub (integrable_const c)).norm
  filter_upwards [] with ω
  have hm : c ≤ 0 := hmean
  change max (f n ω) 0 ≤ |f n ω - c|
  rcases le_total (f n ω) c with hfc | hcf
  · have h0 : f n ω ≤ 0 := hfc.trans hm
    rw [max_eq_right h0]
    exact abs_nonneg _
  by_cases h0 : f n ω ≤ 0
  · rw [max_eq_right h0]
    exact abs_nonneg _
  · have hpos : 0 < f n ω := lt_of_not_ge h0
    rw [max_eq_left hpos.le, abs_of_nonneg (sub_nonneg.mpr hcf)]
    linarith

private theorem nongeneric_tendsto_mean_negative_part
    {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    Tendsto (fun n : ℕ => ∫ ω : ℕ → ℝ, max (-(partialSum ω n / (n : ℝ))) 0
      ∂(iidLaw ⟨(incrementLaw μ).map (fun z : ℤ => (z : ℝ)), by
        let _ : IsProbabilityMeasure (incrementLaw μ) := by
          unfold incrementLaw
          infer_instance
        infer_instance⟩ : Measure (ℕ → ℝ))) atTop (𝓝 γ) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  obtain ⟨hint, hmean⟩ := nongeneric_increment_integral h hγ
  let ν : ProbabilityMeasure ℝ :=
    ⟨(incrementLaw μ).map (fun z : ℤ => (z : ℝ)), inferInstance⟩
  have hνint : Integrable (fun x : ℝ => x) (ν : Measure ℝ) := by
    change Integrable id ((incrementLaw μ).map (fun z : ℤ => (z : ℝ)))
    apply (integrable_map_measure (g := id) measurable_id.aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).2
    simpa only [Function.comp_def, id_eq] using hint
  have hνmean : ∫ x, x ∂(ν : Measure ℝ) = -γ := by
    have hm := integral_map (μ := incrementLaw μ) (φ := fun z : ℤ => (z : ℝ))
      (f := id) (measurable_of_countable _).aemeasurable
      stronglyMeasurable_id.aestronglyMeasurable
    change (∫ x : ℝ, x ∂((incrementLaw μ).map (fun z : ℤ => (z : ℝ)))) = -γ
    simpa only [id_eq] using hm.trans hmean
  have hγpos : 0 < γ := by
    have hm := h.mean_lt_one
    rw [hγ] at hm
    linarith
  have hp := tendsto_integral_positive_part_average ν hνint (by
    rw [hνmean]
    exact neg_nonpos.mpr hγpos.le)
  have hmeanSum (n : ℕ) (hn : n ≠ 0) :
      ∫ ω : ℕ → ℝ, partialSum ω n / (n : ℝ) ∂(iidLaw ν) = -γ := by
    change (∫ ω : ℕ → ℝ, (∑ i ∈ Finset.range n, ω i) / (n : ℝ) ∂(iidLaw ν)) = -γ
    rw [integral_div]
    rw [integral_finsetSum _ (fun i _ => integrable_coord ν hνint i)]
    simp only [integral_coord ν, hνmean, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have hid (n : ℕ) (ω : ℕ → ℝ) : max (-(partialSum ω n / (n : ℝ))) 0 =
      max (partialSum ω n / (n : ℝ)) 0 - partialSum ω n / (n : ℝ) := by
    by_cases hx : 0 ≤ partialSum ω n / (n : ℝ)
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      simp
    · have hx' : partialSum ω n / (n : ℝ) ≤ 0 := le_of_not_ge hx
      rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
      ring
  have heq (n : ℕ) (hn : n ≠ 0) :
      (∫ ω : ℕ → ℝ, max (-(partialSum ω n / (n : ℝ))) 0 ∂(iidLaw ν)) =
      (∫ ω : ℕ → ℝ, max (partialSum ω n / (n : ℝ)) 0 ∂(iidLaw ν)) + γ := by
    have hf : Integrable (fun ω : ℕ → ℝ => partialSum ω n / (n : ℝ)) (iidLaw ν) :=
      integrable_average ν hνint n
    have hpos : Integrable (fun a : ℕ → ℝ => max (partialSum a n / (n : ℝ)) 0)
        (iidLaw ν) := hf.sup (integrable_const 0)
    rw [integral_congr_ae (ae_of_all _ fun ω => hid n ω),
      integral_sub hpos hf, hmeanSum n hn, sub_neg_eq_add]
  have ht : Tendsto (fun n : ℕ =>
      ∫ ω : ℕ → ℝ, max (-(partialSum ω n / (n : ℝ))) 0 ∂(iidLaw ν))
      atTop (𝓝 ((0 : ℝ) + γ)) := by
    apply (hp.add_const γ).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (heq n hn.ne').symm
  simpa only [zero_add] using ht


end

end BGW.LocallyFinite
