/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weak convergence under perturbations of the walk
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology

noncomputable section

namespace BGW.Laminations.RootModifiedResidualWalk

private theorem weak_tail {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} {Q : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto Q l (𝓝 ν)) (z : X) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ᶠ i in l, (Q i : Measure X) {x | (R : ℝ) ≤ dist x z} < ε := by
  let S (R : ℕ) : Set X := {x | (R : ℝ) ≤ dist x z}
  have hclosed (R : ℕ) : IsClosed (S R) :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hmono : Antitone S := by
    intro i j hij x hx
    exact (Nat.cast_le.mpr hij : (i : ℝ) ≤ j).trans hx
  have hempty : ⋂ R, S R = ∅ := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hx.elim⟩
    obtain ⟨R, hR⟩ := exists_nat_gt (dist x z)
    exact (not_le_of_gt hR (Set.mem_iInter.mp hx R)).elim
  have hlim := tendsto_measure_iInter_atTop (μ := (ν : Measure X))
    (fun R => (hclosed R).measurableSet.nullMeasurableSet) hmono
      ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨R, hR⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨R, ?_⟩
  exact eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (hclosed R)).trans_lt hR)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun i =>
      prob_le_one (μ := (Q i : Measure X)) (s := S R)))

private theorem weak_transfer {X Y : Type*} [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (P : ι → ProbabilityMeasure X) (u v : ι → X → Y)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i)) {ν : ProbabilityMeasure Y}
    (hlim : Tendsto (fun i => (P i).map (u i)) l (𝓝 ν))
    (hclose : ∀ η δ : ℝ, 0 < η → 0 < δ → ∀ᶠ i in l,
      (P i : Measure X).real {x | η ≤ dist (u i x) (v i x)} < δ) :
    Tendsto (fun i => (P i).map (v i)) l (𝓝 ν) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hf hLip
  obtain ⟨C, hC⟩ := hf
  obtain ⟨L, hL⟩ := hLip
  have h₀ := tendsto_iff_forall_lipschitz_integral_tendsto.mp hlim f ⟨C, hC⟩ ⟨L, hL⟩
  have hdiff : Tendsto (fun i =>
      (∫ x, f x ∂((P i).map (v i) : Measure Y)) -
        (∫ x, f x ∂((P i).map (u i) : Measure Y))) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let η : ℝ := ε / (2 * (1 + (L : ℝ)))
    let δ : ℝ := ε / (2 * (1 + |C|))
    have hη : 0 < η := by dsimp [η]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    filter_upwards [hclose η δ hη hδ] with i hi
    let g : X → ℝ := fun x => f (v i x) - f (u i x)
    let G : Set X := {x | dist (u i x) (v i x) < η}
    let μ : Measure X := P i
    have hG : MeasurableSet G := measurableSet_lt ((hu i).dist (hv i)) measurable_const
    have hmeas : ∀ w : X → Y, Measurable w → Integrable (fun x => f (w x)) μ := by
      intro w hw
      apply Integrable.of_bound (hL.continuous.measurable.comp hw).aestronglyMeasurable
        (|C| + ‖f (w (Classical.choice (P i).nonempty))‖)
      exact ae_of_all _ fun x => by
        have hh := hC (w x) (w (Classical.choice (P i).nonempty))
        rw [dist_eq_norm] at hh
        change ‖f (w x)‖ ≤ _
        linarith [norm_le_insert' (f (w x)) (f (w (Classical.choice (P i).nonempty))),
          le_abs_self C]
    have hgi : Integrable g μ := (hmeas _ (hv i)).sub (hmeas _ (hu i))
    have hσ : ‖∫ x in G, g x ∂μ‖ ≤ (L : ℝ) * η := by
      refine (norm_setIntegral_le_of_norm_le_const_ae' (C := (L : ℝ) * η)
        (measure_lt_top μ _) ?_).trans ?_
      · exact ae_of_all _ fun x hx => by
          rw [show ‖g x‖ = dist (f (v i x)) (f (u i x)) from (dist_eq_norm _ _).symm]
          refine (hL.dist_le_mul _ _).trans ?_
          rw [dist_comm (v i x)]
          exact mul_le_mul_of_nonneg_left (show dist (u i x) (v i x) ≤ η from hx.le)
            (NNReal.coe_nonneg L)
      · exact mul_le_of_le_one_right (by positivity) (by
          simpa [measureReal_def] using
            ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := G)))
    have hβ : ‖∫ x in Gᶜ, g x ∂μ‖ ≤ |C| * μ.real Gᶜ := by
      apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ _)
      exact ae_of_all _ fun x => by
        rw [show ‖g x‖ = dist (f (v i x)) (f (u i x)) from (dist_eq_norm _ _).symm]
        exact (hC _ _).trans (le_abs_self C)
    have he : Gᶜ = {x | η ≤ dist (u i x) (v i x)} := by ext x; simp [G]
    have hsum := (norm_add_le (∫ x in G, g x ∂μ) (∫ x in Gᶜ, g x ∂μ)).trans
      (add_le_add hσ hβ)
    rw [integral_add_compl hG hgi, integral_sub (hmeas _ (hv i)) (hmeas _ (hu i)), he] at hsum
    change dist ((∫ x, f x ∂μ.map (v i)) - (∫ x, f x ∂μ.map (u i))) 0 < ε
    rw [integral_map (hv i).aemeasurable hL.continuous.measurable.aestronglyMeasurable,
      integral_map (hu i).aemeasurable hL.continuous.measurable.aestronglyMeasurable,
      dist_zero_right]
    have hη' : (L : ℝ) * η ≤ ε / 2 := by
      dsimp [η]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have hδ' : |C| * μ.real {x | η ≤ dist (u i x) (v i x)} < ε / 2 := by
      have hb := (lt_div_iff₀ (show 0 < 2 * (1 + |C|) by positivity)).mp hi
      have hb0 : 0 ≤ μ.real {x | η ≤ dist (u i x) (v i x)} := ENNReal.toReal_nonneg
      nlinarith
    exact hsum.trans_lt (add_lt_add_of_le_of_lt hη' hδ' |>.trans_eq (by ring))
  simpa only [sub_add_cancel, zero_add] using hdiff.add h₀

end BGW.Laminations.RootModifiedResidualWalk
