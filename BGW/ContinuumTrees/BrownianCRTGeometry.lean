/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.VervaatBridge
public import BGW.ContinuumTrees.GluingSeparation
public import Mathlib.Probability.ProductMeasure

import BGW.ContinuumTrees.BrownianPathRegularity
import all BGW.ContinuumTrees.BrownianCRTGeometryAux
import all BGW.ContinuumTrees.BrownianCRTGeometryAuxStochastic

/-!
# Brownian CRT geometry

Deterministic coding-fibre estimates and their almost-sure Brownian consequences: the coded
tree is binary, and a uniform mass-time samples a leaf with a singleton coding fibre.
-/

@[expose] public section

open MeasureTheory Set
open BGW.ContinuumTrees.RealTree

namespace BGW.ContinuumTrees.Coding

/-- Distinct interior local-minimum values bound every coding-tree degree by three.

First, four sorted representatives give two equal-height interior local minima. Second, extended
cardinality shows that at most three circular representatives give degree at most three, via
endpoint identification and the connected complementary-arc cover. In particular, an infinite
fibre cannot pass by totalization. -/
theorem degree_le_three_of_distinct_interior_localMin
    (e : C(unitInterval, ℝ)) (h0 : e 0 = 0) (h1 : e 1 = 0)
    (hpos : ∀ t : unitInterval, t ∈ Ioo 0 1 → 0 < e t)
    (hmin : ∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin e s → IsLocalMin e t → e s = e t → s = t)
    (x : Coding.Space e) : degree x ≤ 3 := by
  by_cases hx : x = Coding.root e
  · rw [hx, degree_eq_one_root e h0 h1 hpos]
    norm_num
  have hnonneg : ∀ t : unitInterval, 0 ≤ e t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [h0]
    rcases eq_or_ne t 1 with rfl | ht1
    · rw [h1]
    exact (hpos t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
      lt_of_le_of_ne t.2.2 ht1⟩).le
  have hfibre := encard_projection_fibre_le_three e hmin x
  have hfinite : (projection e ⁻¹' {x}).Finite := finite_of_encard_le_coe hfibre
  exact (degree_le_encard_fibre_of_finite e h0 h1 hnonneg hx hfinite).trans hfibre

/-- At a two-sided-below interior time, the projected point is a leaf and every equal projection
is at the same time; thus the coding fibre is a singleton.

The seam hypotheses replace endpoint zero and global interior positivity. For every proposed
second representative, including either endpoint, a lower witness between it and `t` contradicts
zero coding distance. Together `hseam` and `hbase` identify the two endpoint projections, the
singleton-fibre argument excludes them from the fibre, and the two connected complementary-arc
images join to give degree one. -/
theorem degree_eq_one_and_eq_of_projection_eq_of_twoSided_below
    (e : C(unitInterval, ℝ)) (hseam : e 0 = e 1)
    (hbase : ∀ u : unitInterval, e 0 ≤ e u)
    (t : unitInterval) (ht : t ∈ Ioo 0 1)
    (hbelow : ∀ ⦃a b : unitInterval⦄, a < t → t < b →
      (∃ s ∈ Ioo a t, e s < e t) ∧ (∃ u ∈ Ioo t b, e u < e t)) :
    degree (Coding.projection e t) = 1 ∧
      ∀ s : unitInterval, Coding.projection e s = Coding.projection e t → s = t := by
  have hfibre : ∀ s : unitInterval, projection e s = projection e t → s = t := fun s hs =>
    eq_of_projection_eq_of_twoSided_below e t ht hbelow hs
  exact ⟨degree_eq_one_of_projection_fibre e hseam hbase t ht hfibre, hfibre⟩

/-- At an independent uniform time, almost every Vervaat excursion has values strictly below the
sampled height arbitrarily close on both sides.

This is supporting path regularity, not a class-F interface. The proof uses rational witnesses
for measurability, bridge covariance for the reverse law, and Fubini around conditional rotation
by `Coding.measurePreserving_circularShift`, with the seam and endpoints null. -/
theorem ae_twoSided_below_vervaatBridge_prod_volume :
    ∀ᵐ z ∂((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)),
    z.2 ∈ Ioo 0 1 ∧
      ∀ ⦃a b : unitInterval⦄, a < z.2 → z.2 < b →
        (∃ s ∈ Ioo a z.2, z.1 s < z.1 z.2) ∧
          (∃ u ∈ Ioo z.2 b, z.1 u < z.1 z.2) := by
  exact ae_twoSided_vervaatBridge_aux
/-- Almost every constructed Vervaat excursion codes a binary real tree.

The statement uses the unscaled coding space. The proof introduces a point and applies the
deterministic degree bound directly; it has no separate `IsBinary` wrapper. -/
theorem ae_isBinary_vervaatBridge :
    ∀ᵐ e ∂(VervaatBridge.law : Measure C(unitInterval, ℝ)),
      IsBinary (Coding.Space e) := by
  have hendpoints : ∀ᵐ e ∂(VervaatBridge.law : Measure C(unitInterval, ℝ)),
      e 0 = 0 ∧ e 1 = 0 := by
    have hm : MeasurableSet {e : C(unitInterval, ℝ) | e 0 = 0 ∧ e 1 = 0} := by
      simpa only [ofPred_and] using
        ((isClosed_eq (continuous_eval_const 0) continuous_const).inter
          (isClosed_eq (continuous_eval_const 1) continuous_const)).measurableSet
    rw [VervaatBridge.coe_law, ae_map_iff VervaatBridge.measurable_path.aemeasurable hm]
    exact ae_of_all _ fun ω => ⟨VervaatBridge.path_zero ω, VervaatBridge.path_one ω⟩
  filter_upwards [BrownianAux.ae_regular_vervaatBridge,
    VervaatBridge.ae_law_pos, hendpoints] with e hregular hpos he
  intro x
  exact degree_le_three_of_distinct_interior_localMin e he.1 he.2
    (fun t ht => hpos t ht.1 ht.2) hregular.1 x

/-- Almost every independent excursion/time pair samples a degree-one point whose coding fibre
is a singleton.

The pointwise implication gives the singleton fibre because the sampled time belongs to it.
`ae_vervaatBridge_loop_min` supplies the seam and global-minimum hypotheses. -/
theorem ae_degree_one_and_singleton_fibre_vervaatBridge :
    ∀ᵐ z ∂((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)),
    degree (Coding.projection z.1 z.2) = 1 ∧
      ∀ s : unitInterval,
        Coding.projection z.1 s = Coding.projection z.1 z.2 → s = z.2 := by
  have hloop : ∀ᵐ z ∂((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)), z.1 0 = z.1 1 ∧ ∀ t, z.1 0 ≤ z.1 t := by
    have hmap := (measurePreserving_fst
      (μ := (VervaatBridge.law : Measure C(unitInterval, ℝ)))
      (ν := (volume : Measure unitInterval))).map_eq
    have hloopMap : ∀ᵐ f ∂(((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
        (volume : Measure unitInterval)).map Prod.fst), f 0 = f 1 ∧ ∀ t, f 0 ≤ f t := by
      rw [hmap]
      exact BrownianAux.ae_vervaatBridge_loop_min
    exact ae_of_ae_map measurable_fst.aemeasurable hloopMap
  filter_upwards [hloop, ae_twoSided_below_vervaatBridge_prod_volume] with z hloop htwo
  exact degree_eq_one_and_eq_of_projection_eq_of_twoSided_below z.1 hloop.1 hloop.2
    z.2 htwo.1 htwo.2


end BGW.ContinuumTrees.Coding
