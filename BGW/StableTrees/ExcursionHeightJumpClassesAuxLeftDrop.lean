/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExcursionHeightJumpClassesAuxSupport
import BGW.StableTrees.ExcursionHeightJumpClassesAuxAtom
import BGW.StableTrees.StableLocalMarkov
import BGW.StableTrees.HeightProcessRestartSource

/-!
# The height drops before every upward jump

If heights stayed at or above the jump height after an earlier rational time,
the fresh source at the jump would consist solely of the endpoint atom. The
shifted exploration has gap-free support below its positive jump height.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.ExcursionHeightJumpClasses

private theorem ae_gapfree_at_jumps {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0,
      Function.leftLim f.1 t < f.1 t →
        ∀ h : ℝ≥0, (h : ℝ) < height θ f t → ∀ ε : ℝ, 0 < ε →
          0 < exploration θ f t (Metric.ball h ε) := by
  have hrat (q : ℚ) : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      0 < (q : ℝ) → ∀ t : ℝ≥0, t ≤ (q : ℝ).toNNReal →
        Function.leftLim f.1 t ≤ futureInf f (q : ℝ).toNNReal t →
        ∀ h : ℝ≥0, (h : ℝ) < height θ f t → ∀ ε : ℝ, 0 < ε →
          0 < exploration θ f t (Metric.ball h ε) := by
    by_cases hq : 0 < (q : ℝ)
    · filter_upwards [ae_exploration_support_ancestors_fixed hθ (Real.toNNReal_pos.mpr hq)]
        with f hf
      exact fun _ t ht ha => (hf t ht ha).2
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.mpr hrat] with f hf
  intro t hj
  obtain ⟨q, hq, ha⟩ := exists_rat_ancestor_of_jump f hj
  exact hf q (t.2.trans_lt hq) t (Real.lt_toNNReal_iff_coe_lt.mpr hq).le ha.le

private theorem positive_ball_on_early_source {θ : ℝ} {g : DLoc} {r : ℝ≥0}
    (hpos : 0 < height θ g r)
    (hgap : ∀ h : ℝ≥0, (h : ℝ) < height θ g r → ∀ ε : ℝ, 0 < ε →
        0 < exploration θ g r (Metric.ball h ε)) :
    ¬ (∀ᵐ x ∂(explorationStieltjes g r).measure.restrict (Ioc 0 (r : ℝ)),
      x = (r : ℝ)) := by
  intro he
  let ε := height θ g r / 2
  have hε : 0 < ε := half_pos hpos
  have hball := hgap 0 (by simpa only [NNReal.coe_zero] using hpos) ε hε
  rw [exploration, Measure.map_apply (measurable_exploration_heightMap θ g) measurableSet_ball]
    at hball
  have hz : ((explorationStieltjes g r).measure.restrict (Ioc 0 (r : ℝ)))
      ((fun x : ℝ => (height θ g x.toNNReal).toNNReal) ⁻¹' Metric.ball 0 ε) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [he] with x hx
    rw [hx, mem_preimage, Real.toNNReal_coe, Metric.mem_ball, NNReal.dist_eq,
      NNReal.coe_zero, Real.coe_toNNReal _ hpos.le, sub_zero, abs_of_nonneg hpos.le]
    exact not_lt_of_ge (half_le_self hpos.le)
  exact (ne_of_gt hball) hz

/-- Every left neighborhood of an upward jump contains a strictly lower height. -/
theorem ae_left_drop_at_jumps {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0,
      Function.leftLim f.1 t < f.1 t → ∀ l < t,
        ∃ v ∈ Icc l t, heightLoc θ f v < heightLoc θ f t := by
  have h : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hshift (q : ℚ) :
      ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
        (∀ r : ℝ≥0,
          Function.leftLim (DLoc.shift (q : ℝ).toNNReal f).1 r <
            (DLoc.shift (q : ℝ).toNNReal f).1 r →
            0 < height θ (DLoc.shift (q : ℝ).toNNReal f) r) ∧
        ∀ r : ℝ≥0,
          Function.leftLim (DLoc.shift (q : ℝ).toNNReal f).1 r <
            (DLoc.shift (q : ℝ).toNNReal f).1 r →
            ∀ x : ℝ≥0, (x : ℝ) < height θ (DLoc.shift (q : ℝ).toNNReal f) r →
              ∀ ε : ℝ, 0 < ε → 0 < exploration θ (DLoc.shift (q : ℝ).toNNReal f) r
                (Metric.ball x ε) := by
    let p := (q : ℝ).toNNReal
    have hm : Measurable (DLoc.shift p) :=
      DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)
    have he := (ae_height_pos_at_jumps h).and (ae_gapfree_at_jumps h)
    rw [← map_shift_stableLocalLaw h p] at he
    exact ae_of_ae_map hm.aemeasurable he
  filter_upwards [ae_all_iff.mpr hshift, ae_height_lt_of_ancestor_of_jump h,
    ae_leftLim_le_stableLocalLaw h, ae_heightLoc_eq_height_at_jumps h, ae_source_jump hθ]
      with f hg hlt hn hH hJ
  intro t hj l hlt'
  by_contra! hnot
  obtain ⟨q, hlq, hqt⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt')
  let p := (q : ℝ).toNNReal
  let r := t - p
  let g := DLoc.shift p f
  have hlp : l < p := Real.lt_toNNReal_iff_coe_lt.mpr hlq
  have hpt : p < t := (Real.toNNReal_lt_iff_lt_coe (l.2.trans hlq.le)).mpr hqt
  have hr : 0 < r := tsub_pos_iff_lt.mpr hpt
  have hsum : p + r = t := add_tsub_cancel_of_le hpt.le
  have hgj : Function.leftLim g.1 r < g.1 r := by
    apply sub_pos.mp
    change 0 < physicalJumpSize g r
    rw [physicalJumpSize_shift f p hr, hsum]
    exact sub_pos.mpr hj
  have hHjump : heightLoc θ f t = height θ f t := hH t (zero_le.trans_lt hpt) hj
  let ν := (explorationStieltjes f t).measure.restrict (Ioc (p : ℝ) (t : ℝ))
  have hsub : Ioc (p : ℝ) (t : ℝ) ⊆ Ioc 0 (t : ℝ) :=
    fun _ hx => ⟨p.2.trans_lt hx.1, hx.2⟩
  have hν : ∀ᵐ x ∂ν, x = (t : ℝ) := by
    have hle := ae_mono (Measure.restrict_mono_set (explorationStieltjes f t).measure hsub)
    filter_upwards [(hJ t).filter_mono hle,
      (ae_exploration_ancestral_times f hn t).filter_mono hle,
      ae_restrict_mem measurableSet_Ioc] with x hx hxa hpx
    by_contra! hne
    have hxt : x.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hx.1.le).mpr
      (lt_of_le_of_ne hpx.2 hne)
    have hpx' : p < x.toNNReal := Real.lt_toNNReal_iff_coe_lt.mpr hpx.1
    have hH' := hH x.toNNReal (Real.toNNReal_pos.mpr hx.1) hx.2
    have hge := hnot x.toNNReal ⟨hlp.le.trans hpx'.le, hxt.le⟩
    rw [hHjump, hH'] at hge
    exact (hlt x.toNNReal t hxt hxa hj).not_ge hge
  have hmap := exploration_source_fresh f p r
  rw [hsum] at hmap
  change ∀ᵐ x ∂(explorationStieltjes f t).measure.restrict (Ioc (p : ℝ) (t : ℝ)),
    x = (t : ℝ) at hν
  rw [← hmap] at hν
  have hback := ae_of_ae_map
    (show Measurable (fun x : ℝ => (p : ℝ) + x) from
      measurable_const.add measurable_id).aemeasurable hν
  have hterminal : ∀ᵐ x ∂(explorationStieltjes g r).measure.restrict (Ioc 0 (r : ℝ)),
      x = (r : ℝ) := by
    have hsum' := congrArg (fun z : ℝ≥0 => (z : ℝ)) hsum
    rw [NNReal.coe_add] at hsum'
    filter_upwards [hback] with x hx
    linarith only [hx, hsum']
  exact positive_ball_on_early_source ((hg q).1 r hgj) ((hg q).2 r hgj) hterminal

end BGW.StableTrees.ExcursionHeightJumpClasses
