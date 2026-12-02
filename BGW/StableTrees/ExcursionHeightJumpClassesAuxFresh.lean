/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.HeightProcessRestartClock

/-!
# Fresh exploration at a rational horizon

Reversing at the end of a fresh window agrees with the common reversal on the
half-open window. Occupation is continuous in its horizon, so a jump at the
restart boundary does not change the fresh clock values.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.ExcursionHeightJumpClasses

private theorem leftLim_shift_pos (f : DLoc) (t : ℝ≥0) {v : ℝ≥0} (hv : 0 < v) :
    Function.leftLim (DLoc.shift t f).1 v = Function.leftLim f.1 (t + v) - f.1 t := by
  have hmap : Tendsto (fun u : ℝ≥0 => t + u) (𝓝[<] v) (𝓝[<] (t + v)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((continuous_const.add continuous_id).tendsto v).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact add_lt_add_of_le_of_lt le_rfl hu
  have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
  apply leftLim_eq_of_tendsto
  exact ((f.2.tendsto_nhdsLT_leftLim (t + v)).comp hmap).sub_const (f.1 t)

private theorem leftLim_le_shift (f : DLoc) (t : ℝ≥0)
    (hf : ∀ v, Function.leftLim f.1 v ≤ f.1 v) (v : ℝ≥0) :
    Function.leftLim (DLoc.shift t f).1 v ≤ (DLoc.shift t f).1 v := by
  by_cases hv : 0 < v
  · rw [leftLim_shift_pos f t hv]
    exact sub_le_sub_right (hf _) _
  · have hv' : v = 0 := le_antisymm (not_lt.mp hv) zero_le
    rw [hv', leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)]

private theorem reversedAt_shift_eq_of_lt (f : DLoc) (t r : ℝ≥0) {u : ℝ≥0} (hu : u < r) :
    (reversedAt r (DLoc.shift t f)).1 u = (reversedAt (t + r) f).1 u := by
  rw [reversedAt_apply, reversedAt_apply]
  unfold reversedPath
  rw [min_eq_left hu.le, min_eq_left (hu.le.trans (le_add_left le_rfl)),
    leftLim_shift_pos f t (tsub_pos_iff_lt.mpr hu)]
  change f.1 (t + r) - f.1 t - (Function.leftLim f.1 (t + (r - u)) - f.1 t) = _
  rw [add_tsub_assoc_of_le hu.le]
  ring

private theorem supOccupation_shift_eq (f : DLoc) {t r : ℝ≥0} (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) {u : ℝ≥0} (hu : u ≤ r) :
    supOccupation ε (reversedAt r (DLoc.shift t f)) u =
      supOccupation ε (reversedAt (t + r) f) u := by
  have he (v : ℝ≥0) (hv : v < r) :
      supOccupation ε (reversedAt r (DLoc.shift t f)) v =
        supOccupation ε (reversedAt (t + r) f) v := by
    apply supOccupation_prefix_add_const (c := 0) _ ε
    intro w hw
    rw [reversedAt_shift_eq_of_lt f t r (hw.trans_lt hv), add_zero]
  rcases hu.lt_or_eq with hlt | heq
  · exact he u hlt
  · rw [heq]
    have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
    have hl : Tendsto (supOccupation ε (reversedAt r (DLoc.shift t f))) (𝓝[<] r)
        (𝓝 (supOccupation ε (reversedAt r (DLoc.shift t f)) r)) :=
      (continuous_supOccupation hε _).continuousAt.continuousWithinAt.tendsto
    have hr' : Tendsto (supOccupation ε (reversedAt (t + r) f)) (𝓝[<] r)
        (𝓝 (supOccupation ε (reversedAt (t + r) f) r)) :=
      (continuous_supOccupation hε _).continuousAt.continuousWithinAt.tendsto
    apply tendsto_nhds_unique_of_eventuallyEq hl hr'
    filter_upwards [self_mem_nhdsWithin] with v hv using he v hv

private theorem supLocalTime_shift_eq (θ : ℝ) (f : DLoc) {t r : ℝ≥0} (hr : 0 < r)
    {u : ℝ≥0} (hu : u ≤ r) :
    supLocalTime θ (reversedAt r (DLoc.shift t f)) u =
      supLocalTime θ (reversedAt (t + r) f) u := by
  unfold supLocalTime
  exact Filter.limsup_congr (Eventually.of_forall
    (fun k => supOccupation_shift_eq f hr (supEps_pos θ k) hu))

private theorem fresh_clock_at_horizon (θ : ℝ) (f : DLoc) {t r : ℝ≥0}
    (hr : 0 < r) (hf : ∀ v, Function.leftLim f.1 v ≤ f.1 v)
    (h0 : (reversedAt (t + r) f).1 0 = 0)
    (hc : ∀ u : ℝ≥0, u ≤ t + r →
      Tendsto (fun k => supOccupation (supEps θ k) (reversedAt (t + r) f) u) atTop
        (𝓝 (supLocalTime θ (reversedAt (t + r) f) u))) :
    ∀ᵐ x ∂(explorationStieltjes (DLoc.shift t f) r).measure.restrict (Ioc 0 (r : ℝ)),
      0 < x ∧ x ≤ (r : ℝ) ∧
      height θ (DLoc.shift t f) x.toNNReal =
        supLocalTime θ (reversedAt (t + r) f) r -
          supLocalTime θ (reversedAt (t + r) f) (r - x.toNNReal) := by
  let g := DLoc.shift t f
  have h0g : (reversedAt r g).1 0 = 0 := (reversedAt_shift_eq_of_lt f t r hr).trans h0
  have hcg (u : ℝ≥0) (hu : u ≤ r) :
      Tendsto (fun k => supOccupation (supEps θ k) (reversedAt r g) u) atTop
        (𝓝 (supLocalTime θ (reversedAt r g) u)) := by
    rw [show supLocalTime θ (reversedAt r g) u = _ from supLocalTime_shift_eq θ f hr hu]
    exact (tendsto_congr (fun k => supOccupation_shift_eq f hr (supEps_pos θ k) hu)).mpr
      (hc u (hu.trans (le_add_left le_rfl)))
  filter_upwards [ae_exploration_ancestral_times g (leftLim_le_shift f t hf) r,
    ae_restrict_mem measurableSet_Ioc] with x hx hm
  have hxr := Real.toNNReal_le_iff_le_coe.mpr hm.2
  have hh := (height_ancestor_clock_identity θ g hxr (leftLim_le_shift f t hf) h0g hx hcg).2
  rw [supLocalTime_shift_eq θ f hr le_rfl,
    supLocalTime_shift_eq θ f hr (show r - x.toNNReal ≤ r from tsub_le_self)] at hh
  exact ⟨hm.1, hm.2, hh⟩

private theorem fresh_source_translation (θ : ℝ) (f : DLoc) (t r : ℝ≥0)
    (hmono : Monotone (fun u : Iic (t + r) => supLocalTime θ (reversedAt (t + r) f) u))
    (hgap : ∀ h : ℝ≥0, (h : ℝ) < height θ f (t + r) → ∀ ε : ℝ, 0 < ε →
      0 < exploration θ f (t + r) (Metric.ball h ε))
    (hclock : ∀ᵐ x ∂(explorationStieltjes f (t + r)).measure.restrict
      (Ioc 0 ((t + r : ℝ≥0) : ℝ)),
      0 < x ∧ x ≤ ((t + r : ℝ≥0) : ℝ) ∧ 0 ≤ height θ f x.toNNReal ∧
        height θ f x.toNNReal = supLocalTime θ (reversedAt (t + r) f) (t + r) -
          supLocalTime θ (reversedAt (t + r) f) (t + r - x.toNNReal))
    (hfresh : ∀ᵐ x ∂(explorationStieltjes (DLoc.shift t f) r).measure.restrict
      (Ioc 0 (r : ℝ)),
      0 < x ∧ x ≤ (r : ℝ) ∧
        height θ (DLoc.shift t f) x.toNNReal =
        supLocalTime θ (reversedAt (t + r) f) r -
          supLocalTime θ (reversedAt (t + r) f) (r - x.toNNReal)) :
    let ρ := ((explorationStieltjes f (t + r)).measure.restrict (Ioc 0 (t : ℝ))).map
      (fun x : ℝ => (height θ f x.toNNReal).toNNReal)
    ∀ᵐ x ∂(explorationStieltjes (DLoc.shift t f) r).measure.restrict (Ioc 0 (r : ℝ)),
      (height θ f (((t : ℝ) + x).toNNReal)).toNNReal =
        (height θ (DLoc.shift t f) x.toNNReal).toNNReal + topHeight ρ := by
  let T := t + r
  let M := supLocalTime θ (reversedAt T f)
  let K := M T - M r
  let ρ := ((explorationStieltjes f T).measure.restrict (Ioc 0 (t : ℝ))).map
    (fun x : ℝ => (height θ f x.toNNReal).toNNReal)
  let σ := ((explorationStieltjes f T).measure.restrict (Ioc (t : ℝ) (T : ℝ))).map
    (fun x : ℝ => (height θ f x.toNNReal).toNNReal)
  have hrT : r ≤ T := le_add_left le_rfl
  have hmr := hmono (show (⟨r, hrT⟩ : Iic T) ≤ ⟨T, le_rfl⟩ from hrT)
  change M r ≤ M T at hmr
  have hK : 0 ≤ K := sub_nonneg.mpr hmr
  have hnon (g : DLoc) (s : ℝ≥0) : 0 ≤ height θ g s := by
    rw [height, supLocalTime_eq_toReal]
    exact ENNReal.toReal_nonneg
  have hKH : K ≤ height θ f T := by
    apply sub_le_self
    dsimp only [M]
    rw [supLocalTime_eq_toReal]
    exact ENNReal.toReal_nonneg
  have hb := exploration_source_order_bounds θ f t r hmono hclock
  have htop : (topHeight ρ : ℝ) = K :=
    topHeight_left_of_ordered_sum hK hKH hb.1 hb.2
      (fun h hh ε hε => by rw [← exploration_source_split θ f t r]; exact hgap h hh ε hε)
  have hsub : Ioc (t : ℝ) (T : ℝ) ⊆ Ioc 0 (T : ℝ) :=
    fun _ hx => ⟨t.2.trans_lt hx.1, hx.2⟩
  have hpart := hclock.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub))
  rw [← exploration_source_fresh f t r] at hpart
  have hback := ae_of_ae_map
    (show Measurable (fun x : ℝ => (t : ℝ) + x) from
      measurable_const.add measurable_id).aemeasurable hpart
  dsimp only
  filter_upwards [hback, hfresh] with x hx hy
  have hsum : ((t : ℝ) + x).toNNReal = t + x.toNNReal :=
    (Real.toNNReal_add t.2 (le_of_lt hy.1)).trans
      (congrArg (fun z : ℝ≥0 => z + x.toNNReal) Real.toNNReal_coe)
  have hh := hx.2.2.2
  rw [hsum, add_tsub_add_eq_tsub_left] at hh
  apply NNReal.coe_injective
  rw [NNReal.coe_add, Real.coe_toNNReal _ (hnon _ _), Real.coe_toNNReal _ (hnon _ _), htop, hsum]
  exact hh.trans (by dsimp only [K, M, T]; linarith only [hy.2.2])

/-- A single event gives fresh source translation for every restart below a rational horizon. -/
theorem ae_fresh_source_rational_horizon {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ q : ℚ, ∀ t : ℝ≥0,
      t < (q : ℝ).toNNReal →
      let r := (q : ℝ).toNNReal - t
      let ρ := ((explorationStieltjes f (t + r)).measure.restrict (Ioc 0 (t : ℝ))).map
        (fun x : ℝ => (height θ f x.toNNReal).toNNReal)
      ∀ᵐ x ∂(explorationStieltjes (DLoc.shift t f) r).measure.restrict (Ioc 0 (r : ℝ)),
        (height θ f (((t : ℝ) + x).toNNReal)).toNNReal =
          (height θ (DLoc.shift t f) x.toNNReal).toNNReal + topHeight ρ := by
  apply ae_all_iff.mpr
  intro q
  let Q := (q : ℝ).toNNReal
  by_cases hQ : 0 < Q
  · filter_upwards [ae_reversed_clock_prefix hθ hQ, ae_support_gapfree_fixed hθ Q,
      ae_exploration_source_clock hθ hQ, ae_continuousAt_stableLocalLaw hθ Q,
      ae_leftLim_le_stableLocalLaw hθ] with f hm hg hc ht hf
    intro t htQ
    let r := Q - t
    have he : t + r = Q := add_tsub_cancel_of_le htQ.le
    have h0 : (reversedAt Q f).1 0 = 0 := by
      rw [reversedAt_apply]
      unfold reversedPath
      erw [zero_min, tsub_zero, ht.continuousWithinAt.leftLim_eq]
      exact sub_self _
    have hfresh := fresh_clock_at_horizon θ f (t := t) (r := r)
      (tsub_pos_iff_lt.mpr htQ) hf (he ▸ h0) (he ▸ hm.1)
    exact fresh_source_translation θ f t r (he ▸ hm.2.2.1) (he ▸ hg) (he ▸ hc) hfresh
  · exact Eventually.of_forall fun _ _ ht => (hQ (zero_le.trans_lt ht)).elim

end BGW.StableTrees.ExcursionHeightJumpClasses
