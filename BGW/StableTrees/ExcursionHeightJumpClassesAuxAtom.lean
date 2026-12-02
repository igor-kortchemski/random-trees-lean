/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.HeightProcessAncestralSupport
import BGW.StableTrees.ExhaustionBasic
public import BGW.StableTrees.LargeJumpAmplitude

/-!
# Ancestral heights below an upward jump

At a rational horizon within the jump's ancestral window, the reversed path
crosses a new level at the reversed jump. Strict clock growth after that crossing
separates all earlier ancestral heights from the height of the jump.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.ExcursionHeightJumpClasses

private theorem strictPassageAbove_eq_of_leftSup_lt (g : DLoc) {x : ℝ} {v : ℝ≥0}
    (hleft : Function.leftLim (supRunning g) v < x) (hx : x < g.1 v) :
    DLoc.strictPassageAbove x g = (v : WithTop ℝ≥0) := by
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le _ hx)
  · apply le_iInf
    intro u
    apply le_iInf
    intro hu
    apply WithTop.coe_le_coe.mpr
    by_contra! huv
    exact (not_lt_of_ge ((eval_le_supRunning g (t := u) le_rfl).trans
      (((monotone_supRunning g).le_leftLim huv).trans hleft.le))) hu

/-- Earlier ancestors of an upward jump lie strictly below its height. -/
theorem ae_height_lt_of_ancestor_of_jump {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ s t : ℝ≥0, s < t →
      Function.leftLim f.1 s ≤ futureInf f t s → Function.leftLim f.1 t < f.1 t →
      height θ f s < height θ f t := by
  have hrat (q : ℚ) :
      ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
        ∀ s t : ℝ≥0, s < t → t < (q : ℝ).toNNReal →
          Function.leftLim f.1 s ≤ futureInf f t s →
          Function.leftLim f.1 t < futureInf f (q : ℝ).toNNReal t →
          height θ f s < height θ f t := by
    let Q := (q : ℝ).toNNReal
    by_cases hQ : 0 < Q
    · filter_upwards [ae_height_ancestor_fixed hθ hQ, ae_reversed_passage_clock_growth hθ hQ,
        ae_leftLim_le_stableLocalLaw hθ] with f ha hg hf
      intro s t hst htQ hs ht
      have hsQ : Function.leftLim f.1 s ≤ futureInf f Q s := by
        rw [futureInf_eq_before_ancestor f hst htQ.le ht.le]
        exact hs
      let g := reversedAt Q f
      let v := Q - t
      have hv : v < Q := tsub_lt_self hQ (zero_le.trans_lt hst)
      have hage : v < Q - s := tsub_lt_tsub_left_of_le htQ.le hst
      have hleft : Function.leftLim (supRunning g) v = f.1 Q - futureInf f Q t :=
        leftLim_supRunning_reversedAt f htQ hf
      have heval : g.1 v = f.1 Q - Function.leftLim f.1 t := by
        rw [reversedAt_apply]
        unfold reversedPath
        rw [min_eq_left (show v ≤ Q from tsub_le_self)]
        rw [show Q - v = t from tsub_tsub_cancel_of_le htQ.le]
      obtain ⟨x, hxleft, hxright⟩ := exists_rat_btwn
        (show f.1 Q - futureInf f Q t < g.1 v by rw [heval]; linarith only [ht])
      have hx0 : 0 ≤ (x : ℝ) := (sub_nonneg.mpr
        (futureInf_le_eval f Q t Q ⟨min_le_right _ _, le_rfl⟩)).trans hxleft.le
      have hxc : ((x : ℝ).toNNReal : ℝ) = x := Real.coe_toNNReal _ hx0
      have hp := strictPassageAbove_eq_of_leftSup_lt g
        (show Function.leftLim (supRunning g) v < ((x : ℝ).toNNReal : ℝ) by
          rw [hleft, hxc]; exact hxleft)
        (show ((x : ℝ).toNNReal : ℝ) < g.1 v by rw [hxc]; exact hxright)
      let τ : ℝ≥0∞ := DLoc.strictPassageAbove ((x : ℝ).toNNReal : ℝ) g
      have hgt := hg x
      change τ < (Q : ℝ≥0∞) → ∀ r : ℝ≥0, τ.toNNReal < r → r ≤ Q →
        supLocalTime θ g τ.toNNReal < supLocalTime θ g r at hgt
      change τ = (v : ℝ≥0∞) at hp
      rw [hp, ENNReal.toNNReal_coe] at hgt
      have hclock := hgt (ENNReal.coe_lt_coe.mpr hv) (Q - s) hage tsub_le_self
      rw [(ha s (hst.le.trans htQ.le) hsQ).2.2.2, (ha t htQ.le ht.le).2.2.2]
      exact sub_lt_sub_left hclock _
    · exact Eventually.of_forall fun _ _ _ hs ht => (hQ ((zero_le.trans_lt hs).trans ht)).elim
  filter_upwards [ae_all_iff.mpr hrat] with f hf
  intro s t hst ha hj
  obtain ⟨q, hq, hanc⟩ := exists_rat_ancestor_of_jump f hj
  exact hf q s t hst (Real.lt_toNNReal_iff_coe_lt.mpr hq) ha hanc

/-- The terminal source atom at a positive upward jump is its physical size. -/
private theorem exploration_source_terminal_atom (f : DLoc) {t : ℝ≥0} (ht : 0 < t)
    (hj : Function.leftLim f.1 t < f.1 t) :
    (explorationStieltjes f t).measure {(t : ℝ)} =
      ENNReal.ofReal (physicalJumpSize f t) := by
  have h := Exhaustion.futureInfSource_singleton f t (t : ℝ)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hst : ({(t : ℝ)} : Set ℝ) ⊆ Set.Ioc 0 (t : ℝ) :=
    Set.singleton_subset_iff.mpr ⟨ht0, le_rfl⟩
  have hcoe : ((t : ℝ).toNNReal) = t := Real.toNNReal_coe
  have ha : Exhaustion.Ancestral f (t : ℝ).toNNReal t := by
    rw [hcoe]
    refine ⟨le_rfl, ?_⟩
    rw [futureInf_self]
    exact hj.le
  rw [Exhaustion.futureInfSource, Measure.restrict_apply (measurableSet_singleton (t : ℝ)),
    Set.inter_eq_left.mpr hst, Exhaustion.ancestralResidual,
    ite_eq_left ⟨ht0, le_rfl, ha⟩, hcoe, futureInf_self] at h
  simpa only [physicalJumpSize] using h

/-- The terminal jump supplies the entire atom at the raw top height. -/
theorem ae_exploration_raw_jump_atom {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0,
      Function.leftLim f.1 t < f.1 t →
      exploration θ f t {(height θ f t).toNNReal} =
        ENNReal.ofReal (physicalJumpSize f t) := by
  filter_upwards [ae_height_lt_of_ancestor_of_jump hθ, ae_leftLim_le_stableLocalLaw hθ]
    with f hlt hf
  intro t hj
  have ht : 0 < t := by
    by_contra! h
    have hz : t = 0 := le_antisymm h zero_le
    subst t
    rw [leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)] at hj
    exact (lt_irrefl _) hj
  let F := explorationStieltjes f t
  let A := fun s : ℝ => (height θ f s.toNNReal).toNNReal
  have hA : Measurable A := measurable_exploration_heightMap θ f
  have hnon (s : ℝ≥0) : 0 ≤ height θ f s := by
    rw [height, supLocalTime_eq_toReal]
    exact ENNReal.toReal_nonneg
  rw [exploration, Measure.map_apply hA (measurableSet_singleton _)]
  calc
    (F.measure.restrict (Ioc 0 (t : ℝ))) (A ⁻¹' {(height θ f t).toNNReal}) =
        (F.measure.restrict (Ioc 0 (t : ℝ))) {(t : ℝ)} := by
      apply measure_congr
      filter_upwards [ae_exploration_ancestral_times f hf t,
        ae_restrict_mem measurableSet_Ioc] with s hs hst
      apply propext
      constructor
      · intro he
        by_contra! hne
        have hst' : s < (t : ℝ) := lt_of_le_of_ne hst.2 hne
        have hst'' : s.toNNReal < t :=
          (Real.toNNReal_lt_iff_lt_coe (le_of_lt hst.1)).mpr hst'
        have hstrict := hlt s.toNNReal t hst'' hs hj
        have he' := congrArg (fun x : ℝ≥0 => (x : ℝ))
          (show (height θ f s.toNNReal).toNNReal = (height θ f t).toNNReal from he)
        rw [Real.coe_toNNReal _ (hnon s.toNNReal), Real.coe_toNNReal _ (hnon t)] at he'
        exact (ne_of_lt hstrict) he'
      · rintro (rfl : s = (t : ℝ))
        simp only [mem_preimage, A, Real.toNNReal_coe, mem_singleton_iff]
    _ = F.measure {(t : ℝ)} := by
      have hsub : ({(t : ℝ)} : Set ℝ) ⊆ Ioc 0 (t : ℝ) :=
        singleton_subset_iff.mpr ⟨NNReal.coe_pos.mpr ht, le_rfl⟩
      rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.mpr hsub]
    _ = _ := exploration_source_terminal_atom f ht hj

end BGW.StableTrees.ExcursionHeightJumpClasses
