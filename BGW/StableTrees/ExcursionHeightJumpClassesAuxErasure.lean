/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.HeightProcessAncestralSupport
import BGW.StableTrees.HeightProcessRestartMeasure

/-!
# Erasure of the old exploration at an upward jump

A rational horizon after the jump orders all old source heights by a single
reversed clock. Capping the original Stieltjes function then erases the old
mass at every subsequent age.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.ExcursionHeightJumpClasses

private theorem old_source_of_clock (θ : ℝ) (f : DLoc) (t Q : ℝ≥0)
    (htQ : t < Q) (ht : Function.leftLim f.1 t ≤ futureInf f Q t)
    (hf : ∀ v, Function.leftLim f.1 v ≤ f.1 v)
    (hmono : Monotone (fun v : Iic Q => supLocalTime θ (reversedAt Q f) v))
    (hclock : ∀ s : ℝ≥0, s ≤ Q → Function.leftLim f.1 s ≤ futureInf f Q s →
      height θ f s = supLocalTime θ (reversedAt Q f) Q -
        supLocalTime θ (reversedAt Q f) (Q - s)) (r : ℝ≥0) :
    ((explorationStieltjes f (t + r)).measure.restrict (Ioc 0 (t : ℝ))).map
      (fun x : ℝ => (height θ f x.toNNReal).toNNReal) =
    eraseMass (ENNReal.ofReal (-(futureInf (DLoc.shift t f) r 0))) (exploration θ f t) := by
  let M := fun v : Iic Q => supLocalTime θ (reversedAt Q f) v
  let ψ := fun x : ℝ => (M ⟨Q, le_rfl⟩ -
    M ⟨Q - min x.toNNReal t, show Q - min x.toNNReal t ≤ Q from tsub_le_self⟩).toNNReal
  have hψ : Monotone ψ := by
    intro x y hxy
    have hmon := hmono (show
      (⟨Q - min y.toNNReal t, show Q - min y.toNNReal t ≤ Q from tsub_le_self⟩ : Iic Q) ≤
        ⟨Q - min x.toNNReal t, show Q - min x.toNNReal t ≤ Q from tsub_le_self⟩ from
          tsub_le_tsub_left (min_le_min_right t (Real.toNNReal_mono hxy)) Q)
    exact Real.toNNReal_mono (sub_le_sub_left hmon _)
  have he : ∀ᵐ x ∂(explorationStieltjes f t).measure.restrict (Ioc 0 (t : ℝ)),
      (height θ f x.toNNReal).toNNReal = ψ x := by
    filter_upwards [ae_exploration_ancestral_times f hf t, ae_restrict_mem measurableSet_Ioc]
      with x hx hxt
    have hxt' : x.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hxt.2
    have hanc : Function.leftLim f.1 x.toNNReal ≤ futureInf f Q x.toNNReal := by
      rcases hxt'.lt_or_eq with hlt | hEq
      · rw [futureInf_eq_before_ancestor f hlt htQ.le ht]
        exact hx
      · simpa only [hEq] using ht
    dsimp only [ψ, M]
    rw [min_eq_left hxt', hclock _ (hxt'.trans htQ.le) hanc]
  let c := f.1 t + futureInf (DLoc.shift t f) r 0
  have hF (v : ℝ≥0) (x : ℝ) :
      explorationStieltjes f v x = futureInf f v x.toNNReal := by
    simp only [explorationStieltjes, dite_eq_left (explorationStieltjes_spec f v), futureInfFun]
  have hFt : explorationStieltjes f t (t : ℝ) = f.1 t := by
    rw [hF, Real.toNNReal_coe, futureInf_self]
  have hI : futureInf (DLoc.shift t f) r 0 ≤ 0 := by
    have hh := futureInf_le_eval (DLoc.shift t f) r 0 0 ⟨by simp, zero_le⟩
    change futureInf (DLoc.shift t f) r 0 ≤ f.1 (t + 0) - f.1 t at hh
    simpa only [add_zero, sub_self] using hh
  have hc : c ≤ explorationStieltjes f t (t : ℝ) := by
    rw [hFt]
    exact add_le_of_nonpos_right hI
  have hcap : ∀ x ∈ Icc (0 : ℝ) (t : ℝ),
      explorationStieltjes f (t + r) x = min (explorationStieltjes f t x) c := by
    intro x hx
    rw [hF, hF, futureInf_restart_window f t r (Real.toNNReal_le_iff_le_coe.mpr hx.2)]
  have hrate : explorationStieltjes f t (t : ℝ) - c =
      -(futureInf (DLoc.shift t f) r 0) := by
    rw [hFt]
    dsimp only [c]
    ring
  have herase := map_stieltjes_min_eq_eraseMass_of_ae t.2 hc hcap hψ.measurable hψ he
  exact herase.trans (congrArg (fun m : ℝ => eraseMass (ENNReal.ofReal m) (exploration θ f t))
    hrate)

/-- The old-source erasure identity holds at every upward jump and every subsequent age. -/
theorem ae_exploration_old_source_of_jump {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0,
      Function.leftLim f.1 t < f.1 t → ∀ r : ℝ≥0,
        ((explorationStieltjes f (t + r)).measure.restrict (Ioc 0 (t : ℝ))).map
          (fun x : ℝ => (height θ f x.toNNReal).toNNReal) =
        eraseMass (ENNReal.ofReal (-(futureInf (DLoc.shift t f) r 0))) (exploration θ f t) := by
  have hrat (q : ℚ) : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      0 < (q : ℝ) →
        Monotone (fun v : Iic (q : ℝ).toNNReal =>
          supLocalTime θ (reversedAt (q : ℝ).toNNReal f) v) ∧
        ∀ s : ℝ≥0, s ≤ (q : ℝ).toNNReal →
          Function.leftLim f.1 s ≤ futureInf f (q : ℝ).toNNReal s →
          height θ f s = supLocalTime θ (reversedAt (q : ℝ).toNNReal f) (q : ℝ).toNNReal -
            supLocalTime θ (reversedAt (q : ℝ).toNNReal f) ((q : ℝ).toNNReal - s) := by
    by_cases hq : 0 < (q : ℝ)
    · have hQ := Real.toNNReal_pos.mpr hq
      filter_upwards [ae_reversed_clock_prefix hθ hQ, ae_height_ancestor_fixed hθ hQ]
        with f hg ha
      exact fun _ => ⟨hg.2.2.1, fun s hs ha' => (ha s hs ha').2.2.2⟩
    · exact Filter.Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.mpr hrat, ae_leftLim_le_stableLocalLaw hθ] with f hq hf
  intro t hj r
  obtain ⟨q, htq, hc⟩ := exists_rat_ancestor_of_jump f hj
  have hQ := hq q (t.2.trans_lt htq)
  exact old_source_of_clock θ f t (q : ℝ).toNNReal
    (Real.lt_toNNReal_iff_coe_lt.mpr htq) hc.le hf hQ.1 hQ.2 r

end BGW.StableTrees.ExcursionHeightJumpClasses
