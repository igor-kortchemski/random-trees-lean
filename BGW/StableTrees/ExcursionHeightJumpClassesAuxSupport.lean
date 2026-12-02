/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExcursionHeightJumpClassesAuxHeight
import BGW.StableTrees.ExhaustionFinal
import BGW.StableTrees.HeightProcessRestartClock
import BGW.StableTrees.HeightBridgesErasedClock
import BGW.StableTrees.StableProcessBrownian
import BGW.StableTrees.LadderJumpEstimateAux
import Mathlib.MeasureTheory.Measure.Support

/-!
# Exploration support at arbitrary horizons

The stable source is carried by jumps, where the raw and continuous heights
agree. Near a horizon of positive height, a lower strip is carried entirely
by the old source of an earlier rational horizon.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.ExcursionHeightJumpClasses

private theorem ae_heightLoc_eq_height_of_stopping_jump {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {S : DLoc → ℝ≥0∞} (hS : IsStoppingTime DLoc.filtration S) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), S f < ⊤ →
      ∀ t : ℝ≥0, (S f).toNNReal = t → 0 < t → Function.leftLim f.1 t < f.1 t →
        heightLoc θ f t = height θ f t := by
  have hshift := ae_shiftAt_of_ae hθ hS (ae_tendsto_heightApprox_heightLoc hθ)
  filter_upwards [ae_tendsto_heightApprox_heightLoc hθ, hshift,
    ae_heightApprox_ancestral hθ] with f hf hg hc
  intro hfin t htS ht hj
  obtain ⟨q, hq, hanc⟩ := exists_rat_ancestor_of_jump f hj
  let Q := (q : ℝ).toNNReal
  have htQ : t < Q := Real.lt_toNNReal_iff_coe_lt.mpr hq
  have hqeq : t + (Q - t) = Q := add_tsub_cancel_of_le htQ.le
  have hwindow : Function.leftLim f.1 t ≤ futureInf f (t + (Q - t)) t := by
    rw [hqeq]
    exact hanc.le
  have hgf := hg hfin
  have he : DLoc.shiftAt S f = DLoc.shift t f := congrArg (fun v => DLoc.shift v f) htS
  rw [he] at hgf
  have hH := heightLoc_add_of_leftLim_le θ f ht (tsub_pos_iff_lt.mpr htQ)
    hwindow (hc t t (Or.inr ⟨rfl, hj⟩)).1 hf hgf 0 zero_le
  simpa only [add_zero, heightLoc_zero] using hH

/-- The raw height agrees with the continuous height at every upward jump. -/
theorem ae_heightLoc_eq_height_at_jumps {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      Function.leftLim f.1 t < f.1 t → heightLoc θ f t = height θ f t := by
  have hN (n : ℕ) :=
    ae_heightLoc_eq_height_of_stopping_jump hθ (Exhaustion.jumpCover_spec.2.1 n)
  filter_upwards [ae_all_iff.mpr hN] with f hf
  intro t ht hj
  obtain ⟨n, hn⟩ := Exhaustion.jumpCover_spec.2.2 f t ht hj.ne'
  have hn' : (Exhaustion.jumpCover n f : ℝ≥0∞) = (t : ℝ≥0∞) := hn
  exact hf n (hn' ▸ ENNReal.coe_lt_top) t
    (by rw [hn', ENNReal.toNNReal_coe]) ht hj

/-- Every exploration source for the pure-jump law is carried by upward jumps. -/
theorem ae_source_jump {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0,
      ∀ᵐ x ∂((explorationStieltjes f t).measure.restrict (Ioc 0 (t : ℝ))), 0 < x ∧
        Function.leftLim f.1 x.toNNReal < f.1 x.toNNReal := by
  filter_upwards [Exhaustion.ae_exhausts hθ, ae_leftLim_le_stableLocalLaw ⟨hθ.1, hθ.2.le⟩]
    with f hf hn
  intro t
  let μ := Exhaustion.futureInfSource f t
  have hcount := (Exhaustion.exhaustionDefect_eq_zero_iff f t).mp
    ((Exhaustion.exhaustsAt_iff_defect_eq_zero f t).mp (hf t))
  obtain ⟨A, hA, hnull⟩ := hcount
  let J : Set ℝ := {x | Function.leftLim f.1 x.toNNReal < f.1 x.toNNReal}
  have hz : μ (A ∩ Jᶜ) = 0 := by
    rw [← biUnion_of_singleton (A ∩ Jᶜ), measure_biUnion_null_iff (hA.mono inter_subset_left)]
    intro x hx
    have he : Function.leftLim f.1 x.toNNReal = f.1 x.toNNReal :=
      le_antisymm (hn _) (not_lt.mp hx.2)
    rw [Exhaustion.futureInfSource_singleton, Exhaustion.ancestralResidual_zero_of_no_jump _ _ _ he,
      ENNReal.ofReal_zero]
  have hnot : μ Jᶜ = 0 := by
    apply measure_mono_null (show Jᶜ ⊆ Aᶜ ∪ (A ∩ Jᶜ) from ?_)
      (measure_union_null hnull hz)
    intro x hx
    by_cases hmem : x ∈ A
    · exact Or.inr ⟨hmem, hx⟩
    · exact Or.inl hmem
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnot,
    ae_restrict_mem (μ := (explorationStieltjes f t).measure)
      (measurableSet_Ioc (a := (0 : ℝ)) (b := (t : ℝ)))] with x hx hxt
  exact ⟨hxt.1, not_not.mp hx⟩

private theorem eraseMass_apply_of_tail_pos {ρ : Measure ℝ≥0} {m : ℝ≥0∞} {h : ℝ≥0}
    (htail : 0 < eraseMass m ρ (Ioi h))
    {U : Set ℝ≥0} (hU : MeasurableSet U) (hsub : U ⊆ Iio h) :
    eraseMass m ρ U = ρ U := by
  by_cases hm : m = 0
  · rw [hm, eraseMass_zero]
  have hc : h < eraseCut m ρ := by
    by_contra! hle
    have he : eraseMass m ρ (Ioi h) = 0 := by
      rw [eraseMass, ite_eq_right hm, Measure.add_apply, Measure.restrict_apply measurableSet_Ioi,
        Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
        indicator_of_notMem (show eraseCut m ρ ∉ Ioi h from not_lt.mpr hle)]
      have hz : Ioi h ∩ Iio (eraseCut m ρ) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ hx => (hx.1.trans hx.2).not_ge hle
      simp only [hz, measure_empty, smul_zero, add_zero]
    exact (ne_of_gt htail) he
  rw [eraseMass, ite_eq_right hm, Measure.add_apply, Measure.restrict_apply hU,
    inter_eq_left.mpr (hsub.trans (Iio_subset_Iio hc.le)), Measure.smul_apply,
    Measure.dirac_apply' _ hU, indicator_of_notMem (show eraseCut m ρ ∉ U from fun hx =>
      hc.not_ge (show eraseCut m ρ < h from hsub hx).le), smul_zero, add_zero]

private theorem mass_Ioo_pos_of_gapfree {ρ : Measure ℝ≥0} {a b : ℝ≥0} {H : ℝ}
    (hab : a < b) (hb : (b : ℝ) ≤ H)
    (hgap : ∀ h : ℝ≥0, (h : ℝ) < H → ∀ ε : ℝ, 0 < ε → 0 < ρ (Metric.ball h ε)) :
    0 < ρ (Ioo a b) := by
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo x ⟨hax, hxb⟩
  exact (hgap x ((NNReal.coe_lt_coe.mpr hxb).trans_le hb) ε hε).trans_le (measure_mono hsub)

private theorem old_source_le_exploration (θ : ℝ) (f : DLoc) {p T Q : ℝ≥0}
    (hpT : p ≤ T) (hTQ : T ≤ Q) :
    ((Exhaustion.futureInfSource f Q).restrict (Ioc 0 (p : ℝ))).map
        (fun x : ℝ => (height θ f x.toNNReal).toNNReal) ≤ exploration θ f T := by
  apply Measure.map_mono _ (measurable_exploration_heightMap θ f)
  have hsub : Ioc 0 (p : ℝ) ⊆ Ioc 0 (T : ℝ) :=
    Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hpT)
  exact (Measure.restrict_mono_set _ hsub).trans (Exhaustion.futureInfSource_restrict_le f hTQ)

/-- The continuous height is bounded above by the exploration top at every time, provided
the exploration is bounded above by its continuous height at every time. -/
theorem ae_topHeight_all_of_upper_bounds {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      (∀ T : ℝ≥0, exploration θ f T (Ioi (heightLoc θ f T).toNNReal) = 0) →
      ∀ T : ℝ≥0, (topHeight (exploration θ f T) : ℝ) = heightLoc θ f T := by
  have h : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hgap (q : ℚ) := ae_support_gapfree_fixed h (q : ℝ).toNNReal
  have hmod (q : ℚ) := ae_heightLoc_eq_height h (q : ℝ).toNNReal
  have hold (p q : ℚ) := ae_exploration_old_source h (p : ℝ).toNNReal
    ((q : ℝ).toNNReal - (p : ℝ).toNNReal)
  have hold' := ae_all_iff.mpr fun p : ℚ => ae_all_iff.mpr (hold p)
  filter_upwards [ae_all_iff.mpr hgap, ae_all_iff.mpr hmod, hold',
      ae_source_jump hθ, ae_heightLoc_eq_height_at_jumps h] with f hG hH hE hJ hHJ
  intro hupper T
  let H := (heightLoc θ f T).toNNReal
  have hHcoe : (H : ℝ) = heightLoc θ f T := Real.coe_toNNReal _ (heightLoc_nonneg θ f T)
  suffices hEq : topHeight (exploration θ f T) = H by
    rw [hEq, hHcoe]
  apply le_antisymm
  · exact csSup_le' fun _ hx => support_le_of_mass_above_zero (hupper T) hx
  · by_contra! hbad
    let a := topHeight (exploration θ f T)
    obtain ⟨b, hab, hbH⟩ := exists_between hbad
    obtain ⟨c, hbc, hcH⟩ := exists_between hbH
    have hc : (c : ℝ) < heightLoc θ f T := (NNReal.coe_lt_coe.mpr hcH).trans_eq hHcoe
    have ht0 : 0 < T := by
      by_contra! ht
      have hzero : T = 0 := le_antisymm ht zero_le
      rw [hzero, heightLoc_zero] at hc
      exact c.2.not_gt hc
    have hn := (continuous_heightLoc θ f).continuousAt.eventually (eventually_gt_nhds hc)
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp hn
    obtain ⟨P, _, hP, hlimP⟩ := dense_isRationalTime.exists_seq_strictMono_tendsto_of_lt ht0
    obtain ⟨Q, _, hQ, hlimQ⟩ := dense_isRationalTime.exists_seq_strictAnti_tendsto T
    obtain ⟨i, hi⟩ := (hlimP.eventually (Metric.ball_mem_nhds T hδ)).exists
    obtain ⟨j, hj⟩ := (hlimQ.eventually (Metric.ball_mem_nhds T hδ)).exists
    let p := P i
    let q := Q j
    have hp : p < T := (hP i).1.2
    have hq : T < q := (hQ j).1
    have hpq : p ≤ q := (hp.trans hq).le
    have hwindow (s : ℝ≥0) (hps : p ≤ s) (hsq : s ≤ q) :
        (c : ℝ) < heightLoc θ f s := by
      apply hnear
      have hi' : |(p : ℝ) - (T : ℝ)| < δ := hi
      have hj' : |(q : ℝ) - (T : ℝ)| < δ := hj
      change |(s : ℝ) - (T : ℝ)| < δ
      exact abs_lt.mpr ⟨(abs_lt.mp hi').1.trans_le
        (sub_le_sub_right (NNReal.coe_le_coe.mpr hps) _),
        (sub_le_sub_right (NNReal.coe_le_coe.mpr hsq) _).trans_lt (abs_lt.mp hj').2⟩
    obtain ⟨p', hp'⟩ := (hP i).2
    obtain ⟨q', hq'⟩ := (hQ j).2
    have hpRead : (p' : ℝ).toNNReal = p := by rw [hp', Real.toNNReal_coe]
    have hqRead : (q' : ℝ).toNNReal = q := by rw [hq', Real.toNNReal_coe]
    have hpH : heightLoc θ f p = height θ f p := by simpa only [hpRead] using hH p'
    have hqH : heightLoc θ f q = height θ f q := by simpa only [hqRead] using hH q'
    have hGq := hG q'
    have hGp := hG p'
    rw [hqRead] at hGq
    rw [hpRead] at hGp
    have hposOld : 0 < exploration θ f p (Ioo a b) := mass_Ioo_pos_of_gapfree hab
      ((NNReal.coe_lt_coe.mpr hbc).le.trans ((hwindow p le_rfl hpq).le.trans_eq hpH)) hGp
    have hposQ : 0 < exploration θ f q (Ioo b c) := mass_Ioo_pos_of_gapfree hbc
      ((hwindow q hpq le_rfl).le.trans_eq hqH) hGq
    let A := fun x : ℝ => (height θ f x.toNNReal).toNNReal
    let ν := (explorationStieltjes f q).measure.restrict (Ioc (p : ℝ) (q : ℝ))
    let ρ := (explorationStieltjes f q).measure.restrict (Ioc 0 (p : ℝ))
    have hA : Measurable A := measurable_exploration_heightMap θ f
    have hν : ν.map A (Ioo b c) = 0 := by
      rw [Measure.map_apply hA measurableSet_Ioo]
      apply measure_eq_zero_iff_ae_notMem.mpr
      have hsub : Ioc (p : ℝ) (q : ℝ) ⊆ Ioc 0 (q : ℝ) :=
        fun _ hx => ⟨p.2.trans_lt hx.1, hx.2⟩
      have hjump := (hJ q).filter_mono
        (ae_mono (Measure.restrict_mono_set (explorationStieltjes f q).measure hsub))
      filter_upwards [hjump, ae_restrict_mem measurableSet_Ioc] with x hx hpx
      have hpx' : p ≤ x.toNNReal := (Real.lt_toNNReal_iff_coe_lt.mpr hpx.1).le
      have hxq' : x.toNNReal ≤ q := Real.toNNReal_le_iff_le_coe.mpr hpx.2
      have hxH := hHJ x.toNNReal (Real.toNNReal_pos.mpr hx.1) hx.2
      intro hx'
      have hlt : A x < c := hx'.2
      have hlt' := NNReal.coe_lt_coe.mpr hlt
      change ((height θ f x.toNNReal).toNNReal : ℝ) < c at hlt'
      rw [← hxH, Real.coe_toNNReal _ (heightLoc_nonneg θ f _)] at hlt'
      exact (hwindow x.toNNReal hpx' hxq').not_ge hlt'.le
    have hsplit : exploration θ f q = ρ.map A + ν.map A := by
      have he := exploration_source_split θ f p (q - p)
      rw [add_tsub_cancel_of_le hpq] at he
      exact he
    rw [hsplit, Measure.add_apply, hν, add_zero] at hposQ
    let m := ENNReal.ofReal (-(futureInf (DLoc.shift p f) (q - p) 0))
    have he : ρ.map A = eraseMass m (exploration θ f p) := by
      have hh := hE p' q'
      rw [hpRead, hqRead, add_tsub_cancel_of_le hpq] at hh
      exact hh
    have htail : 0 < eraseMass m (exploration θ f p) (Ioi b) :=
      (he ▸ hposQ).trans_le (measure_mono Ioo_subset_Ioi_self)
    have hsurvive := eraseMass_apply_of_tail_pos htail
      (measurableSet_Ioo (a := a) (b := b)) Ioo_subset_Iio_self
    have hmass : 0 < ρ.map A (Ioo a b) := by rwa [he, hsurvive]
    have hle : ρ.map A ≤ exploration θ f T := by
      have hh := old_source_le_exploration θ f hp.le hq.le
      change ((Exhaustion.futureInfSource f q).restrict (Ioc 0 (p : ℝ))).map A ≤ _ at hh
      rw [Exhaustion.futureInfSource, Measure.restrict_restrict_of_subset
        (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hpq))] at hh
      exact hh
    have hmassT := hmass.trans_le (hle _)
    obtain ⟨x, hx, hxs⟩ := (exploration θ f T).nonempty_inter_support_of_pos hmassT
    have hsup : ∀ ε : ℝ, 0 < ε → 0 < exploration θ f T (Metric.ball x ε) :=
      fun ε hε => (Measure.mem_support_iff_forall x).mp hxs _ (Metric.ball_mem_nhds x hε)
    exact hx.1.not_ge (le_csSup
      ⟨H, fun _ hh => support_le_of_mass_above_zero (hupper T) hh⟩ hsup)

/-- The Brownian endpoint has no positive jumps. -/
theorem ae_leftLim_eq_two :
    ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), ∀ t : ℝ≥0,
      Function.leftLim f.1 t = f.1 t := by
  have hθ : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hN (n : ℕ) :
      ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc),
        Continuous (DLoc.restrict ((n : ℝ≥0) + 1) f) := by
    let T : ℝ≥0 := (n : ℝ≥0) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have h := ae_mem_range_ofContinuous_stableProcessLaw_two (NNReal.coe_pos.mpr hT)
    rw [← map_restrict_stableLocalLaw hθ hT] at h
    have h' := ae_of_ae_map (DLoc.measurable_restrict T).aemeasurable h
    filter_upwards [h'] with f hf
    obtain ⟨g, hg⟩ := hf
    rw [← hg]
    exact g.continuous
  filter_upwards [ae_all_iff.mpr hN] with f hf
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have ht : t ≤ (n : ℝ≥0) + 1 := hn.le.trans (le_add_right le_rfl)
  let s : Icc (0 : ℝ) (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) :=
    ⟨t, t.2, NNReal.coe_le_coe.mpr ht⟩
  have he : Function.leftLim (DLoc.restrict ((n : ℝ≥0) + 1) f) s =
      (DLoc.restrict ((n : ℝ≥0) + 1) f) s :=
    (hf n).continuousAt.continuousWithinAt.leftLim_eq
  rw [leftLim_restrict_ladder] at he
  exact he

end BGW.StableTrees.ExcursionHeightJumpClasses
