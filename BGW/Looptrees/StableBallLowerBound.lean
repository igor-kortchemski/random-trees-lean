/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension.LocalMassDistribution
public import BGW.Looptrees.MassBounds
public import BGW.Looptrees.StableCoding

import BGW.StableTrees.ExcursionLocalTransfer
import BGW.StableTrees.SmallTimeLowerEnvelope
import BGW.StableTrees.SmallTimeRecordEnvelope

/-!
# Stable looptree ball mass and lower Hausdorff dimension bound

This is the lower-bound part of [CurienKortchemski2014]. A strict ancestral jump barrier
at typical coding times yields a dyadic open-ball mass estimate, which gives the dimension
bound by the local mass distribution principle.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
open BGW.Skorokhod BGW.StableTrees BGW.StableTrees.Exhaustion

namespace BGW.Looptrees

private theorem eval_eq_of_dloc_restrict_eq {a t : ℝ≥0} {f g : DLoc}
    (h : DLoc.restrict a f = DLoc.restrict a g) (ht : t ≤ a) :
    f.1 t = g.1 t :=
  congrArg (fun q : D (a : ℝ) ℝ => q ⟨t, t.2, ht⟩) h

private theorem leftLim_eq_of_dloc_restrict_eq {a t : ℝ≥0} {f g : DLoc}
    (h : DLoc.restrict a f = DLoc.restrict a g) (ht : t ≤ a) :
    Function.leftLim f.1 t = Function.leftLim g.1 t := by
  apply leftLim_eq_of_prefix f.2 g.2 ht
  intro u hu
  exact eval_eq_of_dloc_restrict_eq h hu

private theorem supRunning_eq_of_dloc_restrict_eq {a t : ℝ≥0} {f g : DLoc}
    (h : DLoc.restrict a f = DLoc.restrict a g) (ht : t ≤ a) :
    supRunning f t = supRunning g t := by
  unfold supRunning
  exact iSup_congr fun u => eval_eq_of_dloc_restrict_eq h (u.2.trans ht)

private theorem strictRecordSplitAt_eq_of_dloc_restrict_eq {a t : ℝ≥0} {f g : DLoc}
    (h : DLoc.restrict a f = DLoc.restrict a g) (ht : t ≤ a) (r : ℝ) :
    strictRecordSplitAt r f t ↔ strictRecordSplitAt r g t := by
  have hS := supRunning_eq_of_dloc_restrict_eq h ht
  have hSL : Function.leftLim (supRunning f) t = Function.leftLim (supRunning g) t := by
    apply leftLim_eq_of_prefix (isCadlag_supRunning f) (isCadlag_supRunning g) ht
    intro u hu
    exact supRunning_eq_of_dloc_restrict_eq h hu
  simp only [strictRecordSplitAt, supremumRecordIncrement, supremumJumpSize]
  rw [eval_eq_of_dloc_restrict_eq h ht, leftLim_eq_of_dloc_restrict_eq h ht, hS, hSL]

private theorem ladderStrictTimeSplitEvent_eq_of_dloc_restrict_eq {a t : ℝ≥0} {f g : DLoc}
    (h : DLoc.restrict a f = DLoc.restrict a g) (ht : t ≤ a) (r : ℝ) :
    f ∈ ladderStrictTimeSplitEvent t r ↔ g ∈ ladderStrictTimeSplitEvent t r := by
  constructor <;> rintro ⟨s, hs, hrec⟩
  · exact ⟨s, hs, (strictRecordSplitAt_eq_of_dloc_restrict_eq h (hs.trans ht) r).mp hrec⟩
  · exact ⟨s, hs, (strictRecordSplitAt_eq_of_dloc_restrict_eq h (hs.trans ht) r).mpr hrec⟩

private theorem runningInfLoc_eq_of_dloc_restrict_eq {a t : ℝ≥0} {f g : DLoc}
    (h : DLoc.restrict a f = DLoc.restrict a g) (ht : t ≤ a) :
    runningInfLoc f t = runningInfLoc g t := by
  unfold runningInfLoc
  exact iInf_congr fun u => eval_eq_of_dloc_restrict_eq h (u.2.trans ht)

private theorem measurableSet_eventually_dyadic {α : Type*} [MeasurableSpace α]
    (A : ℕ → Set α) (hA : ∀ k, MeasurableSet (A k)) :
    MeasurableSet {x | ∀ᶠ k : ℕ in atTop, x ∈ A k} := by
  convert MeasurableSet.iUnion (fun n : ℕ =>
    MeasurableSet.iInter (fun k : {k : ℕ // n ≤ k} => hA k)) using 1
  ext x
  simp [eventually_atTop, Subtype.forall]

private theorem measurableSet_if_within_prefix {α : Type*} [MeasurableSpace α]
    {A : Set α} (hA : MeasurableSet A) (p : Prop) :
    MeasurableSet {x | p → x ∈ A} := by
  by_cases hp : p <;> simp [hp, hA]

private def prefixHorizon (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ (n + 1)

private theorem prefixHorizon_pos (n : ℕ) : 0 < prefixHorizon n := by
  simp [prefixHorizon]

private theorem prefixHorizon_lt_one (n : ℕ) : (prefixHorizon n : ℝ) < 1 := by
  simp only [prefixHorizon, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

private theorem prefixHorizon_tendsto :
    Tendsto (fun n => (prefixHorizon n : ℝ)) atTop (𝓝 0) := by
  simp only [prefixHorizon, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

private def dyadicScale (k : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k

private theorem dyadicScale_tendsto : Tendsto dyadicScale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private def rightPrefixEvent (θ η : ℝ) (a : ℝ≥0) : Set (D (a : ℝ) ℝ) :=
  {f | ∀ᶠ k : ℕ in atTop, dyadicScale k ^ (1 - η) ≤ a →
    (2 : ℝ) ^ (-((1 - η / 2) / (θ * (1 - η)))) *
        (dyadicScale k : ℝ) ^ ((1 - η / 2) / θ) ≤
      -runningInfLoc (extendToDLoc a f) (dyadicScale k ^ (1 - η))}

private def leftPrefixEvent (θ η : ℝ) (a : ℝ≥0) : Set (D (a : ℝ) ℝ) :=
  {f | ∀ᶠ k : ℕ in atTop, prefixHorizon k ≤ a →
    supRunning (extendToDLoc a f) (prefixHorizon k) ≤
      (2 : ℝ) ^ ((1 - η / 3) / θ) * (prefixHorizon k : ℝ) ^ ((1 - η / 3) / θ) ∧
    extendToDLoc a f ∈ ladderStrictTimeSplitEvent (prefixHorizon k)
      ((prefixHorizon k : ℝ) ^ (1 / θ + η / 2))}

private theorem measurableSet_rightPrefixEvent (θ η : ℝ) (a : ℝ≥0) :
    MeasurableSet (rightPrefixEvent θ η a) := by
  refine measurableSet_eventually_dyadic _ fun k => measurableSet_if_within_prefix ?_ _
  exact measurableSet_le measurable_const
    ((measurable_runningInfLoc_uncurry.comp
      ((measurable_const (a := dyadicScale k ^ (1 - η))).prodMk
        (measurable_extendToDLoc a))).neg)

private theorem measurableSet_leftPrefixEvent (θ η : ℝ) (a : ℝ≥0) :
    MeasurableSet (leftPrefixEvent θ η a) := by
  refine measurableSet_eventually_dyadic _ fun k => measurableSet_if_within_prefix ?_ _
  exact (measurableSet_le ((measurable_supRunning (prefixHorizon k)).comp
    (measurable_extendToDLoc a)) measurable_const).inter
    ((measurableSet_ladderStrictTimeSplitEvent _ _).preimage (measurable_extendToDLoc a))

private theorem ae_rightPrefixEvent {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hη : 0 < η ∧ η < 1) {a : ℝ≥0} (ha : 0 < a) :
    ∀ᵐ f ∂(stableProcessLaw θ (a : ℝ) : Measure (D (a : ℝ) ℝ)),
      f ∈ rightPrefixEvent θ η a := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  rw [← map_restrict_stableLocalLaw hθ' ha]
  apply (ae_map_iff (DLoc.measurable_restrict a).aemeasurable
    (measurableSet_rightPrefixEvent θ η a)).2
  filter_upwards [ae_smallTime_barrier_rpow_le_neg_runningInfLoc hθ' hη] with F hF
  obtain ⟨ε, hε, hbound⟩ := hF
  filter_upwards [dyadicScale_tendsto.eventually (gt_mem_nhds hε)] with k hk hka
  rw [runningInfLoc_eq_of_dloc_restrict_eq (restrict_extendToDLoc_ladder a (DLoc.restrict a F))
    hka]
  exact hbound (dyadicScale k) (by simp [dyadicScale]) hk.le

private theorem ae_leftPrefixEvent {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hη : 0 < η ∧ η < 1) {a : ℝ≥0} (ha : 0 < a) :
    ∀ᵐ f ∂(stableProcessLaw θ (a : ℝ) : Measure (D (a : ℝ) ℝ)),
      f ∈ leftPrefixEvent θ η a := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hκ : 0 < (1 - η / 3) / θ ∧ (1 - η / 3) / θ < 1 / θ := by
    constructor
    · exact div_pos (by linarith [hη.2]) (by linarith [hθ.1])
    · exact (div_lt_div_iff_of_pos_right (by linarith [hθ.1])).mpr (by linarith [hη.1])
  rw [← map_restrict_stableLocalLaw hθ' ha]
  apply (ae_map_iff (DLoc.measurable_restrict a).aemeasurable
    (measurableSet_leftPrefixEvent θ η a)).2
  filter_upwards [ae_smallTime_supRunning_le_rpow hθ hκ,
    ae_eventually_dyadic_strictRecordSplit hθ (half_pos hη.1)] with F hF hR
  obtain ⟨ε, hε, hbound⟩ := hF
  have ht : ∀ᶠ k : ℕ in atTop, prefixHorizon k < ε :=
    (dyadicScale_tendsto.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hε)
  filter_upwards [ht, (tendsto_add_atTop_nat 1).eventually hR] with k htε hrec hka
  have hprefix := restrict_extendToDLoc_ladder a (DLoc.restrict a F)
  exact ⟨(supRunning_eq_of_dloc_restrict_eq hprefix hka).trans_le
    (hbound _ (prefixHorizon_pos k) htε.le),
    (ladderStrictTimeSplitEvent_eq_of_dloc_restrict_eq hprefix hka _).mpr hrec⟩

private theorem extend_one_apply {e : D 1 ℝ} (t : unitInterval) :
    (extendToDLoc 1 e).1 (unitTime t) = e t := by
  have h := congrArg (fun q : D 1 ℝ => q t) (restrict_extendToDLoc_ladder 1 e)
  simpa [DLoc.restrict, extendToDLoc, unitTime, min_eq_left t.2.2] using h

private theorem extend_one_leftLim {e : D 1 ℝ} (t : unitInterval) :
    Function.leftLim (extendToDLoc 1 e).1 (unitTime t) = Function.leftLim e t := by
  exact (leftLim_restrict_unit (extendToDLoc 1 e) t).symm.trans
    (congrArg (fun q : D 1 ℝ => Function.leftLim q t) (restrict_extendToDLoc_ladder 1 e))

private theorem extend_one_no_negative_jumps {e : D 1 ℝ} (he : IsLoopExcursion e) :
    ∀ r : ℝ≥0, Function.leftLim (extendToDLoc 1 e).1 r ≤ (extendToDLoc 1 e).1 r := by
  intro r
  by_cases hr : (r : ℝ) ≤ 1
  · let t : unitInterval := ⟨r, r.2, hr⟩
    have hrt : unitTime t = r := rfl
    rw [← hrt, extend_one_leftLim, extend_one_apply]
    exact he.2.2.2 t
  · have hr' : (1 : ℝ) < r := lt_of_not_ge hr
    have hc : ContinuousAt (extendToDLoc 1 e).1 r := by
      apply ContinuousAt.congr_of_eventuallyEq
        (by fun_prop : ContinuousAt (fun _ : ℝ≥0 => e 1) r)
      filter_upwards [eventually_gt_nhds (show (1 : ℝ≥0) < r by exact_mod_cast hr')] with s hs
      simp [extendToDLoc, min_eq_right (show (1 : ℝ) ≤ s by exact_mod_cast hs.le)]
      rfl
    exact hc.continuousWithinAt.leftLim_eq.le

private theorem extend_one_restrict_eq {a : ℝ≥0} (ha : (a : ℝ) ≤ 1) (f : D 1 ℝ) :
    DLoc.restrict a (extendToDLoc a (BGW.Skorokhod.restrict ha f)) =
      DLoc.restrict a (extendToDLoc 1 f) := by
  ext t
  change f ⟨min (t : ℝ) a, le_min t.2.1 a.2, (min_le_left _ _).trans (t.2.2.trans ha)⟩ =
    f ⟨min (t : ℝ) 1, le_min t.2.1 zero_le_one, (min_le_left _ _).trans (t.2.2.trans ha)⟩
  apply congrArg f
  apply Subtype.ext
  exact (min_eq_left t.2.2).trans (min_eq_left (t.2.2.trans ha)).symm

private theorem reverse_restrict_eq {a : ℝ≥0} {e : D 1 ℝ} (he : IsLoopExcursion e)
    {u : unitInterval} (hau : a < unitTime u) (ha : (a : ℝ) ≤ 1) :
    DLoc.restrict a (extendToDLoc a
        (BGW.Skorokhod.restrict ha (reverseBridge (excursionCyclicShift u e)))) =
      DLoc.restrict a (reversedAt (unitTime u) (extendToDLoc 1 e)) := by
  ext t
  let r : ℝ≥0 := ⟨(t : ℝ), t.2.1⟩
  have hra : r ≤ a := by exact_mod_cast t.2.2
  have hru : r < unitTime u := hra.trans_lt hau
  have hrReal : (t : ℝ) < u := by exact_mod_cast hru
  have ht1 : (t : ℝ) ≤ 1 := t.2.2.trans ha
  change (extendToDLoc a
      (BGW.Skorokhod.restrict ha (reverseBridge (excursionCyclicShift u e)))).1 r =
    (reversedAt (unitTime u) (extendToDLoc 1 e)).1 r
  have hr1 : (r : ℝ) ≤ 1 := ht1
  rw [show (extendToDLoc a
      (BGW.Skorokhod.restrict ha (reverseBridge (excursionCyclicShift u e)))).1 r =
      reverseBridge (excursionCyclicShift u e) ⟨(r : ℝ), r.2, hr1⟩ by
    change reverseBridge (excursionCyclicShift u e)
      ⟨min (r : ℝ) a, le_min r.2 a.2, (min_le_left _ _).trans hr1⟩ = _
    apply congrArg (fun x : unitInterval => reverseBridge (excursionCyclicShift u e) x)
    apply Subtype.ext
    exact min_eq_left (by exact_mod_cast hra)]
  rw [reverseBridge_excursionCyclicShift_apply_of_lt e hrReal, he.2.1, he.1,
    sub_zero, add_zero, reversedAt_apply, reversedPath, min_eq_left hru.le]
  have hsub : unitTime u - r = unitTime ⟨(u : ℝ) - (t : ℝ), by linarith [u.2.1, t.2.1],
      by linarith [u.2.2, t.2.1]⟩ := by
    apply Subtype.ext
    exact NNReal.coe_sub hru.le
  rw [hsub, extend_one_leftLim, extend_one_apply]
  apply congrArg (fun x : unitInterval => e u - Function.leftLim e x)
  apply Subtype.ext
  rfl

private theorem forward_noWrap_apply (e : D 1 ℝ) (u : unitInterval) (v : ℝ≥0)
    (hv : (u : ℝ) + v ≤ 1) :
    (extendToDLoc 1 (excursionCyclicShift u e)).1 v =
      e ⟨(u : ℝ) + v, add_nonneg u.2.1 v.2, hv⟩ - e u := by
  have hv1 : (v : ℝ) ≤ 1 := by linarith [u.2.1]
  exact (extend_one_apply (e := excursionCyclicShift u e) ⟨(v : ℝ), v.2, hv1⟩).trans
    (excursionCyclicShift_apply_of_add_le e hv)

private theorem barrier_of_noWrap_split {e : D 1 ℝ} (he : IsLoopExcursion e)
    {u : unitInterval} {δ q s : ℝ≥0}
    (hs : 0 < s) (hsu : s ≤ unitTime u) (hsδ : s < δ)
    (hqu : (u : ℝ) + q ≤ 1) {ρ amp lower : ℝ} (hρ : ρ < amp)
    (hrecord : strictRecordSplitAt amp (reversedAt (unitTime u) (extendToDLoc 1 e)) s)
    (hupper : supRunning (reversedAt (unitTime u) (extendToDLoc 1 e)) s < lower)
    (hlower : lower ≤ -runningInfLoc (extendToDLoc 1 (excursionCyclicShift u e)) q) :
    ∃ T : unitInterval, (T : ℝ) = (u : ℝ) - s ∧
      IsLooptreeJumpBarrier e u T (δ : ℝ) (q : ℝ) ρ := by
  let f := extendToDLoc 1 e
  let g := reversedAt (unitTime u) f
  let F := extendToDLoc 1 (excursionCyclicShift u e)
  have hfup : ∀ r : ℝ≥0, Function.leftLim f.1 r ≤ f.1 r := extend_one_no_negative_jumps he
  have hsuReal : (s : ℝ) ≤ u := hsu
  have hsReal : 0 < (s : ℝ) := by exact_mod_cast hs
  let T : unitInterval := ⟨(u : ℝ) - s, sub_nonneg.mpr hsuReal, by
    change (u : ℝ) - s ≤ 1
    linarith [u.2.2, s.2]⟩
  have hTsub : unitTime u - s = unitTime T := Subtype.ext (NNReal.coe_sub hsu)
  have hST : unitTime u - unitTime T = s := by rw [← hTsub, tsub_tsub_cancel_of_le hsu]
  have hTu : T < u := by change (u : ℝ) - s < u; exact sub_lt_self (u : ℝ) hsReal
  have hrest : DLoc.restrict 1 f = e := restrict_extendToDLoc_ladder 1 e
  have hcoord : excursionAncestorCoord e T u = futureInf f (unitTime u) (unitTime T) -
      Function.leftLim f.1 (unitTime T) := by
    have hi := excursionInf_restrict f T u hTu.le
    rw [hrest] at hi
    unfold excursionAncestorCoord
    rw [hi, extend_one_leftLim]
  have hjump : excursionJump e T = supremumJumpSize g s := by
    have hJ := leftLim_reversedAt_sub f (show unitTime T < unitTime u from hTu)
    rw [hST] at hJ
    change e T - Function.leftLim e T = g.1 s - Function.leftLim g.1 s
    rw [hJ]
    have hgv : g.1 s = f.1 (unitTime u) - Function.leftLim f.1 (unitTime T) := by
      dsimp [g]
      rw [reversedAt_apply, reversedPath, min_eq_left hsu, hTsub]
    rw [hgv, extend_one_apply, extend_one_apply, extend_one_leftLim]
    ring
  have hinc : supremumRecordIncrement g s = futureInf f (unitTime u) (unitTime T) -
      min (Function.leftLim f.1 (unitTime T)) (futureInf f (unitTime u) (unitTime T)) := by
    dsimp [g]
    rw [supremumRecordIncrement, ← hST, supRunning_reversedAt_window_left f hTu.le hfup,
      leftLim_supRunning_reversedAt f hTu hfup]
    ring
  obtain ⟨hrecpos, hrecamp, hrecother⟩ := hrecord
  change 0 < supremumRecordIncrement g s at hrecpos
  have hanc : Function.leftLim f.1 (unitTime T) ≤ futureInf f (unitTime u) (unitTime T) := by
    by_contra! hn
    rw [hinc, min_eq_right hn.le, sub_self] at hrecpos
    exact (lt_irrefl _ hrecpos)
  have hcoordrecord : excursionAncestorCoord e T u = supremumRecordIncrement g s := by
    rw [hcoord, hinc, min_eq_left hanc]
  have hgval : g.1 s = e u - Function.leftLim e T := by
    dsimp [g]
    rw [reversedAt_apply, reversedPath, min_eq_left hsu, hTsub, extend_one_leftLim,
      extend_one_apply]
  have hS : g.1 s = supRunning g s := by
    rw [hgval]
    dsimp [g]
    rw [← hST, supRunning_reversedAt_window_left f hTu.le hfup, min_eq_left hanc,
      extend_one_apply, extend_one_leftLim]
  have hneg : runningInfLoc F q < -g.1 s := by
    rw [hS]
    have h := hupper.trans_le hlower
    change supRunning g s < -runningInfLoc F q at h
    linarith
  have hfwd := exists_eval_lt_of_runningInfLoc_lt hneg
  refine ⟨T, rfl, ?_, hTu, ?_, ?_, ?_⟩
  · change (u : ℝ) - (δ : ℝ) < (u : ℝ) - s
    exact sub_lt_sub_left (by exact_mod_cast hsδ) (u : ℝ)
  · rw [hcoordrecord]
    exact hρ.trans hrecamp
  · rw [hjump, hcoordrecord]
    exact hρ.trans hrecother
  · obtain ⟨v, hvq, hv⟩ := hfwd
    have hvreal : (v : ℝ) ≤ q := hvq
    let V : unitInterval := ⟨(u : ℝ) + v, add_nonneg u.2.1 v.2, by
      change (u : ℝ) + v ≤ 1
      linarith [hqu]⟩
    refine ⟨V, le_add_of_nonneg_right v.2, ?_, ?_⟩
    · change (u : ℝ) + v ≤ (u : ℝ) + q
      exact add_le_add_right hvreal (u : ℝ)
    · have hFval : F.1 v = e V - e u := forward_noWrap_apply e u v V.2.2
      rw [hFval, hgval] at hv
      change e V < Function.leftLim e T
      linarith

section AsymmetricRamp

/- The asymmetric ramp used in the reversed-record argument. -/
private def rampT : unitInterval := ⟨1 / 4, by norm_num⟩

private def rampU : unitInterval := ⟨3 / 8, by norm_num⟩

private def rampFun (t : unitInterval) : ℝ :=
  if rampT ≤ t then max (3 / 4 - (t : ℝ)) 0 else 3 * (t : ℝ) / 4

private theorem rampFun_continuousAt_after {x : unitInterval} (hx : rampT < x) :
    ContinuousAt rampFun x := by
  apply ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt
    (fun t : unitInterval => max (3 / 4 - (t : ℝ)) 0) x)
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact ite_eq_left ht.le

private theorem rampFun_continuousAt_before {x : unitInterval} (hx : x < rampT) :
    ContinuousAt rampFun x := by
  apply ContinuousAt.congr_of_eventuallyEq (by fun_prop : ContinuousAt
    (fun t : unitInterval => 3 * (t : ℝ) / 4) x)
  filter_upwards [Iio_mem_nhds hx] with t ht
  exact ite_eq_right (not_le_of_gt ht)

private theorem rampFun_tendsto_left_jump :
    Tendsto rampFun (𝓝[<] rampT) (𝓝 (3 / 16 : ℝ)) := by
  have hlim : Tendsto (fun t : unitInterval => 3 * (t : ℝ) / 4) (𝓝[<] rampT)
      (𝓝 (3 / 16 : ℝ)) := by
    have hlim := (by fun_prop : ContinuousAt
      (fun t : unitInterval => 3 * (t : ℝ) / 4) rampT).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio rampT))
    norm_num [rampT] at hlim ⊢
    exact hlim
  apply (tendsto_congr' ?_).2 hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ite_eq_right (not_le_of_gt ht)

private def rampPath : D 1 ℝ := ⟨rampFun, by
  constructor
  · intro x
    by_cases hx : x < rampT
    · exact (rampFun_continuousAt_before hx).continuousWithinAt
    · by_cases hx' : rampT < x
      · exact (rampFun_continuousAt_after hx').continuousWithinAt
      · have hxT : x = rampT := le_antisymm (le_of_not_gt hx') (le_of_not_gt hx)
        rw [hxT]
        apply ContinuousWithinAt.congr_of_eventuallyEq (by fun_prop : ContinuousWithinAt
          (fun t : unitInterval => max (3 / 4 - (t : ℝ)) 0) (Ioi _) _) _
          (by simp [rampFun])
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact ite_eq_left ht.le
  · intro x
    rcases lt_trichotomy x rampT with hx | rfl | hx
    · exact ⟨_, (rampFun_continuousAt_before hx).continuousWithinAt⟩
    · exact ⟨_, rampFun_tendsto_left_jump⟩
    · exact ⟨_, (rampFun_continuousAt_after hx).continuousWithinAt⟩⟩

private theorem rampPath_leftLim_jump : Function.leftLim rampPath rampT = 3 / 16 := by
  let _ : NeBot (𝓝[Iio rampT] rampT) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
      (Iio_nonempty.mpr (not_isMin_iff.mpr ⟨0, by change (0 : ℝ) < 1 / 4; norm_num⟩))]
    exact mem_Iic.mpr le_rfl
  exact leftLim_eq_of_tendsto rampFun_tendsto_left_jump

private theorem rampPath_valid : IsLoopExcursion rampPath := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change rampFun 0 = 0
    simp [rampFun, show ¬ rampT ≤ 0 by change ¬ (1 / 4 : ℝ) ≤ 0; norm_num]
  · change rampFun 1 = 0
    rw [show rampFun 1 = max (3 / 4 - (1 : ℝ)) 0 from ite_eq_left rampT.2.2]
    norm_num
  · intro t
    change 0 ≤ rampFun t
    by_cases ht : rampT ≤ t
    · simp [rampFun, ht]
    · simp only [rampFun, ht, ↓reduceIte]
      exact div_nonneg (mul_nonneg (by norm_num) t.2.1) (by norm_num)
  · intro t
    rcases lt_trichotomy t rampT with ht | rfl | ht
    · change Function.leftLim rampFun t ≤ rampFun t
      rw [(rampFun_continuousAt_before ht).continuousWithinAt.leftLim_eq]
    · rw [rampPath_leftLim_jump]
      norm_num [rampPath, rampFun, rampT]
    · change Function.leftLim rampFun t ≤ rampFun t
      rw [(rampFun_continuousAt_after ht).continuousWithinAt.leftLim_eq]

private def rampLocal : DLoc := extendToDLoc 1 rampPath

private def rampS : ℝ≥0 := unitTime rampU - unitTime rampT

private def rampG : DLoc := reversedAt (unitTime rampU) rampLocal

private def rampF : DLoc := extendToDLoc 1 (excursionCyclicShift rampU rampPath)

private theorem rampTU : unitTime rampT < unitTime rampU := by
  change (1 / 4 : ℝ) < 3 / 8
  norm_num

private theorem rampU_value : rampPath rampU = 3 / 8 := by
  norm_num [rampPath, rampFun, rampT, rampU]

private theorem rampT_value : rampPath rampT = 1 / 2 := by
  norm_num [rampPath, rampFun, rampT]

private theorem ramp_windowInf :
    futureInf rampLocal (unitTime rampU) (unitTime rampT) = rampPath rampU := by
  have h := excursionInf_restrict rampLocal rampT rampU
    (show rampT ≤ rampU from rampTU.le)
  have he : DLoc.restrict 1 rampLocal = rampPath := restrict_extendToDLoc_ladder 1 rampPath
  rw [he] at h
  rw [← h]
  apply le_antisymm
  · exact excursionInf_le_aux _ rampPath_valid ⟨rampTU.le, le_rfl⟩
  · apply le_excursionInf_aux _ rampTU.le
    intro v hv
    rw [rampU_value]
    change (3 : ℝ) / 8 ≤ rampFun v
    rw [rampFun, ite_eq_left hv.1]
    have hvU : (v : ℝ) ≤ 3 / 8 := hv.2
    exact (show (3 : ℝ) / 8 ≤ 3 / 4 - v by linarith).trans (le_max_left _ _)

private theorem rampG_sup : supRunning rampG rampS = 3 / 16 := by
  change supRunning rampG (unitTime rampU - unitTime rampT) = _
  rw [rampG, supRunning_reversedAt_window_left rampLocal rampTU.le
    (extend_one_no_negative_jumps rampPath_valid), ramp_windowInf]
  change (extendToDLoc 1 rampPath).1 (unitTime rampU) -
    min (Function.leftLim (extendToDLoc 1 rampPath).1 (unitTime rampT)) (rampPath rampU) = _
  rw [extend_one_apply, extend_one_leftLim, rampPath_leftLim_jump, rampU_value]
  norm_num

private theorem rampG_leftLim : Function.leftLim rampG.1 rampS = -(1 / 8) := by
  change Function.leftLim
    (reversedAt (unitTime rampU) (extendToDLoc 1 rampPath)).1
      (unitTime rampU - unitTime rampT) = _
  rw [leftLim_reversedAt_sub _ rampTU, extend_one_apply, extend_one_apply,
    rampU_value, rampT_value]
  norm_num

private theorem rampG_record : strictRecordSplitAt (3 / 32) rampG rampS := by
  have hsup : Function.leftLim (supRunning rampG) rampS = 0 := by
    change Function.leftLim (supRunning (reversedAt (unitTime rampU) rampLocal))
      (unitTime rampU - unitTime rampT) = 0
    rw [leftLim_supRunning_reversedAt rampLocal rampTU
      (extend_one_no_negative_jumps rampPath_valid), ramp_windowInf]
    exact sub_eq_zero.mpr (extend_one_apply rampU)
  have hval : rampG.1 rampS = 3 / 16 := by
    rw [rampG, reversedAt_apply, reversedPath, rampS, min_eq_left tsub_le_self,
      tsub_tsub_cancel_of_le rampTU.le]
    change (extendToDLoc 1 rampPath).1 (unitTime rampU) -
      Function.leftLim (extendToDLoc 1 rampPath).1 (unitTime rampT) = _
    rw [extend_one_apply, extend_one_leftLim, rampPath_leftLim_jump, rampU_value]
    norm_num
  rw [strictRecordSplitAt, supremumRecordIncrement, supremumJumpSize,
    rampG_sup, hsup, hval, rampG_leftLim]
  norm_num

private theorem rampF_eval {v : ℝ≥0} (hv : (v : ℝ) ≤ 1 / 4) :
    rampF.1 v = -(v : ℝ) := by
  have huv : (rampU : ℝ) + v ≤ 1 := by change (3 : ℝ) / 8 + v ≤ 1; linarith
  rw [rampF, forward_noWrap_apply _ _ _ huv, rampU_value]
  let t : unitInterval := ⟨(rampU : ℝ) + v, add_nonneg rampU.2.1 v.2, huv⟩
  have hTt : rampT ≤ t := by
    change (1 : ℝ) / 4 ≤ 3 / 8 + v
    exact (by norm_num : (1 : ℝ) / 4 ≤ 3 / 8).trans (le_add_of_nonneg_right v.2)
  change rampFun t - 3 / 8 = _
  rw [rampFun, ite_eq_left hTt]
  change max (3 / 4 - (3 / 8 + (v : ℝ))) 0 - 3 / 8 = _
  rw [max_eq_left (by linarith)]
  ring

private theorem rampF_drop {q : ℝ≥0} (hq : (q : ℝ) ≤ 1 / 4) :
    -runningInfLoc rampF q = (q : ℝ) := by
  have hle := runningInfLoc_le_eval rampF q ⟨q, le_rfl⟩
  rw [rampF_eval hq] at hle
  have hge : -(q : ℝ) ≤ runningInfLoc rampF q := by
    apply le_runningInfLoc
    intro v
    have hv : (v : ℝ) ≤ q := v.2
    rw [rampF_eval (hv.trans hq)]
    exact neg_le_neg hv
  linarith

private theorem rampS_value : (rampS : ℝ) = 1 / 8 := by
  rw [rampS, NNReal.coe_sub rampTU.le]
  change (3 / 8 : ℝ) - 1 / 4 = 1 / 8
  norm_num

private theorem ramp_barrier :
    IsLooptreeJumpBarrier rampPath rampU rampT (1 / 4) (1 / 4) (1 / 16) := by
  have hs0 : 0 < rampS := tsub_pos_of_lt rampTU
  have hsδ : rampS < (1 / 4 : ℝ≥0) := by
    apply NNReal.coe_lt_coe.mp
    rw [rampS_value]
    norm_num
  have hq : (rampU : ℝ) + (↑(1 / 4 : ℝ≥0) : ℝ) ≤ 1 := by norm_num [rampU]
  have hupper : supRunning rampG rampS < 1 / 4 := by rw [rampG_sup]; norm_num
  have hlower : (1 / 4 : ℝ) ≤ -runningInfLoc rampF (1 / 4) := by
    rw [rampF_drop (by norm_num)]
    norm_num
  obtain ⟨T, hT, hbarrier⟩ := barrier_of_noWrap_split rampPath_valid hs0 tsub_le_self hsδ
    hq (by norm_num : (1 / 16 : ℝ) < 3 / 32) rampG_record hupper hlower
  have hTr : T = rampT := by
    apply Subtype.ext
    rw [hT, rampS_value]
    norm_num [rampU, rampT]
  rw [hTr] at hbarrier
  simpa using hbarrier

example : looptreeBallMass rampPath rampU (1 / 16) ≤ ENNReal.ofReal (1 / 2) := by
  let e : LoopExcursion := ⟨rampPath, rampPath_valid⟩
  rw [← looptreeMass_ball_eq_looptreeBallMass e]
  refine (measure_mono Metric.ball_subset_closedBall).trans ?_
  have h : IsLooptreeJumpBarrier e.1 rampU rampT (1 / 4) (1 / 4) (1 / 16) := ramp_barrier
  simpa only [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] using
    h.looptreeMass_closedBall_le

private theorem rampG_inf : runningInfLoc rampG (1 / 4) = -(1 / 8) := by
  let _ : (𝓝[<] rampS).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0, tsub_pos_of_lt rampTU⟩
  have hS : rampS ≤ (1 / 4 : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    rw [rampS_value]
    norm_num
  have hlim : ∀ᶠ v : ℝ≥0 in 𝓝[<] rampS,
      runningInfLoc rampG (1 / 4) ≤ rampG.1 v := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact runningInfLoc_le_eval rampG (1 / 4) ⟨v, hv.le.trans hS⟩
  apply le_antisymm
  · rw [← rampG_leftLim]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (rampG.2.tendsto_nhdsLT_leftLim rampS) hlim
  · apply le_runningInfLoc
    intro v
    rw [rampG, reversedAt_apply, reversedPath]
    let r := unitTime rampU - min (v : ℝ≥0) (unitTime rampU)
    have hrn : r ≤ unitTime rampU := tsub_le_self
    have hr : (r : ℝ) ≤ 3 / 8 := NNReal.coe_le_coe.mpr hrn
    let t : unitInterval := ⟨r, r.2, hr.trans (by norm_num)⟩
    change -(1 / 8) ≤ (extendToDLoc 1 rampPath).1 (unitTime rampU) -
      Function.leftLim (extendToDLoc 1 rampPath).1 (unitTime t)
    rw [extend_one_apply, extend_one_leftLim, rampU_value]
    have ht : rampPath t ≤ 1 / 2 := by
      change rampFun t ≤ 1 / 2
      by_cases ht : rampT ≤ t
      · rw [rampFun, ite_eq_left ht]
        exact max_le (by change (1 : ℝ) / 4 ≤ t at ht; linarith) (by norm_num)
      · rw [rampFun, ite_eq_right ht]
        have ht' : (t : ℝ) < 1 / 4 := lt_of_not_ge ht
        linarith
    linarith [(rampPath_valid.2.2.2 t).trans ht]

example :
    -runningInfLoc rampG (1 / 4) < -runningInfLoc rampF (5 / 32) ∧
      -runningInfLoc rampF (5 / 32) < supRunning rampG rampS ∧
      ¬ IsLooptreeJumpBarrier rampPath rampU rampT (1 / 4) (5 / 32) (1 / 16) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rampG_inf, rampF_drop (by norm_num)]
    norm_num
  · rw [rampG_sup, rampF_drop (by norm_num)]
    norm_num
  · intro h
    obtain ⟨v, huv, hv, hbelow⟩ := h.exists_lt_leftLim
    rw [rampPath_leftLim_jump] at hbelow
    change rampFun v < _ at hbelow
    have hTU : rampT ≤ rampU := rampTU.le
    have hTv : rampT ≤ v := hTU.trans huv
    rw [rampFun, ite_eq_left hTv] at hbelow
    have hmin := (le_max_left (3 / 4 - (v : ℝ)) 0).trans_lt hbelow
    change (v : ℝ) ≤ 3 / 8 + 5 / 32 at hv
    linarith

end AsymmetricRamp

private theorem dyadic_absorption {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hη : 0 < η ∧ η < 1) : ∀ᶠ k : ℕ in atTop,
      (2 : ℝ) ^ ((1 - η / 3) / θ) *
          (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ ((1 - η / 3) / θ) <
        (2 : ℝ) ^ (-((1 - η / 2) / (θ * (1 - η)))) *
          (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ ((1 - η / 2) / θ) := by
  let A := (1 - η / 2) / θ
  let κ := (1 - η / 3) / θ
  let C := (2 : ℝ) ^ (-((1 - η / 2) / (θ * (1 - η)))) / (2 : ℝ) ^ κ
  have hAκ : A < κ := by
    dsimp [A, κ]
    exact (div_lt_div_iff_of_pos_right (by linarith [hθ.1])).mpr (by linarith [hη.1])
  have hq : Tendsto (fun k => (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hzero : Tendsto (fun k => (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (κ - A))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow (sub_pos.mpr hAκ).ne'] using
      (Real.continuousAt_rpow_const 0 (κ - A) (Or.inr (sub_pos.mpr hAκ).le)).tendsto.comp hq
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [hzero.eventually (gt_mem_nhds hC)] with k hk
  have hq0 : 0 < (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) := by positivity
  have hκ0 : 0 ≤ κ := div_nonneg (show 0 ≤ 1 - η / 3 by linarith [hη.2])
    (show 0 ≤ θ by linarith [hθ.1])
  have hnext : (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ≤
      (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
  have hleft : (2 : ℝ) ^ κ * (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ κ ≤
      (2 : ℝ) ^ κ * (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ := by
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hnext hκ0)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  apply hleft.trans_lt
  have hfactor : (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ κ =
      (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ A *
        (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (κ - A) := by
    rw [← Real.rpow_add hq0]
    congr 1
    ring
  rw [hfactor]
  have hc' : (2 : ℝ) ^ κ * (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (κ - A) <
      (2 : ℝ) ^ (-((1 - η / 2) / (θ * (1 - η)))) := by
    have hk' : (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (κ - A) <
        (2 : ℝ) ^ (-((1 - η / 2) / (θ * (1 - η)))) / (2 : ℝ) ^ κ := hk
    simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ κ)).mp hk'
  calc
    (2 : ℝ) ^ κ * (((((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ A *
        (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (κ - A))) =
        ((2 : ℝ) ^ κ * (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (κ - A)) *
          (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ A := by ring
    _ < (2 : ℝ) ^ (-((1 - η / 2) / (θ * (1 - η)))) *
          (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ A := by
      exact mul_lt_mul_of_pos_right hc' (Real.rpow_pos_of_pos hq0 A)

private theorem dyadic_record_amplitude {θ η : ℝ} (hη : 0 < η) : ∀ᶠ k : ℕ in atTop,
      (((2 : ℝ)⁻¹ ^ k) ^ (1 / θ + η)) <
        ((((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ (1 / θ + η / 2)) := by
  have hexp : 0 < η / 2 := by positivity
  have hq : Tendsto (fun k => (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (η / 2))
      atTop (𝓝 0) := by
    have hq0 : Tendsto (fun k => (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
      simp only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [Function.comp_def, Real.zero_rpow hexp.ne'] using
      (Real.continuousAt_rpow_const 0 (η / 2) (Or.inr hexp.le)).tendsto.comp hq0
  have hc : 0 < (2 : ℝ) ^ (-(1 / θ + η / 2)) := by positivity
  filter_upwards [hq.eventually (gt_mem_nhds hc)] with k hk
  have hq0 : 0 < (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) := by positivity
  have hfactor : (((2 : ℝ)⁻¹ ^ k) ^ (1 / θ + η)) =
      (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (1 / θ + η / 2) *
        (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (η / 2) := by
    change (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (1 / θ + η) = _
    rw [← Real.rpow_add hq0]
    congr 1
    ring
  rw [hfactor]
  have hnext : ((((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) ^ (1 / θ + η / 2)) =
      (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (1 / θ + η / 2) *
        (2 : ℝ) ^ (-(1 / θ + η / 2)) := by
    rw [show (((2⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ) =
      (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) * (2 : ℝ)⁻¹ by
        simp [NNReal.coe_pow, pow_succ]]
    rw [Real.mul_rpow hq0.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hnext]
  have hbase : 0 < (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ) ^ (1 / θ + η / 2) :=
    Real.rpow_pos_of_pos hq0 _
  exact mul_lt_mul_of_pos_left hk hbase

/-- For almost every excursion and independent uniform interior coding time, every sufficiently
large dyadic index has an ancestral strict jump barrier with the [CurienKortchemski2014]
windows and radius. -/
theorem ae_eventually_dyadic_looptreeJumpBarrier {θ η : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1) :
    ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval),
      ∀ᶠ k : ℕ in atTop, ∃ T : unitInterval,
        IsLooptreeJumpBarrier p.1 p.2 T ((2 : ℝ)⁻¹ ^ k)
          (((2 : ℝ)⁻¹ ^ k) ^ (1 - η))
          (((2 : ℝ)⁻¹ ^ k) ^ (1 / θ + η)) := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have htransfer := ae_excursionCyclicShift_twoSided_countable hθ'
    (a := fun n => (prefixHorizon n : ℝ))
    (fun n => by exact_mod_cast prefixHorizon_pos n)
    (fun n => prefixHorizon_lt_one n)
    (A := fun n => rightPrefixEvent θ η (prefixHorizon n))
    (B := fun n => leftPrefixEvent θ η (prefixHorizon n))
    (fun n => ae_rightPrefixEvent hθ hη (prefixHorizon_pos n))
    (fun n => ae_leftPrefixEvent hθ hη (prefixHorizon_pos n))
  have hg := (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
    (levyExcLaw_goodLoopExcursions hθ)
  have hvalidMap : ∀ᵐ f : D 1 ℝ ∂((levyExcLaw θ : Measure (D 1 ℝ)).prod
      (volume : Measure unitInterval)).map Prod.fst, IsLoopExcursion f := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    filter_upwards [hg] with f hf
    exact hf.1
  have hvalid : ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod
      (volume : Measure unitInterval), IsLoopExcursion p.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hvalidMap
  have hinteriorMap : ∀ᵐ u : unitInterval ∂((levyExcLaw θ : Measure (D 1 ℝ)).prod
      (volume : Measure unitInterval)).map Prod.snd, 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
    simp only [Measure.map_snd_prod, measure_univ, one_smul]
    filter_upwards [(volume : Measure unitInterval).ae_ne 0,
      (volume : Measure unitInterval).ae_ne 1] with u hu0 hu1
    exact ⟨lt_of_le_of_ne u.2.1 (Ne.symm fun h => hu0 (Subtype.ext h)),
      lt_of_le_of_ne u.2.2 (fun h => hu1 (Subtype.ext h))⟩
  have hinterior : ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod
      (volume : Measure unitInterval), 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 :=
    ae_of_ae_map (μ := (levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval))
      (p := fun u : unitInterval => 0 < (u : ℝ) ∧ (u : ℝ) < 1)
      measurable_snd.aemeasurable hinteriorMap
  filter_upwards [htransfer, hvalid, hinterior] with p hp he hu
  have hsmall : ∀ᶠ n : ℕ in atTop, (prefixHorizon n : ℝ) < min (p.2 : ℝ) (1 - p.2) :=
    prefixHorizon_tendsto.eventually (gt_mem_nhds (lt_min hu.1 (by linarith [hu.2])))
  obtain ⟨n, hn⟩ := hsmall.exists
  obtain ⟨hright, hleft⟩ := hp n
  let a := prefixHorizon n
  have ha : (a : ℝ) ≤ 1 := (prefixHorizon_lt_one n).le
  have hau : a < unitTime p.2 := by exact_mod_cast hn.trans_le (min_le_left _ _)
  have haRight : (p.2 : ℝ) + a ≤ 1 := by
    have : (a : ℝ) < 1 - p.2 := hn.trans_le (min_le_right _ _)
    linarith
  have hFprefix := extend_one_restrict_eq ha (excursionCyclicShift p.2 p.1)
  have hGprefix := reverse_restrict_eq he hau ha
  have hrighttime : Tendsto (fun k : ℕ => (((2 : ℝ)⁻¹ ^ k) ^ (1 - η))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow (sub_ne_zero.mpr hη.2.ne')] using
      (Real.continuousAt_rpow_const 0 (1 - η) (Or.inr (sub_nonneg.mpr hη.2.le))).tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
          (by norm_num))
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast prefixHorizon_pos n
  filter_upwards [hright, hleft, dyadic_absorption hθ hη,
    dyadic_record_amplitude (θ := θ) hη.1,
    hrighttime.eventually (gt_mem_nhds ha0),
    dyadicScale_tendsto.eventually (gt_mem_nhds (prefixHorizon_pos n))]
    with k hrightk hleftk habsorb hamp hkA hkδa
  let δ : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k
  let s : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ (k + 1)
  have hsδ : s < δ := by
    simp only [s, δ, pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  have hkδa : δ ≤ a := hkδa.le
  have hreca : s ≤ a := hsδ.le.trans hkδa
  have hδa : δ ^ (1 - η) ≤ a := by exact_mod_cast hkA.le
  have hqu : (p.2 : ℝ) + δ ^ (1 - η) ≤ 1 := by
    exact le_trans (add_le_add_right (by exact_mod_cast hδa) _) haRight
  obtain ⟨hle, w, hws, hrec0⟩ := hleftk hreca
  change w ≤ s at hws
  have hwa : w ≤ a := hws.trans hreca
  have hw : 0 < w := by
    apply pos_iff_ne_zero.mpr
    intro hw0
    subst w
    have hp := hrec0.1
    simp [supremumRecordIncrement, leftLim_eq_of_isBot isBot_zero] at hp
  have hwδ : w < δ := hws.trans_lt hsδ
  have hwu : w ≤ unitTime p.2 := hwa.trans hau.le
  have hrecord := (strictRecordSplitAt_eq_of_dloc_restrict_eq hGprefix hwa
    (((s : ℝ≥0) : ℝ) ^ (1 / θ + η / 2))).mp hrec0
  have hupper : supRunning (reversedAt (unitTime p.2) (extendToDLoc 1 p.1)) w <
      (2 : ℝ) ^ (-((1 - η / 2) / (θ * (1 - η)))) *
        (δ : ℝ) ^ ((1 - η / 2) / θ) := by
    change supRunning (extendToDLoc a
      (BGW.Skorokhod.restrict ha (reverseBridge (excursionCyclicShift p.2 p.1)))) s ≤
        (2 : ℝ) ^ ((1 - η / 3) / θ) * (s : ℝ) ^ ((1 - η / 3) / θ) at hle
    rw [supRunning_eq_of_dloc_restrict_eq hGprefix hreca] at hle
    exact ((monotone_supRunning _ hws).trans hle).trans_lt habsorb
  have hlower := hrightk hδa
  change (2 : ℝ) ^ (-((1 - η / 2) / (θ * (1 - η)))) * (δ : ℝ) ^ ((1 - η / 2) / θ) ≤
      -runningInfLoc (extendToDLoc a (BGW.Skorokhod.restrict ha (excursionCyclicShift p.2 p.1)))
        (δ ^ (1 - η)) at hlower
  rw [runningInfLoc_eq_of_dloc_restrict_eq hFprefix hδa] at hlower
  -- The no-wrap transfer is continuous at the anchor. For the reversed path `g`, excursion
  -- validity gives `0 ≤ g(0)`, while the transferred supremum envelope at shrinking horizons
  -- gives `g(0) ≤ 0`; hence `g(0) = 0`.
  obtain ⟨T, _, hbarrier⟩ := barrier_of_noWrap_split (δ := δ) (q := δ ^ (1 - η)) (s := w)
    he hw hwu hwδ hqu hamp hrecord hupper hlower
  exact ⟨T, by
    simpa only [δ, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_rpow] using
      hbarrier⟩


/-- Almost surely on the excursion/time product, the eventual raw open-ball mass at the stable
radius exponent is at most twice the complementary dyadic window power. -/
theorem ae_looptreeBallMass_le_stable {θ η : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1) :
    ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure unitInterval),
      ∀ᶠ k : ℕ in atTop,
        looptreeBallMass p.1 p.2 (((2 : ℝ)⁻¹ ^ k) ^ (1 / θ + η)) ≤
          ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ k) ^ (1 - η)) := by
  have hg := (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
    (levyExcLaw_goodLoopExcursions hθ)
  have hvalidMap : ∀ᵐ f : D 1 ℝ ∂((levyExcLaw θ : Measure (D 1 ℝ)).prod
      (volume : Measure unitInterval)).map Prod.fst, IsLoopExcursion f := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    filter_upwards [hg] with f hf
    exact hf.1
  filter_upwards [ae_eventually_dyadic_looptreeJumpBarrier hθ hη,
    ae_of_ae_map measurable_fst.aemeasurable hvalidMap] with p hp hf
  filter_upwards [hp] with k hk
  obtain ⟨T, hB⟩ := hk
  let e : LoopExcursion := ⟨p.1, hf⟩
  have hε : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  have hε1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  calc
    looptreeBallMass p.1 p.2 (((2 : ℝ)⁻¹ ^ k) ^ (1 / θ + η)) =
        (looptreeMass e : Measure (CodedLooptree e))
          (Metric.ball (looptreeProjection e p.2) (((2 : ℝ)⁻¹ ^ k) ^ (1 / θ + η))) :=
      (looptreeMass_ball_eq_looptreeBallMass e _ _).symm
    _ ≤ (looptreeMass e : Measure (CodedLooptree e))
          (Metric.closedBall (looptreeProjection e p.2) (((2 : ℝ)⁻¹ ^ k) ^ (1 / θ + η))) :=
      measure_mono Metric.ball_subset_closedBall
    _ ≤ ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ k) ^ (1 - η)) :=
      hB.looptreeMass_closedBall_le_rpow hη.1.le hε hε1

/-- Fubini form of the raw dyadic open-ball estimate: for almost every excursion, the estimate
holds eventually at almost every independent uniform centre. -/
theorem ae_looptreeBallMass_le_stable_fibre {θ η : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1) :
    ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      ∀ᵐ u ∂(volume : Measure unitInterval), ∀ᶠ k : ℕ in atTop,
        looptreeBallMass f u (((2 : ℝ)⁻¹ ^ k) ^ (1 / θ + η)) ≤
          ENNReal.ofReal (2 * ((2 : ℝ)⁻¹ ^ k) ^ (1 - η)) := by
  exact Measure.ae_ae_of_ae_prod (ae_looptreeBallMass_le_stable hθ hη)

/-- For every `0 < δ < θ`, for almost every raw stable excursion `f`, there is a proof `hf` that
`f` is a loop excursion such that the small-closed-ball good set at exponent `θ - δ` has full
`looptreeMass ⟨f, hf⟩`. -/
theorem ae_mem_looptreeMassGoodSet_stable {θ δ : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hδ : 0 < δ ∧ δ < θ) :
    ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∃ hf : IsLoopExcursion f,
      ∀ᵐ x ∂(looptreeMass ⟨f, hf⟩ : Measure (CodedLooptree ⟨f, hf⟩)),
        x ∈ looptreeMassGoodSet ⟨f, hf⟩ (Real.toNNReal (θ - δ)) := by
  obtain ⟨η, hη, hη1, hslack⟩ :=
    exists_massBound_slack (α := θ) (by linarith [hθ.1]) hδ.1
  have hg := (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
    (levyExcLaw_goodLoopExcursions hθ)
  filter_upwards [ae_looptreeBallMass_le_stable_fibre hθ ⟨hη, hη1⟩, hg] with f hfibre hgood
  refine ⟨hgood.1, ae_mem_looptreeMassGoodSet_of_ae_dyadic ⟨f, hgood.1⟩
    (d := Real.toNNReal (θ - δ))
    (by exact add_pos (one_div_pos.mpr (by linarith [hθ.1])) hη) ?_ hfibre⟩
  simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hδ.2.le)] using hslack

/-- For almost every raw path `f` and every proof `hf` that `f` is a loop excursion, the coded
stable looptree has whole-space Hausdorff dimension at least `θ - δ`. -/
theorem ae_le_dimH_codedLooptree_stable {θ δ : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hδ : 0 < δ ∧ δ < θ) :
    ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ hf : IsLoopExcursion f,
      ENNReal.ofReal (θ - δ) ≤ dimH (univ : Set (CodedLooptree ⟨f, hf⟩)) := by
  filter_upwards [ae_mem_looptreeMassGoodSet_stable hθ hδ] with f hf
  obtain ⟨hf, hgood⟩ := hf
  intro hf'
  have hdim (e : LoopExcursion)
      (h : ∀ᵐ x ∂(looptreeMass e : Measure (CodedLooptree e)),
        x ∈ looptreeMassGoodSet e (Real.toNNReal (θ - δ))) :
      ((Real.toNNReal (θ - δ) : ℝ≥0) : ℝ≥0∞) ≤
        dimH (univ : Set (CodedLooptree e)) := by
    apply BGW.Geometry.Dimension.le_dimH_of_ae_small_closedBall_mass_bound
      (μ := (looptreeMass e : Measure (CodedLooptree e)))
      (d := Real.toNNReal (θ - δ)) (s := univ)
    · simpa only [Measure.restrict_univ, looptreeMassGoodSet, mem_ofPred_eq] using h
    · simp
  have he := hdim ⟨f, hf⟩ hgood
  change ((Real.toNNReal (θ - δ) : ℝ≥0) : ℝ≥0∞) ≤ _
  exact he

/-- For almost every raw path `f` and every proof `hf` that `f` is a loop excursion, the coded
stable looptree has whole-space Hausdorff dimension at least `θ`, obtained as the countable limit
of the estimates at `θ - δ`. -/
theorem ae_stableLooptree_dimH_ge {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ hf : IsLoopExcursion f,
      ENNReal.ofReal θ ≤ dimH (univ : Set (CodedLooptree ⟨f, hf⟩)) := by
  have hparam (n : ℕ) : 0 < θ / (n + 2) ∧ θ / (n + 2) < θ := by
    constructor
    · exact div_pos (by linarith [hθ.1]) (by positivity)
    · exact (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)).mpr (by nlinarith [hθ.1])
  have hall := ae_all_iff.mpr fun n : ℕ => ae_le_dimH_codedLooptree_stable hθ (hparam n)
  filter_upwards [hall] with f hf
  intro hvalid
  have hbound (n : ℕ) : ENNReal.ofReal (θ - θ / (n + 2)) ≤
      dimH (univ : Set (CodedLooptree ⟨f, hvalid⟩)) := hf n hvalid
  have ht : Tendsto (fun n : ℕ => θ - θ / (n + 2)) atTop (𝓝 θ) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    have hi : Tendsto (fun n : ℕ => θ / (n + 2)) atTop (𝓝 0) := by
      have hi' := (tendsto_const_nhds (x := θ)).div_atTop hn
      simpa using hi'
    simpa using tendsto_const_nhds.sub hi
  have he : Tendsto (fun n : ℕ => ENNReal.ofReal (θ - θ / (n + 2))) atTop
      (𝓝 (ENNReal.ofReal θ)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  exact le_of_tendsto_of_tendsto' he tendsto_const_nhds hbound

end BGW.Looptrees
