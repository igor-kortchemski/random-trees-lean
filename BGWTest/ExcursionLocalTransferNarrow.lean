/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.ExcursionLocalTransfer

/-! Pointwise and law-level consumer checks for local excursion transfer. -/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal unitInterval
open BGW.Skorokhod

namespace BGW.StableTrees

private noncomputable def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def threeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

private theorem isCadlag_piecewise {T : ℝ} (c : Set.Icc (0 : ℝ) T)
    {L R : Set.Icc (0 : ℝ) T → ℝ} (hL : Continuous L) (hR : Continuous R) :
    IsCadlag (fun t => if t < c then L t else R t) := by
  constructor
  · intro x
    by_cases hx : x < c
    · change Tendsto _ _ (𝓝 (if x < c then L x else R x))
      rw [ite_eq_left hx]
      apply (tendsto_congr' ?_).2 hL.continuousAt.continuousWithinAt
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with t ht
      exact ite_eq_left ht
    · change Tendsto _ _ (𝓝 (if x < c then L x else R x))
      rw [ite_eq_right hx]
      apply (tendsto_congr' ?_).2 hR.continuousAt.continuousWithinAt
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ite_eq_right ((le_of_not_gt hx).trans_lt ht).not_gt
  · intro x
    by_cases hx : x ≤ c
    · refine ⟨L x, (tendsto_congr' ?_).2 hL.continuousAt.continuousWithinAt⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ite_eq_left (ht.trans_le hx)
    · refine ⟨R x, (tendsto_congr' ?_).2 hR.continuousAt.continuousWithinAt⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (lt_of_not_ge hx))] with t ht
      exact ite_eq_right ht.not_gt

private noncomputable def excursion : D 1 ℝ :=
  ⟨fun t => if t < half then (t : ℝ) else 2 * (1 - (t : ℝ)),
    isCadlag_piecewise half continuous_subtype_val (by fun_prop)⟩

private theorem excursion_apply (x : I) :
    excursion x = if (x : ℝ) < 1 / 2 then (x : ℝ) else 2 * (1 - (x : ℝ)) := rfl

private theorem excursion_leftLim (x : I) :
    Function.leftLim excursion x =
      if (x : ℝ) ≤ 1 / 2 then (x : ℝ) else 2 * (1 - (x : ℝ)) := by
  by_cases h0 : x = 0
  · subst x
    rw [leftLim_eq_of_isBot (fun t => t.property.1), excursion_apply]
    change (if (0 : ℝ) < 1 / 2 then 0 else _) = if (0 : ℝ) ≤ 1 / 2 then 0 else _
    norm_num
  · have hx : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1
      (fun h => h0 (Subtype.ext h.symm))
    let : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hx⟩
    by_cases h : (x : ℝ) ≤ 1 / 2
    · rw [ite_eq_left h]
      apply leftLim_eq_of_tendsto
      apply (tendsto_congr' ?_).2 continuous_subtype_val.continuousAt.continuousWithinAt
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (excursion_apply t).trans (ite_eq_left ((show (t : ℝ) < x from ht).trans_le h))
    · rw [ite_eq_right h]
      apply leftLim_eq_of_tendsto
      have hc : Continuous (fun t : I => 2 * (1 - (t : ℝ))) := by fun_prop
      apply (tendsto_congr' ?_).2 hc.continuousAt.continuousWithinAt
      have hhalf : half < x := lt_of_not_ge h
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hhalf)] with t ht
      exact (excursion_apply t).trans (ite_eq_right ht.not_gt)

private theorem excursion_nonneg (x : I) : 0 ≤ excursion x := by
  rw [excursion_apply]
  split
  · exact x.property.1
  · linarith [x.property.2]

private theorem excursion_pos {x : I} (h0 : 0 < (x : ℝ)) (h1 : (x : ℝ) < 1) :
    0 < excursion x ∧ 0 < Function.leftLim excursion x := by
  rw [excursion_apply, excursion_leftLim]
  constructor <;> split <;> linarith

private theorem excursion_one : excursion 1 = 0 := by
  rw [excursion_apply]
  change (if (1 : ℝ) < 1 / 2 then _ else 2 * (1 - 1)) = 0
  norm_num

private theorem excursion_zero : excursion 0 = 0 := by
  rw [excursion_apply]
  change (if (0 : ℝ) < 1 / 2 then 0 else _) = 0
  norm_num

private theorem firstShiftMinimum {f : D 1 ℝ} {u v : I}
    (hpin : f 1 = f 0) (hnonneg : ∀ t, 0 ≤ f t) (hu : 0 < f u) (hv : (u : ℝ) + v ≤ 1)
    (hzero : f ⟨(u : ℝ) + v, add_nonneg u.property.1 v.property.1, hv⟩ = 0)
    (hbefore : ∀ x : I, (u : ℝ) ≤ x → (x : ℝ) < (u : ℝ) + v →
      0 < f x ∧ 0 < Function.leftLim f x) :
    vervaatTime (excursionCyclicShift u f) = v := by
  let b := excursionCyclicShift u f
  have hvalue : b v = -f u := by
    change excursionCyclicShift u f v = _
    rw [excursionCyclicShift_apply_of_add_le f hv, hzero, zero_sub]
  have hle (t : I) : -f u ≤ b t := by
    change -f u ≤ excursionCyclicShift u f t
    rw [excursionCyclicShift_apply]
    split
    · linarith [hnonneg (projIcc 0 1 zero_le_one ((u : ℝ) + t))]
    · linarith [hnonneg (projIcc 0 1 zero_le_one ((u : ℝ) + t - 1))]
  have hm : (⨅ t, b t) = -f u :=
    le_antisymm ((ciInf_le (isBounded_range b).bddBelow v).trans_eq hvalue) (le_ciInf hle)
  apply le_antisymm
  · apply vervaatTime_le b
    exact le_antisymm ((min_le_right _ _).trans_eq (hvalue.trans hm.symm))
      (iInf_le_genVal b v)
  · by_contra! h
    let t := vervaatTime b
    have ht : (t : ℝ) < v := h
    have htt : (u : ℝ) + t ≤ 1 := by linarith
    let x : I := ⟨(u : ℝ) + t, add_nonneg u.property.1 t.property.1, htt⟩
    have hx : 0 < f x ∧ 0 < Function.leftLim f x :=
      hbefore x (le_add_of_nonneg_right t.property.1) (by change (u : ℝ) + t < _; linarith)
    have hval : -f u < b t := by
      change -f u < excursionCyclicShift u f t
      rw [excursionCyclicShift_apply_of_add_le f htt]
      change -f u < f x - f u
      linarith [hx.1]
    have hlim : -f u < Function.leftLim b t := by
      by_cases ht0 : t = 0
      · change -f u < Function.leftLim (excursionCyclicShift u f) t
        rw [ht0, leftLim_eq_of_isBot (fun s => s.property.1), excursionCyclicShift_apply_zero]
        linarith
      · have hpos : (0 : ℝ) < t := lt_of_le_of_ne t.property.1
          (fun he => ht0 (Subtype.ext he.symm))
        have hs : (u : ℝ) ≤ (σ t : I) := by change (u : ℝ) ≤ 1 - (t : ℝ); linarith
        have hs1 : ((σ t : I) : ℝ) < 1 := by change 1 - (t : ℝ) < 1; linarith
        have he := reverseBridge_excursionCyclicShift_apply_of_le f hs hs1
        rw [reverseBridge_apply] at he
        have hl : (⟨1 - ((σ t : I) : ℝ), by linarith [(σ t).property.2],
            by linarith [(σ t).property.1]⟩ : I) = t := by
          apply Subtype.ext
          change 1 - (1 - (t : ℝ)) = t
          ring
        have hr : (⟨1 + (u : ℝ) - ((σ t : I) : ℝ), by linarith [u.property.1],
            by linarith⟩ : I) = x := by
          apply Subtype.ext
          change 1 + (u : ℝ) - (1 - (t : ℝ)) = (u : ℝ) + t
          ring
        rw [hl, hr] at he
        change -Function.leftLim b t = f u - Function.leftLim f x at he
        linarith [hx.2]
    exact (lt_min hlim hval).ne' ((min_leftLim_vervaatTime b).trans hm)

private theorem excursion_quarter_min :
    vervaatTime (excursionCyclicShift quarter excursion) = threeQuarters := by
  refine firstShiftMinimum (excursion_one.trans excursion_zero.symm) excursion_nonneg
    (excursion_pos (by norm_num [quarter]) (by norm_num [quarter])).1
    (by norm_num [quarter, threeQuarters]) ?_ ?_
  · norm_num [excursion_apply, quarter, threeQuarters]
  · intro x hx hx'
    exact excursion_pos (by norm_num [quarter] at hx; linarith)
      (by norm_num [quarter, threeQuarters] at hx'; exact hx')

private theorem excursion_threeQuarters_min :
    vervaatTime (excursionCyclicShift threeQuarters excursion) = quarter := by
  refine firstShiftMinimum (excursion_one.trans excursion_zero.symm) excursion_nonneg
    (excursion_pos (by norm_num [threeQuarters]) (by norm_num [threeQuarters])).1
    (by norm_num [quarter, threeQuarters]) ?_ ?_
  · norm_num [excursion_apply, quarter, threeQuarters]
  · intro x hx hx'
    exact excursion_pos (by norm_num [threeQuarters] at hx; linarith)
      (by norm_num [quarter, threeQuarters] at hx'; exact hx')

example : bridgeAnchorTime (excursionCyclicShift quarter excursion) = quarter := by
  apply Subtype.ext
  rw [coe_bridgeAnchorTime, excursion_quarter_min]
  norm_num [quarter, threeQuarters]

example : bridgeAnchorTime (excursionCyclicShift threeQuarters excursion) = threeQuarters := by
  apply Subtype.ext
  rw [coe_bridgeAnchorTime, excursion_threeQuarters_min]
  norm_num [quarter, threeQuarters]

example (u : I) : excursionCyclicShift u excursion 0 = 0 ∧
    excursionCyclicShift u excursion 1 = 0 := by
  simp [excursion_zero, excursion_one]

example : excursionCyclicShift quarter excursion quarter = 3 / 4 := by
  rw [excursionCyclicShift_apply_of_add_le _ (by norm_num [quarter])]
  simp only [excursion_apply]
  norm_num [quarter]

example : excursionCyclicShift quarter excursion threeQuarters = -1 / 4 := by
  rw [excursionCyclicShift_apply_of_add_le _ (by norm_num [quarter, threeQuarters])]
  simp only [excursion_apply]
  norm_num [quarter, threeQuarters]

example : excursionCyclicShift threeQuarters excursion quarter = -1 / 2 := by
  rw [excursionCyclicShift_apply_of_add_le _ (by norm_num [quarter, threeQuarters])]
  simp only [excursion_apply]
  norm_num [quarter, threeQuarters]

example : excursionCyclicShift threeQuarters excursion threeQuarters = 1 / 2 := by
  rw [excursionCyclicShift_apply_of_one_lt_add _ (by norm_num [threeQuarters]),
    excursion_one, excursion_zero]
  simp only [excursion_apply]
  norm_num [threeQuarters]

example : Function.leftLim (excursionCyclicShift threeQuarters excursion) 1 = 0 := by
  rw [leftLim_excursionCyclicShift_one _ (by norm_num [threeQuarters]), excursion_leftLim,
    excursion_one, excursion_zero, excursion_apply]
  norm_num [threeQuarters]

example : Function.leftLim (excursionCyclicShift half excursion) 1 = -1 / 2 := by
  rw [leftLim_excursionCyclicShift_one _ (by norm_num [half]), excursion_leftLim,
    excursion_one, excursion_zero, excursion_apply]
  norm_num [half]

private theorem reverseAtQuarter :
    reverseBridge (excursionCyclicShift threeQuarters excursion) quarter = 0 := by
  rw [reverseBridge_excursionCyclicShift_apply_of_lt _ (by norm_num [quarter, threeQuarters]),
    excursion_one, excursion_zero, excursion_leftLim, excursion_apply]
  norm_num [quarter, threeQuarters]

example : Function.leftLim (excursionCyclicShift threeQuarters excursion) threeQuarters = 0 := by
  have h := reverseAtQuarter
  rw [reverseBridge_apply] at h
  have ht : (⟨1 - (quarter : ℝ), by linarith [quarter.property.2],
      by linarith [quarter.property.1]⟩ : I) = threeQuarters := by
    apply Subtype.ext
    norm_num [quarter, threeQuarters]
  rw [ht, neg_eq_zero] at h
  exact h

example : reverseBridge (excursionCyclicShift quarter excursion) half = -1 / 4 := by
  rw [reverseBridge_excursionCyclicShift_apply_of_le _ (by norm_num [quarter, half])
    (by norm_num [half]), excursion_leftLim, excursion_apply]
  norm_num [quarter, half]

private def zeroPath (a : ℝ) : D a ℝ := ⟨fun _ => 0, IsCadlag.const⟩

example : excursionCyclicShift (bridgeAnchorTime (zeroPath 1))
    (vervaatD (zeroPath 1)) = zeroPath 1 :=
  excursionCyclicShift_bridgeAnchorTime_vervaatD rfl

example : bridgeAnchorTime (zeroPath 1) = 1 := by
  have h : vervaatTime (zeroPath 1) ≤ 0 := by
    apply vervaatTime_le
    rw [leftLim_eq_of_isBot (fun t => t.property.1)]
    change min (0 : ℝ) 0 = ⨅ _ : I, (0 : ℝ)
    simp
  have hz : vervaatTime (zeroPath 1) = 0 :=
    le_antisymm h (vervaatTime (zeroPath 1)).property.1
  simp [bridgeAnchorTime, hz]

private noncomputable def doubleTent : D 1 ℝ := ofContinuous
  ⟨fun t : I => min (min (t : ℝ) (1 - (t : ℝ))) |(t : ℝ) - 1 / 2|, by fun_prop⟩

private theorem doubleTent_apply (t : I) :
    doubleTent t = min (min (t : ℝ) (1 - (t : ℝ))) |(t : ℝ) - 1 / 2| := rfl

private theorem doubleTent_continuous : Continuous doubleTent := by
  change Continuous (fun t : I => min (min (t : ℝ) (1 - (t : ℝ))) |(t : ℝ) - 1 / 2|)
  fun_prop

private theorem doubleTent_min :
    vervaatTime (excursionCyclicShift quarter doubleTent) = quarter := by
  refine firstShiftMinimum ?_ ?_ ?_ (by norm_num [quarter]) ?_ ?_
  · simp only [doubleTent_apply]
    change min (min (1 : ℝ) (1 - 1)) |1 - 1 / 2| =
      min (min (0 : ℝ) (1 - 0)) |0 - 1 / 2|
    norm_num
  · intro t
    rw [doubleTent_apply]
    exact le_min (le_min t.property.1 (sub_nonneg.mpr t.property.2)) (abs_nonneg _)
  · norm_num [doubleTent_apply, quarter]
  · norm_num [doubleTent_apply, quarter]
  · intro x hx hx'
    rw [doubleTent_continuous.continuousAt.continuousWithinAt.leftLim_eq, doubleTent_apply]
    have hquarter : (1 / 4 : ℝ) ≤ x := hx
    have hhalf : (x : ℝ) < 1 / 2 := by norm_num [quarter] at hx'; exact hx'
    have hpos : 0 < min (min (x : ℝ) (1 - (x : ℝ))) |(x : ℝ) - 1 / 2| :=
      lt_min (lt_min (by linarith) (by linarith)) (abs_pos.mpr (by linarith))
    exact ⟨hpos, hpos⟩

example : excursionCyclicShift quarter doubleTent quarter =
    excursionCyclicShift quarter doubleTent threeQuarters := by
  rw [excursionCyclicShift_apply_of_add_le _ (by norm_num [quarter]),
    excursionCyclicShift_apply_of_add_le _ (by norm_num [quarter, threeQuarters])]
  norm_num [doubleTent_apply, quarter, threeQuarters]

example : bridgeAnchorTime (excursionCyclicShift quarter doubleTent) = threeQuarters := by
  apply Subtype.ext
  rw [coe_bridgeAnchorTime, doubleTent_min]
  norm_num [quarter, threeQuarters]

example : bridgeAnchorTime (excursionCyclicShift quarter doubleTent) ≠ quarter := by
  intro h
  have he := congrArg (fun t : I => (t : ℝ)) h
  rw [coe_bridgeAnchorTime, doubleTent_min] at he
  norm_num [quarter] at he

example :
    excursionCyclicShift (bridgeAnchorTime (excursionCyclicShift quarter doubleTent))
      (vervaatD (excursionCyclicShift quarter doubleTent)) =
        excursionCyclicShift quarter doubleTent :=
  excursionCyclicShift_bridgeAnchorTime_vervaatD (excursionCyclicShift_apply_zero _ _)

private def continuityEvent {a : ℝ} (t : Set.Icc (0 : ℝ) a) : Set (D a ℝ) :=
  {g | ContinuousAt g t}

private noncomputable def quarterPrefix : Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨1 / 4, by norm_num, by norm_num⟩

private noncomputable def eighthPrefix : Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨1 / 8, by norm_num, by norm_num⟩

private noncomputable def quarterJump : D (1 / 2) ℝ :=
  ⟨fun x => if x < quarterPrefix then 0 else 1,
    isCadlag_piecewise quarterPrefix continuous_const continuous_const⟩

example : zeroPath (1 / 2) ∈ continuityEvent quarterPrefix :=
  continuous_const.continuousAt

example :
    quarterJump ∈ continuityEvent eighthPrefix ∧
      quarterJump ∉ continuityEvent quarterPrefix := by
  constructor
  · change ContinuousAt _ eighthPrefix
    apply ContinuousAt.congr_of_eventuallyEq
      (f := fun _ : Set.Icc (0 : ℝ) (1 / 2) => (0 : ℝ)) continuous_const.continuousAt
    have h : eighthPrefix < quarterPrefix := by
      change (1 / 8 : ℝ) < 1 / 4
      norm_num
    filter_upwards [Iio_mem_nhds h] with t ht
    exact ite_eq_left ht
  · intro hc
    let z : Set.Icc (0 : ℝ) (1 / 2) := ⟨0, le_rfl, by norm_num⟩
    have hz : z < quarterPrefix := by change (0 : ℝ) < 1 / 4; norm_num
    let : (𝓝[<] quarterPrefix).NeBot := nhdsLT_neBot_of_exists_lt ⟨z, hz⟩
    have hl : Function.leftLim quarterJump quarterPrefix = 0 := by
      apply leftLim_eq_of_tendsto
      apply (tendsto_congr' ?_).2 (tendsto_const_nhds (x := (0 : ℝ)))
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ite_eq_left ht
    have hcont : ContinuousAt quarterJump quarterPrefix := hc
    have he := hcont.continuousWithinAt.leftLim_eq
    rw [hl] at he
    change (0 : ℝ) = (if quarterPrefix < quarterPrefix then 0 else 1) at he
    simp at he

private theorem continuityEvent_full {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (ha : 0 < a)
    (t : Set.Icc (0 : ℝ) a) :
    ∀ᵐ g ∂(stableProcessLaw θ a : Measure (D a ℝ)), g ∈ continuityEvent t :=
  ae_continuousAt_stableProcessLaw hθ ha t

private theorem twoWindowsHalf {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (s t : Set.Icc (0 : ℝ) (1 / 2)) :
    ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure I),
      restrict (E := ℝ) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
          (excursionCyclicShift p.2 p.1) ∈ continuityEvent s ∧
        restrict (E := ℝ) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
          (reverseBridge (excursionCyclicShift p.2 p.1)) ∈ continuityEvent t :=
  ae_excursionCyclicShift_twoSided_prefix hθ (by norm_num) (by norm_num)
    (continuityEvent_full hθ (by norm_num) s) (continuityEvent_full hθ (by norm_num) t)

example := twoWindowsHalf (θ := 2) (by norm_num) quarterPrefix quarterPrefix
example := twoWindowsHalf (θ := 3 / 2) (by norm_num) quarterPrefix quarterPrefix
example := twoWindowsHalf (θ := 2) (by norm_num) quarterPrefix eighthPrefix
example := twoWindowsHalf (θ := 3 / 2) (by norm_num) quarterPrefix eighthPrefix

private theorem jointRectangle {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {C : Set (D 1 ℝ)} (hC : MeasurableSet C) :
    (stableBridgeLaw θ : Measure (D 1 ℝ))
        {f | vervaatD f ∈ C ∧ (bridgeAnchorTime f : ℝ) ≤ 1 / 3} =
      (levyExcLaw θ : Measure (D 1 ℝ)) C * ENNReal.ofReal (1 / 3) := by
  let x : I := ⟨1 / 3, by norm_num, by norm_num⟩
  change (stableBridgeLaw θ : Measure (D 1 ℝ))
    ((fun f => (vervaatD f, bridgeAnchorTime f)) ⁻¹' (C ×ˢ Iic x)) = _
  rw [← Measure.map_apply (measurable_vervaatD.prodMk measurable_bridgeAnchorTime)
    (hC.prod measurableSet_Iic), map_vervaatD_bridgeAnchorTime_stableBridgeLaw hθ,
    Measure.prod_prod, unitInterval.volume_Iic]

example {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    (stableBridgeLaw θ : Measure (D 1 ℝ))
        {f | vervaatD f ∈ (univ : Set (D 1 ℝ)) ∧ (bridgeAnchorTime f : ℝ) ≤ 1 / 3} =
      ENNReal.ofReal (1 / 3) := by
  simpa only [measure_univ, one_mul] using jointRectangle hθ MeasurableSet.univ

private theorem brownianDensity_pos (t : ℝ) (ht : 0 < t) (x : ℝ) :
    0 < stableDensityAt 2 t x := by
  let d : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Scalar.stableDensity 2 y)
  let g := gaussianPDF 0 2
  let μ : Measure ℝ := volume
  have hθ : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hd : Continuous d := ENNReal.continuous_ofReal.comp (Scalar.continuous_stableDensity hθ)
  have hg : Continuous g := by
    change Continuous (fun y => ENNReal.ofReal (gaussianPDFReal 0 2 y))
    have h : Continuous (gaussianPDFReal 0 2) := by
      unfold gaussianPDFReal
      fun_prop
    exact ENNReal.continuous_ofReal.comp h
  have he : μ.withDensity d = μ.withDensity g := by
    rw [← stableLaw_eq_withDensity (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2),
      stableLaw_two, gaussianReal_of_var_ne_zero _ (by norm_num)]
  have ha := Measure.rnDeriv_withDensity μ hd.measurable
  have hb := Measure.rnDeriv_withDensity μ hg.measurable
  rw [he] at ha
  have h := Measure.eq_of_ae_eq (ha.symm.trans hb) hd hg
  have hp (y : ℝ) : 0 < Scalar.stableDensity 2 y := by
    have hy := congrFun h y
    change ENNReal.ofReal (Scalar.stableDensity 2 y) = ENNReal.ofReal (gaussianPDFReal 0 2 y) at hy
    exact ENNReal.ofReal_pos.mp (hy.symm ▸ ENNReal.ofReal_pos.mpr
      (gaussianPDFReal_pos _ _ _ (by norm_num)))
  unfold stableDensityAt
  exact mul_pos (Real.rpow_pos_of_pos ht _) (hp _)

private theorem brownianBridge_tail_pos (b : ℝ) :
    0 < (stableBridgeLaw 2 : Measure (D 1 ℝ)) {f | b < f half} := by
  have hθ : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  let ev : D (1 / 2) ℝ → ℝ := fun f => f ⟨1 / 2, ha.le, le_rfl⟩
  let w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (stableDensityAt 2 (1 / 2) x) *
    ENNReal.ofReal (stableDensityAt 2 (1 - 1 / 2) (-x) / Scalar.stableDensity 2 0)
  have hm : Measurable ev := measurable_eval _
  have hw : Measurable w := (stableDensityAt_continuous hθ).measurable.ennreal_ofReal.mul
    (((stableDensityAt_continuous hθ).measurable.comp measurable_neg).div_const _).ennreal_ofReal
  have h := map_endpoint_bridgePrefixLaw hθ ha (isStableLevyLaw_stableProcessLaw hθ ha)
  change 0 < (stableBridgeLaw 2 : Measure (D 1 ℝ)) ((ev ∘ restrict ha1.le) ⁻¹' Ioi b)
  rw [← Measure.map_apply (hm.comp (measurable_restrict ha1.le)) measurableSet_Ioi,
    ← Measure.map_map hm (measurable_restrict ha1.le),
    map_restrict_stableBridgeLaw hθ ha ha1, h]
  change 0 < (volume.withDensity w) (Ioi b)
  have hac : (volume : Measure ℝ) ≪ volume.withDensity w :=
    withDensity_absolutelyContinuous' hw.aemeasurable (ae_of_all _ fun x => (ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (brownianDensity_pos _ ha x)).ne'
      (ENNReal.ofReal_pos.mpr (div_pos (brownianDensity_pos _ (sub_pos.mpr ha1) (-x))
        (Scalar.stableDensity_zero_pos hθ))).ne').ne')
  exact pos_iff_ne_zero.mpr fun hz => by
    have hn := hac hz
    simp at hn

example :
    ∃ C : Set (D 1 ℝ), MeasurableSet C ∧
      0 < (levyExcLaw 2 : Measure (D 1 ℝ)) C ∧ (levyExcLaw 2 : Measure (D 1 ℝ)) C < 1 ∧
      (stableBridgeLaw 2 : Measure (D 1 ℝ))
          {f | vervaatD f ∈ C ∧ (bridgeAnchorTime f : ℝ) ≤ 1 / 3} =
        (levyExcLaw 2 : Measure (D 1 ℝ)) C * ENNReal.ofReal (1 / 3) := by
  let μ : Measure (D 1 ℝ) := levyExcLaw 2
  let C (n : ℕ) : Set (D 1 ℝ) := {e | (⨆ t : (univ : Set I), e t) ≤ (n : ℝ)}
  let : Nonempty (univ : Set I) := ⟨⟨0, mem_univ _⟩⟩
  have hC (n : ℕ) : MeasurableSet (C n) :=
    measurableSet_le (measurable_iSup_eval ordConnected_univ) measurable_const
  have hcover : ⋃ n, C n = univ := by
    refine eq_univ_of_forall fun e => ?_
    obtain ⟨b, hb⟩ := (isBounded_range e).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt b
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change (⨆ t : (univ : Set I), e t) ≤ (n : ℝ)
    exact ciSup_le fun t => (hb (mem_range_self t.val)).trans hn.le
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (μ := μ) (s := C) (by rw [hcover, measure_univ]; exact one_ne_zero)
  have hlt : μ (C n) < 1 := by
    by_contra! hfull
    have hmass : μ (C n) = 1 := le_antisymm prob_le_one hfull
    have hae : ∀ᵐ e ∂μ, e ∈ C n := by
      apply ae_iff.mpr
      change μ (C n)ᶜ = 0
      rw [measure_compl (hC n) (by finiteness), measure_univ, hmass, tsub_self]
    have hθ : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
    have hshift : ∀ᵐ p : D 1 ℝ × I ∂μ.prod (volume : Measure I),
        excursionCyclicShift p.2 p.1 half ≤ (n : ℝ) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
        Measure.quasiMeasurePreserving_fst.ae (levyExcLaw_endpoints_pos hθ)] with p hp hpin
      have hupper (t : I) : p.1 t ≤ (n : ℝ) := by
        have hb : BddAbove (range (fun s : (univ : Set I) => p.1 s)) :=
          (isBounded_range p.1).bddAbove.mono
            (by rintro _ ⟨s, rfl⟩; exact mem_range_self s.val)
        exact (le_ciSup hb ⟨t, mem_univ t⟩).trans hp
      have h0 : p.1 0 = 0 := hpin.1
      have h1 : p.1 1 = 0 := hpin.2.2.1
      have hnonneg : 0 ≤ p.1 p.2 := by
        rcases eq_or_lt_of_le p.2.property.1 with h | h
        · rw [show p.2 = 0 from Subtype.ext h.symm, h0]
        rcases eq_or_lt_of_le p.2.property.2 with hu | hu
        · rw [show p.2 = 1 from Subtype.ext hu, h1]
        exact (hpin.2.1 p.2 h hu).le
      simp only [excursionCyclicShift_apply, h0, h1, add_zero, sub_zero]
      split <;> exact (sub_le_self _ hnonneg).trans (hupper _)
    have hbridge : ∀ᵐ f ∂(stableBridgeLaw 2 : Measure (D 1 ℝ)), f half ≤ (n : ℝ) := by
      rw [← map_excursionCyclicShift_levyExcLaw_prod hθ]
      exact (ae_map_iff measurable_excursionCyclicShift_uncurry.aemeasurable
        (measurableSet_le (measurable_eval half) measurable_const)).2 hshift
    have hz : (stableBridgeLaw 2 : Measure (D 1 ℝ)) {f | (n : ℝ) < f half} = 0 := by
      simpa only [not_le] using ae_iff.mp hbridge
    exact (brownianBridge_tail_pos _).ne' hz
  exact ⟨C n, hC n, hn, hlt, jointRectangle (by norm_num) (hC n)⟩

private noncomputable def countableHorizon (n : ℕ) : ℝ := 1 / 2 - 1 / (n + 3)

private theorem countableHorizon_pos (n : ℕ) : 0 < countableHorizon n := by
  have hn : (3 : ℝ) ≤ n + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi : (1 / (n + 3) : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn
  dsimp [countableHorizon]
  linarith

private theorem countableHorizon_lt_one (n : ℕ) : countableHorizon n < 1 := by
  have hi : (0 : ℝ) < 1 / (n + 3) := by positivity
  dsimp [countableHorizon]
  linarith

private noncomputable def countableTime (n : ℕ) : Set.Icc (0 : ℝ) (countableHorizon n) :=
  ⟨countableHorizon n / 2, by linarith [countableHorizon_pos n],
    by linarith [countableHorizon_pos n]⟩

example {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ p ∂(levyExcLaw θ : Measure (D 1 ℝ)).prod (volume : Measure I), ∀ n : ℕ,
      restrict (E := ℝ) (countableHorizon_lt_one n).le (excursionCyclicShift p.2 p.1) ∈
          continuityEvent (countableTime n) ∧
        restrict (E := ℝ) (countableHorizon_lt_one n).le
          (reverseBridge (excursionCyclicShift p.2 p.1)) ∈ continuityEvent (countableTime n) :=
  ae_excursionCyclicShift_twoSided_countable hθ countableHorizon_pos countableHorizon_lt_one
    (fun n => continuityEvent_full hθ (countableHorizon_pos n) (countableTime n))
    (fun n => continuityEvent_full hθ (countableHorizon_pos n) (countableTime n))

end BGW.StableTrees
