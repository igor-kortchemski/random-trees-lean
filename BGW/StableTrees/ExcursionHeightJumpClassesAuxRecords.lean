/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExcursionHeightJumpClassesAuxHeight
public import BGW.StableTrees.LargeJumpAmplitude
import BGW.StableTrees.ExcursionHeightJumpClassesAuxReturn
import BGW.StableTrees.ExcursionHeightEndpoints
import BGW.StableTrees.StableExcursionSupportPath

/-!
# Distinct record times after an upward jump

Before the first weak return, the old height occupation stays intact. Every
intermediate passage level of the fresh path therefore gives a distinct time in
the host height class of the jump.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.ExcursionHeightJumpClasses

private theorem eval_le_at_firstHitBelow {g : DLoc} {x d : ℝ≥0}
    (hd : firstHitBelow x g = (d : WithTop ℝ≥0)) :
    g.1 d ≤ -(x : ℝ) := by
  by_contra! h
  have hnear := (g.2.isRightContinuous d).eventually (eventually_gt_nhds h)
  obtain ⟨r, hdr, hr⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one d)).mp hnear
  have hhit : firstHitBelow x g < (r : WithTop ℝ≥0) := by
    rw [hd]
    exact WithTop.coe_lt_coe.mpr hdr
  rw [firstHitBelow, sInf_lt_iff] at hhit
  obtain ⟨_, ⟨s, rfl, hs⟩, hsr⟩ := hhit
  have hds : d ≤ s := by
    apply WithTop.coe_le_coe.mp
    rw [← hd]
    exact sInf_le ⟨s, rfl, hs⟩
  rcases hds.eq_or_lt with rfl | hds
  · exact (not_le_of_gt h) hs
  · exact (not_le_of_gt (hr ⟨hds, WithTop.coe_lt_coe.mp hsr⟩)) hs

private theorem le_eval_until_firstHitBelow {g : DLoc} {x d : ℝ≥0} (hd0 : 0 < d)
    (hd : firstHitBelow x g = (d : WithTop ℝ≥0))
    (hn : Function.leftLim g.1 d ≤ g.1 d) :
    ∀ s : ℝ≥0, s ≤ d → -(x : ℝ) ≤ g.1 s := by
  have hbefore (s : ℝ≥0) (hs : s < d) : -(x : ℝ) < g.1 s := by
    by_contra! h
    have hle : firstHitBelow x g ≤ (s : WithTop ℝ≥0) := sInf_le ⟨s, rfl, h⟩
    rw [hd] at hle
    exact hs.not_ge (WithTop.coe_le_coe.mp hle)
  intro s hs
  rcases hs.lt_or_eq with hlt | heq
  · exact (hbefore s hlt).le
  · rw [heq]
    have : (𝓝[<] d).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hd0⟩
    apply le_trans _ hn
    apply ge_of_tendsto (g.2.tendsto_nhdsLT_leftLim d)
    filter_upwards [self_mem_nhdsWithin] with s hs using (hbefore s hs).le

private theorem passageTime_le_firstHitBelow {g : DLoc}
    (hT : ∀ x, firstPassageBelow x g = (passageTime x g : WithTop ℝ≥0))
    {x y d : ℝ≥0} (hxy : x < y) (hd : firstHitBelow y g = (d : WithTop ℝ≥0)) :
    passageTime x g ≤ d := by
  apply WithTop.coe_le_coe.mp
  rw [← hT x, ← hd]
  exact (le_iSup (fun z : Iio y => firstPassageBelow z g) ⟨x, hxy⟩).trans
    (iSup_firstPassageBelow_le_firstHitBelow_le g (zero_le.trans_lt hxy)).1

/-- The stopped host jump has a first return and infinitely many distinct intermediate records.
On the whole return window the continuous height is the jump height plus the fresh height. -/
theorem ae_largeJumpTime_distinct_records {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {u : ℝ} (hu : 0 < u) (n : ℕ) :
    let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), S f < ⊤ →
      let t := (S f).toNNReal
      let g := DLoc.shiftAt S f
      let J := (physicalJumpSize f t).toNNReal
      ∃ d : ℝ≥0, 0 < d ∧ firstHitBelow J g = (d : WithTop ℝ≥0) ∧
        f.1 (t + d) = Function.leftLim f.1 t ∧
        (∀ r ∈ Icc (0 : ℝ≥0) d,
          heightLoc θ f (t + r) = heightLoc θ f t + heightLoc θ g r) ∧
        Set.Infinite {r : ℝ≥0 | r ∈ Ioo 0 d ∧ g.1 r = runningInfLoc g r ∧
          heightLoc θ f (t + r) = heightLoc θ f t} := by
  let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
  have hS := isStoppingTime_largeJumpTime hu (n + 1)
  filter_upwards [ae_shiftAt_of_ae hθ hS (ae_passageTime_eq_firstPassageBelow hθ),
    ae_shiftAt_of_ae hθ hS (ae_creeping_passageTime hθ),
    ae_shiftAt_of_ae hθ hS (ae_heightLoc_passageEndpoints_all hθ),
    ae_tendsto_heightApprox_heightLoc hθ,
    ae_shiftAt_of_ae hθ hS (ae_tendsto_heightApprox_heightLoc hθ),
    ae_heightApprox_ancestral hθ, ae_shiftAt_of_ae hθ hS (ae_leftLim_le_stableLocalLaw hθ)]
      with f hT hcreep hz hf hg hanc hn
  intro hfin
  let t := (S f).toNNReal
  let g := DLoc.shiftAt S f
  let J := (physicalJumpSize f t).toNNReal
  have hJ := hu.trans (physicalJumpSize_largeJumpTime_succ hu f n (ne_of_lt hfin))
  have hJpos : 0 < J := Real.toNNReal_pos.mpr hJ
  have hJcoe : (J : ℝ) = f.1 t - Function.leftLim f.1 t := Real.coe_toNNReal _ hJ.le
  have hj : Function.leftLim f.1 t < f.1 t := sub_pos.mp hJ
  have ht : 0 < t := by
    by_contra! h
    have he : t = 0 := le_antisymm h zero_le
    rw [he, leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)] at hj
    exact (lt_irrefl _) hj
  have hT' := (hT hfin).1
  have hcreep' := hcreep hfin
  have hm := strictMono_passageTime_of_creeping hT' hcreep'
  have hhit := (iSup_firstPassageBelow_le_firstHitBelow_le g hJpos).2
  rw [hT' J] at hhit
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hhit)
  have hd := hd.symm
  have hd0 : 0 < d := by
    obtain ⟨x, hx, hxJ⟩ := exists_between hJpos
    exact ((zero_le : 0 ≤ passageTime 0 g).trans_lt (hm hx)).trans_le
      (passageTime_le_firstHitBelow hT' hxJ hd)
  have hbefore := le_eval_until_firstHitBelow hd0 hd (hn hfin d)
  have hval : g.1 d = -(J : ℝ) := le_antisymm (eval_le_at_firstHitBelow hd) (hbefore d le_rfl)
  have hv : f.1 (t + d) = Function.leftLim f.1 t := by
    change f.1 (t + d) - f.1 t = _ at hval
    linarith only [hval, hJcoe]
  have hwindow : Function.leftLim f.1 t ≤ futureInf f (t + d) t := by
    have hwin := futureInf_shift_window f t d (u := 0) zero_le
    rw [add_zero] at hwin
    rw [hwin, futureInf_zero_eq_runningInf]
    have hI := le_runningInfLoc g d (fun r => hbefore r r.2)
    change -(J : ℝ) ≤ runningInfLoc (DLoc.shift t f) d at hI
    linarith only [hI, hJcoe]
  have hr := heightLoc_add_of_leftLim_le θ f ht hd0 hwindow
    (hanc t t (Or.inr ⟨rfl, hj⟩)).1 hf (hg hfin)
  have hbase : heightLoc θ f t = height θ f t := by
    simpa only [add_zero, heightLoc_zero] using hr 0 zero_le
  refine ⟨d, hd0, hd, hv, fun r hr' => ?_, ?_⟩
  · rw [hbase]
    exact hr r hr'.2
  · have himg : (fun x => passageTime x g) '' Ioo (0 : ℝ≥0) J ⊆
        {r : ℝ≥0 | r ∈ Ioo 0 d ∧ g.1 r = runningInfLoc g r ∧
          heightLoc θ f (t + r) = heightLoc θ f t} := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hxy, hyJ⟩ := exists_between hx.2
      have hxd := (hm hxy).trans_le (passageTime_le_firstHitBelow hT' hyJ hd)
      refine ⟨⟨zero_le.trans_lt (hm hx.1), hxd⟩, ?_, ?_⟩
      · rw [hcreep' x, runningInfLoc_eq_of_firstPassageBelow_eq_coe (hT' x) (hcreep' x)]
      · have hzero : heightLoc θ (DLoc.shift t f) (passageTime x g) = 0 := ((hz hfin) x).2
        change heightLoc θ f (t + passageTime x g) = heightLoc θ f t
        rw [hr _ hxd.le, hzero, add_zero, hbase]
    exact ((Set.Ioo_infinite hJpos).image hm.injective.injOn).mono himg

end BGW.StableTrees.ExcursionHeightJumpClasses
