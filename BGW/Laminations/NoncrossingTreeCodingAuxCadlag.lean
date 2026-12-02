/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.CadlagApproximation
import BGW.Laminations.CadlagApproximationAux
import BGW.Laminations.DecoratedFaces
import all BGW.Laminations.NoncrossingTreeCodingAux
import all BGW.Laminations.NoncrossingTreeCodingAuxConvergence2
import all BGW.Laminations.NoncrossingTreeCodingAuxJumpGrid

/-!
# Walk windows at the boundary of a jump face

Each running-minimum time of a jump face is bracketed by a barrier and a lower value
above and below an intermediate level. This gives the window for a short child fringe.
-/

open Set Filter Topology
open BGW BGW.Skorokhod BGW.Combinatorics.NonCrossingTree

namespace BGW.Laminations

noncomputable section

private theorem exists_faceBoundary_drop_window (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    {s r : unitInterval} (hs : 0 < pathJump Z s) (hr : r ∈ faceBoundary Z s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a c : unitInterval, s ≤ a ∧ a < c ∧ dist r a < ε ∧ dist r c < ε ∧ ∃ H : ℝ,
      Function.leftLim Z s < H ∧ Z c < H ∧ ∀ t ∈ Icc s a, H < Z t := by
  let v := jumpLabelPoint Z s 1
  have hsr : s ≤ r := hr.1
  have hrv : r ≤ v := hr.2.1
  have hfr := (isFirstReturn_iff Z hj).mp (isFirstReturn_jumpLabelPoint_one Z hZ1 hpos hs)
  have hs0 := pos_of_pathJump_pos Z hs
  have hs1 : s < 1 := hfr.1.trans_le le_top
  obtain ⟨z, hz, hZz⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore hs0 hs1 hs
  have hleft_pos := (hpos z hz.1 (hz.2.trans hs1)).trans hZz
  have hv1 : v < 1 := by
    by_contra! hn
    have heq : v = 1 := top_unique hn
    have hhit : Z v = Function.leftLim Z s := hfr.2.1
    rw [heq, hZ1] at hhit
    exact hleft_pos.ne hhit
  have hr1 : r < 1 := hrv.trans_lt hv1
  have hr0 : 0 < r := hs0.trans_le hsr
  have hpre : Function.leftLim Z s ≤ Z r := by
    rcases hsr.eq_or_lt with rfl | hsr
    · exact hj s
    · rcases hrv.eq_or_lt with heq | hrv'
      · exact (congrArg Z heq).trans hfr.2.1 |>.ge
      · exact (hfr.2.2 r ⟨hsr, hrv'⟩).le
  have hmin_r (x : unitInterval) (hx : x ∈ Icc s r) : Z r ≤ Z x :=
    hr.2.2.trans_le (cadlagWindowInf_le Z hx)
  obtain ⟨b, hrb, hb⟩ :=
    exists_Ico_subset_of_mem_nhds (Metric.ball_mem_nhds r hε) ⟨1, hr1⟩
  have hclose (u : unitInterval) (hu : u ∈ Ico r b) : dist r u < ε := by
    rw [dist_comm]
    exact hb hu
  rcases hsr.eq_or_lt with rfl | hsr'
  · obtain ⟨c, hc, hZc⟩ := exists_lt_value_of_dropsAfter Z hafter hs0 hrb hs
    obtain ⟨H, hH, hHs⟩ := exists_between (max_lt (sub_pos.mp hs) hZc)
    refine ⟨s, c, le_rfl, hc.1, by simpa using hε, hclose c ⟨hc.1.le, hc.2⟩,
      H, (le_max_left _ _).trans_lt hH, (le_max_right _ _).trans_lt hH, ?_⟩
    intro t ht
    rwa [le_antisymm ht.2 ht.1]
  · by_cases hstrict : ∀ x ∈ Ico s r, Z r < Z x
    · obtain ⟨a₀, ha₀, hnear⟩ :=
        exists_Ioc_subset_of_mem_nhds (Metric.ball_mem_nhds r hε) ⟨s, hsr'⟩
      obtain ⟨a, ha, har⟩ := exists_between (max_lt hsr' ha₀)
      have hsa := (le_max_left s a₀).trans_lt ha
      obtain ⟨m, hm, hZm⟩ := exists_eq_cadlagWindowInf Z hZ1 hpos hj hbefore
        (a := (s : ℝ)) (b := (a : ℝ)) ⟨s, le_rfl, hsa.le⟩
      obtain ⟨H, hH, hHm⟩ := exists_between (hstrict m ⟨hm.1, hm.2.trans_lt har⟩)
      refine ⟨a, r, hsa.le, har, ?_, by simpa using hε, H, hpre.trans_lt hH, hH, ?_⟩
      · rw [dist_comm]
        exact hnear ⟨(le_max_right s a₀).trans_lt ha, har.le⟩
      · intro t ht
        exact hHm.trans_le (hZm.trans_le (cadlagWindowInf_le Z ht))
    · push Not at hstrict
      obtain ⟨x, hx, hxval⟩ := hstrict
      have hxval' : Z x = Z r := le_antisymm hxval (hmin_r x ⟨hx.1, hx.2.le⟩)
      obtain ⟨u, hu, hZu⟩ := exists_lt_value_of_dropsAfter Z hafter hs0 hsr' hs
      have hZrs := (hmin_r u ⟨hu.1.le, hu.2.le⟩).trans_lt hZu
      have hsx : s < x := lt_of_le_of_ne hx.1 (by
        intro heq
        exact hZrs.ne (hxval'.symm.trans (congrArg Z heq.symm)))
      have hpre' : Function.leftLim Z s < Z r := by
        apply (hfr.2.2 x ⟨hsx, hx.2.trans_le hrv⟩).trans_eq hxval'
      have hdrop : ∃ c ∈ Ioo r b, Z c < Z r := by
        by_contra! hn
        obtain ⟨c, hrc, hcb⟩ := exists_between hrb
        have hc : ∀ t ∈ Icc s c, Z r ≤ Z t := by
          intro t ht
          by_cases htr : t ≤ r
          · exact hmin_r t ⟨ht.1, htr⟩
          · exact hn t ⟨lt_of_not_ge htr, ht.2.trans_lt hcb⟩
        have hInf : cadlagWindowInf Z s c = Z r := by
          apply le_antisymm (cadlagWindowInf_le Z (t := r) ⟨hsr, hrc.le⟩)
          exact le_cadlagWindowInf Z ⟨r, hsr, hrc.le⟩ hc
        exact hx.2.ne (hmin s c (hsr'.trans hrc) ⟨hsx, hx.2.trans hrc⟩
          (hxval'.trans hInf.symm) ⟨hsr', hrc⟩ hInf.symm)
      obtain ⟨c, hc, hZc⟩ := hdrop
      obtain ⟨H, hH, hHr⟩ := exists_between (max_lt hpre' hZc)
      exact ⟨r, c, hsr, hc.1, by simpa using hε, hclose c ⟨hc.1.le, hc.2⟩,
        H, (le_max_left _ _).trans_lt hH, (le_max_right _ _).trans_lt hH,
        fun t ht => hHr.trans_le (hmin_r t ht)⟩

/-- An outer jump starting just before a given jump has a lower left level that stays
strictly below the path until the given jump. -/
private theorem exists_outer_jump_before (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : Dense {t | pathJump Z t ≠ 0})
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) {a s : unitInterval} {L : ℝ}
    (has : a < s) (hs1 : s < 1) (hs : 0 < pathJump Z s)
    (hL : ∀ t ∈ Ioo a s, L < Z t) :
    ∃ p ∈ Ioo a s, 0 < pathJump Z p ∧ L ≤ Function.leftLim Z p ∧
      Function.leftLim Z p < Function.leftLim Z s ∧
      ∀ t ∈ Ioo p s, Function.leftLim Z p < Z t := by
  obtain ⟨z, hz, hzval⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore has hs1 hs
  have he := ((isCadlag Z).tendsto_nhdsLT_leftLim s).eventually (eventually_gt_nhds hzval)
  obtain ⟨b, hbs, hb⟩ := (nhdsLT_basis_of_exists_lt ⟨z, hz.2⟩).mem_iff.mp he
  obtain ⟨z', hz', hzval'⟩ :=
    exists_lt_leftLim_of_dropsBefore Z hbefore (max_lt hz.2 hbs) hs1 hs
  have hright := (isCadlag Z).isRightContinuous z' |>.eventually (eventually_lt_nhds hzval')
  obtain ⟨c, hzc, hc⟩ :=
    (nhdsGT_basis_of_exists_gt ⟨s, hz'.2⟩).mem_iff.mp hright
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hzc hz'.2)
  obtain ⟨w, hw, hwjump⟩ := (dense_iff_inter_open.mp hdense)
    (Ioo z' (min c s)) isOpen_Ioo ⟨x, hx, hx'⟩
  have hws : w < s := hw.2.trans_le (min_le_right _ _)
  have hbw : b < w := ((le_max_right z b).trans_lt hz'.1).trans hw.1
  have hzw : z < w := ((le_max_left z b).trans_lt hz'.1).trans hw.1
  have hwpos : 0 < pathJump Z w := lt_of_le_of_ne (sub_nonneg.mpr (hj w)) hwjump.symm
  have hZw := hc ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
  obtain ⟨y, hy, hZy⟩ := exists_lt_value_of_dropsAfter Z hafter
    (bot_le.trans_lt hzw) hws hwpos
  obtain ⟨m, hm, hZm⟩ := exists_eq_cadlagWindowInf Z hZ1 hpos hj hbefore
    (a := (w : ℝ)) (b := (s : ℝ)) ⟨w, le_rfl, hws.le⟩
  have hmin (t : unitInterval) (ht : t ∈ Icc w s) : Z m ≤ Z t :=
    hZm.trans_le (cadlagWindowInf_le Z ht)
  have hm_w : Z m < Z w := (hmin y ⟨hy.1.le, hy.2.le⟩).trans_lt hZy
  have hm_left : Z m < Function.leftLim Z s := hm_w.trans hZw
  have hm_s : Z m < Z s := hm_left.trans (sub_pos.mp hs)
  have hwm : w < m := lt_of_le_of_ne hm.1 (fun h => hm_w.ne (congrArg Z h).symm)
  have hms : m < s := lt_of_le_of_ne hm.2 (fun h => hm_s.ne (congrArg Z h))
  have hzm : Z z < Z m := hb ⟨hbw.trans_le hm.1, hms⟩
  have hlocal_m : IsLocalMin Z m := by
    filter_upwards [Ioo_mem_nhds hwm hms] with t ht
    exact hmin t (Ioo_subset_Icc_self ht)
  let S : Set unitInterval := {t | t ≤ m ∧ Z t < Z m}
  let p := sSup S
  have hSmem : z ∈ S := ⟨hzw.le.trans hm.1, hzm⟩
  have hzp : z ≤ p := le_csSup (OrderTop.bddAbove S) hSmem
  have hpw : p ≤ w := by
    refine csSup_le ⟨z, hSmem⟩ fun t ht => ?_
    by_contra! hwt
    exact (hmin t ⟨hwt.le, ht.1.trans hms.le⟩).not_gt ht.2
  have hap : a < p := hz.1.trans_le hzp
  have hps : p < s := hpw.trans_lt hws
  have hp := hlocal m (bot_le.trans_lt (hzw.trans hwm)) (hms.trans hs1) hlocal_m
  change 0 < pathJump Z p ∧ Function.leftLim Z p < Z m at hp
  have hlower : L ≤ Function.leftLim Z p := by
    let _ := nhdsLT_neBot_of_exists_lt ⟨a, hap⟩
    apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim p)
    filter_upwards [Ioo_mem_nhdsLT hap] with t ht
    exact (hL t ⟨ht.1, ht.2.trans hps⟩).le
  refine ⟨p, ⟨hap, hps⟩, hp.1, hlower, hp.2.trans hm_left, ?_⟩
  intro t ht
  apply hp.2.trans_le
  by_cases htm : t ≤ m
  · by_contra! hlt
    exact ht.1.not_ge (le_csSup (OrderTop.bddAbove S) ⟨htm, hlt⟩)
  · exact hmin t ⟨hm.1.trans (le_of_not_ge htm), ht.2.le⟩


/-- A positive-jump return is in the closure of the decorated fan chords. An outer jump
can be chosen with both endpoints close to the return chord, and the middle barrier keeps
its special vertex in one of the endpoint windows. -/
private theorem positive_return_mem_closure_faceFan (Z : D 1 ℝ)
    (ℓ : unitInterval → unitInterval)
    (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) {s t : unitInterval}
    (hs : 0 < pathJump Z s) (hfr : IsFirstReturn Z s t) :
    (s, t) ∈ closure (faceFanRelation Z ℓ) := by
  obtain ⟨hst, ht, hbar⟩ := (isFirstReturn_iff Z hj).mp hfr
  have hs0 := pos_of_pathJump_pos Z hs
  have hs1 := hst.trans_le (show t ≤ 1 from le_top)
  have ht1 : t < 1 := by
    by_contra! hn
    have heq : t = 1 := top_unique hn
    obtain ⟨z, hz, hzval⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore hs0 hs1 hs
    rw [heq, hZ1] at ht
    exact ((hpos z hz.1 (hz.2.trans hs1)).trans hzval).ne ht
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨mid, hsm, hmt⟩ := exists_between hst
  obtain ⟨b₀, hsb₀, hb₀⟩ :=
    exists_Ico_subset_of_mem_nhds (Metric.ball_mem_nhds s hε) ⟨mid, hsm⟩
  obtain ⟨b, hsb, hb⟩ := exists_between (lt_min hsm hsb₀)
  obtain ⟨c₀, hc₀t, hc₀⟩ :=
    exists_Ioc_subset_of_mem_nhds (Metric.ball_mem_nhds t hε) ⟨mid, hmt⟩
  obtain ⟨c, hc, hct⟩ := exists_between (max_lt hmt hc₀t)
  have hbc : b ≤ c := ((hb.trans_le (min_le_left _ _)).trans
    ((le_max_left mid c₀).trans_lt hc)).le
  obtain ⟨m, hm, hZm⟩ := exists_eq_cadlagWindowInf Z hZ1 hpos hj hbefore
    (a := (b : ℝ)) (b := (c : ℝ)) ⟨b, le_rfl, hbc⟩
  let M := cadlagWindowInf Z b c
  have hM : Function.leftLim Z s < M :=
    (hbar m ⟨hsb.trans_le hm.1, hm.2.trans_lt hct⟩).trans_eq hZm
  obtain ⟨d₀, htd₀, hd₀⟩ :=
    exists_Ico_subset_of_mem_nhds (Metric.ball_mem_nhds t hε) ⟨1, ht1⟩
  obtain ⟨d, hd, hZd⟩ := exists_lt_value_after_jump_return Z hbefore hlocal hst htd₀ hs ht
    (fun x hx => ht.trans_le (hbar x hx).le)
  have hdLeft : Z d < Function.leftLim Z s := hZd.trans_eq ht
  obtain ⟨L, hZdL, hL⟩ := exists_between hdLeft
  have hband := ((isCadlag Z).tendsto_nhdsLT_leftLim s).eventually
    ((eventually_gt_nhds hL).and (eventually_lt_nhds hM))
  obtain ⟨a₁, ha₁s, ha₁⟩ := (nhdsLT_basis_of_exists_lt ⟨0, hs0⟩).mem_iff.mp hband
  obtain ⟨a₀, ha₀s, ha₀⟩ :=
    exists_Ioc_subset_of_mem_nhds (Metric.ball_mem_nhds s hε) ⟨0, hs0⟩
  let a := max a₀ a₁
  have has : a < s := max_lt ha₀s ha₁s
  obtain ⟨p, hp, hpj, hpL, hpLeft, hpBar⟩ :=
    exists_outer_jump_before Z hZ1 hpos hj hdense hafter hbefore hlocal has hs1 hs
      (fun x hx => (ha₁ ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩).1)
  have hpHigh : Z p < M :=
    (ha₁ ⟨(le_max_right _ _).trans_lt hp.1, hp.2⟩).2
  let v := jumpLabelPoint Z p 1
  have hv : t ≤ v := by
    apply le_sInf
    intro x hx
    change p ≤ x ∧ Z x ≤ Z p - (Z p - Function.leftLim Z p) * (1 : ℝ) at hx
    have hxL : Z x ≤ Function.leftLim Z p := by linarith [hx.2]
    by_contra! hxt
    rcases hx.1.eq_or_lt with heq | hpx
    · subst x
      exact (sub_pos.mp hpj).not_ge hxL
    · by_cases hxs : x < s
      · exact (hpBar x ⟨hpx, hxs⟩).not_ge hxL
      · have hxs' := le_of_not_gt hxs
        rcases hxs'.eq_or_lt with heq | hsx
        · have hsL : Z s ≤ Function.leftLim Z p := by rwa [heq]
          exact (hpLeft.trans_le (hj s)).not_ge hsL
        · exact (hpLeft.trans (hbar x ⟨hsx, hxt⟩)).not_ge hxL
  have hvd : v ≤ d := by
    apply sInf_le
    refine ⟨hp.2.le.trans (hst.le.trans hd.1.le), ?_⟩
    have h := hZdL.le.trans hpL
    change Z d ≤ Z p - (Z p - Function.leftLim Z p) * (1 : ℝ)
    linarith
  let u := jumpLabelPoint Z p (ℓ p)
  have hpu : p ≤ u := le_jumpLabelPoint Z p (ℓ p)
  have huv : u ≤ v := monotone_jumpLabelPoint Z (hj p) (ℓ p).2.2
  have huM : Z u < M := by
    have hh := jumpLabelPoint_hit Z hZ1 hpos hj p (ℓ p)
    change Z u = Z p - (Z p - Function.leftLim Z p) * (ℓ p : ℝ) at hh
    have hnon := mul_nonneg (sub_nonneg.mpr (hj p)) (ℓ p).2.1
    linarith
  have hgap : u < b ∨ c < u := by
    by_contra! h
    exact huM.not_ge (cadlagWindowInf_le Z (t := u) h)
  have hleft (x : unitInterval) (h : x ∈ Ioo a b) : dist (s : unitInterval) x < ε := by
    rw [dist_comm]
    by_cases hxs : x ≤ s
    · exact ha₀ ⟨(le_max_left _ _).trans_lt h.1, hxs⟩
    · exact hb₀ ⟨le_of_not_ge hxs, h.2.trans (hb.trans_le (min_le_right _ _))⟩
  have hright (x : unitInterval) (h : x ∈ Ioo c d₀) : dist (t : unitInterval) x < ε := by
    rw [dist_comm]
    by_cases hxt : x ≤ t
    · exact hc₀ ⟨((le_max_right mid c₀).trans_lt hc).trans h.1, hxt⟩
    · exact hd₀ ⟨le_of_not_ge hxt, h.2⟩
  have hpFan := mem_faceFanRelation_of_mem_faceBoundary Z ℓ hpj (left_mem_faceBoundary Z p)
  have hvFan := mem_faceFanRelation_of_mem_faceBoundary Z ℓ hpj
    (jumpLabelPoint_mem_faceBoundary Z hZ1 hpos hj p 1)
  rcases hgap with hub | hcu
  · exact ⟨(u, v), hvFan, max_lt (hleft u ⟨hp.1.trans_le hpu, hub⟩)
      (hright v ⟨hct.trans_le hv, hvd.trans_lt hd.2⟩)⟩
  · exact ⟨(p, u), (faceFanRelation_symm Z ℓ).mp hpFan,
      max_lt (hleft p ⟨hp.1, hp.2.trans hsb⟩)
        (hright u ⟨hcu, (huv.trans hvd).trans_lt hd.2⟩)⟩


private theorem cadlag_matched_parent_clock (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k) (θ : (k : ℕ) → NoncrossingTree (q k))
    (B : ℕ → ℝ) (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop (𝓝 Z))
    (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    (σ : ℕ → TimeChange 1)
    (hσ : JumpAligned (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) Z σ)
    (u : unitInterval) (hu : 0 < pathJump Z u) (hu1 : u < 1)
    (hlabel : ¬ IsLocalMin Z (jumpLabelPoint Z u (ℓ u)))
    (hleft : ∀ (i : (k : ℕ) → Fin (q k)) (c : ℝ), 0 < c →
      Tendsto (fun k => ((i k).1 : ℝ) / q k) atTop (𝓝 (u : ℝ)) →
      Tendsto (fun k => (childCount (hq k) (θ k) (i k) : ℝ) / B k) atTop (𝓝 c) →
      Tendsto (fun k => (leftCount (hq k) (θ k) (i k) : ℝ) /
        childCount (hq k) (θ k) (i k)) atTop (𝓝 (ℓ u : ℝ))) :
    ∃ i : (k : ℕ) → Fin (q k), Tendsto q atTop atTop ∧ Tendsto B atTop atTop ∧
      (∀ᶠ k in atTop, walkVertexTime (i k) = σ k u) ∧
      Tendsto (fun k =>
        clockTime (vertexClock (hq k) (noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k))
          (i k))) atTop (𝓝 (jumpLabelPoint Z u (ℓ u))) := by
  classical
  let t := fun k => shape (hq k) (θ k)
  let w := fun k => stepPath (t k).increments (B k)
  have hs : ∀ k, (t k).size = q k := fun k => size_shape (hq k) (θ k)
  have hpoint := (finite_jump_matching hσ {u} (by simpa using hu.ne')).2.1 u (by simp)
  have he : ∀ᶠ k in atTop, ∃ j : Fin (q k), walkVertexTime j = σ k u := by
    filter_upwards [hpoint.2.2.2.eventually (Ioi_mem_nhds hu)] with k hk
    exact exists_walkVertexTime_of_jump ((t k).length_increments.trans (hs k)) (hq k) hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let i (k : ℕ) : Fin (q k) :=
    if hk : N ≤ k then (hN k hk).choose else ⟨0, hq k⟩
  have hi : ∀ᶠ k in atTop, walkVertexTime (i k) = σ k u := by
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa only [i, dite_eq_left hk] using (hN k hk).choose_spec
  have hBtop := tendsto_norming_atTop_of_walk_endpoints hq θ B hB Z hwalk hZ1
  have hInvB : Tendsto (fun k => (1 : ℝ) / B k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
  let C := pathJump Z u
  let degree (k : ℕ) := childCount (hq k) (θ k) (i k)
  have hratio : Tendsto (fun k => (degree k : ℝ) / B k) atTop (𝓝 C) := by
    have h := hpoint.2.2.2.add hInvB
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [hi] with k hk
    rw [← hk, stepPath_jump_at_walkVertexTime (t k) (hs k), sub_div, sub_add_cancel]
    rfl
  have hqtop : Tendsto q atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hBtop.eventually_ge_atTop ((M : ℝ) / (C / 2)),
      hratio.eventually (Ioi_mem_nhds (half_lt_self hu))] with k hBk hk
    have hM : (M : ℝ) ≤ B k * (C / 2) := by
      simpa only [mul_comm] using (div_le_iff₀ (half_pos hu)).mp hBk
    have hdeg : B k * (C / 2) < (degree k : ℝ) := by
      simpa only [mul_comm] using (lt_div_iff₀ (hB k)).mp hk
    have hbnd := degrees_getD_le_size (t k) (i k).1
    rw [hs k] at hbnd
    exact_mod_cast hM.trans (hdeg.le.trans (by exact_mod_cast hbnd : (degree k : ℝ) ≤ q k))
  have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hqtop
  have hInvQ : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
  have htim : Tendsto (fun k => walkVertexTime (i k)) atTop (𝓝 u) :=
    hpoint.1.congr' (hi.mono fun _ h => h.symm)
  have hid : Tendsto (fun k => ((i k).1 : ℝ) / q k) atTop (𝓝 (u : ℝ)) := by
    have h := (tendsto_subtype_rng.mp htim).sub hInvQ
    simp only [sub_zero] at h
    apply h.congr
    intro k
    change (((i k).1 : ℝ) + 1) / q k - 1 / q k = _
    rw [add_div, add_sub_cancel_right]
  refine ⟨i, hqtop, hBtop, hi, tendsto_subtype_rng.mpr ?_⟩
  simpa only [coe_clockTime] using
    (tendsto_vertexClock_div_jumpLabelPoint Z ℓ hq θ B hB hheight hwalk u
      (pos_of_pathJump_pos Z hu) hu1 i C hu hid hratio (hleft i C hu hid hratio)
      hlabel hZ1 hpos hj hafter hbefore).2.2


/-- The walk barrier and the lower point of a face window select a short child fringe. -/
private theorem eventually_child_clock_of_face_window (Z : D 1 ℝ)
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k) (hqtop : Tendsto q atTop atTop)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ)
    (hB : ∀ k, 0 < B k) (hBtop : Tendsto B atTop atTop)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (σ : ℕ → TimeChange 1)
    (hσ : JumpAligned (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) Z σ)
    (i : (k : ℕ) → Fin (q k)) {u r a c : unitInterval}
    (hi : ∀ᶠ k in atTop, walkVertexTime (i k) = σ k u)
    (hu : 0 < pathJump Z u)
    (hZ1 : Z 1 = 0) (hpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hj : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {ε H : ℝ} (hε : 0 < ε)
    (hua : u ≤ a) (hac : a < c) (hra : dist r a < ε / 2) (hrc : dist r c < ε / 2)
    (hH : Function.leftLim Z u < H) (hc : Z c < H)
    (hbarrier : ∀ t ∈ Icc u a, H < Z t) :
    ∀ᶠ k in atTop, ∃ j : {j : Fin (q k) // j.1 ≠ 0},
      let D := noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k)
      parentIndex D j = i k ∧ dist r (clockTime (vertexClock (hq k) D j.1)) < ε := by
  obtain ⟨m, hm, hZm⟩ := exists_eq_cadlagWindowInf Z hZ1 hpos hj hbefore
    (a := (u : ℝ)) (b := (a : ℝ)) ⟨u, le_rfl, hua⟩
  let η := min (ε / 16) (min (((c : ℝ) - a) / 8)
    (min ((H - max (Function.leftLim Z u) (Z c)) / 4) ((Z m - H) / 4)))
  have hη : 0 < η := lt_min (by positivity) (lt_min
    (div_pos (sub_pos.mpr (show (a : ℝ) < c from hac)) (by norm_num))
    (lt_min (div_pos (sub_pos.mpr (max_lt hH hc)) (by norm_num))
      (div_pos (sub_pos.mpr (hbarrier m hm)) (by norm_num))))
  have hηε : η ≤ ε / 16 := min_le_left _ _
  have hηac : η ≤ ((c : ℝ) - a) / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hηlo : η ≤ (H - max (Function.leftLim Z u) (Z c)) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηhi : η ≤ (Z m - H) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hqtop
  have hmesh : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
  have hInvB : Tendsto (fun k => (1 : ℝ) / B k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
  have hpoint := (finite_jump_matching hσ {u} (by simpa using hu.ne')).2.1 u (by simp)
  filter_upwards [hi, eventually_jumpAligned_close hσ hη,
    Metric.tendsto_nhds.mp hpoint.2.2.1 η hη, hInvB.eventually (Iio_mem_nhds hη),
    hmesh.eventually (Iio_mem_nhds hη), hheight.eventually (Iio_mem_nhds hη)]
    with k hki hclose hpre hBk hmk hhk
  let n := q k
  let D := noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k)
  let w := stepPath D.1.1.increments (B k)
  let p := i k
  let F := treeGridIndex n
  let W := D.1.1.lukasiewicz
  let R (j : ℕ) : ℝ := (W j : ℝ) / B k
  let e := F (σ k a)
  let d := F (σ k c)
  let K : ℤ := ⌊H * B k⌋
  have hn : (0 : ℝ) < n := by exact_mod_cast hq k
  have hlen : D.1.1.increments.length = n := D.1.1.length_increments.trans D.1.2
  have hp : F (σ k u) = p.1 + 1 := by
    rw [← hki]
    change ⌊(n : ℝ) * (((p.1 : ℝ) + 1) / n)⌋₊ = p.1 + 1
    rw [mul_div_cancel₀ _ hn.ne', ← Nat.cast_succ, Nat.floor_natCast]
  have hpe : p.1 < e := by
    have he := treeGridIndex_mono n ((σ k).monotone hua)
    change F (σ k u) ≤ e at he
    rw [hp] at he
    omega
  have hFn := treeGridIndex_div_bounds (hq k)
  have hd : d ≤ n := treeGridIndex_le n _
  have he_d : e + 1 < d := by
    have ha' := abs_lt.mp (hclose a).1
    have hc' := abs_lt.mp (hclose c).1
    have hh := (hFn (σ k a)).1
    have hD := (hFn (σ k c)).2
    change (e : ℝ) / n ≤ (σ k a : ℝ) at hh
    change (σ k c : ℝ) < (d : ℝ) / n + 1 / n at hD
    have hgap : (e : ℝ) / n + 1 / n < (d : ℝ) / n := by
      linarith [ha'.2, hc'.1]
    rw [← add_div] at hgap
    exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp hgap
  have hwgrid (t : unitInterval) : w t = R (F t) := by
    change ((D.1.1.increments.take
      ⌊(D.1.1.increments.length : ℝ) * (t : ℝ)⌋₊).sum : ℝ) /
      B k = _
    rw [hlen]
    rfl
  have hpreK : W p.1 ≤ K := by
    rw [Real.dist_eq] at hpre
    change |Function.leftLim w (σ k u) - Function.leftLim Z u| < η at hpre
    rw [← hki, leftLim_stepPath_at_walkVertexTime D.1.1 D.1.2] at hpre
    change |R p.1 - Function.leftLim Z u| < η at hpre
    have hsmall : R p.1 ≤ H := by
      linarith [(abs_lt.mp hpre).2, le_max_left (Function.leftLim Z u) (Z c)]
    exact Int.le_floor.mpr ((div_le_iff₀ (hB k)).mp hsmall)
  have hhigh (j : ℕ) (hpj : p.1 < j) (hje : j ≤ e) : K < W j := by
    obtain ⟨t, ht, hEq⟩ := exists_time_of_treeGridIndex (hq k) ((σ k).monotone hua)
      (show F (σ k u) ≤ j by rw [hp]; exact Nat.succ_le_of_lt hpj) hje
    change F t = j at hEq
    let v := (σ k).symm t
    have hu' : u ≤ v := ((σ k).le_symm_apply).mpr ht.1
    have ha' : v ≤ a := ((σ k).symm_apply_le).mpr ht.2
    have hvt := (abs_lt.mp (hclose v).2).1
    change -η < w (σ k v) - Z v at hvt
    rw [show σ k v = t from (σ k).apply_symm_apply t, hwgrid, hEq] at hvt
    have hmin : Z m ≤ Z v := hZm.trans_le (cadlagWindowInf_le Z ⟨hu', ha'⟩)
    have hh : H < R j := by linarith only [hη, hηhi, hvt, hmin]
    exact_mod_cast (Int.floor_le (H * B k)).trans_lt ((lt_div_iff₀ (hB k)).mp hh)
  have hdrop : W d + 1 ≤ K := by
    have hh := (abs_lt.mp (hclose c).2).2
    change w (σ k c) - Z c < η at hh
    rw [hwgrid] at hh
    change R d - Z c < η at hh
    have hb : (1 : ℝ) / B k < η := hBk
    apply Int.le_floor.mpr
    push_cast
    apply (div_le_iff₀ (hB k)).mp
    rw [add_div]
    change R d + 1 / B k ≤ H
    linarith [le_max_right (Function.leftLim Z u) (Z c)]
  have hdpos : 0 < d := by omega
  have hletter : d - 1 < D.1.1.increments.length := by rw [hlen]; omega
  have hsum := List.sum_take_succ D.1.1.increments (d - 1) hletter
  rw [Nat.sub_add_cancel hdpos] at hsum
  change W d = W (d - 1) + _ at hsum
  have hge := PlaneTree.neg_one_le_increment D.1.1 (List.getElem_mem hletter)
  have hbeforeDrop : W (d - 1) ≤ K := by omega
  obtain ⟨j, hje, hjd, hparent, hdesc⟩ := exists_child_fringe_of_walk_drop D p
    hpe (show e < d - 1 by omega) (show d - 1 < d by omega) hd hpreK hhigh
    hbeforeDrop (show W d < K by omega)
  refine ⟨j, hparent, ?_⟩
  let x := vertexClock (hq k) D j.1
  have hx := vertexClock_mem_Icc_leftSubtreeSize (hq k) D j.1
  change _ ≤ x.1 ∧ x.1 ≤ _ at hx
  obtain ⟨T, hT⟩ := (PlaneTree.mem_vertices_iff D.1.1 _).mp
    (List.mem_of_getElem? (dfsAddress_lookup D j.1))
  have hL := cornerHit_le_fringeEnd D j.1 hT
  have hDesc : descendantCount D j.1 = T.size - 1 := by
    simp only [descendantCount, hT, Option.getD_some]
  rw [hDesc] at hdesc
  have hTpos := PlaneTree.size_pos T
  have hlower : e ≤ x.1 + D.1.1.treeHeight := by omega
  have hupper : x.1 ≤ d := by omega
  have hheight' : (D.1.1.treeHeight : ℝ) / n < η := hhk
  have hmesh' : (1 : ℝ) / n < η := hmk
  have hlow : (e : ℝ) / n ≤ (x.1 : ℝ) / n + (D.1.1.treeHeight : ℝ) / n := by
    rw [← add_div]
    exact (div_le_div_iff_of_pos_right hn).2 (by exact_mod_cast hlower)
  have hup : (x.1 : ℝ) / n ≤ (d : ℝ) / n :=
    (div_le_div_iff_of_pos_right hn).2 (by exact_mod_cast hupper)
  have ha' := abs_lt.mp (hclose a).1
  have hc' := abs_lt.mp (hclose c).1
  have hFmin := (hFn (σ k a)).2
  have hFmax := (hFn (σ k c)).1
  rw [Subtype.dist_eq, Real.dist_eq] at hra hrc ⊢
  rw [coe_clockTime]
  change |(r : ℝ) - (x.1 : ℝ) / n| < ε
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hrc).1, hc'.2],
    by linarith [(abs_lt.mp hra).2, ha'.1]⟩


end

end BGW.Laminations
