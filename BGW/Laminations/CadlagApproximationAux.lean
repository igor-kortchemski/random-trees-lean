/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Cadlag

/-!
# Analytic helpers for càdlàg approximation

Window infimum and first-return estimates for càdlàg excursions with nonnegative jumps.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations

/-- A càdlàg path is continuous at a time where its left limit equals its value. -/
theorem continuousAt_of_cadlag_leftLim_eq (Z : D 1 ℝ) (t : unitInterval)
    (ht : Function.leftLim Z t = Z t) : ContinuousAt Z t := by
  rw [ContinuousAt, ← nhdsLT_sup_nhdsGE t, tendsto_sup]
  constructor
  · rw [← ht]
    exact (isCadlag Z).tendsto_nhdsLT_leftLim t
  · rw [← nhdsGT_sup_nhdsWithin_singleton t, tendsto_sup]
    exact ⟨(isCadlag Z).isRightContinuous t,
      by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z t⟩

/-- A positive excursion with nonnegative jumps has no jump at its terminal time. -/
theorem cadlag_leftLim_one_eq (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) : Function.leftLim Z 1 = Z 1 := by
  let _ := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one (α := unitInterval)⟩
  have hnonneg : 0 ≤ Function.leftLim Z 1 := by
    apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim 1)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := unitInterval))] with t ht
    exact (hZpos t ht.1 ht.2).le
  exact le_antisymm (hjump 1) (by rwa [hZ1])

/-- A positive jump cannot occur at time zero, with the left-limit convention on the interval. -/
theorem pos_of_pathJump_pos (Z : D 1 ℝ) {s : unitInterval} (hs : 0 < Z s - Function.leftLim Z s) :
    0 < s := by
  by_contra! h
  have heq : s = 0 := bot_unique h
  subst s
  rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot, sub_self] at hs
  exact (lt_irrefl _) hs

private theorem lastLower_eq (Z : D 1 ℝ) {s r : unitInterval} {q : ℝ}
    (hs0 : 0 < s)
    (hupper : ∀ x ≤ r, Z x < q → x ≤ s)
    (hlower : ∀ a < s, ∃ x, a < x ∧ x ≤ r ∧ Z x < q) :
    sSup {x : unitInterval | x ≤ r ∧ Z x < q} = s := by
  have hne : {x : unitInterval | x ≤ r ∧ Z x < q}.Nonempty := by
    obtain ⟨x, _, hxr, hx⟩ := hlower 0 hs0
    exact ⟨x, hxr, hx⟩
  apply le_antisymm (csSup_le hne fun x hx => hupper x hx.1 hx.2)
  by_contra! h
  obtain ⟨x, hx, hxr, hZx⟩ := hlower _ h
  exact hx.not_ge (le_csSup (OrderTop.bddAbove _) ⟨hxr, hZx⟩)

/-- The last time below a return level before its terminal point is the jump starting the return. -/
private theorem lastLower_eq_of_jump_return (Z : D 1 ℝ)
    (hbefore : DropsBeforePositiveJump Z) {s t : unitInterval}
    (hst : s < t) (hs : 0 < Z s - Function.leftLim Z s) {q : ℝ}
    (hq : q = Function.leftLim Z s)
    (hbound : ∀ x ∈ Ioo s t, q ≤ Z x)
    (ht : Z t = q) :
    sSup {x : unitInterval | x ≤ t ∧ Z x < q} = s := by
  apply lastLower_eq Z (pos_of_pathJump_pos Z hs)
  · intro x hxt hx
    by_contra! hsx
    rcases hxt.lt_or_eq with hxt | rfl
    · exact (hbound x ⟨hsx, hxt⟩).not_gt hx
    · exact ht.not_lt hx
  · intro a ha
    obtain ⟨x, hx, hZx⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore ha
      (hst.trans_le le_top) hs
    exact ⟨x, hx.1, hx.2.le.trans hst.le, hq.symm ▸ hZx⟩

/-- At the end of a jump chord, every open interval to the right contains a lower value. -/
theorem exists_lt_value_after_jump_return (Z : D 1 ℝ)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    {s t b : unitInterval} (hst : s < t) (htb : t < b)
    (hs : 0 < Z s - Function.leftLim Z s) (ht : Z t = Function.leftLim Z s)
    (hbound : ∀ x ∈ Ioo s t, Z t ≤ Z x) :
    ∃ r ∈ Ioo t b, Z r < Z t := by
  by_contra! h
  have hm : IsLocalMin Z t := by
    filter_upwards [Ioo_mem_nhds hst htb] with x hx
    rcases lt_trichotomy x t with hxt | rfl | htx
    · exact hbound x ⟨hx.1, hxt⟩
    · exact le_rfl
    · exact h x ⟨htx, hx.2⟩
  have hl := hlocal t (bot_le.trans_lt hst) (htb.trans_le le_top) hm
  dsimp only at hl
  rw [lastLower_eq_of_jump_return Z hbefore hst hs ht hbound rfl, ← ht] at hl
  exact (lt_irrefl _) hl.2

/-- A limiting successor interval at its initial left level has no interior returns.
H3 handles an initial jump. At a continuous start, either H4 excludes an interior return,
or a left window gives two interior minimizers in violation of H1. -/
theorem firstReturn_of_leftLevel_le (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    {s t : unitInterval} (hst : s < t) (ht : Z t = Function.leftLim Z s)
    (hbound : ∀ x ∈ Ioo s t, Z t ≤ Z x) : IsFirstReturn Z s t := by
  apply (isFirstReturn_iff Z hjump).mpr
  refine ⟨hst, ht, fun r hr => ?_⟩
  rw [← ht]
  by_contra! h
  have heq := le_antisymm h (hbound r hr)
  have hm : IsLocalMin Z r := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact heq.trans_le (hbound x hx)
  by_cases hs : s = 0
  · subst s
    rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot, hZ0] at ht
    exact (hZpos r hr.1 (hr.2.trans_le le_top)).ne' (heq.trans ht)
  have hs0 : 0 < s := bot_lt_iff_ne_bot.mpr hs
  have hl := hlocal r (hs0.trans hr.1) (hr.2.trans_le le_top) hm
  dsimp only at hl
  by_cases hnear : ∀ a < s, ∃ x ∈ Ioo a s, Z x < Z t
  · have hup := lastLower_eq Z hs0 (r := r) (q := Z r) (by
      intro x hxr hx
      by_contra! hsx
      rcases hxr.lt_or_eq with hxr | rfl
      · exact (hbound x ⟨hsx, hxr.trans hr.2⟩).not_gt (heq ▸ hx)
      · exact (lt_irrefl _) hx) (by
      intro a ha
      obtain ⟨x, hx, hZx⟩ := hnear a ha
      exact ⟨x, hx.1, hx.2.le.trans hr.1.le, heq.symm ▸ hZx⟩)
    rw [hup, heq, ht] at hl
    exact (lt_irrefl _) hl.2
  push Not at hnear
  obtain ⟨a, ha, hleft⟩ := hnear
  have hsEq : Function.leftLim Z s = Z s := by
    apply le_antisymm (hjump s)
    by_contra! hsJump
    obtain ⟨x, hx, hZx⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore ha
      (hst.trans_le le_top) (sub_pos.mpr hsJump)
    exact (hleft x hx).not_gt (ht.symm ▸ hZx)
  obtain ⟨b, hb, hbs⟩ := exists_between ha
  have hinf : cadlagWindowInf Z b t = Z t := by
    refine le_antisymm (cadlagWindowInf_le Z (t := t) ⟨(hbs.trans hst).le, le_rfl⟩) ?_
    apply le_cadlagWindowInf Z ⟨t, (hbs.trans hst).le, le_rfl⟩
    intro x hx
    rcases lt_trichotomy x s with hxs | rfl | hsx
    · exact hleft x ⟨hb.trans_le hx.1, hxs⟩
    · rw [ht, hsEq]
    · rcases (show x ≤ t from hx.2).lt_or_eq with hxt | rfl
      · exact hbound x ⟨hsx, hxt⟩
      · exact le_rfl
  apply hr.1.ne
  apply hmin b t (hbs.trans hst) ⟨hbs, hst⟩ (by rw [hinf, ht, hsEq])
    ⟨hbs.trans hr.1, hr.2⟩ (heq.trans hinf.symm)

private theorem exists_firstReturn_of_barrier (Z : D 1 ℝ)
    {a b c : unitInterval} (hab : a < b) (hbc : b ≤ c)
    (hbarrier : ∀ r ∈ Ioo a b, Function.leftLim Z a < Z r)
    (hc : Z c ≤ Function.leftLim Z a) :
    ∃ d ∈ Icc b c, IsFirstReturn Z a d := by
  let S : Set ℝ := Subtype.val '' {r : unitInterval | a < r ∧ Z r ≤ Function.leftLim Z a}
  have hcmem : (c : ℝ) ∈ S := ⟨c, ⟨hab.trans_le hbc, hc⟩, rfl⟩
  have hblow : ∀ x ∈ S, (b : ℝ) ≤ x := by
    rintro x ⟨r, hr, rfl⟩
    by_contra! h
    exact (hbarrier r ⟨hr.1, h⟩).not_ge hr.2
  have hlow := le_csInf ⟨(c : ℝ), hcmem⟩ hblow
  have hhigh := csInf_le ⟨(b : ℝ), hblow⟩ hcmem
  let d : unitInterval := ⟨sInf S, b.property.1.trans hlow, hhigh.trans c.property.2⟩
  exact ⟨d, ⟨hlow, hhigh⟩, ⟨hab.trans_le hlow, rfl⟩⟩

private theorem exists_jump_in_Ioo (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hdense : Dense {s | Z s - Function.leftLim Z s ≠ 0}) {a b : unitInterval} (hab : a < b) :
    ∃ w ∈ Ioo a b, 0 < Z w - Function.leftLim Z w := by
  obtain ⟨u, hau, hub⟩ := exists_between hab
  obtain ⟨w, hw, hne⟩ := (dense_iff_inter_open.mp hdense) (Ioo a b) isOpen_Ioo ⟨u, hau, hub⟩
  exact ⟨w, hw, lt_of_le_of_ne (sub_nonneg.mpr (hjump w)) hne.symm⟩

/-- A continuous-start first return is approximated by a jump-start first return.
Both endpoints of the minimizing window exceed its minimum, so H4 applies in its interior. -/
theorem exists_jump_return_near (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hdense : Dense {s | Z s - Function.leftLim Z s ≠ 0}) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    {s a b t : unitInterval} (hsa : s < a) (hab : a ≤ b) (hbt : b < t)
    (hs : Function.leftLim Z s = Z s) (hfr : IsFirstReturn Z s t) :
    ∃ p ∈ Ioo s a, ∃ q ∈ Icc b t, 0 < Z p - Function.leftLim Z p ∧ IsFirstReturn Z p q := by
  obtain ⟨hst, ht, hopen⟩ := (isFirstReturn_iff Z hjump).mp hfr
  rw [hs] at ht hopen
  let M := cadlagWindowInf Z a b
  have hM : Z s < M := by
    obtain ⟨r, hr, heq⟩ := exists_eq_cadlagWindowInf Z hZ1 hZpos hjump hbefore
      (a := (a : ℝ)) (b := (b : ℝ)) ⟨a, le_rfl, hab⟩
    change Z s < cadlagWindowInf Z a b
    rw [← heq]
    exact hopen r ⟨hsa.trans_le hr.1, hr.2.trans_lt hbt⟩
  have hnear := (isCadlag Z).isRightContinuous s |>.eventually (eventually_lt_nhds hM)
  obtain ⟨c, hsc, hc⟩ :=
    (nhdsGT_basis_of_exists_gt ⟨a, hsa⟩).mem_iff.mp hnear
  obtain ⟨w, hw, hjw⟩ := exists_jump_in_Ioo Z hjump hdense (lt_min hsa hsc)
  have hwa : w < a := hw.2.trans_le (min_le_left _ _)
  have hZw : Z w < M := hc ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩
  obtain ⟨v, hv, hZv⟩ := exists_lt_value_of_dropsAfter Z hafter
    (bot_le.trans_lt hw.1) hwa hjw
  obtain ⟨u, hu, hZu⟩ := exists_eq_cadlagWindowInf Z hZ1 hZpos hjump hbefore
    (a := (w : ℝ)) (b := (a : ℝ)) ⟨w, le_rfl, hwa.le⟩
  have hminU : ∀ r ∈ Icc w a, Z u ≤ Z r := fun r hr =>
    hZu.trans_le (cadlagWindowInf_le Z hr)
  have hZuw := (hminU v ⟨hv.1.le, hv.2.le⟩).trans_lt hZv
  have hZua : Z u < Z a := hZuw.trans (hZw.trans_le (cadlagWindowInf_le Z ⟨le_rfl, hab⟩))
  have hwu : w < u := lt_of_le_of_ne hu.1 (fun h => hZuw.ne (congrArg Z h).symm)
  have hua : u < a := lt_of_le_of_ne hu.2 (fun h => hZua.ne (congrArg Z h))
  have hlocalU : IsLocalMin Z u := by
    filter_upwards [Ioo_mem_nhds hwu hua] with r hr
    exact hminU r ⟨hr.1.le, hr.2.le⟩
  let S : Set unitInterval := {r | r ≤ u ∧ Z r < Z u}
  let p := sSup S
  have hZsu := hopen u ⟨hw.1.trans hwu, (hua.trans_le hab).trans hbt⟩
  have hSne : S.Nonempty := ⟨s, (hw.1.trans hwu).le, hZsu⟩
  have hpw : p ≤ w := csSup_le hSne fun r hr => by
    by_contra! hwr
    exact (hminU r ⟨hwr.le, hr.1.trans hua.le⟩).not_gt hr.2
  have hsp : s < p := by
    have hh := (isCadlag Z).isRightContinuous s |>.eventually (eventually_lt_nhds hZsu)
    obtain ⟨d, hsd, hd⟩ := (nhdsGT_basis_of_exists_gt ⟨w, hw.1⟩).mem_iff.mp hh
    obtain ⟨r, hsr, hrd⟩ := exists_between (lt_min hsd hw.1)
    exact hsr.trans_le (le_csSup (OrderTop.bddAbove S)
      ⟨(hrd.trans_le (min_le_right _ _)).le.trans hwu.le,
        hd ⟨hsr, hrd.trans_le (min_le_left _ _)⟩⟩)
  have hpa := hpw.trans_lt hwa
  have hpjump := hlocal u (bot_le.trans_lt (hw.1.trans hwu))
    ((hua.trans_le hab).trans (hbt.trans_le le_top)) hlocalU
  change 0 < Z p - Function.leftLim Z p ∧ Function.leftLim Z p < Z u at hpjump
  obtain ⟨r, hr, hrDrop⟩ := exists_lt_leftLim_of_dropsBefore Z hbefore hsp
    ((hpa.trans_le hab).trans (hbt.trans_le le_top)) hpjump.1
  have hbase := (hopen r ⟨hr.1, (hr.2.trans hpa).trans (hab.trans_lt hbt)⟩).trans hrDrop
  have hbarrier : ∀ r ∈ Ioo p b, Function.leftLim Z p < Z r := by
    intro r hr
    apply hpjump.2.trans_le
    by_cases hru : r ≤ u
    · by_contra! h
      exact hr.1.not_ge (le_csSup (OrderTop.bddAbove S) ⟨hru, h⟩)
    by_cases hra : r ≤ a
    · exact hminU r ⟨hwu.le.trans (lt_of_not_ge hru).le, hra⟩
    · exact hZuw.le.trans
        (hZw.le.trans (cadlagWindowInf_le Z ⟨(lt_of_not_ge hra).le, hr.2.le⟩))
  obtain ⟨q, hq, hfrq⟩ := exists_firstReturn_of_barrier Z (hpa.trans_le hab) hbt.le
    hbarrier (ht.trans_le hbase.le)
  exact ⟨p, ⟨hsp, hpa⟩, q, hq, hpjump.1, hfrq⟩

end BGW.Laminations
