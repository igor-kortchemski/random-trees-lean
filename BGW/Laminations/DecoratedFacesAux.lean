/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Cadlag
import all BGW.Laminations.Cadlag
import BGW.Laminations.ChordCrossing

/-!
# Analytic helpers for decorated faces

First-passage infima for càdlàg paths, including the right-continuity and
left-limit estimates used by the public decorated-face declarations.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations.DecoratedFaces

noncomputable section

/-- The first time at or after `u` at which the path is at most `q`; an empty hitting set
returns `1`. -/
private noncomputable def firstPassage (Z : D 1 ℝ) (u : unitInterval) (q : ℝ) : unitInterval :=
  sInf {r : unitInterval | u ≤ r ∧ Z r ≤ q}

/-- Interior positivity propagates to both endpoints by càdlàg continuity. -/
private theorem value_nonneg (Z : D 1 ℝ) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t) (t : unitInterval) : 0 ≤ Z t := by
  by_cases ht0 : t = 0
  · subst t
    let _ := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one (α := unitInterval)⟩
    apply ge_of_tendsto ((isCadlag Z).isRightContinuous 0).tendsto
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := unitInterval))] with r hr
    exact (hZpos r hr.1 hr.2).le
  · by_cases ht1 : t = 1
    · subst t
      rw [hZ1]
    · exact (hZpos t (bot_lt_iff_ne_bot.mpr ht0) (lt_top_iff_ne_top.mpr ht1)).le

/-- Every left limit of a path with positive interior values is nonnegative. -/
private theorem leftLim_nonneg (Z : D 1 ℝ)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t) (t : unitInterval) :
    0 ≤ Function.leftLim Z t := by
  by_cases ht : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot]
    let _ := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one (α := unitInterval)⟩
    apply ge_of_tendsto ((isCadlag Z).isRightContinuous 0).tendsto
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := unitInterval))] with r hr
    exact (hZpos r hr.1 hr.2).le
  · let _ := nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr ht⟩
    apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim t)
    filter_upwards [Ioo_mem_nhdsLT (bot_lt_iff_ne_bot.mpr ht)] with r hr
    exact (hZpos r (bot_le.trans_lt hr.1) (hr.2.trans_le le_top)).le

/-- Right continuity on the closed right ray, exposed for the decorated-face proof. -/
private theorem rightContinuousWithinAt_Ici_aux (Z : D 1 ℝ) (t : unitInterval) :
    ContinuousWithinAt Z (Ici t) t := by
  exact BGW.Laminations.rightContinuousWithinAt_Ici Z t

/-- Ordered first returns are disjoint or nested. -/
private theorem firstReturn_order_cases_aux (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {a b c d : unitInterval}
    (hp : IsFirstReturn Z a b) (hq : IsFirstReturn Z c d) :
    b ≤ c ∨ d ≤ a ∨ (a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d) := by
  exact BGW.Laminations.firstReturn_order_cases Z hjump hp hq

/-- Endpoint-swap invariance of noncrossing, exposed for the decorated-face proof. -/
private theorem nonCrossingPair_swap_left_aux (p q : unitInterval × unitInterval) :
    NonCrossingPair p.swap q ↔ NonCrossingPair p q := by
  exact BGW.Laminations.nonCrossingPair_swap_left p q

/-- Endpoint-swap invariance on the right, exposed for the decorated-face proof. -/
private theorem nonCrossingPair_swap_right_aux (p q : unitInterval × unitInterval) :
    NonCrossingPair p q.swap ↔ NonCrossingPair p q := by
  exact BGW.Laminations.nonCrossingPair_swap_right p q

/-- The right endpoint of a first return from a fixed start is unique. -/
private theorem isFirstReturn_right_unique (Z : D 1 ℝ) {s t u : unitInterval}
    (ht : IsFirstReturn Z s t) (hu : IsFirstReturn Z s u) : t = u := by
  exact Subtype.ext (ht.2.trans hu.2.symm)

/-- If a window infimum is below a level, some point of the window lies below that level. -/
private theorem exists_window_value_lt (Z : D 1 ℝ) {a b c : ℝ}
    (hne : {t : unitInterval | (t : ℝ) ∈ Set.Icc a b}.Nonempty)
    (h : cadlagWindowInf Z a b < c) :
    ∃ r : unitInterval, (r : ℝ) ∈ Set.Icc a b ∧ Z r < c := by
  exact BGW.Laminations.exists_window_value_lt Z hne h

/-- The first passage is never before its starting time. -/
private theorem le_firstPassage (Z : D 1 ℝ) (u : unitInterval) (q : ℝ) :
    u ≤ firstPassage Z u q := by
  exact le_sInf fun _ hr => hr.1

/-- A time in the hitting set is after the first passage. -/
private theorem firstPassage_le_of_mem {Z : D 1 ℝ} {u r : unitInterval} {q : ℝ}
    (hur : u ≤ r) (hr : Z r ≤ q) : firstPassage Z u q ≤ r := by
  exact sInf_le ⟨hur, hr⟩

/-- Before the first passage, the path is strictly above its level. -/
private theorem lt_of_lt_firstPassage {Z : D 1 ℝ} {u r : unitInterval} {q : ℝ}
    (hur : u ≤ r) (hr : r < firstPassage Z u q) : q < Z r := by
  exact lt_of_not_ge fun h => (not_le_of_gt hr) (firstPassage_le_of_mem hur h)

/-- Right continuity shows that the value at a nonempty first-passage infimum is at most its
level. -/
private theorem firstPassage_value_le (Z : D 1 ℝ) (u : unitInterval) (q : ℝ)
    (hne : {r : unitInterval | u ≤ r ∧ Z r ≤ q}.Nonempty) :
    Z (firstPassage Z u q) ≤ q := by
  let S := {r : unitInterval | u ≤ r ∧ Z r ≤ q}
  let A := Subtype.val '' S
  have hAne : A.Nonempty := hne.image Subtype.val
  have hAbdd : BddBelow A := ⟨0, by rintro _ ⟨r, _, rfl⟩; exact r.property.1⟩
  have hcoe : ((firstPassage Z u q : unitInterval) : ℝ) = sInf A := by
    exact Set.Icc.coe_sInf zero_le_one hne
  obtain ⟨y, -, hy, hyA⟩ := exists_seq_tendsto_sInf hAne hAbdd
  let v : ℕ → unitInterval := fun n => Classical.choose (hyA n)
  have hvS (n : ℕ) : v n ∈ S := (Classical.choose_spec (hyA n)).1
  have hvy (n : ℕ) : ((v n : unitInterval) : ℝ) = y n :=
    (Classical.choose_spec (hyA n)).2
  have hvlim : Tendsto v atTop (𝓝 (firstPassage Z u q)) := by
    apply tendsto_subtype_rng.mpr
    simpa only [hvy] using (show Tendsto y atTop (𝓝 (firstPassage Z u q : ℝ)) by
      rwa [hcoe])
  have hpv (n : ℕ) : firstPassage Z u q ≤ v n := by
    have hle := (isGLB_csInf hAne hAbdd).1 (hyA n)
    rw [← hcoe, ← hvy n] at hle
    exact_mod_cast hle
  have hvlim' : Tendsto v atTop (𝓝[Ici (firstPassage Z u q)] (firstPassage Z u q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hvlim, Eventually.of_forall hpv⟩
  have hZlim : Tendsto (fun n => Z (v n)) atTop (𝓝 (Z (firstPassage Z u q))) :=
    (rightContinuousWithinAt_Ici Z (firstPassage Z u q)).tendsto.comp hvlim'
  exact le_of_tendsto hZlim (Eventually.of_forall fun n => (hvS n).2)

/-- With nonnegative jumps, a nonempty first passage attains its level exactly. -/
private theorem firstPassage_eq (Z : D 1 ℝ) (u : unitInterval) (q : ℝ)
    (hqu : q ≤ Z u) (hne : {r : unitInterval | u ≤ r ∧ Z r ≤ q}.Nonempty)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) :
    Z (firstPassage Z u q) = q := by
  apply le_antisymm (firstPassage_value_le Z u q hne)
  by_cases hu : u = firstPassage Z u q
  · rwa [← hu]
  · have hup : u < firstPassage Z u q := lt_of_le_of_ne (le_firstPassage Z u q) hu
    have hleft : q ≤ Function.leftLim Z (firstPassage Z u q) := by
      let _ := nhdsLT_neBot_of_exists_lt ⟨u, hup⟩
      apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim (firstPassage Z u q))
      filter_upwards [Ioo_mem_nhdsLT hup] with r hr
      exact (lt_of_lt_firstPassage hr.1.le hr.2).le
    exact hleft.trans (hjump (firstPassage Z u q))

/-- A positive jump separates its starting time from the first passage to its left limit. -/
private theorem firstPassage_strict {Z : D 1 ℝ} {u : unitInterval} {q : ℝ}
    (huq : Z u ≤ q → False) (hne : {r : unitInterval | u ≤ r ∧ Z r ≤ q}.Nonempty) :
    u < firstPassage Z u q := by
  refine lt_of_le_of_ne (le_firstPassage Z u q) fun h => huq ?_
  rw [h]
  exact firstPassage_value_le Z u q hne

/-- H3 supplies a value below the left limit strictly between any earlier time and the jump. -/
private theorem exists_lt_before_jump (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {a b : unitInterval} (hab : a < b) (hb1 : b < 1)
    (hb : Function.leftLim Z b < Z b) :
    ∃ r ∈ Ioo a b, Z r < Function.leftLim Z b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hε : 0 < (b : ℝ) - c := sub_pos.mpr hcb
  have hεb : (b : ℝ) - c ≤ b := sub_le_self _ c.property.1
  have hd := hbefore b (bot_le.trans_lt hab) hb1 (sub_pos.mpr hb) _ hε hεb
  rw [sub_sub_cancel] at hd
  obtain ⟨r, hr, hZr⟩ := exists_window_value_lt Z
    ⟨b, hcb.le, le_rfl⟩ hd
  have hrb : r < b := lt_of_le_of_ne hr.2 (fun h =>
    (hjump b).not_gt (by simpa only [h] using hZr))
  exact ⟨r, ⟨hac.trans_le hr.1, hrb⟩, hZr⟩

/-- A return's right endpoint keeps the same level when approached by return endpoints. -/
private theorem tendsto_return_level (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {u v : ℕ → unitInterval} (hfr : ∀ n, IsFirstReturn Z (u n) (v n))
    {s t : unitInterval} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t))
    (hst : s < t) :
    Tendsto (fun n => Function.leftLim Z (u n)) atTop (𝓝 (Z t)) := by
  have ht := BGW.Laminations.leftLim_eq_of_firstReturn_tendsto
    Z hjump hbefore hZ1 hZpos hfr hu hv hst
  exact ((BGW.Laminations.continuousAt_of_leftLim_eq Z t ht).tendsto.comp hv).congr
    (fun n => ((isFirstReturn_iff Z hjump).mp (hfr n)).2.1)

/-- The left limit at an interior time is positive under the excursion and H3 hypotheses. -/
private theorem interior_leftLim_pos (Z : D 1 ℝ)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {t : unitInterval} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < Function.leftLim Z t := by
  obtain he | hp := (leftLim_nonneg Z hZpos t).eq_or_lt
  · exfalso
    obtain ⟨r, hr, hZr⟩ := exists_lt_before_jump Z hjump hbefore ht0 ht1
      (he ▸ hZpos t ht0 ht1)
    rw [← he] at hZr
    exact (hZpos r hr.1 (hr.2.trans ht1)).not_gt hZr
  · exact hp

/-- A level below a left limit is a strict lower bound on a sufficiently short left window. -/
private theorem exists_left_window_gt (Z : D 1 ℝ) {a t : unitInterval} {q : ℝ}
    (hat : a < t) (hq : q < Function.leftLim Z t) :
    ∃ c ∈ Ioo a t, ∀ r ∈ Ioo c t, q < Z r := by
  have he := ((isCadlag Z).tendsto_nhdsLT_leftLim t).eventually (Ioi_mem_nhds hq)
  obtain ⟨c, hct, hc⟩ := (nhdsLT_basis_of_exists_lt ⟨a, hat⟩).mem_iff.mp he
  obtain ⟨d, hd, hdt⟩ := exists_between (max_lt hat hct)
  exact ⟨d, ⟨(le_max_left _ _).trans_lt hd, hdt⟩,
    fun r hr => hc ⟨((le_max_right _ _).trans_lt hd).trans hr.1, hr.2⟩⟩

/-- The left limit at the supremum of a nonempty set of times with values at most `q`
is at most `q`, even when the supremum is outside the set. -/
private theorem leftLim_sSup_le (Z : D 1 ℝ) (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    {S : Set unitInterval} (hne : S.Nonempty) {q : ℝ} (hS : ∀ r ∈ S, Z r ≤ q) :
    Function.leftLim Z (sSup S) ≤ q := by
  by_cases hm : sSup S ∈ S
  · exact (hjump _).trans (hS _ hm)
  by_contra! h
  obtain ⟨r, hr⟩ := hne
  have hrlt : r < sSup S := lt_of_le_of_ne (le_sSup hr) fun he => hm (he ▸ hr)
  obtain ⟨c, hc, hwin⟩ := exists_left_window_gt Z hrlt h
  obtain ⟨w, hw, hcw⟩ := lt_sSup_iff.mp hc.2
  have hws : w < sSup S := lt_of_le_of_ne (le_sSup hw) fun he => hm (he ▸ hw)
  exact (hS w hw).not_gt (hwin w ⟨hcw, hws⟩)

/-- The lower bound on a nonempty open interval to the left of a time also bounds the left limit. -/
private theorem le_leftLim_of_Ioo (Z : D 1 ℝ) {c t : unitInterval}
    (hct : c < t) {q : ℝ} (hq : ∀ r ∈ Ioo c t, q ≤ Z r) :
    q ≤ Function.leftLim Z t := by
  let _ := nhdsLT_neBot_of_exists_lt ⟨c, hct⟩
  exact ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim t)
    (Filter.Eventually.mono (Ioo_mem_nhdsLT hct) fun _ hr => hq _ hr)

/-- The lower bound to the right of a time also bounds the value there. -/
private theorem le_value_of_Ioo (Z : D 1 ℝ) {a b : unitInterval}
    (hab : a < b) {q : ℝ} (hq : ∀ r ∈ Ioo a b, q ≤ Z r) :
    q ≤ Z a := by
  let _ := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
  exact ge_of_tendsto ((isCadlag Z).isRightContinuous a).tendsto
    (Filter.Eventually.mono (Ioo_mem_nhdsGT hab) fun _ hr => hq _ hr)

/-- The last time below a level before `b` has left limit at most that level. Its value
and the values after it up to `b` are at least the level. -/
private theorem last_below_spec (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {b : unitInterval} {q : ℝ}
    (hb : q ≤ Z b) (hne : {r : unitInterval | r ≤ b ∧ Z r < q}.Nonempty) :
    let s := sSup {r : unitInterval | r ≤ b ∧ Z r < q}
    s ≤ b ∧ Function.leftLim Z s ≤ q ∧ ∀ r ∈ Icc s b, q ≤ Z r := by
  dsimp only
  let S := {r : unitInterval | r ≤ b ∧ Z r < q}
  let s := sSup S
  have hsb : s ≤ b := sSup_le fun _ hr => hr.1
  have hbound : ∀ r ∈ Ioc s b, q ≤ Z r := by
    intro r hr
    exact le_of_not_gt fun h => (le_sSup (show r ∈ S from ⟨hr.2, h⟩)).not_gt hr.1
  refine ⟨hsb, leftLim_sSup_le Z hjump hne (fun _ hr => hr.2.le), ?_⟩
  intro r hr
  obtain h | h := hr.1.eq_or_lt
  · subst r
    change q ≤ Z s
    obtain he | hlt := hsb.eq_or_lt
    · rw [he]
      exact hb
    · exact le_value_of_Ioo Z hlt fun x hx => hbound x ⟨hx.1, hx.2.le⟩
  · exact hbound r ⟨h, hr.2⟩

/-- A last passage at or below `q` followed by values strictly above `q` supplies the
start of a first return. -/
private theorem last_le_cut (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {w b : unitInterval} {q : ℝ}
    (hwb : w < b) (hw : Z w ≤ q) (hqb : q < Function.leftLim Z b) :
    ∃ s ∈ Ico w b, s = sSup {r : unitInterval | r ≤ b ∧ Z r ≤ q} ∧
      Function.leftLim Z s ≤ q ∧ ∀ r ∈ Ioc s b, q < Z r := by
  let S := {r : unitInterval | r ≤ b ∧ Z r ≤ q}
  have hwS : w ∈ S := ⟨hwb.le, hw⟩
  let s := sSup S
  obtain ⟨c, hc, hwin⟩ := exists_left_window_gt Z hwb hqb
  have hsc : s ≤ c := by
    apply sSup_le
    intro r hr
    by_contra! hcr
    obtain he | hlt := hr.1.eq_or_lt
    · exact hr.2.not_gt (he ▸ hqb.trans_le (hjump b))
    · exact hr.2.not_gt (hwin r ⟨hcr, hlt⟩)
  refine ⟨s, ⟨le_sSup hwS, hsc.trans_lt hc.2⟩, rfl,
    leftLim_sSup_le Z hjump ⟨w, hwS⟩ (fun _ hr => hr.2), ?_⟩
  intro r hr
  exact lt_of_not_ge fun h => (le_sSup (show r ∈ S from ⟨hr.2, h⟩)).not_gt hr.1

/-- If the path stays strictly above its starting left limit up through `a`, its
first return is the first passage from `a` down to that limit. -/
private theorem firstReturn_after (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {s a b : unitInterval}
    (hsa : s < a) (hab : a ≤ b) (hb : Z b ≤ Function.leftLim Z s)
    (hhigh : ∀ r ∈ Ioc s a, Function.leftLim Z s < Z r) :
    ∃ t ∈ Ioc a b, IsFirstReturn Z s t := by
  let q := Function.leftLim Z s
  let t := firstPassage Z a q
  have hne : {r : unitInterval | a ≤ r ∧ Z r ≤ q}.Nonempty := ⟨b, hab, hb⟩
  have ha := hhigh a ⟨hsa, le_rfl⟩
  have hat : a < t := firstPassage_strict ha.not_ge hne
  refine ⟨t, ⟨hat, firstPassage_le_of_mem hab hb⟩, (isFirstReturn_iff Z hjump).mpr
    ⟨hsa.trans hat, firstPassage_eq Z a q ha.le hne hjump, ?_⟩⟩
  intro r hr
  rcases le_total r a with h | h
  · exact hhigh r ⟨hr.1, h⟩
  · exact lt_of_lt_firstPassage h hr.2

/-- A positive jump cannot have a running-minimum time after an earlier start. -/
private theorem leftLim_eq_of_running_min (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {a b : unitInterval} (hab : a < b) (hb1 : b < 1)
    (hmin : ∀ r ∈ Ioo a b, Function.leftLim Z b ≤ Z r) :
    Function.leftLim Z b = Z b := by
  apply (hjump b).eq_of_not_lt
  intro h
  obtain ⟨r, hr, hZr⟩ := exists_lt_before_jump Z hjump hbefore hab hb1 h
  exact (hmin r hr).not_gt hZr

/-- The endpoints of a positive jump lie after time zero. -/
private theorem pos_of_positive_jump (Z : D 1 ℝ) {u : unitInterval}
    (hu : 0 < Z u - Function.leftLim Z u) : 0 < u := by
  by_contra! h
  have he : u = 0 := bot_unique h
  subst u
  rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot, sub_self] at hu
  exact (lt_irrefl _) hu

private theorem unit_span_lt_one {s t : unitInterval} (h : 0 < s ∨ t < 1) :
    (t : ℝ) - s < 1 := by
  rcases h with h | h
  · exact (sub_lt_self _ h).trans_le t.property.2
  · exact (sub_le_self _ s.property.1).trans_lt h

private theorem nonCrossing_of_firstReturn_left (Z : D 1 ℝ)
    {a b s t : unitInterval} (hcompat : ∀ x y, IsFirstReturn Z x y →
      NonCrossingPair (a, b) (x, y)) (hfr : IsFirstReturn Z s t)
    (hs0 : 0 < s) (hsa : s < a) (hat : a < t) (htb : t < b) : False :=
  BrownianAux.not_nonCrossingPair_of_alternating hsa hat htb (unit_span_lt_one (Or.inl hs0))
    (NonCrossingPair.symm (hcompat s t hfr))

/-- For a chord compatible with every first return, the right endpoint is continuous
and the path between the endpoints stays at or above its height. -/
private theorem compatible_right_level (Z : D 1 ℝ) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {a b : unitInterval} (hab : a < b) (hcompat : ∀ x y, IsFirstReturn Z x y →
      NonCrossingPair (a, b) (x, y)) :
    Function.leftLim Z b = Z b ∧ ∀ r ∈ Icc a b, Z b ≤ Z r := by
  by_cases hb : b = 1
  · subst b
    exact ⟨le_antisymm (hjump 1) (hZ1.symm ▸ leftLim_nonneg Z hZpos 1),
      fun r _ => hZ1.symm ▸ value_nonneg Z hZ1 hZpos r⟩
  have hb1 : b < 1 := lt_top_iff_ne_top.mpr hb
  have hlow : ∀ r ∈ Ioo a b, Function.leftLim Z b ≤ Z r := by
    intro r hr
    by_contra! h
    obtain ⟨q, hrq, hqb⟩ := exists_between h
    obtain ⟨s, hs, -, hsq, hhigh⟩ := last_le_cut Z hjump hr.2 hrq.le hqb
    have hs0 : 0 < s := bot_le.trans_lt (hr.1.trans_le hs.1)
    have hpos := interior_leftLim_pos Z hZpos hjump hbefore hs0 (hs.2.trans hb1)
    obtain ⟨t, ht, hfr⟩ := firstReturn_after Z hjump hs.2 (le_top : b ≤ 1)
      (hZ1.symm ▸ hpos.le) (fun x hx => hsq.trans_lt (hhigh x hx))
    have ht1 : t < 1 := by
      apply lt_top_iff_ne_top.mpr
      intro he
      have hval := ((isFirstReturn_iff Z hjump).mp hfr).2.1
      rw [show t = 1 from he, hZ1] at hval
      exact hpos.ne' hval.symm
    exact BrownianAux.not_nonCrossingPair_of_alternating (hr.1.trans_le hs.1) hs.2 ht.1
      (unit_span_lt_one (Or.inr ht1)) (hcompat s t hfr)
  have he := leftLim_eq_of_running_min Z hjump hbefore hab hb1 hlow
  refine ⟨he, ?_⟩
  intro r hr
  obtain ha | ha := hr.1.eq_or_lt
  · subst r
    rw [← he]
    exact le_value_of_Ioo Z hab hlow
  obtain hb | hb := hr.2.eq_or_lt
  · subst r
    exact le_rfl
  · rw [← he]
    exact hlow r ⟨ha, hb⟩

/-- When the limit at the left endpoint is above the right endpoint's height, a compatible
chord must start on the running minimum of an earlier jump. -/
private theorem compatible_of_leftLim_gt (Z : D 1 ℝ) (hZ0 : Z 0 = 0)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    {a b : unitInterval} (hab : a < b) (hb : Function.leftLim Z b = Z b)
    (hb0 : 0 ≤ Z b) (hlevel : Z b < Function.leftLim Z a)
    (hcompat : ∀ x y, IsFirstReturn Z x y → NonCrossingPair (a, b) (x, y)) :
    ∃ u, 0 < Z u - Function.leftLim Z u ∧ u ≤ a ∧ Function.leftLim Z u ≤ Z b ∧
      ∀ r ∈ Icc u a, Z a ≤ Z r := by
  let L := Function.leftLim Z a
  let S := {r : unitInterval | r ≤ a ∧ Z r < L}
  let u := sSup S
  have hne : S.Nonempty := ⟨0, bot_le, hZ0.symm ▸ hb0.trans_lt hlevel⟩
  obtain ⟨hua, huL, hwin⟩ := last_below_spec Z hjump (hjump a) hne
  change u ≤ a at hua
  change Function.leftLim Z u ≤ L at huL
  change ∀ r ∈ Icc u a, L ≤ Z r at hwin
  have hwitness : ∀ {s}, 0 < s → s < a → Z b < Function.leftLim Z s →
      (∀ r ∈ Ioc s a, Function.leftLim Z s < Z r) → False := by
    intro s hs0 hsa hs hhigh
    -- Choose a point before `b` with value below the return level by the left limit at `b`.
    have hnear := ((isCadlag Z).tendsto_nhdsLT_leftLim b).eventually
      (Iio_mem_nhds (hb.symm ▸ hs))
    let _ := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
    have htime : ∀ᶠ r in 𝓝[<] b, r ∈ Ioo a b := Ioo_mem_nhdsLT hab
    obtain ⟨r, hr, hZr⟩ := (htime.and hnear).exists
    obtain ⟨t, ht, hfr⟩ := firstReturn_after Z hjump hsa hr.1.le hZr.le hhigh
    exact nonCrossing_of_firstReturn_left Z hcompat hfr hs0 hsa ht.1 (ht.2.trans_lt hr.2)
  obtain he | hl := huL.eq_or_lt
  · have hu0 : 0 < u := by
      by_contra! hn
      have he0 : u = 0 := bot_unique hn
      rw [he0, leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot, hZ0] at he
      exact (hb0.trans_lt hlevel).ne' he.symm
    obtain ⟨k, hbk, hkL⟩ := exists_between hlevel
    have hku : k < Function.leftLim Z u := he.symm ▸ hkL
    obtain ⟨c, hc, hnear⟩ := exists_left_window_gt Z hu0 hku
    obtain ⟨w, hw, hcw⟩ := lt_sSup_iff.mp hc.2
    have hwa : w < a := lt_of_le_of_ne hw.1 fun h => (hjump a).not_gt (calc
      Z a = Z w := congrArg Z h.symm
      _ < L := hw.2)
    obtain ⟨q, hwq, hqL⟩ := exists_between hw.2
    obtain ⟨s, hs, hsdef, hsq, hhigh⟩ := last_le_cut Z hjump hwa hwq.le hqL
    have hsu : s ≤ u := by
      rw [hsdef]
      exact sSup_le fun r hr => le_sSup (show r ∈ S from ⟨hr.1, hr.2.trans_lt hqL⟩)
    have hcs := hcw.trans_le hs.1
    have hks := le_leftLim_of_Ioo Z hcs (q := k) fun r hr =>
      (hnear r ⟨hr.1, hr.2.trans_le hsu⟩).le
    exact (hwitness (hc.1.trans hcs) hs.2 (hbk.trans_le hks)
      (fun r hr => hsq.trans_lt (hhigh r hr))).elim
  · have hua' : u < a := lt_of_le_of_ne hua fun h => by
      have hlt := hl
      rw [h] at hlt
      exact (lt_irrefl L) hlt
    have hZuj : 0 < Z u - Function.leftLim Z u :=
      sub_pos.mpr (hl.trans_le (hwin u ⟨le_rfl, hua⟩))
    have hum : Function.leftLim Z u ≤ Z b := le_of_not_gt fun h =>
      hwitness (pos_of_positive_jump Z hZuj) hua' h
        (fun r hr => hl.trans_le (hwin r ⟨hr.1.le, hr.2⟩))
    have hea := leftLim_eq_of_running_min Z hjump hbefore hua' (hab.trans_le le_top)
      (fun r hr => hwin r ⟨hr.1.le, hr.2.le⟩)
    exact ⟨u, hZuj, hua, hum, fun r hr => hea ▸ hwin r hr⟩

/-- A compatible ordered pair away from time zero is a first return, or both values
are running minima from a common positive jump. -/
private theorem compatible_return_or_records (Z : D 1 ℝ) (hZ0 : Z 0 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) {a b : unitInterval} (ha0 : 0 < a) (hab : a < b)
    (hb : Function.leftLim Z b = Z b) (hb0 : 0 ≤ Z b)
    (hlow : ∀ r ∈ Icc a b, Z b ≤ Z r)
    (hcompat : ∀ x y, IsFirstReturn Z x y → NonCrossingPair (a, b) (x, y)) :
    IsFirstReturn Z a b ∨
      ∃ u, 0 < Z u - Function.leftLim Z u ∧ u ≤ a ∧ Function.leftLim Z u ≤ Z b ∧
        (∀ r ∈ Icc u a, Z a ≤ Z r) ∧ ∀ r ∈ Icc u b, Z b ≤ Z r := by
  have ham := hlow a ⟨le_rfl, hab.le⟩
  have hface {u : unitInterval} (hu : 0 < Z u - Function.leftLim Z u) (hua : u ≤ a)
      (hum : Function.leftLim Z u ≤ Z b) (hwin : ∀ r ∈ Icc u a, Z a ≤ Z r) :
      ∃ u, 0 < Z u - Function.leftLim Z u ∧ u ≤ a ∧ Function.leftLim Z u ≤ Z b ∧
        (∀ r ∈ Icc u a, Z a ≤ Z r) ∧ ∀ r ∈ Icc u b, Z b ≤ Z r := by
    refine ⟨u, hu, hua, hum, hwin, ?_⟩
    intro r hr
    rcases le_total r a with h | h
    · exact ham.trans (hwin r ⟨hr.1, h⟩)
    · exact hlow r ⟨h, hr.2⟩
  rcases lt_trichotomy (Function.leftLim Z a) (Z b) with hlt | he | hgt
  · exact Or.inr (hface (sub_pos.mpr (hlt.trans_le ham)) le_rfl hlt.le
      (fun r hr => (le_antisymm hr.2 hr.1) ▸ le_rfl))
  · by_cases hopen : ∀ r ∈ Ioo a b, Z b < Z r
    · exact Or.inl ((isFirstReturn_iff Z hjump).mpr ⟨hab, he.symm, by rwa [← he] at hopen⟩)
    push Not at hopen
    obtain ⟨r, hr, hrle⟩ := hopen
    have hrZ := le_antisymm hrle (hlow r ⟨hr.1.le, hr.2.le⟩)
    have hloc : IsLocalMin Z r := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact hrZ.le.trans (hlow x ⟨hx.1.le, hx.2.le⟩)
    have hS : {x : unitInterval | x ≤ r ∧ Z x < Z r} =
        {x : unitInterval | x ≤ a ∧ Z x < Z b} := by
      ext x
      simp only [mem_ofPred_eq, hrZ]
      constructor
      · intro hx
        exact ⟨le_of_not_gt fun h => (hlow x ⟨h.le, hx.1.trans hr.2.le⟩).not_gt hx.2, hx.2⟩
      · exact fun hx => ⟨hx.1.trans hr.1.le, hx.2⟩
    have hl := hlocal r (ha0.trans hr.1) (hr.2.trans_le le_top) hloc
    dsimp only at hl
    rw [hS, hrZ] at hl
    let u := sSup {x : unitInterval | x ≤ a ∧ Z x < Z b}
    have hbpos : 0 < Z b := he ▸ interior_leftLim_pos Z hZpos hjump hbefore ha0
      (hab.trans_le le_top)
    obtain ⟨hua, -, hwin⟩ := last_below_spec Z hjump ham
      ⟨0, bot_le, hZ0.symm ▸ hbpos⟩
    have hua' : u < a := lt_of_le_of_ne hua fun h => by
      have hlt : Function.leftLim Z u < Z b := hl.2
      rw [h, he] at hlt
      exact (lt_irrefl _) hlt
    have hae := leftLim_eq_of_running_min Z hjump hbefore hua' (hab.trans_le le_top)
      (fun x hx => he.symm ▸ hwin x ⟨hx.1.le, hx.2.le⟩)
    exact Or.inr (hface hl.1 hua hl.2.le
      (fun x hx => (hae.symm.trans he).symm ▸ hwin x hx))
  · obtain ⟨u, hu, hua, hum, hwin⟩ :=
      compatible_of_leftLim_gt Z hZ0 hjump hbefore hab hb hb0 hgt hcompat
    exact Or.inr (hface hu hua hum hwin)

/-- A first return to the left limit of a positive jump ends any interval on which
the path stays at or above that level. If it ended in the interior, H4 at that
minimum and H3 at the jump would give contradictory bounds on the same left limit. -/
private theorem le_return_of_stays_above (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) {u v b : unitInterval}
    (hu : 0 < Z u - Function.leftLim Z u) (hfr : IsFirstReturn Z u v)
    (hhigh : ∀ r ∈ Icc u b, Function.leftLim Z u ≤ Z r) : b ≤ v := by
  by_contra! hvb
  have huv := hfr.1
  have hu0 := pos_of_positive_jump Z hu
  have hval := ((isFirstReturn_iff Z hjump).mp hfr).2.1
  have hloc : IsLocalMin Z v := by
    filter_upwards [Ioo_mem_nhds huv hvb] with r hr
    rw [hval]
    exact hhigh r ⟨hr.1.le, hr.2.le⟩
  have hsup := BGW.Laminations.sSup_previous_eq Z huv hu0
    (fun r hrv hr => le_of_not_gt fun hur => (hhigh r ⟨hur.le, hrv.trans hvb.le⟩).not_gt hr)
    (hbefore u hu0 (huv.trans_le le_top) hu)
  have h := hlocal v (hu0.trans huv) (hvb.trans_le le_top) hloc
  dsimp only at h
  rw [hval, hsup] at h
  exact (lt_irrefl _) h.2

end

end BGW.Laminations.DecoratedFaces
