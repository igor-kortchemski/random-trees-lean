/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Continuous
public import BGW.Laminations.ChordCrossing

/-!
# Noncrossing and maximality of continuous minimality chords

Two crossing minimality chords would give two distinct interior local minima at the same height,
so distinct local-minimum values make the chord family noncrossing. For an excursion-like path,
whose common endpoint value is the global minimum, every chord outside the relation is crossed
by a minimality chord built from first passage times at an intermediate level; hence every
compatible chord already belongs to the raw coding. The second argument uses no local-minimum
regularity.
-/

@[expose] public section

open Set Filter Topology

namespace BGW.Laminations
namespace BrownianAux

open BGW.ContinuumTrees

private theorem mem_continuousChordRelation_of_le {f : C(unitInterval, ℝ)}
    {a b : unitInterval} (hab : a ≤ b) :
    (a, b) ∈ continuousChordRelation f ↔ f a = f b ∧ f a = Coding.intervalMin f a b := by
  change (f (min a b) = f (max a b) ∧ f (min a b) = Coding.intervalMin f a b) ↔ _
  rw [min_eq_left hab, max_eq_right hab]

private theorem le_of_mem_continuousChordRelation {f : C(unitInterval, ℝ)}
    {a b : unitInterval} (hab : a ≤ b) (h : (a, b) ∈ continuousChordRelation f)
    {u : unitInterval} (hu : u ∈ Icc a b) : f a ≤ f u := by
  rw [((mem_continuousChordRelation_of_le hab).mp h).2]
  exact Coding.intervalMin_le f a b (by rw [uIcc_of_le hab]; exact hu)

/-- Two strictly alternating minimality chords are impossible under distinct local minima. -/
private theorem false_of_alternating (f : C(unitInterval, ℝ))
    (hf : ∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin f s → IsLocalMin f t → f s = f t → s = t)
    {a b c d : unitInterval} (hab : (a, b) ∈ continuousChordRelation f)
    (hcd : (c, d) ∈ continuousChordRelation f) (hac : a < c) (hcb : c < b) (hbd : b < d) :
    False := by
  have hab' : a ≤ b := (hac.trans hcb).le
  have hcd' : c ≤ d := (hcb.trans hbd).le
  have hab₁ := ((mem_continuousChordRelation_of_le hab').mp hab).1
  have hAB (u : unitInterval) (hu : u ∈ Icc a b) : f a ≤ f u :=
    le_of_mem_continuousChordRelation hab' hab hu
  have hCD (u : unitInterval) (hu : u ∈ Icc c d) : f c ≤ f u :=
    le_of_mem_continuousChordRelation hcd' hcd hu
  have h₁ : f a ≤ f c := hAB c ⟨hac.le, hcb.le⟩
  have h₂ : f c ≤ f b := hCD b ⟨hcb.le, hbd.le⟩
  have hbc : f b = f c := le_antisymm (hab₁ ▸ h₁) h₂
  have hlow (u : unitInterval) (hu : u ∈ Ioo a d) : f c ≤ f u := by
    rcases le_total u b with hub | hbu
    · calc
        f c = f a := by rw [← hbc, hab₁]
        _ ≤ f u := hAB u ⟨hu.1.le, hub⟩
    · exact hCD u ⟨hcb.le.trans hbu, hu.2.le⟩
  have hminc : IsLocalMin f c :=
    Filter.mem_of_superset (Ioo_mem_nhds hac (hcb.trans hbd)) fun u hu => hlow u hu
  have hminb : IsLocalMin f b :=
    Filter.mem_of_superset (Ioo_mem_nhds (hac.trans hcb) hbd) fun u hu => by
      change f b ≤ f u
      rw [hbc]
      exact hlow u hu
  have hc : c ∈ Ioo (0 : unitInterval) 1 :=
    ⟨lt_of_le_of_lt unitInterval.nonneg' hac, lt_of_lt_of_le hcb unitInterval.le_one'⟩
  have hb : b ∈ Ioo (0 : unitInterval) 1 :=
    ⟨lt_of_le_of_lt unitInterval.nonneg' (hac.trans hcb),
      lt_of_lt_of_le hbd unitInterval.le_one'⟩
  exact (ne_of_lt hcb) (hf hc hb hminc hminb hbc.symm)

private theorem nonCrossingPair_of_lt (f : C(unitInterval, ℝ))
    (hf : ∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin f s → IsLocalMin f t → f s = f t → s = t)
    {a b c d : unitInterval} (hab : a < b) (hcd : c < d)
    (hp : (a, b) ∈ continuousChordRelation f) (hq : (c, d) ∈ continuousChordRelation f) :
    NonCrossingPair (a, b) (c, d) := by
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have hd1 : (d : ℝ) ≤ 1 := d.2.2
  have hc0 : (0 : ℝ) ≤ c := c.2.1
  by_cases hba : (b : ℝ) - a = 1
  · exact nonCrossingPair_of_boundaryPoint_eq (boundaryPoint_eq_of_sub_eq_one hba) _
  by_cases hdc : (d : ℝ) - c = 1
  · exact nonCrossingPair_comm
      (nonCrossingPair_of_boundaryPoint_eq (boundaryPoint_eq_of_sub_eq_one hdc) _)
  have hba' : (b : ℝ) - a < 1 := lt_of_le_of_ne (by linarith) hba
  have hdc' : (d : ℝ) - c < 1 := lt_of_le_of_ne (by linarith) hdc
  by_cases heq : chord a b = chord c d
  · exact Or.inl heq
  refine Or.inr (Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_)
  rcases chord_eq_or_alternating_of_mem_openChord hab hba' hcd hdc' hz₁ hz₂ with h | h | h
  · exact heq h
  · exact false_of_alternating f hf hp hq h.1 h.2.1 h.2.2
  · exact false_of_alternating f hf hq hp h.1 h.2.1 h.2.2

/-- Distinct values at interior local minima make the minimality chords noncrossing. -/
theorem nonCrossingFamily_of_distinct (f : C(unitInterval, ℝ))
    (hf : ∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin f s → IsLocalMin f t → f s = f t → s = t) :
    NonCrossingFamily (continuousChordRelation f) := by
  have key : ∀ a b : unitInterval, a < b → (a, b) ∈ continuousChordRelation f →
      ∀ q ∈ continuousChordRelation f, NonCrossingPair (a, b) q := by
    rintro a b hab hp ⟨c, d⟩ hq
    rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact nonCrossingPair_of_lt f hf hab hcd hp hq
    · exact nonCrossingPair_comm (nonCrossingPair_of_boundaryPoint_eq rfl _)
    · exact nonCrossingPair_swap_right
        (nonCrossingPair_of_lt f hf hab hdc hp ((continuousChordRelation_symm f).mp hq))
  rintro ⟨a, b⟩ hp q hq
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact key a b hab hp q hq
  · exact nonCrossingPair_of_boundaryPoint_eq rfl q
  · exact nonCrossingPair_swap_left
      (key b a hba ((continuousChordRelation_symm f).mp hp) q hq)

private theorem exists_eq_of_le_of_le (f : C(unitInterval, ℝ)) {x y : unitInterval}
    (hxy : x ≤ y) {l : ℝ} (h₁ : f x ≤ l) (h₂ : l ≤ f y) : ∃ t ∈ Icc x y, f t = l :=
  intermediate_value_Icc hxy f.continuous.continuousOn ⟨h₁, h₂⟩

private theorem exists_eq_of_ge_of_ge (f : C(unitInterval, ℝ)) {x y : unitInterval}
    (hxy : x ≤ y) {l : ℝ} (h₁ : l ≤ f x) (h₂ : f y ≤ l) : ∃ t ∈ Icc x y, f t = l :=
  intermediate_value_Icc' hxy f.continuous.continuousOn ⟨h₂, h₁⟩

private theorem isClosed_sublevel_between (f : C(unitInterval, ℝ)) (a b : unitInterval)
    (l : ℝ) : IsClosed {t : unitInterval | a ≤ t ∧ t ≤ b ∧ f t ≤ l} :=
  (isClosed_le continuous_const continuous_id).inter
    ((isClosed_le continuous_id continuous_const).inter
      (isClosed_le f.continuous continuous_const))

/-- If the right endpoint is above the interval minimum, a minimality chord crosses `(a, b)`
from inside to the right. -/
private theorem exists_crossing_right (f : C(unitInterval, ℝ)) (hloop : f 0 = f 1)
    (hmin : ∀ t : unitInterval, f 0 ≤ f t) {a b : unitInterval} (hab : a ≤ b)
    (hb : Coding.intervalMin f a b < f b) :
    ∃ c d : unitInterval, (c, d) ∈ continuousChordRelation f ∧
      a < c ∧ c < b ∧ b < d ∧ (d : ℝ) - a < 1 := by
  set m := Coding.intervalMin f a b with hm
  obtain ⟨r, hr, hfr⟩ := Coding.exists_intervalMin f a b
  rw [uIcc_of_le hab] at hr
  set l := (m + f b) / 2 with hl
  have hml : m < l := by linarith
  have hlb : l < f b := by linarith
  have h1 : f 1 < l := by rw [← hloop]; linarith [hmin r]
  let S := {t : unitInterval | a ≤ t ∧ t ≤ b ∧ f t ≤ l}
  obtain ⟨c, hcS, hcmax⟩ := (isClosed_sublevel_between f a b l).isCompact.exists_isGreatest
    ⟨r, hr.1, hr.2, by rw [← hfr]; exact hml.le⟩
  have habove (u : unitInterval) (hcu : c ≤ u) (hub : u ≤ b) : l ≤ f u := by
    by_contra hlt
    have hu : u ≤ c := hcmax ⟨hcS.1.trans hcu, hub, (lt_of_not_ge hlt).le⟩
    have huc : u = c := le_antisymm hu hcu
    obtain ⟨t, ⟨hct, htb⟩, hft⟩ := exists_eq_of_le_of_le f hcS.2.1 hcS.2.2 hlb.le
    have htc : t = c := le_antisymm (hcmax ⟨hcS.1.trans hct, htb, hft.le⟩) hct
    rw [htc, ← huc] at hft
    exact hlt hft.ge
  have hfc : f c = l := le_antisymm hcS.2.2 (habove c le_rfl hcS.2.1)
  have hac : a < c := by
    refine lt_of_le_of_ne hcS.1 fun hac => ?_
    have hrc : r ≤ c := hcmax ⟨hr.1, hr.2, by rw [← hfr]; exact hml.le⟩
    have hra : r = a := le_antisymm (hrc.trans hac.ge) hr.1
    rw [← hra] at hac
    rw [← hac, ← hfr] at hfc
    linarith
  have hcb : c < b := lt_of_le_of_ne hcS.2.1 fun hcb => by rw [hcb] at hfc; linarith
  obtain ⟨d, hdT, hdmin⟩ :=
    ((isClosed_le continuous_const continuous_id).inter
      (isClosed_le f.continuous continuous_const) :
      IsClosed {t : unitInterval | b ≤ t ∧ f t ≤ l}).isCompact.exists_isLeast
      ⟨1, unitInterval.le_one', h1.le⟩
  have habove' (u : unitInterval) (hbu : b ≤ u) (hud : u ≤ d) : l ≤ f u := by
    by_contra hlt
    have hdu : d ≤ u := hdmin ⟨hbu, (lt_of_not_ge hlt).le⟩
    have hud' : u = d := le_antisymm hud hdu
    obtain ⟨t, ⟨hbt, htd⟩, hft⟩ := exists_eq_of_ge_of_ge f hdT.1 hlb.le hdT.2
    have htd' : t = d := le_antisymm htd (hdmin ⟨hbt, hft.le⟩)
    rw [htd', ← hud'] at hft
    exact hlt hft.ge
  have hfd : f d = l := le_antisymm hdT.2 (habove' d hdT.1 le_rfl)
  have hbd : b < d := lt_of_le_of_ne hdT.1 fun hbd => by rw [← hbd] at hfd; linarith
  have hd1 : (d : ℝ) < 1 := by
    refine lt_of_le_of_ne d.2.2 fun hd => ?_
    have : d = 1 := Subtype.ext hd
    rw [this] at hfd
    linarith
  refine ⟨c, d, ?_, hac, hcb, hbd, by linarith [a.2.1]⟩
  have hcd : c ≤ d := (hcb.trans hbd).le
  refine (mem_continuousChordRelation_of_le hcd).mpr ⟨hfc.trans hfd.symm, ?_⟩
  apply le_antisymm _ (Coding.intervalMin_le_left f c d)
  apply Coding.le_intervalMin
  intro u hu
  rw [uIcc_of_le hcd] at hu
  rw [hfc]
  rcases le_total u b with hub | hbu
  · exact habove u hu.1 hub
  · exact habove' u hbu hu.2

/-- If the left endpoint is above the interval minimum, a minimality chord crosses `(a, b)`
from the left to inside. -/
private theorem exists_crossing_left (f : C(unitInterval, ℝ))
    (hmin : ∀ t : unitInterval, f 0 ≤ f t) {a b : unitInterval} (hab : a ≤ b)
    (ha : Coding.intervalMin f a b < f a) :
    ∃ c d : unitInterval, (d, c) ∈ continuousChordRelation f ∧
      d < a ∧ a < c ∧ c < b ∧ (b : ℝ) - d < 1 := by
  set m := Coding.intervalMin f a b with hm
  obtain ⟨r, hr, hfr⟩ := Coding.exists_intervalMin f a b
  rw [uIcc_of_le hab] at hr
  set l := (m + f a) / 2 with hl
  have hml : m < l := by linarith
  have hla : l < f a := by linarith
  have h0 : f 0 < l := by linarith [hmin r]
  obtain ⟨c, hcS, hcmin⟩ := (isClosed_sublevel_between f a b l).isCompact.exists_isLeast
    ⟨r, hr.1, hr.2, by rw [← hfr]; exact hml.le⟩
  have habove (u : unitInterval) (hau : a ≤ u) (huc : u ≤ c) : l ≤ f u := by
    by_contra hlt
    have hcu : c ≤ u := hcmin ⟨hau, huc.trans hcS.2.1, (lt_of_not_ge hlt).le⟩
    have huc' : u = c := le_antisymm huc hcu
    obtain ⟨t, ⟨hat, htc⟩, hft⟩ := exists_eq_of_ge_of_ge f hcS.1 hla.le hcS.2.2
    have htc' : t = c := le_antisymm htc (hcmin ⟨hat, htc.trans hcS.2.1, hft.le⟩)
    rw [htc', ← huc'] at hft
    exact hlt hft.ge
  have hfc : f c = l := le_antisymm hcS.2.2 (habove c hcS.1 le_rfl)
  have hac : a < c := lt_of_le_of_ne hcS.1 fun hac => by rw [← hac] at hfc; linarith
  have hcb : c < b := by
    refine lt_of_le_of_ne hcS.2.1 fun hcb => ?_
    have hcr : c ≤ r := hcmin ⟨hr.1, hr.2, by rw [← hfr]; exact hml.le⟩
    have hrb : r = b := le_antisymm hr.2 (hcb ▸ hcr)
    rw [hcb, ← hrb, ← hfr] at hfc
    linarith
  obtain ⟨d, hdT, hdmax⟩ :=
    ((isClosed_le continuous_id continuous_const).inter
      (isClosed_le f.continuous continuous_const) :
      IsClosed {t : unitInterval | t ≤ a ∧ f t ≤ l}).isCompact.exists_isGreatest
      ⟨0, unitInterval.nonneg', h0.le⟩
  have habove' (u : unitInterval) (hdu : d ≤ u) (hua : u ≤ a) : l ≤ f u := by
    by_contra hlt
    have hud : u ≤ d := hdmax ⟨hua, (lt_of_not_ge hlt).le⟩
    have hud' : u = d := le_antisymm hud hdu
    obtain ⟨t, ⟨hdt, hta⟩, hft⟩ := exists_eq_of_le_of_le f hdT.1 hdT.2 hla.le
    have htd : t = d := le_antisymm (hdmax ⟨hta, hft.le⟩) hdt
    rw [htd, ← hud'] at hft
    exact hlt hft.ge
  have hfd : f d = l := le_antisymm hdT.2 (habove' d le_rfl hdT.1)
  have hda : d < a := lt_of_le_of_ne hdT.1 fun hda => by rw [hda] at hfd; linarith
  have hd0 : (0 : ℝ) < d := by
    refine lt_of_le_of_ne d.2.1 fun hd => ?_
    have : d = 0 := Subtype.ext hd.symm
    rw [this] at hfd
    linarith
  refine ⟨c, d, ?_, hda, hac, hcb, by linarith [b.2.2]⟩
  have hdc : d ≤ c := (hda.trans hac).le
  refine (mem_continuousChordRelation_of_le hdc).mpr ⟨hfd.trans hfc.symm, ?_⟩
  apply le_antisymm _ (Coding.intervalMin_le_left f d c)
  apply Coding.le_intervalMin
  intro u hu
  rw [uIcc_of_le hdc] at hu
  rw [hfd]
  rcases le_total u a with hua | hau
  · exact habove' u hu.1 hua
  · exact habove u hau hu.2

/-- For an excursion-like path, a chord compatible with every minimality chord is itself a
minimality chord, provided its endpoints are ordered. -/
private theorem mem_of_compatible (f : C(unitInterval, ℝ)) (hloop : f 0 = f 1)
    (hmin : ∀ t : unitInterval, f 0 ≤ f t) {a b : unitInterval} (hab : a ≤ b)
    (hp : ∀ q ∈ continuousChordRelation f, NonCrossingPair (a, b) q) :
    (a, b) ∈ continuousChordRelation f := by
  by_contra hnot
  rw [mem_continuousChordRelation_of_le hab] at hnot
  have hma : Coding.intervalMin f a b ≤ f a := Coding.intervalMin_le_left f a b
  have hmb : Coding.intervalMin f a b ≤ f b := Coding.intervalMin_le_right f a b
  by_cases hb : Coding.intervalMin f a b < f b
  · obtain ⟨c, d, hcd, hac, hcb, hbd, hda⟩ := exists_crossing_right f hloop hmin hab hb
    exact not_nonCrossingPair_of_alternating hac hcb hbd hda (hp (c, d) hcd)
  · have hb' : f b = Coding.intervalMin f a b := le_antisymm (le_of_not_gt hb) hmb
    have ha : Coding.intervalMin f a b < f a := by
      refine lt_of_le_of_ne hma fun ha => hnot ⟨?_, ha.symm⟩
      rw [← ha, hb']
    obtain ⟨c, d, hdc, hda, hac, hcb, hbd⟩ := exists_crossing_left f hmin hab ha
    exact not_nonCrossingPair_of_alternating hda hac hcb hbd
      (nonCrossingPair_comm (hp (d, c) hdc))

/-- For a path whose common endpoint value is its global minimum, every chord compatible with all
minimality chords lies in the raw coded set. -/
theorem chord_subset_codedSet_of_compatible (f : C(unitInterval, ℝ)) (hloop : f 0 = f 1)
    (hmin : ∀ t : unitInterval, f 0 ≤ f t) (p : unitInterval × unitInterval)
    (hp : ∀ q ∈ continuousChordRelation f, NonCrossingPair p q) :
    chord p.1 p.2 ⊆ codedSet (continuousChordRelation f) := by
  obtain ⟨a, b⟩ := p
  have hmem : (a, b) ∈ continuousChordRelation f := by
    rcases le_total a b with hab | hba
    · exact mem_of_compatible f hloop hmin hab hp
    · exact (continuousChordRelation_symm f).mp
        (mem_of_compatible f hloop hmin hba fun q hq => nonCrossingPair_swap_left (hp q hq))
  intro z hz
  exact Or.inr (mem_iUnion₂.mpr ⟨(a, b), hmem, hz⟩)

end BrownianAux
end BGW.Laminations
