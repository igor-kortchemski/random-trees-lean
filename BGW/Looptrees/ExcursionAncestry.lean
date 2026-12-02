/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.LoopExcursion
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Order.OrderClosed

/-!
# Ancestry in a loop excursion

The chronological ancestral order of a loop excursion, its coordinates, and the greatest
common ancestor obtained as the supremum of the common ancestors.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical
open BGW.Skorokhod

namespace BGW.Looptrees

/-- `I_s^t` (home ExcursionAncestry.lean), used only with `s ≤ t`; no assertions about an empty
interval ([CurienKortchemski2014] l. 339). -/
def excursionInf (f : D 1 ℝ) (s t : unitInterval) : ℝ := sInf (f '' Icc s t)

/-- The chronological ancestral partial order ([CurienKortchemski2014] l. 347–350). -/
def excursionAncestor (f : D 1 ℝ) (s t : unitInterval) : Prop :=
  s ≤ t ∧ Function.leftLim f s ≤ excursionInf f s t

/-- Raw `x_r^t`, meaningful on ancestors; in particular `x_t^t = Δ_t` ([CurienKortchemski2014] l.
360). -/
def excursionAncestorCoord (f : D 1 ℝ) (r t : unitInterval) : ℝ :=
  excursionInf f r t - Function.leftLim f r

/-- Total coordinate `p_r(t)`; zero before r and truncated below zero ([CurienKortchemski2014] l.
360). -/
def excursionTotalCoord (f : D 1 ℝ) (r t : unitInterval) : ℝ :=
  if r ≤ t then max (excursionAncestorCoord f r t) 0 else 0

private theorem excursionImage_nonempty (f : D 1 ℝ) {s t : unitInterval} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty := by
  exact ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private theorem excursionImage_bddBelow (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (s t : unitInterval) : BddBelow (f '' Icc s t) := by
  refine ⟨0, ?_⟩
  rintro y ⟨u, hu, rfl⟩
  exact hf.2.2.1 u

private theorem excursionInf_le (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {s t u : unitInterval} (hu : u ∈ Icc s t) : excursionInf f s t ≤ f u := by
  exact csInf_le (excursionImage_bddBelow f hf s t) ⟨u, hu, rfl⟩

private theorem le_excursionInf (f : D 1 ℝ) {s t : unitInterval} (hst : s ≤ t)
    {c : ℝ} (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ excursionInf f s t := by
  apply le_csInf (excursionImage_nonempty f hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

private theorem excursionInf_mono_left (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {r s t : unitInterval} (hrs : r ≤ s) (hst : s ≤ t) :
    excursionInf f r t ≤ excursionInf f s t := by
  apply le_excursionInf f hst
  intro u hu
  exact excursionInf_le f hf ⟨hrs.trans hu.1, hu.2⟩

private theorem excursionInf_self (f : D 1 ℝ) (t : unitInterval) :
    excursionInf f t t = f t := by
  simp [excursionInf]

private theorem leftLim_zero (f : D 1 ℝ) :
    Function.leftLim f 0 = f 0 := by
  exact leftLim_eq_of_isBot (fun b => b.2.1)

private theorem tendsto_leftLim_of_le (f : D 1 ℝ) {a : unitInterval}
    {u : ℕ → unitInterval} (hua : Tendsto u atTop (𝓝 a)) (hua_le : ∀ n, u n ≤ a) :
    Tendsto (fun n => Function.leftLim f (u n)) atTop (𝓝 (Function.leftLim f a)) := by
  apply (continuousWithinAt_leftLim_Iic ((isCadlag f).tendsto_nhdsLT_leftLim a)).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hua, Eventually.of_forall hua_le⟩

private theorem excursionInf_le_leftLim (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {r s : unitInterval} (hrs : r < s) :
    excursionInf f r s ≤ Function.leftLim f s := by
  obtain ⟨u, hu, hu_mem, hua⟩ := exists_seq_strictMono_tendsto' hrs
  have hwithin : Tendsto u atTop (𝓝[Iio s] s) := by
    exact tendsto_nhdsWithin_iff.mpr
      ⟨hua, Eventually.of_forall fun n => (hu_mem n).2⟩
  apply ge_of_tendsto (((isCadlag f).tendsto_nhdsLT_leftLim s).comp hwithin)
  apply Eventually.of_forall
  intro n
  exact csInf_le (excursionImage_bddBelow f hf r s)
    ⟨u n, ⟨(hu_mem n).1.le, (hu_mem n).2.le⟩, rfl⟩

/-- Reflexivity of ancestry ([CurienKortchemski2014] l. 347–350). -/
theorem excursionAncestor_refl (f : D 1 ℝ) (hf : IsLoopExcursion f) (t : unitInterval) :
    excursionAncestor f t t := by
  exact ⟨le_rfl, by simpa [excursionInf_self] using hf.2.2.2 t⟩

/-- Antisymmetry of ancestry ([CurienKortchemski2014] l. 347–350). -/
theorem excursionAncestor_antisymm (f : D 1 ℝ) (s t : unitInterval)
    (hst : excursionAncestor f s t) (hts : excursionAncestor f t s) : s = t := by
  exact le_antisymm hst.1 hts.1

/-- Transitivity of ancestry ([CurienKortchemski2014] l. 347–350). -/
theorem excursionAncestor_trans (f : D 1 ℝ) (hf : IsLoopExcursion f) (r s t : unitInterval)
    (hrs : excursionAncestor f r s) (hst : excursionAncestor f s t) :
    excursionAncestor f r t := by
  by_cases h : r = s
  · simpa [h] using hst
  · refine ⟨hrs.1.trans hst.1, le_excursionInf f (hrs.1.trans hst.1) ?_⟩
    intro u hu
    by_cases hus : u ≤ s
    · exact hrs.2.trans (excursionInf_le f hf ⟨hu.1, hus⟩)
    · have hi := (excursionInf_le_leftLim f hf (lt_of_le_of_ne hrs.1 h)).trans hst.2
      exact hrs.2.trans (hi.trans
        (excursionInf_le f hf (s := s) (t := t) ⟨le_of_not_ge hus, hu.2⟩))

/-- Zero is ancestor of every time ([CurienKortchemski2014] l. 347–350). -/
theorem excursionAncestor_zero (f : D 1 ℝ) (hf : IsLoopExcursion f) (t : unitInterval) :
    excursionAncestor f 0 t := by
  refine ⟨zero_le, ?_⟩
  rw [leftLim_zero, hf.1]
  exact le_excursionInf f (zero_le) fun u hu => hf.2.2.1 u

/-- Ancestors of one time form a chronological chain ([CurienKortchemski2014] l. 400–405). -/
theorem excursionAncestor_chain (f : D 1 ℝ) (hf : IsLoopExcursion f) (a b t : unitInterval)
    (hat : excursionAncestor f a t) (hbt : excursionAncestor f b t) (hab : a ≤ b) :
    excursionAncestor f a b := by
  refine ⟨hab, le_excursionInf f hab ?_⟩
  intro u hu
  exact hat.2.trans (excursionInf_le f hf ⟨hu.1, hu.2.trans hbt.1⟩)

/-- Raw coordinate bounds for ancestors ([CurienKortchemski2014] l. 360). -/
theorem excursionAncestorCoord_mem (f : D 1 ℝ) (hf : IsLoopExcursion f) (r t : unitInterval)
    (hrt : excursionAncestor f r t) : excursionAncestorCoord f r t ∈ Icc 0 (excursionJump f r) := by
  refine ⟨sub_nonneg.mpr hrt.2, ?_⟩
  exact sub_le_sub_right (excursionInf_le f hf ⟨le_rfl, hrt.1⟩) _

/-- Total coordinates agree with raw coordinates on ancestors, vanish elsewhere,
and stay in the circle domain; self-coordinates stay raw ([CurienKortchemski2014] l. 360,375). -/
theorem excursionTotalCoord_spec (f : D 1 ℝ) (hf : IsLoopExcursion f) (r t : unitInterval) :
    excursionTotalCoord f r t ∈ Icc 0 (excursionJump f r) ∧
    (excursionAncestor f r t → excursionTotalCoord f r t = excursionAncestorCoord f r t) ∧
    (¬ excursionAncestor f r t → excursionTotalCoord f r t = 0) ∧
    excursionTotalCoord f t t = excursionJump f t := by
  have hself : excursionTotalCoord f t t = excursionJump f t := by
    simp [excursionTotalCoord, excursionAncestorCoord, excursionInf_self, excursionJump,
      sub_nonneg.mpr (hf.2.2.2 t)]
  by_cases hrt : r ≤ t
  · have htotal : excursionTotalCoord f r t = max (excursionAncestorCoord f r t) 0 := by
      simp [excursionTotalCoord, hrt]
    by_cases hanc : excursionAncestor f r t
    · have hmem := excursionAncestorCoord_mem f hf r t hanc
      refine ⟨?_, fun _ => ?_, fun hn => (hn hanc).elim, hself⟩
      · rw [htotal]
        exact ⟨le_max_right _ _, max_le hmem.2 ((excursionJump_nonneg f hf).1 r)⟩
      · rw [htotal, max_eq_left hmem.1]
    · have hnot : ¬ Function.leftLim f r ≤ excursionInf f r t := fun h => hanc ⟨hrt, h⟩
      have hraw : excursionAncestorCoord f r t ≤ 0 :=
        (sub_neg.mpr (lt_of_not_ge hnot)).le
      refine ⟨?_, fun h => (hanc h).elim, fun _ => ?_, hself⟩
      · rw [htotal, max_eq_right hraw]
        exact ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩
      · rw [htotal, max_eq_right hraw]
  · have hanc : ¬ excursionAncestor f r t := fun h => hrt h.1
    have htotal : excursionTotalCoord f r t = 0 := by simp [excursionTotalCoord, hrt]
    rw [htotal]
    exact ⟨⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩, fun h => (hanc h).elim,
      fun _ => rfl, hself⟩

private theorem commonAncestor_sSup_spec (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (s t : unitInterval) :
    excursionAncestor f (sSup {a | excursionAncestor f a s ∧ excursionAncestor f a t}) s ∧
    excursionAncestor f (sSup {a | excursionAncestor f a s ∧ excursionAncestor f a t}) t ∧
    ∀ b, excursionAncestor f b s → excursionAncestor f b t →
      excursionAncestor f b (sSup {a | excursionAncestor f a s ∧ excursionAncestor f a t}) := by
  let C := {a | excursionAncestor f a s ∧ excursionAncestor f a t}
  let a := sSup C
  have hCne : C.Nonempty := ⟨0, excursionAncestor_zero f hf s, excursionAncestor_zero f hf t⟩
  have hCbdd : BddAbove C := by
    refine ⟨min s t, ?_⟩
    intro b hb
    exact le_min hb.1.1 hb.2.1
  have hb_le (b : unitInterval) (hb : b ∈ C) : b ≤ a := le_csSup hCbdd hb
  have ha_min : a ≤ min s t := by
    apply csSup_le hCne
    intro b hb
    exact le_min hb.1.1 hb.2.1
  have has : a ≤ s := ha_min.trans (min_le_left _ _)
  have hat : a ≤ t := ha_min.trans (min_le_right _ _)
  obtain ⟨u, hu, hua, huC⟩ := exists_seq_tendsto_sSup hCne hCbdd
  have hua_le (n : ℕ) : u n ≤ a := hb_le (u n) (huC n)
  have htend : Tendsto (fun n => Function.leftLim f (u n)) atTop
      (𝓝 (Function.leftLim f a)) := tendsto_leftLim_of_le f hua hua_le
  have hsa : Function.leftLim f a ≤ excursionInf f a s := by
    apply le_of_tendsto htend
    apply Eventually.of_forall
    intro n
    exact (huC n).1.2.trans (excursionInf_mono_left f hf (hua_le n) has)
  have hta : Function.leftLim f a ≤ excursionInf f a t := by
    apply le_of_tendsto htend
    apply Eventually.of_forall
    intro n
    exact (huC n).2.2.trans (excursionInf_mono_left f hf (hua_le n) hat)
  have haCs : excursionAncestor f a s := ⟨has, hsa⟩
  have haCt : excursionAncestor f a t := ⟨hat, hta⟩
  change excursionAncestor f a s ∧ excursionAncestor f a t ∧
    ∀ b, excursionAncestor f b s → excursionAncestor f b t → excursionAncestor f b a
  refine ⟨haCs, haCt, ?_⟩
  intro b hbs hbt
  exact excursionAncestor_chain f hf b a s hbs haCs (hb_le b ⟨hbs, hbt⟩)

/-- Existence of a greatest common ancestor in the ancestral order ([CurienKortchemski2014] l. 350).
-/
theorem excursionAncestor_exists_greatest (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (s t : unitInterval) : ∃ a, excursionAncestor f a s ∧ excursionAncestor f a t ∧
      ∀ b, excursionAncestor f b s → excursionAncestor f b t → excursionAncestor f b a := by
  exact ⟨sSup {a | excursionAncestor f a s ∧ excursionAncestor f a t},
    commonAncestor_sSup_spec f hf s t⟩

/-- Canonical LCA: chronological supremum of common ancestors ([CurienKortchemski2014] l. 350). -/
def excursionLCA (f : D 1 ℝ) (s t : unitInterval) : unitInterval :=
  sSup {a | excursionAncestor f a s ∧ excursionAncestor f a t}

/-- The explicit LCA body has the greatest-common-ancestor property ([CurienKortchemski2014] l.
350). -/
theorem excursionLCA_spec (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t : unitInterval) :
    excursionAncestor f (excursionLCA f s t) s ∧ excursionAncestor f (excursionLCA f s t) t ∧
    ∀ b, excursionAncestor f b s → excursionAncestor f b t →
      excursionAncestor f b (excursionLCA f s t) := by
  exact commonAncestor_sSup_spec f hf s t

/-- LCA infimum identity for chronologically ordered distinct times ([CurienKortchemski2014] l.
408). -/
theorem excursionInf_lca_eq (f : D 1 ℝ) (hf : IsLoopExcursion f) (s t : unitInterval)
    (hst : s < t) : excursionInf f (excursionLCA f s t) t = excursionInf f s t := by
  obtain ⟨haS, haT, hmax⟩ := excursionLCA_spec f hf s t
  apply le_antisymm
  · exact excursionInf_mono_left f hf haS.1 hst.le
  · by_contra hnot
    have hlt : excursionInf f (excursionLCA f s t) t < excursionInf f s t :=
      lt_of_not_ge hnot
    obtain ⟨y, ⟨u, hu, rfl⟩, hyu⟩ := exists_lt_of_csInf_lt
      (excursionImage_nonempty f (haS.1.trans hst.le)) hlt
    have hus : u < s := by
      apply lt_of_not_ge
      intro hsu
      have hlow := excursionInf_le f hf (s := s) (t := t) ⟨hsu, hu.2⟩
      linarith
    let l := (f u + excursionInf f s t) / 2
    have hful : f u < l := by dsimp [l]; linarith
    have hls : l < excursionInf f s t := by dsimp [l]; linarith
    let L := {v : unitInterval | u ≤ v ∧ v ≤ s ∧ f v ≤ l}
    have hLne : L.Nonempty := ⟨u, le_rfl, hus.le, hful.le⟩
    have hLbdd : BddAbove L := ⟨s, fun v hv => hv.2.1⟩
    let b := sSup L
    have hub : u ≤ b := le_csSup hLbdd ⟨le_rfl, hus.le, hful.le⟩
    have hbs : b ≤ s := by
      apply csSup_le hLne
      intro v hv
      exact hv.2.1
    obtain ⟨w, hw, hwa, hwL⟩ := exists_seq_tendsto_sSup hLne hLbdd
    have hwb (n : ℕ) : w n ≤ b := le_csSup hLbdd (hwL n)
    have htend : Tendsto (fun n => Function.leftLim f (w n)) atTop
        (𝓝 (Function.leftLim f b)) := tendsto_leftLim_of_le f hwa hwb
    have hbLeft : Function.leftLim f b ≤ l := by
      apply le_of_tendsto htend
      exact Eventually.of_forall fun n => (hf.2.2.2 (w n)).trans (hwL n).2.2
    have hRight (v : unitInterval) (hbv : b < v) (hvs : v ≤ s) : l < f v := by
      by_contra! hvf
      have hvL : v ∈ L := ⟨hub.trans hbv.le, hvs, hvf⟩
      exact (not_le_of_gt hbv) (le_csSup hLbdd hvL)
    have hbValue : l ≤ f b := by
      by_cases hbeq : b = s
      · rw [hbeq]
        have hlow := excursionInf_le f hf (s := s) (t := t) ⟨le_rfl, hst.le⟩
        linarith
      · have hbslt : b < s := lt_of_le_of_ne hbs hbeq
        have hnebot : NeBot (𝓝[Ioi b] b) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioi'
            (Set.Ioi_nonempty.mpr (not_isMax_iff.mpr ⟨s, hbslt⟩))]
          exact Set.mem_Ici.mpr le_rfl
        apply ge_of_tendsto (hx := hnebot) ((isCadlag f).isRightContinuous b)
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hbslt)] with v hbv hvs
        exact (hRight v hbv hvs.le).le
    have hbValueS : ∀ v ∈ Icc b s, l ≤ f v := by
      intro v hv
      rcases eq_or_lt_of_le hv.1 with rfl | hbv
      · exact hbValue
      · exact (hRight v hbv hv.2).le
    have hbAncS : excursionAncestor f b s :=
      ⟨hbs, hbLeft.trans (le_excursionInf f hbs hbValueS)⟩
    have hbValueT : ∀ v ∈ Icc b t, l ≤ f v := by
      intro v hv
      by_cases hvs : v ≤ s
      · exact hbValueS v ⟨hv.1, hvs⟩
      · have hlow := excursionInf_le f hf (s := s) (t := t) ⟨le_of_not_ge hvs, hv.2⟩
        linarith
    have hbAncT : excursionAncestor f b t :=
      ⟨hbs.trans hst.le, hbLeft.trans (le_excursionInf f (hbs.trans hst.le) hbValueT)⟩
    have hba : b ≤ excursionLCA f s t := (hmax b hbAncS hbAncT).1
    have hab : excursionLCA f s t < b := by
      by_contra! hle
      have hbu : b ≤ u := hle.trans hu.1
      have hubeq : u = b := le_antisymm hub hbu
      have hval : f u < f b := hful.trans_le hbValue
      exact (ne_of_lt hval) (congrArg f hubeq)
    exact (not_le_of_gt hab) hba

end BGW.Looptrees
