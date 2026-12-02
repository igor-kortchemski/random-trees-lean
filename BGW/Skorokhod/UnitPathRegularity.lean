/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.JumpMatching
public import BGW.Skorokhod.UnitWindowInf
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Regularity of càdlàg paths on the unit interval

The window infimum, regularity predicates H0–H4, and window estimates used in
stable excursion and chord coding arguments. The declarations retain their
original namespace for compatibility with the lamination modules.
-/

@[expose] public section

open Set Filter Topology
open BGW.Skorokhod

namespace BGW.Laminations

/-- The infimum of a càdlàg path over the unit-interval times in the real window `[a,b]`.
For `a ≤ b`, this is the real-endpoint counterpart of `BGW.Looptrees.excursionInf` and
`BGW.Skorokhod.windowInf`. Windows meeting `[0,1]` are then nonempty, while windows disjoint from
`[0,1]` have the totalized real value `sInf ∅ = 0`. Reversed windows (`b < a`) are empty and
likewise have infimum `0`. -/
noncomputable abbrev cadlagWindowInf (Z : D 1 ℝ) (a b : ℝ) : ℝ :=
  BGW.Skorokhod.unitWindowInf Z a b

private theorem bddBelow_window (Z : D 1 ℝ) (a b : ℝ) :
    BddBelow (Z '' {t : unitInterval | (t : ℝ) ∈ Set.Icc a b}) :=
  (isBounded_range Z).bddBelow.mono (Set.image_subset_range _ _)

/-- A value at a time in a window is an upper bound for that window's infimum. No nonemptiness
side condition is needed, since the supplied time witnesses it. The image of the window is bounded
below because a càdlàg path on the compact `[0,1]` has bounded range, so `sInf` is the genuine
infimum and not the junk value `0`. -/
theorem cadlagWindowInf_le (Z : D 1 ℝ) {a b : ℝ} {t : unitInterval}
    (ht : (t : ℝ) ∈ Set.Icc a b) : cadlagWindowInf Z a b ≤ Z t := by
  exact csInf_le (bddBelow_window Z a b) ⟨t, ht, rfl⟩

/-- A pointwise lower bound on a nonempty window bounds its infimum. The nonempty hypothesis fences
the `sInf ∅ = 0` junk case. -/
theorem le_cadlagWindowInf (Z : D 1 ℝ) {a b c : ℝ}
    (hne : {t : unitInterval | (t : ℝ) ∈ Set.Icc a b}.Nonempty)
    (hbound : ∀ t : unitInterval, (t : ℝ) ∈ Set.Icc a b → c ≤ Z t) :
    c ≤ cadlagWindowInf Z a b := by
  exact le_csInf (hne.image Z) (by rintro _ ⟨t, ht, rfl⟩; exact hbound t ht)

/-- H0: nonzero signed jumps of the càdlàg path occur at a dense set of unit-interval times.
The jump at time zero is zero, because `leftLim Z 0 = Z 0`. -/
def DenseJumpTimes (Z : D 1 ℝ) : Prop :=
  Dense {s | pathJump Z s ≠ 0}

/-- H1: for every `s < t`, at most one time in the open interval `(s,t)` attains the infimum
of `Z` over the closed window `[s,t]` (`cadlagWindowInf Z s t`). Endpoints `s` and `t` are not
counted as candidate minimizers but are still included in the window infimum, as in Proposition 2.9.
-/
def DistinctIntervalMinima (Z : D 1 ℝ) : Prop :=
  ∀ s t : unitInterval, s < t →
    ∀ ⦃r₁ r₂ : unitInterval⦄,
      r₁ ∈ Set.Ioo s t → Z r₁ = cadlagWindowInf Z s t →
      r₂ ∈ Set.Ioo s t → Z r₂ = cadlagWindowInf Z s t → r₁ = r₂

/-- H2: after a positive jump at an interior time, every admissible positive right window has
infimum strictly below the value at the jump. -/
def DropsAfterPositiveJump (Z : D 1 ℝ) : Prop :=
  ∀ t : unitInterval, 0 < t → t < 1 → 0 < Z t - Function.leftLim Z t →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 - (t : ℝ) → cadlagWindowInf Z t (t + ε) < Z t

/-- H3: before a positive jump at an interior time, every admissible positive left window has
infimum strictly below the left limit at the jump. -/
def DropsBeforePositiveJump (Z : D 1 ℝ) : Prop :=
  ∀ t : unitInterval, 0 < t → t < 1 → 0 < Z t - Function.leftLim Z t →
    ∀ ε : ℝ, 0 < ε → ε ≤ (t : ℝ) →
      cadlagWindowInf Z (t - ε) t < Function.leftLim Z t

/-- H4: at an interior local minimum `t`, the supremum `s` of earlier times strictly below `Z t`
is a positive-jump time whose left limit is strictly below `Z t`. The empty previous-lower set has
`sSup ∅ = ⊥ = 0`; under `Z 0 = 0` and `0 < Z t`, it contains `0` and is nonempty. -/
def JumpsBeforeLocalMinimum (Z : D 1 ℝ) : Prop :=
  ∀ t : unitInterval, 0 < t → t < 1 → IsLocalMin Z t →
    let s := sSup {r : unitInterval | r ≤ t ∧ Z r < Z t}
    0 < Z s - Function.leftLim Z s ∧ Function.leftLim Z s < Z t

/-- If a window infimum is strictly below a level, some time in the window has value below
that level. The nonempty hypothesis excludes the totalized empty-window value. -/
theorem exists_cadlagWindow_value_lt (Z : D 1 ℝ) {a b c : ℝ}
    (hne : {t : unitInterval | (t : ℝ) ∈ Set.Icc a b}.Nonempty)
    (h : cadlagWindowInf Z a b < c) :
    ∃ r : unitInterval, (r : ℝ) ∈ Set.Icc a b ∧ Z r < c := by
  obtain ⟨x, ⟨r, hr, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (hne.image Z) h
  exact ⟨r, hr, hx⟩

/-- Under nonnegative jumps and H3, the infimum over a nonempty compact real window is attained.
At time one, the endpoint and strict-positivity hypotheses rule out the exceptional
positive jump. -/
theorem exists_eq_cadlagWindowInf (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z) {a b : ℝ}
    (hne : {t : unitInterval | (t : ℝ) ∈ Set.Icc a b}.Nonempty) :
    ∃ r : unitInterval, (r : ℝ) ∈ Set.Icc a b ∧
      Z r = cadlagWindowInf Z a b := by
  let S : Set unitInterval := {t | (t : ℝ) ∈ Set.Icc a b}
  let A : Set ℝ := Z '' S
  have hbdd : BddBelow A :=
    (isBounded_range Z).bddBelow.mono (Set.image_subset_range _ _)
  obtain ⟨y, _, hy, hyA⟩ := exists_seq_tendsto_sInf (hne.image Z) hbdd
  let v : ℕ → unitInterval := fun n => Classical.choose (hyA n)
  have hvS (n : ℕ) : v n ∈ S := (Classical.choose_spec (hyA n)).1
  have hvy (n : ℕ) : Z (v n) = y n := (Classical.choose_spec (hyA n)).2
  obtain ⟨r, φ, hφ, hvr⟩ := SeqCompactSpace.tendsto_subseq v
  have hSclosed : IsClosed S := isClosed_Icc.preimage continuous_subtype_val
  have hrS : r ∈ S := hSclosed.mem_of_tendsto hvr (Eventually.of_forall (fun n => hvS (φ n)))
  have hseq : Tendsto (fun n => Z (v (φ n))) atTop
      (𝓝 (cadlagWindowInf Z a b)) := by
    change Tendsto (fun n => Z (v (φ n))) atTop (𝓝 (sInf A))
    simpa only [hvy, Function.comp_def, A, S] using hy.comp hφ.tendsto_atTop
  by_cases hleft : ∃ᶠ n in atTop, v (φ n) < r
  · obtain ⟨ψ, hψ, hψleft⟩ := extraction_of_frequently_atTop hleft
    have hleftlim : Function.leftLim Z r = cadlagWindowInf Z a b := by
      apply tendsto_nhds_unique ((isCadlag Z).tendsto_nhdsLT_leftLim r |>.comp ?_)
        (hseq.comp hψ.tendsto_atTop)
      exact tendsto_nhdsWithin_iff.mpr ⟨hvr.comp hψ.tendsto_atTop,
        Eventually.of_forall hψleft⟩
    by_cases hpos : 0 < Z r - Function.leftLim Z r
    · exfalso
      have hn := hψleft 0
      have har : a < (r : ℝ) := lt_of_le_of_lt (hvS (φ (ψ 0))).1 hn
      have hr0 : 0 < r := by
        have hr0' : (0 : ℝ) < r := (v (φ (ψ 0))).property.1.trans_lt hn
        exact_mod_cast hr0'
      have hr1 : r < 1 := by
        by_contra hr
        have hr' : r = 1 := top_unique (not_lt.mp hr)
        subst r
        have hnonneg : 0 ≤ Function.leftLim Z 1 := by
          let _ := nhdsLT_neBot_of_exists_lt ⟨v (φ (ψ 0)), hn⟩
          apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim 1)
          filter_upwards [Ioo_mem_nhdsLT hn] with q hq
          exact (hZpos q (bot_le.trans_lt hq.1) hq.2).le
        rw [hZ1] at hpos
        linarith
      let ε := min ((r : ℝ) - a) r
      have hε : 0 < ε := lt_min (sub_pos.mpr har) (by exact_mod_cast hr0)
      have hεr : ε ≤ (r : ℝ) := min_le_right _ _
      have hdrop := hbefore r hr0 hr1 hpos ε hε hεr
      have haLower : a ≤ (r : ℝ) - ε := by
        dsimp [ε]
        rcases le_total ((r : ℝ) - a) r with hle | hle
        · rw [min_eq_left hle]
          ring_nf
          exact le_rfl
        · rw [min_eq_right hle]
          have ha0 : a ≤ 0 := by linarith
          linarith
      have hlower : cadlagWindowInf Z a b ≤
          cadlagWindowInf Z ((r : ℝ) - ε) r := by
        apply le_cadlagWindowInf Z ⟨r, by simp [hε.le]⟩
        intro q hq
        apply csInf_le hbdd
        exact ⟨q, ⟨haLower.trans hq.1, hq.2.trans hrS.2⟩, rfl⟩
      rw [← hleftlim] at hlower
      exact (not_lt_of_ge hlower) hdrop
    · refine ⟨r, hrS, ?_⟩
      have hge : Function.leftLim Z r ≤ Z r := hjump r
      have hle : Z r ≤ Function.leftLim Z r := by linarith
      rw [le_antisymm hle hge, hleftlim]
  · have hge : ∀ᶠ n in atTop, r ≤ v (φ n) :=
      not_frequently.mp hleft |>.mono fun _ hn => le_of_not_gt hn
    have hIci : Tendsto (fun n => v (φ n)) atTop (𝓝[Ici r] r) :=
      tendsto_nhdsWithin_iff.mpr ⟨hvr, hge⟩
    have hright : ContinuousWithinAt Z (Ici r) r := by
      rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton r, tendsto_sup]
      exact ⟨(isCadlag Z).isRightContinuous r,
        by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z r⟩
    have hvalue := hright.tendsto.comp hIci
    exact ⟨r, hrS, tendsto_nhds_unique hvalue hseq⟩

/-- H3 gives a lower value in every open interval ending at a positive jump. -/
theorem exists_lt_leftLim_of_dropsBefore (Z : D 1 ℝ)
    (hbefore : DropsBeforePositiveJump Z) {a b : unitInterval}
    (hab : a < b) (hb : b < 1) (hpos : 0 < Z b - Function.leftLim Z b) :
    ∃ r ∈ Ioo a b, Z r < Function.leftLim Z b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hε : 0 < (b : ℝ) - c := sub_pos.mpr hcb
  have hεb : (b : ℝ) - c ≤ b := sub_le_self _ c.property.1
  have hdrop := hbefore b (bot_le.trans_lt hab) hb hpos _ hε hεb
  rw [sub_sub_cancel] at hdrop
  obtain ⟨r, hr, hZr⟩ := exists_cadlagWindow_value_lt Z
    ⟨b, hcb.le, le_rfl⟩ hdrop
  refine ⟨r, ⟨hac.trans_le hr.1, lt_of_le_of_ne hr.2 ?_⟩, hZr⟩
  intro hrb
  subst r
  exact (not_lt_of_ge (sub_pos.mp hpos).le) hZr

/-- H2 gives a lower value in every open interval beginning at a positive jump. -/
theorem exists_lt_value_of_dropsAfter (Z : D 1 ℝ)
    (hafter : DropsAfterPositiveJump Z) {a b : unitInterval}
    (ha : 0 < a) (hab : a < b) (hpos : 0 < Z a - Function.leftLim Z a) :
    ∃ r ∈ Ioo a b, Z r < Z a := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hε : 0 < (c : ℝ) - a := sub_pos.mpr hac
  have hεa : (c : ℝ) - a ≤ 1 - (a : ℝ) := sub_le_sub_right c.property.2 _
  have hdrop := hafter a ha (hab.trans_le le_top) hpos _ hε hεa
  rw [add_comm, sub_add_cancel] at hdrop
  obtain ⟨r, hr, hZr⟩ := exists_cadlagWindow_value_lt Z
    ⟨a, le_rfl, hac.le⟩ hdrop
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, hr.2.trans_lt hcb⟩, hZr⟩
  rintro rfl
  exact (lt_irrefl _) hZr

end BGW.Laminations
