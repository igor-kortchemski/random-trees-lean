/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Basic
public import BGW.Skorokhod.Basic
public import BGW.Skorokhod.UnitPathRegularity
public import Mathlib.Topology.Order.LocalExtr
import BGW.Skorokhod.Vervaat
import BGW.Laminations.CadlagAux

/-!
# Deterministic càdlàg chord coding

This module defines the first-return chord relation of a càdlàg path on `D 1 ℝ`, its total compact
closure coding, and the regularity hypotheses used for closedness and raw chord-union equality.

Source: Kortchemski, *Random stable laminations of the disk* (arXiv:1106.0271), Definition 2.7,
Remark 2.8 and Proposition 2.9.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

/-- The ordered first-return relation: `s < t` and `t` is the infimum of times after `s` at which
the path is at most the left limit at `s`, with `leftLim Z 0 = Z 0`. The strict inequality rules out
a first return when the hitting set is empty or its infimum equals `s`. -/
abbrev IsFirstReturn (Z : D 1 ℝ) (s t : unitInterval) : Prop :=
  BGW.Skorokhod.IsUnitFirstReturn Z s t

/-- The symmetric chord relation obtained from both first-return orientations and the diagonal.
No transitivity or equivalence-relation assertion is made. -/
def cadlagChordRelation (Z : D 1 ℝ) : Set (unitInterval × unitInterval) :=
  {p | p.1 = p.2 ∨ IsFirstReturn Z p.1 p.2 ∨ IsFirstReturn Z p.2 p.1}

/-- The total nonempty compact closure coded by the first-return chord relation. This definition
needs no regularity hypothesis and retains Basic's degenerate-zero-chord fallback. -/
noncomputable def cadlagCompacts (Z : D 1 ℝ) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (cadlagChordRelation Z)

/-- Every diagonal pair belongs to the càdlàg chord relation, without any path hypothesis. -/
@[simp]
theorem cadlagChordRelation_refl (Z : D 1 ℝ) (s : unitInterval) :
    (s, s) ∈ cadlagChordRelation Z := by
  exact Or.inl rfl

/-- Membership in the càdlàg chord relation is invariant under exchanging the two endpoints. -/
theorem cadlagChordRelation_symm (Z : D 1 ℝ) {s t : unitInterval} :
    (s, t) ∈ cadlagChordRelation Z ↔ (t, s) ∈ cadlagChordRelation Z := by
  constructor <;> rintro (h | h | h)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Every boundary point lies in the total compact coding, because its diagonal chord belongs to
the relation. No regularity hypothesis is needed. -/
theorem boundaryPoint_mem_cadlagCompacts (Z : D 1 ℝ) (t : unitInterval) :
    boundaryPoint t ∈ cadlagCompacts Z := by
  apply subset_closure
  apply Or.inr
  exact Set.mem_biUnion (cadlagChordRelation_refl Z t) (left_mem_segment ℝ _ _)

private theorem rightContinuousWithinAt_Ici (Z : D 1 ℝ) (t : unitInterval) :
    ContinuousWithinAt Z (Ici t) t := by
  rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton t, tendsto_sup]
  exact ⟨(isCadlag Z).isRightContinuous t,
    by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z t⟩

/-- Remark 2.8: with nonnegative jumps, an ordered first return is exactly an ordered pair whose
terminal value is the initial left limit and whose values strictly exceed that level throughout
the open interval. -/
theorem isFirstReturn_iff (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {s t : unitInterval} :
    IsFirstReturn Z s t ↔
      s < t ∧ Z t = Function.leftLim Z s ∧
        ∀ r ∈ Set.Ioo s t, Function.leftLim Z s < Z r := by
  let A : Set ℝ := Subtype.val ''
    {u : unitInterval | s < u ∧ Z u ≤ Function.leftLim Z s}
  have hAbdd : BddBelow A := by
    refine ⟨(s : ℝ), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact_mod_cast hu.1.le
  constructor
  · rintro ⟨hst, htinf⟩
    change (t : ℝ) = sInf A at htinf
    have htpos : (0 : ℝ) < t := by exact_mod_cast (bot_le.trans_lt hst : (0 : unitInterval) < t)
    have hAne : A.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at htinf
      linarith
    have hopen : ∀ r ∈ Set.Ioo s t, Function.leftLim Z s < Z r := by
      intro r hr
      by_contra h
      have hmem : (r : ℝ) ∈ A := ⟨r, ⟨hr.1, le_of_not_gt h⟩, rfl⟩
      have hle := csInf_le hAbdd hmem
      rw [← htinf] at hle
      exact (not_le_of_gt (show (r : ℝ) < t by exact_mod_cast hr.2)) hle
    have hleft : Function.leftLim Z s ≤ Function.leftLim Z t := by
      let _ := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
      apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim t)
      filter_upwards [Ioo_mem_nhdsLT hst] with r hr using (hopen r hr).le
    have hZlower : Function.leftLim Z s ≤ Z t := hleft.trans (hjump t)
    obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sInf hAne hAbdd
    let v : ℕ → unitInterval := fun n => Classical.choose (huA n)
    have hv (n : ℕ) : s < v n ∧ Z (v n) ≤ Function.leftLim Z s :=
      (Classical.choose_spec (huA n)).1
    have huv (n : ℕ) : ((v n : unitInterval) : ℝ) = u n :=
      (Classical.choose_spec (huA n)).2
    have hu' : Tendsto u atTop (𝓝 (t : ℝ)) := by rwa [htinf]
    have hvlim : Tendsto v atTop (𝓝 t) := by
      apply tendsto_subtype_rng.mpr
      simpa only [huv] using hu'
    have hvt (n : ℕ) : t ≤ v n := by
      have hle := (isGLB_csInf hAne hAbdd).1 (huA n)
      rw [← htinf, ← huv n] at hle
      exact_mod_cast hle
    have hvlim' : Tendsto v atTop (𝓝[Ici t] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hvlim, Eventually.of_forall hvt⟩
    have hZlim : Tendsto (fun n => Z (v n)) atTop (𝓝 (Z t)) :=
      (rightContinuousWithinAt_Ici Z t).tendsto.comp hvlim'
    have hZupper : Z t ≤ Function.leftLim Z s :=
      le_of_tendsto hZlim (Eventually.of_forall fun n => (hv n).2)
    exact ⟨hst, le_antisymm hZupper hZlower, hopen⟩
  · rintro ⟨hst, hZt, hopen⟩
    have htmem : (t : ℝ) ∈ A := ⟨t, ⟨hst, hZt.le⟩, rfl⟩
    have htinf : (t : ℝ) = sInf A := by
      symm
      apply le_antisymm (csInf_le hAbdd htmem)
      apply le_csInf ⟨(t : ℝ), htmem⟩
      · rintro _ ⟨u, hu, rfl⟩
        by_contra h
        have hut : u < t := by exact_mod_cast lt_of_not_ge h
        exact (not_le_of_gt (hopen u ⟨hu.1, hut⟩)) hu.2
    exact ⟨hst, htinf⟩


private theorem firstReturn_not_cross (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {s t u v : unitInterval}
    (hp : IsFirstReturn Z s t) (hq : IsFirstReturn Z u v)
    (hsu : s < u) (hut : u < t) (htv : t < v) : False := by
  have hp' := (isFirstReturn_iff Z hjump).mp hp
  have hq' := (isFirstReturn_iff Z hjump).mp hq
  have hle : Function.leftLim Z s ≤ Function.leftLim Z u := by
    let _ := nhdsLT_neBot_of_exists_lt ⟨s, hsu⟩
    apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim u)
    filter_upwards [Ioo_mem_nhdsLT hsu] with r hr
    exact (hp'.2.2 r ⟨hr.1, hr.2.trans hut⟩).le
  have hlt : Function.leftLim Z u < Function.leftLim Z s := by
    rw [← hp'.2.1]
    exact hq'.2.2 t ⟨hut, htv⟩
  exact (not_lt_of_ge hle) hlt

private theorem firstReturn_order_cases (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {a b c d : unitInterval}
    (hp : IsFirstReturn Z a b) (hq : IsFirstReturn Z c d) :
    b ≤ c ∨ d ≤ a ∨ (a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d) := by
  by_cases hbc : b ≤ c
  · exact Or.inl hbc
  by_cases hsu : a < c
  · by_cases htv : b < d
    · exact (firstReturn_not_cross Z hjump hp hq hsu (lt_of_not_ge hbc) htv).elim
    · exact Or.inr (Or.inr (Or.inl ⟨hsu.le, le_of_not_gt htv⟩))
  · have hca : c ≤ a := le_of_not_gt hsu
    by_cases hda : d ≤ a
    · exact Or.inr (Or.inl hda)
    · by_cases hdt : d < b
      · by_cases hca' : c = a
        · exact Or.inr (Or.inr (Or.inl ⟨hca'.ge, hdt.le⟩))
        · exact (firstReturn_not_cross Z hjump hq hp (lt_of_le_of_ne hca hca')
            (lt_of_not_ge hda) hdt).elim
      · exact Or.inr (Or.inr (Or.inr ⟨hca, le_of_not_gt hdt⟩))

private theorem chord_swap (s t : unitInterval) : chord t s = chord s t := by
  unfold chord
  rw [segment_symm]

private theorem openChord_swap (s t : unitInterval) : openChord t s = openChord s t := by
  unfold openChord
  rw [openSegment_symm]

private theorem exists_window_value_lt (Z : D 1 ℝ) {a b c : ℝ}
    (hne : {t : unitInterval | (t : ℝ) ∈ Set.Icc a b}.Nonempty)
    (h : cadlagWindowInf Z a b < c) :
    ∃ r : unitInterval, (r : ℝ) ∈ Set.Icc a b ∧ Z r < c := by
  obtain ⟨x, ⟨r, hr, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (hne.image Z) h
  exact ⟨r, hr, hx⟩

private theorem eventually_leftLim_ge_on_right (Z : D 1 ℝ) {s : unitInterval} {c : ℝ}
    (h : ∀ᶠ r in 𝓝[>] s, c < Z r) : ∀ᶠ u in 𝓝[>] s, c ≤ Function.leftLim Z u := by
  by_cases hs : s = 1
  · subst s
    rw [nhdsGT_eq_bot_iff.mpr (Or.inl (show IsTop (1 : unitInterval) from fun _ => le_top))]
    simp
  · obtain ⟨b, hsb, hb⟩ := (nhdsGT_basis_of_exists_gt
      ⟨1, lt_top_iff_ne_top.mpr hs⟩).mem_iff.mp h
    filter_upwards [Ioo_mem_nhdsGT hsb] with u hu
    let _ := nhdsLT_neBot_of_exists_lt ⟨s, hu.1⟩
    apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim u)
    filter_upwards [Ioo_mem_nhdsLT hu.1] with r hr
    exact (hb ⟨hr.1, hr.2.trans hu.2⟩).le

private theorem leftLim_tendsto_of_firstReturn_of_jump (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hafter : DropsAfterPositiveJump Z)
    {u v : ℕ → unitInterval} (hfr : ∀ n, IsFirstReturn Z (u n) (v n))
    {s t : unitInterval} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t))
    (hst : s < t) (hsjump : 0 < Z s - Function.leftLim Z s) :
    Tendsto (fun n => Function.leftLim Z (u n)) atTop (𝓝 (Function.leftLim Z s)) := by
  have hs0 : 0 < s := by
    by_contra h
    have hs : s = 0 := bot_unique (not_lt.mp h)
    subst s
    rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot] at hsjump
    simp at hsjump
  have hs1 : s < 1 := hst.trans_le le_top
  let ε : ℝ := ((t : ℝ) - s) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    have : (s : ℝ) < t := by exact_mod_cast hst
    linarith
  have hε1 : ε ≤ 1 - (s : ℝ) := by dsimp [ε]; linarith [s.property.2, t.property.2]
  have hdrop := hafter s hs0 hs1 hsjump ε hε hε1
  obtain ⟨r, hr, hZr⟩ := exists_window_value_lt Z (a := (s : ℝ)) (b := (s : ℝ) + ε)
    ⟨s, by exact ⟨le_rfl, by linarith⟩⟩ hdrop
  have hsr : s < r := by
    apply lt_of_le_of_ne (show s ≤ r by exact_mod_cast hr.1)
    intro h
    rw [← h] at hZr
    exact (lt_irrefl _ hZr)
  have hrt : r < t := by
    have hle : (r : ℝ) ≤ s + ε := hr.2
    have hst' : (s : ℝ) < t := by exact_mod_cast hst
    dsimp [ε] at hle
    exact_mod_cast (show (r : ℝ) < t by linarith)
  by_cases hright : ∃ᶠ n in atTop, s < u n
  · exfalso
    obtain ⟨c, hrc, hc⟩ := exists_between hZr
    have hgt : ∀ᶠ x in 𝓝[>] s, c < Z x :=
      (isCadlag Z).isRightContinuous s |>.eventually (eventually_gt_nhds hc)
    obtain ⟨φ, hφ, hφright⟩ := extraction_of_frequently_atTop hright
    have huφ := hu.comp hφ.tendsto_atTop
    have hvφ := hv.comp hφ.tendsto_atTop
    have huGT : Tendsto (u ∘ φ) atTop (𝓝[>] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨huφ, Eventually.of_forall hφright⟩
    have hc' := huGT.eventually (eventually_leftLim_ge_on_right Z hgt)
    have he : ∀ᶠ n in atTop, Z (v (φ n)) ≤ Z r := by
      have h₁ := huφ.eventually (Iio_mem_nhds hsr)
      have h₂ := hvφ.eventually (Ioi_mem_nhds hrt)
      filter_upwards [h₁, h₂] with n hn₁ hn₂
      have hn := ((isFirstReturn_iff Z hjump).mp (hfr (φ n))).2.2 r ⟨hn₁, hn₂⟩
      rw [← ((isFirstReturn_iff Z hjump).mp (hfr (φ n))).2.1] at hn
      exact hn.le
    obtain ⟨n, hn, hn'⟩ := (hc'.and he).exists
    change c ≤ Function.leftLim Z (u (φ n)) at hn
    rw [← ((isFirstReturn_iff Z hjump).mp (hfr (φ n))).2.1] at hn
    linarith
  · have huIic : Tendsto u atTop (𝓝[≤] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, (not_frequently.mp hright).mono fun _ hn => le_of_not_gt hn⟩
    exact (continuousWithinAt_leftLim_Iic
      ((isCadlag Z).tendsto_nhdsLT_leftLim s)).tendsto.comp huIic

private theorem level_le_of_tendsto (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {u v : ℕ → unitInterval}
    (hfr : ∀ n, IsFirstReturn Z (u n) (v n)) {s t : unitInterval} {q : ℝ}
    (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t))
    (hZv : Tendsto (fun n => Z (v n)) atTop (𝓝 q)) :
    ∀ r ∈ Set.Ioo s t, q ≤ Z r := by
  intro r hr
  have he : ∀ᶠ n in atTop, Z (v n) ≤ Z r := by
    have h₁ := hu.eventually (Iio_mem_nhds hr.1)
    have h₂ := hv.eventually (Ioi_mem_nhds hr.2)
    filter_upwards [h₁, h₂] with n hn₁ hn₂
    have hn := ((isFirstReturn_iff Z hjump).mp (hfr n)).2.2 r ⟨hn₁, hn₂⟩
    rw [← ((isFirstReturn_iff Z hjump).mp (hfr n)).2.1] at hn
    exact hn.le
  exact le_of_tendsto hZv he

private theorem leftLim_eq_of_firstReturn_tendsto (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hbefore : DropsBeforePositiveJump Z)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    {u v : ℕ → unitInterval} (hfr : ∀ n, IsFirstReturn Z (u n) (v n))
    {s t : unitInterval} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t))
    (hst : s < t) : Function.leftLim Z t = Z t := by
  by_cases ht : 0 < Z t - Function.leftLim Z t
  · exfalso
    have ht1 : t < 1 := by
      by_contra h
      have ht' : t = 1 := top_unique (not_lt.mp h)
      subst t
      have hnonneg : 0 ≤ Function.leftLim Z 1 := by
        let _ := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
        apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim 1)
        filter_upwards [Ioo_mem_nhdsLT (bot_le.trans_lt hst)] with r hr
        exact (hZpos r hr.1 hr.2).le
      rw [hZ1] at ht
      linarith
    let ε : ℝ := ((t : ℝ) - s) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      have : (s : ℝ) < t := by exact_mod_cast hst
      linarith
    have hεt : ε ≤ (t : ℝ) := by dsimp [ε]; linarith [s.property.1, t.property.1]
    have hdrop := hbefore t (bot_le.trans_lt hst) ht1 ht ε hε hεt
    obtain ⟨r, hr, hZr⟩ := exists_window_value_lt Z (a := (t : ℝ) - ε) (b := (t : ℝ))
      ⟨t, ⟨sub_le_self _ hε.le, le_rfl⟩⟩ hdrop
    have hsr : s < r := by
      have hle : (t : ℝ) - ε ≤ r := hr.1
      have hst' : (s : ℝ) < t := by exact_mod_cast hst
      dsimp [ε] at hle
      exact_mod_cast (show (s : ℝ) < r by linarith)
    have hrt : r < t := by
      apply lt_of_le_of_ne (show r ≤ t by exact_mod_cast hr.2)
      intro h
      rw [h] at hZr
      exact (not_lt_of_ge (hjump t)) hZr
    by_cases hleft : ∃ᶠ n in atTop, v n < t
    · obtain ⟨φ, hφ, hφleft⟩ := extraction_of_frequently_atTop hleft
      have huφ := hu.comp hφ.tendsto_atTop
      have hvφ := hv.comp hφ.tendsto_atTop
      have hvLT : Tendsto (v ∘ φ) atTop (𝓝[<] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hvφ, Eventually.of_forall hφleft⟩
      have hZ := (isCadlag Z).tendsto_nhdsLT_leftLim t |>.comp hvLT
      have hle := level_le_of_tendsto Z hjump (fun n => hfr (φ n)) huφ hvφ hZ r ⟨hsr, hrt⟩
      exact (not_lt_of_ge hle) hZr
    · have hvIci : Tendsto v atTop (𝓝[Ici t] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hv, (not_frequently.mp hleft).mono fun _ hn => le_of_not_gt hn⟩
      have hZ := (rightContinuousWithinAt_Ici Z t).tendsto.comp hvIci
      have hle := level_le_of_tendsto Z hjump hfr hu hv hZ r ⟨hsr, hrt⟩
      exact (not_lt_of_ge ((hjump t).trans hle)) hZr
  · exact (sub_eq_zero.mp (le_antisymm (le_of_not_gt ht) (sub_nonneg.mpr (hjump t)))).symm

private theorem isLocalMin_of_interval (Z : D 1 ℝ) {s r t : unitInterval}
    (hr : r ∈ Set.Ioo s t) (hZ : ∀ x ∈ Set.Ioo s t, Z r ≤ Z x) : IsLocalMin Z r := by
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact hZ x hx

private theorem nonCrossingPair_swap_left (p q : unitInterval × unitInterval) :
    NonCrossingPair p.swap q ↔ NonCrossingPair p q := by
  unfold NonCrossingPair
  change chord p.2 p.1 = chord q.1 q.2 ∨ Disjoint (openChord p.2 p.1) _ ↔ _
  rw [chord_swap p.1 p.2, openChord_swap p.1 p.2]

private theorem nonCrossingPair_swap_right (p q : unitInterval × unitInterval) :
    NonCrossingPair p q.swap ↔ NonCrossingPair p q := by
  unfold NonCrossingPair
  change chord p.1 p.2 = chord q.2 q.1 ∨ Disjoint _ (openChord q.2 q.1) ↔ _
  rw [chord_swap q.1 q.2, openChord_swap q.1 q.2]

private theorem continuousAt_of_leftLim_eq (Z : D 1 ℝ) (t : unitInterval)
    (ht : Function.leftLim Z t = Z t) : ContinuousAt Z t := by
  rw [ContinuousAt, ← nhdsLT_sup_nhdsGE t, tendsto_sup]
  constructor
  · rw [← ht]
    exact (isCadlag Z).tendsto_nhdsLT_leftLim t
  · exact (rightContinuousWithinAt_Ici Z t).tendsto

private theorem tendsto_leftLim_of_no_jump (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) {s : unitInterval}
    (hs : Function.leftLim Z s = Z s) {u : ℕ → unitInterval} (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => Function.leftLim Z (u n)) atTop (𝓝 (Function.leftLim Z s)) := by
  have hright : Tendsto (Function.leftLim Z) (𝓝[>] s) (𝓝 (Z s)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨b, hab, hb⟩ := exists_between ha
      have hgt : ∀ᶠ r in 𝓝[>] s, b < Z r :=
        (isCadlag Z).isRightContinuous s |>.eventually (eventually_gt_nhds hb)
      exact (eventually_leftLim_ge_on_right Z hgt).mono fun r hr => hab.trans_le hr
    · intro b hb
      have he : ∀ᶠ r in 𝓝[>] s, Z r < b :=
        (isCadlag Z).isRightContinuous s |>.eventually (Iio_mem_nhds hb)
      filter_upwards [he] with r hr
      exact (hjump _).trans_lt hr
  rw [hs]
  have hboth : Tendsto (Function.leftLim Z) (𝓝[<] s ⊔ 𝓝[≥] s) (𝓝 (Z s)) := by
    apply tendsto_sup.mpr
    constructor
    · simpa only [hs] using (continuousWithinAt_leftLim_Iic
        ((isCadlag Z).tendsto_nhdsLT_leftLim s)).tendsto.mono_left
        (nhdsWithin_mono _ Iio_subset_Iic_self)
    · rw [← nhdsGT_sup_nhdsWithin_singleton s, tendsto_sup]
      exact ⟨hright, by rw [nhdsWithin_singleton, ← hs]; exact tendsto_pure_nhds _ _⟩
  rw [nhdsLT_sup_nhdsGE s] at hboth
  exact hboth.comp hu

private theorem sSup_previous_eq (Z : D 1 ℝ) {s r₁ : unitInterval} (hsr : s < r₁)
    (hpos : 0 < s) {q : ℝ}
    (hupper : ∀ r : unitInterval, r ≤ r₁ → Z r < q → r ≤ s)
    (hdrop : ∀ ε : ℝ, 0 < ε → ε ≤ (s : ℝ) → cadlagWindowInf Z (s - ε) s < q) :
    sSup {r : unitInterval | r ≤ r₁ ∧ Z r < q} = s := by
  have hne : {r : unitInterval | r ≤ r₁ ∧ Z r < q}.Nonempty := by
    obtain ⟨r, hr, hZr⟩ := exists_window_value_lt Z (a := (s : ℝ) - s)
      (b := (s : ℝ)) ⟨s, by simp only [sub_self]; exact ⟨s.property.1, le_rfl⟩⟩
      (by simpa using hdrop (s : ℝ) hpos (le_refl (s : ℝ)))
    exact ⟨r, (show r ≤ s by exact_mod_cast hr.2).trans hsr.le, hZr⟩
  have hbdd : BddAbove {r : unitInterval | r ≤ r₁ ∧ Z r < q} := ⟨s, fun r hr => hupper r hr.1 hr.2⟩
  apply le_antisymm
  · exact csSup_le hne (fun r hr => hupper r hr.1 hr.2)
  · by_contra h
    obtain ⟨b, hb, hbs⟩ := exists_between (lt_of_not_ge h :
      sSup {r : unitInterval | r ≤ r₁ ∧ Z r < q} < s)
    obtain ⟨r, hr, hZr⟩ := exists_window_value_lt Z
      (a := (s : ℝ) - ((s : ℝ) - b)) (b := (s : ℝ)) ⟨s, by
        simp only [sub_sub_cancel]
        exact ⟨by exact_mod_cast hbs.le, le_rfl⟩⟩
      (by simpa using hdrop ((s : ℝ) - b) (sub_pos.mpr hbs) (by simp; linarith [b.property.1]))
    have hrmem : r ∈ {r : unitInterval | r ≤ r₁ ∧ Z r < q} :=
      ⟨(show r ≤ s by exact_mod_cast hr.2).trans hsr.le, hZr⟩
    have hrle := le_csSup hbdd hrmem
    exact (not_le_of_gt (hb.trans_le (show b ≤ r from by
      change (b : ℝ) ≤ (r : ℝ)
      simpa only [sub_sub_cancel] using hr.1))) hrle

private theorem isFirstReturn_of_tendsto (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z)
    {u v : ℕ → unitInterval} (hfr : ∀ n, IsFirstReturn Z (u n) (v n))
    {s t : unitInterval} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t))
    (hst : s < t) : IsFirstReturn Z s t := by
  have htEq := leftLim_eq_of_firstReturn_tendsto Z hjump hbefore hZ1 hZpos hfr hu hv hst
  have hZv := (continuousAt_of_leftLim_eq Z t htEq).tendsto.comp hv
  have hEqv (n : ℕ) : Z (v n) = Function.leftLim Z (u n) :=
    ((isFirstReturn_iff Z hjump).mp (hfr n)).2.1
  have hZv' : Tendsto (fun n => Function.leftLim Z (u n)) atTop (𝓝 (Z t)) := by
    exact hZv.congr' (Eventually.of_forall hEqv)
  by_cases hsjump : 0 < Z s - Function.leftLim Z s
  · have hLL := leftLim_tendsto_of_firstReturn_of_jump Z hjump hafter hfr hu hv hst hsjump
    have hlevel : Function.leftLim Z s = Z t := tendsto_nhds_unique hLL hZv'
    apply (isFirstReturn_iff Z hjump).mpr
    refine ⟨hst, hlevel.symm, ?_⟩
    intro r hr
    have hlow : Function.leftLim Z s ≤ Z r := by
      have h := level_le_of_tendsto Z hjump hfr hu hv hZv r hr
      rwa [← hlevel] at h
    by_contra h
    have heq : Z r = Function.leftLim Z s := le_antisymm (le_of_not_gt h) hlow
    have hrt : Z r = Z t := heq.trans hlevel
    have hminr : IsLocalMin Z r := isLocalMin_of_interval Z hr (fun x hx => by
      have hle := level_le_of_tendsto Z hjump hfr hu hv hZv x hx
      rw [← hlevel, ← heq] at hle
      exact hle)
    have hupper : ∀ x : unitInterval, x ≤ r → Z x < Z r → x ≤ s := by
      intro x hxr hx
      by_cases hxs : x ≤ s
      · exact hxs
      · have hsx : s < x := lt_of_not_ge hxs
        by_cases hxr' : x = r
        · subst x
          exact (lt_irrefl _ hx).elim
        · have hxlt : x < r := lt_of_le_of_ne hxr hxr'
          have hle := level_le_of_tendsto Z hjump hfr hu hv hZv x ⟨hsx, hxlt.trans hr.2⟩
          rw [← hlevel, ← heq] at hle
          exact (not_lt_of_ge hle hx).elim
    have hs0 : 0 < s := by
      by_contra hs
      have hs' : s = 0 := bot_unique (not_lt.mp hs)
      subst s
      rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot] at hsjump
      simp at hsjump
    have hs1 : s < 1 := hst.trans_le le_top
    have hdrop : ∀ ε : ℝ, 0 < ε → ε ≤ (s : ℝ) →
        cadlagWindowInf Z (s - ε) s < Z r := by
      intro ε hε hεs
      have hd := hbefore s hs0 hs1 hsjump ε hε hεs
      rwa [hlevel, ← hrt] at hd
    have hsUp := sSup_previous_eq Z hr.1 hs0 hupper hdrop
    have hl := hlocal r (hs0.trans hr.1) (hr.2.trans_le le_top) hminr
    dsimp only at hl
    rw [hsUp, hlevel, ← hrt] at hl
    exact (lt_irrefl _ hl.2)
  · have hsEq : Function.leftLim Z s = Z s :=
      (sub_eq_zero.mp (le_antisymm (le_of_not_gt hsjump) (sub_nonneg.mpr (hjump s)))).symm
    have hLL := tendsto_leftLim_of_no_jump Z hjump hsEq hu
    have hlevel : Function.leftLim Z s = Z t := tendsto_nhds_unique hLL hZv'
    have hsZt : Z s = Z t := by rw [← hsEq]; exact hlevel
    by_cases hs0 : s = 0
    · subst s
      have ht1 : t = 1 := by
        by_contra ht
        have ht' : t < 1 := lt_top_iff_ne_top.mpr ht
        have hp := hZpos t (bot_le.trans_lt hst) ht'
        rw [← hsZt, hZ0] at hp
        exact (lt_irrefl _ hp)
      subst t
      apply (isFirstReturn_iff Z hjump).mpr
      refine ⟨hst, ?_, ?_⟩
      · rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot, hZ1, hZ0]
      · intro r hr
        rw [leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot, hZ0]
        exact hZpos r hr.1 hr.2
    · have hs0' : 0 < s := bot_lt_iff_ne_bot.mpr hs0
      apply (isFirstReturn_iff Z hjump).mpr
      refine ⟨hst, hlevel.symm, ?_⟩
      intro r hr
      have hlow : Function.leftLim Z s ≤ Z r := by
        have h := level_le_of_tendsto Z hjump hfr hu hv hZv r hr
        rwa [← hlevel] at h
      by_contra h
      have heq : Z r = Function.leftLim Z s := le_antisymm (le_of_not_gt h) hlow
      have hrt : Z r = Z t := heq.trans hlevel
      have hminr : IsLocalMin Z r := isLocalMin_of_interval Z hr (fun x hx => by
        have hle := level_le_of_tendsto Z hjump hfr hu hv hZv x hx
        rw [← hlevel, ← heq] at hle
        exact hle)
      have hupper : ∀ x : unitInterval, x ≤ r → Z x < Z r → x ≤ s := by
        intro x hxr hx
        by_cases hxs : x ≤ s
        · exact hxs
        · have hsx : s < x := lt_of_not_ge hxs
          by_cases hxr' : x = r
          · subst x
            exact (lt_irrefl _ hx).elim
          · have hxlt : x < r := lt_of_le_of_ne hxr hxr'
            have hle := level_le_of_tendsto Z hjump hfr hu hv hZv x ⟨hsx, hxlt.trans hr.2⟩
            rw [← hlevel, ← heq] at hle
            exact (not_lt_of_ge hle hx).elim
      by_cases hdrop : ∀ ε : ℝ, 0 < ε → ε ≤ (s : ℝ) →
          cadlagWindowInf Z (s - ε) s < Z r
      · have hsUp := sSup_previous_eq Z hr.1 hs0' hupper hdrop
        have hl := hlocal r (hs0'.trans hr.1) (hr.2.trans_le le_top) hminr
        dsimp only at hl
        rw [hsUp, hsEq] at hl
        simp at hl
      · push Not at hdrop
        obtain ⟨ε, hε, hεs, hinf⟩ := hdrop
        let a : unitInterval := ⟨(s : ℝ) - ε,
          ⟨sub_nonneg.mpr hεs, by linarith [s.property.2]⟩⟩
        have has : a < s := by
          change (s : ℝ) - ε < s
          exact sub_lt_self _ hε
        have hrZs : Z r = Z s := hrt.trans hsZt.symm
        rw [hrZs] at hinf
        have hinfEq : cadlagWindowInf Z (a : ℝ) s = Z s := by
          apply le_antisymm (cadlagWindowInf_le Z (t := s) ⟨has.le, le_rfl⟩)
          exact hinf
        have hinfST : cadlagWindowInf Z (a : ℝ) t = Z s := by
          apply le_antisymm (cadlagWindowInf_le Z (t := s) ⟨has.le, hst.le⟩)
          apply le_cadlagWindowInf Z ⟨s, ⟨has.le, hst.le⟩⟩
          intro x hx
          by_cases hxs : x < s
          · have hle := cadlagWindowInf_le Z (a := (a : ℝ)) (b := (s : ℝ))
              (t := x) ⟨hx.1, by exact_mod_cast hxs.le⟩
            rwa [hinfEq] at hle
          · by_cases hsx : s < x
            · by_cases hxt : x = t
              · subst x
                rw [← hsZt]
              · have hxlt : x < t := lt_of_le_of_ne (by exact_mod_cast hx.2) hxt
                have hle := level_le_of_tendsto Z hjump hfr hu hv hZv x ⟨hsx, hxlt⟩
                rwa [← hsZt] at hle
            · have hxs' : x = s := le_antisymm (le_of_not_gt hsx) (le_of_not_gt hxs)
              subst x
              exact le_rfl
        have hrval : Z r = cadlagWindowInf Z (a : ℝ) t := by
          rw [hrt, ← hsZt, hinfST]
        have hrmem : r ∈ Set.Ioo a t := ⟨has.trans hr.1, hr.2⟩
        have hsmem : s ∈ Set.Ioo a t := ⟨has, hst⟩
        exact hr.1.ne' (hmin a t (has.trans hst) (r₁ := r) (r₂ := s) hrmem hrval hsmem hinfST.symm)

/-- Nonnegative jumps imply that all first-return and diagonal chord pairs are noncrossing. No
endpoint, strict-positivity, or H1–H4 hypothesis is used in this order-theoretic statement. At
`s = 0` the relation uses Lean's `leftLim Z 0 = Z 0`, which equals the paper's `Z_{0-} = 0` only
when `Z 0 = 0`. Without that, this concerns the modified relation. -/
theorem nonCrossingFamily_cadlagChordRelation (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) :
    NonCrossingFamily (cadlagChordRelation Z) := by
  have hordered : ∀ {a b c d : unitInterval}, IsFirstReturn Z a b → IsFirstReturn Z c d →
      NonCrossingPair (a, b) (c, d) := by
    intro a b c d hp hq
    exact nonCrossingPair_of_ordered hp.1 hq.1 (firstReturn_order_cases Z hjump hp hq)
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq
  change a = b ∨ IsFirstReturn Z a b ∨ IsFirstReturn Z b a at hp
  change c = d ∨ IsFirstReturn Z c d ∨ IsFirstReturn Z d c at hq
  rcases hp with rfl | hp | hp
  · exact nonCrossingPair_diagonal_left a (c, d)
  · rcases hq with rfl | hq | hq
    · exact NonCrossingPair.symm (nonCrossingPair_diagonal_left c (a, b))
    · exact hordered hp hq
    · exact (nonCrossingPair_swap_right (a, b) (c, d)).mp (hordered hp hq)
  · rcases hq with rfl | hq | hq
    · exact NonCrossingPair.symm (nonCrossingPair_diagonal_left c (a, b))
    · exact (nonCrossingPair_swap_left (a, b) (c, d)).mp (hordered hp hq)
    · exact (nonCrossingPair_swap_right (a, b) (c, d)).mp
        ((nonCrossingPair_swap_left (a, b) (d, c)).mp (hordered hp hq))

/-- Proposition 2.9, graph closedness: under endpoint vanishing, strict interior positivity,
nonnegative jumps, and H1–H4, the first-return chord relation is closed in the unit square. -/
theorem isClosed_cadlagChordRelation (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) :
    IsClosed (cadlagChordRelation Z) := by
  apply IsSeqClosed.isClosed
  intro x p hx hp
  rcases p with ⟨s, t⟩
  have hs := hp.fst_nhds
  have ht := hp.snd_nhds
  have hx' : ∀ n, (x n).1 = (x n).2 ∨ IsFirstReturn Z (x n).1 (x n).2 ∨
      IsFirstReturn Z (x n).2 (x n).1 := hx
  have hfreq : ∃ᶠ n in atTop, (x n).1 = (x n).2 ∨
      IsFirstReturn Z (x n).1 (x n).2 ∨ IsFirstReturn Z (x n).2 (x n).1 :=
    Frequently.of_forall hx'
  rcases frequently_or_distrib.mp hfreq with hd | hfr
  · obtain ⟨φ, hφ, heq⟩ := extraction_of_frequently_atTop hd
    have hsφ := hs.comp hφ.tendsto_atTop
    have htφ := ht.comp hφ.tendsto_atTop
    change Tendsto (fun n => (x (φ n)).1) atTop (𝓝 s) at hsφ
    change Tendsto (fun n => (x (φ n)).2) atTop (𝓝 t) at htφ
    have heq' : (fun n => (x (φ n)).1) = (fun n => (x (φ n)).2) := funext heq
    rw [heq'] at hsφ
    exact Or.inl (tendsto_nhds_unique hsφ htφ)
  · rcases frequently_or_distrib.mp hfr with hf | hr
    · obtain ⟨φ, hφ, hfr⟩ := extraction_of_frequently_atTop hf
      have hsφ := hs.comp hφ.tendsto_atTop
      have htφ := ht.comp hφ.tendsto_atTop
      by_cases heq : s = t
      · exact Or.inl heq
      · have hle : s ≤ t := le_of_tendsto_of_tendsto hsφ htφ
          (Eventually.of_forall fun n => (hfr n).1.le)
        exact Or.inr (Or.inl (isFirstReturn_of_tendsto Z hZ0 hZ1 hZpos hjump hmin hafter
          hbefore hlocal hfr hsφ htφ (lt_of_le_of_ne hle heq)))
    · obtain ⟨φ, hφ, hfr⟩ := extraction_of_frequently_atTop hr
      have hsφ := hs.comp hφ.tendsto_atTop
      have htφ := ht.comp hφ.tendsto_atTop
      by_cases heq : t = s
      · exact Or.inl heq.symm
      · have hle : t ≤ s := le_of_tendsto_of_tendsto htφ hsφ
          (Eventually.of_forall fun n => (hfr n).1.le)
        exact Or.inr (Or.inr (isFirstReturn_of_tendsto Z hZ0 hZ1 hZpos hjump hmin hafter
          hbefore hlocal hfr htφ hsφ (lt_of_le_of_ne hle heq)))

/-- Under the basic path hypotheses (`Z 0 = Z 1 = 0`, interior positivity, nonnegative jumps)
and H1–H4, taking closure and adding Basic's zero chord are redundant: the compact carrier is
exactly the unclosed coded raw chord union. -/
theorem coe_cadlagCompacts (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z)
    (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z)
    (hlocal : JumpsBeforeLocalMinimum Z) :
    (cadlagCompacts Z : Set ClosedDisk) = codedSet (cadlagChordRelation Z) := by
  have hclosed := isClosed_cadlagChordRelation Z hZ0 hZ1 hZpos hjump hmin hafter hbefore
    hlocal
  exact (isCompact_codedSet_of_isClosed hclosed).isClosed.closure_eq

/-- The total closure coded by a nonnegative-jump càdlàg path is a geodesic lamination. This uses
only noncrossing and Basic's closure-based geometry; raw-union equality is the separate theorem
`coe_cadlagCompacts`. At `s = 0` the relation uses Lean's `leftLim Z 0 = Z 0`, which equals the
paper's `Z_{0-} = 0` only when `Z 0 = 0`. Without that, this concerns the modified relation. -/
theorem isGeodesicLamination_cadlagCompacts (Z : D 1 ℝ)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) :
    IsGeodesicLamination (cadlagCompacts Z) := by
  exact isGeodesicLamination_codedCompactsOfRelation
    (nonCrossingFamily_cadlagChordRelation Z hjump)

end

end BGW.Laminations
