/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.BrownianWalkApproximationAux

import all BGW.Laminations.BrownianWalkApproximationAux

/-!
# Endpoint windows under the closed-window condition (C1)

Source condition (C1) of [FerayKortchemski2018] states that every closed window has at most one
interior minimizer. For a nonnegative continuous excursion this gives the low–high–low endpoint
windows of every nondegenerate, nonroot minimality chord, as `chord_windows` does under the
stronger distinct-local-minima condition: a chord touching its level in its interior has a strict
dip just outside each endpoint, because otherwise a slightly enlarged window would have two
interior minimizers. A deterministic form of `approximates_windows` then produces a level
successor of a tree word between the two end windows, at grid indices. All statements are
implementation support for the [FerayKortchemski2018] deterministic criterion.

The proof-only `import all` of `BGW.Laminations.BrownianWalkApproximationAux` uses its private
helpers `eventually_path_close`, `gridIndex`, `gridIndex_mono`, `le_gridIndex`,
`time_of_index_between`, `tree_length_pos`, `step_grid_diff_le` and
`exists_levelSuccessor_before`.
-/

@[expose] public section

open Set Filter Topology
open BGW BGW.Skorokhod

namespace BGW.Laminations.LongCycleFactorization.AuxWindows

open BGW.Laminations BGW.Laminations.ConditionedDissection

noncomputable section

variable {f : C(unitInterval, ℝ)}

/-- Public form of the auxiliary uniform closeness result: Skorokhod convergence of step paths to a
continuous limit is eventually uniform. -/
theorem eventually_stepPath_close {x : ℕ → List ℤ} {B : ℕ → ℝ}
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 (ofContinuous (T := 1) f)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t : unitInterval, |stepPath (x n) (B n) t - f t| < δ :=
  eventually_path_close hwalk hδ

/-- A lower bound attained in a window is its window infimum. -/
private theorem windowInf_eq {a b r : unitInterval} {h : ℝ} (hr : r ∈ Icc a b) (hfr : f r = h)
    (hlow : ∀ u ∈ Icc a b, h ≤ f u) :
    cadlagWindowInf (ofContinuous (T := 1) f) a b = h := by
  apply le_antisymm
  · rw [← hfr]
    exact cadlagWindowInf_le (ofContinuous (T := 1) f) (t := r) ⟨hr.1, hr.2⟩
  · exact le_cadlagWindowInf (ofContinuous (T := 1) f) ⟨r, hr.1, hr.2⟩
      (fun u hu => hlow u ⟨hu.1, hu.2⟩)

/-- Under (C1), two interior times attaining a lower bound of a window coincide. -/
private theorem eq_of_two_min (hC : DistinctIntervalMinima (ofContinuous (T := 1) f))
    {a b r₁ r₂ : unitInterval} (hr₁ : r₁ ∈ Ioo a b) (hr₂ : r₂ ∈ Ioo a b) {h : ℝ}
    (h₁ : f r₁ = h) (h₂ : f r₂ = h) (hlow : ∀ u ∈ Icc a b, h ≤ f u) : r₁ = r₂ :=
  hC a b (hr₁.1.trans hr₁.2) hr₁ (h₁.trans (windowInf_eq ⟨hr₁.1.le, hr₁.2.le⟩ h₁ hlow).symm)
    hr₂ (h₂.trans (windowInf_eq ⟨hr₁.1.le, hr₁.2.le⟩ h₁ hlow).symm)

/-- Under (C1), a continuous path is not constant on a nondegenerate interval. -/
theorem exists_ne_of_C1 (hC : DistinctIntervalMinima (ofContinuous (T := 1) f))
    {p q : unitInterval} (hpq : p < q) : ∃ u w, p ≤ u ∧ u < w ∧ w ≤ q ∧ f u ≠ f w := by
  by_contra hcon
  push Not at hcon
  have hpq' : (p : ℝ) < q := hpq
  have hconst (y : unitInterval) (hy : y ∈ Icc p q) : f p = f y := by
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [h]
    · exact hcon p y le_rfl h hy.2
  let m₁ : unitInterval := ⟨(2 * (p : ℝ) + q) / 3, by constructor <;> linarith [p.2.1, q.2.2]⟩
  let m₂ : unitInterval := ⟨((p : ℝ) + 2 * q) / 3, by constructor <;> linarith [p.2.1, q.2.2]⟩
  have hm₁ : m₁ ∈ Ioo p q := ⟨show (p : ℝ) < (2 * p + q) / 3 by linarith,
    show (2 * (p : ℝ) + q) / 3 < q by linarith⟩
  have hm₂ : m₂ ∈ Ioo p q := ⟨show (p : ℝ) < (p + 2 * q) / 3 by linarith,
    show ((p : ℝ) + 2 * q) / 3 < q by linarith⟩
  have heq := eq_of_two_min hC hm₁ hm₂ (hconst m₁ ⟨hm₁.1.le, hm₁.2.le⟩).symm
    (hconst m₂ ⟨hm₂.1.le, hm₂.2.le⟩).symm (fun y hy => (hconst y hy).le)
  have := congrArg Subtype.val heq
  simp only [m₁, m₂] at this
  linarith

/-- Strict dips just outside the endpoints of a minimality chord touching its level inside. -/
private theorem dips_of_C1 (hC : DistinctIntervalMinima (ofContinuous (T := 1) f))
    {s t u : unitInterval} (hs0 : 0 < s) (ht1 : t < 1) (hu : u ∈ Ioo s t)
    (heq : f s = f t) (huEq : f u = f s) (hmin : ∀ y ∈ Icc s t, f s ≤ f y) {η : ℝ}
    (hη : 0 < η) :
    (∃ a : unitInterval, (s : ℝ) - η < a ∧ a < s ∧ f a < f s) ∧
      (∃ d : unitInterval, t < d ∧ (d : ℝ) < t + η ∧ f d < f s) := by
  have hs0' : (0 : ℝ) < s := hs0
  have ht1' : (t : ℝ) < 1 := ht1
  constructor
  · by_contra hcon
    push Not at hcon
    let a₀ : unitInterval := ⟨max 0 ((s : ℝ) - η / 2), le_max_left _ _,
      max_le zero_le_one (by linarith [s.2.2])⟩
    have ha₀s : a₀ < s := show max 0 ((s : ℝ) - η / 2) < s from max_lt hs0' (by linarith)
    have hlow : ∀ y ∈ Icc a₀ t, f s ≤ f y := by
      intro y hy
      rcases lt_or_ge y s with hys | hys
      · apply hcon y _ hys
        have : (s : ℝ) - η / 2 ≤ y := (le_max_right _ _).trans (show (a₀ : ℝ) ≤ y from hy.1)
        linarith
      · exact hmin y ⟨hys, hy.2⟩
    have := eq_of_two_min hC ⟨ha₀s, hu.1.trans hu.2⟩ ⟨ha₀s.trans hu.1, hu.2⟩ rfl huEq hlow
    exact hu.1.ne this
  · by_contra hcon
    push Not at hcon
    let d₀ : unitInterval := ⟨min 1 ((t : ℝ) + η / 2),
      le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩
    have htd₀ : t < d₀ := show (t : ℝ) < min 1 ((t : ℝ) + η / 2) from lt_min ht1' (by linarith)
    have hlow : ∀ y ∈ Icc s d₀, f s ≤ f y := by
      intro y hy
      rcases le_or_gt y t with hyt | hty
      · exact hmin y ⟨hy.1, hyt⟩
      · apply hcon y hty
        have : (y : ℝ) ≤ (t : ℝ) + η / 2 := (show (y : ℝ) ≤ d₀ from hy.2).trans (min_le_right _ _)
        linarith
    have := eq_of_two_min hC ⟨hu.1, hu.2.trans htd₀⟩ ⟨hu.1.trans hu.2, htd₀⟩ huEq heq.symm hlow
    exact hu.2.ne this

/-- (C1) form of `chord_windows`: away from the root chord, an ordered minimality chord of a
nonnegative excursion has arbitrarily narrow low end windows around a high middle interval. The
windows stay inside the open unit interval on the sides where the chord does. -/
theorem chord_windows_C1 (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hpos : ∀ u, 0 ≤ f u)
    (hC : DistinctIntervalMinima (ofContinuous (T := 1) f))
    {s t : unitInterval} (hst : s < t) (hroot : (s, t) ≠ (0, 1))
    (hchord : (s, t) ∈ continuousChordRelation f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b c d : unitInterval, a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∀ u ∈ Icc a b, dist s u < ε) ∧ (∀ u ∈ Icc c d, dist t u < ε) ∧
      (0 < s → 0 < a) ∧ (t < 1 → d < 1) ∧
      ∃ L : ℝ, f a < L ∧ f d < L ∧ ∀ u ∈ Icc b c, L < f u := by
  obtain ⟨heq, hmin⟩ := (ordered_chord_iff f hst.le).mp hchord
  have hstR : (s : ℝ) < t := hst
  by_cases hstrict : ∀ u ∈ Ioo s t, f s < f u
  · let δ := min (ε / 2) (((t : ℝ) - s) / 3)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
    have hδt : δ ≤ ((t : ℝ) - s) / 3 := min_le_right _ _
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    let b : unitInterval := ⟨(s : ℝ) + δ, ⟨by linarith [s.2.1], by linarith [t.2.2]⟩⟩
    let c : unitInterval := ⟨(t : ℝ) - δ, ⟨by linarith [s.2.1], by linarith [t.2.2]⟩⟩
    have hsb : s < b := show (s : ℝ) < (s : ℝ) + δ by linarith
    have hbc : b < c := show (s : ℝ) + δ < (t : ℝ) - δ by linarith
    have hct : c < t := show (t : ℝ) - δ < (t : ℝ) by linarith
    obtain ⟨u, hu, huMin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hbc.le) f.continuous.continuousOn
    obtain ⟨L, hsL, hLu⟩ := exists_between (hstrict u ⟨hsb.trans_le hu.1, hu.2.trans_lt hct⟩)
    refine ⟨s, b, c, t, hsb.le, hbc, hct.le, ?_, ?_, id, id, L, hsL, heq ▸ hsL, ?_⟩
    · intro v hv
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ v from hv.1))]
      have hv' : (v : ℝ) ≤ (s : ℝ) + δ := hv.2
      linarith
    · intro v hv
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (v : ℝ) ≤ t from hv.2))]
      have hv' : (t : ℝ) - δ ≤ v := hv.1
      linarith
    · exact fun v hv => hLu.trans_le (huMin hv)
  push Not at hstrict
  obtain ⟨u, hu, hu'⟩ := hstrict
  have huEq : f u = f s := le_antisymm hu' (hmin u (Ioo_subset_Icc_self hu))
  have hu0 : (0 : unitInterval) < u := lt_of_le_of_lt (unitInterval.nonneg' (t := s)) hu.1
  have hu1 : u < 1 := lt_of_lt_of_le hu.2 (unitInterval.le_one' (t := t))
  have hs0 : 0 < s := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := s)) with h | h
    · exfalso
      have hs : s = 0 := h.symm
      have ht : t < 1 :=
        lt_of_le_of_ne (unitInterval.le_one' (t := t)) fun ht => hroot (Prod.ext hs ht)
      have hfs : f s = 0 := by rw [hs, hf0]
      have := eq_of_two_min hC (a := 0) (b := 1) ⟨hu0, hu1⟩ ⟨hu0.trans hu.2, ht⟩
        (huEq.trans hfs) (heq.symm.trans hfs) (fun y _ => hpos y)
      exact hu.2.ne this
    · exact h
  have ht1 : t < 1 := by
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with h | h
    · exfalso
      have hft : f t = 0 := by rw [h, hf1]
      have := eq_of_two_min hC (a := 0) (b := 1) ⟨hs0, hu.1.trans hu1⟩ ⟨hu0, hu1⟩
        (heq.trans hft) (huEq.trans (heq.trans hft)) (fun y _ => hpos y)
      exact hu.1.ne this
    · exact h
  have hs0' : (0 : ℝ) < s := hs0
  have ht1' : (t : ℝ) < 1 := ht1
  set η := min ε (min ((s : ℝ) / 2) ((1 - (t : ℝ)) / 2)) with hηdef
  have hη : 0 < η := lt_min hε (lt_min (by linarith) (by linarith))
  have hηε : η ≤ ε := min_le_left _ _
  have hηs : η ≤ (s : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηt : η ≤ (1 - (t : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨⟨a, ha1, ha2, haL⟩, ⟨d, hd1, hd2, hdL⟩⟩ :=
    dips_of_C1 hC hs0 ht1 hu heq huEq hmin hη
  obtain ⟨L, hL, hLs⟩ := exists_between (max_lt haL hdL)
  refine ⟨a, s, t, d, ha2.le, hst, hd1.le, ?_, ?_, fun _ => ?_, fun _ => ?_, L,
    (le_max_left _ _).trans_lt hL, (le_max_right _ _).trans_lt hL,
    fun v hv => hLs.trans_le (hmin v hv)⟩
  · intro v hv
    have h1 : (a : ℝ) ≤ v := hv.1
    have h2 : (v : ℝ) ≤ s := hv.2
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro v hv
    have h1 : (t : ℝ) ≤ v := hv.1
    have h2 : (v : ℝ) ≤ d := hv.2
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · show (0 : ℝ) < a
    linarith
  · show (d : ℝ) < 1
    linarith

/-- Deterministic grid-index form of `approximates_windows`: a path uniformly close to a
low–high–low window configuration has a level successor from the left window to the right one,
measured in grid indices `⌊N u⌋`. -/
theorem exists_levelSuccessor_windows {a b c d : unitInterval} {L : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha : f a < L) (hd : f d < L) (hmid : ∀ u ∈ Icc b c, L < f u) :
    ∃ δ > 0, ∀ (w : List ℤ) (B : ℝ), IsTreeExcursion w → 0 < B →
      (∀ u, |stepPath w B u - f u| < δ) →
      ∃ l m, ⌊(w.length : ℝ) * (a : ℝ)⌋₊ ≤ l ∧ l < ⌊(w.length : ℝ) * (b : ℝ)⌋₊ ∧
        ⌊(w.length : ℝ) * (c : ℝ)⌋₊ ≤ m ∧ m ≤ ⌊(w.length : ℝ) * (d : ℝ)⌋₊ ∧
        IsLevelSuccessor w l m := by
  obtain ⟨v, hv, hvmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hbc) f.continuous.continuousOn
  let δ := min ((L - max (f a) (f d)) / 2) ((f v - L) / 4)
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr (max_lt ha hd)))
    (div_pos (sub_pos.mpr (hmid v hv)) (by norm_num))
  have hδlow : δ ≤ (L - max (f a) (f d)) / 2 := min_le_left _ _
  have hδhigh : δ ≤ (f v - L) / 4 := min_le_right _ _
  refine ⟨δ, hδ, fun w B hx hB hn => ?_⟩
  classical
  let W : ℕ → ℝ := fun i => ((w.take i).sum : ℝ) / B
  let F := gridIndex w
  have hW (u : unitInterval) : |W (F u) - f u| < δ := hn u
  have hlowA : W (F a) < L := by linarith [(abs_lt.mp (hW a)).2, le_max_left (f a) (f d)]
  have hlowD : W (F d) < L := by linarith [(abs_lt.mp (hW d)).2, le_max_right (f a) (f d)]
  have hhigh (i : ℕ) (hib : F b ≤ i) (hic : i ≤ F c) : L + 2 * δ < W i := by
    obtain ⟨u, hu, rfl⟩ := time_of_index_between hbc hib hic
    change L + 2 * δ < W (F u)
    have hfu : f v ≤ f u := hvmin hu
    have herr := (abs_lt.mp (hW u)).1
    linarith only [herr, hfu, hδhigh, hδ]
  let l := Nat.findGreatest (fun i => W i ≤ L + 2 * δ) (F b)
  have halow : W (F a) ≤ L + 2 * δ := by linarith
  have hal : F a ≤ l := Nat.le_findGreatest (gridIndex_mono w hab) halow
  have hlb : l ≤ F b := Nat.findGreatest_le _
  have hlhigh : W l ≤ L + 2 * δ := Nat.findGreatest_spec (P := fun i => W i ≤ L + 2 * δ)
    (gridIndex_mono w hab) halow
  have hllt : l < F b := lt_of_le_of_ne hlb fun h =>
    (hhigh (F b) le_rfl (gridIndex_mono w hbc)).not_ge (h ▸ hlhigh)
  have hl : L < W l := by
    have hj : L + 2 * δ < W (l + 1) := lt_of_not_ge
      (Nat.findGreatest_is_greatest (P := fun i => W i ≤ L + 2 * δ)
        (Nat.lt_succ_self _) hllt)
    have hi : l < w.length := hllt.trans_le (le_gridIndex w b)
    have hdif : W (l + 1) - W l ≤ 2 * δ := step_grid_diff_le (tree_length_pos hx) hn hi
    linarith
  have hdrop : (w.take (F d)).sum < (w.take l).sum := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hB).mp (hlowD.trans hl)
  obtain ⟨m, hlm, hmd, hsucc⟩ := exists_levelSuccessor_before hx.1
    (hlb.trans (gridIndex_mono w (hbc.trans hcd))) (le_gridIndex w d) hdrop
  have hmlow : W m ≤ L + 2 * δ := by
    apply le_trans _ hlhigh
    apply (div_le_div_iff_of_pos_right hB).mpr
    have hprefix : (w.take m).sum = (w.take l).sum - 1 := hsucc.2.1
    exact_mod_cast (show (w.take m).sum ≤ (w.take l).sum by rw [hprefix]; omega)
  have hcm : F c ≤ m := by
    by_contra! hm
    by_cases hb' : m ≤ F b
    · exact Nat.findGreatest_is_greatest (P := fun i => W i ≤ L + 2 * δ) hlm hb' hmlow
    · exact (hhigh m (by omega) hm.le).not_ge hmlow
  exact ⟨l, m, hal, hllt, hcm, hmd, hsucc⟩

end

end BGW.Laminations.LongCycleFactorization.AuxWindows
