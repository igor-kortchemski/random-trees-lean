/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.TreeDissection
public import BGW.Skorokhod.Continuous
public import BGW.Laminations.Brownian
import Mathlib.Topology.Algebra.Order.Floor

/-! # Auxiliary continuous-path infrastructure for Brownian walk approximation -/

@[expose] public section

open Set Filter Topology
open BGW BGW.Skorokhod BGW.ContinuumTrees.Coding
open scoped Topology

namespace BGW.Laminations.ConditionedDissection

noncomputable section

private def gridTime (x : List ℤ) (i : ℕ) (hi : i ≤ x.length) : unitInterval :=
  ⟨(i : ℝ) / x.length, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
    by_cases h : x.length = 0
    · simp [h]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr (by exact_mod_cast hi)⟩

private theorem le_gridIndex (x : List ℤ) (t : unitInterval) :
    ⌊(x.length : ℝ) * (t : ℝ)⌋₊ ≤ x.length :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg _))

private theorem excursionLeafCount_succ {x : List ℤ} {i : ℕ} (hi : i < x.length) :
    excursionLeafCount x (i + 1) = excursionLeafCount x i + if x[i] = -1 then 1 else 0 := by
  simp only [excursionLeafCount, List.take_succ_eq_append_getElem hi, List.count_append,
    List.count_singleton, beq_iff_eq]

private theorem exists_leaf_between {x : List ℤ} {a b : ℕ} (hb : b ≤ x.length)
    (h : excursionLeafCount x a < excursionLeafCount x b) :
    ∃ i, a ≤ i ∧ ∃ hi : i < x.length, i < b ∧ x[i] = -1 := by
  induction b with
  | zero => simp [excursionLeafCount] at h
  | succ b ih =>
    have hbl : b < x.length := by omega
    by_cases h' : excursionLeafCount x a < excursionLeafCount x b
    · obtain ⟨i, hai, hi, hib, hleaf⟩ := ih hbl.le h'
      exact ⟨i, hai, hi, hib.trans (Nat.lt_succ_self _), hleaf⟩
    · by_cases hleaf : x[b] = -1
      · have hab : a ≤ b := by
          by_contra! hba
          exact h.not_ge (excursionLeafCount_mono x (show b + 1 ≤ a by omega))
        exact ⟨b, hab, hbl, Nat.lt_succ_self _, hleaf⟩
      · rw [excursionLeafCount_succ hbl, ite_eq_right hleaf, add_zero] at h
        exact (h' h).elim

private theorem eventually_leafClock_close {x : ℕ → List ℤ} (h : UniformLeafClock x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : unitInterval,
      dist (excursionLeafTime (x n) ⌊((x n).length : ℝ) * (t : ℝ)⌋₊) t < ε := by
  filter_upwards [h.eventually (eventually_lt_nhds hε)] with n hn t
  apply lt_of_le_of_lt ?_ hn
  rw [Subtype.dist_eq, Real.dist_eq]
  refine le_ciSup (f := fun u : unitInterval =>
    |(excursionLeafTime (x n) ⌊((x n).length : ℝ) * (u : ℝ)⌋₊ : ℝ) - (u : ℝ)|) ?_ t
  refine ⟨1, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hleaf := (excursionLeafTime (x n) ⌊((x n).length : ℝ) * (u : ℝ)⌋₊).property
  exact abs_le.mpr ⟨by linarith [hleaf.1, u.property.2], by linarith [hleaf.2, u.property.1]⟩

/-- Diagonal pairs are approximated by chords at individual leaves. -/
public theorem approximates_diagonal {x : ℕ → List ℤ} (hclock : UniformLeafClock x)
    (s : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ q ∈ walkChordRelation (x n), dist (s, s) q < ε := by
  let δ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  let a : unitInterval := ⟨max 0 ((s : ℝ) - δ), le_max_left _ _,
    max_le zero_le_one (by linarith [s.property.2])⟩
  let b : unitInterval := ⟨min 1 ((s : ℝ) + δ),
    le_min zero_le_one (by linarith [s.property.1]), min_le_left _ _⟩
  have hab : a < b := show max 0 ((s : ℝ) - δ) < min 1 ((s : ℝ) + δ) by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith [s.property.1]⟩,
      ⟨by linarith [s.property.2], by linarith⟩⟩
  let η := min δ (((b : ℝ) - a) / 3)
  have hη : 0 < η := lt_min hδ (div_pos (sub_pos.mpr hab) (by norm_num))
  have hηdist : η ≤ ((b : ℝ) - a) / 3 := min_le_right _ _
  have hηδ : η ≤ δ := min_le_left _ _
  filter_upwards [eventually_leafClock_close hclock hη] with n hn
  let l := ⌊((x n).length : ℝ) * (a : ℝ)⌋₊
  let m := ⌊((x n).length : ℝ) * (b : ℝ)⌋₊
  have ha := abs_lt.mp (show |(excursionLeafTime (x n) l : ℝ) - (a : ℝ)| < η from hn a)
  have hb := abs_lt.mp (show |(excursionLeafTime (x n) m : ℝ) - (b : ℝ)| < η from hn b)
  have hlt : excursionLeafTime (x n) l < excursionLeafTime (x n) m :=
    show (excursionLeafTime (x n) l : ℝ) < (excursionLeafTime (x n) m : ℝ) by
      linarith [ha.2, hb.1]
  have hcount : excursionLeafCount (x n) l < excursionLeafCount (x n) m := by
    change (excursionLeafTime (x n) l : ℝ) < (excursionLeafTime (x n) m : ℝ) at hlt
    rw [coe_excursionLeafTime, coe_excursionLeafTime,
      div_lt_div_iff_of_pos_right (by positivity)] at hlt
    exact_mod_cast hlt
  obtain ⟨i, hli, hi, him, hleaf⟩ := exists_leaf_between (le_gridIndex (x n) b) hcount
  have hsuc : IsLevelSuccessor (x n) i (i + 1) := by
    refine ⟨Nat.le_succ _, ?_, fun j hj hj' hEq => ?_⟩
    · rw [List.sum_take_succ _ _ hi, hleaf]
      ring
    · have : j = i := by omega
      subst j
      omega
  have hclose (j : ℕ) (hlj : l ≤ j) (hjm : j ≤ m) :
      dist s (excursionLeafTime (x n) j) < ε := by
    have hlow : (excursionLeafTime (x n) l : ℝ) ≤ excursionLeafTime (x n) j :=
      excursionLeafTime_mono _ hlj
    have hhigh : (excursionLeafTime (x n) j : ℝ) ≤ excursionLeafTime (x n) m :=
      excursionLeafTime_mono _ hjm
    have ha' : (s : ℝ) - δ ≤ (a : ℝ) := le_max_right _ _
    have hb' : (b : ℝ) ≤ (s : ℝ) + δ := min_le_right _ _
    change |(s : ℝ) - (excursionLeafTime (x n) j : ℝ)| < ε
    exact abs_lt.mpr ⟨by linarith [hb.2], by linarith [ha.1]⟩
  exact ⟨(excursionLeafTime (x n) i, excursionLeafTime (x n) (i + 1)),
    ⟨i, i + 1, Nat.lt_succ_self _, hi, hsuc, Or.inl rfl⟩,
    max_lt (hclose i hli him.le) (hclose (i + 1) (by omega) him)⟩


/-- The ordered minimality condition in pointwise form. -/
public theorem ordered_chord_iff (f : C(unitInterval, ℝ)) {s t : unitInterval}
    (h : s ≤ t) : (s, t) ∈ continuousChordRelation f ↔
      f s = f t ∧ ∀ u ∈ Icc s t, f s ≤ f u := by
  change (f (min s t) = f (max s t) ∧ f (min s t) = intervalMin f s t) ↔ _
  rw [min_eq_left h, max_eq_right h]
  constructor
  · rintro ⟨heq, hmin⟩
    exact ⟨heq, fun u hu => hmin.le.trans (intervalMin_le f s t (by rwa [uIcc_of_le h]))⟩
  · rintro ⟨heq, hmin⟩
    exact ⟨heq, le_antisymm (le_intervalMin f s t (by rwa [uIcc_of_le h]))
      (intervalMin_le_left f s t)⟩

private theorem localMin_of_window {f : C(unitInterval, ℝ)} {a u b : unitInterval}
    (ha : a < u) (hb : u < b) (h : ∀ v ∈ Icc a b, f u ≤ f v) :
    IsLocalMin f u := by
  filter_upwards [Ioo_mem_nhds ha hb] with v hv
  exact h v (Ioo_subset_Icc_self hv)

/-- Away from the root chord, ordered minimality chords have arbitrarily narrow endpoint
windows. The two outer values lie strictly below the minimum on the middle interval. -/
public theorem chord_windows (f : C(unitInterval, ℝ)) (hf : DistinctLocalMinima f)
    (hmin0 : ∀ v, f 0 ≤ f v) (hmin1 : ∀ v, f 1 ≤ f v)
    {s t : unitInterval} (hst : s < t) (hroot : (s, t) ≠ (0, 1))
    (hchord : (s, t) ∈ continuousChordRelation f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b c d : unitInterval, a < b ∧ b ≤ c ∧ c < d ∧
      (∀ u ∈ Icc a b, dist s u < ε) ∧ (∀ u ∈ Icc c d, dist t u < ε) ∧
      ∃ L : ℝ, f a < L ∧ f d < L ∧ ∀ u ∈ Icc b c, L < f u := by
  obtain ⟨heq, hmin⟩ := (ordered_chord_iff f hst.le).mp hchord
  by_cases hstrict : ∀ u ∈ Ioo s t, f s < f u
  · have hstR : (s : ℝ) < t := hst
    let δ := min (ε / 2) (((t : ℝ) - s) / 3)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
    have hδt : δ ≤ ((t : ℝ) - s) / 3 := min_le_right _ _
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    let b : unitInterval := ⟨(s : ℝ) + δ,
      ⟨by linarith [s.property.1], by linarith [t.property.2]⟩⟩
    let c : unitInterval := ⟨(t : ℝ) - δ,
      ⟨by linarith [s.property.1], by linarith [t.property.2]⟩⟩
    have hsb : s < b := show (s : ℝ) < (s : ℝ) + δ by linarith
    have hbc : b ≤ c := show (s : ℝ) + δ ≤ (t : ℝ) - δ by linarith
    have hct : c < t := show (t : ℝ) - δ < (t : ℝ) by linarith
    obtain ⟨u, hu, huMin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hbc) f.continuous.continuousOn
    obtain ⟨L, hsL, hLu⟩ := exists_between (hstrict u ⟨hsb.trans_le hu.1, hu.2.trans_lt hct⟩)
    refine ⟨s, b, c, t, hsb, hbc, hct, ?_, ?_, L, hsL, heq ▸ hsL, ?_⟩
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
  have huLocal : IsLocalMin f u :=
    localMin_of_window hu.1 hu.2 (by simpa only [huEq] using hmin)
  have huInt : u ∈ Ioo (0 : unitInterval) 1 :=
    ⟨bot_le.trans_lt hu.1, hu.2.trans_le le_top⟩
  have hs0 : 0 < s := by
    apply bot_lt_iff_ne_bot.mpr
    intro hs
    have ht : t ≠ 1 := fun ht => hroot (Prod.ext hs ht)
    have htInt : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨bot_le.trans_lt hst, lt_top_iff_ne_top.mpr ht⟩
    have htLocal : IsLocalMin f t :=
      Filter.Eventually.of_forall (fun v => (heq.symm.trans (congrArg f hs)) ▸ hmin0 v)
    exact hu.2.ne (hf huInt htInt huLocal htLocal (huEq.trans heq))
  have ht1 : t < 1 := by
    apply lt_top_iff_ne_top.mpr
    intro ht
    have hsInt : s ∈ Ioo (0 : unitInterval) 1 := ⟨hs0, hst.trans_le le_top⟩
    have hsLocal : IsLocalMin f s :=
      Filter.Eventually.of_forall (fun v => (heq.trans (congrArg f ht)) ▸ hmin1 v)
    exact hu.1.ne (hf hsInt huInt hsLocal huLocal huEq.symm)
  have ha : ∃ a < s, dist s a < ε ∧ f a < f s := by
    by_contra! hn
    have hnbr := Metric.ball_mem_nhds s hε
    obtain ⟨l, hl, hls⟩ := exists_Ioc_subset_of_mem_nhds hnbr ⟨0, hs0⟩
    have hslocal : IsLocalMin f s := by
      filter_upwards [Ioo_mem_nhds hl hst] with v hv
      by_cases hvs : v < s
      · exact hn v hvs (by rw [dist_comm]; exact hls ⟨hv.1, hvs.le⟩)
      · exact hmin v ⟨le_of_not_gt hvs, hv.2.le⟩
    exact hu.1.ne (hf ⟨hs0, hst.trans_le le_top⟩ huInt hslocal huLocal huEq.symm)
  have hd : ∃ d > t, dist t d < ε ∧ f d < f t := by
    by_contra! hn
    obtain ⟨r, hr, htr⟩ := exists_Ico_subset_of_mem_nhds (Metric.ball_mem_nhds t hε) ⟨1, ht1⟩
    have htlocal : IsLocalMin f t := by
      filter_upwards [Ioo_mem_nhds hst hr] with v hv
      by_cases htv : t < v
      · exact hn v htv (by rw [dist_comm]; exact htr ⟨htv.le, hv.2⟩)
      · exact heq ▸ hmin v ⟨hv.1.le, le_of_not_gt htv⟩
    exact hu.2.ne (hf huInt ⟨bot_le.trans_lt hst, ht1⟩ huLocal htlocal (huEq.trans heq))
  obtain ⟨a, ha, had, haL⟩ := ha
  obtain ⟨d, hd, hdd, hdL⟩ := hd
  obtain ⟨L, hL, hLs⟩ := exists_between (max_lt haL (hdL.trans_eq heq.symm))
  refine ⟨a, s, t, d, ha, hst.le, hd, ?_, ?_, L, (le_max_left _ _).trans_lt hL,
    (le_max_right _ _).trans_lt hL, fun u hu => hLs.trans_le (hmin u hu)⟩
  · intro v hv
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (v : ℝ) ≤ s from hv.2))]
    rw [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ s from ha.le))] at had
    exact (sub_le_sub_left (show (a : ℝ) ≤ v from hv.1) _).trans_lt had
  · intro v hv
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show (t : ℝ) ≤ v from hv.1))]
    rw [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (show (t : ℝ) ≤ d from hd.le))] at hdd
    exact (neg_le_neg (sub_le_sub_left (show (v : ℝ) ≤ d from hv.2) _)).trans_lt hdd


private theorem tree_length_pos {x : List ℤ} (hx : IsTreeExcursion x) : 0 < x.length := by
  by_contra! h
  have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have hs := hx.2.1
  simp [hnil] at hs


private theorem gridIndex_gridTime (x : List ℤ) (h : 0 < x.length) {i : ℕ}
    (hi : i ≤ x.length) :
    ⌊(x.length : ℝ) * (gridTime x i hi : ℝ)⌋₊ = i := by
  change ⌊(x.length : ℝ) * ((i : ℝ) / x.length)⌋₊ = i
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.ne'), Nat.floor_natCast]

private theorem stepPath_gridTime (x : List ℤ) (B : ℝ) (h : 0 < x.length)
    {i : ℕ} (hi : i ≤ x.length) :
    stepPath x B (gridTime x i hi) = ((x.take i).sum : ℝ) / B := by
  change ((x.take ⌊(x.length : ℝ) * (gridTime x i hi : ℝ)⌋₊).sum : ℝ) / B = _
  rw [gridIndex_gridTime x h hi]

private theorem leftLim_stepPath (x : List ℤ) (B : ℝ) (h : 0 < x.length)
    {t : unitInterval} (ht : 0 < t) :
    Function.leftLim (stepPath x B) t =
      ((x.take (⌈(x.length : ℝ) * (t : ℝ)⌉ - 1).toNat).sum : ℝ) / B := by
  let a : unitInterval → ℝ := fun r => x.length * (r : ℝ)
  have ha : Continuous a := continuous_const.mul continuous_subtype_val
  have hmono : StrictMono a := fun _ _ hlt => mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr h)
  have hlim : Tendsto a (𝓝[<] t) (𝓝[<] (a t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with r hr using hmono hr⟩
  let _ := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto
  have hfloor := (tendsto_floor_left_pure_ceil_sub_one (a t)).comp hlim
  change Tendsto (fun r : unitInterval => ((x.take ⌊a r⌋₊).sum : ℝ) / B)
    (𝓝[<] t) (𝓝 (((x.take (⌈a t⌉ - 1).toNat).sum : ℝ) / B))
  simpa only [Function.comp_def, Int.floor_toNat] using
    (tendsto_pure_nhds (fun j : ℤ => ((x.take j.toNat).sum : ℝ) / B) _).comp hfloor


private theorem exists_levelSuccessor_before {x : List ℤ}
    (hx : ∀ y ∈ x, -1 ≤ y) {l b : ℕ} (hlb : l ≤ b) (hb : b ≤ x.length)
    (hdrop : (x.take b).sum < (x.take l).sum) :
    ∃ m, l < m ∧ m ≤ b ∧ IsLevelSuccessor x l m := by
  classical
  have hex : ∃ m, l ≤ m ∧ (x.take m).sum < (x.take l).sum := ⟨b, hlb, hdrop⟩
  let m := Nat.find hex
  obtain ⟨hlm, hlt⟩ := Nat.find_spec hex
  have hmb : m ≤ b := Nat.find_min' hex ⟨hlb, hdrop⟩
  change (x.take m).sum < (x.take l).sum at hlt
  have hlm' : l < m := lt_of_le_of_ne hlm fun h =>
    hlt.ne (congrArg (fun i => (x.take i).sum) h.symm)
  have hprev : (x.take l).sum ≤ (x.take (m - 1)).sum := by
    by_contra! h
    exact Nat.find_min hex (show m - 1 < m by omega) ⟨by omega, h⟩
  have hidx : m - 1 < x.length := by omega
  have hstep := List.sum_take_succ x (m - 1) hidx
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hstep
  have hge := hx _ (List.getElem_mem hidx)
  refine ⟨m, hlm', hmb, hlm, by omega, ?_⟩
  intro j hlj hjm hEq
  exact Nat.find_min hex hjm ⟨hlj, by omega⟩


private theorem eventually_path_close {f : C(unitInterval, ℝ)} {x : ℕ → List ℤ} {B : ℕ → ℝ}
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 (ofContinuous (T := 1) f)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t : unitInterval, |stepPath (x n) (B n) t - f t| < δ := by
  filter_upwards [(tendsto_iSup_dist_of_tendsto_ofContinuous hwalk).eventually
    (eventually_lt_nhds hδ)] with n hn t
  rw [← Real.dist_eq]
  refine (le_ciSup ?_ t).trans_lt hn
  simpa [ofContinuous] using
    bddAbove_comp_dist (T := 1) zero_le_one (stepPath (x n) (B n))
      (ofContinuous (T := 1) f) (OrderIso.refl _)

private theorem tendsto_step_eval {f : C(unitInterval, ℝ)} {x : ℕ → List ℤ} {B : ℕ → ℝ}
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 (ofContinuous (T := 1) f)))
    (t : unitInterval) :
    Tendsto (fun n => stepPath (x n) (B n) t) atTop (𝓝 (f t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  simpa only [Real.dist_eq] using (eventually_path_close hwalk hε).mono fun n hn => hn t

/-- Uniform convergence of the tree steps forces a continuous excursion with zero endpoints. -/
public theorem continuous_excursion_endpoints {f : C(unitInterval, ℝ)} {x : ℕ → List ℤ}
    {B : ℕ → ℝ} (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 (ofContinuous (T := 1) f))) :
    f 0 = 0 ∧ f 1 = 0 ∧ ∀ t : unitInterval, 0 ≤ f t := by
  have hzero (n : ℕ) : stepPath (x n) (B n) 0 = 0 := by
    change (((x n).take ⌊((x n).length : ℝ) * ((0 : unitInterval) : ℝ)⌋₊).sum : ℝ) /
      (B n) = 0
    simp
  have hf0 : f 0 = 0 :=
    tendsto_nhds_unique (tendsto_step_eval hwalk 0)
      (tendsto_const_nhds.congr fun n => (hzero n).symm)
  have hpre (t : unitInterval) (ht : t < 1) : 0 ≤ f t := by
    apply ge_of_tendsto (tendsto_step_eval hwalk t)
    filter_upwards [] with n
    apply div_nonneg _ (hB n).le
    have hp := tree_length_pos (hx n)
    have hlt : (t : ℝ) < 1 := ht
    have hi : ⌊((x n).length : ℝ) * (t : ℝ)⌋₊ < (x n).length :=
      (Nat.floor_lt' hp.ne').mpr (by
        simpa using mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hp))
    exact_mod_cast (hx n).2.2 _ hi
  have h1ge : 0 ≤ f 1 := by
    let _ := nhdsLT_neBot_of_exists_lt
      (show ∃ t : unitInterval, t < 1 from ⟨0, zero_lt_one⟩)
    have hcont : ContinuousWithinAt f (Iio 1) 1 := f.continuous.continuousWithinAt
    apply ge_of_tendsto hcont.tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hpre t ht
  have h1le : f 1 ≤ 0 := by
    apply le_of_tendsto (tendsto_step_eval hwalk 1)
    filter_upwards [] with n
    change (((x n).take ⌊((x n).length : ℝ) * ((1 : unitInterval) : ℝ)⌋₊).sum : ℝ) /
      (B n) ≤ 0
    have hfloor : ⌊((x n).length : ℝ) * ((1 : unitInterval) : ℝ)⌋₊ = (x n).length := by
      simp
    rw [hfloor, List.take_length, (hx n).2.1]
    exact div_nonpos_iff.mpr (Or.inr ⟨by norm_num, (hB n).le⟩)
  have hf1 := le_antisymm h1le h1ge
  refine ⟨hf0, hf1, fun t => ?_⟩
  rcases lt_or_eq_of_le (show t ≤ 1 from le_top) with ht | rfl
  · exact hpre t ht
  · exact h1ge

private theorem step_grid_diff_le {f : C(unitInterval, ℝ)} {x : List ℤ} {B δ : ℝ}
    (hpos : 0 < x.length) (hclose : ∀ t, |stepPath x B t - f t| < δ)
    {i : ℕ} (hi : i < x.length) :
    ((x.take (i + 1)).sum : ℝ) / B - ((x.take i).sum : ℝ) / B ≤ 2 * δ := by
  let t := gridTime x (i + 1) hi
  have ht : 0 < t := show 0 < ((i + 1 : ℕ) : ℝ) / x.length by positivity
  have hceil : ⌈(x.length : ℝ) * (t : ℝ)⌉ = (i + 1 : ℕ) := by
    change ⌈(x.length : ℝ) * (((i + 1 : ℕ) : ℝ) / x.length)⌉ = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hpos.ne'), Int.ceil_natCast]
  have hlim := leftLim_stepPath x B hpos ht
  have hprev : ((⌈(x.length : ℝ) * (t : ℝ)⌉ - 1).toNat) = i := by rw [hceil]; omega
  rw [hprev] at hlim
  let _ := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hleft : f t - Function.leftLim (stepPath x B) t ≤ δ := by
    apply le_of_tendsto ((f.continuous.continuousAt.continuousWithinAt
      (s := Iio t)).tendsto.sub ((isCadlag (stepPath x B)).tendsto_nhdsLT_leftLim t))
    exact Eventually.of_forall fun u => by
      linarith [(abs_lt.mp (hclose u)).1]
  have hright := (abs_lt.mp (hclose t)).2
  rw [hlim] at hleft
  rw [stepPath_gridTime x B hpos (show i + 1 ≤ x.length from hi)] at hright
  linarith

private def gridIndex (x : List ℤ) (t : unitInterval) : ℕ :=
  ⌊(x.length : ℝ) * (t : ℝ)⌋₊

private theorem gridIndex_mono (x : List ℤ) : Monotone (gridIndex x) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

private theorem time_of_index_between {x : List ℤ} {a b : unitInterval} (hab : a ≤ b)
    {j : ℕ} (ha : gridIndex x a ≤ j) (hb : j ≤ gridIndex x b) :
    ∃ u ∈ Icc a b, gridIndex x u = j := by
  by_cases hj : j = gridIndex x a
  · exact ⟨a, ⟨le_rfl, hab⟩, hj.symm⟩
  have hx : 0 < x.length := by
    have hbj : gridIndex x b ≤ x.length := le_gridIndex x b
    omega
  have hjx : j ≤ x.length := hb.trans (le_gridIndex x b)
  refine ⟨gridTime x j hjx, ⟨?_, ?_⟩, gridIndex_gridTime x hx hjx⟩
  · change (a : ℝ) ≤ (j : ℝ) / x.length
    apply (le_div_iff₀ (Nat.cast_pos.mpr hx)).mpr
    rw [mul_comm]
    exact (Nat.lt_of_floor_lt (lt_of_le_of_ne ha (Ne.symm hj))).le
  · change (j : ℝ) / x.length ≤ (b : ℝ)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hx)).mpr
    rw [mul_comm]
    exact (Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) b.2.1)).mp hb

/-- A low–high–low window produces a successor chord between the two end windows. -/
public theorem approximates_windows {f : C(unitInterval, ℝ)} {x : ℕ → List ℤ} {B : ℕ → ℝ}
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 (ofContinuous (T := 1) f)))
    (hclock : UniformLeafClock x) {s t a b c d : unitInterval} {L ε : ℝ} (hε : 0 < ε)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hs : ∀ u ∈ Icc a b, dist s u < ε / 2) (ht : ∀ u ∈ Icc c d, dist t u < ε / 2)
    (ha : f a < L) (hd : f d < L) (hmid : ∀ u ∈ Icc b c, L < f u) :
    ∀ᶠ n in atTop, ∃ q ∈ walkChordRelation (x n), dist (s, t) q < ε := by
  obtain ⟨v, hv, hvmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hbc) f.continuous.continuousOn
  let δ := min ((L - max (f a) (f d)) / 2) ((f v - L) / 4)
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr (max_lt ha hd)))
    (div_pos (sub_pos.mpr (hmid v hv)) (by norm_num))
  have hδlow : δ ≤ (L - max (f a) (f d)) / 2 := min_le_left _ _
  have hδhigh : δ ≤ (f v - L) / 4 := min_le_right _ _
  filter_upwards [eventually_path_close hwalk hδ, eventually_leafClock_close hclock (half_pos hε)]
    with n hn hclockn
  classical
  let w := x n
  let W : ℕ → ℝ := fun i => ((w.take i).sum : ℝ) / B n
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
    have hdif : W (l + 1) - W l ≤ 2 * δ := step_grid_diff_le (tree_length_pos (hx n)) hn hi
    linarith
  have hdrop : (w.take (F d)).sum < (w.take l).sum := by
    exact_mod_cast (div_lt_div_iff_of_pos_right (hB n)).mp (hlowD.trans hl)
  obtain ⟨m, hlm, hmd, hsucc⟩ := exists_levelSuccessor_before (hx n).1
    (hlb.trans (gridIndex_mono w (hbc.trans hcd))) (le_gridIndex w d) hdrop
  have hmlow : W m ≤ L + 2 * δ := by
    apply le_trans _ hlhigh
    apply (div_le_div_iff_of_pos_right (hB n)).mpr
    have hprefix : (w.take m).sum = (w.take l).sum - 1 := hsucc.2.1
    exact_mod_cast (show (w.take m).sum ≤ (w.take l).sum by rw [hprefix]; omega)
  have hcm : F c ≤ m := by
    by_contra! hm
    by_cases hb' : m ≤ F b
    · exact Nat.findGreatest_is_greatest (P := fun i => W i ≤ L + 2 * δ) hlm hb' hmlow
    · exact (hhigh m (by omega) hm.le).not_ge hmlow
  obtain ⟨u, hu, huind⟩ := time_of_index_between hab hal hlb
  obtain ⟨v, hv, hvind⟩ := time_of_index_between hcd hcm hmd
  refine ⟨(excursionLeafTime w l, excursionLeafTime w m),
    ⟨l, m, hlm, hmd.trans (le_gridIndex w d), hsucc, Or.inl rfl⟩, max_lt ?_ ?_⟩
  · have h := hclockn u
    change dist (excursionLeafTime w (gridIndex w u)) u < ε / 2 at h
    rw [huind, dist_comm] at h
    exact (dist_triangle s u _).trans_lt ((add_lt_add (hs u hu) h).trans_eq (add_halves ε))
  · have h := hclockn v
    change dist (excursionLeafTime w (gridIndex w v)) v < ε / 2 at h
    rw [hvind, dist_comm] at h
    exact (dist_triangle t v _).trans_lt ((add_lt_add (ht v hv) h).trans_eq (add_halves ε))

/-- The first and last prefixes form the root successor chord. -/
public theorem approximates_root {x : ℕ → List ℤ} (hx : ∀ n, IsTreeExcursion (x n))
    (hclock : UniformLeafClock x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ q ∈ walkChordRelation (x n), dist (0, 1) q < ε := by
  filter_upwards [eventually_leafClock_close hclock hε] with n hn
  have hsucc : IsLevelSuccessor (x n) 0 (x n).length := by
    refine ⟨Nat.zero_le _, by simpa using (hx n).2.1, fun j _ hj => ?_⟩
    have hnonneg := (hx n).2.2 j hj
    simp only [List.take_zero, List.sum_nil]
    omega
  refine ⟨(excursionLeafTime (x n) 0, excursionLeafTime (x n) (x n).length),
    ⟨0, (x n).length, tree_length_pos (hx n), le_rfl, hsucc, Or.inl rfl⟩, max_lt ?_ ?_⟩
  · have h := hn 0
    simpa [dist_comm] using h
  · have h := hn 1
    simpa [dist_comm] using h

end

end BGW.Laminations.ConditionedDissection
