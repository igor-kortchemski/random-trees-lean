/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Matching jumps under Skorokhod convergence

This file packages the time-change characterization of J1 convergence in a form adapted to
matching values, left limits, and signed jumps of real-valued càdlàg paths.
-/

@[expose] public section

open Set Filter Topology
open scoped Classical BigOperators
open BGW.Skorokhod

noncomputable section

namespace BGW.Skorokhod

/-- Alignment convention u_n(σ_n t)→f(t), uniformly in values and clock;
[CurienKortchemski2014], l. 1033,1076–1090; `Basic.tendsto_iff_exists_timeChange`. -/
def JumpAligned (u : ℕ → D 1 ℝ) (f : D 1 ℝ) (σ : ℕ → TimeChange 1) : Prop :=
  Tendsto (fun n => ⨆ t : unitInterval, |(σ n t : ℝ) - (t : ℝ)|) atTop (𝓝 0) ∧
  Tendsto (fun n => ⨆ t : unitInterval, |u n (σ n t) - f t|) atTop (𝓝 0)

/-- Generic signed jump, including bottom convention Δf(0)=0;
[CurienKortchemski2014], l. 333–335,1082–1090. No spectral or excursion assumptions. -/
def pathJump (f : D 1 ℝ) (t : unitInterval) : ℝ := f t - Function.leftLim f t

private lemma leftLim_at_zero (p : unitInterval → ℝ) :
    Function.leftLim p 0 = p 0 := leftLim_eq_of_isBot (fun b => b.2.1)

private lemma leftLim_comp_timeChange (u : D 1 ℝ) (σ : TimeChange 1)
    (t : unitInterval) :
    Function.leftLim u (σ t) = Function.leftLim (fun s => u (σ s)) t := by
  by_cases ht : t = 0
  · subst t
    have hσ : σ (0 : unitInterval) = 0 := TimeChange.apply_zero σ zero_le_one
    simp only [leftLim_at_zero, hσ]
  · have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
    have hnebot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    symm
    apply leftLim_eq_of_tendsto (h := hnebot)
    apply ((isCadlag u).tendsto_nhdsLT_leftLim (σ t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨σ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact σ.strictMono hs

private lemma aligned_bddAbove (u f : D 1 ℝ) (σ : TimeChange 1) :
    BddAbove (Set.range fun t : unitInterval => |u (σ t) - f t|) := by
  simpa only [Real.dist_eq, abs_sub_comm] using bddAbove_range_dist f u σ

private lemma displacement_bddAbove (σ : TimeChange 1) :
    BddAbove (Set.range fun t : unitInterval => |(σ t : ℝ) - (t : ℝ)|) := by
  refine ⟨1, ?_⟩
  rintro x ⟨t, rfl⟩
  exact TimeChange.abs_sub_le σ zero_le_one t

private lemma leftLim_aligned_abs_le (u f : D 1 ℝ) (σ : TimeChange 1)
    (t : unitInterval) :
    |Function.leftLim u (σ t) - Function.leftLim f t| ≤
      ⨆ s : unitInterval, |u (σ s) - f s| := by
  rw [leftLim_comp_timeChange]
  by_cases ht : t = 0
  · subst t
    simp only [leftLim_at_zero]
    exact le_ciSup_of_le (aligned_bddAbove u f σ) 0 le_rfl
  · have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
    have hnebot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    have hu : Tendsto (fun s => u (σ s)) (𝓝[<] t)
        (𝓝 (Function.leftLim (fun s => u (σ s)) t)) := by
      apply tendsto_leftLim_of_tendsto
      refine ⟨Function.leftLim u (σ t), ?_⟩
      apply ((isCadlag u).tendsto_nhdsLT_leftLim (σ t)).comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨σ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact σ.strictMono hs
    have hf := (isCadlag f).tendsto_nhdsLT_leftLim t
    apply le_of_tendsto (hx := hnebot) (hu.sub hf).abs
    exact Eventually.of_forall fun s =>
      le_ciSup_of_le (aligned_bddAbove u f σ) s le_rfl

/-- Existing J1 characterization repackaged with this alignment direction;
[CurienKortchemski2014], l. 1033,1076–1082. -/
theorem exists_jumpAligned {u : ℕ → D 1 ℝ} {f : D 1 ℝ}
    (hu : Tendsto u atTop (𝓝 f)) : ∃ σ, JumpAligned u f σ := by
  obtain ⟨σ, hσ, hval⟩ := tendsto_iff_exists_timeChange.mp hu
  refine ⟨σ, hσ, ?_⟩
  simpa only [Real.dist_eq] using hval

/-- Both values AND left limits are controlled at the same matched time;
[CurienKortchemski2014], l. 1082–1090. Includes times 0 and 1. -/
theorem jumpAligned_leftLim {u : ℕ → D 1 ℝ} {f : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u f σ) :
    Tendsto (fun n => ⨆ t : unitInterval,
      |Function.leftLim (u n) (σ n t) - Function.leftLim f t|) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => ?_) (fun n => ?_) h.2
  · exact Real.iSup_nonneg fun t => abs_nonneg _
  · apply csSup_le (Set.range_nonempty _)
    rintro x ⟨t, rfl⟩
    exact leftLim_aligned_abs_le (u n) f (σ n) t

private lemma leftLim_aligned_bddAbove (u f : D 1 ℝ) (σ : TimeChange 1) :
    BddAbove (Set.range fun t : unitInterval =>
      |Function.leftLim u (σ t) - Function.leftLim f t|) := by
  refine ⟨⨆ s : unitInterval, |u (σ s) - f s|, ?_⟩
  rintro x ⟨t, rfl⟩
  exact leftLim_aligned_abs_le u f σ t

/-- A finite family of nonzero limiting jumps is matched injectively by σ;
Exact times σ_n(r), convergent pre/post values and signed jumps.
See [CurienKortchemski2014], l. 1082–1095. -/
theorem finite_jump_matching {u : ℕ → D 1 ℝ} {f : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u f σ)
    (S : Finset unitInterval) (hS : ∀ r ∈ S, pathJump f r ≠ 0) :
    (∀ n, Set.InjOn (σ n) (S : Set unitInterval)) ∧
    (∀ r ∈ S,
      Tendsto (fun n => σ n r) atTop (𝓝 r) ∧
      Tendsto (fun n => u n (σ n r)) atTop (𝓝 (f r)) ∧
      Tendsto (fun n => Function.leftLim (u n) (σ n r)) atTop
        (𝓝 (Function.leftLim f r)) ∧
      Tendsto (fun n => pathJump (u n) (σ n r)) atTop (𝓝 (pathJump f r))) ∧
    ∀ᶠ n in atTop, ∀ r ∈ S, pathJump (u n) (σ n r) ≠ 0 := by
  have hleft := jumpAligned_leftLim h
  have hpoint (r : unitInterval) :
      Tendsto (fun n => σ n r) atTop (𝓝 r) ∧
      Tendsto (fun n => u n (σ n r)) atTop (𝓝 (f r)) ∧
      Tendsto (fun n => Function.leftLim (u n) (σ n r)) atTop
        (𝓝 (Function.leftLim f r)) ∧
      Tendsto (fun n => pathJump (u n) (σ n r)) atTop (𝓝 (pathJump f r)) := by
    have hta : Tendsto (fun n => |(σ n r : ℝ) - (r : ℝ)|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _)
        (fun n => le_ciSup_of_le (displacement_bddAbove (σ n)) r le_rfl) h.1
    have htR : Tendsto (fun n => (σ n r : ℝ)) atTop (𝓝 (r : ℝ)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using hta
    have ht : Tendsto (fun n => σ n r) atTop (𝓝 r) := tendsto_subtype_rng.mpr htR
    have hva : Tendsto (fun n => |u n (σ n r) - f r|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _)
        (fun n => le_ciSup_of_le (aligned_bddAbove (u n) f (σ n)) r le_rfl) h.2
    have hv : Tendsto (fun n => u n (σ n r)) atTop (𝓝 (f r)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using hva
    have hla : Tendsto (fun n =>
        |Function.leftLim (u n) (σ n r) - Function.leftLim f r|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _)
        (fun n => le_ciSup_of_le (leftLim_aligned_bddAbove (u n) f (σ n)) r le_rfl) hleft
    have hl : Tendsto (fun n => Function.leftLim (u n) (σ n r)) atTop
        (𝓝 (Function.leftLim f r)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using hla
    exact ⟨ht, hv, hl, by simpa only [pathJump] using hv.sub hl⟩
  refine ⟨fun n => (σ n).injective.injOn, fun r _ => hpoint r, ?_⟩
  rw [eventually_all_finset]
  exact fun r hr => (hpoint r).2.2.2.eventually_ne (hS r hr)

private lemma exists_right_oscillation_real (f : D 1 ℝ) (t : unitInterval)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s : unitInterval,
      (t : ℝ) ≤ s → (s : ℝ) < (t : ℝ) + δ → dist (f s) (f t) < η := by
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp ((isCadlag f).isRightContinuous t) η hη
  refine ⟨δ, hδ, fun s hts hsδ => ?_⟩
  by_cases hst : s = t
  · simpa [hst] using hη
  · have hst' : (s : ℝ) ≠ t := fun h => hst (Subtype.ext h)
    have htlt : (t : ℝ) < s := lt_of_le_of_ne hts (Ne.symm hst')
    apply hclose (Set.mem_Ioi.mpr htlt)
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    linarith

private lemma exists_left_oscillation_real (f : D 1 ℝ) (t : unitInterval)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s : unitInterval,
      (t : ℝ) - δ < s → (s : ℝ) < t →
        dist (f s) (Function.leftLim f t) < η := by
  have hlim := (isCadlag f).tendsto_nhdsLT_leftLim t
  have hball : {s | dist (f s) (Function.leftLim f t) < η} ∈ 𝓝[Set.Iio t] t :=
    hlim.eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hball
  refine ⟨δ, hδ, fun s hsδ hst => ?_⟩
  apply hsub
  constructor
  · change dist s t < δ
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst.le)]
    linarith
  · exact Set.mem_Iio.mpr hst

private lemma exists_abs_pathJump_lt (f : D 1 ℝ) (t : unitInterval)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s : unitInterval, dist s t < δ → s ≠ t → |pathJump f s| < η := by
  obtain ⟨δl, hδl, hl⟩ := exists_left_oscillation_real f t (half_pos hη)
  obtain ⟨δr, hδr, hr⟩ := exists_right_oscillation_real f t (half_pos hη)
  refine ⟨min δl δr, lt_min hδl hδr, fun s hclose hne => ?_⟩
  have hδl : dist s t < δl := hclose.trans_le (min_le_left _ _)
  have hδr : dist s t < δr := hclose.trans_le (min_le_right _ _)
  have hsδl : (t : ℝ) - δl < s ∧ (s : ℝ) < (t : ℝ) + δl := by
    rw [Subtype.dist_eq, Real.dist_eq] at hδl
    rcases abs_lt.mp hδl with ⟨h₁, h₂⟩
    constructor <;> linarith
  have hsδr : (s : ℝ) < (t : ℝ) + δr := by
    rw [Subtype.dist_eq, Real.dist_eq] at hδr
    linarith [(abs_lt.mp hδr).2]
  by_cases hs0 : s = 0
  · subst s
    simp [pathJump, leftLim_at_zero, hη]
  · have hs0' : (0 : unitInterval) < s := bot_lt_iff_ne_bot.mpr hs0
    have hnebot : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0'⟩
    rcases lt_trichotomy s t with hst | heq | hts
    · have hfs : |f s - Function.leftLim f t| < η / 2 := by
        simpa only [Real.dist_eq] using hl s hsδl.1 hst
      have hlow : ∀ᶠ q : unitInterval in 𝓝 s, (t : ℝ) - δl < q :=
        continuous_subtype_val.continuousAt (Ioi_mem_nhds hsδl.1)
      have hev : ∀ᶠ q in 𝓝[<] s, |f q - Function.leftLim f t| ≤ η / 2 := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hlow]
          with q hqs hqlow
        simpa only [Real.dist_eq] using (hl q hqlow (hqs.trans hst)).le
      have hls : |Function.leftLim f s - Function.leftLim f t| ≤ η / 2 := by
        apply le_of_tendsto (hx := hnebot)
          (((isCadlag f).tendsto_nhdsLT_leftLim s).sub_const _).abs
        exact hev
      calc
        |pathJump f s| = |(f s - Function.leftLim f t) -
            (Function.leftLim f s - Function.leftLim f t)| := by
              simp only [pathJump]
              ring_nf
        _ = |(f s - Function.leftLim f t) +
            (-(Function.leftLim f s - Function.leftLim f t))| := by rw [sub_eq_add_neg]
        _ ≤ |f s - Function.leftLim f t| +
            |-(Function.leftLim f s - Function.leftLim f t)| := abs_add_le _ _
        _ = |f s - Function.leftLim f t| +
            |Function.leftLim f s - Function.leftLim f t| := by rw [abs_neg]
        _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hfs hls
        _ = η := by ring
    · exact (hne heq).elim
    · have hfs : |f s - f t| < η / 2 := by
        simpa only [Real.dist_eq] using hr s hts.le hsδr
      have hev : ∀ᶠ q in 𝓝[<] s, |f q - f t| ≤ η / 2 := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hts)] with q hqs hqt
        simpa only [Real.dist_eq] using (hr q hqt.le (hqs.trans hsδr)).le
      have hls : |Function.leftLim f s - f t| ≤ η / 2 := by
        apply le_of_tendsto (hx := hnebot)
          (((isCadlag f).tendsto_nhdsLT_leftLim s).sub_const _).abs
        exact hev
      calc
        |pathJump f s| = |(f s - f t) - (Function.leftLim f s - f t)| := by
          simp only [pathJump]
          ring_nf
        _ = |(f s - f t) + (-(Function.leftLim f s - f t))| := by rw [sub_eq_add_neg]
        _ ≤ |f s - f t| + |-(Function.leftLim f s - f t)| := abs_add_le _ _
        _ = |f s - f t| + |Function.leftLim f s - f t| := by rw [abs_neg]
        _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hfs hls
        _ = η := by ring

/-- No merging/spurious macroscopic jump: a moving jump bounded away from
zero and converging in time must eventually be the matched jump at its limit.
[CurienKortchemski2014], l. 1090–1095. Valid for signed real càdlàg paths. -/
theorem macroscopic_jump_eventually_matched {u : ℕ → D 1 ℝ} {f : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u f σ)
    (r : ℕ → unitInterval) (t : unitInterval) (ε : ℝ) (hε : 0 < ε)
    (hr : Tendsto r atTop (𝓝 t))
    (hj : ∀ᶠ n in atTop, ε ≤ |pathJump (u n) (r n)|) :
    pathJump f t ≠ 0 ∧ ∀ᶠ n in atTop, r n = σ n t := by
  let s : ℕ → unitInterval := fun n => (σ n).symm (r n)
  have hinv : Tendsto (fun n => ⨆ q : unitInterval,
      |((σ n).symm q : ℝ) - (q : ℝ)|) atTop (𝓝 0) := by
    simpa only [TimeChange.iSup_abs_sub_symm] using h.1
  have hsa : Tendsto (fun n => |(s n : ℝ) - (r n : ℝ)|) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hinv
    exact le_ciSup_of_le (displacement_bddAbove (σ n).symm) (r n) le_rfl
  have hsr : Tendsto (fun n => (s n : ℝ) - (r n : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    change Tendsto (abs ∘ fun n => (s n : ℝ) - (r n : ℝ)) atTop (𝓝 0) at hsa
    exact hsa
  have hsR : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    simpa only [sub_add_cancel, zero_add] using hsr.add (tendsto_subtype_rng.mp hr)
  have hs : Tendsto s atTop (𝓝 t) := tendsto_subtype_rng.mpr hsR
  have hjb (n : ℕ) :
      |pathJump (u n) (r n) - pathJump f (s n)| ≤
        2 * (⨆ q : unitInterval, |u n (σ n q) - f q|) := by
    have hv := le_ciSup_of_le (aligned_bddAbove (u n) f (σ n)) (s n) le_rfl
    have hl := leftLim_aligned_abs_le (u n) f (σ n) (s n)
    have hrs : σ n (s n) = r n := (σ n).apply_symm_apply (r n)
    calc
      |pathJump (u n) (r n) - pathJump f (s n)| =
          |(u n (σ n (s n)) - f (s n)) -
            (Function.leftLim (u n) (σ n (s n)) - Function.leftLim f (s n))| := by
              simp only [pathJump, hrs]
              ring_nf
      _ = |(u n (σ n (s n)) - f (s n)) +
          (-(Function.leftLim (u n) (σ n (s n)) - Function.leftLim f (s n)))| := by
            rw [sub_eq_add_neg]
      _ ≤ |u n (σ n (s n)) - f (s n)| +
          |-(Function.leftLim (u n) (σ n (s n)) - Function.leftLim f (s n))| :=
            abs_add_le _ _
      _ = |u n (σ n (s n)) - f (s n)| +
          |Function.leftLim (u n) (σ n (s n)) - Function.leftLim f (s n)| := by
            rw [abs_neg]
      _ ≤ (⨆ q : unitInterval, |u n (σ n q) - f q|) +
          (⨆ q : unitInterval, |u n (σ n q) - f q|) := add_le_add hv hl
      _ = 2 * (⨆ q : unitInterval, |u n (σ n q) - f q|) := by ring
  have hsmall : ∀ᶠ n in atTop, (⨆ q : unitInterval, |u n (σ n q) - f q|) < ε / 4 :=
    h.2.eventually (Iio_mem_nhds (by positivity))
  have hfs : ∀ᶠ n in atTop, ε / 2 ≤ |pathJump f (s n)| := by
    filter_upwards [hj, hsmall] with n hn hMn
    have herr : |pathJump (u n) (r n) - pathJump f (s n)| < ε / 2 :=
      (hjb n).trans_lt (by linarith)
    have htri : |pathJump (u n) (r n)| ≤
        |pathJump (u n) (r n) - pathJump f (s n)| + |pathJump f (s n)| := by
      simpa only [sub_add_cancel] using
        abs_add_le (pathJump (u n) (r n) - pathJump f (s n)) (pathJump f (s n))
    linarith
  obtain ⟨δ, hδ, hno⟩ := exists_abs_pathJump_lt f t (half_pos hε)
  have hclose : ∀ᶠ n in atTop, dist (s n) t < δ := Metric.tendsto_nhds.mp hs δ hδ
  have heqS : ∀ᶠ n in atTop, s n = t := by
    filter_upwards [hclose, hfs] with n hn hjfn
    by_contra hne
    exact (not_lt_of_ge hjfn) (hno (s n) hn hne)
  have heqR : ∀ᶠ n in atTop, r n = σ n t := by
    filter_upwards [heqS] with n hn
    have hcongr := congrArg (σ n) hn
    simpa only [s, OrderIso.apply_symm_apply] using hcongr
  obtain ⟨n, hsn, hlarge⟩ := (heqS.and hfs).exists
  rw [hsn] at hlarge
  have hpos : 0 < |pathJump f t| := (half_pos hε).trans_le hlarge
  exact ⟨abs_pos.mp hpos, heqR⟩

section

open TopologicalSpace

private theorem inverse_displacement_tendsto {u : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u Z σ) :
    Tendsto (fun n => ⨆ t : unitInterval,
      |((σ n).symm t : ℝ) - (t : ℝ)|) atTop (𝓝 0) := by
  simpa only [TimeChange.iSup_abs_sub_symm] using h.1

/-- Inverse jump-aligning time changes converge uniformly to the identity, hence preserve
convergence of any moving sequence of times. -/
theorem jumpAligned_tendsto_comp_symm {u : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u Z σ) {r : ℕ → unitInterval}
    {t : unitInterval} (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => (σ n).symm (r n)) atTop (𝓝 t) := by
  have hsup := inverse_displacement_tendsto h
  have habs : Tendsto (fun n => |((σ n).symm (r n) : ℝ) - (r n : ℝ)|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hsup
    exact le_ciSup (displacement_bddAbove (σ n).symm) (r n)
  have hdiff : Tendsto (fun n => ((σ n).symm (r n) : ℝ) - (r n : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact habs
  apply tendsto_subtype_rng.mpr
  have hsum := hdiff.add (tendsto_subtype_rng.mp hr)
  simpa only [sub_add_cancel, zero_add] using hsum

private theorem aligned_limit_at_symm {u : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u Z σ) {r : ℕ → unitInterval}
    {q : ℝ} (hq : Tendsto (fun n => u n (r n)) atTop (𝓝 q)) :
    Tendsto (fun n => Z ((σ n).symm (r n))) atTop (𝓝 q) := by
  have herr : Tendsto (fun n =>
      |u n (r n) - Z ((σ n).symm (r n))|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) h.2
    have hle := le_ciSup_of_le (aligned_bddAbove (u n) Z (σ n))
      ((σ n).symm (r n)) le_rfl
    simpa only [OrderIso.apply_symm_apply] using hle
  have hdiff : Tendsto (fun n => u n (r n) - Z ((σ n).symm (r n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact herr
  have hvalue := hq.sub hdiff
  convert hvalue using 1 <;> simp

private theorem rightContinuousWithinAt_Ici' (Z : D 1 ℝ) (t : unitInterval) :
    ContinuousWithinAt Z (Ici t) t := by
  rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton t, tendsto_sup]
  exact ⟨(isCadlag Z).isRightContinuous t,
    by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z t⟩

/-- Values along a moving sequence converge at a continuity point of the limiting path. -/
theorem jumpAligned_tendsto_at {u : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u Z σ) {r : ℕ → unitInterval}
    {t : unitInterval} (hr : Tendsto r atTop (𝓝 t)) (ht : ContinuousAt Z t) :
    Tendsto (fun n => u n (r n)) atTop (𝓝 (Z t)) := by
  have htime := jumpAligned_tendsto_comp_symm h hr
  have hlim : Tendsto (fun n => Z ((σ n).symm (r n))) atTop (𝓝 (Z t)) :=
    ht.tendsto.comp htime
  have herr : Tendsto (fun n =>
      |u n (r n) - Z ((σ n).symm (r n))|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) h.2
    have hle := le_ciSup_of_le (aligned_bddAbove (u n) Z (σ n))
      ((σ n).symm (r n)) le_rfl
    simpa only [OrderIso.apply_symm_apply] using hle
  have hdist : Tendsto (fun n => dist (u n (r n)) (Z ((σ n).symm (r n)))) atTop (𝓝 0) := by
    simpa only [Real.dist_eq] using herr
  exact hlim.congr_dist (by simpa only [dist_comm] using hdist)

/-- At the terminal time, jump alignment specializes to ordinary value convergence. -/
theorem jumpAligned_tendsto_terminal {u : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u Z σ) :
    Tendsto (fun n => u n 1) atTop (𝓝 (Z 1)) := by
  have hone (n : ℕ) : σ n 1 = 1 := TimeChange.apply_top (σ n) zero_le_one
  have habs : Tendsto (fun n => |u n 1 - Z 1|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) h.2
    have hle := le_ciSup_of_le (aligned_bddAbove (u n) Z (σ n)) 1 le_rfl
    simpa only [hone] using hle
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using habs

/-- If values along a moving sequence converge, their limit is either the right value or the
left limit of the limiting càdlàg path. -/
theorem jumpAligned_leftLim_or_value {u : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u Z σ) {r : ℕ → unitInterval}
    {t : unitInterval} (hr : Tendsto r atTop (𝓝 t)) {q : ℝ}
    (hq : Tendsto (fun n => u n (r n)) atTop (𝓝 q)) :
    q = Function.leftLim Z t ∨ q = Z t := by
  have htime := jumpAligned_tendsto_comp_symm h hr
  have hZ := aligned_limit_at_symm h hq
  by_cases hleft : ∃ᶠ n in atTop, (σ n).symm (r n) < t
  · obtain ⟨φ, hφ, hφleft⟩ := extraction_of_frequently_atTop hleft
    have hsubtime := htime.comp hφ.tendsto_atTop
    have hLT : Tendsto (fun n => (σ (φ n)).symm (r (φ n))) atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsubtime, Eventually.of_forall hφleft⟩
    have hlim := (isCadlag Z).tendsto_nhdsLT_leftLim t |>.comp hLT
    exact Or.inl (tendsto_nhds_unique (hZ.comp hφ.tendsto_atTop) hlim)
  · have hge : ∀ᶠ n in atTop, t ≤ (σ n).symm (r n) :=
      not_frequently.mp hleft |>.mono fun _ hn => le_of_not_gt hn
    have hIci : Tendsto (fun n => (σ n).symm (r n)) atTop (𝓝[Ici t] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨htime, hge⟩
    have hlim := (rightContinuousWithinAt_Ici' Z t).tendsto.comp hIci
    exact Or.inr (tendsto_nhds_unique hZ hlim)

/-- Jump alignment gives simultaneous value and clock bounds at every time. -/
theorem eventually_jumpAligned_close {u : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u Z σ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : unitInterval,
      |(σ n t : ℝ) - (t : ℝ)| < ε ∧ |u n (σ n t) - Z t| < ε := by
  filter_upwards [h.1.eventually (eventually_lt_nhds hε),
    h.2.eventually (eventually_lt_nhds hε)] with n htime hvalue t
  refine ⟨?_, (le_ciSup (aligned_bddAbove (u n) Z (σ n)) t).trans_lt hvalue⟩
  exact (le_ciSup (displacement_bddAbove (σ n)) t).trans_lt htime

/-- At a moving time, every level strictly below both one-sided values is eventually exceeded. -/
theorem eventually_lt_of_jumpAligned {u : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u Z σ) {r : ℕ → unitInterval}
    {t : unitInterval} (hr : Tendsto r atTop (𝓝 t)) {q : ℝ}
    (hql : q < Function.leftLim Z t) (hqr : q < Z t) :
    ∀ᶠ n in atTop, q < u n (r n) := by
  let ε := min (Function.leftLim Z t - q) (Z t - q) / 3
  have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr hql) (sub_pos.mpr hqr)) (by norm_num)
  have hεl : q + ε < Function.leftLim Z t := by
    have : min (Function.leftLim Z t - q) (Z t - q) ≤ Function.leftLim Z t - q :=
      min_le_left _ _
    dsimp [ε]
    linarith
  have hεr : q + ε < Z t := by
    have : min (Function.leftLim Z t - q) (Z t - q) ≤ Z t - q := min_le_right _ _
    dsimp [ε]
    linarith
  have hzNear : ∀ᶠ s in 𝓝 t, q + ε < Z s := by
    rw [← nhdsLT_sup_nhdsGE t, eventually_sup]
    exact ⟨((isCadlag Z).tendsto_nhdsLT_leftLim t).eventually (eventually_gt_nhds hεl),
      (rightContinuousWithinAt_Ici' Z t).tendsto.eventually (eventually_gt_nhds hεr)⟩
  filter_upwards [(jumpAligned_tendsto_comp_symm h hr).eventually hzNear,
    eventually_jumpAligned_close h hε] with n hn hclose
  have hval := (hclose ((σ n).symm (r n))).2
  rw [OrderIso.apply_symm_apply] at hval
  linarith [(abs_lt.mp hval).1]

/-- At any fixed limiting time, the values at the aligned times converge. -/
theorem jumpAligned_tendsto_value {u : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u Z σ) (t : unitInterval) :
    Tendsto (fun n => u n (σ n t)) atTop (𝓝 (Z t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_jumpAligned_close h hε] with n hn
  simpa only [Real.dist_eq] using (hn t).2

end

end BGW.Skorokhod
