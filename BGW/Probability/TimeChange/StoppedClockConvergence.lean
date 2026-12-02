/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.ExponentialClock
public import BGW.Skorokhod.DLocBasic
public import BGW.Skorokhod.RestrictContinuity
public import BGW.Skorokhod.Postcomp

/-!
# Bounded-horizon convergence of exponential clocks

This module proves convergence of exponential clocks and their capped inverses, packages stopped
exponential paths, and establishes their J1 convergence on bounded horizons.
-/
@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace BGW.Probability.TimeChange

open BGW.Skorokhod

/-- A càdlàg real path on `ℝ≥0` has a locally integrable exponential clock density for every
real exponent `γ`. This extends the continuous-path integrability interface to `DLoc` payloads.
-/
theorem exponentialClockLocallyIntegrable_of_isCadlag {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hξ : IsCadlag ξ) :
    exponentialClockLocallyIntegrable γ ξ := by
  change MeasureTheory.LocallyIntegrable (fun s : ℝ => Real.exp (γ * ξ s.toNNReal))
    MeasureTheory.volume
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  let R : ℝ≥0 := Real.toNNReal C + 1
  let f : D (R : ℝ) ℝ := DLoc.restrict R ⟨ξ, hξ⟩
  let c : ℝ → Set.Icc (0 : ℝ) (R : ℝ) := fun s =>
    ⟨min (max s 0) (R : ℝ), by
      exact ⟨le_min (le_max_right _ _) R.2, min_le_right _ _⟩⟩
  have hR : 0 < (R : ℝ) := by
    dsimp [R]
    positivity
  have hc : Continuous c := by
    apply Continuous.subtype_mk
    exact (continuous_id.max continuous_const).min continuous_const
  have hmeas : Measurable (fun s : ℝ => Real.exp (γ * f (c s))) :=
    Real.measurable_exp.comp (measurable_const.mul
      ((BGW.Skorokhod.measurable_path f hR).comp hc.measurable))
  obtain ⟨M, hM⟩ := (BGW.Skorokhod.isBounded_range f).exists_norm_le
  refine (MeasureTheory.Measure.integrableOn_of_bounded hK.measure_lt_top.ne
    hmeas.aestronglyMeasurable (M := Real.exp (|γ| * M)) ?_).congr ?_
  · filter_upwards with s
    have hsM : ‖f (c s)‖ ≤ M := hM _ ⟨c s, rfl⟩
    rw [Real.norm_eq_abs, Real.abs_exp]
    apply Real.exp_le_exp.mpr
    calc
      γ * f (c s) ≤ |γ * f (c s)| := le_abs_self _
      _ = |γ| * |f (c s)| := abs_mul _ _
      _ ≤ |γ| * M := mul_le_mul_of_nonneg_left (by simpa using hsM) (abs_nonneg _)
  · filter_upwards [MeasureTheory.ae_restrict_mem hK.measurableSet] with s hs
    have hsC : |s| ≤ C := hC s hs
    have hsR : s.toNNReal ≤ R := by
      apply le_trans _ (le_add_right (le_refl (Real.toNNReal C)))
      exact Real.toNNReal_le_toNNReal ((le_abs_self s).trans hsC)
    have hcval : ((c s : Set.Icc (0 : ℝ) (R : ℝ)) : ℝ) = max s 0 := by
      change min (max s 0) (R : ℝ) = max s 0
      apply min_eq_left
      exact_mod_cast hsR
    simp only [f, DLoc.restrict]
    congr 3
    apply congrArg ξ
    apply Subtype.ext
    simpa [Real.coe_toNNReal'] using hcval

private theorem isCadlag_comp_monotone {H : ℝ} {f : ℝ≥0 → ℝ} {B : ℝ → ℝ≥0}
    (hf : IsCadlag f) (hB : Continuous B) (hmono : Monotone B) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) H => f (B t)) where
  isRightContinuous t := by
    by_cases hflat : ∃ r : Set.Icc (0 : ℝ) H, t < r ∧ B r = B t
    · obtain ⟨r, htr, hr⟩ := hflat
      have heq : (fun s : Set.Icc (0 : ℝ) H => f (B s)) =ᶠ[𝓝[>] t]
          fun _ => f (B t) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htr)] with s hts hsr
        have h₁ : B s ≤ B r := hmono hsr.le
        have h₂ : B t ≤ B s := hmono (show (t : ℝ) ≤ s from hts.le)
        rw [hr] at h₁
        rw [le_antisymm h₁ h₂]
      exact tendsto_const_nhds.congr' heq.symm
    · apply (hf.isRightContinuous (B t)).tendsto.comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · exact (hB.continuousAt.comp continuousAt_subtype_val).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hts
        have hle : B (t : ℝ) ≤ B (s : ℝ) :=
          hmono (show (t : ℝ) ≤ s from hts.le)
        rcases hle.eq_or_lt with heq | hlt
        · exact (hflat ⟨s, hts, heq.symm⟩).elim
        · exact hlt
  tendsto_nhdsLT t := by
    by_cases hflat : ∃ r : Set.Icc (0 : ℝ) H, r < t ∧ B r = B t
    · obtain ⟨r, hrt, hr⟩ := hflat
      refine ⟨f (B t), ?_⟩
      have heq : (fun s : Set.Icc (0 : ℝ) H => f (B s)) =ᶠ[𝓝[<] t]
          fun _ => f (B t) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrt)] with s hst hrs
        have h₁ : B r ≤ B s := hmono (show (r : ℝ) ≤ s from hrs.le)
        have h₂ : B s ≤ B t := hmono (show (s : ℝ) ≤ t from hst.le)
        rw [hr] at h₁
        rw [le_antisymm h₂ h₁]
      exact tendsto_const_nhds.congr' heq.symm
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (B t)
      refine ⟨l, hl.comp ?_⟩
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · exact (hB.continuousAt.comp continuousAt_subtype_val).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hst
        have hle : B (s : ℝ) ≤ B (t : ℝ) :=
          hmono (show (s : ℝ) ≤ t from hst.le)
        rcases hle.eq_or_lt with heq | hlt
        · exact (hflat ⟨s, hst, heq⟩).elim
        · exact hlt

/-- Package `t ↦ exp (x (B_T t))` as a càdlàg path on `[0, H]`, with an independently specified
locally integrable clock input `ξ`. When `ξ = x.1`, its values are exactly
`stoppedExponentialTimeChange γ x.1 T`; the local-integrability proof only certifies the càdlàg
field and does not affect values. No sign condition on `H` is needed for this total package: when
`H < 0`, its domain is empty and the packaged path is the unique empty path. The premise `hξ`
supplies continuity of the capped inverse used in the càdlàg proof. -/
noncomputable def stoppedExpPath (x : DLoc) (γ : ℝ) (ξ : ℝ≥0 → ℝ)
    (hξ : exponentialClockLocallyIntegrable γ ξ) (T : ℝ≥0) (H : ℝ) : D H ℝ where
  toFun t := Real.exp (x.1 (boundedExponentialClockInverse γ ξ T t.1))
  isCadlag' := by
    exact isCadlag_comp_monotone
      (x.2.continuous_comp Real.continuous_exp)
      (continuous_boundedExponentialClockInverse hξ T)
      (monotone_boundedExponentialClockInverse γ ξ T)

theorem stoppedExpPath_apply (x : DLoc) (γ : ℝ) (ξ : ℝ≥0 → ℝ)
    (hξ : exponentialClockLocallyIntegrable γ ξ) (T : ℝ≥0) (H : ℝ)
    (t : Set.Icc (0 : ℝ) H) :
    stoppedExpPath x γ ξ hξ T H t =
      Real.exp (x.1 (boundedExponentialClockInverse γ ξ T t.1)) := by
  rfl

theorem stoppedExpPath_self_apply (x : DLoc) (γ : ℝ)
    (hx : exponentialClockLocallyIntegrable γ x.1) (T : ℝ≥0) (H : ℝ)
    (t : Set.Icc (0 : ℝ) H) :
    stoppedExpPath x γ x.1 hx T H t = stoppedExponentialTimeChange γ x.1 T t.1 := by
  rfl

private theorem tendstoLocallyUniformly_of_monotone_pointwise {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hmono : ∀ n, Monotone (F n)) (hfmono : Monotone f) (hf : Continuous f)
    (hpoint : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    TendstoLocallyUniformly F f atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 12) (by positivity)
  let y := x - δ / 2
  let z := x + δ / 2
  have hy : y < x := by dsimp [y]; linarith
  have hz : x < z := by dsimp [z]; linarith
  have hyx : dist y x < δ := by
    rw [Real.dist_eq, abs_of_nonpos (by dsimp [y]; linarith : y - x ≤ 0)]
    dsimp [y]
    ring_nf
    nlinarith
  have hzx : dist z x < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by dsimp [z]; linarith : 0 ≤ z - x)]
    dsimp [z]
    ring_nf
    nlinarith
  have hdy := hclose hyx
  have hdz := hclose hzx
  refine ⟨Icc y z, mem_of_superset (Ioo_mem_nhds hy hz) Ioo_subset_Icc_self, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hpoint y) (ε / 12) (by positivity),
    Metric.tendsto_nhds.mp (hpoint z) (ε / 12) (by positivity)] with m hmy hmz
  intro w hw
  have hfyw := hfmono hw.1
  have hfwz := hfmono hw.2
  have hFyw := hmono m hw.1
  have hFwz := hmono m hw.2
  have hdy' := abs_lt.mp (by simpa only [Real.dist_eq] using hdy)
  have hdz' := abs_lt.mp (by simpa only [Real.dist_eq] using hdz)
  have hmy' := abs_lt.mp (by simpa only [Real.dist_eq] using hmy)
  have hmz' := abs_lt.mp (by simpa only [Real.dist_eq] using hmz)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
private lemma boundedExponentialClockInverse_of_nonpos {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hξ : exponentialClockLocallyIntegrable γ ξ) (T : ℝ≥0) {t : ℝ} (ht : t ≤ 0) :
    boundedExponentialClockInverse γ ξ T t = 0 := by
  rw [boundedExponentialClockInverse, exponentialClockInverse_of_nonpos hξ ht]
  simp
private lemma boundedExponentialClockInverse_of_clock_le {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hξ : exponentialClockLocallyIntegrable γ ξ) (T : ℝ≥0) {t : ℝ}
    (ht : exponentialClock γ ξ T ≤ t) :
    boundedExponentialClockInverse γ ξ T t = T := by
  have hle : (T : ℝ≥0∞) ≤ exponentialClockInverse γ ξ t := by
    apply le_of_not_gt
    intro hlt
    have ht' := (exponentialClockInverse_le_coe_iff hξ T t).mp hlt.le
    have heq : t = exponentialClock γ ξ T := le_antisymm ht' ht
    have heq' : exponentialClockInverse γ ξ t = (T : ℝ≥0∞) := by
      rw [heq, exponentialClockInverse_clock hξ]
    exact (ne_of_lt hlt) heq'
  rw [boundedExponentialClockInverse, min_eq_right hle, ENNReal.toNNReal_coe]
private theorem tendsto_boundedExponentialClockInverse_at {γ : ℝ}
    {ξ : ℕ → ℝ≥0 → ℝ} {ξ₀ : ℝ≥0 → ℝ} (T : ℝ≥0)
    (hξ : ∀ n, exponentialClockLocallyIntegrable γ (ξ n))
    (hξ₀ : exponentialClockLocallyIntegrable γ ξ₀)
    (hclock : TendstoUniformlyOn (fun n => exponentialClock γ (ξ n))
      (exponentialClock γ ξ₀) atTop (Icc 0 T)) (t : ℝ) :
    Tendsto (fun n => boundedExponentialClockInverse γ (ξ n) T t)
      atTop (𝓝 (boundedExponentialClockInverse γ ξ₀ T t)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have haT : a < T := ha.trans_le (boundedExponentialClockInverse_le γ ξ₀ T t)
    have hmin : (a : ℝ≥0∞) < min (exponentialClockInverse γ ξ₀ t) (T : ℝ≥0∞) := by
      apply (ENNReal.toNNReal_lt_toNNReal ENNReal.coe_ne_top
        (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))).mp
      simpa only [boundedExponentialClockInverse, ENNReal.toNNReal_coe] using ha
    have hinv : (a : ℝ≥0∞) < exponentialClockInverse γ ξ₀ t := (lt_min_iff.mp hmin).1
    have ht : exponentialClock γ ξ₀ a < t := (coe_lt_exponentialClockInverse_iff hξ₀ a t).mp hinv
    have hev := (hclock.tendsto_at ⟨a.2, haT.le⟩).eventually (Iio_mem_nhds ht)
    filter_upwards [hev] with n hn
    have hna : (a : ℝ≥0∞) < exponentialClockInverse γ (ξ n) t :=
      (coe_lt_exponentialClockInverse_iff (hξ n) a t).mpr hn
    have hnT : (a : ℝ≥0∞) < (T : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr haT
    rw [boundedExponentialClockInverse]
    apply (ENNReal.toNNReal_lt_toNNReal ENNReal.coe_ne_top
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))).mpr
    exact lt_min hna hnT
  · intro a ha
    by_cases hTa : T < a
    · filter_upwards with n
      exact (boundedExponentialClockInverse_le γ (ξ n) T t).trans_lt hTa
    have haT : a ≤ T := le_of_not_gt hTa
    have hmin : min (exponentialClockInverse γ ξ₀ t) (T : ℝ≥0∞) < (a : ℝ≥0∞) := by
      apply (ENNReal.toNNReal_lt_toNNReal
        (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)) ENNReal.coe_ne_top).mp
      simpa only [boundedExponentialClockInverse, ENNReal.toNNReal_coe] using ha
    have hinv : exponentialClockInverse γ ξ₀ t < (a : ℝ≥0∞) := by
      rcases min_lt_iff.mp hmin with h | h
      · exact h
      · exact (not_lt_of_ge (ENNReal.coe_le_coe.mpr haT)) h |>.elim
    obtain ⟨u, hu, hua⟩ := WithTop.lt_iff_exists_coe_btwn.mp hinv
    have huT : u ≤ T := (ENNReal.coe_lt_coe.mp hua).le.trans haT
    have hclocku : exponentialClock γ ξ₀ u > t := by
      by_contra! hle
      have ht := (exponentialClockInverse_le_coe_iff hξ₀ u t).mp hu.le
      have heq : t = exponentialClock γ ξ₀ u := le_antisymm ht hle
      have heq' : exponentialClockInverse γ ξ₀ t = (u : ℝ≥0∞) := by
        rw [heq, exponentialClockInverse_clock hξ₀]
      exact (ne_of_lt hu) heq'
    have hev := (hclock.tendsto_at ⟨u.2, huT⟩).eventually (Ioi_mem_nhds hclocku)
    filter_upwards [hev] with n hn
    have hle : min (exponentialClockInverse γ (ξ n) t) (T : ℝ≥0∞) ≤ (u : ℝ≥0∞) :=
      (min_le_left _ _).trans (sInf_le ⟨u, hn, rfl⟩)
    have hBu : boundedExponentialClockInverse γ (ξ n) T t ≤ u := by
      rw [boundedExponentialClockInverse]
      exact (ENNReal.toNNReal_le_toNNReal
        (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)) ENNReal.coe_ne_top).mpr hle
    exact hBu.trans_lt (ENNReal.coe_lt_coe.mp hua)
/-- Uniform convergence of exponential primitives on `[0, T]` gives uniform convergence of their
inverses capped at `T`, on every real level. Local integrability of every input excludes the
Bochner zero fallback and makes each primitive continuous and strictly increasing. -/
theorem tendstoUniformly_boundedExponentialClockInverse {γ : ℝ}
    {ξ : ℕ → ℝ≥0 → ℝ} {ξ₀ : ℝ≥0 → ℝ} (T : ℝ≥0)
    (hξ : ∀ n, exponentialClockLocallyIntegrable γ (ξ n))
    (hξ₀ : exponentialClockLocallyIntegrable γ ξ₀)
    (hclock : TendstoUniformlyOn (fun n => exponentialClock γ (ξ n))
      (exponentialClock γ ξ₀) atTop (Icc 0 T)) :
    TendstoUniformly (fun n => boundedExponentialClockInverse γ (ξ n) T)
      (boundedExponentialClockInverse γ ξ₀ T) atTop := by
  let B : ℕ → ℝ → ℝ≥0 := fun n => boundedExponentialClockInverse γ (ξ n) T
  let B₀ : ℝ → ℝ≥0 := boundedExponentialClockInverse γ ξ₀ T
  have hpoint (t : ℝ) : Tendsto (fun n => (B n t : ℝ)) atTop (𝓝 (B₀ t : ℝ)) :=
    (continuous_subtype_val.tendsto (B₀ t)).comp
      (tendsto_boundedExponentialClockInverse_at T hξ hξ₀ hclock t)
  have hmono (n : ℕ) : Monotone (fun t => (B n t : ℝ)) := by
    intro a b hab
    exact_mod_cast monotone_boundedExponentialClockInverse γ (ξ n) T hab
  have hmono₀ : Monotone (fun t => (B₀ t : ℝ)) := by
    intro a b hab
    exact_mod_cast monotone_boundedExponentialClockInverse γ ξ₀ T hab
  have hcont : Continuous (fun t => (B₀ t : ℝ)) :=
    continuous_subtype_val.comp (continuous_boundedExponentialClockInverse hξ₀ T)
  have hlocal := tendstoLocallyUniformly_of_monotone_pointwise hmono hmono₀ hcont hpoint
  have hcompact : TendstoUniformlyOn (fun n t => (B n t : ℝ)) (fun t => (B₀ t : ℝ))
      atTop (Icc (-1) (exponentialClock γ ξ₀ T + 1)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
      hlocal.tendstoLocallyUniformlyOn
  have hreal : TendstoUniformly (fun n t => (B n t : ℝ)) (fun t => (B₀ t : ℝ)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ha : B₀ (-1) = 0 := boundedExponentialClockInverse_of_nonpos hξ₀ T (by norm_num)
    have hb : B₀ (exponentialClock γ ξ₀ T + 1) = T :=
      boundedExponentialClockInverse_of_clock_le hξ₀ T (by linarith)
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hcompact) ε hε,
      Metric.tendsto_nhds.mp (hpoint (-1)) ε hε,
      Metric.tendsto_nhds.mp (hpoint (exponentialClock γ ξ₀ T + 1)) ε hε] with n hn hna hnb
    intro t
    by_cases hta : t ≤ -1
    · have hzero (s : ℝ) (hs : s ≤ -1) : B₀ s = 0 :=
        boundedExponentialClockInverse_of_nonpos hξ₀ T (hs.trans (by norm_num))
      have hle : (B n t : ℝ) ≤ B n (-1) := by
        exact_mod_cast monotone_boundedExponentialClockInverse γ (ξ n) T hta
      change dist (B₀ t : ℝ) (B n t : ℝ) < ε
      rw [hzero t hta, dist_comm, Real.dist_eq]
      simp only [NNReal.coe_zero, sub_zero]
      rw [abs_of_nonneg (by positivity)]
      rw [ha, Real.dist_eq] at hna
      simp only [NNReal.coe_zero, sub_zero] at hna
      rw [abs_of_nonneg (by positivity)] at hna
      exact hle.trans_lt hna
    by_cases htb : exponentialClock γ ξ₀ T + 1 ≤ t
    · have hcap (s : ℝ) (hs : exponentialClock γ ξ₀ T + 1 ≤ s) : B₀ s = T :=
        boundedExponentialClockInverse_of_clock_le hξ₀ T (by linarith)
      have hle : B n (exponentialClock γ ξ₀ T + 1) ≤ B n t :=
        monotone_boundedExponentialClockInverse γ (ξ n) T htb
      have hleR : (B n (exponentialClock γ ξ₀ T + 1) : ℝ) ≤ B n t := by exact_mod_cast hle
      have htR : (B n t : ℝ) ≤ T := by
        exact_mod_cast boundedExponentialClockInverse_le γ (ξ n) T t
      have hbR : (B n (exponentialClock γ ξ₀ T + 1) : ℝ) ≤ T := by
        exact_mod_cast boundedExponentialClockInverse_le γ (ξ n) T
          (exponentialClock γ ξ₀ T + 1)
      change dist (B₀ t : ℝ) (B n t : ℝ) < ε
      rw [hcap t htb, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htR)]
      rw [hb, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbR)] at hnb
      linarith
    exact hn t ⟨(lt_of_not_ge hta).le, (lt_of_not_ge htb).le⟩
  rw [tendstoUniformly_iff_tendsto] at hreal ⊢
  exact Filter.Tendsto.of_tendsto_comp hreal isUniformEmbedding_subtype_val.comap_uniformity.le
private theorem tendsto_exponentialClock_at {γ : ℝ} {x : ℕ → DLoc} {x₀ : DLoc}
    (T : ℝ≥0) (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀)))
    {u : ℝ≥0} (hu : u ≤ T) :
    Tendsto (fun n => exponentialClock γ (x n).1 u) atTop
      (𝓝 (exponentialClock γ x₀.1 u)) := by
  let f₀ : D (T : ℝ) ℝ := DLoc.restrict T x₀
  let c : ℝ → Set.Icc (0 : ℝ) (T : ℝ) := fun s =>
    ⟨min (max s 0) (T : ℝ), ⟨le_min (le_max_right _ _) T.2, min_le_right _ _⟩⟩
  have hR : 0 ≤ (T : ℝ) := T.2
  obtain ⟨σ, -, hpath⟩ := tendsto_iff_exists_timeChange.mp hx
  obtain ⟨M, hM⟩ := (BGW.Skorokhod.isBounded_range f₀).exists_norm_le
  have hbound : ∃ C, ∀ᶠ n in atTop, ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioc 0 (u : ℝ)),
      ‖Real.exp (γ * (x n).1 s.toNNReal)‖ ≤ C := by
    refine ⟨Real.exp (|γ| * (M + 1)), ?_⟩
    filter_upwards [hpath.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
    let t : Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨(s : ℝ), hs.1.le, hs.2.trans (by exact_mod_cast hu)⟩
    let v := (σ n).symm t
    have hdist : dist (DLoc.restrict T (x n) ((σ n) v)) (f₀ v) < 1 := by
      apply (le_ciSup (bddAbove_comp_dist hR (DLoc.restrict T (x n)) f₀ (σ n)) v).trans_lt
      exact hn
    have hdist' : dist ((x n).1 s.toNNReal) (f₀ v) < 1 := by
      have ht : (σ n) v = t := (σ n).apply_symm_apply t
      rw [ht] at hdist
      have hvalue : DLoc.restrict T (x n) t = (x n).1 s.toNNReal := by
        apply congrArg (x n).1
        apply Subtype.ext
        exact (Real.coe_toNNReal _ hs.1.le).symm
      rw [hvalue] at hdist
      exact hdist
    have hnorm : ‖(x n).1 s.toNNReal‖ ≤ M + 1 := by
      calc
        ‖(x n).1 s.toNNReal‖ ≤ ‖f₀ v‖ + 1 := norm_le_norm_add_const_of_dist_le hdist'.le
        _ ≤ M + 1 := add_le_add (hM _ ⟨v, rfl⟩) le_rfl
    rw [Real.norm_eq_abs, Real.abs_exp]
    apply Real.exp_le_exp.mpr
    calc
      γ * (x n).1 s.toNNReal ≤ |γ * (x n).1 s.toNNReal| := le_abs_self _
      _ = |γ| * |(x n).1 s.toNNReal| := abs_mul _ _
      _ ≤ |γ| * (M + 1) := mul_le_mul_of_nonneg_left (by simpa using hnorm) (abs_nonneg _)
  have hlim : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioc 0 (u : ℝ)),
      Tendsto (fun n => Real.exp (γ * (x n).1 s.toNNReal)) atTop
        (𝓝 (Real.exp (γ * x₀.1 s.toNNReal))) := by
    let J : Set (Set.Icc (0 : ℝ) (T : ℝ)) :=
      {t | Function.leftLim f₀ t ≠ f₀ t}
    let JR : Set ℝ := (fun t : Set.Icc (0 : ℝ) (T : ℝ) => (t : ℝ)) '' J
    have hJ : J.Countable := countable_setOf_jump_ne f₀
    have hJR : JR.Countable := hJ.image _
    filter_upwards [hJR.ae_notMem _, MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hsJ hs
    have hsR : s ≤ (T : ℝ) := hs.2.trans (by exact_mod_cast hu)
    have hcval : ((c s : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ) = s := by
      change min (max s 0) (T : ℝ) = s
      rw [max_eq_left hs.1.le, min_eq_left hsR]
    have hc : c s = ⟨s, hs.1.le, hsR⟩ := Subtype.ext hcval
    have hcont : ContinuousAt f₀ (c s) := by
      have hjump : Function.leftLim f₀ (c s) = f₀ (c s) := by
        by_contra hj
        apply hsJ
        exact ⟨c s, hj, hcval⟩
      apply continuousAt_iff_continuous_left'_right'.mpr
      constructor
      · have hl := (BGW.Skorokhod.isCadlag f₀).tendsto_nhdsLT_leftLim (c s)
        rw [hjump] at hl
        exact hl
      · exact (BGW.Skorokhod.isCadlag f₀).isRightContinuous (c s)
    have heval := (continuousAt_eval hcont).tendsto.comp hx
    have heval' : Tendsto (fun n => (x n).1 s.toNNReal) atTop (𝓝 (x₀.1 s.toNNReal)) := by
      change Tendsto (fun n => DLoc.restrict T (x n) (c s)) atTop
        (𝓝 (DLoc.restrict T x₀ (c s))) at heval
      rw [hc] at heval
      have hvalue (y : DLoc) :
          DLoc.restrict T y ⟨s, hs.1.le, hsR⟩ = y.1 s.toNNReal := by
        apply congrArg y.1
        apply Subtype.ext
        exact (Real.coe_toNNReal _ hs.1.le).symm
      simpa only [hvalue] using heval
    exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul heval')
  have hmeas : ∀ᶠ n in atTop,
      MeasureTheory.AEStronglyMeasurable (fun s : ℝ => Real.exp (γ * (x n).1 s.toNNReal))
        (MeasureTheory.volume.restrict (Ioc 0 (u : ℝ))) := by
    exact Eventually.of_forall fun n =>
      (exponentialClockLocallyIntegrable_of_isCadlag (x n).2).aestronglyMeasurable.restrict
  exact MeasureTheory.tendsto_integral_filter_of_norm_le_const hmeas hbound hlim
/-- If payload prefixes converge in J1 on `[0, T]`, their exponential clocks converge uniformly on
`[0, T]` for the same fixed exponent. The limit and approximants are càdlàg, hence locally
integrable by the preceding declaration. -/
theorem tendstoUniformlyOn_exponentialClock_of_j1 {γ : ℝ} {x : ℕ → DLoc} {x₀ : DLoc}
    (T : ℝ≥0)
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀))) :
    TendstoUniformlyOn (fun n => exponentialClock γ (x n).1) (exponentialClock γ x₀.1)
      atTop (Icc 0 T) := by
  let A : ℕ → ℝ → ℝ := fun n t => exponentialClock γ (x n).1 (min t.toNNReal T)
  let A₀ : ℝ → ℝ := fun t => exponentialClock γ x₀.1 (min t.toNNReal T)
  have hmono (n : ℕ) : Monotone (A n) := by
    intro a b hab
    exact monotone_exponentialClock (exponentialClockLocallyIntegrable_of_isCadlag (x n).2)
      (min_le_min (Real.toNNReal_le_toNNReal hab) le_rfl)
  have hmono₀ : Monotone A₀ := by
    intro a b hab
    exact monotone_exponentialClock (exponentialClockLocallyIntegrable_of_isCadlag x₀.2)
      (min_le_min (Real.toNNReal_le_toNNReal hab) le_rfl)
  have hcont : Continuous A₀ :=
    (continuous_exponentialClock (exponentialClockLocallyIntegrable_of_isCadlag x₀.2)).comp
      (continuous_real_toNNReal.min continuous_const)
  have hpoint (t : ℝ) : Tendsto (fun n => A n t) atTop (𝓝 (A₀ t)) :=
    tendsto_exponentialClock_at T hx (min_le_right _ _)
  have hlocal := tendstoLocallyUniformly_of_monotone_pointwise hmono hmono₀ hcont hpoint
  have hcompact : TendstoUniformlyOn A A₀ atTop (Icc 0 (T : ℝ)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
      hlocal.tendstoLocallyUniformlyOn
  have hcomp := hcompact.comp (fun u : ℝ≥0 => (u : ℝ))
  have hset : (fun u : ℝ≥0 => (u : ℝ)) ⁻¹' Icc 0 (T : ℝ) = Icc 0 T := by
    ext u
    simp only [mem_preimage, mem_Icc]
    exact_mod_cast Iff.rfl
  rw [hset] at hcomp
  refine (hcomp.congr (Eventually.of_forall fun n u hu => ?_)).congr_right ?_
  · dsimp only [Function.comp_def, A]
    rw [Real.toNNReal_coe, min_eq_left hu.2]
  · intro u hu
    dsimp only [Function.comp_def, A₀]
    rw [Real.toNNReal_coe, min_eq_left hu.2]
private theorem tendsto_timeChange_apply {T : ℝ} {σ : ℕ → TimeChange T}
    (hT : 0 ≤ T) (hdisp : Tendsto (fun n => ⨆ t, |((σ n t : ℝ) - t)|) atTop (𝓝 0))
    (t : Set.Icc (0 : ℝ) T) :
    Tendsto (fun n => ((σ n) t : Set.Icc (0 : ℝ) T)) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.mpr
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun n => dist_nonneg)
  · intro n
    apply le_ciSup (bddAbove_displacement hT (σ n)) t
  · simpa only [Real.dist_eq] using hdisp
private theorem tendsto_exp_timeChange_error {T : ℝ} {u : ℕ → D T ℝ} {f : D T ℝ}
    (hT : 0 ≤ T) (σ : ℕ → TimeChange T)
    (hpath : Tendsto (fun n => ⨆ t, dist (u n (σ n t)) (f t)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ t, dist (Real.exp (u n (σ n t))) (Real.exp (f t))) atTop (𝓝 0) := by
  let K : Set ℝ := closure (Set.range f)
  have hK : IsCompact K := (BGW.Skorokhod.isBounded_range f).isCompact_closure
  let _ : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have huniform := hK.uniformContinuousAt_of_continuousAt (f := Real.exp)
    (fun _ _ => Real.continuous_exp.continuousAt) (Metric.dist_mem_uniformity (half_pos hε))
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp huniform
  have hev : ∀ᶠ n in atTop, (⨆ t, dist (u n (σ n t)) (f t)) < δ :=
    hpath.eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun t => dist_nonneg)]
  apply (ciSup_le ?_).trans_lt (half_lt_self hε)
  intro t
  have hdist : dist (f t) (u n (σ n t)) < δ := by
    rw [dist_comm]
    exact (le_ciSup (bddAbove_comp_dist hT (u n) f (σ n)) t).trans_lt hn
  have hfmem : f t ∈ K := subset_closure ⟨t, rfl⟩
  have h := hclose hdist hfmem
  rw [dist_comm]
  exact h.le
private lemma boundedExponentialClockInverse_clock {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hξ : exponentialClockLocallyIntegrable γ ξ) (T : ℝ≥0) {u : ℝ≥0} (hu : u ≤ T) :
    boundedExponentialClockInverse γ ξ T (exponentialClock γ ξ u) = u := by
  rw [boundedExponentialClockInverse, exponentialClockInverse_clock hξ,
    min_eq_left (ENNReal.coe_le_coe.mpr hu), ENNReal.toNNReal_coe]
/-- J1 convergence of payloads and uniform convergence of independent exponential clocks imply
convergence of stopped paths on every nonnegative output horizon, without a lifetime hypothesis.
Interior levels need ordinary continuity at the capped inverse; a positive cap equality needs left
continuity at `T`; zero and strict super-cap levels need no endpoint premise. -/
theorem tendsto_stoppedExpPath_of_clockConvergence_acrossLifetime {γ : ℝ}
    {x : ℕ → DLoc} {ξ : ℕ → ℝ≥0 → ℝ} {x₀ : DLoc} {ξ₀ : ℝ≥0 → ℝ}
    (T : ℝ≥0) {H : ℝ} (hH : 0 ≤ H)
    (hξ : ∀ n, exponentialClockLocallyIntegrable γ (ξ n))
    (hξ₀ : exponentialClockLocallyIntegrable γ ξ₀)
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀)))
    (hclock : TendstoUniformlyOn (fun n => exponentialClock γ (ξ n))
      (exponentialClock γ ξ₀) atTop (Icc 0 T))
    (hendpoint : 0 < H → H < exponentialClock γ ξ₀ T →
      ContinuousAt x₀.1 (boundedExponentialClockInverse γ ξ₀ T H))
    (hcap : 0 < H → H = exponentialClock γ ξ₀ T →
      ContinuousWithinAt x₀.1 (Iio T) T) :
    Tendsto (fun n => stoppedExpPath (x n) γ (ξ n) (hξ n) T H) atTop
      (𝓝 (stoppedExpPath x₀ γ ξ₀ hξ₀ T H)) := by
  let B₀ : ℝ → ℝ≥0 := boundedExponentialClockInverse γ ξ₀ T
  let B : ℕ → ℝ → ℝ≥0 := fun n => boundedExponentialClockInverse γ (ξ n) T
  let C : ℝ := exponentialClock γ ξ₀ T
  have hC : 0 ≤ C := exponentialClock_nonneg γ ξ₀ T
  let toNN : Set.Icc (0 : ℝ) (T : ℝ) → ℝ≥0 := fun t => ⟨t, t.2.1⟩
  let atB (t : ℝ) : Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨B₀ t, (B₀ t).2, boundedExponentialClockInverse_le γ ξ₀ T t⟩
  have htoNN : Continuous toNN := Continuous.subtype_mk continuous_subtype_val _
  have hB₀ : Continuous B₀ := continuous_boundedExponentialClockInverse hξ₀ T
  have hB : TendstoUniformly B B₀ atTop :=
    tendstoUniformly_boundedExponentialClockInverse T hξ hξ₀ hclock
  by_cases hzero : H = 0
  · subst H
    let g : C(ℝ, ℝ) := ⟨Real.exp, Real.continuous_exp⟩
    have hpost : Tendsto (fun n => D.postcomp g (DLoc.restrict T (x n))) atTop
        (𝓝 (D.postcomp g (DLoc.restrict T x₀))) :=
      (D.continuous_postcomp g).continuousAt.tendsto.comp hx
    have heval := (lipschitzWith_one_eval_zero (E := ℝ) T.2).continuous.continuousAt.tendsto.comp
      hpost
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp heval ε hε] with n hn
    apply (dist_le_iSup_dist _ _).trans_lt
    let _ : Nonempty (Set.Icc (0 : ℝ) (0 : ℝ)) := ⟨⟨0, le_rfl, le_rfl⟩⟩
    apply (ciSup_le fun t => ?_).trans_lt hn
    have ht : t = (⟨0, le_rfl, le_rfl⟩ : Set.Icc (0 : ℝ) (0 : ℝ)) := by
      apply Subtype.ext
      exact le_antisymm t.2.2 t.2.1
    subst t
    change dist (Real.exp ((x n).1 (B n 0))) (Real.exp (x₀.1 (B₀ 0))) ≤
      dist ((D.postcomp g (DLoc.restrict T (x n))) ⟨0, le_rfl, T.2⟩)
        ((D.postcomp g (DLoc.restrict T x₀)) ⟨0, le_rfl, T.2⟩)
    dsimp only [B, B₀]
    rw [boundedExponentialClockInverse_of_nonpos (hξ n) T le_rfl,
      boundedExponentialClockInverse_of_nonpos hξ₀ T le_rfl]
    rfl
  have hpos : 0 < H := lt_of_le_of_ne hH (Ne.symm hzero)
  let _ : Nonempty (Set.Icc (0 : ℝ) H) := ⟨⟨0, le_rfl, hH⟩⟩
  obtain ⟨σ, hdisp, hpath⟩ := tendsto_iff_exists_timeChange.mp hx
  let raw (n : ℕ) (t : ℝ) : ℝ :=
    exponentialClock γ (ξ n) (toNN (σ n (atB t))) + max (t - C) 0
  have hmono (n : ℕ) : Monotone (raw n) := by
    intro a b hab
    apply add_le_add
    · apply monotone_exponentialClock (hξ n)
      apply (σ n).monotone
      exact monotone_boundedExponentialClockInverse γ ξ₀ T hab
    · exact max_le_max (sub_le_sub_right hab C) le_rfl
  have hstrict (n : ℕ) : StrictMono (fun t : Set.Icc (0 : ℝ) H => raw n t) := by
    intro a b hab
    change raw n (a : ℝ) < raw n (b : ℝ)
    have habR : (a : ℝ) < b := hab
    by_cases haC : (a : ℝ) < C
    · have hqa : exponentialClock γ ξ₀ (B₀ a) = (a : ℝ) := by
        rw [show B₀ a = boundedExponentialClockInverse γ ξ₀ T a from rfl,
          exponentialClock_boundedExponentialClockInverse hξ₀ T a.2.1, min_eq_left haC.le]
      have hqb : exponentialClock γ ξ₀ (B₀ b) = min (b : ℝ) C :=
        exponentialClock_boundedExponentialClockInverse hξ₀ T b.2.1
      have hq : B₀ a < B₀ b := by
        apply (strictMono_exponentialClock hξ₀).lt_iff_lt.mp
        rw [hqa, hqb]
        exact lt_min habR haC
      have hAp : exponentialClock γ (ξ n) (toNN (σ n (atB a))) <
          exponentialClock γ (ξ n) (toNN (σ n (atB b))) := by
        apply (strictMono_exponentialClock (hξ n))
        exact (σ n).strictMono hq
      have hm : max ((a : ℝ) - C) 0 ≤ max ((b : ℝ) - C) 0 :=
        max_le_max (sub_le_sub_right habR.le C) le_rfl
      dsimp only [raw]
      linarith
    · have hCa : C ≤ (a : ℝ) := le_of_not_gt haC
      have hqa : B₀ a = T := boundedExponentialClockInverse_of_clock_le hξ₀ T hCa
      have hqb : B₀ b = T := boundedExponentialClockInverse_of_clock_le hξ₀ T (hCa.trans habR.le)
      have hat : atB a = atB b := by
        apply Subtype.ext
        change (B₀ a : ℝ) = B₀ b
        rw [hqa, hqb]
      dsimp only [raw]
      rw [hat]
      have hmax : max ((a : ℝ) - C) 0 < max ((b : ℝ) - C) 0 := by
        rw [max_eq_left (sub_nonneg.mpr hCa), max_eq_left (sub_nonneg.mpr (hCa.trans habR.le))]
        linarith
      linarith
  have hat_cont : Continuous (fun t : Set.Icc (0 : ℝ) H => atB t) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (hB₀.comp continuous_subtype_val)
  have hcont (n : ℕ) : Continuous (fun t : Set.Icc (0 : ℝ) H => raw n t) := by
    apply Continuous.add
    · exact (continuous_exponentialClock (hξ n)).comp
        (htoNN.comp ((σ n).continuous.comp hat_cont))
    · exact (continuous_subtype_val.sub continuous_const).max continuous_const
  have hraw_zero (n : ℕ) : raw n 0 = 0 := by
    have hq : B₀ 0 = 0 := boundedExponentialClockInverse_of_nonpos hξ₀ T le_rfl
    have hat : atB 0 = (⟨0, le_rfl, T.2⟩ : Set.Icc (0 : ℝ) (T : ℝ)) := by
      apply Subtype.ext
      change (B₀ 0 : ℝ) = 0
      exact congrArg (fun u : ℝ≥0 => (u : ℝ)) hq
    dsimp only [raw]
    rw [hat, TimeChange.apply_zero (σ n) T.2]
    change exponentialClock γ (ξ n) 0 + max (0 - C) 0 = 0
    rw [exponentialClock_zero]
    simp [C, exponentialClock_nonneg]
  have hraw_limit (t : ℝ) : Tendsto (fun n => raw n t) atTop (𝓝 (max t 0)) := by
    have ht : Tendsto (fun n => toNN (σ n (atB t))) atTop (𝓝 (toNN (atB t))) :=
      htoNN.continuousAt.tendsto.comp (tendsto_timeChange_apply T.2 hdisp (atB t))
    have ht' : Tendsto (fun n => toNN (σ n (atB t))) atTop
        (𝓝[Icc 0 T] (toNN (atB t))) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨ht, Eventually.of_forall fun n => (σ n (atB t)).2⟩
    have hA := hclock.tendsto_comp (continuous_exponentialClock hξ₀).continuousWithinAt ht' 
    have hsum := hA.add (tendsto_const_nhds (x := max (t - C) 0) (α := ℕ))
    convert hsum using 1
    by_cases ht0 : 0 ≤ t
    · rw [show exponentialClock γ ξ₀ (toNN (atB t)) = min t C from
        exponentialClock_boundedExponentialClockInverse hξ₀ T ht0]
      by_cases htC : t ≤ C
      · rw [min_eq_left htC, max_eq_right (sub_nonpos.mpr htC), add_zero, max_eq_left ht0]
      · have hCt : C ≤ t := le_of_not_ge htC
        rw [min_eq_right hCt, max_eq_left (sub_nonneg.mpr hCt), max_eq_left ht0]
        ring_nf
    · have htneg : t < 0 := lt_of_not_ge ht0
      have hq : B₀ t = 0 := boundedExponentialClockInverse_of_nonpos hξ₀ T htneg.le
      have hclock0 : exponentialClock γ ξ₀ (toNN (atB t)) = 0 := by
        change exponentialClock γ ξ₀ (B₀ t) = 0
        rw [hq, exponentialClock_zero]
      rw [hclock0, zero_add, max_eq_right (by linarith : t - C ≤ 0),
        max_eq_right htneg.le]
  have hraw_uniform : TendstoUniformlyOn (fun n (t : Set.Icc (0 : ℝ) H) => raw n t)
      (fun t : Set.Icc (0 : ℝ) H => (t : ℝ)) atTop (Set.univ) := by
    have hloc := tendstoLocallyUniformly_of_monotone_pointwise hmono
      (fun _ _ h => max_le_max h le_rfl) (continuous_id.max continuous_const) hraw_limit
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
      (hloc.tendstoLocallyUniformlyOn (s := Icc 0 H))
    have hcomp := hu.comp (fun t : Set.Icc (0 : ℝ) H => (t : ℝ))
    have hset : (fun t : Set.Icc (0 : ℝ) H => (t : ℝ)) ⁻¹' Icc 0 H = Set.univ := by
      ext t
      simp only [mem_preimage, mem_Icc, mem_univ, iff_true]
      exact ⟨t.2.1, t.2.2⟩
    rw [hset] at hcomp
    apply hcomp.congr_right
    intro t _
    exact max_eq_left t.2.1
  have hexp := tendsto_exp_timeChange_error T.2 σ hpath
  have hterminal : Tendsto (fun n => Real.exp ((x n).1 T)) atTop (𝓝 (Real.exp (x₀.1 T))) := by
    let g : C(ℝ, ℝ) := ⟨Real.exp, Real.continuous_exp⟩
    have hpost : Tendsto (fun n => D.postcomp g (DLoc.restrict T (x n))) atTop
        (𝓝 (D.postcomp g (DLoc.restrict T x₀))) :=
      (D.continuous_postcomp g).continuousAt.tendsto.comp hx
    have htop := (lipschitzWith_one_eval_right (E := ℝ) T.2).continuous.continuousAt.tendsto.comp
      hpost
    change Tendsto (fun n => Real.exp ((x n).1 T)) atTop (𝓝 (Real.exp (x₀.1 T))) at htop
    exact htop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S : Set ℝ≥0 := if C < H then ∅ else if H = C then Iic (B₀ H) else Set.univ
  have hScont : ContinuousWithinAt (fun u => Real.exp (x₀.1 u)) S (B₀ H) := by
    by_cases habove : C < H
    · simp [S, habove, ContinuousWithinAt]
    by_cases heq : H = C
    · have hb : B₀ H = T := boundedExponentialClockInverse_of_clock_le hξ₀ T heq.ge
      have hleft : ContinuousWithinAt x₀.1 (Iic T) T := by
        rw [Metric.continuousWithinAt_iff]
        intro η hη
        obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hcap hpos heq) η hη
        refine ⟨δ, hδ, fun p hpT hpδ => ?_⟩
        by_cases hp : p = T
        · simpa [hp] using hη
        · exact hclose (Set.mem_Iio.mpr (lt_of_le_of_ne hpT hp)) hpδ
      have hce : ContinuousWithinAt (fun u => Real.exp (x₀.1 u)) (Iic T) T := by
        change ContinuousWithinAt (Real.exp ∘ x₀.1) (Iic T) T
        exact Real.continuous_exp.continuousAt.comp_continuousWithinAt hleft
      have hS : S = Iic (B₀ H) := by simp [S, heq]
      rw [hS, hb]
      exact hce
    · have hinner : H < C := lt_of_le_of_ne (le_of_not_gt habove) heq
      have hc : ContinuousAt (fun u => Real.exp (x₀.1 u)) (B₀ H) := by
        change ContinuousAt (Real.exp ∘ x₀.1) (B₀ H)
        exact Real.continuous_exp.continuousAt.comp (hendpoint hpos hinner)
      have hS : S = Set.univ := by simp [S, habove, heq]
      rw [hS]
      exact hc.continuousWithinAt
  obtain ⟨η, hη, hclose⟩ := Metric.continuousWithinAt_iff.mp hScont (ε / 4) (by positivity)
  obtain ⟨δB, hδB, hBclose⟩ := Metric.continuousAt_iff.mp hB₀.continuousAt (η / 3) (by positivity)
  let gap : ℝ := if C < H then H - C else H
  have hgap : 0 < gap := by
    dsimp [gap]
    split_ifs with h
    · linarith
    · exact hpos
  let ρ : ℝ := min (min (ε / 4) (δB / 2)) (min (H / 2) (gap / 2))
  let r : ℝ := H - ρ
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hr0 : 0 ≤ r := by
    have hρH : ρ ≤ H / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [r]
    linarith
  have hrH : r < H := by dsimp [r]; linarith
  have hHr : H - r ≤ ε / 4 := by
    have hρε : ρ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [r]
    simpa using hρε
  have hrdist : dist r H < δB := by
    have hρδ : ρ ≤ δB / 2 := (min_le_left _ _).trans (min_le_right _ _)
    rw [Real.dist_eq, abs_of_nonpos (by dsimp [r]; linarith : r - H ≤ 0)]
    dsimp [r]
    linarith
  have hBr : dist (B₀ r) (B₀ H) < η / 3 := hBclose (by simpa [Real.dist_eq] using hrdist)
  let R : Set.Icc (0 : ℝ) H := ⟨r, hr0, hrH.le⟩
  let τ : ℕ → TimeChange H := fun n =>
    if hn : raw n r < H then
      Classical.choose (exists_endpoint_timeChange hr0 hrH (fun t : Set.Icc (0 : ℝ) H => raw n t)
        (hcont n) (hstrict n) (by simpa using hraw_zero n) hn)
    else OrderIso.refl _
  have hhead (n : ℕ) (hn : raw n r < H) (t : Set.Icc (0 : ℝ) H) (ht : (t : ℝ) ≤ r) :
      ((τ n) t : ℝ) = raw n t := by
    simp only [τ, hn, dite_eq_left]
    exact (Classical.choose_spec (exists_endpoint_timeChange hr0 hrH
      (fun t : Set.Icc (0 : ℝ) H => raw n t) (hcont n) (hstrict n)
      (by simpa using hraw_zero n) hn)).1 t ht
  have htail (n : ℕ) (hn : raw n r < H) (t : Set.Icc (0 : ℝ) H) (ht : r ≤ (t : ℝ)) :
      raw n r ≤ ((τ n) t : ℝ) := by
    simp only [τ, hn, dite_eq_left]
    exact (Classical.choose_spec (exists_endpoint_timeChange hr0 hrH
      (fun t : Set.Icc (0 : ℝ) H => raw n t) (hcont n) (hstrict n)
      (by simpa using hraw_zero n) hn)).2 t ht
  have hBraw (n : ℕ) (t : Set.Icc (0 : ℝ) H) :
      B n (raw n t) = toNN (σ n (atB t)) := by
    by_cases htC : (t : ℝ) ≤ C
    · have hm : max ((t : ℝ) - C) 0 = 0 := max_eq_right (sub_nonpos.mpr htC)
      dsimp only [B, raw]
      rw [hm, add_zero]
      exact boundedExponentialClockInverse_clock (hξ n) T (σ n (atB t)).2.2
    · have hCt : C ≤ (t : ℝ) := le_of_not_ge htC
      have hq : B₀ t = T := boundedExponentialClockInverse_of_clock_le hξ₀ T hCt
      have hat : atB t = (⟨T, T.2, le_rfl⟩ : Set.Icc (0 : ℝ) (T : ℝ)) := by
        apply Subtype.ext
        change (B₀ t : ℝ) = T
        exact congrArg (fun u : ℝ≥0 => (u : ℝ)) hq
      have hlevel : exponentialClock γ (ξ n) T ≤ raw n t := by
        dsimp only [raw]
        rw [hat, TimeChange.apply_top (σ n) T.2]
        exact le_add_of_nonneg_right (le_max_right _ _)
      have hz : B n (raw n t) = T := boundedExponentialClockInverse_of_clock_le (hξ n) T hlevel
      rw [hz, hat, TimeChange.apply_top (σ n) T.2]
      rfl
  have hL : Tendsto (fun n => B n (raw n r)) atTop (𝓝 (B₀ r)) := by
    have ht : Tendsto (fun n => toNN (σ n (atB r))) atTop (𝓝 (toNN (atB r))) :=
      htoNN.continuousAt.tendsto.comp (tendsto_timeChange_apply T.2 hdisp (atB r))
    have hfun : (fun n => B n (raw n r)) = (fun n => toNN (σ n (atB r))) :=
      funext fun n => hBraw n R
    rw [hfun]
    exact ht
  have hU : Tendsto (fun n => B n H) atTop (𝓝 (B₀ H)) := hB.tendsto_at H
  filter_upwards [Metric.tendsto_nhds.mp (hraw_limit r) (H - r) (sub_pos.mpr hrH),
    Metric.tendsto_nhds.mp (hraw_limit r) (ε / 8) (by positivity),
    (Metric.tendstoUniformlyOn_iff.mp hraw_uniform) (ε / 4) (by positivity),
    Metric.tendsto_nhds.mp hexp (ε / 4) (by positivity),
    Metric.tendsto_nhds.mp hL (η / 3) (by positivity),
    Metric.tendsto_nhds.mp hU (η / 3) (by positivity),
    hdisp.eventually (gt_mem_nhds (show 0 < η / 3 by positivity)),
    Metric.tendsto_nhds.mp hterminal (ε / 2) (by positivity)] with
    n hnrGap hnr hunif herr hnL hnU hndisp hnterminal
  have herr0 : (⨆ t, dist
      ((D.postcomp ⟨Real.exp, Real.continuous_exp⟩ (DLoc.restrict T (x n))) (σ n t))
      ((D.postcomp ⟨Real.exp, Real.continuous_exp⟩ (DLoc.restrict T x₀)) t)) < ε / 4 := by
    change dist (⨆ t, dist
      ((D.postcomp ⟨Real.exp, Real.continuous_exp⟩ (DLoc.restrict T (x n))) (σ n t))
      ((D.postcomp ⟨Real.exp, Real.continuous_exp⟩ (DLoc.restrict T x₀)) t)) 0 < ε / 4 at herr
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun t => dist_nonneg)] at herr
  have hndispSymm : (⨆ t, |(((σ n).symm t : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ) - t|) < η / 3 := by
    simpa only [TimeChange.iSup_abs_sub_symm] using hndisp
  have hnr_lt : raw n r < H := by
    rw [max_eq_left hr0, Real.dist_eq, abs_lt] at hnrGap
    linarith only [hnrGap.2]
  rw [dist_comm, dist_eq_j1Dist]
  apply lt_of_le_of_lt (j1Dist_le_timeChange_cost hH _ _ (τ n))
  apply max_lt
  · apply (ciSup_le fun t => ?_).trans_lt (by linarith : ε / 2 < ε)
    by_cases ht : (t : ℝ) ≤ r
    · rw [hhead n hnr_lt t ht]
      have hh := hunif t (Set.mem_univ _)
      rw [Real.dist_eq, abs_lt] at hh
      rw [abs_le]
      constructor <;> linarith [hh.1, hh.2]
    · have htr : r ≤ (t : ℝ) := le_of_not_ge ht
      have hlo := htail n hnr_lt t htr
      have hhi : ((τ n) t : ℝ) ≤ H := (τ n t).2.2
      rw [abs_le]
      rw [max_eq_left hr0, Real.dist_eq, abs_lt] at hnr
      constructor <;> dsimp [r] at * <;> linarith [t.2.2]
  · apply (ciSup_le fun t => ?_).trans_lt (by linarith : 3 * ε / 4 < ε)
    rw [dist_comm]
    change dist (Real.exp ((x n).1 (B n (τ n t)))) (Real.exp (x₀.1 (B₀ t))) ≤ 3 * ε / 4
    by_cases ht : (t : ℝ) ≤ r
    · rw [hhead n hnr_lt t ht, hBraw]
      exact (le_ciSup (bddAbove_comp_dist T.2
        (D.postcomp ⟨Real.exp, Real.continuous_exp⟩ (DLoc.restrict T (x n)))
        (D.postcomp ⟨Real.exp, Real.continuous_exp⟩ (DLoc.restrict T x₀)) (σ n)) (atB t)).trans
        (herr0.le.trans (by linarith))
    · have htr : r ≤ (t : ℝ) := le_of_not_ge ht
      by_cases habove : C < H
      · have hrC : C < r := by
          have hρgap : ρ ≤ gap / 2 := (min_le_right _ _).trans (min_le_right _ _)
          have hg : gap = H - C := by simp [gap, habove]
          dsimp [r]
          rw [hg] at hρgap
          linarith
        have hrlevel : exponentialClock γ (ξ n) T ≤ raw n r := by
          have hat : atB r = (⟨T, T.2, le_rfl⟩ : Set.Icc (0 : ℝ) (T : ℝ)) := by
            apply Subtype.ext
            change (B₀ r : ℝ) = T
            exact congrArg (fun u : ℝ≥0 => (u : ℝ))
              (boundedExponentialClockInverse_of_clock_le hξ₀ T hrC.le)
          dsimp only [raw]
          rw [hat, TimeChange.apply_top (σ n) T.2]
          exact le_add_of_nonneg_right (le_max_right _ _)
        have hlevel : exponentialClock γ (ξ n) T ≤ ((τ n) t : ℝ) :=
          hrlevel.trans (htail n hnr_lt t htr)
        have hz : B n ((τ n) t) = T := boundedExponentialClockInverse_of_clock_le (hξ n) T hlevel
        have hCt : C ≤ (t : ℝ) := hrC.le.trans htr
        have hq : B₀ t = T := boundedExponentialClockInverse_of_clock_le hξ₀ T hCt
        rw [hz, hq]
        exact hnterminal.le.trans (by linarith)
      · have hzlo : B n (raw n r) ≤ B n (τ n t) :=
          monotone_boundedExponentialClockInverse γ (ξ n) T (htail n hnr_lt t htr)
        have hzhi : B n (τ n t) ≤ B n H :=
          monotone_boundedExponentialClockInverse γ (ξ n) T (τ n t).2.2
        have hqlo : B₀ r ≤ B₀ t := monotone_boundedExponentialClockInverse γ ξ₀ T htr
        have hqhi : B₀ t ≤ B₀ H := monotone_boundedExponentialClockInverse γ ξ₀ T t.2.2
        let z : Set.Icc (0 : ℝ) (T : ℝ) := ⟨B n (τ n t), (B n (τ n t)).2,
          boundedExponentialClockInverse_le γ (ξ n) T (τ n t)⟩
        let p := toNN ((σ n).symm z)
        have hpclose : dist p (B₀ H) < η := by
          have hz : dist (B n (τ n t)) (B₀ H) < 2 * (η / 3) := by
            change dist (B n (τ n t) : ℝ) (B₀ H : ℝ) < 2 * (η / 3)
            have hnLb : dist (B n (raw n r)) (B₀ H) < 2 * (η / 3) :=
              (dist_triangle _ (B₀ r) _).trans_lt (by nlinarith [add_lt_add hnL hBr])
            change dist (B n (raw n r) : ℝ) (B₀ H : ℝ) < 2 * (η / 3) at hnLb
            change dist (B n H : ℝ) (B₀ H : ℝ) < η / 3 at hnU
            have hnL' := abs_lt.mp (by simpa only [Real.dist_eq] using hnLb)
            have hnU' := abs_lt.mp (by simpa only [Real.dist_eq] using hnU)
            rw [Real.dist_eq, abs_lt]
            have hlo : (B n (raw n r) : ℝ) ≤ B n (τ n t) := by exact_mod_cast hzlo
            have hhi : (B n (τ n t) : ℝ) ≤ B n H := by exact_mod_cast hzhi
            constructor <;> linarith
          have hpd : dist p (B n (τ n t)) < η / 3 := by
            have hbound := (le_ciSup (bddAbove_displacement T.2 (σ n).symm) z).trans_lt hndispSymm
            change |(toNN ((σ n).symm z) : ℝ) - (B n ((τ n) t) : ℝ)| < η / 3
            exact hbound
          calc
            dist p (B₀ H) ≤ dist p (B n (τ n t)) + dist (B n (τ n t)) (B₀ H) :=
              dist_triangle _ _ _
            _ < η / 3 + 2 * (η / 3) := add_lt_add hpd hz
            _ = η := by ring
        have hqclose : dist (B₀ t) (B₀ H) < η := by
          change dist (B₀ t : ℝ) (B₀ H : ℝ) < η
          have hlo : (B₀ r : ℝ) ≤ B₀ t := by exact_mod_cast hqlo
          have hhi : (B₀ t : ℝ) ≤ B₀ H := by exact_mod_cast hqhi
          change dist (B₀ r : ℝ) (B₀ H : ℝ) < η / 3 at hBr
          have hBr' := abs_lt.mp (by simpa only [Real.dist_eq] using hBr)
          rw [Real.dist_eq, abs_lt]
          constructor
          · linarith only [hlo, hBr'.1, hη]
          · linarith only [hhi, hBr'.2, hη]
        have hpS : p ∈ S := by
          by_cases heq : H = C
          · have hb : B₀ H = T := boundedExponentialClockInverse_of_clock_le hξ₀ T heq.ge
            have hS : S = Iic (B₀ H) := by simp [S, heq]
            rw [hS, hb]
            exact (σ n).symm z |>.2.2
          · have hS : S = Set.univ := by simp [S, habove, heq]
            rw [hS]
            exact Set.mem_univ p
        have hqS : B₀ t ∈ S := by
          by_cases heq : H = C
          · have hS : S = Iic (B₀ H) := by simp [S, heq]
            rw [hS]
            exact hqhi
          · have hS : S = Set.univ := by simp [S, habove, heq]
            rw [hS]
            exact Set.mem_univ _
        have hfirst : dist (Real.exp ((x n).1 (B n (τ n t)))) (Real.exp (x₀.1 p)) < ε / 4 := by
          have hh := (le_ciSup (bddAbove_comp_dist T.2
            (D.postcomp ⟨Real.exp, Real.continuous_exp⟩ (DLoc.restrict T (x n)))
            (D.postcomp ⟨Real.exp, Real.continuous_exp⟩ (DLoc.restrict T x₀)) (σ n))
            ((σ n).symm z)).trans_lt herr0
          have hs : (σ n) ((σ n).symm z) = z := (σ n).apply_symm_apply z
          have hh' : dist (Real.exp ((x n).1 (toNN ((σ n) ((σ n).symm z)))))
              (Real.exp (x₀.1 p)) < ε / 4 := hh
          rw [hs] at hh'
          exact hh'
        have hp := hclose hpS hpclose
        have hq := hclose hqS hqclose
        have htriage := dist_triangle (Real.exp (x₀.1 p)) (Real.exp (x₀.1 (B₀ H)))
          (Real.exp (x₀.1 (B₀ t)))
        have htriage' : dist (Real.exp (x₀.1 p)) (Real.exp (x₀.1 (B₀ t))) ≤
            ε / 4 + ε / 4 := by
          apply htriage.trans
          apply add_le_add hp.le
          simpa only [dist_comm] using hq.le
        calc
          dist (Real.exp ((x n).1 (B n (τ n t)))) (Real.exp (x₀.1 (B₀ t))) ≤
              dist (Real.exp ((x n).1 (B n (τ n t)))) (Real.exp (x₀.1 p)) +
              dist (Real.exp (x₀.1 p)) (Real.exp (x₀.1 (B₀ t))) := dist_triangle _ _ _
          _ ≤ ε / 4 + (ε / 4 + ε / 4) := add_le_add hfirst.le htriage'
          _ ≤ 3 * ε / 4 := by linarith
/-- The self-clock specialization of capped convergence across the lifetime. Its conclusion uses
exactly the existing `stoppedExpPath` values, while omitting only the old `_hlife` premise. -/
theorem tendsto_stoppedExponentialTimeChange_of_j1_acrossLifetime {γ : ℝ}
    {x : ℕ → DLoc} {x₀ : DLoc} (T : ℝ≥0) {H : ℝ} (hH : 0 ≤ H)
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀)))
    (hendpoint : 0 < H → H < exponentialClock γ x₀.1 T →
      ContinuousAt x₀.1 (boundedExponentialClockInverse γ x₀.1 T H))
    (hcap : 0 < H → H = exponentialClock γ x₀.1 T →
      ContinuousWithinAt x₀.1 (Iio T) T) :
    Tendsto (fun n => stoppedExpPath (x n) γ (x n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (x n).2) T H) atTop
      (𝓝 (stoppedExpPath x₀ γ x₀.1
        (exponentialClockLocallyIntegrable_of_isCadlag x₀.2) T H)) := by
  exact tendsto_stoppedExpPath_of_clockConvergence_acrossLifetime T hH
    (fun n => exponentialClockLocallyIntegrable_of_isCadlag (x n).2)
    (exponentialClockLocallyIntegrable_of_isCadlag x₀.2) hx
    (tendstoUniformlyOn_exponentialClock_of_j1 T hx) hendpoint hcap
/-- For the exponential clock of the payload itself, J1 convergence on `[0, T]` implies J1
convergence of the stopped transforms on every nonnegative pre-lifetime horizon `H`, with the
same three endpoint regimes as the independent-clock theorem. The lifetime premise fixes the
prescribed domain, and the packaged values are definitionally `stoppedExponentialTimeChange`. -/
@[nolint unusedArguments]
theorem tendsto_stoppedExponentialTimeChange_of_j1 {γ : ℝ} {x : ℕ → DLoc} {x₀ : DLoc}
    (T : ℝ≥0) {H : ℝ} (hH : 0 ≤ H)
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀)))
    (_hlife : ENNReal.ofReal H < exponentialClockLifetime γ x₀.1)
    (hendpoint : 0 < H → H < exponentialClock γ x₀.1 T →
      ContinuousAt x₀.1 (boundedExponentialClockInverse γ x₀.1 T H))
    (hcap : 0 < H → H = exponentialClock γ x₀.1 T →
      ContinuousWithinAt x₀.1 (Iio T) T) :
    Tendsto (fun n => stoppedExpPath (x n) γ (x n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (x n).2) T H) atTop
      (𝓝 (stoppedExpPath x₀ γ x₀.1
        (exponentialClockLocallyIntegrable_of_isCadlag x₀.2) T H)) := by
  exact tendsto_stoppedExponentialTimeChange_of_j1_acrossLifetime T hH hx hendpoint hcap
/-- J1 convergence of payloads and uniform convergence of independent exponential clocks on
`[0, T]` imply J1 convergence of their stopped exponential paths on every nonnegative pre-lifetime
horizon `H`. The three endpoint regimes are ordinary continuity below the cap, left continuity at
positive equality, and no endpoint condition above the cap. The lifetime premise fixes the domain.
-/
@[nolint unusedArguments]
theorem tendsto_stoppedExpPath_of_clockConvergence {γ : ℝ}
    {x : ℕ → DLoc} {ξ : ℕ → ℝ≥0 → ℝ} {x₀ : DLoc} {ξ₀ : ℝ≥0 → ℝ}
    (T : ℝ≥0) {H : ℝ} (hH : 0 ≤ H)
    (hξ : ∀ n, exponentialClockLocallyIntegrable γ (ξ n))
    (hξ₀ : exponentialClockLocallyIntegrable γ ξ₀)
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀)))
    (hclock : TendstoUniformlyOn (fun n => exponentialClock γ (ξ n))
      (exponentialClock γ ξ₀) atTop (Icc 0 T))
    (_hlife : ENNReal.ofReal H < exponentialClockLifetime γ ξ₀)
    (hendpoint : 0 < H → H < exponentialClock γ ξ₀ T →
      ContinuousAt x₀.1 (boundedExponentialClockInverse γ ξ₀ T H))
    (hcap : 0 < H → H = exponentialClock γ ξ₀ T →
      ContinuousWithinAt x₀.1 (Iio T) T) :
    Tendsto (fun n => stoppedExpPath (x n) γ (ξ n) (hξ n) T H) atTop
      (𝓝 (stoppedExpPath x₀ γ ξ₀ hξ₀ T H)) := by
  exact tendsto_stoppedExpPath_of_clockConvergence_acrossLifetime T hH hξ hξ₀ hx
    hclock hendpoint hcap
end BGW.Probability.TimeChange
