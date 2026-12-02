/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.StoppedClockConvergence
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import all BGW.Skorokhod.Basic

/-!
# Stability of the capped pair under a rate error

Uniformly small errors in the rate on the raw compact interval yield uniformly close clocks.
The capped time-change theorem then handles the output endpoint.
-/

open Filter MeasureTheory Set
open BGW.Skorokhod ProbabilityTheory
open scoped NNReal Topology

namespace BGW.Probability.TimeChange.Lamperti

private theorem tendstoUniformlyOn_clock_of_rate_approximation {γ : ℝ}
    (T : ℝ≥0) {x : ℕ → DLoc} {x₀ : DLoc} {ξ : ℕ → ℝ≥0 → ℝ}
    (hξ : ∀ n, exponentialClockLocallyIntegrable γ (ξ n))
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀)))
    (hrate : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      |Real.exp (γ * ξ n t) - Real.exp (γ * (x n).1 t)| ≤ ε) :
    TendstoUniformlyOn (fun n => exponentialClock γ (ξ n))
      (exponentialClock γ x₀.1) atTop (Icc 0 T) := by
  have hclock₀ := tendstoUniformlyOn_exponentialClock_of_j1 (γ := γ) T hx
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hden : 0 < 2 * ((T : ℝ) + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hclock₀ (ε / 2) (half_pos hε),
    hrate (ε / (2 * ((T : ℝ) + 1))) (div_pos hε hden)] with n h0 hn
  intro t ht
  have hbound : dist (exponentialClock γ (x n).1 t) (exponentialClock γ (ξ n) t) ≤
      (t : ℝ) * (ε / (2 * ((T : ℝ) + 1))) := by
    rw [dist_comm, Real.dist_eq, exponentialClock, exponentialClock]
    have ha : IntegrableOn (fun s : ℝ => Real.exp (γ * ξ n s.toNNReal)) (Ioc 0 (t : ℝ)) :=
      (hξ n).integrableOn_isCompact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
    have hloc : exponentialClockLocallyIntegrable γ (x n).1 :=
      exponentialClockLocallyIntegrable_of_isCadlag (x n).2
    have hb : IntegrableOn (fun s : ℝ => Real.exp (γ * (x n).1 s.toNNReal))
        (Ioc 0 (t : ℝ)) := (hloc.integrableOn_isCompact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
    rw [← integral_sub ha hb]
    calc
      _ ≤ ∫ s in Ioc 0 (t : ℝ), |Real.exp (γ * ξ n s.toNNReal) -
          Real.exp (γ * (x n).1 s.toNNReal)| :=
        by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc 0 (t : ℝ), ε / (2 * ((T : ℝ) + 1)) := by
        have hfinite : volume (Ioc (0 : ℝ) (t : ℝ)) ≠ ⊤ :=
          measure_ne_top_of_subset Ioc_subset_Icc_self isCompact_Icc.measure_lt_top.ne
        apply setIntegral_mono_on (ha.sub hb).abs (integrableOn_const hfinite) measurableSet_Ioc
        intro s hs
        refine hn s.toNNReal ⟨bot_le, ?_⟩
        exact (Real.toNNReal_le_toNNReal (hs.2.trans (by exact_mod_cast ht.2))).trans_eq
          (by simp)
      _ = _ := by
        rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hlt : (t : ℝ) * (ε / (2 * ((T : ℝ) + 1))) < ε / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht.2
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') hε.le]
  calc
    _ ≤ dist (exponentialClock γ x₀.1 t) (exponentialClock γ (x n).1 t) +
        dist (exponentialClock γ (x n).1 t) (exponentialClock γ (ξ n) t) :=
      dist_triangle _ _ _
    _ < ε := by linarith [h0 t ht, hbound.trans_lt hlt]

private theorem tendsto_capped_pair_of_rate_approximation {γ H : ℝ} (hH : 0 ≤ H)
    (T : ℝ≥0) {x : ℕ → DLoc} {x₀ : DLoc} {ξ : ℕ → ℝ≥0 → ℝ}
    (hξ : ∀ n, exponentialClockLocallyIntegrable γ (ξ n))
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀)))
    (hrate : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      |Real.exp (γ * ξ n t) - Real.exp (γ * (x n).1 t)| ≤ ε)
    (hendpoint : 0 < H → H < exponentialClock γ x₀.1 T →
      ContinuousAt x₀.1 (boundedExponentialClockInverse γ x₀.1 T H))
    (hcap : 0 < H → H = exponentialClock γ x₀.1 T →
      ContinuousWithinAt x₀.1 (Iio T) T) :
    Tendsto (fun n => (stoppedExpPath (x n) γ (ξ n) (hξ n) T H, exponentialClock γ (ξ n) T))
      atTop (𝓝 (stoppedExpPath x₀ γ x₀.1
        (exponentialClockLocallyIntegrable_of_isCadlag x₀.2) T H,
          exponentialClock γ x₀.1 T)) := by
  have hclock := tendstoUniformlyOn_clock_of_rate_approximation T hξ hx hrate
  exact (tendsto_stoppedExpPath_of_clockConvergence_acrossLifetime T hH hξ
    (exponentialClockLocallyIntegrable_of_isCadlag x₀.2) hx hclock hendpoint hcap).prodMk_nhds
    (hclock.tendsto_at ⟨bot_le, le_rfl⟩)

private theorem tendsto_eval_of_restrict_tendsto
    (T : ℝ≥0) {x : ℕ → DLoc} {x₀ : DLoc} {u : ℕ → ℝ≥0} {v : ℝ≥0}
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀)))
    (hu : ∀ n, u n ≤ T) (huv : Tendsto u atTop (𝓝 v))
    (hc : ContinuousWithinAt x₀.1 (Iic T) v) :
    Tendsto (fun n => (x n).1 (u n)) atTop (𝓝 (x₀.1 v)) := by
  let p (n : ℕ) : Icc (0 : ℝ) (T : ℝ) := ⟨u n, (u n).2, by exact_mod_cast hu n⟩
  obtain ⟨σ, ht, hp⟩ := tendsto_iff_exists_timeChange.mp hx
  let q (n : ℕ) := (σ n).symm (p n)
  let w (n : ℕ) : ℝ≥0 := ⟨(q n).1, (q n).2.1⟩
  have hw : Tendsto w atTop (𝓝 v) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually_lt_const (half_pos hε),
      Metric.tendsto_nhds.mp huv (ε / 2) (half_pos hε)] with n hn hvn
    have h := le_ciSup (bddAbove_displacement T.2 (σ n)) (q n)
    have hσ : σ n (q n) = p n := (σ n).apply_symm_apply _
    have h' : |(p n : ℝ) - (q n : ℝ)| ≤ ⨆ t, |(σ n t : ℝ) - t| :=
      Eq.mp (congrArg (fun z : Icc (0 : ℝ) (T : ℝ) =>
        |(z : ℝ) - (q n : ℝ)| ≤ ⨆ t, |(σ n t : ℝ) - t|) hσ) h
    have hd : dist (w n) (u n) < ε / 2 := by
      change dist ((q n).1 : ℝ) (p n).1 < ε / 2
      rw [Real.dist_eq, abs_sub_comm]
      exact h'.trans_lt hn
    exact (dist_triangle _ (u n) _).trans_lt (by linarith)
  have hw' : Tendsto w atTop (𝓝[Iic T] v) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw, Eventually.of_forall fun n => (q n).2.2⟩
  have hl := hc.tendsto.comp hw'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp.eventually_lt_const (half_pos hε),
    Metric.tendsto_nhds.mp hl (ε / 2) (half_pos hε)] with n hn hlim
  have hb := le_ciSup (bddAbove_comp_dist T.2 (DLoc.restrict T (x n))
    (DLoc.restrict T x₀) (σ n)) (q n)
  have hσ : σ n (q n) = p n := (σ n).apply_symm_apply _
  have hb' : dist (DLoc.restrict T (x n) (p n)) (DLoc.restrict T x₀ (q n)) ≤
      ⨆ t, dist (DLoc.restrict T (x n) (σ n t)) (DLoc.restrict T x₀ t) :=
    Eq.mp (congrArg (fun z : Icc (0 : ℝ) (T : ℝ) =>
      dist (DLoc.restrict T (x n) z) (DLoc.restrict T x₀ (q n)) ≤
        ⨆ t, dist (DLoc.restrict T (x n) (σ n t)) (DLoc.restrict T x₀ t)) hσ) hb
  change dist (x₀.1 (w n)) (x₀.1 v) < ε / 2 at hlim
  have hdist : dist ((x n).1 (u n)) (x₀.1 (w n)) < ε / 2 := hb'.trans_lt hn
  exact (dist_triangle _ (x₀.1 (w n)) _).trans_lt (by linarith)

private theorem tendsto_exp_at_capped_inverse
    {γ H : ℝ} (T : ℝ≥0)
    {x : ℕ → DLoc} {x₀ : DLoc} {ξ : ℕ → ℝ≥0 → ℝ}
    (hξ : ∀ n, exponentialClockLocallyIntegrable γ (ξ n))
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀)))
    (hclock : TendstoUniformlyOn (fun n => exponentialClock γ (ξ n))
      (exponentialClock γ x₀.1) atTop (Icc 0 T))
    (hendpoint : H < exponentialClock γ x₀.1 T →
      ContinuousAt x₀.1 (boundedExponentialClockInverse γ x₀.1 T H))
    (hcap : H = exponentialClock γ x₀.1 T → ContinuousWithinAt x₀.1 (Iio T) T)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 H)) :
    Tendsto (fun n => Real.exp ((x n).1 (boundedExponentialClockInverse γ (ξ n) T (t n))))
      atTop (𝓝 (Real.exp (x₀.1 (boundedExponentialClockInverse γ x₀.1 T H)))) := by
  let u (n : ℕ) := boundedExponentialClockInverse γ (ξ n) T (t n)
  let v := boundedExponentialClockInverse γ x₀.1 T H
  have hξ₀ := exponentialClockLocallyIntegrable_of_isCadlag (γ := γ) x₀.2
  have hu (n : ℕ) : u n ≤ T := boundedExponentialClockInverse_le γ (ξ n) T _
  apply Real.continuous_exp.continuousAt.tendsto.comp
  change Tendsto (fun n => (x n).1 (u n)) atTop (𝓝 (x₀.1 v))
  have huv : Tendsto u atTop (𝓝 v) := by
    have hUnif := tendstoUniformly_boundedExponentialClockInverse T hξ hξ₀ hclock
    have hvlim := (continuous_boundedExponentialClockInverse hξ₀ T).continuousAt.tendsto.comp ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hUnif (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp hvlim (ε / 2) (half_pos hε)] with n hn hln
    have h₁ := hn (t n)
    rw [dist_comm] at h₁
    change dist (u n) (boundedExponentialClockInverse γ x₀.1 T (t n)) < ε / 2 at h₁
    change dist (boundedExponentialClockInverse γ x₀.1 T (t n)) v < ε / 2 at hln
    exact (dist_triangle (u n) (boundedExponentialClockInverse γ x₀.1 T (t n)) v).trans_lt
      (by linarith)
  rcases lt_trichotomy H (exponentialClock γ x₀.1 T) with h | h | h
  · exact tendsto_eval_of_restrict_tendsto T hx hu huv (hendpoint h).continuousWithinAt
  · have he : v = T := boundedExponentialClockInverse_of_clock_le hξ₀ T h.ge
    have hc : ContinuousWithinAt x₀.1 (Iic T) v := by
      rw [he, ← continuousWithinAt_Iio_iff_Iic]
      exact hcap h
    exact tendsto_eval_of_restrict_tendsto T hx hu huv hc
  · have he : v = T := boundedExponentialClockInverse_of_clock_le hξ₀ T h.le
    rw [he]
    have hT : T ∈ Icc (0 : ℝ≥0) T := ⟨bot_le, le_rfl⟩
    have hdiff : Tendsto (fun n => exponentialClock γ (ξ n) T - t n) atTop
        (𝓝 (exponentialClock γ x₀.1 T - H)) := (hclock.tendsto_at hT).sub ht
    have ha := hdiff.eventually_lt_const (sub_neg.mpr h)
    have hb : ∀ᶠ n in atTop, (x n).1 T = (x n).1 (u n) := by
      filter_upwards [ha] with n hn
      exact congrArg (x n).1
        (boundedExponentialClockInverse_of_clock_le (hξ n) T (le_of_lt (sub_neg.mp hn))).symm
    exact (((lipschitzWith_one_eval_right (E := ℝ) T.2).continuous).continuousAt.tendsto.comp
      hx).congr' hb

private theorem tendstoUniformlyOn_monotone_exp_Iic {F : ℕ → ℝ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hFmono : ∀ n, Monotone (F n)) (hF₀ : ∀ n v, 0 ≤ F n v)
    (hpoint : ∀ v, Tendsto (fun n => F n v) atTop (𝓝 (Real.exp (γ * v)))) (B : ℝ) :
    TendstoUniformlyOn F (fun v => Real.exp (γ * v)) atTop (Iic B) := by
  let f (v : ℝ) := Real.exp (γ * v)
  have hfmono : Monotone f :=
    fun u v huv => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hγ.le)
  have hf : Continuous f := by fun_prop
  have hlocal := tendstoLocallyUniformly_of_monotone_pointwise hFmono hfmono hf hpoint
  have hleft : Tendsto f atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hγ).mpr tendsto_id)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨L, hL⟩ := (hleft.eventually_lt_const (show 0 < ε / 4 by positivity)).exists
  have hU := tendstoLocallyUniformly_iff_forall_isCompact.mp hlocal (Icc L B) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU ε hε,
    Metric.tendsto_nhds.mp (hpoint L) (ε / 4) (by positivity)] with n hn hLn
  intro v hv
  by_cases hl : L ≤ v
  · exact hn v ⟨hl, hv⟩
  · have h₁ : f v ≤ f L := hfmono (le_of_not_ge hl)
    have h₂ : F n v ≤ F n L := hFmono n (le_of_not_ge hl)
    have h₀ : 0 ≤ f v := (Real.exp_pos _).le
    have h₃ := hF₀ n v
    rw [Real.dist_eq, abs_lt] at hLn ⊢
    change - (ε / 4) < F n L - f L ∧ F n L - f L < ε / 4 at hLn
    change -ε < f v - F n v ∧ f v - F n v < ε
    constructor <;> linarith

private theorem eventually_bounded_raw_path_of_restrict_tendsto
    {x : ℕ → DLoc} {x₀ : DLoc} (T : ℝ≥0)
    (hx : Tendsto (fun n => DLoc.restrict T (x n)) atTop (𝓝 (DLoc.restrict T x₀))) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, |(x n).1 t| ≤ B := by
  obtain ⟨σ, _, hσ⟩ := tendsto_iff_exists_timeChange.mp hx
  obtain ⟨B, hB⟩ := (isBounded_range (DLoc.restrict T x₀)).exists_norm_le
  refine ⟨B + 1, ?_⟩
  filter_upwards [hσ.eventually_lt_const zero_lt_one] with n hn
  intro t ht
  let p : Icc (0 : ℝ) (T : ℝ) := ⟨t, t.2, by exact_mod_cast ht.2⟩
  let q := (σ n).symm p
  have hbd : BddAbove (range fun t =>
      dist (DLoc.restrict T (x n) (σ n t)) (DLoc.restrict T x₀ t)) := by
    simpa only [dist_comm] using
      bddAbove_range_dist (DLoc.restrict T x₀) (DLoc.restrict T (x n)) (σ n)
  have hpoint := le_ciSup hbd q
  have hsq : σ n q = p := (σ n).apply_symm_apply p
  rw [hsq] at hpoint
  have hd : dist (DLoc.restrict T (x n) p) (DLoc.restrict T x₀ q) ≤ 1 :=
    hpoint.trans hn.le
  have hq := hB _ (mem_range_self q)
  have hsum := abs_add_le ((DLoc.restrict T (x n) p) - DLoc.restrict T x₀ q)
    (DLoc.restrict T x₀ q)
  rw [sub_add_cancel] at hsum
  rw [Real.dist_eq] at hd
  rw [Real.norm_eq_abs] at hq
  exact hsum.trans (by linarith)

private theorem eventually_small_at_raw_cap
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀)
    {x : (n : ℕ) → Ω n → DLoc} {x₀ : Ω₀ → DLoc}
    (hx : ∀ n, Measurable (x n)) (hx₀ : Measurable x₀)
    (hdecay : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    (hlim : ∀ T : ℝ≥0, Tendsto (fun n => (μ n).map (fun ω => DLoc.restrict T (x n ω)))
      atTop (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop, (μ n : Measure (Ω n)).real
      {ω | η < Real.exp ((x n ω).1 T)} < b := by
  have htail := tendsto_measureReal_tail_of_ae (ν : Measure Ω₀)
    (f := fun T ω => Real.exp ((x₀ ω).1 T))
    (fun T => Real.measurable_exp.comp ((DLoc.measurable_eval T).comp hx₀))
    (Eventually.of_forall fun ω => Real.tendsto_exp_atBot.comp (hdecay ω)) (half_pos hη)
  filter_upwards [htail.eventually_lt_const hb] with T hT
  let e (f : D (T : ℝ) ℝ) := Real.exp (f ⟨T, T.2, le_rfl⟩)
  have he : Continuous e :=
    Real.continuous_exp.comp ((lipschitzWith_one_eval_right (E := ℝ) T.2).continuous)
  have hm (n : ℕ) :
      (((μ n).map (fun ω => DLoc.restrict T (x n ω))).map e : Measure ℝ) (Ici η) =
        (μ n : Measure (Ω n)) {ω | η ≤ Real.exp ((x n ω).1 T)} := by
    change (((μ n : Measure (Ω n)).map _).map e) (Ici η) = _
    have hmx : Measurable (fun ω => DLoc.restrict T (x n ω)) :=
      (DLoc.measurable_restrict T).comp (hx n)
    rw [Measure.map_map he.measurable hmx, Measure.map_apply (he.measurable.comp hmx)
      measurableSet_Ici]
    rfl
  have hm₀ : ((ν.map (fun ω => DLoc.restrict T (x₀ ω))).map e : Measure ℝ) (Ici η) =
      (ν : Measure Ω₀) {ω | η ≤ Real.exp ((x₀ ω).1 T)} := by
    change (((ν : Measure Ω₀).map _).map e) (Ici η) = _
    have hmx : Measurable (fun ω => DLoc.restrict T (x₀ ω)) :=
      (DLoc.measurable_restrict T).comp hx₀
    rw [Measure.map_map he.measurable hmx, Measure.map_apply (he.measurable.comp hmx)
      measurableSet_Ici]
    rfl
  have hupper : (ν : Measure Ω₀) {ω | η ≤ Real.exp ((x₀ ω).1 T)} < ENNReal.ofReal b := by
    have hbound := (measureReal_mono (μ := (ν : Measure Ω₀))
      (fun ω (h : η ≤ Real.exp ((x₀ ω).1 T)) => (half_lt_self hη).trans_le h)).trans_lt hT
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hbound
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hlim T) he
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hmap
    (isClosed_Ici (a := η))
  rw [hm₀] at hport
  filter_upwards [eventually_lt_of_limsup_lt (hport.trans_lt hupper)] with n hn
  rw [hm n] at hn
  exact (measureReal_mono (fun ω (h : η < Real.exp ((x n ω).1 T)) => h.le)).trans_lt
    (ENNReal.toReal_lt_of_lt_ofReal hn)

end BGW.Probability.TimeChange.Lamperti
