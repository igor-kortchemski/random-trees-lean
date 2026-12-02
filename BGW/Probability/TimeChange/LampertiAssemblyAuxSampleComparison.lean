/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCapped
import all BGW.Probability.TimeChange.LampertiAssemblyAuxClockBounds
import all BGW.Probability.TimeChange.LampertiAssemblyAuxMatching
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRates
import all BGW.Probability.TimeChange.LampertiAssemblyAuxWeak
import BGW.Analysis.RegularVariation.Consequences

/-!
# Comparing a Poisson sampler and a floor sampler

The common evaluation map is clipped at the raw cap. Compact convergence controls its
terminal window, while the post-cap estimate transfers this control to the unclipped samplers.
-/

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Skorokhod BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

private theorem tendsto_sampledJ1Dist
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) {a b : ℕ → ℝ} {M : ℕ} {γ H : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ) (hH' : 0 < H)
    (hbmono : Monotone b) (hb0 : 0 ≤ b 0) (hb_live : ∀ j, M < j → b j = a j)
    (L : ∀ n, Ω n → DLoc) (hL : ∀ n, Measurable (L n))
    (N : ∀ n, Ω n → ℝ → ℝ)
    (hmonoN : ∀ n ω, Monotone (N n ω)) (hzero : ∀ n ω, N n ω 0 = 0)
    (hright : ∀ n ω, IsRightContinuous (N n ω))
    (hhits : ∀ n, ∀ᵐ ω ∂(μ n : Measure (Ω n)), ∀ k : ℕ, ∃ t ≥ 0, N n ω t = k)
    (hclock : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n => (μ n : Measure (Ω n)).real
      {ω | ∃ t ∈ Icc 0 R, ε < |N n ω (a n * t) / a n - t|}) atTop (𝓝 0))
    (value : ∀ n, Ω n → ℕ → ℝ) (Y Z : ∀ n, Ω n → D H ℝ)
    (hevalY : ∀ n ω t, Y n ω t = value n ω ⌊N n ω (a n * t.1)⌋₊)
    (hevalZ : ∀ n ω t, Z n ω t = value n ω ⌊a n * t.1⌋₊)
    (c0 : ∀ n, Ω n → ℝ≥0 → ℝ)
    (hc0 : ∀ n ω T, c0 n ω T =
      ∫ s in Ioc 0 (T : ℝ), b ⌊(n : ℝ) * Real.exp ((L n ω).1 s.toNNReal)⌋₊ / a n)
    (hlinked : ∀ n ω, 1 ≤ n → ∀ u : ℝ≥0,
      dist (value n ω ⌊N n ω (a n * c0 n ω u)⌋₊) (Real.exp ((L n ω).1 u)) ≤ 1 / (n : ℝ))
    (herror_at_cap : ∀ (n : ℕ) ω, 1 ≤ n → ∀ (T : ℝ≥0) {η : ℝ}, (M : ℝ) / n ≤ η →
      (∀ u ≥ T, Real.exp ((L n ω).1 u) ≤ η) →
      ∀ {A : ℕ → ℝ}, (∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ N n ω (a n * t) ↔ A k ≤ t)) →
      ∀ t, 0 ≤ t → dist (value n ω ⌊N n ω (a n * t)⌋₊)
        (value n ω ⌊N n ω (a n * min t (c0 n ω T))⌋₊) ≤ η)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀)
    (hrestricted : ∀ T : ℝ≥0, Tendsto
      (fun n => (μ n).map (fun ω => DLoc.restrict T (L n ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hendpoint : ∀ T : ℝ≥0, ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H < exponentialClock γ (x₀ ω).1 T →
        ContinuousAt (x₀ ω).1 (boundedExponentialClockInverse γ (x₀ ω).1 T H))
    (hcap : ∀ T : ℝ≥0, ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H = exponentialClock γ (x₀ ω).1 T →
        ContinuousWithinAt (x₀ ω).1 (Iio T) T)
    (hpostCap : ∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      (μ n : Measure (Ω n)).real
        {ω | ∃ u : ℝ≥0, T ≤ u ∧ ε < Real.exp ((L n ω).1 u)} < ε)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n : Measure (Ω n)).real {ω | ε < dist (Y n ω) (Z n ω)})
      atTop (𝓝 0) := by
  have ha := hrv.tendsto_atTop hmono hpos hγ
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg, ?_⟩
  intro b hb
  let η := min (ε / 4) (b / 2)
  have hη : 0 < η := lt_min (by positivity) (half_pos hb)
  have hηε : η ≤ ε / 4 := min_le_left _ _
  have hηb : η ≤ b / 2 := min_le_right _ _
  obtain ⟨T, hT⟩ := (hpostCap η hη).exists
  let Post (n : ℕ) (ω : Ω n) := ∀ u ≥ T, Real.exp ((L n ω).1 u) ≤ η
  let Bad (n : ℕ) := {ω | ε < dist (Y n ω) (Z n ω) ∧ Post n ω}
  let δ (m : ℕ) := 1 / ((m : ℝ) + 1)
  have hδ (m : ℕ) : 0 < δ m := by unfold δ; positivity
  let Good (m n : ℕ) := {ω : Ω n |
    (∀ k : ℕ, ∃ t ≥ 0, N n ω t = k) ∧
    ∀ t ∈ Icc 0 (H + 1), |N n ω (a n * t) / a n - t| ≤ δ m}
  have hGood (m : ℕ) : Tendsto (fun n => (μ n : Measure (Ω n)).real (Good m n)ᶜ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hclock (H + 1) (δ m) (hδ m)) (Eventually.of_forall fun _ => measureReal_nonneg)
    apply Eventually.of_forall
    intro n
    apply measureReal_mono_ae
    filter_upwards [hhits n] with ω hω hbad
    by_contra! h
    exact hbad ⟨hω, h⟩
  have hBad : Tendsto (fun n => (μ n : Measure (Ω n)).real (Bad n)) atTop (𝓝 0) := by
    apply Lamperti.tendsto_measureReal_of_seq_exclusion μ ν
      (fun n => (DLoc.measurable_restrict T).comp (hL n))
      ((DLoc.measurable_restrict T).comp hx₀) (hrestricted T) Bad Good hGood
    filter_upwards [hendpoint T, hcap T] with ω hω hcω
    intro k hk z hg hx
    have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
    let L' (m : ℕ) := L (k m) (z m)
    let c (m : ℕ) := c0 (k m) (z m)
    obtain ⟨ξ, hξ, hrate, hcapEq⟩ :=
      Lamperti.exists_rate_approximation hrv hpos hγ
        hbmono hb0 hb_live hk' (L := L') T hx
    replace hcapEq : ∀ᶠ m in atTop, ∀ u ≤ T, exponentialClock γ (ξ m) u = c m u :=
      hcapEq.mono fun m hm u hu => (hm u hu).trans (hc0 (k m) (z m) u).symm
    have hclock := Lamperti.tendstoUniformlyOn_clock_of_rate_approximation
      T hξ hx hrate
    let v (m : ℕ) (t : ℝ) := value (k m) (z m) ⌊N (k m) (z m) (a (k m) * t)⌋₊
    let clip (m : ℕ) (t : ℝ) := v m (min t (c m T))
    let y := Real.exp ((x₀ ω).1 (boundedExponentialClockInverse γ (x₀ ω).1 T H))
    have hinv : Tendsto (fun m => 1 / (k m : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk'))
    have hclip (t : ℕ → ℝ) (ht₀ : ∀ m, 0 ≤ t m) (ht : Tendsto t atTop (𝓝 H)) :
        Tendsto (fun m => clip m (t m)) atTop (𝓝 y) := by
      have hlim := Lamperti.tendsto_exp_at_capped_inverse T hξ hx hclock
        (hω hH') (hcω hH') ht
      apply Metric.tendsto_nhds.mpr
      intro e he
      filter_upwards [hcapEq, hk'.eventually_ge_atTop 1,
        hinv.eventually_lt_const (half_pos he), Metric.tendsto_nhds.mp hlim (e / 2) (half_pos he)]
        with m hcm hkm hsm hlimm
      let u := boundedExponentialClockInverse γ (ξ m) T (t m)
      have hu : u ≤ T := boundedExponentialClockInverse_le γ (ξ m) T _
      have hcu : c m u = min (t m) (c m T) := by
        rw [← hcm u hu, ← hcm T le_rfl]
        exact exponentialClock_boundedExponentialClockInverse (hξ m) T (ht₀ m)
      have hd : dist (clip m (t m)) (Real.exp ((L' m).1 u)) ≤ 1 / (k m : ℝ) := by
        change dist (v m (min (t m) (c m T))) _ ≤ _
        rw [← hcu]
        exact hlinked (k m) (z m) hkm u
      change dist (Real.exp ((L' m).1 u)) y < e / 2 at hlimm
      exact (dist_triangle _ (Real.exp ((L' m).1 u)) _).trans_lt (by linarith)
    let d (m : ℕ) := max (δ m) (1 / a (k m))
    have hd (m : ℕ) : 0 < d m := (hδ m).trans_le (le_max_left _ _)
    have hdl : Tendsto d atTop (𝓝 0) := by
      have hδl : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hal : Tendsto (fun m => 1 / a (k m)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (ha.comp hk')
      simpa only [max_self] using hδl.max hal
    have hosc := Lamperti.eventually_oscillation_le_of_moving_eval hH'.le
      (half_pos hε) (d := fun m => 4 * d m) (fun m => by positivity [hd m])
      (by simpa only [mul_zero] using hdl.const_mul (4 : ℝ)) hclip
    have hMlim : Tendsto (fun m => (M : ℝ) / (k m : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using hinv.const_mul (M : ℝ)
    filter_upwards [hosc, hdl.eventually_lt_const (half_pos hH'),
      hdl.eventually_le_const zero_lt_one, hdl.eventually_le_const hε,
      hMlim.eventually_le_const hη, hk'.eventually_ge_atTop 1] with m ho hdH hd₁ hdε hMm hm
    intro hbad
    let r := a (k m)
    let F (t : ℝ) := N (k m) (z m) (r * t)
    have hr : 0 < r := hpos _ hm
    have hFzero : F 0 = 0 := by
      simpa only [F, mul_zero] using hzero (k m) (z m)
    have hFmono : Monotone F := fun _ _ h =>
      hmonoN (k m) (z m) (mul_le_mul_of_nonneg_left h hr.le)
    obtain ⟨A, hA₀, hA, hcount, hlevel⟩ := Lamperti.scaled_clock_arrivalTimes
      hr (hzero (k m) (z m))
      (hmonoN (k m) (z m))
      (hright (k m) (z m)) (hg m).1
    have htail (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
        (hds : |s - H| ≤ 4 * d m) (hdt : |t - H| ≤ 4 * d m) :
        dist (v m s) (v m t) ≤ ε := by
      have herror (u : ℝ) (hu : 0 ≤ u) : dist (v m u) (clip m u) ≤ η :=
        herror_at_cap (k m) (z m) hm T hMm hbad.2 hlevel u hu
      have he := herror t ht
      rw [dist_comm] at he
      calc
        _ ≤ dist (v m s) (clip m s) + dist (clip m s) (clip m t) + dist (clip m t) (v m t) :=
          dist_triangle4 _ _ _ _
        _ ≤ ε := by linarith [herror s hs, ho s t hs ht hds hdt]
    have hdH' : 2 * d m < H := by linarith
    have hcmp := Lamperti.dist_floor_poisson_le (hd m) hdH' hε.le hr
      (le_max_right _ _) hd₁ (Z (k m) (z m)) (Y (k m) (z m))
      F A (value (k m) (z m)) (hevalZ (k m) (z m)) (hevalY (k m) (z m)) hA₀ hA
      (fun t ht => hFzero ▸ hFmono ht) hlevel hcount
      (fun t ht => ((hg m).2 t ht).trans (le_max_left _ _)) htail
    apply hbad.1.not_ge
    change dist (Y (k m) (z m)) (Z (k m) (z m)) ≤ ε
    rw [dist_comm]
    exact hcmp.trans (max_le hdε le_rfl)
  filter_upwards [hT, hBad.eventually_lt_const (half_pos hb)] with n hn hbn
  refine ((measureReal_mono (s₂ := Bad n ∪
    {ω | ∃ u : ℝ≥0, T ≤ u ∧ η < Real.exp ((L n ω).1 u)}) ?_).trans
      (measureReal_union_le _ _)).trans_lt ?_
  · intro ω hω
    by_cases h : Post n ω
    · exact Or.inl ⟨hω, h⟩
    · right
      change ¬∀ u ≥ T, Real.exp ((L n ω).1 u) ≤ η at h
      push Not at h
      exact h
  · exact (add_lt_add hbn hn).trans_le (by linarith)

private theorem tendsto_capped_sampled_pair
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) {a b : ℕ → ℝ} {M : ℕ} {γ H : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ)
    (hH : 0 ≤ H)
    (hbmono : Monotone b) (hb0 : 0 ≤ b 0) (hb_live : ∀ j, M < j → b j = a j)
    (L : ∀ n, Ω n → DLoc) (hL : ∀ n, Measurable (L n))
    (c : ∀ n, Ω n → ℝ≥0 → ℝ)
    (heqc : ∀ n ω R, c n ω R =
      ∫ s in Ioc 0 (R : ℝ), b ⌊(n : ℝ) * Real.exp ((L n ω).1 s.toNNReal)⌋₊ / a n)
    (v : ∀ n, Ω n → ℝ → ℝ)
    (hlinked : ∀ n ω, 1 ≤ n → ∀ u : ℝ≥0,
      dist (v n ω (c n ω u)) (Real.exp ((L n ω).1 u)) ≤ 1 / (n : ℝ))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (T : ℝ≥0)
    (Z : ∀ n, Ω n → D H ℝ) (hZ : ∀ n, Measurable (Z n))
    (hc : ∀ n, Measurable (fun ω => c n ω T))
    (hZeval : ∀ n ω t, Z n ω t = v n ω (min t.1 (c n ω T)))
    (hrestricted : Tendsto (fun n => (μ n).map (fun ω => DLoc.restrict T (L n ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hendpoint : ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H < exponentialClock γ (x₀ ω).1 T →
        ContinuousAt (x₀ ω).1 (boundedExponentialClockInverse γ (x₀ ω).1 T H))
    (hcap : ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H = exponentialClock γ (x₀ ω).1 T →
        ContinuousWithinAt (x₀ ω).1 (Iio T) T) :
    Tendsto (fun n => (μ n).map (fun ω => (Z n ω, c n ω T))) atTop
      (𝓝 (ν.map (fun ω => (stoppedExpPath (x₀ ω) γ (x₀ ω).1
        (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H,
          exponentialClock γ (x₀ ω).1 T)))) := by
  let X (n : ℕ) (ω : Ω n) := DLoc.restrict T (L n ω)
  let Y (n : ℕ) (ω : Ω n) := (Z n ω, c n ω T)
  let y (ω : Ω₀) := (stoppedExpPath (x₀ ω) γ (x₀ ω).1
    (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H,
      exponentialClock γ (x₀ ω).1 T)
  have hX (n : ℕ) : Measurable (X n) :=
    (DLoc.measurable_restrict T).comp (hL n)
  have hY (n : ℕ) : Measurable (Y n) :=
    (hZ n).prodMk (hc n)
  have hy : Measurable y := (measurable_stoppedExpPath hx₀ γ T H).prodMk
    (measurable_exponentialClock_apply (measurable_localPath_eval hx₀) T)
  apply Lamperti.tendsto_probabilityMap_of_seq_graph μ ν hX hY
    ((DLoc.measurable_restrict T).comp hx₀) hy hrestricted
  filter_upwards [hendpoint, hcap] with ω hω hωcap
  intro k hk z hx
  let L' (m : ℕ) := L (k m) (z m)
  obtain ⟨ξ, hξ, hrate, hcapEq⟩ :=
    Lamperti.exists_rate_approximation hrv hpos hγ
      hbmono hb0 hb_live hk (L := L') T hx
  replace hcapEq : ∀ᶠ m in atTop, ∀ u ≤ T,
      exponentialClock γ (ξ m) u = c (k m) (z m) u :=
    hcapEq.mono fun m hm u hu => (hm u hu).trans (heqc (k m) (z m) u).symm
  let Y' (m : ℕ) := (stoppedExpPath (L' m) γ (ξ m) (hξ m) T H,
    exponentialClock γ (ξ m) T)
  have hlim : Tendsto Y' atTop (𝓝 (y ω)) :=
    Lamperti.tendsto_capped_pair_of_rate_approximation hH T hξ hx hrate hω hωcap
  have herror : ∀ᶠ m in atTop, dist (Y (k m) (z m)) (Y' m) ≤ 1 / (k m : ℝ) := by
    filter_upwards [hcapEq, hk.eventually_ge_atTop 1] with m hm hk₁
    have hn : 0 < (k m : ℝ) := by exact_mod_cast hk₁
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · apply dist_cadlag_le_of_eval _ _ (div_nonneg zero_le_one hn.le)
      intro t
      let u := boundedExponentialClockInverse γ (ξ m) T t.1
      have hu : u ≤ T := boundedExponentialClockInverse_le γ (ξ m) T t.1
      have hclock : c (k m) (z m) u = min t.1 (c (k m) (z m) T) := by
        rw [← hm u hu, ← hm T le_rfl]
        exact exponentialClock_boundedExponentialClockInverse (hξ m) T t.2.1
      change dist (Z (k m) (z m) t)
        (stoppedExpPath (L' m) γ (ξ m) (hξ m) T H t) ≤ _
      rw [hZeval, stoppedExpPath_apply, ← hclock]
      exact hlinked (k m) (z m) hk₁ u
    · rw [show (Y (k m) (z m)).2 = (Y' m).2 from (hm T le_rfl).symm, dist_self]
      exact div_nonneg zero_le_one hn.le
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb : Tendsto (fun m => 1 / (k m : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk))
  filter_upwards [herror, (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε),
    hb.eventually_lt_const (half_pos hε)] with m h₁ h₂ h₃
  exact (dist_triangle _ (Y' m) _).trans_lt (by linarith)

end BGW.Probability.TimeChange.Lamperti
