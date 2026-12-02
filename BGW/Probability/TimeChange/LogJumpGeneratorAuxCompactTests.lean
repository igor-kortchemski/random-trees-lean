/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LogJumpGeneratorAuxVague

/-!
# Generator convergence helpers for [BertoinKortchemski2016]

This module transports A1 to continuous compactly supported log-jump observables.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

/-- A1 also applies to a continuous real test which is compactly supported away from zero. -/
private theorem tendsto_integral_of_compactSupport (data : LogJumpGeneratorData) (hA1 : scaledJumpRatioVagueConvergence data)
    (g : ℝ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgzero : ∃ δ > 0, ∀ y, |y| ≤ δ → g y = 0) :
    Tendsto (fun n => data.a n * ∫ y, g y ∂logRatioJumpLaw data.P n) atTop
      (𝓝 (∫ y, g y ∂data.Pi)) := by
  obtain ⟨δ, hδ, hzero⟩ := hgzero
  have hg0 : g 0 = 0 := hzero 0 (by simpa using hδ.le)
  obtain ⟨R, hR⟩ := hgc.isBounded.subset_closedBall 0
  let R' := max (max R 0) δ
  have hR' : 0 < R' := hδ.trans_le (le_max_right _ _)
  have hout {y : ℝ} (hy : R' < |y|) : g y = 0 := by
    by_contra hne
    have hmem : y ∈ tsupport g := subset_closure hne
    have hbound := hR hmem
    have habs : |y| ≤ R := by simpa [Real.dist_eq] using hbound
    exact (not_lt_of_ge (habs.trans ((le_max_left R 0).trans (le_max_left _ _)))) hy
  let G : EReal → ℝ := fun z => g z.toReal
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z
    induction z using EReal.rec with
    | bot =>
        have hev : ∀ᶠ z in 𝓝 (⊥ : EReal), G z = 0 := by
          have hmem : Set.Iio ((-R' : ℝ) : EReal) ∈ 𝓝 (⊥ : EReal) :=
            EReal.mem_nhds_bot_iff.mpr ⟨-R', Set.Subset.rfl⟩
          filter_upwards [hmem] with z hz
          by_cases htop : z = ⊤
          · simp [htop, G, hg0]
          by_cases hbot : z = ⊥
          · simp [hbot, G, hg0]
          lift z to ℝ using ⟨htop, hbot⟩
          have hy : z < -R' := EReal.coe_lt_coe_iff.mp hz
          change g z = 0
          apply hout
          rw [abs_of_neg (by linarith)]
          linarith
        change Tendsto G (𝓝 ⊥) (𝓝 (g 0))
        rw [hg0]
        apply Filter.Tendsto.congr' (f₁ := fun _ : EReal => (0 : ℝ)) ?_ tendsto_const_nhds
        filter_upwards [hev] with z hz
        exact hz.symm
    | coe y =>
        exact hg.continuousAt.comp
          (EReal.tendsto_toReal (by simp) (by simp))
    | top =>
        have hev : ∀ᶠ z in 𝓝 (⊤ : EReal), G z = 0 := by
          have hmem : Set.Ioi ((R' : ℝ) : EReal) ∈ 𝓝 (⊤ : EReal) :=
            EReal.mem_nhds_top_iff.mpr ⟨R', Set.Subset.rfl⟩
          filter_upwards [hmem] with z hz
          by_cases htop : z = ⊤
          · simp [htop, G, hg0]
          by_cases hbot : z = ⊥
          · subst z
            exact (not_lt_of_ge (show (⊥ : EReal) ≤ (R' : EReal) from bot_le) hz).elim
          lift z to ℝ using ⟨htop, hbot⟩
          have hy : R' < z := EReal.coe_lt_coe_iff.mp hz
          change g z = 0
          apply hout
          rw [abs_of_pos (by linarith)]
          exact hy
        change Tendsto G (𝓝 ⊤) (𝓝 (g 0))
        rw [hg0]
        apply Filter.Tendsto.congr' (f₁ := fun _ : EReal => (0 : ℝ)) ?_ tendsto_const_nhds
        filter_upwards [hev] with z hz
        exact hz.symm
  let H : C({z : EReal // z ≠ 0}, ℝ) :=
    ⟨fun z => G z.1, hG.comp continuous_subtype_val⟩
  let posMap : Set.Icc δ R' → {z : EReal // z ≠ 0} := fun y =>
    ⟨(y.1 : EReal), by
      have hy : 0 < y.1 := hδ.trans_le y.2.1
      exact_mod_cast hy.ne'⟩
  let negMap : Set.Icc (-R') (-δ) → {z : EReal // z ≠ 0} := fun y =>
    ⟨(y.1 : EReal), by
      have hy : y.1 < 0 := y.2.2.trans_lt (neg_lt_zero.2 hδ)
      exact_mod_cast hy.ne⟩
  let K : Set {z : EReal // z ≠ 0} := Set.range posMap ∪ Set.range negMap
  have hposcont : Continuous posMap :=
    (continuous_coe_real_ereal.comp continuous_subtype_val).subtype_mk _
  have hnegcont : Continuous negMap :=
    (continuous_coe_real_ereal.comp continuous_subtype_val).subtype_mk _
  have hK : IsCompact K := by
    rw [show K = posMap '' Set.univ ∪ negMap '' Set.univ by simp [K]]
    exact (isCompact_univ.image hposcont).union (isCompact_univ.image hnegcont)
  have hH : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro z hz
    change G z.1 ≠ 0 at hz
    by_cases htop : z.1 = ⊤
    · simp [G, htop, hg0] at hz
    by_cases hbot : z.1 = ⊥
    · simp [G, hbot, hg0] at hz
    obtain ⟨zval, hzval⟩ : ∃ y : ℝ, z.1 = (y : EReal) :=
      ⟨z.1.toReal, (EReal.coe_toReal htop hbot).symm⟩
    have hgne : g zval ≠ 0 := by simpa [H, G, hzval] using hz
    have hupper : |zval| ≤ R' := by
      by_contra hlt
      exact hgne (hout (lt_of_not_ge hlt))
    have hlower : δ ≤ |zval| := by
      by_contra hlt
      exact hgne (hzero zval (le_of_not_ge hlt))
    rcases le_total 0 zval with hy | hy
    · left
      refine ⟨⟨zval, by simpa [abs_of_nonneg hy] using hlower,
        by simpa [abs_of_nonneg hy] using hupper⟩, ?_⟩
      apply Subtype.ext
      exact hzval.symm
    · right
      refine ⟨⟨zval, by rw [abs_of_nonpos hy] at hupper; linarith,
        by rw [abs_of_nonpos hy] at hlower; linarith⟩, ?_⟩
      apply Subtype.ext
      exact hzval.symm
  have hEval (y : ℝ) : logTransform H y = g y := by
    by_cases hy : y = 0
    · subst y
      rw [logTransform_zero, hg0]
    · rw [logTransform_of_ne_zero H y hy]
      change g (((y : EReal)).toReal) = g y
      simp
  simpa only [hEval] using scaledJumpRatioVagueConvergence_log data hA1 H hH

/-- A continuous compactly supported test away from zero is integrable against the valid Lévy
measure, even when that measure is unbounded near zero. -/
private theorem integrable_of_compactSupport_valid (data : LogJumpGeneratorData)
    (hdata : validLevyData data) (g : ℝ → ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgzero : ∃ δ > 0, ∀ y, |y| ≤ δ → g y = 0) :
    Integrable g data.Pi := by
  obtain ⟨δ, hδ, hzero⟩ := hgzero
  let S : Set ℝ := {y | δ ≤ |y|}
  have hSmeas : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hc : 0 < min 1 (δ ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hδ)
  have hsub : S ⊆ {y | min 1 (δ ^ 2) ≤ min 1 (y ^ 2)} := by
    intro y hy
    change δ ≤ |y| at hy
    have hprod : 0 ≤ (|y| - δ) * (|y| + δ) :=
      mul_nonneg (sub_nonneg.mpr hy) (by positivity)
    have hsq : δ ^ 2 ≤ |y| ^ 2 := by nlinarith only [hprod]
    exact min_le_min le_rfl (hsq.trans_eq (sq_abs y))
  have hfin : data.Pi S ≠ ⊤ := by
    have hmeasure := hdata.2.2.2.measure_ge_lt_top hc
    apply ne_top_of_le_ne_top hmeasure.ne
    exact measure_mono hsub
  let _ : IsFiniteMeasure (data.Pi.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hfin⟩
  have hint : Integrable g (data.Pi.restrict S) := hg.integrable_of_hasCompactSupport hgc
  have hsupp : Function.support g ⊆ S := by
    intro y hy
    by_contra hnot
    have hyδ : |y| < δ := lt_of_not_ge hnot
    exact (Function.mem_support.mp hy) (hzero y hyδ.le)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hint

private theorem abs_integral_sub_le {μ : Measure ℝ} {u v D : ℝ → ℝ} {c : ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) (hD : Integrable D μ)
    (hbound : ∀ y, |u y - v y| ≤ c * D y) :
    |∫ y, u y ∂μ - ∫ y, v y ∂μ| ≤ c * ∫ y, D y ∂μ := by
  rw [← integral_sub hu hv]
  calc
    |∫ y, (u y - v y) ∂μ| ≤ ∫ y, |u y - v y| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y => u y - v y) (μ := μ)
    _ ≤ ∫ y, c * D y ∂μ := integral_mono (hu.sub hv).norm (hD.const_mul c) hbound
    _ = c * ∫ y, D y ∂μ := integral_const_mul c D

/-- A compact family of equi-Lipschitz tests supported by one A1 test has uniform integral
convergence. The domination also controls every integral against the limiting Lévy measure. -/
private theorem tendstoUniformlyOn_integral_of_compactSupport (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) {K : Set ℝ} (hK : IsCompact K)
    (g : ℝ → ℝ → ℝ) (D : ℝ → ℝ) (C L : ℝ) (hL : 0 ≤ L)
    (hg : ∀ x, Continuous (g x)) (hD : Continuous D)
    (hDcompact : HasCompactSupport D) (hDnonneg : ∀ y, 0 ≤ D y)
    (hDzero : ∃ δ > 0, ∀ y, |y| ≤ δ → D y = 0)
    (hgabs : ∀ x ∈ K, ∀ y, |g x y| ≤ C * D y)
    (hglip : ∀ x ∈ K, ∀ z ∈ K, ∀ y, |g x y - g z y| ≤ L * dist x z * D y) :
    TendstoUniformlyOn (fun n x => data.a n * ∫ y, g x y ∂logRatioJumpLaw data.P n)
      (fun x => ∫ y, g x y ∂data.Pi) atTop K := by
  let _ : IsMarkovKernel data.P := hdata.1
  have hvalid : validLevyData data := hdata.2.2.2.2
  have hgcompact (x : ℝ) (hx : x ∈ K) : HasCompactSupport (g x) := by
    apply HasCompactSupport.of_support_subset_isCompact hDcompact
    intro y hy
    by_contra hDy
    have hD0 : D y = 0 := by
      by_contra hne
      exact hDy (subset_closure hne)
    have hb := hgabs x hx y
    rw [hD0, mul_zero] at hb
    exact (Function.mem_support.mp hy) (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))
  have hgzero (x : ℝ) (hx : x ∈ K) : ∃ δ > 0, ∀ y, |y| ≤ δ → g x y = 0 := by
    obtain ⟨δ, hδ, hD0⟩ := hDzero
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hb := hgabs x hx y
    rw [hD0 y hy, mul_zero] at hb
    exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  have hDintPi : Integrable D data.Pi :=
    integrable_of_compactSupport_valid data hvalid D hD hDcompact hDzero
  have hgintPi (x : ℝ) (hx : x ∈ K) : Integrable (g x) data.Pi :=
    integrable_of_compactSupport_valid data hvalid (g x) (hg x) (hgcompact x hx)
      (hgzero x hx)
  have hpoint (x : ℝ) (hx : x ∈ K) :
      Tendsto (fun n => data.a n * ∫ y, g x y ∂logRatioJumpLaw data.P n) atTop
        (𝓝 (∫ y, g x y ∂data.Pi)) :=
    tendsto_integral_of_compactSupport data hA1 (g x) (hg x) (hgcompact x hx) (hgzero x hx)
  have hDconv : Tendsto (fun n => data.a n * ∫ y, D y ∂logRatioJumpLaw data.P n) atTop
      (𝓝 (∫ y, D y ∂data.Pi)) :=
    tendsto_integral_of_compactSupport data hA1 D hD hDcompact hDzero
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hDconv).subset_closedBall 0
  let mass : ℝ := max B (∫ y, D y ∂data.Pi)
  have hmass (n : ℕ) : data.a n * ∫ y, D y ∂logRatioJumpLaw data.P n ≤ mass := by
    have hb : |data.a n * ∫ y, D y ∂logRatioJumpLaw data.P n| ≤ B := by
      simpa [Real.dist_eq] using hB ⟨n, rfl⟩
    exact (le_abs_self _).trans (hb.trans (le_max_left _ _))
  have hmassPi : (∫ y, D y ∂data.Pi) ≤ mass := le_max_right _ _
  have hmass_nonneg (n : ℕ) : 0 ≤ data.a n * ∫ y, D y ∂logRatioJumpLaw data.P n :=
    mul_nonneg (hdata.2.2.1 n) (integral_nonneg hDnonneg)
  have hmassPi_nonneg : 0 ≤ ∫ y, D y ∂data.Pi := integral_nonneg hDnonneg
  have hscaledError (n : ℕ) (x z : ℝ) (hx : x ∈ K) (hz : z ∈ K) :
      |data.a n * ∫ y, g x y ∂logRatioJumpLaw data.P n -
        data.a n * ∫ y, g z y ∂logRatioJumpLaw data.P n| ≤
        L * dist x z * (data.a n * ∫ y, D y ∂logRatioJumpLaw data.P n) := by
    let ν : Measure ℝ := ENNReal.ofReal (data.a n) • logRatioJumpLaw data.P n
    let _ : IsFiniteMeasure (logRatioJumpLaw data.P n) := by
      by_cases hj : n = 0
      · simp only [logRatioJumpLaw, hj, ↓reduceIte]
        infer_instance
      · simp only [logRatioJumpLaw, hj, ↓reduceIte]
        infer_instance
    let _ : IsFiniteMeasure ν := ⟨by
      dsimp only [ν]
      simp only [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hscale (u : ℝ → ℝ) :
        (∫ y, u y ∂ν) = data.a n * ∫ y, u y ∂logRatioJumpLaw data.P n := by
      dsimp only [ν]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hdata.2.2.1 n), smul_eq_mul]
    have hDint : Integrable D ν := hD.integrable_of_hasCompactSupport hDcompact
    have hxint : Integrable (g x) ν := (hg x).integrable_of_hasCompactSupport (hgcompact x hx)
    have hzint : Integrable (g z) ν := (hg z).integrable_of_hasCompactSupport (hgcompact z hz)
    rw [← hscale (g x), ← hscale (g z)]
    calc
      |(∫ y, g x y ∂ν) - ∫ y, g z y ∂ν| ≤
          L * dist x z * ∫ y, D y ∂ν :=
        abs_integral_sub_le hxint hzint hDint (hglip x hx z hz)
      _ = L * dist x z * (data.a n * ∫ y, D y ∂logRatioJumpLaw data.P n) := by rw [hscale D]
  have hlimitError (x z : ℝ) (hx : x ∈ K) (hz : z ∈ K) :
      |∫ y, g x y ∂data.Pi - ∫ y, g z y ∂data.Pi| ≤
        L * dist x z * ∫ y, D y ∂data.Pi :=
    abs_integral_sub_le (hgintPi x hx) (hgintPi z hz) hDintPi (hglip x hx z hz)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let η := ε / (3 * ((L + 1) * (mass + 1)))
  have hmass_pos : 0 < mass + 1 := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨t, htK, htfin, hcover⟩ := hK.finite_cover_balls hη
  have hpts : ∀ᶠ n in atTop, ∀ z ∈ t,
      dist (data.a n * ∫ y, g z y ∂logRatioJumpLaw data.P n) (∫ y, g z y ∂data.Pi) < ε / 3 := by
    apply htfin.eventually_all.mpr
    intro z hz
    exact (hpoint z (htK hz)).eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hpts] with n hn
  intro x hx
  obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (hcover hx)
  have hzK : z ∈ K := htK hzt
  have hnear : dist x z ≤ η := hxz.le
  have hnear' : dist z x ≤ η := by simpa [dist_comm] using hxz.le
  have hc := hn z hzt
  have hsmall (d m : ℝ) (hd : d ≤ η) (hm : m ≤ mass) (hm0 : 0 ≤ m) :
      L * d * m ≤ ε / 3 := by
    calc
      L * d * m ≤ L * η * mass := by gcongr
      _ ≤ (L + 1) * η * (mass + 1) := by gcongr <;> linarith
      _ = ε / 3 := by
        dsimp [η]
        field_simp [show L + 1 ≠ 0 by positivity, show mass + 1 ≠ 0 by positivity]
  have hn := (hscaledError n x z hx hzK).trans (hsmall (dist x z) _ hnear (hmass n)
    (hmass_nonneg n))
  have hp := (hlimitError z x hzK hx).trans (hsmall (dist z x) _ hnear' hmassPi
    (by exact hmassPi_nonneg))
  rw [Real.dist_eq] at hc
  rw [dist_comm]
  calc
    dist (data.a n * ∫ y, g x y ∂logRatioJumpLaw data.P n) (∫ y, g x y ∂data.Pi) ≤
        dist (data.a n * ∫ y, g x y ∂logRatioJumpLaw data.P n)
            (data.a n * ∫ y, g z y ∂logRatioJumpLaw data.P n) +
          dist (data.a n * ∫ y, g z y ∂logRatioJumpLaw data.P n) (∫ y, g z y ∂data.Pi) +
            dist (∫ y, g z y ∂data.Pi) (∫ y, g x y ∂data.Pi) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
      linarith

end BGW.Probability.TimeChange
