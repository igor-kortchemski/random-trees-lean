/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Absorption tail estimates for Lamperti-type chains and exponential supermartingales

This module proves the finite-measure maximal inequality for nonnegative supermartingales,
its low-to-high return consequence for stopped power processes, and the continuous crossing
bound obtained from dyadic time grids and almost-sure right continuity.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace BGW.Probability.TimeChange

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

private noncomputable def runningMax (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => Z k ω

private theorem measurableSet_le_runningMax {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : Supermartingale Z ℱ μ) (B : ℝ) (n : ℕ) :
    MeasurableSet {ω | B ≤ runningMax Z n ω} := by
  exact measurableSet_le measurable_const
    (Finset.measurable_range_sup'' fun k _ => (hZ.stronglyMeasurable k).measurable.le (ℱ.le k))

private theorem mul_measureReal_le_runningMax_le_integral [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ} (hZ : Supermartingale Z ℱ μ)
    (hnonneg : 0 ≤ Z) (B : ℝ) (n : ℕ) :
    B * μ.real {ω | B ≤ runningMax Z n ω} ≤ ∫ ω, Z 0 ω ∂μ := by
  let τ : Ω → WithTop ℕ := fun ω =>
    (hittingBtwn Z {y : ℝ | B ≤ y} 0 n ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hZ.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτbdd : ∀ ω, τ ω ≤ n := by
    intro ω
    dsimp [τ]
    exact_mod_cast (hittingBtwn_le (u := Z) (s := {y : ℝ | B ≤ y}) (n := 0) ω)
  have hVint : Integrable (stoppedValue Z τ) μ :=
    integrable_stoppedValue ℕ hτ hZ.integrable hτbdd
  have hcross : ∀ ω ∈ {ω | B ≤ runningMax Z n ω}, B ≤ stoppedValue Z τ ω := by
    intro ω hω
    apply stoppedValue_hittingBtwn_mem
    simp only [runningMax, Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range,
      Nat.lt_succ_iff] at hω
    obtain ⟨k, hk, hBk⟩ := hω
    exact ⟨k, ⟨Nat.zero_le k, hk⟩, hBk⟩
  have hlower : B * μ.real {ω | B ≤ runningMax Z n ω} ≤
      ∫ ω in {ω | B ≤ runningMax Z n ω}, stoppedValue Z τ ω ∂μ :=
    setIntegral_ge_of_const_le_real (measurableSet_le_runningMax hZ B n)
      (measure_ne_top _ _) hcross hVint.integrableOn
  have hset : (∫ ω in {ω | B ≤ runningMax Z n ω}, stoppedValue Z τ ω ∂μ) ≤
      ∫ ω, stoppedValue Z τ ω ∂μ := by
    apply setIntegral_le_integral hVint
    exact Filter.Eventually.of_forall fun ω => hnonneg _ ω
  have hopt := hZ.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
    (fun _ => bot_le) hτbdd
  change (∫ x, -Z 0 x ∂μ) ≤ ∫ x, -stoppedValue Z τ x ∂μ at hopt
  rw [integral_neg, integral_neg] at hopt
  exact hlower.trans (hset.trans (neg_le_neg_iff.mp hopt))

private theorem monotone_runningMax_event (Z : ℕ → Ω → ℝ) (B : ℝ) :
    Monotone fun n => {ω | B ≤ runningMax Z n ω} := by
  intro n m hnm ω hω
  simp only [runningMax, Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range,
    Nat.lt_succ_iff] at hω ⊢
  obtain ⟨k, hk, hBk⟩ := hω
  exact ⟨k, hk.trans hnm, hBk⟩

private theorem iUnion_runningMax_event (Z : ℕ → Ω → ℝ) (B : ℝ) :
    (⋃ n, {ω | B ≤ runningMax Z n ω}) = {ω | ∃ k, B ≤ Z k ω} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, runningMax, Finset.le_sup'_iff,
    Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨n, k, _, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, k, le_rfl, hk⟩

/-- **Maximal inequality for nonnegative supermartingales.** If `Z` is a nonnegative real
supermartingale indexed by `ℕ` under a finite measure, then for every real `B`,
`B * P(∃ k, B ≤ Z k) ≤ ∫ Z 0 ∂μ`. For `B > 0` this gives
`P(∃ k, B ≤ Z k) ≤ (∫ Z 0 ∂μ) / B`. The event requires a crossing at some time.
For `B ≤ 0` the bound follows by nonnegativity. This is the scalar core of equation (20)
and the supermartingale step of Lemma 4.5 in [BertoinKortchemski2016]. -/
theorem mul_measureReal_exists_le_le_integral [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : Supermartingale Z ℱ μ) (hnonneg : 0 ≤ Z) (B : ℝ) :
    B * μ.real {ω | ∃ k, B ≤ Z k ω} ≤ ∫ ω, Z 0 ω ∂μ := by
  have hlim : Filter.Tendsto (fun n => μ.real {ω | B ≤ runningMax Z n ω})
      Filter.atTop (nhds (μ.real (⋃ n, {ω | B ≤ runningMax Z n ω}))) := by
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (monotone_runningMax_event Z B))
  rw [← iUnion_runningMax_event]
  apply le_of_tendsto (tendsto_const_nhds.mul hlim)
  exact Filter.Eventually.of_forall fun n =>
    mul_measureReal_le_runningMax_le_integral hZ hnonneg B n


/-- **Low-to-high return estimate ([BertoinKortchemski2016], equation (20)).**
Let `X` be an `ℕ`-valued process started at `i` almost surely, and let
`A_M = hittingAfter X (Iic M) 0` be its first entrance into `{0, …, M}`. If the stopped power
`X^β (· ∧ A_M)` is a supermartingale, `0 ≤ β` and `0 < N`, then the probability
that `X` reaches `{N, N + 1, …}` strictly before `{0, …, M}` is at most
`(i / N) ^ β`. The hitting times are `hittingAfter … : Ω → WithTop ℕ`, with value `⊤` when
the set is never hit. The event fails if neither set is hit and holds if only the high set is hit.

For `i ≤ M` the event is null, and for `N ≤ i` the bound is at least `1`. The premise `0 < N`
avoids the totalized value `i / 0 = 0`. At `β = 0` the bound is `1` even for `i = 0`, because
`0 ^ 0 = 1`, and bounds the outer measure even if the event is nonmeasurable. The premise `hX`
supplies adaptedness of the stopped power and allows `X` itself to be nonadapted. The first
entrance `A_M` starting from `j ≥ 0` agrees with the source's first return from `j ≥ 1` when
`M < i` on paths starting at `i`. -/
theorem measureReal_hittingAfter_Ici_lt_hittingAfter_Iic_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℕ} {β : ℝ} {i M N : ℕ}
    (hβ : 0 ≤ β) (hN : 0 < N)
    (hX : Supermartingale
      (stoppedProcess (fun k ω => (X k ω : ℝ) ^ β) (hittingAfter X (Iic M) 0)) ℱ μ)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = i) :
    μ.real {ω | hittingAfter X (Ici N) 0 ω < hittingAfter X (Iic M) 0 ω} ≤
      ((i : ℝ) / N) ^ β := by
  rcases hβ.eq_or_lt with rfl | hβ
  · rw [Real.rpow_zero]
    exact measureReal_le_one
  have hnonneg : 0 ≤
      stoppedProcess (fun k ω => (X k ω : ℝ) ^ β) (hittingAfter X (Iic M) 0) := by
    intro k ω
    exact Real.rpow_nonneg (Nat.cast_nonneg _) β
  have hsub : {ω | hittingAfter X (Ici N) 0 ω < hittingAfter X (Iic M) 0 ω} ⊆
      {ω | ∃ k, (N : ℝ) ^ β ≤
        stoppedProcess (fun k ω => (X k ω : ℝ) ^ β)
          (hittingAfter X (Iic M) 0) k ω} := by
    intro ω hω
    change hittingAfter X (Ici N) 0 ω < hittingAfter X (Iic M) 0 ω at hω
    have htop : hittingAfter X (Ici N) 0 ω ≠ ⊤ := by
      exact (hω.trans_le le_top).ne
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    have hkX : N ≤ X k ω := by
      have hmem := hittingAfter_mem_set_of_ne_top htop
      rw [← hk] at hmem
      exact hmem
    rw [← hk] at hω
    refine ⟨k, ?_⟩
    rw [stoppedProcess_eq_of_le hω.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkX) hβ.le
  have hmax := mul_measureReal_exists_le_le_integral hX hnonneg ((N : ℝ) ^ β)
  have hinit : (∫ ω, stoppedProcess (fun k ω => (X k ω : ℝ) ^ β)
      (hittingAfter X (Iic M) 0) 0 ω ∂μ) = (i : ℝ) ^ β := by
    calc
      _ = ∫ _ω, (i : ℝ) ^ β ∂μ := by
        apply integral_congr_ae
        filter_upwards [hX0] with ω hω
        simp [stoppedProcess, hω]
      _ = (i : ℝ) ^ β := by simp
  rw [hinit] at hmax
  have hbound : (N : ℝ) ^ β *
      μ.real {ω | hittingAfter X (Ici N) 0 ω < hittingAfter X (Iic M) 0 ω} ≤
        (i : ℝ) ^ β := by
    calc
      _ ≤ (N : ℝ) ^ β * μ.real {ω | ∃ k, (N : ℝ) ^ β ≤
          stoppedProcess (fun k ω => (X k ω : ℝ) ^ β)
            (hittingAfter X (Iic M) 0) k ω} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub)
          (Real.rpow_nonneg (Nat.cast_nonneg _) β)
      _ ≤ (i : ℝ) ^ β := hmax
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Real.div_rpow (Nat.cast_nonneg _) hNreal.le β]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hNreal β)).2 (by simpa [mul_comm] using hbound)


private noncomputable def dyadicTime (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (2 ^ n : ℝ≥0)

private theorem dyadicTime_monotone (n : ℕ) : Monotone (dyadicTime n) := by
  intro k l hkl
  unfold dyadicTime
  gcongr

private theorem dyadicTime_zero (n : ℕ) : dyadicTime n 0 = 0 := by
  simp [dyadicTime]

private theorem dyadicTime_succ (n k : ℕ) : dyadicTime n k = dyadicTime (n + 1) (2 * k) := by
  apply NNReal.eq
  change (k : ℝ) / (2 ^ n : ℝ) = ((2 * k : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ)
  rw [pow_succ]
  push_cast
  field_simp

private theorem exists_dyadicTime_between {t r : ℝ≥0} (htr : t < r) :
    ∃ n k, t < dyadicTime n k ∧ dyadicTime n k < r := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (sub_pos.mpr (show (t : ℝ) < (r : ℝ) by exact_mod_cast htr))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hn' : 1 / (2 ^ n : ℝ) < (r : ℝ) - (t : ℝ) := by
    simpa [one_div, inv_pow] using hn
  have hden : 0 < (2 ^ n : ℝ) := by positivity
  have hclose : 1 < ((r : ℝ) - (t : ℝ)) * (2 ^ n : ℝ) :=
    (div_lt_iff₀ hden).mp hn'
  refine ⟨n, ⌊(t : ℝ) * 2 ^ n⌋₊ + 1, ?_, ?_⟩
  · apply NNReal.coe_lt_coe.mp
    rw [dyadicTime, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat]
    apply (lt_div_iff₀ hden).2
    exact_mod_cast Nat.lt_floor_add_one ((t : ℝ) * 2 ^ n)
  · apply NNReal.coe_lt_coe.mp
    rw [dyadicTime, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat]
    apply (div_lt_iff₀ hden).2
    have hfloor : (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) ≤ (t : ℝ) * 2 ^ n :=
      Nat.floor_le (mul_nonneg t.2 (by positivity))
    norm_num only [Nat.cast_add, Nat.cast_one] at hfloor ⊢
    nlinarith

private noncomputable def dyadicFiltration (ℱ : Filtration ℝ≥0 m0) (n : ℕ) : Filtration ℕ m0 where
  seq k := ℱ (dyadicTime n k)
  mono' _ _ hkl := ℱ.mono (dyadicTime_monotone n hkl)
  le' k := ℱ.le (dyadicTime n k)

private theorem supermartingale_dyadic {ℱ : Filtration ℝ≥0 m0} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : Supermartingale Z ℱ μ) (n : ℕ) :
    Supermartingale (fun k ω => Z (dyadicTime n k) ω) (dyadicFiltration ℱ n) μ := by
  refine ⟨fun k => hZ.stronglyAdapted (dyadicTime n k), fun i j hij => ?_,
    fun k => hZ.integrable (dyadicTime n k)⟩
  exact hZ.condExp_ae_le (dyadicTime_monotone n hij)

private def gridEvent (ξ : ℝ≥0 → Ω → ℝ) (u : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ k, u < ξ (dyadicTime n k) ω}

private theorem gridEvent_monotone (ξ : ℝ≥0 → Ω → ℝ) (u : ℝ) :
    Monotone (gridEvent ξ u) := by
  apply monotone_nat_of_le_succ
  intro n ω hω
  obtain ⟨k, hk⟩ := hω
  refine ⟨2 * k, ?_⟩
  rwa [← dyadicTime_succ]

private theorem gridEvent_subset_maximal {ξ : ℝ≥0 → Ω → ℝ} {β u : ℝ}
    (hβ : 0 < β) (n : ℕ) : gridEvent ξ u n ⊆
      {ω | ∃ k, Real.exp (β * u) ≤ Real.exp (β * ξ (dyadicTime n k) ω)} := by
  rintro ω ⟨k, hk⟩
  exact ⟨k, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk.le hβ.le)⟩

private theorem gridEvent_ae_eq {ξ : ℝ≥0 → Ω → ℝ} {u : ℝ}
    (hright : ∀ᵐ ω ∂μ, IsRightContinuous fun t => ξ t ω) :
    {ω | ∃ t, u < ξ t ω} =ᵐ[μ] ⋃ n, gridEvent ξ u n := by
  filter_upwards [hright] with ω hω
  apply propext
  constructor
  · rintro ⟨t, ht⟩
    have hev : ∀ᶠ s in nhdsWithin t (Ioi t), u < ξ s ω :=
      (hω t).eventually (Ioi_mem_nhds ht)
    obtain ⟨r, htr, hr⟩ := (nhdsGT_basis t).mem_iff.mp hev
    obtain ⟨n, k, htk, hkr⟩ := exists_dyadicTime_between htr
    refine Set.mem_iUnion.mpr ⟨n, k, ?_⟩
    exact hr ⟨htk, hkr⟩
  · intro hω'
    obtain ⟨n, k, hk⟩ := Set.mem_iUnion.mp hω'
    exact ⟨dyadicTime n k, hk⟩


/-- **Crossing tail from an exponential supermartingale ([BertoinKortchemski2016], Lemma 4.5).**
Let `ξ` be a real process indexed by `ℝ≥0` with `ξ 0 = 0` and right-continuous paths a.s.
If `0 ≤ β` and `exp (β ξ)` is a supermartingale under a probability measure, then for every
real `u`, `P(∃ t, u < ξ t) ≤ exp (-(β u))`. For `β = 0`, the bound is `1` and applies to
the outer measure even when `ξ` is nonadapted and the crossing event is nonmeasurable.
For `β > 0` and `u < 0` the bound exceeds `1`. -/
theorem measureReal_exists_lt_le_exp [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 m0}
    {ξ : ℝ≥0 → Ω → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hξ : Supermartingale (fun t ω => Real.exp (β * ξ t ω)) ℱ μ)
    (hξ0 : ∀ᵐ ω ∂μ, ξ 0 ω = 0)
    (hright : ∀ᵐ ω ∂μ, IsRightContinuous fun t => ξ t ω)
    (u : ℝ) :
    μ.real {ω | ∃ t, u < ξ t ω} ≤ Real.exp (-(β * u)) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · rw [zero_mul, neg_zero, Real.exp_zero]
    exact measureReal_le_one
  have hinit (n : ℕ) : (∫ ω, Real.exp (β * ξ (dyadicTime n 0) ω) ∂μ) = 1 := by
    calc
      _ = ∫ _ω, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hξ0] with ω hω
        simp [dyadicTime_zero, hω]
      _ = 1 := by simp
  have hbound (n : ℕ) : Real.exp (β * u) * μ.real (gridEvent ξ u n) ≤ 1 := by
    have hmax := mul_measureReal_exists_le_le_integral (supermartingale_dyadic hξ n)
      (fun k ω => (Real.exp_pos (β * ξ (dyadicTime n k) ω)).le) (Real.exp (β * u))
    rw [hinit n] at hmax
    calc
      _ ≤ Real.exp (β * u) * μ.real
          {ω | ∃ k, Real.exp (β * u) ≤ Real.exp (β * ξ (dyadicTime n k) ω)} :=
        mul_le_mul_of_nonneg_left (measureReal_mono (gridEvent_subset_maximal hβ n))
          (Real.exp_pos _).le
      _ ≤ 1 := hmax
  have hlim : Filter.Tendsto (fun n => μ.real (gridEvent ξ u n)) Filter.atTop
      (nhds (μ.real (⋃ n, gridEvent ξ u n))) := by
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (gridEvent_monotone ξ u))
  have hglobal : Real.exp (β * u) * μ.real (⋃ n, gridEvent ξ u n) ≤ 1 := by
    apply le_of_tendsto (tendsto_const_nhds.mul hlim)
    exact Filter.Eventually.of_forall hbound
  have hprob : μ.real {ω | ∃ t, u < ξ t ω} ≤ 1 / Real.exp (β * u) := by
    rw [measureReal_congr (gridEvent_ae_eq hright)]
    exact (le_div_iff₀ (Real.exp_pos _)).2 (by simpa [mul_comm] using hglobal)
  calc
    _ ≤ 1 / Real.exp (β * u) := hprob
    _ = Real.exp (-(β * u)) := by rw [one_div, ← Real.exp_neg]


/-- **Crossing tail in the post-cap form ([BertoinKortchemski2016], TeX line 615).**
Under the hypotheses of `measureReal_exists_lt_le_exp`, for every `η > 0`,
`P(∃ t, η⁻¹ < exp (ξ t)) ≤ η ^ β`. The threshold is `u = -log η`.
The source applies this to `ξ (t₀ + ·) - ξ t₀` with the filtration shifted by `t₀`.
For `β = 0`, the bound is `1` and applies to the outer measure even if the event is nonmeasurable.
-/
theorem measureReal_exists_inv_lt_exp_le_rpow [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 m0}
    {ξ : ℝ≥0 → Ω → ℝ} {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 < η)
    (hξ : Supermartingale (fun t ω => Real.exp (β * ξ t ω)) ℱ μ)
    (hξ0 : ∀ᵐ ω ∂μ, ξ 0 ω = 0)
    (hright : ∀ᵐ ω ∂μ, IsRightContinuous fun t => ξ t ω) :
    μ.real {ω | ∃ t, η⁻¹ < Real.exp (ξ t ω)} ≤ η ^ β := by
  have h := measureReal_exists_lt_le_exp hβ hξ hξ0 hright (-Real.log η)
  have heq : {ω | ∃ t, η⁻¹ < Real.exp (ξ t ω)} =
      {ω | ∃ t, -Real.log η < ξ t ω} := by
    ext ω
    apply exists_congr
    intro t
    rw [← Real.log_inv η, Real.log_lt_iff_lt_exp (inv_pos.mpr hη)]
  rw [heq]
  calc
    _ ≤ Real.exp (-(β * -Real.log η)) := h
    _ = Real.exp (Real.log η * β) := by congr 1; ring
    _ = (Real.exp (Real.log η)) ^ β := Real.exp_mul _ _
    _ = η ^ β := by rw [Real.exp_log hη]

end BGW.Probability.TimeChange
