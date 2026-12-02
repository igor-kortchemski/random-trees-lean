/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkDenominator
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkFCLT
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.SupportLattice
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.BridgeLattice

import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.StableTrees.LeafConditioning.Coding.Norming

/-!
# Arbitrary-mark exact and limiting stopped-path densities

This module proves the moving signed-residue limit and the projected-prefix density limit.
It derives the exact stopped-path and clocked-path density formulas and identifies the conditioned
clocked-prefix law as an explicitly reweighted pushforward.
-/

/-
Proofs adapted from the formalization accompanying [Kortchemski2012], Lemmas 6.10--6.11.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.DiscreteForest
open BGW.StableTrees.LeafConditioning BGW.StableTrees.LeafConditioning.GeneralA
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
open BGW.StableTrees.LeafConditioning.GeneralA.Regroup
open BGW.Probability BGW.Probability.RandomWalk
open scoped ENNReal NNReal Topology

noncomputable section
attribute [local instance] Classical.propDecidable

open BGW.StableTrees.LeafConditioning.LeafLimitsGeneral

/-- On the permitted moving signed residue, scaled stopped masses converge to the stable density.
-/
theorem tendsto_scaled_chi {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} (hc : IsCritical μ)
    (hDA : ∃ a, StableDomain μ θ a) (hA : μ.toMeasure A ≠ 0)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) {j : ℕ → ℤ} {x : ℝ}
    (hx : Tendsto (fun k => (j k : ℝ) /
      markScale μ A θ (q k)) atTop (𝓝 x))
    (hres : ∀ᶠ k in atTop, (arithFactor μ A : ℤ) ∣ (q k : ℤ) - 1 - j k) :
    Tendsto (fun k => markScale μ A θ (q k) *
      (chiA μ A (q k) (j k)).toReal) atTop
      (𝓝 ((arithFactor μ A : ℝ) * Scalar.stableDensity θ (-x))) := by
  obtain ⟨a, ha⟩ := hDA
  have hd := (((Scalar.continuous_stableDensity ha.alpha_mem).tendsto (-x)).comp hx.neg).const_mul
    (arithFactor μ A : ℝ)
  have he : Tendsto (fun k => markScale μ A θ (q k) * (chiA μ A (q k) (j k)).toReal -
      (arithFactor μ A : ℝ) * Scalar.stableDensity θ
        (-((j k : ℝ) / markScale μ A θ (q k)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := chiA_local_signed hc ⟨a, ha⟩ hA (half_pos hε)
    filter_upwards [hqtop.eventually_ge_atTop N, hres] with k hk hr
    rw [Real.dist_eq, sub_zero]
    have hh := hN (q k) hk (j k)
    rw [ite_eq_left hr] at hh
    exact hh.trans_lt (half_lt_self hε)
  simpa only [Function.comp_def, zero_add, sub_add_cancel] using he.add hd

/-- The projected remaining-bridge density at a fixed prefix endpoint, with residue target
`n - ⌊a*n⌋ - 1` and totalized extended-nonnegative-real division. Zero mark mass makes the
norming index zero and therefore selects `B 0`; `a ≥ 1` leaves zero remaining marks. A nonzero
numerator over a zero denominator is `⊤`. Without its standing hypotheses, `arithFactor` is an
`sSup` junk value. Probabilistic use requires `0 < a < 1`, a positive admissible count,
criticality, nondegeneracy, and a nonzero selected normalizer. -/
def clockPrefixDensity (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (f : Skorokhod.D a ℝ) : ℝ≥0∞ :=
  chiA μ A (n - ⌊a * n⌋₊) (LeafLimitsGeneral.Residue.project (arithFactor μ A)
    (((n - ⌊a * n⌋₊ : ℕ) : ℤ) - 1)
      (round (f ⟨a, ha.le, le_rfl⟩ * B ⌊(n : ℝ) / (μ.toMeasure A).toReal⌋₊))) /
    chiA μ A n 0

/-- Marking exactly the leaves recovers the existing leaf clock-prefix density. -/
theorem clockPrefixDensity_singleton_zero (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (f : Skorokhod.D a ℝ) :
    clockPrefixDensity μ {0} B n ha f =
      LeafLimitsGeneral.BridgeLattice.clockPrefixDensity μ B n ha f := by
  simp only [clockPrefixDensity, LeafLimitsGeneral.BridgeLattice.clockPrefixDensity,
    chiA_singleton_zero, PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)]

/-- The projected prefix density is measurable in the Skorokhod path. -/
theorem measurable_clockPrefixDensity (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) : Measurable (clockPrefixDensity μ A B n ha) := by
  exact ((measurable_of_countable (fun j : ℤ => chiA μ A (n - ⌊a * n⌋₊) j)).comp
    ((measurable_of_countable (Residue.project (arithFactor μ A)
      (((n - ⌊a * n⌋₊ : ℕ) : ℤ) - 1))).comp
        (BGW.Probability.measurable_round.comp
          ((Skorokhod.measurable_eval _).mul_const _)))).div_const _

/-- Along admissible counts, projected prefix densities converge to the stable bridge-prefix
weight, without any aperiodicity assumption. -/
theorem tendsto_clockPrefixDensity {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {f : ℕ → Skorokhod.D a ℝ} {g : Skorokhod.D a ℝ} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun k => clockPrefixDensity μ A B (q k) ha (f k)) atTop
      (𝓝 (ENNReal.ofReal (bridgePrefixWeight θ a ha.le g))) := by
  have hA := measure_ne_zero_of_sequence hc hne hqtop hq
  have hp : 0 < (μ.toMeasure A).toReal := ENNReal.toReal_pos hA (measure_ne_top _ _)
  obtain ⟨hDA, hBB⟩ := Coding.Norming.stableDomain_of_isRealStableAttracted hc hne hB
  have hcan := Coding.Norming.isRealStableAttracted_norming hc hne hDA
  let N := LeafLimits.Bridge.leafNormIndex (μ.toMeasure A).toReal
  let r : ℕ → ℕ := fun k => q k - ⌊a * q k⌋₊
  let j0 : ℕ → ℤ := fun k => round ((f k) ⟨a, ha.le, le_rfl⟩ * B (N (q k)))
  let j : ℕ → ℤ := fun k => Residue.project (arithFactor μ A) ((r k : ℤ) - 1) (j0 k)
  let d := (1 - a)^(1 / θ)
  have hd : 0 < d := Real.rpow_pos_of_pos (sub_pos.mpr ha1) _
  have hNtop := (LeafLimits.Bridge.tendsto_leafNormIndex hp).comp hqtop
  have hrTop : Tendsto r atTop atTop :=
    (LeafLimits.Bridge.tendsto_remaining_mark ha.le ha1).comp hqtop
  have hNrTop := (LeafLimits.Bridge.tendsto_leafNormIndex hp).comp hrTop
  have hAr : Tendsto (fun k => markScale μ A θ (r k) /
      markScale μ A θ (q k)) atTop (𝓝 d) :=
    (hcan.tendsto_norming_ratio (sub_pos.mpr ha1) (LeafLimits.Bridge.tendsto_leafNormIndex hp)
      (LeafLimits.Bridge.leafNormIndex_remaining_ratio hp ha.le ha1)).comp hqtop
  have he :=
    ((Skorokhod.lipschitzWith_one_eval_right (E := ℝ) ha.le).continuous.tendsto g).comp hf
  have hjB := BGW.Probability.round_normalized_tendsto he (hB.tendsto_norming_atTop.comp hNtop)
  have hj0A : Tendsto (fun k => (j0 k : ℝ) / markScale μ A θ (q k))
      atTop (𝓝 (g ⟨a, ha.le, le_rfl⟩)) := by
    have ht := hjB.mul (hBB.comp hNtop)
    simp only [mul_one] at ht
    apply ht.congr'
    filter_upwards [hNtop.eventually hB.pos] with k hk
    simp only [Function.comp_def, LeafLimits.Bridge.leafNormIndex] at hk
    simp only [j0, N, LeafLimits.Bridge.leafNormIndex, Function.comp_def, markScale]
    field_simp [hk.ne']
  have hjA : Tendsto (fun k => (j k : ℝ) / markScale μ A θ (q k))
      atTop (𝓝 (g ⟨a, ha.le, le_rfl⟩)) :=
    Residue.project_normalized_tendsto (GeneralA.Arithmetic.arithFactor_pos hc hne A)
      ((markScale_atTop hc hne hDA hA).comp hqtop) hj0A
  have hjAr : Tendsto (fun k => (j k : ℝ) / markScale μ A θ (r k))
      atTop (𝓝 (g ⟨a, ha.le, le_rfl⟩ / d)) := by
    apply (hjA.div hAr hd.ne').congr'
    filter_upwards [hNtop.eventually hcan.pos] with k hk
    change (j k : ℝ) / markScale μ A θ (q k) /
      (markScale μ A θ (r k) / markScale μ A θ (q k)) = _
    field_simp [show markScale μ A θ (q k) ≠ 0 from (by
      simpa only [Function.comp_def, LeafLimits.Bridge.leafNormIndex, markScale] using hk.ne')]
  have hnum := tendsto_scaled_chi hc hDA hA hrTop hjAr
    (Eventually.of_forall fun k => Residue.project_dvd _ _ _)
  have hp0 : 0 < Scalar.stableDensity θ 0 := Scalar.stableDensity_zero_pos hB.index_mem
  let span : ℝ := arithFactor μ A
  have hspan : 0 < span := by
    dsimp [span]
    exact_mod_cast GeneralA.Arithmetic.arithFactor_pos hc hne A
  have hspan0 : span * Scalar.stableDensity θ 0 ≠ 0 := (mul_pos hspan hp0).ne'
  have hden := chi_zero_asymp hc hDA hqtop hq
  have hreal : Tendsto (fun k => (chiA μ A (r k) (j k)).toReal / (chiA μ A (q k) 0).toReal)
      atTop (𝓝 ((1 / d) * (Scalar.stableDensity θ (-(g ⟨a, ha.le, le_rfl⟩ / d)) /
        Scalar.stableDensity θ 0))) := by
    have ht := hAr.inv₀ hd.ne' |>.mul (hnum.div hden hspan0)
    have hcanc : ((arithFactor μ A : ℝ) *
        Scalar.stableDensity θ (-(g ⟨a, ha.le, le_rfl⟩ / d))) /
        ((arithFactor μ A : ℝ) * Scalar.stableDensity θ 0) =
        Scalar.stableDensity θ (-(g ⟨a, ha.le, le_rfl⟩ / d)) / Scalar.stableDensity θ 0 :=
      mul_div_mul_left _ _ hspan.ne'
    rw [hcanc] at ht
    simp only [inv_eq_one_div] at ht
    apply ht.congr'
    filter_upwards [hNtop.eventually hcan.pos, hNrTop.eventually hcan.pos,
      hden.eventually_ne hspan0] with k hk hrk hχk
    have hQ : markScale μ A θ (q k) ≠ 0 := by
      simpa only [Function.comp_def, LeafLimits.Bridge.leafNormIndex, markScale] using hk.ne'
    have hR : markScale μ A θ (r k) ≠ 0 := by
      simpa only [Function.comp_def, LeafLimits.Bridge.leafNormIndex, markScale] using hrk.ne'
    have hχ0 := (mul_ne_zero_iff.mp hχk).2
    simp only [Pi.div_apply]
    field_simp [hQ, hR, hχ0]
  have hident : (1 / d) * (Scalar.stableDensity θ (-(g ⟨a, ha.le, le_rfl⟩ / d)) /
      Scalar.stableDensity θ 0) = bridgePrefixWeight θ a ha.le g := by
    have hpow : (1 - a)^(-1 / θ) = 1 / d := by
      rw [show -1 / θ = -(1 / θ) by ring, Real.rpow_neg (sub_pos.mpr ha1).le]
      simp only [one_div, d]
    simp only [bridgePrefixWeight, stableDensityAt, hpow]
    have harg : -(g ⟨a, ha.le, le_rfl⟩ / d) = (1 / d) * -g ⟨a, ha.le, le_rfl⟩ := by ring
    rw [harg]
    ring
  rw [hident] at hreal
  apply (ENNReal.tendsto_ofReal hreal).congr'
  filter_upwards [hqtop.eventually_ge_atTop 1] with k hk
  have hχ : chiA μ A (q k) 0 ≠ 0 := by
    change iidWalk μ (aStopEvent A (q k) (-1-0)) ≠ 0
    simpa only [sub_zero, aStopEvent, bridgeAtAMark] using
      (bridgeAtAMark_ne_zero_iff μ A hk).mpr (hq k)
  have hfin : chiA μ A (r k) (j k) / chiA μ A (q k) 0 ≠ ⊤ :=
    ENNReal.div_ne_top (measure_ne_top _ _) hχ
  rw [← ENNReal.toReal_div, ENNReal.ofReal_toReal hfin]
  rfl

/-- The extended clock's natural value is the existing arbitrary-mark first-hit time. -/
theorem timeE_toNat (A : Set ℕ) (ω : ℕ → ℕ) (n : ℕ) :
    (timeE A ω n).toNat = aMarkTime A n ω := by
  unfold timeE aMarkTime markTime walkLeafTime
  rfl

/-- The stopped-path density formula transported to the packaged marked bridge. -/
theorem lintegral_bridge_stopPath (A : Set ℕ) {μ : PMF ℕ} (h0 : μ.toMeasure A ≠ 0)
    {n k : ℕ} (hadm : ZetaAAdmissible μ A n) (hkn : k < n)
    (f : List ℤ → ℝ≥0∞) :
    ∫⁻ ω, f (stopPath A ω k) ∂(aBridgeLaw μ A n).toMeasure =
      ∫⁻ ω, f (stopPath A ω k) *
        (chiA μ A (n - k) (stopPos A ω k) / chiA μ A n 0) ∂iidWalk μ := by
  have hn : 1 ≤ n := by omega
  rw [coe_aBridgeLaw hn hadm]
  have he : bridgeAtAMark A n = stopEvent A n (-1) := by
    rw [stopEvent_eq]
    rfl
  rw [he]
  exact lintegral_cond_stopEvent_eq_mul_chiA_div A h0 hkn
    ((bridgeAtAMark_ne_zero_iff μ A hn).mpr hadm) f

private theorem stopPath_getD (A : Set ℕ) (ω : ℕ → ℕ) (k i : ℕ)
    (hi : i ≤ aMarkTime A k ω) :
    (stopPath A ω k).getD i 0 = walkSum ω i := by
  unfold stopPath
  rw [timeE_toNat]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show i < aMarkTime A k ω + 1 by exact Nat.lt_succ_of_le hi)]
  rfl

private theorem clockPath_apply_stopPath (A : Set ℕ) (p : ℝ) (B : ℕ → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a)
    (ω : ℕ → ℕ) (t : Set.Icc (0 : ℝ) a) :
    aClockPath A p B n ha ω t =
      (((stopPath A ω ⌊a * n⌋₊).getD
        ⌊(aClock A ω (a * n) : ℝ) * min (1 / a * (t : ℝ)) 1⌋₊ 0 : ℤ) : ℝ) /
          B ⌊(n : ℝ) / p⌋₊ := by
  change 1 * (BGW.Probability.RealWalk.partialSum (walkIncr ω) _ / _) = _
  rw [one_mul, LeafLimits.Bridge.partialSum_walkIncr, stopPath_getD A]
  simp only [aClock]
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (min_le_right _ _)

private theorem clockPath_eq_of_stopPath_eq (A : Set ℕ) (p : ℝ) (B : ℕ → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) {ω ω' : ℕ → ℕ}
    (h : stopPath A ω ⌊a * n⌋₊ = stopPath A ω' ⌊a * n⌋₊) :
    aClockPath A p B n ha ω = aClockPath A p B n ha ω' := by
  have hl := congrArg List.length h
  simp only [stopPath, timeE_toNat, List.length_map, List.length_range] at hl
  have hm : aClock A ω (a * n) = aClock A ω' (a * n) := Nat.add_right_cancel hl
  apply Skorokhod.ext
  intro t
  rw [clockPath_apply_stopPath A, clockPath_apply_stopPath A, h, hm]

private theorem exists_clockPath_eq_comp_stopPath (A : Set ℕ) (p : ℝ) (B : ℕ → ℝ)
    (n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∃ F : List ℤ → Skorokhod.D a ℝ, ∀ ω,
      F (stopPath A ω ⌊a * n⌋₊) = aClockPath A p B n ha ω := by
  classical
  let F : List ℤ → Skorokhod.D a ℝ := fun z =>
    if hz : ∃ ω, stopPath A ω ⌊a * n⌋₊ = z then
      aClockPath A p B n ha (Classical.choose hz)
    else aClockPath A p B n ha (fun _ => 0)
  refine ⟨F, fun ω => ?_⟩
  dsimp only [F]
  rw [dite_eq_left (show ∃ ω', stopPath A ω' ⌊a * n⌋₊ = stopPath A ω ⌊a * n⌋₊ from
    ⟨ω, rfl⟩)]
  exact clockPath_eq_of_stopPath_eq A p B n ha (Classical.choose_spec
    (show ∃ ω', stopPath A ω' ⌊a * n⌋₊ = stopPath A ω ⌊a * n⌋₊ from ⟨ω, rfl⟩))

/-- The same exact density formula applies to nonnegative functionals of the clocked prefix.
-/
theorem lintegral_bridge_clockPath (A : Set ℕ) {μ : PMF ℕ} (h0 : μ.toMeasure A ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (hadm : ZetaAAdmissible μ A n) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (p : ℝ) (B : ℕ → ℝ)
    (g : Skorokhod.D a ℝ → ℝ≥0∞) :
    ∫⁻ ω, g (aClockPath A p B n ha ω) ∂(aBridgeLaw μ A n).toMeasure =
      ∫⁻ ω, g (aClockPath A p B n ha ω) *
        (chiA μ A (n - ⌊a * n⌋₊) (stopPos A ω ⌊a * n⌋₊) /
          chiA μ A n 0) ∂iidWalk μ := by
  obtain ⟨F, hF⟩ := exists_clockPath_eq_comp_stopPath A p B n ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : ⌊a * n⌋₊ < n := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
  simpa only [Function.comp_def, hF] using lintegral_bridge_stopPath A h0 hadm hkn (g ∘ F)

/-- The terminal clocked-path value is the normalized stopped position. -/
theorem aClockPath_end (A : Set ℕ) (p : ℝ) (B : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (ω : ℕ → ℕ) :
    aClockPath A p B n ha ω ⟨a, ha.le, le_rfl⟩ =
      (stopPos A ω ⌊a * n⌋₊ : ℝ) / B ⌊(n : ℝ) / p⌋₊ := by
  change 1 * (BGW.Probability.RealWalk.partialSum (walkIncr ω)
    ⌊(aClock A ω (a * n) : ℝ) * min (1 / a * a) 1⌋₊ / _) = _
  rw [one_div_mul_cancel ha.ne', min_self, mul_one, Nat.floor_natCast,
    LeafLimits.Bridge.partialSum_walkIncr, one_mul]
  simp only [stopPos, aClock, timeE_toNat]

private theorem walkSum_dvd {μ : PMF ℕ} {A : Set ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (ω : ℕ → ℕ) (hs : ∀ i, μ (ω i) ≠ 0) (m : ℕ) :
    (arithFactor μ A : ℤ) ∣ walkSum ω m + walkACount A ω m := by
  induction m with
  | zero => simp [walkSum, walkACount]
  | succ m ih =>
    have hw : walkSum ω (m+1) = walkSum ω m + ((ω m : ℤ)-1) := by
      simp only [walkSum, Finset.sum_range_succ]
    rw [hw, walkACount_succ]
    by_cases hz : ω m ∈ A
    · have hd : (arithFactor μ A : ℤ) ∣ (ω m : ℤ) :=
        GeneralA.Arithmetic.arithFactor_dvd hc hne ⟨ω m, hs m, Or.inl ⟨hz, rfl⟩⟩
      convert dvd_add ih hd using 1
      simp only [ite_eq_left hz, Nat.cast_add, Nat.cast_one]
      ring
    · have hd : (arithFactor μ A : ℤ) ∣ (ω m : ℤ)-1 :=
        GeneralA.Arithmetic.arithFactor_dvd hc hne ⟨ω m, hs m, Or.inr ⟨hz, rfl⟩⟩
      convert dvd_add ih hd using 1
      simp only [ite_eq_right hz, add_zero]
      ring

/-- Almost surely, the projected density agrees with the actual remaining stopped-mass ratio.
When both stopped masses vanish, this includes the convention `0 / 0 = 0`. -/
theorem clockPrefixDensity_clockPath {μ : PMF ℕ} {A : Set ℕ} {B : ℕ → ℝ} {n : ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hadm : ZetaAAdmissible μ A n) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hB : B ⌊(n : ℝ) / (μ.toMeasure A).toReal⌋₊ ≠ 0) :
    ∀ᵐ ω ∂iidWalk μ,
      clockPrefixDensity μ A B n ha (aClockPath A (μ.toMeasure A).toReal B n ha ω) =
        chiA μ A (n - ⌊a * n⌋₊) (stopPos A ω ⌊a * n⌋₊) / chiA μ A n 0 := by
  have hhit : ∀ᵐ ω ∂iidWalk μ, ∃ m, IsAMarkTime A ⌊a * n⌋₊ ω m := by
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, mul_zero, Nat.floor_zero]
      exact Eventually.of_forall fun ω => ⟨0, by simp [IsAMarkTime, walkACount]⟩
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hA := measure_ne_zero_of_admissible hc hne hn1 hadm
      filter_upwards [ae_exists_aMarkTime μ A hA] with ω hω
      exact hω ⌊a * n⌋₊
  filter_upwards [SupportLattice.ae_iid_supported μ, hhit] with ω hs hm
  let k := ⌊a * n⌋₊
  obtain ⟨m, hm⟩ := hm
  have hstop : stopPos A ω k = walkSum ω m := by
    unfold stopPos
    rw [timeE_toNat, aMarkTime_eq hm]
  have hd := walkSum_dvd (A := A) hc hne ω hs m
  rw [hm.1] at hd
  have hk : k ≤ n := LeafLimits.Bridge.floor_mark_le ha1 n
  have hres : (arithFactor μ A : ℤ) ∣ ((n - k : ℕ) : ℤ) - 1 - stopPos A ω k := by
    rw [Nat.cast_sub hk, hstop]
    convert dvd_sub (admissible_dvd hc hne hadm) hd using 1
    ring
  unfold clockPrefixDensity
  rw [aClockPath_end A, div_mul_cancel₀ _ hB, round_intCast,
    Residue.project_eq_self hres]

/-- The conditioned clocked-prefix law is exactly the FCLT law reweighted by the projected
prefix density. -/
theorem map_clockPath_eq_withDensity {μ : PMF ℕ} {A : Set ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) (hadm : ZetaAAdmissible μ A n) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (B : ℕ → ℝ)
    (hB : B ⌊(n : ℝ) / (μ.toMeasure A).toReal⌋₊ ≠ 0) :
    ((aBridgeLaw μ A n).map
      (aClockPath A (μ.toMeasure A).toReal B n ha)).toMeasure =
      ((walkLawPM μ).map
        (aClockPath A (μ.toMeasure A).toReal B n ha)).toMeasure.withDensity
          (clockPrefixDensity μ A B n ha) := by
  have hA := measure_ne_zero_of_admissible hc hne hn hadm
  ext s hs
  have hX := measurable_aClockPath A (μ.toMeasure A).toReal B n ha
  rw [ProbabilityMeasure.toMeasure_map,
    ← lintegral_indicator_one hs,
    lintegral_map
      ((measurable_one : Measurable (1 : Skorokhod.D a ℝ → ℝ≥0∞)).indicator hs) hX,
    lintegral_bridge_clockPath A hA hn hadm ha ha1,
    withDensity_apply _ hs, ← lintegral_indicator hs, ProbabilityMeasure.toMeasure_map,
    lintegral_map ((measurable_clockPrefixDensity μ A B n ha).indicator hs) hX]
  apply lintegral_congr_ae
  filter_upwards [clockPrefixDensity_clockPath hc hne hadm ha ha1 hB] with ω hωeq
  rw [← hωeq]
  by_cases hω : aClockPath A (μ.toMeasure A).toReal B n ha ω ∈ s <;>
    simp [hω]

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
