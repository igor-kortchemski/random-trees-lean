/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkPrefix

import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMoving
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Stopped-density estimate for the final marked entry

A uniform remaining-mass bound after the first mark and exact prefix density make the normalized
last marked entry negligible.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkMainAuxLastMark

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.GeneralA
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
open BGW.StableTrees.LeafConditioning.LeafLimits
open BGW.StableTrees.LeafConditioning.LeafLimits.Bridge
open scoped ENNReal NNReal Topology

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem eventually_natCast_sub_one_div (q : ℕ → ℕ) (hqtop : Tendsto q atTop atTop) :
    Tendsto (fun k => ((q k - 1 : ℕ) : ℝ) / q k) atTop (𝓝 1) := by
  have hcast : Tendsto (fun k => (q k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hqtop
  have hzero : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  have he : ∀ᶠ k in atTop, 1 - (1 : ℝ) / q k = ((q k - 1 : ℕ) : ℝ) / q k := by
    filter_upwards [hqtop.eventually_ge_atTop 1] with k hk
    rw [Nat.cast_sub hk]
    have hq : (q k : ℝ) ≠ 0 := by exact_mod_cast (show q k ≠ 0 by omega)
    field_simp
    norm_num
  simpa only [sub_zero] using ht.congr' he

private theorem markScale_ratio_sub_one {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ}
    (hc : IsCritical μ) (hDA : ∃ a, StableDomain μ θ a) (hA : μ.toMeasure A ≠ 0)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) :
    Tendsto (fun k => markScale μ A θ (q k - 1) / markScale μ A θ (q k))
      atTop (𝓝 1) := by
  have hu : Tendsto (fun k => ((q k - 1 : ℕ) : ℝ) / q k) atTop (𝓝 1) :=
    eventually_natCast_sub_one_div q hqtop
  simpa only [Real.one_rpow] using markScale_ratio hc hDA hA hqtop zero_lt_one hu

private theorem scaled_chiA_uniform_le {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ}
    (hc : IsCritical μ) (hDA : ∃ a, StableDomain μ θ a) (hA : μ.toMeasure A ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℤ,
      markScale μ A θ n * (chiA μ A n j).toReal ≤ C := by
  obtain ⟨M, hM0, hM⟩ := Scalar.exists_stableDensity_le (α := θ)
  obtain ⟨N, hN⟩ := chiA_local_signed hc hDA hA one_pos
  refine ⟨1 + (arithFactor μ A : ℝ) * M, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro j
  let d := if (arithFactor μ A : ℤ) ∣ (n : ℤ) - 1 - j then
    (arithFactor μ A : ℝ) *
      Scalar.stableDensity θ (-((j : ℝ) / markScale μ A θ n)) else 0
  have hd : |d| ≤ (arithFactor μ A : ℝ) * M := by
    dsimp only [d]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (arithFactor μ A : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hM _
    · simpa only [abs_zero] using (by positivity : (0 : ℝ) ≤ (arithFactor μ A : ℝ) * M)
  have hh := hN n hn j
  change |markScale μ A θ n * (chiA μ A n j).toReal - d| ≤ 1 at hh
  calc markScale μ A θ n * (chiA μ A n j).toReal
      ≤ |markScale μ A θ n * (chiA μ A n j).toReal - d| + |d| := by
        calc _ = (markScale μ A θ n * (chiA μ A n j).toReal - d) + d := by ring
          _ ≤ _ := add_le_add (le_abs_self _) (le_abs_self _)
          _ = _ := by ring
    _ ≤ 1 + (arithFactor μ A : ℝ) * M := add_le_add hh hd

/-- The exact one-mark remaining-mass density is eventually uniformly bounded. -/
private theorem eventually_chiA_ratio_sub_one_le {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hDA : ∃ a, StableDomain μ θ a)
    (hA : μ.toMeasure A ≠ 0) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ j : ℤ,
      chiA μ A (q k - 1) j / chiA μ A (q k) 0 ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC0, hC⟩ := scaled_chiA_uniform_le hc hDA hA
  let d := (arithFactor μ A : ℝ) * Scalar.stableDensity θ 0
  have hd : 0 < d := mul_pos (by exact_mod_cast GeneralA.Arithmetic.arithFactor_pos hc hne A)
    (Scalar.stableDensity_zero_pos hDA.choose_spec.alpha_mem)
  have hden := chi_zero_asymp hc hDA hqtop hq
  have hden' : Tendsto (fun k => markScale μ A θ (q k) *
      (chiA μ A (q k) 0).toReal) atTop (𝓝 d) := hden
  have hdenlow := hden'.eventually (Ioi_mem_nhds (show d / 2 < d by linarith))
  have hscalepos := ((markScale_atTop hc hne hDA hA).comp hqtop).eventually
    (eventually_gt_atTop 0)
  have hutop : Tendsto (fun k => q k - 1) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [hqtop.eventually_ge_atTop (N + 1)] with k hk
    omega
  have hscale2 := (markScale_ratio_sub_one hc hDA hA hqtop).eventually
    (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  have hCq : ∀ᶠ k in atTop, ∀ j : ℤ,
      markScale μ A θ (q k - 1) * (chiA μ A (q k - 1) j).toReal ≤ C :=
    hutop.eventually hC
  refine ⟨4 * C / d, by positivity, ?_⟩
  filter_upwards [hCq, hdenlow, hscale2, hscalepos,
    hqtop.eventually_ge_atTop 1] with k hnum hlow hs2 hs hq1
  intro j
  let a := (chiA μ A (q k - 1) j).toReal
  let b := (chiA μ A (q k) 0).toReal
  let r := markScale μ A θ (q k - 1)
  let s := markScale μ A θ (q k)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hnum' : r * a ≤ C := hnum j
  have hlow' : d / 2 < s * b := hlow
  have hs0 : 0 < s := hs
  have hbpos : 0 < b := by
    by_contra hb0
    have hbz : b = 0 := le_antisymm (le_of_not_gt hb0) hb
    rw [hbz, mul_zero] at hlow'
    linarith
  have hrs : (1 / 2 : ℝ) * s ≤ r := (le_div_iff₀ hs0).1 hs2.le
  have hnum2 : s * a ≤ 2 * C := by
    calc s * a = 2 * (((1 / 2 : ℝ) * s) * a) := by ring
      _ ≤ 2 * (r * a) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrs ha) (by norm_num)
      _ ≤ 2 * C := mul_le_mul_of_nonneg_left hnum' (by norm_num)
  have hreal : a / b ≤ 4 * C / d := by
    calc a / b = (s * a) / (s * b) := by
          field_simp [hs0.ne']
      _ ≤ (2 * C) / (d / 2) :=
        div_le_div₀ (by positivity) hnum2 (by positivity) hlow'.le
      _ = 4 * C / d := by
        field_simp [hd.ne']; ring
  have hχ : chiA μ A (q k) 0 ≠ 0 := by
    change iidWalk μ (aStopEvent A (q k) (-1 - 0)) ≠ 0
    simpa only [sub_zero, aStopEvent, bridgeAtAMark] using
      (bridgeAtAMark_ne_zero_iff μ A hq1).mpr (hq k)
  apply (ENNReal.le_ofReal_iff_toReal_le
    (ENNReal.div_ne_top (measure_ne_top _ _) hχ) (by positivity)).2
  rw [ENNReal.toReal_div]
  change a / b ≤ 4 * C / d
  exact hreal

/-- Offspring value at the final edge of a nonempty stopped position path. -/
private def stoppedFirstValue (x : List ℤ) : ℤ :=
  if 2 ≤ x.length then x.getD (x.length - 1) 0 - x.getD (x.length - 2) 0 + 1 else 0

private theorem stoppedFirstValue_stopPath {A : Set ℕ} {ω : ℕ → ℕ} {T : ℕ}
    (hT : IsAMarkTime A 1 ω T) :
    (stoppedFirstValue (stopPath A ω 1) : ℝ) = (ω (T - 1) : ℝ) := by
  have hT1 : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with rfl | h
    · simp [IsAMarkTime, walkACount] at hT
    · exact h
  have hsum : walkSum ω T = walkSum ω (T - 1) + ((ω (T - 1) : ℤ) - 1) := by
    conv_lhs => rw [show T = T - 1 + 1 by omega]
    unfold walkSum
    rw [Finset.sum_range_succ]
  unfold stopPath stoppedFirstValue
  rw [timeE_toNat, aMarkTime_eq hT]
  simp only [List.length_map, List.length_range,
    ite_eq_left (show 2 ≤ T + 1 by omega)]
  have hg (i : ℕ) (hi : i < T + 1) :
      (List.map (walkSum ω) (List.range (T + 1))).getD i 0 = walkSum ω i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp
  rw [show T + 1 - 1 = T by omega, hg T (by omega),
    show T + 1 - 2 = T - 1 by omega, hg (T - 1) (by omega), hsum]
  push_cast
  ring

private theorem stoppedFirstValue_stopPath_clock {A : Set ℕ} {ω : ℕ → ℕ} {T : ℕ}
    (hT : IsAMarkTime A 1 ω T) :
    (stoppedFirstValue (stopPath A ω 1) : ℝ) = (ω (aMarkTime A 1 ω - 1) : ℝ) := by
  rw [stoppedFirstValue_stopPath hT, aMarkTime_eq hT]

private def firstPathLarge (ε : ℝ) (j : ℕ) : Set (List ℤ) :=
  {x | ε * (j : ℝ) < (stoppedFirstValue x : ℝ)}

private theorem ae_firstLarge_stopPath {μ : PMF ℕ} {A : Set ℕ}
    (hA : μ.toMeasure A ≠ 0) (ε : ℝ) (j : ℕ) :
    ∀ᵐ ω ∂iidWalk μ,
      (stopPath A ω 1 ∈ firstPathLarge ε j ↔
        ε * (j : ℝ) < (ω (aMarkTime A 1 ω - 1) : ℝ)) := by
  filter_upwards [ae_exists_aMarkTime μ A hA] with ω hω
  obtain ⟨T, hT⟩ := hω 1
  exact stoppedFirstValue_stopPath_clock hT ▸ Iff.rfl

private theorem iid_first_large_tendsto {μ : PMF ℕ} {A : Set ℕ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j : ℕ => (iidWalk μ).real
      {ω | ε * (j : ℝ) < (ω (aMarkTime A 1 ω - 1) : ℝ)}) atTop (𝓝 0) := by
  let G : ℕ → Set (ℕ → ℕ) := fun j =>
    {ω | ε * (j : ℝ) < (ω (aMarkTime A 1 ω - 1) : ℝ)}
  have hm (j : ℕ) : MeasurableSet (G j) := by
    change MeasurableSet {ω : ℕ → ℕ |
      ε * (j : ℝ) < (ω (aMarkTime A 1 ω - 1) : ℝ)}
    apply measurableSet_lt
    · exact measurable_const.mul measurable_const
    · exact measurable_comp_nat (G := fun k ω => (ω k : ℝ))
        ((measurable_aMarkTime A 1).sub_const 1)
        (fun k => (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
          (measurable_pi_apply k))
  have ht : Tendsto (fun j => iidWalk μ (G j)) atTop (𝓝 0) := by
    have hh := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (μ := iidWalk μ) MeasurableSet.empty hm ?_
    · simpa only [measure_empty] using hh
    · filter_upwards [] with ω
      have htop : Tendsto (fun j : ℕ => ε * (j : ℝ)) atTop atTop := by
        exact Filter.Tendsto.const_mul_atTop hε tendsto_natCast_atTop_atTop
      filter_upwards [htop.eventually_ge_atTop (ω (aMarkTime A 1 ω - 1) : ℝ)] with j hj
      simp only [Set.mem_empty_iff_false, iff_false, G, Set.mem_ofPred_eq, not_lt]
      exact hj
  have hr := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp ht
  simpa only [ENNReal.toReal_zero, Function.comp_def, G, Measure.real] using hr

private local instance listIntMeasurableSpace : MeasurableSpace (List ℤ) := ⊤

private local instance listIntDiscreteMeasurableSpace : DiscreteMeasurableSpace (List ℤ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private theorem bridge_first_large_le {μ : PMF ℕ} {A : Set ℕ} {B : ℕ → ℝ}
    (hA : μ.toMeasure A ≠ 0) {n j : ℕ} (hn : 1 ≤ n) (hkn : 1 < n)
    (hadm : ZetaAAdmissible μ A n) {ε C : ℝ} (hε : 0 < ε)
    (hratio : ∀ z : ℤ, chiA μ A (n - 1) z / chiA μ A n 0 ≤ ENNReal.ofReal C)
    (hB : ∀ᵐ ω ∂(aBridgeLaw μ A n : Measure (ℕ → ℕ)),
      (j : ℝ) ≤ B (aMarkTime A n ω)) :
    (aBridgeLaw μ A n : Measure (ℕ → ℕ))
      {ω | ε * B (aMarkTime A n ω) < (ω (aMarkTime A 1 ω - 1) : ℝ)} ≤
      ENNReal.ofReal C * iidWalk μ
        {ω | ε * (j : ℝ) < (ω (aMarkTime A 1 ω - 1) : ℝ)} := by
  let H : Set (ℕ → ℕ) :=
    {ω | ε * B (aMarkTime A n ω) < (ω (aMarkTime A 1 ω - 1) : ℝ)}
  let F : Set (List ℤ) := firstPathLarge ε j
  let G : Set (ℕ → ℕ) := {ω | ε * (j : ℝ) < (ω (aMarkTime A 1 ω - 1) : ℝ)}
  have hhit : ∀ᵐ ω ∂(aBridgeLaw μ A n : Measure (ℕ → ℕ)),
      ∃ T, IsAMarkTime A 1 ω T := by
    rw [coe_aBridgeLaw hn hadm]
    exact (cond_absolutelyContinuous : ((iidWalk μ)[|bridgeAtAMark A n]) ≪
      iidWalk μ).ae_le ((ae_exists_aMarkTime μ A hA).mono fun ω hω => hω 1)
  have hsub : ∀ᵐ ω ∂(aBridgeLaw μ A n : Measure (ℕ → ℕ)),
      ω ∈ H → ω ∈ ((fun ω : ℕ → ℕ => stopPath A ω 1) ⁻¹' F) := by
    filter_upwards [hhit, hB] with ω hω hclock
    obtain ⟨T, hT⟩ := hω
    intro h
    have hv := stoppedFirstValue_stopPath_clock hT
    change ε * B (aMarkTime A n ω) < (ω (aMarkTime A 1 ω - 1) : ℝ) at h
    change ε * (j : ℝ) < (stoppedFirstValue (stopPath A ω 1) : ℝ)
    rw [hv]
    exact (mul_le_mul_of_nonneg_left hclock hε.le).trans_lt h
  have hrep : ∀ᵐ ω ∂iidWalk μ,
      (F.indicator (fun _ => (1 : ℝ≥0∞)) (stopPath A ω 1) =
        G.indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
    filter_upwards [ae_exists_aMarkTime μ A hA] with ω hω
    obtain ⟨T, hT⟩ := hω 1
    have hv := stoppedFirstValue_stopPath_clock hT
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, F, G, firstPathLarge, hv]
  have hmeasure : (aBridgeLaw μ A n : Measure (ℕ → ℕ)) H ≤
      (aBridgeLaw μ A n : Measure (ℕ → ℕ))
        ((fun ω : ℕ → ℕ => stopPath A ω 1) ⁻¹' F) :=
    measure_mono_ae (by filter_upwards [hsub] with ω hω; exact hω)
  have hGmeas : MeasurableSet G := by
    change MeasurableSet {ω : ℕ → ℕ |
      ε * (j : ℝ) < (ω (aMarkTime A 1 ω - 1) : ℝ)}
    apply measurableSet_lt
    · exact measurable_const.mul measurable_const
    · exact measurable_comp_nat (G := fun k ω => (ω k : ℝ))
        ((measurable_aMarkTime A 1).sub_const 1)
        (fun k => (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
          (measurable_pi_apply k))
  have hrepBridge : ∀ᵐ ω ∂(aBridgeLaw μ A n : Measure (ℕ → ℕ)),
      F.indicator (fun _ => (1 : ℝ≥0∞)) (stopPath A ω 1) =
        G.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    rw [coe_aBridgeLaw hn hadm]
    exact cond_absolutelyContinuous.ae_le hrep
  have hsets : ((fun ω : ℕ → ℕ => stopPath A ω 1) ⁻¹' F) =ᵐ[
      (aBridgeLaw μ A n : Measure (ℕ → ℕ))] G := by
    filter_upwards [hrepBridge] with ω hω
    apply propext
    change stopPath A ω 1 ∈ F ↔ ω ∈ G
    by_cases hF : stopPath A ω 1 ∈ F <;> by_cases hG : ω ∈ G <;>
      simp_all [Set.indicator_apply]
  have hFnull : NullMeasurableSet ((fun ω : ℕ → ℕ => stopPath A ω 1) ⁻¹' F)
      (aBridgeLaw μ A n : Measure (ℕ → ℕ)) := hGmeas.nullMeasurableSet.congr hsets.symm
  apply hmeasure.trans
  calc
    _ = ∫⁻ ω, F.indicator (fun _ => (1 : ℝ≥0∞)) (stopPath A ω 1)
        ∂(aBridgeLaw μ A n : Measure (ℕ → ℕ)) := (lintegral_indicator_one₀ hFnull).symm
    _ = ∫⁻ ω, F.indicator (fun _ => (1 : ℝ≥0∞)) (stopPath A ω 1) *
        (chiA μ A (n - 1) (stopPos A ω 1) / chiA μ A n 0) ∂iidWalk μ :=
      lintegral_bridge_stopPath A hA hadm hkn (F.indicator (fun _ => (1 : ℝ≥0∞)))
    _ ≤ ∫⁻ ω, ENNReal.ofReal C * G.indicator (fun _ => (1 : ℝ≥0∞)) ω
        ∂iidWalk μ := by
      apply lintegral_mono_ae
      filter_upwards [hrep] with ω hω
      rw [← hω]
      by_cases hmem : stopPath A ω 1 ∈ F
      · simp only [Set.indicator_of_mem hmem, one_mul]
        simpa only [mul_one] using hratio (stopPos A ω 1)
      · simp only [Set.indicator_of_notMem hmem, zero_mul]
        exact bot_le
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_indicator_one hGmeas

/-- Exact exchange and the bounded stopped density give the final-mark limit. -/
private theorem last_mark_small {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    (hExchange : ∀ {n : ℕ} (S : Set (ℕ × ℕ)),
      (aBridgeLaw μ A n : Measure (ℕ → ℕ))
        {ω | (aMarkTime A n ω, ω (aMarkTime A n ω - 1)) ∈ S} =
      (aBridgeLaw μ A n : Measure (ℕ → ℕ))
        {ω | (aMarkTime A n ω, ω (aMarkTime A 1 ω - 1)) ∈ S})
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (aBridgeLaw μ A (q k) : Measure (ℕ → ℕ)).real
      {ω | ε * B (aMarkTime A (q k) ω) < (ω (aMarkTime A (q k) ω - 1) : ℝ)})
      atTop (𝓝 0) := by
  have hA := measure_ne_zero_of_sequence hc hne hqtop hq
  let hDA := (Coding.Norming.stableDomain_of_isRealStableAttracted hc hne hB).1
  obtain ⟨C, hC0, hratio⟩ := eventually_chiA_ratio_sub_one_le hc hne hDA hA hqtop hq
  have htail := iid_first_large_tendsto (μ := μ) (A := A) hε
  have hright : Tendsto (fun j : ℕ => C * (iidWalk μ).real
      {ω | ε * (j : ℝ) < (ω (aMarkTime A 1 ω - 1) : ℝ)}) atTop (𝓝 0) := by
    simpa only [mul_zero] using htail.const_mul C
  have hfirst : Tendsto (fun k => (aBridgeLaw μ A (q k) : Measure (ℕ → ℕ)).real
      {ω | ε * B (aMarkTime A (q k) ω) < (ω (aMarkTime A 1 ω - 1) : ℝ)})
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hright η hη
    have hclock (j : ℕ) : ∀ᶠ k in atTop,
        ∀ᵐ ω ∂(aBridgeLaw μ A (q k) : Measure (ℕ → ℕ)),
          (j : ℝ) ≤ B (aMarkTime A (q k) ω) := by
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hB.tendsto_norming_atTop.eventually_ge_atTop (j : ℝ))
      filter_upwards [hqtop.eventually_ge_atTop (max N 1)] with k hk
      rw [coe_aBridgeLaw (by omega) (hq k)]
      filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark A (q k))] with ω hω
      obtain ⟨T, hT, -⟩ := hω
      rw [aMarkTime_eq hT]
      apply hN
      have hle : q k ≤ T := by
        rw [← hT.1]
        exact (Finset.card_filter_le _ _).trans (by simp)
      exact (le_of_max_le_left hk).trans hle
    have hev : ∀ᶠ k in atTop, (aBridgeLaw μ A (q k) : Measure (ℕ → ℕ)).real
        {ω | ε * B (aMarkTime A (q k) ω) < (ω (aMarkTime A 1 ω - 1) : ℝ)} ≤
        C * (iidWalk μ).real
          {ω | ε * (J : ℝ) < (ω (aMarkTime A 1 ω - 1) : ℝ)} := by
      filter_upwards [hratio, hqtop.eventually_ge_atTop 2, hclock J] with k hr hk hBJ
      have hb := bridge_first_large_le hA (by omega) hk (hq k) hε hr hBJ
      have hbreal := ENNReal.toReal_mono (by finiteness) hb
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at hbreal
      exact hbreal
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    refine ⟨K, fun k hk => ?_⟩
    have hbound := hK k hk
    have hJ' := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 measureReal_nonneg)] at hJ'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hbound.trans_lt hJ'
  apply hfirst.congr'
  filter_upwards [] with k
  exact congrArg ENNReal.toReal
    (hExchange {p : ℕ × ℕ | ε * B p.1 < (p.2 : ℝ)}).symm

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkMainAuxLastMark
