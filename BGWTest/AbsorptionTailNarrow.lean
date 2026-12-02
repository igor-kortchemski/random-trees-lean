/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.AbsorptionTail
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Narrow checks for absorption-tail estimates

The fair two-point examples test sharpness of the maximal inequality and both discrete estimates.
The second example also shows why equation (20) uses the process stopped before the low set: its
unstopped power gains mass at time two, and its ever-high event is larger than the before-low event.
The spike process on the unit interval shows that the continuous estimate fails without almost-sure
right continuity, even though every fixed-time marginal vanishes almost surely. The jump examples
at `1` and `√2` check the strict continuous crossing and its post-cap form non-vacuously.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace BGWTest.AbsorptionTailNarrow
open BGW.Probability.TimeChange

local instance : MeasurableSpace Bool := ⊤

private noncomputable def fairMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private local instance : IsProbabilityMeasure fairMeasure :=
  ⟨by simpa [fairMeasure, div_eq_mul_inv] using ENNReal.inv_two_add_inv_two⟩

private lemma stronglyMeasurable_bool_top (f : Bool → ℝ) : StronglyMeasurable[⊤] f :=
  (show Measurable[⊤] f from fun _ _ => MeasurableSpace.measurableSet_top).stronglyMeasurable

private lemma integrable_fair (f : Bool → ℝ) : Integrable f fairMeasure := by
  apply Integrable.of_bound (stronglyMeasurable_bool_top f).aestronglyMeasurable
    (max ‖f true‖ ‖f false‖)
  filter_upwards with ω
  cases ω <;> simp

private lemma integral_fair (f : Bool → ℝ) :
    (∫ ω, f ω ∂fairMeasure) = (f true + f false) / 2 := by
  have ht : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (f := f) (a := true) (by simp)).smul_measure (by norm_num)
  have hf : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (f := f) (a := false) (by simp)).smul_measure (by norm_num)
  rw [fairMeasure, integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num
  ring

private lemma fairMeasureReal_true : fairMeasure.real {true} = 1 / 2 := by
  simp [fairMeasure, Measure.real]

private lemma fairMeasureReal_false : fairMeasure.real {false} = 1 / 2 := by
  simp [fairMeasure, Measure.real]

private lemma fairMeasureReal_empty : fairMeasure.real ∅ = 0 := by simp

private lemma fairMeasureReal_univ : fairMeasure.real univ = 1 := by
  change (fairMeasure univ).toReal = 1
  rw [measure_univ, ENNReal.toReal_one]

private def natStepFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq k := if k = 0 then ⊥ else ⊤
  mono' i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' _ := le_top

private def sharpZ (k : ℕ) (ω : Bool) : ℝ :=
  if k = 0 then 2 else if ω then 4 else 0

private lemma sharpZ_stronglyAdapted : StronglyAdapted natStepFiltration sharpZ := by
  intro k
  by_cases hk : k = 0
  · subst k
    rw [show natStepFiltration 0 = ⊥ from rfl]
    change StronglyMeasurable[⊥] (fun _ : Bool => (2 : ℝ))
    exact stronglyMeasurable_const
  · have hm : natStepFiltration k = ⊤ := by simp [natStepFiltration, hk]
    rw [hm]
    exact stronglyMeasurable_bool_top _

private lemma sharpZ_martingale : Martingale sharpZ natStepFiltration fairMeasure := by
  refine ⟨sharpZ_stronglyAdapted, fun i j hij => ?_⟩
  by_cases hi : i = 0
  · subst i
    rw [show natStepFiltration 0 = ⊥ from rfl, condExp_bot]
    filter_upwards with ω
    rw [integral_fair]
    cases ω <;> by_cases hj : j = 0 <;> norm_num [sharpZ, hj]
  · have hj : j ≠ 0 := by omega
    have hm : natStepFiltration i = ⊤ := by simp [natStepFiltration, hi]
    have hc : fairMeasure[sharpZ j | (⊤ : MeasurableSpace Bool)] = sharpZ j :=
      condExp_of_stronglyMeasurable le_rfl
        (stronglyMeasurable_bool_top _) (integrable_fair _)
    rw [hm, hc]
    filter_upwards with ω
    cases ω <;> simp [sharpZ, hi, hj]

private theorem sharpSupermartingale :
    Supermartingale sharpZ natStepFiltration fairMeasure := sharpZ_martingale.supermartingale

private lemma sharpZ_nonneg : 0 ≤ sharpZ := by
  intro k ω
  cases k <;> cases ω <;> norm_num [sharpZ]

private lemma sharpZ_event : {ω | ∃ k, (4 : ℝ) ≤ sharpZ k ω} = {true} := by
  ext ω
  cases ω with
  | false =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
      rintro ⟨k, hk⟩
      cases k <;> norm_num [sharpZ] at hk
  | true =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      exact ⟨1, by norm_num [sharpZ]⟩

example : (4 : ℝ) * fairMeasure.real {ω | ∃ k, (4 : ℝ) ≤ sharpZ k ω} = 2 := by
  have h := mul_measureReal_exists_le_le_integral sharpSupermartingale sharpZ_nonneg 4
  rw [sharpZ_event, fairMeasureReal_true]
  have hi : (∫ ω, sharpZ 0 ω ∂fairMeasure) = 2 := by
    rw [integral_fair]
    norm_num [sharpZ]
  rw [hi] at h
  norm_num at h ⊢

example : (-1 : ℝ) * fairMeasure.real {ω | ∃ k, (-1 : ℝ) ≤ sharpZ k ω} ≤ 2 := by
  have h := mul_measureReal_exists_le_le_integral sharpSupermartingale sharpZ_nonneg (-1)
  have hi : (∫ ω, sharpZ 0 ω ∂fairMeasure) = 2 := by
    rw [integral_fair]
    norm_num [sharpZ]
  simpa [hi] using h


private def absorbingX (k : ℕ) (ω : Bool) : ℕ :=
  if k = 0 then 2 else if ω then 4 else if k = 1 then 0 else 100

private lemma absorbingLow_true :
    hittingAfter absorbingX (Iic 1) 0 true = ⊤ := by
  apply hittingAfter_eq_top_iff.mpr
  intro j _
  cases j <;> norm_num [absorbingX]

private lemma absorbingLow_false :
    hittingAfter absorbingX (Iic 1) 0 false = 1 := by
  have hle : hittingAfter absorbingX (Iic 1) 0 false ≤ (1 : ℕ) :=
    hittingAfter_le_of_mem (Nat.zero_le 1) (by norm_num [absorbingX])
  have hnlt : ¬hittingAfter absorbingX (Iic 1) 0 false < WithTop.some 1 := by
    rw [hittingAfter_lt_iff]
    rintro ⟨j, ⟨_, hj⟩, hlow⟩
    have hj0 : j = 0 := by omega
    subst j
    norm_num [absorbingX] at hlow
  exact le_antisymm hle (le_of_not_gt hnlt)

private lemma stopped_absorbingPower {β : ℝ} (hβ : 0 < β) :
    stoppedProcess (fun k ω => (absorbingX k ω : ℝ) ^ β)
      (hittingAfter absorbingX (Iic 1) 0) =
      fun k ω => if k = 0 then (2 : ℝ) ^ β else if ω then (4 : ℝ) ^ β else 0 := by
  funext k ω
  cases ω with
  | false =>
      rw [stoppedProcess, absorbingLow_false]
      by_cases hk : k = 0
      · subst k
        simp [absorbingX]
      · have hk1 : (1 : WithTop ℕ) ≤ (k : WithTop ℕ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        simp [hk1, Real.zero_rpow hβ.ne', absorbingX, hk]
  | true =>
      have hs := stoppedProcess_eq_of_le (u := fun k ω => (absorbingX k ω : ℝ) ^ β)
        (τ := hittingAfter absorbingX (Iic 1) 0) (i := k) (ω := true)
        (show (k : WithTop ℕ) ≤ hittingAfter absorbingX (Iic 1) 0 true by
          rw [absorbingLow_true]
          exact le_top)
      rw [hs]
      by_cases hk : k = 0 <;> simp [absorbingX, hk]

private theorem stopped_absorbingPower_one_supermartingale :
    Supermartingale (stoppedProcess (fun k ω => (absorbingX k ω : ℝ) ^ (1 : ℝ))
      (hittingAfter absorbingX (Iic 1) 0)) natStepFiltration fairMeasure := by
  rw [stopped_absorbingPower (by norm_num)]
  have heq : (fun k ω => if k = 0 then (2 : ℝ) ^ (1 : ℝ) else
      if ω then (4 : ℝ) ^ (1 : ℝ) else 0) = sharpZ := by
    funext k ω
    cases k <;> cases ω <;> simp [sharpZ, Real.rpow_one]
  rw [heq]
  exact sharpSupermartingale

private lemma absorbingEvent : {ω | hittingAfter absorbingX (Ici 4) 0 ω <
    hittingAfter absorbingX (Iic 1) 0 ω} = {true} := by
  ext ω
  cases ω with
  | false =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
      rw [absorbingLow_false]
      intro h
      change hittingAfter absorbingX (Ici 4) 0 false < WithTop.some 1 at h
      rw [hittingAfter_lt_iff] at h
      obtain ⟨j, ⟨_, hj⟩, hhigh⟩ := h
      have hj0 : j = 0 := by omega
      subst j
      norm_num [absorbingX] at hhigh
  | true =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      rw [absorbingLow_true]
      apply WithTop.lt_top_iff_ne_top.mpr
      intro htop
      have hno := hittingAfter_eq_top_iff.mp htop 1 (Nat.zero_le 1)
      norm_num [absorbingX] at hno

private lemma everHighEvent : {ω | ∃ k, 4 ≤ absorbingX k ω} = univ := by
  ext ω
  cases ω with
  | false =>
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨2, by norm_num [absorbingX]⟩
  | true =>
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨1, by norm_num [absorbingX]⟩

example : fairMeasure.real {ω | hittingAfter absorbingX (Ici 4) 0 ω <
    hittingAfter absorbingX (Iic 1) 0 ω} = 1 / 2 := by
  rw [absorbingEvent, fairMeasureReal_true]

private lemma absorbingIntegral_two : (∫ ω, (absorbingX 2 ω : ℝ) ∂fairMeasure) = 52 := by
  rw [integral_fair]
  norm_num [absorbingX]

example : ¬Supermartingale (fun k ω => (absorbingX k ω : ℝ)) natStepFiltration fairMeasure := by
  intro h
  have hle := h.setIntegral_le (i := 0) (j := 2) (by norm_num) MeasurableSet.univ
  have h0 : (∫ ω, (absorbingX 0 ω : ℝ) ∂fairMeasure) = 2 := by
    rw [integral_fair]
    norm_num [absorbingX]
  simp only [Measure.restrict_univ] at hle
  rw [absorbingIntegral_two, h0] at hle
  norm_num at hle

example : fairMeasure.real {ω | ∃ k, 4 ≤ absorbingX k ω} = 1 := by
  rw [everHighEvent, fairMeasureReal_univ]

example : fairMeasure.real {ω | hittingAfter absorbingX (Ici 4) 0 ω <
      hittingAfter absorbingX (Iic 1) 0 ω} ≤ ((2 : ℝ) / 4) ^ (1 : ℝ) := by
  exact measureReal_hittingAfter_Ici_lt_hittingAfter_Iic_le (by norm_num) (by norm_num)
    stopped_absorbingPower_one_supermartingale (Filter.Eventually.of_forall fun _ => rfl)

private theorem stopped_absorbingPower_half_supermartingale :
    Supermartingale (stoppedProcess (fun k ω => (absorbingX k ω : ℝ) ^ (1 / 2 : ℝ))
      (hittingAfter absorbingX (Iic 1) 0)) natStepFiltration fairMeasure := by
  rw [stopped_absorbingPower (by norm_num)]
  refine ⟨?_, fun i j hij => ?_, fun k => integrable_fair _⟩
  · intro k
    by_cases hk : k = 0
    · subst k
      rw [show natStepFiltration 0 = ⊥ from rfl]
      change StronglyMeasurable[⊥] (fun _ : Bool => (2 : ℝ) ^ (1 / 2 : ℝ))
      exact stronglyMeasurable_const
    · have hm : natStepFiltration k = ⊤ := by simp [natStepFiltration, hk]
      rw [hm]
      exact stronglyMeasurable_bool_top _
  · by_cases hi : i = 0
    · subst i
      rw [show natStepFiltration 0 = ⊥ from rfl, condExp_bot]
      filter_upwards with ω
      rw [integral_fair]
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        have hs : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_eq_rpow] at hs
        exact hs
      have h2 : 1 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
        have hn := Real.sqrt_nonneg 2
        nlinarith
      cases ω <;> by_cases hj : j = 0
      · subst j
        norm_num only [↓reduceIte, add_self_div_two]
        exact le_rfl
      · norm_num only [Bool.false_eq_true, ↓reduceIte, hj, h4]
        exact h2
      · subst j
        norm_num only [↓reduceIte, add_self_div_two]
        exact le_rfl
      · norm_num only [Bool.true_eq, ↓reduceIte, hj, h4]
        norm_num
        exact h2
    · have hj : j ≠ 0 := by omega
      have hm : natStepFiltration i = ⊤ := by simp [natStepFiltration, hi]
      have hc : fairMeasure[(fun ω => if j = 0 then (2 : ℝ) ^ (1 / 2 : ℝ) else
          if ω then (4 : ℝ) ^ (1 / 2 : ℝ) else 0) | (⊤ : MeasurableSpace Bool)] = _ :=
        condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_bool_top _) (integrable_fair _)
      rw [hm, hc]
      filter_upwards with ω
      cases ω <;> simp [hi, hj]

example :
    let Z := stoppedProcess (fun k ω => (absorbingX k ω : ℝ) ^ (1 / 2 : ℝ))
      (hittingAfter absorbingX (Iic 1) 0)
    (∫ ω, Z 0 ω ∂fairMeasure) = √2 ∧ (∫ ω, Z 1 ω ∂fairMeasure) = 1 ∧ (1 : ℝ) < √2 := by
  dsimp only
  rw [stopped_absorbingPower (by norm_num)]
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [integral_fair, ↓reduceIte, add_self_div_two, Real.sqrt_eq_rpow]
  · rw [integral_fair]
    norm_num [h4]
  · have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    have hn := Real.sqrt_nonneg 2
    nlinarith

example : fairMeasure.real {ω | hittingAfter absorbingX (Ici 4) 0 ω <
      hittingAfter absorbingX (Iic 1) 0 ω} ≤ ((2 : ℝ) / 4) ^ (1 / 2 : ℝ) := by
  exact measureReal_hittingAfter_Ici_lt_hittingAfter_Iic_le (β := (1 / 2 : ℝ))
    (X := absorbingX) (i := 2) (M := 1) (N := 4) (by norm_num) (by norm_num)
    stopped_absorbingPower_half_supermartingale (Filter.Eventually.of_forall fun _ => rfl)

example : fairMeasure.real {ω | hittingAfter absorbingX (Ici 4) 0 ω <
      hittingAfter absorbingX (Iic 1) 0 ω} < ((2 : ℝ) / 4) ^ (1 / 2 : ℝ) := by
  have hlt : ((2 : ℝ) / 4) ^ (1 : ℝ) < ((2 : ℝ) / 4) ^ (1 / 2 : ℝ) := by
    apply Real.rpow_lt_rpow_of_exponent_gt <;> norm_num
  rw [absorbingEvent, fairMeasureReal_true]
  convert hlt using 1; norm_num


private noncomputable def jumpFiltration (θ : ℝ≥0) :
    Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) where
  seq t := if t < θ then ⊥ else ⊤
  mono' s t hst := by
    by_cases ht : t < θ
    · have hs : s < θ := hst.trans_lt ht
      simp [ht, hs]
    · simp [ht]
  le' _ := le_top

private noncomputable def jumpXi (θ : ℝ≥0) (t : ℝ≥0) (ω : Bool) : ℝ :=
  if t < θ then 0 else if ω then Real.log (3 / 2) else Real.log (1 / 2)

private noncomputable def jumpZ (θ : ℝ≥0) (t : ℝ≥0) (ω : Bool) : ℝ :=
  if t < θ then 1 else if ω then 3 / 2 else 1 / 2

private lemma jumpZ_martingale (θ : ℝ≥0) :
    Martingale (jumpZ θ) (jumpFiltration θ) fairMeasure := by
  refine ⟨?_, fun s t hst => ?_⟩
  · intro t
    by_cases ht : t < θ
    · rw [show jumpFiltration θ t = ⊥ by simp [jumpFiltration, ht]]
      convert (stronglyMeasurable_const :
        StronglyMeasurable[⊥] (fun _ : Bool => (1 : ℝ))) using 1
      funext ω
      simp [jumpZ, ht]
    · rw [show jumpFiltration θ t = ⊤ by simp [jumpFiltration, ht]]
      exact stronglyMeasurable_bool_top _
  · by_cases hs : s < θ
    · rw [show jumpFiltration θ s = ⊥ by simp [jumpFiltration, hs], condExp_bot]
      filter_upwards with ω
      rw [integral_fair]
      cases ω <;> by_cases ht : t < θ <;> norm_num [jumpZ, hs, ht]
    · have ht : ¬t < θ := fun ht => hs (hst.trans_lt ht)
      rw [show jumpFiltration θ s = ⊤ by simp [jumpFiltration, hs]]
      have hc := condExp_of_stronglyMeasurable (μ := fairMeasure)
        (m := (⊤ : MeasurableSpace Bool)) le_rfl (stronglyMeasurable_bool_top (jumpZ θ t))
        (integrable_fair (jumpZ θ t))
      rw [hc]
      filter_upwards with ω
      cases ω <;> simp [jumpZ, hs, ht]

private lemma jumpXi_exp_one (θ : ℝ≥0) :
    (fun t ω => Real.exp ((1 : ℝ) * jumpXi θ t ω)) = jumpZ θ := by
  funext t ω
  by_cases ht : t < θ
  · simp [jumpXi, jumpZ, ht]
  · have h32 : Real.exp (Real.log (3 / 2)) = 3 / 2 := Real.exp_log (by norm_num)
    have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    cases ω <;> simp [jumpXi, jumpZ, ht, h32, h2, Real.exp_neg]

private theorem jump_exp_supermartingale (θ : ℝ≥0) :
    Supermartingale (fun t ω => Real.exp ((1 : ℝ) * jumpXi θ t ω))
      (jumpFiltration θ) fairMeasure := by
  rw [jumpXi_exp_one]
  exact (jumpZ_martingale θ).supermartingale

private lemma jumpXi_zero {θ : ℝ≥0} (hθ : 0 < θ) :
    ∀ᵐ ω ∂fairMeasure, jumpXi θ 0 ω = 0 := by
  exact Filter.Eventually.of_forall fun _ => by simp [jumpXi, hθ]

private lemma jumpXi_right (θ : ℝ≥0) (ω : Bool) :
    IsRightContinuous fun t => jumpXi θ t ω := by
  intro t
  by_cases ht : t < θ
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    simp [jumpXi, ht, hs.2]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have ht' : θ ≤ t := le_of_not_gt ht
    have hts : θ ≤ s := ht'.trans hs.le
    simp [jumpXi, ht, not_lt_of_ge hts]

private lemma jumpXi_right_ae (θ : ℝ≥0) :
    ∀ᵐ ω ∂fairMeasure, IsRightContinuous fun t => jumpXi θ t ω :=
  Filter.Eventually.of_forall (jumpXi_right θ)

private lemma jumpEvent {θ : ℝ≥0} :
    {ω | ∃ t, Real.log (5 / 4) < jumpXi θ t ω} = {true} := by
  have h54 : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have h12 : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log (5 / 4) < Real.log (3 / 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  ext ω
  cases ω with
  | false =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
      rintro ⟨t, ht⟩
      by_cases htθ : t < θ
      · simp [jumpXi, htθ] at ht
        exact (not_lt_of_ge h54.le) ht
      · simp [jumpXi, htθ] at ht
        linarith
  | true =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      exact ⟨θ, by simp [jumpXi, hlt]⟩

private lemma jump_tail {θ : ℝ≥0} (hθ : 0 < θ) :
    fairMeasure.real {ω | ∃ t, Real.log (5 / 4) < jumpXi θ t ω} ≤ 4 / 5 := by
  have h := measureReal_exists_lt_le_exp (ξ := jumpXi θ) (β := (1 : ℝ))
    (by norm_num) (jump_exp_supermartingale θ) (jumpXi_zero hθ) (jumpXi_right_ae θ)
    (Real.log (5 / 4))
  have hexp : Real.exp (-((1 : ℝ) * Real.log (5 / 4))) = 4 / 5 := by
    rw [one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [hexp] at h
  exact h

private lemma jumpPostEvent {θ : ℝ≥0} :
    {ω | ∃ t, (4 / 5 : ℝ)⁻¹ < Real.exp (jumpXi θ t ω)} = {true} := by
  have hexp (t : ℝ≥0) (ω : Bool) :
      Real.exp ((1 : ℝ) * jumpXi θ t ω) = jumpZ θ t ω :=
    congrFun (congrFun (jumpXi_exp_one θ) t) ω
  simp only [one_mul] at hexp
  ext ω
  cases ω with
  | false =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
      rintro ⟨t, ht⟩
      rw [hexp t false] at ht
      by_cases htθ : t < θ <;> norm_num [jumpZ, htθ] at ht
  | true =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      refine ⟨θ, ?_⟩
      rw [hexp θ true]
      norm_num [jumpZ]

private lemma jump_post_bound {θ : ℝ≥0} (hθ : 0 < θ) :
    fairMeasure.real {ω | ∃ t, (4 / 5 : ℝ)⁻¹ < Real.exp (jumpXi θ t ω)} ≤ 4 / 5 := by
  have h := measureReal_exists_inv_lt_exp_le_rpow (ξ := jumpXi θ) (β := (1 : ℝ))
    (η := (4 / 5 : ℝ)) (by norm_num) (by norm_num) (jump_exp_supermartingale θ)
    (jumpXi_zero hθ) (jumpXi_right_ae θ)
  simpa only [Real.rpow_one] using h

private lemma jump_post_tail {θ : ℝ≥0} :
    fairMeasure.real {ω | ∃ t, (4 / 5 : ℝ)⁻¹ < Real.exp (jumpXi θ t ω)} < 4 / 5 := by
  calc
    fairMeasure.real {ω | ∃ t, (4 / 5 : ℝ)⁻¹ < Real.exp (jumpXi θ t ω)} = 1 / 2 := by
      rw [jumpPostEvent, fairMeasureReal_true]
    _ < 4 / 5 := by norm_num

example : fairMeasure.real {ω | ∃ t, Real.log (5 / 4) < jumpXi 1 t ω} ≤ 4 / 5 :=
  jump_tail zero_lt_one

example : fairMeasure.real {ω | ∃ t, Real.log (5 / 4) < jumpXi 1 t ω} = 1 / 2 := by
  rw [jumpEvent, fairMeasureReal_true]

example : fairMeasure.real {ω | ∃ t, (4 / 5 : ℝ)⁻¹ < Real.exp (jumpXi 1 t ω)} ≤ 4 / 5 :=
  jump_post_bound zero_lt_one

example : fairMeasure.real {ω | ∃ t, (4 / 5 : ℝ)⁻¹ < Real.exp (jumpXi 1 t ω)} < 4 / 5 :=
  jump_post_tail

private lemma jump_sqrt_two_pos : 0 < (√2).toNNReal := by
  rw [Real.toNNReal_pos]
  positivity

example : ∃ q : ℚ, √2 < (q : ℝ) ∧
    Real.log (5 / 4) < jumpXi (√2).toNNReal (√2).toNNReal true ∧
    Real.log (5 / 4) < jumpXi (√2).toNNReal (q : ℝ).toNNReal true := by
  obtain ⟨q, hq⟩ := exists_rat_gt (√2 : ℝ)
  have ht := (Real.toNNReal_lt_toNNReal_iff_of_nonneg (Real.sqrt_nonneg 2)).mpr hq
  have hlog : Real.log (5 / 4) < Real.log (3 / 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨q, hq, by simpa [jumpXi] using hlog, by simpa [jumpXi, not_lt_of_gt ht] using hlog⟩

example : fairMeasure.real {ω | ∃ t, Real.log (5 / 4) < jumpXi (√2).toNNReal t ω} ≤ 4 / 5 :=
  jump_tail jump_sqrt_two_pos

example : fairMeasure.real {ω | ∃ t, (4 / 5 : ℝ)⁻¹ <
    Real.exp (jumpXi (√2).toNNReal t ω)} < 4 / 5 :=
  jump_post_tail


private theorem zero_exp_supermartingale :
    Supermartingale (fun (_ : ℝ≥0) (_ : Bool) => Real.exp ((1 : ℝ) * 0))
      (jumpFiltration 1) fairMeasure := by
  simpa using (martingale_const (jumpFiltration 1) fairMeasure (1 : ℝ)).supermartingale

example : {_ω : Bool | ∃ _ : ℝ≥0, (0 : ℝ) < 0} = ∅ := by simp

private lemma zero_negative_event : {_ω : Bool | ∃ _ : ℝ≥0, (-1 : ℝ) < 0} = univ := by simp

example : fairMeasure.real {_ω : Bool | ∃ _ : ℝ≥0, (0 : ℝ) < (0 : ℝ)} ≤
    Real.exp (-((1 : ℝ) * 0)) := by
  exact measureReal_exists_lt_le_exp (ξ := fun _ _ => (0 : ℝ)) (β := (1 : ℝ))
    (by norm_num) zero_exp_supermartingale (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => IsRightContinuous.const) 0

example : (1 : ℝ) ≤ Real.exp 1 := by
  have h := measureReal_exists_lt_le_exp (ξ := fun _ _ => (0 : ℝ)) (β := (1 : ℝ))
    (by norm_num) zero_exp_supermartingale (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => IsRightContinuous.const) (-1)
  simpa only [zero_negative_event, fairMeasureReal_univ, one_mul, neg_neg] using h

private lemma constant_hitting_top (c : ℕ) (s : Set ℕ) (hc : c ∉ s) (ω : Bool) :
    hittingAfter (fun _ _ => c) s 0 ω = ⊤ := by
  apply hittingAfter_eq_top_iff.mpr
  exact fun _ _ => hc

private lemma constant_hitting_zero (c : ℕ) (s : Set ℕ) (hc : c ∈ s) (ω : Bool) :
    hittingAfter (fun _ _ => c) s 0 ω = 0 := by
  exact le_antisymm (hittingAfter_le_of_mem le_rfl hc) bot_le

private theorem constantChain_supermartingale (c : ℕ) (β : ℝ) :
    Supermartingale (stoppedProcess (fun _ _ => (c : ℝ) ^ β)
      (hittingAfter (fun _ _ => c) (Iic 1) 0)) natStepFiltration fairMeasure := by
  rw [show stoppedProcess (fun _ _ => (c : ℝ) ^ β)
      (hittingAfter (fun _ _ => c) (Iic 1) 0) = fun _ _ => (c : ℝ) ^ β from
    stoppedProcess_const]
  exact (martingale_const natStepFiltration fairMeasure ((c : ℝ) ^ β)).supermartingale

private lemma constantFiveEvent : {ω : Bool | hittingAfter (fun _ _ => (5 : ℕ)) (Ici 4) 0 ω <
    hittingAfter (fun _ _ => (5 : ℕ)) (Iic 1) 0 ω} = univ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rw [constant_hitting_zero 5 (Ici 4) (by norm_num),
    constant_hitting_top 5 (Iic 1) (by norm_num)]
  exact WithTop.coe_lt_top 0

example : {ω : Bool | hittingAfter (fun _ _ => (2 : ℕ)) (Ici 4) 0 ω <
    hittingAfter (fun _ _ => (2 : ℕ)) (Iic 1) 0 ω} = ∅ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [constant_hitting_top 2 (Ici 4) (by norm_num),
    constant_hitting_top 2 (Iic 1) (by norm_num)]
  exact lt_irrefl _

example : {ω : Bool | hittingAfter (fun _ _ => (1 : ℕ)) (Ici 4) 0 ω <
    hittingAfter (fun _ _ => (1 : ℕ)) (Iic 1) 0 ω} = ∅ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rw [constant_hitting_top 1 (Ici 4) (by norm_num),
    constant_hitting_zero 1 (Iic 1) (by norm_num)]
  exact not_lt_of_ge bot_le

example {β : ℝ} (hβ : 0 ≤ β) : (1 : ℝ) ≤ ((5 : ℝ) / 4) ^ β := by
  have h := measureReal_hittingAfter_Ici_lt_hittingAfter_Iic_le (X := fun _ _ => (5 : ℕ))
    (i := 5) (M := 1) (N := 4) hβ (by norm_num)
    (constantChain_supermartingale 5 β) (Filter.Eventually.of_forall fun _ => rfl)
  simpa only [constantFiveEvent, fairMeasureReal_univ, Nat.cast_ofNat] using h

example (c : ℕ) : fairMeasure.real {ω | hittingAfter (fun _ _ => c) (Ici 4) 0 ω <
      hittingAfter (fun _ _ => c) (Iic 1) 0 ω} ≤ 1 := by
  have h := measureReal_hittingAfter_Ici_lt_hittingAfter_Iic_le (X := fun _ _ => c)
    (i := c) (M := 1) (N := 4) (β := (0 : ℝ)) (by norm_num) (by norm_num)
    (constantChain_supermartingale c 0) (Filter.Eventually.of_forall fun _ => rfl)
  simp only [Real.rpow_zero] at h
  exact h


private lemma jumpBoundaryEvent {θ : ℝ≥0} :
    {ω | ∃ t, Real.log (3 / 2) < jumpXi θ t ω} = ∅ := by
  have h32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  ext ω
  cases ω with
  | false =>
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, ht⟩
      by_cases htθ : t < θ
      · simp [jumpXi, htθ] at ht
        exact (not_lt_of_ge h32.le) ht
      · simp [jumpXi, htθ] at ht
        linarith
  | true =>
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, ht⟩
      by_cases htθ : t < θ
      · simp [jumpXi, htθ] at ht
        exact (not_lt_of_ge h32.le) ht
      · simp [jumpXi, htθ] at ht

private noncomputable def spikeXi (t : ℝ≥0) (ω : unitInterval) : ℝ :=
  if (t : ℝ) = (ω : ℝ) then 1 else 0

private lemma spikeXi_stronglyMeasurable (t : ℝ≥0) :
    StronglyMeasurable (spikeXi t) := by
  apply Measurable.stronglyMeasurable
  apply Measurable.ite
  · exact measurableSet_eq_fun measurable_const measurable_subtype_coe
  · exact measurable_const
  · exact measurable_const

private lemma spikeXi_ae_zero (t : ℝ≥0) :
    ∀ᵐ ω ∂volume, spikeXi t ω = 0 := by
  by_cases ht : (t : ℝ) ≤ 1
  · let a : unitInterval := ⟨t, t.2, ht⟩
    have hs : {ω | spikeXi t ω ≠ 0} = {a} := by
      ext ω
      simp [spikeXi, a, eq_comm, Subtype.ext_iff]
    rw [ae_iff, hs]
    exact measure_singleton a
  · have hs : {ω | spikeXi t ω ≠ 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      simp only [spikeXi, ne_eq, ite_eq_right_iff, one_ne_zero]
      intro h
      have heq : (t : ℝ) = (ω : ℝ) := not_not.mp h
      rw [heq] at ht
      exact ht ω.2.2
    rw [ae_iff, hs]
    simp

private lemma spikeExp_ae_one (t : ℝ≥0) :
    (fun ω => Real.exp ((1 : ℝ) * spikeXi t ω)) =ᵐ[volume] fun _ => 1 := by
  filter_upwards [spikeXi_ae_zero t] with ω hω
  simp [hω]

private theorem spike_exp_supermartingale :
    Supermartingale (fun t ω => Real.exp ((1 : ℝ) * spikeXi t ω))
      (⊤ : Filtration ℝ≥0 (by infer_instance : MeasurableSpace unitInterval)) volume := by
  refine (martingale_const (⊤ : Filtration ℝ≥0
    (by infer_instance : MeasurableSpace unitInterval)) volume (1 : ℝ)).supermartingale.congr
    (fun t => Real.continuous_exp.comp_stronglyMeasurable
      ((stronglyMeasurable_const : StronglyMeasurable fun _ : unitInterval => (1 : ℝ)).mul
        (spikeXi_stronglyMeasurable t)))
    (fun t => (spikeExp_ae_one t).symm)

private lemma spike_zero_ae : ∀ᵐ ω ∂volume, spikeXi 0 ω = 0 := spikeXi_ae_zero 0

private lemma spikeEvent : {ω | ∃ t, (1 / 2 : ℝ) < spikeXi t ω} = univ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  let t : ℝ≥0 := ⟨ω, ω.2.1⟩
  refine ⟨t, ?_⟩
  have ht : spikeXi t ω = 1 := by
    unfold spikeXi
    change (if (ω : ℝ) = (ω : ℝ) then (1 : ℝ) else 0) = 1
    simp
  rw [ht]
  norm_num

example : ¬volume.real {ω | ∃ t, (1 / 2 : ℝ) < spikeXi t ω} ≤
    Real.exp (-((1 : ℝ) * (1 / 2))) := by
  rw [spikeEvent]
  have hvol : volume.real (univ : Set unitInterval) = 1 := by simp
  rw [hvol]
  apply not_le_of_gt
  apply Real.exp_lt_one_iff.mpr
  norm_num

end BGWTest.AbsorptionTailNarrow
