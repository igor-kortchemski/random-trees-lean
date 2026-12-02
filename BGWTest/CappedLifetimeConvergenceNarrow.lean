/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.CappedLifetimeConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Narrow capped-lifetime consumer

The decaying path exercises deterministic, compact-Dirac, and varying-space capped convergence at
its cap, at its clock lifetime, beyond its lifetime, and at zero raw and output horizons.
-/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange

open BGW.Skorokhod

/-- The continuous decaying local path used by the narrow consumer. -/
private noncomputable def acceptanceDecay : DLoc :=
  ⟨fun u => -(u : ℝ), (continuous_neg.comp continuous_subtype_val).isCadlag⟩

/-- The negative shift of the `n`th approximant; the division is in `ℝ`. -/
private noncomputable def acceptanceDecayShift (n : ℕ) : ℝ :=
  -(1 / (n + 1))

/-- The nonconstant approximating family `u ↦ -u - 1/(n+1)`. -/
private noncomputable def acceptanceDecayFamily (n : ℕ) : DLoc :=
  ⟨fun u => acceptanceDecay.1 u + acceptanceDecayShift n,
    acceptanceDecay.2.add IsCadlag.const⟩

/-- The existing stopped self-clock path of the limiting decaying fixture. -/
private noncomputable def acceptanceDecayStopped (T : ℝ≥0) (H : ℝ) : D H ℝ :=
  stoppedExpPath acceptanceDecay 1 acceptanceDecay.1
    (exponentialClockLocallyIntegrable_of_isCadlag acceptanceDecay.2) T H

/-- The stopped self-clock path of one approximating decaying path. -/
private noncomputable def acceptanceDecayFamilyStopped (n : ℕ) (T : ℝ≥0) (H : ℝ) :
    D H ℝ :=
  stoppedExpPath (acceptanceDecayFamily n) 1 (acceptanceDecayFamily n).1
    (exponentialClockLocallyIntegrable_of_isCadlag (acceptanceDecayFamily n).2) T H

/-- The limiting compact-path Dirac image for the compact-law application. -/
private noncomputable def acceptanceDecayCompactLaw (T : ℝ≥0) (H : ℝ) :
    ProbabilityMeasure (D H ℝ) :=
  (diracProba (DLoc.restrict T acceptanceDecay)).map (stoppedExpPathOn 1 T H)

/-- One approximating compact-path Dirac image for the compact-law application. -/
private noncomputable def acceptanceDecayCompactLawAt (n : ℕ) (T : ℝ≥0) (H : ℝ) :
    ProbabilityMeasure (D H ℝ) :=
  (diracProba (DLoc.restrict T (acceptanceDecayFamily n))).map (stoppedExpPathOn 1 T H)

/-- The limiting varying-space Dirac image for the corresponding conclusion. -/
private noncomputable def acceptanceDecayVaryingLaw (T : ℝ≥0) (H : ℝ) :
    ProbabilityMeasure (D H ℝ) :=
  (diracProba (0 : ℕ)).map (fun _ => acceptanceDecayStopped T H)

/-- One approximating varying-space Dirac image for the corresponding conclusion. -/
private noncomputable def acceptanceDecayVaryingLawAt (n : ℕ) (T : ℝ≥0) (H : ℝ) :
    ProbabilityMeasure (D H ℝ) :=
  (diracProba (0 : ℕ)).map (fun _ => acceptanceDecayFamilyStopped n T H)

private lemma tendsto_acceptanceDecayShift :
    Tendsto acceptanceDecayShift atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  change Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0)
  simpa only [neg_zero] using h.neg

private lemma tendsto_acceptanceDecay_restrict (T : ℝ≥0) :
    Tendsto (fun n => DLoc.restrict T (acceptanceDecayFamily n)) atTop
      (𝓝 (DLoc.restrict T acceptanceDecay)) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.2⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp tendsto_acceptanceDecayShift ε hε] with n hn
  apply (dist_le_iSup_dist _ _).trans_lt
  apply (ciSup_le fun t => ?_).trans_lt hn
  change dist (acceptanceDecay.1 ⟨t, t.2.1⟩ + acceptanceDecayShift n)
    (acceptanceDecay.1 ⟨t, t.2.1⟩) ≤ dist (acceptanceDecayShift n) 0
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero]

private lemma acceptance_diracProba_map_const {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (a : Ω) (b : S) :
    (diracProba a).map (fun _ => b) = diracProba b := by
  apply Subtype.ext
  change Measure.map (fun _ : Ω => b) (Measure.dirac a) = Measure.dirac b
  exact Measure.map_dirac' measurable_const a

private lemma tendsto_acceptanceDecay_dirac_restrict (T : ℝ≥0) :
    Tendsto (fun n => (diracProba (0 : ℕ)).map
      (fun _ => DLoc.restrict T (acceptanceDecayFamily n))) atTop
      (𝓝 ((diracProba (0 : ℕ)).map
        (fun _ => DLoc.restrict T acceptanceDecay))) := by
  simp only [acceptance_diracProba_map_const]
  exact continuous_diracProba.continuousAt.tendsto.comp
    (tendsto_acceptanceDecay_restrict T)

private lemma acceptance_decay_clock (u : ℝ≥0) :
    exponentialClock 1 acceptanceDecay.1 u = 1 - Real.exp (-(u : ℝ)) := by
  have heq : exponentialClock 1 acceptanceDecay.1 u =
      ∫ s in 0..(u : ℝ), Real.exp (1 * acceptanceDecay.1 s.toNNReal) := by
    rw [exponentialClock]
    erw [← intervalIntegral.integral_of_le (μ := MeasureTheory.volume) u.2]
    rfl
  rw [heq]
  calc
    (∫ s in 0..(u : ℝ), Real.exp (1 * acceptanceDecay.1 s.toNNReal)) =
        ∫ s in 0..(u : ℝ), Real.exp (-s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs0 : 0 ≤ s := by
        rcases mem_uIcc.mp hs with h | h
        · exact h.1
        · exact u.2.trans h.1
      simp [acceptanceDecay, Real.coe_toNNReal _ hs0]
    _ = 1 - Real.exp (-(u : ℝ)) := by
      rw [intervalIntegral.integral_comp_neg, integral_exp]
      simp

private lemma acceptance_decay_cap_nonneg : 0 ≤ 1 - Real.exp (-1) := by
  have h : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

private lemma acceptance_extend_continuous (T : ℝ≥0) :
    Continuous (extendToDLoc T (DLoc.restrict T acceptanceDecay)).1 := by
  change Continuous (fun u : ℝ≥0 => -(min (u : ℝ) (T : ℝ)))
  fun_prop

private lemma acceptance_decay_all (T : ℝ≥0) (H : ℝ) (hH : 0 ≤ H) :
    Tendsto (fun n => acceptanceDecayFamilyStopped n T H) atTop
      (𝓝 (acceptanceDecayStopped T H)) ∧
    Tendsto (fun n => acceptanceDecayCompactLawAt n T H) atTop
      (𝓝 (acceptanceDecayCompactLaw T H)) ∧
    Tendsto (fun n => acceptanceDecayVaryingLawAt n T H) atTop
      (𝓝 (acceptanceDecayVaryingLaw T H)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_stoppedExponentialTimeChange_of_j1_acrossLifetime T hH
      (tendsto_acceptanceDecay_restrict T)
      (fun _ _ => (continuous_neg.comp continuous_subtype_val).continuousAt)
      (fun _ _ => (continuous_neg.comp continuous_subtype_val).continuousWithinAt)
  · unfold acceptanceDecayCompactLawAt acceptanceDecayCompactLaw
    apply tendsto_probabilityMap_stoppedExpPathOn T hH
      (continuous_diracProba.continuousAt.tendsto.comp (tendsto_acceptanceDecay_restrict T))
    · simp only [diracProba, ProbabilityMeasure.coe_mk, ae_dirac_eq,
        Filter.eventually_pure]
      intro _ _
      exact (acceptance_extend_continuous T).continuousAt
    · simp only [diracProba, ProbabilityMeasure.coe_mk, ae_dirac_eq,
        Filter.eventually_pure]
      intro _ _
      exact (acceptance_extend_continuous T).continuousWithinAt
  · unfold acceptanceDecayVaryingLawAt acceptanceDecayVaryingLaw
      acceptanceDecayFamilyStopped acceptanceDecayStopped
    apply tendsto_probabilityMap_stoppedExpPath_of_j1
      (fun _ => diracProba (0 : ℕ)) (diracProba (0 : ℕ)) T hH
      (fun _ => measurable_const) measurable_const
      (tendsto_acceptanceDecay_dirac_restrict T)
    · simp only [diracProba, ProbabilityMeasure.coe_mk, ae_dirac_eq,
        Filter.eventually_pure]
      intro _ _
      exact (continuous_neg.comp continuous_subtype_val).continuousAt
    · simp only [diracProba, ProbabilityMeasure.coe_mk, ae_dirac_eq,
        Filter.eventually_pure]
      intro _ _
      exact (continuous_neg.comp continuous_subtype_val).continuousWithinAt

/-- The fixture has clock `u ↦ 1 - exp (-u)` and finite lifetime one. -/
private theorem acceptance_decay_clock_and_lifetime :
    (∀ u : ℝ≥0, exponentialClock 1 acceptanceDecay.1 u = 1 - Real.exp (-(u : ℝ))) ∧
      exponentialClockLifetime 1 acceptanceDecay.1 = 1 := by
  refine ⟨acceptance_decay_clock, ?_⟩
  rw [exponentialClockLifetime]
  apply le_antisymm
  · refine iSup_le fun u => ?_
    calc
      ENNReal.ofReal (exponentialClock 1 acceptanceDecay.1 u) ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        rw [acceptance_decay_clock]
        linarith [Real.exp_pos (-(u : ℝ))]
      _ = 1 := by simp
  · refine le_of_forall_lt fun a ha => ?_
    have hane : a ≠ ⊤ := ne_top_of_lt (ha.trans_le le_top)
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    have ha1 : a.toReal < 1 := by
      simpa using ((ENNReal.toReal_lt_toReal hane (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr ha)
    obtain ⟨r, har, hr1⟩ := exists_between ha1
    have hr0 : 0 ≤ r := ha0.trans har.le
    let hit : ℝ≥0 := Real.toNNReal (-Real.log (1 - r))
    have hhit : (hit : ℝ) = -Real.log (1 - r) := by
      apply Real.coe_toNNReal
      exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
    have hclock : exponentialClock 1 acceptanceDecay.1 hit = r := by
      rw [acceptance_decay_clock, hhit, neg_neg, Real.exp_log (by linarith)]
      ring
    calc
      a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hane).symm
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff (ha0.trans_lt har)).mpr har
      _ = ENNReal.ofReal (exponentialClock 1 acceptanceDecay.1 hit) := by rw [hclock]
      _ ≤ ⨆ u : ℝ≥0, ENNReal.ofReal (exponentialClock 1 acceptanceDecay.1 u) :=
        le_iSup (fun u => ENNReal.ofReal (exponentialClock 1 acceptanceDecay.1 u)) hit

/-- Below the cap the stopped decaying value is `1 - t`; at and above the cap it is `exp (-1)`. -/
private theorem acceptance_decay_values {H t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    (t ≤ 1 - Real.exp (-1) →
      acceptanceDecayStopped 1 H ⟨t, ht0, htH⟩ = 1 - t) ∧
    (1 - Real.exp (-1) ≤ t →
      acceptanceDecayStopped 1 H ⟨t, ht0, htH⟩ = Real.exp (-1)) := by
  constructor
  · intro ht
    let hit : ℝ≥0 := Real.toNNReal (-Real.log (1 - t))
    have ht1 : t < 1 := by
      have h := Real.exp_pos (-1)
      linarith
    have hhit : (hit : ℝ) = -Real.log (1 - t) := by
      apply Real.coe_toNNReal
      exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
    have hclock : exponentialClock 1 acceptanceDecay.1 hit = t := by
      rw [acceptance_decay_clock, hhit, neg_neg, Real.exp_log (by linarith)]
      ring
    have hloc := exponentialClockLocallyIntegrable_of_isCadlag (γ := 1) acceptanceDecay.2
    have hb : boundedExponentialClockInverse 1 acceptanceDecay.1 1 t = hit := by
      apply (strictMono_exponentialClock hloc).injective
      rw [exponentialClock_boundedExponentialClockInverse hloc 1 ht0,
        min_eq_left (by rw [acceptance_decay_clock]; exact ht), hclock]
    rw [acceptanceDecayStopped, stoppedExpPath_apply, hb]
    change Real.exp (-(hit : ℝ)) = 1 - t
    rw [hhit, neg_neg, Real.exp_log (by linarith)]
  · intro ht
    have hloc := exponentialClockLocallyIntegrable_of_isCadlag (γ := 1) acceptanceDecay.2
    have hb : boundedExponentialClockInverse 1 acceptanceDecay.1 1 t = 1 := by
      apply (strictMono_exponentialClock hloc).injective
      rw [exponentialClock_boundedExponentialClockInverse hloc 1 ht0,
        min_eq_right (by rw [acceptance_decay_clock]; exact ht)]
    rw [acceptanceDecayStopped, stoppedExpPath_apply, hb]
    rfl

/-- At the positive cap endpoint, the nonconstant decaying family exercises the deterministic,
compact-Dirac and varying-space-Dirac convergence theorems. -/
private theorem acceptance_decay_cap :
    Tendsto (fun n => acceptanceDecayFamilyStopped n 1 (1 - Real.exp (-1))) atTop
      (𝓝 (acceptanceDecayStopped 1 (1 - Real.exp (-1)))) ∧
    Tendsto (fun n => acceptanceDecayCompactLawAt n 1 (1 - Real.exp (-1))) atTop
      (𝓝 (acceptanceDecayCompactLaw 1 (1 - Real.exp (-1)))) ∧
    Tendsto (fun n => acceptanceDecayVaryingLawAt n 1 (1 - Real.exp (-1))) atTop
      (𝓝 (acceptanceDecayVaryingLaw 1 (1 - Real.exp (-1)))) := by
  exact acceptance_decay_all 1 (1 - Real.exp (-1)) acceptance_decay_cap_nonneg

/-- The same three nonconstant applications at `H = 1`, across the clock lifetime. -/
private theorem acceptance_decay_one :
    Tendsto (fun n => acceptanceDecayFamilyStopped n 1 1) atTop
      (𝓝 (acceptanceDecayStopped 1 1)) ∧
    Tendsto (fun n => acceptanceDecayCompactLawAt n 1 1) atTop
      (𝓝 (acceptanceDecayCompactLaw 1 1)) ∧
    Tendsto (fun n => acceptanceDecayVaryingLawAt n 1 1) atTop
      (𝓝 (acceptanceDecayVaryingLaw 1 1)) := by
  exact acceptance_decay_all 1 1 zero_le_one

/-- The strict lifetime premise is false at `H = 1`. -/
private theorem acceptance_decay_one_lifetime :
    ¬ ENNReal.ofReal (1 : ℝ) < exponentialClockLifetime 1 acceptanceDecay.1 := by
  rw [acceptance_decay_clock_and_lifetime.2]
  simp

/-- The same three nonconstant applications at `H = 2`, beyond the lifetime and every cap. -/
private theorem acceptance_decay_two :
    Tendsto (fun n => acceptanceDecayFamilyStopped n 1 2) atTop
      (𝓝 (acceptanceDecayStopped 1 2)) ∧
    Tendsto (fun n => acceptanceDecayCompactLawAt n 1 2) atTop
      (𝓝 (acceptanceDecayCompactLaw 1 2)) ∧
    Tendsto (fun n => acceptanceDecayVaryingLawAt n 1 2) atTop
      (𝓝 (acceptanceDecayVaryingLaw 1 2)) := by
  exact acceptance_decay_all 1 2 (by norm_num)

/-- The strict lifetime premise is false at `H = 2`. -/
private theorem acceptance_decay_two_lifetime :
    ¬ ENNReal.ofReal (2 : ℝ) < exponentialClockLifetime 1 acceptanceDecay.1 := by
  rw [acceptance_decay_clock_and_lifetime.2]
  have h : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h]
  norm_num

/-- At `H = 1`, this universally capped Dirac conclusion is exactly the corresponding `hcapped`
argument. -/
private theorem test_decay_cappedLifetime_hcapped :
    ∀ T : ℝ≥0, Tendsto (fun n => (diracProba (0 : ℕ)).map (fun _ =>
      stoppedExpPath (acceptanceDecayFamily n) 1 (acceptanceDecayFamily n).1
        (exponentialClockLocallyIntegrable_of_isCadlag (acceptanceDecayFamily n).2) T 1)) atTop
      (𝓝 ((diracProba (0 : ℕ)).map (fun _ =>
        stoppedExpPath acceptanceDecay 1 acceptanceDecay.1
          (exponentialClockLocallyIntegrable_of_isCadlag acceptanceDecay.2) T 1))) := by
  intro T
  exact (acceptance_decay_all T 1 zero_le_one).2.2

private lemma acceptance_decay_atBot : Tendsto acceptanceDecay.1 atTop atBot := by
  change Tendsto (fun u : ℝ≥0 => -(u : ℝ)) atTop atBot
  exact tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

example (Y : ℕ → ℕ → D 1 ℝ) (hY : ∀ n, Measurable (Y n))
    (hcap : ∀ ε > 0, ∃ T : ℝ≥0,
      ((diracProba (0 : ℕ)) : Measure ℕ).real {_ω |
        ε < dist (absorbedExpPath acceptanceDecay 1 acceptance_decay_atBot 1)
          (acceptanceDecayStopped T 1)} < ε ∧
      ∀ᶠ n in atTop, ((diracProba (0 : ℕ)) : Measure ℕ).real
        {ω | ε < dist (Y n ω) (acceptanceDecayFamilyStopped n T 1)} < ε) :
    Tendsto (fun n => (diracProba (0 : ℕ)).map (Y n)) atTop
      (𝓝 ((diracProba (0 : ℕ)).map (fun _ =>
        absorbedExpPath acceptanceDecay 1 acceptance_decay_atBot 1))) := by
  exact tendsto_absorbedExpPath (fun _ => diracProba (0 : ℕ)) (diracProba (0 : ℕ))
    zero_le_one Y (fun n T _ => acceptanceDecayFamilyStopped n T 1) hY
    (fun n T => measurable_stoppedExpPath measurable_const 1 T 1)
    measurable_const (fun _ => acceptance_decay_atBot)
    test_decay_cappedLifetime_hcapped hcap

/-- At zero raw cap every output value is initial; at zero output horizon the unique value is
initial. Both deterministic convergence runs use the nonconstant decaying family. -/
private theorem acceptance_decay_boundaries :
    (∀ t : Set.Icc (0 : ℝ) (2 : ℝ), acceptanceDecayStopped 0 2 t = 1) ∧
    (∀ t : Set.Icc (0 : ℝ) (0 : ℝ), acceptanceDecayStopped 1 0 t = 1) ∧
    Tendsto (fun n => acceptanceDecayFamilyStopped n 0 2) atTop
      (𝓝 (acceptanceDecayStopped 0 2)) ∧
    Tendsto (fun n => acceptanceDecayFamilyStopped n 1 0) atTop
      (𝓝 (acceptanceDecayStopped 1 0)) := by
  refine ⟨?_, ?_, (acceptance_decay_all 0 2 (by norm_num)).1,
    (acceptance_decay_all 1 0 le_rfl).1⟩
  · intro t
    rw [acceptanceDecayStopped, stoppedExpPath_apply,
      boundedExponentialClockInverse_zero_horizon]
    change Real.exp (-(0 : ℝ)) = 1
    simp
  · intro t
    have ht : (t : ℝ) = 0 := le_antisymm t.2.2 t.2.1
    rw [acceptanceDecayStopped, stoppedExpPath_apply]
    have hb : boundedExponentialClockInverse 1 acceptanceDecay.1 1 t.1 = 0 := by
      rw [ht, boundedExponentialClockInverse, exponentialClockInverse_of_nonpos
        (exponentialClockLocallyIntegrable_of_isCadlag acceptanceDecay.2) le_rfl]
      simp
    rw [hb]
    change Real.exp (-(0 : ℝ)) = 1
    simp

end BGW.Probability.TimeChange
