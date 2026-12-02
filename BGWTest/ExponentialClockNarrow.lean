/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.ExponentialClock
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Narrow exponential-clock consumer

This consumer exercises the joint measurability interfaces and evaluates the clock for the
path `s ↦ -s`, whose exponential clock is `u ↦ 1 - exp (-u)`.
-/
@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BGW.Probability.TimeChange

private noncomputable def decayingPath (s : ℝ≥0) : ℝ := -(s : ℝ)

private noncomputable def decayingClockInverse (t : ℝ) : ℝ≥0∞ :=
  exponentialClockInverse 1 decayingPath t

private noncomputable def decayingAbsorbedTimeChange (t : ℝ) : ℝ :=
  absorbedExponentialTimeChange 1 decayingPath t

private lemma continuous_decayingPath : Continuous decayingPath := by
  exact continuous_neg.comp continuous_subtype_val

private lemma decayingLocallyIntegrable : exponentialClockLocallyIntegrable 1 decayingPath :=
  exponentialClockLocallyIntegrable_of_continuous continuous_decayingPath

private lemma exponentialClock_decayingPath (u : ℝ≥0) :
    exponentialClock 1 decayingPath u = 1 - Real.exp (-(u : ℝ)) := by
  have heq : EqOn (fun s : ℝ => Real.exp (1 * decayingPath s.toNNReal))
      (fun s => Real.exp (-s)) (Set.uIcc (0 : ℝ) (u : ℝ)) := by
    intro s hs
    have hs0 : 0 ≤ s := by
      rcases mem_uIcc.mp hs with h | h
      · exact h.1
      · exact u.2.trans h.1
    simp only [one_mul, decayingPath, Real.coe_toNNReal _ hs0]
  calc
    exponentialClock 1 decayingPath u =
        ∫ s in 0..(u : ℝ), Real.exp (1 * decayingPath s.toNNReal) := by
      rw [exponentialClock]
      erw [← intervalIntegral.integral_of_le (μ := volume) u.2]
      rfl
    _ = ∫ s in 0..(u : ℝ), Real.exp (-s) := intervalIntegral.integral_congr heq
    _ = 1 - Real.exp (-(u : ℝ)) := by
      rw [intervalIntegral.integral_comp_neg, integral_exp]
      simp

private noncomputable def decayingHitTime (r : ℝ) : ℝ≥0 :=
  Real.toNNReal (-Real.log (1 - r))

private lemma decayingHitTime_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (decayingHitTime r : ℝ) = -Real.log (1 - r) := by
  apply Real.coe_toNNReal
  exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))

private lemma exponentialClock_decayingHitTime {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    exponentialClock 1 decayingPath (decayingHitTime r) = r := by
  rw [exponentialClock_decayingPath, decayingHitTime_eq hr0 hr1, neg_neg,
    Real.exp_log (by linarith)]
  ring

private lemma decayingLifetime : exponentialClockLifetime 1 decayingPath = 1 := by
  rw [exponentialClockLifetime]
  apply le_antisymm
  · refine iSup_le fun u => ?_
    calc
      ENNReal.ofReal (exponentialClock 1 decayingPath u) ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        rw [exponentialClock_decayingPath]
        linarith [Real.exp_pos (-(u : ℝ))]
      _ = 1 := by simp
  · refine le_of_forall_lt fun a ha => ?_
    have hane : a ≠ ⊤ := ne_top_of_lt (ha.trans_le le_top)
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    have ha1 : a.toReal < 1 := by
      simpa using ((ENNReal.toReal_lt_toReal hane (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr ha)
    obtain ⟨r, har, hr1⟩ := exists_between ha1
    have hr0 : 0 ≤ r := ha0.trans har.le
    calc
      a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hane).symm
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff (ha0.trans_lt har)).mpr har
      _ = ENNReal.ofReal (exponentialClock 1 decayingPath (decayingHitTime r)) := by
        rw [exponentialClock_decayingHitTime hr0 hr1]
      _ ≤ ⨆ u : ℝ≥0, ENNReal.ofReal (exponentialClock 1 decayingPath u) :=
        le_iSup (fun u => ENNReal.ofReal (exponentialClock 1 decayingPath u)) (decayingHitTime r)

private lemma decayingClockInverse_eq_top {t : ℝ} (ht : 1 ≤ t) :
    decayingClockInverse t = ⊤ := by
  rw [decayingClockInverse, exponentialClockInverse]
  have hempty : {u : ℝ≥0 | t < exponentialClock 1 decayingPath u} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hu1 : exponentialClock 1 decayingPath u < 1 := by
      rw [exponentialClock_decayingPath]
      linarith [Real.exp_pos (-(u : ℝ))]
    exact (lt_irrefl _ ((hu1.trans_le ht).trans hu))
  rw [hempty]
  simp

private lemma decayingClockInverse_one : decayingClockInverse 1 = ⊤ :=
  decayingClockInverse_eq_top le_rfl

private lemma decayingAbsorbed_one : decayingAbsorbedTimeChange 1 = 0 := by
  apply absorbedExponentialTimeChange_eq_zero
  rw [decayingLifetime]
  simp

private lemma decayingClockInverse_of_lt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    decayingClockInverse t = ENNReal.ofReal (-Real.log (1 - t)) := by
  have h := exponentialClockInverse_clock decayingLocallyIntegrable (decayingHitTime t)
  rw [exponentialClock_decayingHitTime ht0 ht1] at h
  simpa only [decayingClockInverse, decayingHitTime, ENNReal.ofReal] using h

private lemma decayingBelowLifetime {t : ℝ} (ht1 : t < 1) :
    ENNReal.ofReal t < exponentialClockLifetime 1 decayingPath := by
  rw [decayingLifetime]
  simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht1

private lemma decayingAbsorbed_of_nonneg {t : ℝ} (ht0 : 0 ≤ t) :
    decayingAbsorbedTimeChange t = max (1 - t) 0 := by
  by_cases ht1 : t < 1
  · rw [decayingAbsorbedTimeChange,
      absorbedExponentialTimeChange_eq_exp (decayingBelowLifetime ht1),
      show exponentialClockInverse 1 decayingPath t = ENNReal.ofReal (-Real.log (1 - t)) from
        decayingClockInverse_of_lt ht0 ht1, max_eq_left (by linarith : 0 ≤ 1 - t)]
    change Real.exp (-(decayingHitTime t : ℝ)) = 1 - t
    rw [decayingHitTime_eq ht0 ht1, neg_neg, Real.exp_log (by linarith)]
  · have ht1' : 1 ≤ t := le_of_not_gt ht1
    rw [decayingAbsorbedTimeChange]
    apply (absorbedExponentialTimeChange_eq_zero ?_).trans
    · symm
      exact max_eq_right (by linarith : 1 - t ≤ 0)
    · rw [decayingLifetime]
      simpa using (ENNReal.ofReal_le_ofReal ht1')

private lemma decayingBounded_zero (t : ℝ) :
    boundedExponentialClockInverse 1 decayingPath 0 t = 0 := by
  exact boundedExponentialClockInverse_zero_horizon 1 decayingPath t

private lemma decayingStopped_zero (t : ℝ) :
    stoppedExponentialTimeChange 1 decayingPath 0 t = 1 := by
  rw [stoppedExponentialTimeChange_zero_horizon]
  simp [decayingPath]

private lemma decayingClockInverse_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    decayingClockInverse t = 0 := by
  exact exponentialClockInverse_of_nonpos decayingLocallyIntegrable ht

private lemma decayingAbsorbed_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    decayingAbsorbedTimeChange t = 1 := by
  rw [decayingAbsorbedTimeChange,
    absorbedExponentialTimeChange_of_nonpos decayingLocallyIntegrable ht]
  simp [decayingPath]

private lemma decayingBounded_of_one_le (T : ℝ≥0) {t : ℝ} (ht : 1 ≤ t) :
    boundedExponentialClockInverse 1 decayingPath T t = T := by
  rw [boundedExponentialClockInverse]
  change (min (decayingClockInverse t) (T : ℝ≥0∞)).toNNReal = T
  rw [decayingClockInverse_eq_top ht]
  simp

private lemma decayingStopped_of_one_le (T : ℝ≥0) {t : ℝ} (ht : 1 ≤ t) :
    stoppedExponentialTimeChange 1 decayingPath T t = Real.exp (-(T : ℝ)) := by
  rw [stoppedExponentialTimeChange, decayingBounded_of_one_le T ht]
  rfl

private lemma decayingBounded_two_one :
    boundedExponentialClockInverse 1 decayingPath 2 1 = 2 :=
  decayingBounded_of_one_le 2 le_rfl

private lemma decayingStopped_two_one :
    stoppedExponentialTimeChange 1 decayingPath 2 1 = Real.exp (-2) := by
  exact decayingStopped_of_one_le 2 le_rfl

private lemma decayingBounded_of_lt (T : ℝ≥0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hT : ENNReal.ofReal (-Real.log (1 - t)) ≤ (T : ℝ≥0∞)) :
    boundedExponentialClockInverse 1 decayingPath T t =
      (ENNReal.ofReal (-Real.log (1 - t))).toNNReal := by
  rw [boundedExponentialClockInverse]
  change (min (decayingClockInverse t) (T : ℝ≥0∞)).toNNReal = _
  rw [decayingClockInverse_of_lt ht0 ht1, min_eq_left hT]

private lemma measurable_decayingPath : Measurable (fun p : Unit × ℝ≥0 => decayingPath p.2) :=
  (continuous_decayingPath.comp continuous_snd).measurable

private lemma measurable_decay_clock :
    Measurable (fun p : Unit × ℝ≥0 => exponentialClock 1 decayingPath p.2) :=
  measurable_exponentialClock (ξ := fun _ : Unit => decayingPath) measurable_decayingPath

private lemma measurable_decay_clockInverse :
    Measurable (fun p : Unit × ℝ => decayingClockInverse p.2) :=
  measurable_exponentialClockInverse (ξ := fun _ : Unit => decayingPath)
    measurable_decayingPath (fun _ => decayingLocallyIntegrable)

private lemma measurable_decay_clockLifetime :
    Measurable (fun _ : Unit => exponentialClockLifetime 1 decayingPath) :=
  measurable_exponentialClockLifetime (ξ := fun _ : Unit => decayingPath)
    measurable_decayingPath (fun _ => decayingLocallyIntegrable)

private lemma measurable_decay_boundedClockInverse (T : ℝ≥0) :
    Measurable (fun p : Unit × ℝ =>
      boundedExponentialClockInverse 1 decayingPath T p.2) :=
  measurable_boundedExponentialClockInverse (ξ := fun _ : Unit => decayingPath)
    measurable_decayingPath (fun _ => decayingLocallyIntegrable) T

private lemma measurable_decay_stoppedTimeChange (T : ℝ≥0) :
    Measurable (fun p : Unit × ℝ => stoppedExponentialTimeChange 1 decayingPath T p.2) :=
  measurable_stoppedExponentialTimeChange (ξ := fun _ : Unit => decayingPath)
    measurable_decayingPath (fun _ => decayingLocallyIntegrable) T

private lemma measurable_decay_absorbedTimeChange :
    Measurable (fun p : Unit × ℝ => decayingAbsorbedTimeChange p.2) :=
  measurable_absorbedExponentialTimeChange (ξ := fun _ : Unit => decayingPath)
    measurable_decayingPath (fun _ => decayingLocallyIntegrable)

end BGW.Probability.TimeChange
