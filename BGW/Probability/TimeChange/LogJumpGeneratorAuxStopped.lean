/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxCore
public import BGW.Probability.TimeChange.LampertiAssembly

/-!
# Stopped rates for [BertoinKortchemski2016] data

Stopping finitely many low-state rates preserves validity and the A1/A2 hypotheses of
[BertoinKortchemski2016].
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

/-- Replace the rates by the existing stopped Lamperti rates, retaining all other data. -/
def stoppedRateData (data : LogJumpGeneratorData) (M : ℕ) : LogJumpGeneratorData :=
  {data with a := stoppedLampertiRate data.a M}

/-- Stopping finitely many low-state rates preserves validity. -/
theorem valid_stoppedRateData (data : LogJumpGeneratorData) (hdata : data.Valid) (M : ℕ) :
    (stoppedRateData data M).Valid := by
  refine ⟨hdata.1, hdata.2.1, ?_, ?_, hdata.2.2.2.2⟩
  · intro j
    by_cases h : M < j <;>
      simp [stoppedRateData, stoppedLampertiRate, h, hdata.2.2.1 j]
  · filter_upwards [hdata.2.2.2.1, eventually_gt_atTop M] with j hj hMj
    simpa [stoppedRateData, stoppedLampertiRate_of_lt hMj] using hj

/-- A1 is preserved by stopping at a fixed level. -/
theorem scaledJumpRatioVagueConvergence_stopped (data : LogJumpGeneratorData) (hA1 : scaledJumpRatioVagueConvergence data) (M : ℕ) :
    scaledJumpRatioVagueConvergence (stoppedRateData data M) := by
  intro f hf
  apply (hA1 f hf).congr'
  filter_upwards [eventually_gt_atTop M] with n hn
  simp [stoppedRateData, stoppedLampertiRate_of_lt hn]

/-- A2 is preserved by stopping at a fixed level. -/
theorem scaledTruncatedLogJumpMomentsConverge_stopped (data : LogJumpGeneratorData) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (M : ℕ) :
    scaledTruncatedLogJumpMomentsConverge (stoppedRateData data M) := by
  constructor
  · apply hA2.1.congr'
    filter_upwards [eventually_gt_atTop M] with n hn
    simp [stoppedRateData, stoppedLampertiRate_of_lt hn]
  · apply hA2.2.congr'
    filter_upwards [eventually_gt_atTop M] with n hn
    simp [stoppedRateData, stoppedLampertiRate_of_lt hn]


end BGW.Probability.TimeChange
