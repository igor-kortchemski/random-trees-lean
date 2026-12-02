/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxLevy
public import BGW.Skorokhod.MeasurableLaws

/-!
# Assembly of local path laws from compatible fixed horizons

A compatible family of real fixed-horizon probability laws determines a unique local path law
with exactly those restrictions.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

/-- Measurable compatible fixed-horizon laws assemble uniquely into a local path law. -/
theorem exists_unique_localProcessLaw (R : ∀ T : ℝ≥0, ProbabilityMeasure (D (T : ℝ) ℝ))
    (hR : ∀ S T : ℝ≥0, ∀ h : (S : ℝ) ≤ (T : ℝ),
      (R T).map (BGW.Skorokhod.restrict h) = R S) :
    ∃! μ : ProbabilityMeasure DLoc, ∀ T : ℝ≥0, μ.map (DLoc.restrict T) = R T := by
  classical
  let P : ∀ m : ℕ,
      ProbabilityMeasure (D (↑(⟨(m : ℝ) + 1, by positivity⟩ : ℝ≥0)) ℝ) := fun m =>
    R ⟨(m : ℝ) + 1, by positivity⟩
  have hP : ∀ m, (P (m + 1)).map
      (BGW.Skorokhod.restrict (strictMono_succHorizon.monotone (Nat.le_succ m))) = P m := by
    intro m
    exact hR
        ⟨(m : ℝ) + 1, by positivity⟩ ⟨((m + 1 : ℕ) : ℝ) + 1, by positivity⟩
        (show (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) + 1 by push_cast; norm_num)
  let hex := exists_unique_compatiblePathLaw (fun m : ℕ => (m : ℝ) + 1)
    strictMono_succHorizon (fun m => by positivity) P hP
  let Q : ProbabilityMeasure
      (CompatiblePaths (fun m : ℕ => (m : ℝ) + 1) strictMono_succHorizon) :=
    Classical.choose hex.exists
  have hQ := Classical.choose_spec hex.exists
  let μ : ProbabilityMeasure DLoc := Q.map DLoc.measurableEquivCompatible.symm
  have hμNat (m : ℕ) : (μ : Measure DLoc).map
      (DLoc.restrict ⟨(m : ℝ) + 1, by positivity⟩) =
        (P m : Measure (D (↑(⟨(m : ℝ) + 1, by positivity⟩ : ℝ≥0)) ℝ)) := by
    dsimp [μ]
    erw [Measure.map_map (DLoc.measurable_restrict _)
      DLoc.measurableEquivCompatible.symm.measurable]
    have hfun : DLoc.restrict ⟨(m : ℝ) + 1, by positivity⟩ ∘
        DLoc.measurableEquivCompatible.symm = CompatiblePaths.coord m := by
      funext q
      apply BGW.Skorokhod.ext
      intro t
      exact DLoc.restrict_glue q m t
    rw [hfun]
    exact hQ m
  have hμ : ∀ T : ℝ≥0, μ.map (DLoc.restrict T) =
      R T := by
    intro T
    let m : ℕ := ⌈(T : ℝ)⌉₊
    let N : ℝ≥0 := ⟨(m : ℝ) + 1, by positivity⟩
    have hTN : T ≤ N := by
      change (T : ℝ) ≤ (m : ℝ) + 1
      exact (Nat.le_ceil _).trans (by linarith)
    apply ProbabilityMeasure.toMeasure_injective
    have hcomp : (μ : Measure DLoc).map (DLoc.restrict T) =
        ((μ : Measure DLoc).map (DLoc.restrict N)).map
          (BGW.Skorokhod.restrict hTN) := by
      erw [Measure.map_map (BGW.Skorokhod.measurable_restrict hTN)
        (DLoc.measurable_restrict N)]
      apply Measure.map_congr
      filter_upwards [] with f
      exact (DLoc.restrict_restrict hTN f).symm
    have hnat : ((μ : Measure DLoc).map (DLoc.restrict N)).map
        (BGW.Skorokhod.restrict hTN) =
          (P m : Measure (D (↑(⟨(m : ℝ) + 1, by positivity⟩ : ℝ≥0)) ℝ)).map
            (BGW.Skorokhod.restrict hTN) := by
      erw [hμNat m]
      rfl
    have hlim : (P m : Measure (D (↑(⟨(m : ℝ) + 1, by positivity⟩ : ℝ≥0)) ℝ)).map
        (BGW.Skorokhod.restrict hTN) = (R T : Measure (D (T : ℝ) ℝ)) := by
      exact congrArg ProbabilityMeasure.toMeasure (hR T N hTN)
    exact hcomp.trans (hnat.trans hlim)
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  apply ProbabilityMeasure.toMeasure_injective
  apply DLoc.measure_ext_of_restrict
  intro m
  exact congrArg ProbabilityMeasure.toMeasure ((hν m).trans (hμ m).symm)


end LogJumpApproximation
end BGW.Probability.TimeChange
