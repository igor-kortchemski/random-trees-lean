/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.Measurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import all BGW.Probability.Levy.CompactCadlagLawAuxLimits

/-!
# Compact-horizon càdlàg realization

Every weakly continuous real convolution semigroup is realized on each horizon `[0, n+1]` by a
zero-start càdlàg process law with independent increments and stationary increment laws.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Probability.Levy

/-- For every `n : ℕ`, on `[0,n+1]`, a weakly continuous real convolution semigroup `ν` has a
zero-start càdlàg law with independent increments, whose increment from `s` to `t` has law
`ν (t - s)`. -/
theorem exists_compact_cadlag_convolution_law
    (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) :
    ∀ n : ℕ, ∃ P : ProbabilityMeasure (D ((n : ℝ) + 1) ℝ),
      (P : Measure _).map (fun (p : D ((n : ℝ) + 1) ℝ) =>
        p ⟨0, le_rfl, by positivity⟩) = Measure.dirac 0 ∧
      HasIndepIncrements (fun t (p : D ((n : ℝ) + 1) ℝ) => p t) (P : Measure _) ∧
      ∀ s t : Set.Icc (0 : ℝ) ((n : ℝ) + 1), s ≤ t →
        (P : Measure _).map (fun (p : D ((n : ℝ) + 1) ℝ) =>
          p t - p s) =
          (ν ((⟨t, t.2.1⟩ : ℝ≥0) - (⟨s, s.2.1⟩ : ℝ≥0)) : Measure ℝ) := by
  intro n
  let T : ℝ≥0 := ⟨(n : ℝ) + 1, by positivity⟩
  have hT : (0 : ℝ) < T := by change (0 : ℝ) < (n : ℝ) + 1; positivity
  obtain ⟨P, r, hr, hP⟩ := CompactCadlagLaw.exists_limit_stepPathLaw hzero hadd hcont T hT
  have hvec {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) (T : ℝ)) (ht : Monotone t) :
      P.map (incrementsMap t) = ProbabilityMeasure.pi (fun i : Fin k =>
        ν (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩)) :=
    CompactCadlagLaw.map_increments_of_tendsto hzero hadd hcont hr.tendsto_atTop hP t ht
  have hone {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) (T : ℝ))
      (ht : Monotone t) (i : Fin k) :
      (P : Measure _).map (fun (p : D (T : ℝ) ℝ) => p (t i.succ) - p (t i.castSucc)) =
        (ν (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩) :
          Measure ℝ) := by
    calc
      (P : Measure _).map (fun (p : D (T : ℝ) ℝ) => p (t i.succ) - p (t i.castSucc)) =
          ((P : Measure _).map (incrementsMap t)).map (fun x => x i) :=
        (Measure.map_map (measurable_pi_apply i) (measurable_incrementsMap t)).symm
      _ = ((P.map (incrementsMap t) : ProbabilityMeasure (Fin k → ℝ)) :
          Measure (Fin k → ℝ)).map (fun x => x i) := rfl
      _ = (Measure.pi (fun j : Fin k =>
          (ν (⟨t j.succ, (t j.succ).2.1⟩ - ⟨t j.castSucc, (t j.castSucc).2.1⟩) :
            Measure ℝ))).map (fun x => x i) := congrArg (fun Q :
            ProbabilityMeasure (Fin k → ℝ) =>
            (Q : Measure _).map (fun (x : Fin k → ℝ) => x i)) (hvec t ht)
      _ = (ν (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩) :
          Measure ℝ) := by simp [Measure.pi_map_eval]
  change ∃ P : ProbabilityMeasure (D (T : ℝ) ℝ), _
  refine ⟨P, CompactCadlagLaw.map_eval_zero_of_tendsto (ν := ν) hT hP, ?_, ?_⟩
  · exact CompactCadlagLaw.hasIndepIncrements_of_map_increments ν hvec
  · intro s t hst
    let u : Fin (1 + 1) → Set.Icc (0 : ℝ) (T : ℝ) := ![s, t]
    have hu : Monotone u := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [u] at *
      all_goals first | exact le_rfl | exact hst
    exact hone u hu (0 : Fin 1)

end BGW.Probability.Levy
