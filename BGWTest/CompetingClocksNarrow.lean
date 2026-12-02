/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompetingClocks
import all BGW.Probability.CompetingClocksAuxCore

/-!
# Narrow consumer for competing exponential clocks

These examples check deterministic clock updates, freshness, residual products, exit kernels,
and the direct-versus-Markov trajectory coupling in small finite specifications.
-/

@[expose] public section

noncomputable section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {C L : Type*}

/- Narrow test fixture data and checks; none belongs to the maintained public API. -/

/-- Initial active labels for the `Fin 4` cancellation/fresh-activation fixture. -/
private def acceptanceCompetingClockInitialActive : Finset (Fin 4) := {0, 1, 2}

/-- Active labels after label `0` wins the `Fin 4` fixture's first race. -/
private def acceptanceCompetingClockNextActive : Finset (Fin 4) := {2, 3}

/-- A four-label specification whose other first winners and second-jump targets absorb. -/
private def acceptanceCompetingClockSpec : CompetingClockSpec (Fin 5) (Fin 4) where
  rate _ := 1
  rate_pos _ := by norm_num
  active c :=
    if c = 0 then acceptanceCompetingClockInitialActive
    else if c = 1 then acceptanceCompetingClockNextActive else ∅
  next c l :=
    if c = 0 ∧ l = 0 then 1
    else if c = 0 ∧ l = 1 then 2
    else if c = 0 ∧ l = 2 then 3 else 4

/-- Source clocks `(2,4,6,7)` for the `Fin 4` test fixture. -/
private def acceptanceCompetingClockSources : Fin 4 → ℝ := ![2, 4, 6, 7]

/-- The winning holding time for `acceptanceCompetingClockSources` is two. -/
private def acceptanceCompetingClockHold : ℝ := 2

/-- Expected residual `(0,0,4,7)` after the `Fin 4` fixture's first jump. -/
private def acceptanceCompetingClockExpectedResidual : Fin 4 → ℝ := ![0, 0, 4, 7]

/-- A nonabsorbing self-loop that reactivates its just-spent label. -/
private def acceptanceCompetingClockSelfLoopSpec : CompetingClockSpec (Fin 1) (Fin 1) where
  rate _ := 1
  rate_pos _ := by norm_num
  active _ := {0}
  next _ _ := 0

/-- The self-loop violates the repaired freshness condition on its generated initial memory. -/
private theorem acceptanceCompetingClockSelfLoop_not_freshAt :
    ¬ acceptanceCompetingClockSelfLoopSpec.FreshAt 0 {0} := by
  simp [CompetingClockSpec.FreshAt, acceptanceCompetingClockSelfLoopSpec]

/-- Consequently, the negative self-loop fixture does not satisfy trajectory freshness. -/
private theorem acceptanceCompetingClockSelfLoop_not_fresh :
    ¬ acceptanceCompetingClockSelfLoopSpec.Fresh 0 := by
  intro h
  exact acceptanceCompetingClockSelfLoop_not_freshAt (h (fun _ => (0 : ℝ)) 0)


private def acceptanceOneClockSpec : CompetingClockSpec (Fin 2) (Fin 1) where
  rate _ := 2
  rate_pos _ := by norm_num
  active c := if c = 0 then {0} else ∅
  next _ _ := 1

private theorem acceptanceOneClock_fresh : acceptanceOneClockSpec.Fresh 0 := by
  apply acceptanceOneClockSpec.fresh_of_invariant 0 (fun c u => c = 0 → u = {0})
  · simp [acceptanceOneClockSpec]
  · decide
  · decide

private theorem acceptance_normalized_dirac {α : Type*} [MeasurableSpace α]
    {r : ℝ≥0∞} (h0 : r ≠ 0) (ht : r ≠ ∞) (a : α) :
    r⁻¹ • r • Measure.dirac a = Measure.dirac a := by
  rw [smul_smul, ENNReal.inv_mul_cancel h0 ht, one_smul]

example : competingClockExitKernel acceptanceOneClockSpec 0 =
    (expMeasure 2).prod (Measure.dirac 1) := by
  rw [competingClockExitKernel_apply]
  norm_num [acceptanceOneClockSpec, competingClockTotalRate, competingClockNextMeasure,
    ENNReal.ofReal_ofNat]
  rw [acceptance_normalized_dirac (by norm_num) (by simp)]

example : ((competingClockExitKernel acceptanceOneClockSpec 0).map Prod.fst) =
    expMeasure 2 := by
  rw [competingClockExitKernel_map_fst]
  norm_num [acceptanceOneClockSpec, competingClockTotalRate]

example : ((competingClockExitKernel acceptanceOneClockSpec 0).map Prod.snd) =
    Measure.dirac 1 := by
  rw [competingClockExitKernel_map_snd]
  norm_num [acceptanceOneClockSpec, competingClockNextMeasure, competingClockTotalRate,
    ENNReal.ofReal_ofNat]
  exact acceptance_normalized_dirac (by norm_num) (by simp) 1

example : (competingClockSourceLaw acceptanceOneClockSpec).map
      (fun ξ => competingClockTrajectory acceptanceOneClockSpec 0 ξ 1) =
    competingClockExitKernel acceptanceOneClockSpec 0 :=
  competingClockFirstJumpLaw acceptanceOneClockSpec 0

example : competingClockExitKernel acceptanceOneClockSpec 1 = Measure.dirac (0, 1) := by
  rw [competingClockExitKernel_apply]
  simp [acceptanceOneClockSpec]

private theorem acceptanceOneClock_first_state (ξ : Fin 1 → ℝ) :
    (competingClockTrajectory acceptanceOneClockSpec 0 ξ 1).2 = 1 := by
  let w : ↥(acceptanceOneClockSpec.active
    (competingClockTrajectory acceptanceOneClockSpec 0 ξ 0).2) :=
    ⟨0, by simp [competingClockTrajectory_zero, acceptanceOneClockSpec]⟩
  have hw : (fun j : ↥(acceptanceOneClockSpec.active
    (competingClockTrajectory acceptanceOneClockSpec 0 ξ 0).2) =>
      competingClockResidual acceptanceOneClockSpec 0 ξ 0 j) ∈ clockWins w := by
    intro j hj
    exact (hj (Subsingleton.elim j w)).elim
  have hs := competingClockResidual_succ_of_clockWins acceptanceOneClockSpec 0
    acceptanceOneClock_fresh ξ 0 w hw
  dsimp only at hs
  have h := congrArg Prod.snd hs.1
  simpa [acceptanceOneClockSpec] using h

example (ξ : Fin 1 → ℝ) (k : ℕ) :
    competingClockTrajectory acceptanceOneClockSpec 0 ξ (1 + 1 + k) =
      (0, (competingClockTrajectory acceptanceOneClockSpec 0 ξ 1).2) := by
  apply competingClockTrajectory_absorbing
  rw [acceptanceOneClock_first_state]
  simp [acceptanceOneClockSpec]

example : competingClockLaw acceptanceOneClockSpec 0 =
    competingClockRateLaw acceptanceOneClockSpec 0 :=
  competingClockLaw_eq_rateLaw acceptanceOneClockSpec 0 acceptanceOneClock_fresh

private theorem acceptanceCompetingClock_fresh : acceptanceCompetingClockSpec.Fresh 0 := by
  let I : Fin 5 → Finset (Fin 4) → Prop := fun c u =>
    (c = 0 → u = acceptanceCompetingClockInitialActive) ∧
      (c = 1 → u = Finset.univ)
  apply acceptanceCompetingClockSpec.fresh_of_invariant 0 I
  · simp [I, acceptanceCompetingClockSpec]
  · decide
  · decide

private def acceptanceCompetingClockWinnerZero :
    ↥(acceptanceCompetingClockSpec.active
      (competingClockTrajectory acceptanceCompetingClockSpec 0
        acceptanceCompetingClockSources 0).2) :=
  ⟨0, by
    simp [competingClockTrajectory_zero, acceptanceCompetingClockSpec,
      acceptanceCompetingClockInitialActive]⟩

private theorem acceptanceCompetingClock_zero_wins :
    (fun j : ↥(acceptanceCompetingClockSpec.active
      (competingClockTrajectory acceptanceCompetingClockSpec 0
        acceptanceCompetingClockSources 0).2) =>
      competingClockResidual acceptanceCompetingClockSpec 0
        acceptanceCompetingClockSources 0 j) ∈ clockWins acceptanceCompetingClockWinnerZero := by
  intro j hj
  have hj0 : (j : Fin 4) ≠ 0 := fun h => hj (Subtype.ext h)
  have hlt (l : Fin 4) : l ≠ 0 →
      acceptanceCompetingClockSources 0 < acceptanceCompetingClockSources l := by
    fin_cases l <;> norm_num [acceptanceCompetingClockSources]
  have hwin : (acceptanceCompetingClockWinnerZero : Fin 4) = 0 := rfl
  simpa only [competingClockResidual_zero, hwin] using hlt j hj0

private theorem acceptanceCompetingClock_first_jump :
    competingClockTrajectory acceptanceCompetingClockSpec 0 acceptanceCompetingClockSources 1 =
      (acceptanceCompetingClockHold, 1) := by
  have hs := competingClockResidual_succ_of_clockWins acceptanceCompetingClockSpec 0
    acceptanceCompetingClock_fresh acceptanceCompetingClockSources 0
    acceptanceCompetingClockWinnerZero
    acceptanceCompetingClock_zero_wins
  dsimp only at hs
  have hwin : (acceptanceCompetingClockWinnerZero : Fin 4) = 0 := rfl
  rw [hs.1, hwin, competingClockResidual_zero, competingClockTrajectory_zero];
    norm_num [acceptanceCompetingClockSources, acceptanceCompetingClockSpec,
      acceptanceCompetingClockHold]

private theorem acceptanceCompetingClock_first_residual :
    ∀ l, competingClockResidual acceptanceCompetingClockSpec 0
    acceptanceCompetingClockSources 1 l = acceptanceCompetingClockExpectedResidual l := by
  have hs := competingClockResidual_succ_of_clockWins acceptanceCompetingClockSpec 0
    acceptanceCompetingClock_fresh acceptanceCompetingClockSources 0
    acceptanceCompetingClockWinnerZero acceptanceCompetingClock_zero_wins
  dsimp only at hs
  have hwin : (acceptanceCompetingClockWinnerZero : Fin 4) = 0 := rfl
  have hnext : acceptanceCompetingClockSpec.next 0 0 = 1 := by decide
  have hused : acceptanceCompetingClockSpec.active 0 ∪
      Finset.univ.biUnion (fun i : Fin 1 => acceptanceCompetingClockSpec.active
        (competingClockPrefix acceptanceCompetingClockSpec 0 acceptanceCompetingClockSources
          1 i).2) = Finset.univ := by
    rw [show (Finset.univ : Finset (Fin 1)) = {0} from Finset.univ_unique,
      Finset.singleton_biUnion, competingClockPrefix_apply]
    change acceptanceCompetingClockSpec.active 0 ∪ acceptanceCompetingClockSpec.active
      (competingClockTrajectory acceptanceCompetingClockSpec 0
        acceptanceCompetingClockSources 1).2 = Finset.univ
    rw [acceptanceCompetingClock_first_jump]
    decide
  intro l
  rw [hs.2 l, hwin, competingClockTrajectory_zero, hnext, hused]
  simp only [competingClockResidual_zero]
  fin_cases l <;> norm_num [acceptanceCompetingClockSpec, acceptanceCompetingClockInitialActive,
    acceptanceCompetingClockNextActive, acceptanceCompetingClockSources,
    acceptanceCompetingClockExpectedResidual]

example : competingClockResidual acceptanceCompetingClockSpec 0
    acceptanceCompetingClockSources 1 1 = 0 := by
  simpa [acceptanceCompetingClockExpectedResidual] using
    acceptanceCompetingClock_first_residual 1

example : competingClockResidual acceptanceCompetingClockSpec 0
    acceptanceCompetingClockSources 1 2 = 4 := by
  simpa [acceptanceCompetingClockExpectedResidual] using
    acceptanceCompetingClock_first_residual 2

example : competingClockResidual acceptanceCompetingClockSpec 0
    acceptanceCompetingClockSources 1 3 = 7 := by
  simpa [acceptanceCompetingClockExpectedResidual] using
    acceptanceCompetingClock_first_residual 3

private theorem acceptance_residualLaw_map_eval [Fintype L] [LinearOrder L]
    (S : CompetingClockSpec C L) (c : C) (used : Finset L) (l : L) :
    (competingClockResidualLaw S c used).map (fun ρ => ρ l) =
      if l ∈ S.active c ∨ l ∉ used then expMeasure (S.rate l) else Measure.dirac 0 := by
  let μ : L → Measure ℝ := fun j =>
    if j ∈ S.active c ∨ j ∉ used then expMeasure (S.rate j) else Measure.dirac 0
  let _ : ∀ j, IsProbabilityMeasure (μ j) := fun j => by
    dsimp only [μ]
    split_ifs
    · exact isProbabilityMeasure_expMeasure (S.rate_pos j)
    · infer_instance
  exact (measurePreserving_eval μ l).map_eq

example : ((competingClockResidualLaw acceptanceCompetingClockSpec 1 Finset.univ).map
    (fun ρ => ρ 1)) = Measure.dirac 0 := by
  rw [acceptance_residualLaw_map_eval]
  norm_num [acceptanceCompetingClockSpec, acceptanceCompetingClockNextActive]

example : competingClockLaw acceptanceCompetingClockSpec 0 =
    competingClockRateLaw acceptanceCompetingClockSpec 0 :=
  competingClockLaw_eq_rateLaw acceptanceCompetingClockSpec 0 acceptanceCompetingClock_fresh

example : (competingClockSourceLaw acceptanceCompetingClockSpec).map (fun ξ =>
      (competingClockPrefix acceptanceCompetingClockSpec 0 ξ 1,
        competingClockResidual acceptanceCompetingClockSpec 0 ξ 1)) =
    ((competingClockSourceLaw acceptanceCompetingClockSpec).map
      (fun ξ => competingClockPrefix acceptanceCompetingClockSpec 0 ξ 1)) ⊗ₘ
        competingClockResidualKernel acceptanceCompetingClockSpec 0 1 :=
  competingClockPrefix_compProd_residualLaw acceptanceCompetingClockSpec 0
    acceptanceCompetingClock_fresh 1

private def acceptanceTwoClockSpec : CompetingClockSpec (Fin 3) (Fin 2) where
  rate := ![1, 2]
  rate_pos l := by fin_cases l <;> norm_num
  active c := if c = 0 then {0, 1} else if c = 2 then {0} else ∅
  next c l := if c = 0 ∧ l = 0 then 1 else if c = 0 then 2 else if c = 2 then 1 else c

private theorem acceptanceTwoClock_fresh : acceptanceTwoClockSpec.Fresh 0 := by
  let I : Fin 3 → Finset (Fin 2) → Prop := fun c u =>
    (c = 0 → u = {0, 1}) ∧ (c = 2 → u = {0, 1})
  apply acceptanceTwoClockSpec.fresh_of_invariant 0 I
  · simp [I, acceptanceTwoClockSpec]
  · decide
  · decide

example : ((competingClockExitKernel acceptanceTwoClockSpec 0).map Prod.fst) =
    expMeasure 3 := by
  rw [competingClockExitKernel_map_fst]
  norm_num [acceptanceTwoClockSpec, competingClockTotalRate, Fin.sum_univ_two]

private theorem acceptanceTwoClock_target_two :
    ((competingClockExitKernel acceptanceTwoClockSpec 0).map Prod.snd) {2} =
      ENNReal.ofReal (2 / 3) := by
  rw [competingClockExitKernel_map_snd]
  norm_num [acceptanceTwoClockSpec, competingClockNextMeasure, competingClockTotalRate,
    Fin.sum_univ_two, Measure.smul_apply, Measure.dirac_apply', ENNReal.ofReal_div_of_pos]
  rw [div_eq_mul_inv, mul_comm]

private theorem acceptanceTwoClock_residual_zero :
    ((competingClockResidualLaw acceptanceTwoClockSpec 2 {0, 1}).map (fun ρ => ρ 0)) =
      expMeasure 1 := by
  rw [acceptance_residualLaw_map_eval]
  norm_num [acceptanceTwoClockSpec]

private theorem acceptanceTwoClock_residualKernel_one
    (h : Fin 1 → ℝ × Fin 3) (hh : (h 0).2 = 2) :
    competingClockResidualKernel acceptanceTwoClockSpec 0 1 h =
      competingClockResidualLaw acceptanceTwoClockSpec 2 {0, 1} := by
  rw [competingClockResidualKernel_succ_apply]
  simp [hh, acceptanceTwoClockSpec, Finset.univ_unique]
  rw [show ({1, 0} : Finset (Fin 2)) = {0, 1} by decide]

/-- Restricting the actual source to first target `2` gives the fresh residual exponential. -/
example :
    ((competingClockSourceLaw acceptanceTwoClockSpec).restrict
        {ξ | (competingClockTrajectory acceptanceTwoClockSpec 0 ξ 1).2 = 2}).map
      (fun ξ => competingClockResidual acceptanceTwoClockSpec 0 ξ 1 0) =
        ENNReal.ofReal (2 / 3) • expMeasure 1 := by
  let _ := isProbabilityMeasure_competingClockSourceLaw acceptanceTwoClockSpec
  let _ := isMarkovKernel_competingClockResidualKernel acceptanceTwoClockSpec 0 1
  let μ := competingClockSourceLaw acceptanceTwoClockSpec
  let E := {ξ | (competingClockTrajectory acceptanceTwoClockSpec 0 ξ 1).2 = 2}
  let A := {h : Fin 1 → ℝ × Fin 3 | (h 0).2 = 2}
  let B := A ×ˢ (Set.univ : Set (Fin 2 → ℝ))
  let p := fun ξ => (competingClockPrefix acceptanceTwoClockSpec 0 ξ 1,
    competingClockResidual acceptanceTwoClockSpec 0 ξ 1)
  let q := fun z : (Fin 1 → ℝ × Fin 3) × (Fin 2 → ℝ) => z.2 0
  have hA : MeasurableSet A := (measurable_pi_apply 0).snd (measurableSet_singleton 2)
  have hp : Measurable p := (measurable_competingClockPrefix acceptanceTwoClockSpec 0 1).prodMk
    (measurable_competingClockResidual acceptanceTwoClockSpec 0 1)
  have hq : Measurable q := (measurable_pi_apply 0).comp measurable_snd
  have hE : p ⁻¹' B = E := by
    ext ξ
    simp [p, B, A, E, competingClockPrefix_apply]
  have hmass : (μ.map (fun ξ => competingClockPrefix acceptanceTwoClockSpec 0 ξ 1)) A =
      ENNReal.ofReal (2 / 3) := by
    rw [Measure.map_apply (measurable_competingClockPrefix acceptanceTwoClockSpec 0 1) hA]
    have hpre : (fun ξ => competingClockPrefix acceptanceTwoClockSpec 0 ξ 1) ⁻¹' A = E := by
      ext ξ
      simp [A, E, competingClockPrefix_apply]
    rw [hpre]
    calc
      μ E = (μ.map (fun ξ => competingClockTrajectory acceptanceTwoClockSpec 0 ξ 1))
          (Prod.snd ⁻¹' {2}) := by
        rw [Measure.map_apply (measurable_competingClockTrajectory_apply acceptanceTwoClockSpec 0 1)
          (measurable_snd (measurableSet_singleton 2))]
        rfl
      _ = (competingClockExitKernel acceptanceTwoClockSpec 0) (Prod.snd ⁻¹' {2}) := by
        rw [competingClockFirstJumpLaw]
      _ = ((competingClockExitKernel acceptanceTwoClockSpec 0).map Prod.snd) {2} := by
        rw [Measure.map_apply measurable_snd (measurableSet_singleton 2)]
      _ = _ := acceptanceTwoClock_target_two
  have hmap : (μ.restrict E).map
      (fun ξ => competingClockResidual acceptanceTwoClockSpec 0 ξ 1 0) =
      ((μ.map p).restrict B).map q := by
    calc
      _ = ((μ.restrict E).map p).map q := by
        rw [Measure.map_map hq hp]
        rfl
      _ = _ := by rw [Measure.restrict_map hp (hA.prod MeasurableSet.univ), hE]
  change (μ.restrict E).map (fun ξ => competingClockResidual acceptanceTwoClockSpec 0 ξ 1 0) = _
  rw [hmap, show μ.map p = (μ.map (fun ξ =>
      competingClockPrefix acceptanceTwoClockSpec 0 ξ 1)) ⊗ₘ
        competingClockResidualKernel acceptanceTwoClockSpec 0 1 from
    competingClockPrefix_compProd_residualLaw acceptanceTwoClockSpec 0
      acceptanceTwoClock_fresh 1]
  ext s hs
  rw [Measure.map_apply hq hs, Measure.restrict_apply (hq hs)]
  have hset : q ⁻¹' s ∩ B = A ×ˢ ((fun ρ : Fin 2 → ℝ => ρ 0) ⁻¹' s) := by
    ext z
    simp [q, B, and_comm]
  rw [hset, Measure.compProd_apply_prod hA (measurable_pi_apply 0 hs), Measure.smul_apply,
    smul_eq_mul]
  rw [setLIntegral_congr_fun hA (g := fun _ => expMeasure 1 s) (fun h hh => by
    rw [acceptanceTwoClock_residualKernel_one h hh,
      ← Measure.map_apply (measurable_pi_apply 0) hs, acceptanceTwoClock_residual_zero])]
  rw [setLIntegral_const, hmass, mul_comm]

private def acceptanceSharedTargetSpec : CompetingClockSpec (Fin 2) (Fin 2) where
  rate := ![2, 3]
  rate_pos l := by fin_cases l <;> norm_num
  active c := if c = 0 then {0, 1} else ∅
  next _ _ := 1

example : competingClockNextMeasure acceptanceSharedTargetSpec 0 {1} =
    ENNReal.ofReal 2 + ENNReal.ofReal 3 := by
  norm_num [acceptanceSharedTargetSpec, competingClockNextMeasure, Fin.sum_univ_two,
    Measure.dirac_apply']

example : ((competingClockExitKernel acceptanceSharedTargetSpec 0).map Prod.snd) =
    Measure.dirac 1 := by
  rw [competingClockExitKernel_map_snd]
  norm_num [acceptanceSharedTargetSpec, competingClockNextMeasure, competingClockTotalRate,
    Fin.sum_univ_two]
  rw [← smul_add, ← add_smul]
  norm_num
  exact acceptance_normalized_dirac (by norm_num) (by simp) 1

example [Fintype L] [LinearOrder L] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) (h0 : S.active c₀ = ∅)
    (h : Fin 0 → ℝ × C) :
    competingClockResidualKernel S c₀ 0 h = competingClockSourceLaw S := by
  rw [competingClockResidualKernel_zero_apply]
  unfold competingClockResidualLaw competingClockSourceLaw
  congr 1
  funext l
  simp [h0]

example [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C (Fin 0)) (c₀ : C) (h : Fin 0 → ℝ × C) :
    competingClockResidualKernel S c₀ 0 h = competingClockSourceLaw S := by
  rw [competingClockResidualKernel_zero_apply]
  unfold competingClockResidualLaw competingClockSourceLaw
  congr 1
  funext l
  exact l.elim0

example [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C (Fin 0)) :
    competingClockSourceLaw S = Measure.dirac (fun l : Fin 0 => l.elim0) := by
  exact Measure.pi_of_empty _ _

end BGW.Probability
