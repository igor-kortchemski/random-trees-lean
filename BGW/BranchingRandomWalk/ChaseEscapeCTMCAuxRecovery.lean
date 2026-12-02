/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxLaw
import BGW.Probability.ExponentialResidual

/-!
# Private recovery-only adapters for the chase--escape CTMC

Unit exponential clocks are summed along ancestral lines.  The recovery-only path changes only
initially infected present vertices, and its finite restrictions use exactly the same clocks.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRecovery

open Filter MeasureTheory ProbabilityTheory Set
open BGW.LocallyFinite
open scoped BigOperators Classical ENNReal NNReal

/-- The independent unit exponential clocks used in the nonpositive-infection-rate branch. -/
private def unitRecoveryFieldLaw : Measure (Address → ℝ) :=
  Measure.infinitePi fun _ : Address => expMeasure (1 : ℝ)

private theorem unitRecoveryFieldLaw_isProbability :
    IsProbabilityMeasure unitRecoveryFieldLaw := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  unfold unitRecoveryFieldLaw
  infer_instance

private theorem unitRecoveryFieldLaw_ae_nonneg (u : Address) :
    ∀ᵐ c ∂unitRecoveryFieldLaw, 0 ≤ c u := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  apply (ae_map_iff (measurable_pi_apply u).aemeasurable measurableSet_Ici).1
  rw [unitRecoveryFieldLaw, Measure.infinitePi_map_eval]
  exact BGW.Probability.expMeasure_ae_nonneg zero_lt_one

/-- The recovery time inherited by a recovery-only system with unit clocks. -/
private def unitRecoveryTime (c : Address → ℝ) (u : Address) : ℝ :=
  chaseEscapeRecoveryTime 0 (fun v => (c v, 0)) u

private theorem unitRecoveryTime_nil (c : Address → ℝ) :
    unitRecoveryTime c [] = c [] := by
  simp [unitRecoveryTime, chaseEscapeRecoveryTime]

private theorem unitRecoveryTime_append_singleton (c : Address → ℝ) (u : Address) (j : ℕ) :
    unitRecoveryTime c (u ++ [j]) = unitRecoveryTime c u + c (u ++ [j]) := by
  simp only [unitRecoveryTime, chaseEscapeRecoveryTime, zero_add]
  rw [show (u ++ [j]).length = u.length + 1 by simp]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _hk
    have hk : k.castSucc.1 ≤ u.length := Nat.lt_succ_iff.mp k.2
    exact congrArg c (List.take_append_of_le_length hk)
  · have hlast : (Fin.last (u.length + 1)).1 = (u ++ [j]).length := by simp
    rw [hlast, List.take_length]

private theorem measurable_unitRecoveryTime (u : Address) :
    Measurable (fun c : Address → ℝ => unitRecoveryTime c u) := by
  unfold unitRecoveryTime chaseEscapeRecoveryTime
  fun_prop

/-- The path driven solely by recovery clocks: vertices outside `A` never change. -/
private def recoveryOnlyPath {σ : Type*} (s i r : σ) (T : Tree) (A : Finset Address)
    (c : Address → ℝ) : ℝ≥0 → Address → σ :=
  fun t u => if Present T u ∧ u ∈ A then
    if unitRecoveryTime c u ≤ (t : ℝ) then r else i else s

private theorem recoveryOnlyPath_absent {σ : Type*} (s i r : σ) (T : Tree)
    (A : Finset Address) (c : Address → ℝ) (t : ℝ≥0) (u : Address) (hu : ¬Present T u) :
    recoveryOnlyPath s i r T A c t u = s := by
  simp [recoveryOnlyPath, hu]

private theorem measurable_recoveryOnlyPath {σ : Type*} [MeasurableSpace σ]
    (s i r : σ) (T : Tree) (A : Finset Address) :
    Measurable (recoveryOnlyPath s i r T A) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro u
  by_cases hu : Present T u ∧ u ∈ A
  · simp only [recoveryOnlyPath, hu]
    apply Measurable.ite
      (p := fun c : Address → ℝ => unitRecoveryTime c u ≤ (t : ℝ))
    · exact measurableSet_le (measurable_unitRecoveryTime u) measurable_const
    · exact measurable_const
    · exact measurable_const
  · simp [recoveryOnlyPath, hu]

/-- Product-path restriction for an arbitrary status type. -/
private def recoveryOnlyRestrictPath {σ : Type*} (U : Finset Address)
    (X : ℝ≥0 → Address → σ) : ℝ≥0 → ↥U → σ :=
  fun t u => X t u.1

private theorem recoveryOnlyRestrictPath_apply {σ : Type*} (U : Finset Address)
    (s i r : σ) (T : Tree) (A : Finset Address) (c : Address → ℝ) (t : ℝ≥0) (u : ↥U) :
    recoveryOnlyRestrictPath U (recoveryOnlyPath s i r T A c) t u =
      if Present T u.1 ∧ u.1 ∈ A then
        if unitRecoveryTime c u.1 ≤ (t : ℝ) then r else i else s := by
  rfl

private theorem recoveryOnlyRestrictPath_comp {σ : Type*} {U V : Finset Address}
    (hUV : U ⊆ V) (s i r : σ) (T : Tree) (A : Finset Address) (c : Address → ℝ) :
    (fun X : ℝ≥0 → ↥V → σ => fun t (u : ↥U) => X t ⟨u.1, hUV u.2⟩)
      (recoveryOnlyRestrictPath V (recoveryOnlyPath s i r T A c)) =
        recoveryOnlyRestrictPath U (recoveryOnlyPath s i r T A c) := by
  rfl

/-- Positive-rate independent pairs of recovery and infection clocks form a probability law. -/
private theorem positiveRateClockField_isProbability (lam : ℝ) (hlam : 0 < lam) :
    IsProbabilityMeasure
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  infer_instance

private theorem positiveRateClockField_ae_nonneg (lam : ℝ) (hlam : 0 < lam)
    (u : Address) :
    ∀ᵐ c ∂Measure.infinitePi (fun _ : Address => (expMeasure 1).prod (expMeasure lam)),
      0 ≤ (c u).1 ∧ 0 ≤ (c u).2 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hfirst :
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)).map
        (fun c => (c u).1) = expMeasure (1 : ℝ) := by
    change Measure.map (Prod.fst ∘ fun c : Address → ℝ × ℝ => c u)
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply u),
      Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul]
  have hsecond :
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)).map
        (fun c => (c u).2) = expMeasure lam := by
    change Measure.map (Prod.snd ∘ fun c : Address → ℝ × ℝ => c u)
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)) = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply u),
      Measure.infinitePi_map_eval, Measure.map_snd_prod, measure_univ, one_smul]
  have hfst : ∀ᵐ c ∂Measure.infinitePi
      (fun _ : Address => (expMeasure 1).prod (expMeasure lam)), 0 ≤ (c u).1 := by
    apply (ae_map_iff (measurable_pi_apply u).fst.aemeasurable measurableSet_Ici).1
    rw [hfirst]
    exact BGW.Probability.expMeasure_ae_nonneg zero_lt_one
  have hsnd : ∀ᵐ c ∂Measure.infinitePi
      (fun _ : Address => (expMeasure 1).prod (expMeasure lam)), 0 ≤ (c u).2 := by
    apply (ae_map_iff (measurable_pi_apply u).snd.aemeasurable measurableSet_Ici).1
    rw [hsecond]
    exact BGW.Probability.expMeasure_ae_nonneg hlam
  filter_upwards [hfst, hsnd] with c hc₁ hc₂
  exact ⟨hc₁, hc₂⟩

/-- Every ancestral prefix of a surviving vertex satisfies all weak source gates. -/
private theorem survives_take {T : Tree} {A : Finset Address} {x : ℝ}
    {c : Address → ℝ × ℝ} {u : Address} (h : chaseEscapeSurvives T A x c u)
    {k : ℕ} (hk : k ≤ u.length) : chaseEscapeSurvives T A x c (u.take k) := by
  refine ⟨chaseEscape_present_take h.1 k, ?_⟩
  intro l hl
  have hlk : l ≤ k := by
    simp only [Finset.mem_range, List.length_take] at hl
    omega
  have hlu : l < u.length + 1 := by omega
  simpa only [List.take_take, Nat.min_eq_left hlk] using
    h.2 l (Finset.mem_range.mpr hlu)

private theorem survives_dropLast {T : Tree} {A : Finset Address} {x : ℝ}
    {c : Address → ℝ × ℝ} {u : Address} (h : chaseEscapeSurvives T A x c u) :
    chaseEscapeSurvives T A x c u.dropLast := by
  rw [List.dropLast_eq_take]
  exact survives_take h (Nat.sub_le _ _)

/-- The generic source status is constant outside the present tree. -/
private theorem sourceStatus_absent {σ : Type*} (s i r : σ) {T : Tree}
    {A : Finset Address} {x : ℝ} {c : Address → ℝ × ℝ} {t : ℝ≥0} {u : Address}
    (hu : ¬Present T u) :
    (if chaseEscapeSurvives T A x c u then
      if (t : ℝ) < chaseEscapeRecoveryTime x c u then
        if chaseEscapeInfectionTime A c u ≤ (t : ℝ) then i else s else r else s) = s := by
  simp [chaseEscapeSurvives, hu]

/-- Recovered neighbours for an arbitrary status type, matching the public formula at `.R`. -/
private def recoveredNeighbourCount {σ : Type*} [DecidableEq σ] (r : σ)
    (T : Tree) (c : Address → σ) (u : Address) : ℕ :=
  (∑ j ∈ Finset.Icc 1 (T.val u), if c (u ++ [j]) = r then 1 else 0) +
    (if u ≠ [] ∧ c u.dropLast = r then 1 else 0) + if u = [] then 1 else 0

private theorem recoveredNeighbourCount_of_no_recovered_child {σ : Type*}
    [DecidableEq σ] (r : σ) (T : Tree) (c : Address → σ) (u : Address)
    (hchild : ∀ j ∈ Finset.Icc 1 (T.val u), c (u ++ [j]) ≠ r) :
    recoveredNeighbourCount r T c u =
      (if u ≠ [] ∧ c u.dropLast = r then 1 else 0) + if u = [] then 1 else 0 := by
  unfold recoveredNeighbourCount
  rw [Finset.sum_eq_zero (fun j hj => by simp [hchild j hj]), zero_add]

/-- An active recovery boundary has exactly one recovered neighbour. -/
private theorem recoveredNeighbourCount_eq_one {σ : Type*} [DecidableEq σ]
    (r : σ) (T : Tree) (c : Address → σ) (u : Address)
    (hchild : ∀ j ∈ Finset.Icc 1 (T.val u), c (u ++ [j]) ≠ r)
    (hparent : u = [] ∨ c u.dropLast = r) : recoveredNeighbourCount r T c u = 1 := by
  rw [recoveredNeighbourCount_of_no_recovered_child r T c u hchild]
  by_cases hu : u = []
  · simp [hu]
  · have hp : c u.dropLast = r := hparent.resolve_left hu
    simp [hu, hp]

/-- Away from the root and the recovered-parent boundary, the recovery rate vanishes. -/
private theorem recoveredNeighbourCount_eq_zero {σ : Type*} [DecidableEq σ]
    (r : σ) (T : Tree) (c : Address → σ) (u : Address) (hu : u ≠ [])
    (hchild : ∀ j ∈ Finset.Icc 1 (T.val u), c (u ++ [j]) ≠ r)
    (hparent : c u.dropLast ≠ r) : recoveredNeighbourCount r T c u = 0 := by
  rw [recoveredNeighbourCount_of_no_recovered_child r T c u hchild]
  simp [hu, hparent]

/-- Infected neighbours for an arbitrary status type, matching the public formula at `.I`. -/
private def infectedNeighbourCount {σ : Type*} [DecidableEq σ] (i : σ)
    (T : Tree) (c : Address → σ) (u : Address) : ℕ :=
  (∑ j ∈ Finset.Icc 1 (T.val u), if c (u ++ [j]) = i then 1 else 0) +
    if u ≠ [] ∧ c u.dropLast = i then 1 else 0

private theorem infectedNeighbourCount_of_no_infected_child {σ : Type*}
    [DecidableEq σ] (i : σ) (T : Tree) (c : Address → σ) (u : Address)
    (hchild : ∀ j ∈ Finset.Icc 1 (T.val u), c (u ++ [j]) ≠ i) :
    infectedNeighbourCount i T c u =
      if u ≠ [] ∧ c u.dropLast = i then 1 else 0 := by
  unfold infectedNeighbourCount
  rw [Finset.sum_eq_zero (fun j hj => by simp [hchild j hj]), zero_add]

private theorem infectedNeighbourCount_eq_one {σ : Type*} [DecidableEq σ]
    (i : σ) (T : Tree) (c : Address → σ) (u : Address) (hu : u ≠ [])
    (hchild : ∀ j ∈ Finset.Icc 1 (T.val u), c (u ++ [j]) ≠ i)
    (hparent : c u.dropLast = i) : infectedNeighbourCount i T c u = 1 := by
  rw [infectedNeighbourCount_of_no_infected_child i T c u hchild]
  simp [hu, hparent]

private theorem infectedNeighbourCount_eq_zero {σ : Type*} [DecidableEq σ]
    (i : σ) (T : Tree) (c : Address → σ) (u : Address)
    (hchild : ∀ j ∈ Finset.Icc 1 (T.val u), c (u ++ [j]) ≠ i)
    (hparent : u = [] ∨ c u.dropLast ≠ i) : infectedNeighbourCount i T c u = 0 := by
  rw [infectedNeighbourCount_of_no_infected_child i T c u hchild]
  by_cases hu : u = []
  · simp [hu]
  · have hp : c u.dropLast ≠ i := by
      simpa [hu] using hparent
    simp [hu, hp]

/-- Generic infection rate with the same nonpositive-parameter convention as the public rate. -/
private def infectionRate {σ : Type*} [DecidableEq σ] (s i : σ) (T : Tree)
    (lam : ℝ) (c : Address → σ) (u : Address) : ℝ :=
  if 0 < lam ∧ Present T u ∧ c u = s then lam * infectedNeighbourCount i T c u else 0

private theorem infectionRate_eq_zero_of_nonpos {σ : Type*} [DecidableEq σ]
    (s i : σ) (T : Tree) {lam : ℝ} (hlam : lam ≤ 0) (c : Address → σ) (u : Address) :
    infectionRate s i T lam c u = 0 := by
  simp [infectionRate, not_lt_of_ge hlam]

private theorem infectionRate_of_no_infected_child {σ : Type*} [DecidableEq σ]
    (s i : σ) (T : Tree) (lam : ℝ) (c : Address → σ) (u : Address)
    (hchild : ∀ j ∈ Finset.Icc 1 (T.val u), c (u ++ [j]) ≠ i) :
    infectionRate s i T lam c u = if 0 < lam ∧ Present T u ∧ c u = s then
      lam * (if u ≠ [] ∧ c u.dropLast = i then 1 else 0) else 0 := by
  unfold infectionRate
  rw [infectedNeighbourCount_of_no_infected_child i T c u hchild]
  split_ifs <;> norm_num

/-- Generic recovery rate; its active-boundary values are zero or one on reachable states. -/
private def recoveryRate {σ : Type*} [DecidableEq σ] (i r : σ) (T : Tree)
    (c : Address → σ) (u : Address) : ℝ :=
  if Present T u ∧ c u = i then recoveredNeighbourCount r T c u else 0

private theorem recoveryRate_eq_one {σ : Type*} [DecidableEq σ] (i r : σ)
    (T : Tree) (c : Address → σ) (u : Address) (hu : Present T u) (hc : c u = i)
    (hchild : ∀ j ∈ Finset.Icc 1 (T.val u), c (u ++ [j]) ≠ r)
    (hparent : u = [] ∨ c u.dropLast = r) : recoveryRate i r T c u = 1 := by
  simp [recoveryRate, hu, hc, recoveredNeighbourCount_eq_one r T c u hchild hparent]

private theorem recoveryRate_eq_zero_of_not_active {σ : Type*} [DecidableEq σ]
    (i r : σ) (T : Tree) (c : Address → σ) (u : Address) (hu : Present T u)
    (hnil : u ≠ []) (hparent : c u.dropLast ≠ r)
    (hchild : ∀ j ∈ Finset.Icc 1 (T.val u), c (u ++ [j]) ≠ r) :
    recoveryRate i r T c u = 0 := by
  by_cases hc : c u = i
  · simp [recoveryRate, hu, hc,
      recoveredNeighbourCount_eq_zero r T c u hnil hchild hparent]
  · simp [recoveryRate, hc]

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRecovery
