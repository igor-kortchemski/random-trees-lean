/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompetingClocksAuxCore
import all BGW.Probability.CompetingClocksAuxCore
import all BGW.Probability.CompetingClocksAux
import all BGW.Probability.CompetingClocksAuxLaw
import all BGW.Probability.CompetingClocksAuxRace

/-!
# Private exit and jump laws for competing clocks

This module implements the rate-weighted exit kernels and the residual jump law. The public
results are re-exported by `BGW.Probability.CompetingClocks`.
-/

@[expose] public section

noncomputable section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {C L : Type*}

/-- Total outgoing rate, summing over labels rather than target states so repeated targets count
with multiplicity. -/
def competingClockTotalRate (S : CompetingClockSpec C L) (c : C) : ℝ :=
  ∑ l ∈ S.active c, S.rate l

private theorem competingClockTotalRate_pos {c : C} (S : CompetingClockSpec C L)
    (h : (S.active c).Nonempty) : 0 < competingClockTotalRate S c := by
  exact Finset.sum_pos (fun l _ => S.rate_pos l) h

/-- The unnormalized rate-weighted next-state atoms. -/
def competingClockNextMeasure [MeasurableSpace C] (S : CompetingClockSpec C L) (c : C) :
    Measure C :=
  ∑ l ∈ S.active c, ENNReal.ofReal (S.rate l) • Measure.dirac (S.next c l)

private theorem isProbabilityMeasure_competingClockNormalizedNext [MeasurableSpace C]
    (S : CompetingClockSpec C L) (c : C) (h : (S.active c).Nonempty) :
    IsProbabilityMeasure ((ENNReal.ofReal (competingClockTotalRate S c))⁻¹ •
      competingClockNextMeasure S c) := by
  have hR := competingClockTotalRate_pos S h
  have hnext : competingClockNextMeasure S c Set.univ =
      ENNReal.ofReal (competingClockTotalRate S c) := by
    simp [competingClockNextMeasure, competingClockTotalRate,
      ← ENNReal.ofReal_sum_of_nonneg (fun l _ => (S.rate_pos l).le)]
  constructor
  rw [Measure.smul_apply, hnext, smul_eq_mul, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top]

/-- Exit joint law: `Exp(R)` times the normalized rate-weighted next-state law for nonempty active
sets, and the point mass `(0,c)` for an empty active set. -/
private def competingClockExitMeasure [MeasurableSpace C]
    (S : CompetingClockSpec C L) (c : C) : Measure (ℝ × C) :=
  if (S.active c).Nonempty then
    (expMeasure (competingClockTotalRate S c)).prod
      ((ENNReal.ofReal (competingClockTotalRate S c))⁻¹ • competingClockNextMeasure S c)
  else
    Measure.dirac (0, c)

/-- The finite-state exit kernel. -/
@[no_expose]
def competingClockExitKernel [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) : Kernel C (ℝ × C) :=
  Kernel.ofFunOfCountable (competingClockExitMeasure S)

/-- The exit kernel has the exact product and Dirac branches, without exposing its helper. -/
theorem competingClockExitKernel_apply [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (c : C) :
    competingClockExitKernel S c =
      if (S.active c).Nonempty then
        (expMeasure (competingClockTotalRate S c)).prod
          ((ENNReal.ofReal (competingClockTotalRate S c))⁻¹ • competingClockNextMeasure S c)
      else Measure.dirac (0, c) := by
  rfl

/-- The exit kernel is Markov. -/
theorem isMarkovKernel_competingClockExitKernel [Finite C]
    [MeasurableSpace C] [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) :
    IsMarkovKernel (competingClockExitKernel S) := by
  have hprob : ∀ c, IsProbabilityMeasure (competingClockExitMeasure S c) := by
    intro c
    by_cases h : (S.active c).Nonempty
    · have hR := competingClockTotalRate_pos S h
      let _ : IsProbabilityMeasure (expMeasure (competingClockTotalRate S c)) :=
        isProbabilityMeasure_expMeasure hR
      let _ := isProbabilityMeasure_competingClockNormalizedNext S c h
      simp only [competingClockExitMeasure, h, ↓reduceIte]
      infer_instance
    · simp only [competingClockExitMeasure, h, ↓reduceIte]
      infer_instance
  exact ⟨hprob⟩

/-- The holding-time marginal is exponential at the positive total active rate, and Dirac zero
when the active set is empty. -/
theorem competingClockExitKernel_map_fst [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (c : C) :
    ((competingClockExitKernel S) c).map Prod.fst =
      if (S.active c).Nonempty then expMeasure (competingClockTotalRate S c)
      else Measure.dirac 0 := by
  rw [competingClockExitKernel_apply]
  by_cases h : (S.active c).Nonempty
  · have hR := competingClockTotalRate_pos S h
    let _ : IsProbabilityMeasure (expMeasure (competingClockTotalRate S c)) :=
      isProbabilityMeasure_expMeasure hR
    let _ := isProbabilityMeasure_competingClockNormalizedNext S c h
    simp only [h, ↓reduceIte]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · simp only [h, ↓reduceIte]
    rw [Measure.map_dirac' measurable_fst]

/-- The next-state marginal is the normalized rate-weighted sum of atoms, with repeated targets
accumulating their rates and empty active sets remaining fixed. -/
theorem competingClockExitKernel_map_snd [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (c : C) :
    ((competingClockExitKernel S) c).map Prod.snd =
      if (S.active c).Nonempty then
        (ENNReal.ofReal (competingClockTotalRate S c))⁻¹ • competingClockNextMeasure S c
      else Measure.dirac c := by
  rw [competingClockExitKernel_apply]
  by_cases h : (S.active c).Nonempty
  · have hR := competingClockTotalRate_pos S h
    let _ : IsProbabilityMeasure (expMeasure (competingClockTotalRate S c)) :=
      isProbabilityMeasure_expMeasure hR
    let _ := isProbabilityMeasure_competingClockNormalizedNext S c h
    simp only [h, ↓reduceIte]
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  · simp only [h, ↓reduceIte]
    rw [Measure.map_dirac' measurable_snd]

/-- Extend the exit kernel to histories by reading only the latest state. -/
def competingClockStepKernel [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, ℝ × C) (ℝ × C) :=
  (competingClockExitKernel S).comap
    (fun h => (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2) (by fun_prop)

/-- Every trajectory step kernel is Markov. -/
theorem isMarkovKernel_competingClockStepKernel [Finite C]
    [MeasurableSpace C] [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (n : ℕ) :
    IsMarkovKernel (competingClockStepKernel S n) := by
  let _ := isMarkovKernel_competingClockExitKernel S
  unfold competingClockStepKernel
  infer_instance

/-- The rate-kernel trajectory law, with zero initial holding time. -/
def competingClockRateLaw [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (c₀ : C) :
    Measure (ℕ → ℝ × C) :=
  letI : ∀ n, IsMarkovKernel (competingClockStepKernel S n) :=
    fun n => isMarkovKernel_competingClockStepKernel S n
  Kernel.trajMeasure (Measure.dirac (0, c₀)) (competingClockStepKernel S)

/-- The whole law generated directly by the initial independent clock source. -/
def competingClockLaw [Fintype L] [LinearOrder L] [MeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) : Measure (ℕ → ℝ × C) :=
  (competingClockSourceLaw S).map (competingClockTrajectory S c₀)


private def competingClockJumpAt [LinearOrder L] (S : CompetingClockSpec C L) (c : C)
    (ρ : L → ℝ) : ℝ × C :=
  if h : (S.active c).Nonempty then
    let w := competingClockWinner h (fun l => ρ l)
    (ρ w, S.next c w)
  else (0, c)

private def competingClockResidualAfterWinner [LinearOrder L]
    (S : CompetingClockSpec C L) (c : C) (used : Finset L) (w : ↥(S.active c))
    (ρ : L → ℝ) : L → ℝ :=
  let c' := S.next c w
  let used' := used ∪ S.active c'
  fun l => if l ∈ S.active c ∧ l ∈ S.active c' then ρ l - ρ w
    else if l ∈ S.active c' ∨ l ∉ used' then ρ l else 0

private def competingClockResidualAfter [LinearOrder L] (S : CompetingClockSpec C L)
    (c : C) (used : Finset L) (ρ : L → ℝ) : L → ℝ :=
  if h : (S.active c).Nonempty then
    competingClockResidualAfterWinner S c used (competingClockWinner h (fun l => ρ l)) ρ
  else ρ

private def competingClockRetained [DecidableEq L] (S : CompetingClockSpec C L) (c : C)
    (used : Finset L) (ρ : L → ℝ) : L → ℝ :=
  fun l => if l ∈ S.active c ∨ l ∉ used then ρ l else 0

private theorem measurable_competingClockJumpAt [LinearOrder L] [MeasurableSpace C]
    (S : CompetingClockSpec C L) (c : C) :
    Measurable (competingClockJumpAt S c) := by
  classical
  by_cases hA : (S.active c).Nonempty
  · let _ : MeasurableSpace ↥(S.active c) := ⊤
    let _ : DiscreteMeasurableSpace ↥(S.active c) := inferInstance
    unfold competingClockJumpAt
    simp only [hA, ↓reduceDIte]
    have hw : Measurable (fun ρ : L → ℝ =>
        competingClockWinner hA (fun l : ↥(S.active c) => ρ l)) := by
      exact (competingClockWinnerSimple hA).comp
        (fun ρ : L → ℝ => fun l : ↥(S.active c) => ρ l)
        (Measurable.of_eval fun l : ↥(S.active c) => measurable_pi_apply (l : L)) |>.measurable
    have hnext : Measurable (fun ρ : L → ℝ =>
        S.next c (competingClockWinner hA (fun l : ↥(S.active c) => ρ l))) := by
      apply CompetingClocksAux.measurable_of_finite_cases (X := C)
        (F := fun w : ↥(S.active c) => fun ρ : L → ℝ => S.next c w) _ hw
      intro w
      exact measurable_const
    have hclock : Measurable (fun ρ : L → ℝ =>
        ρ (competingClockWinner hA (fun l : ↥(S.active c) => ρ l))) := by
      apply CompetingClocksAux.measurable_of_finite_cases (X := ℝ)
        (F := fun w : ↥(S.active c) => fun ρ : L → ℝ => ρ w) _ hw
      intro w
      exact measurable_pi_apply (w : L)
    exact hclock.prodMk hnext
  · unfold competingClockJumpAt
    simp [hA]

private theorem measurable_competingClockResidualAfter [LinearOrder L]
    (S : CompetingClockSpec C L) (c : C) (used : Finset L) :
    Measurable (competingClockResidualAfter S c used) := by
  classical
  let _ : MeasurableSpace ↥(S.active c) := ⊤
  let _ : DiscreteMeasurableSpace ↥(S.active c) := inferInstance
  by_cases hA : (S.active c).Nonempty
  · unfold competingClockResidualAfter
    simp only [hA, ↓reduceDIte]
    apply Measurable.of_eval
    intro l
    apply CompetingClocksAux.measurable_of_finite_cases (X := ℝ)
      (f := fun ρ : L → ℝ => competingClockWinner hA (fun l : ↥(S.active c) => ρ l))
      (F := fun w : ↥(S.active c) => fun ρ : L → ℝ =>
        if l ∈ S.active c ∧ l ∈ S.active (S.next c w) then ρ l - ρ w
        else if l ∈ S.active (S.next c w) ∨ l ∉ used ∪ S.active (S.next c w) then ρ l else 0)
      ((competingClockWinnerSimple hA).comp
        (fun ρ : L → ℝ => fun l : ↥(S.active c) => ρ l)
        (Measurable.of_eval fun l : ↥(S.active c) => measurable_pi_apply (l : L)) |>.measurable)
    intro w
    by_cases ha : l ∈ S.active (S.next c w)
    · by_cases hc : l ∈ S.active c
      · simp only [ha, hc, true_and, ↓reduceIte]
        exact (measurable_pi_apply l).sub (measurable_pi_apply (w : L))
      · simp [ha, hc, measurable_pi_apply l]
    · by_cases hu : l ∈ used
      · simp [ha, hu]
      · simp [ha, hu, measurable_pi_apply l]

  · unfold competingClockResidualAfter
    simp only [hA, ↓reduceDIte]
    exact measurable_id

private theorem measurable_competingClockRetained [DecidableEq L]
    (S : CompetingClockSpec C L) (c : C) (used : Finset L) :
    Measurable (competingClockRetained S c used) := by
  apply Measurable.of_eval
  intro l
  by_cases hl : l ∈ S.active c ∨ l ∉ used
  · simpa [competingClockRetained, hl] using (measurable_pi_apply l)
  · simp [competingClockRetained, hl]


private theorem measurable_competingClockJumpAt_pair [Fintype L] [LinearOrder L] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) :
    Measurable (fun z : C × (L → ℝ) => competingClockJumpAt S z.1 z.2) := by
  classical
  let _ : ∀ A : Finset L, MeasurableSpace ↥A := fun _ => ⊤
  let _ : ∀ A : Finset L, DiscreteMeasurableSpace ↥A := fun _ => inferInstance
  let f : C × (L → ℝ) → Finset L := fun z => S.active z.1
  let F : ∀ A : Finset L, C × (L → ℝ) → ℝ × C := fun A z =>
    if h : A.Nonempty then
      let w := competingClockWinner h (fun l => z.2 l)
      (z.2 w, S.next z.1 w)
    else (0, z.1)
  have hEq : (fun z : C × (L → ℝ) => competingClockJumpAt S z.1 z.2) =
      fun z => F (f z) z := by
    funext z
    rfl
  rw [hEq]
  apply CompetingClocksAux.measurable_of_finite_cases f
  · exact (Measurable.of_discrete (f := S.active)).comp measurable_fst
  · intro A
    by_cases hA : A.Nonempty
    · simp only [F, hA, ↓reduceDIte]
      have hw : Measurable (fun z : C × (L → ℝ) =>
          competingClockWinner hA (fun l : ↥A => z.2 l)) := by
        exact (competingClockWinnerSimple hA).comp
          (fun z : C × (L → ℝ) => fun l : ↥A => z.2 l)
          (Measurable.of_eval fun l : ↥A =>
            (measurable_pi_apply (l : L)).comp measurable_snd) |>.measurable
      have hn : Measurable (fun z : C × (L → ℝ) =>
          S.next z.1 (competingClockWinner hA (fun l : ↥A => z.2 l))) := by
        apply CompetingClocksAux.measurable_of_finite_cases (X := C)
          (F := fun w : ↥A => fun z : C × (L → ℝ) => S.next z.1 w) _ hw
        intro w
        exact (Measurable.of_discrete (f := fun d : C => S.next d w)).comp measurable_fst
      have hclock : Measurable (fun z : C × (L → ℝ) =>
          z.2 (competingClockWinner hA (fun l : ↥A => z.2 l))) := by
        apply CompetingClocksAux.measurable_of_finite_cases (X := ℝ)
          (F := fun w : ↥A => fun z : C × (L → ℝ) => z.2 w) _ hw
        intro w
        exact (measurable_pi_apply (w : L)).comp measurable_snd
      exact hclock.prodMk hn
    · simpa only [F, hA, ↓reduceDIte] using measurable_const.prodMk measurable_fst

private theorem measurable_competingClockResidualAfter_pair [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) :
    Measurable (fun z : (C × Finset L) × (L → ℝ) =>
      competingClockResidualAfter S z.1.1 z.1.2 z.2) := by
  classical
  let _ : ∀ A : Finset L, MeasurableSpace ↥A := fun _ => ⊤
  let _ : ∀ A : Finset L, DiscreteMeasurableSpace ↥A := fun _ => inferInstance
  let f : (C × Finset L) × (L → ℝ) → Finset L × Finset L :=
    fun z => (S.active z.1.1, z.1.2)
  let F : ∀ p : Finset L × Finset L, (C × Finset L) × (L → ℝ) → (L → ℝ) :=
    fun p z => if h : p.1.Nonempty then
      let w := competingClockWinner h (fun l : ↥p.1 => z.2 l)
      let c' := S.next z.1.1 w
      let used' := p.2 ∪ S.active c'
      fun l => if l ∈ p.1 ∧ l ∈ S.active c' then z.2 l - z.2 w
        else if l ∈ S.active c' ∨ l ∉ used' then z.2 l else 0
    else z.2
  have hEq : (fun z : (C × Finset L) × (L → ℝ) =>
      competingClockResidualAfter S z.1.1 z.1.2 z.2) = fun z => F (f z) z := by
    funext z
    rfl
  rw [hEq]
  apply CompetingClocksAux.measurable_of_finite_cases f
  · exact ((Measurable.of_discrete (f := S.active)).comp measurable_fst.fst).prodMk
      measurable_fst.snd
  · intro p
    by_cases hA : p.1.Nonempty
    · simp only [F, hA, ↓reduceDIte]
      apply Measurable.of_eval
      intro l
      have hw : Measurable (fun z : (C × Finset L) × (L → ℝ) =>
          competingClockWinner hA (fun j : ↥p.1 => z.2 j)) := by
        exact (competingClockWinnerSimple hA).comp
          (fun z : (C × Finset L) × (L → ℝ) => fun j : ↥p.1 => z.2 j)
          (Measurable.of_eval fun j : ↥p.1 =>
            (measurable_pi_apply (j : L)).comp measurable_snd) |>.measurable
      apply CompetingClocksAux.measurable_of_finite_cases (X := ℝ)
        (F := fun w : ↥p.1 => fun z : (C × Finset L) × (L → ℝ) =>
          if l ∈ p.1 ∧ l ∈ S.active (S.next z.1.1 w) then z.2 l - z.2 w
          else if l ∈ S.active (S.next z.1.1 w) ∨ l ∉ p.2 ∪ S.active (S.next z.1.1 w) then
            z.2 l else 0) _ hw
      intro w
      have hn : Measurable (fun z : (C × Finset L) × (L → ℝ) => S.next z.1.1 w) :=
        (Measurable.of_discrete (f := fun d : C => S.next d w)).comp measurable_fst.fst
      have hset : MeasurableSet {z : (C × Finset L) × (L → ℝ) |
          l ∈ S.active (S.next z.1.1 w)} :=
        hn (MeasurableSet.of_discrete : MeasurableSet {d : C | l ∈ S.active d})
      have heval : Measurable (fun z : (C × Finset L) × (L → ℝ) => z.2 l) :=
        (measurable_pi_apply l).comp measurable_snd
      have hevalw : Measurable (fun z : (C × Finset L) × (L → ℝ) => z.2 (w : L)) :=
        (measurable_pi_apply (w : L)).comp measurable_snd
      have hzero : Measurable (fun z : (C × Finset L) × (L → ℝ) =>
          if l ∈ S.active (S.next z.1.1 w) then z.2 l else 0) := by
        exact @Measurable.ite _ _ _ _ _ _
          (fun z : (C × Finset L) × (L → ℝ) => l ∈ S.active (S.next z.1.1 w))
          (fun z => Finset.decidableMem l (S.active (S.next z.1.1 w)))
          hset heval measurable_const
      by_cases hu : l ∈ p.2
      · by_cases hc : l ∈ p.1
        · simp only [hu, hc, Finset.mem_union,
            true_and]
          simpa [hu, hc] using
            @Measurable.ite _ _ _ _ _ _
              (fun a : (C × Finset L) × (L → ℝ) => l ∈ S.active (S.next a.1.1 (w : L)))
              (fun a => Finset.decidableMem l (S.active (S.next a.1.1 (w : L))))
              hset (heval.sub hevalw) hzero
        · simp only [hu, hc, Finset.mem_union, false_and]
          simpa [hu, hc] using
            @Measurable.ite _ _ _ _ _ _
              (fun a : (C × Finset L) × (L → ℝ) => l ∈ S.active (S.next a.1.1 (w : L)))
              (fun a => Finset.decidableMem l (S.active (S.next a.1.1 (w : L))))
              hset heval measurable_const
      · by_cases hc : l ∈ p.1
        · simpa [hu, hc, or_not] using @Measurable.ite _ _ _ _ _ _
            (fun a : (C × Finset L) × (L → ℝ) => l ∈ S.active (S.next a.1.1 (w : L)))
            (fun a => Finset.decidableMem l (S.active (S.next a.1.1 (w : L))))
            hset (heval.sub hevalw) heval
        · simpa [hu, hc, or_not] using heval
    · simpa only [F, hA, ↓reduceDIte] using measurable_snd

private theorem competingClockPrefix_succ [LinearOrder L] (S : CompetingClockSpec C L)
    (c₀ : C) (ξ : L → ℝ) (n : ℕ) :
    competingClockPrefix S c₀ ξ (n + 1) = Fin.snoc (competingClockPrefix S c₀ ξ n)
      (competingClockTrajectory S c₀ ξ (n + 1)) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [competingClockPrefix]
  | cast j => simp [competingClockPrefix]

private theorem measurable_competingClockSnoc [MeasurableSpace C] (n : ℕ) :
    Measurable (fun z : (Fin n → ℝ × C) × (ℝ × C) =>
      (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ × C)) := by
  apply Measurable.of_eval
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using measurable_snd
  | cast j => simpa only [Fin.snoc_castSucc, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_fst

private theorem competingClockHistoryUsed_snoc [LinearOrder L]
    (S : CompetingClockSpec C L) (c₀ : C) {n : ℕ}
    (h : Fin n → ℝ × C) (z : ℝ × C) :
    competingClockHistoryUsed S c₀ (Fin.snoc h z) =
      competingClockHistoryUsed S c₀ h ∪ S.active z.2 := by
  ext l
  simp only [competingClockHistoryUsed, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  change (l ∈ S.active c₀ ∨ ∃ i : Fin (n + 1),
      l ∈ S.active ((Fin.snoc h z : Fin (n + 1) → ℝ × C) i).2) ↔
    (l ∈ S.active c₀ ∨ ∃ i : Fin n, l ∈ S.active (h i).2) ∨ l ∈ S.active z.2
  constructor
  · rintro (hl | ⟨i, hi⟩)
    · exact Or.inl (Or.inl hl)
    · induction i using Fin.lastCases with
      | last => exact Or.inr (by simpa only [Fin.snoc_last] using hi)
      | cast j => exact Or.inl (Or.inr ⟨j, by simpa only [Fin.snoc_castSucc] using hi⟩)
  · rintro ((hl | ⟨i, hi⟩) | hl)
    · exact Or.inl hl
    · exact Or.inr ⟨Fin.castSucc i, by simpa only [Fin.snoc_castSucc] using hi⟩
    · exact Or.inr ⟨Fin.last n, by simpa only [Fin.snoc_last] using hl⟩

private theorem competingClockResidualKernel_snoc_apply [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) {n : ℕ}
    (h : Fin n → ℝ × C) (z : ℝ × C) :
    competingClockResidualKernel S c₀ (n + 1) (Fin.snoc h z) =
      competingClockResidualLaw S z.2 (competingClockHistoryUsed S c₀ h ∪ S.active z.2) := by
  rw [competingClockResidualKernel_succ_apply]
  simp only [Fin.snoc_last]
  change competingClockResidualLaw S z.2 (competingClockHistoryUsed S c₀ (Fin.snoc h z)) =
    competingClockResidualLaw S z.2 (competingClockHistoryUsed S c₀ h ∪ S.active z.2)
  rw [competingClockHistoryUsed_snoc]

private theorem competingClockHistoryState_snoc (c₀ : C) {n : ℕ}
    (h : Fin n → ℝ × C) (z : ℝ × C) :
    competingClockHistoryState c₀ (Fin.snoc h z) = z.2 := by
  simp [competingClockHistoryState]

/-- The first holding/state pair has exactly the rate-weighted exit law. No freshness assumption is
needed before the first transition. -/
theorem competingClockFirstJumpLaw [Fintype L] [LinearOrder L] [Finite C]
    [MeasurableSpace C] [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (c₀ : C) :
    (competingClockSourceLaw S).map (fun ξ => competingClockTrajectory S c₀ ξ 1) =
      (competingClockExitKernel S) c₀ := by
  by_cases hA : (S.active c₀).Nonempty
  · let _ : Nonempty ↥(S.active c₀) := ⟨⟨hA.choose, hA.choose_spec⟩⟩
    have hnext : Measurable (fun t : ↥(S.active c₀) → ℝ =>
        S.next c₀ (competingClockWinner hA t)) := by
      convert (((competingClockWinnerSimple hA).comp id measurable_id).map
          (fun w : ↥(S.active c₀) => S.next c₀ w)).measurable using 1
      ext t
      simp only [SimpleFunc.map_apply, SimpleFunc.coe_comp, Function.comp_apply,
        SimpleFunc.coe_mk, competingClockWinnerSimple]
      rfl
    have hF : Measurable (fun t : ↥(S.active c₀) → ℝ =>
        (earliestClock t, S.next c₀ (competingClockWinner hA t))) :=
      measurable_earliestClock.prodMk hnext
    have htrace : ∀ ξ : L → ℝ, competingClockTrajectory S c₀ ξ 1 =
        (earliestClock (fun w : ↥(S.active c₀) => ξ w),
          S.next c₀ (competingClockWinner hA (fun w : ↥(S.active c₀) => ξ w))) := by
      intro ξ
      simp only [competingClockTrajectory, competingClockMemory, competingClockInitialMemory,
        competingClockStep, hA, ↓reduceDIte]
      apply Prod.ext
      · dsimp only
        exact competingClockWinner_clock_eq_earliestClock hA (fun w : ↥(S.active c₀) => ξ w)
      · rfl
    simp_rw [htrace]
    rw [competingClockExitKernel_apply]
    have hR : (∑ w : ↥(S.active c₀), S.rate w) = competingClockTotalRate S c₀ := by
      unfold competingClockTotalRate
      apply Finset.sum_attach
    have hN : (∑ w : ↥(S.active c₀), ENNReal.ofReal (S.rate w) •
        Measure.dirac (S.next c₀ w)) = competingClockNextMeasure S c₀ := by
      unfold competingClockNextMeasure
      change (∑ w ∈ (S.active c₀).attach, ENNReal.ofReal (S.rate w) •
        Measure.dirac (S.next c₀ w)) = _
      exact Finset.sum_attach (S.active c₀)
        (fun l => ENNReal.ofReal (S.rate l) • Measure.dirac (S.next c₀ l))
    simpa only [hA, ↓reduceIte, hR, hN, competingClockSourceLaw] using
      CompetingClocksAux.independent_exponential_restricted_race_target_law hA S.rate S.rate_pos
        (competingClockWinner hA) (fun w : ↥(S.active c₀) => S.next c₀ w)
        (fun _ _ ht => competingClockWinner_eq_of_mem_clockWins hA ht) hF
  · have htrace : ∀ ξ : L → ℝ, competingClockTrajectory S c₀ ξ 1 = (0, c₀) := by
      intro ξ
      simp [competingClockTrajectory, competingClockMemory, competingClockInitialMemory,
        competingClockStep, hA]
    simp_rw [htrace]
    let _ := isProbabilityMeasure_competingClockSourceLaw S
    rw [Measure.map_const, measure_univ, one_smul, competingClockExitKernel_apply]
    simp [hA]



private theorem competingClockResidualJumpLaw [Fintype L] [LinearOrder L] [Finite C]
    [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c : C) (used : Finset L) :
    (competingClockResidualLaw S c used).map (competingClockJumpAt S c) =
      competingClockExitKernel S c := by
  classical
  let μc : L → Measure ℝ := fun l => if l ∈ S.active c ∨ l ∉ used then
    expMeasure (S.rate l) else Measure.dirac 0
  let _ : ∀ l, IsProbabilityMeasure (μc l) := fun l => by
    simp only [μc]
    split_ifs
    · exact isProbabilityMeasure_expMeasure (S.rate_pos l)
    · infer_instance
  have hμ : competingClockResidualLaw S c used = Measure.pi μc := rfl
  have hactive : ∀ w : ↥(S.active c), μc w = expMeasure (S.rate w) := by
    intro w
    simp [μc, w.property]
  by_cases hA : (S.active c).Nonempty
  · let _ : Nonempty ↥(S.active c) := ⟨⟨hA.choose, hA.choose_spec⟩⟩
    have hnext : Measurable (fun t : ↥(S.active c) → ℝ =>
        S.next c (competingClockWinner hA t)) := by
      convert (((competingClockWinnerSimple hA).comp id measurable_id).map
          (fun w : ↥(S.active c) => S.next c w)).measurable using 1
      ext t
      simp only [SimpleFunc.map_apply, SimpleFunc.coe_comp, Function.comp_apply,
        SimpleFunc.coe_mk, competingClockWinnerSimple]
      rfl
    have hF : Measurable (fun t : ↥(S.active c) → ℝ =>
        (earliestClock t, S.next c (competingClockWinner hA t))) :=
      measurable_earliestClock.prodMk hnext
    have hJ : Measurable (fun ξ : L → ℝ =>
        (earliestClock (fun w : ↥(S.active c) => ξ w),
          S.next c (competingClockWinner hA (fun w : ↥(S.active c) => ξ w)))) := by
      exact hF.comp (Measurable.of_eval fun w => measurable_pi_apply (w : L))
    rw [hμ, competingClockExitKernel_apply]
    rw [← show (fun ξ : L → ℝ =>
        (earliestClock (fun w : ↥(S.active c) => ξ w),
          S.next c (competingClockWinner hA (fun w : ↥(S.active c) => ξ w)))) =
        competingClockJumpAt S c from by
      funext ξ
      simp only [competingClockJumpAt, hA, ↓reduceDIte]
      apply Prod.ext
      · dsimp only
        exact (competingClockWinner_clock_eq_earliestClock hA
        (fun w : ↥(S.active c) => ξ w)).symm
      · rfl]
    have hR : (∑ w : ↥(S.active c), S.rate w) = competingClockTotalRate S c := by
      unfold competingClockTotalRate
      apply Finset.sum_attach
    have hN : (∑ w : ↥(S.active c), ENNReal.ofReal (S.rate w) •
        Measure.dirac (S.next c w)) = competingClockNextMeasure S c := by
      unfold competingClockNextMeasure
      change (∑ w ∈ (S.active c).attach, ENNReal.ofReal (S.rate w) •
        Measure.dirac (S.next c w)) = _
      exact Finset.sum_attach (S.active c)
        (fun l => ENNReal.ofReal (S.rate l) • Measure.dirac (S.next c l))
    simpa only [hA, ↓reduceIte, hR, hN] using
      CompetingClocksAux.independent_exponential_race_target_law_of_pi hA μc
        (fun w : ↥(S.active c) => S.rate w) (fun w => S.rate_pos w) hactive
        (competingClockWinner hA) (fun w : ↥(S.active c) => S.next c w)
        (fun _ _ ht => competingClockWinner_eq_of_mem_clockWins hA ht) hJ hF
  · have hjump : competingClockJumpAt S c = fun _ => (0, c) := by
      funext ρ
      simp [competingClockJumpAt, hA]
    rw [hμ, hjump, Measure.map_const, measure_univ, one_smul, competingClockExitKernel_apply]
    simp [hA]


end BGW.Probability
