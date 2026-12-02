/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.BranchingRandomWalk.ChaseEscape
public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import BGW.Probability.ExponentialResidual
public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAux
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAux
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxLaw
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFiniteSet
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxSurvival
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxProjective
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRecovery
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFoundation
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFoundation
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxCoupling
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRateIdentity
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxPath
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFinal
/-!
# Chase--escape CTMC and its exponential-clock coupling
Finite ancestor-closed restrictions specify the exact infected/recovered-neighbour Markov rates.
The all-time product-path law needs no nonexplosion assumption. The source has independent
unit recovery and rate-`lam` infection clocks, weak infection gates, strict/permanent recovery.
Ever-infection uses integer-time samples; extended counts preserve infinity. Delayed
starts occur only in the source; the rate-law interface for coupling and finite sets has zero delay.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal Topology
namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite
/-!
## Status, configurations, and transitions
-/
/-- Nested finite rate chains have the same restriction law; this projective consistency
avoids choosing any global jump enumeration. -/
theorem chaseEscapeFiniteRateLaw_restrict (T : Tree) (lam : ℝ) {A U V : Finset Address} (hA :
    IsChaseEscapeInitialConfiguration T A) (hU : IsChaseEscapeSubtree T U) (hV :
    IsChaseEscapeSubtree T V) (hUV : U ⊆ V) : (chaseEscapeFiniteRateLaw T lam A V).map
    (chaseEscapeFiniteRestrictPath hUV) = chaseEscapeFiniteRateLaw T lam A U := by
  by_cases hlam : 0 < lam
  · exact ChaseEscapeCTMCAuxFinal.finiteRateLaw_restrict_of_pos T hlam hA hU hV hUV
  · exact ChaseEscapeCTMCAuxFinal.finiteRateLaw_restrict_of_nonpos T hlam hA hU hV hUV
/-- Any finite list of time-and-vertex observations lies in one finite rooted subtree. -/
theorem chaseEscape_timeVertices_do_finally_contain (T : Tree) {ι : Type*} [Finite ι]
    (u : ι → Address) (hu : ∀ i, Present T (u i)) :
    ∃ U : Finset Address, IsChaseEscapeSubtree T U ∧ ∀ i, u i ∈ U := by
  exact timeVertices_do_finally_contain T u hu
/-- Uniqueness of the whole product-path law from the finite rooted restrictions.
The `_hA` premise retains the valid-initial-data domain and its local exemption. -/
@[nolint unusedArguments]
theorem chaseEscapeRateLaw_unique (T : Tree) (lam : ℝ) (A : Finset Address)
    (_hA : IsChaseEscapeInitialConfiguration T A) {μ ν : Measure ChaseEscapePath} (hμ :
    ChaseEscapeRateLaw T lam A μ) (hν : ChaseEscapeRateLaw T lam A ν) : μ = ν := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let _ : IsProbabilityMeasure ν := hν.1
  exact ChaseEscapeCTMCAuxProjective.path_law_unique T ChaseEscapeStatus.S
    (fun U hU => (hμ.2.1 U hU).trans (hν.2.1 U hU).symm) hμ.2.2 hν.2.2
/-! ## Source exponential-clock construction -/
/-- Existence for the independent rate specification, witnessed by the zero-delay source clock
construction but stated without any equality of final states or count proxy. -/
theorem chaseEscapeClockPathLaw_rateLaw (T : Tree) (lam : ℝ) (hlam : 0 < lam)
    (A : Finset Address) (hA : IsChaseEscapeInitialConfiguration T A) :
    ChaseEscapeRateLaw T lam A (chaseEscapeClockPathLaw T lam A 0) := by
  exact ChaseEscapeCTMCAuxFinal.clockPathLaw_rateLaw T lam hlam A hA
/-- Existence of the all-time product-measurable rate law, without a nonexplosion premise. -/
theorem chaseEscapeRateLaw_exists (T : Tree) (lam : ℝ) (hlam : 0 < lam)
    (A : Finset Address) (hA : IsChaseEscapeInitialConfiguration T A) :
    ∃ μ : Measure ChaseEscapePath, ChaseEscapeRateLaw T lam A μ := by
  exact ⟨chaseEscapeClockPathLaw T lam A 0,
    chaseEscapeClockPathLaw_rateLaw T lam hlam A hA⟩
/-- Full `thm:coupl1` [Kortchemski2013]: every zero-delay root rate law equals the exact source
clock-path law as a measure on all product-measurable paths. It is not replaced by equality of
final counts. -/
theorem chaseEscapeCTMC_eq_clockCoupling (T : Tree) (lam : ℝ) (hlam : 0 < lam)
    (μ : Measure ChaseEscapePath) (hμ : ChaseEscapeRateLaw T lam {[]} μ) :
    μ = chaseEscapeClockPathLaw T lam {[]} 0 := by
  apply chaseEscapeRateLaw_unique T lam {[]} (by simp [IsChaseEscapeSubtree]) hμ
  exact chaseEscapeClockPathLaw_rateLaw T lam hlam {[]} (by simp [IsChaseEscapeSubtree])
/-!
## Ever-infected vertices and counts
-/
/-- The measurable integer-time sampling observable for ever-infection. On source clock paths it
agrees with literal ever-infection because `R` is permanent. -/
def chaseEscapeEverInfected (X : ChaseEscapePath) : Set Address :=
  {u | ∃ n : ℕ, X n u = .I ∨ X n u = .R}
/-- The integer-time ever-infected set is product-measurable. -/
theorem measurable_chaseEscapeEverInfected : Measurable chaseEscapeEverInfected := by
  exact ChaseEscapeCTMCAuxSurvival.measurable_everInfected
    ChaseEscapeStatus.I ChaseEscapeStatus.R
/-- The weak-gate surviving set of the source clock construction. -/
def chaseEscapeClockSurviving (T : Tree) (A : Finset Address) (x : ℝ)
    (c : Address → ℝ × ℝ) : Set Address := {u | chaseEscapeSurvives T A x c u}
/-- Pathwise identification of ever-infected vertices with the weak-gate surviving set. -/
theorem chaseEscapeEverInfected_eq_surviving (T : Tree) (A : Finset Address) (x : ℝ) (c :
    Address → ℝ × ℝ) : chaseEscapeEverInfected (chaseEscapeClockPath T A x c) =
    chaseEscapeClockSurviving T A x c := by
  apply ChaseEscapeCTMCAuxSurvival.sampled_eq_survival ChaseEscapeStatus.S
    ChaseEscapeStatus.I ChaseEscapeStatus.R (by decide) (by decide)
    (I := chaseEscapeInfectionTime A c)
  intro t u
  rfl
/-- On constructed clock paths, the integer samples equal the real-time `I ∨ R` event;
together with `chaseEscapeEverInfected_eq_surviving`, both identify the surviving set. -/
theorem chaseEscapeEverInfected_eq_realTimeEverInfected (T : Tree) (A : Finset Address)
    (x : ℝ) (c : Address → ℝ × ℝ) :
    chaseEscapeEverInfected (chaseEscapeClockPath T A x c) =
      {u | ∃ t : ℝ≥0, chaseEscapeClockPath T A x c t u = .I ∨
        chaseEscapeClockPath T A x c t u = .R} := by
  ext u
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨t, ht⟩
    rw [chaseEscapeEverInfected_eq_surviving]
    change chaseEscapeSurvives T A x c u
    by_contra h
    simp [chaseEscapeClockPath, h] at ht
/-- The infinite-safe number of ever-infected vertices in generation `n`. -/
def chaseEscapeGenerationCount (X : ChaseEscapePath) (n : ℕ) : ℝ≥0∞ :=
  ENat.toENNReal ({u ∈ chaseEscapeEverInfected X | u.length = n}.encard)
/-- Generation-wise ever-infected counts are measurable. -/
theorem measurable_chaseEscapeGenerationCount (n : ℕ) :
    Measurable (fun X => chaseEscapeGenerationCount X n) := by
  apply (measurable_of_countable ENat.toENNReal).comp
  apply measurable_encard.comp
  exact measurable_chaseEscapeEverInfected.inter measurable_const
/-- The infinite-safe total number of ever-infected vertices. -/
def chaseEscapeEverInfectedCount (X : ChaseEscapePath) : ℝ≥0∞ :=
  ENat.toENNReal (chaseEscapeEverInfected X).encard
/-- The total ever-infected count is measurable. -/
theorem measurable_chaseEscapeEverInfectedCount : Measurable chaseEscapeEverInfectedCount := by
  exact (measurable_of_countable ENat.toENNReal).comp
    (measurable_encard.comp measurable_chaseEscapeEverInfected)
/-- Binary generation-wise `cor:coupl1` [Kortchemski2013], retaining all infinite cardinals. -/
theorem chaseEscapeCTMC_generationCount_eq (lam : ℝ) (hlam : 0 < lam) (μ : Measure
    ChaseEscapePath) (hμ : ChaseEscapeRateLaw chaseEscapeBinaryTree lam {[]} μ) (n : ℕ) : μ.map
    (fun X => chaseEscapeGenerationCount X n) = (chaseEscapeClockFieldLaw lam).map (fun c =>
    ((survivingGeneration 0 (chaseEscapeReproductionField c) n).card : ℝ≥0∞)) := by
  rw [chaseEscapeCTMC_eq_clockCoupling _ _ hlam μ hμ, chaseEscapeClockPathLaw,
    Measure.map_map (measurable_chaseEscapeGenerationCount n)
      (measurable_chaseEscapeClockPath chaseEscapeBinaryTree {[]} 0)]
  apply Measure.map_congr
  filter_upwards [] with c
  simp only [Function.comp_apply, chaseEscapeGenerationCount,
    chaseEscapeEverInfected_eq_surviving]
  exact ChaseEscapeCTMCAuxLaw.binary_clockSurviving_generation_encard c n
/-- Binary total-count `cor:coupl1` [Kortchemski2013], with no truncation of an infinite final
infected set. -/
theorem chaseEscapeCTMC_totalCount_eq (μ : Measure ChaseEscapePath)
    (hμ : ChaseEscapeRateLaw chaseEscapeBinaryTree (sharedShiftCriticalRate 2) {[]} μ) :
    μ.map chaseEscapeEverInfectedCount =
      (fieldLaw sharedShiftCriticalBinaryLaw).map (totalSurvivingProgeny 0) := by
  have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure hlam
  have hfield : (chaseEscapeClockFieldLaw (sharedShiftCriticalRate 2)).map
      chaseEscapeReproductionField = fieldLaw sharedShiftCriticalBinaryLaw := by
    rw [chaseEscapeClockFieldLaw, dite_eq_left hlam]
    exact chaseEscapeReproductionLaw _ _
  calc
    μ.map chaseEscapeEverInfectedCount =
        ((chaseEscapeClockFieldLaw (sharedShiftCriticalRate 2)).map
          (chaseEscapeClockPath chaseEscapeBinaryTree {[]} 0)).map
            chaseEscapeEverInfectedCount := by
      rw [← chaseEscapeClockPathLaw, ← chaseEscapeCTMC_eq_clockCoupling _ _ hlam μ hμ]
    _ = (chaseEscapeClockFieldLaw (sharedShiftCriticalRate 2)).map
        (chaseEscapeEverInfectedCount ∘ chaseEscapeClockPath chaseEscapeBinaryTree {[]} 0) :=
      Measure.map_map measurable_chaseEscapeEverInfectedCount
        (measurable_chaseEscapeClockPath _ _ _)
    _ = (chaseEscapeClockFieldLaw (sharedShiftCriticalRate 2)).map
        ((totalSurvivingProgeny 0) ∘ chaseEscapeReproductionField) :=
      Measure.map_congr (Filter.Eventually.of_forall fun c => by
        unfold chaseEscapeEverInfectedCount
        simp only [Function.comp_apply]
        rw [chaseEscapeEverInfected_eq_surviving]
        exact ChaseEscapeCTMCAuxLaw.binary_clockSurviving_encard c)
    _ = ((chaseEscapeClockFieldLaw (sharedShiftCriticalRate 2)).map
        chaseEscapeReproductionField).map (totalSurvivingProgeny 0) :=
      (Measure.map_map (measurable_totalSurvivingProgeny_at 0)
        (by fun_prop [chaseEscapeReproductionField])).symm
    _ = (fieldLaw sharedShiftCriticalBinaryLaw).map (totalSurvivingProgeny 0) := by
      rw [hfield]
/-- The real strict tail of the measurable ever-infected count under an arbitrary path law.
For an arbitrary measure this uses `toReal`, which returns zero at infinite mass. -/
def chaseEscapeFiniteSetCTMCTail (μ : Measure ChaseEscapePath) (n : ℕ) : ℝ :=
  (μ {X | (n : ℝ≥0∞) < chaseEscapeEverInfectedCount X}).toReal
/-- At the critical binary parameter, positive progeny beyond the root has the exact two-clock race
probability `2*λc/(1+2*λc)`. -/
theorem chaseEscape_binary_root_count_gt_one (μ : Measure ChaseEscapePath)
    (hμ : ChaseEscapeRateLaw chaseEscapeBinaryTree (sharedShiftCriticalRate 2) {[]} μ) :
    μ {X | (1 : ℝ≥0∞) < chaseEscapeEverInfectedCount X} =
      ENNReal.ofReal (2 * sharedShiftCriticalRate 2 / (1 + 2 * sharedShiftCriticalRate 2)) := by
  have hset : MeasurableSet {z : ℝ≥0∞ | 1 < z} :=
    measurableSet_lt measurable_const measurable_id
  change μ (chaseEscapeEverInfectedCount ⁻¹' {z : ℝ≥0∞ | 1 < z}) = _
  rw [← Measure.map_apply measurable_chaseEscapeEverInfectedCount hset,
    chaseEscapeCTMC_totalCount_eq μ hμ,
    Measure.map_apply (measurable_totalSurvivingProgeny_at 0) hset]
  change (fieldLaw sharedShiftCriticalBinaryLaw) {ω | 1 < totalSurvivingProgeny 0 ω} = _
  rw [critical_binary_progeny_tail_one le_rfl]; norm_num; congr 1
  have hc : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  field_simp [ne_of_gt (show 0 < 1 + 2 * sharedShiftCriticalRate 2 by positivity)]; ring
/-!
## Narrow one-child and leaf tests
-/
private theorem chaseEscapeStatus_sum {α : Type*} [AddCommMonoid α] (f : ChaseEscapeStatus → α)
    : (∑ x : ChaseEscapeStatus, f x) = f .S + (f .I + (f .R + 0)) := by
  rfl
private theorem chaseEscape_oneChild_totalRate_initial (lam : ℝ) (hlam : 0 < lam) :
    chaseEscapeTotalRate chaseEscapeOneChildTree lam chaseEscapeOneChildVertices
      (chaseEscapeRestrictConfig chaseEscapeOneChildVertices
        (chaseEscapeInitialConfig chaseEscapeOneChildTree {[]})) = 1 + lam := by
  classical
  rw [chaseEscapeTotalRate, Fintype.sum_sigma]
  simp_rw [chaseEscapeStatus_sum]
  rw [finite_pair_sum]
  norm_num [hlam, Finset.sum_attach, chaseEscapeTransitionRate_eq, chaseEscapeInfectionRate,
    chaseEscapeRecoveryRate, chaseEscapeInfectedNeighbours, chaseEscapeRecoveredNeighbours,
    chaseEscapeExtendConfig, chaseEscapeRestrictConfig, chaseEscapeInitialConfig,
    chaseEscapeOneChildTree, chaseEscapeOneChildVertices, prune, pruneRaw, Present, child, degree]
private theorem chaseEscape_oneChild_holding_law (lam : ℝ) (hlam : 0 < lam) :
    ((chaseEscapeExitKernel chaseEscapeOneChildTree lam chaseEscapeOneChildVertices)
    (chaseEscapeRestrictConfig chaseEscapeOneChildVertices (chaseEscapeInitialConfig
    chaseEscapeOneChildTree {[]}))).map Prod.fst = expMeasure (1 + lam) := by
  rw [chaseEscapeExitKernel_map_fst, chaseEscape_oneChild_totalRate_initial lam hlam]
  simp only [ite_eq_right (by positivity : 1 + lam ≠ 0)]
private theorem chaseEscape_oneChild_infectionFirst_probability (lam : ℝ) (hlam : 0 < lam) :
    ((chaseEscapeExitKernel chaseEscapeOneChildTree lam chaseEscapeOneChildVertices)
    (chaseEscapeRestrictConfig chaseEscapeOneChildVertices (chaseEscapeInitialConfig
    chaseEscapeOneChildTree {[]}))) {p | p.2 ⟨[1], by simp [chaseEscapeOneChildVertices]⟩ = .I}
    = ENNReal.ofReal (lam / (1 + lam)) := by
  have hne : (⟨[1], by simp [chaseEscapeOneChildVertices]⟩ :
      ↥chaseEscapeOneChildVertices) ≠ ⟨[], by simp [chaseEscapeOneChildVertices]⟩ := by
    intro h
    have hv := congrArg Subtype.val h
    simp at hv
  let u₁ : ↥chaseEscapeOneChildVertices :=
    ⟨[1], by simp [chaseEscapeOneChildVertices]⟩
  have hm : MeasurableSet {c : ChaseEscapeFiniteConfig chaseEscapeOneChildVertices |
      c u₁ = ChaseEscapeStatus.I} := measurableSet_eq_fun (by fun_prop) measurable_const
  have H := congrArg (fun m : Measure (ChaseEscapeFiniteConfig chaseEscapeOneChildVertices) =>
    m {c | c u₁ = ChaseEscapeStatus.I}) (chaseEscapeExitKernel_map_snd
      chaseEscapeOneChildTree lam chaseEscapeOneChildVertices
      (chaseEscapeRestrictConfig chaseEscapeOneChildVertices
        (chaseEscapeInitialConfig chaseEscapeOneChildTree {[]})))
  rw [Measure.map_apply measurable_snd hm] at H
  change ((chaseEscapeExitKernel chaseEscapeOneChildTree lam chaseEscapeOneChildVertices)
      (chaseEscapeRestrictConfig chaseEscapeOneChildVertices
        (chaseEscapeInitialConfig chaseEscapeOneChildTree {[]})))
    (Prod.snd ⁻¹' {c | c u₁ = ChaseEscapeStatus.I}) = _
  rw [H, chaseEscape_oneChild_totalRate_initial lam hlam]
  simp only [ite_eq_right (by positivity : 1 + lam ≠ 0)]
  rw [Measure.smul_apply]
  have hsum : (∑ q : ChaseEscapeTransition chaseEscapeOneChildVertices,
      ENNReal.ofReal (chaseEscapeTransitionRate chaseEscapeOneChildTree lam
        chaseEscapeOneChildVertices (chaseEscapeRestrictConfig chaseEscapeOneChildVertices
          (chaseEscapeInitialConfig chaseEscapeOneChildTree {[]})) q) •
        Measure.dirac (chaseEscapeApplyTransition
          (chaseEscapeRestrictConfig chaseEscapeOneChildVertices
            (chaseEscapeInitialConfig chaseEscapeOneChildTree {[]})) q))
      {c | c u₁ = ChaseEscapeStatus.I} = ENNReal.ofReal lam := by
    rw [Fintype.sum_sigma]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    simp only [chaseEscapeStatus_sum]
    rw [finite_pair_sum (β := ℝ≥0∞)]
    norm_num [hlam, hne, Set.indicator_apply, Function.update, degree,
      chaseEscapeApplyTransition, chaseEscapeTransitionRate_eq,
      chaseEscapeInfectionRate, chaseEscapeRecoveryRate, chaseEscapeInfectedNeighbours,
      chaseEscapeRecoveredNeighbours, chaseEscapeExtendConfig, chaseEscapeRestrictConfig,
      chaseEscapeInitialConfig, chaseEscapeOneChildTree, chaseEscapeOneChildVertices, prune,
      pruneRaw, Present, child, u₁]
  rw [hsum, smul_eq_mul, ENNReal.ofReal_div_of_pos (by positivity : 0 < 1 + lam)]
  simp only [div_eq_mul_inv, mul_comm]
private theorem chaseEscape_oneChild_timedCylinder (lam : ℝ) (hlam : 0 < lam) (μ : Measure
    ChaseEscapePath) (hμ : ChaseEscapeRateLaw chaseEscapeOneChildTree lam {[]} μ) {s t : ℝ≥0}
    (hst : s ≤ t) : μ {X | X s [1] = .I ∧ X t [] = .R} = ENNReal.ofReal ((1 - Real.exp (-(lam *
    (s : ℝ)))) * (Real.exp (-(s : ℝ)) - Real.exp (-(t : ℝ))) +
      Real.exp (-(s : ℝ)) * ((s : ℝ) - (1 - Real.exp (-(lam * (s : ℝ)))) / lam)) := by
  rw [chaseEscapeCTMC_eq_clockCoupling chaseEscapeOneChildTree lam hlam μ hμ]
  have hm : MeasurableSet {X : ChaseEscapePath | X s [1] = .I ∧ X t [] = .R} := by measurability
  rw [chaseEscapeClockPathLaw, Measure.map_apply
    (measurable_chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0) hm]
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : Address, IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod (expMeasure lam)) :=
    fun _ => inferInstance
  let g : (Address → ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
    fun c => ((c []).1, ((c [1]).2, (c [1]).1))
  have hg : Measurable g := by fun_prop
  have hglaw : (chaseEscapeClockFieldLaw lam).map g =
      (expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure (1 : ℝ))) := by
    rw [chaseEscapeClockFieldLaw, dite_eq_left hlam]
    exact ChaseEscapeCTMCAuxLaw.oneChild_threeClock_law lam hlam
  have hgood : ∀ᵐ c ∂chaseEscapeClockFieldLaw lam,
      0 ≤ (c []).1 ∧ 0 ≤ (c [1]).2 ∧ 0 ≤ (c [1]).1 := by
    rw [chaseEscapeClockFieldLaw, dite_eq_left hlam]
    exact ChaseEscapeCTMCAuxLaw.oneChild_threeClock_nonneg lam hlam
  have hchild (c : Address → ℝ × ℝ) :
      chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c s [1] = .I ↔
      (c [1]).2 ≤ (c []).1 ∧ (c [1]).2 ≤ (s : ℝ) ∧
        (s : ℝ) < (c []).1 + (c [1]).1 := by
    rw [chaseEscapeClockPath]
    by_cases hg : (c [1]).2 ≤ (c []).1
    · have hs := (ChaseEscapeCTMCAuxLaw.oneChild_survives_one c).2 hg
      rw [ite_eq_left hs, ChaseEscapeCTMCAuxLaw.oneChild_recoveryTime_one,
      ChaseEscapeCTMCAuxLaw.oneChild_infectionTime_one]
      split_ifs <;> simp_all
    · have hs : ¬chaseEscapeSurvives chaseEscapeOneChildTree {[]} 0 c [1] :=
        fun h => hg ((ChaseEscapeCTMCAuxLaw.oneChild_survives_one c).1 h)
      rw [ite_eq_right hs]
      simp_all
  have hroot (c : Address → ℝ × ℝ) :
      chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c t [] = .R ↔
      (c []).1 ≤ (t : ℝ) := by
    rw [chaseEscapeClockPath, ite_eq_left (ChaseEscapeCTMCAuxLaw.oneChild_survives_nil c),
    ChaseEscapeCTMCAuxLaw.oneChild_recoveryTime_nil,
    ChaseEscapeCTMCAuxLaw.oneChild_infectionTime_nil]
    split_ifs <;> simp_all
  let S : Set (ℝ × (ℝ × ℝ)) := {p | 0 ≤ p.1 ∧ p.1 ≤ (t : ℝ) ∧ 0 ≤ p.2.1 ∧
    p.2.1 ≤ p.1 ∧ p.2.1 ≤ (s : ℝ) ∧ 0 ≤ p.2.2 ∧ (s : ℝ) < p.1 + p.2.2}
  have hset : {c | chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c s [1] = .I ∧
        chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c t [] = .R} ∩
      {c | 0 ≤ (c []).1 ∧ 0 ≤ (c [1]).2 ∧ 0 ≤ (c [1]).1} = g ⁻¹' S := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hchild, hroot, Set.mem_preimage, S, g]
    aesop
  calc
    _ = (chaseEscapeClockFieldLaw lam)
        ({c | chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c s [1] = .I ∧
          chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c t [] = .R} ∩
        {c | 0 ≤ (c []).1 ∧ 0 ≤ (c [1]).2 ∧ 0 ≤ (c [1]).1}) := by
      apply measure_congr
      filter_upwards [hgood] with c hc
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      exact propext ⟨fun h => ⟨h, hc⟩, fun h => h.1⟩
    _ = (chaseEscapeClockFieldLaw lam) (g ⁻¹' S) := congrArg _ hset
    _ = ((chaseEscapeClockFieldLaw lam).map g) S :=
      (Measure.map_apply hg (by dsimp [S]; measurability)).symm
    _ = _ := by
      rw [hglaw]
      exact ChaseEscapeCTMCAuxLaw.oneChild_clock_cylinder_formula hlam s.coe_nonneg hst
/-- On `leaf`, the probability that the root is still infected at `t` is `exp(-t)`. -/
theorem chaseEscape_leaf_infected_probability (lam : ℝ) (hlam : 0 < lam)
    (μ : Measure ChaseEscapePath) (hμ : ChaseEscapeRateLaw leaf lam {[]} μ) (t : ℝ≥0) :
    μ {X | X t [] = .I} = ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  have hcoord : (chaseEscapeClockFieldLaw lam).map (fun c => (c []).1) = expMeasure 1 := by
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
    let _ : ∀ _ : Address, IsProbabilityMeasure ((expMeasure 1).prod (expMeasure lam)) :=
      fun _ => inferInstance
    simp only [chaseEscapeClockFieldLaw, dite_eq_left hlam]
    change Measure.map (Prod.fst ∘ fun c : Address → ℝ × ℝ => c [])
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)) = expMeasure 1
    rw [← Measure.map_map measurable_fst (measurable_pi_apply []),
      Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul]
  rw [chaseEscapeCTMC_eq_clockCoupling leaf lam hlam μ hμ]
  rw [chaseEscapeClockPathLaw, Measure.map_apply
    (measurable_chaseEscapeClockPath leaf {[]} 0)
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  change (chaseEscapeClockFieldLaw lam)
    {c | chaseEscapeClockPath leaf {[]} 0 c t [] = .I} = _
  have hset : {c | chaseEscapeClockPath leaf {[]} 0 c t [] = .I} =
      {c | (t : ℝ) < (c []).1} := by
    ext c
    simp [chaseEscapeClockPath, chaseEscapeSurvives, chaseEscapeSurvivalGate,
      chaseEscapeRecoveryTime, chaseEscapeInfectionTime, Present]
  rw [hset, show {c : Address → ℝ × ℝ | (t : ℝ) < (c []).1} =
      (fun c => (c []).1) ⁻¹' Set.Ioi (t : ℝ) from rfl,
    ← Measure.map_apply (by fun_prop) measurableSet_Ioi, hcoord]
  simpa using BGW.Probability.expMeasure_Ioi_of_nonneg zero_lt_one (t.coe_nonneg)
/-!
## Connected binary finite-set adapter
The binary module supplies the source-clock finite-set definitions and count bridges.
-/
/-- At the critical binary parameter, the general clock field is exactly the binary clock field. -/
theorem chaseEscapeClockFieldLaw_critical :
    chaseEscapeClockFieldLaw (sharedShiftCriticalRate 2) = chaseEscapeClockLaw := by
  rw [chaseEscapeClockFieldLaw,
    dite_eq_left (sharedShiftCriticalRate_pos (by norm_num))]
  rfl
/-- Every critical binary CTMC law from valid connected `A` has the binary source-clock tail
[Kortchemski2013]. The proof uses binary presence to obtain the general
valid-initial-configuration premise. -/
theorem chaseEscapeFiniteSetCTMCTail_eq_clock (A : Finset Address) (hA : IsChaseEscapeInitialSet
    A) (μ : Measure ChaseEscapePath) (hμ : ChaseEscapeRateLaw chaseEscapeBinaryTree
    (sharedShiftCriticalRate 2) A μ) (n : ℕ) : chaseEscapeFiniteSetCTMCTail μ n =
    chaseEscapeFiniteSetTail A n := by
  have hvalid : IsChaseEscapeInitialConfiguration chaseEscapeBinaryTree A :=
    ⟨hA.1, fun u hu => (present_chaseEscapeBinaryTree u).2 (hA.2.1 u hu), hA.2.2⟩
  have hclock := chaseEscapeClockPathLaw_rateLaw chaseEscapeBinaryTree
    (sharedShiftCriticalRate 2) (sharedShiftCriticalRate_pos (by norm_num)) A hvalid
  rw [chaseEscapeRateLaw_unique _ _ _ hvalid hμ hclock]
  have hset (c : Address → ℝ × ℝ) :
      chaseEscapeEverInfectedCount (chaseEscapeClockPath chaseEscapeBinaryTree A 0 c) =
        ENat.toENNReal (chaseEscapeInfectedFrom A c).encard := by
    unfold chaseEscapeEverInfectedCount
    rw [chaseEscapeEverInfected_eq_surviving]
    exact congrArg (fun S : Set Address => ENat.toENNReal S.encard)
      (ChaseEscapeCTMCAuxSurvival.surviving_eq_boundary_branches
        hA.1 hA.2.1 hA.2.2 c)
  unfold chaseEscapeFiniteSetCTMCTail chaseEscapeFiniteSetTail
  rw [chaseEscapeClockPathLaw, Measure.map_apply
    (measurable_chaseEscapeClockPath chaseEscapeBinaryTree A 0)
    (measurableSet_lt measurable_const measurable_chaseEscapeEverInfectedCount)]
  rw [chaseEscapeClockFieldLaw_critical]
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  rw [← hset]
/-- For `A={[],[1]}`, the three boundary vertices have depths `1,2,2`. -/
theorem chaseEscape_boundary_depths_fixture : (chaseEscapeBoundary {[], [1]}).image List.length
    = {1, 2} ∧ ((chaseEscapeBoundary {[], [1]}).filter fun u => u.length = 2).card = 2 := by
  decide
/-- The two depth-two boundary vertices share the recovery sum through `[1]`. -/
theorem chaseEscape_shared_boundaryRecovery_fixture (c : Address → ℝ) :
    chaseEscapeBoundaryRecoveryTime [1, 1] c = chaseEscapeBoundaryRecoveryTime [1, 2] c := by
  simp [chaseEscapeBoundaryRecoveryTime, Fin.sum_univ_two]
private theorem chaseEscape_binary_root_count_clock_fixture :
    (chaseEscapeClockPathLaw chaseEscapeBinaryTree (sharedShiftCriticalRate 2) {[]} 0)
        {X | (1 : ℝ≥0∞) < chaseEscapeEverInfectedCount X} =
      ENNReal.ofReal (2 * sharedShiftCriticalRate 2 / (1 + 2 * sharedShiftCriticalRate 2)) := by
  have hA : IsChaseEscapeInitialSet {[]} := by simp [IsChaseEscapeInitialSet, IsBinaryAddress]
  apply chaseEscape_binary_root_count_gt_one;
    apply chaseEscapeClockPathLaw_rateLaw _ _ (sharedShiftCriticalRate_pos (by norm_num))
  exact ⟨hA.1, fun u hu => (present_chaseEscapeBinaryTree u).2 (hA.2.1 u hu), hA.2.2⟩
private theorem chaseEscape_twoVertex_finiteSet_clock_fixture (n : ℕ) :
    chaseEscapeFiniteSetCTMCTail (chaseEscapeClockPathLaw chaseEscapeBinaryTree
    (sharedShiftCriticalRate 2) {[], [1]} 0) n = chaseEscapeFiniteSetTail {[], [1]} n := by
  have hA : IsChaseEscapeInitialSet {[], [1]} := by
    norm_num [IsChaseEscapeInitialSet, IsBinaryAddress]
  apply chaseEscapeFiniteSetCTMCTail_eq_clock _ hA;
    apply chaseEscapeClockPathLaw_rateLaw _ _ (sharedShiftCriticalRate_pos (by norm_num))
  exact ⟨hA.1, fun u hu => (present_chaseEscapeBinaryTree u).2 (hA.2.1 u hu), hA.2.2⟩
