/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.RandomStartProgenyTail
import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxMeasurable
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
import BGW.Probability.ExponentialResidual
import all BGW.BranchingRandomWalk.ChaseEscapeAuxCard
import all BGW.BranchingRandomWalk.ChaseEscapeAuxClock
import all BGW.BranchingRandomWalk.ChaseEscapeAuxFiniteSet
import all BGW.BranchingRandomWalk.ChaseEscapeAuxGamma

/-!
# Binary chase--escape through the exponential-clock coupling

The final infected set of the critical binary chase--escape process of [Kortchemski2013] is
represented by the killed shared-shift branching random walk. A finite rooted connected initial
set contributes its own cardinal and independent gated descendant progenies, conditional on the
whole recovery vector. The recovery marginal at a boundary vertex of depth `k` is Gamma with
shape `k` and rate one. The limiting binary coefficient is conditional on the explicit AHZ
fixed-start premise `AHZCriticalBinaryFixedStartTail`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## The exponential-clock coupling and its killed BRW -/
/-- At every potential address, including nonbinary addresses used by inactive coordinates, an
independent unit recovery clock and critical infection clock. -/
def chaseEscapeClockLaw : Measure (Address → ℝ × ℝ) :=
  letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  Measure.infinitePi fun _ : Address =>
    (expMeasure 1).prod (expMeasure (sharedShiftCriticalRate 2))
/-- The independent clock carrier is a probability measure. -/
instance : IsProbabilityMeasure chaseEscapeClockLaw := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  unfold chaseEscapeClockLaw
  infer_instance
/-- Convert recovery and infection clocks to a binary reproduction field.  Every coordinate
`j` reads child `j + 1`; only `j < 2` affects survival.  Natural subtraction is avoided. -/
def chaseEscapeReproductionField (c : Address → ℝ × ℝ) : ReproductionField :=
  fun u => (2, fun j => (c u).1 - (c (u ++ [j + 1])).2)
/-- The clock-to-field map is measurable.
Source: [Kortchemski2013].
-/
theorem measurable_chaseEscapeReproductionField :
    Measurable chaseEscapeReproductionField := by
  fun_prop [chaseEscapeReproductionField]
/-- The clock coupling has exactly the critical binary shared-shift reproduction law
`sharedShiftCriticalBinaryLaw`.
Source: [Kortchemski2013].
-/
theorem chaseEscapeClockLaw_map_reproductionField :
    chaseEscapeClockLaw.map chaseEscapeReproductionField =
      fieldLaw sharedShiftCriticalBinaryLaw := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  exact chaseEscapeReproductionLaw _ _
/-- An address of the infinite binary tree: every edge label is either one or two. -/
def IsBinaryAddress (u : Address) : Prop :=
  ∀ j ∈ u, j = 1 ∨ j = 2
/-- Every vertex appearing in a surviving generation is finally infected.  Equivalently, all its
positions from the root through the vertex itself are nonnegative.  Zero-delay starts are the
case `x = 0`; a positive `x` is the delay convention of `cor:coupl1`. -/
def chaseEscapeInfected (x : ℝ) (c : Address → ℝ × ℝ) : Set Address :=
  {u | ∃ n : ℕ, u ∈ survivingGeneration x (chaseEscapeReproductionField c) n}
/-- Membership is binary presence together with nonnegativity of every source-clock prefix.
For `x < 0` there are no infected vertices; nonbinary addresses never satisfy the right side.
Source: [Kortchemski2013].
-/
theorem mem_chaseEscapeInfected (x : ℝ) (c : Address → ℝ × ℝ) (u : Address) :
    u ∈ chaseEscapeInfected x c ↔
      IsBinaryAddress u ∧
        ∀ m : ℕ, m ≤ u.length →
          (∑ k ∈ Finset.range m, (c (u.take (k + 1))).2) ≤
            x + ∑ k ∈ Finset.range m, (c (u.take k)).1 := by
  change (∃ n, u ∈ survivingGeneration x (fun w : Address =>
    (2, fun j => (c w).1 - (c (w ++ [j + 1])).2)) n) ↔ _
  rw [mem_survivingSet_clock_general x (fun w => (c w).1) (fun w => (c w).2) u]
  apply and_congr_right
  intro hu
  exact survivesAt_clock_general x (fun w => (c w).1) (fun w => (c w).2) u
    (fun j hj => by have := hu j hj; omega)
/-- The final infected set depends measurably on the independent clock field.
Source: [Kortchemski2013].
-/
theorem measurable_chaseEscapeInfected (x : ℝ) :
    Measurable (chaseEscapeInfected x) := by
  apply Measurable.of_mem
  intro u
  apply measurableSet_setOfPred.mp
  exact measurableSet_survivingSet_clock_general
    (fun _ : Address → ℝ × ℝ => x)
    (fun (c : Address → ℝ × ℝ) w => (c w).1)
    (fun (c : Address → ℝ × ℝ) w => (c w).2) measurable_const
    (fun w => (measurable_pi_apply w).fst) (fun w => (measurable_pi_apply w).snd) u
/-- The total final infected count, retaining `⊤` when infinitely many vertices are
infected. -/
def chaseEscapeInfectedCount (x : ℝ) (c : Address → ℝ × ℝ) : ℝ≥0∞ :=
  ENat.toENNReal (chaseEscapeInfected x c).encard
/-- The total final infected count is measurable.
Source: [Kortchemski2013].
-/
theorem measurable_chaseEscapeInfectedCount (x : ℝ) :
    Measurable (chaseEscapeInfectedCount x) := by
  exact (measurable_of_countable ENat.toENNReal).comp
    (measurable_encard.comp (measurable_chaseEscapeInfected x))
/-- The coupling-defined infected cardinal is literally `totalSurvivingProgeny`, including the
infinite case.  This is the pathwise form of `cor:coupl1`; no CTMC assertion is made.
Source: [Kortchemski2013].
-/
theorem chaseEscapeInfectedCount_eq_totalSurvivingProgeny (x : ℝ) (c : Address → ℝ × ℝ) :
    chaseEscapeInfectedCount x c =
      totalSurvivingProgeny x (chaseEscapeReproductionField c) := by
  exact ChaseEscapeAuxCard.encard_survivingSet _ _
/-- The law of the chase--escape total infected count with zero delay. -/
def chaseEscapeRootLaw : Measure ℝ≥0∞ :=
  chaseEscapeClockLaw.map (chaseEscapeInfectedCount 0)

/-- The root coupling has the same total-progeny law as the critical binary killed BRW at zero.
This is the distributional form of `cor:coupl1` within the adopted clock construction.
Source: [Kortchemski2013].
-/
theorem chaseEscapeRootLaw_eq :
    chaseEscapeRootLaw =
      (fieldLaw sharedShiftCriticalBinaryLaw).map (totalSurvivingProgeny 0) := by
  unfold chaseEscapeRootLaw
  calc
    _ = chaseEscapeClockLaw.map
        ((totalSurvivingProgeny 0) ∘ chaseEscapeReproductionField) :=
      Measure.map_congr (ae_of_all _ fun c =>
        chaseEscapeInfectedCount_eq_totalSurvivingProgeny 0 c)
    _ = (chaseEscapeClockLaw.map chaseEscapeReproductionField).map
        (totalSurvivingProgeny 0) :=
      (Measure.map_map (measurable_totalSurvivingProgeny_at 0)
        measurable_chaseEscapeReproductionField).symm
    _ = _ := by rw [chaseEscapeClockLaw_map_reproductionField]

/-- The real strict tail of the root coupling's total infected count. -/
def chaseEscapeRootTail (n : ℕ) : ℝ :=
  (chaseEscapeRootLaw {z | (n : ℝ≥0∞) < z}).toReal

/-! ## Finite rooted connected initial sets and their boundary -/

/-- A finite connected initial set containing the root, encoded by root membership, binary
addresses, and closure under `List.dropLast` (the parent operation). -/
def IsChaseEscapeInitialSet (A : Finset Address) : Prop :=
  [] ∈ A ∧ (∀ u ∈ A, IsBinaryAddress u) ∧ ∀ u ∈ A, u.dropLast ∈ A

/-- The external binary boundary: children of vertices of `A` which do not lie in `A`.  Duplicates
are removed by the finite-set construction. -/
def chaseEscapeBoundary (A : Finset Address) : Finset Address :=
  (A.biUnion fun u => {u ++ [1], u ++ [2]}) \ A

private theorem chaseEscapeBoundary_dropLast {A : Finset Address}
    (b : ↥(chaseEscapeBoundary A)) : b.1.dropLast ∈ A := by
  have hb := (Finset.mem_sdiff.mp b.2).1
  simp only [chaseEscapeBoundary, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton] at hb
  obtain ⟨a, ha, hb⟩ := hb
  rcases hb with hb | hb <;> rw [hb] <;> simpa using ha

private theorem chaseEscapeBoundary_append_ne {A : Finset Address}
    (hA : IsChaseEscapeInitialSet A) {a : Address} (ha : a ∈ A)
    (b : ↥(chaseEscapeBoundary A)) (v : Address) : b.1 ++ v ≠ a := by
  intro heq
  have hbA : b.1 ∈ A := ChaseEscapeAuxCard.mem_of_prefix_of_dropLast hA.2.2 ha ⟨v, heq⟩
  exact (Finset.mem_sdiff.mp b.2).2 hbA

private theorem chaseEscapeBoundary_append_inj {A : Finset Address}
    (hA : IsChaseEscapeInitialSet A) (b b' : ↥(chaseEscapeBoundary A)) (v v' : Address)
    (heq : b.1 ++ v = b'.1 ++ v') : b = b' := by
  have key (b b' : ↥(chaseEscapeBoundary A)) (hp : b.1 <+: b'.1) : b = b' := by
    by_contra hne
    obtain ⟨w, hw⟩ := hp
    have hwne : w ≠ [] := by
      intro hw0
      apply hne
      apply Subtype.ext
      simpa [hw0] using hw
    have hpdrop : b.1 <+: b'.1.dropLast := by
      refine ⟨w.dropLast, ?_⟩
      rw [← hw]
      simp [hwne]
    have hbA := ChaseEscapeAuxCard.mem_of_prefix_of_dropLast hA.2.2
      (chaseEscapeBoundary_dropLast b') hpdrop
    exact (Finset.mem_sdiff.mp b.2).2 hbA
  rcases le_total b.1.length b'.1.length with hlen | hlen
  · apply key b b'
    rw [List.prefix_iff_eq_take]
    have ht := congrArg (List.take b.1.length) heq
    simpa [List.take_append, hlen] using ht
  · symm
    apply key b' b
    rw [List.prefix_iff_eq_take]
    have ht := congrArg (List.take b'.1.length) heq.symm
    simpa [List.take_append, hlen] using ht

/-- The recovery time of the parent of a nonempty address `u`, as the sum of the unit clocks from
the root through that parent.  At the empty address the raw totalized value is zero. -/
def chaseEscapeBoundaryRecoveryTime (u : Address) (c : Address → ℝ) : ℝ :=
  ∑ k : Fin u.length, c (u.take k.val)

/-- The parent recovery time is measurable in the common recovery-clock field.
Source: [Kortchemski2013].
-/
theorem measurable_chaseEscapeBoundaryRecoveryTime (u : Address) :
    Measurable (chaseEscapeBoundaryRecoveryTime u) := by
  fun_prop [chaseEscapeBoundaryRecoveryTime]

/-- The independent unit exponential clocks on all addresses, used jointly rather than marginally
to construct the boundary recovery vector. -/
def chaseEscapeRecoveryClockLaw : Measure (Address → ℝ) :=
  letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  Measure.infinitePi fun _ : Address => expMeasure 1

/-- The independent recovery-clock carrier is a probability measure. -/
instance : IsProbabilityMeasure chaseEscapeRecoveryClockLaw := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  unfold chaseEscapeRecoveryClockLaw
  infer_instance

/-- At positive depth, parent recovery is Gamma with shape `|u|` and rate one, as in the proof of
`thm:tail2(i)`.  Thus a depth-one boundary vertex has an exponential recovery time.
Source: [Kortchemski2013].
-/
theorem chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime {u : Address} (hu : 0 < u.length) :
    chaseEscapeRecoveryClockLaw.map (chaseEscapeBoundaryRecoveryTime u) =
      gammaMeasure (u.length : ℝ) 1 := by
  exact ChaseEscapeAuxGamma.infinitePi_take_sum_gamma u hu

/-- Collect the ancestral recovery sums at the finite external boundary of `A` from the common
recovery-clock field. -/
def chaseEscapeRecoveryVector (A : Finset Address) (c : Address → ℝ) :
    ↥(chaseEscapeBoundary A) → ℝ :=
  fun u => chaseEscapeBoundaryRecoveryTime u.1 c

/-- The boundary recovery vector is measurable.
Source: [Kortchemski2013].
-/
theorem measurable_chaseEscapeRecoveryVector (A : Finset Address) :
    Measurable (chaseEscapeRecoveryVector A) := by
  exact Measurable.of_eval fun u => measurable_chaseEscapeBoundaryRecoveryTime u.1

/-- The generally dependent joint law of the shared boundary recovery vector. -/
def chaseEscapeRecoveryVectorLaw (A : Finset Address) :
    Measure (↥(chaseEscapeBoundary A) → ℝ) :=
  chaseEscapeRecoveryClockLaw.map (chaseEscapeRecoveryVector A)

/-- The shared boundary recovery vector has a probability law. -/
instance (A : Finset Address) : IsProbabilityMeasure (chaseEscapeRecoveryVectorLaw A) := by
  unfold chaseEscapeRecoveryVectorLaw
  infer_instance

/-! ## Conditional descendant independence and the finite-set decomposition -/

/-- Independent infection clocks and reproduction fields indexed by the external boundary. -/
def chaseEscapeBoundaryBranchLaw (A : Finset Address) :
    Measure (↥(chaseEscapeBoundary A) → ℝ × ReproductionField) :=
  letI : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  Measure.pi fun _ : ↥(chaseEscapeBoundary A) =>
    (expMeasure (sharedShiftCriticalRate 2)).prod
      (fieldLaw sharedShiftCriticalBinaryLaw)

/-- The independent boundary-branch family is a probability measure. -/
instance (A : Finset Address) : IsProbabilityMeasure (chaseEscapeBoundaryBranchLaw A) := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  unfold chaseEscapeBoundaryBranchLaw
  infer_instance

/-- The joint law of the shared recovery vector and the independent descendant branch data. -/
def chaseEscapeFiniteSetJointLaw (A : Finset Address) :
    Measure ((↥(chaseEscapeBoundary A) → ℝ) ×
      (↥(chaseEscapeBoundary A) → ℝ × ReproductionField)) :=
  (chaseEscapeRecoveryVectorLaw A).prod (chaseEscapeBoundaryBranchLaw A)

/-- The joint recovery/branch law is a probability measure. -/
instance (A : Finset Address) : IsProbabilityMeasure (chaseEscapeFiniteSetJointLaw A) := by
  unfold chaseEscapeFiniteSetJointLaw
  infer_instance

/-- Infection from a finite initial set on the original clock field.  The formula is defined for
every finite `A`; when `IsChaseEscapeInitialSet A` holds, it describes the source chase--escape
process started from `A`.  Each outside branch uses weak survival from its boundary infection
clock net of ancestral recovery. -/
def chaseEscapeInfectedFrom (A : Finset Address)
    (c : Address → ℝ × ℝ) : Set Address :=
  (A : Set Address) ∪ ⋃ b ∈ chaseEscapeBoundary A,
    {w | ∃ v, w = b ++ v ∧ ∃ n, v ∈ survivingGeneration
      (chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2)
      (fun v => chaseEscapeReproductionField c (b ++ v)) n}

private theorem measurableSet_chaseEscapeInfectedFrom_branch (b v : Address) :
    MeasurableSet {c : Address → ℝ × ℝ | ∃ n, v ∈ survivingGeneration
      (chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2)
      (fun v => chaseEscapeReproductionField c (b ++ v)) n} := by
  have hx : Measurable (fun c : Address → ℝ × ℝ =>
      chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2) :=
    ((measurable_chaseEscapeBoundaryRecoveryTime b).comp
      (Measurable.of_eval fun u => (measurable_pi_apply u).fst)).sub
      ((measurable_pi_apply b).snd)
  exact measurableSet_survivingSet_clock_general_congr
    (fun c => chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2)
    (fun c v => (c (b ++ v)).1) (fun c v => (c (b ++ v)).2)
    (fun c v => chaseEscapeReproductionField c (b ++ v))
    (fun c => by
      funext w
      simp only [chaseEscapeReproductionField, List.append_assoc]) hx
    (fun v => (measurable_pi_apply (b ++ v)).fst)
    (fun v => (measurable_pi_apply (b ++ v)).snd) v

/-- The source infected set depends measurably on the original clock field.
Source: [Kortchemski2013].
-/
theorem measurable_chaseEscapeInfectedFrom (A : Finset Address) :
    Measurable (chaseEscapeInfectedFrom A) := by
  classical
  apply Measurable.of_mem
  intro w
  apply measurableSet_setOfPred.mp
  have hbranch (b : Address) (v : Address) : MeasurableSet {c : Address → ℝ × ℝ |
      ∃ n, v ∈ survivingGeneration
        (chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2)
        (fun v => chaseEscapeReproductionField c (b ++ v)) n} :=
    measurableSet_chaseEscapeInfectedFrom_branch b v
  have hb (b : Address) : MeasurableSet {c : Address → ℝ × ℝ | ∃ v, w = b ++ v ∧
      ∃ n, v ∈ survivingGeneration
        (chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2)
        (fun v => chaseEscapeReproductionField c (b ++ v)) n} := by
    rw [show {c : Address → ℝ × ℝ | ∃ v, w = b ++ v ∧
        ∃ n, v ∈ survivingGeneration
          (chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2)
          (fun v => chaseEscapeReproductionField c (b ++ v)) n} =
        ⋃ v, if w = b ++ v then {c : Address → ℝ × ℝ |
          ∃ n, v ∈ survivingGeneration
            (chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2)
            (fun v => chaseEscapeReproductionField c (b ++ v)) n} else ∅ by
      ext c
      simp]
    exact MeasurableSet.iUnion fun v => by split_ifs <;> simp_all
  rw [show {c : Address → ℝ × ℝ | w ∈ chaseEscapeInfectedFrom A c} =
      (if w ∈ A then Set.univ else ∅) ∪ ⋃ b ∈ chaseEscapeBoundary A,
        {c | ∃ v, w = b ++ v ∧ ∃ n, v ∈ survivingGeneration
          (chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2)
          (fun v => chaseEscapeReproductionField c (b ++ v)) n} by
    ext c
    by_cases hw : w ∈ A <;>
      simp [chaseEscapeInfectedFrom, hw]]
  apply MeasurableSet.union
  · split_ifs <;> measurability
  · exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => hb b

/-- Extract the shared recovery vector and the boundary infection/reproduction data from one
clock field.  Shifted subtree fields retain the full supplier reproduction law. -/
def chaseEscapeFiniteSetData (A : Finset Address)
    (c : Address → ℝ × ℝ) :
    (↥(chaseEscapeBoundary A) → ℝ) ×
      (↥(chaseEscapeBoundary A) → ℝ × ReproductionField) :=
  (fun u => chaseEscapeBoundaryRecoveryTime u.1 (fun v => (c v).1),
   fun u => ((c u.1).2,
     fun v => chaseEscapeReproductionField c (u.1 ++ v)))

private theorem measurable_chaseEscapeFiniteSetData (A : Finset Address) :
    Measurable (chaseEscapeFiniteSetData A) := by
  fun_prop [chaseEscapeFiniteSetData, chaseEscapeBoundaryRecoveryTime,
    chaseEscapeReproductionField]

private theorem measurable_chaseEscapeSourceCount (A : Finset Address) :
    Measurable (fun c => ENat.toENNReal (chaseEscapeInfectedFrom A c).encard) := by
  exact (measurable_of_countable ENat.toENNReal).comp
    (measurable_encard.comp (measurable_chaseEscapeInfectedFrom A))

/-- The recovery coordinates are the first marginal of the original joint clock law.
Source: [Kortchemski2013].
-/
theorem chaseEscapeClockLaw_map_fst :
    chaseEscapeClockLaw.map (fun c u => (c u).1) =
      chaseEscapeRecoveryClockLaw := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  unfold chaseEscapeClockLaw chaseEscapeRecoveryClockLaw
  rw [Measure.infinitePi_map_pi]
  · congr 1
    funext u
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · intro u
    exact measurable_fst

/-- For a valid connected initial set, source extraction gives the shared-recovery product law.
Its proof uses disjoint boundary branches and ancestral recoveries internal to `A`.
Source: [Kortchemski2013].
-/
theorem chaseEscapeClockLaw_map_finiteSetData (A : Finset Address)
    (hA : IsChaseEscapeInitialSet A) :
    chaseEscapeClockLaw.map (chaseEscapeFiniteSetData A) =
      chaseEscapeFiniteSetJointLaw A := by
  classical
  let B := chaseEscapeBoundary A
  let S : Set Address := A
  let T : Set Address := {w | ∃ b : ↥B, ∃ v : Address, w = b.1 ++ v}
  let P : Measure (Address → ℝ × ℝ) := Measure.infinitePi fun _ : Address =>
    (expMeasure 1).prod (expMeasure (sharedShiftCriticalRate 2))
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  have hST : Disjoint S T := by
    apply Set.disjoint_left.2
    intro a ha
    simp only [S, T, Set.mem_ofPred_eq] at *
    rintro ⟨b, v, rfl⟩
    exact chaseEscapeBoundary_append_ne hA ha b v rfl
  have hprefix (b : ↥B) (k : Fin b.1.length) : b.1.take k.val ∈ A := by
    apply ChaseEscapeAuxCard.mem_of_prefix_of_dropLast hA.2.2
      (chaseEscapeBoundary_dropLast b)
    rw [List.dropLast_eq_take, List.take_isPrefix_take]
    omega
  let F : (Address → ℝ × ℝ) → (↥B → ℝ) := fun c b =>
    chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1)
  let G : (Address → ℝ × ℝ) → (↥B → ℝ × ReproductionField) := fun c b =>
    ((c b.1).2, fun v => chaseEscapeReproductionField c (b.1 ++ v))
  let F' : (S → ℝ × ℝ) → (↥B → ℝ) := fun r b =>
    ∑ k : Fin b.1.length, (r ⟨b.1.take k.val, hprefix b k⟩).1
  let G' : (T → ℝ × ℝ) → (↥B → ℝ × ReproductionField) := fun r b =>
    ((r ⟨b.1, ⟨b, [], by simp⟩⟩).2, fun v => chaseEscapeReproductionField
      (fun w => if h : b.1 ++ w ∈ T then r ⟨b.1 ++ w, h⟩ else (0, 0)) v)
  have hF'm : Measurable F' := by
    apply Measurable.of_eval
    intro b
    apply Finset.measurable_sum
    intro k _
    exact (measurable_pi_apply (⟨b.1.take k.val, hprefix b k⟩ : S)).fst
  have hG'm : Measurable G' := by
    apply Measurable.of_eval
    intro b
    apply Measurable.prodMk ((measurable_pi_apply _).snd)
    apply Measurable.of_eval
    intro v
    fun_prop [chaseEscapeReproductionField]
  have hF : ∀ c, F c = F' (fun i : S => c i.1) := by
    intro c
    rfl
  have hG : ∀ c, G c = G' (fun i : T => c i.1) := by
    intro c
    funext b
    apply Prod.ext
    · rfl
    · funext v
      have hmem0 : b.1 ++ v ∈ T := ⟨b, v, rfl⟩
      have hmem1 (j : ℕ) : b.1 ++ (v ++ [j + 1]) ∈ T := ⟨b, v ++ [j + 1], rfl⟩
      simp [G, G', chaseEscapeReproductionField, hmem0, hmem1]
  have hfirst : P.map (fun c u => (c u).1) = chaseEscapeRecoveryClockLaw := by
    dsimp [P, chaseEscapeRecoveryClockLaw]
    rw [Measure.infinitePi_map_pi]
    · congr 1
      funext u
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    · intro u
      exact measurable_fst
  have hrec : P.map F = chaseEscapeRecoveryVectorLaw A := by
    rw [chaseEscapeRecoveryVectorLaw, ← hfirst, Measure.map_map]
    · rfl
    · fun_prop [chaseEscapeRecoveryVector, chaseEscapeBoundaryRecoveryTime]
    · fun_prop
  have hbr : P.map G = chaseEscapeBoundaryBranchLaw A := by
    have hb := ChaseEscapeAuxFiniteSet.branchLaw (fun b : ↥B => b.1)
      (fun b b' v v' heq => chaseEscapeBoundary_append_inj hA b b' v v' heq)
      (expMeasure 1) (expMeasure (sharedShiftCriticalRate 2))
    change P.map (fun c b => ((c b.1).2, fun v =>
        (2, fun j => (c (b.1 ++ v)).1 - (c ((b.1 ++ v) ++ [j + 1])).2))) =
      Measure.pi fun _ : ↥B => (expMeasure (sharedShiftCriticalRate 2)).prod
        (fieldLaw (sharedShiftLaw (Measure.dirac 2) (expMeasure 1)
          (expMeasure (sharedShiftCriticalRate 2))))
    exact hb
  change P.map (fun c => (F c, G c)) =
    (chaseEscapeRecoveryVectorLaw A).prod (chaseEscapeBoundaryBranchLaw A)
  rw [← hrec, ← hbr]
  exact ChaseEscapeAuxFiniteSet.map_pair_of_disjoint_support _ _ S T hST F G F' G'
    hF'm hG'm hF hG
/-- The coupling-defined total infected count from a finite initial set.  The initial vertices are
always counted; each boundary branch contributes only when its infection clock beats recovery. -/
def chaseEscapeFiniteSetCount (A : Finset Address)
    (p : (↥(chaseEscapeBoundary A) → ℝ) ×
      (↥(chaseEscapeBoundary A) → ℝ × ReproductionField)) : ℝ≥0∞ :=
  (A.card : ℝ≥0∞) + ∑ u : ↥(chaseEscapeBoundary A),
    if (p.2 u).1 < p.1 u then
      totalSurvivingProgeny (p.1 u - (p.2 u).1) (p.2 u).2
    else 0

/-- The finite-set product count is measurable.
Source: [Kortchemski2013].
-/
theorem measurable_chaseEscapeFiniteSetCount (A : Finset Address) :
    Measurable (chaseEscapeFiniteSetCount A) := by
  unfold chaseEscapeFiniteSetCount
  let f : ((↥(chaseEscapeBoundary A) → ℝ) ×
      (↥(chaseEscapeBoundary A) → ℝ × ReproductionField)) → ℝ≥0∞ := fun p =>
    ∑ u : ↥(chaseEscapeBoundary A), if (p.2 u).1 < p.1 u then
      totalSurvivingProgeny (p.1 u - (p.2 u).1) (p.2 u).2 else 0
  change Measurable ((fun _ : ((↥(chaseEscapeBoundary A) → ℝ) ×
    (↥(chaseEscapeBoundary A) → ℝ × ReproductionField)) => (A.card : ℝ≥0∞)) + f)
  apply Measurable.add measurable_const
  dsimp [f]
  apply Finset.measurable_sum
  intro b _
  have hR : Measurable (fun p : (↥(chaseEscapeBoundary A) → ℝ) ×
      (↥(chaseEscapeBoundary A) → ℝ × ReproductionField) => p.1 b) :=
    (measurable_pi_apply b).comp measurable_fst
  have hI : Measurable (fun p : (↥(chaseEscapeBoundary A) → ℝ) ×
      (↥(chaseEscapeBoundary A) → ℝ × ReproductionField) => (p.2 b).1) :=
    ((measurable_pi_apply b).comp measurable_snd).fst
  have hω : Measurable (fun p : (↥(chaseEscapeBoundary A) → ℝ) ×
      (↥(chaseEscapeBoundary A) → ℝ × ReproductionField) => (p.2 b).2) :=
    ((measurable_pi_apply b).comp measurable_snd).snd
  exact RandomStartProgenyTail.measurable_gatedProgeny_joint.comp
    (hR.prodMk (hI.prodMk hω))

/-- Once the whole recovery vector is fixed, the gated descendant counts form a product law.  The
right side is the product of their marginal laws, so this is joint conditional independence, not
merely pairwise independence or a statement about recovery coordinates.
Source: [Kortchemski2013].
-/
theorem chaseEscape_conditional_descendant_independence (A : Finset Address)
    (R : ↥(chaseEscapeBoundary A) → ℝ) :
    (chaseEscapeBoundaryBranchLaw A).map (fun z u =>
        if (z u).1 < R u then totalSurvivingProgeny (R u - (z u).1) (z u).2 else 0) =
      Measure.pi (fun u : ↥(chaseEscapeBoundary A) =>
        ((expMeasure (sharedShiftCriticalRate 2)).prod
          (fieldLaw sharedShiftCriticalBinaryLaw)).map (fun z : ℝ × ReproductionField =>
            if z.1 < R u then totalSurvivingProgeny (R u - z.1) z.2 else 0)) := by
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  have hg (u : ↥(chaseEscapeBoundary A)) : Measurable (fun z : ℝ × ReproductionField =>
      if z.1 < R u then totalSurvivingProgeny (R u - z.1) z.2 else 0) :=
  RandomStartProgenyTail.measurable_gatedProgeny (R u)
  exact Measure.pi_map_pi (fun u => (hg u).aemeasurable)

/-- The source count agrees almost surely with the strict product gate after extraction.
Clock ties are the only difference between the source weak gate and the product strict gate. -/
private theorem chaseEscapeFiniteSetCount_comp_ae (A : Finset Address)
    (hA : IsChaseEscapeInitialSet A) :
    (fun c => ENat.toENNReal (chaseEscapeInfectedFrom A c).encard) =ᵐ[chaseEscapeClockLaw]
      (fun c => chaseEscapeFiniteSetCount A (chaseEscapeFiniteSetData A c)) := by
  let B := chaseEscapeBoundary A
  let lam := sharedShiftCriticalRate 2
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hdata : Measurable (chaseEscapeFiniteSetData A) := by
    fun_prop [chaseEscapeFiniteSetData, chaseEscapeBoundaryRecoveryTime,
      chaseEscapeReproductionField]
  let _ : IsProbabilityMeasure (chaseEscapeBoundaryBranchLaw A) := by
    unfold chaseEscapeBoundaryBranchLaw
    infer_instance
  let _ : IsProbabilityMeasure (chaseEscapeRecoveryVectorLaw A) := by
    unfold chaseEscapeRecoveryVectorLaw chaseEscapeRecoveryClockLaw
    infer_instance
  have hpair (b : ↥B) : (chaseEscapeFiniteSetJointLaw A).map
      (fun p => (p.1 b, (p.2 b).1)) =
        ((chaseEscapeRecoveryVectorLaw A).map (fun r => r b)).prod (expMeasure lam) := by
    have hb : (chaseEscapeBoundaryBranchLaw A).map (fun q => (q b).1) = expMeasure lam := by
      change Measure.map (Prod.fst ∘ fun q : ↥B → ℝ × ReproductionField => q b)
        (Measure.pi fun _ : ↥B =>
          (expMeasure lam).prod (fieldLaw sharedShiftCriticalBinaryLaw)) = _
      rw [← Measure.map_map measurable_fst (measurable_pi_apply b), Measure.pi_map_eval,
        Measure.map_smul, Measure.map_fst_prod]
      simp
      fun_prop
    change ((chaseEscapeRecoveryVectorLaw A).prod (chaseEscapeBoundaryBranchLaw A)).map
      (Prod.map (fun r => r b) (fun q => (q b).1)) = _
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply b) (by fun_prop), hb]
  have hneJoint (b : ↥B) : ∀ᵐ p ∂chaseEscapeFiniteSetJointLaw A, (p.2 b).1 ≠ p.1 b := by
    apply (ae_map_iff (f := fun p : (↥B → ℝ) × (↥B → ℝ × ReproductionField) =>
        (p.1 b, (p.2 b).1)) (by fun_prop)
      (by measurability : MeasurableSet
      {q : ℝ × ℝ | q.2 ≠ q.1})).1
    rw [hpair]
    exact ChaseEscapeAuxCard.ae_snd_ne_exp_fst _ id measurable_id lam hlam
  have hne (b : ↥B) : ∀ᵐ c ∂chaseEscapeClockLaw,
      (c b.1).2 ≠ chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1) := by
    apply (ae_map_iff (f := chaseEscapeFiniteSetData A) hdata.aemeasurable
      (by measurability : MeasurableSet
      {p : (↥B → ℝ) × (↥B → ℝ × ReproductionField) | (p.2 b).1 ≠ p.1 b})).1
    rw [chaseEscapeClockLaw_map_finiteSetData A hA]
    exact hneJoint b
  filter_upwards [ae_all_iff.mpr hne] with c hc
  let S : ↥B → Set Address := fun b => if (c b.1).2 <
      chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1) then
    {v | ∃ n, v ∈ survivingGeneration
      (chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1) - (c b.1).2)
      (fun v => chaseEscapeReproductionField c (b.1 ++ v)) n} else ∅
  have hbranch (b : ↥B) : {w | ∃ v, w = b.1 ++ v ∧ ∃ n, v ∈ survivingGeneration
      (chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1) - (c b.1).2)
      (fun v => chaseEscapeReproductionField c (b.1 ++ v)) n} =
        (fun v => b.1 ++ v) '' S b := by
    by_cases hb : (c b.1).2 < chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1)
    · ext w
      simp only [S, ite_eq_left hb, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨v, rfl, hv⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, rfl, hv⟩
    · have hlt : chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1) - (c b.1).2 < 0 :=
        sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt hb) (hc b).symm)
      have he := ChaseEscapeAuxCard.survivingSet_empty_of_neg hlt
        (fun v => chaseEscapeReproductionField c (b.1 ++ v))
      have hzero : {w | ∃ v, w = b.1 ++ v ∧ ∃ n, v ∈ survivingGeneration
          (chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1) - (c b.1).2)
          (fun v => chaseEscapeReproductionField c (b.1 ++ v)) n} = ∅ := by
        ext w
        constructor
        · rintro ⟨v, rfl, hv⟩
          have hv' : v ∈ {v | ∃ n, v ∈ survivingGeneration
              (chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1) - (c b.1).2)
              (fun v => chaseEscapeReproductionField c (b.1 ++ v)) n} := hv
          rw [he] at hv'
          exact hv'.elim
        · intro hw
          exact hw.elim
      rw [hzero]
      simp [S, hb]
  have hu : (⋃ b ∈ B, {w | ∃ v, w = b ++ v ∧ ∃ n, v ∈ survivingGeneration
      (chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2)
      (fun v => chaseEscapeReproductionField c (b ++ v)) n}) =
        ⋃ b : ↥B, (fun v => b.1 ++ v) '' S b := by
    ext w
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨b, hb, hw⟩ => ⟨⟨b, hb⟩, by rw [← hbranch ⟨b, hb⟩]; exact hw⟩,
      fun ⟨b, hw⟩ => ⟨b.1, b.2, by rw [hbranch b]; exact hw⟩⟩
  change ENat.toENNReal ((A : Set Address) ∪ ⋃ b ∈ B,
    {w | ∃ v, w = b ++ v ∧ ∃ n, v ∈ survivingGeneration
      (chaseEscapeBoundaryRecoveryTime b (fun u => (c u).1) - (c b).2)
      (fun v => chaseEscapeReproductionField c (b ++ v)) n}).encard = _
  rw [hu]
  have hdisjointA : ∀ a ∈ A, ∀ (b : ↥B) (v : Address), b.1 ++ v ≠ a := by
    intro a ha b v
    exact chaseEscapeBoundary_append_ne hA ha b v
  have hdisjointB : ∀ (b b' : ↥B) (v v' : Address), b.1 ++ v = b'.1 ++ v' → b = b' := by
    intro b b' v v' heq
    exact chaseEscapeBoundary_append_inj hA b b' v v' heq
  rw [ChaseEscapeAuxCard.encard_union_append_images A B S hdisjointA hdisjointB]
  simp only [S, chaseEscapeFiniteSetData, chaseEscapeFiniteSetCount,
    apply_ite (fun s : Set Address => ENat.toENNReal s.encard)]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : (c b.1).2 < chaseEscapeBoundaryRecoveryTime b.1 (fun u => (c u).1)
  · simp only [hb, ite_true]
    exact ChaseEscapeAuxCard.encard_survivingSet _ _
  · simp [hb]
/-- For a valid initial set, the original source count and the extracted product count have the
same law.  The bridge is almost sure rather than pathwise because of the weak/strict
tie set.
Source: [Kortchemski2013].
-/
theorem chaseEscapeFiniteSetCountLaw (A : Finset Address)
    (hA : IsChaseEscapeInitialSet A) :
    chaseEscapeClockLaw.map
        (fun c => ENat.toENNReal (chaseEscapeInfectedFrom A c).encard) =
      (chaseEscapeFiniteSetJointLaw A).map (chaseEscapeFiniteSetCount A) := by
  rw [← chaseEscapeClockLaw_map_finiteSetData A hA, Measure.map_map
    (measurable_chaseEscapeFiniteSetCount A) (measurable_chaseEscapeFiniteSetData A)]
  exact Measure.map_congr (chaseEscapeFiniteSetCount_comp_ae A hA)

/-- The real strict tail of infection from a finite initial set on the source clock field.  The
formula is defined for every finite `A`; when `IsChaseEscapeInitialSet A` holds, it is the tail of
the source chase--escape process started from `A`.  The extended cardinal retains `⊤` for infinite
infection. -/
def chaseEscapeFiniteSetTail (A : Finset Address) (n : ℕ) : ℝ :=
  (chaseEscapeClockLaw
    {c | (n : ℝ≥0∞) <
      ENat.toENNReal (chaseEscapeInfectedFrom A c).encard}).toReal

/-- The finite connected initial-set decomposition into `boundaryRecoveryProgenyTail`, against the
actual shared recovery-vector law.  Connectivity fixes the source domain.
Source: [Kortchemski2013].
-/
theorem chaseEscape_finiteSet_decomposition (A : Finset Address)
    (hA : IsChaseEscapeInitialSet A) (n : ℕ) :
    chaseEscapeFiniteSetTail A n =
      boundaryRecoveryProgenyTail (chaseEscapeRecoveryVectorLaw A) A.card n := by
  let S : Set ℝ≥0∞ := {z | (n : ℝ≥0∞) < z}
  let T : Set ((↥(chaseEscapeBoundary A) → ℝ) ×
      (↥(chaseEscapeBoundary A) → ℝ × ReproductionField)) :=
    {p | (n : ℝ≥0∞) < chaseEscapeFiniteSetCount A p}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_id
  have hT : MeasurableSet T := measurableSet_lt measurable_const
    (measurable_chaseEscapeFiniteSetCount A)
  have hsect : Measurable (fun R : ↥(chaseEscapeBoundary A) → ℝ =>
      chaseEscapeBoundaryBranchLaw A (Prod.mk R ⁻¹' T)) :=
    measurable_measure_prodMk_left hT
  calc
    chaseEscapeFiniteSetTail A n =
        (((chaseEscapeRecoveryVectorLaw A).prod (chaseEscapeBoundaryBranchLaw A)) T).toReal := by
      unfold chaseEscapeFiniteSetTail
      change (chaseEscapeClockLaw
        ((fun c => ENat.toENNReal (chaseEscapeInfectedFrom A c).encard) ⁻¹' S)).toReal = _
      rw [← Measure.map_apply (measurable_chaseEscapeSourceCount A) hS,
        chaseEscapeFiniteSetCountLaw A hA,
        Measure.map_apply (measurable_chaseEscapeFiniteSetCount A) hS]
      rfl
    _ = (∫⁻ R, chaseEscapeBoundaryBranchLaw A (Prod.mk R ⁻¹' T)
        ∂chaseEscapeRecoveryVectorLaw A).toReal := by
      rw [Measure.prod_apply hT]
    _ = ∫ R, (chaseEscapeBoundaryBranchLaw A (Prod.mk R ⁻¹' T)).toReal
        ∂chaseEscapeRecoveryVectorLaw A :=
      (integral_toReal hsect.aemeasurable (Measure.ae_measure_lt_top hT
        (measure_ne_top _ _))).symm
    _ = boundaryRecoveryProgenyTail (chaseEscapeRecoveryVectorLaw A) A.card n := by
      unfold boundaryRecoveryProgenyTail conditionalBoundaryProgenyTail
      apply integral_congr_ae
      filter_upwards with R
      have hg : Measurable (fun z : ↥(chaseEscapeBoundary A) → ℝ × ReproductionField =>
          fun u => if (z u).1 < R u then
            totalSurvivingProgeny (R u - (z u).1) (z u).2 else 0) := by
        exact Measurable.of_eval fun u =>
          (RandomStartProgenyTail.measurable_gatedProgeny (R u)).comp (measurable_pi_apply u)
      let f : (↥(chaseEscapeBoundary A) → ℝ × ReproductionField) →
          (↥(chaseEscapeBoundary A) → ℝ≥0∞) := fun z u =>
        if (z u).1 < R u then totalSurvivingProgeny (R u - (z u).1) (z u).2 else 0
      let C : (↥(chaseEscapeBoundary A) → ℝ≥0∞) → ℝ≥0∞ := fun z =>
        (A.card : ℝ≥0∞) + ∑ u, z u
      have hf : Measurable f := hg
      have hC : Measurable C := by
        dsimp [C]
        fun_prop
      change (chaseEscapeBoundaryBranchLaw A (f ⁻¹' (C ⁻¹' S))).toReal =
        ((Measure.pi fun _ : ↥(chaseEscapeBoundary A) =>
          (expMeasure (sharedShiftCriticalRate 2)).prod
            (fieldLaw sharedShiftCriticalBinaryLaw)) (f ⁻¹' (C ⁻¹' S))).toReal
      rw [← Measure.map_apply hf (hC hS), chaseEscape_conditional_descendant_independence,
        ← Measure.map_apply hf (hC hS)]
      exact congrArg (fun μ : Measure (↥(chaseEscapeBoundary A) → ℝ≥0∞) =>
        (μ (C ⁻¹' S)).toReal) (chaseEscape_conditional_descendant_independence A R).symm

/-- Root-only source infection coincides pathwise with zero-delay infection on the original clock
field; both use weak survival and count the root once.
Source: [Kortchemski2013].
-/
theorem chaseEscapeInfectedFrom_root (c : Address → ℝ × ℝ) :
    chaseEscapeInfectedFrom {[]} c = chaseEscapeInfected 0 c := by
  have hB : chaseEscapeBoundary {[]} = {[1], [2]} := by decide
  have hrec (j : ℕ) : chaseEscapeBoundaryRecoveryTime [j] (fun u => (c u).1) =
      (c []).1 := by
    simp [chaseEscapeBoundaryRecoveryTime]
  ext w
  rw [chaseEscapeInfectedFrom, hB]
  simp only [Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq, chaseEscapeInfected, Finset.mem_insert, Finset.mem_singleton]
  change (_ ↔ ∃ n, w ∈ survivingGeneration 0 (fun w : Address =>
    (2, fun j => (c w).1 - (c (w ++ [j + 1])).2)) n)
  rw [mem_survivingSet_clock_general 0 (fun w : Address => (c w).1)
    (fun w : Address => (c w).2) w]
  constructor
  · rintro (rfl | ⟨b, (rfl | rfl), v, rfl, hv⟩)
    · simp
    · simp only [hrec, chaseEscapeReproductionField, List.append_assoc] at hv
      have hm := (mem_survivingSet_clock_general ((c []).1 - (c [1]).2)
        (fun w : Address => (c ([1] ++ w)).1) (fun w : Address => (c ([1] ++ w)).2) v).mp hv
      have hb : ∀ k ∈ [1] ++ v, k = 1 ∨ k = 2 := by
        intro k hk
        rw [List.mem_append] at hk
        rcases hk with hk | hk
        · simp at hk; omega
        · exact hm.1 k hk
      refine ⟨hb, ?_⟩
      have hs := (survivesAt_singleton_append c 1 (by norm_num) v hm.1).mpr hm.2
      simpa [chaseEscapeReproductionField, List.append_assoc] using hs
    · simp only [hrec, chaseEscapeReproductionField, List.append_assoc] at hv
      have hm := (mem_survivingSet_clock_general ((c []).1 - (c [2]).2)
        (fun w : Address => (c ([2] ++ w)).1) (fun w : Address => (c ([2] ++ w)).2) v).mp hv
      have hb : ∀ k ∈ [2] ++ v, k = 1 ∨ k = 2 := by
        intro k hk
        rw [List.mem_append] at hk
        rcases hk with hk | hk
        · simp at hk; omega
        · exact hm.1 k hk
      refine ⟨hb, ?_⟩
      have hs := (survivesAt_singleton_append c 2 (by norm_num) v hm.1).mpr hm.2
      simpa [chaseEscapeReproductionField, List.append_assoc] using hs
  · rintro ⟨hw, hs⟩
    by_cases hw0 : w = []
    · exact Or.inl hw0
    · obtain ⟨j, v, rfl⟩ := List.exists_cons_of_ne_nil hw0
      have hj : j = 1 ∨ j = 2 := hw j (by simp)
      have hv : ∀ k ∈ v, k = 1 ∨ k = 2 := fun k hk => hw k (by simp [hk])
      right
      refine ⟨[j], by simp [hj], v, rfl, ?_⟩
      rcases hj with rfl | rfl
      · simp only [hrec, chaseEscapeReproductionField, List.append_assoc]
        apply (mem_survivingSet_clock_general ((c []).1 - (c [1]).2)
          (fun w : Address => (c ([1] ++ w)).1) (fun w : Address => (c ([1] ++ w)).2) v).mpr
        exact ⟨hv, (survivesAt_singleton_append c 1 (by norm_num) v hv).mp hs⟩
      · simp only [hrec, chaseEscapeReproductionField, List.append_assoc]
        apply (mem_survivingSet_clock_general ((c []).1 - (c [2]).2)
          (fun w : Address => (c ([2] ++ w)).1) (fun w : Address => (c ([2] ++ w)).2) v).mpr
        exact ⟨hv, (survivesAt_singleton_append c 2 (by norm_num) v hv).mp hs⟩

/-- Starting from only the infected root gives back the original clock-coupling tail.
Source: [Kortchemski2013].
-/
theorem chaseEscape_rootOnly_tail_eq (n : ℕ) :
    chaseEscapeFiniteSetTail {[]} n = chaseEscapeRootTail n := by
  have hS : MeasurableSet {z : ℝ≥0∞ | (n : ℝ≥0∞) < z} :=
    measurableSet_lt measurable_const measurable_id
  unfold chaseEscapeFiniteSetTail chaseEscapeRootTail chaseEscapeRootLaw
  rw [Measure.map_apply (measurable_chaseEscapeInfectedCount 0) hS]
  congr 2
  ext c
  simp only [chaseEscapeInfectedCount, chaseEscapeInfectedFrom_root,
    Set.mem_ofPred_eq, Set.mem_preimage]

private theorem chaseEscapeRecoveryClockLaw_ae_nonneg :
    ∀ᵐ c ∂chaseEscapeRecoveryClockLaw, ∀ u, 0 ≤ c u := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  apply ae_all_iff.mpr
  intro u
  apply (ae_map_iff (measurable_pi_apply u).aemeasurable measurableSet_Ici).1
  rw [chaseEscapeRecoveryClockLaw, Measure.infinitePi_map_eval]
  exact BGW.Probability.expMeasure_ae_nonneg zero_lt_one

private theorem chaseEscapeRecoveryVectorLaw_support (A : Finset Address) :
    ∀ᵐ R ∂chaseEscapeRecoveryVectorLaw A, ∀ i, 0 ≤ R i := by
  unfold chaseEscapeRecoveryVectorLaw
  have hset : MeasurableSet {R : ↥(chaseEscapeBoundary A) → ℝ | ∀ i, 0 ≤ R i} := by
    rw [show {R : ↥(chaseEscapeBoundary A) → ℝ | ∀ i, 0 ≤ R i} =
      ⋂ i, {R | 0 ≤ R i} by ext R; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  apply (ae_map_iff (measurable_chaseEscapeRecoveryVector A).aemeasurable hset).2
  filter_upwards [chaseEscapeRecoveryClockLaw_ae_nonneg] with c hc
  intro u
  change 0 ≤ chaseEscapeBoundaryRecoveryTime u.1 (fun v : Address => c v)
  exact Finset.sum_nonneg fun k _ => hc _

private theorem chaseEscapeRecoveryVectorLaw_eval (A : Finset Address)
    (u : ↥(chaseEscapeBoundary A)) :
    (chaseEscapeRecoveryVectorLaw A).map (fun R => R u) =
      gammaMeasure (u.1.length : ℝ) 1 := by
  have hu : 0 < u.1.length := by
    have hb := (Finset.mem_sdiff.mp u.2).1
    simp only [chaseEscapeBoundary, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hb
    obtain ⟨a, _, hb⟩ := hb
    rcases hb with hb | hb <;> rw [hb] <;> simp
  unfold chaseEscapeRecoveryVectorLaw
  rw [Measure.map_map (measurable_pi_apply u) (measurable_chaseEscapeRecoveryVector A)]
  exact chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime hu

private theorem chaseEscapeRecoveryVectorLaw_majorant (A : Finset Address) :
    Integrable (fun R => ∑ i, (R i + 1) * Real.exp (sharedShiftCriticalTilt 2 * R i))
      (chaseEscapeRecoveryVectorLaw A) := by
  unfold chaseEscapeRecoveryVectorLaw
  have hρ : sharedShiftCriticalTilt 2 < 1 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    unfold sharedShiftCriticalTilt
    norm_num
    nlinarith
  apply integrable_finsetSum
  intro u _
  rw [integrable_map_measure (by fun_prop)
    (measurable_chaseEscapeRecoveryVector A).aemeasurable]
  have hu : 0 < u.1.length := by
    have hb := (Finset.mem_sdiff.mp u.2).1
    simp only [chaseEscapeBoundary, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hb
    obtain ⟨a, _, hb⟩ := hb
    rcases hb with hb | hb <;> rw [hb] <;> simp
  have hgamma : Integrable (fun R => (R + 1) * Real.exp (sharedShiftCriticalTilt 2 * R))
      (gammaMeasure (u.1.length : ℝ) 1) := by
    convert ChaseEscapeAuxGamma.integrable_gamma_add_one_exp (u.1.length - 1) hρ using 1
    rw [Nat.cast_sub hu, Nat.cast_one]
    ring_nf
  rw [← chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime hu] at hgamma
  have hcomp := hgamma.comp_measurable (measurable_chaseEscapeBoundaryRecoveryTime u.1)
  simpa [chaseEscapeRecoveryVector, Function.comp_def] using hcomp

/-- The AHZ-conditional binary critical finite-set tail of `thm:tail2(i)`.  At boundary depth `|u|`,
the Gamma index is `k = |u|-1`; the displayed coefficient is exactly the `d = 2` source formula.
No CTMC equivalence or unconditional AHZ result is claimed.
Source: [Kortchemski2013].
-/
theorem tendsto_chaseEscape_finiteSet_tail_mul (A : Finset Address)
    (hA : IsChaseEscapeInitialSet A) (hAHZ : AHZCriticalBinaryFixedStartTail) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * chaseEscapeFiniteSetTail A n)
      atTop (𝓝 ((1 + Real.sqrt 2) * ∑ u : ↥(chaseEscapeBoundary A),
        (u.1.length : ℝ) /
          (2 * (2 - Real.sqrt 2) ^ (u.1.length - 1)))) := by
  have hρ : sharedShiftCriticalTilt 2 < 1 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    unfold sharedShiftCriticalTilt
    norm_num
    nlinarith
  have htilt : sharedShiftCriticalTilt 2 = Real.sqrt 2 - 1 := by
    unfold sharedShiftCriticalTilt
    norm_num
    ring
  have hlim := tendsto_boundaryRecoveryProgenyTail_mul
    (chaseEscapeRecoveryVectorLaw A) A.card hAHZ
    (chaseEscapeRecoveryVectorLaw_support A) (chaseEscapeRecoveryVectorLaw_majorant A)
  have hlim' : Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * chaseEscapeFiniteSetTail A n)
      atTop (𝓝 (∫ R, ∑ i, criticalRandomStartWeight (R i)
        ∂chaseEscapeRecoveryVectorLaw A)) := by
    apply Tendsto.congr' _ hlim
    filter_upwards with n
    rw [chaseEscape_finiteSet_decomposition A hA n]
  have hlen (u : ↥(chaseEscapeBoundary A)) : 0 < u.1.length := by
    have hb := (Finset.mem_sdiff.mp u.2).1
    simp only [chaseEscapeBoundary, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hb
    obtain ⟨a, _, hb⟩ := hb
    rcases hb with hb | hb <;> rw [hb] <;> simp
  have hweight (u : ↥(chaseEscapeBoundary A)) :
      Integrable (fun R => criticalRandomStartWeight (R u))
        (chaseEscapeRecoveryVectorLaw A) := by
    have hgamma : Integrable criticalRandomStartWeight
        (gammaMeasure (u.1.length : ℝ) 1) := by
      have hbase : Integrable (fun R => ((1 + Real.sqrt 2) *
          sharedShiftCriticalRate 2) * (if 0 ≤ R then
            R * Real.exp (sharedShiftCriticalTilt 2 * R) else 0))
          (gammaMeasure (u.1.length : ℝ) 1) := by
        apply Integrable.const_mul
        convert ChaseEscapeAuxGamma.integrable_gamma_first_exp_moment
          (u.1.length - 1) hρ using 1
        rw [Nat.cast_sub (hlen u)]
        norm_num
      apply hbase.congr
      filter_upwards with R
      rw [criticalRandomStartWeight_eq, ← htilt]
      by_cases hR : 0 ≤ R
      · rw [max_eq_left hR]
        simp only [hR, ite_true]
        ring
      · have hR' : R ≤ 0 := le_of_not_ge hR
        rw [max_eq_right hR']
        simp only [hR, ite_false]
        ring
    rw [← chaseEscapeRecoveryVectorLaw_eval A u] at hgamma
    exact hgamma.comp_measurable (measurable_pi_apply u)
  have hcoef : (∫ R, ∑ i, criticalRandomStartWeight (R i)
      ∂chaseEscapeRecoveryVectorLaw A) =
      (1 + Real.sqrt 2) * ∑ u : ↥(chaseEscapeBoundary A),
        (u.1.length : ℝ) /
          (2 * (2 - Real.sqrt 2) ^ (u.1.length - 1)) := by
    rw [integral_finsetSum Finset.univ (fun u _ => hweight u)]
    have heval (u : ↥(chaseEscapeBoundary A)) :
        (∫ R, criticalRandomStartWeight (R u) ∂chaseEscapeRecoveryVectorLaw A) =
          criticalBoundaryStartWeight (u.1.length - 1) := by
      rw [← MeasureTheory.integral_map (measurable_pi_apply u).aemeasurable
        measurable_criticalRandomStartWeight.aestronglyMeasurable,
        chaseEscapeRecoveryVectorLaw_eval A u]
      unfold criticalBoundaryStartWeight
      congr 2
      rw [Nat.cast_sub (hlen u), Nat.cast_one]
      ring
    simp_rw [heval, criticalBoundaryStartWeight_eq]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Nat.cast_sub (hlen u)]
    ring_nf
  rw [hcoef] at hlim'
  exact hlim'



end BGW.BranchingRandomWalk
