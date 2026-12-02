/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.FiniteCuts
public import BGW.Fragmentation.ComponentMasses

import all BGW.Fragmentation.CutComponentsAux

/-!
# Finite-prefix cut components

The source correspondence is `FiniteCuts.lean:798` for sampled connected components and
`ComponentMasses.lean:112,157` for ranking and mass accounting. Components are represented by
`Quotient (cutSetoid ...)`. The enumeration uses `Quotient.out`; choice affects representatives
only, not the component sets. `CutRefines C E` says that the later family `E` contains every cut
of `C` on the same fixed finite prefix. Refinement discards later cuts when passing from `E` to
`C` by forgetting the additional cuts of `E`; it is not continuous-time evolution. Sample-bearing
components can omit geometric components containing no surviving sample (two cuts on one stick
give the basic example), and no exhaustive-cover assertion is made.

`dustMass` is the surviving mass minus the total ranked mass. It therefore includes all
retained mass outside the enumerated components: both mass outside the sampled span and mass on
sample-free geometric components. In particular, dust need not be confined to the sampled span.
For one sample, no cuts, and a Dirac measure away from that sample's component, the dust is one.

For the measurable package, `X` has `[MeasurableSpace X]` and `[OpensMeasurableSpace X]`. Thus
open and closed sets are measurable, without requiring the measurable structure to equal the
Borel structure. In the real-tree geometry supplied by `h4` and `hseg`, the finite cut set is
closed and the finite span is compact. The cut span is therefore Borel. Its connected components
are relatively open because it is an open subset of a locally connected finite real tree, so the
sampled components are Borel as well. The four measurability theorems below state these geometric
consequences explicitly; `isComponentFamily_cutComponent` no longer assumes them. No separability
or extra connectedness typeclass is needed. The ranking adapters retain the packaged
`IsComponentFamily` argument, which a geometric client obtains from that theorem.

The deterministic interface combines finite cuts with component ranking and mass accounting.
The Poisson interface is not needed and remains outside this module's import closure.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace BGW.Fragmentation

open BGW.ContinuumTrees.RealTree
open BGW.Fragmentation.FiniteCuts
open BGW.MetricMeasure
open BGW.Probability

variable {X : Type*} [MetricSpace X]

/-- The finite type of sample-bearing components after a finite cut family. -/
abbrev CutComponent {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) : Type :=
  Quotient (cutSetoid h4 hseg x C)

example {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) :
    Finite (CutComponent h4 hseg x C) := inferInstance

/-- The connected component containing one surviving sample. -/
def sampleCutComponent {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (i : Survivor C) : Set X :=
  connectedComponentIn (cutSpan h4 hseg x C) (x i.1)

/-- Enumerate sample-bearing components by arbitrary quotient representatives. -/
noncomputable def cutComponent {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (q : CutComponent h4 hseg x C) : Set X :=
  sampleCutComponent h4 hseg x C (Quotient.out q)

/-- Restatement of `cutSetoid_r_iff_mem_connectedComponentIn` for
`sampleCutComponent`: membership of a second surviving sample in the first sample's component.
-/
theorem mem_sampleCutComponent_iff {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (i j : Survivor C) :
    x j.1 ∈ sampleCutComponent h4 hseg x C i ↔ (cutSetoid h4 hseg x C).r i j := by
  exact (cutSetoid_r_iff_mem_connectedComponentIn h4 hseg x C i j).symm

/-- Every surviving sample lies in its own connected component. -/
theorem x_mem_sampleCutComponent {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (i : Survivor C) :
    x i.1 ∈ sampleCutComponent h4 hseg x C i := by
  exact mem_connectedComponentIn ((sample_mem_cutSpan_iff h4 hseg x C i.1).mpr i.2)

/-- The quotient enumeration agrees with direct enumeration on a representative. -/
@[simp] theorem cutComponent_mk {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (i : Survivor C) :
    cutComponent h4 hseg x C (Quotient.mk _ i) = sampleCutComponent h4 hseg x C i := by
  have hrel : (cutSetoid h4 hseg x C).r
      (Quotient.out (Quotient.mk (cutSetoid h4 hseg x C) i)) i :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (cutSetoid h4 hseg x C) i))
  exact connectedComponentIn_eq ((mem_sampleCutComponent_iff h4 hseg x C _ i).mpr hrel)

/-- Enumerated components are contained in the cut span. -/
theorem cutComponent_subset_cutSpan {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (q : CutComponent h4 hseg x C) :
    cutComponent h4 hseg x C q ⊆ cutSpan h4 hseg x C := by
  exact connectedComponentIn_subset _ _

/-- Every enumerated component is nonempty. -/
theorem cutComponent_nonempty {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (q : CutComponent h4 hseg x C) :
    (cutComponent h4 hseg x C q).Nonempty := by
  exact ⟨x (Quotient.out q).1, x_mem_sampleCutComponent h4 hseg x C (Quotient.out q)⟩

/-- Two enumerated components are equal or disjoint. -/
theorem cutComponent_eq_or_disjoint {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (q r : CutComponent h4 hseg x C) :
    cutComponent h4 hseg x C q = cutComponent h4 hseg x C r ∨
      Disjoint (cutComponent h4 hseg x C q) (cutComponent h4 hseg x C r) := by
  by_cases hrel : (cutSetoid h4 hseg x C).r (Quotient.out q) (Quotient.out r)
  · left
    exact congrArg (cutComponent h4 hseg x C)
      ((Quotient.out_eq q).symm.trans ((Quotient.sound hrel).trans (Quotient.out_eq r)))
  · right
    rw [← Quotient.out_eq q, ← Quotient.out_eq r, cutComponent_mk, cutComponent_mk]
    apply Set.disjoint_left.mpr
    intro y hyq hyr
    apply hrel
    apply (mem_sampleCutComponent_iff h4 hseg x C (Quotient.out q) (Quotient.out r)).mp
    change x (Quotient.out r).1 ∈ connectedComponentIn (cutSpan h4 hseg x C)
      (x (Quotient.out q).1)
    have heq : connectedComponentIn (cutSpan h4 hseg x C) (x (Quotient.out q).1) =
        connectedComponentIn (cutSpan h4 hseg x C) (x (Quotient.out r).1) :=
      (connectedComponentIn_eq hyq).trans (connectedComponentIn_eq hyr).symm
    rw [heq]
    exact mem_connectedComponentIn ((sample_mem_cutSpan_iff h4 hseg x C _).mpr
      (Quotient.out r).2)

/-- With no cuts all samples survive and any two sample-bearing components coincide: the
quotient is a subsingleton (it is inhabited by the class of sample `0`, which this theorem does
not state). -/
theorem subsingleton_cutComponent_empty {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) :
    Subsingleton (CutComponent h4 hseg x (emptyCutFamily (distanceMatrix (n + 1) x))) := by
  constructor
  intro q r
  induction q using Quotient.inductionOn with
  | _ i =>
    induction r using Quotient.inductionOn with
    | _ j => exact Quotient.sound (segmentAvoids_empty (distanceMatrix (n + 1) x) i j)

/-- On the implicit matrix `D`, usually `distanceMatrix (n + 1) x`, the earlier family `C`
is contained pointwise in the later family `E`. -/
def CutRefines {n : ℕ} {D : Fin (n + 1) → Fin (n + 1) → ℝ}
    (C E : CutFamily D) : Prop :=
  ∀ k, C k ⊆ E k

/-- Every finite cut family refines itself. -/
theorem CutRefines.refl {n : ℕ} {D : Fin (n + 1) → Fin (n + 1) → ℝ}
    (C : CutFamily D) : CutRefines C C := by
  exact fun _ _ hc ↦ hc

/-- Pointwise inclusion of finite cut families is transitive. -/
theorem CutRefines.trans {n : ℕ} {D : Fin (n + 1) → Fin (n + 1) → ℝ}
    {C E F : CutFamily D} (hCE : CutRefines C E) (hEF : CutRefines E F) :
    CutRefines C F := by
  exact fun k _ hc ↦ hEF k (hCE k hc)

/-- Refinement preserves survival when later cuts are removed. -/
def refineSurvivor {n : ℕ} {x : Fin (n + 1) → X}
    {C E : CutFamily (distanceMatrix (n + 1) x)} (hCE : CutRefines C E)
    (i : Survivor E) : Survivor C :=
  ⟨i.1, fun k c hc ↦ i.2 k c (hCE k hc)⟩

/-- Refinement preserves every earlier removed point. -/
theorem cutSet_mono_of_cutRefines {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {C E : CutFamily (distanceMatrix (n + 1) x)} (hCE : CutRefines C E) :
    cutSet h4 hseg x C ⊆ cutSet h4 hseg x E := by
  rintro z ⟨k, c, hc, rfl⟩
  exact ⟨k, c, hCE k hc, rfl⟩

/-- More cuts give a smaller surviving geometric span. -/
theorem cutSpan_anti_of_cutRefines {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {C E : CutFamily (distanceMatrix (n + 1) x)} (hCE : CutRefines C E) :
    cutSpan h4 hseg x E ⊆ cutSpan h4 hseg x C := by
  rintro z ⟨hzspan, hzcut⟩
  exact ⟨hzspan, fun hz ↦ hzcut (cutSet_mono_of_cutRefines h4 hseg x hCE hz)⟩

/-- The finite-prefix fragmentation map on sample-bearing components. -/
def refineCutComponent {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {C E : CutFamily (distanceMatrix (n + 1) x)} (hCE : CutRefines C E) :
    CutComponent h4 hseg x E → CutComponent h4 hseg x C :=
  Quotient.map (refineSurvivor hCE) (fun {_a _b} hab k c hc ↦ hab k c (hCE k hc))

/-- The fragmentation map is computed directly on quotient representatives. -/
@[simp] theorem refineCutComponent_mk {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {C E : CutFamily (distanceMatrix (n + 1) x)} (hCE : CutRefines C E) (i : Survivor E) :
    refineCutComponent h4 hseg x hCE (Quotient.mk _ i) =
      Quotient.mk _ (refineSurvivor hCE i) := by
  rfl

/-- A later sampled component lies in its earlier image under fragmentation. -/
theorem sampleCutComponent_refines_subset {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {C E : CutFamily (distanceMatrix (n + 1) x)} (hCE : CutRefines C E) (i : Survivor E) :
    sampleCutComponent h4 hseg x E i ⊆
      sampleCutComponent h4 hseg x C (refineSurvivor hCE i) := by
  intro z hz
  change z ∈ connectedComponentIn (cutSpan h4 hseg x E) (x i.1) at hz
  change z ∈ connectedComponentIn (cutSpan h4 hseg x C) (x i.1)
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (x_mem_sampleCutComponent h4 hseg x E i)
  intro y hy
  exact cutSpan_anti_of_cutRefines h4 hseg x hCE (connectedComponentIn_subset _ _ hy)
  exact hz

/-- Fragmentation maps every later enumerated component inside its earlier component. -/
theorem cutComponent_refines_subset {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    {C E : CutFamily (distanceMatrix (n + 1) x)} (hCE : CutRefines C E)
    (q : CutComponent h4 hseg x E) :
    cutComponent h4 hseg x E q ⊆
      cutComponent h4 hseg x C (refineCutComponent h4 hseg x hCE q) := by
  induction q using Quotient.inductionOn with
  | _ i =>
    simp only [cutComponent_mk, refineCutComponent_mk]
    exact sampleCutComponent_refines_subset h4 hseg x hCE i

/-- The finite removed cut set is measurable in the geometric setting. -/
theorem measurableSet_cutSet [MeasurableSpace X] [OpensMeasurableSpace X] {n : ℕ}
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : Fin (n + 1) → X) (C : CutFamily (distanceMatrix (n + 1) x)) :
    MeasurableSet (cutSet h4 hseg x C) := by
  exact (finite_cutSet h4 hseg x C).isClosed.measurableSet

/-- The finite cut span is measurable in the geometric setting. -/
theorem measurableSet_cutSpan [MeasurableSpace X] [OpensMeasurableSpace X] {n : ℕ}
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : Fin (n + 1) → X) (C : CutFamily (distanceMatrix (n + 1) x)) :
    MeasurableSet (cutSpan h4 hseg x C) := by
  change MeasurableSet (span x \ cutSet h4 hseg x C)
  exact MeasurableSet.diff (isCompact_span h4 hseg x).isClosed.measurableSet
    (finite_cutSet h4 hseg x C).isClosed.measurableSet

/-- Every surviving sample's component is measurable in the geometric setting. -/
theorem measurableSet_sampleCutComponent [MeasurableSpace X] [OpensMeasurableSpace X] {n : ℕ}
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : Fin (n + 1) → X) (C : CutFamily (distanceMatrix (n + 1) x))
    (i : Survivor C) : MeasurableSet (sampleCutComponent h4 hseg x C i) := by
  exact CutComponentsAux.measurableSet_cutComponent h4 hseg x C (x i.1)
    ((sample_mem_cutSpan_iff h4 hseg x C i.1).mpr i.2)

/-- Every component enumerated by the surviving-sample relation is measurable. -/
theorem measurableSet_cutComponent [MeasurableSpace X] [OpensMeasurableSpace X] {n : ℕ}
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : Fin (n + 1) → X) (C : CutFamily (distanceMatrix (n + 1) x))
    (q : CutComponent h4 hseg x C) : MeasurableSet (cutComponent h4 hseg x C q) := by
  exact measurableSet_sampleCutComponent h4 hseg x C (Quotient.out q)

/-- Geometric enumerated components form a component family outside the cut set. -/
theorem isComponentFamily_cutComponent [MeasurableSpace X] [OpensMeasurableSpace X] {n : ℕ}
    (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) :
    IsComponentFamily (cutSet h4 hseg x C) (cutComponent h4 hseg x C) := by
  refine ⟨measurableSet_cutSet h4 hseg x C, measurableSet_cutComponent h4 hseg x C,
    fun q ↦ ?_, fun q r hqr ↦ ?_⟩
  · intro y hy
    exact (connectedComponentIn_subset _ _ hy).2
  · rcases cutComponent_eq_or_disjoint h4 hseg x C q r with heq | hdis
    · exfalso
      apply hqr
      rw [← Quotient.out_eq q, ← Quotient.out_eq r, cutComponent_mk, cutComponent_mk] at heq
      have hmem : x (Quotient.out r).1 ∈ sampleCutComponent h4 hseg x C (Quotient.out q) := by
        rw [heq]
        exact x_mem_sampleCutComponent h4 hseg x C (Quotient.out r)
      have hrel := (mem_sampleCutComponent_iff h4 hseg x C (Quotient.out q)
        (Quotient.out r)).mp hmem
      exact (Quotient.out_eq q).symm.trans ((Quotient.sound hrel).trans (Quotient.out_eq r))
    · exact hdis

/-- Rank the masses of the sample-bearing components of a finite-prefix cut. Under
`[OpensMeasurableSpace X]`, use `hA := isComponentFamily_cutComponent h4 hseg x C`. -/
noncomputable def rankedCutComponentMasses [MeasurableSpace X] {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (μ : Measure X) [IsProbabilityMeasure μ]
    (hA : IsComponentFamily (cutSet h4 hseg x C) (cutComponent h4 hseg x C)) : MassPartition :=
  rankedComponentMasses μ (cutComponent h4 hseg x C) hA

/-- Entries of the finite-prefix ranked component package are ranked component masses. -/
@[simp] theorem rankedCutComponentMasses_apply [MeasurableSpace X] {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (μ : Measure X) [IsProbabilityMeasure μ]
    (hA : IsComponentFamily (cutSet h4 hseg x C) (cutComponent h4 hseg x C)) (k : ℕ) :
    (rankedCutComponentMasses h4 hseg x C μ hA).1 k =
      (rankedMasses (componentMass μ (cutComponent h4 hseg x C)) k : ℝ) := by
  exact rankedComponentMasses_apply μ (cutComponent h4 hseg x C) hA k

/-- Finite-prefix ranked mass, dust, and removed cut mass account for unit mass. Under
`[OpensMeasurableSpace X]`, use `hA := isComponentFamily_cutComponent h4 hseg x C`. The dust is the
surviving mass minus the ranked total, including retained mass outside the sampled span and on
sample-free geometric components. -/
theorem sum_rankedCutComponents_add_dust_add_removed [MeasurableSpace X] {n : ℕ}
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : Fin (n + 1) → X) (C : CutFamily (distanceMatrix (n + 1) x))
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hA : IsComponentFamily (cutSet h4 hseg x C) (cutComponent h4 hseg x C)) :
    MassPartition.totalMass (rankedCutComponentMasses h4 hseg x C μ hA) +
        dustMass μ (cutComponent h4 hseg x C) hA +
        removedMass μ (cutSet h4 hseg x C) = 1 := by
  exact sum_ranked_add_dust_add_removed μ (cutComponent h4 hseg x C) hA

end BGW.Fragmentation
