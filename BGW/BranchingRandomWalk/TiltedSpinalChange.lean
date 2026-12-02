/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxLaw
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxSelection
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxAttach
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxObservation
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxStopped
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxStrict
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBridge

/-!
# Tilted spinal changes for a general reproduction law

Whole litters are exponentially biased before spine selection. Raw sibling fields remain original
independent fields. Strict selection uses the reflected strictly killed walk, and good-barrier
measures retain killed or nonkilled first exits.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance spinalAddressMeasurableSpace : MeasurableSpace Address := ⊤

open scoped Classical in
/-- The five clauses of a killed harmonic function: `h` is measurable, vanishes below zero, is
strictly
positive on `[0,∞)`, satisfies the unnormalized killed integral identity at every nonnegative
position, and is bounded above on every `[0,L]`. The last clause, local boundedness, is what makes
tilted crossing imply positive crossing. These clauses are the common crossing interface. -/
@[expose]
def IsKilledHarmonic (μ : Measure ℝ) (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ (∀ y < 0, h y = 0) ∧ (∀ y, 0 ≤ y → 0 < h y) ∧
    (∀ y, 0 ≤ y →
      (∫⁻ z, ENNReal.ofReal (if 0 ≤ y + z then h (y + z) else 0) ∂μ) =
        ENNReal.ofReal (h y)) ∧
    ∀ L : ℝ, BddAbove (h '' Set.Icc 0 L)

open scoped Classical in
/-- A measurable weight which is strictly killed-harmonic at positive positions. Values at
nonpositive positions, including `h 0`, are unconstrained: neither the strict identity nor strict
upper-barrier selection reads them. -/
@[expose]
def IsStrictlyKilledHarmonic (μ : Measure ℝ) (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ (∀ y, 0 < y → 0 < h y) ∧
    ∀ y, 0 < y →
      (∫⁻ z, ENNReal.ofReal (if 0 < y + z then h (y + z) else 0) ∂μ) =
        ENNReal.ofReal (h y)

open scoped Classical in
/-- Almost-sure strict crossing of level `L` by the walk from `x`. Without the probability
guard, `Measure.infinitePi` is zero when a factor is not a probability measure, so this a.e.
predicate would be vacuous. -/
@[expose, nolint unusedArguments]
def WalkCrossesAbove (μ : Measure ℝ) [IsProbabilityMeasure μ] (x L : ℝ) : Prop :=
  ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => μ), ∃ n : ℕ, L < walkPositions x ξ n

open scoped Classical in
/-- Every below-level start crosses every relevant upper level almost surely. -/
@[expose]
def TiltedWalkCrossing (R : Measure Reproduction) [IsProbabilityMeasure R]
    (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) : Prop :=
  letI : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
  ∀ {x L : ℝ}, x ≤ L → WalkCrossesAbove (tiltedStepLaw R ρ) x L

open scoped Classical in
/-- The exponential tilt weight of one present vertex at generation `n`. -/
@[expose]
def tiltedVertexWeight (ρ x : ℝ) (n : ℕ) (ω : ReproductionField)
    (u : Address) : ℝ≥0∞ :=
  if u.length = n ∧ Present (tree ω) u then
    ENNReal.ofReal (Real.exp (ρ * (position x ω u - x))) else 0

open scoped Classical in
/-- The original field law trimmed to one generation σ-field. -/
@[expose]
def originalGenerationMeasure (R : Measure Reproduction) [IsProbabilityMeasure R]
    (n : ℕ) : @Measure ReproductionField (criticalGenerationMeasurableSpace n) :=
  (fieldLaw R).trim (criticalGenerationMeasurableSpace_le n)

open scoped Classical in
/-- The tilted generation density sums exponential weights at depth `n`. -/
@[expose]
def tiltedGenerationDensity (ρ x : ℝ) (n : ℕ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, tiltedVertexWeight ρ x n ω u

open scoped Classical in
/-- The tilted generation density is measurable on its generation σ-field. -/
theorem measurable_tiltedGenerationDensity (ρ x : ℝ) (n : ℕ) :
    Measurable[criticalGenerationMeasurableSpace n] (tiltedGenerationDensity ρ x n) := by
  exact tscProof_measurable_generationDensity ρ x n

open scoped Classical in
/-- Tilted generation-zero density is one. -/
@[simp] theorem tiltedGenerationDensity_zero (ρ x : ℝ) (ω : ReproductionField) :
    tiltedGenerationDensity ρ x 0 ω = 1 := by
  exact tscGenerationDensity_zero ρ x ω

open scoped Classical in
/-- Independent original raw fields at active siblings and a Dirac empty field elsewhere. Active
coordinates include original litter marks and all inactive displacements; the Dirac value only
totalizes the law away from active siblings. -/
@[expose]
def offSpineProductLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (d : CriticalStoppedSpineData) : Measure ((ℕ × ℕ) → ReproductionField) :=
  Measure.infinitePi fun kj => if criticalOffSpineSibling d kj then
    fieldLaw R else Measure.dirac criticalEmptyField

open scoped Classical in
/-- Attach independent off-spine fields to fixed stopped spine data. -/
@[expose]
def offSpineAttachLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (d : CriticalStoppedSpineData) :
    Measure (CriticalStoppedSpineData × ((ℕ × ℕ) → ReproductionField)) :=
  (offSpineProductLaw R d).map (fun fields => (d, fields))

open scoped Classical in
/-- Every conditional off-spine product law is a probability measure. -/
scoped instance offSpineProductLaw_probability (R : Measure Reproduction)
    [IsProbabilityMeasure R] (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (offSpineProductLaw R d) := by
  unfold offSpineProductLaw
  infer_instance

open scoped Classical in
/-- The off-spine attach law is measurable in the stopped spine data. -/
theorem measurable_offSpineAttachLaw (R : Measure Reproduction) [IsProbabilityMeasure R] :
    Measurable (offSpineAttachLaw R) := by
  exact tscProof_measurable_offSpineAttachLaw R

open scoped Classical in
/-- Every off-spine attach law is a probability measure. -/
scoped instance offSpineAttachLaw_probability (R : Measure Reproduction)
    [IsProbabilityMeasure R] (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (offSpineAttachLaw R d) := by
  unfold offSpineAttachLaw
  infer_instance

open scoped Classical in
/-- Unit-intensity tilted reproduction, spine selection, and raw off-spine attachment exist.
The final conjunct controls all raw sibling coordinates when the tilted walk crosses; generation
clauses alone do not determine inactive or absent-address coordinates. -/
theorem exists_tiltedMarkedFieldLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (x : ℝ) :
    ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
      (∀ᵐ m ∂Q, criticalIsMarkedRay m) ∧
      (∀ n : ℕ, criticalMarkedGenerationMeasure Q n =
        (originalGenerationMeasure R n).withDensity (tiltedGenerationDensity ρ x n)) ∧
      (∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
        MeasurableSet[criticalGenerationMeasurableSpace n] A →
        Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
          ∫⁻ ω in A, tiltedVertexWeight ρ x n ω u ∂fieldLaw R) ∧
      (TiltedWalkCrossing R ρ hI → ∀ L : ℝ, x ≤ L →
        Q.map (fun m => (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
          (Q.map (criticalStoppedSpineData L x)).bind (offSpineAttachLaw R)) := by
  refine ⟨tscTiltedLaw R ρ hI, tscTiltedLaw_probability hI, ae_tscTiltedLaw_ray hI,
    fun n => ?_, fun n u A hA => tsc_tiltedLaw_generation_selection hI x n u A hA,
    fun _ L _ => tsc_tiltedLaw_offSpine_attach hI L x⟩
  rw [tsc_markedGenerationMeasure_eq]
  exact tsc_tiltedLaw_generation_density hI x n

open scoped Classical in
/-- The marked tilted field law chosen by its generation and raw-attachment interface. -/
def tiltedMarkedFieldLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (x : ℝ) : Measure CriticalMarkedField :=
  Classical.choose (exists_tiltedMarkedFieldLaw R ρ hI x)

open scoped Classical in
/-- The chosen tilted marked field law is a probability measure. -/
theorem tiltedMarkedFieldLaw_probability (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (x : ℝ) :
    IsProbabilityMeasure (tiltedMarkedFieldLaw R ρ hI x) := by
  exact (Classical.choose_spec (exists_tiltedMarkedFieldLaw R ρ hI x)).1

open scoped Classical in
/-- The distinguished addresses form a present ray almost surely under the tilted law. -/
theorem ae_tiltedMarkedRay (R : Measure Reproduction) [IsProbabilityMeasure R]
    (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (x : ℝ) :
    ∀ᵐ m ∂tiltedMarkedFieldLaw R ρ hI x, criticalIsMarkedRay m := by
  exact (Classical.choose_spec (exists_tiltedMarkedFieldLaw R ρ hI x)).2.1

open scoped Classical in
/-- The tilted marked law has the exponential density on every generation. -/
theorem tiltedMarkedFieldLaw_generation_withDensity (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (x : ℝ) (n : ℕ) :
    criticalMarkedGenerationMeasure (tiltedMarkedFieldLaw R ρ hI x) n =
      (originalGenerationMeasure R n).withDensity (tiltedGenerationDensity ρ x n) := by
  exact (Classical.choose_spec (exists_tiltedMarkedFieldLaw R ρ hI x)).2.2.1 n

open scoped Classical in
/-- Generation spine selection has the one-vertex exponential weight. -/
theorem tiltedMarkedFieldLaw_generation_spine_selection (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1)
    (x : ℝ) (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    tiltedMarkedFieldLaw R ρ hI x
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, tiltedVertexWeight ρ x n ω u ∂fieldLaw R := by
  exact (Classical.choose_spec (exists_tiltedMarkedFieldLaw R ρ hI x)).2.2.2.1 n u A hA

open scoped Classical in
/-- Spine selection determines the tilted law on the marked observation σ-field. The proof
derives `IsProbabilityMeasure Q` from the selection identity at `n = 0`. -/
theorem tiltedMarkedFieldLaw_map_observation_eq (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1)
    (x : ℝ) (Q : Measure CriticalMarkedField)
    (hselection : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, tiltedVertexWeight ρ x n ω u ∂fieldLaw R) :
    Q.map criticalMarkedObservation =
      (tiltedMarkedFieldLaw R ρ hI x).map criticalMarkedObservation := by
  rw [tsc_tiltedLaw_observation_eq hI x Q hselection,
    tsc_tiltedLaw_observation_eq hI x (tiltedMarkedFieldLaw R ρ hI x)
      (tiltedMarkedFieldLaw_generation_spine_selection R ρ hI x)]

open scoped Classical in
/-- Tilted marked positions form the walk driven by the tilted step law. -/
theorem tiltedMarkedFieldLaw_map_markedPosition (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (x : ℝ) :
    letI : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
    (tiltedMarkedFieldLaw R ρ hI x).map (fun m n => criticalMarkedPosition x m n) =
      (Measure.infinitePi fun _ : ℕ => tiltedStepLaw R ρ).map (walkPositions x) := by
  let _ : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
  exact tsc_tilted_positions_of_selection hI x _ (ae_tiltedMarkedRay R ρ hI x)
    (tiltedMarkedFieldLaw_generation_spine_selection R ρ hI x)

open scoped Classical in
/-- Under the crossing hypothesis, the tilted marked spine crosses almost surely. -/
theorem ae_tiltedMarkedFieldLaw_crossing (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1)
    {x L : ℝ} (hCross : TiltedWalkCrossing R ρ hI) (hxL : x ≤ L) :
    ∀ᵐ m ∂tiltedMarkedFieldLaw R ρ hI x,
      ∃ n : ℕ, L < criticalMarkedPosition x m n := by
  let _ : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
  have hwalk : WalkCrossesAbove (tiltedStepLaw R ρ) x L := hCross hxL
  have hmap : (tiltedMarkedFieldLaw R ρ hI x).map (fun m n => criticalMarkedPosition x m n) =
      (Measure.infinitePi fun _ : ℕ => tiltedStepLaw R ρ).map (walkPositions x) :=
    tiltedMarkedFieldLaw_map_markedPosition R ρ hI x
  have hpos := measurable_tscMarkedPositions x
  have hset : MeasurableSet {S : ℕ → ℝ | ∃ n, L < S n} := by
    rw [show {S : ℕ → ℝ | ∃ n, L < S n} = ⋃ n : ℕ, {S | L < S n} by ext S; simp]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_pi_apply n)
  have hw : Measurable (fun ξ : ℕ → ℝ => walkPositions x ξ) :=
    Measurable.of_eval fun n => measurable_walkPositions x n
  rw [← ae_map_iff hpos.aemeasurable hset, hmap, ae_map_iff hw.aemeasurable hset]
  exact hwalk

open scoped Classical in
/-- Under crossing, the stopped tilted spine address is a first strict upper exit. -/
theorem ae_tiltedMarkedFieldLaw_firstUpperExit (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1)
    (hCross : TiltedWalkCrossing R ρ hI) {L x : ℝ} (hxL : x ≤ L) :
    ∀ᵐ m ∂tiltedMarkedFieldLaw R ρ hI x,
      criticalFirstUpperExit L x m.1
        (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) := by
  filter_upwards [ae_tiltedMarkedRay R ρ hI x,
    ae_tiltedMarkedFieldLaw_crossing R ρ hI hCross hxL] with m hray ⟨n, hn⟩
  let t := criticalUpperSpineTime L x m
  have hne : {k : ℕ | L < criticalMarkedPosition x m k}.Nonempty := ⟨n, hn⟩
  refine ⟨hray t, ?_, Nat.sInf_mem hne⟩
  intro k hk
  rw [length_criticalSpineAddress] at hk
  rw [take_criticalSpineAddress m.2 hk.le]
  by_contra hlt
  exact Nat.notMem_of_lt_sInf (show k < t from hk) (not_le.mp hlt)

open scoped Classical in
/-- Under crossing, tilted off-spine sibling fields are independent original fields. -/
theorem tiltedMarkedFieldLaw_offSpine_independence (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1)
    (hCross : TiltedWalkCrossing R ρ hI) {L x : ℝ} (hxL : x ≤ L) :
    (tiltedMarkedFieldLaw R ρ hI x).map (fun m =>
        (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      ((tiltedMarkedFieldLaw R ρ hI x).map (criticalStoppedSpineData L x)).bind
        (offSpineAttachLaw R) := by
  exact (Classical.choose_spec (exists_tiltedMarkedFieldLaw R ρ hI x)).2.2.2.2 hCross L hxL

open scoped Classical in
/-- The one-step tilted marked displacement has the full tilted step law. -/
theorem tiltedMarkedFieldLaw_rootMarkedDisplacement (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) :
    (tiltedMarkedFieldLaw R ρ hI 0).map criticalRootMarkedDisplacement =
      tiltedStepLaw R ρ := by
  let _ : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
  have hpath : (tiltedMarkedFieldLaw R ρ hI 0).map (fun m n => criticalMarkedPosition 0 m n) =
      (Measure.infinitePi fun _ : ℕ => tiltedStepLaw R ρ).map (walkPositions 0) :=
    tiltedMarkedFieldLaw_map_markedPosition R ρ hI 0
  rw [show criticalRootMarkedDisplacement = (fun S : ℕ → ℝ => S 1) ∘
    (fun m : CriticalMarkedField => fun n => criticalMarkedPosition 0 m n) from rfl]
  rw [← Measure.map_map (measurable_pi_apply 1) (measurable_tscMarkedPositions 0), hpath]
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun n => measurable_walkPositions 0 n
  rw [Measure.map_map (measurable_pi_apply 1) hwalk]
  have hfun : (fun S : ℕ → ℝ => S 1) ∘ walkPositions 0 = fun ξ => ξ 0 := by
    funext ξ
    change walkPositions 0 ξ (0 + 1) = ξ 0
    rw [walkPositions_succ, walkPositions_zero, zero_add]
  rw [hfun]
  exact Measure.infinitePi_map_eval (fun _ : ℕ => tiltedStepLaw R ρ) 0

open scoped Classical in
/-- The fixed `condDistrib` representative for the active root litter and selected child. It is
Markov everywhere, while its conditional interpretation is valid `tiltedStepLaw R ρ`-a.e.
`restrictActive` discards inactive litter coordinates. Changing a discarded displacement, with
the active litter and selected increment fixed, is null-coordinate freedom of the representative,
not a change of the observed kernel. -/
@[expose]
def selectedIncrementSiblingKernel (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) :
    Kernel ℝ (Reproduction × ℕ) :=
  letI : IsProbabilityMeasure (tiltedMarkedFieldLaw R ρ hI 0) :=
    tiltedMarkedFieldLaw_probability R ρ hI 0
  ProbabilityTheory.condDistrib criticalRootLitterMark criticalRootMarkedDisplacement
    (tiltedMarkedFieldLaw R ρ hI 0)

open scoped Classical in
/-- The selected-increment sibling kernel is Markov at every displacement. -/
theorem selectedIncrementSiblingKernel_isMarkov (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) :
    IsMarkovKernel (selectedIncrementSiblingKernel R ρ hI) := by
  unfold selectedIncrementSiblingKernel
  infer_instance

open scoped Classical in
/-- The tilted one-step joint law factors through the selected-increment sibling kernel. -/
theorem selectedIncrementSiblingKernel_jointLaw (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) :
    (tiltedMarkedFieldLaw R ρ hI 0).map (fun m =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
    (tiltedStepLaw R ρ).bind (fun z =>
      ((selectedIncrementSiblingKernel R ρ hI z).map (fun mark => (z, mark)))) := by
  let _ : IsProbabilityMeasure (tiltedMarkedFieldLaw R ρ hI 0) :=
    tiltedMarkedFieldLaw_probability R ρ hI 0
  rw [← tiltedMarkedFieldLaw_rootMarkedDisplacement R ρ hI]
  apply tsc_condDistrib_jointLaw
  · exact (measurable_tscMarkedPosition 0 1).aemeasurable
  · exact ((measurable_restrictActive.comp ((measurable_pi_apply []).comp
      measurable_fst)).prodMk ((measurable_pi_apply 0).comp measurable_snd)).aemeasurable

open scoped Classical in
/-- The original field law trimmed to the upper-line σ-field. -/
@[expose]
def originalUpperLineMeasure (R : Measure Reproduction) [IsProbabilityMeasure R]
    (L x : ℝ) : @Measure ReproductionField (criticalUpperLineMeasurableSpace L x) :=
  (fieldLaw R).trim (criticalUpperLineMeasurableSpace_le L x)

open scoped Classical in
/-- The tilted stopped density sums exponential weights on first upper exits. -/
@[expose]
def tiltedStoppedDensity (ρ L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, if criticalFirstUpperExit L x ω u then
    ENNReal.ofReal (Real.exp (ρ * (position x ω u - x))) else 0

open scoped Classical in
/-- The tilted stopped density is measurable on the upper-line σ-field. -/
theorem measurable_tiltedStoppedDensity (ρ L x : ℝ) :
    Measurable[criticalUpperLineMeasurableSpace L x] (tiltedStoppedDensity ρ L x) := by
  exact tscProof_measurable_stoppedDensity ρ L x

open scoped Classical in
/-- Under crossing, the tilted law has the exponential stopped upper-line density. -/
theorem tiltedMarkedFieldLaw_stopped_withDensity (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1)
    (hCross : TiltedWalkCrossing R ρ hI) {L x : ℝ} (hxL : x ≤ L) :
    criticalMarkedUpperLineMeasure (tiltedMarkedFieldLaw R ρ hI x) L x =
      (originalUpperLineMeasure R L x).withDensity (tiltedStoppedDensity ρ L x) := by
  let _ : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
  rw [tsc_markedUpperLineMeasure_eq]
  exact tsc_tilted_stopped_density_of_generation hI L x _ (ae_tiltedMarkedRay R ρ hI x)
    (ae_tiltedMarkedFieldLaw_crossing R ρ hI hCross hxL)
    (ae_tscTiltedLaw_crossing hI x L (hCross hxL))
    (tiltedMarkedFieldLaw_generation_spine_selection R ρ hI x)

open scoped Classical in
/-- Under crossing, stopped tilted spine selection uses first strict upper exits. -/
theorem tiltedMarkedFieldLaw_stopped_spine_selection (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1)
    (hCross : TiltedWalkCrossing R ρ hI) {L x : ℝ} (hxL : x ≤ L)
    (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :
    tiltedMarkedFieldLaw R ρ hI x
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, if criticalFirstUpperExit L x ω u then
        ENNReal.ofReal (Real.exp (ρ * (position x ω u - x))) else 0 ∂fieldLaw R := by
  let _ : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
  exact tsc_tilted_stopped_selection_of_generation hI L x _ (ae_tiltedMarkedRay R ρ hI x)
    (ae_tiltedMarkedFieldLaw_crossing R ρ hI hCross hxL)
    (ae_tscTiltedLaw_crossing hI x L (hCross hxL))
    (tiltedMarkedFieldLaw_generation_spine_selection R ρ hI x) u A hA

open scoped Classical in
/-- Independent original upper-line projections at active siblings. -/
@[expose]
def stoppedOffSpineProductLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (L x : ℝ) (d : CriticalStoppedSpineData) :
    Measure ((ℕ × ℕ) → Address → CriticalObservedReproduction) :=
  Measure.infinitePi fun kj => if criticalOffSpineSibling d kj then
    (fieldLaw R).map (criticalUpperLineRestriction
      (L - criticalStoppedSiblingPosition x d kj) 0)
  else Measure.dirac (fun _ => Sum.inr ())

open scoped Classical in
/-- Attach independent stopped off-spine observations to fixed stopped spine data. -/
@[expose]
def stoppedOffSpineAttachLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (L x : ℝ) (d : CriticalStoppedSpineData) :
    Measure (CriticalStoppedSpineData ×
      ((ℕ × ℕ) → Address → CriticalObservedReproduction)) :=
  (stoppedOffSpineProductLaw R L x d).map (fun fields => (d, fields))

open scoped Classical in
/-- Every stopped off-spine product law is a probability measure. -/
scoped instance stoppedOffSpineProductLaw_probability (R : Measure Reproduction)
    [IsProbabilityMeasure R] (L x : ℝ) (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (stoppedOffSpineProductLaw R L x d) := by
  unfold stoppedOffSpineProductLaw
  infer_instance

open scoped Classical in
/-- The stopped off-spine attach law is measurable in the stopped spine data. -/
theorem measurable_stoppedOffSpineAttachLaw (R : Measure Reproduction)
    [IsProbabilityMeasure R] (L x : ℝ) : Measurable (stoppedOffSpineAttachLaw R L x) := by
  exact tscProof_measurable_stoppedOffSpineAttachLaw R L x

open scoped Classical in
/-- Every stopped off-spine attach law is a probability measure. -/
scoped instance stoppedOffSpineAttachLaw_probability (R : Measure Reproduction)
    [IsProbabilityMeasure R] (L x : ℝ) (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (stoppedOffSpineAttachLaw R L x d) := by
  unfold stoppedOffSpineAttachLaw
  infer_instance

open scoped Classical in
/-- The tilted conditional off-spine law remains valid after stopped projection. -/
theorem tiltedMarkedFieldLaw_stoppedOffSpine_independence (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1)
    (hCross : TiltedWalkCrossing R ρ hI) {L x : ℝ} (hxL : x ≤ L) :
    (tiltedMarkedFieldLaw R ρ hI x).map (fun m =>
        (criticalStoppedSpineData L x m, criticalStoppedOffSpineFields L x m)) =
      ((tiltedMarkedFieldLaw R ρ hI x).map (criticalStoppedSpineData L x)).bind
        (stoppedOffSpineAttachLaw R L x) := by
  exact tsc_stoppedProjection_independence_of_offspine _
    (tiltedMarkedFieldLaw_offSpine_independence R ρ hI hCross hxL)

open scoped Classical in
/-- Strict upper-barrier selection using a strictly killed harmonic reflected weight. -/
theorem exists_strictUpperMarkedFieldLaw (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsStrictlyKilledHarmonic ((tiltedStepLaw R ρ).map (fun z => -z)) h) :
    ∀ a : ℝ, 0 < a → ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
      ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
        MeasurableSet[criticalGenerationMeasurableSpace n] A →
        Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
          ∫⁻ ω in A, tiltedVertexWeight ρ 0 n ω u *
            (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
              ENNReal.ofReal (h (a - position 0 ω u) / h a) else 0)
            ∂fieldLaw R := by
  intro a ha
  exact tsc_exists_strictUpper hI hh a ha

open scoped Classical in
/-- Good killed first-exit addresses with explicit tilt. Intended use has `1 ≤ κ`, `0 < ρ`;
other parameters give the totalized `Real.log κ / ρ` filter. Empty filters give zero, total mass
may be infinite, and the reused first-exit predicate fixes the root case. -/
@[expose]
def tiltedHighBarrierGoodExitAddressMeasure (ρ κ L x : ℝ)
    (ω : ReproductionField) : @Measure Address ⊤ :=
  letI : MeasurableSpace Address := ⊤
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      criticalUpperExit L x ω u ∧
      GoodSiblingPath ρ (L + 2 * Real.log κ / ρ) x ω u),
      Measure.dirac u

open scoped Classical in
/-- Good nonkilled first-exit addresses with explicit tilt. Intended use has `1 ≤ κ`, `0 < ρ`;
other parameters give the totalized `Real.log κ / ρ` filter. Empty filters give zero, total mass
may be infinite, and the reused first-exit predicate fixes the root case. -/
@[expose]
def nonkilledTiltedHighBarrierGoodExitAddressMeasure (ρ κ L x : ℝ)
    (ω : ReproductionField) : @Measure Address ⊤ :=
  letI : MeasurableSpace Address := ⊤
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      criticalFirstUpperExit L x ω u ∧
      GoodSiblingPath ρ (L + 2 * Real.log κ / ρ) x ω u),
      Measure.dirac u

open scoped Classical in
/-- The good overshoot measure with explicit tilt. Intended use has `1 ≤ κ`, `0 < ρ`;
other parameters give the totalized `Real.log κ / ρ` filter. Empty filters give zero, total mass
may be infinite, and the reused first-exit predicate fixes the root case. -/
@[expose]
def tiltedHighBarrierGoodOvershootMeasure (ρ κ L x : ℝ)
    (ω : ReproductionField) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      criticalUpperExit L x ω u ∧
      GoodSiblingPath ρ (L + 2 * Real.log κ / ρ) x ω u),
      Measure.dirac (position x ω u - L)

open scoped Classical in
/-- The good nonkilled overshoot measure with explicit tilt. Intended use has `1 ≤ κ`, `0 < ρ`;
other parameters give the totalized `Real.log κ / ρ` filter. Empty filters give zero, total mass
may be infinite, and the reused first-exit predicate fixes the root case. -/
@[expose]
def nonkilledTiltedHighBarrierGoodOvershootMeasure (ρ κ L x : ℝ)
    (ω : ReproductionField) : Measure ℝ :=
  letI : MeasurableSpace Address := ⊤
  (nonkilledTiltedHighBarrierGoodExitAddressMeasure ρ κ L x ω).map
    (fun u => position x ω u - L)

end BGW.BranchingRandomWalk
