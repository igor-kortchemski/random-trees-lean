/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.TiltedSpinalChange
import all BGW.BranchingRandomWalk.PositiveSpinalChangeAuxWalk
import all BGW.BranchingRandomWalk.PositiveSpinalChangeAuxExistence
import all BGW.BranchingRandomWalk.PositiveSpinalChangeAuxStopped
import all BGW.BranchingRandomWalk.PositiveSpinalChangeAuxPrefix

/-!
# Positive spinal changes of a tilted branching random walk

A killed-harmonic weight gives the nonnegative Doob transform. Positive prefixes carry its density;
upper-line stopped formulas and off-spine independence use transformed-walk crossing.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance spinalAddressMeasurableSpace : MeasurableSpace Address := ⊤

/-! ## Positive transform exports. -/

open scoped Classical in
/-- The abstract start weight `h x * exp (ρx)`, totalized to zero below zero. Its reciprocal
in densities is totalized too; the normalized interface is intended when `0 < h x`. -/
@[expose]
def positiveStartWeight (ρ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then h x * Real.exp (ρ * x) else 0

open scoped Classical in
/-- Positivity of `h x` makes the start weight positive at a nonnegative start. -/
theorem positiveStartWeight_pos (ρ : ℝ) {h : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < h x) : 0 < positiveStartWeight ρ h x := by
  rw [positiveStartWeight, ite_eq_left hx]
  exact mul_pos hpos (Real.exp_pos _)

open scoped Classical in
/-- The positive start weight vanishes below zero. -/
theorem positiveStartWeight_of_neg (ρ : ℝ) (h : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    positiveStartWeight ρ h x = 0 := by
  rw [positiveStartWeight, ite_eq_right (not_le.mpr hx)]

open scoped Classical in
/-- At zero the abstract positive start weight is `h 0`. -/
@[simp] theorem positiveStartWeight_zero (ρ : ℝ) (h : ℝ → ℝ) :
    positiveStartWeight ρ h 0 = h 0 := by
  rw [positiveStartWeight, ite_eq_left le_rfl, mul_zero, Real.exp_zero, mul_one]

open scoped Classical in
/-- The killed positive vertex weight, using the abstract start weight. -/
@[expose]
def positiveVertexWeight (ρ : ℝ) (h : ℝ → ℝ) (x : ℝ)
    (ω : ReproductionField) (u : Address) : ℝ :=
  if Present (tree ω) u ∧ SurvivesAt x ω u then
    positiveStartWeight ρ h (position x ω u) else 0

open scoped Classical in
/-- The positive generation density uses the totalized inverse start weight. Under probability
`R`, unit intensity, killed harmonicity, and `0 ≤ x`, it is a normalized probability density.
At `x < 0` the density is zero; at `0 ≤ x` and `h x ≤ 0`, the inverse start weight is `⊤`, so
there is no normalization claim. -/
@[expose]
def positiveGenerationDensity (ρ : ℝ) (h : ℝ → ℝ) (x : ℝ) (n : ℕ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  (ENNReal.ofReal (positiveStartWeight ρ h x))⁻¹ *
    ∑' u : Address, if u.length = n then
      ENNReal.ofReal (positiveVertexWeight ρ h x ω u) else 0

open scoped Classical in
/-- The positive generation density is measurable on its generation σ-field. -/
theorem measurable_positiveGenerationDensity (ρ : ℝ) {h : ℝ → ℝ} (hh : Measurable h)
    (x : ℝ) (n : ℕ) :
    Measurable[criticalGenerationMeasurableSpace n]
      (positiveGenerationDensity ρ h x n) := by
  exact psc_measurable_generationDensity (ρ := ρ) hh x n

open scoped Classical in
/-- Generation-zero positive density is one when `h x` is positive. -/
@[simp] theorem positiveGenerationDensity_zero (ρ : ℝ) {h : ℝ → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hpos : 0 < h x) (ω : ReproductionField) :
    positiveGenerationDensity ρ h x 0 ω = 1 := by
  exact psc_generationDensity_zero (ρ := ρ) hx hpos ω

open scoped Classical in
/-- The killed Doob increment kernel, zero at negative positions. Division and `ofReal` are
totalized; harmonicity normalizes the kernel exactly for `0 ≤ y`. -/
@[expose]
def positiveWalkKernel (μ : Measure ℝ) (h : ℝ → ℝ) (y : ℝ) : Measure ℝ :=
  if 0 ≤ y then μ.withDensity fun z => ENNReal.ofReal
    (if 0 ≤ y + z then h (y + z) / h y else 0) else 0

open scoped Classical in
/-- The positive-walk increment kernel is measurable in its current position. `SFinite`
supplies parameterized integration; the statement is false for an arbitrary measure. -/
theorem measurable_positiveWalkKernel (μ : Measure ℝ) [SFinite μ]
    {h : ℝ → ℝ} (hh : Measurable h) : Measurable (positiveWalkKernel μ h) := by
  exact psc_measurable_walkKernel μ hh

open scoped Classical in
/-- The positive-walk increment kernel is normalized at nonnegative positions. -/
theorem positiveWalkKernel_probability (μ : Measure ℝ)
    {h : ℝ → ℝ} (hh : IsKilledHarmonic μ h) {y : ℝ} (hy : 0 ≤ y) :
    IsProbabilityMeasure (positiveWalkKernel μ h y) := by
  refine ⟨?_⟩
  rw [positiveWalkKernel, ite_eq_left hy, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact psc_norm hh hy

open scoped Classical in
/-- The finite-horizon harmonic transform. Division by `h x` is totalized; the intended
normalized transform has `0 ≤ x` and `0 < h x`, with zero weight after a killed prefix. The
probability binder is an intentional guard: `Measure.infinitePi` totalizes to zero outside the
probability domain. -/
@[expose, nolint unusedArguments]
def IsPositiveWalkTransform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ℝ → ℝ) (Q : Measure (ℕ → ℝ)) (x : ℝ) : Prop :=
  IsProbabilityMeasure Q ∧
    ∀ n : ℕ, ∀ g : (Fin (n + 1) → ℝ) → ℝ, Measurable g →
      (∃ C : ℝ, ∀ y, |g y| ≤ C) →
      ∫ ξ, g (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂Q =
        (∫ ξ,
          (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0) *
            g (fun i : Fin (n + 1) => walkPositions x ξ i.val)
          ∂Measure.infinitePi (fun _ : ℕ => μ)) / h x

open scoped Classical in
/-- The joint finite-history Doob transition. The positive increment kernel is zero at a
negative current position, and existence assertions separately guard the initial start. -/
def IsPositiveWalkTransition (μ : Measure ℝ) (h : ℝ → ℝ) (Q : Measure (ℕ → ℝ))
    (x : ℝ) : Prop :=
  IsProbabilityMeasure Q ∧ Q.map (fun ξ => walkPositions x ξ 0) = Measure.dirac x ∧
    ∀ n : ℕ,
      Q.map (fun ξ => (fun i : Fin (n + 1) => walkPositions x ξ i.val,
        walkPositions x ξ (n + 1))) =
        (Q.map (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.val)).bind fun V =>
          (positiveWalkKernel μ h (V (Fin.last n))).map
            (fun z => (V, V (Fin.last n) + z))

open scoped Classical in
/-- A positive-walk increment law exists for every nonnegative harmonic start. -/
theorem exists_positiveWalkTransform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hh : IsKilledHarmonic μ h) {x : ℝ} (hx : 0 ≤ x) :
    ∃ Q : Measure (ℕ → ℝ), IsPositiveWalkTransform μ h Q x := by
  refine ⟨pscIncrements (pscRealData μ h hh) x,
    pscIncrements_probability (pscRealData μ h hh) x, fun n g hg _ => ?_⟩
  exact psc_walk_transform (pscRealData μ h hh) (Measure.map_id (μ := μ)) hx n g hg

open scoped Classical in
/-- A killed-harmonic positive marked law exists with generation selection and raw attachment.
Local boundedness of `h` makes tilted crossing imply transformed crossing; attachment is then
imposed at every strict upper level above the start. -/
theorem exists_positiveMarkedFieldLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) :
    ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
      (∀ᵐ m ∂Q, criticalIsMarkedRay m ∧ ∀ n : ℕ, 0 ≤ criticalMarkedPosition x m n) ∧
      (∀ n : ℕ, criticalMarkedGenerationMeasure Q n =
        (originalGenerationMeasure R n).withDensity (positiveGenerationDensity ρ h x n)) ∧
      (∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
        MeasurableSet[criticalGenerationMeasurableSpace n] A →
        Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
          ∫⁻ ω in A, (ENNReal.ofReal (positiveStartWeight ρ h x))⁻¹ *
            (if u.length = n then ENNReal.ofReal (positiveVertexWeight ρ h x ω u) else 0)
            ∂fieldLaw R) ∧
      (TiltedWalkCrossing R ρ hI → ∀ L : ℝ, x < L →
        Q.map (fun m => (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
          (Q.map (criticalStoppedSpineData L x)).bind (offSpineAttachLaw R)) := by
  exact ⟨pscAssembledLaw R ρ hI h hh x, pscAssembledLaw_probability hI hh x,
    ae_pscAssembledLaw_ray hI hh hx, fun n => psc_generation_density hI hh hx n,
    fun n u A hA => psc_generation_selection hI hh hx n u A hA,
    fun _ L _ => psc_assembled_offSpine_attach hI hh L x⟩

open scoped Classical in
/-- The positive marked field law, totalized to zero at negative starts. -/
def positiveMarkedFieldLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (x : ℝ) : Measure CriticalMarkedField :=
  if hx : 0 ≤ x then Classical.choose (exists_positiveMarkedFieldLaw R ρ hI h hh hx) else 0

open scoped Classical in
/-- The chosen positive marked field law is a probability measure at nonnegative starts. -/
theorem positiveMarkedFieldLaw_probability (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) :
    IsProbabilityMeasure (positiveMarkedFieldLaw R ρ hI h hh x) := by
  rw [positiveMarkedFieldLaw, dite_eq_left hx]
  exact (Classical.choose_spec (exists_positiveMarkedFieldLaw R ρ hI h hh hx)).1

open scoped Classical in
/-- Under the positive law, the marked ray is present and nonnegative almost surely. -/
theorem ae_positiveMarkedRay (R : Measure Reproduction) [IsProbabilityMeasure R]
    (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂positiveMarkedFieldLaw R ρ hI h hh x,
      criticalIsMarkedRay m ∧ ∀ n : ℕ, 0 ≤ criticalMarkedPosition x m n := by
  rw [positiveMarkedFieldLaw, dite_eq_left hx]
  exact (Classical.choose_spec (exists_positiveMarkedFieldLaw R ρ hI h hh hx)).2.1

open scoped Classical in
/-- The positive marked law has the positive density on every generation. -/
theorem positiveMarkedFieldLaw_generation_withDensity (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    criticalMarkedGenerationMeasure (positiveMarkedFieldLaw R ρ hI h hh x) n =
      (originalGenerationMeasure R n).withDensity (positiveGenerationDensity ρ h x n) := by
  rw [positiveMarkedFieldLaw, dite_eq_left hx]
  exact (Classical.choose_spec (exists_positiveMarkedFieldLaw R ρ hI h hh hx)).2.2.1 n

open scoped Classical in
/-- Generation spine selection has the one-vertex positive weight. -/
theorem positiveMarkedFieldLaw_generation_spine_selection (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    positiveMarkedFieldLaw R ρ hI h hh x
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, (ENNReal.ofReal (positiveStartWeight ρ h x))⁻¹ *
        (if u.length = n then ENNReal.ofReal (positiveVertexWeight ρ h x ω u) else 0)
        ∂fieldLaw R := by
  rw [positiveMarkedFieldLaw, dite_eq_left hx]
  exact (Classical.choose_spec (exists_positiveMarkedFieldLaw R ρ hI h hh hx)).2.2.2.1 n u A hA

open scoped Classical in
/-- Spine selection determines the positive law on the marked observation σ-field. The proof
derives `IsProbabilityMeasure Q` from the selection identity at `n = 0`. -/
theorem positiveMarkedFieldLaw_map_observation_eq (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure CriticalMarkedField)
    (hselection : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, (ENNReal.ofReal (positiveStartWeight ρ h x))⁻¹ *
          (if u.length = n then ENNReal.ofReal (positiveVertexWeight ρ h x ω u) else 0)
          ∂fieldLaw R) :
    Q.map criticalMarkedObservation =
      (positiveMarkedFieldLaw R ρ hI h hh x).map criticalMarkedObservation := by
  rw [psc_observation_eq hI hh hx Q hselection,
    psc_observation_eq hI hh hx (positiveMarkedFieldLaw R ρ hI h hh x)
      (positiveMarkedFieldLaw_generation_spine_selection R ρ hI h hh hx)]

open scoped Classical in
/-- Positive marked increments satisfy the finite-horizon harmonic transform. -/
theorem positiveMarkedFieldLaw_walkTransform (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
    IsPositiveWalkTransform (tiltedStepLaw R ρ) h
      ((positiveMarkedFieldLaw R ρ hI h hh x).map (criticalMarkedIncrements x)) x := by
  let _ : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
  have hobs := psc_observation_eq hI hh hx _
    (positiveMarkedFieldLaw_generation_spine_selection R ρ hI h hh hx)
  rw [psc_increments_of_observation hI hh hx _
    ((ae_positiveMarkedRay R ρ hI h hh hx).mono fun _ hm => hm.1) hobs]
  refine ⟨pscIncrements_probability (pscMarkedData R ρ hI h hh) x, fun n g hg _ => ?_⟩
  exact psc_walk_transform (pscMarkedData R ρ hI h hh) (tscMarkedStepLaw_map_increment hI)
    hx n g hg

open scoped Classical in
/-- Positive marked increments satisfy the joint finite-history Doob transition. -/
theorem positiveMarkedFieldLaw_walkTransition (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) :
    IsPositiveWalkTransition (tiltedStepLaw R ρ) h
      ((positiveMarkedFieldLaw R ρ hI h hh x).map (criticalMarkedIncrements x)) x := by
  have hobs := psc_observation_eq hI hh hx _
    (positiveMarkedFieldLaw_generation_spine_selection R ρ hI h hh hx)
  rw [psc_increments_of_observation hI hh hx _
    ((ae_positiveMarkedRay R ρ hI h hh hx).mono fun _ hm => hm.1) hobs]
  let _ := pscIncrements_probability (pscMarkedData R ρ hI h hh) x
  refine ⟨pscIncrements_probability (pscMarkedData R ρ hI h hh) x, ?_,
    psc_walk_transition (pscMarkedData R ρ hI h hh) (tscMarkedStepLaw_map_increment hI) hx⟩
  simp [walkPositions_zero, Measure.map_const]

open scoped Classical in
/-- The positive transformed spine crosses almost surely: on noncrossing finite prefixes, positions
lie in `[0, L]`; the local bound on `h` dominates the density by `C / h x`, and the tilted
noncrossing event is null by `hCross`. -/
theorem ae_positiveMarkedFieldLaw_crossing (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂positiveMarkedFieldLaw R ρ hI h hh x,
      ∃ n : ℕ, L < criticalMarkedPosition x m n := by
  have hobs := psc_observation_eq hI hh hx _
    (positiveMarkedFieldLaw_generation_spine_selection R ρ hI h hh hx)
  exact psc_crossing_of_observation hI hh hCross hx hxL _
    ((ae_positiveMarkedRay R ρ hI h hh hx).mono fun _ hm => hm.1) hobs

open scoped Classical in
/-- Under crossing, the stopped positive spine address is a killed first upper exit. -/
theorem ae_positiveMarkedFieldLaw_upperExit (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂positiveMarkedFieldLaw R ρ hI h hh x,
      criticalUpperExit L x m.1
        (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) := by
  filter_upwards [ae_positiveMarkedRay R ρ hI h hh hx,
    ae_positiveMarkedFieldLaw_crossing R ρ hI h hh hCross hx hxL] with m hm hc
  obtain ⟨hray, hnonneg⟩ := hm
  obtain ⟨n, hn⟩ := hc
  let t := criticalUpperSpineTime L x m
  have hne : {k : ℕ | L < criticalMarkedPosition x m k}.Nonempty := ⟨n, hn⟩
  refine ⟨hray t, ?_, Nat.sInf_mem hne⟩
  intro k hk
  rw [length_criticalSpineAddress] at hk
  rw [take_criticalSpineAddress m.2 hk.le]
  refine ⟨hnonneg k, ?_⟩
  by_contra hlt
  exact Nat.notMem_of_lt_sInf (show k < t from hk) (not_le.mp hlt)

open scoped Classical in
/-- Joint law of positive finite marked prefixes and active litter/selected-child pairs. -/
theorem positiveMarkedFieldLaw_prefix_jointLaw (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (positiveMarkedFieldLaw R ρ hI h hh x).map (fun m =>
      ((fun i : Fin n => criticalMarkedIncrements x m i),
       (fun i : Fin n =>
         (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))) =
      ((positiveMarkedFieldLaw R ρ hI h hh x).map (fun m =>
        fun i : Fin n => criticalMarkedIncrements x m i)).bind (fun d =>
          (Measure.infinitePi fun i : Fin n =>
            selectedIncrementSiblingKernel R ρ hI (d i)).map (fun a => (d, a))) := by
  have hobs := psc_observation_eq hI hh hx _
    (positiveMarkedFieldLaw_generation_spine_selection R ρ hI h hh hx)
  exact psc_prefix_jointLaw hI hh hx n _ hobs
    ((ae_positiveMarkedRay R ρ hI h hh hx).mono fun _ hm => hm.1)

open scoped Classical in
/-- The positive stopped density uses the totalized inverse initial weight. It has mass one
under the hypotheses of `positiveMarkedFieldLaw_stopped_withDensity`, including crossing and
`0 ≤ x < L`, and separately when the root already exits with `0 ≤ x` and `0 < h x`. Harmonicity and
a nonnegative start alone do not suffice: a zero-increment walk from `0 < L` can have zero stopped
density. At `x < 0` the density is zero; at `0 ≤ x` and `h x ≤ 0`, the inverse is `⊤`. -/
@[expose]
def positiveStoppedDensity (ρ : ℝ) (h : ℝ → ℝ) (L x : ℝ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  (ENNReal.ofReal (positiveStartWeight ρ h x))⁻¹ *
    ∑' u : Address, if criticalUpperExit L x ω u then
      ENNReal.ofReal (positiveStartWeight ρ h (position x ω u)) else 0

open scoped Classical in
/-- The positive stopped density is the weighted integral of the overshoot point measure. -/
theorem positiveStoppedDensity_eq_lintegral (ρ : ℝ) (h : ℝ → ℝ) (L x : ℝ)
    (ω : ReproductionField) :
    positiveStoppedDensity ρ h L x ω =
      (ENNReal.ofReal (positiveStartWeight ρ h x))⁻¹ *
        ∫⁻ z, ENNReal.ofReal (positiveStartWeight ρ h (L + z))
          ∂highBarrierOvershootMeasure L x ω := by
  exact psc_stoppedDensity_eq_lintegral ρ h L x ω

open scoped Classical in
/-- The positive stopped density is measurable on the upper-line σ-field. -/
theorem measurable_positiveStoppedDensity (ρ : ℝ) {h : ℝ → ℝ} (hh : Measurable h)
    (L x : ℝ) :
    Measurable[criticalUpperLineMeasurableSpace L x] (positiveStoppedDensity ρ h L x) := by
  exact psc_measurable_stoppedDensity (ρ := ρ) hh L x

open scoped Classical in
/-- If `L < x`, `0 ≤ x`, and `0 < h x`, the stopped density at the root exit is one. -/
@[simp] theorem positiveStoppedDensity_of_root_exit (ρ : ℝ) {h : ℝ → ℝ} {L x : ℝ}
    (hx : 0 ≤ x) (hpos : 0 < h x) (hLx : L < x) (ω : ReproductionField) :
    positiveStoppedDensity ρ h L x ω = 1 := by
  exact psc_stoppedDensity_of_root_exit (ρ := ρ) hx hpos hLx ω

open scoped Classical in
/-- Under crossing, the positive law has the positive stopped upper-line density. This binary
API retains `0 ≤ x < L`; the root-exit case `L < x` is handled by the density lemma above. -/
theorem positiveMarkedFieldLaw_stopped_withDensity (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    criticalMarkedUpperLineMeasure (positiveMarkedFieldLaw R ρ hI h hh x) L x =
      (originalUpperLineMeasure R L x).withDensity (positiveStoppedDensity ρ h L x) := by
  have hobs := psc_observation_eq hI hh hx _
    (positiveMarkedFieldLaw_generation_spine_selection R ρ hI h hh hx)
  exact psc_stopped_density hI hh hCross hx hxL _
    ((ae_positiveMarkedRay R ρ hI h hh hx).mono fun _ hm => hm.1)
    (ae_positiveMarkedFieldLaw_crossing R ρ hI h hh hCross hx hxL) hobs

open scoped Classical in
/-- Under crossing, stopped positive spine selection uses killed first upper exits. -/
theorem positiveMarkedFieldLaw_stopped_spine_selection (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :
    positiveMarkedFieldLaw R ρ hI h hh x
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, (ENNReal.ofReal (positiveStartWeight ρ h x))⁻¹ *
        (if criticalUpperExit L x ω u then
          ENNReal.ofReal (positiveStartWeight ρ h (position x ω u)) else 0) ∂fieldLaw R := by
  have hobs := psc_observation_eq hI hh hx _
    (positiveMarkedFieldLaw_generation_spine_selection R ρ hI h hh hx)
  exact psc_stopped_selection hI hh hCross hx hxL _
    ((ae_positiveMarkedRay R ρ hI h hh hx).mono fun _ hm => hm.1)
    (ae_positiveMarkedFieldLaw_crossing R ρ hI h hh hCross hx hxL) hobs u A hA

open scoped Classical in
/-- Under crossing, the nonnegative stopped many-to-one identity holds on an upper-line event. -/
theorem positiveStopped_manyToOne (R : Measure Reproduction) [IsProbabilityMeasure R]
    (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω in A, ∑' u : Address, if criticalUpperExit L x ω u then
        F (criticalAddressPath x ω u) else 0 ∂fieldLaw R) =
      ∫⁻ m in {m | m.1 ∈ A}, ENNReal.ofReal (positiveStartWeight ρ h x) *
        (ENNReal.ofReal (positiveStartWeight ρ h
          (criticalMarkedPosition x m (criticalUpperSpineTime L x m))))⁻¹ *
        F (criticalAddressPath x m.1
          (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)))
        ∂positiveMarkedFieldLaw R ρ hI h hh x := by
  exact psc_manyToOne (ρ := ρ) hh.1 hh.2.2.1 hx hxL _ A hA F hF
    (ae_positiveMarkedFieldLaw_upperExit R ρ hI h hh hCross hx hxL)
    (fun B hB u => positiveMarkedFieldLaw_stopped_spine_selection R ρ hI h hh hCross hx hxL
      u B hB)

open scoped Classical in
/-- Under crossing, the nonnegative stopped many-to-one identity holds on the whole field. -/
theorem positiveStopped_manyToOne_univ (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, ∑' u : Address, if criticalUpperExit L x ω u then
        F (criticalAddressPath x ω u) else 0 ∂fieldLaw R) =
      ∫⁻ m, ENNReal.ofReal (positiveStartWeight ρ h x) *
        (ENNReal.ofReal (positiveStartWeight ρ h
          (criticalMarkedPosition x m (criticalUpperSpineTime L x m))))⁻¹ *
        F (criticalAddressPath x m.1
          (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)))
        ∂positiveMarkedFieldLaw R ρ hI h hh x := by
  simpa using positiveStopped_manyToOne R ρ hI h hh hCross hx hxL Set.univ
    MeasurableSet.univ F hF

open scoped Classical in
/-- Under crossing, positive off-spine sibling fields are independent original fields. -/
theorem positiveMarkedFieldLaw_offSpine_independence (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    (positiveMarkedFieldLaw R ρ hI h hh x).map (fun m =>
        (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      ((positiveMarkedFieldLaw R ρ hI h hh x).map (criticalStoppedSpineData L x)).bind
        (offSpineAttachLaw R) := by
  rw [positiveMarkedFieldLaw, dite_eq_left hx]
  exact (Classical.choose_spec (exists_positiveMarkedFieldLaw R ρ hI h hh hx)).2.2.2.2
    hCross L hxL

open scoped Classical in
/-- The positive conditional off-spine law remains valid after stopped projection. -/
theorem positiveMarkedFieldLaw_stoppedOffSpine_independence (R : Measure Reproduction)
    [IsProbabilityMeasure R] (ρ : ℝ) (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    (positiveMarkedFieldLaw R ρ hI h hh x).map (fun m =>
        (criticalStoppedSpineData L x m, criticalStoppedOffSpineFields L x m)) =
      ((positiveMarkedFieldLaw R ρ hI h hh x).map (criticalStoppedSpineData L x)).bind
        (stoppedOffSpineAttachLaw R L x) := by
  exact psc_stoppedProjection_of_offSpine _
    (positiveMarkedFieldLaw_offSpine_independence R ρ hI h hh hCross hx hxL)

end BGW.BranchingRandomWalk
