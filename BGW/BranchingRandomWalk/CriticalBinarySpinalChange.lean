/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/ module
public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import BGW.BranchingRandomWalk.CriticalBinaryField
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.CondDistrib
import BGW.BranchingRandomWalk.CriticalUndershoot
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMeasurable
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProduct
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxStopped
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxGeneration
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxWalk
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxExistence
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxSelection
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxExitSelection
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveWalk
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveExit
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveTransition
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveExistence
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxStoppedProofs
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxHarmonic
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxManyToOne
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxObservation
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMarkedPrefix
/-!
# Critical binary spinal changes of measure
Whole litters are tilted before child selection. Generation observations see only active
reproduction strictly below their depth. Upper-line observations hide exit litters.
The positive law uses the renewal Doob transform and its normalized exit weights.
Strict upper-barrier selection kills a marked path when any prefix reaches its barrier and
applies the normalized affine renewal weight.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical
namespace BGW.BranchingRandomWalk
open BGW BGW.Probability BGW.LocallyFinite
private local instance binarySpinalAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩
/-- A reproduction field together with one child direction at every spine depth. -/
abbrev CriticalMarkedField := ReproductionField × (ℕ → ℕ)
/-- A reproduction observation, with `Sum.inr ()` denoting an unobserved coordinate. -/
abbrev CriticalObservedReproduction := Reproduction ⊕ Unit
/-- Observe active reproduction below generation `n`; hide everything else. -/
@[expose] def criticalGenerationRestriction
    (n : ℕ) (ω : ReproductionField) : Address → CriticalObservedReproduction :=
  fun u => if Present (tree ω) u ∧ u.length < n then Sum.inl (restrictActive (ω u)) else Sum.inr ()
/-- The σ-field comapped from active reproduction observed strictly below generation `n`. -/
@[expose, instance_reducible]
def criticalGenerationMeasurableSpace (n : ℕ) : MeasurableSpace ReproductionField :=
  MeasurableSpace.comap (criticalGenerationRestriction n) inferInstance
/-- All active observed generations together with the full sequence of spine directions. -/
@[expose] def criticalMarkedObservation (m : CriticalMarkedField) :
    ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ) :=
  (fun n => criticalGenerationRestriction n m.1, m.2)
/-- The σ-field comapped from the complete marked observation. -/ @[expose, instance_reducible]
def criticalMarkedObservationMeasurableSpace : MeasurableSpace CriticalMarkedField :=
  MeasurableSpace.comap criticalMarkedObservation inferInstance
/-- First-upper-exit overshoots, counted with multiplicity. Atoms are positive, total mass may
  be infinite; for `L < 0`, this is `dirac (x-L)` if `L < x` and zero otherwise. -/
@[expose] def highBarrierOvershootMeasure (L x : ℝ) (ω : ReproductionField) : Measure ℝ :=
  Measure.sum fun n : ℕ => ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u),
      Measure.dirac (position x ω u - L)
/-- The total overshoot mass is the absorbed mass at the level. -/
theorem highBarrierOvershootMeasure_univ (L x : ℝ) (ω : ReproductionField) :
    highBarrierOvershootMeasure L x ω Set.univ = absorbedAtLevel L x ω := by
  classical
  simp [highBarrierOvershootMeasure, absorbedAtLevel, Measure.sum_apply, Measure.finsetSum_apply]
/-- Start weight `R(x) exp(ρx)`: zero below zero, positive otherwise, one at zero. -/
def criticalHighBarrierStartWeight (x : ℝ) : ℝ :=
  letI : IsProbabilityMeasure (tiltedStepLaw sharedShiftCriticalBinaryLaw
      (sharedShiftCriticalTilt 2)) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _
      exponentialIntensity_sharedShiftCriticalBinaryLaw_binarySpinal
  if 0 ≤ x then (stoppedRenewal (tiltedStepLaw sharedShiftCriticalBinaryLaw
      (sharedShiftCriticalTilt 2)) x).toReal * Real.exp (sharedShiftCriticalTilt 2 * x)
  else 0
/-- The explicit affine-exponential formula from [Kortchemski2013], at a nonnegative start. -/
theorem criticalHighBarrierStartWeight_eq {x : ℝ} (hx : 0 ≤ x) : criticalHighBarrierStartWeight x =
      (1 + (1 + sharedShiftCriticalRate 2) * x / 2) * Real.exp (sharedShiftCriticalTilt 2 * x) := by
  exact binarySpinal_criticalHighBarrierStartWeight_eq hx
/-- The start weight at zero is one. -/ @[simp]
theorem criticalHighBarrierStartWeight_zero : criticalHighBarrierStartWeight 0 = 1 := by
  simpa using criticalHighBarrierStartWeight_eq (le_refl 0)
/-- The start weight is strictly positive at every nonnegative start. -/
theorem criticalHighBarrierStartWeight_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < criticalHighBarrierStartWeight x := by exact binarySpinal_startWeight_pos hx
/-- The rooted address obtained by following the marked child directions. -/
@[expose] def criticalSpineAddress (spine : ℕ → ℕ) : ℕ → Address
  | 0 => []
  | n + 1 => criticalSpineAddress spine n ++ [spine n]
/-- The marked address at the next depth appends the next child direction. -/ @[simp]
theorem criticalSpineAddress_succ (spine : ℕ → ℕ) (n : ℕ) :
    criticalSpineAddress spine (n + 1) = criticalSpineAddress spine n ++ [spine n] := by rfl
/-- The marked address at depth `n` has length `n`. -/ @[simp]
theorem length_criticalSpineAddress (spine : ℕ → ℕ) (n : ℕ) :
    (criticalSpineAddress spine n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [criticalSpineAddress, ih]
/-- Taking a prefix of a marked address gives the marked address at that depth. -/
theorem take_criticalSpineAddress (spine : ℕ → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    (criticalSpineAddress spine n).take k = criticalSpineAddress spine k := by
  induction n generalizing k with
  | zero => simp_all [criticalSpineAddress]
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hkn with rfl | hk
      · simp
      · have htake := ih (k := k) (Nat.le_of_lt_succ hk)
        rw [criticalSpineAddress, List.take_append_of_le_length
          (by simpa using Nat.le_of_lt_succ hk), htake]
/-- The position along a marked spine, totalized at absent addresses. -/
@[expose] def criticalMarkedPosition (x : ℝ) (m : CriticalMarkedField) (n : ℕ) : ℝ :=
  position x m.1 (criticalSpineAddress m.2 n)
/-- The successive increments of positions along a marked spine. -/
@[expose] def criticalMarkedIncrements (x : ℝ) (m : CriticalMarkedField) (n : ℕ) : ℝ :=
  criticalMarkedPosition x m (n + 1) - criticalMarkedPosition x m n
/-- Every address on the marked direction ray is present in the tree. -/
@[expose] def criticalIsMarkedRay (m : CriticalMarkedField) : Prop :=
  ∀ n : ℕ, Present (tree m.1) (criticalSpineAddress m.2 n)
/-- The exponential tilt weight of one present vertex at generation `n`. -/
@[expose] def criticalTiltedVertexWeight (x : ℝ) (n : ℕ) (ω : ReproductionField)
    (u : Address) : ℝ≥0∞ :=
  if u.length = n ∧ Present (tree ω) u then
    ENNReal.ofReal (Real.exp (criticalBinaryTilt * (position x ω u - x)))
  else 0
/-- The positive-walk harmonic weight of a present vertex, killed on negative paths. -/
@[expose] def criticalPositiveVertexWeight (x : ℝ) (ω : ReproductionField) (u : Address) : ℝ :=
  if Present (tree ω) u ∧ SurvivesAt x ω u then criticalHighBarrierStartWeight (position x ω u)
  else 0
/-- A present first strict upper exit in the unkilled field. -/
@[expose] def criticalFirstUpperExit (L x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  Present (tree ω) u ∧ (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u
/-- A present first strict upper exit whose strict ancestors stay in `[0,L]`. -/
@[expose] def criticalUpperExit (L x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  Present (tree ω) u ∧ (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u
/-- The root is an upper exit exactly when it lies strictly above `L`. -/ @[simp]
theorem criticalUpperExit_root (L x : ℝ) (ω : ReproductionField) :
    criticalUpperExit L x ω [] ↔ L < x := by simp [criticalUpperExit]
/-- The first upper-exit time of a marked spine; `sInf` returns zero when the hit set is empty. -/
@[expose] def criticalUpperSpineTime (L x : ℝ) (m : CriticalMarkedField) : ℕ :=
  sInf {n : ℕ | L < criticalMarkedPosition x m n}
/-- The first upper-exit time is measurable on the marked-field product σ-field. -/
theorem measurable_criticalUpperSpineTime (L x : ℝ) : Measurable (criticalUpperSpineTime L x) := by
  have hs := binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  exact measurable_binarySpinal_nat_sInf _ fun n => by
    simpa only [criticalMarkedPosition, binarySpinal_criticalMarkedPosition, hs] using
      (measurableSet_lt measurable_const (binarySpinal_measurable_markedPosition x n))
/-- The empty reproduction field used at inactive off-spine indices. -/
def criticalEmptyField : ReproductionField := fun _ => (0, fun _ => 0)
/-- The descendant field below an address, obtained by a left fold of `subfield`. -/
@[expose] def criticalDescendantField (ω : ReproductionField) (v : Address) : ReproductionField :=
  v.foldl (fun descendant j => subfield descendant j) ω
/-- Descendant extraction at the root returns the original field. -/ @[simp]
theorem criticalDescendantField_nil (ω : ReproductionField) :
    criticalDescendantField ω [] = ω := by rfl
/-- Descendant extraction first enters the head child and then processes the tail. -/ @[simp]
theorem criticalDescendantField_cons (ω : ReproductionField) (j : ℕ) (v : Address) :
    criticalDescendantField ω (j :: v) = criticalDescendantField (subfield ω j) v := by rfl
/-- A descendant field coordinate is the original coordinate at the appended address. -/
theorem criticalDescendantField_apply (ω : ReproductionField) (v u : Address) :
    criticalDescendantField ω v u = ω (v ++ u) :=
  binarySpinal_criticalDescendantField_apply ω v u
/-- The exit time, masked spine directions, and active reproduction at strict spine ancestors. -/
abbrev CriticalStoppedSpineData := ℕ × (ℕ → ℕ) × (ℕ → CriticalObservedReproduction)
/-- Stopped directions and reproduction are masked from the exit onward; no hit masks all data. -/
@[expose] def criticalStoppedSpineData (L x : ℝ) (m : CriticalMarkedField) :
    CriticalStoppedSpineData :=
  (criticalUpperSpineTime L x m, fun k => if k < criticalUpperSpineTime L x m then m.2 k else 0,
    fun k => if k < criticalUpperSpineTime L x m then
      Sum.inl (restrictActive (m.1 (criticalSpineAddress m.2 k)))
    else Sum.inr ())
/-- An index `(k,j)` is active precisely when child `j` is an off-spine sibling before the exit. -/
@[expose] def criticalOffSpineSibling (d : CriticalStoppedSpineData) (kj : ℕ × ℕ) : Prop :=
  kj.1 < d.1 ∧ 1 ≤ kj.2 ∧ kj.2 ≠ d.2.1 kj.1 ∧ match d.2.2 kj.1 with
    | Sum.inl r => kj.2 ≤ r.1
    | Sum.inr () => False
/-- Reconstructed spine position, held constant once masked stopped data begins after a hit. -/
@[expose] def criticalStoppedSpinePosition (x : ℝ) (d : CriticalStoppedSpineData) : ℕ → ℝ
  | 0 => x
  | k + 1 => criticalStoppedSpinePosition x d k + match d.2.2 k with
      | Sum.inl r => r.2 (d.2.1 k - 1)
      | Sum.inr () => 0
/-- Reconstructed sibling position at active indices; other indices are junk values. -/
@[expose] def criticalStoppedSiblingPosition (x : ℝ) (d : CriticalStoppedSpineData)
    (kj : ℕ × ℕ) : ℝ :=
  criticalStoppedSpinePosition x d kj.1 + match d.2.2 kj.1 with
    | Sum.inl r => r.2 (kj.2 - 1)
    | Sum.inr () => 0
/-- The descendant fields at active off-spine siblings and the empty field elsewhere. -/
@[expose] def criticalOffSpineFields (L x : ℝ) (m : CriticalMarkedField) :
    (ℕ × ℕ) → ReproductionField :=
  fun kj => if criticalOffSpineSibling (criticalStoppedSpineData L x m) kj then
    criticalDescendantField m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2])
  else criticalEmptyField
/-- Independent original fields at active sibling indices and a Dirac empty field elsewhere. -/
@[expose] def criticalOffSpineProductLaw (d : CriticalStoppedSpineData) :
    Measure ((ℕ × ℕ) → ReproductionField) :=
  Measure.infinitePi fun kj => if criticalOffSpineSibling d kj then
    fieldLaw sharedShiftCriticalBinaryLaw else Measure.dirac criticalEmptyField
/-- Attach independent off-spine fields to fixed stopped spine data. -/
@[expose] def criticalOffSpineAttachLaw (d : CriticalStoppedSpineData) :
    Measure (CriticalStoppedSpineData × ((ℕ × ℕ) → ReproductionField)) :=
  (criticalOffSpineProductLaw d).map (fun fields => (d, fields))
/-- Stopped spine-data extraction is measurable. -/
theorem measurable_criticalStoppedSpineData (L x : ℝ) :
    Measurable (criticalStoppedSpineData L x) := by
  have ht : Measurable (criticalUpperSpineTime L x) := measurable_criticalUpperSpineTime L x
  refine ht.prodMk (Measurable.prodMk ?_ ?_)
  · apply Measurable.of_eval
    intro k; exact Measurable.ite (measurableSet_lt measurable_const ht)
      ((measurable_pi_apply k).comp measurable_snd) measurable_const
  · apply Measurable.of_eval
    intro k; exact Measurable.ite (measurableSet_lt measurable_const ht)
      (measurable_inl.comp (show Measurable (fun m : CriticalMarkedField =>
        restrictActive (m.1 (criticalSpineAddress m.2 k))) by
          have hs := binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
          simpa only [hs] using binarySpinal_measurable_restrictActive_spine k))
      measurable_const
/-- Off-spine descendant-field extraction is measurable. -/
theorem measurable_criticalOffSpineFields (L x : ℝ) : Measurable (criticalOffSpineFields L x) := by
  have hs := binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have heq : criticalOffSpineFields L x = binarySpinal_criticalOffSpineFields L x := by
    unfold criticalOffSpineFields binarySpinal_criticalOffSpineFields criticalStoppedSpineData
      binarySpinal_criticalStoppedSpineData criticalUpperSpineTime binarySpinal_criticalUpperSpineTime
      criticalMarkedPosition binarySpinal_criticalMarkedPosition
    rw [funext fun spine => funext (hs spine),
      show criticalOffSpineSibling = binarySpinal_criticalOffSpineSibling from rfl,
      show criticalDescendantField = binarySpinal_criticalDescendantField from rfl,
      show criticalEmptyField = binarySpinal_criticalEmptyField from rfl]
  rw [heq]; exact binarySpinal_measurable_criticalOffSpineFields L x
/-- Every conditional off-spine product law is a probability measure. -/
instance criticalOffSpineProductLaw_probability (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (criticalOffSpineProductLaw d) := by
  classical
  unfold criticalOffSpineProductLaw
  infer_instance
/-- The off-spine attach law is measurable in the stopped spine data. -/
theorem measurable_criticalOffSpineAttachLaw : Measurable criticalOffSpineAttachLaw :=
  binarySpinal_measurable_criticalOffSpineAttachLaw
/-- Every off-spine attach law is a probability measure. -/
instance criticalOffSpineAttachLaw_probability (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (criticalOffSpineAttachLaw d) := by
  unfold criticalOffSpineAttachLaw
  infer_instance
/-- The generation σ-field is contained in the coordinate σ-field. -/
theorem criticalGenerationMeasurableSpace_le (n : ℕ) : criticalGenerationMeasurableSpace n ≤
      (inferInstance : MeasurableSpace ReproductionField) :=
  (binarySpinal_measurable_criticalGenerationRestriction n).comap_le
/-- The field marginal of a marked law, trimmed to one generation σ-field. -/
def criticalMarkedGenerationMeasure (Q : Measure CriticalMarkedField) (n : ℕ) :
    @Measure ReproductionField (criticalGenerationMeasurableSpace n) :=
  (Q.map Prod.fst).trim (criticalGenerationMeasurableSpace_le n)
/-- The original field law, trimmed to one generation σ-field. -/
def criticalOriginalGenerationMeasure (n : ℕ) :
    @Measure ReproductionField (criticalGenerationMeasurableSpace n) :=
  (fieldLaw sharedShiftCriticalBinaryLaw).trim (criticalGenerationMeasurableSpace_le n)
/-- The tilted generation density is a finitely supported sum of exponential weights. -/
@[expose] def criticalTiltedGenerationDensity (x : ℝ) (n : ℕ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, criticalTiltedVertexWeight x n ω u
/-- Inverse-start-weight generation density, killed on negative paths and at negative starts. -/
@[expose] def criticalPositiveGenerationDensity (x : ℝ) (n : ℕ) (ω : ReproductionField) : ℝ≥0∞ :=
  (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ * ∑' u : Address, if u.length = n then
      ENNReal.ofReal (criticalPositiveVertexWeight x ω u) else 0
/-- The tilted generation density is measurable on its generation σ-field. -/
theorem measurable_criticalTiltedGenerationDensity (x : ℝ) (n : ℕ) :
    Measurable[criticalGenerationMeasurableSpace n] (criticalTiltedGenerationDensity x n) :=
  binarySpinal_measurable_criticalTiltedGenerationDensity x n
/-- The positive generation density is measurable on its generation σ-field. -/
theorem measurable_criticalPositiveGenerationDensity (x : ℝ) (n : ℕ) :
    Measurable[criticalGenerationMeasurableSpace n] (criticalPositiveGenerationDensity x n) :=
  binarySpinal_measurable_criticalPositiveGenerationDensity x n
/-- The complete marked observation is measurable. -/
theorem measurable_criticalMarkedObservation : Measurable criticalMarkedObservation := by
  exact (Measurable.of_eval fun n => (binarySpinal_measurable_criticalGenerationRestriction n).comp
    measurable_fst).prodMk measurable_snd
/-- Chosen tilted law with the stated generation, crossing, and off-spine interfaces. -/
theorem exists_criticalMarkedTiltedFieldLaw (x : ℝ) :
    ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧ (∀ᵐ m ∂Q, criticalIsMarkedRay m) ∧
      (∀ n : ℕ, criticalMarkedGenerationMeasure Q n =
        (criticalOriginalGenerationMeasure n).withDensity (criticalTiltedGenerationDensity x n)) ∧
      (∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
        MeasurableSet[criticalGenerationMeasurableSpace n] A →
        Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
          ∫⁻ ω in A, criticalTiltedVertexWeight x n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw) ∧
      (∀ L : ℝ, x ≤ L → ∀ᵐ m ∂Q, ∃ n : ℕ, L < criticalMarkedPosition x m n) ∧ ∀ L : ℝ, x ≤ L →
        Q.map (fun m => (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
          (Q.map (criticalStoppedSpineData L x)).bind criticalOffSpineAttachLaw := by
  have ha := binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hd L : criticalStoppedSpineData L x = binarySpinal_criticalStoppedSpineData L x := by
    unfold criticalStoppedSpineData binarySpinal_criticalStoppedSpineData criticalUpperSpineTime
      binarySpinal_criticalUpperSpineTime criticalMarkedPosition binarySpinal_criticalMarkedPosition
    rw [funext fun spine => funext (ha spine)]
  have hf L : criticalOffSpineFields L x = binarySpinal_criticalOffSpineFields L x := by
    unfold criticalOffSpineFields binarySpinal_criticalOffSpineFields
    rw [hd L, funext fun spine => funext (ha spine),
      show criticalOffSpineSibling = binarySpinal_criticalOffSpineSibling from rfl,
      show criticalDescendantField = binarySpinal_criticalDescendantField from rfl,
      show criticalEmptyField = binarySpinal_criticalEmptyField from rfl]
  obtain ⟨Q, hp, hr, hg, hs, hc, hoff⟩ := binarySpinal_exists_tilted_marked x
  refine ⟨Q, hp, ?_, hg, ?_, ?_, ?_⟩
  · simpa only [criticalIsMarkedRay, ha] using hr
  · intro n u A hA
    simpa only [ha, criticalTiltedVertexWeight, binarySpinal_criticalTiltedVertexWeight,
      criticalBinaryTilt, binarySpinal_criticalBinaryTilt] using hs n u A hA
  · simpa only [criticalMarkedPosition, binarySpinal_criticalMarkedPosition, ha] using hc
  · intro L hL
    rw [hd L, hf L, show criticalOffSpineAttachLaw = binarySpinal_criticalOffSpineAttachLaw from rfl]
    exact hoff L hL
/-- The marked tilted field law chosen by its complete raw-field existence interface. -/
def criticalMarkedTiltedFieldLaw (x : ℝ) : Measure CriticalMarkedField :=
  Classical.choose (exists_criticalMarkedTiltedFieldLaw x)
/-- The marked tilted field law is a probability measure. -/
theorem criticalMarkedTiltedFieldLaw_probability (x : ℝ) :
    IsProbabilityMeasure (criticalMarkedTiltedFieldLaw x) :=
  (Classical.choose_spec (exists_criticalMarkedTiltedFieldLaw x)).1
/-- The distinguished addresses form a present ray almost surely under the tilted law. -/
theorem ae_criticalIsMarkedRay_tilted (x : ℝ) :
    ∀ᵐ m ∂criticalMarkedTiltedFieldLaw x, criticalIsMarkedRay m :=
  (Classical.choose_spec (exists_criticalMarkedTiltedFieldLaw x)).2.1
/-- The tilted marked law has the exponential density on every generation σ-field. -/
theorem criticalMarkedTiltedFieldLaw_generation_withDensity (x : ℝ) (n : ℕ) :
    criticalMarkedGenerationMeasure (criticalMarkedTiltedFieldLaw x) n =
      (criticalOriginalGenerationMeasure n).withDensity (criticalTiltedGenerationDensity x n) :=
  (Classical.choose_spec (exists_criticalMarkedTiltedFieldLaw x)).2.2.1 n
/-- Generation spine selection has the one-vertex exponential weight. -/
theorem criticalMarkedTiltedFieldLaw_generation_spine_selection
    (x : ℝ) (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    criticalMarkedTiltedFieldLaw x {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, criticalTiltedVertexWeight x n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw :=
  (Classical.choose_spec (exists_criticalMarkedTiltedFieldLaw x)).2.2.2.1 n u A hA
/-- Tilted crossing a.s.; `x ≤ L` is the stopping-domain guard, unused by its supplier. -/
theorem ae_criticalMarkedTiltedFieldLaw_crossing {x L : ℝ} (hxL : x ≤ L) :
    ∀ᵐ m ∂criticalMarkedTiltedFieldLaw x, ∃ n : ℕ, L < criticalMarkedPosition x m n :=
  (Classical.choose_spec (exists_criticalMarkedTiltedFieldLaw x)).2.2.2.2.1 L hxL
/-- The stopped tilted spine address is almost surely a first strict upper exit. -/
theorem ae_criticalMarkedTiltedFieldLaw_firstUpperExit {L x : ℝ} (hxL : x ≤ L) :
    ∀ᵐ m ∂criticalMarkedTiltedFieldLaw x, criticalFirstUpperExit L x m.1
        (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) := by
  filter_upwards [ae_criticalIsMarkedRay_tilted x,
    ae_criticalMarkedTiltedFieldLaw_crossing hxL] with m hray ⟨n, hn⟩
  let t := criticalUpperSpineTime L x m
  have hne : {k : ℕ | L < criticalMarkedPosition x m k}.Nonempty := ⟨n, hn⟩
  refine ⟨hray t, ?_, Nat.sInf_mem hne⟩; intro k hk; rw [length_criticalSpineAddress] at hk
  rw [take_criticalSpineAddress m.2 hk.le]
  by_contra hlt
  exact Nat.notMem_of_lt_sInf (show k < t from hk) (not_le.mp hlt)
/-- There is a marked positive probability law with the stated generation, crossing, and
  conditional off-spine interfaces. -/
theorem exists_criticalPositiveMarkedFieldLaw {x : ℝ} (hx : 0 ≤ x) :
    ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
      (∀ᵐ m ∂Q, criticalIsMarkedRay m ∧ ∀ n : ℕ, 0 ≤ criticalMarkedPosition x m n) ∧
      (∀ n : ℕ, criticalMarkedGenerationMeasure Q n =
        (criticalOriginalGenerationMeasure n).withDensity (criticalPositiveGenerationDensity x n)) ∧
      (∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
        MeasurableSet[criticalGenerationMeasurableSpace n] A →
        Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∫⁻ ω in A,
            (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ * (if u.length = n then
                ENNReal.ofReal (criticalPositiveVertexWeight x ω u) else 0)
            ∂fieldLaw sharedShiftCriticalBinaryLaw) ∧
      (∀ L : ℝ, x < L → ∀ᵐ m ∂Q, ∃ n : ℕ, L < criticalMarkedPosition x m n) ∧ ∀ L : ℝ, x < L →
        Q.map (fun m => (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
          (Q.map (criticalStoppedSpineData L x)).bind criticalOffSpineAttachLaw := by
  have ha := binarySpinal_spineAddress_eq_of_recursion criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  refine ⟨binarySpinalPositiveAssembledLaw x, binarySpinalPositiveAssembledLaw_probability x, ?_,
    binarySpinal_positive_generation_density hx, ?_, ?_, ?_⟩
  · simpa only [criticalIsMarkedRay, criticalMarkedPosition, ha] using
      ae_binarySpinalPositiveAssembledLaw_ray hx
  · intro n u A hA
    simpa only [ha, criticalHighBarrierStartWeight, binarySpinal_criticalHighBarrierStartWeight,
      criticalPositiveVertexWeight, binarySpinal_criticalPositiveVertexWeight] using
      binarySpinal_positive_generation_selection hx n u A hA
  · intro L hL
    simpa only [criticalMarkedPosition, ha] using ae_binarySpinalPositiveAssembledLaw_crossing hx hL
  · intro L _
    have he : criticalSpineAddress = binarySpinal_criticalSpineAddress :=
      funext fun spine => funext (binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress
        (fun _ => rfl) (fun _ _ => rfl) spine)
    have hd : criticalStoppedSpineData L x = binarySpinal_criticalStoppedSpineData L x := by
      unfold criticalStoppedSpineData binarySpinal_criticalStoppedSpineData criticalUpperSpineTime
        binarySpinal_criticalUpperSpineTime criticalMarkedPosition binarySpinal_criticalMarkedPosition
      rw [he]
    have hf : criticalOffSpineFields L x = binarySpinal_criticalOffSpineFields L x := by
      unfold criticalOffSpineFields binarySpinal_criticalOffSpineFields
      rw [hd, he, show criticalOffSpineSibling = binarySpinal_criticalOffSpineSibling from rfl,
        show criticalDescendantField = binarySpinal_criticalDescendantField from rfl,
        show criticalEmptyField = binarySpinal_criticalEmptyField from rfl]
    rw [hd, hf, show criticalOffSpineAttachLaw = binarySpinal_criticalOffSpineAttachLaw from rfl]
    exact binarySpinalPositiveAssembledLaw_offSpine_attach L x
/-- The marked positive field law chosen for a nonnegative start, totalized to zero for `x < 0`. -/
def criticalPositiveMarkedFieldLaw (x : ℝ) : Measure CriticalMarkedField :=
  if hx : 0 ≤ x then Classical.choose (exists_criticalPositiveMarkedFieldLaw hx) else 0
/-- The marked positive field law is a probability measure for a nonnegative start. -/
theorem criticalPositiveMarkedFieldLaw_probability {x : ℝ} (hx : 0 ≤ x) :
    IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) := by
  simp only [criticalPositiveMarkedFieldLaw, hx, dite_eq_left]
  exact (Classical.choose_spec (exists_criticalPositiveMarkedFieldLaw hx)).1
/-- Under the positive law, the marked ray is present and nonnegative almost surely. -/
theorem ae_criticalPositiveMarkedRay {x : ℝ} (hx : 0 ≤ x) : ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x,
      criticalIsMarkedRay m ∧ ∀ n : ℕ, 0 ≤ criticalMarkedPosition x m n := by
  simp only [criticalPositiveMarkedFieldLaw, hx, dite_eq_left]
  exact (Classical.choose_spec (exists_criticalPositiveMarkedFieldLaw hx)).2.1
/-- The positive marked law has the positive-walk density on every generation σ-field. -/
theorem criticalPositiveMarkedFieldLaw_generation_withDensity {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    criticalMarkedGenerationMeasure (criticalPositiveMarkedFieldLaw x) n =
      (criticalOriginalGenerationMeasure n).withDensity
        (criticalPositiveGenerationDensity x n) := by
  simp only [criticalPositiveMarkedFieldLaw, hx, dite_eq_left]
  exact (Classical.choose_spec (exists_criticalPositiveMarkedFieldLaw hx)).2.2.1 n
/-- Generation spine selection has the one-vertex positive-walk weight. -/
theorem criticalPositiveMarkedFieldLaw_generation_spine_selection {x : ℝ}
    (hx : 0 ≤ x) (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    criticalPositiveMarkedFieldLaw x {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∫⁻ ω in A,
        (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ * (if u.length = n then
            ENNReal.ofReal (criticalPositiveVertexWeight x ω u) else 0)
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  simp only [criticalPositiveMarkedFieldLaw, hx, dite_eq_left]
  exact (Classical.choose_spec (exists_criticalPositiveMarkedFieldLaw hx)).2.2.2.1 n u A hA
/-- The positive marked spine crosses every level above its start almost surely. -/
theorem ae_criticalPositiveMarkedFieldLaw_crossing {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x, ∃ n : ℕ, L < criticalMarkedPosition x m n := by
  simp only [criticalPositiveMarkedFieldLaw, hx, dite_eq_left]
  exact (Classical.choose_spec (exists_criticalPositiveMarkedFieldLaw hx)).2.2.2.2.1 L hxL
/-- The stopped positive spine address is almost surely a killed first upper exit. -/
theorem ae_criticalPositiveMarkedFieldLaw_upperExit {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x, criticalUpperExit L x m.1
        (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) := by
  filter_upwards [ae_criticalPositiveMarkedRay hx,
    ae_criticalPositiveMarkedFieldLaw_crossing hx hxL] with m ⟨hray, hnonneg⟩ ⟨n, hn⟩
  let t := criticalUpperSpineTime L x m
  have hne : {k : ℕ | L < criticalMarkedPosition x m k}.Nonempty := ⟨n, hn⟩
  refine ⟨hray t, ?_, Nat.sInf_mem hne⟩; intro k hk; rw [length_criticalSpineAddress] at hk
  rw [take_criticalSpineAddress m.2 hk.le]; refine ⟨hnonneg k, ?_⟩
  by_contra hlt
  exact Nat.notMem_of_lt_sInf (show k < t from hk) (not_le.mp hlt)
/-- The spine-selection identity determines the tilted law on the marked observation σ-field.
The ray and generation-density hypotheses are not needed. -/
theorem criticalMarkedTiltedFieldLaw_map_observation_eq
    (x : ℝ) (Q : Measure CriticalMarkedField) [IsProbabilityMeasure Q]
    (hselection : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, criticalTiltedVertexWeight x n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw) :
    Q.map criticalMarkedObservation =
      (criticalMarkedTiltedFieldLaw x).map criticalMarkedObservation := by
  let hRprob : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw x) :=
    criticalMarkedTiltedFieldLaw_probability x
  have haddress := binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  exact @binarySpinalObservationWithSpine_law_eq_of_spineAddress Q
    (criticalMarkedTiltedFieldLaw x) inferInstance hRprob criticalSpineAddress haddress
    (fun n ω u => criticalTiltedVertexWeight x n ω u) hselection
    (fun n u A hA => criticalMarkedTiltedFieldLaw_generation_spine_selection x n u A hA)
/-- The spine-selection identity determines the positive law on the marked observation
σ-field. The ray and generation-density hypotheses are not needed. -/
theorem criticalPositiveMarkedFieldLaw_map_observation_eq {x : ℝ}
    (hx : 0 ≤ x) (Q : Measure CriticalMarkedField) [IsProbabilityMeasure Q]
    (hselection : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∫⁻ ω in A,
          (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ * (if u.length = n then
              ENNReal.ofReal (criticalPositiveVertexWeight x ω u) else 0)
          ∂fieldLaw sharedShiftCriticalBinaryLaw) :
    Q.map criticalMarkedObservation =
      (criticalPositiveMarkedFieldLaw x).map criticalMarkedObservation := by
  let hRprob : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
    criticalPositiveMarkedFieldLaw_probability hx
  have haddress := binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  let W : ℕ → ReproductionField → Address → ℝ≥0∞ := fun n ω u =>
    (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ *
      (if u.length = n then ENNReal.ofReal (criticalPositiveVertexWeight x ω u) else 0)
  exact @binarySpinalObservationWithSpine_law_eq_of_spineAddress Q
    (criticalPositiveMarkedFieldLaw x) inferInstance hRprob criticalSpineAddress haddress W
    hselection
    (fun n u A hA => criticalPositiveMarkedFieldLaw_generation_spine_selection hx n u A hA)
/-- The stopped renewal function of the critical-binary tilted walk. -/
def criticalPositiveWalkWeight (y : ℝ) : ℝ :=
  letI : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  (stoppedRenewal criticalBinaryStepLaw y).toReal
/-- The killed Doob increment kernel with density `1_{y+z≥0} R(y+z)/R(y)`, zero for `y < 0`. -/
def criticalPositiveWalkKernel (y : ℝ) : Measure ℝ :=
  letI : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  if 0 ≤ y then criticalBinaryStepLaw.withDensity fun z => ENNReal.ofReal
      (if 0 ≤ y + z then criticalPositiveWalkWeight (y + z) / criticalPositiveWalkWeight y else 0)
  else 0
private theorem binarySpinal_positiveWalkKernel_zero_density :
    criticalPositiveWalkKernel 0 = criticalBinaryStepLaw.withDensity (fun z =>
      if 0 ≤ z then ENNReal.ofReal (criticalPositiveWalkWeight z /
        criticalPositiveWalkWeight 0) else 0) := by
  simp only [criticalPositiveWalkKernel, le_refl, ite_true, zero_add]
  apply withDensity_congr_ae
  exact Filter.Eventually.of_forall fun z => by by_cases hz : 0 ≤ z <;> simp [hz]
/-- The positive-walk increment kernel is measurable in its current position. -/
theorem measurable_criticalPositiveWalkKernel : Measurable criticalPositiveWalkKernel :=
  binarySpinal_measurable_criticalPositiveWalkKernel
/-- The positive-walk increment kernel is normalized at every nonnegative position. -/
theorem criticalPositiveWalkKernel_probability {y : ℝ} (hy : 0 ≤ y) :
    IsProbabilityMeasure (criticalPositiveWalkKernel y) :=
  binarySpinalHarmonicKernel_probability hy
/-- The finite-horizon harmonic transform characterization of the positive-walk increments. -/
@[expose] def IsCriticalPositiveWalkTransform (Q : Measure (ℕ → ℝ)) (x : ℝ) : Prop :=
  IsProbabilityMeasure Q ∧ ∀ n : ℕ, ∀ g : (Fin (n + 1) → ℝ) → ℝ, Measurable g →
      (∃ C : ℝ, ∀ y, |g y| ≤ C) → ∫ ξ, g (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂Q = (∫ ξ,
          (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then
            criticalPositiveWalkWeight (walkPositions x ξ n) else 0) *
            g (fun i : Fin (n + 1) => walkPositions x ξ i.val)
          ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) / criticalPositiveWalkWeight x
/-- The joint finite-history transition, translating each Doob increment by the current position. -/
@[expose] def IsCriticalPositiveWalkTransition (Q : Measure (ℕ → ℝ)) (x : ℝ) : Prop :=
  IsProbabilityMeasure Q ∧ Q.map (fun ξ => walkPositions x ξ 0) = Measure.dirac x ∧ ∀ n : ℕ,
      Q.map (fun ξ => (fun i : Fin (n + 1) => walkPositions x ξ i.val, walkPositions x ξ (n + 1))) =
        (Q.map (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.val)).bind fun V =>
          (criticalPositiveWalkKernel (V (Fin.last n))).map (fun z => (V, V (Fin.last n) + z))
/-- A positive-walk increment law exists for every nonnegative start. -/
theorem exists_criticalPositiveWalkTransform {x : ℝ} (hx : 0 ≤ x) :
    ∃ Q : Measure (ℕ → ℝ), IsCriticalPositiveWalkTransform Q x := by
  refine ⟨binarySpinalPositiveIncrements x, binarySpinalPositiveIncrements_probability x, ?_⟩
  intro n g hg hbounded; exact binarySpinal_positive_walk_transform hx n g hg
/-- The tilted marked positions are the walk driven by iid critical-binary tilted increments. -/
theorem criticalMarkedTiltedFieldLaw_map_markedPosition (x : ℝ) :
    letI : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
    (criticalMarkedTiltedFieldLaw x).map (fun m n => criticalMarkedPosition x m n) =
      (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw).map (walkPositions x) := by
  let _ := criticalMarkedTiltedFieldLaw_probability x
  have ha := binarySpinal_spineAddress_eq_of_recursion criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  simpa only [criticalMarkedPosition, ha, criticalBinaryStepLaw, binarySpinal_criticalBinaryStepLaw]
    using binarySpinal_tilted_positions_of_selection x _
    (by simpa only [criticalIsMarkedRay, ha] using ae_criticalIsMarkedRay_tilted x)
    (fun n u A hA => by
      simpa only [ha, criticalTiltedVertexWeight, binarySpinal_criticalTiltedVertexWeight,
        criticalBinaryTilt, binarySpinal_criticalBinaryTilt] using
        criticalMarkedTiltedFieldLaw_generation_spine_selection x n u A hA)
/-- The positive marked increments satisfy the finite-horizon harmonic transform. -/
theorem criticalPositiveMarkedFieldLaw_walkTransform {x : ℝ} (hx : 0 ≤ x) :
    IsCriticalPositiveWalkTransform
      ((criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x)) x := by
  let _ := criticalPositiveMarkedFieldLaw_probability hx
  have ha := binarySpinal_spineAddress_eq_of_recursion criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hobs := binarySpinal_positive_observation_of_selection hx _ criticalSpineAddress ha
    (criticalPositiveMarkedFieldLaw_generation_spine_selection hx) rfl rfl
  rw [binarySpinal_positive_increments_of_observation hx _ criticalSpineAddress ha
    ((ae_criticalPositiveMarkedRay hx).mono fun _ hm => hm.1) hobs (criticalMarkedIncrements x) rfl]
  refine ⟨binarySpinalPositiveIncrements_probability x, ?_⟩; intro n g hg hbounded
  exact binarySpinal_positive_walk_transform hx n g hg
/-- The positive marked increments satisfy the joint finite-history Doob transition. -/
theorem criticalPositiveMarkedFieldLaw_walkTransition {x : ℝ} (hx : 0 ≤ x) :
    IsCriticalPositiveWalkTransition
      ((criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x)) x := by
  let _ := criticalPositiveMarkedFieldLaw_probability hx
  have ha := binarySpinal_spineAddress_eq_of_recursion criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hobs := binarySpinal_positive_observation_of_selection hx _ criticalSpineAddress ha
    (criticalPositiveMarkedFieldLaw_generation_spine_selection hx) rfl rfl
  rw [binarySpinal_positive_increments_of_observation hx _ criticalSpineAddress ha
    ((ae_criticalPositiveMarkedRay hx).mono fun _ hm => hm.1) hobs (criticalMarkedIncrements x) rfl]
  refine ⟨binarySpinalPositiveIncrements_probability x, ?_, binarySpinal_positive_walk_transition hx⟩
  let _ := binarySpinalPositiveIncrements_probability x; simp [walkPositions_zero, Measure.map_const]
/-- The first selected displacement under the zero-start tilted marked law.
This is a totalized read: an invalid selected child is handled by `criticalMarkedPosition`.
The almost-sure ray property `ae_criticalIsMarkedRay_tilted` fences that case under this law. -/
@[expose] def criticalRootMarkedDisplacement (m : CriticalMarkedField) : ℝ :=
  criticalMarkedPosition 0 m 1
/-- The root litter and selected child under the tilted marked law.
The map is total on arbitrary fields: `restrictActive` preserves the root count and active
displacements, zeroing inactive coordinates, while the second component is the raw one-based
selected-child direction.  `ae_criticalIsMarkedRay_tilted` makes the selected child and root
address valid almost surely under this law. -/
@[expose] def criticalRootLitterMark (m : CriticalMarkedField) : Reproduction × ℕ :=
  (restrictActive (m.1 []), m.2 0)
/-- The one-step tilted marked displacement has the full binary step law.
The totalized root read is interpreted using the tilted law's almost-sure marked-ray property. -/
theorem criticalMarkedTiltedFieldLaw_rootMarkedDisplacement :
    (criticalMarkedTiltedFieldLaw 0).map criticalRootMarkedDisplacement = criticalBinaryStepLaw := by
  have hs := markedPrefix_addr_eq criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  apply markedPrefix_rootMarkedDisplacement (Q := criticalMarkedTiltedFieldLaw 0)
  · simpa only [markedPrefix_markedPosition, criticalMarkedPosition, hs] using
      criticalMarkedTiltedFieldLaw_map_markedPosition 0
  · exact Measurable.of_eval fun n => by
      simpa only [markedPrefix_markedPosition, criticalMarkedPosition, hs] using
        markedPrefix_measurable_markedPosition 0 n
/-- The fixed total Markov `condDistrib` representative for the root litter and selected child,
conditioned on the first selected displacement under the zero-start tilted marked law.
The representative is defined and Markov everywhere; its conditional interpretation is determined
only `criticalBinaryStepLaw`-almost everywhere. -/
@[expose] def criticalSelectedIncrementSiblingKernel : Kernel ℝ (Reproduction × ℕ) :=
  letI : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  ProbabilityTheory.condDistrib criticalRootLitterMark criticalRootMarkedDisplacement
    (criticalMarkedTiltedFieldLaw 0)
/-- The tilted one-step joint law factors through the full step-law marginal and mark kernel. -/
theorem criticalSelectedIncrementSiblingKernel_jointLaw :
    (criticalMarkedTiltedFieldLaw 0).map (fun m =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
    criticalBinaryStepLaw.bind (fun z =>
      (criticalSelectedIncrementSiblingKernel z).map (fun mark => (z, mark))) := by
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  rw [← criticalMarkedTiltedFieldLaw_rootMarkedDisplacement]; apply markedPrefix_condDistrib_jointLaw
  · change AEMeasurable (fun m : CriticalMarkedField => criticalMarkedPosition 0 m 1)
      (criticalMarkedTiltedFieldLaw 0)
    have hs := binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
    simpa only [criticalMarkedPosition, binarySpinal_criticalMarkedPosition, hs] using
      (binarySpinal_measurable_markedPosition 0 1).aemeasurable
  · exact ((measurable_restrictActive.comp ((measurable_pi_apply []).comp
      measurable_fst)).prodMk ((measurable_pi_apply 0).comp measurable_snd)).aemeasurable
/-- Joint law of the first `n` marked increments and their active litter/selected-child pairs.
For `i : Fin n`, the increment is `D i = criticalMarkedIncrements x m i`, and `A i` consists of
`restrictActive` of the litter at spine address `i` together with the selected child `m.2 i`.
The right side binds the same increment marginal to the product of the kernels at `d i` and pairs
the resulting mark vector with `d`.

The `Fin 0` empty-prefix case is included.  The hypothesis `hx` records the ruled nonnegative-start
domain; outside it the underlying positive law and both measure expressions are zero.  Conditional
representatives are determined only almost everywhere, and absolute continuity of the increment
marginal with respect to the corresponding product step law makes the identity independent of
almost-everywhere changes of representative.

This is [AidekonHuZindy2013], Corollary 2(b).  AHZ's mark is recovered from the richer mark
here by using the selected-child index to exclude that child from the active litter, then taking
the point measure of the remaining active displacements. -/
theorem criticalPositiveMarkedFieldLaw_prefix_jointLaw {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (criticalPositiveMarkedFieldLaw x).map (fun m =>
      ((fun i : Fin n => criticalMarkedIncrements x m i), (fun i : Fin n =>
         (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))) =
      ((criticalPositiveMarkedFieldLaw x).map (fun m =>
        fun i : Fin n => criticalMarkedIncrements x m i)).bind (fun d =>
          (Measure.infinitePi fun i : Fin n =>
            criticalSelectedIncrementSiblingKernel (d i)).map (fun a => (d, a))) := by
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    dsimp [criticalSelectedIncrementSiblingKernel]
    infer_instance
  have hs := markedPrefix_addr_eq criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hWT : binarySpinal_criticalTiltedVertexWeight = criticalTiltedVertexWeight := by
    funext y k ω u; rfl
  have hWP : (fun k ω u => (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
      (if u.length = k then ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω u) else 0)) =
      (fun k ω u => (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ *
        (if u.length = k then ENNReal.ofReal (criticalPositiveVertexWeight x ω u) else 0)) := by
    funext k ω u; rfl
  have hJ : (criticalMarkedTiltedFieldLaw 0).map (fun m =>
      (criticalMarkedPosition 0 m 1, (restrictActive (m.1 []), m.2 0))) =
      criticalBinaryStepLaw.bind (fun z =>
        (criticalSelectedIncrementSiblingKernel z).map (fun mark => (z, mark))) :=
    criticalSelectedIncrementSiblingKernel_jointLaw
  exact markedPrefix_positive_prefix_jointLaw_of_observation_eq hx n criticalSpineAddress
    criticalMarkedObservation
    (fun k ω u => (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ *
      (if u.length = k then ENNReal.ofReal (criticalPositiveVertexWeight x ω u) else 0))
    (criticalMarkedTiltedFieldLaw 0) (criticalPositiveMarkedFieldLaw x)
    criticalSelectedIncrementSiblingKernel rfl hs (binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress
      (fun _ => rfl) (fun _ _ => rfl)) (criticalMarkedTiltedFieldLaw_map_observation_eq 0)
    (criticalPositiveMarkedFieldLaw_map_observation_eq hx) hWT hWP
    (ae_criticalIsMarkedRay_tilted 0) (ae_criticalPositiveMarkedRay hx) hJ
/-- Observe active reproduction at present addresses whose prefixes through the endpoint stay at
  or below `L`; exit litters remain hidden. -/
@[expose] def criticalUpperLineRestriction (L x : ℝ) (ω : ReproductionField) :
    Address → CriticalObservedReproduction :=
  fun u => if Present (tree ω) u ∧ ∀ k ≤ u.length, position x ω (u.take k) ≤ L then
      Sum.inl (restrictActive (ω u)) else Sum.inr ()
/-- The first-upper-line observation is measurable. -/
theorem measurable_criticalUpperLineRestriction (L x : ℝ) :
    Measurable (criticalUpperLineRestriction L x) := binarySpinal_measurableUpperLineRestriction L x
/-- The σ-field comapped from the first-upper-line observation. -/
@[expose, instance_reducible] def criticalUpperLineMeasurableSpace (L x : ℝ) :
    MeasurableSpace ReproductionField :=
  MeasurableSpace.comap (criticalUpperLineRestriction L x) inferInstance
/-- The upper-line σ-field is contained in the coordinate σ-field. -/
theorem criticalUpperLineMeasurableSpace_le (L x : ℝ) : criticalUpperLineMeasurableSpace L x ≤
      (inferInstance : MeasurableSpace ReproductionField) :=
  (measurable_criticalUpperLineRestriction L x).comap_le
/-- The field marginal of a marked law, trimmed to the upper-line σ-field. -/
def criticalMarkedUpperLineMeasure (Q : Measure CriticalMarkedField) (L x : ℝ) :
    @Measure ReproductionField (criticalUpperLineMeasurableSpace L x) :=
  (Q.map Prod.fst).trim (criticalUpperLineMeasurableSpace_le L x)
/-- The original field law, trimmed to the upper-line σ-field. -/
def criticalOriginalUpperLineMeasure (L x : ℝ) :
    @Measure ReproductionField (criticalUpperLineMeasurableSpace L x) :=
  (fieldLaw sharedShiftCriticalBinaryLaw).trim (criticalUpperLineMeasurableSpace_le L x)
/-- The tilted stopped density sums exponential displacement weights on first upper exits, as a
  possibly infinite raw address sum. -/
@[expose] def criticalTiltedStoppedDensity (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, if criticalFirstUpperExit L x ω u then
    ENNReal.ofReal (Real.exp (criticalBinaryTilt * (position x ω u - x))) else 0
/-- The tilted marked law has the exponential stopped density on the upper-line σ-field. -/
theorem criticalMarkedTiltedFieldLaw_stopped_withDensity {L x : ℝ} (hxL : x ≤ L) :
    criticalMarkedUpperLineMeasure (criticalMarkedTiltedFieldLaw x) L x =
      (criticalOriginalUpperLineMeasure L x).withDensity (criticalTiltedStoppedDensity L x) := by
  let _ := criticalMarkedTiltedFieldLaw_probability x
  have ha := binarySpinal_spineAddress_eq_of_recursion criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  exact binarySpinal_tilted_stopped_density_of_generation L x _
    (by simpa only [criticalIsMarkedRay, ha] using ae_criticalIsMarkedRay_tilted x)
    (by simpa only [criticalMarkedPosition, ha] using ae_criticalMarkedTiltedFieldLaw_crossing hxL)
    (fun n u A hA => by
      simpa only [ha, criticalTiltedVertexWeight, binarySpinal_criticalTiltedVertexWeight,
        criticalBinaryTilt, binarySpinal_criticalBinaryTilt] using
        criticalMarkedTiltedFieldLaw_generation_spine_selection x n u A hA)
/-- The tilted stopped density is measurable on the upper-line σ-field. -/
theorem measurable_criticalTiltedStoppedDensity (L x : ℝ) :
    Measurable[criticalUpperLineMeasurableSpace L x] (criticalTiltedStoppedDensity L x) :=
  binarySpinal_measurable_criticalTiltedStoppedDensity L x
/-- The positive stopped density has inverse initial-weight normalization. For `x < 0`,
  every killed exit weight vanishes and the totalized density is zero. -/
@[expose] def criticalPositiveStoppedDensity (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ *
    ∑' u : Address, if criticalUpperExit L x ω u then
      ENNReal.ofReal (criticalHighBarrierStartWeight (position x ω u)) else 0
/-- The positive stopped density is the renewal-weighted integral of the overshoot point measure. -/
theorem criticalPositiveStoppedDensity_eq_lintegral (L x : ℝ) (ω : ReproductionField) :
    criticalPositiveStoppedDensity L x ω = (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ *
        ∫⁻ z, ENNReal.ofReal (criticalHighBarrierStartWeight (L + z))
          ∂highBarrierOvershootMeasure L x ω :=
  binarySpinal_criticalPositiveStoppedDensity_eq_lintegral L x ω
/-- The positive stopped density is measurable on the upper-line σ-field. -/
theorem measurable_criticalPositiveStoppedDensity (L x : ℝ) :
    Measurable[criticalUpperLineMeasurableSpace L x] (criticalPositiveStoppedDensity L x) :=
  binarySpinal_measurable_criticalPositiveStoppedDensity L x
/-- The positive marked law has the positive stopped density on the upper-line σ-field. -/
theorem criticalPositiveMarkedFieldLaw_stopped_withDensity {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    criticalMarkedUpperLineMeasure (criticalPositiveMarkedFieldLaw x) L x =
      (criticalOriginalUpperLineMeasure L x).withDensity (criticalPositiveStoppedDensity L x) := by
  let _ := criticalPositiveMarkedFieldLaw_probability hx
  have ha := binarySpinal_spineAddress_eq_of_recursion criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hr := (ae_criticalPositiveMarkedRay hx).mono fun _ hm => by
    simpa only [criticalIsMarkedRay, ha] using hm.1
  have hc := ae_criticalPositiveMarkedFieldLaw_crossing hx hxL
  simp only [criticalMarkedPosition, ha] at hc
  have hobs := binarySpinal_positive_observation_of_selection hx _ criticalSpineAddress ha
    (criticalPositiveMarkedFieldLaw_generation_spine_selection hx) rfl rfl
  exact binarySpinal_positive_stopped_density hx hxL _ hr hc hobs
/-- At generation zero the tilted generation density is one. -/ @[simp]
theorem criticalTiltedGenerationDensity_zero (x : ℝ) (ω : ReproductionField) :
    criticalTiltedGenerationDensity x 0 ω = 1 := by exact binarySpinal_tiltedGenerationDensity_zero x ω
/-- At generation zero the positive generation density is one for a nonnegative start. -/ @[simp]
theorem criticalPositiveGenerationDensity_zero {x : ℝ} (hx : 0 ≤ x)
    (ω : ReproductionField) : criticalPositiveGenerationDensity x 0 ω = 1 := by
  simpa only [criticalPositiveGenerationDensity, criticalPositiveVertexWeight,
    criticalHighBarrierStartWeight, binarySpinal_criticalPositiveGenerationDensity,
    binarySpinal_criticalPositiveVertexWeight, binarySpinal_criticalHighBarrierStartWeight] using
    binarySpinal_positiveGenerationDensity_zero hx ω
/-- If the nonnegative start is already above the barrier, the positive stopped density is one. -/
@[simp]
theorem criticalPositiveStoppedDensity_of_root_exit {L x : ℝ}
    (hx : 0 ≤ x) (hLx : L < x) (ω : ReproductionField) :
    criticalPositiveStoppedDensity L x ω = 1 := by
  exact binarySpinal_positiveStoppedDensity_of_root_exit hx hLx ω
/-- Stopped tilted spine selection has the one-vertex exponential weight on first upper exits. -/
theorem criticalMarkedTiltedFieldLaw_stopped_spine_selection {L x : ℝ}
    (hxL : x ≤ L) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :
    criticalMarkedTiltedFieldLaw x
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, if criticalFirstUpperExit L x ω u then
        ENNReal.ofReal (Real.exp (criticalBinaryTilt * (position x ω u - x))) else 0
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  let _ := criticalMarkedTiltedFieldLaw_probability x
  have ha := binarySpinal_spineAddress_eq_of_recursion criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  simpa only [criticalUpperSpineTime, criticalMarkedPosition, ha,
    binarySpinal_criticalUpperSpineTime, binarySpinal_criticalMarkedPosition, ← binarySpinalSpineAddress_eq_criticalSpineAddress]
    using binarySpinal_tilted_stopped_selection_of_generation L x _
    (by simpa only [criticalIsMarkedRay, ha] using ae_criticalIsMarkedRay_tilted x)
    (by simpa only [criticalMarkedPosition, ha] using ae_criticalMarkedTiltedFieldLaw_crossing hxL)
    (fun n u A hA => by
      simpa only [ha, criticalTiltedVertexWeight, binarySpinal_criticalTiltedVertexWeight,
        criticalBinaryTilt, binarySpinal_criticalBinaryTilt] using
        criticalMarkedTiltedFieldLaw_generation_spine_selection x n u A hA)
    u (fun ω => criticalFirstUpperExit L x ω u) (fun _ => Iff.rfl) criticalBinaryTilt rfl A hA
/-- Stopped positive spine selection has the one-vertex positive weight on killed upper exits. -/
theorem criticalPositiveMarkedFieldLaw_stopped_spine_selection {L x : ℝ}
    (hx : 0 ≤ x) (hxL : x < L) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :
    criticalPositiveMarkedFieldLaw x
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, (ENNReal.ofReal (criticalHighBarrierStartWeight x))⁻¹ *
          (if criticalUpperExit L x ω u then
            ENNReal.ofReal (criticalHighBarrierStartWeight (position x ω u)) else 0)
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  let _ := criticalPositiveMarkedFieldLaw_probability hx
  have ha := binarySpinal_spineAddress_eq_of_recursion criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hr := (ae_criticalPositiveMarkedRay hx).mono fun _ hm => by
    simpa only [criticalIsMarkedRay, ha] using hm.1
  have hc := ae_criticalPositiveMarkedFieldLaw_crossing hx hxL
  simp only [criticalMarkedPosition, ha] at hc
  have hobs := binarySpinal_positive_observation_of_selection hx _ criticalSpineAddress ha
    (criticalPositiveMarkedFieldLaw_generation_spine_selection hx) rfl rfl
  have h := binarySpinal_positive_stopped_selection hx hxL _ hr hc hobs u A hA
  simp only [criticalUpperSpineTime, criticalMarkedPosition, ha,
    binarySpinal_criticalUpperSpineTime, binarySpinal_criticalMarkedPosition, ← binarySpinalSpineAddress_eq_criticalSpineAddress]
    at h ⊢
  exact h.trans (lintegral_congr fun _ => rfl)
/-- The positions on an address path, padded by zero after its endpoint. -/
@[expose] def criticalAddressPath (x : ℝ) (ω : ReproductionField) (u : Address) : ℕ → ℝ :=
  fun k => if k ≤ u.length then position x ω (u.take k) else 0
/-- The nonnegative stopped many-to-one identity on an upper-line-measurable field event. -/
theorem criticalPositiveStopped_manyToOne {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω in A, ∑' u : Address, if criticalUpperExit L x ω u then
        F (criticalAddressPath x ω u) else 0 ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ m in {m | m.1 ∈ A}, ENNReal.ofReal (criticalHighBarrierStartWeight x) * (ENNReal.ofReal
            (criticalHighBarrierStartWeight
              (criticalMarkedPosition x m (criticalUpperSpineTime L x m))))⁻¹ *
          F (criticalAddressPath x m.1 (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)))
        ∂criticalPositiveMarkedFieldLaw x := by
  have hs := binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hw : criticalHighBarrierStartWeight = binarySpinal_criticalHighBarrierStartWeight := rfl
  have he : criticalUpperExit = binarySpinal_criticalUpperExit := rfl
  have hp : criticalAddressPath = binarySpinalManyToOneAddressPath := rfl
  have hraw := binarySpinal_manyToOne hx hxL (criticalPositiveMarkedFieldLaw x) A hA F hF (by
      filter_upwards [ae_criticalPositiveMarkedFieldLaw_upperExit hx hxL] with m hm
      simpa only [criticalUpperSpineTime, binarySpinal_criticalUpperSpineTime,
        criticalMarkedPosition, binarySpinal_criticalMarkedPosition, hs, he] using hm)
    (by
      intro B hB u; simpa only [criticalUpperSpineTime, binarySpinal_criticalUpperSpineTime,
        criticalMarkedPosition, binarySpinal_criticalMarkedPosition, hs, hw, he] using
        criticalPositiveMarkedFieldLaw_stopped_spine_selection hx hxL u B hB)
  simpa only [criticalUpperSpineTime, binarySpinal_criticalUpperSpineTime,
    criticalMarkedPosition, binarySpinal_criticalMarkedPosition, hs, hw, he, hp] using hraw
/-- The nonnegative stopped many-to-one identity on the whole field space. -/
theorem criticalPositiveStopped_manyToOne_univ {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, ∑' u : Address, if criticalUpperExit L x ω u then
        F (criticalAddressPath x ω u) else 0 ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ m, ENNReal.ofReal (criticalHighBarrierStartWeight x) * (ENNReal.ofReal
            (criticalHighBarrierStartWeight
              (criticalMarkedPosition x m (criticalUpperSpineTime L x m))))⁻¹ *
          F (criticalAddressPath x m.1 (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)))
        ∂criticalPositiveMarkedFieldLaw x := by
  simpa using criticalPositiveStopped_manyToOne hx hxL Set.univ MeasurableSet.univ F hF
/-- Upper-line projections at active siblings, with the unobserved observation elsewhere. -/
@[expose] def criticalStoppedOffSpineFields (L x : ℝ) (m : CriticalMarkedField) :
    (ℕ × ℕ) → Address → CriticalObservedReproduction :=
  fun kj => if criticalOffSpineSibling (criticalStoppedSpineData L x m) kj then
    criticalUpperLineRestriction
      (L - criticalStoppedSiblingPosition x (criticalStoppedSpineData L x m) kj) 0
      (criticalOffSpineFields L x m kj)
  else fun _ => Sum.inr ()
/-- Independent original upper-line projections at active siblings and all-unobserved Diracs
  elsewhere. -/
@[expose] def criticalStoppedOffSpineProductLaw (L x : ℝ) (d : CriticalStoppedSpineData) :
    Measure ((ℕ × ℕ) → Address → CriticalObservedReproduction) :=
  Measure.infinitePi fun kj => if criticalOffSpineSibling d kj then
    (fieldLaw sharedShiftCriticalBinaryLaw).map
      (criticalUpperLineRestriction (L - criticalStoppedSiblingPosition x d kj) 0)
  else Measure.dirac (fun _ => Sum.inr ())
/-- Attach independent stopped off-spine observations to fixed stopped spine data. -/
def criticalStoppedOffSpineAttachLaw (L x : ℝ) (d : CriticalStoppedSpineData) :
    Measure (CriticalStoppedSpineData × ((ℕ × ℕ) → Address → CriticalObservedReproduction)) :=
  (criticalStoppedOffSpineProductLaw L x d).map (fun fields => (d, fields))
/-- Stopped off-spine observation is measurable. -/
theorem measurable_criticalStoppedOffSpineFields (L x : ℝ) :
    Measurable (criticalStoppedOffSpineFields L x) := by
  have hs := binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hp := binarySpinal_stoppedPosition_eq_of_recursion criticalStoppedSpinePosition
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hd (m : CriticalMarkedField) : criticalStoppedSpineData L x m =
      binarySpinal_criticalStoppedSpineData L x m := by
    simp only [criticalStoppedSpineData, binarySpinal_criticalStoppedSpineData,
      criticalUpperSpineTime, binarySpinal_criticalUpperSpineTime, criticalMarkedPosition,
      binarySpinal_criticalMarkedPosition, hs]
    rfl
  have hos : criticalOffSpineSibling = binarySpinal_criticalOffSpineSibling := rfl
  have hdsc : criticalDescendantField = binarySpinal_criticalDescendantField := rfl
  have he : criticalEmptyField = binarySpinal_criticalEmptyField := rfl
  have hu (B : ℝ) : criticalUpperLineRestriction B 0 =
      binarySpinal_criticalUpperLineRestriction B 0 := rfl
  have hss : criticalStoppedSiblingPosition = binarySpinal_criticalStoppedSiblingPosition := by
    funext x d kj; unfold criticalStoppedSiblingPosition; rw [hp]; rfl
  have heq : criticalStoppedOffSpineFields L x = binarySpinal_criticalStoppedOffSpineFields L x := by
    funext m kj u; unfold criticalStoppedOffSpineFields binarySpinal_criticalStoppedOffSpineFields
      criticalOffSpineFields binarySpinal_criticalOffSpineFields
    rw [hd m, hos, hdsc, hs, he, hu, hss]
  rw [heq]; exact binarySpinal_measurable_criticalStoppedOffSpineFields L x
/-- Every stopped off-spine product law is a probability measure. -/
instance criticalStoppedOffSpineProductLaw_probability (L x : ℝ) (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (criticalStoppedOffSpineProductLaw L x d) := by
  classical
  unfold criticalStoppedOffSpineProductLaw
  infer_instance
/-- The stopped off-spine attach law is measurable in the stopped spine data. -/
theorem measurable_criticalStoppedOffSpineAttachLaw (L x : ℝ) :
    Measurable (criticalStoppedOffSpineAttachLaw L x) := by
  have hp := binarySpinal_stoppedPosition_eq_of_recursion criticalStoppedSpinePosition
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hos : criticalOffSpineSibling = binarySpinal_criticalOffSpineSibling := rfl
  have hss : criticalStoppedSiblingPosition = binarySpinal_criticalStoppedSiblingPosition := by
    funext x d kj; unfold criticalStoppedSiblingPosition; rw [hp]; rfl
  have heq : criticalStoppedOffSpineAttachLaw L x =
      binarySpinal_criticalStoppedOffSpineAttachLaw L x := by
    funext d; unfold criticalStoppedOffSpineAttachLaw binarySpinal_criticalStoppedOffSpineAttachLaw
      criticalStoppedOffSpineProductLaw binarySpinal_criticalStoppedOffSpineProductLaw
      criticalUpperLineRestriction binarySpinal_criticalUpperLineRestriction
    rw [hos, hss]
  rw [heq]; exact binarySpinal_measurable_criticalStoppedOffSpineAttachLaw L x
/-- Every stopped off-spine attach law is a probability measure. -/
instance criticalStoppedOffSpineAttachLaw_probability (L x : ℝ) (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (criticalStoppedOffSpineAttachLaw L x d) := by
  unfold criticalStoppedOffSpineAttachLaw
  infer_instance
/-- Conditional raw off-spine independence; `x ≤ L` is the stopping-domain guard.
  The raw attachment supplier itself needs no barrier guard. -/
theorem criticalMarkedTiltedFieldLaw_offSpine_independence {L x : ℝ} (hxL : x ≤ L) :
    (criticalMarkedTiltedFieldLaw x).map (fun m =>
        (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      ((criticalMarkedTiltedFieldLaw x).map (criticalStoppedSpineData L x)).bind
        criticalOffSpineAttachLaw :=
  (Classical.choose_spec (exists_criticalMarkedTiltedFieldLaw x)).2.2.2.2.2 L hxL
/-- Positive conditional raw off-spine independence. Its start and barrier hypotheses delimit
  the stopping domain; the raw attachment supplier needs no barrier guard. -/
theorem criticalPositiveMarkedFieldLaw_offSpine_independence {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    (criticalPositiveMarkedFieldLaw x).map (fun m =>
        (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      ((criticalPositiveMarkedFieldLaw x).map (criticalStoppedSpineData L x)).bind
        criticalOffSpineAttachLaw := by
  simp only [criticalPositiveMarkedFieldLaw, hx, dite_eq_left]
  exact (Classical.choose_spec (exists_criticalPositiveMarkedFieldLaw hx)).2.2.2.2.2 L hxL
/-- Tilted off-spine laws remain valid under relative-barrier stopped projection. -/
theorem criticalMarkedTiltedFieldLaw_stoppedOffSpine_independence {L x : ℝ} (hxL : x ≤ L) :
    (criticalMarkedTiltedFieldLaw x).map (fun m =>
        (criticalStoppedSpineData L x m, criticalStoppedOffSpineFields L x m)) =
      ((criticalMarkedTiltedFieldLaw x).map (criticalStoppedSpineData L x)).bind
        (criticalStoppedOffSpineAttachLaw L x) := by
  have hs := funext fun spine => funext
    (binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl) spine)
  have hp := binarySpinal_stoppedPosition_eq_of_recursion criticalStoppedSpinePosition
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hd : criticalStoppedSpineData L x = binarySpinal_criticalStoppedSpineData L x := by
    unfold criticalStoppedSpineData binarySpinal_criticalStoppedSpineData criticalUpperSpineTime
      binarySpinal_criticalUpperSpineTime criticalMarkedPosition binarySpinal_criticalMarkedPosition
    rw [hs]
  have hss : criticalStoppedSiblingPosition = binarySpinal_criticalStoppedSiblingPosition := by
    funext y d kj; unfold criticalStoppedSiblingPosition; rw [hp]; rfl
  have hoff := criticalMarkedTiltedFieldLaw_offSpine_independence hxL
  unfold criticalOffSpineFields criticalOffSpineAttachLaw criticalOffSpineProductLaw at hoff
  unfold criticalStoppedOffSpineFields criticalStoppedOffSpineAttachLaw
    criticalStoppedOffSpineProductLaw criticalOffSpineFields criticalUpperLineRestriction
  rw [hd, hs, show criticalOffSpineSibling = binarySpinal_criticalOffSpineSibling from rfl,
    show criticalDescendantField = binarySpinal_criticalDescendantField from rfl,
    show criticalEmptyField = binarySpinal_criticalEmptyField from rfl] at hoff ⊢
  rw [hss]; exact binarySpinal_stoppedProjection_independence_of_offspine _ hoff
/-- Positive off-spine laws remain valid under relative-barrier stopped projection. -/
theorem criticalPositiveMarkedFieldLaw_stoppedOffSpine_independence {L x : ℝ}
    (hx : 0 ≤ x) (hxL : x < L) :
    (criticalPositiveMarkedFieldLaw x).map (fun m =>
        (criticalStoppedSpineData L x m, criticalStoppedOffSpineFields L x m)) =
      ((criticalPositiveMarkedFieldLaw x).map (criticalStoppedSpineData L x)).bind
        (criticalStoppedOffSpineAttachLaw L x) := by
  have hs := funext fun spine => funext
    (binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl) spine)
  have hp := binarySpinal_stoppedPosition_eq_of_recursion criticalStoppedSpinePosition
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hd : criticalStoppedSpineData L x = binarySpinal_criticalStoppedSpineData L x := by
    unfold criticalStoppedSpineData binarySpinal_criticalStoppedSpineData criticalUpperSpineTime
      binarySpinal_criticalUpperSpineTime criticalMarkedPosition binarySpinal_criticalMarkedPosition
    rw [hs]
  have hss : criticalStoppedSiblingPosition = binarySpinal_criticalStoppedSiblingPosition := by
    funext y d kj; unfold criticalStoppedSiblingPosition; rw [hp]; rfl
  have hoff := criticalPositiveMarkedFieldLaw_offSpine_independence hx hxL
  unfold criticalOffSpineFields criticalOffSpineAttachLaw criticalOffSpineProductLaw at hoff
  unfold criticalStoppedOffSpineFields criticalStoppedOffSpineAttachLaw
    criticalStoppedOffSpineProductLaw criticalOffSpineFields criticalUpperLineRestriction
  rw [hd, hs, show criticalOffSpineSibling = binarySpinal_criticalOffSpineSibling from rfl,
    show criticalDescendantField = binarySpinal_criticalDescendantField from rfl,
    show criticalEmptyField = binarySpinal_criticalEmptyField from rfl] at hoff ⊢
  rw [hss]; exact binarySpinal_stoppedProjection_independence_of_offspine _ hoff
/-- For `a > 0`, there is a probability law `Q` on marked critical-binary fields such that, on
every generation-`n`-measurable set `A`, selection of the address `u` has density given by
`criticalTiltedVertexWeight 0 n ω u`, the indicator that every prefix through `u` lies strictly
below `a`, and `ENNReal.ofReal (R (a - position 0 ω u) / R a)`, where
`R x = 1 + (1 + sharedShiftCriticalRate 2) / 2 * x`.
Positivity of `a` makes the root test hold and gives root mass one.  No uniqueness, almost-sure ray
or crossing property, or limit convergence is asserted.  The construction uses
[BigginsKyprianou2004], §§10, 11.1 and 12, with §11.2 as its downstream application. -/
theorem exists_criticalStrictUpperMarkedFieldLaw : ∀ a : ℝ, 0 < a →
      let R : ℝ → ℝ := fun x => 1 + (1 + sharedShiftCriticalRate 2) / 2 * x
      ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
        ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
          MeasurableSet[criticalGenerationMeasurableSpace n] A →
          Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
            ∫⁻ ω in A, criticalTiltedVertexWeight 0 n ω u *
              (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
                ENNReal.ofReal (R (a - position 0 ω u) / R a)
              else 0) ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  intro a ha; exact binarySpinal_exists_strictUpper_marked a ha binarySpinalStrict_norm criticalSpineAddress
    (binarySpinalStrict_addr _ (fun _ => rfl) (fun _ _ => rfl)) _ rfl _ rfl
end BGW.BranchingRandomWalk
