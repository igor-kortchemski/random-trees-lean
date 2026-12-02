/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.UpperExitIndependence
import BGW.BranchingRandomWalk.CriticalDaryField

/-! Narrow checks for upper-exit independence over arbitrary reproduction laws. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open scoped BGW.BranchingRandomWalk

/-! ## Binary recovery of all nine statements -/

example (L x : ℝ) (u : Address)
    {B : Set ReproductionField} (hB : MeasurableSet B) :
    fieldLaw sharedShiftCriticalBinaryLaw
        (upperExitEvent L x u ∩ (fun ω => criticalDescendantField ω u) ⁻¹' B) =
      fieldLaw sharedShiftCriticalBinaryLaw (upperExitEvent L x u) *
        fieldLaw sharedShiftCriticalBinaryLaw B := by
  exact measure_upperExitEvent_inter_descendant_general sharedShiftCriticalBinaryLaw L x u hB


example (L x : ℝ) (u : Address)
    {F : ℝ → ReproductionField → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ ω, (upperExitEvent L x u).indicator
        (fun ω => F (position x ω u) (criticalDescendantField ω u)) ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ ω, (upperExitEvent L x u).indicator
        (fun ω => ∫⁻ ω', F (position x ω u) ω' ∂fieldLaw sharedShiftCriticalBinaryLaw) ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  exact lintegral_upperExitEvent_indicator_descendant_general sharedShiftCriticalBinaryLaw L x u hF


example (L x : ℝ)
    {F : ℝ → ReproductionField → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => F (position x ω u) (criticalDescendantField ω u)) ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => ∫⁻ ω', F (position x ω u) ω' ∂fieldLaw sharedShiftCriticalBinaryLaw) ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  exact lintegral_tsum_upperExit_descendant_general sharedShiftCriticalBinaryLaw L x hF


example (L x : ℝ) :
    (∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∑' u : Address, fieldLaw sharedShiftCriticalBinaryLaw (upperExitEvent L x u) := by
  exact lintegral_absorbedAtLevel_eq_tsum_general sharedShiftCriticalBinaryLaw L x


example (L x : ℝ)
    {F : ℝ → ReproductionField → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) {c : ℝ≥0∞}
    (hc : ∀ t, L < t → ∫⁻ ω', F t ω' ∂fieldLaw sharedShiftCriticalBinaryLaw ≤ c) :
    (∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => F (position x ω u) (criticalDescendantField ω u)) ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
      c * ∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  exact lintegral_tsum_upperExit_descendant_le_general sharedShiftCriticalBinaryLaw L x hF hc


example (L x : ℝ) {B : Set ReproductionField}
    (hB : MeasurableSet B) :
    fieldLaw sharedShiftCriticalBinaryLaw
        {ω | ∃ u, ω ∈ upperExitEvent L x u ∧ criticalDescendantField ω u ∈ B} ≤
      (∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) *
        fieldLaw sharedShiftCriticalBinaryLaw B := by
  exact measure_exists_upperExit_descendant_mem_le_general sharedShiftCriticalBinaryLaw L x hB


example (L x : ℝ) {φ : ℝ → ReproductionField → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) (S : Finset Address) :
    (∫⁻ ω, ∏ v ∈ S, (if ω ∈ upperExitEvent L x v then
        φ (position x ω v) (criticalDescendantField ω v) else 1)
        ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ ω, ∏ v ∈ S, (if ω ∈ upperExitEvent L x v then
        ∫⁻ ω', φ (position x ω v) ω' ∂fieldLaw sharedShiftCriticalBinaryLaw else 1)
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  exact lintegral_prod_upperExit_descendant_general sharedShiftCriticalBinaryLaw L x hφ S


example (L x : ℝ) {φ : ℝ → ReproductionField → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) (hφ1 : ∀ t ω, φ t ω ≤ 1) :
    (∫⁻ ω, ⨅ S : Finset Address, ∏ v ∈ S, (if ω ∈ upperExitEvent L x v then
        φ (position x ω v) (criticalDescendantField ω v) else 1)
        ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ ω, ⨅ S : Finset Address, ∏ v ∈ S, (if ω ∈ upperExitEvent L x v then
        ∫⁻ ω', φ (position x ω v) ω' ∂fieldLaw sharedShiftCriticalBinaryLaw else 1)
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  exact lintegral_iInf_prod_upperExit_descendant_general sharedShiftCriticalBinaryLaw L x hφ hφ1


example (L x : ℝ) :
    (∫⁻ ω, exitSubtreeProgeny L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => ∫⁻ ω', firstNegativeProgeny (position x ω u) ω'
          ∂fieldLaw sharedShiftCriticalBinaryLaw) ω ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  exact lintegral_exitSubtreeProgeny_general sharedShiftCriticalBinaryLaw L x


/-! ## The critical `d = 2` law recovers the same nine statements -/

example (L x : ℝ) (u : Address)
    {B : Set ReproductionField} (hB : MeasurableSet B) :
    fieldLaw sharedShiftCriticalBinaryLaw
        (upperExitEvent L x u ∩ (fun ω => criticalDescendantField ω u) ⁻¹' B) =
      fieldLaw sharedShiftCriticalBinaryLaw (upperExitEvent L x u) *
        fieldLaw sharedShiftCriticalBinaryLaw B := by
  have h := measure_upperExitEvent_inter_descendant_general
    (sharedShiftCriticalDaryLaw 2 (by omega)) L x u hB
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h


example (L x : ℝ) (u : Address)
    {F : ℝ → ReproductionField → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ ω, (upperExitEvent L x u).indicator
        (fun ω => F (position x ω u) (criticalDescendantField ω u)) ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ ω, (upperExitEvent L x u).indicator
        (fun ω => ∫⁻ ω', F (position x ω u) ω' ∂fieldLaw sharedShiftCriticalBinaryLaw) ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  have h := lintegral_upperExitEvent_indicator_descendant_general
    (sharedShiftCriticalDaryLaw 2 (by omega)) L x u hF
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h


example (L x : ℝ)
    {F : ℝ → ReproductionField → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => F (position x ω u) (criticalDescendantField ω u)) ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => ∫⁻ ω', F (position x ω u) ω' ∂fieldLaw sharedShiftCriticalBinaryLaw) ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  have h := lintegral_tsum_upperExit_descendant_general
    (sharedShiftCriticalDaryLaw 2 (by omega)) L x hF
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h


example (L x : ℝ) :
    (∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∑' u : Address, fieldLaw sharedShiftCriticalBinaryLaw (upperExitEvent L x u) := by
  have h := lintegral_absorbedAtLevel_eq_tsum_general (sharedShiftCriticalDaryLaw 2 (by omega)) L x
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h


example (L x : ℝ)
    {F : ℝ → ReproductionField → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) {c : ℝ≥0∞}
    (hc : ∀ t, L < t → ∫⁻ ω', F t ω' ∂fieldLaw sharedShiftCriticalBinaryLaw ≤ c) :
    (∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => F (position x ω u) (criticalDescendantField ω u)) ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
      c * ∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  have h := lintegral_tsum_upperExit_descendant_le_general
    (sharedShiftCriticalDaryLaw 2 (by omega)) L x hF
    (by
      simpa only [sharedShiftCriticalDaryLaw_two] using hc :
        ∀ t, L < t →
          ∫⁻ ω', F t ω' ∂fieldLaw (sharedShiftCriticalDaryLaw 2 (by omega)) ≤ c)
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h


example (L x : ℝ) {B : Set ReproductionField}
    (hB : MeasurableSet B) :
    fieldLaw sharedShiftCriticalBinaryLaw
        {ω | ∃ u, ω ∈ upperExitEvent L x u ∧ criticalDescendantField ω u ∈ B} ≤
      (∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) *
        fieldLaw sharedShiftCriticalBinaryLaw B := by
  have h := measure_exists_upperExit_descendant_mem_le_general
    (sharedShiftCriticalDaryLaw 2 (by omega)) L x hB
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h


example (L x : ℝ) {φ : ℝ → ReproductionField → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) (S : Finset Address) :
    (∫⁻ ω, ∏ v ∈ S, (if ω ∈ upperExitEvent L x v then
        φ (position x ω v) (criticalDescendantField ω v) else 1)
        ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ ω, ∏ v ∈ S, (if ω ∈ upperExitEvent L x v then
        ∫⁻ ω', φ (position x ω v) ω' ∂fieldLaw sharedShiftCriticalBinaryLaw else 1)
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  have h := lintegral_prod_upperExit_descendant_general
    (sharedShiftCriticalDaryLaw 2 (by omega)) L x hφ S
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h


example (L x : ℝ) {φ : ℝ → ReproductionField → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) (hφ1 : ∀ t ω, φ t ω ≤ 1) :
    (∫⁻ ω, ⨅ S : Finset Address, ∏ v ∈ S, (if ω ∈ upperExitEvent L x v then
        φ (position x ω v) (criticalDescendantField ω v) else 1)
        ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ ω, ⨅ S : Finset Address, ∏ v ∈ S, (if ω ∈ upperExitEvent L x v then
        ∫⁻ ω', φ (position x ω v) ω' ∂fieldLaw sharedShiftCriticalBinaryLaw else 1)
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  have h := lintegral_iInf_prod_upperExit_descendant_general
    (sharedShiftCriticalDaryLaw 2 (by omega)) L x hφ hφ1
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h


example (L x : ℝ) :
    (∫⁻ ω, exitSubtreeProgeny L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => ∫⁻ ω', firstNegativeProgeny (position x ω u) ω'
          ∂fieldLaw sharedShiftCriticalBinaryLaw) ω ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  have h := lintegral_exitSubtreeProgeny_general (sharedShiftCriticalDaryLaw 2 (by omega)) L x
  simp only [sharedShiftCriticalDaryLaw_two] at h
  exact h


/-! ## Typed critical `d = 3` examples -/

example (L x : ℝ) {B : Set ReproductionField}
    (hB : MeasurableSet B) :
    fieldLaw (sharedShiftCriticalDaryLaw 3 (by norm_num))
        {ω | ∃ u, ω ∈ upperExitEvent L x u ∧ criticalDescendantField ω u ∈ B} ≤
      (∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by norm_num))) *
        fieldLaw (sharedShiftCriticalDaryLaw 3 (by norm_num)) B := by
  exact measure_exists_upperExit_descendant_mem_le_general
    (sharedShiftCriticalDaryLaw 3 (by norm_num)) L x hB


example (L x : ℝ) :
    (∫⁻ ω, exitSubtreeProgeny L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by norm_num))) =
      ∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
        (fun ω => ∫⁻ ω', firstNegativeProgeny (position x ω u) ω'
          ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by norm_num))) ω
        ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by norm_num)) := by
  exact lintegral_exitSubtreeProgeny_general (sharedShiftCriticalDaryLaw 3 (by norm_num)) L x


/-! ## The concrete non-root branching fixture -/

/-- The two-child litter with common displacement `+2`. -/
private def fixturePositive : Reproduction := (2, fun _ => (2 : ℝ))

/-- The two-child litter with common displacement `-2`. -/
private def fixtureNegative : Reproduction := (2, fun _ => (-2 : ℝ))

/-- The equal mixture of the positive and negative two-child litters. -/
private noncomputable def fixtureLaw : Measure Reproduction :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac fixturePositive +
    (1 / 2 : ℝ≥0∞) • Measure.dirac fixtureNegative

private local instance : IsProbabilityMeasure fixtureLaw :=
  ⟨by simpa [fixtureLaw, div_eq_mul_inv] using ENNReal.inv_two_add_inv_two⟩

/-- A negative first displacement in a reproduction field. -/
private def fixtureNegativeFirstShift : Set ReproductionField :=
  {ω | (ω []).2 0 < 0}

private theorem measurable_fixtureNegativeFirstShift :
    MeasurableSet fixtureNegativeFirstShift := by
  exact measurableSet_lt ((measurable_pi_apply 0).comp
    (measurable_snd.comp (measurable_pi_apply []))) measurable_const

private theorem fixtureLaw_coordinate (u : Address) :
    (fieldLaw fixtureLaw).map (fun ω => ω u) = fixtureLaw :=
  Measure.infinitePi_map_eval _ u

private theorem fixtureLaw_exitRoot :
    fixtureLaw {r : Reproduction | 1 ≤ r.1 ∧ 1 < r.2 0} = 1 / 2 := by
  have hm : MeasurableSet {r : Reproduction | 1 ≤ r.1 ∧ 1 < r.2 0} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd))
  rw [fixtureLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  norm_num [fixturePositive, fixtureNegative, Set.indicator]

private theorem fixtureLaw_negativeFirstShift :
    fixtureLaw {r : Reproduction | r.2 0 < 0} = 1 / 2 := by
  have hm : MeasurableSet {r : Reproduction | r.2 0 < 0} :=
    measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd) measurable_const
  rw [fixtureLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  norm_num [fixturePositive, fixtureNegative, Set.indicator]

private theorem fixture_exit_event :
    upperExitEvent 1 0 [1] =
      (fun ω : ReproductionField => ω []) ⁻¹'
        {r : Reproduction | 1 ≤ r.1 ∧ 1 < r.2 0} := by
  ext ω
  simp [upperExitEvent, position_cons, degree_tree]

private theorem fixture_descendant_event :
    (fun ω : ReproductionField => criticalDescendantField ω [1]) ⁻¹'
        fixtureNegativeFirstShift =
      (fun ω : ReproductionField => ω [1]) ⁻¹' {r : Reproduction | r.2 0 < 0} := by
  ext ω
  rfl

/-- The first child's exit marginal is `1/2` in the non-root fixture. -/
example : fieldLaw fixtureLaw (upperExitEvent 1 0 [1]) = 1 / 2 := by
  rw [fixture_exit_event, ← Measure.map_apply (measurable_pi_apply [])
    (show MeasurableSet {r : Reproduction | 1 ≤ r.1 ∧ 1 < r.2 0} from
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd))),
    fixtureLaw_coordinate, fixtureLaw_exitRoot]

/-- The negative-first-shift descendant marginal is `1/2`. -/
example : fieldLaw fixtureLaw fixtureNegativeFirstShift = 1 / 2 := by
  have hm : MeasurableSet {r : Reproduction | r.2 0 < 0} :=
    measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd) measurable_const
  change fieldLaw fixtureLaw ((fun ω : ReproductionField => ω []) ⁻¹'
    {r : Reproduction | r.2 0 < 0}) = 1 / 2
  rw [← Measure.map_apply (measurable_pi_apply []) hm, fixtureLaw_coordinate,
    fixtureLaw_negativeFirstShift]

/-- At the non-root first child, the intersection has probability `1/4 = (1/2)²`. -/
example :
    fieldLaw fixtureLaw (upperExitEvent 1 0 [1] ∩
      (fun ω => criticalDescendantField ω [1]) ⁻¹' fixtureNegativeFirstShift) = 1 / 4 := by
  rw [measure_upperExitEvent_inter_descendant_general fixtureLaw 1 0 [1]
    measurable_fixtureNegativeFirstShift]
  have hE : fieldLaw fixtureLaw (upperExitEvent 1 0 [1]) = 1 / 2 := by
    rw [fixture_exit_event, ← Measure.map_apply (measurable_pi_apply [])
      (show MeasurableSet {r : Reproduction | 1 ≤ r.1 ∧ 1 < r.2 0} from
        (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd))),
      fixtureLaw_coordinate, fixtureLaw_exitRoot]
  have hB : fieldLaw fixtureLaw fixtureNegativeFirstShift = 1 / 2 := by
    have hm : MeasurableSet {r : Reproduction | r.2 0 < 0} :=
      measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd) measurable_const
    change fieldLaw fixtureLaw ((fun ω : ReproductionField => ω []) ⁻¹'
      {r : Reproduction | r.2 0 < 0}) = 1 / 2
    rw [← Measure.map_apply (measurable_pi_apply []) hm, fixtureLaw_coordinate,
      fixtureLaw_negativeFirstShift]
  rw [hE, hB, show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
  simp only [div_eq_mul_inv, one_mul]
  rw [ENNReal.mul_inv (by norm_num) (by norm_num)]

end BGW.BranchingRandomWalk
