/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryField
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxLaw
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
public import BGW.BranchingRandomWalk.TiltedSpinalChange
public import BGW.BranchingRandomWalk.PositiveSpinalChange
public import BGW.BranchingRandomWalk.LaplaceReverseExitCoordinates
public import BGW.BranchingRandomWalk.LaplaceReverseExitLhut
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimates
-- Proof-only import: unfolds `positiveMarkedFieldLaw` at a negative start only.
import all BGW.BranchingRandomWalk.PositiveSpinalChange
import all BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutEstimatesAuxSibling


/-!
# Critical d-ary reverse-exit Lhut estimates
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-- Discrete addresses use the locally needed top measurable structure. -/
local instance daryReverseExitLhutEstimatesMeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤

/-- The symmetric-Laplace walk crosses every upper level. This class-F export supplies P1's
crossing premise to `FiniteExits` across the home split; its statement is unchanged. -/
theorem criticalDary_tiltedWalkCrossing (d : ℕ) (hd : 2 ≤ d) :
    TiltedWalkCrossing (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
      (criticalDaryLaw_isCriticalLaw d hd).intensity_eq := by
  unfold TiltedWalkCrossing WalkCrossesAbove
  intro x L _hxL
  rw [(criticalDaryLaw_isCriticalLaw d hd).tilted_eq]
  have ha : 0 < 1 - sharedShiftCriticalTilt d := by
    have h := (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_half
    linarith
  let _ : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt d)) :=
    laplaceLaw_probability ha
  filter_upwards [LaplaceReverseExit.ae_unbounded ha] with ξ hξ
  obtain ⟨n, hn⟩ := hξ.2 (L - x)
  refine ⟨n, ?_⟩
  simp only [walkPositions] at hn ⊢
  linarith

/-- The critical `d`-ary instance of P1's tilted marked field law. -/
def criticalDaryMarkedTiltedFieldLaw (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    Measure CriticalMarkedField :=
  tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
    (criticalDaryLaw_isCriticalLaw d hd).intensity_eq x

/-- Public defining equation for cross-module transport of the tilted marked wrapper. -/
theorem criticalDaryMarkedTiltedFieldLaw_eq (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    criticalDaryMarkedTiltedFieldLaw d hd x =
      tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
        (criticalDaryLaw_isCriticalLaw d hd).intensity_eq x := by
  rfl

/-- The critical `d`-ary tilted marked law is a probability measure. This makes the interface
explicitly usable by its conditioning and selected-increment consumers. -/
theorem criticalDaryMarkedTiltedFieldLaw_probability (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    IsProbabilityMeasure (criticalDaryMarkedTiltedFieldLaw d hd x) := by
  exact tiltedMarkedFieldLaw_probability (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq x

/-- The critical `d`-ary instance of P1's positive marked field law. At negative starts it
inherits P1's zero-law totalization. -/
def criticalDaryPositiveMarkedFieldLaw (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    Measure CriticalMarkedField :=
  positiveMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
    (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
    (criticalDary_laplaceLaw_killedHarmonic d hd) x

/-- Public defining equation for transport of the positive marked wrapper. Its body uses only
  the
explicit affine weight and F's `criticalDary_laplaceLaw_killedHarmonic`. Transport to P3 proves
  the
weight equality pointwise. On `0 ≤ y`, `laplacePositiveWalkWeight_eq` evaluates P3's weight.
  Below
zero, `if_neg` evaluates the explicit affine function, and the vanishing clause of P3's public
`isKilledHarmonic_laplacePositiveWalkWeight` evaluates the hidden weight. P3's definitional
unfolding is not required. -/
theorem criticalDaryPositiveMarkedFieldLaw_eq (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    criticalDaryPositiveMarkedFieldLaw d hd x =
      positiveMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
        (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
        (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
        (criticalDary_laplaceLaw_killedHarmonic d hd) x := by
  rfl

private theorem daryReverseExit_positiveMarkedFieldLaw_eq (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw d hd x =
      criticalDaryPositiveMarkedFieldLaw d hd x := by
  simp [CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw,
    criticalDaryPositiveMarkedFieldLaw, ite_eq_left hx]

/-- The critical `d`-ary positive marked law has mass one at a nonnegative start. This is the
specialized P1 interface needed by conditioning. -/
theorem criticalDaryPositiveMarkedFieldLaw_probability
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) := by
  exact positiveMarkedFieldLaw_probability (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
    (criticalDary_laplaceLaw_killedHarmonic d hd) hx

/-- The positive marked law is zero at a negative start. This is the only use of the proof-only
`import all` of `PositiveSpinalChange`: it unfolds `positiveMarkedFieldLaw`. -/
private theorem daryReverseExit_positiveMarkedFieldLaw_of_neg (d : ℕ) (hd : 2 ≤ d) {x : ℝ}
    (hx : x < 0) : criticalDaryPositiveMarkedFieldLaw d hd x = 0 := by
  rw [criticalDaryPositiveMarkedFieldLaw]
  exact dite_eq_right (not_le.mpr hx)

/-- At `d = 2`, the chosen positive marked laws agree after restricting to the marked
  observation.
The proof obligation uses P1's observation characterization and stopped attachment identities;
  it
does not assert equality of raw marked laws. -/
theorem criticalDaryPositiveMarkedFieldLaw_two_map_observation (hd : 2 ≤ 2) (x : ℝ) :
    (criticalDaryPositiveMarkedFieldLaw 2 hd x).map criticalMarkedObservation =
      (criticalPositiveMarkedFieldLaw x).map criticalMarkedObservation := by
  classical
  by_cases hx : 0 ≤ x
  · have hstart {y : ℝ} (hy : 0 ≤ y) :
        positiveStartWeight (sharedShiftCriticalTilt 2)
          (fun z => if 0 ≤ z then 1 + (1 - sharedShiftCriticalTilt 2) * z else 0) y =
          criticalHighBarrierStartWeight y := by
      rw [positiveStartWeight, ite_eq_left hy, ite_eq_left hy,
        criticalHighBarrierStartWeight_eq hy]
      have hrate : 1 - sharedShiftCriticalTilt 2 = (1 + sharedShiftCriticalRate 2) / 2 := by
        linarith [sharedShiftCriticalTilt_eq 2]
      rw [hrate]
      ring
    have hvertex (ω : ReproductionField) (u : Address) :
        positiveVertexWeight (sharedShiftCriticalTilt 2)
          (fun z => if 0 ≤ z then 1 + (1 - sharedShiftCriticalTilt 2) * z else 0) x ω u =
          criticalPositiveVertexWeight x ω u := by
      rw [positiveVertexWeight, criticalPositiveVertexWeight]
      split_ifs with h
      · exact hstart (by simpa using h.2 ⟨u.length, Nat.lt_add_one _⟩)
      · rfl
    symm
    apply positiveMarkedFieldLaw_map_observation_eq (sharedShiftCriticalDaryLaw 2 hd)
      (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt 2) * y else 0)
      (criticalDary_laplaceLaw_killedHarmonic 2 hd) hx (criticalPositiveMarkedFieldLaw x)
    intro n u A hA
    rw [criticalPositiveMarkedFieldLaw_generation_spine_selection hx n u A hA]
    simp only [hstart hx, hvertex, sharedShiftCriticalDaryLaw_two]
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [criticalPositiveMarkedFieldLaw_of_neg hx', daryReverseExit_positiveMarkedFieldLaw_of_neg 2 hd hx']

/-- At `d = 2`, the chosen tilted marked laws agree after restricting to the marked observation.
The proof obligation uses P1's tilted observation characterization and stopped attachment
identities; it does not assert equality of raw marked laws. -/
theorem criticalDaryMarkedTiltedFieldLaw_two_map_observation (hd : 2 ≤ 2) (x : ℝ) :
    (criticalDaryMarkedTiltedFieldLaw 2 hd x).map criticalMarkedObservation =
      (criticalMarkedTiltedFieldLaw x).map criticalMarkedObservation := by
  classical
  symm
  apply tiltedMarkedFieldLaw_map_observation_eq (sharedShiftCriticalDaryLaw 2 hd)
    (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq x
    (criticalMarkedTiltedFieldLaw x)
  intro n u A hA
  simpa only [sharedShiftCriticalDaryLaw_two, tiltedVertexWeight,
    criticalTiltedVertexWeight, criticalBinaryTilt] using
    criticalMarkedTiltedFieldLaw_generation_spine_selection x n u A hA

/-- The marked spine time agrees with the finite path hitting time almost surely. The proof uses
P1's `ae_positiveMarkedFieldLaw_upperExit` directly and the exported class-F crossing bridge. -/
theorem ae_criticalDaryUpperSpineTime_eq_firstStrictAbove (d : ℕ) (hd : 2 ≤ d)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      firstStrictAbove L (criticalMarkedPath x m) ≠ ⊤ ∧
        (firstStrictAbove L (criticalMarkedPath x m)).toNat = criticalUpperSpineTime L x m := by
  classical
  filter_upwards [ae_positiveMarkedFieldLaw_crossing (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
    (criticalDary_laplaceLaw_killedHarmonic d hd) (criticalDary_tiltedWalkCrossing d hd) hx hxL]
    with m hcross
  obtain ⟨n, hn⟩ := hcross
  have hpath (j : ℕ) : criticalMarkedPath x m j = criticalMarkedPosition x m j := by
    rw [← walkPositions_criticalMarkedIncrements x m]
    induction j with
    | zero => simp [walkPositions_zero, criticalMarkedPosition]
    | succ j ih =>
        rw [walkPositions_succ, ih]
        unfold criticalMarkedIncrements
        abel
  have hex : ∃ n, L < criticalMarkedPath x m n := by
    exact ⟨n, (hpath n).trans_gt hn⟩
  have heq : firstStrictAbove L (criticalMarkedPath x m) =
      (criticalUpperSpineTime L x m : ℕ∞) := by
    rw [firstStrictAbove_eq_hittingAfter]
    rw [MeasureTheory.hittingAfter_def]
    simp only [zero_le, true_and, Set.mem_Ioi]
    simp only [hex, ↓reduceIte]
    unfold criticalUpperSpineTime
    simp only [hpath]
    rfl
  refine ⟨by rw [heq]; exact ENat.natCast_ne_top _, ?_⟩
  exact congrArg ENat.toNat heq

/-! ## `CriticalDaryReverseExitFiniteExits`: marked limit and `Lhut0` -/

/-- The critical `d`-ary marked history mass tends to one for every fixed window. -/
theorem tendsto_criticalDaryMarkedStrictAboveHistoryMass
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    Tendsto (fun L : ℝ => (criticalDaryPositiveMarkedFieldLaw d hd x
      (markedStrictAboveHistoryEvent L x K)).toReal) atTop (𝓝 1) := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := by
    have h := (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_half
    linarith
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) :=
    criticalDaryStepLaw_probability d hd
  let Q := (criticalDaryPositiveMarkedFieldLaw d hd x).map (criticalMarkedIncrements x)
  let _ : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt d)) :=
    laplaceLaw_probability ha
  have hQ : IsPositiveWalkTransform (laplaceLaw (1 - sharedShiftCriticalTilt d))
      (laplacePositiveWalkWeight (1 - sharedShiftCriticalTilt d)) Q x := by
    have h := positiveMarkedFieldLaw_walkTransform (sharedShiftCriticalDaryLaw d hd)
      (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
      (criticalDary_laplaceLaw_killedHarmonic d hd) hx
    have hWeight : (fun y => if 0 ≤ y then
        1 + (1 - sharedShiftCriticalTilt d) * y else 0) =
        laplacePositiveWalkWeight (1 - sharedShiftCriticalTilt d) := by
      funext y
      by_cases hy : 0 ≤ y
      · rw [laplacePositiveWalkWeight_eq hy, ite_eq_left hy]
      · rw [ite_eq_right hy,
          (isKilledHarmonic_laplacePositiveWalkWeight ha).2.1 y (lt_of_not_ge hy)]
    simpa only [Q, criticalDaryPositiveMarkedFieldLaw, hWeight,
      ← (criticalDaryLaw_isCriticalLaw d hd).tilted_eq] using h
  have hlim := tendsto_laplaceStrictAboveHistoryMass_positive ha hx Q hQ K
  have hset (L : ℝ) : (criticalDaryPositiveMarkedFieldLaw d hd x
      (markedStrictAboveHistoryEvent L x K)) =
      Q (strictAboveHistoryEvent L x K) := by
    dsimp only [Q]
    rw [Measure.map_apply (LhutTransform.measurable_markedIncrements x)
      (measurableSet_strictAboveHistoryEvent L x K)]
    congr 1
    ext m
    rw [Set.mem_preimage, mem_markedStrictAboveHistoryEvent, strictAboveHistoryEvent_eq]
    change (K : ℕ∞) < firstStrictAbove L (criticalMarkedPath x m) ↔
      (K : ℕ∞) < firstStrictAbove L (walkPositions x (criticalMarkedIncrements x m))
    rw [walkPositions_criticalMarkedIncrements]
  simpa only [hset] using hlim

/-- Critical `d`-ary marked history mass is eventually strictly positive. -/
theorem eventually_criticalDaryMarkedStrictAboveHistoryMass_pos
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, 0 < (criticalDaryPositiveMarkedFieldLaw d hd x
      (markedStrictAboveHistoryEvent L x K)).toReal := by
  filter_upwards [(tendsto_order.1
    (tendsto_criticalDaryMarkedStrictAboveHistoryMass d hd hx K)).1 0 zero_lt_one] with L hL
  exact hL

/-- History-normalized reverse-exit expectation under the critical `d`-ary positive marked law.
Division by zero, including conversion of an infinite mass, follows the binary convention.
  -/
def criticalDaryMarkedReverseExitConditionalExpectation (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ) : ℝ :=
  (∫ m in markedStrictAboveHistoryEvent L x K,
    F (markedStrictAboveReverseExit L x K m) ∂criticalDaryPositiveMarkedFieldLaw d hd x) /
    (criticalDaryPositiveMarkedFieldLaw d hd x
      (markedStrictAboveHistoryEvent L x K)).toReal

/-- The marked `K`-window equality with finite positive mass and an integrable observation. The
two retained hypotheses record the source's finiteness and integrability hypotheses. -/
@[nolint unusedArguments]
theorem integral_eq_criticalDaryMarkedReverseExitConditionalExpectation_mul
    (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} {K : ℕ} {F : ℝ × (Fin K → ℝ) → ℝ}
    (hmass : 0 < (criticalDaryPositiveMarkedFieldLaw d hd x
      (markedStrictAboveHistoryEvent L x K)).toReal)
    (_hfin : criticalDaryPositiveMarkedFieldLaw d hd x
      (markedStrictAboveHistoryEvent L x K) ≠ ⊤)
    (_hint : IntegrableOn (fun m => F (markedStrictAboveReverseExit L x K m))
      (markedStrictAboveHistoryEvent L x K) (criticalDaryPositiveMarkedFieldLaw d hd x)) :
    ∫ m in markedStrictAboveHistoryEvent L x K,
        F (markedStrictAboveReverseExit L x K m) ∂criticalDaryPositiveMarkedFieldLaw d hd x =
      criticalDaryMarkedReverseExitConditionalExpectation d hd L x K F *
        (criticalDaryPositiveMarkedFieldLaw d hd x
          (markedStrictAboveHistoryEvent L x K)).toReal := by
  have hmass0 : (criticalDaryPositiveMarkedFieldLaw d hd x
      (markedStrictAboveHistoryEvent L x K)).toReal ≠ 0 := ne_of_gt hmass
  simp only [criticalDaryMarkedReverseExitConditionalExpectation]
  exact (div_mul_cancel₀ _ hmass0).symm

/-- The strict gap has eventual probability bounded by twice the ordinary-walk `K`-step survival
probability, transported from P3's restart bound. The `K = 0` boundary is retained. -/
theorem eventually_measure_criticalDaryUpperSpineTime_gap_le
    (d : ℕ) (hd : 2 ≤ d) {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (K : ℕ) :
    letI : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d
      hd
    ∀ᶠ L : ℝ in atTop,
      criticalDaryPositiveMarkedFieldLaw d hd x
        {m | criticalUpperSpineTime (L - r) x m + K < criticalUpperSpineTime L x m} ≤
      2 * (Measure.infinitePi fun _ : ℕ => criticalDaryStepLaw d hd)
        {ξ | ∀ n ≤ K, walkPositions 0 ξ n ≤ r} := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := by
    have h := (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_half
    linarith
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) :=
    criticalDaryStepLaw_probability d hd
  let _ : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt d)) :=
    laplaceLaw_probability ha
  let Q := (criticalDaryPositiveMarkedFieldLaw d hd x).map (criticalMarkedIncrements x)
  have hQ : IsPositiveWalkTransform (laplaceLaw (1 - sharedShiftCriticalTilt d))
      (laplacePositiveWalkWeight (1 - sharedShiftCriticalTilt d)) Q x := by
    have h := CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw_walkTransform d hd hx
    have hWeight : (fun y => if 0 ≤ y then
        1 + (1 - sharedShiftCriticalTilt d) * y else 0) =
        laplacePositiveWalkWeight (1 - sharedShiftCriticalTilt d) := by
      funext y
      by_cases hy : 0 ≤ y
      · rw [laplacePositiveWalkWeight_eq hy, ite_eq_left hy]
      · rw [ite_eq_right hy]
        simp [laplacePositiveWalkWeight, hy]
    simpa only [Q, hWeight, daryReverseExit_positiveMarkedFieldLaw_eq d hd hx,
      criticalDaryStepLaw_eq_laplaceLaw] using h
  have hfirst (B : ℝ) : Measurable (fun ξ : ℕ → ℝ =>
      firstStrictAbove B (walkPositions x ξ)) := by
    let f : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
      Filtration.const ℕ inferInstance le_rfl
    have hτ : IsStoppingTime f (fun S : ℕ → ℝ => firstStrictAbove B S) := by
      simp only [firstStrictAbove_eq_hittingAfter]
      apply MeasureTheory.Adapted.isStoppingTime_hittingAfter
        (s := Set.Ioi B) (hu := fun n => measurable_pi_apply n)
      exact measurableSet_Ioi
    have hm : Measurable (fun S : ℕ → ℝ => firstStrictAbove B S) := by
      apply ENat.measurable_iff.mpr
      intro n
      exact hτ.measurableSet_eq n
    exact hm.comp (Measurable.of_eval fun n => measurable_walkPositions x n)
  have hnat (g : (ℕ → ℝ) → ℕ∞) (hg : Measurable g) :
      Measurable (fun a => (g a).toNat) := by
    apply measurable_to_countable'
    intro n
    cases n with
    | zero =>
        have he : (fun a => (g a).toNat) ⁻¹' {0} =
            g ⁻¹' {0} ∪ g ⁻¹' {⊤} := by
          ext a
          cases hga : g a <;> simp [hga]
        rw [he]
        exact (hg (measurableSet_singleton _)).union (hg (measurableSet_singleton _))
    | succ n =>
        have he : (fun a => (g a).toNat) ⁻¹' {n + 1} =
            g ⁻¹' {((n + 1 : ℕ) : ℕ∞)} := by
          ext a
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          cases hga : g a with
          | top =>
              simp only [ENat.toNat_top]
              constructor
              · intro h
                omega
              · intro h
                exact (ENat.natCast_ne_top (n + 1) h.symm).elim
          | coe m =>
              simp only [ENat.toNat_natCast]
              exact ENat.natCast_inj.symm
        rw [he]
        exact hg (measurableSet_singleton _)
  have hset (B L : ℝ) : MeasurableSet {ξ : ℕ → ℝ |
      (firstStrictAbove B (walkPositions x ξ)).toNat + K <
        (firstStrictAbove L (walkPositions x ξ)).toNat} := by
    exact measurableSet_lt ((hnat _ (hfirst B)).add_const K) (hnat _ (hfirst L))
  filter_upwards [laplaceRestart_gap_bound ha hx hr Q hQ K,
    eventually_gt_atTop (x + r)] with L hbound hxB
  have hxL : x < L := by linarith
  have hxB' : x < L - r := by linarith
  have hclockB := ae_criticalDaryUpperSpineTime_eq_firstStrictAbove d hd hx hxB'
  have hclockL := ae_criticalDaryUpperSpineTime_eq_firstStrictAbove d hd hx hxL
  rw [show Q {ξ | (firstStrictAbove (L - r) (walkPositions x ξ)).toNat + K <
      (firstStrictAbove L (walkPositions x ξ)).toNat} =
      criticalDaryPositiveMarkedFieldLaw d hd x
        {m | criticalUpperSpineTime (L - r) x m + K < criticalUpperSpineTime L x m} by
    dsimp only [Q]
    rw [Measure.map_apply (LhutTransform.measurable_markedIncrements x) (hset (L - r) L)]
    apply measure_congr
    filter_upwards [hclockB, hclockL] with m hmB hmL
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    simp only [walkPositions_criticalMarkedIncrements, hmB.2, hmL.2]] at hbound
  simpa only [criticalDaryStepLaw_eq_laplaceLaw] using hbound
/-- The positive marked stopped occupation has an eventually uniform finite bound, transported
from P3's Laplace positive-walk bound through the marked clock comparison. -/
theorem exists_criticalDaryMarkedOccupation_bound
    (d : ℕ) (hd : 2 ≤ d) {x κ : ℝ} (hx : 0 ≤ x) (hκ : 0 < κ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ L : ℝ in atTop,
      (∫⁻ m, ∑' k : ℕ, if k < criticalUpperSpineTime L x m then
        ENNReal.ofReal (Real.exp (κ * (criticalMarkedPosition x m k - L))) else 0
        ∂criticalDaryPositiveMarkedFieldLaw d hd x) ≤ C := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := by
    have h := (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_half
    linarith
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) :=
    criticalDaryStepLaw_probability d hd
  let _ : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt d)) :=
    laplaceLaw_probability ha
  let Q := (criticalDaryPositiveMarkedFieldLaw d hd x).map (criticalMarkedIncrements x)
  have hQ : IsPositiveWalkTransform (laplaceLaw (1 - sharedShiftCriticalTilt d))
      (laplacePositiveWalkWeight (1 - sharedShiftCriticalTilt d)) Q x := by
    have h := CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw_walkTransform d hd hx
    have hWeight : (fun y => if 0 ≤ y then
        1 + (1 - sharedShiftCriticalTilt d) * y else 0) =
        laplacePositiveWalkWeight (1 - sharedShiftCriticalTilt d) := by
      funext y
      by_cases hy : 0 ≤ y
      · rw [laplacePositiveWalkWeight_eq hy, ite_eq_left hy]
      · rw [ite_eq_right hy]
        simp [laplacePositiveWalkWeight, hy]
    simpa only [Q, hWeight, daryReverseExit_positiveMarkedFieldLaw_eq d hd hx,
      criticalDaryStepLaw_eq_laplaceLaw] using h
  have hfirst (L : ℝ) : Measurable (fun S : ℕ → ℝ => firstStrictAbove L S) := by
    let f : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
      Filtration.const ℕ inferInstance le_rfl
    have hτ : IsStoppingTime f (fun S : ℕ → ℝ => firstStrictAbove L S) := by
      simp only [firstStrictAbove_eq_hittingAfter]
      apply MeasureTheory.Adapted.isStoppingTime_hittingAfter
        (s := Set.Ioi L) (hu := fun n => measurable_pi_apply n)
      exact measurableSet_Ioi
    apply ENat.measurable_iff.mpr
    intro n
    exact hτ.measurableSet_eq n
  have hnat (g : (ℕ → ℝ) → ℕ∞) (hg : Measurable g) :
      Measurable (fun a => (g a).toNat) := by
    apply measurable_to_countable'
    intro n
    cases n with
    | zero =>
        have he : (fun a => (g a).toNat) ⁻¹' {0} =
            g ⁻¹' {0} ∪ g ⁻¹' {⊤} := by
          ext a
          cases hga : g a <;> simp [hga]
        rw [he]
        exact (hg (measurableSet_singleton _)).union (hg (measurableSet_singleton _))
    | succ n =>
        have he : (fun a => (g a).toNat) ⁻¹' {n + 1} =
            g ⁻¹' {((n + 1 : ℕ) : ℕ∞)} := by
          ext a
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          cases hga : g a with
          | top =>
              simp only [ENat.toNat_top]
              constructor
              · intro h
                omega
              · intro h
                exact (ENat.natCast_ne_top (n + 1) h.symm).elim
          | coe m =>
              simp only [ENat.toNat_natCast]
              exact ENat.natCast_inj.symm
        rw [he]
        exact hg (measurableSet_singleton _)
  obtain ⟨C, hCfin, hC⟩ := exists_laplacePositiveOccupation_bound ha hx hκ Q hQ
  refine ⟨C, hCfin, ?_⟩
  filter_upwards [hC, eventually_gt_atTop x] with L hbound hxL
  let f : (ℕ → ℝ) → ℝ≥0∞ := fun ξ => ∑' k : ℕ,
    if k < (firstStrictAbove L (walkPositions x ξ)).toNat then
      ENNReal.ofReal (Real.exp (κ * (walkPositions x ξ k - L))) else 0
  have hf : Measurable f := by
    apply Measurable.tsum
    intro k
    apply Measurable.ite
    · exact measurableSet_lt measurable_const
        (hnat _ ((hfirst L).comp (Measurable.of_eval fun n => measurable_walkPositions x n)))
    · exact ENNReal.measurable_ofReal.comp
        ((measurable_const.mul ((measurable_walkPositions x k).sub measurable_const)).exp)
    · exact measurable_const
  calc
    _ = ∫⁻ ξ, f ξ ∂Q := by
      dsimp only [Q]
      rw [lintegral_map hf (LhutTransform.measurable_markedIncrements x)]
      apply lintegral_congr_ae
      filter_upwards [ae_criticalDaryUpperSpineTime_eq_firstStrictAbove d hd hx hxL]
        with m hm
      dsimp only [f]
      apply tsum_congr
      intro k
      have hp : criticalMarkedPath x m k = criticalMarkedPosition x m k := by
        rw [← walkPositions_criticalMarkedIncrements x m]
        induction k with
        | zero => simp [walkPositions_zero, criticalMarkedPosition]
        | succ j ih =>
            rw [walkPositions_succ, ih]
            unfold criticalMarkedIncrements
            abel
      have ht : (firstStrictAbove L (walkPositions x (criticalMarkedIncrements x m))).toNat =
          criticalUpperSpineTime L x m := by
        rw [walkPositions_criticalMarkedIncrements]
        exact hm.2
      rw [show walkPositions x (criticalMarkedIncrements x m) k =
          criticalMarkedPosition x m k from (congrFun
            (walkPositions_criticalMarkedIncrements x m) k).trans hp, ht]
    _ ≤ C := hbound
/-- AHZ's sibling weight with the critical `d`-ary tilt. Active indices are still selected from
the actual litter size and exclude the one-based marked child. An empty sibling set has zero
weight; an invalid selection uses the all-active sum. The `_hd` binder fixes the same critical
family as the positive law used in its moment estimate. -/
@[expose, nolint unusedArguments]
def criticalDaryMarkedSiblingWeight (d : ℕ) (_hd : 2 ≤ d)
    (m : CriticalMarkedField) (k : ℕ) : ℝ≥0∞ :=
  let u := criticalSpineAddress m.2 k
  let s := Finset.univ.filter (fun i : Fin (m.1 u).1 => (i : ℕ) + 1 ≠ m.2 k)
  (∑ i ∈ s, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * active (m.1 u) i))) +
    ((∑ i ∈ s, ENNReal.ofReal
      (1 + Real.exp (sharedShiftCriticalTilt d * active (m.1 u) i))) ^
      (2 : ℕ)) ^ sharedShiftCriticalTilt d

/-- A common conditional sibling moment and two pointwise AHZ domination bounds. P1's prefix
joint law isolates the last marked litter. Tilted root selection and
`criticalDary_exponentialMoment_bounded` bound its weighted moment uniformly in the current
height, and the one-step Doob estimate transfers the bound to every marked history. -/
theorem exists_criticalDaryMarkedSiblingWeight_conditional_moment (d : ℕ) (hd : 2 ≤ d) :
    ∃ δ : ℝ, ∃ C : ℝ≥0∞, 0 < δ ∧ C < ∞ ∧
      (∀ {x : ℝ}, 0 ≤ x → ∀ k : ℕ,
        ∀ A : Set ((Fin k → ℝ) × (Fin k → Reproduction × ℕ)), MeasurableSet A →
          (∫⁻ m in criticalMarkedHistory x k ⁻¹' A,
            criticalDaryMarkedSiblingWeight d hd m k ^ δ
              ∂criticalDaryPositiveMarkedFieldLaw d hd x) ≤
            C * criticalDaryPositiveMarkedFieldLaw d hd x
              (criticalMarkedHistory x k ⁻¹' A)) ∧
      ∀ (L x : ℝ) (m : CriticalMarkedField) (k : ℕ),
        let u := criticalSpineAddress m.2 k
        let s := Finset.univ.filter (fun i : Fin (m.1 u).1 => (i : ℕ) + 1 ≠ m.2 k)
        (∑ i ∈ s, ENNReal.ofReal
          (Real.exp (sharedShiftCriticalTilt d * active (m.1 u) i))) ≤
          criticalDaryMarkedSiblingWeight d hd m k ∧
        (if (∑ i ∈ s,
            (1 + Real.exp (sharedShiftCriticalTilt d * active (m.1 u) i))) >
            Real.exp (sharedShiftCriticalTilt d *
              (L - criticalMarkedPosition x m k) / 2)
          then 1 else 0) ≤
          ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d ^ 2 *
            (criticalMarkedPosition x m k - L))) *
            criticalDaryMarkedSiblingWeight d hd m k := by
  obtain ⟨δ, C, hδ, hC, hmom⟩ := CriticalDaryReverseExitLhutSibling.conditional_moment d hd
  refine ⟨δ, C, hδ, hC, fun hx k A hA => hmom hx k A hA, ?_⟩
  intro L x m k u s
  exact CriticalDaryReverseExitLhutSibling.sibling_dominations d hd (m.1 u) (m.2 k)
    (criticalMarkedPosition x m k) L
end BGW.BranchingRandomWalk
