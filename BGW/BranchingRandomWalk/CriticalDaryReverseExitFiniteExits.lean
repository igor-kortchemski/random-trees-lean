/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutEstimates
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxFiniteDistant
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxFiniteSpine
import all BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxFiniteReturning
public import BGW.BranchingRandomWalk.LaplaceReverseExitPathLimit


/-!
# Critical d-ary reverse exits and finite-window comparisons
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-- Discrete addresses use the locally needed top measurable structure. -/
local instance daryReverseExitFiniteExitsMeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤

private theorem daryReverseExit_markedReverseExit_eq_walk (d : ℕ) (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) (K : ℕ) {F : ℝ × (Fin K → ℝ) → ℝ}
    (hF : ReverseExitTest K F) :
    (fun L => criticalDaryMarkedReverseExitConditionalExpectation d hd L x K F) =ᶠ[atTop]
      (fun L => strictAboveReverseExitConditionalExpectation
        ((criticalDaryPositiveMarkedFieldLaw d hd x).map (criticalMarkedIncrements x)) L x K F)
          :=
          by
  let μ := criticalDaryPositiveMarkedFieldLaw d hd x
  let Q := μ.map (criticalMarkedIncrements x)
  let _ : IsProbabilityMeasure μ := criticalDaryPositiveMarkedFieldLaw_probability d hd hx
  have hinc : Measurable (criticalMarkedIncrements x) :=
    LhutTransform.measurable_markedIncrements x
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hinc.aemeasurable).2
    inferInstance
  obtain ⟨hm, ⟨C, hC⟩, _⟩ := (reverseExitTest_iff K F).mp hF
  filter_upwards [eventually_criticalDaryMarkedStrictAboveHistoryMass_pos d hd hx K] with L hpos
  have hpre : criticalMarkedIncrements x ⁻¹' strictAboveHistoryEvent L x K =
      markedStrictAboveHistoryEvent L x K := by
    ext m
    rw [Set.mem_preimage, strictAboveHistoryEvent_eq]
    change (K : ℕ∞) < firstStrictAbove L (walkPositions x (criticalMarkedIncrements x m))
      ↔ _
    rw [walkPositions_criticalMarkedIncrements]
    exact (mem_markedStrictAboveHistoryEvent L x K m).symm
  have hE := measurableSet_strictAboveHistoryEvent L x K
  have hmass : (Q (strictAboveHistoryEvent L x K)).toReal =
      (μ (markedStrictAboveHistoryEvent L x K)).toReal := by
    change (Measure.map _ μ (strictAboveHistoryEvent L x K)).toReal = _
    rw [Measure.map_apply hinc hE, hpre]
  have htest : Measurable (fun ξ => F (strictAboveReverseExit L x K ξ)) :=
    hm.comp (measurable_strictAboveReverseExit L x K)
  have hi : Integrable (fun ξ => F (strictAboveReverseExit L x K ξ)) Q :=
    Integrable.of_bound htest.aestronglyMeasurable C (ae_of_all _ fun ξ => hC _)
  have hj : Integrable (fun m => F (markedStrictAboveReverseExit L x K m)) μ :=
    Integrable.of_bound
      (hm.comp (measurable_markedStrictAboveReverseExit L x K)).aestronglyMeasurable
      C (ae_of_all _ fun m => hC _)
  apply mul_right_cancel₀ hpos.ne'
  rw [← integral_eq_criticalDaryMarkedReverseExitConditionalExpectation_mul d hd hpos
    (measure_ne_top _ _) hj.integrableOn, ← hmass,
    ← integral_eq_strictAboveConditionalExpectation_mul (hmass.symm ▸ hpos)
      (measure_ne_top _ _) hi.integrableOn]
  rw [Measure.restrict_map hinc hE, hpre]
  rw [integral_map (μ := μ.restrict (markedStrictAboveHistoryEvent L x K))
    hinc.aemeasurable htest.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with m
  exact congrArg F (markedStrictAboveReverseExit_eq_strictAboveReverseExit L x K m)

/-- The critical `d`-ary marked reverse-exit limit has the same symmetric-Laplace
renewal-biased path law as the ordinary and positive-walk limits, with the marked clause
satisfied by the common witness. -/
theorem exists_criticalDaryReverseExitLimitLaw (d : ℕ) (hd : 2 ≤ d) :
    let a := 1 - sharedShiftCriticalTilt d
    let ha : 0 < a := (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    ∃ Λ : Measure (ℝ × (ℕ → ℝ)), IsProbabilityMeasure Λ ∧
      Λ.map Prod.fst = volume.restrict (Set.Ioo (0 : ℝ) 1) ∧
      IndepFun Prod.fst Prod.snd Λ ∧
      Λ.map Prod.snd = laplaceRenewalBiasedPathLaw ha ∧
      (∀ᵐ p ∂Λ, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 0 = 0 ∧ Tendsto p.2 atTop atTop ∧
        1 ≤ lastNewMinimumTime p.2 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ lastNewMinimumTime p.2 →
          p.2 (lastNewMinimumTime p.2) ≤ p.2 i) ∧
        (∀ n : ℕ, lastNewMinimumTime p.2 < n →
          p.2 (lastNewMinimumTime p.2) < p.2 n) ∧
        0 < p.2 (lastNewMinimumTime p.2) ∧ ∀ n : ℕ, 0 < p.2 (n + 1)) ∧
      (∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ, ReverseExitTest K F →
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
          (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)) L 0 K F) atTop
          (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ))) ∧
      (∀ x : ℝ, 0 ≤ x → ∀ Q : Measure (ℕ → ℝ),
        IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x →
        ∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ, ReverseExitTest K F →
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x K F)
          atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ))) ∧
      ∀ x : ℝ, 0 ≤ x → ∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ,
        ReverseExitTest K F →
        Tendsto (fun L : ℝ =>
          criticalDaryMarkedReverseExitConditionalExpectation d hd L x K F) atTop
          (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)) := by
  let a := 1 - sharedShiftCriticalTilt d
  have ha : 0 < a := by
    have h := (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_half
    dsimp [a] at h ⊢
    linarith
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  obtain ⟨Λ, hprob, hfst, hindep, hsnd, hrecords, hordinary, hpositive⟩ :=
    exists_laplaceReverseExitLimitLaw ha
  refine ⟨Λ, hprob, hfst, hindep, hsnd, hrecords, ?_, hpositive, ?_⟩
  · intro K F hF
    simpa only [a, criticalDaryStepLaw_eq_laplaceLaw] using hordinary K F hF
  · intro x hx K F hF
    let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) :=
      criticalDaryStepLaw_probability d hd
    have hQ : IsPositiveWalkTransform (laplaceLaw a)
        (laplacePositiveWalkWeight a)
        ((criticalDaryPositiveMarkedFieldLaw d hd x).map (criticalMarkedIncrements x)) x := by
      have h := positiveMarkedFieldLaw_walkTransform (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
        (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
        (criticalDary_laplaceLaw_killedHarmonic d hd) hx
      rw [criticalDaryPositiveMarkedFieldLaw_eq]
      unfold laplacePositiveWalkWeight
      simpa only [a, (criticalDaryLaw_isCriticalLaw d hd).tilted_eq] using h
    exact (hpositive x hx _ hQ K F hF).congr'
      (daryReverseExit_markedReverseExit_eq_walk d hd hx K hF).symm


/-! ## `CriticalDaryReverseExitLhutEstimates`: conditional sibling moments -/

/-- Early failure of the global spine sibling test. `_hd` fixes the common critical family even
though this law-free event uses only the tilt. -/
@[nolint unusedArguments]
def criticalDaryEarlySpineFatalityEvent (d : ℕ) (_hd : 2 ≤ d)
    (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | ∃ k : ℕ, k + K < criticalUpperSpineTime L x m ∧
    ¬GoodSiblingPath (sharedShiftCriticalTilt d) L x m.1
      (criticalSpineAddress m.2 (k + 1))}

/-- AHZ `Lhut0`(i): distant-sibling exits disappear as the retained window grows. The event
itself is law-free and is reused from the binary construction. -/
theorem criticalDaryLhut0_distant (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun K : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw d hd x
        (criticalDistantSiblingExitEvent L x K)).toReal) atTop) atTop (𝓝 0) := by
  exact CriticalDaryReverseExitFinite.criticalDaryLhut0Distant d hd hx
/-- AHZ `Lhut0`(ii): early spine fatality has the same double-limit vanishing property. -/
theorem criticalDaryLhut0_spine (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun K : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw d hd x
        (criticalDaryEarlySpineFatalityEvent d hd L x K)).toReal) atTop) atTop (𝓝 0) := by
  simpa only [criticalDaryEarlySpineFatalityEvent, CriticalDaryReverseExitFinite.lhutSpineEvent] using
    CriticalDaryReverseExitFinite.lhut0Spine d hd hx
/-- The expanded `Lhut0`(ii) estimate, with the early-fatality event unfolded. -/
theorem expanded_criticalDaryLhut0_spine (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun r : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw d hd x {m | ∃ k : ℕ,
        k + r < criticalUpperSpineTime L x m ∧
          ¬GoodSiblingPath (sharedShiftCriticalTilt d) L x m.1
            (criticalSpineAddress m.2 (k + 1))}).toReal) atTop) atTop (𝓝 0) := by
  simpa only [criticalDaryEarlySpineFatalityEvent] using criticalDaryLhut0_spine d hd hx
/-- For every fixed retained-window length and nonnegative start, the critical `d`-ary positive
marked probability of the no-returning-exit event tends to one.  -/
theorem tendsto_criticalDaryNoReturningExitEvent_probability
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    Tendsto (fun L : ℝ => (criticalDaryPositiveMarkedFieldLaw d hd x
      (criticalNoReturningExitEvent L x K)).toReal) atTop (𝓝 1) := by
  exact CriticalDaryReverseExitFinite.tendstoNoReturning d hd hx K
open scoped Classical in
/-- Global-good killed exit addresses, including the incoming edge and spine prefix. Only `κ
  ≥ 1`
is used, so `Real.log κ` is nonnegative. Inactive coordinates use the empty field and root
convention. `_hd` fixes the common critical family; this law-free carrier uses only the tilt. -/
@[nolint unusedArguments]
def criticalDaryGlobalGoodKilledExitAddressMeasure (d : ℕ) (_hd : 2 ≤ d)
    (κ L x : ℝ) (m : CriticalMarkedField) (kj : ℕ × ℕ) : Measure Address :=
  let v := criticalSpineAddress m.2 kj.1 ++ [kj.2]
  let y := criticalOffSpineStart x m kj
  let field := criticalOffSpineFields L x m kj
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree field) n).filter (fun u =>
      ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
        L < position y field u) ∧
      GoodSiblingPath (sharedShiftCriticalTilt d) (L + 2 * Real.log κ /
        sharedShiftCriticalTilt d) x m.1 (v ++ u)), Measure.dirac (v ++ u)

open scoped Classical in
/-- Global-good nonkilled exit addresses, including the incoming edge and spine prefix. Only
`κ ≥ 1` is used, so `Real.log κ` is nonnegative. Inactive coordinates use the empty field
and root
convention. `_hd` fixes the common critical family; this law-free carrier uses only the tilt. -/
@[nolint unusedArguments]
def criticalDaryGlobalGoodNonkilledExitAddressMeasure (d : ℕ) (_hd : 2 ≤ d)
    (κ L x : ℝ) (m : CriticalMarkedField) (kj : ℕ × ℕ) : Measure Address :=
  let v := criticalSpineAddress m.2 kj.1 ++ [kj.2]
  let y := criticalOffSpineStart x m kj
  let field := criticalOffSpineFields L x m kj
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree field) n).filter (fun u =>
      ((∀ k < u.length, position y field (u.take k) ≤ L) ∧ L < position y field u) ∧
      GoodSiblingPath (sharedShiftCriticalTilt d) (L + 2 * Real.log κ /
        sharedShiftCriticalTilt d) x m.1 (v ++ u)), Measure.dirac (v ++ u)

open scoped Classical in
/-- The global good killed filter is the incoming-prefix indicator times the local suffix.
  `_hκ`
retains the source's `κ ≥ 1` domain although factorization does not use it. -/
@[nolint unusedArguments]
theorem criticalDaryGlobalGoodKilledExitAddressMeasure_eq_prefix
    (d : ℕ) (hd : 2 ≤ d) (κ L x : ℝ) (_hκ : 1 ≤ κ)
    (m : CriticalMarkedField) (kj : ℕ × ℕ) :
    criticalDaryGlobalGoodKilledExitAddressMeasure d hd κ L x m kj =
      if GoodSiblingPath (sharedShiftCriticalTilt d)
          (L + 2 * Real.log κ / sharedShiftCriticalTilt d)
          x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]) then
        (tiltedHighBarrierGoodExitAddressMeasure (sharedShiftCriticalTilt d) κ L
          (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj)).map
            (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u)
      else 0 := by
  classical
  let v := criticalSpineAddress m.2 kj.1 ++ [kj.2]
  let y := criticalOffSpineStart x m kj
  let field := criticalOffSpineFields L x m kj
  by_cases hp : GoodSiblingPath (sharedShiftCriticalTilt d)
      (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
      x m.1 v
  · rw [ite_eq_left hp]
    unfold criticalDaryGlobalGoodKilledExitAddressMeasure
    rw [CriticalDaryReverseExitFinite.tiltedGood_eq_raw_lawFree]
    change Measure.sum (fun n : ℕ =>
        ∑ u ∈ (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
            L < position y field u) ∧
          GoodSiblingPath (sharedShiftCriticalTilt d)
            (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
            x m.1 (v ++ u)), Measure.dirac (v ++ u)) = _
    rw [Measure.map_sum (measurable_of_countable _).aemeasurable]
    apply congrArg Measure.sum
    funext n
    rw [Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
    by_cases ha : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj
    · have hfield : field = criticalDescendantField m.1 v := by
        exact CriticalDaryReverseExitFinite.offSpineFields_active_lawFree ha
      have hy : position x m.1 v = y :=
        (CriticalDaryReverseExitFinite.offSpineStart_lawFree x m kj).symm
      have hgood (u : Address) :
          GoodSiblingPath (sharedShiftCriticalTilt d)
            (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
              x m.1 (v ++ u) ↔
            GoodSiblingPath (sharedShiftCriticalTilt d)
              (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
              y field u := by
        have h := CriticalDaryReverseExitFinite.goodSiblingPath_append_lawFree (sharedShiftCriticalTilt d)
          (L + 2 * Real.log κ / (sharedShiftCriticalTilt d)) x m.1 v u
        rw [hy] at h
        rw [hfield]
        exact ⟨fun hg => (h.mp hg).2, fun hg => h.mpr ⟨hp, hg⟩⟩
      rw [CriticalDaryReverseExitFinite.offSpineFields_active_lawFree ha,
        CriticalDaryReverseExitFinite.offSpineStart_lawFree, hy]
      rw [show (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
            L < position y field u) ∧
          GoodSiblingPath (sharedShiftCriticalTilt d)
            (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
            x m.1 (v ++ u)) =
        (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
            L < position y field u) ∧
          GoodSiblingPath (sharedShiftCriticalTilt d)
            (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
            y field u) by
        ext u
        simp only [Finset.mem_filter, hgood]]
      rw [hfield]
      apply Finset.sum_congr rfl
      intro u _
      exact (Measure.map_dirac' (measurable_of_countable _) u).symm
    · have hfield : field = criticalEmptyField := by
        exact CriticalDaryReverseExitFinite.offSpineFields_inactive_lawFree ha
      have hfield' : criticalOffSpineFields L x m kj = criticalEmptyField := hfield
      have hempty : criticalEmptyField [] = (0, fun _ => 0) := rfl
      have hy : position x m.1 v = y :=
        (CriticalDaryReverseExitFinite.offSpineStart_lawFree x m kj).symm
      have hp' : GoodSiblingPath (sharedShiftCriticalTilt d)
          (L + 2 * Real.log κ / (sharedShiftCriticalTilt d)) x m.1
            (criticalSpineAddress m.2 kj.1 ++ [kj.2]) := hp
      have hnil : GoodSiblingPath (sharedShiftCriticalTilt d)
          (L + 2 * Real.log κ / (sharedShiftCriticalTilt d)) y criticalEmptyField [] := by
        simp [GoodSiblingPath]
      cases n with
      | zero =>
          simp [Finset.sum_filter, hfield, hfield', generation,
            CriticalDaryReverseExitFinite.offSpineStart_lawFree, hy, hp', hnil, v]
      | succ n =>
          simp [hempty, hfield, hfield', generation, criticalOffSpineStart,
            degree_tree]
  · rw [ite_eq_right hp]
    unfold criticalDaryGlobalGoodKilledExitAddressMeasure
    change Measure.sum (fun n : ℕ =>
      ∑ u ∈ (generation (tree field) n).filter (fun u =>
        ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
          L < position y field u) ∧
        GoodSiblingPath (sharedShiftCriticalTilt d)
          (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
          x m.1 (v ++ u)), Measure.dirac (v ++ u)) = 0
    apply Measure.sum_eq_zero.mpr
    intro n
    have hnot (u : Address) : ¬GoodSiblingPath (sharedShiftCriticalTilt d)
        (L + 2 * Real.log κ / (sharedShiftCriticalTilt d)) x m.1 (v ++ u) := by
      intro hg
      exact hp (CriticalDaryReverseExitFinite.goodSiblingPath_append_lawFree (sharedShiftCriticalTilt d)
        (L + 2 * Real.log κ / (sharedShiftCriticalTilt d)) x m.1 v u |>.mp hg).1
    simp only [hnot, and_false, Finset.filter_false, Finset.sum_empty]

open scoped Classical in
/-- The global good nonkilled filter factors through the same incoming prefix and suffix. `_hκ`
retains the source's `κ ≥ 1` domain although factorization does not use it. -/
@[nolint unusedArguments]
theorem criticalDaryGlobalGoodNonkilledExitAddressMeasure_eq_prefix
    (d : ℕ) (hd : 2 ≤ d) (κ L x : ℝ) (_hκ : 1 ≤ κ)
    (m : CriticalMarkedField) (kj : ℕ × ℕ) :
    criticalDaryGlobalGoodNonkilledExitAddressMeasure d hd κ L x m kj =
      if GoodSiblingPath (sharedShiftCriticalTilt d)
          (L + 2 * Real.log κ / sharedShiftCriticalTilt d)
          x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]) then
        (nonkilledTiltedHighBarrierGoodExitAddressMeasure (sharedShiftCriticalTilt d) κ L
          (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj)).map
            (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u)
      else 0 := by
  classical
  let v := criticalSpineAddress m.2 kj.1 ++ [kj.2]
  let y := criticalOffSpineStart x m kj
  let field := criticalOffSpineFields L x m kj
  by_cases hp : GoodSiblingPath (sharedShiftCriticalTilt d)
      (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
      x m.1 v
  · rw [ite_eq_left hp]
    unfold criticalDaryGlobalGoodNonkilledExitAddressMeasure
    rw [CriticalDaryReverseExitFinite.nonkilledTiltedGood_eq_raw_lawFree]
    change Measure.sum (fun n : ℕ =>
        ∑ u ∈ (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ≤ L) ∧
            L < position y field u) ∧
          GoodSiblingPath (sharedShiftCriticalTilt d)
            (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
            x m.1 (v ++ u)), Measure.dirac (v ++ u)) = _
    rw [Measure.map_sum (measurable_of_countable _).aemeasurable]
    apply congrArg Measure.sum
    funext n
    rw [Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
    by_cases ha : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj
    · have hfield : field = criticalDescendantField m.1 v := by
        exact CriticalDaryReverseExitFinite.offSpineFields_active_lawFree ha
      have hy : position x m.1 v = y :=
        (CriticalDaryReverseExitFinite.offSpineStart_lawFree x m kj).symm
      have hgood (u : Address) :
          GoodSiblingPath (sharedShiftCriticalTilt d)
            (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
              x m.1 (v ++ u) ↔
            GoodSiblingPath (sharedShiftCriticalTilt d)
              (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
              y field u := by
        have h := CriticalDaryReverseExitFinite.goodSiblingPath_append_lawFree (sharedShiftCriticalTilt d)
          (L + 2 * Real.log κ / (sharedShiftCriticalTilt d)) x m.1 v u
        rw [hy] at h
        rw [hfield]
        exact ⟨fun hg => (h.mp hg).2, fun hg => h.mpr ⟨hp, hg⟩⟩
      rw [CriticalDaryReverseExitFinite.offSpineFields_active_lawFree ha,
        CriticalDaryReverseExitFinite.offSpineStart_lawFree, hy]
      rw [show (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ≤ L) ∧
            L < position y field u) ∧
          GoodSiblingPath (sharedShiftCriticalTilt d)
            (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
            x m.1 (v ++ u)) =
        (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ≤ L) ∧
            L < position y field u) ∧
          GoodSiblingPath (sharedShiftCriticalTilt d)
            (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
            y field u) by
        ext u
        simp only [Finset.mem_filter, hgood]]
      rw [hfield]
      apply Finset.sum_congr rfl
      intro u _
      exact (Measure.map_dirac' (measurable_of_countable _) u).symm
    · have hfield : field = criticalEmptyField := by
        exact CriticalDaryReverseExitFinite.offSpineFields_inactive_lawFree ha
      have hfield' : criticalOffSpineFields L x m kj = criticalEmptyField := hfield
      have hempty : criticalEmptyField [] = (0, fun _ => 0) := rfl
      have hy : position x m.1 v = y :=
        (CriticalDaryReverseExitFinite.offSpineStart_lawFree x m kj).symm
      have hp' : GoodSiblingPath (sharedShiftCriticalTilt d)
          (L + 2 * Real.log κ / (sharedShiftCriticalTilt d)) x m.1
            (criticalSpineAddress m.2 kj.1 ++ [kj.2]) := hp
      have hnil : GoodSiblingPath (sharedShiftCriticalTilt d)
          (L + 2 * Real.log κ / (sharedShiftCriticalTilt d)) y criticalEmptyField [] := by
        simp [GoodSiblingPath]
      cases n with
      | zero =>
          simp [Finset.sum_filter, hfield, hfield', generation,
            CriticalDaryReverseExitFinite.offSpineStart_lawFree, hy, hp', hnil, v]
      | succ n =>
          simp [hempty, hfield, hfield', generation, criticalOffSpineStart,
            degree_tree]
  · rw [ite_eq_right hp]
    unfold criticalDaryGlobalGoodNonkilledExitAddressMeasure
    change Measure.sum (fun n : ℕ =>
      ∑ u ∈ (generation (tree field) n).filter (fun u =>
        ((∀ k < u.length, position y field (u.take k) ≤ L) ∧
          L < position y field u) ∧
        GoodSiblingPath (sharedShiftCriticalTilt d)
          (L + 2 * Real.log κ / (sharedShiftCriticalTilt d))
          x m.1 (v ++ u)), Measure.dirac (v ++ u)) = 0
    apply Measure.sum_eq_zero.mpr
    intro n
    have hnot (u : Address) : ¬GoodSiblingPath (sharedShiftCriticalTilt d)
        (L + 2 * Real.log κ / (sharedShiftCriticalTilt d)) x m.1 (v ++ u) := by
      intro hg
      exact hp (CriticalDaryReverseExitFinite.goodSiblingPath_append_lawFree (sharedShiftCriticalTilt d)
        (L + 2 * Real.log κ / (sharedShiftCriticalTilt d)) x m.1 v u |>.mp hg).1
    simp only [hnot, and_false, Finset.filter_false, Finset.sum_empty]

/-- On the no-returning event, global-good killed and nonkilled addresses agree for every `κ`.
The full-address equality is the law-free `criticalSibling…` theorem. `_hκ` retains the
source's `κ ≥ 1` domain although the equality proof does not use it. -/
@[nolint unusedArguments]
theorem criticalDaryGlobalGoodExitAddressMeasure_eq_of_noReturning
    (d : ℕ) (hd : 2 ≤ d) {κ L x : ℝ} {K : ℕ} (_hκ : 1 ≤ κ)
    {m : CriticalMarkedField} (hm : m ∈ criticalNoReturningExitEvent L x K)
    {kj : ℕ × ℕ} (hkj : criticalWindowSibling L x K m kj) :
    criticalDaryGlobalGoodKilledExitAddressMeasure d hd κ L x m kj =
      criticalDaryGlobalGoodNonkilledExitAddressMeasure d hd κ L x m kj := by
  classical
  have h := CriticalDaryReverseExitFinite.localExitMeasure_eq_of_noReturning_lawFree hm hkj
    (GoodSiblingPath (sharedShiftCriticalTilt d)
      (L + 2 * Real.log κ / sharedShiftCriticalTilt d)
      (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) ·)
  dsimp only at h
  rw [criticalDaryGlobalGoodKilledExitAddressMeasure_eq_prefix d hd κ L x _hκ m kj,
    criticalDaryGlobalGoodNonkilledExitAddressMeasure_eq_prefix d hd κ L x _hκ m kj]
  split_ifs with hp
  · rw [CriticalDaryReverseExitFinite.tiltedGood_eq_raw_lawFree,
      CriticalDaryReverseExitFinite.nonkilledTiltedGood_eq_raw_lawFree, h]
  · rfl
open scoped Classical in

open scoped Classical in
/-- AHZ's comparison event: full and unit-good global exit addresses agree in the window. -/
def criticalDaryNonkilledWindowEvent (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | K < criticalUpperSpineTime L x m ∧ ∀ kj : ℕ × ℕ,
    criticalWindowSibling L x K m kj →
      (criticalGlobalKilledExitAddressMeasure L x m kj,
        criticalDaryGlobalGoodKilledExitAddressMeasure d hd 1 L x m kj) =
      (criticalGlobalNonkilledExitAddressMeasure L x m kj,
        criticalDaryGlobalGoodNonkilledExitAddressMeasure d hd 1 L x m kj)}

/-- No returning exits implies the full and unit-good window equality event. -/
theorem criticalDaryNoReturningExitEvent_subset_nonkilledWindowEvent
    (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) (K : ℕ) :
    criticalNoReturningExitEvent L x K ⊆ criticalDaryNonkilledWindowEvent d hd L x K := by
  intro m hm
  have hm' := (CriticalDaryReverseExitFinite.mem_noReturning_lawFree (L := L) (x := x) (K := K) (m := m)).mp hm
  refine ⟨hm'.1, fun kj hkj => ?_⟩
  apply Prod.ext
  · exact criticalSiblingExitAddressMeasure_eq_of_noReturning hm hkj
  · exact criticalDaryGlobalGoodExitAddressMeasure_eq_of_noReturning d hd
      (le_refl 1) hm hkj
/-- The critical `d`-ary retained-window comparison event is measurable. -/
theorem measurableSet_criticalDaryNonkilledWindowEvent
    (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) (K : ℕ) :
    MeasurableSet (criticalDaryNonkilledWindowEvent d hd L x K) := by
  have heq : criticalDaryNonkilledWindowEvent d hd L x K =
      criticalNoReturningExitEvent L x K := by
    apply Set.Subset.antisymm _
      (criticalDaryNoReturningExitEvent_subset_nonkilledWindowEvent d hd L x K)
    intro m hm
    apply (CriticalDaryReverseExitFinite.mem_noReturning_lawFree (L := L) (x := x) (K := K) (m := m)).mpr
    exact ⟨hm.1, fun kj hkj =>
      CriticalDaryReverseExitFinite.noReturning_of_exitEquality_lawFree kj (congrArg Prod.fst (hm.2 kj hkj))⟩
  rw [heq]
  exact CriticalDaryReverseExitFinite.measurableSet_noReturning_lawFree L x K
/-- AHZ `lemnonkilled`, for every fixed window length and nonnegative start. -/
theorem tendsto_criticalDaryNonkilledWindow_compl
    (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    Tendsto (fun L : ℝ => (criticalDaryPositiveMarkedFieldLaw d hd x
      (criticalDaryNonkilledWindowEvent d hd L x K)ᶜ).toReal) atTop (𝓝 0) := by
  let μ := criticalDaryPositiveMarkedFieldLaw d hd x
  let _ : IsProbabilityMeasure μ := criticalDaryPositiveMarkedFieldLaw_probability d hd hx
  have hg : Tendsto (fun L : ℝ => (μ (criticalDaryNonkilledWindowEvent d hd L x K)).toReal)
      atTop (𝓝 1) :=
    (tendsto_criticalDaryNoReturningExitEvent_probability d hd hx K).squeeze tendsto_const_nhds
      (fun L => ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (criticalDaryNoReturningExitEvent_subset_nonkilledWindowEvent d hd L x K)))
      (fun _ => measureReal_le_one)
  have hc : Tendsto (fun L : ℝ => 1 - (μ (criticalDaryNonkilledWindowEvent d hd L x K)).toReal)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub hg
  exact hc.congr fun L =>
    (probReal_compl_eq_one_sub (measurableSet_criticalDaryNonkilledWindowEvent d hd L x K)).symm
end BGW.BranchingRandomWalk
