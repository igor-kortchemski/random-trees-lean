/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkClock
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkFCLT
public import BGW.StableTrees.LeafConditioning.ClassicalLimits.WalkClock

/-!
# Narrow checks for the arbitrary-mark walk clock

These examples check the first-hit convention, concentration at a genuinely non-leaf mark law,
the deterministic unit-mass branch, and compatibility with the existing leaf counter.
-/

@[expose] public section

namespace BGWTest.WalkClockNarrow

open MeasureTheory ProbabilityTheory Filter
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
open scoped ENNReal Topology

noncomputable section
attribute [local instance] Classical.propDecidable

private def markedFirst (i : ℕ) : ℕ := if i = 0 then 2 else 1

/-- A mark at time zero first appears in the completed prefix of length one. -/
example : IsAMarkTime {2} 1 markedFirst 1 := by
  constructor
  · norm_num [walkACount, markedFirst]; decide
  · intro q hq
    interval_cases q
    simp [walkACount]

/-- The arbitrary-mark clock returns the witnessed time one. -/
example : aMarkTime {2} 1 markedFirst = 1 :=
  aMarkTime_eq (by
    constructor
    · norm_num [walkACount, markedFirst]; decide
    · intro q hq
      interval_cases q
      simp [walkACount])

/-- The zeroth arbitrary-mark time is zero even for a walk whose first entry is marked. -/
example : IsAMarkTime {2} 0 markedFirst 0 ∧ aMarkTime {2} 0 markedFirst = 0 := by
  have h : IsAMarkTime {2} 0 markedFirst 0 := by
    simp [IsAMarkTime, walkACount]
  exact ⟨h, aMarkTime_eq h⟩

private noncomputable def halfZeroTwo : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 2 0)

private theorem halfZeroTwo_mark_mass : halfZeroTwo.toMeasure {2} = 1 / 2 := by
  rw [halfZeroTwo, ← PMF.toMeasure_map _ _ measurable_from_top,
    Measure.map_apply measurable_from_top (measurableSet_singleton 2)]
  simp

/-- Concentration for marks at the atom `2` has deterministic centre `2`. -/
example :
    IsOe (1 / 2) fun n : ℕ =>
      (iidWalk halfZeroTwo).real {ω | (¬ ∃ k, IsAMarkTime {2} n ω k) ∨
        ∃ k, IsAMarkTime {2} n ω k ∧
          1 / (n : ℝ) ^ (1 / 4 : ℝ) < |(k : ℝ) / n - 2|} := by
  have h0 : halfZeroTwo.toMeasure {2} ≠ 0 := by rw [halfZeroTwo_mark_mass]; norm_num
  have h1 : halfZeroTwo.toMeasure {2} ≠ 1 := by rw [halfZeroTwo_mark_mass]; norm_num
  simpa [halfZeroTwo_mark_mass] using isOe_aMarkTime_ratio_deviation halfZeroTwo {2} h0 h1

/-- At unit mark mass, every `n`th mark occurs at time `n` almost surely. -/
example : ∀ᵐ ω ∂iidWalk (PMF.pure 2), ∀ n, IsAMarkTime {2} n ω n := by
  have hmass : (PMF.pure 2).toMeasure {2} = 1 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2)]
    simp
  have hex := ae_exists_aMarkTime (PMF.pure 2) {2} (by rw [hmass]; exact one_ne_zero)
  have hi : ∀ i : ℕ, ∀ᵐ ω ∂iidWalk (PMF.pure 2), ω i = 2 := by
    intro i
    have hmp := measurePreserving_eval_infinitePi
      (fun _ : ℕ => (PMF.pure 2).toMeasure) i
    have hμ : ∀ᵐ x ∂(PMF.pure 2).toMeasure, x = 2 := by
      rw [ae_iff]
      change (PMF.pure (2 : ℕ)).toMeasure ({2}ᶜ : Set ℕ) = 0
      rw [PMF.toMeasure_apply_eq_zero_iff _ (measurableSet_singleton 2).compl]
      simp
    exact hmp.quasiMeasurePreserving.ae hμ
  filter_upwards [hex, ae_all_iff.2 hi] with ω hω hexω n
  obtain ⟨k, hk⟩ := hω n
  have hn : IsAMarkTime {2} n ω n := by
    constructor
    · simp [walkACount, hexω]
    · intro q hq
      simp [walkACount, hexω, hq]
  simpa only [hk.unique hn] using hk

/-- Recoding the leaf set recovers the existing leaf counter. -/
example (ω : ℕ → ℕ) (k : ℕ) :
    walkLeafCount (markIndicator {0} ω) k = walkLeafCount ω k := by
  rw [walkLeafCount_markIndicator]
  simp [walkACount, walkLeafCount]

/-- Recoding the leaf set recovers the existing first-hit predicate. -/
example (n : ℕ) (ω : ℕ → ℕ) (k : ℕ) :
    IsMarkTime n (markIndicator {0} ω) k ↔ IsMarkTime n ω k := by
  rw [isMarkTime_indicator_iff]
  simp [IsAMarkTime, IsMarkTime, walkACount, walkLeafCount]

end
end BGWTest.WalkClockNarrow

namespace BGWTest.ClockedWalkNarrow

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.StableTrees.Attraction BGW.Probability.RandomWalk
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
open scoped ENNReal Topology

noncomputable section

/-- The fair offspring law on `0` and `2`, encoded directly as a finite PMF. -/
private noncomputable def acceptanceBinaryPMF : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 2 0)

private theorem acceptanceBinary_critical : IsCritical acceptanceBinaryPMF := by
  have hmass (j : ℕ) : acceptanceBinaryPMF j =
      if j = 0 then 1 / 2 else if j = 2 then 1 / 2 else 0 := by
    cases j with
    | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
    | succ j =>
      cases j with
      | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
      | succ j =>
        cases j with
        | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
        | succ j => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
  change ∑' k : ℕ, (k : ℝ≥0∞) * acceptanceBinaryPMF k = 1
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [hmass]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro k hk
    have hk0 : k ≠ 0 := by simpa using fun h => hk (by simp [h])
    have hk2 : k ≠ 2 := by simpa using fun h => hk (by simp [h])
    simp [hmass, hk0, hk2]

private theorem acceptanceBinary_nondegenerate : acceptanceBinaryPMF 1 ≠ 1 := by
  simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem acceptanceBinary_memLp :
    MemLp (fun j : ℕ => (j : ℝ)) 2 acceptanceBinaryPMF.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [Scalar.ae_toMeasure_ne_zero (μ := acceptanceBinaryPMF)] with k hk
  have hmass : acceptanceBinaryPMF k =
      if k = 0 then 1 / 2 else if k = 2 then 1 / 2 else 0 := by
    cases k with
    | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
    | succ k =>
      cases k with
      | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
      | succ k =>
        cases k with
        | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
        | succ k => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
  have hk2 : k ≤ 2 := by
    by_contra h
    apply hk
    simp [hmass, show k ≠ 0 by omega, show k ≠ 2 by omega]
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  exact_mod_cast hk2

private theorem acceptanceBinary_full_mass : acceptanceBinaryPMF.toMeasure {0, 2} = 1 := by
  have hmass (j : ℕ) : acceptanceBinaryPMF j =
      if j = 0 then 1 / 2 else if j = 2 then 1 / 2 else 0 := by
    cases j with
    | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
    | succ j =>
      cases j with
      | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
      | succ j =>
        cases j with
        | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
        | succ j => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
  rw [show ({0, 2} : Set ℕ) = {0} ∪ {2} by rfl,
    measure_union (by simp : Disjoint ({0} : Set ℕ) {2}) MeasurableSet.of_discrete,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2)]
  norm_num [hmass]
  simpa only [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞))

private theorem acceptanceBinary_markSet_ne_univ : ({0, 2} : Set ℕ) ≠ Set.univ := by
  intro h
  have hmem : (1 : ℕ) ∈ ({0, 2} : Set ℕ) := h.symm ▸ Set.mem_univ 1
  norm_num at hmem

private theorem acceptanceBinary_two_mass : acceptanceBinaryPMF.toMeasure {2} = 1 / 2 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2)]
  simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

/-- The canonical `θ = 2` real-attraction premise, with
`B = norming (stepLaw acceptanceBinaryPMF) 2`, holds for the fair binary PMF supported on
`{0,2}`. -/
private theorem acceptanceBinary_real_attraction :
    IsRealStableAttracted (realOffspringStepLaw acceptanceBinaryPMF) 2
      (norming (stepLaw acceptanceBinaryPMF) 2) := by
  exact (Attraction.stableDomain_norming_finiteVariance acceptanceBinary_critical
    acceptanceBinary_nondegenerate acceptanceBinary_memLp).isRealStableAttracted

/-- The shared supplier applies directly to the identity clock at unit rate. -/
example {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (walkLawPM acceptanceBinaryPMF).map
      (_root_.BGW.StableTrees.LeafConditioning.ClassicalLimits.ClockedWalk.clockedPath
        (fun (m : ℕ) (_ : ℕ → ℕ) => m) (1 : ℝ)
        (norming (stepLaw acceptanceBinaryPMF) 2) n ha)) atTop
      (𝓝 (stableProcessLaw 2 a)) := by
  apply ClassicalLimits.ClockedWalk.tendsto_walkLawPM_map_clockedPath
    (fun _ => measurable_const) (by norm_num) ?_ acceptanceBinary_real_attraction ha
  filter_upwards [] with ω
  have h : Tendsto (fun m : ℕ => (m : ℝ) / m) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    simp [div_self hmR]
  simpa using h

/-- The shared supplier applies directly to the doubled clock, with parameter `p = 1 / 2` and
clock ratio `2`. -/
example {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (walkLawPM acceptanceBinaryPMF).map
      (_root_.BGW.StableTrees.LeafConditioning.ClassicalLimits.ClockedWalk.clockedPath
        (fun (m : ℕ) (_ : ℕ → ℕ) => 2 * m) (1 / 2 : ℝ)
        (norming (stepLaw acceptanceBinaryPMF) 2) n ha)) atTop
      (𝓝 (stableProcessLaw 2 a)) := by
  apply ClassicalLimits.ClockedWalk.tendsto_walkLawPM_map_clockedPath
    (fun _ => measurable_const) (by norm_num) ?_ acceptanceBinary_real_attraction ha
  filter_upwards [] with ω
  have h : Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ) / m) atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hmR]
  convert h using 1 ; norm_num

/-- Almost surely, the all-marked first hit and natural-valued clock are `n` for every `n`. -/
example :
    ∀ᵐ ω ∂iidWalk acceptanceBinaryPMF, ∀ n : ℕ,
      IsAMarkTime {0, 2} n ω n ∧ aMarkTime {0, 2} n ω = n := by
  filter_upwards [ae_all_marked acceptanceBinaryPMF {0, 2}
    acceptanceBinary_full_mass] with ω hω n
  have hk := isAMarkTime_of_forall_mem hω n
  exact ⟨hk, aMarkTime_eq hk⟩

/-- At unit mark mass the full missing-hit-or-deviation event is null for every positive `n`. -/
example {n : ℕ} (hn : 0 < n) :
    (iidWalk acceptanceBinaryPMF).real {ω |
      (¬ ∃ k, IsAMarkTime {0, 2} n ω k) ∨
        ∃ k, IsAMarkTime {0, 2} n ω k ∧
          1 / (n : ℝ) ^ (1 / 4 : ℝ) < |(k : ℝ) / n - 1|} = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).2
  have hae : ∀ᵐ ω ∂iidWalk acceptanceBinaryPMF,
      ¬ ((¬ ∃ k, IsAMarkTime {0, 2} n ω k) ∨
        ∃ k, IsAMarkTime {0, 2} n ω k ∧
          1 / (n : ℝ) ^ (1 / 4 : ℝ) < |(k : ℝ) / n - 1|) := by
    filter_upwards [ae_all_marked acceptanceBinaryPMF {0, 2}
      acceptanceBinary_full_mass] with ω hω
    rintro (hmissing | ⟨k, hk, hdev⟩)
    · exact hmissing ⟨n, isAMarkTime_of_forall_mem hω n⟩
    · have hkn : k = n := hk.unique (isAMarkTime_of_forall_mem hω n)
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [hkn, div_self hnR] at hdev
      norm_num at hdev
      exact (not_lt_of_ge (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hdev
  simpa only [not_not] using ae_iff.mp hae

/-- The full-mark test case applies the marked FCLT with canonical `θ = 2` norming. -/
example {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (walkLawPM acceptanceBinaryPMF).map
      (aClockPath {0, 2} (1 : ℝ) (norming (stepLaw acceptanceBinaryPMF) 2) n ha)) atTop
      (𝓝 (stableProcessLaw 2 a)) := by
  have hA : acceptanceBinaryPMF.toMeasure {0, 2} ≠ 0 := by
    rw [acceptanceBinary_full_mass]
    exact one_ne_zero
  simpa only [acceptanceBinary_full_mass, ENNReal.toReal_one] using
    clocked_walk_tendsto acceptanceBinaryPMF {0, 2} hA acceptanceBinary_real_attraction ha

/-- At degree-two marks the full deviation estimate has the nondegenerate centre `2`. -/
example :
    IsOe (1 / 2) fun n : ℕ =>
      (iidWalk acceptanceBinaryPMF).real {ω | (¬ ∃ k, IsAMarkTime {2} n ω k) ∨
        ∃ k, IsAMarkTime {2} n ω k ∧
          1 / (n : ℝ) ^ (1 / 4 : ℝ) < |(k : ℝ) / n - 2|} := by
  have hA : acceptanceBinaryPMF.toMeasure {2} ≠ 0 := by
    rw [acceptanceBinary_two_mass]
    norm_num
  simpa [acceptanceBinary_two_mass] using
    (isOe_aMarkTime_ratio_deviation_all acceptanceBinaryPMF {2} hA)

/-- The degree-two test case also applies the canonical clocked FCLT. -/
example {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (walkLawPM acceptanceBinaryPMF).map
      (aClockPath {2} (1 / 2 : ℝ) (norming (stepLaw acceptanceBinaryPMF) 2) n ha)) atTop
      (𝓝 (stableProcessLaw 2 a)) := by
  have hA : acceptanceBinaryPMF.toMeasure {2} ≠ 0 := by
    rw [acceptanceBinary_two_mass]
    norm_num
  simpa [acceptanceBinary_two_mass] using
    (clocked_walk_tendsto acceptanceBinaryPMF {2} hA acceptanceBinary_real_attraction ha)

/-- Singleton measure evaluation bridges the marked and leaf FCLT parameters. -/
example :
    (acceptanceBinaryPMF.toMeasure {0}).toReal = (acceptanceBinaryPMF 0).toReal := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]

/-- Leaf specialization identifies both clocks, with no positivity or first-hit side condition. -/
example (ω : ℕ → ℕ) (u : ℝ) : aClock {0} ω u = leafClock ω u := by
  exact aClock_singleton_zero ω u

/-- Leaf specialization identifies both path definitions at the same deterministic parameters. -/
example (p : ℝ) (B : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    aClockPath {0} p B n ha = leafClockPath p B n ha := by
  exact aClockPath_singleton_zero p B n ha

/-- The leaf FCLT applies with the same fair-binary attraction witness. -/
example {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (walkLawPM acceptanceBinaryPMF).map
      (leafClockPath (acceptanceBinaryPMF 0).toReal
        (norming (stepLaw acceptanceBinaryPMF) 2) n ha)) atTop
      (𝓝 (stableProcessLaw 2 a)) := by
  exact ClassicalLimits.WalkClock.tendsto_walkLawPM_map_leafClockPath
    acceptanceBinary_critical acceptanceBinary_nondegenerate acceptanceBinary_real_attraction ha

end
end BGWTest.ClockedWalkNarrow
