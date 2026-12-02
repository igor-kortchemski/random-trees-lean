/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Notation
import BGW.BranchingRandomWalk.CriticalBinaryReverseExit
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxWalk
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxTransform

/-!
# Narrow consumer for critical binary reverse exits

This consumer checks the ordinary-import public interface and the elementary root-path identities.
It also proves the positive-mass walk fixtures through public lemmas only:
a nonconstant reverse test on a positive-mass history event at `x = 0`, `L = 2`, `K = 1`, and a
negative second step before the first strict exit at time three at `x = 0`, `L = 2`, `K = 2`.
The ordinary imports `CriticalBinaryReverseExitLhutEstimatesAuxWalk` and
`CriticalBinaryReverseExitLhutEstimatesAuxTransform` supply the explicit positive-walk weight and
the measurability of the marked increments. The fixtures that must unfold hidden bodies (returning
and no-returning fields, presence and inactive coordinates, window goodness and the ratio values)
are in `BGWTest/CriticalBinaryReverseExitFixtures.lean`.
-/

public section

open BGW.BranchingRandomWalk Filter MeasureTheory
open scoped Topology

/-- The discrete address structure used by the public exit-address map statements. -/
local instance : MeasurableSpace (List ℕ) := ⊤

example {L x : ℝ} (hLx : L < x) (ξ : ℕ → ℝ) :
    strictAboveOvershoot L x ξ = x - L :=
  strictAboveOvershoot_of_root hLx ξ

example (L x : ℝ) (ω : ReproductionField) :
    highBarrierOvershootMeasure L x ω =
      (highBarrierExitAddressMeasure L x ω).map (fun u => position x ω u - L) :=
  highBarrierOvershootMeasure_eq_map L x ω

example :
    Tendsto (fun L : ℝ => (criticalPositiveMarkedFieldLaw 0
      (criticalNoReturningExitEvent L 0 0)).toReal) atTop (𝓝 1) :=
  tendsto_criticalNoReturningExitEvent_probability (le_refl 0) 0

example :
    Tendsto (fun L : ℝ => (criticalPositiveMarkedFieldLaw 1
      (criticalNoReturningExitEvent L 1 1)).toReal) atTop (𝓝 1) :=
  tendsto_criticalNoReturningExitEvent_probability zero_le_one 1

noncomputable section

open BGW.LocallyFinite ProbabilityTheory
open scoped BigOperators ENNReal

/-! ## Marked conditioning -/

/-- A nonconstant bounded observation of the overshoot. -/
private def acceptanceTest (p : ℝ × (Fin 1 → ℝ)) : ℝ := if p.1 ≤ 1 / 2 then 1 else 0

private theorem measurable_acceptanceTest : Measurable acceptanceTest :=
  measurable_const.piecewise (measurableSet_le measurable_fst measurable_const) measurable_const

private theorem abs_acceptanceTest (p : ℝ × (Fin 1 → ℝ)) : |acceptanceTest p| ≤ 1 := by
  unfold acceptanceTest
  split <;> norm_num

example : acceptanceTest (0, fun _ => 0) ≠ acceptanceTest (1, fun _ => 0) := by
  norm_num [acceptanceTest]

/-- Marked conditioning is used on an eventually positive-mass history event, with a
nonconstant integrable observation. -/
private theorem marked_conditioning_acceptance :
    ∀ᶠ L : ℝ in atTop,
      (∫ m in markedStrictAboveHistoryEvent L 0 1,
        acceptanceTest (markedStrictAboveReverseExit L 0 1 m)
          ∂criticalPositiveMarkedFieldLaw 0) =
      criticalMarkedReverseExitConditionalExpectation L 0 1 acceptanceTest *
        (criticalPositiveMarkedFieldLaw 0
          (markedStrictAboveHistoryEvent L 0 1)).toReal := by
  let μ := criticalPositiveMarkedFieldLaw 0
  let _ : IsProbabilityMeasure μ := criticalPositiveMarkedFieldLaw_probability (le_refl 0)
  filter_upwards [eventually_markedStrictAboveHistoryMass_pos (le_refl 0) 1] with L hmass
  have hm : Measurable (fun m => acceptanceTest (markedStrictAboveReverseExit L 0 1 m)) :=
    measurable_acceptanceTest.comp (measurable_markedStrictAboveReverseExit L 0 1)
  have hi : Integrable (fun m => acceptanceTest (markedStrictAboveReverseExit L 0 1 m)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun m => abs_acceptanceTest _)
  exact integral_eq_markedStrictAboveConditionalExpectation_mul hmass
    (measure_ne_top _ _) hi.integrableOn

/-! ## Positive mass of walk cylinders -/

private theorem stepLaw_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < criticalBinaryStepLaw (Set.Ioo a b) := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [hmean]
  have hlaw := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac 2) hm
  simp only [hmean, ENNReal.toReal_ofNat] at hlaw
  have hc : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  rw [criticalBinaryStepLaw]
  unfold sharedShiftCriticalBinaryLaw
  rw [hlaw, withDensity_apply _ measurableSet_Ioo, lintegral_pos_iff_support (by fun_prop)]
  have hs : Function.support (fun u : ℝ => ENNReal.ofReal (sharedShiftCriticalRate 2 * 2 /
      (1 + sharedShiftCriticalRate 2) *
        Real.exp (-(1 + sharedShiftCriticalRate 2) * |u| / 2))) = Set.univ := by
    ext u
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, Set.mem_univ,
      iff_true]
    positivity
  rw [hs, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
  simpa using hab

/-- A finite cylinder of open step windows. -/
private def cyl (n : ℕ) (a b : ℕ → ℝ) : Set (ℕ → ℝ) := {ξ | ∀ i < n, ξ i ∈ Set.Ioo (a i) (b i)}

private theorem cyl_eq_pi (n : ℕ) (a b : ℕ → ℝ) :
    cyl n a b = Set.pi (Finset.range n : Set ℕ) (fun i => Set.Ioo (a i) (b i)) := by
  ext ξ
  simp [cyl]

private theorem measurableSet_cyl (n : ℕ) (a b : ℕ → ℝ) : MeasurableSet (cyl n a b) := by
  rw [cyl_eq_pi]
  exact MeasurableSet.pi (Set.to_countable _) fun i _ => measurableSet_Ioo

private theorem infinitePi_cyl_pos (n : ℕ) (a b : ℕ → ℝ) (hab : ∀ i, a i < b i) :
    0 < Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) (cyl n a b) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  rw [cyl_eq_pi, Measure.infinitePi_pi (μ := fun _ : ℕ => criticalBinaryStepLaw)
    (s := Finset.range n) (t := fun i => Set.Ioo (a i) (b i)) (fun i _ => measurableSet_Ioo)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (stepLaw_Ioo_pos (hab i)).ne')

private theorem weight_ge_one {y : ℝ} (hy : 0 ≤ y) : 1 ≤ criticalPositiveWalkWeight y := by
  rw [LhutOcc.positiveWalkWeight_eq hy]
  have h : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  have : 0 ≤ (1 + sharedShiftCriticalRate 2) * y / 2 := by positivity
  linarith

private theorem weight_le {y B : ℝ} (hy : 0 ≤ y) (hyB : y ≤ B) :
    criticalPositiveWalkWeight y ≤ 1 + (1 + sharedShiftCriticalRate 2) * B / 2 := by
  rw [LhutOcc.positiveWalkWeight_eq hy]
  have h : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  have : (1 + sharedShiftCriticalRate 2) * y ≤ (1 + sharedShiftCriticalRate 2) * B :=
    mul_le_mul_of_nonneg_left hyB (by linarith)
  linarith

/-- A cylinder of open step windows along which the zero-start walk stays nonnegative and
bounded has positive mass under every zero-start positive-walk transform. -/
private theorem transform_cyl_pos {Q : Measure (ℕ → ℝ)}
    (hQ : IsCriticalPositiveWalkTransform Q 0) (n : ℕ) (a b : ℕ → ℝ)
    (hab : ∀ i, a i < b i) (B : ℝ) (hB0 : 0 ≤ B)
    (hnn : ∀ ξ ∈ cyl (n + 1) a b, ∀ k ≤ n + 1, 0 ≤ walkPositions 0 ξ k)
    (hB : ∀ ξ ∈ cyl (n + 1) a b, walkPositions 0 ξ (n + 1) ≤ B) :
    0 < Q (cyl (n + 1) a b) := by
  let _ : IsProbabilityMeasure Q := hQ.1
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let P := Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
  let C := cyl (n + 1) a b
  have hC : MeasurableSet C := measurableSet_cyl _ _ _
  let A : Set (Fin (n + 1 + 1) → ℝ) :=
    {p | ∀ i : Fin (n + 1), p i.succ - p i.castSucc ∈ Set.Ioo (a i) (b i)}
  have hA : MeasurableSet A := by
    have : A = ⋂ i : Fin (n + 1),
        (fun p : Fin (n + 1 + 1) → ℝ => p i.succ - p i.castSucc) ⁻¹' Set.Ioo (a i) (b i) := by
      ext p
      simp [A]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (by fun_prop)
  let g : (Fin (n + 1 + 1) → ℝ) → ℝ := A.indicator 1
  have hg : Measurable g := measurable_one.indicator hA
  have hgb : ∃ C : ℝ, ∀ y, |g y| ≤ C := ⟨1, fun y => by
    by_cases hy : y ∈ A <;> simp [g, hy]⟩
  have hgC (ξ : ℕ → ℝ) :
      g (fun i : Fin (n + 1 + 1) => walkPositions 0 ξ i.val) = C.indicator 1 ξ := by
    have hiff : (fun i : Fin (n + 1 + 1) => walkPositions 0 ξ i.val) ∈ A ↔ ξ ∈ C := by
      simp only [A, C, cyl, Set.mem_ofPred_eq, Fin.val_succ, Fin.val_castSucc,
        walkPositions_succ, add_sub_cancel_left]
      exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
    by_cases hξ : ξ ∈ C
    · simp [g, hξ, hiff.mpr hξ]
    · simp [g, hξ, mt hiff.mp hξ]
  have hL : ∫ ξ, g (fun i : Fin (n + 1 + 1) => walkPositions 0 ξ i.val) ∂Q = Q.real C := by
    simp only [hgC]
    exact integral_indicator_one hC
  let W : (ℕ → ℝ) → ℝ := fun ξ => criticalPositiveWalkWeight (walkPositions 0 ξ (n + 1))
  have hW0 : criticalPositiveWalkWeight 0 = 1 := by
    rw [LhutOcc.positiveWalkWeight_eq le_rfl]
    ring
  have key : Q.real C = ∫ ξ, C.indicator W ξ ∂P := by
    rw [← hL, hQ.2 (n + 1) g hg hgb, hW0, div_one]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    by_cases hξ : ξ ∈ C
    · simp only [hgC, Set.indicator_of_mem hξ, Pi.one_apply, mul_one, W]
      rw [ite_eq_left (hnn ξ hξ)]
    · simp only [hgC, Set.indicator_of_notMem hξ, mul_zero]
  have hWm : Measurable W :=
    LhutOcc.measurable_positiveWalkWeight.comp (measurable_walkPositions 0 (n + 1))
  have hc : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  have hWi : Integrable (C.indicator W) P := by
    refine Integrable.mono' (integrable_const (1 + (1 + sharedShiftCriticalRate 2) * B / 2))
      (hWm.indicator hC).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    by_cases hξ : ξ ∈ C
    · have h0 := hnn ξ hξ (n + 1) le_rfl
      have h1 := weight_ge_one h0
      simp only [Set.indicator_of_mem hξ, W, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤
          criticalPositiveWalkWeight (walkPositions 0 ξ (n + 1)))]
      exact weight_le h0 (hB ξ hξ)
    · have hB1 : 0 ≤ 1 + (1 + sharedShiftCriticalRate 2) * B / 2 := by positivity
      simp [hξ, hB1]
  have hP : 0 < P.real C := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (infinitePi_cyl_pos _ _ _ hab).ne' (measure_ne_top _ _)
  have hle : P.real C ≤ ∫ ξ, C.indicator W ξ ∂P := by
    rw [← integral_indicator_one hC]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hC) hWi fun ξ => ?_
    by_cases hξ : ξ ∈ C
    · simp only [Set.indicator_of_mem hξ, Pi.one_apply, W]
      exact weight_ge_one (hnn ξ hξ (n + 1) le_rfl)
    · simp [hξ]
  have hQpos : 0 < Q.real C := by rw [key]; linarith
  exact (ENNReal.toReal_pos_iff.mp hQpos).1

/-- Positive marked mass of an increment cylinder, through the public increment transform. -/
private theorem marked_cyl_pos (n : ℕ) (a b : ℕ → ℝ) (hab : ∀ i, a i < b i) (B : ℝ)
    (hB0 : 0 ≤ B) (hnn : ∀ ξ ∈ cyl (n + 1) a b, ∀ k ≤ n + 1, 0 ≤ walkPositions 0 ξ k)
    (hB : ∀ ξ ∈ cyl (n + 1) a b, walkPositions 0 ξ (n + 1) ≤ B) :
    0 < criticalPositiveMarkedFieldLaw 0
      (criticalMarkedIncrements 0 ⁻¹' cyl (n + 1) a b) := by
  have hQ := isCriticalPositiveWalkTransform_criticalMarkedLaw_map_increments (le_refl (0 : ℝ))
  have hpos := transform_cyl_pos hQ n a b hab B hB0 hnn hB
  rwa [Measure.map_apply (LhutTransform.measurable_markedIncrements 0)
    (measurableSet_cyl _ _ _)] at hpos

private theorem firstStrictAbove_eq_of {L : ℝ} {S : ℕ → ℝ} {n : ℕ} (hn : L < S n)
    (hlt : ∀ k < n, S k ≤ L) : firstStrictAbove L S = (n : ℕ∞) := by
  rw [firstStrictAbove_eq_hittingAfter]
  refine le_antisymm (MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le n) hn) ?_
  apply le_of_not_gt
  intro h
  obtain ⟨j, ⟨_, hj⟩, hmem⟩ := MeasureTheory.hittingAfter_lt_iff.mp h
  exact (not_lt_of_ge (hlt j (by exact_mod_cast hj))) hmem

/-- A marked path whose increments exit strictly above `L` at time `n > K`. -/
private theorem marked_hit {L : ℝ} {K n : ℕ} {m : CriticalMarkedField} (hKn : K < n)
    (hn : L < walkPositions 0 (criticalMarkedIncrements 0 m) n)
    (hlt : ∀ k < n, walkPositions 0 (criticalMarkedIncrements 0 m) k ≤ L) :
    m ∈ markedStrictAboveHistoryEvent L 0 K ∧
      firstStrictAbove L (criticalMarkedPath 0 m) = (n : ℕ∞) ∧
      markedStrictAboveReverseExit L 0 K m =
        (walkPositions 0 (criticalMarkedIncrements 0 m) n - L,
          fun j : Fin K => walkPositions 0 (criticalMarkedIncrements 0 m) n -
            walkPositions 0 (criticalMarkedIncrements 0 m) (n - (j.val + 1))) := by
  have hτ := firstStrictAbove_eq_of hn hlt
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_markedStrictAboveHistoryEvent, ← walkPositions_criticalMarkedIncrements, hτ]
    exact_mod_cast hKn
  · rw [← walkPositions_criticalMarkedIncrements, hτ]
  · rw [markedStrictAboveReverseExit_eq_strictAboveReverseExit]
    exact strictAboveReverseExit_eq_of_hit L 0 K n _ hτ hKn.le

/-! ## A nonconstant positive-mass reverse test at `x = 0`, `L = 2`, `K = 1` -/

/-- A continuous tent test centred at overshoot `1` and reverse increment `2`. -/
private def tentTest (p : ℝ × (Fin 1 → ℝ)) : ℝ := max 0 (1 - |p.1 - 1| - |p.2 0 - 2|)

private theorem continuous_tentTest : Continuous tentTest := by
  unfold tentTest
  fun_prop

private theorem tentTest_mem (p : ℝ × (Fin 1 → ℝ)) : 0 ≤ tentTest p ∧ tentTest p ≤ 1 := by
  unfold tentTest
  exact ⟨le_max_left _ _, max_le zero_le_one
    (by linarith [abs_nonneg (p.1 - 1), abs_nonneg (p.2 0 - 2)])⟩

/-- The tent is an admissible reverse-exit test, so the common limit law applies to it. -/
private theorem tentTest_reverseExitTest : ReverseExitTest 1 tentTest := by
  refine (reverseExitTest_iff 1 tentTest).mpr ⟨continuous_tentTest.measurable,
    ⟨1, fun p => ?_⟩, fun z _ => ?_⟩
  · rw [abs_of_nonneg (tentTest_mem p).1]
    exact (tentTest_mem p).2
  · refine Set.Countable.mono (fun t ht => ?_) Set.countable_empty
    exact (ht.2 (continuous_tentTest.comp (by fun_prop : Continuous fun t : ℝ => (t, z))
      ).continuousAt).elim

private theorem tentTest_nonconstant :
    tentTest (1, fun _ => 2) = 1 ∧ tentTest (0, fun _ => 0) = 0 := by
  norm_num [tentTest]

/-- Steps near `(1, 2)`: the exit is at time two, with overshoot near `1` and reverse
increment near `2`. -/
private def nearA : ℕ → ℝ := fun i => if i = 0 then 0.9 else 1.9
private def farA : ℕ → ℝ := fun i => if i = 0 then 1.1 else 2.1
/-- Steps near `(1/2, 3)`: the exit is again at time two, where the tent vanishes. -/
private def nearB : ℕ → ℝ := fun i => if i = 0 then 0.4 else 2.9
private def farB : ℕ → ℝ := fun i => if i = 0 then 0.6 else 3.1

private theorem cyl_two {a b : ℕ → ℝ} {ξ : ℕ → ℝ} (h : ξ ∈ cyl 2 a b) :
    ξ 0 ∈ Set.Ioo (a 0) (b 0) ∧ ξ 1 ∈ Set.Ioo (a 1) (b 1) :=
  ⟨h 0 (by norm_num), h 1 (by norm_num)⟩

private theorem walk_two (ξ : ℕ → ℝ) : walkPositions 0 ξ 1 = ξ 0 ∧
    walkPositions 0 ξ 2 = ξ 0 + ξ 1 := by
  constructor <;> simp [walkPositions_succ]

private theorem nonneg_two {a b : ℕ → ℝ} (ha : 0 ≤ a 0 ∧ 0 ≤ a 1) :
    ∀ ξ ∈ cyl (1 + 1) a b, ∀ k ≤ 1 + 1, 0 ≤ walkPositions 0 ξ k := by
  intro ξ hξ k hk
  obtain ⟨h0, h1⟩ := cyl_two hξ
  obtain ⟨w1, w2⟩ := walk_two ξ
  interval_cases k
  · simp
  · rw [w1]; linarith [h0.1]
  · rw [w2]; linarith [h0.1, h1.1]

/-- The history event at `x = 0`, `L = 2`, `K = 1` has positive marked mass, and the tent
test takes two different values on two positive-mass parts of it. -/
private theorem tent_positive_mass_nonconstant :
    0 < criticalPositiveMarkedFieldLaw 0 (markedStrictAboveHistoryEvent 2 0 1 ∩
        {m | 1 / 2 < tentTest (markedStrictAboveReverseExit 2 0 1 m)}) ∧
      0 < criticalPositiveMarkedFieldLaw 0 (markedStrictAboveHistoryEvent 2 0 1 ∩
        {m | tentTest (markedStrictAboveReverseExit 2 0 1 m) = 0}) := by
  constructor
  · refine lt_of_lt_of_le (marked_cyl_pos 1 nearA farA (fun i => by
      unfold nearA farA; split_ifs <;> norm_num) 4 (by norm_num)
      (nonneg_two (by norm_num [nearA])) (fun ξ hξ => ?_)) (measure_mono fun m hm => ?_)
    · obtain ⟨h0, h1⟩ := cyl_two hξ
      rw [(walk_two ξ).2]
      norm_num [nearA, farA] at h0 h1
      linarith [h0.2, h1.2]
    · obtain ⟨h0, h1⟩ := cyl_two hm
      obtain ⟨w1, w2⟩ := walk_two (criticalMarkedIncrements 0 m)
      norm_num [nearA, farA] at h0 h1
      obtain ⟨hH, -, hobs⟩ := marked_hit (L := 2) (K := 1) (n := 2) (m := m) (by norm_num)
        (by rw [w2]; linarith) (fun k hk => by
          interval_cases k
          · simp
          · rw [w1]; linarith)
      refine ⟨hH, ?_⟩
      change 1 / 2 < tentTest (markedStrictAboveReverseExit 2 0 1 m)
      rw [hobs]
      simp only [tentTest, Fin.val_zero, w2, w1, zero_add, Nat.reduceSub]
      have e1 : |criticalMarkedIncrements 0 m 0 + criticalMarkedIncrements 0 m 1 - 2 - 1| <
          0.2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have e2 : |criticalMarkedIncrements 0 m 0 + criticalMarkedIncrements 0 m 1 -
          criticalMarkedIncrements 0 m 0 - 2| < 0.1 :=
        abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      exact lt_max_of_lt_right (by linarith)
  · refine lt_of_lt_of_le (marked_cyl_pos 1 nearB farB (fun i => by
      unfold nearB farB; split_ifs <;> norm_num) 4 (by norm_num)
      (nonneg_two (by norm_num [nearB])) (fun ξ hξ => ?_)) (measure_mono fun m hm => ?_)
    · obtain ⟨h0, h1⟩ := cyl_two hξ
      rw [(walk_two ξ).2]
      norm_num [nearB, farB] at h0 h1
      linarith [h0.2, h1.2]
    · obtain ⟨h0, h1⟩ := cyl_two hm
      obtain ⟨w1, w2⟩ := walk_two (criticalMarkedIncrements 0 m)
      norm_num [nearB, farB] at h0 h1
      obtain ⟨hH, -, hobs⟩ := marked_hit (L := 2) (K := 1) (n := 2) (m := m) (by norm_num)
        (by rw [w2]; linarith) (fun k hk => by
          interval_cases k
          · simp
          · rw [w1]; linarith)
      refine ⟨hH, ?_⟩
      change tentTest (markedStrictAboveReverseExit 2 0 1 m) = 0
      rw [hobs]
      simp only [tentTest, Fin.val_zero, w2, w1, zero_add, Nat.reduceSub]
      have e1 := le_abs_self (criticalMarkedIncrements 0 m 0 + criticalMarkedIncrements 0 m 1 -
        2 - 1)
      have e2 := le_abs_self (criticalMarkedIncrements 0 m 0 + criticalMarkedIncrements 0 m 1 -
        criticalMarkedIncrements 0 m 0 - 2)
      exact max_eq_left (by linarith)

/-- Marked conditioning at the concrete barrier `L = 2`: the history mass is positive, the
normalization identity applies, and the conditional expectation of the tent is positive. -/
private theorem tent_conditioning :
    0 < (criticalPositiveMarkedFieldLaw 0 (markedStrictAboveHistoryEvent 2 0 1)).toReal ∧
      (∫ m in markedStrictAboveHistoryEvent 2 0 1,
          tentTest (markedStrictAboveReverseExit 2 0 1 m) ∂criticalPositiveMarkedFieldLaw 0) =
        criticalMarkedReverseExitConditionalExpectation 2 0 1 tentTest *
          (criticalPositiveMarkedFieldLaw 0 (markedStrictAboveHistoryEvent 2 0 1)).toReal ∧
      0 < criticalMarkedReverseExitConditionalExpectation 2 0 1 tentTest := by
  let μ := criticalPositiveMarkedFieldLaw 0
  let _ : IsProbabilityMeasure μ := criticalPositiveMarkedFieldLaw_probability (le_refl 0)
  let H := markedStrictAboveHistoryEvent 2 0 1
  let G := fun m => tentTest (markedStrictAboveReverseExit 2 0 1 m)
  have hH : MeasurableSet H := measurableSet_markedStrictAboveHistoryEvent 2 0 1
  have hGm : Measurable G :=
    continuous_tentTest.measurable.comp (measurable_markedStrictAboveReverseExit 2 0 1)
  have hGi : Integrable G μ := Integrable.of_bound hGm.aestronglyMeasurable 1
    (ae_of_all _ fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tentTest_mem _).1]
      exact (tentTest_mem _).2)
  let R := H ∩ {m | 1 / 2 < G m}
  have hR : MeasurableSet R := hH.inter (measurableSet_lt measurable_const hGm)
  have hRpos : 0 < μ R := tent_positive_mass_nonconstant.1
  have hmass : 0 < (μ H).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le hRpos (measure_mono Set.inter_subset_left)).ne'
      (measure_ne_top _ _)
  have hid := integral_eq_markedStrictAboveConditionalExpectation_mul hmass
    (measure_ne_top _ _) hGi.integrableOn
  have hlow : 1 / 2 * μ.real R ≤ ∫ m in R, G m ∂μ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hGi.integrableOn hR
      fun m hm => hm.2.le
  have hsub : ∫ m in R, G m ∂μ ≤ ∫ m in H, G m ∂μ :=
    setIntegral_mono_set hGi.integrableOn (ae_of_all _ fun m => (tentTest_mem _).1)
      (Set.inter_subset_left.eventuallyLE)
  have hRreal : 0 < μ.real R := ENNReal.toReal_pos hRpos.ne' (measure_ne_top _ _)
  have hint : 0 < ∫ m in H, G m ∂μ := by linarith
  refine ⟨hmass, hid, ?_⟩
  have : 0 < criticalMarkedReverseExitConditionalExpectation 2 0 1 tentTest * (μ H).toReal := by
    rw [← hid]
    exact hint
  exact pos_of_mul_pos_left this hmass.le

/-! ## A negative second step before the exit at time three -/

/-- Steps near `(1, -1/2, 2)`. -/
private def nearN : ℕ → ℝ := fun i => if i = 0 then 0.9 else if i = 1 then -0.6 else 1.9
private def farN : ℕ → ℝ := fun i => if i = 0 then 1.1 else if i = 1 then -0.4 else 2.1

private theorem walk_three (ξ : ℕ → ℝ) : walkPositions 0 ξ 1 = ξ 0 ∧
    walkPositions 0 ξ 2 = ξ 0 + ξ 1 ∧ walkPositions 0 ξ 3 = ξ 0 + ξ 1 + ξ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [walkPositions_succ]

/-- At `x = 0`, `L = 2`, `K = 2`, steps near `(1, -1/2, 2)` have positive marked mass. They
exit first at time three with positive overshoot and nonnegative reverse partial sums, and the
second step is negative. It is the difference of the second and first reverse partial sums,
which `CriticalBinaryReverseExitFixtures` identifies with the second selected increment
`criticalReverseWindowIncrement 2 z 1`. -/
private theorem negative_second_step :
    0 < criticalPositiveMarkedFieldLaw 0 {m | m ∈ markedStrictAboveHistoryEvent 2 0 2 ∧
      firstStrictAbove 2 (criticalMarkedPath 0 m) = 3 ∧
      0 < (markedStrictAboveReverseExit 2 0 2 m).1 ∧
      (∀ j, 0 ≤ (markedStrictAboveReverseExit 2 0 2 m).2 j) ∧
      criticalMarkedIncrements 0 m 1 < 0 ∧
      (markedStrictAboveReverseExit 2 0 2 m).2 1 - (markedStrictAboveReverseExit 2 0 2 m).2 0 =
        criticalMarkedIncrements 0 m 1} := by
  have hab : ∀ i, nearN i < farN i := fun i => by unfold nearN farN; split_ifs <;> norm_num
  refine lt_of_lt_of_le (marked_cyl_pos 2 nearN farN hab 4 (by norm_num)
    (fun ξ hξ k hk => ?_) (fun ξ hξ => ?_)) (measure_mono fun m hm => ?_)
  · have h0 := hξ 0 (by norm_num)
    have h1 := hξ 1 (by norm_num)
    have h2 := hξ 2 (by norm_num)
    norm_num [nearN, farN] at h0 h1 h2
    obtain ⟨w1, w2, w3⟩ := walk_three ξ
    interval_cases k
    · simp
    · rw [w1]; linarith
    · rw [w2]; linarith
    · rw [w3]; linarith
  · have h0 := hξ 0 (by norm_num)
    have h1 := hξ 1 (by norm_num)
    have h2 := hξ 2 (by norm_num)
    norm_num [nearN, farN] at h0 h1 h2
    rw [(walk_three ξ).2.2]
    linarith
  · have h0 := hm 0 (by norm_num)
    have h1 := hm 1 (by norm_num)
    have h2 := hm 2 (by norm_num)
    norm_num [nearN, farN] at h0 h1 h2
    obtain ⟨w1, w2, w3⟩ := walk_three (criticalMarkedIncrements 0 m)
    obtain ⟨hH, hτ, hobs⟩ := marked_hit (L := 2) (K := 2) (n := 3) (m := m) (by norm_num)
      (by rw [w3]; linarith) (fun k hk => by
        interval_cases k
        · simp
        · rw [w1]; linarith
        · rw [w2]; linarith)
    refine ⟨hH, hτ, ?_, fun j => ?_, by linarith [h1.2], ?_⟩
    · rw [hobs, w3]
      dsimp only
      linarith
    · rw [hobs]
      fin_cases j <;> simp <;> linarith
    · rw [hobs]
      simp
      ring

/-! ## A retained sibling with a returning exit -/

/-- At spine time two, child `(1,2)` first goes below zero and then exits above level one. -/
private def acceptanceReturningField : CriticalMarkedField :=
  (fun u => (if u = [] ∨ u = [1] then 2 else if u = [1, 2] ∨ u = [1, 2, 1] then 1 else 0,
      fun i => if u = [1] ∧ i = 0 then 2 else if u = [1, 2] then -1
        else if u = [1, 2, 1] then 3 else 0),
    fun _ => 1)

private theorem acceptanceReturningField_time :
    criticalUpperSpineTime 1 0 acceptanceReturningField = 2 := by
  have h2 : (1 : ℝ) < criticalMarkedPosition 0 acceptanceReturningField 2 := by
    norm_num [criticalMarkedPosition, criticalSpineAddress_succ, criticalSpineAddress_zero,
      acceptanceReturningField, subfield]
  let S := {n : ℕ | (1 : ℝ) < criticalMarkedPosition 0 acceptanceReturningField n}
  change sInf S = 2
  have hn : sInf S ∈ S := Nat.sInf_mem ⟨2, h2⟩
  refine le_antisymm (Nat.sInf_le h2) ?_
  by_contra! h
  have ht : sInf S = 0 ∨ sInf S = 1 := by omega
  change (1 : ℝ) < criticalMarkedPosition 0 acceptanceReturningField (sInf S) at hn
  rcases ht with ht | ht <;> rw [ht] at hn <;>
    norm_num [criticalMarkedPosition, criticalSpineAddress_succ, criticalSpineAddress_zero,
      acceptanceReturningField, subfield] at hn

/-! ## Retained-sibling goodness -/

/-- Both global-good factorizations apply at the retained sibling index of the concrete field.
The checks of that index, of its returning exit and of both goodness branches, and a concrete
no-returning field, are in `CriticalBinaryReverseExitFixtures`, which unfolds the hidden bodies. -/
example :=
  criticalGlobalGoodKilledExitAddressMeasure_eq_prefix 1 1 0 (le_refl 1)
    acceptanceReturningField (1, 2)

example :=
  criticalGlobalGoodNonkilledExitAddressMeasure_eq_prefix 1 1 0 (le_refl 1)
    acceptanceReturningField (1, 2)

example {m : CriticalMarkedField}
    (hm : m ∈ criticalNoReturningExitEvent 1 0 1) {kj : ℕ × ℕ}
    (hkj : criticalWindowSibling 1 0 1 m kj) :=
  criticalGlobalGoodExitAddressMeasure_eq_of_noReturning (κ := 1) (le_refl 1) hm hkj

/-! ## Guarded ratios and their actual error

Concrete data with no sibling exit atoms, with `A = 1`, `B`, `D > 0` computed before the two error
bounds, are in `CriticalBinaryReverseExitFixtures`.
-/

private def acceptanceRatioObservation : ℝ × (Fin 1 → ℝ) := (1, fun _ => 0)

private theorem acceptanceRatioObservation_domain :
    0 < acceptanceRatioObservation.1 ∧ ∀ j, 0 ≤ acceptanceRatioObservation.2 j := by
  constructor
  · norm_num [acceptanceRatioObservation]
  · intro j
    norm_num [acceptanceRatioObservation]

private theorem acceptanceRatioData :
    ∀ᵐ w ∂criticalReverseWindowSiblingMarkMeasure 1 1 acceptanceRatioObservation,
      criticalReverseWindowDataOK none 1 1 (fun _ => 0) acceptanceRatioObservation w ∧
        criticalReverseWindowCorrectionMass 1 1 acceptanceRatioObservation w ≠ ⊤ :=
  ae_criticalReverseWindowDataOK_product none 1 zero_lt_one 1 (fun _ => 0) measurable_const
    ⟨0, by simp⟩ acceptanceRatioObservation acceptanceRatioObservation_domain

private theorem acceptance_ratio_error_ae :
    ∀ᵐ w ∂criticalReverseWindowSiblingMarkMeasure 1 1 acceptanceRatioObservation,
      |criticalFiniteWindowRatio none 1 1 (fun _ => 0) acceptanceRatioObservation w -
        criticalInfiniteWindowRatio none 1 1 (fun _ => 0) acceptanceRatioObservation w| ≤
      1 / (criticalBinaryTilt * 1) := by
  filter_upwards [acceptanceRatioData] with w hw
  exact criticalReverseWindowRatioError_le none 1 zero_lt_one 1 (fun _ => 0)
    acceptanceRatioObservation w hw.1

private theorem acceptance_correction_bound_ae :
    ∀ᵐ w ∂criticalReverseWindowSiblingMarkMeasure 1 1 acceptanceRatioObservation,
      criticalReverseWindowCorrection 1 1 acceptanceRatioObservation w ≤
        (criticalReverseWindowDenominator 1 1 acceptanceRatioObservation w) ^ 2 /
          criticalBinaryTilt := by
  filter_upwards [acceptanceRatioData] with w hw
  exact criticalReverseWindowCorrection_le 1 1 acceptanceRatioObservation w hw.1

private theorem acceptance_functional_error :
    |criticalFiniteWindowFunctional none 1 1 (fun _ => 0) acceptanceRatioObservation -
      criticalInfiniteWindowFunctional none 1 1 (fun _ => 0) acceptanceRatioObservation| ≤
      1 / (criticalBinaryTilt * 1) :=
  criticalReverseWindowFunctionalError_le none 1 zero_lt_one 1 (fun _ => 0) measurable_const
    acceptanceRatioObservation acceptanceRatioObservation_domain
    (acceptanceRatioData.mono fun _ hw => hw.1)

/-! ## The common reverse-exit limit law through the aggregate -/

private theorem aggregate_limit_law_acceptance :
    ∃ Λ : Measure (ℝ × (ℕ → ℝ)), IsProbabilityMeasure Λ ∧
      Λ.map Prod.fst = volume.restrict (Set.Ioo (0 : ℝ) 1) ∧
      IndepFun Prod.fst Prod.snd Λ ∧
      Λ.map Prod.snd = criticalRenewalBiasedPathLaw ∧
      (∀ᵐ p ∂Λ, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 0 = 0 ∧ Tendsto p.2 atTop atTop ∧
        1 ≤ lastNewMinimumTime p.2 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ lastNewMinimumTime p.2 →
          p.2 (lastNewMinimumTime p.2) ≤ p.2 i) ∧
        (∀ n : ℕ, lastNewMinimumTime p.2 < n →
          p.2 (lastNewMinimumTime p.2) < p.2 n) ∧
        0 < p.2 (lastNewMinimumTime p.2) ∧ ∀ n : ℕ, 0 < p.2 (n + 1)) ∧
      (∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ, ReverseExitTest K F →
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation
          (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) L 0 K F) atTop
          (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ))) ∧
      (∀ x : ℝ, 0 ≤ x → ∀ Q : Measure (ℕ → ℝ),
        IsCriticalPositiveWalkTransform Q x →
        ∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ, ReverseExitTest K F →
        Tendsto (fun L : ℝ => strictAboveReverseExitConditionalExpectation Q L x K F)
          atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ))) ∧
      ∀ x : ℝ, 0 ≤ x → ∀ K : ℕ, ∀ F : ℝ × (Fin K → ℝ) → ℝ,
        ReverseExitTest K F →
        Tendsto (fun L : ℝ => criticalMarkedReverseExitConditionalExpectation L x K F)
          atTop (𝓝 (∫ p, F (reverseExitLimitObservation K p) ∂Λ)) :=
  exists_criticalBinaryReverseExitLimitLaw

/-! ## `Lhut0` and all five exports -/

example := criticalBinaryLhut0_distant (le_refl 0)
example := criticalBinaryLhut0_spine (le_refl 0)

private theorem acceptance_markedHistory_zero (m : CriticalMarkedField) :
    criticalMarkedHistory 0 0 m =
      ((fun i => Fin.elim0 i), (fun i => Fin.elim0 i)) := by
  apply Prod.ext
  · funext i
    exact Fin.elim0 i
  · funext i
    exact Fin.elim0 i

private def acceptanceLhutEmptyField : CriticalMarkedField :=
  ((fun _ => (0, fun _ => 0)), fun _ => 1)

private theorem acceptance_markedSiblingWeight_empty :
    criticalMarkedSiblingWeight acceptanceLhutEmptyField 0 = 0 := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  simp [criticalMarkedSiblingWeight, acceptanceLhutEmptyField]
  exact hρ

example := eventually_measure_criticalUpperSpineTime_gap_le
  (x := 0) (r := 1) (le_refl 0) zero_lt_one 1

example := exists_criticalMarkedOccupation_bound (x := 0) (κ := 1) (le_refl 0) zero_lt_one

example := exists_criticalMarkedSiblingWeight_conditional_moment
