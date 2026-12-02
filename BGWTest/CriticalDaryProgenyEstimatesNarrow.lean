/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimates
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
import BGW.Probability.ExponentialRace
import BGW.Probability.ExponentialResidual

/-!
# Narrow consumer for the critical deterministic d-ary progeny estimates

The examples instantiate every arity-parametric declaration at `d = 2` and `d = 3`, compare the
binary instances with the existing binary finiteness, count identity, strict-tail equality and
uniform bound, check the exact transfer indices, and derive the ternary zero-start fixture by
conditioning on the shared root clock and the minimum of the three infection clocks. Only
public declarations are used.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## The M_A test -/

/-- The M_A interface re-exports F's law and its scoped probability instance. -/
example : IsProbabilityMeasure (sharedShiftCriticalDaryLaw 2 (by omega)) := inferInstance

example : IsProbabilityMeasure (sharedShiftCriticalDaryLaw 3 (by omega)) := inferInstance

/-- The M_A interface re-exports F's propositional binary recovery. -/
example : sharedShiftCriticalDaryLaw 2 (by omega) = sharedShiftCriticalBinaryLaw :=
  sharedShiftCriticalDaryLaw_two

/-- Through the M_A interface, F's law remains definitionally the Aux law. -/
example (d : ℕ) (hd : 2 ≤ d) : sharedShiftCriticalDaryLaw d hd =
    CriticalDaryProgenyEstimatesAux.criticalDaryLaw d hd := rfl

/-! ## Instantiations at `d = 2` and `d = 3` -/

example : IsProbabilityMeasure (sharedShiftCriticalDaryLaw 2 (by omega)) := inferInstance

example : IsProbabilityMeasure (sharedShiftCriticalDaryLaw 3 (by omega)) := inferInstance

example (x : ℝ) (n : ℕ) : criticalDaryProgenyTailStart 3 (by omega) x n =
    (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))
      {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω}).toReal := rfl

example (x : ℝ) (n : ℕ) : criticalDaryFirstNegativeTailStart 2 (by omega) x n =
    (fieldLaw (sharedShiftCriticalDaryLaw 2 (by omega))
      {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal := rfl

example (x : ℝ) (n : ℕ) : criticalDaryFirstNegativeTailStart 3 (by omega) x n =
    (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))
      {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal := rfl

example : criticalDaryFixedStartWeight 2 0 = 1 + Real.sqrt 2 := by
  rw [criticalDaryFixedStartWeight_zero 2 (by omega)]
  norm_num

example : criticalDaryFixedStartWeight 3 0 = 1 + Real.sqrt (3 / 2) := by
  rw [criticalDaryFixedStartWeight_zero 3 (by omega)]
  norm_num

example {x : ℝ} (hx : x < 0) : criticalDaryFixedStartWeight 3 x = 0 := by
  rw [criticalDaryFixedStartWeight, ite_eq_right (not_le.mpr hx)]

example (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 2 (by omega)), totalSurvivingProgeny x ω ≠ ⊤ :=
  ae_criticalDaryTotalSurvivingProgeny_ne_top 2 (by omega) x

example (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)), totalSurvivingProgeny x ω ≠ ⊤ :=
  ae_criticalDaryTotalSurvivingProgeny_ne_top 3 (by omega) x

private theorem narrow_cast_sub_one (d : ℕ) :
    ((d : ℝ≥0∞) - 1) = ((d - 1 : ℕ) : ℝ≥0∞) := by
  rw [ENNReal.natCast_sub, Nat.cast_one]

example (x : ℝ) : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)),
    firstNegativeProgeny x ω = 1 + 2 * totalSurvivingProgeny x ω := by
  filter_upwards [ae_criticalDaryFirstNegativeProgeny_eq 3 (by omega) x] with ω hω
  rw [hω, narrow_cast_sub_one]
  norm_num

example (x : ℝ) (n : ℕ) :
    criticalDaryFirstNegativeTailStart 2 (by omega) x (n + 1) =
      criticalDaryProgenyTailStart 2 (by omega) x n := by
  have h := criticalDaryFirstNegativeTailStart_eq 2 (by omega) x n
  rwa [show 1 + (2 - 1) * n = n + 1 by omega] at h

example (x : ℝ) (n : ℕ) :
    criticalDaryFirstNegativeTailStart 3 (by omega) x (1 + 2 * n) =
      criticalDaryProgenyTailStart 3 (by omega) x n :=
  criticalDaryFirstNegativeTailStart_eq 3 (by omega) x n

example (x : ℝ) :
    criticalDaryFirstNegativeTailStart 3 (by omega) x 1 =
      criticalDaryProgenyTailStart 3 (by omega) x 0 :=
  criticalDaryFirstNegativeTailStart_eq 3 (by omega) x 0

example (x : ℝ) :
    criticalDaryFirstNegativeTailStart 3 (by omega) x 3 =
      criticalDaryProgenyTailStart 3 (by omega) x 1 :=
  criticalDaryFirstNegativeTailStart_eq 3 (by omega) x 1

example (x : ℝ) :
    criticalDaryFirstNegativeTailStart 3 (by omega) x 5 =
      criticalDaryProgenyTailStart 3 (by omega) x 2 :=
  criticalDaryFirstNegativeTailStart_eq 3 (by omega) x 2

/-! ## AHZ leaf coefficients at zero start -/

example : Tendsto (fun n : ℕ =>
    (n * Real.log n ^ 2) * criticalDaryFirstNegativeTailStart 2 (by omega) 0 n)
      atTop (𝓝 (1 + Real.sqrt 2)) := by
  have h := ahzCriticalDaryFirstNegativeTail 2 (by omega) (le_refl (0 : ℝ))
  rw [criticalDaryFixedStartWeight_zero 2 (by omega)] at h
  convert h using 2
  norm_num

example : Tendsto (fun n : ℕ =>
    (n * Real.log n ^ 2) * criticalDaryFirstNegativeTailStart 3 (by omega) 0 n)
      atTop (𝓝 (2 * (1 + Real.sqrt (3 / 2)))) := by
  have h := ahzCriticalDaryFirstNegativeTail 3 (by omega) (le_refl (0 : ℝ))
  rw [criticalDaryFixedStartWeight_zero 3 (by omega)] at h
  convert h using 2
  norm_num

example {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n : ℕ =>
    (n * Real.log n ^ 2) * criticalDaryFirstNegativeTailStart 3 (by omega) x n)
      atTop (𝓝 (2 * criticalDaryFixedStartWeight 3 x)) := by
  have h := ahzCriticalDaryFirstNegativeTail 3 (by omega) hx
  convert h using 3
  norm_num

/-- The source coefficient at `d = 3`: `2 W_3(x) = ((1 - λ_3) / (2 λ_3)) R_3(x) exp (ρ_3 x)`. -/
example {x : ℝ} (hx : 0 ≤ x) :
    2 * criticalDaryFixedStartWeight 3 x =
      ((1 - sharedShiftCriticalRate 3) / (2 * sharedShiftCriticalRate 3)) *
        (1 + (1 + sharedShiftCriticalRate 3) * x / 2) *
        Real.exp (sharedShiftCriticalTilt 3 * x) := by
  rw [criticalDaryFixedStartWeight, ite_eq_left hx]
  simp only [Nat.cast_ofNat]
  ring

/-- M_A successor: the closed theorem applies at the ternary zero start. -/
example : Tendsto (fun n : ℕ =>
    (n * Real.log n ^ 2) * criticalDaryFirstNegativeTailStart 3 (by omega) 0 n)
      atTop (𝓝 (2 * criticalDaryFixedStartWeight 3 0)) := by
  have h := ahzCriticalDaryFirstNegativeTail 3 (by omega) (le_refl (0 : ℝ))
  convert h using 3
  norm_num

/-- M_A successor: the closed theorem also applies at the positive start `x = 1`. -/
example : Tendsto (fun n : ℕ =>
    (n * Real.log n ^ 2) * criticalDaryFirstNegativeTailStart 3 (by omega) 1 n)
      atTop (𝓝 (2 * criticalDaryFixedStartWeight 3 1)) := by
  have h := ahzCriticalDaryFirstNegativeTail 3 (by omega)
    (show (0 : ℝ) ≤ 1 by norm_num)
  convert h using 3
  norm_num

/-! ## Binary comparisons through the unfolded binary events -/

example : sharedShiftCriticalDaryLaw 2 (by omega) = sharedShiftCriticalBinaryLaw :=
  sharedShiftCriticalDaryLaw_two

example (x : ℝ) (n : ℕ) :
    criticalDaryProgenyTailStart 2 (by omega) x n = criticalProgenyTailStart x n :=
  criticalDaryProgenyTailStart_two x n

example (x : ℝ) : criticalDaryFixedStartWeight 2 x = criticalFixedStartWeight x :=
  criticalDaryFixedStartWeight_two x

example (x : ℝ) :
    ((∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 2 (by omega)),
        totalSurvivingProgeny x ω ≠ ⊤) ↔
      ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, totalSurvivingProgeny x ω ≠ ⊤) ∧
    (∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, totalSurvivingProgeny x ω ≠ ⊤) := by
  refine ⟨by simp only [sharedShiftCriticalDaryLaw_two], ae_totalSurvivingProgeny_ne_top x⟩

example (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, totalSurvivingProgeny x ω ≠ ⊤ := by
  simpa only [sharedShiftCriticalDaryLaw_two] using
    ae_criticalDaryTotalSurvivingProgeny_ne_top 2 (by omega) x

private theorem narrow_ae_binary :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u, (ω u).1 = 2 := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω u) =
      sharedShiftCriticalBinaryLaw := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => (ω u).1) =
      Measure.dirac 2 := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu,
      sharedShiftCriticalBinaryLaw_map_fst]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

/-- The d-ary count identity at `d = 2` agrees with the existing finite binary count identity,
applied with almost-sure finiteness. -/
example (x : ℝ) : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    firstNegativeProgeny x ω = totalSurvivingProgeny x ω + 1 ∧
      firstNegativeProgeny x ω = 1 + (((2 : ℕ) : ℝ≥0∞) - 1) * totalSurvivingProgeny x ω := by
  have h := ae_criticalDaryFirstNegativeProgeny_eq 2 (by omega) x
  simp only [sharedShiftCriticalDaryLaw_two] at h
  filter_upwards [narrow_ae_binary, ae_totalSurvivingProgeny_ne_top x, h]
    with ω hbin hfin hω
  exact ⟨firstNegativeProgeny_eq_totalSurvivingProgeny_add_one_of_binary hbin hfin, hω⟩

example (Z : ℝ≥0∞) : 1 + (((2 : ℕ) : ℝ≥0∞) - 1) * Z = Z + 1 := by
  rw [narrow_cast_sub_one]
  norm_num
  rw [add_comm]

/-- The binary strict-tail equality in unfolded form. -/
example (x : ℝ) (n : ℕ) :
    (fieldLaw sharedShiftCriticalBinaryLaw
      {ω | ((n + 1 : ℕ) : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal =
      criticalProgenyTailStart x n := by
  have h := criticalDaryFirstNegativeTailStart_eq 2 (by omega) x n
  rw [show 1 + (2 - 1) * n = n + 1 by omega, criticalDaryProgenyTailStart_two] at h
  unfold criticalDaryFirstNegativeTailStart at h
  simpa only [sharedShiftCriticalDaryLaw_two] using h

private theorem narrow_one_le_totalSurvivingProgeny_zero (ω : ReproductionField) :
    (1 : ℝ≥0∞) ≤ totalSurvivingProgeny 0 ω := by
  unfold totalSurvivingProgeny
  refine le_trans ?_ (ENNReal.le_tsum 0)
  simp [survivingGeneration_zero]

/-- The zero-start binary transfer at index one. -/
example : criticalDaryFirstNegativeTailStart 2 (by omega) 0 1 =
    criticalProgenyTailStart 0 0 ∧ criticalProgenyTailStart 0 0 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← criticalDaryProgenyTailStart_two]
    exact criticalDaryFirstNegativeTailStart_eq 2 (by omega) 0 0
  · unfold criticalProgenyTailStart
    have huniv : {ω : ReproductionField | ((0 : ℕ) : ℝ≥0∞) < totalSurvivingProgeny 0 ω} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Nat.cast_zero]
      exact lt_of_lt_of_le zero_lt_one (narrow_one_le_totalSurvivingProgeny_zero ω)
    rw [huniv, measure_univ, ENNReal.toReal_one]

/-- The zero-start binary transfer at index two, through the existing exact progeny tail at one. -/
example : criticalDaryFirstNegativeTailStart 2 (by omega) 0 2 =
    1 - 1 / (1 + 2 * sharedShiftCriticalRate 2) := by
  have h : criticalDaryFirstNegativeTailStart 2 (by omega) 0 2 =
      criticalDaryProgenyTailStart 2 (by omega) 0 1 :=
    criticalDaryFirstNegativeTailStart_eq 2 (by omega) 0 1
  rw [h, criticalDaryProgenyTailStart_two]
  unfold criticalProgenyTailStart
  rw [Nat.cast_one, critical_binary_progeny_tail_one le_rfl]
  have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  have hden : 0 < 1 + 2 * sharedShiftCriticalRate 2 := by linarith
  rw [ENNReal.toReal_ofReal]
  · simp
  · simp only [mul_zero, neg_zero, Real.exp_zero, sub_nonneg]
    rw [div_le_one hden]
    linarith

/-! ## The ternary zero-start fixture -/

private theorem narrow_rate3_pos : 0 < sharedShiftCriticalRate 3 :=
  sharedShiftCriticalRate_pos (by norm_num)

private theorem narrow_expOne_probability : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem narrow_expRate3_probability :
    IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 3)) :=
  isProbabilityMeasure_expMeasure narrow_rate3_pos

attribute [local instance] narrow_expOne_probability narrow_expRate3_probability

private theorem narrow_ternary_law :
    sharedShiftCriticalDaryLaw 3 (by omega) =
      sharedShiftLaw (Measure.dirac 3) (expMeasure 1) (expMeasure (sharedShiftCriticalRate 3)) := by
  norm_num [sharedShiftCriticalDaryLaw]

private theorem narrow_ternary_map_fst :
    (sharedShiftCriticalDaryLaw 3 (by omega)).map Prod.fst = Measure.dirac 3 := by
  rw [narrow_ternary_law]
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  have hT : Measurable T := by fun_prop
  change (Measure.map T (((Measure.dirac (3 : ℕ)).prod (expMeasure (1 : ℝ))).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure (sharedShiftCriticalRate 3)))).map
      Prod.fst = _
  rw [Measure.map_map measurable_fst hT]
  change Measure.map (Prod.fst ∘ Prod.fst)
    (((Measure.dirac (3 : ℕ)).prod (expMeasure (1 : ℝ))).prod
      (Measure.infinitePi fun _ : ℕ => expMeasure (sharedShiftCriticalRate 3))) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private theorem narrow_ternary_root :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)), (ω []).1 = 3 := by
  have hm : Measurable (fun ω : ReproductionField => (ω []).1) :=
    measurable_fst.comp (measurable_pi_apply [])
  have hs : MeasurableSet {k : ℕ | k = 3} := measurableSet_singleton _
  have hmap : (fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))).map (fun ω => (ω []).1) =
      Measure.dirac 3 := by
    rw [show (fun ω : ReproductionField => (ω []).1) = Prod.fst ∘ (fun ω => ω []) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply []), fieldLaw_map_root,
      narrow_ternary_map_fst]
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

/-- With three children at the root and zero start, more than one survivor means that some root
child has a nonnegative displacement. -/
private theorem narrow_one_lt_totalSurvivingProgeny_zero_iff {ω : ReproductionField}
    (h3 : (ω []).1 = 3) :
    1 < totalSurvivingProgeny 0 ω ↔ ∃ j < 3, 0 ≤ (ω []).2 j := by
  constructor
  · intro hlt
    by_contra hneg
    have hneg' : ∀ j < 3, (ω []).2 j < 0 := fun j hj =>
      lt_of_not_ge fun h => hneg ⟨j, hj, h⟩
    have hempty (n : ℕ) : survivingGeneration 0 ω (n + 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hg, hs⟩ := (mem_survivingGeneration _ _ _ _).mp hu
      rw [mem_generation] at hg
      cases u with
      | nil => simp at hg
      | cons j v =>
        obtain ⟨⟨hj1, hjd, -⟩, -⟩ := hg
        rw [degree_tree, h3] at hjd
        have h1 := hs ⟨1, by simp⟩
        simp only [List.take_succ_cons, List.take_zero, position_cons, position_nil,
          zero_add] at h1
        exact absurd h1 (not_le.mpr (hneg' (j - 1) (by omega)))
    have hZ : totalSurvivingProgeny 0 ω = 1 := by
      unfold totalSurvivingProgeny
      rw [tsum_eq_single 0]
      · simp [survivingGeneration_zero]
      · intro n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [hempty m]
    rw [hZ] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨j, hj, hpos⟩
    have hmem : [j + 1] ∈ survivingGeneration 0 ω 1 := by
      rw [mem_survivingGeneration, mem_generation]
      refine ⟨⟨?_, by simp⟩, ?_⟩
      · rw [present_cons]
        exact ⟨by omega, by rw [degree_tree, h3]; omega, present_nil _⟩
      · intro k
        have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by
          have := k.isLt
          simp only [List.length_singleton] at this
          omega
        rcases hk with hk | hk <;> simp [hk, hpos]
    have h0 : ((survivingGeneration 0 ω 0).card : ℝ≥0∞) = 1 := by
      simp [survivingGeneration_zero]
    have h1 : (1 : ℝ≥0∞) ≤ (survivingGeneration 0 ω 1).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
    calc (1 : ℝ≥0∞) < 1 + 1 := by norm_num
      _ ≤ ((survivingGeneration 0 ω 0).card : ℝ≥0∞) + (survivingGeneration 0 ω 1).card := by
        rw [h0]
        gcongr
      _ = ∑ n ∈ Finset.range 2, ((survivingGeneration 0 ω n).card : ℝ≥0∞) := by
        simp [Finset.sum_range_succ]
      _ ≤ totalSurvivingProgeny 0 ω := ENNReal.sum_le_tsum _

/-- The ternary leaf event at index three is, almost surely, the event that some root child has a
nonnegative displacement; this uses the count identity, not the strict-tail transfer. -/
private theorem narrow_ternary_event_ae :
    {ω : ReproductionField | ((3 : ℕ) : ℝ≥0∞) < firstNegativeProgeny 0 ω}
      =ᵐ[fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))]
      {ω | ∃ j < 3, 0 ≤ (ω []).2 j} := by
  filter_upwards [narrow_ternary_root, ae_criticalDaryFirstNegativeProgeny_eq 3 (by omega) 0]
    with ω h3 hL
  rw [← narrow_one_lt_totalSurvivingProgeny_zero_iff h3]
  apply propext
  have h2 : ((3 - 1 : ℕ) : ℝ≥0∞) = 2 := by norm_num
  rw [hL, narrow_cast_sub_one, h2, show ((3 : ℕ) : ℝ≥0∞) = 1 + 2 * 1 by norm_num,
    ENNReal.add_lt_add_iff_left ENNReal.one_ne_top]
  exact ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)

private theorem measurableSet_narrow_bad :
    MeasurableSet {r : Reproduction | ∀ j < 3, r.2 j < 0} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_const

/-- Conditional on the shared root clock `E`, all three infection clocks exceed `E` with
probability `exp (-3 λ_3 E)`, the tail of their minimum; integrating against `E` gives
`1 / (1 + 3 λ_3)`. -/
private theorem narrow_ternary_root_bad :
    sharedShiftCriticalDaryLaw 3 (by omega) {r : Reproduction | ∀ j < 3, r.2 j < 0} =
      ENNReal.ofReal (1 / (1 + 3 * sharedShiftCriticalRate 3)) := by
  have hlam := narrow_rate3_pos
  let lam := sharedShiftCriticalRate 3
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let M : ((ℕ × ℝ) × (ℕ → ℝ)) → ℝ × (ℕ → ℝ) := fun p => (p.1.2, p.2)
  let A : Set (ℝ × (ℕ → ℝ)) := {p | ∀ j < 3, p.1 < p.2 j}
  have hM : Measurable M := by fun_prop
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
  have hmap : Measure.map M
      (((Measure.dirac (3 : ℕ)).prod (expMeasure (1 : ℝ))).prod
        (Measure.infinitePi fun _ : ℕ => expMeasure lam)) =
      (expMeasure (1 : ℝ)).prod (Measure.infinitePi fun _ : ℕ => expMeasure lam) := by
    change Measure.map (Prod.map Prod.snd id) _ = _
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id]
  rw [narrow_ternary_law]
  unfold sharedShiftLaw
  rw [Measure.map_apply (by fun_prop) measurableSet_narrow_bad]
  have hpre : (fun p : (ℕ × ℝ) × (ℕ → ℝ) => (p.1.1, fun i => p.1.2 - p.2 i)) ⁻¹'
      {r : Reproduction | ∀ j < 3, r.2 j < 0} = M ⁻¹' A := by
    ext p
    simp only [M, A, Set.mem_preimage, Set.mem_ofPred_eq, sub_neg]
  rw [hpre, ← Measure.map_apply hM hA, hmap, Measure.prod_apply hA]
  have h3lam : 0 < 3 * lam := by positivity
  have hcoord : Measure.map (fun y : ℕ → ℝ => fun i : Fin 3 => y (i : ℕ))
      (Measure.infinitePi fun _ : ℕ => expMeasure lam) =
      Measure.pi (fun _ : Fin 3 => expMeasure lam) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin 3 => (i : ℕ))
      Fin.val_injective, Measure.infinitePi_eq_pi]
  calc
    _ = ∫⁻ E, expMeasure (3 * lam) (Set.Ioi E) ∂expMeasure (1 : ℝ) := by
      apply lintegral_congr_ae
      filter_upwards [BGW.Probability.expMeasure_ae_nonneg zero_lt_one] with E hE
      have hpreE : Prod.mk E ⁻¹' A =
          (fun y : ℕ → ℝ => fun i : Fin 3 => y (i : ℕ)) ⁻¹' {t | ∀ i, E < t i} := by
        ext y
        simp only [A, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · intro h i
          exact h i i.isLt
        · intro h j hj
          exact h ⟨j, hj⟩
      have hmeasE : MeasurableSet {t : Fin 3 → ℝ | ∀ i, E < t i} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
          (measurable_pi_apply i)
      rw [hpreE, ← Measure.map_apply (by fun_prop) hmeasE, hcoord,
        BGW.Probability.independent_exponential_all_later (fun _ : Fin 3 => lam)
          (fun _ => hlam) E hE,
        BGW.Probability.expMeasure_Ioi_of_nonneg h3lam hE]
      congr 3
      simp [Finset.sum_const]
    _ = ENNReal.ofReal (1 / (1 + 3 * sharedShiftCriticalRate 3)) :=
      BGW.Probability.lintegral_exponential_tail zero_lt_one h3lam

private theorem narrow_ternary_good_root :
    fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)) {ω | ∃ j < 3, 0 ≤ (ω []).2 j} =
      ENNReal.ofReal (1 - 1 / (1 + 3 * sharedShiftCriticalRate 3)) := by
  have hden : 0 < 1 + 3 * sharedShiftCriticalRate 3 := by linarith [narrow_rate3_pos]
  have hcompl : {r : Reproduction | ∃ j < 3, 0 ≤ r.2 j} =
      {r : Reproduction | ∀ j < 3, r.2 j < 0}ᶜ := by
    ext r
    simp [not_lt]
  have hR : MeasurableSet {r : Reproduction | ∃ j < 3, 0 ≤ r.2 j} := by
    rw [hcompl]
    exact measurableSet_narrow_bad.compl
  have hpre : {ω : ReproductionField | ∃ j < 3, 0 ≤ (ω []).2 j} =
      (fun ω => ω []) ⁻¹' {r : Reproduction | ∃ j < 3, 0 ≤ r.2 j} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply []) hR, fieldLaw_map_root, hcompl,
    measure_compl measurableSet_narrow_bad (measure_ne_top _ _), measure_univ,
    narrow_ternary_root_bad, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity)]

/-- The independent ternary zero-start fixture. -/
private theorem narrow_ternary_fixture :
    criticalDaryFirstNegativeTailStart 3 (by omega) 0 3 =
      1 - 1 / (1 + 3 * sharedShiftCriticalRate 3) := by
  have hden : 0 < 1 + 3 * sharedShiftCriticalRate 3 := by linarith [narrow_rate3_pos]
  unfold criticalDaryFirstNegativeTailStart
  rw [measure_congr narrow_ternary_event_ae, narrow_ternary_good_root,
    ENNReal.toReal_ofReal]
  rw [sub_nonneg, div_le_one hden]
  linarith [narrow_rate3_pos]

example : criticalDaryFirstNegativeTailStart 3 (by omega) 0 3 =
    1 - 1 / (1 + 3 * sharedShiftCriticalRate 3) :=
  narrow_ternary_fixture

/-- Combined with the transfer, the fixture gives the ternary zero-start progeny tail at one. -/
example : criticalDaryProgenyTailStart 3 (by omega) 0 1 =
    1 - 1 / (1 + 3 * sharedShiftCriticalRate 3) := by
  rw [← criticalDaryFirstNegativeTailStart_eq 3 (by omega) 0 1]
  exact narrow_ternary_fixture

/-! ## The uniform progeny bound with one constant per arity -/

/-- One constant serves the starts `0` and `1`, and every gated branch `x = R - e > 0`, in the
ENNReal strict-tail shape used by the connected-set dominated-convergence argument. -/
private theorem narrow_uniform (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    fieldLaw (sharedShiftCriticalDaryLaw d hd)
        {ω | ((2 : ℕ) : ℝ≥0∞) < totalSurvivingProgeny 0 ω} ≤
      ENNReal.ofReal (C * (0 + 1) * Real.exp (sharedShiftCriticalTilt d * 0) /
        (((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ^ 2)) ∧
    fieldLaw (sharedShiftCriticalDaryLaw d hd)
        {ω | ((3 : ℕ) : ℝ≥0∞) < totalSurvivingProgeny 1 ω} ≤
      ENNReal.ofReal (C * (1 + 1) * Real.exp (sharedShiftCriticalTilt d * 1) /
        (((3 : ℕ) : ℝ) * Real.log ((3 : ℕ) : ℝ) ^ 2)) ∧
    ∀ R e : ℝ, e < R → ∀ n : ℕ, 2 ≤ n →
      fieldLaw (sharedShiftCriticalDaryLaw d hd)
          {ω | (n : ℝ≥0∞) < totalSurvivingProgeny (R - e) ω} ≤
        ENNReal.ofReal (C * ((R - e) + 1) * Real.exp (sharedShiftCriticalTilt d * (R - e)) /
          (n * Real.log n ^ 2)) := by
  obtain ⟨C, hC, h⟩ := critical_dary_progeny_tail_le d hd
  exact ⟨C, hC, h 0 le_rfl 2 le_rfl, h 1 zero_le_one 3 (by norm_num),
    fun R e heR n hn => h (R - e) (sub_pos.mpr heR).le n hn⟩

example := narrow_uniform 2 (by omega)

example := narrow_uniform 3 (by omega)

/-- The real form of the gated-branch bound, with the same constant at every start. -/
example (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ R e : ℝ, e < R → ∀ n : ℕ, 2 ≤ n →
    criticalDaryProgenyTailStart d hd (R - e) n ≤
      C * ((R - e) + 1) * Real.exp (sharedShiftCriticalTilt d * (R - e)) /
        (n * Real.log n ^ 2) := by
  obtain ⟨C, hC, -, -, h⟩ := narrow_uniform d hd
  refine ⟨C, hC, fun R e heR n hn => ?_⟩
  have hx : 0 < R - e := sub_pos.mpr heR
  have hnn : 0 ≤ C * ((R - e) + 1) * Real.exp (sharedShiftCriticalTilt d * (R - e)) /
      (n * Real.log n ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hC.le (by linarith)) (Real.exp_pos _).le)
      (by positivity)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h R e heR n hn)).trans_eq
    (ENNReal.toReal_ofReal hnn)

/-- At `d = 2` the uniform bound has the shape of the existing binary bound. -/
example : (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      fieldLaw sharedShiftCriticalBinaryLaw {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (sharedShiftCriticalTilt 2 * x) /
          (n * Real.log n ^ 2))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      fieldLaw sharedShiftCriticalBinaryLaw {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (sharedShiftCriticalTilt 2 * x) /
          (n * Real.log n ^ 2))) := by
  refine ⟨?_, critical_binary_progeny_tail_le⟩
  simpa only [sharedShiftCriticalDaryLaw_two, Nat.cast_ofNat] using
    critical_dary_progeny_tail_le 2 (by omega)

end BGW.BranchingRandomWalk
