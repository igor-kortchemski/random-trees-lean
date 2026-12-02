/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.MaximumDeletion
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Narrow checks for centered ordered residuals

Concrete examples check the two deletion orders, zero and singleton dimensions, null and positive
conditioning, the centered bridge window, and the full total-variation normalization. The endpoint
example also checks when its uniform range is eventually nonempty, without assuming any of the
analytic hypotheses of the AL criterion.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology BigOperators
open BGW.Probability.WordStatistics
open BGW.Probability.OneLargeJump.ArmendarizLoulakis (alSwapDrop)
open BGW.Probability.OneLargeJump.ArmendarizLoulakis
  (firstMaxIndex al_alSwapDrop_measurable)

noncomputable section

/-- The two-point count distribution used in the positive instance. -/
private def testMu : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure testMu := by
  constructor
  norm_num [testMu, ← two_mul]
  rw [ENNReal.mul_inv_cancel] <;> norm_num

private theorem testMu_zero : testMu {0} = 1 / 2 := by
  norm_num [testMu]

private theorem testMu_one : testMu {1} = 1 / 2 := by
  norm_num [testMu]

private theorem testMu_of_ne_zero_ne_one {k : ℕ} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    testMu {k} = 0 := by
  simp [testMu, h0, h1]

example : alSwapDrop 0 = (fun _ : (Fin 0 → ℝ) => fun i : Fin 0 => i.elim0) := by
  rfl

example (ω : Fin 0 → ℕ) : deletedIncrements 0 ω = fun i : Fin 0 => i.elim0 := by
  funext i
  exact i.elim0

example (x : Fin 1 → ℝ) : alSwapDrop 1 x = fun i : Fin 0 => i.elim0 := by
  funext i
  exact i.elim0

example (ω : Fin 1 → ℕ) : deletedIncrements 1 ω = fun i : Fin 0 => i.elim0 := by
  funext i
  exact i.elim0

example : (swapFirstMaxToLast [3, 1, 2]).take 2 = [2, 1] := by
  norm_num [swapFirstMaxToLast, swapFirstLast, swapHeadLast, listMaxDegree]

example : deleteMaxCounts [3, 1, 2] = [1, 2] := by
  norm_num [deleteMaxCounts, listMaxDegree]

example : (swapFirstMaxToLast [3, 3, 1]).take 2 = [1, 3] := by
  norm_num [swapFirstMaxToLast, swapFirstLast, swapHeadLast, listMaxDegree]

example : deleteMaxCounts [3, 3, 1] = [3, 1] := by
  norm_num [deleteMaxCounts, listMaxDegree]

private theorem firstMax_312 :
    BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex ![3, 1, 2] = 0 := by
  unfold BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
  rw [Finset.min'_eq_iff]
  constructor
  · norm_num [Fin.forall_fin_succ]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    fin_cases j <;> simp_all [Fin.forall_fin_succ]

private theorem firstMax_331 :
    BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex ![3, 3, 1] = 0 := by
  unfold BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
  rw [Finset.min'_eq_iff]
  constructor
  · norm_num [Fin.forall_fin_succ]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    fin_cases j <;> simp_all [Fin.forall_fin_succ]

example : alSwapDrop 3 ![3, 1, 2] = ![2, 1] := by
  funext i
  fin_cases i <;> norm_num [alSwapDrop, firstMax_312, Equiv.swap_apply_def]

example : alSwapDrop 3 ![3, 3, 1] = ![1, 3] := by
  funext i
  fin_cases i <;> norm_num [alSwapDrop, firstMax_331, Equiv.swap_apply_def]

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (γ : ℝ) :
    (Measure.pi fun _ : Fin 0 => centeredIncrementLaw μ γ)[|
        {y : Fin 0 → ℝ | ∑ i, y i ∈ Set.Ioc (γ * 0 - 2) (γ * 0 - 1)}] = 0 := by
  have hB : BGW.countBridges 0 = ∅ := by
    ext ω
    simp [BGW.countBridges]
  have hc := conditioned_centeredCountLaw μ γ 0
  have hz : bridgeCountsLaw μ 0 = 0 := by rw [bridgeCountsLaw, hB]; simp
  rw [hz] at hc
  simpa using hc

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (bridgeCountsLaw μ 0).map (deletedIncrements 0) = 0 := by
  have hB : BGW.countBridges 0 = ∅ := by
    ext ω
    simp [BGW.countBridges]
  rw [bridgeCountsLaw, hB]
  simp

example (γ : ℝ) (n : ℕ) : γ * n - 2 + 1 = γ * n - 1 := by
  ring

private theorem null_test_bridge : bridgeCountsLaw (Measure.dirac 1) 3 = 0 := by
  have hzero : (Measure.pi fun _ : Fin 3 => Measure.dirac 1) (BGW.countBridges 3) = 0 := by
    rw [BGW.pi_eq_tsum_indicator]
    rw [ENNReal.tsum_eq_zero]
    intro ω
    by_cases hB : ω ∈ BGW.countBridges 3
    · rw [Set.indicator_of_mem hB]
      have hex : ∃ i, ω i ≠ 1 := by
        by_contra h
        push Not at h
        have hs : ∑ i, ω i = 3 := by simp [h]
        change (∑ i, ω i) + 1 = 3 at hB
        omega
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · simp [Set.indicator_of_notMem hB]
  apply cond_eq_zero_of_meas_eq_zero hzero

example :
    (Measure.pi fun _ : Fin 3 => centeredIncrementLaw (Measure.dirac 1) (1 / 2))[|
        {y : Fin 3 → ℝ | ∑ i, y i ∈ Set.Ioc ((1 / 2 : ℝ) * 3 - 2) ((1 / 2 : ℝ) * 3 - 1)}] =
      0 := by
  have hc := conditioned_centeredCountLaw (Measure.dirac 1) (1 / 2) 3
  rw [null_test_bridge] at hc
  simpa using hc

example : (bridgeCountsLaw (Measure.dirac 1) 3).map (deletedIncrements 3) = 0 := by
  rw [null_test_bridge]
  simp

example (a b : ℕ) (hab : a ≠ b) :
    tvDist (Measure.dirac a) (Measure.dirac b) = 2 := by
  classical
  rw [BGW.Probability.TotalVariation.tvDist_eq_tsum_abs]
  rw [tsum_eq_sum (s := {a, b}) (fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2])]
  norm_num [hab, Ne.symm hab]

example (ε γ : ℝ) (hε : ε < γ) :
    ∀ᶠ n : ℕ in atTop, max (ε * n) (ε * n) ≤ γ * n - 2 := by
  have hδ : 0 < γ - ε := sub_pos.mpr hε
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 / (γ - ε)))
  filter_upwards [hev] with n hn
  rw [max_self]
  have hmul : 2 ≤ (γ - ε) * n := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hn
  nlinarith

example (γ : ℝ) (hγ : γ ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    ¬max (0 : ℝ) 0 ≤ γ * n - 2 := by
  rw [max_self]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith


private def b011 : Fin 3 → ℕ := ![0, 1, 1]
private def b101 : Fin 3 → ℕ := ![1, 0, 1]
private def b110 : Fin 3 → ℕ := ![1, 1, 0]

private def residualA : Fin 2 → ℤ := ![-1, 0]
private def residualB : Fin 2 → ℤ := ![0, -1]

private theorem b011_0 : b011 0 = 0 := by decide
private theorem b011_1 : b011 1 = 1 := by decide
private theorem b011_2 : b011 2 = 1 := by decide
private theorem b101_0 : b101 0 = 1 := by decide
private theorem b101_1 : b101 1 = 0 := by decide
private theorem b101_2 : b101 2 = 1 := by decide
private theorem b110_0 : b110 0 = 1 := by decide
private theorem b110_1 : b110 1 = 1 := by decide
private theorem b110_2 : b110 2 = 0 := by decide

private def bridgeSupport : Finset (Fin 3 → ℕ) := {b011, b101, b110}

private theorem b011_ne_b101 : b011 ≠ b101 := by decide
private theorem b011_ne_b110 : b011 ≠ b110 := by decide
private theorem b101_ne_b110 : b101 ≠ b110 := by decide

private theorem mem_bridgeSupport_of_prod_ne_zero {ω : Fin 3 → ℕ}
    (hB : ω ∈ BGW.countBridges 3) (hprod : (∏ i, testMu {ω i}) ≠ 0) :
    ω ∈ bridgeSupport := by
  have hlt (i : Fin 3) : ω i < 2 := by
    by_contra h
    have h0 : ω i ≠ 0 := by omega
    have h1 : ω i ≠ 1 := by omega
    have hz := testMu_of_ne_zero_ne_one h0 h1
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  change (∑ i, ω i) + 1 = 3 at hB
  have hsum : ω 0 + ω 1 + ω 2 = 2 := by
    simp only [Fin.sum_univ_three] at hB
    omega
  have hchoice : (ω 0 = 0 ∧ ω 1 = 1 ∧ ω 2 = 1) ∨
      (ω 0 = 1 ∧ ω 1 = 0 ∧ ω 2 = 1) ∨ (ω 0 = 1 ∧ ω 1 = 1 ∧ ω 2 = 0) := by
    have h0 := hlt 0
    have h1 := hlt 1
    have h2 := hlt 2
    omega
  simp only [bridgeSupport, Finset.mem_insert, Finset.mem_singleton]
  rcases hchoice with h | h | h
  · left
    funext i
    fin_cases i <;> simp_all [b011]
  · right; left
    funext i
    fin_cases i <;> simp_all [b101]
  · right; right
    funext i
    fin_cases i <;> simp_all [b110]

private theorem test_bridge_mass :
    (Measure.pi fun _ : Fin 3 => testMu) (BGW.countBridges 3) = 3 / 8 := by
  rw [BGW.pi_countBridges]
  rw [tsum_eq_sum (s := bridgeSupport) (fun ω hω => by
    by_cases hz : (∏ i, testMu {ω i}) = 0
    · simp [hz]
    · by_cases hB : ω ∈ BGW.countBridges 3
      · exact (hω (mem_bridgeSupport_of_prod_ne_zero hB hz)).elim
      · simp [hB])]
  norm_num [bridgeSupport, b011_ne_b101, b011_ne_b110,
    b101_ne_b110, BGW.countBridges, Fin.sum_univ_three, Fin.prod_univ_three, testMu,
    b011_0, b011_1, b011_2, b101_0, b101_1, b101_2, b110_0, b110_1, b110_2]
  rw [show (2⁻¹ * 2⁻¹ * 2⁻¹ : ℝ≥0∞) = (2 * 2 * 2 : ℝ≥0∞)⁻¹ by
    rw [ENNReal.mul_inv (by norm_num) (by norm_num), ENNReal.mul_inv (by norm_num) (by norm_num)]]
  rw [ENNReal.div_eq_inv_mul]
  ring_nf

private theorem conditional_apply_eq (A : Set (Fin 3 → ℕ)) :
    bridgeCountsLaw testMu 3 A = (3 / 8 : ℝ≥0∞)⁻¹ *
      ∑' ω : Fin 3 → ℕ, Set.indicator (BGW.countBridges 3 ∩ A)
        (fun ω => ∏ i, testMu {ω i}) ω := by
  rw [bridgeCountsLaw, cond_apply (Set.to_countable _).measurableSet, test_bridge_mass,
    BGW.pi_eq_tsum_indicator]

private theorem ordered_deleted_apply (A : Set (Fin 2 → ℤ)) (hA : MeasurableSet A) :
    (bridgeCountsLaw testMu 3).map (deletedIncrements 3) A = (3 / 8 : ℝ≥0∞)⁻¹ *
      ∑' ω : Fin 3 → ℕ, Set.indicator
        (BGW.countBridges 3 ∩ (deletedIncrements 3 ⁻¹' A))
        (fun ω => ∏ i, testMu {ω i}) ω := by
  rw [Measure.map_apply (measurable_of_countable _) hA, conditional_apply_eq]

example : Set.Ioc ((1 / 2 : ℝ) * 3 - 2) ((1 / 2 : ℝ) * 3 - 1) =
    Set.Ioc (-1 / 2) (1 / 2) := by
  norm_num

example : (Measure.pi fun _ : Fin 3 => testMu) (BGW.countBridges 3) = 3 / 8 := by
  exact test_bridge_mass

example :
    (Measure.pi fun _ : Fin 3 => centeredIncrementLaw testMu (1 / 2))[|
        {y : Fin 3 → ℝ | ∑ i, y i ∈ Set.Ioc ((1 / 2 : ℝ) * 3 - 2) ((1 / 2 : ℝ) * 3 - 1)}] =
      (bridgeCountsLaw testMu 3).map (centeredCountVector (1 / 2)) := by
  exact conditioned_centeredCountLaw testMu (1 / 2) 3

example :
    tvDist (((Measure.pi fun _ : Fin 3 => centeredIncrementLaw testMu (1 / 2))[|
        {y : Fin 3 → ℝ | ∑ i, y i ∈ Set.Ioc ((1 / 2 : ℝ) * 3 - 2) ((1 / 2 : ℝ) * 3 - 1)}]).map
          (alSwapDrop 3))
        (Measure.pi fun _ : Fin 2 => centeredIncrementLaw testMu (1 / 2)) =
      tvDist ((bridgeCountsLaw testMu 3).map (deletedIncrements 3))
        (Measure.pi fun _ : Fin 2 => incrementLaw testMu) := by
  exact alSwapDrop_orderedDeleted_tvDist_eq testMu (1 / 2) (by norm_num)


private theorem del011 : deletedIncrements 3 b011 = residualA := by decide
private theorem del101 : deletedIncrements 3 b101 = residualA := by decide
private theorem del110 : deletedIncrements 3 b110 = residualB := by decide

example : ((bridgeCountsLaw testMu 3).map (deletedIncrements 3) {residualA}).toReal =
    2 / 3 := by
  rw [ordered_deleted_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := bridgeSupport) (fun ω hω => by
    by_cases hz : (∏ i, testMu {ω i}) = 0
    · simp [hz]
    · by_cases hB : ω ∈ BGW.countBridges 3 ∩ (deletedIncrements 3 ⁻¹' {residualA})
      · exact (hω (mem_bridgeSupport_of_prod_ne_zero hB.1 hz)).elim
      · exact Set.indicator_of_notMem hB _)]
  norm_num [bridgeSupport, b011_ne_b101, b011_ne_b110, b101_ne_b110,
    del011, del101, del110, residualA, residualB, BGW.countBridges, Fin.sum_univ_three,
    Fin.prod_univ_three, testMu, b011_0, b011_1, b011_2, b101_0, b101_1, b101_2,
    b110_0, b110_1, b110_2]
  rw [show (2⁻¹ * 2⁻¹ * 2⁻¹ : ℝ≥0∞) = (2 * 2 * 2 : ℝ≥0∞)⁻¹ by
    rw [ENNReal.mul_inv (by norm_num) (by norm_num), ENNReal.mul_inv (by norm_num) (by norm_num)]]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv]

example : ((bridgeCountsLaw testMu 3).map (deletedIncrements 3) {residualB}).toReal =
    1 / 3 := by
  rw [ordered_deleted_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := bridgeSupport) (fun ω hω => by
    by_cases hz : (∏ i, testMu {ω i}) = 0
    · simp [hz]
    · by_cases hB : ω ∈ BGW.countBridges 3 ∩ (deletedIncrements 3 ⁻¹' {residualB})
      · exact (hω (mem_bridgeSupport_of_prod_ne_zero hB.1 hz)).elim
      · exact Set.indicator_of_notMem hB _)]
  norm_num [bridgeSupport, b011_ne_b101, b011_ne_b110, b101_ne_b110,
    del011, del101, del110, residualA, residualB, BGW.countBridges, Fin.sum_univ_three,
    Fin.prod_univ_three, testMu, b011_0, b011_1, b011_2, b101_0, b101_1, b101_2,
    b110_0, b110_1, b110_2]


private def realResidualA : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
private def realResidualB : Fin 2 → ℝ := ![1 / 2, -1 / 2]

private theorem firstMax_b011 :
    BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
      (centeredCountVector (1 / 2) b011) = 1 := by
  unfold BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
  rw [Finset.min'_eq_iff]
  constructor
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    fin_cases j <;> norm_num [centeredCountVector, b011_0, b011_1, b011_2]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    fin_cases j
    · exfalso
      have hbad := hj 1
      norm_num [centeredCountVector, b011_0, b011_1] at hbad
    · simp
    · simp

private theorem firstMax_b101 :
    BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
      (centeredCountVector (1 / 2) b101) = 0 := by
  unfold BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
  rw [Finset.min'_eq_iff]
  constructor
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    fin_cases j <;> norm_num [centeredCountVector, b101_0, b101_1, b101_2]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    fin_cases j <;> simp_all [centeredCountVector, b101_0, b101_1, b101_2]

private theorem firstMax_b110 :
    BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
      (centeredCountVector (1 / 2) b110) = 0 := by
  unfold BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
  rw [Finset.min'_eq_iff]
  constructor
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    fin_cases j <;> norm_num [centeredCountVector, b110_0, b110_1, b110_2]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    fin_cases j <;> simp_all [centeredCountVector, b110_0, b110_1, b110_2]

private theorem aldrop011 :
    alSwapDrop 3 (centeredCountVector (1 / 2) b011) = realResidualA := by
  funext i
  fin_cases i <;> norm_num [alSwapDrop, firstMax_b011, realResidualA,
    Equiv.swap_apply_def, centeredCountVector, b011_0, b011_1, b011_2]

private theorem aldrop101 :
    alSwapDrop 3 (centeredCountVector (1 / 2) b101) = realResidualB := by
  funext i
  fin_cases i <;> norm_num [alSwapDrop, firstMax_b101, realResidualB,
    Equiv.swap_apply_def, centeredCountVector, b101_0, b101_1, b101_2]

private theorem aldrop110 :
    alSwapDrop 3 (centeredCountVector (1 / 2) b110) = realResidualA := by
  funext i
  fin_cases i <;> norm_num [alSwapDrop, firstMax_b110, realResidualA,
    Equiv.swap_apply_def, centeredCountVector, b110_0, b110_1, b110_2]

private theorem centered_swap_apply (A : Set (Fin 2 → ℝ)) (hA : MeasurableSet A) :
    (((Measure.pi fun _ : Fin 3 => centeredIncrementLaw testMu (1 / 2))[|
        {y : Fin 3 → ℝ | ∑ i, y i ∈ Set.Ioc ((1 / 2 : ℝ) * 3 - 2) ((1 / 2 : ℝ) * 3 - 1)}]).map
          (alSwapDrop 3)) A = (3 / 8 : ℝ≥0∞)⁻¹ *
      ∑' ω : Fin 3 → ℕ, Set.indicator
        (BGW.countBridges 3 ∩ ((alSwapDrop 3 ∘ centeredCountVector (1 / 2)) ⁻¹' A))
        (fun ω => ∏ i, testMu {ω i}) ω := by
  have hcond : (Measure.pi fun _ : Fin 3 => centeredIncrementLaw testMu (1 / 2))[|
      {y : Fin 3 → ℝ | ∑ i, y i ∈ Set.Ioc ((1 / 2 : ℝ) * 3 - 2) ((1 / 2 : ℝ) * 3 - 1)}] =
      (bridgeCountsLaw testMu 3).map (centeredCountVector (1 / 2)) := by
    simpa using conditioned_centeredCountLaw testMu (1 / 2) 3
  rw [hcond]
  have hc : Measurable (centeredCountVector (1 / 2) (n := 3)) :=
    measurable_pi_iff.mpr fun i => (measurable_of_countable _).add_const _
  rw [Measure.map_map (al_alSwapDrop_measurable _) hc,
    Measure.map_apply ((al_alSwapDrop_measurable _).comp hc) hA, conditional_apply_eq]

example : ((((Measure.pi fun _ : Fin 3 => centeredIncrementLaw testMu (1 / 2))[|
        {y : Fin 3 → ℝ | ∑ i, y i ∈ Set.Ioc ((1 / 2 : ℝ) * 3 - 2) ((1 / 2 : ℝ) * 3 - 1)}]).map
          (alSwapDrop 3)) {realResidualA}).toReal = 2 / 3 := by
  rw [centered_swap_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := bridgeSupport) (fun ω hω => by
    by_cases hz : (∏ i, testMu {ω i}) = 0
    · simp [hz]
    · by_cases hB : ω ∈ BGW.countBridges 3 ∩
        ((alSwapDrop 3 ∘ centeredCountVector (1 / 2)) ⁻¹' {realResidualA})
      · exact (hω (mem_bridgeSupport_of_prod_ne_zero hB.1 hz)).elim
      · exact Set.indicator_of_notMem hB _)]
  norm_num [bridgeSupport, b011_ne_b101, b011_ne_b110, b101_ne_b110,
    aldrop011, aldrop101, aldrop110, realResidualA, realResidualB, BGW.countBridges,
    Fin.sum_univ_three, Fin.prod_univ_three, testMu, b011_0, b011_1, b011_2,
    b101_0, b101_1, b101_2, b110_0, b110_1, b110_2]
  rw [show (2⁻¹ * 2⁻¹ * 2⁻¹ : ℝ≥0∞) = (2 * 2 * 2 : ℝ≥0∞)⁻¹ by
    rw [ENNReal.mul_inv (by norm_num) (by norm_num), ENNReal.mul_inv (by norm_num) (by norm_num)]]
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv]

example : ((((Measure.pi fun _ : Fin 3 => centeredIncrementLaw testMu (1 / 2))[|
        {y : Fin 3 → ℝ | ∑ i, y i ∈ Set.Ioc ((1 / 2 : ℝ) * 3 - 2) ((1 / 2 : ℝ) * 3 - 1)}]).map
          (alSwapDrop 3)) {realResidualB}).toReal = 1 / 3 := by
  rw [centered_swap_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := bridgeSupport) (fun ω hω => by
    by_cases hz : (∏ i, testMu {ω i}) = 0
    · simp [hz]
    · by_cases hB : ω ∈ BGW.countBridges 3 ∩
        ((alSwapDrop 3 ∘ centeredCountVector (1 / 2)) ⁻¹' {realResidualB})
      · exact (hω (mem_bridgeSupport_of_prod_ne_zero hB.1 hz)).elim
      · exact Set.indicator_of_notMem hB _)]
  norm_num [bridgeSupport, b011_ne_b101, b011_ne_b110, b101_ne_b110,
    aldrop011, aldrop101, aldrop110, realResidualA, realResidualB, BGW.countBridges,
    Fin.sum_univ_three, Fin.prod_univ_three, testMu, b011_0, b011_1, b011_2,
    b101_0, b101_1, b101_2, b110_0, b110_1, b110_2]

end

end BGW.LocallyFinite
