/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.GaussianHeight
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.LocallyFinite.SubcriticalSurvivalCriterion
import BGW.LocallyFinite.Geometric
import Mathlib.Probability.Distributions.Geometric
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Consumer checks for Gaussian looptree-height paths

The examples test the terminal cell, a periodic binary law, the aperiodic geometric law and
a critical infinite-variance law with a reciprocal-square tail.
-/

noncomputable section

open BGW BGW.PlaneTree BGW.Looptrees BGW.StableTrees
open BGW.LocallyFinite hiding leaf
open BGW.StableTrees.Scalar
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Classical

attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

namespace BGWTest.GaussianHeightNarrow

private def tau0 : PlaneTree := node [leaf, node [leaf, leaf, leaf]]

private theorem tau0_last : loopHeight tau0 5 = 2 := by
  rw [loopHeight_eq_sum tau0 ⟨5, by decide⟩]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, tau0, PlaneTree.dfsEquiv_apply_val,
    lukasiewiczCoord, PlaneTree.lukasiewicz, cycleDist]
  decide

example (u : ℝ) : loopHeightLin leaf u = 0 := by
  have h (i : ℕ) : loopHeight leaf i = 0 := by
    cases i with
    | zero => exact loopHeight_zero leaf
    | succ i =>
      apply loopHeight_of_size_le
      rw [PlaneTree.size_leaf]
      exact Nat.succ_pos i
  simp [loopHeightLin, h]

example (i : ℕ) : loopHeightLin tau0 i = loopHeight tau0 i := loopHeightLin_natCast _ _

example : loopHeightPath (fun _ => 1) 6 tau0 ⟨11 / 12, by norm_num⟩ = 1 := by
  rw [loopHeightPath_apply]
  change (1 / 1 : ℝ) * loopHeightLin tau0 (6 * (11 / 12)) = 1
  rw [show (6 * (11 / 12) : ℝ) = (tau0.size : ℝ) - 1 / 2 by
    change (6 * (11 / 12) : ℝ) = ((6 : ℕ) : ℝ) - 1 / 2
    norm_num, loopHeightLin_last_midpoint]
  change (1 / 1 : ℝ) * ((loopHeight tau0 5 : ℝ) / 2) = 1
  norm_num [tau0_last]

example : loopHeightPath (fun _ => 1) 6 tau0 1 = 0 := by
  rw [loopHeightPath_apply, loopHeightLin_eq_zero_of_size_le]
  · simp
  · change (6 : ℝ) ≤ 6 * 1
    norm_num

example : loopHeightPath (fun _ => 0) 6 tau0 = 0 := by
  ext t
  simp

example (u : ℝ) (hu : (6 : ℝ) ≤ u) : loopHeightLin tau0 u = 0 :=
  loopHeightLin_eq_zero_of_size_le hu

example (s t : unitInterval) (h : |(s : ℝ) - t| ≤ 1 / 2) :
    |loopHeightPath (fun _ => 1) 6 tau0 s - loopHeightPath (fun _ => 1) 6 tau0 t| ≤
      loopHeightOscillation (fun _ => 1) 6 (1 / 2) tau0 :=
  abs_loopHeightPath_sub_le_loopHeightOscillation _ _ _ _ h

example : loopHeightOscillation (fun _ => 0) 6 1 tau0 ≤ 0 := by
  apply (loopHeightOscillation_le_iff _ _ _ _ le_rfl).2
  intro s t _
  simp

private theorem exactConclusions {μ : PMF ℕ} {B : ℕ → ℝ} {q : ℕ → ℕ}
    (h : StableDomain μ 2 B) (ht : Tendsto q atTop atTop) (ha : ∀ k, Admissible μ (q k)) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) / (B n) ^ 2 ≤ C) ∧
    (∀ ε > 0, Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
      {τ | ε * B (q k) < (τ.maxDegree : ℝ)}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop,
      (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {τ | M * B (q k) <
          ((Finset.univ.sup fun i : Fin τ.size => loopHeight τ i : ℕ) : ℝ)} < ε) ∧
    (∀ η > 0, ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {τ | η < loopHeightOscillation B (q k) δ τ} < ε) ∧
    IsTightMeasureSet (Set.range fun k =>
      ((exactPlaneTreeLaw μ (q k)).map (loopHeightPath B (q k)) :
        Measure C(unitInterval, ℝ))) :=
  ⟨exists_natCast_div_norming_sq_le h,
    fun _ he => tendsto_exactMaxDegree_div_norming h ht ha he,
    fun _ he => exactMaxLoopHeight_tight h ht ha he,
    fun _ hh _ he => tendsto_exactLoopHeight_modulus h ht ha hh he,
    isTightMeasureSet_exactLoopHeightPath h ht ha⟩

private theorem atTop_succ : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id

private def binaryMass (j : ℕ) : ℝ≥0∞ :=
  if j = 0 ∨ j = 2 then 1 / 2 else 0

private def binaryPMF : PMF ℕ :=
  PMF.ofFinset binaryMass {0, 2} (by
    norm_num [binaryMass]
    exact ENNReal.inv_two_add_inv_two) (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [binaryMass, hj.1, hj.2])

example : binaryPMF 0 = 1 / 2 := rfl

example : binaryPMF 2 = 1 / 2 := rfl

private theorem binary_critical : IsCritical binaryPMF := by
  change ∑' j : ℕ, (j : ℝ≥0∞) * binaryMass j = 1
  rw [tsum_eq_sum (s := {0, 2})]
  · norm_num [binaryMass]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [binaryMass, hj.1, hj.2]

private theorem binary_nondegenerate : binaryPMF 1 ≠ 1 := by
  change binaryMass 1 ≠ 1
  norm_num [binaryMass]

private theorem binary_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 binaryPMF.toMeasure := by
  apply MemLp.of_bound (C := 2) (measurable_of_countable _).aestronglyMeasurable
  filter_upwards [ae_toMeasure_ne_zero (μ := binaryPMF)] with j hj
  change binaryMass j ≠ 0 at hj
  by_cases hz : j = 0 ∨ j = 2
  · rcases hz with rfl | rfl <;> norm_num
  · simp [binaryMass, hz] at hj

private def binaryComb : ℕ → PlaneTree
  | 0 => leaf
  | k + 1 => node [leaf, binaryComb k]

private theorem binaryComb_size (k : ℕ) : (binaryComb k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [binaryComb, ih]
    omega

private theorem binaryComb_weight (k : ℕ) :
    PlaneTree.weight (fun d => binaryPMF.toMeasure {d}) (binaryComb k) ≠ 0 := by
  have hmass (d : ℕ) : binaryPMF.toMeasure {d} = binaryMass d :=
    binaryPMF.toMeasure_apply_singleton d (measurableSet_singleton d)
  have h0 : binaryPMF.toMeasure {0} ≠ 0 := by norm_num [hmass, binaryMass]
  have h2 : binaryPMF.toMeasure {2} ≠ 0 := by norm_num [hmass, binaryMass]
  induction k with
  | zero => simpa [binaryComb] using h0
  | succ k ih =>
    simpa [binaryComb, PlaneTree.weight_node] using mul_ne_zero h2 (mul_ne_zero h0 ih)

private theorem binary_admissible (k : ℕ) : Admissible binaryPMF (2 * k + 1) :=
  (bienaymeLaw_sizeEvent_ne_zero_iff _ _).2
    ⟨binaryComb k, binaryComb_size k, binaryComb_weight k⟩

example := exactConclusions
  (stableDomain_of_finiteVariance binary_critical binary_nondegenerate binary_finiteVariance)
  (tendsto_atTop_mono (fun k : ℕ => show k ≤ 2 * k + 1 by omega) tendsto_id)
  binary_admissible

example (τ : PlaneTree) (hτ : τ.maxDegree ≤ 2) (i : Fin τ.size) :
    loopHeight τ i = τ.height i :=
  loopHeight_eq_height_of_maxDegree_le_two hτ i

private noncomputable def geometricHalfPMF : PMF ℕ :=
  (geometricMeasure ⟨1 / 2, by norm_num⟩).toPMF

private theorem geometricHalf_parameter_ne_zero :
    (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num at hv

private theorem geometricHalf_apply (k : ℕ) :
    geometricHalfPMF k = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  change geometricMeasure ⟨1 / 2, by norm_num⟩ {k} = _
  rw [geometricMeasure_singleton geometricHalf_parameter_ne_zero]
  congr 1
  norm_num [pow_succ]

private theorem geometricHalf_toReal (k : ℕ) :
    (geometricHalfPMF k).toReal = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [geometricHalf_apply]
  exact ENNReal.toReal_ofReal (by positivity)

private theorem geometricHalf_critical : IsCritical geometricHalfPMF := by
  change ∑' j : ℕ, (j : ℝ≥0∞) * geometricHalfPMF j = 1
  have hreal : (∑' j : ℕ, (j : ℝ≥0∞) * geometricHalfPMF j).toReal = 1 := by
    rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (by finiteness)
      (geometricHalfPMF.apply_ne_top j))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, geometricHalf_toReal]
    calc
      _ = (1 / 2 : ℝ) * ∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        norm_num [pow_succ]
        ring
      _ = 1 := by
        rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
        norm_num
  have htop : (∑' j : ℕ, (j : ℝ≥0∞) * geometricHalfPMF j) ≠ ⊤ := by
    intro h
    rw [h] at hreal
    norm_num at hreal
  exact (ENNReal.toReal_eq_toReal_iff' htop ENNReal.one_ne_top).mp hreal

private theorem geometricHalf_nondegenerate : geometricHalfPMF 1 ≠ 1 := by
  rw [geometricHalf_apply]
  norm_num

private theorem geometricHalf_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 geometricHalfPMF.toMeasure := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
    geometricHalfPMF, Measure.toPMF_toMeasure]
  apply (integrable_geometricMeasure_iff geometricHalf_parameter_ne_zero).2
  convert (summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2 : ℝ) using 1
  ext k
  norm_num [Real.norm_eq_abs, abs_of_nonneg, pow_succ]
  ring

private theorem geometricHalf_mass_ne_zero (k : ℕ) : geometricHalfPMF k ≠ 0 := by
  rw [geometricHalf_apply]
  positivity

private theorem geometricHalf_latticeSpan : latticeSpan geometricHalfPMF = 1 := by
  have hd := latticeSpan_dvd geometricHalfPMF
    (geometricHalf_mass_ne_zero 0) (geometricHalf_mass_ne_zero 1)
  have hd1 : (latticeSpan geometricHalfPMF : ℤ) ∣ 1 := by simpa using hd
  have hpos : 0 < (latticeSpan geometricHalfPMF : ℤ) := by
    exact_mod_cast latticeSpan_pos geometricHalf_critical geometricHalf_nondegenerate
  exact_mod_cast Int.eq_one_of_dvd_one hpos.le hd1

private theorem geometricHalf_secondMoment :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw geometricHalfPMF = 2 := by
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [geometricHalfPMF, Measure.toPMF_toMeasure,
    integral_geometricMeasure geometricHalf_parameter_ne_zero]
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h0 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_norm_lt_one hr using 1; norm_num
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one hr using 1; norm_num
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) 6 := by
    convert hasSum_pow_mul_geometric_of_norm_lt_one 2 hr using 1
    norm_num [Finset.sum_range_succ, show Nat.stirlingSecond 2 0 = 0 by decide,
      show Nat.stirlingSecond 2 1 = 1 by decide, show Nat.stirlingSecond 2 2 = 1 by decide]
  have hsum := ((h2.sub (h1.mul_left 2)).add h0).mul_left (1 / 2 : ℝ)
  calc
    _ = ∑' n : ℕ, (1 / 2 : ℝ) *
        ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n - 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) +
          (1 / 2 : ℝ) ^ n) := by
      apply tsum_congr
      intro n
      simp only [smul_eq_mul]
      ring
    _ = (1 / 2 : ℝ) * (6 - 2 * 2 + 2) := hsum.tsum_eq
    _ = 2 := by norm_num

private theorem geometricHalf_stableDomain :
    StableDomain geometricHalfPMF 2 (fun n : ℕ => Real.sqrt n) := by
  have h := stableDomain_of_finiteVariance geometricHalf_critical
    geometricHalf_nondegenerate geometricHalf_finiteVariance
  rw [geometricHalf_secondMoment] at h
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  simpa [hs] using h

private def chain : ℕ → PlaneTree
  | 0 => leaf
  | k + 1 => node [chain k]

private theorem chain_size (k : ℕ) : (chain k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [chain, ih]
    omega

private theorem admissible_succ_of_atoms {μ : PMF ℕ} (h0 : μ 0 ≠ 0) (h1 : μ 1 ≠ 0)
    (k : ℕ) : Admissible μ (k + 1) := by
  apply (bienaymeLaw_sizeEvent_ne_zero_iff _ _).2
  refine ⟨chain k, chain_size k, ?_⟩
  simp_rw [fun d => μ.toMeasure_apply_singleton d (measurableSet_singleton d)]
  induction k with
  | zero => simpa [chain, PlaneTree.leaf, PlaneTree.weight_node] using h0
  | succ k ih =>
    simpa [chain, PlaneTree.weight_node] using mul_ne_zero h1 ih

example : latticeSpan geometricHalfPMF = 1 := geometricHalf_latticeSpan

private theorem geometricHalf_admissible (k : ℕ) : Admissible geometricHalfPMF (k + 1) := by
  have h1 : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 1 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num at hv
  have hpos := (bienaymeLaw_sizeEvent_geometric_ne_zero_iff _
    geometricHalf_parameter_ne_zero h1 (k + 1)).2 (Nat.succ_pos k)
  simpa only [Admissible, geometricHalfPMF, Measure.toPMF_toMeasure] using hpos

example := exactConclusions geometricHalf_stableDomain atTop_succ geometricHalf_admissible

example (n : ℕ) (hn : 0 < n) : (n : ℝ) / (Real.sqrt n) ^ 2 = 1 := by
  rw [Real.sq_sqrt (Nat.cast_nonneg n), div_self (by exact_mod_cast hn.ne')]

example : (0 : ℝ) / (Real.sqrt 0) ^ 2 = 0 := zero_div _

private def reciprocalConstant : ℝ := 6 / Real.pi ^ 2

private theorem reciprocalConstant_pos : 0 < reciprocalConstant := by
  unfold reciprocalConstant
  positivity

private theorem reciprocalConstant_lt_one : reciprocalConstant < 1 := by
  unfold reciprocalConstant
  apply (div_lt_one (by positivity)).2
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]

private def reciprocalTail (j : ℕ) : ℝ := reciprocalConstant * (1 / (j : ℝ) ^ 2)

private theorem reciprocalTail_nonneg (j : ℕ) : 0 ≤ reciprocalTail j :=
  mul_nonneg reciprocalConstant_pos.le (by positivity)

private theorem reciprocalTail_one : reciprocalTail 1 = reciprocalConstant := by
  simp [reciprocalTail]

private theorem reciprocalTail_lt (j : ℕ) (hj : 1 ≤ j) :
    reciprocalTail (j + 1) < reciprocalTail j := by
  unfold reciprocalTail
  apply mul_lt_mul_of_pos_left _ reciprocalConstant_pos
  have hpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hpos)
    (pow_lt_pow_left₀ hlt hpos.le (by norm_num))

private theorem reciprocalTail_summable : Summable reciprocalTail :=
  hasSum_zeta_two.summable.mul_left reciprocalConstant

private def reciprocalMass : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal (1 - reciprocalConstant)
  | j + 1 => ENNReal.ofReal (reciprocalTail (j + 1) - reciprocalTail (j + 2))

private theorem reciprocalMass_of_pos {j : ℕ} (hj : 1 ≤ j) :
    reciprocalMass j = ENNReal.ofReal (reciprocalTail j - reciprocalTail (j + 1)) := by
  cases j with
  | zero => omega
  | succ j => rfl

private theorem reciprocalMass_tail {j : ℕ} (hj : 1 ≤ j) :
    ∑' n : ℕ, reciprocalMass (n + j) = ENNReal.ofReal (reciprocalTail j) := by
  have h1 := (summable_nat_add_iff (f := reciprocalTail) j).2 reciprocalTail_summable
  have h2 := (summable_nat_add_iff (f := reciprocalTail) (j + 1)).2 reciprocalTail_summable
  have hsum : (∑' n : ℕ, (reciprocalTail (n + j) - reciprocalTail (n + (j + 1)))) =
      reciprocalTail j := by
    rw [Summable.tsum_sub h1 h2]
    have hleft := reciprocalTail_summable.sum_add_tsum_nat_add j
    have hright := reciprocalTail_summable.sum_add_tsum_nat_add (j + 1)
    rw [Finset.sum_range_succ] at hright
    linarith
  rw [← hsum, ENNReal.ofReal_tsum_of_nonneg (fun n =>
    sub_nonneg.mpr (by simpa only [Nat.add_assoc] using
      (reciprocalTail_lt (n + j) (by omega)).le)) (h1.sub h2)]
  exact tsum_congr fun n => by rw [reciprocalMass_of_pos (by omega), Nat.add_assoc]

private def reciprocalPMF : PMF ℕ :=
  ⟨reciprocalMass, ENNReal.summable.hasSum_iff.mpr (by
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := 1),
      reciprocalMass_tail (j := 1) le_rfl, reciprocalTail_one]
    simp only [Finset.sum_range_one, reciprocalMass]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr reciprocalConstant_lt_one.le)
      reciprocalConstant_pos.le, sub_add_cancel, ENNReal.ofReal_one])⟩

private theorem reciprocalPMF_tail_ENNReal {j : ℕ} (hj : 1 ≤ j) :
    reciprocalPMF.toMeasure (Ici j) = ENNReal.ofReal (reciprocalTail j) := by
  rw [PMF.toMeasure_apply_eq_tsum]
  let f := (Ici j).indicator (fun d => reciprocalPMF d)
  change ∑' d, f d = _
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := j)]
  have hzero : ∑ d ∈ Finset.range j, f d = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    exact indicator_of_notMem (not_le_of_gt (Finset.mem_range.mp hd)) _
  have hs (n : ℕ) : f (n + j) = reciprocalMass (n + j) :=
    indicator_of_mem (show j ≤ n + j by omega) _
  simp only [hzero, hs, zero_add, reciprocalMass_tail hj]

private theorem reciprocalPMF_tail {j : ℕ} (hj : 1 ≤ j) :
    (reciprocalPMF.toMeasure (Ici j)).toReal = 6 / (Real.pi ^ 2 * (j : ℝ) ^ 2) := by
  rw [reciprocalPMF_tail_ENNReal hj, ENNReal.toReal_ofReal (reciprocalTail_nonneg _)]
  simp only [reciprocalTail, reciprocalConstant, div_mul_div_comm, mul_one]

private theorem reciprocalPMF_critical : IsCritical reciprocalPMF := by
  have hμ : offspringMean reciprocalPMF.toMeasure = 1 := by
    rw [offspringMean_eq_tsum_tail]
    have he (j : ℕ) : Ioi j = Ici (j + 1) := by ext k; exact Nat.succ_le_iff.symm
    simp_rw [he, reciprocalPMF_tail_ENNReal (Nat.succ_pos _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => reciprocalTail_nonneg (n + 1))
      ((summable_nat_add_iff 1).2 reciprocalTail_summable)]
    have hs : (∑' n : ℕ, reciprocalTail (n + 1)) = ∑' n, reciprocalTail n := by
      simpa only [Finset.sum_range_one, show reciprocalTail 0 = 0 by simp [reciprocalTail],
        zero_add] using reciprocalTail_summable.sum_add_tsum_nat_add 1
    rw [hs]
    simp only [reciprocalTail, tsum_mul_left, hasSum_zeta_two.tsum_eq]
    have hc : reciprocalConstant * (Real.pi ^ 2 / 6) = 1 := by
      unfold reciprocalConstant
      field_simp [Real.pi_pos.ne']
    rw [hc, ENNReal.ofReal_one]
  rwa [offspringMean_toMeasure] at hμ

private theorem reciprocalPMF_atom_zero : reciprocalPMF 0 ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (sub_pos.mpr reciprocalConstant_lt_one)).ne'

private theorem reciprocalPMF_atom_one : reciprocalPMF 1 ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (sub_pos.mpr (reciprocalTail_lt 1 le_rfl))).ne'

private theorem reciprocalPMF_nondegenerate : reciprocalPMF 1 ≠ 1 := by
  have hle : reciprocalPMF 1 ≤ ENNReal.ofReal reciprocalConstant := by
    change ENNReal.ofReal (reciprocalTail 1 - reciprocalTail 2) ≤ _
    rw [reciprocalTail_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (reciprocalTail_nonneg _))
  exact (hle.trans_lt (by simpa using
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 reciprocalConstant_lt_one)).ne

private theorem reciprocalPMF_infiniteVariance :
    ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw reciprocalPMF) := by
  intro h
  have hs := summable_offspring_secondMoment (Attraction.memLp_offspring_of_integrable_sq h)
  have hshift := (summable_nat_add_iff 1).2 hs
  have hminor : Summable (fun n : ℕ => reciprocalConstant * (1 / ((n + 2 : ℕ) : ℝ))) := by
    apply hshift.of_nonneg_of_le (fun _ =>
      mul_nonneg reciprocalConstant_pos.le (by positivity))
    intro n
    change _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (reciprocalMass (n + 1)).toReal
    rw [reciprocalMass_of_pos (Nat.succ_pos n), ENNReal.toReal_ofReal
      (sub_nonneg.mpr (reciprocalTail_lt (n + 1) (Nat.succ_pos n)).le)]
    simp only [reciprocalTail, Nat.cast_add, Nat.cast_one]
    have hx : 0 < (n : ℝ) + 1 := by positivity
    have hy : 0 < (n : ℝ) + 2 := by positivity
    have he : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    rw [he]
    have hb : (1 : ℝ) / ((n : ℝ) + 2) ≤
        ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) := by
      rw [show ((n : ℝ) + 1) ^ 2 *
          (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) =
          (2 * n + 3) / ((n : ℝ) + 2) ^ 2 by
        field_simp [hx.ne', hy.ne']
        ring]
      apply (le_div_iff₀ (sq_pos_of_pos hy)).2
      rw [show (1 : ℝ) / ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 by
        field_simp [hy.ne']]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ reciprocalConstant * (((n : ℝ) + 1) ^ 2 *
          (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hb reciprocalConstant_pos.le
      _ = _ := by ring
  have hi := hminor.mul_left reciprocalConstant⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ reciprocalConstant_pos.ne', one_mul] at hi
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 hi)

private theorem reciprocalPMF_domain : ∃ B, StableDomain reciprocalPMF 2 B := by
  apply Attraction.exists_stableDomain_of_tail reciprocalPMF_critical
    reciprocalPMF_nondegenerate (by norm_num) (L := fun _ => reciprocalConstant)
    measurable_const (fun _ _ => reciprocalConstant_pos.le)
  · intro _ _
    change Tendsto (fun _ : ℝ => reciprocalConstant / reciprocalConstant) atTop (𝓝 1)
    simp only [div_self reciprocalConstant_pos.ne']
    exact tendsto_const_nhds
  · intro j hj
    rw [reciprocalPMF_tail hj, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, ← one_div,
      mul_comm (1 / (j : ℝ) ^ 2)]
    simp only [reciprocalConstant, div_mul_div_comm, mul_one]

private def reciprocalNorming : ℕ → ℝ := Classical.choose reciprocalPMF_domain

private theorem reciprocalNorming_domain : StableDomain reciprocalPMF 2 reciprocalNorming :=
  Classical.choose_spec reciprocalPMF_domain

example : Tendsto (fun n : ℕ => (n : ℝ) / (reciprocalNorming n) ^ 2) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / (reciprocalNorming n) ^ 2 ≤ 1 := by
  have ht := Survival.tendsto_natCast_div_norming_sq_infiniteVariance
    reciprocalNorming_domain reciprocalPMF_infiniteVariance
  exact ⟨ht, (ht.eventually_lt_const (show (0 : ℝ) < 1 from one_pos)).mono fun _ h => h.le⟩

example :=
  exactConclusions reciprocalNorming_domain atTop_succ
    (admissible_succ_of_atoms reciprocalPMF_atom_zero reciprocalPMF_atom_one)

end BGWTest.GaussianHeightNarrow
