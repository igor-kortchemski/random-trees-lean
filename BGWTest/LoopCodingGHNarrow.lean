/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.LoopCodingGH
import BGW.Looptrees.GaussianCRT
import BGW.LocallyFinite.SizeConditioning
import BGW.LocallyFinite.SubcriticalSurvivalCriterion
import BGW.LocallyFinite.SurvivalBridges
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.StableTrees.BrownianPair
import BGW.StableTrees.Scalar.FiniteVariance
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixtures for Gaussian looptree coding and convergence

The four-child star tests the LCA defect. The singleton and unary tree exercise the
correspondence at both trivial and nonzero distortion bounds. Two explicit offspring laws
exercise the finite- and infinite-variance Gaussian limits.
-/

open BGW BGW.PlaneTree BGW.Looptrees BGW.ContinuumTrees BGW.MetricMeasure
open BGW.StableTrees BGW.StableTrees.DiscreteForest
open BGW.LocallyFinite hiding leaf
open BGW.StableTrees.ExactContour BGW.StableTrees.Scalar BGW.StableTrees.TailPair
open Filter MeasureTheory ProbabilityTheory GromovHausdorff Set Topology
open scoped ENNReal NNReal Topology

noncomputable section

namespace BGWTest.LoopCodingGHNarrow

attribute [local instance] ghMeasurableSpace ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

private def star : PlaneTree := node [leaf, leaf, leaf, leaf]

private def starRoot : Fin star.size := ⟨0, by decide⟩
private def firstChild : Fin star.size := ⟨1, by decide⟩
private def secondChild : Fin star.size := ⟨2, by decide⟩
private def thirdChild : Fin star.size := ⟨3, by decide⟩
private def fourthChild : Fin star.size := ⟨4, by decide⟩

private theorem star_first_loopHeight : loopHeight star firstChild = 1 := by
  rw [loopHeight_eq_sum star firstChild]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, star, firstChild, dfsEquiv_apply_val,
    lukasiewiczCoord, lukasiewicz, cycleDist]
  decide

private theorem star_second_loopHeight : loopHeight star secondChild = 2 := by
  rw [loopHeight_eq_sum star secondChild]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, star, secondChild, dfsEquiv_apply_val,
    lukasiewiczCoord, lukasiewicz, cycleDist]
  decide

private theorem star_fourth_loopHeight : loopHeight star fourthChild = 1 := by
  rw [loopHeight_eq_sum star fourthChild]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, star, fourthChild, dfsEquiv_apply_val,
    lukasiewiczCoord, lukasiewicz, cycleDist]
  decide

example : loopHeight star thirdChild = 2 := by
  rw [loopHeight_eq_sum star thirdChild]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, star, thirdChild, dfsEquiv_apply_val,
    lukasiewiczCoord, lukasiewicz, cycleDist]
  decide

private theorem star_first_second_dist :
    (loopPrimeGraph star).dist
      ⟨star.dfsEquiv firstChild⟩ ⟨star.dfsEquiv secondChild⟩ = 1 := by
  rw [dist_loopPrime_eq_lca star firstChild secondChild starRoot (by rfl)]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, star, firstChild, secondChild, starRoot,
    dfsEquiv_apply_val, lukasiewiczCoord, lukasiewicz, cycleDist]
  decide

private theorem star_first_fourth_dist :
    (loopPrimeGraph star).dist
      ⟨star.dfsEquiv firstChild⟩ ⟨star.dfsEquiv fourthChild⟩ = 2 := by
  rw [dist_loopPrime_eq_lca star firstChild fourthChild starRoot (by rfl)]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, star, firstChild, fourthChild, starRoot,
    dfsEquiv_apply_val, lukasiewiczCoord, lukasiewicz, cycleDist]
  decide

example :
    |((loopPrimeGraph star).dist
      ⟨star.dfsEquiv firstChild⟩ ⟨star.dfsEquiv secondChild⟩ : ℝ) -
      ((loopHeight star firstChild : ℝ) + loopHeight star secondChild -
        2 * (loopHeight star starRoot : ℝ))| = 2 := by
  rw [star_first_second_dist, star_first_loopHeight, star_second_loopHeight]
  have hroot : loopHeight star starRoot = 0 := loopHeight_zero star
  norm_num [hroot]

example :
    |((loopPrimeGraph star).dist
      ⟨star.dfsEquiv firstChild⟩ ⟨star.dfsEquiv fourthChild⟩ : ℝ) -
      ((loopHeight star firstChild : ℝ) + loopHeight star fourthChild -
        2 * (loopHeight star starRoot : ℝ))| = 0 := by
  rw [star_first_fourth_dist, star_first_loopHeight, star_fourth_loopHeight]
  have hroot : loopHeight star starRoot = 0 := loopHeight_zero star
  norm_num [hroot]

example (i j m : Fin star.size) (hij : (star.dfsEquiv i).1 <+: (star.dfsEquiv j).1)
    (hm : (star.dfsEquiv m).1 = lca (star.dfsEquiv i).1 (star.dfsEquiv j).1) :
    |((loopPrimeGraph star).dist ⟨star.dfsEquiv i⟩ ⟨star.dfsEquiv j⟩ : ℝ) -
      ((loopHeight star i : ℝ) + loopHeight star j - 2 * (loopHeight star m : ℝ))| = 0 := by
  have hmi : m = i :=
    star.dfsEquiv.injective (Subtype.ext (hm.trans ((lca_eq_left_iff _ _).mpr hij)))
  subst m
  rw [loopHeight_eq_add_dist_of_prefix star i j hij]
  push_cast
  rw [abs_eq_zero]
  ring

private theorem star_index_zero : (loopCodingIndex star 0 : ℕ) = 0 := by
  simp [loopCodingIndex]

private theorem star_index_one : (loopCodingIndex star 1 : ℕ) = star.size - 1 := by
  simp [loopCodingIndex]

example : loopCodingIndex star 0 ≠ loopCodingIndex star 1 := by
  intro h
  have hval := congrArg Fin.val h
  rw [star_index_zero, star_index_one] at hval
  exact (by decide : 0 ≠ star.size - 1) hval

private def scaleOne : Ioi (0 : ℝ) := ⟨1, one_pos⟩

example : ghDist (ScaledMetric scaleOne (LoopPoint leaf)) (Coding.Space 0) ≤ 1 := by
  have h := ghDist_loop_codedTree_le leaf scaleOne 0 0 (by
    intro s t
    have hidx : loopCodingIndex leaf s = loopCodingIndex leaf t := by
      apply Fin.ext
      simp [loopCodingIndex, show leaf.size = 1 by decide]
    rw [hidx, SimpleGraph.dist_self]
    simp [Coding.codingDist, Coding.intervalMin])
  simpa [scaleOne] using h

private def unary : PlaneTree := node [leaf]
private def unaryRoot : Fin unary.size := ⟨0, by decide⟩
private def unaryChild : Fin unary.size := ⟨1, by decide⟩

private theorem unary_dist :
    (loopPrimeGraph unary).dist
      ⟨unary.dfsEquiv unaryRoot⟩ ⟨unary.dfsEquiv unaryChild⟩ = 1 := by
  rw [dist_loopPrime_eq_lca unary unaryRoot unaryChild unaryRoot (by rfl)]
  norm_num [Finset.sum_filter, Fin.sum_univ_succ, unary, unaryRoot, unaryChild,
    dfsEquiv_apply_val, lukasiewiczCoord, lukasiewicz, cycleDist]
  decide

private def linear : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

private theorem codingDist_linear (s t : unitInterval) :
    Coding.codingDist linear s t = |(s : ℝ) - t| := by
  have hmin : Coding.intervalMin linear s t = ((min s t : unitInterval) : ℝ) := by
    apply le_antisymm
    · exact Coding.intervalMin_le linear s t (left_mem_Icc.mpr (min_le_max : min s t ≤ max s t))
    · exact Coding.le_intervalMin linear s t (fun _ hr => hr.1)
  rw [Coding.codingDist, hmin]
  rcases le_total s t with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from h))]
    change (s : ℝ) + (t : ℝ) - 2 * (s : ℝ) = -((s : ℝ) - (t : ℝ))
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ (s : ℝ) from h))]
    change (s : ℝ) + (t : ℝ) - 2 * (t : ℝ) = (s : ℝ) - (t : ℝ)
    ring

private theorem unary_dist_le_one (i j : Fin unary.size) :
    (loopPrimeGraph unary).dist ⟨unary.dfsEquiv i⟩ ⟨unary.dfsEquiv j⟩ ≤ 1 := by
  have h (k : Fin unary.size) : k = unaryRoot ∨ k = unaryChild := by
    have hk : k.val < 2 := k.isLt
    rcases (show k.val = 0 ∨ k.val = 1 by omega) with e | e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext e)
  rcases h i with rfl | rfl <;> rcases h j with rfl | rfl
  · simp
  · rw [unary_dist]
  · rw [SimpleGraph.dist_comm, unary_dist]
  · simp

private theorem unary_distortion_le_one (s t : unitInterval) :
    |(scaleOne : ℝ) * ((loopPrimeGraph unary).dist
      ⟨unary.dfsEquiv (loopCodingIndex unary s)⟩
      ⟨unary.dfsEquiv (loopCodingIndex unary t)⟩ : ℝ) -
      Coding.codingDist linear s t| ≤ 1 := by
  rw [codingDist_linear]
  have hd : ((loopPrimeGraph unary).dist
      ⟨unary.dfsEquiv (loopCodingIndex unary s)⟩
      ⟨unary.dfsEquiv (loopCodingIndex unary t)⟩ : ℝ) ≤ 1 := by
    exact_mod_cast unary_dist_le_one (loopCodingIndex unary s) (loopCodingIndex unary t)
  have hst : |(s : ℝ) - t| ≤ 1 := abs_le.mpr
    ⟨by linarith [s.property.1, t.property.2], by linarith [s.property.2, t.property.1]⟩
  change |1 * _ - abs ((s : ℝ) - (t : ℝ))| ≤ 1
  have h0 : 0 ≤ ((loopPrimeGraph unary).dist
    ⟨unary.dfsEquiv (loopCodingIndex unary s)⟩
    ⟨unary.dfsEquiv (loopCodingIndex unary t)⟩ : ℝ) := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg ((s : ℝ) - t)]⟩

example : ghDist (ScaledMetric scaleOne (LoopPoint unary)) (Coding.Space linear) ≤ 1 / 2 + 1 :=
  ghDist_loop_codedTree_le unary scaleOne linear 1 unary_distortion_le_one

private theorem unary_index_of_lt_one (s : unitInterval) (hs : (s : ℝ) < 1) :
    loopCodingIndex unary s = unaryRoot := by
  apply Fin.ext
  have hf : ⌊(s : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hs
  simp [loopCodingIndex, unaryRoot, show unary.size = 2 by decide, hf]

example : let s : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    ¬ |(scaleOne : ℝ) * ((loopPrimeGraph unary).dist
      ⟨unary.dfsEquiv (loopCodingIndex unary 0)⟩
      ⟨unary.dfsEquiv (loopCodingIndex unary s)⟩ : ℝ) -
      Coding.codingDist linear 0 s| ≤ 1 / 2 := by
  dsimp only
  rw [unary_index_of_lt_one 0 (by norm_num), unary_index_of_lt_one _ (by norm_num),
    SimpleGraph.dist_self, codingDist_linear]
  norm_num [scaleOne]

example : let s : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ¬ |(scaleOne : ℝ) * ((loopPrimeGraph unary).dist
      ⟨unary.dfsEquiv (loopCodingIndex unary 0)⟩
      ⟨unary.dfsEquiv (loopCodingIndex unary s)⟩ : ℝ) -
      Coding.codingDist linear 0 s| ≤ 0 := by
  dsimp only
  rw [unary_index_of_lt_one 0 (by norm_num), unary_index_of_lt_one _ (by norm_num),
    SimpleGraph.dist_self, codingDist_linear]
  norm_num [scaleOne]

example (μ : PMF ℕ) (n : ℕ) (b : Ioi (0 : ℝ)) (A : Set GHSpace) (hA : MeasurableSet A) :
    ((exactTreeLaw μ n).map (fun τ => scaledLoopGH (finiteTreeOrLeaf τ, b))).toMeasure A =
      (exactTreeLaw μ n).toMeasure
        ((fun τ => scaledLoopGH (finiteTreeOrLeaf τ, b)) ⁻¹' A) := by
  exact Measure.map_apply
    (measurable_scaledLoopGH_maps.2.comp (measurable_finiteTreeOrLeaf.prodMk measurable_const)) hA

example (a : ℝ) (A : Set GHSpace) (hA : MeasurableSet A) :
    ((excLaw 2).map (fun p => toGHSpace (Coding.Space (a • p.2)))).toMeasure A =
      (excLaw 2).toMeasure ((fun p => toGHSpace (Coding.Space (a • p.2))) ⁻¹' A) := by
  exact Measure.map_apply
    (Coding.lipschitzWith_two_toGHSpace.continuous.measurable.comp
      (measurable_snd.const_smul a)) hA

private theorem atTop_succ : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id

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

private def ternaryMass (j : ℕ) : ℝ≥0∞ :=
  if j ≤ 2 then ((1 / 3 : ℝ≥0) : ℝ≥0∞) else 0

private def ternaryPMF : PMF ℕ :=
  PMF.ofFinset ternaryMass {0, 1, 2} (by
    have h : (1 / 3 : ℝ≥0) + 1 / 3 + 1 / 3 = 1 := by norm_num
    have hc := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
    push_cast at hc
    simpa [Finset.sum_insert, ternaryMass, add_assoc, add_left_comm, add_comm] using hc) (by
    intro j hj
    have hj' : ¬ j ≤ 2 := by
      intro h
      interval_cases j <;> simp_all
    simp [ternaryMass, hj'])

private theorem ternaryPMF_apply (j : ℕ) : ternaryPMF j = ternaryMass j := rfl

private theorem ternary_critical : IsCritical ternaryPMF := by
  change ∑' j : ℕ, (j : ℝ≥0∞) * ternaryPMF j = 1
  rw [tsum_eq_sum (s := {0, 1, 2})]
  · have h : (1 / 3 : ℝ≥0) + 2 * (1 / 3) = 1 := by norm_num
    have hc := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
    push_cast at hc
    simpa [Finset.sum_insert, ternaryPMF_apply, ternaryMass] using hc
  · intro j hj
    have hj' : ¬ j ≤ 2 := by
      intro h
      interval_cases j <;> simp_all
    simp [ternaryPMF_apply, ternaryMass, hj']

private theorem ternary_atom_zero : ternaryPMF 0 ≠ 0 := by
  simp [ternaryPMF_apply, ternaryMass]

private theorem ternary_atom_one : ternaryPMF 1 ≠ 0 := by
  simp [ternaryPMF_apply, ternaryMass]

private theorem ternary_nondegenerate : ternaryPMF 1 ≠ 1 := by
  rw [ternaryPMF_apply, ternaryMass, ite_eq_left (by decide)]
  exact_mod_cast (show (1 / 3 : ℝ≥0) ≠ 1 by norm_num)

private theorem ternary_le_two_of_mass {j : ℕ} (hj : ternaryPMF j ≠ 0) : j ≤ 2 := by
  by_contra! h
  exact hj (by simp [ternaryPMF_apply, ternaryMass, h.not_ge])

private theorem ternary_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 ternaryPMF.toMeasure := by
  apply MemLp.of_bound (C := 2) (measurable_of_countable _).aestronglyMeasurable
  filter_upwards [ae_toMeasure_ne_zero (μ := ternaryPMF)] with j hj
  rw [Real.norm_of_nonneg (Nat.cast_nonneg j)]
  exact_mod_cast ternary_le_two_of_mass hj

private theorem ternary_admissible (k : ℕ) : Admissible ternaryPMF (k + 1) :=
  admissible_succ_of_atoms ternary_atom_zero ternary_atom_one k

private theorem ternary_step_secondMoment :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw ternaryPMF = 2 / 3 := by
  have hi := (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).1
    (memLp_step_of_memLp_offspring ternary_finiteVariance)
  rw [stepLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable] at hi
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have hi' : Integrable (fun x : ℕ => (((x : ℤ) - 1 : ℤ) : ℝ) ^ 2) ternaryPMF.toMeasure :=
    hi
  rw [PMF.integral_eq_tsum _ _ hi', tsum_eq_sum (s := {0, 1, 2})]
  · norm_num [Finset.sum_insert, ternaryPMF_apply, ternaryMass, smul_eq_mul, ENNReal.toReal_inv]
  · intro j hj
    have he : ternaryPMF j = 0 := by
      by_contra h
      have hh := ternary_le_two_of_mass h
      interval_cases j <;> simp_all
    simp [he]

private def ternaryNorming (n : ℕ) : ℝ := (Real.sqrt (2 / 3) / Real.sqrt 2) * Real.sqrt n

private theorem ternary_domain : StableDomain ternaryPMF 2 ternaryNorming := by
  unfold ternaryNorming
  simpa only [ternary_step_secondMoment] using
    stableDomain_of_finiteVariance ternary_critical ternary_nondegenerate ternary_finiteVariance

private theorem ternaryNorming_sq (n : ℕ) : (ternaryNorming n) ^ 2 = (n : ℝ) / 3 := by
  rw [ternaryNorming, mul_pow, div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 / 3 : ℝ)),
    Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

private theorem ternary_ratio :
    Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (ternaryNorming (k + 1)) ^ 2)
      atTop (𝓝 3) := by
  have h (k : ℕ) : ((k + 1 : ℕ) : ℝ) / (ternaryNorming (k + 1)) ^ 2 = 3 := by
    rw [ternaryNorming_sq]
    field_simp
  simp only [h, tendsto_const_nhds]

private theorem ternary_evenMass : evenMass ternaryPMF = 2 / 3 := by
  have hset : {j : ℕ | Even j} ∩ ternaryPMF.support = (↑({0, 2} : Finset ℕ) : Set ℕ) ∩
      ternaryPMF.support := by
    ext j
    constructor
    · rintro ⟨hj, hs⟩
      have h := ternary_le_two_of_mass ((ternaryPMF.mem_support_iff j).mp hs)
      refine ⟨?_, hs⟩
      interval_cases j <;> first
        | decide
        | exact ((by decide : ¬ Even (1 : ℕ)) hj).elim
    · rintro ⟨hj, hs⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hj
      rcases hj with rfl | rfl <;> exact ⟨by decide, hs⟩
  unfold evenMass
  rw [measureReal_def, ternaryPMF.toMeasure_apply_eq_of_inter_support_eq
    MeasurableSet.of_discrete MeasurableSet.of_discrete hset, PMF.toMeasure_apply_finset]
  norm_num [Finset.sum_insert, ternaryPMF_apply, ternaryMass]
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem ternary_residual_coefficient : (1 - evenMass ternaryPMF / 4 : ℝ) = 5 / 6 := by
  norm_num [ternary_evenMass]

private theorem ternary_coefficient :
    (1 / 2 + (1 - evenMass ternaryPMF / 4) * 3 : ℝ) = 3 := by
  norm_num [ternary_residual_coefficient]

private theorem ternary_maxDegree (k : ℕ) :
    ∀ᵐ t ∂(exactPlaneTreeLaw ternaryPMF (k + 1) : Measure PlaneTree), t.maxDegree ≤ 2 := by
  rw [ae_iff_of_countable]
  intro t ht
  have hw : PlaneTree.weight (fun d => ternaryPMF.toMeasure {d}) t ≠ 0 := by
    intro hz
    apply ht
    change (Measure.map finiteTreeOrLeaf (exactTreeLaw ternaryPMF (k + 1) : Measure _)) {t} = 0
    rw [Measure.map_apply measurable_finiteTreeOrLeaf (measurableSet_singleton _)]
    let P : Measure BGW.LocallyFinite.Tree := exactTreeLaw ternaryPMF (k + 1)
    have heq : finiteTreeOrLeaf ⁻¹' {t} =ᵐ[P] {t.toLocallyFinite} := by
      filter_upwards [ae_exactTreeLaw_finite_size (ternary_admissible k)] with τ hτ
      obtain ⟨s, rfl⟩ := (exists_toLocallyFinite_iff τ).mpr hτ.1
      apply propext
      simp [finiteTreeOrLeaf_toLocallyFinite, PlaneTree.toLocallyFinite_injective.eq_iff]
    rw [measure_congr heq]
    change (exactTreeLaw ternaryPMF (k + 1) : Measure _) {t.toLocallyFinite} = 0
    rw [exactTreeLaw_toMeasure _ _ (ternary_admissible k), cond_sizeEvent_singleton, hz,
      ENNReal.zero_div, ite_self]
  apply ternary_le_two_of_mass
  have hden : t.degrees ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [length_degrees]
    exact t.size_pos
  have hm := (PlaneTree.weight_ne_zero_iff _ _).1 hw t.maxDegree
    (BGW.Probability.WordStatistics.listMaxDegree_mem hden)
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hm

example (k : ℕ) : ∀ᵐ t ∂(exactPlaneTreeLaw ternaryPMF (k + 1) : Measure PlaneTree),
    ∀ i : Fin t.size, loopHeight t i = t.height i :=
  (ternary_maxDegree k).mono fun _ ht i => loopHeight_eq_height_of_maxDegree_le_two ht i

example (k : ℕ) :
    ∀ᵐ t ∂(exactPlaneTreeLaw ternaryPMF (k + 1) : Measure PlaneTree),
      loopHeightPath ternaryNorming (k + 1) t =
        (3 : ℝ) • treeHeightPath ternaryNorming (k + 1) 1 t.toLocallyFinite := by
  filter_upwards [ternary_maxDegree k] with t ht
  have he (i : ℕ) : loopHeight t i = t.heightSeq i := by
    by_cases hi : i < t.size
    · rw [heightSeq_of_lt t hi]
      exact loopHeight_eq_height_of_maxDegree_le_two ht ⟨i, hi⟩
    · rw [heightSeq_of_le t (le_of_not_gt hi), loopHeight_of_size_le (le_of_not_gt hi)]
  have he' (u : ℝ) : loopHeightLin t u = t.heightLin u := by simp [loopHeightLin, heightLin, he]
  let H : C(unitInterval, ℝ) := treeHeightPath ternaryNorming (k + 1) 1 t.toLocallyFinite
  ext s
  change loopHeightPath ternaryNorming (k + 1) t s = ((3 : ℝ) • H) s
  rw [loopHeightPath_apply, he', ContinuousMap.smul_apply, smul_eq_mul]
  have hs : H s = ternaryNorming (k + 1) / ((k + 1 : ℕ) : ℝ) *
      t.heightLin (((k + 1 : ℕ) : ℝ) * (s : ℝ)) :=
    treeHeightPath_toLocallyFinite ternaryNorming (k + 1) 1 t s
  rw [hs]
  have hn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hBn := (norming_pos_of_admissible ternary_domain (ternary_admissible k)).ne'
  have hcoeff : 1 / ternaryNorming (k + 1) =
      3 * (ternaryNorming (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    field_simp [hn, hBn]
    nlinarith [ternaryNorming_sq (k + 1)]
  rw [hcoeff]
  ring

private theorem map_brownian_height {X : Type*} [MeasurableSpace X]
    (F : C(unitInterval, ℝ) → X) (hF : Measurable F) :
    (excLaw 2).map (fun p => F p.2) =
      VervaatBridge.law.map (fun e => F (Real.sqrt 2 • e)) := by
  have hscale : Continuous (fun e : C(unitInterval, ℝ) => Real.sqrt 2 • e) := by fun_prop
  apply Subtype.ext
  change (excLaw 2).toMeasure.map (F ∘ Prod.snd) =
    VervaatBridge.law.toMeasure.map (F ∘ fun e => Real.sqrt 2 • e)
  exact (Measure.map_map hF measurable_snd).symm.trans
    ((congrArg (fun p : ProbabilityMeasure C(unitInterval, ℝ) => p.toMeasure.map F)
      BrownianIdentification.excLaw_two_map_snd).trans (Measure.map_map hF hscale.measurable))

example : Tendsto (fun k : ℕ => (exactTreeLaw ternaryPMF (k + 1)).map (fun τ =>
    (treeContourPath ternaryNorming (k + 1) 1 τ, treeHeightPath ternaryNorming (k + 1) 1 τ,
      loopHeightPath ternaryNorming (k + 1) (finiteTreeOrLeaf τ)))) atTop
    (𝓝 (VervaatBridge.law.map (fun e : C(unitInterval, ℝ) =>
      (Real.sqrt 2 • e, Real.sqrt 2 • e, (3 * Real.sqrt 2) • e)))) := by
  have h := tendsto_exactContourHeightLoopHeight_of_scale ternary_domain atTop_succ
    ternary_admissible ternary_ratio
  rw [ternary_coefficient] at h
  let F (g : C(unitInterval, ℝ)) := (g, g, (3 : ℝ) • g)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have he := map_brownian_height F hF.measurable
  have he' : VervaatBridge.law.map (fun e => F (Real.sqrt 2 • e)) =
      VervaatBridge.law.map (fun e : C(unitInterval, ℝ) =>
        (Real.sqrt 2 • e, Real.sqrt 2 • e, (3 * Real.sqrt 2) • e)) := by
    apply congrArg (fun f => VervaatBridge.law.map f)
    funext e
    dsimp only [F]
    rw [smul_smul]
  exact (congrArg (fun Q => Tendsto (_ : ℕ → _) atTop (𝓝 Q)) (he.trans he')).mp h

example : Tendsto (fun k : ℕ => (exactTreeLaw ternaryPMF (k + 1)).map (fun τ =>
    scaledLoopGH (finiteTreeOrLeaf τ, ⟨ternaryNorming (k + 1),
      norming_pos_of_admissible ternary_domain (ternary_admissible k)⟩))) atTop
    (𝓝 (VervaatBridge.law.map (fun e : C(unitInterval, ℝ) =>
      toGHSpace (Coding.Space ((3 * Real.sqrt 2) • e))))) := by
  have h := tendsto_exactLoop_gh_crt_of_scale ternary_domain atTop_succ
    ternary_admissible ternary_ratio
  rw [ternary_coefficient] at h
  let F (g : C(unitInterval, ℝ)) := toGHSpace (Coding.Space ((3 : ℝ) • g))
  have hscale : Continuous (fun g : C(unitInterval, ℝ) => (3 : ℝ) • g) := by fun_prop
  have hF : Continuous F := Coding.lipschitzWith_two_toGHSpace.continuous.comp hscale
  have he := map_brownian_height F hF.measurable
  have he' : VervaatBridge.law.map (fun e => F (Real.sqrt 2 • e)) =
      VervaatBridge.law.map (fun e : C(unitInterval, ℝ) =>
        toGHSpace (Coding.Space ((3 * Real.sqrt 2) • e))) := by
    apply congrArg (fun f => VervaatBridge.law.map f)
    funext e
    exact congrArg (fun g : C(unitInterval, ℝ) => toGHSpace (Coding.Space g))
      (smul_smul (3 : ℝ) (Real.sqrt 2) e)
  exact (congrArg (fun Q => Tendsto (_ : ℕ → _) atTop (𝓝 Q)) (he.trans he')).mp h

private theorem reciprocal_admissible (k : ℕ) : Admissible reciprocalPMF (k + 1) :=
  admissible_succ_of_atoms reciprocalPMF_atom_zero reciprocalPMF_atom_one k

example : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (reciprocalNorming (k + 1)) ^ 2)
    atTop (𝓝 0) :=
  (Survival.tendsto_natCast_div_norming_sq_infiniteVariance
    reciprocalNorming_domain reciprocalPMF_infiniteVariance).comp atTop_succ

example : Tendsto (fun k : ℕ => (exactTreeLaw reciprocalPMF (k + 1)).map (fun τ =>
    scaledLoopGH (finiteTreeOrLeaf τ, ⟨reciprocalNorming (k + 1),
      norming_pos_of_admissible reciprocalNorming_domain (reciprocal_admissible k)⟩))) atTop
    (𝓝 ((excLaw 2).map (fun p => toGHSpace (Coding.Space ((1 / 2 : ℝ) • p.2))))) :=
  tendsto_exactLoop_gh_crt_infiniteVariance reciprocalNorming_domain
    reciprocalPMF_infiniteVariance atTop_succ reciprocal_admissible

end BGWTest.LoopCodingGHNarrow
