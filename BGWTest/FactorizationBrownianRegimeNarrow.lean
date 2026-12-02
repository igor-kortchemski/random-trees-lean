/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.FactorizationBrownianRegime
import BGW.Multitype.TwoType.ExceptionalRootTransferConstructionAux
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Narrow checks for the exact [FerayKortchemski2018] rows and scale-free Brownian regime.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.Skorokhod
open BGW.Probability.BridgeConvergence
open scoped ENNReal NNReal Topology BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

/-- Total size of the concrete half-row test sequence. -/
private def factorizationTestSize (j : ℕ) : ℕ := 2 * (j + 1)

/-- White parameter of the half-row test sequence. -/
private def factorizationTestK (j : ℕ) : ℕ := j + 1

/-- The half-row test sequence satisfies `K < m` at every index. -/
private theorem factorizationTestK_lt (j : ℕ) : factorizationTestK j < factorizationTestSize j := by
  simp only [factorizationTestK, factorizationTestSize]
  omega


/-- The half-row test sequence has divergent total size. -/
private theorem factorizationTestSize_tendsto : Tendsto factorizationTestSize atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  simp only [factorizationTestSize]
  omega


/-- The half-row test sequence has ratio one half and divergent moving-LLT scale. -/
private theorem factorizationTestRegime :
    Tendsto (fun j => (factorizationTestK j : ℝ) / factorizationTestSize j) atTop
      (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun j => (factorizationTestK j : ℝ) / Real.sqrt (factorizationTestSize j))
      atTop atTop := by
  have hK : Tendsto factorizationTestK atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    simp only [factorizationTestK]
    omega
  constructor
  · convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop
      (𝓝 ((1 / 2 : ℝ)))) using 1
    funext j
    simp only [factorizationTestK, factorizationTestSize]
    have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  · have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
    have hf := hs.const_mul_atTop (show 0 < (Real.sqrt 2)⁻¹ by positivity)
    apply hf.congr'
    filter_upwards with j
    simp only [Function.comp_def, factorizationTestK, factorizationTestSize]
    have hk : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hk0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk
    rw [show (((2 : ℕ) * (j + 1) : ℕ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) by push_cast; ring]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs : Real.sqrt (((j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [hk0, hs]
    exact Real.sq_sqrt (by positivity)


/-- The factor on the half-row fixture is exactly `sqrt 2`. -/
private theorem factorizationTestScaleFactor :
    BrownianScaleFactor (1 / 2 : ℝ) = Real.sqrt 2 := by
  rw [BrownianScaleFactor, alpha_eq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)]
  have hs : Real.sqrt ((1 / 2 : ℝ) / (1 - 1 / 2)) = 1 := by norm_num
  rw [hs]
  norm_num


/-- Fixed-atom row convergence on the actual half-row sequence. -/
private theorem factorizationTestRows (c : VertexType) (k : ℕ) :
    Tendsto (fun j => rows (factorizationTestSize j - factorizationTestK j)
      (factorizationTestK j + 1) c k) atTop
      (𝓝 (limitingRows (1 / 2 : ℝ) c k)) := by
  exact tendsto_rows_of_ratio factorizationTestSize factorizationTestK
    factorizationTestSize_tendsto factorizationTestRegime.1
    (by norm_num) (by norm_num) c k


/-- The actual half-row recombination coefficients converge to `alpha (1/2)`. -/
private theorem factorizationTestTendstoAlpha :
    Tendsto (fun j => ((factorizationTestSize j - factorizationTestK j : ℕ) : ℝ) *
      Dbullet (factorizationTestSize j) (factorizationTestK j) /
      (((factorizationTestK j + 1 : ℕ) : ℝ) *
        Dcirc (factorizationTestSize j) (factorizationTestK j))) atTop
      (𝓝 (alpha (1 / 2 : ℝ))) := by
  exact tendsto_alpha factorizationTestSize factorizationTestK
    factorizationTestSize_tendsto factorizationTestRegime.1
    (by norm_num) (by norm_num)


/-- The half-row Brownian scale diverges. -/
private theorem factorizationTestBrownianScale :
    Tendsto (fun j => BrownianScale (1 / 2 : ℝ)
      (factorizationTestSize j) (factorizationTestK j)) atTop atTop := by
  exact tendsto_brownianScale factorizationTestSize factorizationTestK
    factorizationTestSize_tendsto factorizationTestRegime.1
    (by norm_num) (by norm_num)


/-- The residual-path limit on the actual half-row sequence. -/
private theorem factorizationTestShiftedResidual :
    Tendsto (fun j => shiftedResidualPathLaw (factorizationTestSize j) (factorizationTestK j)
      (factorizationTestK_lt j) (BrownianScale (1 / 2 : ℝ)
        (factorizationTestSize j) (factorizationTestK j))) atTop
      (𝓝 brownianExcursionLaw) := by
  exact tendsto_shiftedResidual_excursion factorizationTestSize factorizationTestK factorizationTestK_lt
    factorizationTestSize_tendsto factorizationTestRegime.1 (by norm_num) (by norm_num)


/-- The actual half-row sequence has both clock and corner limits. -/
private theorem factorizationTestShiftedClockAndCorner {ε : ℝ} (hε : 0 < ε) :
    (Tendsto (fun j => ((shiftedRootCountLaw (factorizationTestSize j)
      (factorizationTestK j) (factorizationTestK_lt j)).toOuterMeasure
      {s | ε ≤ whiteChildPrefixClockError s.1.tree (factorizationTestK j + 1)}).toReal)
      atTop (𝓝 0)) ∧
    (Tendsto (fun j => ((shiftedRootCountLaw (factorizationTestSize j)
      (factorizationTestK j) (factorizationTestK_lt j)).toOuterMeasure
      {s | ε ≤ (countCellBlackRightCornerMax s : ℝ) /
        (factorizationTestSize j : ℝ)}).toReal) atTop (𝓝 0)) := by
  exact tendsto_shiftedClock_and_corner factorizationTestSize factorizationTestK factorizationTestK_lt
    factorizationTestSize_tendsto factorizationTestRegime.1 (by norm_num) (by norm_num) hε


/-- Total size of the asymmetric quarter-row test sequence. -/
private def factorizationQuarterSize (j : ℕ) : ℕ := 4 * (j + 1)

/-- White parameter of the quarter-row test sequence. -/
private def factorizationQuarterK (j : ℕ) : ℕ := j + 1

/-- The quarter-row test sequence satisfies `K < m` at every index. -/
private theorem factorizationQuarterK_lt (j : ℕ) : factorizationQuarterK j < factorizationQuarterSize j := by
  simp only [factorizationQuarterK, factorizationQuarterSize]
  omega


/-- The quarter-row test sequence has divergent total size. -/
private theorem factorizationQuarterSize_tendsto : Tendsto factorizationQuarterSize atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  simp only [factorizationQuarterSize]
  omega


/-- The quarter-row sequence has ratio one quarter and divergent moving-LLT scale. -/
private theorem factorizationQuarterRegime :
    Tendsto (fun j => (factorizationQuarterK j : ℝ) / factorizationQuarterSize j) atTop
      (𝓝 (1 / 4 : ℝ)) ∧
    Tendsto (fun j => (factorizationQuarterK j : ℝ) / Real.sqrt (factorizationQuarterSize j))
      atTop atTop := by
  have hK : Tendsto factorizationQuarterK atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    simp only [factorizationQuarterK]
    omega
  constructor
  · convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 4 : ℝ)) atTop
      (𝓝 ((1 / 4 : ℝ)))) using 1
    funext j
    simp only [factorizationQuarterK, factorizationQuarterSize]
    have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  · have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
    have hf := hs.const_mul_atTop (show 0 < (1 / 2 : ℝ) by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hf
    filter_upwards with j
    have hk : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hlt : (1 / 2 : ℝ) * Real.sqrt ((factorizationQuarterK j : ℝ)) ≤
        (factorizationQuarterK j : ℝ) / Real.sqrt (factorizationQuarterSize j) := by
      have heq : (1 / 2 : ℝ) * Real.sqrt ((factorizationQuarterK j : ℝ)) =
          (factorizationQuarterK j : ℝ) / Real.sqrt (factorizationQuarterSize j) := by
        simp only [factorizationQuarterK, factorizationQuarterSize]
        have hk : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show (((4 : ℕ) * (j + 1) : ℕ) : ℝ) = 4 * ((j + 1 : ℕ) : ℝ) by
          push_cast; ring]
        have h42 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h42]
        have hs : Real.sqrt (((j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [hk, hs]
        rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ))]
      exact heq.le
    exact hlt


/-- The quarter-row limiting recombination coefficient is `1 / sqrt 3`. -/
private theorem factorizationQuarterAlpha : alpha (1 / 4 : ℝ) = 1 / Real.sqrt 3 := by
  rw [alpha_eq (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)]
  rw [show (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 by norm_num,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]


/-- The quarter-row scale factor is `2 / sqrt 3`. -/
private theorem factorizationQuarterScaleFactor :
    BrownianScaleFactor (1 / 4 : ℝ) = 2 / Real.sqrt 3 := by
  rw [BrownianScaleFactor_eq (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 : ℝ) / 4 < 1)]
  have h42 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
    show (4 : ℝ) = 4 by rfl, h42]
  field_simp


/-- Fixed-atom row convergence on the asymmetric quarter-row sequence. -/
private theorem factorizationQuarterRows (c : VertexType) (k : ℕ) :
    Tendsto (fun j => rows (factorizationQuarterSize j - factorizationQuarterK j)
      (factorizationQuarterK j + 1) c k) atTop
      (𝓝 (limitingRows (1 / 4 : ℝ) c k)) := by
  exact tendsto_rows_of_ratio factorizationQuarterSize factorizationQuarterK factorizationQuarterSize_tendsto factorizationQuarterRegime.1
    (by norm_num) (by norm_num) c k


/-- The actual quarter-row recombination coefficients converge to `alpha (1/4)`. -/
private theorem factorizationQuarterTendstoAlpha :
    Tendsto (fun j => ((factorizationQuarterSize j - factorizationQuarterK j : ℕ) : ℝ) *
      Dbullet (factorizationQuarterSize j) (factorizationQuarterK j) /
      (((factorizationQuarterK j + 1 : ℕ) : ℝ) *
        Dcirc (factorizationQuarterSize j) (factorizationQuarterK j))) atTop
      (𝓝 (alpha (1 / 4 : ℝ))) := by
  exact tendsto_alpha factorizationQuarterSize factorizationQuarterK factorizationQuarterSize_tendsto factorizationQuarterRegime.1
    (by norm_num) (by norm_num)


/-- The quarter-row Brownian scale diverges. -/
private theorem factorizationQuarterBrownianScale :
    Tendsto (fun j => BrownianScale (1 / 4 : ℝ)
      (factorizationQuarterSize j) (factorizationQuarterK j)) atTop atTop := by
  exact tendsto_brownianScale factorizationQuarterSize factorizationQuarterK factorizationQuarterSize_tendsto factorizationQuarterRegime.1
    (by norm_num) (by norm_num)


/-- The residual-path limit on the asymmetric quarter-row sequence. -/
private theorem factorizationQuarterShiftedResidual :
    Tendsto (fun j => shiftedResidualPathLaw (factorizationQuarterSize j) (factorizationQuarterK j)
      (factorizationQuarterK_lt j) (BrownianScale (1 / 4 : ℝ)
        (factorizationQuarterSize j) (factorizationQuarterK j))) atTop
      (𝓝 brownianExcursionLaw) := by
  exact tendsto_shiftedResidual_excursion factorizationQuarterSize factorizationQuarterK factorizationQuarterK_lt
    factorizationQuarterSize_tendsto factorizationQuarterRegime.1 (by norm_num) (by norm_num)


/-- The quarter-row sequence has both clock and corner limits. -/
private theorem factorizationQuarterShiftedClockAndCorner {ε : ℝ} (hε : 0 < ε) :
    (Tendsto (fun j => ((shiftedRootCountLaw (factorizationQuarterSize j)
      (factorizationQuarterK j) (factorizationQuarterK_lt j)).toOuterMeasure
      {s | ε ≤ whiteChildPrefixClockError s.1.tree (factorizationQuarterK j + 1)}).toReal)
      atTop (𝓝 0)) ∧
    (Tendsto (fun j => ((shiftedRootCountLaw (factorizationQuarterSize j)
      (factorizationQuarterK j) (factorizationQuarterK_lt j)).toOuterMeasure
      {s | ε ≤ (countCellBlackRightCornerMax s : ℝ) /
        (factorizationQuarterSize j : ℝ)}).toReal) atTop (𝓝 0)) := by
  exact tendsto_shiftedClock_and_corner factorizationQuarterSize factorizationQuarterK factorizationQuarterK_lt
    factorizationQuarterSize_tendsto factorizationQuarterRegime.1 (by norm_num) (by norm_num) hε


/-- At `(m,K)=(4,1)`, the two actual parameters are `2/5` and `3/5`. -/
private theorem factorizationFiniteQuarterParameters :
    parameter 3 2 .even = (2 / 5 : ℝ≥0) ∧ parameter 3 2 .odd = (3 / 5 : ℝ≥0) := by
  norm_num [parameter]


/-- At `(m,K)=(4,1)`, the two actual row means are `2/3` and `3/2`. -/
private theorem factorizationFiniteQuarterMeans :
    (∑' k : ℕ, (k : ℝ) * (rows 3 2 .even k : ℝ)) = (2 : ℝ) / 3 ∧
    (∑' k : ℕ, (k : ℝ) * (rows 3 2 .odd k : ℝ)) = (3 : ℝ) / 2 := by
  exact rows_mean (N := 3) (A := 2) (by omega) (by omega)


/-- At `(m,K)=(4,1)`, the two actual variances are `50/27` and `75/8`. -/
private theorem factorizationFiniteQuarterVariances :
    variance (parameter 3 2 .even) = (50 : ℝ) / 27 ∧
    variance (parameter 3 2 .odd) = (75 : ℝ) / 8 := by
  have hp := factorizationFiniteQuarterParameters
  constructor
  · rw [variance_eq (parameter_lt_one (by omega : 0 < 3) (by omega : 0 < 2) .even), hp.1]
    norm_num
  · rw [variance_eq (parameter_lt_one (by omega : 0 < 3) (by omega : 0 < 2) .odd), hp.2]
    norm_num


/-- Both totalized-PMF branches agree with their defining expressions. -/
private theorem factorizationTestPMFBranches :
    rowPMF (1 / 2 : ℝ≥0) 2 = (row (1 / 2 : ℝ≥0) 2 : ℝ≥0∞) ∧
      rowPMF 1 = PMF.pure 0 := by
  constructor
  · exact rowPMF_apply _ (by norm_num) _
  · exact rowPMF_of_one_le le_rfl

/-- The concrete unit black/white parameter means are both one. -/
private theorem factorizationFiniteUnitMeans :
    (∑' k : ℕ, (k : ℝ) * (rows 1 1 .even k : ℝ)) = 1 ∧
    (∑' k : ℕ, (k : ℝ) * (rows 1 1 .odd k : ℝ)) = 1 := by
  convert rows_mean (N := 1) (A := 1) (by omega) (by omega) using 1 <;> norm_num

/-- At `(m,K)=(4,2)`, the two actual parameters are `3/5` and `2/5`. -/
private theorem factorizationFiniteHalfParameters :
    parameter 2 3 .even = (3 / 5 : ℝ≥0) ∧ parameter 2 3 .odd = (2 / 5 : ℝ≥0) := by
  norm_num [parameter]

/-- At `(m,K)=(4,2)`, the two actual row means are `3/2` and `2/3`. -/
private theorem factorizationFiniteHalfMeans :
    (∑' k : ℕ, (k : ℝ) * (rows 2 3 .even k : ℝ)) = (3 : ℝ) / 2 ∧
    (∑' k : ℕ, (k : ℝ) * (rows 2 3 .odd k : ℝ)) = (2 : ℝ) / 3 := by
  exact rows_mean (N := 2) (A := 3) (by omega) (by omega)

/-- Both parameters of the concrete unit cell are one half. -/
private theorem factorizationFiniteUnitParameters :
    parameter 1 1 .even = (1 / 2 : ℝ≥0) ∧ parameter 1 1 .odd = (1 / 2 : ℝ≥0) := by
  norm_num [parameter]

/-- Plain imports expose the defining bodies of the public row and scale. -/
private theorem factorizationRowAndBrownianScale_eq (p : ℝ≥0) (k : ℕ) (γ : ℝ) (m K : ℕ) :
    row p k = Real.toNNReal (Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial)) ∧
    BrownianScale γ m K = Real.sqrt (1 + alpha γ ^ 2) *
      Real.sqrt (variance (parameter (m - K) (K + 1) .odd) * (K : ℝ)) := by
  exact ⟨rfl, rfl⟩

/-- The explicit positive tree used for concrete full-support cell checks. -/
private def acceptanceCellTree (N A : ℕ) : BGW.PlaneTree :=
  .node (.node (List.replicate (N - 1) .leaf) :: List.replicate (A - 1) .leaf)

private theorem count_acceptanceCellTree (N A : ℕ) (hN : 0 < N) (hA : 0 < A) :
    count ⟨acceptanceCellTree N A, .even⟩ .even = N ∧
      count ⟨acceptanceCellTree N A, .even⟩ .odd = A := by
  have hNs : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hAs : A - 1 + 1 = A := Nat.sub_add_cancel hA
  constructor <;>
    simp [acceptanceCellTree, count, parityDegrees_node, BGW.PlaneTree.leaf, hNs, hAs]

private def acceptanceCell (N A : ℕ) (hN : 0 < N) (hA : 0 < A) : CountCell .even N A :=
  ⟨⟨acceptanceCellTree N A, .even⟩, rfl, (count_acceptanceCellTree N A hN hA).1,
    (count_acceptanceCellTree N A hN hA).2⟩

private theorem acceptanceWeight_pos (N A : ℕ) (hN : 0 < N) (hA : 0 < A) (N' A' : ℕ)
    (hN' : 0 < N') (hA' : 0 < A') :
    0 < twoTypeWeight (rows N A) (acceptanceCell N' A' hN' hA').1 := by
  have hw : ∀ c k, 0 < rows N A c k := fun c k => row_pos (parameter_pos hN hA c) k
  change 0 < (parityWeights ((rows N A) .even) ((rows N A) .odd)
    (acceptanceCellTree N' A')).1
  rw [acceptanceCellTree, parityWeights_even_node]
  apply mul_pos (hw _ _)
  apply List.prod_pos
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  simp only [List.mem_cons, List.mem_replicate] at ht
  rcases ht with rfl | ht
  · rw [parityWeights_odd_node]
    apply mul_pos (hw _ _)
    apply List.prod_pos
    intro y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    have hsleaf : u = .leaf := (List.mem_replicate.mp hu).2
    subst u
    simp [BGW.PlaneTree.leaf, parityWeights, hw]
  · have htleaf : t = .leaf := ht.2
    subst t
    simp [BGW.PlaneTree.leaf, parityWeights, hw]

private theorem acceptance_count_pos (N A N' A' : ℕ)
    (hN : 0 < N) (hA : 0 < A) (hN' : 0 < N') (hA' : 0 < A') :
    0 < countNormalizer (rows N A) .even N' A' := by
  classical
  unfold countNormalizer
  exact Finset.sum_pos' (fun _ _ => bot_le)
    ⟨acceptanceCell N' A' hN' hA', Finset.mem_univ _,
      acceptanceWeight_pos N A hN hA N' A' hN' hA'⟩

/-- Every cell in the `C=1` half-row box is positive from `j=2` onward. -/
private theorem factorizationTestCells {j : ℕ} (hj : 2 ≤ j) (a U V : ℕ)
    (ha : a ≤ 1) (hU : U ≤ 1) (hV : V ≤ 1) :
    0 < countNormalizer (rows (factorizationTestSize j - factorizationTestK j)
      (factorizationTestK j + 1)) .even
      (factorizationTestSize j - factorizationTestK j - 1 - V)
      (factorizationTestK j + 1 - a - U) := by
  apply acceptance_count_pos <;> simp only [factorizationTestSize, factorizationTestK] <;> omega

/-- The two concrete `(a,U,V)` cells at `j=2` have the displayed totals. -/
private theorem factorizationTestCellCoordinates :
    (factorizationTestSize 2 - factorizationTestK 2 - 1 - 0,
      factorizationTestK 2 + 1 - 0 - 0) = (2, 4) ∧
    (factorizationTestSize 2 - factorizationTestK 2 - 1 - 1,
      factorizationTestK 2 + 1 - 0 - 0) = (1, 4) := by
  norm_num [factorizationTestSize, factorizationTestK]

/-- The bounded-cell ordinary path and clock premises specialize at both requested cells. -/
private theorem factorizationTestOrdinarySpots :
    ∃ n₀ : ℕ, ∃ hc : ∀ (n : Set.Ici n₀) (a U V : ℕ),
      a ≤ 1 → U ≤ 1 → V ≤ 1 →
        0 < countNormalizer (rows (factorizationTestSize n - factorizationTestK n)
          (factorizationTestK n + 1)) .even
          (factorizationTestSize n - factorizationTestK n - 1 - V)
          (factorizationTestK n + 1 - a - U),
      (Tendsto (fun n : Set.Ici n₀ => ordinaryResidualPathLaw
        (rows (factorizationTestSize n - factorizationTestK n) (factorizationTestK n + 1))
        (factorizationTestSize n - factorizationTestK n - 1)
        (factorizationTestK n + 1) (hc n 0 0 0 (by omega) (by omega) (by omega))
        (Dcirc (factorizationTestSize n) (factorizationTestK n))) atTop
        (𝓝 (ordinaryExcursionLimitLaw (alpha (1 / 2 : ℝ))))) ∧
      (Tendsto (fun n : Set.Ici n₀ =>
        ENNReal.toReal (PMF.toOuterMeasure
          (countPMF (rows (factorizationTestSize n - factorizationTestK n) (factorizationTestK n + 1))
            .even (factorizationTestSize n - factorizationTestK n - 1) (factorizationTestK n + 1)
            (hc n 0 0 0 (by omega) (by omega) (by omega)))
          {s | (1 / 2 : ℝ) ≤ whiteChildPrefixClockError s.1.tree
            (factorizationTestK n + 1)})) atTop (𝓝 0)) ∧
      (Tendsto (fun n : Set.Ici n₀ => ordinaryResidualPathLaw
        (rows (factorizationTestSize n - factorizationTestK n) (factorizationTestK n + 1))
        (factorizationTestSize n - factorizationTestK n - 1 - 1)
        (factorizationTestK n + 1) (hc n 0 0 1 (by omega) (by omega) (by omega))
        (Dcirc (factorizationTestSize n) (factorizationTestK n))) atTop
        (𝓝 (ordinaryExcursionLimitLaw (alpha (1 / 2 : ℝ))))) ∧
      (Tendsto (fun n : Set.Ici n₀ =>
        ENNReal.toReal (PMF.toOuterMeasure
          (countPMF (rows (factorizationTestSize n - factorizationTestK n) (factorizationTestK n + 1))
            .even (factorizationTestSize n - factorizationTestK n - 1 - 1) (factorizationTestK n + 1)
            (hc n 0 0 1 (by omega) (by omega) (by omega)))
          {s | (1 / 2 : ℝ) ≤ whiteChildPrefixClockError s.1.tree
            (factorizationTestK n + 1)})) atTop (𝓝 0)) := by
  obtain ⟨n₀, hc, hlim⟩ := tendsto_ordinaryResidualPathLaw_boundedCell
    factorizationTestSize factorizationTestK factorizationTestSize_tendsto factorizationTestRegime.1
    (by norm_num) (by norm_num) 1
  refine ⟨n₀, hc, (hlim 0 0 0 (by omega) (by omega) (by omega)).1,
    (hlim 0 0 0 (by omega) (by omega) (by omega)).2 _ (by norm_num),
    (hlim 0 0 1 (by omega) (by omega) (by omega)).1,
    (hlim 0 0 1 (by omega) (by omega) (by omega)).2 _ (by norm_num)⟩

/-- The actual black and white counts in the half-row fixture diverge. -/
private theorem factorizationTestCounts :
    Tendsto (fun j => factorizationTestSize j - factorizationTestK j) atTop atTop ∧
    Tendsto (fun j => factorizationTestK j + 1) atTop atTop := by
  have hK : Tendsto factorizationTestK atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    simp only [factorizationTestK]
    omega
  constructor
  · apply hK.congr'
    filter_upwards with j
    simp only [factorizationTestSize, factorizationTestK]
    omega
  · apply tendsto_atTop.2
    intro b
    filter_upwards [hK.eventually_ge_atTop b] with j hj
    omega

/-- The printed white-walk scale diverges on the half-row fixture. -/
private theorem factorizationTestPrintedScale :
    Tendsto (fun j => Dcirc (factorizationTestSize j) (factorizationTestK j)) atTop atTop := by
  let c := BrownianScaleFactor (1 / 2 : ℝ)
  have hc : 0 < c := by unfold c BrownianScaleFactor; positivity
  apply (factorizationTestBrownianScale.const_mul_atTop (inv_pos.mpr hc)).congr'
  filter_upwards with j
  change c⁻¹ * BrownianScale (1 / 2 : ℝ) (factorizationTestSize j) (factorizationTestK j) =
    Dcirc (factorizationTestSize j) (factorizationTestK j)
  simp only [BrownianScale, ← mul_assoc, c, inv_mul_cancel₀ hc.ne', one_mul]

/-- Direct transfer with every box and every positive tightness tolerance. -/
private theorem factorizationTestDominantTransfer :
    (Tendsto (fun j => _root_.BGW.Multitype.TwoType.shiftedResidualPathLaw
      (rows (factorizationTestSize j - factorizationTestK j) (factorizationTestK j + 1))
      (factorizationTestSize j - factorizationTestK j) (factorizationTestK j + 1)
      (rootCountNormalizer_pos (factorizationTestK_lt j))
      (Dcirc (factorizationTestSize j) (factorizationTestK j))) atTop
      (𝓝 (ordinaryExcursionLimitLaw (alpha (1 / 2 : ℝ))))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
      ((_root_.BGW.Multitype.TwoType.shiftedRootCountLaw
        (rows (factorizationTestSize j - factorizationTestK j) (factorizationTestK j + 1))
        (factorizationTestSize j - factorizationTestK j) (factorizationTestK j + 1)
        (rootCountNormalizer_pos (factorizationTestK_lt j))).toOuterMeasure
        {s | ε ≤ whiteChildPrefixClockError s.1.tree (factorizationTestK j + 1)}).toReal)
        atTop (𝓝 0) := by
  obtain ⟨hN, hA⟩ := factorizationTestCounts
  exact _root_.BGW.Multitype.TwoType.dominantGraft_transfer
    (fun j => rows (factorizationTestSize j - factorizationTestK j) (factorizationTestK j + 1))
    (fun j => factorizationTestSize j - factorizationTestK j) (fun j => factorizationTestK j + 1)
    (fun j => Dcirc (factorizationTestSize j) (factorizationTestK j))
    (fun j => rootCountNormalizer_pos (factorizationTestK_lt j))
    (ordinaryExcursionLimitLaw (alpha (1 / 2 : ℝ))) hN hA factorizationTestPrintedScale
    (fun C => tendsto_ordinaryResidualPathLaw_boundedCell factorizationTestSize factorizationTestK
      factorizationTestSize_tendsto factorizationTestRegime.1 (by norm_num) (by norm_num) C)
    (fun δ hδ => shiftedRootData_tight factorizationTestSize factorizationTestK factorizationTestK_lt
      factorizationTestSize_tendsto factorizationTestRegime.1 (by norm_num) (by norm_num) hδ)

/-- The general bounded-cell and tightness adapters drive the shifted corner limit. -/
private theorem factorizationTestShiftedCornerSpot :
    Tendsto (fun j => ((shiftedRootCountLaw (factorizationTestSize j)
      (factorizationTestK j) (factorizationTestK_lt j)).toOuterMeasure
      {s | (1 / 2 : ℝ) ≤ (countCellBlackRightCornerMax s : ℝ) /
        (factorizationTestSize j : ℝ)}).toReal) atTop (𝓝 0) := by
  exact shifted_blackRightCornerMax_div_tendsto
    (fun j => rows (factorizationTestSize j - factorizationTestK j) (factorizationTestK j + 1))
    (fun j => factorizationTestSize j - factorizationTestK j) (fun j => factorizationTestK j + 1)
    (fun j => rootCountNormalizer_pos (factorizationTestK_lt j))
    (fun j => (factorizationTestSize j : ℝ)) (tendsto_natCast_atTop_atTop.comp
      factorizationTestSize_tendsto)
    (fun C => ordinaryCorner_boundedCell factorizationTestSize factorizationTestK
      factorizationTestSize_tendsto factorizationTestRegime.1 (by norm_num) (by norm_num) C)
    (fun δ hδ => shiftedRootData_tight factorizationTestSize factorizationTestK factorizationTestK_lt
      factorizationTestSize_tendsto factorizationTestRegime.1 (by norm_num) (by norm_num) hδ)
    (show 0 < (1 / 2 : ℝ) by norm_num)

end BGW.Multitype.TwoType.LongCycleFactorization
