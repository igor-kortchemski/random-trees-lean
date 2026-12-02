/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAux

/-!
Pointwise sibling estimates for the `Lhut0` supplier.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk.LhutPublic

open BGW.LocallyFinite

/-- The frozen-sibling second term is the real `2ρ` power of its finite sum. -/
theorem frozenSiblingTerm_eq (m : CriticalMarkedField) (k : ℕ) :
    let u := criticalSpineAddress m.2 k
    let s := Finset.univ.filter (fun i : Fin (m.1 u).1 => (i : ℕ) + 1 ≠ m.2 k)
    ((∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))) ^
        (2 : ℕ)) ^ criticalBinaryTilt =
      ENNReal.ofReal ((∑ i ∈ s, (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))) ^
        (2 * criticalBinaryTilt)) := by
  intro u s
  let T : ℝ := ∑ i ∈ s, (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hρ : 0 ≤ criticalBinaryTilt := (sharedShiftCriticalTilt_pos (by norm_num)).le
  change ((∑ i ∈ s, ENNReal.ofReal
      (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))) ^ (2 : ℕ)) ^
        criticalBinaryTilt = ENNReal.ofReal (T ^ (2 * criticalBinaryTilt))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  change (ENNReal.ofReal T ^ (2 : ℕ)) ^ criticalBinaryTilt = _
  rw [← ENNReal.ofReal_pow hT, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg T) hρ]
  congr 1
  exact (Real.rpow_natCast_mul hT 2 criticalBinaryTilt).symm

/-- The two pointwise dominations in the common sibling-moment statement. -/
theorem sibling_dominations (weight : CriticalMarkedField → ℕ → ℝ≥0∞)
    (hweight : ∀ m k, weight m k =
      let u := criticalSpineAddress m.2 k
      let s := Finset.univ.filter (fun i : Fin (m.1 u).1 => (i : ℕ) + 1 ≠ m.2 k)
      (∑ i ∈ s, ENNReal.ofReal (Real.exp (criticalBinaryTilt * active (m.1 u) i))) +
        ((∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))) ^
          (2 : ℕ)) ^ criticalBinaryTilt) :
    ∀ (L x : ℝ) (m : CriticalMarkedField) (k : ℕ),
      let u := criticalSpineAddress m.2 k
      let s := Finset.univ.filter (fun i : Fin (m.1 u).1 => (i : ℕ) + 1 ≠ m.2 k)
      (∑ i ∈ s, ENNReal.ofReal (Real.exp (criticalBinaryTilt * active (m.1 u) i))) ≤
        weight m k ∧
      (if (∑ i ∈ s, (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))) >
          Real.exp (criticalBinaryTilt * (L - criticalMarkedPosition x m k) / 2)
        then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
          (criticalMarkedPosition x m k - L))) * weight m k := by
  intro L x m k u s
  constructor
  · rw [hweight]
    exact le_self_add
  · by_cases h : (∑ i ∈ s, (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))) >
        Real.exp (criticalBinaryTilt * (L - criticalMarkedPosition x m k) / 2)
    · simp only [h, ite_true]
      let T : ℝ := ∑ i ∈ s, (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))
      let D : ℝ := L - criticalMarkedPosition x m k
      have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
      have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
      have hpow : Real.exp (criticalBinaryTilt ^ 2 * D) < T ^ (2 * criticalBinaryTilt) := by
        calc
          Real.exp (criticalBinaryTilt ^ 2 * D) =
              (Real.exp (criticalBinaryTilt * D / 2)) ^ (2 * criticalBinaryTilt) := by
            rw [← Real.exp_mul]
            congr 1
            ring
          _ < T ^ (2 * criticalBinaryTilt) :=
            Real.rpow_lt_rpow (Real.exp_pos _).le h (by positivity)
      have hreal : 1 ≤ Real.exp (criticalBinaryTilt ^ 2 *
          (criticalMarkedPosition x m k - L)) * T ^ (2 * criticalBinaryTilt) := by
        have he : Real.exp (criticalBinaryTilt ^ 2 *
            (criticalMarkedPosition x m k - L)) =
            Real.exp (-(criticalBinaryTilt ^ 2 * D)) := by
          congr 1
          dsimp [D]
          ring
        rw [he]
        have hm : Real.exp (criticalBinaryTilt ^ 2 * D) *
            Real.exp (-(criticalBinaryTilt ^ 2 * D)) = 1 := by
          rw [← Real.exp_add]
          simp
        calc
          1 = Real.exp (criticalBinaryTilt ^ 2 * D) *
              Real.exp (-(criticalBinaryTilt ^ 2 * D)) := hm.symm
          _ ≤ T ^ (2 * criticalBinaryTilt) * Real.exp (-(criticalBinaryTilt ^ 2 * D)) :=
            mul_le_mul_of_nonneg_right hpow.le (Real.exp_nonneg _)
          _ = Real.exp (-(criticalBinaryTilt ^ 2 * D)) * T ^ (2 * criticalBinaryTilt) :=
            mul_comm _ _
      rw [hweight]
      dsimp only
      rw [frozenSiblingTerm_eq]
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
        _ ≤ ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
            (criticalMarkedPosition x m k - L)) * T ^ (2 * criticalBinaryTilt)) :=
          ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
            (criticalMarkedPosition x m k - L))) *
            ENNReal.ofReal (T ^ (2 * criticalBinaryTilt)) := by
          rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
        _ ≤ ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
            (criticalMarkedPosition x m k - L))) *
            ((∑ i ∈ s, ENNReal.ofReal (Real.exp (criticalBinaryTilt * active (m.1 u) i))) +
              ENNReal.ofReal (T ^ (2 * criticalBinaryTilt))) :=
          mul_le_mul_of_nonneg_left (le_add_left le_rfl) zero_le
    · simp [h]

end BGW.BranchingRandomWalk.LhutPublic
