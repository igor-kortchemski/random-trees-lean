/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.JointBridgeLimit
import BGW.Multitype.TwoType.JointBridgeLimitPrefixAux
import BGW.Skorokhod.VervaatStep
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Clock estimates for a finite common rotation and their probability tails. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators Topology

namespace BGW.Multitype.TwoType

open BGW.Skorokhod BGW.Probability.BridgeConvergence JointBridgeLimitAux JointBridgeLimitPrefixAux

private noncomputable def ordinaryVervaatPathError (f : D 1 ℝ) : ℝ :=
  ⨆ t, |f t - (t : ℝ)|

private theorem ordinaryVervaat_drift_eval (f : D 1 ℝ) (t : unitInterval) :
    driftPath 1 f t = f t - (t : ℝ) := by
  simp only [driftPath, linearPath, coe_mk, ofContinuous, ContinuousMap.coe_mk, one_mul]

private theorem ordinaryVervaatPathError_measurable : Measurable ordinaryVervaatPathError := by
  rw [show ordinaryVervaatPathError = (fun f : D 1 ℝ => ⨆ t, |driftPath 1 f t|) by
    funext f
    apply iSup_congr
    intro t
    rw [ordinaryVervaat_drift_eval]]
  apply measurable_path_sup
  apply measurable_D_of_eval (F := driftPath 1) zero_le_one
  intro t
  change Measurable (fun f : D 1 ℝ => f t - linearPath 1 t)
  exact (measurable_eval t).sub_const _

private theorem ordinaryVervaat_le_pathError (f : D 1 ℝ) (t : unitInterval) :
    |f t - (t : ℝ)| ≤ ordinaryVervaatPathError f := by
  have hb := bddAbove_range_dist (driftPath 1 f) zeroPath (OrderIso.refl _)
  have he (s : unitInterval) : dist (driftPath 1 f s) (zeroPath s) = |f s - (s : ℝ)| := by
    rw [Real.dist_eq, ordinaryVervaat_drift_eval]
    change |f s - (s : ℝ) - 0| = _
    rw [sub_zero]
  change BddAbove (range (fun s : unitInterval => dist (driftPath 1 f s) (zeroPath s))) at hb
  simp only [he] at hb
  exact le_ciSup hb t

private theorem ordinaryVervaatPathError_nonneg (f : D 1 ℝ) : 0 ≤ ordinaryVervaatPathError f :=
  (abs_nonneg _).trans (ordinaryVervaat_le_pathError f 0)

private theorem ordinaryVervaat_clock_rotate_bound (x : List ℤ) {j : ℕ} (hj : j ≤ x.length)
    (hlen : 0 < x.length) {A : ℝ} (hA : 0 < A) (hs : (x.sum : ℝ) = A) :
    ordinaryVervaatPathError (stepPath (x.rotate j) A) ≤ 2 * ordinaryVervaatPathError (stepPath x A) := by
  let m : ℕ := x.length
  let f := stepPath x A
  have hm : 0 < (m : ℝ) := by exact_mod_cast hlen
  have hj₀ : 0 ≤ (j : ℝ) / m := by positivity
  have hj₁ : (j : ℝ) / m ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hj)
  let v : unitInterval := ⟨(j : ℝ) / m, hj₀, hj₁⟩
  have hv : f v = ((x.take j).sum : ℝ) / A := by
    change ((x.take ⌊(m : ℝ) * ((j : ℝ) / m)⌋₊).sum : ℝ) / A = _
    rw [mul_div_cancel₀ _ hm.ne', Nat.floor_natCast]
  apply ciSup_le
  intro t
  let k := ⌊(m : ℝ) * (t : ℝ)⌋₊
  have hk : k ≤ m := Nat.floor_le_of_le (mul_le_of_le_one_right hm.le t.2.2)
  have hadd : ⌊(m : ℝ) * ((j : ℝ) / m + t)⌋₊ = j + k := by
    rw [mul_add, mul_div_cancel₀ _ hm.ne', add_comm,
      Nat.floor_add_natCast (mul_nonneg hm.le t.2.1), add_comm]
  change |(((x.rotate j).take ⌊((x.rotate j).length : ℝ) * (t : ℝ)⌋₊).sum : ℝ) /
    A - t| ≤ _
  rw [List.length_rotate, BGW.sum_take_rotate x hj hk]
  have hbound (u : unitInterval) :
      |(f u - (u : ℝ)) - (f v - (v : ℝ))| ≤ 2 * ordinaryVervaatPathError f := by
    calc
      _ ≤ |f u - (u : ℝ)| + |f v - (v : ℝ)| := abs_sub _ _
      _ ≤ _ := by linarith [ordinaryVervaat_le_pathError f u, ordinaryVervaat_le_pathError f v]
  by_cases ht : (j : ℝ) / m + t ≤ 1
  · let u : unitInterval := ⟨(j : ℝ) / m + t, add_nonneg hj₀ t.2.1, ht⟩
    have hu : f u = ((x.take (j + k)).sum : ℝ) / A := by
      change ((x.take ⌊(m : ℝ) * ((j : ℝ) / m + t)⌋₊).sum : ℝ) / A = _
      rw [hadd]
    have hkj : k ≤ m - j := by
      apply Nat.floor_le_of_le
      rw [Nat.cast_sub hj]
      have hh := (div_le_iff₀ hm).mp (show (j : ℝ) / m ≤ 1 - t by linarith)
      nlinarith
    rw [ite_eq_left hkj, Int.cast_sub, sub_div, ← hv, ← hu]
    have he : f u - f v - (t : ℝ) = (f u - (u : ℝ)) - (f v - (v : ℝ)) := by
      change f u - f v - (t : ℝ) = f u - ((j : ℝ) / m + t) - (f v - (j : ℝ) / m)
      ring
    rw [he]
    exact hbound u
  · let u : unitInterval := ⟨(j : ℝ) / m + t - 1, by linarith,
      by linarith [t.2.2]⟩
    have hkj : m - j ≤ k := by
      apply Nat.le_floor
      rw [Nat.cast_sub hj]
      have hh := (lt_div_iff₀ hm).mp (show 1 - (t : ℝ) < (j : ℝ) / m by linarith)
      nlinarith
    have hsub : ⌊(m : ℝ) * ((j : ℝ) / m + t - 1)⌋₊ = k - (m - j) := by
      rw [mul_sub, mul_one, Nat.floor_sub_natCast, hadd]
      omega
    have hu : f u = ((x.take (k - (m - j))).sum : ℝ) / A := by
      change ((x.take ⌊(m : ℝ) * ((j : ℝ) / m + t - 1)⌋₊).sum : ℝ) / A = _
      rw [hsub]
    have he : (if k ≤ m - j then (x.take (j + k)).sum - (x.take j).sum
        else x.sum - (x.take j).sum + (x.take (k - (m - j))).sum) =
        x.sum - (x.take j).sum + (x.take (k - (m - j))).sum := by
      split_ifs with h
      · have h' : k = m - j := le_antisymm h hkj
        rw [h', Nat.sub_self, List.take_zero, List.sum_nil, add_zero,
          show j + (m - j) = x.length by omega, List.take_length]
      · rfl
    rw [he, Int.cast_add, Int.cast_sub, add_div, sub_div, hs, div_self hA.ne', ← hv, ← hu]
    have he' : 1 - f v + f u - (t : ℝ) = (f u - (u : ℝ)) - (f v - (v : ℝ)) := by
      change 1 - f v + f u - (t : ℝ) = f u - ((j : ℝ) / m + t - 1) - (f v - (j : ℝ) / m)
      ring
    rw [he']
    exact hbound u

private theorem ordinaryVervaat_clock_denominator_bound (x : List ℤ) (K : ℕ) (hK : 0 < K)
    (hx : ∀ a ∈ x, 0 ≤ a) (hs : x.sum = (K : ℤ) + 1) :
    ordinaryVervaatPathError (stepPath x ((K : ℝ) + 1)) ≤
      ordinaryVervaatPathError (stepPath x K) + 1 / (K : ℝ) := by
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  apply ciSup_le
  intro t
  let k := ⌊(x.length : ℝ) * (t : ℝ)⌋₊
  let z : ℝ := (x.take k).sum
  have hz₀ : 0 ≤ z := by
    dsimp [z]
    exact_mod_cast List.sum_nonneg (fun a ha => hx a (List.mem_of_mem_take ha))
  have hz₁ : z ≤ (K : ℝ) + 1 := by
    have hnonneg : 0 ≤ (x.drop k).sum :=
      List.sum_nonneg (fun a ha => hx a (List.mem_of_mem_drop ha))
    have h := List.sum_take_add_sum_drop x k
    have hz : (x.take k).sum ≤ (K : ℤ) + 1 := by omega
    dsimp [z]
    exact_mod_cast hz
  have hδ : |z / ((K : ℝ) + 1) - z / (K : ℝ)| ≤ 1 / (K : ℝ) := by
    have he : z / ((K : ℝ) + 1) - z / (K : ℝ) =
        -(z / ((K : ℝ) + 1) / (K : ℝ)) := by field_simp; ring
    rw [he, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right
      ((div_le_one (show 0 < (K : ℝ) + 1 by positivity)).mpr hz₁) hK'.le
  change |z / ((K : ℝ) + 1) - (t : ℝ)| ≤ _
  calc
    _ ≤ |z / ((K : ℝ) + 1) - z / (K : ℝ)| + |z / (K : ℝ) - (t : ℝ)| :=
      abs_sub_le _ _ _
    _ ≤ _ := by
      have hh := ordinaryVervaat_le_pathError (stepPath x K) t
      change |z / (K : ℝ) - (t : ℝ)| ≤ _ at hh
      linarith

private theorem ordinaryVervaat_stepPath_clock (N K : ℕ) (x : ℕ → ℕ × ℕ) :
    ordinaryVervaatPathError (stepPath ((List.range N).map fun i => ((x i).1 : ℤ)) K) =
      clockError N K x := by
  apply iSup_congr
  intro t
  let k := ⌊(N : ℝ) * (t : ℝ)⌋₊
  have hk : k ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg N) t.2.2)
  have hsum (j : ℕ) (hj : j ≤ N) :
      (((List.range N).map fun i => ((x i).1 : ℤ)).take j).sum =
        ∑ i ∈ Finset.range j, ((x i).1 : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [List.sum_take_succ _ _ (by simpa using hj), ih (by omega), Finset.sum_range_succ]
        simp
  rw [clockPath, ordinaryVervaat_drift_eval, realStepPath_apply]
  change |(((List.range N).map fun i => ((x i).1 : ℤ)).take
    ⌊(((List.range N).map fun i => ((x i).1 : ℤ)).length : ℝ) * (t : ℝ)⌋₊).sum /
      (K : ℝ) - (t : ℝ)| = _
  rw [List.length_map, List.length_range, hsum _ hk]
  simp only [Int.cast_sum, Int.cast_natCast, BGW.Probability.RealWalk.partialSum]
  rfl

private theorem ordinaryVervaat_tail_real {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [HasOuterApproxClosed S] {L : Filter ι}
    {P : ι → ProbabilityMeasure S} {Q : ProbabilityMeasure S} (h : Tendsto P L (𝓝 Q))
    {s : Set S} (hs : IsClosed s) (hzero : (Q : Measure S) s = 0) :
    Tendsto (fun i => (P i : Measure S).real s) L (𝓝 0) := by
  have hfront : (Q : Measure S) (frontier s) = 0 :=
    measure_mono_null (frontier_subset_iff_isClosed.mpr hs) hzero
  have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hfront
  rw [hzero] at hm
  exact ENNReal.tendsto_toReal_zero_iff (fun i => measure_ne_top (P i : Measure S) s) |>.mpr hm

private theorem ordinaryVervaat_prod_dirac_tail (P : ProbabilityMeasure (D 2 ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ((P.prod (diracProba (0 : ℝ))) : Measure (D 2 ℝ × ℝ)) {p | ε ≤ p.2} = 0 := by
  rw [ProbabilityMeasure.toMeasure_prod]
  rw [show {p : D 2 ℝ × ℝ | ε ≤ p.2} = univ ×ˢ Ici ε by ext; simp]
  rw [Measure.prod_prod, diracProba_toMeasure_apply' _ measurableSet_Ici]
  simp [hε.not_ge]

end BGW.Multitype.TwoType
