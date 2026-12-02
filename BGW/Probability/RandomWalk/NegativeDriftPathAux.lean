/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.NegativeDriftHittingTail
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux

/-!
# Deterministic bounds for the negative-drift path limit
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open BGW.Analysis.RegularVariation

namespace BGW.Probability.RandomWalk

/-- Regular variation makes every closed tail nonnull. -/
theorem tail_ne_zero (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β : ℝ} (hreg : IsRegVaryAtTop (rightTail ν) (-β)) (x : ℝ) :
    ν {z : ℤ | x ≤ (z : ℝ)} ≠ 0 := by
  obtain ⟨y, hy, hyx⟩ := ((eventually_rightTail_pos ν hreg).and
    (eventually_ge_atTop x)).exists
  have hle : rightTail ν y ≤ rightTail ν x :=
    measureReal_mono fun _ hz => hyx.trans hz
  intro h
  unfold rightTail Measure.real at hle
  rw [h, ENNReal.toReal_zero] at hle
  exact hy.not_ge hle

/-- Nonnegative increments give positive probability to each finite survival prefix. -/
theorem prefix_ne_zero (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β : ℝ} (hreg : IsRegVaryAtTop (rightTail ν) (-β)) (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν) (prefixEvent (k + 1)) ≠ 0 := by
  let S : ℕ → Set ℤ := fun _ => {z | 0 ≤ (z : ℝ)}
  let R := Finset.range k
  have hsub : (R : Set ℕ).pi S ⊆ prefixEvent (k + 1) := by
    intro a ha j hj
    refine Finset.sum_nonneg fun i hi => ?_
    have hs : i ∈ (R : Set ℕ) := by
      exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (Nat.le_of_lt_succ hj))
    exact_mod_cast (show (0 : ℝ) ≤ (a i : ℝ) from ha i hs)
  have h := measure_mono (μ := Measure.infinitePi fun _ : ℕ => ν) hsub
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)] at h
  exact ne_of_gt ((pos_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => tail_ne_zero ν hreg 0))).trans_le h)

/-- The strong-law error is bounded by an arbitrarily small linear term plus a constant. -/
theorem walk_error_bound {b : ℕ → ℤ} {γ ε : ℝ} (hε : 0 < ε)
    (hb : Tendsto (fun i : ℕ => (walkPath b i : ℝ) / (i : ℝ)) atTop (𝓝 (-γ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, |(walkPath b i : ℝ) + γ * i| ≤ ε * i + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (Metric.tendsto_nhds.mp hb ε hε).and (eventually_gt_atTop 0)
  let C : ℝ := ∑ i ∈ Finset.range N, |(walkPath b i : ℝ) + γ * i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, hC, fun i => ?_⟩
  by_cases hi : i < N
  · exact (Finset.single_le_sum (fun j _ => abs_nonneg ((walkPath b j : ℝ) + γ * j))
      (Finset.mem_range.mpr hi)).trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨herr, hip⟩ := hN i (le_of_not_gt hi)
    have hip' : 0 < (i : ℝ) := by exact_mod_cast hip
    rw [Real.dist_eq, sub_neg_eq_add] at herr
    have he : (walkPath b i : ℝ) / i + γ = ((walkPath b i : ℝ) + γ * i) / i := by
      field_simp
    rw [he, abs_div, abs_of_pos hip', div_lt_iff₀ hip'] at herr
    linarith

/-- Write the strong law in terms of the integer walk positions. -/
theorem ae_walk_average (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) {γ : ℝ} (hmean : mean ν = -γ) :
    ∀ᵐ b ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (fun i : ℕ => (walkPath b i : ℝ) / (i : ℝ)) atTop (𝓝 (-γ)) := by
  simpa only [hmean, walkPath, Int.cast_sum] using ae_tendsto_intWalkAverage ν hint


private theorem path_rightTail_slow (ν : Measure ℤ) {β : ℝ}
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    SlowlyVarying (fun x => x ^ β * rightTail ν x) := by
  intro c hc
  have h := (hreg c hc).const_mul (c ^ β)
  rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_rightTail_pos ν hreg] with x hx htail
  rw [Real.mul_rpow hc.le hx.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx β), htail.ne']

private theorem path_rightTail_power_zero (ν : Measure ℤ) {β q : ℝ} (hq : q < β)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun x => x ^ q * rightTail ν x) atTop (𝓝 0) := by
  have h := SlowVariation.slow_rpow_neg_mul_tendsto_zero
    ((measurable_id.pow_const β).mul (measurable_rightTail ν))
    (fun x hx => mul_nonneg (Real.rpow_nonneg hx.le β) ENNReal.toReal_nonneg)
    (path_rightTail_slow ν hreg) (sub_pos.mpr hq)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change x ^ (-(β - q)) * (x ^ β * rightTail ν x) = _
  rw [← mul_assoc, ← Real.rpow_add hx, neg_sub, sub_add_cancel]

/-- The competing-jump bound from regular variation at index less than minus one. -/
theorem tendsto_natCast_mul_rightTail (ν : Measure ℤ)
    {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (γ * (n : ℝ))) atTop (𝓝 0) := by
  have h := (path_rightTail_power_zero ν hβ hreg).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)
  simpa only [Function.comp_def, Real.rpow_one, zero_div, mul_assoc,
    mul_div_cancel_left₀ _ hγ.ne', rightTail] using h.div_const γ

end BGW.Probability.RandomWalk
