/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRowsAuxScalar

/-!
# Local limit inputs for [FerayKortchemski2018] root transfer

The signed Gaussian error controls the two tilted rows at every fixed offset
and uniformly bounds their point masses on each linear size window.
-/

open Filter
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open scoped Topology NNReal ENNReal BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem offset_ratio {Q m : ℕ → ℕ} {q : ℝ} (hQtop : Tendsto Q atTop atTop)
    (hm : Tendsto m atTop atTop) (hQ : Tendsto (fun j => (Q j : ℝ) / m j) atTop (𝓝 q))
    (s : ℕ) : Tendsto (fun j => ((Q j - s : ℕ) : ℝ) / m j) atTop (𝓝 q) := by
  have hmR : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have h := hQ.sub (hmR.const_div_atTop (s : ℝ))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hQtop.eventually_ge_atTop s] with j hj
  rw [Nat.cast_sub hj, sub_div]

private theorem rowScalarLLT (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ j, 0 < p j) (hp1 : ∀ j, p j < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : Tendsto p atTop (𝓝 q))
    (m Q P : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hQ : Tendsto (fun j => (Q j : ℝ) / m j) atTop (𝓝 u))
    (hP : Tendsto (fun j => (P j : ℝ) / m j) atTop (𝓝 v))
    (hmean : ∀ j, stepMean (rowPMF (p j)) = (P j : ℝ) / Q j) :
    (∃ L : ℝ, 0 < L ∧ ∀ s t : ℕ, Tendsto (fun j => Real.sqrt (m j) *
      normalizer (row (p j)) (Q j - s) (P j - t)) atTop (𝓝 L)) ∧
    ∃ M : ℝ, ∀ᶠ j in atTop, ∀ k : ℕ, Real.sqrt (m j) *
      normalizer (row (p j)) (Q j - 1) k ≤ M := by
  have hQtop := tendsto_count_of_ratio hu hm hQ
  have hPtop := tendsto_count_of_ratio hv hm hP
  have hmR : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  let σ := Real.sqrt (stepVariance (rowPMF q))
  have hvar0 := row_variance_pos q hq0 hq1
  have hσ : 0 < σ := Real.sqrt_pos.2 hvar0
  have hvar : stepVariance (rowPMF q) = σ ^ 2 := (Real.sq_sqrt hvar0.le).symm
  have hPdiv : Tendsto (fun j => (P j : ℝ) / Q j) atTop (𝓝 (v / u)) := by
    refine (hP.div hQ hu.ne').congr' ?_
    filter_upwards [hmR.eventually_gt_atTop 0] with j hj
    exact div_div_div_cancel_right₀ hj.ne' _ _
  have hQoff (s : ℕ) := offset_ratio hQtop hm hQ s
  have hwindow (s : ℕ) : ∀ᶠ j in atTop,
      u / 2 * (m j : ℝ) ≤ ((Q j - s : ℕ) : ℝ) ∧
        ((Q j - s : ℕ) : ℝ) ≤ (u + 1) * m j := by
    filter_upwards [(hQoff s).eventually_const_le (by linarith : u / 2 < u),
      (hQoff s).eventually_le_const (by linarith : u < u + 1), hmR.eventually_gt_atTop 0]
      with j h₁ h₂ hj
    exact ⟨(le_div_iff₀ hj).1 h₁, (div_le_iff₀ hj).1 h₂⟩
  have hLLT (ε : ℝ) (hε : 0 < ε) :=
    gaussianLLT_sizes q hq0 hq1 p hp0 hp1 hp m hm hσ hvar
      (half_pos hu) (show u / 2 ≤ u + 1 by linarith) hε
  have hL : 0 < normalDensity (σ ^ 2 * u) 0 := by
    unfold normalDensity
    positivity
  refine ⟨⟨_, hL, ?_⟩, ?_⟩
  · intro s t
    let x : ℕ → ℝ := fun j =>
      (((P j - t : ℕ) : ℝ) - ((Q j - s : ℕ) : ℝ) * stepMean (rowPMF (p j))) /
        Real.sqrt (m j)
    have hx : Tendsto x atTop (𝓝 0) := by
      refine (((hPdiv.const_mul (s : ℝ)).sub_const (t : ℝ)).div_atTop
        (Real.tendsto_sqrt_atTop.comp hmR)).congr' ?_
      filter_upwards [hPtop.eventually_ge_atTop t, hQtop.eventually_ge_atTop (s + 1)]
        with j hPt hQs
      have hQj : (Q j : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q j ≠ 0)
      dsimp [x]
      rw [hmean, Nat.cast_sub hPt, Nat.cast_sub (by omega : s ≤ Q j)]
      congr 1
      field_simp
      ring
    let V : ℕ → ℝ := fun j => σ ^ 2 * ((Q j - s : ℕ) : ℝ) / (m j : ℝ)
    have hV : Tendsto V atTop (𝓝 (σ ^ 2 * u)) := by
      simpa only [V, mul_div_assoc] using (hQoff s).const_mul (σ ^ 2)
    have hD : Tendsto (fun j => normalDensity (V j) (x j)) atTop
        (𝓝 (normalDensity (σ ^ 2 * u) 0)) := by
      unfold normalDensity
      exact (((hx.pow 2).neg.div (hV.const_mul 2) (by positivity)).rexp).div
        ((Real.continuous_sqrt.tendsto _).comp (hV.const_mul (2 * Real.pi))) (by positivity)
    have he : Tendsto (fun j => triangularLLTError (fun _ => rowPMF (p j))
        σ (m j) (Q j - s) (P j - t : ℕ)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards [hLLT ε hε, hwindow s] with j hj hj'
      simpa only [Real.dist_eq, sub_zero] using hj _ hj'.1 hj'.2 (P j - t : ℕ)
    refine (by simpa only [zero_add] using he.add hD :
      Tendsto _ atTop (𝓝 (normalDensity (σ ^ 2 * u) 0))).congr fun j => ?_
    simp [triangularLLTError, V, x, sumMeasureZ_row_atom (p j) (hp1 j)]
  · let Vmin : ℝ := σ ^ 2 * (u / 2)
    have hVmin : 0 < Vmin := by unfold Vmin; positivity
    refine ⟨1 + 1 / Real.sqrt (2 * Real.pi * Vmin), ?_⟩
    filter_upwards [hLLT 1 one_pos, hwindow 1, hmR.eventually_gt_atTop 0] with j hj hj' hmj k
    have he := lt_of_abs_lt (hj _ hj'.1 hj'.2 k)
    let V : ℝ := σ ^ 2 * ((Q j - 1 : ℕ) : ℝ) / m j
    have hV : Vmin ≤ V := by
      dsimp [Vmin, V]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hmj).2 hj'.1) (sq_nonneg _)
    have hD (y : ℝ) : normalDensity V y ≤ 1 / Real.sqrt (2 * Real.pi * Vmin) := by
      have hVp := hVmin.trans_le hV
      unfold normalDensity
      have hexp : Real.exp (-y ^ 2 / (2 * V)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      refine (div_le_div_of_nonneg_right hexp (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
    simp only [triangularLLTError, sumMeasureZ_row_atom (p j) (hp1 j),
      Int.cast_natCast] at he
    linarith [hD (((k : ℝ) - ((Q j - 1 : ℕ) : ℝ) * stepMean (rowPMF (p j))) /
      Real.sqrt (m j))]

end BGW.Multitype.TwoType.LongCycleFactorization
