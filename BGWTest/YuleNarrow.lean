/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomGrowth.Yule

/-!
# Narrow Yule consumer

These examples test the finite transform, the first-birth marginal, one-individual probabilities,
pathwise population arithmetic, zero-rate junk values, and padded pure-death nonexplosion.
-/

@[expose] public section

namespace BGW.RandomGrowth

open MeasureTheory ProbabilityTheory Filter Topology
open BGW.Probability
open scoped BigOperators ENNReal

/-- Test (a): the first two holding times at Yule parameter one, with rates `1` and `2`,
have transform `1/3`. -/
example :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(RealWalk.partialSum ω 2)))
        ∂yuleHoldingLaw 1 = ENNReal.ofReal ((1 : ℝ) / 3) := by
  have ht := lintegral_exp_neg_sum_of_iIndepFun (yuleHoldingLaw 1)
    (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) (fun i : ℕ => 1 * ((i : ℝ) + 1))
    (Finset.range 2) (fun _ _ => measurable_pi_apply _)
    (iIndepFun_yuleHoldingLaw 1 zero_lt_one)
    (fun i _ => yuleHoldingLaw_map_eval 1 zero_lt_one i)
    (fun i _ => mul_pos zero_lt_one (by positivity))
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i ∈ Finset.range 2, ω i)))
      ∂yuleHoldingLaw 1) = _
  rw [ht]
  norm_num [Finset.prod_range_succ, ← ENNReal.ofReal_mul]

/-- Test (b): the first birth time has the same law as holding time zero. -/
example :
    (yuleHoldingLaw 2).map (fun ω : ℕ → ℝ => RealWalk.partialSum ω 1) =
      expMeasure 2 := by
  have hfun : (fun ω : ℕ → ℝ => RealWalk.partialSum ω 1) = fun ω => ω 0 := by
    funext ω
    simp [RealWalk.partialSum]
  rw [hfun]
  simpa using yuleHoldingLaw_map_eval 2 (by norm_num) 0

/-- Test (c): the one-individual probabilities at times zero and one. -/
example (lam : ℝ) (hlam : 0 < lam) :
    (yuleHoldingLaw lam) {ω | yulePopulation ω 0 = 1} = 1 ∧
      (yuleHoldingLaw lam) {ω | yulePopulation ω 1 = 1} =
        ENNReal.ofReal (Real.exp (-lam)) := by
  constructor
  · simpa using yuleHoldingLaw_yulePopulation_eq_one lam hlam (le_refl 0)
  · simpa using yuleHoldingLaw_yulePopulation_eq_one lam hlam zero_le_one

/-- Test (d): on unit gaps, population three occupies the interval `[2, 3)`. -/
example : yulePopulation (fun _ : ℕ => (1 : ℝ)) (5 / 2) = 3 := by
  have hmono : Monotone (RealWalk.partialSum (fun _ : ℕ => (1 : ℝ))) := by
    intro m n hmn
    simp [RealWalk.partialSum, hmn]
  apply (yulePopulation_eq_iff hmono (by norm_num)).mpr
  norm_num [RealWalk.partialSum]

/-- Test (e): zero rate exposes the documented zero junk value. -/
example : yuleHoldingLaw 0 = 0 := by
  exact yuleHoldingLaw_eq_zero_of_nonpos 0 (le_refl 0)

/-- Test (f), finite transform: an unpadded family indexed by `Fin N`, with positivity derived
from `hlam` and each index bound rather than assumed separately. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (E : Fin N → Ω → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hE : ∀ i, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i, P.map (E i) = expMeasure (lam * ((N : ℝ) - (i : ℝ)))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i, E i ω))) ∂P =
      ∏ i : Fin N, ENNReal.ofReal ((lam * ((N : ℝ) - (i : ℝ))) /
        (lam * ((N : ℝ) - (i : ℝ)) + 1)) := by
  apply lintegral_exp_neg_sum_of_iIndepFun P E
    (fun i : Fin N => lam * ((N : ℝ) - (i : ℝ))) Finset.univ
  · exact fun i _ => hE i
  · exact hind
  · exact fun i _ => hlaw i
  · intro i _
    have hi : (i : ℝ) < (N : ℝ) := by exact_mod_cast i.isLt
    exact mul_pos hlam (sub_pos.mpr hi)

/-- Test (f), explicit finite product: at `lam = 2`, the unpadded `Fin 2` rates are `4, 2`,
and the transform is `8/15`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Fin 2 → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i, P.map (E i) = expMeasure (2 * ((2 : ℝ) - (i : ℝ)))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i, E i ω))) ∂P =
      ENNReal.ofReal ((8 : ℝ) / 15) := by
  have ht := lintegral_exp_neg_sum_of_iIndepFun P E
    (fun i : Fin 2 => 2 * ((2 : ℝ) - (i : ℝ))) Finset.univ
    (fun i _ => hE i) hind (fun i _ => hlaw i) (fun i _ => by
      have hi : (i : ℝ) < (2 : ℝ) := by exact_mod_cast i.isLt
      exact mul_pos (by norm_num) (sub_pos.mpr hi))
  rw [ht]
  norm_num [Fin.prod_univ_succ, ← ENNReal.ofReal_mul]

/-- Test (f), nonexplosion: the padded death-rate application; the consumer must prove the
positivity and nonsummability premises from `hlam`, not pass them as extra assumptions. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ℕ → Ω → ℝ) (N : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (hE : ∀ i, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i, P.map (E i) = expMeasure
      (if i < N then lam * ((N : ℝ) - (i : ℝ)) else 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, E i ω) atTop atTop := by
  apply ae_tendsto_sum_atTop_of_iIndepFun_exponential P E
    (fun i => if i < N then lam * ((N : ℝ) - (i : ℝ)) else 1) hE hind hlaw
  · intro i
    by_cases hi : i < N
    · rw [ite_eq_left hi]
      have hiR : (i : ℝ) < (N : ℝ) := by exact_mod_cast hi
      exact mul_pos hlam (sub_pos.mpr hiR)
    · simp [hi]
  · intro hs
    have ht : Tendsto
        (fun i => (if i < N then lam * ((N : ℝ) - (i : ℝ)) else 1)⁻¹) atTop (𝓝 0) :=
      hs.tendsto_atTop_zero
    have he := (tendsto_order.1 ht).2 (1 / 2 : ℝ) (by norm_num)
    rw [eventually_atTop] at he
    obtain ⟨M, hM⟩ := he
    have hlt := hM (max N M) (le_max_right N M)
    rw [ite_eq_right (by omega)] at hlt
    norm_num at hlt

end BGW.RandomGrowth
