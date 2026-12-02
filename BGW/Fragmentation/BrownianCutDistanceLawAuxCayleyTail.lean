/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs

/-!
# Uniform late-cut bounds for Cayley trees
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

private theorem discreteIntegrable {n : ℕ} (a : Fin n) (f : LabelledTree n → ℝ) :
    Integrable f (uniformCayleyLaw n) := by
  let : IsProbabilityMeasure (uniformCayleyLaw n) :=
    isProbabilityMeasure_uniformCayleyLaw a.isLt.pos
  classical
  refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ u : LabelledTree n, ‖f u‖) (ae_of_all _ fun u => ?_)
  exact Finset.single_le_sum (fun t _ => norm_nonneg (f t)) (Finset.mem_univ u)

private theorem scaledDistance_nonneg {n : ℕ} (a b : Fin n) (tree : LabelledTree n) :
    0 ≤ scaledCayleyDistance tree a b := by
  unfold scaledCayleyDistance
  positivity

private theorem abs_smallDistance_le {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (δ : ℝ) (hδ : 0 < δ) :
    (uniformCayleyLaw n).real {tree | scaledCayleyDistance tree a b ≤ δ} ≤ 2 * δ ^ 2 := by
  let S := {tree | scaledCayleyDistance tree a b ≤ δ}
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hd (tree : LabelledTree n) : 0 < scaledCayleyDistance tree a b := by
    have hdist := tree.2.connected.pos_dist_of_ne hab
    exact div_pos (by exact_mod_cast hdist) (Real.sqrt_pos.mpr (by exact_mod_cast a.isLt.pos))
  calc
    (uniformCayleyLaw n).real S = ∫ tree in S, (1 : ℝ) ∂uniformCayleyLaw n := by simp
    _ ≤ ∫ tree in S, δ * scaledInverseDistance tree a b ∂uniformCayleyLaw n := by
      refine setIntegral_mono_on (discreteIntegrable a _).integrableOn
        (discreteIntegrable a _).integrableOn hS ?_
      intro tree ht
      rw [scaledInverseDistance, ← div_eq_mul_inv, le_div_iff₀ (hd tree), one_mul]
      exact ht
    _ ≤ 2 * δ ^ 2 := by
      rw [integral_const_mul]
      calc
        δ * (∫ tree in S, scaledInverseDistance tree a b ∂uniformCayleyLaw n)
          ≤ δ * (2 * δ) := mul_le_mul_of_nonneg_left
              (integral_scaledInverseDistance_pair_le a b δ hδ.le) hδ.le
        _ = _ := by ring

/-- The positive-distance inverse moment with the exponential factor is uniformly small
at large horizons. The inverse contribution at a collision is zero. -/
theorem integral_cayleyInverseSeparationFunctional_le {n : ℕ} (a b : Fin n)
    (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∫ tree, cayleyInverseSeparationFunctional T a b tree ∂uniformCayleyLaw n ≤
      2 * δ + Real.exp (-(T : ℝ) * δ) / δ := by
  let : IsProbabilityMeasure (uniformCayleyLaw n) :=
    isProbabilityMeasure_uniformCayleyLaw a.isLt.pos
  let S := {tree | scaledCayleyDistance tree a b ≤ δ}
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  rw [← integral_add_compl hS (discreteIntegrable a _)]
  apply add_le_add
  · refine (setIntegral_mono_on (discreteIntegrable a _).integrableOn
      (discreteIntegrable a _).integrableOn hS (fun tree _ => ?_)).trans
      (integral_scaledInverseDistance_pair_le a b δ hδ.le)
    unfold cayleyInverseSeparationFunctional
    have hExp : Real.exp (-(T : ℝ) * scaledCayleyDistance tree a b) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr T.2) (scaledDistance_nonneg a b tree))
    exact mul_le_of_le_one_left (inv_nonneg.mpr (scaledDistance_nonneg a b tree)) hExp
  · let c := Real.exp (-(T : ℝ) * δ) / δ
    have hc : 0 ≤ c := by dsimp [c]; positivity
    refine (setIntegral_mono_on (discreteIntegrable a _).integrableOn
      (discreteIntegrable a (fun _ => c)).integrableOn hS.compl (fun tree htree => ?_)).trans ?_
    · have hlt : δ < scaledCayleyDistance tree a b := lt_of_not_ge htree
      rw [cayleyInverseSeparationFunctional, scaledInverseDistance, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlt.le (neg_nonpos.mpr T.2)))
        (hδ.le.trans hlt.le)
        |>.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le hδ hlt.le)
    · rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left hc ((measureReal_mono (subset_univ _)).trans (by simp))

/-- The probability of late separation is uniformly small for distinct reference labels.
Collisions in an iid list require no separation and are excluded from the union bound. -/
theorem integral_cayleySeparationFunctional_le {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∫ tree, cayleySeparationFunctional T a b tree ∂uniformCayleyLaw n ≤
      2 * δ ^ 2 + Real.exp (-(T : ℝ) * δ) := by
  let : IsProbabilityMeasure (uniformCayleyLaw n) :=
    isProbabilityMeasure_uniformCayleyLaw a.isLt.pos
  let S := {tree | scaledCayleyDistance tree a b ≤ δ}
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  rw [← integral_add_compl hS (discreteIntegrable a _)]
  apply add_le_add
  · calc
      _ ≤ ∫ tree in S, (1 : ℝ) ∂uniformCayleyLaw n :=
        setIntegral_mono_on (discreteIntegrable a _).integrableOn
          (discreteIntegrable a _).integrableOn hS fun tree _ =>
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr T.2) (scaledDistance_nonneg a b tree))
      _ = (uniformCayleyLaw n).real S := by simp
      _ ≤ _ := abs_smallDistance_le a b hab δ hδ
  · calc
      _ ≤ ∫ tree in Sᶜ, Real.exp (-(T : ℝ) * δ) ∂uniformCayleyLaw n :=
        setIntegral_mono_on (discreteIntegrable a _).integrableOn
          (discreteIntegrable a _).integrableOn hS.compl fun _ ht =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
              (le_of_lt (lt_of_not_ge ht)) (neg_nonpos.mpr T.2))
      _ ≤ _ := by
        rw [integral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          ((measureReal_mono (subset_univ _)).trans (by simp))

/-- Both late-cut estimates can be made arbitrarily small at the same horizon uniformly
over the size and labels. For separation only distinct labels enter. -/
theorem eventually_uniform_cayleyLateCutIntegrals (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ≥0 in atTop, ∀ (n : ℕ) (a b : Fin n),
      (∫ tree, cayleyInverseSeparationFunctional T a b tree ∂uniformCayleyLaw n) < ε ∧
      (a ≠ b →
        (∫ tree, cayleySeparationFunctional T a b tree ∂uniformCayleyLaw n) < ε) := by
  let δ := min (ε / 8) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδ₈ : δ ≤ ε / 8 := min_le_left _ _
  have hdecay : Tendsto (fun T : ℝ≥0 => Real.exp (-(T : ℝ) * δ)) atTop (𝓝 0) := by
    have htop : Tendsto (fun T : ℝ≥0 => (T : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hbot : Tendsto (fun T : ℝ≥0 => (T : ℝ) * -δ) atTop atBot :=
      htop.atTop_mul_const_of_neg (neg_neg_of_pos hδ)
    simpa only [Function.comp_def, mul_neg, neg_mul] using Real.tendsto_exp_atBot.comp hbot
  have hsmall : ∀ᶠ T : ℝ≥0 in atTop, Real.exp (-(T : ℝ) * δ) < ε * δ / 2 :=
    hdecay.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall] with T hT
  intro n a b
  have hquot : Real.exp (-(T : ℝ) * δ) / δ < ε / 2 :=
    (div_lt_iff₀ hδ).mpr (by linarith)
  have he : Real.exp (-(T : ℝ) * δ) < ε / 2 := hT.trans_le
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hε.le hδ₁) (by norm_num))
  have hsquare : δ ^ 2 ≤ δ := by nlinarith [mul_le_of_le_one_right hδ.le hδ₁]
  exact ⟨(integral_cayleyInverseSeparationFunctional_le a b T δ hδ).trans_lt (by linarith),
    fun hab => (integral_cayleySeparationFunctional_le a b hab T δ hδ).trans_lt (by linarith)⟩

end

end BGW.Fragmentation
