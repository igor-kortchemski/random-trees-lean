/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquares
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxHGrid
import BGW.LocallyFinite.SubcriticalSurvivalCriterionAux
import BGW.StableTrees.OffspringMean
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.StableTrees.Attraction.TransformConvergence
import BGW.Probability.RandomWalk.NegativeDriftPathLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Narrow consumer for critical-drift jump squares

Deterministic jump-square checks and a normalized Pareto bridge with critical drift.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
open BGW.Skorokhod
open BGW.Probability.RandomWalk
open BGW.StableTrees (stableBridgeAtLaw)

namespace BGW.Probability.BridgeConvergence

example (X m : ℝ) : X ^ 2 - (X - m) ^ 2 = 2 * m * X - m ^ 2 := by
  ring

example (m : ℝ) (p : Fin 0 → ℕ) :
    squaredIncrementSum p = centeredSquaredIncrementSum m p +
      2 * m * (∑ i, (p i : ℝ)) - (0 : ℕ) * m ^ 2 := by
  simpa using squaredIncrementSum_eq_centered_add_correction m p

example (c δ : ℝ) (f : D 1 ℝ) :
    largeJumpSquareSum δ (driftPath c f) = largeJumpSquareSum δ f := by
  simp

example (c δ : ℝ) (f : D 1 ℝ) :
    smallJumpSquareSum δ (driftPath c f) = smallJumpSquareSum δ f := by
  simp

example (f : D 1 ℝ) (hf : Summable fun t : unitInterval => pathJump f t ^ 2) (δ : ℝ) :
    largeJumpSquareSum δ f + smallJumpSquareSum δ f = jumpSquareSum f := by
  exact largeJumpSquareSum_add_smallJumpSquareSum hf δ

example {α : ℝ} (hα : 1 < α ∧ α < 2) (lam : ℝ) :
    ∀ᵐ f : D 1 ℝ ∂(stableBridgeAtLaw α lam : Measure (D 1 ℝ)),
      Summable (fun t : unitInterval => pathJump f t ^ 2) := by
  exact summable_pathJump_sq_ae_stableBridgeAtLaw hα lam

example {α : ℝ} (hα : 1 < α ∧ α < 2) (lam : ℝ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ f : D 1 ℝ ∂(stableBridgeAtLaw α lam : Measure (D 1 ℝ)),
      Tendsto (fun n => smallJumpSquareSum (δ n) f) atTop (𝓝 0) := by
  exact tendsto_smallJumpSquareSum_ae_stableBridgeAtLaw hα lam δ hδ hδ0

example : (2 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 5 ∧
    (2 : ℝ) ^ 2 = 4 ∧ (-1 : ℝ) ^ 2 = 1 := by
  norm_num

open BGW.StableTrees BGW.StableTrees.Attraction BGW.LocallyFinite

noncomputable section

private def twoJumpIncrements (i : ℕ) : ℝ := if i = 0 then 2 else if i = 2 then -1 else 0

private def twoJumpPath : D 1 ℝ := realStepPath 1 4 1 twoJumpIncrements

private theorem twoJump_sum (F : ℝ → ℝ) (hF : F 0 = 0) :
    (∑' t : unitInterval, F (pathJump twoJumpPath t)) = F 2 + F (-1) := by
  rw [twoJumpPath, CriticalDriftSquaresH.tsum_realStepPath_jump (by decide) 1 _ F hF]
  norm_num [Fin.sum_univ_four, twoJumpIncrements, hF]

private theorem twoJump_evaluation : jumpSquareSum twoJumpPath = 5 ∧
    largeJumpSquareSum 1 twoJumpPath = 4 ∧ smallJumpSquareSum 1 twoJumpPath = 1 := by
  unfold jumpSquareSum largeJumpSquareSum smallJumpSquareSum
  rw [twoJump_sum (fun z => z ^ 2) (by norm_num),
    twoJump_sum (fun z => if 1 < |z| then z ^ 2 else 0) (by norm_num),
    twoJump_sum (fun z => if |z| ≤ 1 then z ^ 2 else 0) (by norm_num)]
  norm_num

example {δ : ℝ} (hδ' : δ < 1) :
    smallJumpSquareSum δ twoJumpPath = 0 := by
  unfold smallJumpSquareSum
  rw [twoJump_sum (fun z => if |z| ≤ δ then z ^ 2 else 0) (by simp)]
  have htwo : δ < 2 := hδ'.trans (by norm_num)
  norm_num [not_le_of_gt hδ', not_le_of_gt htwo]

example (δ : ℝ) :
    jumpSquareSum (driftPath 3 twoJumpPath) = jumpSquareSum twoJumpPath ∧
    largeJumpSquareSum δ (driftPath 3 twoJumpPath) = largeJumpSquareSum δ twoJumpPath ∧
    smallJumpSquareSum δ (driftPath 3 twoJumpPath) = smallJumpSquareSum δ twoJumpPath := by
  simp

example {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≠ 1) (hδ₂ : δ ≠ 2) (t : unitInterval) :
    |pathJump twoJumpPath t| ≠ δ := by
  by_cases ht : t ∈ range (CriticalDriftSquaresH.incrementTime (by decide : 0 < 4))
  · obtain ⟨i, rfl⟩ := ht
    rw [twoJumpPath, CriticalDriftSquaresH.pathJump_realStepPath_grid]
    fin_cases i <;> norm_num [twoJumpIncrements, Ne.symm hδ₁, Ne.symm hδ₂, hδ.ne]
  · rw [twoJumpPath, CriticalDriftSquaresH.pathJump_realStepPath_off_grid _ _ _ _ ht, abs_zero]
    exact hδ.ne

example (f : D 1 ℝ) (t : unitInterval) :
    (0 < |pathJump f t| ↔ pathJump f t ≠ 0) ∧
      (|pathJump f t| ≤ 0 ↔ pathJump f t = 0) := by
  simp

private noncomputable def paretoZeta : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))

private theorem paretoZeta_summable :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
  have hh := Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)
  simpa [Nat.cast_add] using (summable_nat_add_iff
    (f := fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) 1).2 hh

private theorem paretoZeta_gt_one : 1 < paretoZeta := by
  have h := paretoZeta_summable.sum_add_tsum_nat_add 2
  have hp : 0 < (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  have hn : 0 ≤ ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
    tsum_nonneg fun _ => by positivity
  push_cast at hn
  norm_num [Finset.sum_range_succ, Real.one_rpow] at h
  dsimp [paretoZeta]
  linarith

private noncomputable def paretoWeight : ℝ := 1 / paretoZeta

private theorem paretoWeight_pos : 0 < paretoWeight :=
  one_div_pos.mpr (zero_lt_one.trans paretoZeta_gt_one)

private theorem paretoWeight_lt_one : paretoWeight < 1 :=
  (div_lt_one (zero_lt_one.trans paretoZeta_gt_one)).2 paretoZeta_gt_one

private noncomputable def paretoRounded : Measure ℕ :=
  (BGW.Probability.RandomWalk.paretoJumpLaw (β := 3 / 2) (γ := 1)
    (by norm_num) (by norm_num)).toMeasure.map (fun x : ℝ => ⌊x⌋₊)

private noncomputable def paretoDiscreteMeasure : Measure ℕ :=
  ENNReal.ofReal paretoWeight • paretoRounded +
    ENNReal.ofReal (1 - paretoWeight) • Measure.dirac 0

private theorem isProbabilityMeasure_paretoDiscrete : IsProbabilityMeasure paretoDiscreteMeasure :=
  ⟨by
    rw [paretoDiscreteMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    have hr : paretoRounded Set.univ = 1 := by unfold paretoRounded; exact measure_univ
    simp only [smul_eq_mul, hr, measure_univ, mul_one, ← ENNReal.ofReal_add
      paretoWeight_pos.le (sub_nonneg.mpr paretoWeight_lt_one.le)]
    simp⟩

private noncomputable def paretoDiscrete : PMF ℕ :=
  letI := isProbabilityMeasure_paretoDiscrete
  paretoDiscreteMeasure.toPMF

private theorem paretoDiscrete_toMeasure : paretoDiscrete.toMeasure = paretoDiscreteMeasure := by
  let := isProbabilityMeasure_paretoDiscrete
  exact Measure.toPMF_toMeasure (μ := paretoDiscreteMeasure)

private theorem paretoDiscrete_tail {j : ℕ} (hj : 1 ≤ j) :
    paretoDiscrete.toMeasure.real (Set.Ici j) = (j : ℝ) ^ (-(3 / 2 : ℝ)) * paretoWeight := by
  rw [measureReal_def, paretoDiscrete_toMeasure, paretoDiscreteMeasure,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Ici]
  have h0 : 0 ∉ Set.Ici j := by simp; omega
  simp only [Set.indicator_of_notMem h0, smul_eq_mul, mul_zero, add_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal paretoWeight_pos.le]
  have hpre :
      (fun x : ℝ => ⌊x⌋₊) ⁻¹' Set.Ici j = Set.Ici (j : ℝ) := by
    ext x
    exact Nat.le_floor_iff' (by omega)
  rw [paretoRounded, Measure.map_apply Nat.measurable_floor measurableSet_Ici, hpre]
  change paretoWeight * (BGW.Probability.RandomWalk.paretoJumpLaw (β := 3 / 2) (γ := 1)
    (by norm_num) (by norm_num)).toMeasure.real (Set.Ici (j : ℝ)) = _
  rw [BGW.Probability.RandomWalk.paretoJumpLaw_real_Ici (by norm_num) (by norm_num)
    (show (1 : ℝ) ≤ j by exact_mod_cast hj), one_div, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), mul_comm]

private theorem paretoDiscrete_critical : IsCritical paretoDiscrete := by
  apply (isCritical_iff_offspringMean_eq_one _).2
  rw [offspringMean_eq_tsum_tail]
  have hterm (n : ℕ) : paretoDiscrete.toMeasure (Set.Ioi n) =
      ENNReal.ofReal (((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * paretoWeight) := by
    rw [show Set.Ioi n = Set.Ici (n + 1) by ext k; exact Nat.lt_iff_add_one_le,
      show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by norm_num,
      ← paretoDiscrete_tail (by omega : 1 ≤ n + 1), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n : ℕ =>
    mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) _)
      paretoWeight_pos.le) (paretoZeta_summable.mul_right paretoWeight), tsum_mul_right]
  change ENNReal.ofReal (paretoZeta * paretoWeight) = 1
  simp [paretoWeight, (zero_lt_one.trans paretoZeta_gt_one).ne']

private theorem paretoDiscrete_nondegenerate : paretoDiscrete 1 ≠ 1 := by
  intro h
  have hs := (paretoDiscrete.apply_eq_one_iff 1).mp h
  have hz : paretoDiscrete 0 = 0 :=
    (paretoDiscrete.apply_eq_zero_iff 0).2 (by rw [hs]; simp)
  have ha : 0 < paretoDiscrete.toMeasure {0} := by
    simp only [paretoDiscrete_toMeasure, paretoDiscreteMeasure, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
    exact (ENNReal.ofReal_pos.2 (sub_pos.mpr paretoWeight_lt_one)).trans_le le_add_self
  exact ha.ne' (by simpa [PMF.toMeasure_apply_singleton] using hz)

private theorem paretoDiscrete_domain : ∃ a, StableDomain paretoDiscrete (3 / 2) a := by
  apply exists_stableDomain_of_tail paretoDiscrete_critical paretoDiscrete_nondegenerate
    (by norm_num) measurable_const (fun _ _ => paretoWeight_pos.le)
  · intro c hc
    simpa only [div_self paretoWeight_pos.ne'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  · intro j hj
    exact paretoDiscrete_tail hj

private theorem pareto_atom_succ (n : ℕ) :
    (paretoDiscrete (n + 1)).toReal =
      (((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) -
        ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ))) * paretoWeight := by
  have heq : Ici (n + 1) \ Ici (n + 2) = {n + 1} := by
    ext k
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff]
    omega
  have h := measureReal_sdiff (μ := paretoDiscrete.toMeasure)
    (show Ici (n + 2) ⊆ Ici (n + 1) from Ici_subset_Ici.mpr (by omega))
    (measurableSet_Ici : MeasurableSet (Ici (n + 2)))
  rw [heq, paretoDiscrete_tail (j := n + 1) (by omega),
    paretoDiscrete_tail (j := n + 2) (by omega)] at h
  simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
  push_cast at h
  linarith

private theorem pareto_atom_zero :
    (paretoDiscrete 0).toReal = 1 - paretoWeight := by
  have heq : (univ : Set ℕ) \ Ici 1 = {0} := by
    ext k
    simp only [Set.mem_sdiff, mem_univ, true_and, mem_Ici, mem_singleton_iff]
    omega
  have h := measureReal_sdiff (μ := paretoDiscrete.toMeasure)
    (subset_univ (Ici (1 : ℕ))) (measurableSet_Ici : MeasurableSet (Ici (1 : ℕ)))
  rw [heq, paretoDiscrete_tail le_rfl] at h
  simpa [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using h

private theorem pareto_atom_pos (n : ℕ) : 0 < (paretoDiscrete n).toReal := by
  cases n with
  | zero => rw [pareto_atom_zero]; exact sub_pos.mpr paretoWeight_lt_one
  | succ n =>
    rw [pareto_atom_succ]
    apply mul_pos _ paretoWeight_pos
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by norm_num))

private def paretoWeights : ℕ → ℝ≥0 := stepWeights paretoDiscrete

private theorem pareto_mass :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt paretoWeights 1 1) = 1 := by
  unfold WeightedBridge.stepTotalMass
  simp [WeightedBridge.tilt, paretoWeights, stepWeights, ENNReal.coe_toNNReal, PMF.apply_ne_top]

private theorem pareto_mass_ne_zero :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt paretoWeights 1 1) ≠ 0 :=
  by rw [pareto_mass]; norm_num

private theorem pareto_mass_ne_top :
    WeightedBridge.stepTotalMass (WeightedBridge.tilt paretoWeights 1 1) ≠ ∞ :=
  by rw [pareto_mass]; exact ENNReal.one_ne_top

private theorem pareto_tilt :
    normalizedTiltAt paretoWeights 1 pareto_mass_ne_zero pareto_mass_ne_top = paretoDiscrete := by
  apply PMF.ext
  intro k
  rw [normalizedTiltAt, normalizedTiltStepLaw, WeightedBridge.normalizedStepLaw_apply,
    pareto_mass, div_one]
  simp [WeightedBridge.tilt, paretoWeights, stepWeights, ENNReal.coe_toNNReal, PMF.apply_ne_top]

private theorem pareto_span : HasSpan (stepIntegerMeasure paretoDiscrete) 1 := by
  refine ⟨by norm_num, ⟨0, ae_of_all _ (fun z => by simp)⟩, ?_⟩
  rintro d ⟨b, hb⟩
  have ha (k : ℕ) : stepIntegerMeasure paretoDiscrete {(k : ℤ)} ≠ 0 := by
    rw [stepIntegerMeasure,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have he : (fun j : ℕ => (j : ℤ)) ⁻¹' {(k : ℤ)} = {k} := by ext j; simp
    rw [he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact fun h => (pareto_atom_pos k).ne' (by simp [h])
  have h0 := (ae_iff_of_countable.mp hb) 0 (ha 0)
  have h1 := (ae_iff_of_countable.mp hb) 1 (ha 1)
  have h := dvd_sub h1 h0
  have he : (1 : ℤ) - b - (0 - b) = 1 := by ring
  rw [he] at h
  exact_mod_cast h

private theorem pareto_integrable :
    Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure paretoDiscrete) := by
  rw [stepIntegerMeasure, integrable_map_measure (by fun_prop)
    (measurable_of_countable _).aemeasurable]
  simpa only [Function.comp_def, Int.cast_natCast] using
    integrable_offspring paretoDiscrete_critical

private theorem pareto_mean : stepMean paretoDiscrete = 1 := by
  have hint := integrable_offspring paretoDiscrete_critical
  rw [stepMean, ← show (∫ k : ℕ, (k : ℝ) ∂paretoDiscrete.toMeasure) =
      ∑' k : ℕ, (k : ℝ) * (paretoDiscrete k).toReal by
    rw [paretoDiscrete.integral_eq_tsum _ hint]
    simp only [smul_eq_mul, mul_comm]]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun k : ℕ => Nat.cast_nonneg k))
    hint.1]
  have hm := (isCritical_iff_offspringMean_eq_one _).mp paretoDiscrete_critical
  have he : (∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂paretoDiscrete.toMeasure) =
      BGW.LocallyFinite.offspringMean paretoDiscrete.toMeasure := by
    simp [BGW.LocallyFinite.offspringMean]
  rw [he, hm, ENNReal.toReal_one]

private theorem pareto_walk_translation (r : ℕ → ℝ) (n : ℕ) :
    (intWalk (stepIntegerMeasure paretoDiscrete) n).map
        (fun z : ℤ => ((z : ℝ) - n * stepMean paretoDiscrete) / r n) =
      (intWalk (stepLaw paretoDiscrete) n).map (fun z : ℤ => (z : ℝ) / r n) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure paretoDiscrete) := by
    unfold stepIntegerMeasure
    infer_instance
  have hpi (f : ℕ → ℤ) :
      Measure.map (fun (x : Fin n → ℕ) (i : Fin n) => f (x i))
        (Measure.pi fun _ : Fin n => paretoDiscrete.toMeasure) =
      Measure.pi (fun _ : Fin n => paretoDiscrete.toMeasure.map f) :=
    (measurePreserving_pi (fun _ : Fin n => paretoDiscrete.toMeasure)
      (fun _ : Fin n => paretoDiscrete.toMeasure.map f)
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [← map_sum_pi_eq_intWalk, ← map_sum_pi_eq_intWalk, pareto_mean, stepIntegerMeasure,
    stepLaw, ← hpi, ← hpi]
  simp only [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext u
  simp [Function.comp_def, Finset.sum_sub_distrib]

private theorem pareto_attraction {r : ℕ → ℝ} (h : StableDomain paretoDiscrete (3 / 2) r) :
    IsStableAttracted (stepIntegerMeasure paretoDiscrete) (3 / 2) (stepMean paretoDiscrete) r := by
  have ha := stableDomain_isStableAttracted h
  obtain ⟨X, hX, hLaplace, hlim⟩ := ha.converges
  refine ⟨ha.alpha_mem, ha.pos, X, hX, hLaplace, fun f => ?_⟩
  simp_rw [pareto_walk_translation]
  simpa using hlim f

private theorem pareto_weight_mvt (n : ℕ) :
    ∃ u : ℝ, (n : ℝ) + 1 < u ∧ u < (n : ℝ) + 2 ∧
      (paretoWeights (n + 1) : ℝ) = (3 / 2) * u ^ (-(5 / 2 : ℝ)) * paretoWeight := by
  let f (x : ℝ) := x ^ (-(3 / 2 : ℝ))
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (-(3 / 2) * x ^ (-(5 / 2 : ℝ))) x := by
    convert Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx.ne') using 2
    norm_num
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f
    (fun x => -(3 / 2) * x ^ (-(5 / 2 : ℝ)))
    (show (n : ℝ) + 1 < (n : ℝ) + 2 by linarith)
    (fun x hx => by
      exact (hd x (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])).continuousAt.continuousWithinAt)
    (fun x hx => hd x (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]))
  refine ⟨u, hu.1, hu.2, ?_⟩
  change (paretoDiscrete (n + 1)).toReal = _
  rw [pareto_atom_succ]
  have hden : (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 := by ring
  rw [hden, div_one] at he
  change -(3 / 2) * u ^ (-(5 / 2 : ℝ)) =
    ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ)) - ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) at he
  linarith [congrArg (fun y : ℝ => y * paretoWeight) he]

private theorem pareto_radius :
    ((1 : ℝ≥0) : ℝ≥0∞) =
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (paretoWeights k : ℂ))).radius := by
  symm
  apply FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto (E := ℂ)
    (c := fun k => (paretoWeights k : ℂ)) (r := 1) one_ne_zero
  choose u hl hu hw using pareto_weight_mvt
  have hq : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 1) := by
    have htop : Tendsto u atTop atTop :=
      tendsto_atTop_mono (fun n => (show (n : ℝ) ≤ u n by linarith [hl n]))
        tendsto_natCast_atTop_atTop
    have hlim := ((tendsto_inv_atTop_zero.comp htop).const_mul (2 : ℝ)).const_add 1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => 1 + 2 * (u n)⁻¹) atTop (𝓝 1) by simpa using hlim)
    · intro n
      have hpos : 0 < u n := by linarith [hl n, Nat.cast_nonneg (α := ℝ) n]
      rw [one_le_div hpos]
      have hn := hl (n + 1)
      push_cast at hn
      linarith [hu n]
    · intro n
      have hpos : 0 < u n := by linarith [hl n, Nat.cast_nonneg (α := ℝ) n]
      calc
        u (n + 1) / u n ≤ (u n + 2) / u n := by
          apply div_le_div_of_nonneg_right _ hpos.le
          have hn := hu (n + 1)
          push_cast at hn
          linarith [hl n]
        _ = 1 + 2 * (u n)⁻¹ := by rw [add_div, div_self hpos.ne', div_eq_mul_inv]
  have hlim := (Real.continuousAt_rpow_const 1 (5 / 2 : ℝ)
    (Or.inl one_ne_zero)).tendsto.comp hq
  have hnorm (n : ℕ) : ‖(paretoWeights n : ℂ)‖ = (paretoWeights n : ℝ) :=
    Complex.norm_of_nonneg (NNReal.coe_nonneg _)
  have hshift : Tendsto (fun n => ‖(paretoWeights (n + 1) : ℂ)‖ /
      ‖(paretoWeights (n + 1).succ : ℂ)‖) atTop (𝓝 (1 : ℝ)) := by
    simp only [Function.comp_def, Real.one_rpow] at hlim
    apply hlim.congr
    intro n
    rw [hnorm, hnorm, hw n, show (n + 1).succ = (n + 1) + 1 by rfl, hw (n + 1)]
    have hp (k : ℕ) : 0 < u k := by linarith [hl k, Nat.cast_nonneg (α := ℝ) k]
    rw [Real.div_rpow (hp (n + 1)).le (hp n).le, Real.rpow_neg (hp n).le,
      Real.rpow_neg (hp (n + 1)).le]
    field_simp [paretoWeight_pos.ne', (Real.rpow_pos_of_pos (hp n) _).ne',
      (Real.rpow_pos_of_pos (hp (n + 1)) _).ne']
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

private def paretoEndpoint (r : ℕ → ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ⌊(n : ℝ) + r n⌋₊

private theorem pareto_endpoint_pos (r : ℕ → ℝ) (n : ℕ) :
    0 < WeightedBridge.normalizer paretoWeights n (paretoEndpoint r n) := by
  cases n with
  | zero => simp [paretoEndpoint, WeightedBridge.normalizer_empty]
  | succ n =>
    let p : WeightedBridge.Bridge (n + 1) (paretoEndpoint r (n + 1)) :=
      ⟨fun i => if i = 0 then paretoEndpoint r (n + 1) else 0, by
        rw [Fin.sum_univ_succ]
        simp⟩
    unfold WeightedBridge.normalizer
    refine lt_of_lt_of_le (b := WeightedBridge.weight paretoWeights p) ?_ ?_
    · apply Finset.prod_pos
      intro i _
      exact pareto_atom_pos (p.val i)
    · exact Finset.single_le_sum (fun _ _ => bot_le)
        (Finset.mem_univ p)

private theorem pareto_endpoint_limit {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ((paretoEndpoint r n : ℝ) - n * stepMean paretoDiscrete) / r n)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun n => 1 / r n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hr
  rw [pareto_mean]
  have hlow := (hinv.const_sub (1 : ℝ))
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hr.eventually_gt_atTop 0] with n hn hb
    have hfloor := Nat.lt_floor_add_one ((n : ℝ) + r n)
    rw [paretoEndpoint, ite_eq_right hn.ne', mul_one, le_div_iff₀ hb]
    have he : 1 / r n * r n = 1 := div_mul_cancel₀ _ hb.ne'
    linarith only [hfloor, he, show (1 - 1 / r n) * r n = r n - 1 by rw [sub_mul, he, one_mul]]
  · filter_upwards [eventually_gt_atTop 0, hr.eventually_gt_atTop 0] with n hn hb
    rw [paretoEndpoint, ite_eq_right hn.ne', mul_one, div_le_iff₀ hb, one_mul]
    linarith [Nat.floor_le (show 0 ≤ (n : ℝ) + r n by positivity)]

private theorem pareto_convergence : ∃ (r : ℕ → ℝ),
    Monotone r ∧ Tendsto r atTop atTop ∧
    Tendsto (fun n => weightedSquaredIncrementSumLaw paretoWeights (paretoEndpoint r) r n
      (pareto_endpoint_pos r n)) atTop
      (𝓝 ((centeredStableBridgeLaw (3 / 2) 1).map jumpSquareSum)) ∧
    Tendsto (fun n => weightedSquaredIncrementSumLaw paretoWeights (paretoEndpoint r) r n
      (pareto_endpoint_pos r n)) atTop
      (𝓝 ((stableBridgeAtLaw (3 / 2) 1).map jumpSquareSum)) := by
  obtain ⟨r, hr⟩ := paretoDiscrete_domain
  have hatt := pareto_attraction hr
  let _ : IsProbabilityMeasure (stepIntegerMeasure paretoDiscrete) := by
    unfold stepIntegerMeasure
    infer_instance
  have htop := TransformConvergence.tendsto_atTop _ hatt
  have h := criticalDriftWeightedSquaredIncrementSum_tendsto paretoWeights 1
    (by norm_num) pareto_mass_ne_zero pareto_mass_ne_top pareto_radius
    (α := 3 / 2) (lam := 1) (by norm_num)
    (by rw [pareto_tilt]; exact pareto_integrable)
    (by rw [pareto_tilt]; exact pareto_span) hr.monotone
    (by rw [pareto_tilt]; exact hatt) (paretoEndpoint r)
    (by rw [pareto_tilt]; exact pareto_endpoint_limit htop) (pareto_endpoint_pos r)
  exact ⟨r, hr.monotone, htop, h, by simpa only [map_jumpSquareSum_centeredStableBridgeLaw] using h⟩

end

end BGW.Probability.BridgeConvergence
