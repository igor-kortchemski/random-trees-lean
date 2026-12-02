/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRowsAuxPacket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
Private dominated-convergence and product-evaluation lemmas for [FerayKortchemski2018]
packet moments.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.Multitype.TwoType
open BGW.Probability.WeightedBridge
open scoped ENNReal NNReal Topology BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem row_real_tsum_eq_one (u : ℕ → ℝ≥0)
    (hu : (∑' k, (u k : ℝ≥0∞)) = 1) :
    Summable (fun k => (u k : ℝ)) ∧ ∑' k, (u k : ℝ) = 1 := by
  have hs : Summable (fun k => (u k : ℝ)) := by
    rw [NNReal.summable_coe]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mp (by rw [hu]; exact ENNReal.one_ne_top)
  refine ⟨hs, ?_⟩
  have h₁ : ((∑' k, u k : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [ENNReal.coe_tsum (NNReal.summable_coe.mp hs)]
    exact hu
  have h₂ : (∑' k, u k : ℝ≥0) = 1 := by exact_mod_cast h₁
  rw [← NNReal.coe_tsum, h₂, NNReal.coe_one]

private theorem row_prob_of_real_tsum_eq_one (u : ℕ → ℝ≥0)
    (hs : Summable (fun k => (u k : ℝ))) (hu : ∑' k, (u k : ℝ) = 1) :
    (∑' k, (u k : ℝ≥0∞)) = 1 := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hs) ENNReal.one_ne_top).mp
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top)]
  simpa only [ENNReal.coe_toReal, ENNReal.toReal_one] using hu

private theorem row_limit_real_tsum (w : ℕ → VertexType → ℕ → ℝ≥0)
    (v : VertexType → ℕ → ℝ≥0) (M r : ℝ) (hr : 0 < r)
    (hw : ∀ c k, Tendsto (fun n => w n c k) atTop (𝓝 (v c k)))
    (hprob : ∀ n c, (∑' k, (w n c k : ℝ≥0∞)) = 1)
    (henv : ∀ n c k, (w n c k : ℝ) ≤ M * Real.exp (-r * k)) (c : VertexType) :
    Summable (fun k => (v c k : ℝ)) ∧ ∑' k, (v c k : ℝ) = 1 := by
  have hb : Summable (fun k : ℕ => M * Real.exp (-r * k)) := by
    simpa using (Real.summable_pow_mul_exp_neg_nat_mul 0 hr).mul_left M
  have hvbound (k : ℕ) : (v c k : ℝ) ≤ M * Real.exp (-r * k) :=
    le_of_tendsto (NNReal.tendsto_coe.mpr (hw c k)) (Eventually.of_forall fun n => henv n c k)
  have hvs : Summable (fun k => (v c k : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hvbound hb
  refine ⟨hvs, ?_⟩
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n (k : ℕ) => (w n c k : ℝ)) (g := fun k : ℕ => (v c k : ℝ))
    (bound := fun k : ℕ => M * Real.exp (-r * k)) hb
    (fun k => NNReal.tendsto_coe.mpr (hw c k))
    (Eventually.of_forall fun n => fun k => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact henv n c k)
  have hn (n : ℕ) : ∑' k, (w n c k : ℝ) = 1 := (row_real_tsum_eq_one _ (hprob n c)).2
  have ht1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (∑' k, (v c k : ℝ))) :=
    ht.congr' (Eventually.of_forall fun n => by rw [hn n])
  exact tendsto_nhds_unique ht1 tendsto_const_nhds

private theorem normalizer_tendsto (w : ℕ → VertexType → ℕ → ℝ≥0)
    (v : VertexType → ℕ → ℝ≥0)
    (hw : ∀ c k, Tendsto (fun n => w n c k) atTop (𝓝 (v c k))) (a b : ℕ) :
    Tendsto (fun n => normalizer (w n .even) a b) atTop
      (𝓝 (normalizer (v .even) a b)) := by
  unfold normalizer weight
  exact tendsto_finsetSum _ fun p _ => tendsto_finsetProd _ fun i _ => hw .even (p.1 i)

private theorem packetMass_tendsto (w : ℕ → VertexType → ℕ → ℝ≥0)
    (v : VertexType → ℕ → ℝ≥0)
    (hw : ∀ c k, Tendsto (fun n => w n c k) atTop (𝓝 (v c k))) (z : ℕ × ℕ) :
    Tendsto (fun n => packetMass (w n) z) atTop (𝓝 (packetMass v z)) := by
  simp only [packetMass_eq]
  exact (hw .odd z.1).mul (normalizer_tendsto w v hw z.1 z.2)

private theorem packetMass_limit_bound (w : ℕ → VertexType → ℕ → ℝ≥0)
    (v : VertexType → ℕ → ℝ≥0) (M r t : ℝ)
    (hw : ∀ c k, Tendsto (fun n => w n c k) atTop (𝓝 (v c k)))
    (henv : ∀ n z, (packetMass (w n) z : ℝ) ≤
      M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2)) (z : ℕ × ℕ) :
    (packetMass v z : ℝ) ≤ M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2) :=
  le_of_tendsto (NNReal.tendsto_coe.mpr (packetMass_tendsto w v hw z))
    (Eventually.of_forall fun n => henv n z)

private theorem packet_moment_tendsto (w : ℕ → VertexType → ℕ → ℝ≥0)
    (v : VertexType → ℕ → ℝ≥0) (M r t : ℝ) (hM : 0 < M) (hr : 0 < r) (ht : 0 < t)
    (hw : ∀ c k, Tendsto (fun n => w n c k) atTop (𝓝 (v c k)))
    (henv : ∀ n z, (packetMass (w n) z : ℝ) ≤
      M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2)) (d : ℕ) :
    Tendsto (fun n => ∑' z : ℕ × ℕ, (packetMass (w n) z : ℝ) * (z.2 : ℝ) ^ d) atTop
      (𝓝 (∑' z : ℕ × ℕ, (packetMass v z : ℝ) * (z.2 : ℝ) ^ d)) := by
  have hfa : Summable (fun a : ℕ => M * Real.exp (-(r / 2) * a)) := by
    simpa using (Real.summable_pow_mul_exp_neg_nat_mul 0 (half_pos hr)).mul_left M
  have hfb : Summable (fun b : ℕ => (b : ℝ) ^ d * Real.exp (-t * b)) :=
    Real.summable_pow_mul_exp_neg_nat_mul d ht
  have hsum : Summable (fun z : ℕ × ℕ =>
      (M * Real.exp (-(r / 2) * z.1)) * ((z.2 : ℝ) ^ d * Real.exp (-t * z.2))) :=
    hfa.mul_of_nonneg hfb (fun _ => by positivity) (fun _ => by positivity)
  refine tendsto_tsum_of_dominated_convergence hsum (fun z =>
    (NNReal.tendsto_coe.mpr (packetMass_tendsto w v hw z)).mul_const _) ?_
  filter_upwards with n
  intro z
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (packetMass (w n) z : ℝ) * (z.2 : ℝ) ^ d ≤
        (M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2)) * (z.2 : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right (henv n z) (by positivity)
    _ = (M * Real.exp (-(r / 2) * z.1)) * ((z.2 : ℝ) ^ d * Real.exp (-t * z.2)) := by
      ring


private theorem packet_bound_pow_summable (M r t : ℝ) (hM : 0 < M) (hr : 0 < r)
    (ht : 0 < t) (d : ℕ) :
    Summable (fun z : ℕ × ℕ =>
      (M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2)) * ‖(z.2 : ℝ) ^ d‖) := by
  have hfa : Summable (fun a : ℕ => M * Real.exp (-(r / 2) * a)) := by
    simpa using (Real.summable_pow_mul_exp_neg_nat_mul 0 (half_pos hr)).mul_left M
  have hfb : Summable (fun b : ℕ => (b : ℝ) ^ d * Real.exp (-t * b)) :=
    Real.summable_pow_mul_exp_neg_nat_mul d ht
  apply Summable.congr (hfa.mul_of_nonneg hfb (fun _ => by positivity) (fun _ => by positivity))
  intro z
  rw [Real.norm_of_nonneg (by positivity)]
  ring

private theorem integrable_packet_of_bound (u : VertexType → ℕ → ℝ≥0)
    (hprob : ∀ c, (∑' k, (u c k : ℝ≥0∞)) = 1) (M r t : ℝ) (f : ℕ × ℕ → ℝ)
    (henv : ∀ z, (packetMass u z : ℝ) ≤
      M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2))
    (hs : Summable (fun z : ℕ × ℕ =>
      (M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2)) * ‖f z‖)) :
    Integrable f (packetPMF u hprob).toMeasure := by
  have h : Summable (fun z : ℕ × ℕ => (packetPMF u hprob z).toReal * ‖f z‖) := by
    apply Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) hs
    rw [packetPMF_apply, ENNReal.coe_toReal]
    exact mul_le_mul_of_nonneg_right (henv z) (norm_nonneg _)
  have hi := integrable_sum_dirac (x := fun z : ℕ × ℕ => z) (c := packetPMF u hprob)
    (fun z => PMF.apply_ne_top (packetPMF u hprob) z) h
  rw [← Measure.sum_smul_dirac (packetPMF u hprob).toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

private theorem integrable_infinitePi_eval {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (f : α → ℝ) (hf : Integrable f ν) (k : ℕ) :
    Integrable (fun ω : ℕ → α => f (ω k)) (Measure.infinitePi fun _ : ℕ => ν) := by
  have hmap : (Measure.infinitePi fun _ : ℕ => ν).map (fun ω => ω k) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ => ν) k
  have hi : Integrable f ((Measure.infinitePi fun _ : ℕ => ν).map (fun ω => ω k)) := by
    rwa [hmap]
  have hc := (integrable_map_measure hi.aestronglyMeasurable
    ((measurable_pi_apply k).aemeasurable :
      AEMeasurable (fun ω : ℕ → α => ω k) (Measure.infinitePi fun _ : ℕ => ν))).mp hi
  simpa only [Function.comp_def] using hc

private theorem integral_infinitePi_eval {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (f : α → ℝ) (hf : Integrable f ν) (k : ℕ) :
    (∫ ω : ℕ → α, f (ω k) ∂(Measure.infinitePi fun _ : ℕ => ν)) =
      ∫ z, f z ∂ν := by
  have hmap : (Measure.infinitePi fun _ : ℕ => ν).map (fun ω => ω k) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ => ν) k
  have he := integral_map (μ := Measure.infinitePi fun _ : ℕ => ν) (f := f)
    (measurable_pi_apply k).aemeasurable (hmap.symm ▸ hf.aestronglyMeasurable)
  simpa only [hmap] using he.symm

end BGW.Multitype.TwoType.LongCycleFactorization
