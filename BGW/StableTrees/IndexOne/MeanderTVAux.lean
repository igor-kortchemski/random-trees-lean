/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.LadderTimes

import all BGW.Probability.RandomWalk.NegativeDriftHittingTail
import all BGW.StableTrees.IndexOne.LadderTimes
import all BGW.StableTrees.IndexOne.Tail

/-!
# Mean-zero entrance-tail divergence

A mean-zero downward-skip-free walk has nonsummable entrance tails. Any bound on the explicit
Cauchy ladder scale would contradict this through the entrance partial-sum asymptotic.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open BGW.Analysis.RegularVariation
open scoped Topology ENNReal BigOperators

namespace BGW.StableTrees.IndexOne

open BGW.Probability.RandomWalk

private theorem not_summable_survivalTail_of_mean_zero
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) (hskip : ν {z : ℤ | z < -1} = 0) :
    ¬Summable (fun n : ℕ => survivalTail ν (n + 1)) := by
  intro hsummable
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let G : ℕ → (ℕ → ℤ) → ℝ := fun n =>
    (prefixEvent (n + 1)).indicator (fun x => |x n|)
  let D : (ℕ → ℤ) → ℝ := fun ω => 1 + ∑' n, G n ω
  have hGint (n : ℕ) : Integrable (G n) μ :=
    (integrable_eval_fun ν hint.abs n).indicator (measurableSet_prefixEvent (n + 1))
  have hGnorm_int (n : ℕ) : (∫ ω, ‖G n ω‖ ∂μ) =
      survivalTail ν (n + 1) * ∫ z, |(z : ℝ)| ∂ν := by
    calc
      (∫ ω, ‖G n ω‖ ∂μ) = ∫ ω, G n ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        by_cases hω : ω ∈ prefixEvent (n + 1) <;>
          simp [G, hω, Real.norm_eq_abs]
      _ = _ := integral_indicator_prefix_mul_eval_fun ν
        (f := fun z : ℤ => |(z : ℝ)|) hint.abs n
  have hGsum : Summable fun n => ∫ ω, ‖G n ω‖ ∂μ := by
    simpa only [hGnorm_int] using hsummable.mul_right (∫ z, |(z : ℝ)| ∂ν)
  have hseries := integrable_tsum_and_ae_summable_norm hGint hGsum
  have hDint : Integrable D μ := (integrable_const 1).add hseries.1
  have hRmeas (N : ℕ) : AEStronglyMeasurable (stoppedResidual N) μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ (measurableSet_prefixEvent N)
    exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (by fun_prop)).add_const 1
  have hbound (N : ℕ) : ∀ᵐ ω ∂μ, ‖stoppedResidual N ω‖ ≤ D ω := by
    filter_upwards [stoppedIncrements_add_one ν hskip N,
      stoppedIncrements_add_one_nonneg ν hskip N, hseries.2] with ω heq hnonneg hs
    have hRnonneg : 0 ≤ stoppedResidual N ω := by
      unfold stoppedResidual
      rw [← heq]
      exact hnonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hRnonneg]
    have hGnonneg (n : ℕ) : 0 ≤ G n ω := by
      by_cases hω : ω ∈ prefixEvent (n + 1) <;> simp [G, hω]
    have hGnorm (n : ℕ) : ‖G n ω‖ = G n ω := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hGnonneg n)]
    have hs' : Summable fun n => G n ω := by simpa only [hGnorm] using hs
    have hterm (n : ℕ) :
        (prefixEvent (n + 1)).indicator (fun x => (x n : ℝ)) ω ≤ G n ω := by
      by_cases hω : ω ∈ prefixEvent (n + 1) <;>
        simp [G, hω, le_abs_self]
    have hsum : stoppedIncrements N ω ≤ ∑ n ∈ Finset.range N, G n ω := by
      unfold stoppedIncrements
      exact Finset.sum_le_sum fun n _ => hterm n
    have hpart : (∑ n ∈ Finset.range N, G n ω) ≤ ∑' n, G n ω :=
      Summable.sum_le_tsum (Finset.range N) (fun n _ => hGnonneg n) hs'
    calc
      stoppedResidual N ω = stoppedIncrements N ω + 1 := heq.symm
      _ ≤ (∑ n ∈ Finset.range N, G n ω) + 1 := by linarith
      _ ≤ (∑' n, G n ω) + 1 := by linarith
      _ = D ω := by dsimp [D]; ring
  have hfinite : ∀ᵐ ω ∂μ, ENat.toENNReal (walkHitting ω) < ⊤ := by
    exact ae_lt_top (Measurable.of_discrete.comp measurable_walkHitting)
      (expectedHittingTime_eq_lintegral_toReal ν hsummable).1
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N => stoppedResidual N ω) atTop (𝓝 0) := by
    filter_upwards [hfinite] with ω hτ
    have htop : walkHitting ω ≠ ⊤ := by
      intro ht
      rw [ht, ENat.toENNReal_top] at hτ
      exact (lt_irrefl _ hτ)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
    have heq : ∀ᶠ N : ℕ in atTop, stoppedResidual N ω = 0 := by
      filter_upwards [eventually_ge_atTop (m + 1)] with N hN
      unfold stoppedResidual
      rw [Set.indicator_of_notMem]
      intro hmem
      have hle : (N : WithTop ℕ) ≤ walkHitting ω := by
        have h' : ω ∈ {ω | (N : WithTop ℕ) ≤ walkHitting ω} := by
          rw [← prefixEvent_eq_le_walkHitting]
          exact hmem
        exact h'
      rw [← hm] at hle
      have hle' : N ≤ m := WithTop.coe_le_coe.mp hle
      omega
    apply tendsto_const_nhds.congr'
    filter_upwards [heq] with N hN
    exact hN.symm
  have hlimInt : Tendsto (fun N => ∫ ω, stoppedResidual N ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence D hRmeas hDint hbound hlim
    simpa using h
  have href (N : ℕ) : (∫ ω, stoppedResidual N ω ∂μ) = 1 := by
    have hi : (∫ ω, stoppedIncrements N ω + 1 ∂μ) = ∫ ω, stoppedResidual N ω ∂μ :=
      integral_congr_ae (stoppedIncrements_add_one ν hskip N)
    have hm : mean ν = -(0 : ℝ) := by simpa only [mean, neg_zero] using hmean
    rw [integral_add (integrable_stoppedIncrements ν hint N) (integrable_const 1),
      integral_stoppedIncrements ν hint hm, integral_const, probReal_univ, one_smul] at hi
    simpa using hi.symm
  simp only [href] at hlimInt
  exact zero_ne_one (tendsto_nhds_unique hlimInt tendsto_const_nhds)

private theorem cauchy_entranceTail_not_summable
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) :
    ¬Summable (fun n : ℕ => survivalTail ν (n + 1)) :=
  not_summable_survivalTail_of_mean_zero ν hν.integrable hmean hν.skipFree

private theorem summable_entranceTail_of_bounded_cauchyLambda
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) {B : ℝ}
    (hB : ∀ n : ℕ, cauchyLambda ν n < B) :
    Summable (fun n : ℕ => survivalTail ν (n + 1)) := by
  let L := scaledTail ν
  let a := BGW.StableTrees.Attraction.tailQuantile ν
  have hLpos : ∀ x : ℝ, 0 < x → 0 < L x := fun x hx =>
    mul_pos hx (hν.tail_pos x)
  have hLmeas : Measurable L := scaledTail_measurable ν
  have hLsv : SlowlyVarying L := hν.scaledTail_slowlyVarying
  have hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1) := by
    apply hν.nonstrict_div_strict_tendsto_one.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [L, scaledTail]
    rw [mul_div_cancel_left₀ _ hx.ne']
    rfl
  have ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1) :=
    tendsto_mul_tail_tailQuantile ν hν
  have hlim := cauchy_entranceTail_partialSum_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const (by norm_num : (1 : ℝ) < 2))
  let S (n : ℕ) := ∑ k ∈ Finset.range (n + 1), survivalTail ν (k + 1)
  have hSnonneg (n : ℕ) : 0 ≤ S n := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hSmono : Monotone S := by
    intro m n hmn
    dsimp [S]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact measureReal_nonneg
  have hbound (n : ℕ) : S n ≤ max (2 * B) (S N) := by
    by_cases hn : n < N
    · exact (hSmono hn.le).trans (le_max_right _ _)
    · have hn' : N ≤ n := le_of_not_gt hn
      have hratio : S n / cauchyLambda ν n < 2 := hN n hn'
      have hlt : S n < 2 * cauchyLambda ν n :=
        (div_lt_iff₀ (cauchyLambda_pos ν n)).1 hratio
      exact (show S n ≤ 2 * B by nlinarith [hB n]).trans (le_max_left _ _)
  apply summable_of_sum_range_le (c := max (2 * B) (S N)) (fun _ => measureReal_nonneg)
  intro n
  have hsplit : S n = (∑ k ∈ Finset.range n, survivalTail ν (k + 1)) +
      survivalTail ν (n + 1) := Finset.sum_range_succ _ _
  have hle : (∑ k ∈ Finset.range n, survivalTail ν (k + 1)) ≤ S n := by
    have hs : 0 ≤ survivalTail ν (n + 1) := measureReal_nonneg
    rw [hsplit]
    linarith
  exact hle.trans (hbound n)


open Classical in
private noncomputable def diagonalWindowThreshold {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : ℕ → Ω → ℕ) (K : ℕ → ℕ → ℕ)
    (hfixed : ∀ q : ℕ, Tendsto (fun n : ℕ => μ.real {ω | K q n < I n ω})
      atTop (𝓝 0)) (q : ℕ) : ℕ :=
  let good (r : ℕ) : ℕ := Classical.choose (eventually_atTop.1
    ((hfixed r).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (r + 1 : ℝ)))))
  Nat.rec (max (good 0) 2) (fun r prev => max (good (r + 1))
    (max (prev + 1) ((r + 2) ^ 2 + 1))) q

private theorem exists_diagonal_window_family
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : ℕ → Ω → ℕ) (K : ℕ → ℕ → ℕ)
    (hfixed : ∀ q : ℕ, Tendsto (fun n : ℕ => μ.real {ω | K q n < I n ω})
      atTop (𝓝 0))
    (hKlower : ∀ q n : ℕ, q ^ 2 ≤ n → q ≤ K q n + 1)
    (hKupper : ∀ q n : ℕ, q ^ 2 + 1 ≤ n → 0 < n →
      ((K q n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 2 / (q + 1 : ℝ)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => μ.real {ω | k n ≤ I n ω}) atTop (𝓝 0) := by
  classical
  let N := diagonalWindowThreshold μ I K hfixed
  let good (r : ℕ) : ℕ := Classical.choose (eventually_atTop.1
    ((hfixed r).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (r + 1 : ℝ)))))
  have hgood (r : ℕ) : ∀ n ≥ good r, μ.real {ω | K r n < I n ω} ≤ 1 / (r + 1 : ℝ) := by
    intro n hn
    exact (Classical.choose_spec (eventually_atTop.1
      ((hfixed r).eventually (Iio_mem_nhds
        (by positivity : (0 : ℝ) < 1 / (r + 1 : ℝ))))) n hn).le
  have hNzero : N 0 = max (good 0) 2 := rfl
  have hNsucc (r : ℕ) : N (r + 1) = max (good (r + 1))
      (max (N r + 1) ((r + 2) ^ 2 + 1)) := rfl
  have hNgood (r : ℕ) : good r ≤ N r := by
    cases r with
    | zero => rw [hNzero]; exact le_max_left _ _
    | succ r => rw [hNsucc]; exact le_max_left _ _
  have hNsquare (r : ℕ) : (r + 1) ^ 2 + 1 ≤ N r := by
    cases r with
    | zero => rw [hNzero]; exact le_max_right _ _
    | succ r => rw [hNsucc]; exact le_max_of_le_right (le_max_right _ _)
  let m (n : ℕ) := Nat.findGreatest (fun r => N r ≤ n) n
  let k (n : ℕ) := K (m n) n + 1
  have hNm : ∀ᶠ n : ℕ in atTop, N (m n) ≤ n := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact Nat.findGreatest_spec (P := fun r => N r ≤ n) (Nat.zero_le n) hn
  have hmTop : Tendsto m atTop atTop := by
    rw [tendsto_atTop]
    intro r
    filter_upwards [eventually_ge_atTop (N r), eventually_ge_atTop r] with n hn hnr
    exact Nat.le_findGreatest (P := fun r => N r ≤ n) hnr hn
  have hmR : Tendsto (fun n : ℕ => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmTop
  have hinv : Tendsto (fun n : ℕ => (m n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hmR
  have hsq : ∀ᶠ n : ℕ in atTop, (m n) ^ 2 + 1 ≤ n := by
    filter_upwards [hNm] with n hn
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_succ (m n)) 2) 1).trans
      ((hNsquare (m n)).trans hn)
  have hmRatioBound : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (n : ℝ) ≤ (m n : ℝ)⁻¹ := by
    filter_upwards [hsq, eventually_gt_atTop (0 : ℕ), hmTop.eventually_gt_atTop 0]
      with n hs hn hm
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hmpos : (0 : ℝ) < m n := by exact_mod_cast hm
    apply (div_le_iff₀ hnpos).2
    rw [inv_mul_eq_div, le_div_iff₀ hmpos]
    have hs' : (m n) ^ 2 ≤ n := by omega
    simpa only [pow_two] using (show ((m n : ℝ) ^ 2 ≤ n) by exact_mod_cast hs')
  have hmRatio : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hmRatioBound hinv
  have hkTop : Tendsto k atTop atTop := by
    rw [tendsto_atTop]
    intro r
    filter_upwards [hmTop.eventually_ge_atTop (r + 1), hsq] with n hm hs
    have hlow := hKlower (m n) n (by omega)
    change r ≤ K (m n) n + 1
    omega
  refine ⟨k, hkTop, ?_, ?_⟩
  · have hbound : ∀ᶠ n : ℕ in atTop,
        (k n : ℝ) / (n : ℝ) ≤ 2 * ((m n + 1 : ℕ) : ℝ)⁻¹ := by
      filter_upwards [hsq, eventually_gt_atTop (0 : ℕ)] with n hs hn
      simpa only [k, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
        hKupper (m n) n hs (by exact_mod_cast hn)
    apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hbound
    have hone : Tendsto (fun n : ℕ => ((m n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have htop : Tendsto (fun n : ℕ => (m n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 hmR
      have h := tendsto_inv_atTop_zero.comp htop
      simpa only [Function.comp_def] using h
    have htwo := (tendsto_const_nhds (x := (2 : ℝ))).mul hone
    simpa only [Nat.cast_add, Nat.cast_one, mul_zero] using htwo
  · have hbound : ∀ᶠ n : ℕ in atTop, μ.real {ω | k n ≤ I n ω} ≤
        ((m n + 1 : ℕ) : ℝ)⁻¹ := by
      filter_upwards [hNm] with n hn
      have h := hgood (m n) n ((hNgood (m n)).trans hn)
      simp only [one_div, Nat.cast_add, Nat.cast_one] at h ⊢
      have heq : {ω | k n ≤ I n ω} = {ω | K (m n) n < I n ω} := by
        ext ω
        change K (m n) n + 1 ≤ I n ω ↔ K (m n) n < I n ω
        omega
      rw [heq]
      exact h
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hbound
    have hone : Tendsto (fun n : ℕ => ((m n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have htop : Tendsto (fun n : ℕ => (m n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 hmR
      have h := tendsto_inv_atTop_zero.comp htop
      simpa only [Function.comp_def] using h
    simpa only [Nat.cast_add, Nat.cast_one] using hone

end BGW.StableTrees.IndexOne
