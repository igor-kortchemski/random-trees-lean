/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxMoments
import BGW.ContinuumTrees.BridgeConvergence.CriticalDrift
import BGW.ContinuumTrees.BridgeConvergence.LargeEndpointBridgeAuxSquares
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Scalar.DensityPositive

/-!
# Block transfer for Gaussian raw squares

A full bridge deviation is controlled by two independent block deviations. The
local-limit denominator and uniform numerator bounds supply one common ratio.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquares

open BGW.Probability.RandomWalk
open BGW.StableTrees
open BGW.StableTrees.Attraction

private theorem normalized_bridge_raw_tail (μ : PMF ℕ) {α : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure μ))
    (hspan : HasSpan (stepIntegerMeasure μ) 1) (hmono : Monotone r)
    (hatt : IsStableAttracted (stepIntegerMeasure μ) α
      (mean (stepIntegerMeasure μ)) r)
    {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 c))
    (hkr : ∀ n, k n + (n - k n) = n)
    (hr : Tendsto (fun n => ((n - k n : ℕ) : ℝ) / n) atTop (𝓝 (1 - c)))
    (x : ℕ → ℕ) {lam : ℝ}
    (hx : Tendsto (fun n => ((x n : ℝ) - n * mean (stepIntegerMeasure μ)) / r n)
      atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (x n)) (L : ℝ)
    (hpre : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => (Measure.pi fun _ : Fin (k n) => μ.toMeasure).real
        {u | δ < dist ((∑ i, (u i : ℝ) ^ 2) / r n ^ 2) (c * L)}) atTop (𝓝 0))
    (hsuf : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => (Measure.pi fun _ : Fin (n - k n) => μ.toMeasure).real
        {u | δ < dist ((∑ i, (u i : ℝ) ^ 2) / r n ^ 2) ((1 - c) * L)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n =>
        let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
        (WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure.real
          {p | ε < dist ((∑ i, (p.val i : ℝ) ^ 2) / r n ^ 2) L}) atTop (𝓝 0) := by
  have hmean : stepMean μ = mean (stepIntegerMeasure μ) :=
    stepMean_eq_mean_of_integrable hint
  have hatt' : IsStableAttracted (stepIntegerMeasure μ) α (stepMean μ) r := by
    rwa [hmean]
  have hx' : Tendsto (fun n => ((x n : ℝ) - n * stepMean μ) / r n) atTop (𝓝 lam) := by
    simpa only [hmean] using hx
  let d : ℝ := min (c / 2) ((1 - c) / 2)
  have hd : 0 < d := lt_min (half_pos hc) (half_pos (sub_pos.mpr hc1))
  have hdc : d < c := (min_le_left _ _).trans_lt (half_lt_self hc)
  have hdr : d < 1 - c := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hc1))
  obtain ⟨M, hM⟩ := exists_mul_sumMeasureZ_le_of_isStableAttracted hint hspan hmono hatt' hd
  have hdk : ∀ᶠ n : ℕ in atTop, d * (n : ℝ) ≤ (k n : ℝ) := by
    filter_upwards [hk.eventually_const_lt hdc, eventually_gt_atTop 0] with n hn hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    exact ((lt_div_iff₀ hnR).mp hn).le
  have hdr' : ∀ᶠ n : ℕ in atTop, d * (n : ℝ) ≤ ((n - k n : ℕ) : ℝ) := by
    filter_upwards [hr.eventually_const_lt hdr, eventually_gt_atTop 0] with n hn hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    exact ((lt_div_iff₀ hnR).mp hn).le
  have hden : Tendsto (fun n => r n * (sumMeasureZ μ n {(x n : ℤ)}).toReal) atTop
      (𝓝 (stableDensityAt α 1 lam)) := by
    apply tendsto_mul_sumMeasureZ_of_isStableAttracted hint hspan hmono hatt'
      (c := 1) (w := lam) one_pos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [hn]
    · simpa only [Int.cast_natCast] using hx'
  have hD : 0 < stableDensityAt α 1 lam := by
    rw [stableDensityAt]
    norm_num
    exact BGW.StableTrees.stableDensity_pos hatt.alpha_mem lam
  let N : ℝ := |M| + 1
  let C : ℝ := N / (stableDensityAt α 1 lam / 2)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hfull := hden.eventually_const_lt (half_lt_self hD)
  obtain ⟨N₀, hN₀⟩ := hatt.pos
  have hrpos : ∀ᶠ n in atTop, 0 < r n := (eventually_ge_atTop N₀).mono hN₀
  intro ε hε
  have hsum := ((hpre (ε / 2) (half_pos hε)).add (hsuf (ε / 2) (half_pos hε))).const_mul C
  rw [add_zero, mul_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [hM, hdk, hdr', hfull, hrpos] with n hnM hnk hnr' hnfull hnr
  have hnMkN (z : ℤ) : r n * (sumMeasureZ μ (k n) {z}).toReal ≤ N :=
    (hnM (k n) hnk z).trans ((le_abs_self M).trans (by dsimp [N]; linarith))
  have hnMrN (z : ℤ) : r n * (sumMeasureZ μ (n - k n) {z}).toReal ≤ N :=
    (hnM (n - k n) hnr' z).trans ((le_abs_self M).trans (by dsimp [N]; linarith))
  have hCk (z : ℤ) : (sumMeasureZ μ (k n) {z}).toReal /
      (sumMeasureZ μ n {(x n : ℤ)}).toReal ≤ C := by
    rw [← mul_div_mul_left _ _ hnr.ne']
    exact div_le_div₀ hN (hnMkN z) (half_pos hD) hnfull.le
  have hCr (z : ℤ) : (sumMeasureZ μ (n - k n) {z}).toReal /
      (sumMeasureZ μ n {(x n : ℤ)}).toReal ≤ C := by
    rw [← mul_div_mul_left _ _ hnr.ne']
    exact div_le_div₀ hN (hnMrN z) (half_pos hD) hnfull.le
  let A : Set (Fin (k n) → ℕ) :=
    {u | ε / 2 < dist ((∑ i, (u i : ℝ) ^ 2) / r n ^ 2) (c * L)}
  let B : Set (Fin (n - k n) → ℕ) :=
    {u | ε / 2 < dist ((∑ i, (u i : ℝ) ^ 2) / r n ^ 2) ((1 - c) * L)}
  let _ : MeasurableSpace (WeightedBridge.Bridge n (x n)) := ⊤
  have hreal := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩))
    (weightedBridgeLaw_splitBlock_le μ (hkr n) (x n) (hpos n) hCk hCr A B)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  calc
    _ ≤ (WeightedBridge.law (stepWeights μ) n (x n) (hpos n)).toMeasure.real
        {p | (fun i : Fin (k n) => p.val (Fin.cast (hkr n) (Fin.castAdd (n - k n) i))) ∈ A ∨
          (fun j : Fin (n - k n) => p.val (Fin.cast (hkr n) (Fin.natAdd (k n) j))) ∈ B} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro p hp
      change ε < dist ((∑ i, (p.val i : ℝ) ^ 2) / r n ^ 2) L at hp
      change (fun i : Fin (k n) => p.val (Fin.cast (hkr n) (Fin.castAdd (n - k n) i))) ∈ A ∨
        (fun j : Fin (n - k n) => p.val (Fin.cast (hkr n) (Fin.natAdd (k n) j))) ∈ B
      have hs : (∑ i, (p.val i : ℝ) ^ 2) =
          (∑ i : Fin (k n), (p.val (Fin.cast (hkr n) (Fin.castAdd (n - k n) i)) : ℝ) ^ 2) +
          (∑ j : Fin (n - k n),
            (p.val (Fin.cast (hkr n) (Fin.natAdd (k n) j)) : ℝ) ^ 2) := by
        calc
          _ = ∑ i : Fin (k n + (n - k n)),
              (p.val (Fin.cast (hkr n) i) : ℝ) ^ 2 :=
            Fintype.sum_equiv (finCongr (hkr n).symm) _ _ (by intro i; simp)
          _ = _ := by rw [Fin.sum_univ_add]
      rw [hs, add_div] at hp
      by_contra! hn
      have htri := abs_add_le
        ((∑ i : Fin (k n), (p.val (Fin.cast (hkr n) (Fin.castAdd (n - k n) i)) : ℝ) ^ 2) /
          r n ^ 2 - c * L)
        ((∑ j : Fin (n - k n),
          (p.val (Fin.cast (hkr n) (Fin.natAdd (k n) j)) : ℝ) ^ 2) / r n ^ 2 - (1 - c) * L)
      rw [Real.dist_eq] at hp
      have hnpre := hn.1
      have hn' := hn.2
      change ¬(ε / 2 < dist ((∑ i : Fin (k n),
        (p.val (Fin.cast (hkr n) (Fin.castAdd (n - k n) i)) : ℝ) ^ 2) / r n ^ 2) (c * L)) at hnpre
      change ¬(ε / 2 < dist ((∑ j : Fin (n - k n),
        (p.val (Fin.cast (hkr n) (Fin.natAdd (k n) j)) : ℝ) ^ 2) / r n ^ 2) ((1 - c) * L)) at hn'
      rw [Real.dist_eq] at hnpre hn'
      have hmid : c * L + (1 - c) * L = L := by ring
      rw [← hmid, ← sub_add_sub_comm] at hp
      linarith
    _ ≤ C * ((Measure.pi fun _ : Fin (k n) => μ.toMeasure).real A +
        (Measure.pi fun _ : Fin (n - k n) => μ.toMeasure).real B) := hreal
    _ = _ := rfl

end BGW.Probability.BridgeConvergence.CriticalDriftSquares
