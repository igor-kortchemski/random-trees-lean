/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.SmallEndpointBridge
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxBridge
import BGW.Multitype.TwoType.BorelOffspringRowsAuxScalar
import all BGW.Multitype.TwoType.BorelZeroDensityAuxWindows

/-! The small-endpoint estimate along arbitrary black-row sizes and lengths. -/

open Filter Set
open scoped Topology NNReal
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem zeroDensity_extend_eventually {α : Type*} {s : ℕ → ℕ}
    (hs : StrictMono s) (f g : ℕ → α) (P : ℕ → α → Prop)
    (hf : ∀ᶠ i in atTop, P (s i) (f i)) (hg : ∀ᶠ n in atTop, P n (g n)) :
    ∀ᶠ n in atTop, P n (Function.extend s f g n) := by
  obtain ⟨i, hi⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (s i), hg] with n hn hgn
  by_cases h : ∃ j, s j = n
  · obtain ⟨j, rfl⟩ := h
    rw [hs.injective.extend_apply]
    exact hi j (hs.le_iff_le.mp hn)
  · rwa [Function.extend_apply' _ _ _ h]

private theorem zeroDensity_mean_even {N A : ℕ} (hN : 0 < N) (hA : 0 < A) :
    stepMean (rowPMF (parameter N A .even)) = (A : ℝ) / N := by
  unfold stepMean
  simpa only [rows, rowPMF_real _ (parameter_lt_one hN hA .even)] using (rows_mean hN hA).1

private theorem zeroDensity_small_residual (N A k : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) (hA : ∀ n, 0 < A n)
    (hNtop : Tendsto N atTop atTop) (hAtop : Tendsto A atTop atTop)
    (hAN : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hk : Tendsto (fun n => (k n : ℝ) / N n) atTop (𝓝 c)) :
    UniformSmallEndpointResidualGaussianLLT
      (fun n => rowPMF (parameter (N n) (A n) .even)) A k c := by
  classical
  intro ε hε
  by_contra! hbad
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨g, hg, hsize⟩ := strictMono_subseq_of_tendsto_atTop (hNtop.comp hf.tendsto_atTop)
  let j := f ∘ g
  let s := N ∘ j
  have hs : StrictMono s := hsize
  have hj : Tendsto j atTop atTop := (hf.comp hg).tendsto_atTop
  let F (n : ℕ) := ⌊Real.sqrt (n : ℝ)⌋₊ + 1
  let X := Function.extend s (A ∘ j) F
  let L := Function.extend s (k ∘ j) (fun n => ⌊c * (n : ℝ)⌋₊)
  have hX (a : ℕ) : X (s a) = A (j a) := hs.injective.extend_apply _ _ _
  have hL (a : ℕ) : L (s a) = k (j a) := hs.injective.extend_apply _ _ _
  have hXpos (n : ℕ) : 0 < X n := by
    by_cases h : ∃ a, s a = n
    · obtain ⟨a, rfl⟩ := h
      rw [hX]
      exact hA _
    · rw [show X n = F n from Function.extend_apply' _ _ _ h]
      exact Nat.succ_pos _
  have hFtop : Tendsto F atTop atTop := by
    exact (tendsto_add_atTop_nat 1).comp
      (tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hFzero : Tendsto (fun n => (F n : ℝ) / n) atTop (𝓝 0) := by
    have hR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hsqrt := Real.tendsto_sqrt_atTop.comp hR
    have hi := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt
    have hj' := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hR
    apply squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (by simpa only [zero_add] using hi.add hj')
    filter_upwards [hR.eventually_gt_atTop 0] with n hn
    have hb : (F n : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
      simp only [F, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (Real.sqrt_nonneg _)) _
    calc
      (F n : ℝ) / n ≤ (Real.sqrt (n : ℝ) + 1) / n :=
        div_le_div_of_nonneg_right hb hn.le
      _ = 1 / Real.sqrt (n : ℝ) + 1 / n := by
        have hsq := Real.sq_sqrt hn.le
        rw [add_div]
        congr 1
        apply (div_eq_div_iff hn.ne' (Real.sqrt_pos.mpr hn).ne').mpr
        nlinarith
  have hXtop : Tendsto X atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    exact zeroDensity_extend_eventually hs _ _ (fun _ x => b ≤ x)
      ((hAtop.comp hj).eventually_ge_atTop b) (hFtop.eventually_ge_atTop b)
  have hXzero : Tendsto (fun n => (X n : ℝ) / n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    exact zeroDensity_extend_eventually hs _ _ (fun n (x : ℕ) => dist ((x : ℝ) / n) 0 < e)
      (Metric.tendsto_nhds.mp (hAN.comp hj) e he) (Metric.tendsto_nhds.mp hFzero e he)
  have hLc : Tendsto (fun n => (L n : ℝ) / n) atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    exact zeroDensity_extend_eventually hs _ _ (fun n (x : ℕ) => dist ((x : ℝ) / n) c < e)
      (Metric.tendsto_nhds.mp (hk.comp hj) e he)
      (Metric.tendsto_nhds.mp ((tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp
        tendsto_natCast_atTop_atTop) e he)
  let p n := parameter (max n 1) (X n) .even
  let q : ℝ≥0 := 1 / 2
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hp0 n : 0 < p n := parameter_pos (by omega) (hXpos n) .even
  have hp1 n : p n < 1 := parameter_lt_one (by omega) (hXpos n) .even
  let θ n := logTilt (p n) q
  have hθ n := row_tilt_sum (hp0 n) hq0 (hp1 n) hq1
  have hrow n : movingStepLaw (rowPMF q) θ hθ n = rowPMF (p n) :=
    (rowPMF_eq_tilt (hp0 n) hq0 (hp1 n) hq1).symm
  have hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw (rowPMF q) θ hθ n) = (X n : ℝ) / n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [hrow]
    simpa only [p, max_eq_left hn] using
      zeroDensity_mean_even (N := n) ((by omega : 0 < n)) (hXpos n)
  have hLimit := smallEndpointResidualGaussianLLT (rowPMF q)
    (rowPMF_pos hq0 hq1 0).ne' (rowPMF_pos hq0 hq1 1).ne'
    θ hθ X hXtop hXzero hmatch L hc hLc ε hε
  obtain ⟨a, ha⟩ := (hs.tendsto_atTop.eventually hLimit).exists
  obtain ⟨z, hz⟩ := hbad (g a)
  have hpa : p (s a) = parameter (N (j a)) (A (j a)) .even := by
    rw [show p (s a) = parameter (max (s a) 1) (X (s a)) .even from rfl, hX]
    have h := hN (j a)
    change parameter (max (N (j a)) 1) (A (j a)) .even = _
    rw [max_eq_left (by omega : 1 ≤ N (j a))]
  have ht := ha z
  unfold smallEndpointResidualLLTError at ht
  rw [hrow, hpa, hX, hL] at ht
  exact (not_lt_of_ge hz) ht

private theorem zeroDensity_black_uniform (N A : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) (hA : ∀ n, 0 < A n)
    (hNtop : Tendsto N atTop atTop) (hAtop : Tendsto A atTop atTop)
    (hAN : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 0)) :
    UniformRowNormalizerGaussianLLT
      (fun n => rowPMF (parameter (N n) (A n) .even)) N
      (fun n => (A n : ℝ) / N n)
      (fun n => Real.sqrt (variance (parameter (N n) (A n) .even) * N n)) := by
  classical
  intro δ ε hδ hε
  by_contra! hbad
  obtain ⟨f, hf, hbad⟩ := extraction_of_frequently_atTop hbad
  choose k hlo hhi z hz using hbad
  have hmem n : (k n : ℝ) / N (f n) ∈ Icc δ 2 := by
    have hn : (0 : ℝ) < (N (f n) : ℝ) := by exact_mod_cast hN (f n)
    exact ⟨(le_div_iff₀ hn).mpr (hlo n), (div_le_iff₀ hn).mpr (hhi n)⟩
  obtain ⟨c, hc, g, hg, hratio⟩ := isCompact_Icc.tendsto_subseq hmem
  have hc0 := hδ.trans_le hc.1
  let j := f ∘ g
  have hj : Tendsto j atTop atTop := (hf.comp hg).tendsto_atTop
  let Q n := rowPMF (parameter (N (j n)) (A (j n)) .even)
  let S n := Real.sqrt (A (j n) : ℝ)
  let r n := (k (g n) : ℝ) / N (j n)
  let s n := 1 + (A (j n) : ℝ) / N (j n)
  have hs : Tendsto s atTop (𝓝 1) := by
    simpa only [s, Function.comp_def, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hAN.comp hj)
  have hvar n : variance (parameter (N (j n)) (A (j n)) .even) * (N (j n) : ℝ) =
      (A (j n) : ℝ) * s n ^ 2 := by
    have hn : (0 : ℝ) < (N (j n) : ℝ) := by exact_mod_cast hN (j n)
    have ha : (0 : ℝ) < (A (j n) : ℝ) := by exact_mod_cast hA (j n)
    rw [variance_eq (parameter_lt_one (hN _) (hA _) .even)]
    simp only [parameter, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, Nat.cast_add, s]
    have he : 1 - (A (j n) : ℝ) / (N (j n) + (A (j n) : ℝ)) =
        (N (j n) : ℝ) / (N (j n) + (A (j n) : ℝ)) := by
      field_simp
      ring
    rw [he]
    field_simp
  have hscale n : Real.sqrt
      (variance (parameter (N (j n)) (A (j n)) .even) * N (j n)) = S n * s n := by
    rw [hvar, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by dsimp [s]; positivity)]
  have hdens : Tendsto (fun n => s n ^ 2 * r n) atTop (𝓝 c) := by
    simpa only [r, j, Function.comp_def, one_pow, one_mul] using (hs.pow 2).mul hratio
  obtain ⟨d, hd, hclose⟩ := zeroDensity_normalDensity_uniform (half_pos hc0)
    (show c / 2 ≤ c + 1 by linarith) (show 0 < ε / 4 by positivity)
  have hllt := zeroDensity_small_residual (N ∘ j) (A ∘ j) (k ∘ g)
    (fun n => hN (j n)) (fun n => hA (j n)) (hNtop.comp hj) (hAtop.comp hj)
    (hAN.comp hj) hc0 hratio (ε / 4) (by positivity)
  obtain ⟨n, hn, hs2, hlow, hhigh, hnear⟩ :=
    (hllt.and ((hs.eventually_le_const (by norm_num : (1 : ℝ) < 2)).and
      ((hdens.eventually_const_le (half_lt_self hc0)).and
        ((hdens.eventually_le_const (by linarith : c < c + 1)).and
          (Metric.tendsto_nhds.mp hdens d hd))))).exists
  let x := ((z (g n) : ℝ) - (k (g n) : ℝ) * ((A (j n) : ℝ) / N (j n))) / S n
  have hs0 : 0 < s n := by dsimp [s]; positivity
  have hp := parameter_lt_one (hN (j n)) (hA (j n)) .even
  have ht := hn (z (g n))
  unfold smallEndpointResidualLLTError at ht
  change |S n * (sumMeasureZ (Q n) (k (g n)) {z (g n)}).toReal -
    normalDensity c (((z (g n) : ℝ) - (k (g n) : ℝ) * stepMean (Q n)) / S n)| < _ at ht
  rw [show stepMean (Q n) = (A (j n) : ℝ) / N (j n) from
    zeroDensity_mean_even (hN _) (hA _)] at ht
  let mass : ℝ := if z (g n) < 0 then 0 else
    (normalizer (stepWeights (Q n)) (k (g n)) (z (g n)).toNat : ℝ)
  have hmass : (sumMeasureZ (Q n) (k (g n)) {z (g n)}).toReal = mass := by
    dsimp only [Q, mass]
    rw [row_sumMeasureZ_if _ hp, stepWeights_row _ hp]
  rw [hmass] at ht
  change |S n * mass - normalDensity c x| < ε / 4 at ht
  have hchange := normalDensity_mul_sq hs0 (r n) (x / s n)
  rw [mul_div_cancel₀ _ hs0.ne'] at hchange
  have htarget := (div_eq_iff hs0.ne').mp hchange.symm
  have hnear' : |s n ^ 2 * r n - c| < d := by simpa only [Real.dist_eq] using hnear
  have hclose' := hclose _ ⟨hlow, hhigh⟩ c ⟨(half_lt_self hc0).le, by linarith⟩ hnear' x
  have hbound : |S n * mass - normalDensity (s n ^ 2 * r n) x| < ε / 2 := by
    calc
      _ ≤ |S n * mass - normalDensity c x| +
        |normalDensity c x - normalDensity (s n ^ 2 * r n) x| := abs_sub_le _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add ht (by rwa [abs_sub_comm])
      _ = ε / 2 := by ring
  apply (not_lt_of_ge (hz (g n)))
  change |Real.sqrt (variance (parameter (N (j n)) (A (j n)) .even) * N (j n)) * mass -
    normalDensity (r n)
      (((z (g n) : ℝ) - (k (g n) : ℝ) * ((A (j n) : ℝ) / N (j n))) /
        Real.sqrt (variance (parameter (N (j n)) (A (j n)) .even) * N (j n)))| < ε
  rw [hscale, ← div_div]
  change |S n * s n * mass - normalDensity (r n) (x / s n)| < ε
  rw [htarget]
  rw [show S n * s n * mass - normalDensity (s n ^ 2 * r n) x * s n =
    s n * (S n * mass - normalDensity (s n ^ 2 * r n) x) by ring,
    abs_mul, abs_of_pos hs0]
  calc
    _ < s n * (ε / 2) := mul_lt_mul_of_pos_left hbound hs0
    _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_right hs2 (by positivity)
    _ = ε := by ring

end BGW.Multitype.TwoType.LongCycleFactorization
