/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Tree.ForestCycle
import BGW.ContinuumTrees.BridgeConvergence.SmallEndpointBridge
import BGW.Multitype.TwoType.BorelOffspringRowsAuxLimits
import BGW.Multitype.TwoType.BorelZeroDensityAuxBlack
import all BGW.Multitype.TwoType.BorelZeroDensityAuxRoot
import all BGW.Multitype.TwoType.BorelZeroDensityAuxWhite
import all BGW.Multitype.TwoType.BorelZeroDensityAuxWalk
import all BGW.Multitype.TwoType.BorelZeroDensityAuxTerminal
import all BGW.Multitype.TwoType.BorelZeroDensityAuxTransfer
import BGW.Multitype.TwoType.BorelZeroDensityAuxBorelTanner
import BGW.Multitype.TwoType.BorelZeroDensityAuxWindows
import BGW.Multitype.TwoType.BorelZeroDensityAuxScales
import BGW.Multitype.TwoType.BorelZeroDensityAuxMoments
public import BGW.Multitype.TwoType.OrdinaryVervaat
public import BGW.Multitype.TwoType.BorelOffspringRows
public import BGW.Multitype.TwoType.FactorizationBrownianRegime
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxTilted

/-!
# Zero-density [FerayKortchemski2018] regime

The singular Gaussian local limits and ordinary and shifted residual excursions in the regime
`K / sqrt m → ∞` and `K / m → 0`. The source is [FerayKortchemski2018].
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

open BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge
open BGW.ContinuumTrees.BrownianD
open BGW.Skorokhod
open Asymptotics

/-! ## Borel--Tanner atoms, exact moments and zero-density scales -/

/-- The Borel--Tanner atom at `k` for `ell` shifted Borel summands. It is zero at
`ell = 0`, is the point mass at zero when `p = 0` and `ell > 0`, and for `p ≥ 1` is only
the formal expression, not the totalized `rowPMF` law. -/
noncomputable def borelTannerAtom (p : ℝ≥0) (ell k : ℕ) : ℝ≥0 :=
  let q : ℝ := (p : ℝ) * (ell + k : ℕ)
  Real.toNNReal ((ell : ℝ) / (ell + k : ℕ) *
    (Real.exp (-q) * q ^ k / k.factorial))

/-- The weighted-bridge normalizer for `ell` subcritical [FerayKortchemski2018] steps summing
to `k` is the
Borel--Tanner atom. -/
theorem rowNormalizer_eq_borelTannerAtom (p : ℝ≥0) (hp : p < 1) {ell : ℕ}
    (hell : 0 < ell) (k : ℕ) :
    normalizer (stepWeights (rowPMF p)) ell k = borelTannerAtom p ell k := by
  apply NNReal.coe_injective
  rw [borelZeroDensity_normalizer_real p hp hell k]
  unfold borelTannerAtom
  dsimp
  rw [max_eq_left (by positivity)]

/-- Totalized raw third moment of a [FerayKortchemski2018] row; finite for `p < 1`, and zero at
`p = 0` and on the
`PMF.pure 0` fallback branch. -/
noncomputable def rowRawThirdMoment (p : ℝ≥0) : ℝ := stepRawMoment (rowPMF p) 3

/-- In zero density, black and white variances and the white raw third moment have the source
asymptotics `K/m`, `(m/K)^3`, and `3*(m/K)^5`. -/
theorem borelZeroDensity_moment_asymptotics (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    (fun n => variance (parameter (m n - K n) (K n + 1) .even)) ~[atTop]
      (fun n => (K n : ℝ) / (m n : ℝ)) ∧
    (fun n => variance (parameter (m n - K n) (K n + 1) .odd)) ~[atTop]
      (fun n => ((m n : ℝ) / (K n : ℝ)) ^ 3) ∧
    (fun n => rowRawThirdMoment (parameter (m n - K n) (K n + 1) .odd)) ~[atTop]
      (fun n => 3 * ((m n : ℝ) / (K n : ℝ)) ^ 5) := by
  refine ⟨isEquivalent_of_tendsto_one (zeroDensity_even_variance_ratio m K hKm hm hsqrt hratio),
    isEquivalent_of_tendsto_one (zeroDensity_odd_variance_ratio m K hKm hm hsqrt hratio), ?_⟩
  exact isEquivalent_of_tendsto_one (zeroDensity_third_ratio m K hKm hm hsqrt hratio)

/-- The recombination coefficient and the Brownian path-scale multiplier tend respectively to
zero and one; also `Dbullet/K->0` and `Dcirc->infinity`. -/
theorem tendsto_borelZeroDensity_scaleRatio (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((m n - K n : ℕ) : ℝ) * Dbullet (m n) (K n) /
      (((K n + 1 : ℕ) : ℝ) * Dcirc (m n) (K n))) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.sqrt (1 + (((m n - K n : ℕ) : ℝ) * Dbullet (m n) (K n) /
      (((K n + 1 : ℕ) : ℝ) * Dcirc (m n) (K n))) ^ 2)) atTop (𝓝 1) ∧
    Tendsto (fun n => Dbullet (m n) (K n) / (K n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => Dcirc (m n) (K n)) atTop atTop := by
  exact zeroDensity_scale_limits m K hKm hm hsqrt hratio

/-- In zero density, the printed white singular scale is equivalent to `m^(3/2)/K`. -/
theorem borelZeroDensity_Dcirc_equiv (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    (fun n => Dcirc (m n) (K n)) ~[atTop]
      (fun n => (m n : ℝ) ^ (3 / 2 : ℝ) / (K n : ℝ)) := by
  exact zeroDensity_Dcirc_equiv m K hKm hm hsqrt hratio

/-! ## Both uniform lattice estimates and the full white window -/

/-- The uniform black-row normalizer Gaussian LLT in zero density. -/
theorem borelZeroDensity_blackLLT (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    UniformRowNormalizerGaussianLLT
      (fun n => rowPMF (parameter (m n - K n) (K n + 1) .even))
      (fun n => m n - K n)
      (fun n => ((K n + 1 : ℕ) : ℝ) / ((m n - K n : ℕ) : ℝ))
      (fun n => Dbullet (m n) (K n)) := by
  let N n := m n - K n
  let A n := K n + 1
  have hN n : 0 < N n := Nat.sub_pos_of_lt (hKm n)
  have hA n : 0 < A n := Nat.succ_pos _
  obtain ⟨hNm, hAm, -⟩ := zeroDensity_count_data m K hKm hm hratio
  have hNtop : Tendsto N atTop atTop := tendsto_count_of_ratio one_pos hm hNm
  have hAtop : Tendsto A atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (zeroDensity_K_top m K hm hsqrt)
  have hAN : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 0) := by
    have h := hAm.div hNm one_ne_zero
    rw [zero_div] at h
    apply h.congr'
    filter_upwards with n
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hKm n)).ne'
    exact div_div_div_cancel_right₀ hm0 _ _
  exact zeroDensity_black_uniform N A hN hA hNtop hAtop hAN

/-- The source-shaped black LLT is uniform over integer sites and every length between `u*m`
and `m`, with variable scale `sqrt(ell*varblack)` and standard normal density
([FerayKortchemski2018], `eq:ext1`). -/
theorem borelZeroDensity_blackLengthWindowLLT (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ell : ℕ,
      u * (m n : ℝ) ≤ (ell : ℝ) → (ell : ℝ) ≤ (m n : ℝ) → ∀ z : ℤ,
      let B := Real.sqrt
        (variance (parameter (m n - K n) (K n + 1) .even) * (ell : ℝ))
      let mean : ℝ := ((K n + 1 : ℕ) : ℝ) / ((m n - K n : ℕ) : ℝ)
      |B * (if z < 0 then 0 else
          (normalizer (stepWeights
            (rowPMF (parameter (m n - K n) (K n + 1) .even)))
            ell z.toNat : ℝ)) -
        normalDensity 1 (((z : ℝ) - (ell : ℝ) * mean) / B)| < ε := by
  intro ε hε
  have hbase := borelZeroDensity_blackLLT m K hKm hm hsqrt hratio
    (min u 1 / 2) (ε / 2) (half_pos (lt_min hu0 one_pos)) (half_pos hε)
  rw [min_eq_left hu1] at hbase
  have hNratio := (zeroDensity_count_data m K hKm hm hratio).1
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  filter_upwards [hbase, hNratio.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    hNratio.eventually_const_le (by norm_num : (1 : ℝ) / 2 < 1),
    hmR.eventually_gt_atTop 0] with n hllt hN2 hNhalf hmn
  intro ell hlo hhi z
  dsimp only
  have hNr : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt (hKm n))
  have hNle : ((m n - K n : ℕ) : ℝ) ≤ 2 * (m n : ℝ) := by
    have ht := (div_lt_iff₀ hmn).mp hN2
    linarith
  have hNge : (m n : ℝ) ≤ 2 * ((m n - K n : ℕ) : ℝ) := by
    have ht := (le_div_iff₀ hmn).mp hNhalf
    linarith
  have hδ : u / 2 * ((m n - K n : ℕ) : ℝ) ≤ (ell : ℝ) := by
    calc
      u / 2 * ((m n - K n : ℕ) : ℝ) ≤ u / 2 * (2 * (m n : ℝ)) :=
        mul_le_mul_of_nonneg_left hNle (div_nonneg hu0.le (by norm_num))
      _ = u * (m n : ℝ) := by ring
      _ ≤ (ell : ℝ) := hlo
  have htwo : (ell : ℝ) ≤ 2 * ((m n - K n : ℕ) : ℝ) := hhi.trans hNge
  have hell : (0 : ℝ) < (ell : ℝ) :=
    (mul_pos hu0 hmn).trans_le hlo
  have hp0 : 0 < parameter (m n - K n) (K n + 1) .even :=
    parameter_pos (Nat.sub_pos_of_lt (hKm n)) (by omega) .even
  have hp1 : parameter (m n - K n) (K n + 1) .even < 1 :=
    parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (by omega) .even
  let v := variance (parameter (m n - K n) (K n + 1) .even)
  have hv : 0 < v := variance_pos hp0 hp1
  let N : ℝ := ((m n - K n : ℕ) : ℝ)
  let r : ℝ := (ell : ℝ) / N
  let s : ℝ := Real.sqrt r
  let D : ℝ := Dbullet (m n) (K n)
  let B : ℝ := Real.sqrt (v * (ell : ℝ))
  let x : ℝ := ((z : ℝ) - (ell : ℝ) *
    (((K n + 1 : ℕ) : ℝ) / N)) / D
  let y : ℝ := ((z : ℝ) - (ell : ℝ) *
    (((K n + 1 : ℕ) : ℝ) / N)) / B
  have hr : 0 < r := div_pos hell hNr
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have hD : 0 < D := by
    dsimp [D, Dbullet, v]
    positivity
  have hB : B = D * s := by
    have hNpos : 0 < N := hNr
    have hcan : v * N * ((ell : ℝ) / N) = v * (ell : ℝ) := by
      field_simp [hNpos.ne']
    change Real.sqrt (v * (ell : ℝ)) =
      Real.sqrt (v * N) * Real.sqrt ((ell : ℝ) / N)
    rw [← Real.sqrt_mul (mul_nonneg hv.le hNpos.le), hcan]
  have hsquare : s ^ 2 = r := Real.sq_sqrt hr.le
  have hsy : s * y = x := by
    dsimp [y, x]
    rw [hB]
    field_simp [hs.ne', hD.ne']
  have hg := normalDensity_mul_sq hs 1 y
  rw [mul_one, hsquare, hsy] at hg
  have hGaussian : normalDensity 1 y = s * normalDensity r x := by
    have ht := (eq_div_iff hs.ne').mp hg
    simpa [mul_comm] using ht.symm
  have he := hllt ell hδ htwo z
  change |D * (if z < 0 then 0 else
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
    normalDensity r x| < ε / 2 at he
  change |B * (if z < 0 then 0 else
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
    normalDensity 1 y| < ε
  have hr2 : r ≤ 2 := (div_le_iff₀ hNr).mpr htwo
  have hs2 : s ≤ 2 := by
    have ht : s ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hr2
    have ht2 : Real.sqrt (2 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
    exact ht.trans ht2
  calc
    |B * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
      normalDensity 1 y| = s * |D * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
      normalDensity r x| := by
        rw [hB, hGaussian]
        have hfactor :
            (D * s) * (if z < 0 then 0 else
              (normalizer (stepWeights
                (rowPMF (parameter (m n - K n) (K n + 1) .even)))
                ell z.toNat : ℝ)) - s * normalDensity r x =
            s * (D * (if z < 0 then 0 else
              (normalizer (stepWeights
                (rowPMF (parameter (m n - K n) (K n + 1) .even)))
                ell z.toNat : ℝ)) - normalDensity r x) := by ring
        rw [hfactor, abs_mul, abs_of_pos hs]
    _ ≤ 2 * |D * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .even))) ell z.toNat : ℝ)) -
      normalDensity r x| := mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left he (by norm_num)
    _ = ε := by ring

/-- The uniform singular white-row normalizer Gaussian LLT in zero density. -/
theorem borelZeroDensity_whiteLLT (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    UniformRowNormalizerGaussianLLT
      (fun n => rowPMF (parameter (m n - K n) (K n + 1) .odd))
      (fun n => K n + 1)
      (fun n => ((m n - K n : ℕ) : ℝ) / ((K n + 1 : ℕ) : ℝ))
      (fun n => Dcirc (m n) (K n)) := by
  let N n := m n - K n
  let A n := K n + 1
  let p n := parameter (N n) (A n) .odd
  have hN n : 0 < N n := Nat.sub_pos_of_lt (hKm n)
  have hA n : 0 < A n := Nat.succ_pos _
  have hp n : 0 < p n ∧ p n < 1 :=
    ⟨parameter_pos (hN n) (hA n) .odd, parameter_lt_one (hN n) (hA n) .odd⟩
  obtain ⟨hNm, -, htotal⟩ := zeroDensity_count_data m K hKm hm hratio
  have hAtop : Tendsto A atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (zeroDensity_K_top m K hm hsqrt)
  have hpt : Tendsto p atTop (𝓝 1) := by
    apply NNReal.tendsto_coe.mp
    have hh := hNm.div htotal one_ne_zero
    simp only [div_one] at hh
    apply hh.congr'
    filter_upwards with n
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hKm n)).ne'
    change ((N n : ℝ) / m n) / (((N n : ℝ) + A n) / m n) = (p n : ℝ)
    rw [div_div_div_cancel_right₀ hm0]
    simp only [p, parameter, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_add, NNReal.coe_add]
  have hAK := zeroDensity_AK_data m K hm hsqrt
  have hKA : Tendsto (fun n => (K n : ℝ) / A n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hAK.inv₀ one_ne_zero
  have hgap := zeroDensity_white_gap m K hKm hm hsqrt hratio
  have hmean n : (p n : ℝ) / (1 - (p n : ℝ)) = (N n : ℝ) / A n := by
    rw [← rowPMF_mean _ (hp n).2]
    unfold stepMean
    simpa only [p, rowPMF_real _ (hp n).2, rows] using (rows_mean (hN n) (hA n)).2
  have h := zeroDensity_white_uniform p A K hp
    (hpt.eventually_const_le (by norm_num : (3 / 4 : ℝ≥0) < 1)) hA hAtop hKA hgap
  simpa only [hmean, Dcirc, N, A, p] using h

/-- The source-shaped white LLT is uniform over integer sites and all offsets in the full
`K^(3/4)` moving-length window. Nonpositive lengths and negative sites have zero mass
([FerayKortchemski2018], `eq:ext2`). -/
theorem borelZeroDensity_whiteWindowLLT (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j : ℤ,
      |(j : ℝ)| ≤ (K n : ℝ) ^ (3 / 4 : ℝ) → ∀ z : ℤ,
      let ell : ℤ := ⌊u * (K n : ℝ)⌋ + j
      let mean : ℝ := ((m n - K n : ℕ) : ℝ) / ((K n + 1 : ℕ) : ℝ)
      |Dcirc (m n) (K n) * (if 0 < ell ∧ 0 ≤ z then
          (normalizer (stepWeights
            (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
            ell.toNat z.toNat : ℝ) else 0) -
        normalDensity u (((z : ℝ) - (ell : ℝ) * mean) / Dcirc (m n) (K n))| < ε := by
  intro ε hε
  obtain ⟨d, hd, hclose⟩ := zeroDensity_normalDensity_uniform
    (half_pos hu0) (by linarith : u / 2 ≤ 2) (half_pos hε)
  have hbase := borelZeroDensity_whiteLLT m K hKm hm hsqrt hratio
    (u / 2) (ε / 2) (half_pos hu0) (half_pos hε)
  have hKtop := zeroDensity_K_top m K hm hsqrt
  have hη := zeroDensity_window_error K hKtop (u := u)
  have hKR : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mpr hKtop
  have hmin : 0 < min (min (u / 2) 1) d :=
    lt_min (lt_min (half_pos hu0) zero_lt_one) hd
  filter_upwards [hbase, hη.eventually (gt_mem_nhds hmin),
    hKR.eventually_gt_atTop 0] with n hllt hηn hKn
  intro j hj z
  dsimp only
  let ell : ℤ := ⌊u * (K n : ℝ)⌋ + j
  let A : ℝ := ((K n + 1 : ℕ) : ℝ)
  let r : ℝ := (ell : ℝ) / A
  let D : ℝ := Dcirc (m n) (K n)
  let x : ℝ := ((z : ℝ) - (ell : ℝ) *
    (((m n - K n : ℕ) : ℝ) / A)) / D
  have hK : (0 : ℝ) < (K n : ℝ) := hKn
  have hA : 0 < A := by dsimp [A]; positivity
  have hKA : (K n : ℝ) ≤ A := by dsimp [A]; push_cast; linarith
  have hfloor : |((ell : ℝ) - u * (K n : ℝ))| ≤
      1 + (K n : ℝ) ^ (3 / 4 : ℝ) :=
    zeroDensity_window_abs_length u (K n) j hj
  have hnum : |(ell : ℝ) - u * A| ≤
      (1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      |(ell : ℝ) - u * A| = |((ell : ℝ) - u * (K n : ℝ)) - u| := by
        congr 1
        dsimp [A]
        push_cast
        ring
      _ ≤ |(ell : ℝ) - u * (K n : ℝ)| + |u| := abs_sub _ _
      _ ≤ (1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [abs_of_pos hu0]
        linarith
  have hrError : |r - u| ≤
      ((1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ)) / (K n : ℝ) := by
    calc
      |r - u| = |(ell : ℝ) - u * A| / A := by
        have hid : r - u = ((ell : ℝ) - u * A) / A := by
          dsimp [r]
          field_simp
        rw [hid, abs_div, abs_of_pos hA]
      _ ≤ |(ell : ℝ) - u * A| / (K n : ℝ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hK hKA
      _ ≤ ((1 + u) + (K n : ℝ) ^ (3 / 4 : ℝ)) / (K n : ℝ) := by
        apply (div_le_iff₀ hK).mpr
        simpa [div_mul_cancel₀ _ hK.ne'] using hnum
  have hsmall : |r - u| < min (min (u / 2) 1) d := hrError.trans_lt hηn
  have hhalf : |r - u| < u / 2 :=
    hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hone : |r - u| < 1 :=
    hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdr : |r - u| < d := hsmall.trans_le (min_le_right _ _)
  have hrlo : u / 2 < r := by
    have ht := (abs_lt.mp hhalf).1
    linarith
  have hrhi : r < 2 := by
    have ht := (abs_lt.mp hone).2
    linarith
  have hellR : (0 : ℝ) < (ell : ℝ) := by
    by_contra h
    have hle : (ell : ℝ) ≤ 0 := le_of_not_gt h
    have hrle : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hA.le
    linarith
  have hell : 0 < ell := by exact_mod_cast hellR
  have hcast : ((ell.toNat : ℕ) : ℝ) = (ell : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hell.le)
  have hrNat : ((ell.toNat : ℕ) : ℝ) / A = r := by rw [hcast]
  have hloN : u / 2 * A ≤ ((ell.toNat : ℕ) : ℝ) := by
    apply (le_div_iff₀ hA).mp
    rw [hrNat]
    exact hrlo.le
  have hhiN : ((ell.toNat : ℕ) : ℝ) ≤ 2 * A := by
    apply (div_le_iff₀ hA).mp
    rw [hrNat]
    exact hrhi.le
  have he := hllt ell.toNat hloN hhiN z
  rw [hcast] at he
  change |D * (if z < 0 then 0 else
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
        ell.toNat z.toNat : ℝ)) - normalDensity r x| < ε / 2 at he
  have hdense : |normalDensity r x - normalDensity u x| < ε / 2 :=
    hclose r ⟨hrlo.le, hrhi.le⟩ u ⟨(half_lt_self hu0).le, by linarith⟩ hdr x
  have hatom : (if 0 < ell ∧ 0 ≤ z then
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
        ell.toNat z.toNat : ℝ) else 0) =
      (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
          ell.toNat z.toNat : ℝ)) := by
    by_cases hz : z < 0
    · simp [hz, not_le_of_gt hz]
    · have hz0 : 0 ≤ z := le_of_not_gt hz
      simp [hell, hz, hz0]
  change |D * (if 0 < ell ∧ 0 ≤ z then
      (normalizer (stepWeights
        (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
        ell.toNat z.toNat : ℝ) else 0) - normalDensity u x| < ε
  rw [hatom]
  calc
    |D * (if z < 0 then 0 else
        (normalizer (stepWeights
          (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
          ell.toNat z.toNat : ℝ)) - normalDensity u x| ≤
        |D * (if z < 0 then 0 else
          (normalizer (stepWeights
            (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
            ell.toNat z.toNat : ℝ)) - normalDensity r x| +
          |normalDensity r x - normalDensity u x| := by
      have ht := abs_sub_le
        (D * (if z < 0 then 0 else
          (normalizer (stepWeights
            (rowPMF (parameter (m n - K n) (K n + 1) .odd)))
            ell.toNat z.toNat : ℝ))) (normalDensity r x) (normalDensity u x)
      linarith
    _ < ε / 2 + ε / 2 := add_lt_add he hdense
    _ = ε := by ring

/-! ## Walks, bridges, ordinary-to-shifted TV, and printed excursions -/

/-- The joint hidden and centered residual path limit in zero density: the paired unconditioned
black and white walks converge to independent standard Brownian motions. The white proof uses the
aggregate Lyapunov ratio, not a uniform scaled third-moment bound. -/
theorem borelZeroDensity_walk (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => jointWalkLaw
      (fun n => rowPMF (parameter (m n - K n) (K n + 1) .even))
      (fun n => rowPMF (parameter (m n - K n) (K n + 1) .odd))
      (fun n => m n - K n) (fun n => K n + 1)
      (fun n => Dbullet (m n) (K n)) (fun n => Dcirc (m n) (K n)) n) atTop
      (𝓝 (((wienerD 1 1).prod (wienerD 1 1)).map
        (fun p => pairedPath p.1 p.2))) := by
  let N n := m n - K n
  let A n := K n + 1
  let pe n := parameter (N n) (A n) .even
  let po n := parameter (N n) (A n) .odd
  let Db n := Dbullet (m n) (K n)
  let Dc n := Dcirc (m n) (K n)
  have hN n : 0 < N n := Nat.sub_pos_of_lt (hKm n)
  have hA n : 0 < A n := Nat.succ_pos _
  have he0 n := parameter_pos (hN n) (hA n) .even
  have he1 n := parameter_lt_one (hN n) (hA n) .even
  have ho0 n := parameter_pos (hN n) (hA n) .odd
  have ho1 n := parameter_lt_one (hN n) (hA n) .odd
  obtain ⟨hNm, hAm, htotal⟩ := zeroDensity_count_data m K hKm hm hratio
  have hNtop : Tendsto N atTop atTop := tendsto_count_of_ratio one_pos hm hNm
  have hKtop := zeroDensity_K_top m K hm hsqrt
  have hAtop : Tendsto A atTop atTop := (tendsto_add_atTop_nat 1).comp hKtop
  have hAN : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 0) := by
    have h := hAm.div hNm one_ne_zero
    rw [zero_div] at h
    apply h.congr'
    filter_upwards with n
    exact div_div_div_cancel_right₀ (by exact_mod_cast (Nat.zero_lt_of_lt (hKm n)).ne') _ _
  have hpo : Tendsto (fun n => (po n : ℝ)) atTop (𝓝 1) := by
    have h := hNm.div htotal one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards with n
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hKm n)).ne'
    change ((N n : ℝ) / m n) / (((N n : ℝ) + A n) / m n) = (po n : ℝ)
    rw [div_div_div_cancel_right₀ hm0]
    simp only [po, parameter, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add]
  have hne n : (N n : ℝ) + A n ≠ 0 := by
    have hAn : (0 : ℝ) < A n := by exact_mod_cast hA n
    positivity
  have hepo n : 1 - (pe n : ℝ) = (po n : ℝ) := by
    simp only [pe, po, parameter, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add]
    field_simp [hne n]
    ring
  have heffB : Tendsto (fun n => (N n : ℝ) * pe n * (1 - (pe n : ℝ))) atTop atTop := by
    have hAt : Tendsto (fun n => (A n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hAtop
    have h := (hAt.atTop_mul_pos one_pos hpo).atTop_mul_pos one_pos hpo
    apply h.congr
    intro n
    rw [hepo]
    simp only [pe, po, parameter, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add]
    ring
  have hGap := zeroDensity_white_gap m K hKm hm hsqrt hratio
  have heffW : Tendsto (fun n => (A n : ℝ) * po n * (1 - (po n : ℝ))) atTop atTop := by
    apply (hGap.atTop_mul_pos one_pos hpo).congr
    intro n
    change (A n : ℝ) * (1 - (po n : ℝ)) * po n = _
    ring
  have hDb n : 0 < Db n := by
    have hv := variance_pos (he0 n) (he1 n)
    have hn : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hN n
    change 0 < Real.sqrt (variance (pe n) * N n)
    positivity
  have hDbt : Tendsto Db atTop atTop := zeroDensity_black_scale_top m K hKm hm hsqrt
  have hsc := tendsto_borelZeroDensity_scaleRatio m K hKm hm hsqrt hratio
  have hAK := zeroDensity_AK_data m K hm hsqrt
  have hKA : Tendsto (fun n => (K n : ℝ) / A n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hAK.inv₀ one_ne_zero
  have hDbA : Tendsto (fun n => Db n / (A n : ℝ)) atTop (𝓝 0) := by
    have h := hsc.2.2.1.mul hKA
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [hKtop.eventually_gt_atTop 0] with n hn
    change Db n / (K n : ℝ) * ((K n : ℝ) / A n) = Db n / A n
    rw [div_mul_div_cancel₀ (show (K n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]
  have hmb n : stepMean (rowPMF (pe n)) = (A n : ℝ) / N n :=
    zeroDensity_mean_even (hN n) (hA n)
  have hmo n : stepMean (rowPMF (po n)) = (N n : ℝ) / A n := by
    unfold stepMean
    simpa only [po, rowPMF_real _ (ho1 n), rows] using (rows_mean (hN n) (hA n)).2
  have hB := zeroDensity_moving_black pe N A Db (Eventually.of_forall hDb) hmb hN
    ((hAN.div_atTop hDbt).congr fun n => by rw [hmb])
    (borelZeroDensity_normalized_walk pe N he0 he1 hNtop heffB)
  have hW := zeroDensity_centered_white po A K ho0 ho1 hAtop heffW hAK hKtop
  exact jointWalkLaw_tendsto (fun n => rowPMF (pe n)) (fun n => rowPMF (po n)) N A K Db Dc
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall hDb) hsc.2.2.2 hDbA
    (Eventually.of_forall hmo)
    (Eventually.of_forall fun n =>
      Real.sq_sqrt (mul_nonneg (variance_pos (ho0 n) (ho1 n)).le (Nat.cast_nonneg _))) hB hW

/-- Positivity of the ordinary [FerayKortchemski2018] count normalizer. -/
theorem borelCountNormalizer_pos {m K : ℕ} (hKm : K < m) :
    0 < _root_.BGW.Multitype.TwoType.countNormalizer
      (rows (m - K) (K + 1)) .even (m - K) (K + 1) := by
  exact borelZeroDensity_count_pos hKm

/-- The paired finite bridges converge to independent standard Brownian bridges in zero density.
The proof must discharge both closed-interval terminal-window controls required by
`jointBridgeLaw_tendsto`; the exported conclusion is the joint Brownian-bridge convergence. -/
theorem borelZeroDensity_bridge (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => jointBridgeLaw
      (fun n => rows (m n - K n) (K n + 1))
      (fun n => m n - K n) (fun n => K n + 1)
      (fun n => Dbullet (m n) (K n)) (fun n => Dcirc (m n) (K n)) n
      (count_pos_of_countNormalizer_pos _ (borelCountNormalizer_pos (hKm n)))
      (twoCoordinateNormalizer_pos_of_countNormalizer_pos _
        (borelCountNormalizer_pos (hKm n)))) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  let N n := m n - K n
  let A n := K n + 1
  let pe n := parameter (N n) (A n) .even
  let po n := parameter (N n) (A n) .odd
  let Db n := Dbullet (m n) (K n)
  let Dc n := Dcirc (m n) (K n)
  let w n := rows (N n) (A n)
  let μ n := rowPMF (pe n)
  let ν n := rowPMF (po n)
  have hN n : 0 < N n := Nat.sub_pos_of_lt (hKm n)
  have hA n : 0 < A n := Nat.succ_pos _
  have he1 n := parameter_lt_one (hN n) (hA n) .even
  have ho1 n := parameter_lt_one (hN n) (hA n) .odd
  have hve n : 0 < variance (pe n) :=
    variance_pos (parameter_pos (hN n) (hA n) .even) (he1 n)
  have hvo n : 0 < variance (po n) :=
    variance_pos (parameter_pos (hN n) (hA n) .odd) (ho1 n)
  have hrN n : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hN n
  have hrA n : (0 : ℝ) < (A n : ℝ) := by exact_mod_cast hA n
  have hpos n : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1) :=
    twoCoordinateNormalizer_pos_of_countNormalizer_pos _ (borelCountNormalizer_pos (hKm n))
  have hw n : w n .even = stepWeights (μ n) ∧ w n .odd = stepWeights (ν n) := by
    constructor
    · exact (borelZeroDensity_stepWeights_row (pe n) (he1 n)).symm
    · exact (borelZeroDensity_stepWeights_row (po n) (ho1 n)).symm
  have hcellB n : 0 < normalizer (stepWeights (μ n)) (N n) (A n) := by
    have hp := hpos n
    rw [twoCoordinateNormalizer_eq_mul, (hw n).1, (hw n).2] at hp
    exact pos_of_mul_pos_left hp zero_le
  have hcellW n : 0 < normalizer (stepWeights (ν n)) (A n) (N n - 1) := by
    have hp := hpos n
    rw [twoCoordinateNormalizer_eq_mul, (hw n).1, (hw n).2] at hp
    exact pos_of_mul_pos_right hp zero_le
  obtain ⟨hNm, hAm, -⟩ := zeroDensity_count_data m K hKm hm hratio
  have hNtop : Tendsto N atTop atTop := tendsto_count_of_ratio one_pos hm hNm
  have hKtop := zeroDensity_K_top m K hm hsqrt
  have hAtop : Tendsto A atTop atTop := (tendsto_add_atTop_nat 1).comp hKtop
  have hAN : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 0) := by
    have h := hAm.div hNm one_ne_zero
    rw [zero_div] at h
    apply h.congr'
    filter_upwards with n
    exact div_div_div_cancel_right₀ (by exact_mod_cast (Nat.zero_lt_of_lt (hKm n)).ne') _ _
  have hDb n : 0 < Db n := by
    change 0 < Real.sqrt (variance (pe n) * (N n : ℝ))
    exact Real.sqrt_pos.mpr (mul_pos (hve n) (hrN n))
  have hDbt : Tendsto Db atTop atTop := zeroDensity_black_scale_top m K hKm hm hsqrt
  have hsc := tendsto_borelZeroDensity_scaleRatio m K hKm hm hsqrt hratio
  have hDct : Tendsto Dc atTop atTop := hsc.2.2.2
  have hAK := zeroDensity_AK_data m K hm hsqrt
  have hKA : Tendsto (fun n => (K n : ℝ) / A n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hAK.inv₀ one_ne_zero
  have hDbA : Tendsto (fun n => Db n / (A n : ℝ)) atTop (𝓝 0) := by
    have h := hsc.2.2.1.mul hKA
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [hKtop.eventually_gt_atTop 0] with n hn
    change Db n / (K n : ℝ) * ((K n : ℝ) / A n) = Db n / A n
    rw [div_mul_div_cancel₀ (show (K n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]
  have hmb n : stepMean (μ n) = (A n : ℝ) / N n :=
    zeroDensity_mean_even (hN n) (hA n)
  have hmo n : stepMean (ν n) = (N n : ℝ) / A n := by
    unfold stepMean
    simpa only [ν, po, rowPMF_real _ (ho1 n), rows] using (rows_mean (hN n) (hA n)).2
  have hDbsq n : Db n ^ 2 = variance (pe n) * (N n : ℝ) :=
    Real.sq_sqrt (mul_nonneg (hve n).le (hrN n).le)
  have hDcsq n : Dc n ^ 2 = variance (po n) * (K n : ℝ) :=
    Real.sq_sqrt (mul_nonneg (hvo n).le (Nat.cast_nonneg _))
  have hbmean : Tendsto (fun n => stepMean (μ n) / Db n) atTop (𝓝 0) :=
    (hAN.div_atTop hDbt).congr fun n => by rw [hmb]
  have hbend : Tendsto (fun n => ((A n : ℝ) - (N n : ℝ) * stepMean (μ n)) / Db n)
      atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr
    intro n
    rw [hmb, mul_div_cancel₀ _ (hrN n).ne', sub_self, zero_div]
  have hwmean : Tendsto (fun n => stepMean (ν n) / Dc n) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => (stepMean (ν n) / Dc n) ^ 2) atTop (𝓝 0) := by
      have hkR : Tendsto (fun n => (K n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hKtop
      apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hkR)
      filter_upwards [hKtop.eventually_gt_atTop 0] with n hn
      have hk : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hn
      have hp0 : (0 : ℝ) < (po n : ℝ) := by
        exact_mod_cast parameter_pos (hN n) (hA n) .odd
      have hp1 : (po n : ℝ) < 1 := by exact_mod_cast ho1 n
      rw [div_pow, hDcsq, variance_eq (ho1 n), rowPMF_mean _ (ho1 n)]
      have he : ((po n : ℝ) / (1 - (po n : ℝ))) ^ 2 /
          ((po n : ℝ) / (1 - (po n : ℝ)) ^ 3 * K n) =
          (po n : ℝ) * (1 - (po n : ℝ)) / K n := by
        field_simp [hp0.ne', (sub_pos.mpr hp1).ne', hk.ne']
      rw [he]
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_right hp0.le (by linarith)).trans hp1.le) hk.le
    exact zero_tendsto_of_sq (fun n =>
      div_nonneg (stepMean_nonneg _) (by unfold Dc Dcirc; positivity)) hsq
  have hwend : Tendsto (fun n => (((N n - 1 : ℕ) : ℝ) - (A n : ℝ) * stepMean (ν n)) / Dc n)
      atTop (𝓝 0) := by
    apply ((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop hDct).congr
    intro n
    rw [hmo, mul_div_cancel₀ _ (hrA n).ne', Nat.cast_sub (hN n), Nat.cast_one]
    ring
  have hBV : ∀ᶠ n in atTop, (N n : ℝ) * variance (pe n) / (Db n) ^ 2 ≤ 2 := by
    filter_upwards with n
    rw [hDbsq, mul_comm (N n : ℝ), div_self (mul_pos (hve n) (hrN n)).ne']
    norm_num
  have hWV : ∀ᶠ n in atTop, (A n : ℝ) * variance (po n) / (Dc n) ^ 2 ≤ 2 := by
    filter_upwards [hAK.eventually_le_const (by norm_num : (1 : ℝ) < 2)] with n hn
    rw [hDcsq, mul_comm (A n : ℝ), mul_div_mul_left _ _ (hvo n).ne']
    exact hn
  have hblt := borelZeroDensity_blackLLT m K hKm hm hsqrt hratio
  have hwlt := borelZeroDensity_whiteLLT m K hKm hm hsqrt hratio
  have hbM : (fun n => stepMean (rowPMF (pe n))) = fun n => (A n : ℝ) / N n := funext hmb
  have hwM : (fun n => stepMean (rowPMF (po n))) = fun n => (N n : ℝ) / A n := funext hmo
  have htermB {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :=
    zeroDensity_scalar_terminal pe N A Db he1 hNtop (Eventually.of_forall hDb)
      hbmean hbend hBV (by rw [hbM]; exact hblt) hcellB hε hη
  have htermW {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :=
    zeroDensity_scalar_terminal po A (fun n => N n - 1) Dc ho1 hAtop
      (hDct.eventually_gt_atTop 0) hwmean hwend hWV (by rw [hwM]; exact hwlt) hcellW hε hη
  have hterm {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :=
    jointBridgeLaw_terminalWindow μ ν w N A Db Dc hN hpos hw
      (Eventually.of_forall hA) (Eventually.of_forall hDb) hDct hDbA htermB htermW hε hη
  have hmesh : Tendsto (fun n => (A n : ℝ) / ((N n : ℝ) * Db n)) atTop (𝓝 0) := by
    simpa only [hmb, div_div] using hbmean
  exact jointBridgeLaw_tendsto μ ν w N A Db Dc hN hpos hw hNtop
    (Eventually.of_forall hA) (Eventually.of_forall hDb) hDct hDbA hmesh
    (borelZeroDensity_walk m K hKm hm hsqrt hratio) hblt hwlt
    (fun hε hη => let ⟨δ, hδ, h⟩ := hterm hε hη; ⟨δ, hδ, h.mono fun _ hn => hn.1⟩)
    (fun hε hη => let ⟨δ, hδ, h⟩ := hterm hε hη; ⟨δ, hδ, h.mono fun _ hn => hn.2⟩)

/-- The ordinary black residual path converges to the standard Brownian excursion at printed
`Dcirc`; the recombination scale correction tends to one. -/
theorem tendsto_borelZeroDensityOrdinaryResidual_excursion (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => _root_.BGW.Multitype.TwoType.ordinaryResidualPathLaw
      (rows (m n - K n) (K n + 1)) (m n - K n) (K n + 1)
      (borelCountNormalizer_pos (hKm n)) (Dcirc (m n) (K n))) atTop
      (𝓝 brownianExcursionLaw) := by
  have hbridge := borelZeroDensity_bridge m K hKm hm hsqrt hratio
  have hrho := (tendsto_borelZeroDensity_scaleRatio m K hKm hm hsqrt hratio).1
  have h := (tendsto_ordinaryResidualExcursionLaw
    (fun n => rows (m n - K n) (K n + 1))
    (fun n => m n - K n) (fun n => K n + 1)
    (fun n => Dbullet (m n) (K n)) (fun n => Dcirc (m n) (K n)) 0
    (fun n => Nat.sub_pos_of_lt (hKm n))
    (fun n => twoCoordinateNormalizer_pos_of_countNormalizer_pos _
      (borelCountNormalizer_pos (hKm n))) hbridge hrho).1
  have hzero : ordinaryExcursionLimitLaw 0 = brownianExcursionLaw := by
    unfold ordinaryExcursionLimitLaw
    norm_num
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    have hid : mulPath (T := (1 : ℝ)) (1 : ℝ) = (id : D 1 ℝ → D 1 ℝ) := by
      funext f
      apply BGW.Skorokhod.ext
      intro t
      change (1 : ℝ) * f t = f t
      simp
    rw [hid, Measure.map_id]
  rw [hzero] at h
  apply h.congr'
  filter_upwards [(tendsto_borelZeroDensity_scaleRatio m K hKm hm hsqrt hratio).2.2.2
    |>.eventually_gt_atTop 0] with n hD
  exact ordinaryTree_vervaat_borelZeroDensity m K n (hKm n) hD

/-- The ordinary and shifted [FerayKortchemski2018] root-count laws on the same finite count
cell are asymptotically
indistinguishable in total variation. -/
theorem borelZeroDensity_root_tv (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    let _ (n : ℕ) : MeasurableSpace
      (CountCell .even (m n - K n) (K n + 1)) := ⊤
    Tendsto (fun n => tvDist
      (countPMF (rows (m n - K n) (K n + 1)) .even (m n - K n) (K n + 1)
        (borelCountNormalizer_pos (hKm n))).toMeasure
      (shiftedRootCountLaw (m n) (K n) (hKm n)).toMeasure) atTop (𝓝 0) := by
  let N n := m n - K n
  let A n := K n + 1
  let p n := parameter (N n) (A n) .even
  let w n := rows (N n) (A n)
  let D n := Dbullet (m n) (K n)
  have hN n : 0 < N n := Nat.sub_pos_of_lt (hKm n)
  have hA n : 0 < A n := Nat.succ_pos _
  obtain ⟨hNm, hAm, htotal⟩ := zeroDensity_count_data m K hKm hm hratio
  have hNtop : Tendsto N atTop atTop := tendsto_count_of_ratio one_pos hm hNm
  have hAtop : Tendsto A atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (zeroDensity_K_top m K hm hsqrt)
  have hAN : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 0) := by
    have h := hAm.div hNm one_ne_zero
    rw [zero_div] at h
    apply h.congr'
    filter_upwards with n
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hKm n)).ne'
    exact div_div_div_cancel_right₀ hm0 _ _
  have hpt : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    have h := hAm.div htotal one_ne_zero
    rw [zero_div] at h
    apply h.congr'
    filter_upwards with n
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hKm n)).ne'
    change ((A n : ℝ) / m n) / (((N n : ℝ) + A n) / m n) = (p n : ℝ)
    rw [div_div_div_cancel_right₀ hm0]
    simp only [p, parameter, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_add, NNReal.coe_add]
  have hDt : Tendsto D atTop atTop := zeroDensity_black_scale_top m K hKm hm hsqrt
  have hllt := borelZeroDensity_blackLLT m K hKm hm hsqrt hratio
  have hratioN : Tendsto (fun n => ((N n - 1 : ℕ) : ℝ) / N n) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hNtop))
    simp only [sub_zero] at ht
    apply ht.congr fun n => ?_
    have hn : (N n : ℝ) ≠ 0 := by exact_mod_cast (hN n).ne'
    change 1 - 1 / (N n : ℝ) = ((N n - 1 : ℕ) : ℝ) / N n
    rw [Nat.cast_sub (hN n), Nat.cast_one, sub_div, div_self hn]
  have hfull : Tendsto (fun n => D n * (normalizer (w n .even) (N n) (A n) : ℝ))
      atTop (𝓝 (normalDensity 1 0)) := by
    apply zeroDensity_scaled_black_atom N A D N A hN hA hllt
    · apply (tendsto_const_nhds (x := (1 : ℝ))).congr
      intro n
      exact (div_self (by exact_mod_cast (hN n).ne')).symm
    · apply (tendsto_const_nhds (x := (0 : ℝ))).congr
      intro n
      have hn : (N n : ℝ) ≠ 0 := by exact_mod_cast (hN n).ne'
      rw [mul_div_cancel₀ _ hn, sub_self, zero_div]
  have hres : Tendsto
      (fun n => D n * (normalizer (w n .even) (N n - 1) (A n - 1) : ℝ))
      atTop (𝓝 (normalDensity 1 0)) := by
    apply zeroDensity_scaled_black_atom N A D (fun n => N n - 1) (fun n => A n - 1)
      hN hA hllt hratioN
    have ht := (hAN.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_atTop hDt
    apply ht.congr fun n => ?_
    have hn : (N n : ℝ) ≠ 0 := by exact_mod_cast (hN n).ne'
    rw [Nat.cast_sub (hN n), Nat.cast_sub (hA n), Nat.cast_one]
    ring_nf
    field_simp
    ring
  let C n := ((A n : ℝ) / N n) / ((p n : ℝ) * Real.exp (-2 * (p n : ℝ))) *
    ((normalizer (w n .even) (N n) (A n) : ℝ) /
      (normalizer (w n .even) (N n - 1) (A n - 1) : ℝ))
  have hpeakRatio : Tendsto (fun n => (normalizer (w n .even) (N n) (A n) : ℝ) /
      normalizer (w n .even) (N n - 1) (A n - 1)) atTop (𝓝 1) := by
    have hp0 := (normalDensity_pos one_pos 0).ne'
    have h := hfull.div hres hp0
    rw [div_self hp0] at h
    apply h.congr'
    filter_upwards [hDt.eventually_gt_atTop 0] with n hn
    exact mul_div_mul_left _ _ hn.ne'
  have hfront : Tendsto (fun n => ((A n : ℝ) / N n) /
      ((p n : ℝ) * Real.exp (-2 * (p n : ℝ)))) atTop (𝓝 1) := by
    have he := (hpt.const_mul (-2 : ℝ)).rexp
    simp only [mul_zero, Real.exp_zero] at he
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hAN).div he one_ne_zero
    rw [add_zero, div_one] at h
    apply h.congr
    intro n
    have hn : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hN n
    have ha : (0 : ℝ) < (A n : ℝ) := by exact_mod_cast hA n
    change (1 + (A n : ℝ) / N n) / Real.exp (-2 * (p n : ℝ)) =
      ((A n : ℝ) / N n) / ((p n : ℝ) * Real.exp (-2 * (p n : ℝ)))
    have hp : (p n : ℝ) = (A n : ℝ) / ((N n : ℝ) + A n) := by
      simp only [p, parameter, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, Nat.cast_add]
    rw [hp]
    field_simp [hn.ne', ha.ne', (add_pos hn ha).ne', Real.exp_ne_zero]
  have hC : Tendsto C atTop (𝓝 1) := by simpa only [C, mul_one] using hfront.mul hpeakRatio
  have hbound := (hC.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (2 : ℝ)
  rw [sub_self, mul_zero] at hbound
  refine squeeze_zero' (Eventually.of_forall fun _ => tvDist_nonneg) ?_ hbound
  filter_upwards [hNtop.eventually_gt_atTop 1] with n hn
  exact zeroDensity_root_domination (hKm n) (borelCountNormalizer_pos (hKm n)) hn

/-- Ordinary-to-shifted total-variation transfer for black residual paths at printed `Dcirc`. -/
theorem borelZeroDensityResidual_path_tv (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => tvDist
      (_root_.BGW.Multitype.TwoType.ordinaryResidualPathLaw
        (rows (m n - K n) (K n + 1)) (m n - K n) (K n + 1)
        (borelCountNormalizer_pos (hKm n)) (Dcirc (m n) (K n))).toMeasure
      (shiftedResidualPathLaw (m n) (K n) (hKm n) (Dcirc (m n) (K n))).toMeasure)
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => tvDist_nonneg) ?_
    (borelZeroDensity_root_tv m K hKm hm hsqrt hratio)
  filter_upwards with n
  exact ordinary_shifted_path_tv_le (rows (m n - K n) (K n + 1))
    (m n - K n) (K n + 1) (borelCountNormalizer_pos (hKm n))
    (rootCountNormalizer_pos (hKm n)) (Dcirc (m n) (K n))

/-- The shifted black residual path converges to the standard Brownian excursion at the source's
printed `Dcirc`; no clock or corner assertion is made. -/
theorem tendsto_borelZeroDensityResidual_excursion (m K : ℕ → ℕ)
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt (m n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => shiftedResidualPathLaw (m n) (K n) (hKm n)
      (Dcirc (m n) (K n))) atTop (𝓝 brownianExcursionLaw) := by
  exact tendsto_probabilityMeasure_of_tvDist
    (tendsto_borelZeroDensityOrdinaryResidual_excursion m K hKm hm hsqrt hratio)
    (borelZeroDensityResidual_path_tv m K hKm hm hsqrt hratio)

end BGW.Multitype.TwoType.LongCycleFactorization
