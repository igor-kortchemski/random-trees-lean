/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.BorelZeroDensity

/-! Narrow checks for the zero-density [FerayKortchemski2018] regime. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

open BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge
open BGW.ContinuumTrees.BrownianD
open BGW.Skorokhod
open Asymptotics

private def fixtureM (j : ℕ) : ℕ := j + 2

private noncomputable def fixtureK (j : ℕ) : ℕ := ⌊(fixtureM j : ℝ) ^ (3 / 4 : ℝ)⌋₊

private theorem fixtureM_pos (j : ℕ) : 0 < (fixtureM j : ℝ) := by
  unfold fixtureM
  positivity

private theorem fixtureM_top : Tendsto fixtureM atTop atTop := tendsto_add_atTop_nat 2

private theorem fixtureK_lt (j : ℕ) : fixtureK j < fixtureM j := by
  have hm : (1 : ℝ) < (fixtureM j : ℝ) := by
    exact_mod_cast (show 1 < fixtureM j by simp [fixtureM])
  apply (Nat.floor_lt (by positivity)).mpr
  simpa only [Real.rpow_one] using
    Real.rpow_lt_rpow_of_exponent_lt hm (show (3 / 4 : ℝ) < 1 by norm_num)

private theorem fixture_floor :
    Tendsto (fun j => (fixtureK j : ℝ) / (fixtureM j : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 1) :=
  (tendsto_nat_floor_div_atTop (R := ℝ)).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (tendsto_natCast_atTop_atTop.comp fixtureM_top))

private theorem fixture_sqrt_ratio :
    (fun j => (fixtureK j : ℝ) / Real.sqrt (fixtureM j : ℝ)) ~[atTop]
      (fun j => (fixtureM j : ℝ) ^ (1 / 4 : ℝ)) := by
  apply (isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun j => (Real.rpow_pos_of_pos (fixtureM_pos j) _).ne')).mpr
  apply fixture_floor.congr
  intro j
  change (fixtureK j : ℝ) / (fixtureM j : ℝ) ^ (3 / 4 : ℝ) =
    ((fixtureK j : ℝ) / Real.sqrt (fixtureM j : ℝ)) / (fixtureM j : ℝ) ^ (1 / 4 : ℝ)
  rw [div_div, Real.sqrt_eq_rpow, ← Real.rpow_add (fixtureM_pos j)]
  norm_num

private theorem fixture_density_ratio :
    (fun j => (fixtureK j : ℝ) / (fixtureM j : ℝ)) ~[atTop]
      (fun j => (fixtureM j : ℝ) ^ (-(1 / 4) : ℝ)) := by
  apply (isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun j => (Real.rpow_pos_of_pos (fixtureM_pos j) _).ne')).mpr
  apply fixture_floor.congr
  intro j
  change (fixtureK j : ℝ) / (fixtureM j : ℝ) ^ (3 / 4 : ℝ) =
    ((fixtureK j : ℝ) / (fixtureM j : ℝ)) / (fixtureM j : ℝ) ^ (-(1 / 4) : ℝ)
  have he : (fixtureM j : ℝ) * (fixtureM j : ℝ) ^ (-(1 / 4) : ℝ) =
      (fixtureM j : ℝ) ^ (3 / 4 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (fixtureM j : ℝ)]
    rw [← Real.rpow_add (fixtureM_pos j)]
    norm_num
  rw [div_div, he]

private theorem fixture_sqrt_top :
    Tendsto (fun j => (fixtureK j : ℝ) / Real.sqrt (fixtureM j : ℝ)) atTop atTop :=
  fixture_sqrt_ratio.symm.tendsto_atTop
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.comp fixtureM_top))

private theorem fixture_density_zero :
    Tendsto (fun j => (fixtureK j : ℝ) / (fixtureM j : ℝ)) atTop (𝓝 0) :=
  fixture_density_ratio.symm.tendsto_nhds
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.comp fixtureM_top))

private theorem fixtureBlackLLT :
    UniformRowNormalizerGaussianLLT
      (fun j => rowPMF (parameter (fixtureM j - fixtureK j) (fixtureK j + 1) .even))
      (fun j => fixtureM j - fixtureK j)
      (fun j => ((fixtureK j + 1 : ℕ) : ℝ) / ((fixtureM j - fixtureK j : ℕ) : ℝ))
      (fun j => Dbullet (fixtureM j) (fixtureK j)) :=
  borelZeroDensity_blackLLT fixtureM fixtureK fixtureK_lt fixtureM_top
    fixture_sqrt_top fixture_density_zero

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z : ℤ,
      let N := fixtureM j - fixtureK j
      let A := fixtureK j + 1
      let p := parameter N A .even
      |Dbullet (fixtureM j) (fixtureK j) * (if z < 0 then 0 else
          (normalizer (stepWeights (rowPMF p)) N z.toNat : ℝ)) -
        normalDensity 1 (((z : ℝ) - N * ((A : ℝ) / N)) /
          Dbullet (fixtureM j) (fixtureK j))| < ε := by
  filter_upwards [fixtureBlackLLT 1 ε one_pos hε] with j hj
  have hN : 0 < fixtureM j - fixtureK j := Nat.sub_pos_of_lt (fixtureK_lt j)
  have hNr : (0 : ℝ) < ((fixtureM j - fixtureK j : ℕ) : ℝ) := by exact_mod_cast hN
  intro z
  simpa [div_self hNr.ne'] using
    hj (fixtureM j - fixtureK j) (by simp) (by nlinarith) z

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z : ℤ,
      let N := fixtureM j - fixtureK j
      let A := fixtureK j + 1
      let p := parameter N A .even
      let B := Real.sqrt (variance p * (fixtureM j : ℝ))
      |B * (if z < 0 then 0 else
          (normalizer (stepWeights (rowPMF p)) (fixtureM j) z.toNat : ℝ)) -
        normalDensity 1 (((z : ℝ) - (fixtureM j : ℝ) * ((A : ℝ) / N)) / B)| < ε := by
  filter_upwards [borelZeroDensity_blackLengthWindowLLT fixtureM fixtureK fixtureK_lt fixtureM_top
    fixture_sqrt_top fixture_density_zero (u := 1) one_pos le_rfl ε hε] with j hj
  exact hj (fixtureM j) (by simp) le_rfl

private theorem fixtureWhiteLLT :
    UniformRowNormalizerGaussianLLT
      (fun j => rowPMF (parameter (fixtureM j - fixtureK j) (fixtureK j + 1) .odd))
      (fun j => fixtureK j + 1)
      (fun j => ((fixtureM j - fixtureK j : ℕ) : ℝ) / ((fixtureK j + 1 : ℕ) : ℝ))
      (fun j => Dcirc (fixtureM j) (fixtureK j)) :=
  borelZeroDensity_whiteLLT fixtureM fixtureK fixtureK_lt fixtureM_top
    fixture_sqrt_top fixture_density_zero

example {u ε : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j : ℤ,
      |(j : ℝ)| ≤ (fixtureK n : ℝ) ^ (3 / 4 : ℝ) → ∀ z : ℤ,
      let ell : ℤ := ⌊u * (fixtureK n : ℝ)⌋ + j
      let N := fixtureM n - fixtureK n
      let A := fixtureK n + 1
      let D := Dcirc (fixtureM n) (fixtureK n)
      |D * (if 0 < ell ∧ 0 ≤ z then
          (normalizer (stepWeights (rowPMF (parameter N A .odd))) ell.toNat z.toNat : ℝ)
          else 0) - normalDensity u (((z : ℝ) - (ell : ℝ) * ((N : ℝ) / A)) / D)| < ε :=
  borelZeroDensity_whiteWindowLLT fixtureM fixtureK fixtureK_lt fixtureM_top
    fixture_sqrt_top fixture_density_zero hu0 hu1 ε hε

example : Tendsto (fun j => Dcirc (fixtureM j) (fixtureK j) / (fixtureK j : ℝ))
    atTop (𝓝 1) := by
  have hh := borelZeroDensity_Dcirc_equiv fixtureM fixtureK fixtureK_lt fixtureM_top
    fixture_sqrt_top fixture_density_zero
  have hKpos : ∀ᶠ j in atTop, (0 : ℝ) < (fixtureK j : ℝ) := by
    filter_upwards [fixture_sqrt_top.eventually_gt_atTop 0] with j hj
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (Real.sqrt_nonneg _))) hj
  have hD := (isEquivalent_iff_tendsto_one (by
    filter_upwards [hKpos] with j hj
    exact div_ne_zero ((Real.rpow_pos_of_pos (by unfold fixtureM; positivity) _).ne') hj.ne')).mp hh
  have h := hD.mul ((fixture_floor.inv₀ one_ne_zero).pow 2)
  norm_num at h
  apply h.congr'
  filter_upwards [hKpos] with j hj
  have hm : (0 : ℝ) < (fixtureM j : ℝ) := by unfold fixtureM; positivity
  change Dcirc (fixtureM j) (fixtureK j) /
      ((fixtureM j : ℝ) ^ (3 / 2 : ℝ) / fixtureK j) *
      (((fixtureM j : ℝ) ^ (3 / 4 : ℝ)) / (fixtureK j : ℝ)) ^ 2 =
    Dcirc (fixtureM j) (fixtureK j) / fixtureK j
  have hpow : ((fixtureM j : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (fixtureM j : ℝ) ^ (3 / 2 : ℝ) := by
    rw [pow_two, ← Real.rpow_add hm]
    norm_num
  rw [div_pow, hpow]
  field_simp [(Real.rpow_pos_of_pos hm _).ne', hj.ne']

example :
    Tendsto (fun j => ((fixtureM j - fixtureK j : ℕ) : ℝ) * Dbullet (fixtureM j) (fixtureK j) /
      (((fixtureK j + 1 : ℕ) : ℝ) * Dcirc (fixtureM j) (fixtureK j))) atTop (𝓝 0) ∧
    Tendsto (fun j => Real.sqrt (1 + (((fixtureM j - fixtureK j : ℕ) : ℝ) *
      Dbullet (fixtureM j) (fixtureK j) /
      (((fixtureK j + 1 : ℕ) : ℝ) * Dcirc (fixtureM j) (fixtureK j))) ^ 2)) atTop (𝓝 1) :=
  let h := tendsto_borelZeroDensity_scaleRatio fixtureM fixtureK fixtureK_lt fixtureM_top
    fixture_sqrt_top fixture_density_zero
  ⟨h.1, h.2.1⟩

example :
    let _ (j : ℕ) : MeasurableSpace
      (CountCell .even (fixtureM j - fixtureK j) (fixtureK j + 1)) := ⊤
    Tendsto (fun j => tvDist
      (countPMF (rows (fixtureM j - fixtureK j) (fixtureK j + 1)) .even
        (fixtureM j - fixtureK j) (fixtureK j + 1)
        (borelCountNormalizer_pos (fixtureK_lt j))).toMeasure
      (shiftedRootCountLaw (fixtureM j) (fixtureK j) (fixtureK_lt j)).toMeasure) atTop (𝓝 0) :=
  borelZeroDensity_root_tv fixtureM fixtureK fixtureK_lt fixtureM_top
    fixture_sqrt_top fixture_density_zero

example : Tendsto (fun j => tvDist
    (_root_.BGW.Multitype.TwoType.ordinaryResidualPathLaw
      (rows (fixtureM j - fixtureK j) (fixtureK j + 1)) (fixtureM j - fixtureK j) (fixtureK j + 1)
      (borelCountNormalizer_pos (fixtureK_lt j)) (Dcirc (fixtureM j) (fixtureK j))).toMeasure
    (shiftedResidualPathLaw (fixtureM j) (fixtureK j) (fixtureK_lt j)
      (Dcirc (fixtureM j) (fixtureK j))).toMeasure) atTop (𝓝 0) :=
  borelZeroDensityResidual_path_tv fixtureM fixtureK fixtureK_lt fixtureM_top
    fixture_sqrt_top fixture_density_zero

example : Tendsto (fun j => shiftedResidualPathLaw (fixtureM j) (fixtureK j) (fixtureK_lt j)
    (Dcirc (fixtureM j) (fixtureK j))) atTop (𝓝 brownianExcursionLaw) :=
  tendsto_borelZeroDensityResidual_excursion fixtureM fixtureK fixtureK_lt fixtureM_top
    fixture_sqrt_top fixture_density_zero

example (p : ℝ≥0) (hp : p < 1) {ell : ℕ} (hell : 0 < ell) (k : ℕ) :
    normalizer (stepWeights (rowPMF p)) ell k = borelTannerAtom p ell k :=
  rowNormalizer_eq_borelTannerAtom p hp hell k

example (p : ℝ≥0) (hp : p < 1) (k : ℕ) : borelTannerAtom p 1 k = row p k := by
  rw [← rowNormalizer_eq_borelTannerAtom p hp Nat.one_pos]
  classical
  let x : Bridge 1 k := ⟨fun _ => k, by simp⟩
  have hx (y : Bridge 1 k) : y = x := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    simpa [Fin.sum_univ_one] using y.property
  unfold normalizer
  rw [Finset.sum_eq_single x (fun y _ hy => (hy (hx y)).elim) (by simp)]
  simp [weight, x, stepWeights, rowPMF_apply p hp]

example : borelTannerAtom 0 1 0 = 1 := by norm_num [borelTannerAtom]

example : normalizer (stepWeights (rowPMF 0)) 1 0 = 1 := by
  rw [rowNormalizer_eq_borelTannerAtom 0 zero_lt_one Nat.one_pos]
  norm_num [borelTannerAtom]

example (p : ℝ≥0) : borelTannerAtom p 0 0 = 0 := by simp [borelTannerAtom]

end BGW.Multitype.TwoType.LongCycleFactorization
