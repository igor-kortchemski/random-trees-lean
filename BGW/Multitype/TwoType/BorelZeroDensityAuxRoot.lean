/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.ExceptionalRootTransferShiftedAux
import all BGW.Multitype.TwoType.JointBridgeLimitPrefixAux
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxBridge
import BGW.Multitype.TwoType.BorelOffspringRows
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxEnvelopes
import BGW.Multitype.TwoType.BorelOffspringRowsAuxScalar
import BGW.Multitype.TwoType.BorelZeroDensityAuxScales
import BGW.Multitype.TwoType.FactorizationBrownianRegime
import BGW.Probability.TotalVariation.Bounds

/-! One-sided domination for the root-law comparison at zero density. -/

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open BGW.Probability.TotalVariation

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem zeroDensity_tv_of_domination {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) {C : ℝ}
    (h : ∀ x, (Q x).toReal ≤ C * (P x).toReal) :
    tvDist P.toMeasure Q.toMeasure ≤ 2 * (C - 1) := by
  classical
  have hs (s : Set α) :
      Q.toMeasure.real s ≤ C * P.toMeasure.real s := by
    have hfin (M : PMF α) (x : α) : s.indicator M x ≠ ⊤ := by
      by_cases hx : x ∈ s <;> simp [hx, PMF.apply_ne_top]
    rw [Measure.real, Measure.real, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun x _ => hfin Q x), ENNReal.toReal_sum (fun x _ => hfin P x),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ s
    · simpa only [Set.indicator_of_mem hx] using h x
    · simp [hx]
  have hb (s : Set α) :
      Q.toMeasure.real s - P.toMeasure.real s ≤ C - 1 := by
    have hC : 1 ≤ C := by simpa using hs univ
    have hp : P.toMeasure.real s ≤ 1 := by simp
    linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hC), hs s]
  apply tvDist_le_of_forall_set_prob
  intro s hm
  have hc := hb sᶜ
  rw [measureReal_compl hm, measureReal_compl hm, probReal_univ, probReal_univ] at hc
  exact abs_le.mpr ⟨by linarith [hb s], by linarith⟩

private theorem zeroDensity_root_domination {m K : ℕ} (hKm : K < m)
    (hc : 0 < countNormalizer (rows (m - K) (K + 1)) .even (m - K) (K + 1))
    (hN2 : 1 < m - K) :
    let N := m - K
    let A := K + 1
    let w := rows N A
    let p := parameter N A .even
    let _ : MeasurableSpace (CountCell .even N A) := ⊤
    tvDist (countPMF w .even N A hc).toMeasure (shiftedRootCountLaw m K hKm).toMeasure ≤
      2 * (((A : ℝ) / N) / ((p : ℝ) * Real.exp (-2 * (p : ℝ))) *
        ((normalizer (w .even) N A : ℝ) /
          (normalizer (w .even) (N - 1) (A - 1) : ℝ)) - 1) := by
  dsimp only
  let N := m - K
  let A := K + 1
  let w := rows N A
  let p := parameter N A .even
  let w' := Function.update w .even (degreeShift (w .even))
  let L := (countNormalizer w .even N A : ℝ)
  let R := (_root_.BGW.Multitype.TwoType.rootCountNormalizer w' w .even N A : ℝ)
  have hN : 0 < N := Nat.sub_pos_of_lt hKm
  have hA : 0 < A := Nat.succ_pos _
  have hp : 0 < p := parameter_pos hN hA .even
  have hL : 0 < L := by exact_mod_cast hc
  have hR : 0 < R := by exact_mod_cast rootCountNormalizer_pos hKm
  have ht := tilt_pos hp
  have hRlower : (row p 0 : ℝ) * ((1 : ℝ) / A) *
      normalizer (w .odd) A (N - 1) * normalizer (w .even) (N - 1) (A - 1) ≤ R := by
    change _ ≤ (_root_.BGW.Multitype.TwoType.rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A : ℝ)
    rw [shiftedRootCountNormalizer_eq w N A hN]
    simpa only [Nat.cast_one, degreeShift_succ, show w .even 0 = row p 0 from rfl] using
      (Finset.single_le_sum (f := fun a : ℕ => ((degreeShift (w .even) a : ℝ≥0) : ℝ) *
        ((a : ℝ) / A) * normalizer (w .odd) A (N - 1) * normalizer (w .even) (N - 1) (A - a))
        (fun a _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hA⟩))
  have hLeq : L = (1 : ℝ) / N * normalizer (w .even) N A *
      normalizer (w .odd) A (N - 1) := countNormalizer_even_eq w N A hN
  have hnW : 0 < (normalizer (w .odd) A (N - 1) : ℝ) := by
    by_contra! hh
    rw [le_antisymm hh (by positivity), mul_zero] at hLeq
    exact hL.ne' hLeq
  have hBden : 0 < (normalizer (w .even) (N - 1) (A - 1) : ℝ) := by
    change (0 : ℝ) < (normalizer (row p) (N - 1) (A - 1) : ℝ)
    exact_mod_cast normalizer_row_pos hp _ _ (by omega : 0 < N - 1)
  have hrow0 : (row p 0 : ℝ) = Real.exp (-(p : ℝ)) := by simp [coe_row]
  let C := ((A : ℝ) / N) / ((p : ℝ) * Real.exp (-2 * (p : ℝ))) *
    ((normalizer (w .even) N A : ℝ) / normalizer (w .even) (N - 1) (A - 1))
  have hC : L / (tilt p * R) ≤ C := by
    rw [hLeq]
    have h := mul_le_mul_of_nonneg_left hRlower ht.le
    rw [hrow0] at h
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    let B := (normalizer (w .even) (N - 1) (A - 1) : ℝ)
    let W := (normalizer (w .odd) A (N - 1) : ℝ)
    let E := Real.exp (-2 * (p : ℝ))
    have hE : E = Real.exp (-(p : ℝ)) * Real.exp (-(p : ℝ)) := by
      dsimp [E]
      rw [← Real.exp_add]
      congr 1
      ring
    have hden : (p : ℝ) * E * (1 / (A : ℝ)) * W * B ≤ tilt p * R := by
      convert h using 1
      dsimp only [B, W, tilt]
      rw [hE]
      ring
    have hden0 : 0 < (p : ℝ) * E * (1 / (A : ℝ)) * W * B := by
      exact mul_pos (mul_pos (mul_pos (mul_pos hpR (Real.exp_pos _))
        (one_div_pos.mpr hA')) hnW) hBden
    calc
      _ ≤ (1 / (N : ℝ) * normalizer (w .even) N A * W) /
          ((p : ℝ) * E * (1 / (A : ℝ)) * W * B) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hden
      _ = C := by
        dsimp [C]
        dsimp [E, W, B]
        field_simp [hpR.ne', hN'.ne', hA'.ne', hnW.ne', hBden.ne', Real.exp_ne_zero]

  let _ : MeasurableSpace (CountCell .even N A) := ⊤
  apply zeroDensity_tv_of_domination
  intro t
  change (rootCountPMF w' w .even N A (rootCountNormalizer_pos hKm) t).toReal ≤
    C * (countPMF w .even N A hc t).toReal
  rw [countPMF_apply, rootCountPMF_apply, ENNReal.toReal_div, ENNReal.toReal_div]
  simp only [ENNReal.coe_toReal]
  have hw (d : ℕ) :
      tilt p * ((degreeShift (w .even) d : ℝ≥0) : ℝ) ≤ (w .even d : ℝ) := by
    cases d with
    | zero => simp [degreeShift_zero]
    | succ k =>
      change tilt p * ((degreeShift (row p) (k + 1) : ℝ≥0) : ℝ) ≤ (row p (k + 1) : ℝ)
      rw [degreeShift_succ, row_succ]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity) : 1 ≤ (1 : ℝ) + _))
  have hwt : tilt p * (rootTwoTypeWeight w' w t.1 : ℝ) ≤ (twoTypeWeight w t.1 : ℝ) := by
    have hh := congrArg (fun x : ℝ≥0 => (x : ℝ))
      (rootTwoTypeWeight_mul_rootWeight w' w t.1)
    rw [NNReal.coe_mul, NNReal.coe_mul, t.2.1] at hh
    have hd : 0 < (w .even t.1.tree.rootDegree : ℝ) := by exact_mod_cast row_pos hp _
    have hwd := mul_le_mul_of_nonneg_right (hw t.1.tree.rootDegree)
      (show 0 ≤ (twoTypeWeight w t.1 : ℝ) by positivity)
    change (w .even t.1.tree.rootDegree : ℝ) * (rootTwoTypeWeight w' w t.1 : ℝ) =
      ((degreeShift (w .even) t.1.tree.rootDegree : ℝ≥0) : ℝ) *
        (twoTypeWeight w t.1 : ℝ) at hh
    apply le_of_mul_le_mul_left _ hd
    rw [show (w .even t.1.tree.rootDegree : ℝ) *
      (tilt p * (rootTwoTypeWeight w' w t.1 : ℝ)) =
      tilt p * ((w .even t.1.tree.rootDegree : ℝ) * (rootTwoTypeWeight w' w t.1 : ℝ)) by ring,
      hh, ← mul_assoc]
    exact hwd
  change (rootTwoTypeWeight w' w t.1 : ℝ) / R ≤ C * ((twoTypeWeight w t.1 : ℝ) / L)
  calc
    _ ≤ (twoTypeWeight w t.1 : ℝ) / (tilt p * R) := by
      apply (div_le_div_iff₀ hR (mul_pos ht hR)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hwt hR.le]
    _ = L / (tilt p * R) * ((twoTypeWeight w t.1 : ℝ) / L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

private theorem zeroDensity_scaled_black_atom (N A : ℕ → ℕ) (D : ℕ → ℝ)
    (len site : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) (hA : ∀ n, 0 < A n)
    (hllt : UniformRowNormalizerGaussianLLT
      (fun n => rowPMF (parameter (N n) (A n) .even)) N (fun n => (A n : ℝ) / N n) D)
    (hlen : Tendsto (fun n => (len n : ℝ) / N n) atTop (𝓝 1))
    (hsite : Tendsto (fun n => ((site n : ℝ) - (len n : ℝ) * ((A n : ℝ) / N n)) / D n)
      atTop (𝓝 0)) :
    Tendsto (fun n => D n * (normalizer (rows (N n) (A n) .even) (len n) (site n) : ℝ))
      atTop (𝓝 (normalDensity 1 0)) := by
  have h := JointBridgeLimitPrefixAux.tendsto_scaled_mass
    (z := fun n => (site n : ℤ)) hllt (Eventually.of_forall hN) one_pos
    (by norm_num : (1 : ℝ) < 2) hlen (by simpa only [Int.cast_natCast] using hsite)
  apply h.congr fun n => ?_
  have hp := parameter_lt_one (hN n) (hA n) .even
  simp only [JointBridgeLimitPrefixAux.signedMass, not_lt_of_ge (Int.natCast_nonneg (site n)),
    ite_false, Int.toNat_natCast, stepWeights_row _ hp, rows]

end BGW.Multitype.TwoType.LongCycleFactorization
