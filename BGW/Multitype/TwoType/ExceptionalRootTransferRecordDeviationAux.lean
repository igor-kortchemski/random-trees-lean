/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordChernoffAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordRenewalAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferLadderMGFAux
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Uniform deviations for record counts and walk maxima

The step Chernoff bound is uniform on the time horizon. For record heights it suffices
to bound the error up to the first prefix that reaches the record threshold, since the
number of records grows by at most one per step.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace BGW.Multitype.TwoType

private noncomputable abbrev nrecords (z : ℕ → ℤ) (k : ℕ) := (weakUpperRecords (walk z) k).card

private theorem maximum_mono_horizon (z : ℕ → ℤ) {j k : ℕ} (hjk : j ≤ k) :
    pathMaximum (walk z) j ≤ pathMaximum (walk z) k := by
  have hmem : pathMaximum (walk z) j ∈ (Finset.range (j + 1)).image (walk z) :=
    Finset.max'_mem _ _
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
  rw [← he]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _
    (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_succ hjk))))

private theorem exists_prefix_with_count (z : ℕ → ℤ) (k r : ℕ) (hr : r ≤ nrecords z k) :
    ∃ j ≤ k, nrecords z j = r := by
  classical
  induction k with
  | zero =>
    have h0 : weakUpperRecords (walk z) 0 = ∅ := by simp [weakUpperRecords]
    exact ⟨0, le_rfl, by simp only [nrecords, h0, Finset.card_empty] at hr ⊢; omega⟩
  | succ k ih =>
    by_cases hk : r ≤ nrecords z k
    · obtain ⟨j, hj, he⟩ := ih hk
      exact ⟨j, hj.trans k.le_succ, he⟩
    · refine ⟨k + 1, le_rfl, ?_⟩
      have hsub : weakUpperRecords (walk z) (k + 1) ⊆
          insert (k + 1) (weakUpperRecords (walk z) k) := by
        intro j hj
        simp only [weakUpperRecords, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        rcases eq_or_lt_of_le hj.1.2 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨⟨hj.1.1, by omega⟩, hj.2⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      change nrecords z (k + 1) ≤ nrecords z k + 1 at hle
      omega

private theorem eventually_const_mul_rpow_le {a b : ℝ} (h : a < b) (K L : ℝ)
    (hL : 0 < L) : ∀ᶠ x : ℝ in atTop, K * x ^ a ≤ L * x ^ b := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop (K / L)] with x hx hK
  have h₁ := (div_le_iff₀ hL).mp hK
  calc
    K * x ^ a ≤ (x ^ (b - a) * L) * x ^ a :=
      mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hx.le _)
    _ = L * x ^ b := by
      rw [mul_comm (x ^ (b - a)) L, mul_assoc, ← Real.rpow_add hx]
      ring_nf

private theorem exponential_absorbs_linear {ρ : ℝ} (hρ : 0 < ρ) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      K * x * Real.exp (-(2 * x ^ ρ)) ≤ Real.exp (-x ^ ρ) / 4 := by
  have hlim : Tendsto (fun x : ℝ => x * Real.exp (-x ^ ρ)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / ρ) 1 one_pos).comp
      (tendsto_rpow_atTop hρ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (x ^ ρ) ^ (1 / ρ) * Real.exp (-1 * x ^ ρ) = _
    rw [← Real.rpow_mul hx.le, neg_one_mul, mul_one_div_cancel hρ.ne', Real.rpow_one]
  have hlimK : Tendsto (fun x : ℝ => K * (x * Real.exp (-x ^ ρ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul K
  have h := hlimK.eventually_lt_const (show 0 < (1 / 4 : ℝ) by norm_num)
  filter_upwards [h] with x hx
  change K * (x * Real.exp (-x ^ ρ)) < 1 / 4 at hx
  have hmul := mul_le_mul_of_nonneg_right hx.le (Real.exp_pos (-x ^ ρ)).le
  rw [← mul_assoc, mul_assoc (K * x), ← Real.exp_add,
    show -x ^ ρ + -x ^ ρ = -(2 * x ^ ρ) by ring] at hmul
  linarith only [hmul]

private theorem record_parameters (ε α CS CL C rS rL : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hα : 0 < α) (hrS : 0 < rS) (hrL : 0 < rL) :
    ∀ᶠ x : ℝ in atTop,
      let ρ := ε / 4
      let H := x ^ (1 / 2 + ε)
      let d := x ^ (1 / 4 + ε)
      let lS := x ^ (-1 / 2 + ε / 2)
      let lL := x ^ (-1 / 4 - ε / 4)
      x ≥ 1 ∧ d ≤ α * H ∧ lS ≤ rS ∧ lL ≤ rL ∧
        CS * lS ^ 2 * (C * x) - lS * (α * H) ≤ -(2 * x ^ ρ) ∧
        CL * lL ^ 2 * (2 * H) - lL * d ≤ -(2 * x ^ ρ) := by
  have hlS : Tendsto (fun x : ℝ => x ^ (-1 / 2 + ε / 2)) atTop (𝓝 0) := by
    convert tendsto_rpow_neg_atTop (show 0 < 1 / 2 - ε / 2 by linarith) using 1
    ring_nf
  have hlL : Tendsto (fun x : ℝ => x ^ (-1 / 4 - ε / 4)) atTop (𝓝 0) := by
    convert tendsto_rpow_neg_atTop (show 0 < 1 / 4 + ε / 4 by linarith) using 1
    ring_nf
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlS.eventually_lt_const hrS,
    hlL.eventually_lt_const hrL,
    eventually_const_mul_rpow_le (show (1 / 4 : ℝ) + ε < 1 / 2 + ε by linarith) 1 α hα,
    eventually_const_mul_rpow_le (show ε < 3 * ε / 2 by linarith) (CS * C) (α / 2) (half_pos hα),
    eventually_const_mul_rpow_le (show ε / 4 < 3 * ε / 2 by linarith) 2 (α / 2) (half_pos hα),
    eventually_const_mul_rpow_le (show ε / 2 < 3 * ε / 4 by linarith) (2 * CL) (1 / 2)
      (by norm_num),
    eventually_const_mul_rpow_le (show ε / 4 < 3 * ε / 4 by linarith) 2 (1 / 2)
      (by norm_num)] with x hx hS hL hd hS₁ hS₂ hL₁ hL₂
  have hx' : 0 < x := zero_lt_one.trans_le hx
  refine ⟨hx, by simpa only [one_mul] using hd, hS.le, hL.le, ?_, ?_⟩
  · have he : (x ^ (-1 / 2 + ε / 2)) ^ 2 * x = x ^ ε := by
      conv_lhs => arg 2; rw [← Real.rpow_one x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx'.le, ← Real.rpow_add hx']
      push_cast
      ring_nf
    have he' : x ^ (-1 / 2 + ε / 2) * x ^ (1 / 2 + ε) = x ^ (3 * ε / 2) := by
      rw [← Real.rpow_add hx']
      ring_nf
    rw [show CS * (x ^ (-1 / 2 + ε / 2)) ^ 2 * (C * x) =
      CS * C * ((x ^ (-1 / 2 + ε / 2)) ^ 2 * x) by ring, he,
      show x ^ (-1 / 2 + ε / 2) * (α * x ^ (1 / 2 + ε)) =
        α * (x ^ (-1 / 2 + ε / 2) * x ^ (1 / 2 + ε)) by ring, he']
    linarith only [hS₁, hS₂]
  · have he : (x ^ (-1 / 4 - ε / 4)) ^ 2 * x ^ (1 / 2 + ε) = x ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx'.le, ← Real.rpow_add hx']
      push_cast
      ring_nf
    have he' : x ^ (-1 / 4 - ε / 4) * x ^ (1 / 4 + ε) = x ^ (3 * ε / 4) := by
      rw [← Real.rpow_add hx']
      ring_nf
    rw [show CL * (x ^ (-1 / 4 - ε / 4)) ^ 2 * (2 * x ^ (1 / 2 + ε)) =
      2 * CL * ((x ^ (-1 / 4 - ε / 4)) ^ 2 * x ^ (1 / 2 + ε)) by ring, he, he']
    linarith only [hL₁, hL₂]

private theorem combine_record_tails (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (c H d e : ℝ) (he : 0 ≤ e) (k : ℕ)
    (hmax : (iidLaw ν).real {z | c * H - d ≤ (pathMaximum (walk z) k : ℝ)} ≤ e / 4)
    (herror : ∀ j, ∀ r ≤ ⌈H⌉₊,
      (iidLaw ν).real {z | nrecords z j = r ∧
        d ≤ |(pathMaximum (walk z) j : ℝ) - c * r|} ≤
        e / (4 * (max (k + 1) (⌈H⌉₊ + 1) : ℕ)))
    (hc : 0 ≤ c) :
    (iidLaw ν).real
      {z | d ≤ |(pathMaximum (walk z) k : ℝ) - c * nrecords z k|} ≤ e ∧
    (iidLaw ν).real {z | H ≤ (nrecords z k : ℝ)} ≤ e := by
  let L := ⌈H⌉₊
  let K : ℕ := max (k + 1) (L + 1)
  let M := fun j => {z : ℕ → ℤ | c * H - d ≤ (pathMaximum (walk z) j : ℝ)}
  let E := fun j r => {z : ℕ → ℤ | nrecords z j = r ∧
    d ≤ |(pathMaximum (walk z) j : ℝ) - c * r|}
  have hK : 0 < (K : ℝ) := by
    exact_mod_cast (Nat.succ_pos k).trans_le (le_max_left _ (L + 1))
  have hmass {J : ℕ} (hJ : J ≤ K) (F : ℕ → Set (ℕ → ℤ))
      (hF : ∀ j < J, (iidLaw ν).real (F j) ≤ e / (4 * K)) :
      (iidLaw ν).real (⋃ j ∈ Finset.range J, F j) ≤ e / 4 := by
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun j hj => hF j (Finset.mem_range.mp hj)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hJ' : (J : ℝ) ≤ K := by exact_mod_cast hJ
    calc
      _ ≤ (K : ℝ) * (e / (4 * K)) :=
        mul_le_mul_of_nonneg_right hJ' (div_nonneg he (by positivity))
      _ = _ := by field_simp
  have hrecSub : {z : ℕ → ℤ | H ≤ (nrecords z k : ℝ)} ⊆
      M k ∪ ⋃ j ∈ Finset.range (k + 1), E j L := by
    intro z hz
    by_cases hm : z ∈ M k
    · exact Or.inl hm
    · right
      have hL : L ≤ nrecords z k := Nat.ceil_le.mpr hz
      obtain ⟨j, hj, hr⟩ := exists_prefix_with_count z k L hL
      have hjM : (pathMaximum (walk z) j : ℝ) ≤ (pathMaximum (walk z) k : ℝ) := by
        exact_mod_cast maximum_mono_horizon z hj
      have hL' : H ≤ (L : ℝ) := Nat.le_ceil H
      have hH' := mul_le_mul_of_nonneg_left hL' hc
      have hmk : (pathMaximum (walk z) k : ℝ) < c * H - d := lt_of_not_ge hm
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), hr,
        le_abs.mpr (Or.inr (by linarith))⟩
  have hrec : (iidLaw ν).real {z | H ≤ (nrecords z k : ℝ)} ≤ e / 2 :=
    (measureReal_mono hrecSub).trans ((measureReal_union_le _ _).trans (by
      have hmass' := hmass (le_max_left (k + 1) (L + 1)) (fun j => E j L)
        (fun j _ => herror j L le_rfl)
      linarith only [hmax, hmass']))
  have herrSub : {z : ℕ → ℤ | d ≤ |(pathMaximum (walk z) k : ℝ) - c * nrecords z k|} ⊆
      {z | H ≤ (nrecords z k : ℝ)} ∪ ⋃ r ∈ Finset.range (L + 1), E k r := by
    intro z hz
    by_cases hr : H ≤ (nrecords z k : ℝ)
    · exact Or.inl hr
    · right
      have hL : (nrecords z k : ℝ) ≤ L := (lt_of_not_ge hr).le.trans (Nat.le_ceil H)
      have hr' : nrecords z k ≤ L := by exact_mod_cast hL
      exact Set.mem_iUnion₂.mpr ⟨nrecords z k, Finset.mem_range.mpr (by omega), rfl, hz⟩
  refine ⟨(measureReal_mono herrSub).trans ((measureReal_union_le _ _).trans ?_), by linarith⟩
  have hmass' := hmass (le_max_right (k + 1) (L + 1)) (E k)
    (fun j hj => herror k j (Nat.lt_succ_iff.mp hj))
  linarith only [hrec, hmass', he]

/-- Uniform triangular maximum/record deviations on every prefix through `A = K+1 = O(m)`.
Reversal of an i.i.d. prefix has the same law. Both MGF hypotheses require integrability, so the
bounds cannot be satisfied vacuously by the zero integral of a nonintegrable function. With
`c_n = σ_n^2/2`, the second event has threshold `c_n*h-d`, where `h=m^(1/2+ε)` and
`d=m^(1/4+ε)`. The theorem is stated for `0 < ε < 1/4`. The centered weak-ladder MGF is the
Łukasiewicz (steps at least `-1`) specialization; source centering and variance arguments are
discharged there, while existence of a weak ladder follows internally for a centered walk. -/
private theorem uniformRecord_max_deviation
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → ℕ → Ω n → ℤ) (σ : ℕ → ℝ) (m A : ℕ → ℕ) (σlimit : ℝ)
    (hm : Tendsto m atTop atTop) (hA : ∃ C : ℕ, ∀ᶠ n in atTop, A n ≤ C * m n)
    (hmeas : ∀ n k, Measurable (X n k))
    (hindep : ∀ n, iIndepFun (X n) (μ n))
    (hident : ∀ n k, IdentDistrib (X n k) (X n 0) (μ n) (μ n))
    (hσ : Tendsto σ atTop (𝓝 σlimit)) (hσlimit : 0 < σlimit)
    (hstepMGF : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ n (lam : ℝ), |lam| ≤ r →
      Integrable (fun ω => Real.exp (lam * (X n 0 ω : ℝ))) (μ n) ∧
      ∫ ω, Real.exp (lam * (X n 0 ω : ℝ)) ∂(μ n) ≤ Real.exp (C * lam ^ 2))
    (hladderMGF : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ n (lam : ℝ), |lam| ≤ r →
      Integrable (fun ω => Real.exp
        (lam * ((firstLadderHeight (X n) ω : ℝ) - σ n ^ 2 / 2))) (μ n) ∧
      ∫ ω, Real.exp (lam * ((firstLadderHeight (X n) ω : ℝ) - σ n ^ 2 / 2)) ∂(μ n) ≤
        Real.exp (C * lam ^ 2))
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ k ≤ A n,
      ((μ n).toOuterMeasure {ω |
        |(pathMaximum (fun j => weakRecordPartialSum (X n) j ω) k : ℝ) -
          σ n ^ 2 / 2 * (weakUpperRecords
            (fun j => weakRecordPartialSum (X n) j ω) k).card| ≥
            (m n : ℝ) ^ (1 / 4 + ε)}).toReal ≤ Real.exp (-(m n : ℝ) ^ ρ) ∧
      ((μ n).toOuterMeasure {ω |
        (pathMaximum (fun j => weakRecordPartialSum (X n) j ω) k : ℝ) ≥
          σ n ^ 2 / 2 * (m n : ℝ) ^ (1 / 2 + ε) -
            (m n : ℝ) ^ (1 / 4 + ε)}).toReal ≤
          (m n : ℝ) * Real.exp (-(m n : ℝ) ^ ρ) ∧
      ((μ n).toOuterMeasure {ω |
        ((weakUpperRecords (fun j => weakRecordPartialSum (X n) j ω) k).card : ℝ) ≥
          (m n : ℝ) ^ (1 / 2 + ε)}).toReal ≤ Real.exp (-(m n : ℝ) ^ ρ) ∧
      ((μ n).toOuterMeasure {ω |
        (pathMaximum (fun j => weakRecordPartialSum (X n) j ω) k : ℝ) ≥
          (m n : ℝ) ^ (1 / 2 + ε)}).toReal ≤ (m n : ℝ) * Real.exp (-(m n : ℝ) ^ ρ) := by
  obtain ⟨C, hCA⟩ := hA
  obtain ⟨CS, rS, hCS, hrS, hstep⟩ := hstepMGF
  obtain ⟨CL, rL, hCL, hrL, hladder⟩ := hladderMGF
  let α := min (σlimit ^ 2 / 16) (1 / 2)
  have hα : 0 < α := by
    apply lt_min <;> positivity
  have hα1 : α ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let ρ := ε / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, hρ, ?_⟩
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hs : ∀ᶠ n in atTop, σlimit / 2 < σ n :=
    hσ.eventually_const_lt (half_lt_self hσlimit)
  have hnum := hmR.eventually (record_parameters ε α CS CL C rS rL hε0 hε4 hα hrS hrL)
  have habsorb := hmR.eventually (exponential_absorbs_linear hρ (6 * ((C : ℝ) + 1)))
  filter_upwards [hCA, hs, hnum, habsorb] with n hCA hs hn habsorb
  let x := (m n : ℝ)
  let H := x ^ (1 / 2 + ε)
  let d := x ^ (1 / 4 + ε)
  let lS := x ^ (-1 / 2 + ε / 2)
  let lL := x ^ (-1 / 4 - ε / 4)
  let c := σ n ^ 2 / 2
  let e := Real.exp (-x ^ ρ)
  let b := Real.exp (-(2 * x ^ ρ))
  have ⟨hx, hd, hlSr, hlLr, hnumS, hnumL⟩ :
      x ≥ 1 ∧ d ≤ α * H ∧ lS ≤ rS ∧ lL ≤ rL ∧
      CS * lS ^ 2 * ((C : ℝ) * x) - lS * (α * H) ≤ -(2 * x ^ ρ) ∧
      CL * lL ^ 2 * (2 * H) - lL * d ≤ -(2 * x ^ ρ) := hn
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hS0 : 0 ≤ lS := Real.rpow_nonneg hx0.le _
  have hL0 : 0 ≤ lL := Real.rpow_nonneg hx0.le _
  have hH1 : 1 ≤ H := Real.one_le_rpow hx (by linarith)
  have hHx : H ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (1 / 2 : ℝ) + ε ≤ 1 by linarith)
  have hL : (⌈H⌉₊ : ℝ) ≤ 2 * H :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hH1)).le.trans (by linarith)
  have hc : 2 * α ≤ c := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ σlimit / 2 by positivity) hs.le 2
    have hm := min_le_left (σlimit ^ 2 / 16) (1 / 2 : ℝ)
    dsimp [c, α]
    nlinarith only [hsq, hm]
  have hct : α * H ≤ c * H - d := by
    linarith only [mul_le_mul_of_nonneg_right hc (zero_le_one.trans hH1), hd]
  have hHt : α * H ≤ H := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hα1 (zero_le_one.trans hH1)
  let V : Ω n → ℕ → ℤ := fun ω j => X n j ω
  have hV : Measurable V := Measurable.of_eval (hmeas n)
  let ν := (μ n).map (X n 0)
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hmeas n 0).aemeasurable).mpr inferInstance
  have hdistr : (μ n).map V = iidLaw ν := by
    rw [(hindep n).map_fun_eq_infinitePi_map (hmeas n)]
    simp only [ν, fun k => (hident n k).map_eq]
  have hstepI : Integrable (fun j : ℤ => Real.exp (lS * (j : ℝ))) ν :=
    (integrable_map_measure (measurable_of_countable
      (fun j : ℤ => Real.exp (lS * (j : ℝ)))).aestronglyMeasurable (hmeas n 0).aemeasurable).mpr
      (hstep n lS (by rwa [abs_of_nonneg hS0])).1
  have hstepM : ∫ j : ℤ, Real.exp (lS * (j : ℝ)) ∂ν ≤ Real.exp (CS * lS ^ 2) := by
    change (∫ j : ℤ, Real.exp (lS * (j : ℝ)) ∂(μ n).map (X n 0)) ≤ _
    rw [integral_map (hmeas n 0).aemeasurable (measurable_of_countable
      (fun j : ℤ => Real.exp (lS * (j : ℝ)))).aestronglyMeasurable]
    exact (hstep n lS (by rwa [abs_of_nonneg hS0])).2
  have hladM (a : ℝ) (ha : a ∈ ({lL, -lL} : Set ℝ)) :
      ∫⁻ z, ENNReal.ofReal (Real.exp
        (a * ((firstLadderHeight (fun j (z : ℕ → ℤ) => z j) z : ℝ) - c))) ∂iidLaw ν ≤
          ENNReal.ofReal (Real.exp (CL * lL ^ 2)) := by
    have hmag : |a| = lL := by
      rcases ha with ha | ha
      · rw [show a = lL from ha, abs_of_nonneg hL0]
      · rw [show a = -lL from ha, abs_neg, abs_of_nonneg hL0]
    have ⟨hi, hm⟩ := hladder n a (by rwa [hmag])
    have hme : Measurable (fun z : ℕ → ℤ => ENNReal.ofReal (Real.exp
        (a * ((firstLadderHeight (fun j (z : ℕ → ℤ) => z j) z : ℝ) - c)))) := by
      exact (measurable_of_countable (fun j : ℤ =>
        ENNReal.ofReal (Real.exp (a * ((j : ℝ) - c))))).comp
          (measurable_firstLadderHeight measurable_pi_apply)
    rw [← hdistr, lintegral_map hme hV]
    change (∫⁻ ω, ENNReal.ofReal (Real.exp
      (a * ((firstLadderHeight (X n) ω : ℝ) - c))) ∂μ n) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal (hm.trans (le_of_eq ?_))
    have heq : a ^ 2 = lL ^ 2 := by rw [← sq_abs a, hmag]
    rw [heq]
  intro k hk
  have hkx : (k : ℝ) ≤ (C : ℝ) * x := by
    dsimp [x]
    exact_mod_cast hk.trans hCA
  change x ≥ 1 at hx
  change CS * lS ^ 2 * ((C : ℝ) * x) - lS * (α * H) ≤ -(2 * x ^ ρ) at hnumS
  change CL * lL ^ 2 * (2 * H) - lL * d ≤ -(2 * x ^ ρ) at hnumL
  change (6 * ((C : ℝ) + 1)) * x * b ≤ e / 4 at habsorb
  have hmax (T : ℝ) (hT : α * H ≤ T) :
      (iidLaw ν).real {z | T ≤ (pathMaximum (walk z) k : ℝ)} ≤ e / 4 := by
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ ((C : ℝ) + 1) * x := by
      push_cast
      linarith only [hkx, hx]
    refine (measure_walkMaximum_le ν lS hS0 T (CS * lS ^ 2) (by positivity)
      k hstepI hstepM).trans ?_
    have hhead : (k : ℝ) * (CS * lS ^ 2) - lS * T ≤ -(2 * x ^ ρ) := by
      have h1 := mul_le_mul_of_nonneg_right hkx (show 0 ≤ CS * lS ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hT hS0
      linarith only [h1, h2, hnumS]
    calc
      _ ≤ (((C : ℝ) + 1) * x) * b :=
        mul_le_mul hk' (Real.exp_le_exp.mpr hhead) (Real.exp_pos _).le (by positivity)
      _ ≤ (6 * ((C : ℝ) + 1)) * x * b := by
        gcongr
        linarith
      _ ≤ e / 4 := habsorb
  have herror (j : ℕ) (r : ℕ) (hr : r ≤ ⌈H⌉₊) :
      (iidLaw ν).real {z | nrecords z j = r ∧ d ≤
        |(pathMaximum (walk z) j : ℝ) - c * r|} ≤
          e / (4 * (max (k + 1) (⌈H⌉₊ + 1) : ℕ)) := by
    have hrR : (r : ℝ) ≤ 2 * H := (by exact_mod_cast hr : (r : ℝ) ≤ ⌈H⌉₊).trans hL
    have hhead : CL * lL ^ 2 * r - lL * d ≤ -(2 * x ^ ρ) :=
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hrR (by positivity)) _).trans hnumL
    have hK : 0 < (max (k + 1) (⌈H⌉₊ + 1) : ℕ) := Nat.succ_pos k |>.trans_le (le_max_left _ _)
    have hK' : ((max (k + 1) (⌈H⌉₊ + 1) : ℕ) : ℝ) ≤ 3 * ((C : ℝ) + 1) * x := by
      rw [Nat.cast_max]
      apply max_le
      · push_cast
        have hP : 0 ≤ (C : ℝ) * x := by positivity
        linarith only [hkx, hx, hP]
      · push_cast
        have hP : 0 ≤ (C : ℝ) * x := by positivity
        linarith only [hL, hHx, hx, hP]
    refine (measure_record_error_le ν c lL d (CL * lL ^ 2) hL0 r j hladM).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhead) (by norm_num)).trans ?_)
    apply (le_div_iff₀ (show 0 < 4 * ((max (k + 1) (⌈H⌉₊ + 1) : ℕ) : ℝ) by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left hK' (show 0 ≤ 2 * b by positivity)
    linarith only [hmul, habsorb]
  have hcomb := combine_record_tails ν c H d e (Real.exp_pos _).le
    k (hmax (c * H - d) hct) herror (by positivity)
  have hw {S : Set (ℕ → ℤ)} (hS : MeasurableSet S) :
      ((μ n).toOuterMeasure (V ⁻¹' S)).toReal = (iidLaw ν).real S := by
    rw [Measure.toOuterMeasure_apply, ← Measure.map_apply hV hS, hdistr, Measure.real]
  have hR (T : ℝ) : MeasurableSet {z : ℕ → ℤ | T ≤ (nrecords z k : ℝ)} :=
    measurableSet_le measurable_const
      ((measurable_of_countable fun j : ℕ => (j : ℝ)).comp (measurable_walkRecords k))
  have hM (T : ℝ) : MeasurableSet {z : ℕ → ℤ | T ≤ (pathMaximum (walk z) k : ℝ)} :=
    measurableSet_le measurable_const
      ((measurable_of_countable fun j : ℤ => (j : ℝ)).comp (measurable_walkMaximum k))
  have hE : MeasurableSet {z : ℕ → ℤ |
      d ≤ |(pathMaximum (walk z) k : ℝ) - c * nrecords z k|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (((measurable_of_countable fun j : ℤ => (j : ℝ)).comp (measurable_walkMaximum k)).sub
        (((measurable_of_countable fun j : ℕ => (j : ℝ)).comp
          (measurable_walkRecords k)).const_mul c)))
  have hex : e / 4 ≤ x * e := by
    have h1 := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-x ^ ρ)).le
    dsimp [e]
    linarith only [h1, Real.exp_pos (-x ^ ρ)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hw hE).le.trans hcomb.1
  · exact (hw (hM (c * H - d))).le.trans ((hmax _ hct).trans hex)
  · exact (hw (hR H)).le.trans hcomb.2
  · exact (hw (hM H)).le.trans ((hmax _ hHt).trans hex)

end BGW.Multitype.TwoType
