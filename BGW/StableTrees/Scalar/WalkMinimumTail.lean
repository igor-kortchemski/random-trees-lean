/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.WalkVector
public import BGW.StableTrees.Attraction.TransformConvergence

import BGW.StableTrees.SurvivalExpansion
import BGW.Analysis.RegularVariation.Potter

/-!
# Lower deviations of the stable random walk

This module proves the uniform step-Laplace estimate and the sub-exponential lower
deviation bound for the free walk used in [Kortchemski2017].
-/

@[expose] public section

namespace BGW.StableTrees.Scalar

open MeasureTheory ProbabilityTheory
open Filter
open scoped Topology ENNReal

/-- For an offspring law in a stable domain with normalizer `a`, the step Laplace transform at
`1 / a m` satisfies `m * (E[exp (-X / a m)] - 1) ≤ K` for every `m ≥ 1`, where `X = ξ - 1`
is the walk step and `ξ` has law `μ`. This is the uniform-in-`m` form of the Laplace expansion
of the step law (Appendix of [Kortchemski2017]) combined with the asymptotics of the
normalization (its Section 2.1). The bound is stated on `1 ≤ m`, the domain where
`StableDomain` gives `a m > 0` (a positive Laplace parameter), although the proof bounds
all `m`; it is the Laplace input of [Kortchemski2017], Proposition 8. -/
theorem exists_natCast_mul_stepLaplace_sub_one_le {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) *
        (Attraction.TransformConvergence.stepLaplace (stepLaw μ) (1 / a m) - 1) ≤ K := by
  have hlim := Survival.tendsto_centeredLaplace_stableDomain h
    (lam := 1) one_pos
  have heq (s : ℝ) : Attraction.LaplaceExpansion.centeredLaplace (stepLaw μ) s =
      Attraction.TransformConvergence.stepLaplace (stepLaw μ) s := by
    rw [Attraction.LaplaceExpansion.centeredLaplace_eq,
      Attraction.mean_stepLaw h.critical]
    simp [Attraction.TransformConvergence.stepLaplace]
  simp_rw [heq] at hlim
  simp only [one_div] at hlim
  obtain ⟨K, hK⟩ := hlim.bddAbove_range
  refine ⟨max K 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun m _ => ?_⟩
  simpa only [one_div] using (hK ⟨m, rfl⟩).trans (le_max_left K 1)

open Attraction.TransformConvergence (stepLaplace)

private theorem stepLaplace_ge_one {μ : PMF ℕ} (hc : IsCritical μ) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ stepLaplace (stepLaw μ) s := by
  have hint := Attraction.integrable_stepLaw hc
  have hmean := Attraction.mean_stepLaw hc
  change (∫ z : ℤ, (z : ℝ) ∂stepLaw μ) = 0 at hmean
  have hlinear : (∫ z : ℤ, 1 + -s * (z : ℝ) ∂stepLaw μ) = 1 := by
    rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, hmean]
    simp
  rw [← hlinear, stepLaplace]
  exact integral_mono (Integrable.add (integrable_const _) (hint.const_mul _))
    (Attraction.LaplaceExpansion.uncenteredLaplace_integrable (Attraction.stepLaw_lt_neg_one μ) hs)
    (fun z => by simpa only [add_comm] using Real.add_one_le_exp (-s * (z : ℝ)))

private theorem firstPassage_cons {n : ℕ} (v : Fin (n + 1) → ℤ) {x : ℝ} (hx : 0 < x) :
    (∃ k ≤ n + 1, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -x) ↔
      ∃ k ≤ n, ((((List.ofFn (fun i : Fin n => v i.succ)).take k).sum : ℤ) : ℝ) ≤
        -(x + (v 0 : ℝ)) := by
  rw [List.ofFn_succ]
  constructor
  · rintro ⟨k, hk, hdrop⟩
    cases k with
    | zero =>
        simp at hdrop
        linarith
    | succ k =>
        simp only [List.take_succ_cons, List.sum_cons, Int.cast_add] at hdrop
        exact ⟨k, by omega, by linarith⟩
  · rintro ⟨k, hk, hdrop⟩
    refine ⟨k + 1, by omega, ?_⟩
    simp only [List.take_succ_cons, List.sum_cons, Int.cast_add]
    linarith

/-- Chernoff bound by first-step decomposition of the first-passage event. -/
private theorem firstPassage_chernoff {μ : PMF ℕ} (hc : IsCritical μ) {s : ℝ} (hs : 0 ≤ s)
    (n : ℕ) (x : ℝ) :
    (walkVecLaw μ n).real {v | ∃ k ≤ n, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -x} ≤
      Real.exp (-s * x) * stepLaplace (stepLaw μ) s ^ n := by
  have hL := stepLaplace_ge_one hc hs
  induction n generalizing x with
  | zero =>
      by_cases hx : x ≤ 0
      · rw [pow_zero, mul_one]
        exact measureReal_le_one.trans (Real.one_le_exp (by
          nlinarith [mul_nonneg hs (neg_nonneg.mpr hx)]))
      · have he : {v : Fin 0 → ℤ | ∃ k ≤ 0,
            ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -x} = ∅ := by
          ext v
          simp [hx]
        rw [he, measureReal_empty, pow_zero, mul_one]
        positivity
  | succ n ih =>
      by_cases hx : x ≤ 0
      · refine measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ hL))
        exact Real.one_le_exp (by nlinarith [mul_nonneg hs (neg_nonneg.mpr hx)])
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℤ) 0
      let E : Set (Fin (n + 1) → ℤ) :=
        {v | ∃ k ≤ n + 1, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -x}
      have hp : MeasurePreserving e (walkVecLaw μ (n + 1))
          ((stepLaw μ).prod (walkVecLaw μ n)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => stepLaw μ) 0
      have hsection (z : ℤ) : Prod.mk z ⁻¹' (e.symm ⁻¹' E) =
          {v : Fin n → ℤ | ∃ k ≤ n,
            ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -(x + (z : ℝ))} := by
        ext v
        change (∃ k ≤ n + 1,
          ((((List.ofFn (e.symm (z, v))).take k).sum : ℤ) : ℝ) ≤ -x) ↔ _
        have he := e.apply_symm_apply (z, v)
        have hz : e.symm (z, v) 0 = z := congrArg Prod.fst he
        have hv : (fun i : Fin n => e.symm (z, v) i.succ) = v := congrArg Prod.snd he
        rw [firstPassage_cons _ (lt_of_not_ge hx), hz, hv]
        rfl
      have hE : walkVecLaw μ (n + 1) E =
          ∫⁻ z, walkVecLaw μ n {v | ∃ k ≤ n,
            ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -(x + (z : ℝ))} ∂stepLaw μ := by
        rw [← hp.symm.map_eq, Measure.map_apply e.symm.measurable
          (Set.to_countable E).measurableSet, Measure.prod_apply]
        · simp only [hsection]
        · exact (Set.to_countable _).measurableSet
      change (walkVecLaw μ (n + 1)).real E ≤ _
      have hLn : 0 ≤ stepLaplace (stepLaw μ) s := zero_le_one.trans hL
      rw [measureReal_def, ← ENNReal.toReal_ofReal
        (show 0 ≤ Real.exp (-s * x) * stepLaplace (stepLaw μ) s ^ (n + 1) by positivity)]
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2
      rw [hE]
      have hfun (z : ℤ) :
          ENNReal.ofReal (Real.exp (-s * (x + (z : ℝ))) * stepLaplace (stepLaw μ) s ^ n) =
            ENNReal.ofReal (Real.exp (-s * x) * stepLaplace (stepLaw μ) s ^ n) *
              ENNReal.ofReal (Real.exp (-s * (z : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-s * x) *
          stepLaplace (stepLaw μ) s ^ n), mul_add, Real.exp_add]
        congr 1
        ring
      calc
        _ ≤ ∫⁻ z : ℤ, ENNReal.ofReal (Real.exp (-s * (x + (z : ℝ))) *
            stepLaplace (stepLaw μ) s ^ n) ∂stepLaw μ := by
          apply lintegral_mono
          intro z
          dsimp only
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (ih _)
        _ = _ := by
          simp_rw [hfun]
          rw [lintegral_const_mul _ (measurable_of_countable _),
            ← ofReal_integral_eq_lintegral_ofReal
              (Attraction.LaplaceExpansion.uncenteredLaplace_integrable
                (Attraction.stepLaw_lt_neg_one μ) hs)
              (Eventually.of_forall fun _ => Real.exp_nonneg _)]
          change _ * ENNReal.ofReal (stepLaplace (stepLaw μ) s) = _
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-s * x) *
            stepLaplace (stepLaw μ) s ^ n), pow_succ, mul_assoc]

private theorem sum_ge_neg_length (w : List ℤ) (hw : ∀ z ∈ w, (-1 : ℤ) ≤ z) :
    -(w.length : ℤ) ≤ w.sum := by
  induction w with
  | nil => simp
  | cons z w ih =>
      have hz := hw z List.mem_cons_self
      have ht := ih fun y hy => hw y (List.mem_cons_of_mem _ hy)
      simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      omega

private theorem walkMinimum_real_eq_zero {μ : PMF ℕ} {n : ℕ} {x : ℝ} (hx : (n : ℝ) < x) :
    (walkVecLaw μ n).real
      {v | ∃ k ≤ n, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -x} = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  suffices he : ∀ᵐ v ∂walkVecLaw μ n,
      ¬ ∃ k ≤ n, ((((List.ofFn v).take k).sum : ℤ) : ℝ) ≤ -x by
    simpa only [not_not] using ae_iff.mp he
  have hs : ∀ᵐ z : ℤ ∂stepLaw μ, (-1 : ℤ) ≤ z := by
    rw [ae_iff]
    simpa only [not_le] using Attraction.stepLaw_lt_neg_one μ
  have hv : ∀ᵐ v ∂walkVecLaw μ n, ∀ i : Fin n, (-1 : ℤ) ≤ v i := by
    rw [ae_all_iff]
    intro i
    have hp := measurePreserving_eval (μ := fun _ : Fin n => stepLaw μ) i
    exact hp.quasiMeasurePreserving.ae hs
  filter_upwards [hv] with v hv
  rintro ⟨k, hk, hdrop⟩
  have hsum := sum_ge_neg_length ((List.ofFn v).take k) fun z hz => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hz)
    exact hv i
  rw [List.length_take, List.length_ofFn, Nat.min_eq_left hk] at hsum
  have hsumR : -(k : ℝ) ≤ ((((List.ofFn v).take k).sum : ℤ) : ℝ) := by exact_mod_cast hsum
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
  linarith

/-- [Kortchemski2017], Proposition 8. For `0 < δ < α / (α - 1)` there are
`C₁, C₂ > 0` such that for every `n ≥ 1` and `u ≥ 0` the free walk satisfies
`P(min_{0 ≤ k ≤ n} W_k ≤ -u a_n) ≤ C₁ exp (-C₂ u^δ)`. No lattice hypothesis. -/
theorem exists_walkMinimum_tail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (u : ℝ), 1 ≤ n → 0 ≤ u →
      (walkVecLaw μ n).real
          {ω | ∃ k ≤ n, ((((List.ofFn ω).take k).sum : ℤ) : ℝ) ≤ -(u * a n)} ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  have hα : 0 < α := lt_trans zero_lt_one h.alpha_mem.1
  have hrate : (1 - 1 / α) * δ < 1 := by
    have hd := (lt_div_iff₀ (sub_pos.mpr h.alpha_mem.1)).mp hδα
    calc
      (1 - 1 / α) * δ = δ * (α - 1) / α := by field_simp
      _ < 1 := (div_lt_iff₀ hα).2 (by simpa only [one_mul] using hd)
  have hgap : 1 - 1 / δ < 1 / α := by
    have hg := (lt_div_iff₀ hδ).2 hrate
    linarith
  let ρ := (1 / α + max 0 (1 - 1 / δ)) / 2
  have hmax : max 0 (1 - 1 / δ) < 1 / α := max_lt (one_div_pos.mpr hα) hgap
  have hρpos : 0 < ρ := by dsimp [ρ]; linarith [le_max_left 0 (1 - 1 / δ)]
  have hρlt : ρ < 1 / α := by dsimp [ρ]; linarith
  have hρgap : 1 - 1 / δ < ρ := by dsimp [ρ]; linarith [le_max_right 0 (1 - 1 / δ)]
  have hpow : (1 - ρ) * δ < 1 := by
    have hp : 1 - ρ < 1 / δ := by linarith
    exact (lt_div_iff₀ hδ).mp hp
  obtain ⟨C, hC, hpot⟩ := (regularlyVaryingSeq h).exists_potter_global h.monotone h.pos
    (one_div_pos.mpr hα).le (sub_pos.mpr hρlt)
  have hpotter (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
      ((n : ℝ) / m) ^ ρ * a m ≤ C * a n := by
    simpa only [sub_sub_cancel] using (hpot m n hm hmn).2
  obtain ⟨K, hK, hLaplace⟩ := exists_natCast_mul_stepLaplace_sub_one_le h
  have ha1 := h.pos 1 le_rfl
  let D := (C / a 1) ^ δ
  let B := (1 + D) ^ ρ * C
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let β := 1 + δ * ρ - δ
  have hβ : 0 < β := by dsimp [β]; nlinarith only [hpow]
  let U := max 1 (((K + 1) * B) ^ β⁻¹)
  have hU : 1 ≤ U := le_max_left _ _
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  refine ⟨Real.exp (U ^ δ), 1, Real.exp_pos _, one_pos, fun n u hn hu => ?_⟩
  by_cases huU : u ≤ U
  · refine measureReal_le_one.trans ?_
    rw [neg_one_mul, ← Real.exp_add, ← Real.exp_zero]
    have hmon := Real.rpow_le_rpow hu huU hδ.le
    exact Real.exp_le_exp.mpr (by linarith)
  rw [not_le] at huU
  have hu1 : 1 ≤ u := hU.trans huU.le
  have hupos := hUpos.trans huU
  by_cases hcut : (n : ℝ) < u * a n
  · rw [walkMinimum_real_eq_zero hcut]
    positivity
  rw [not_lt] at hcut
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hnR
  let y := u ^ δ
  have hy : 0 < y := Real.rpow_pos_of_pos hupos _
  have hy1 : 1 ≤ y := Real.one_le_rpow hu1 hδ.le
  have hyD : y ≤ D * (n : ℝ) := by
    have hp := hpotter 1 n le_rfl hn
    simp only [Nat.cast_one, div_one] at hp
    have huBound : u ≤ (C / a 1) * (n : ℝ) ^ (1 - ρ) := by
      rw [Real.rpow_sub hnpos, Real.rpow_one, div_mul_div_comm,
        le_div_iff₀ (mul_pos ha1 (Real.rpow_pos_of_pos hnpos _))]
      calc
        u * (a 1 * (n : ℝ) ^ ρ) = u * ((n : ℝ) ^ ρ * a 1) := by ring
        _ ≤ u * (C * a n) := mul_le_mul_of_nonneg_left hp hu
        _ = C * (u * a n) := by ring
        _ ≤ C * n := mul_le_mul_of_nonneg_left hcut hC.le
    calc
      y ≤ ((C / a 1) * (n : ℝ) ^ (1 - ρ)) ^ δ := Real.rpow_le_rpow hu huBound hδ.le
      _ = D * (n : ℝ) ^ ((1 - ρ) * δ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hnpos.le]
      _ ≤ D * (n : ℝ) := by
        gcongr
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hpow.le
  -- Choose the scale at which the Laplace cost is of order at most `u ^ δ`.
  let m := ⌈(n : ℝ) / y⌉₊
  have hm : 1 ≤ m := Nat.one_le_ceil_iff.mpr (div_pos hnpos hy)
  have hmn : m ≤ n := Nat.ceil_le.mpr (div_le_self hnpos.le hy1)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ham := h.pos m hm
  have hupper : (n : ℝ) / m ≤ y := by
    have hc := Nat.le_ceil ((n : ℝ) / y)
    rw [div_le_iff₀ hy] at hc
    exact (div_le_iff₀ hmR).mpr (by simpa only [mul_comm y] using hc)
  have hlower : y / (1 + D) ≤ (n : ℝ) / m := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / y by positivity)).le
    have hDdiv : 1 ≤ D * ((n : ℝ) / y) := by
      rwa [← mul_div_assoc, le_div_iff₀ hy, one_mul]
    apply (le_div_iff₀ hmR).2
    calc
      y / (1 + D) * (m : ℝ) ≤ y / (1 + D) * ((1 + D) * ((n : ℝ) / y)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [m] at hceil ⊢
        rw [add_mul, one_mul]
        linarith
      _ = n := by field_simp
  have hgrowth : (K + 1) * B ≤ u ^ β := by
    have hroot : ((K + 1) * B) ^ β⁻¹ ≤ u := (le_max_right _ _).trans huU.le
    exact (Real.rpow_inv_le_iff_of_pos (by positivity) hu hβ).mp hroot
  have htilt : (K + 1) * y ≤ (1 / a m) * (u * a n) := by
    have hrpow := Real.rpow_le_rpow (show 0 ≤ y / (1 + D) by positivity) hlower hρpos.le
    rw [Real.div_rpow hy.le (by positivity)] at hrpow
    have hratio : y ^ ρ / B ≤ a n / a m := by
      calc
        y ^ ρ / B = (y ^ ρ / (1 + D) ^ ρ) / C := by rw [div_div]
        _ ≤ ((n : ℝ) / m) ^ ρ / C := div_le_div_of_nonneg_right hrpow hC.le
        _ ≤ a n / a m := by
          rw [div_le_div_iff₀ hC ham, mul_comm (a n)]
          exact hpotter m n hm hmn
    have hpower : u * y ^ ρ = y * u ^ β := by
      calc
        u * y ^ ρ = u ^ (1 : ℝ) * u ^ (δ * ρ) := by
          rw [Real.rpow_one, Real.rpow_mul hu]
        _ = u ^ (1 + δ * ρ) := (Real.rpow_add hupos _ _).symm
        _ = u ^ (δ + β) := by congr 1; dsimp [β]; ring
        _ = y * u ^ β := Real.rpow_add hupos _ _
    calc
      (K + 1) * y ≤ u * (y ^ ρ / B) := by
        rw [← mul_div_assoc, le_div_iff₀ hB, hpower]
        nlinarith only [mul_le_mul_of_nonneg_left hgrowth hy.le]
      _ ≤ u * (a n / a m) := mul_le_mul_of_nonneg_left hratio hu
      _ = (1 / a m) * (u * a n) := by ring
  let s := 1 / a m
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hL : stepLaplace (stepLaw μ) s ≤ Real.exp (K / m) := by
    have hb : stepLaplace (stepLaw μ) s - 1 ≤ K / m :=
      (le_div_iff₀ hmR).2 (by simpa only [s, mul_comm] using hLaplace m hm)
    exact (by linarith : stepLaplace (stepLaw μ) s ≤ K / m + 1).trans
      (Real.add_one_le_exp _)
  have hLpos := zero_le_one.trans (stepLaplace_ge_one h.critical hs)
  calc
    _ ≤ Real.exp (-s * (u * a n)) * stepLaplace (stepLaw μ) s ^ n :=
      firstPassage_chernoff h.critical hs n _
    _ ≤ Real.exp (-s * (u * a n)) * Real.exp (K / m) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLpos hL _) (Real.exp_nonneg _)
    _ = Real.exp (-s * (u * a n) + K * ((n : ℝ) / m)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by
      change (K + 1) * y ≤ s * (u * a n) at htilt
      nlinarith only [htilt, mul_le_mul_of_nonneg_left hupper hK.le])
    _ ≤ Real.exp (U ^ δ) * Real.exp (-1 * u ^ δ) := by
      rw [neg_one_mul]
      exact le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp (by positivity))

end BGW.StableTrees.Scalar
