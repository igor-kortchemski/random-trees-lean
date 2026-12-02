/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
import BGW.Analysis.RegularVariation.SlowVariation

/-! A polynomial lower bound for the conditioning mass. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter BGW.Analysis.RegularVariation
open scoped Topology ENNReal BigOperators

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} {L : ℝ → ℝ}

private lemma centered_bridge_window_real (γ : ℝ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ).real
      {y | ∑ i, y i ∈ Set.Ioc (γ * n - 2) (γ * n - 1)} =
      (n : ℝ) * (bienaymeLaw μ).real (sizeEvent n) := by
  have hmap : (Measure.pi fun _ : Fin n => μ).map (centeredCountVector γ) =
      (Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ) := by
    exact Measure.pi_map_pi
      (f := fun _ : Fin n => fun k : ℕ => (k : ℝ) - 1 + γ)
      (fun _ => (measurable_of_countable _).aemeasurable)
  let A : Set (Fin n → ℝ) := {y | ∑ i, y i ∈ Set.Ioc (γ * n - 2) (γ * n - 1)}
  have hpre : centeredCountVector γ ⁻¹' A = BGW.countBridges n := by
    ext ω
    have hsum : (∑ i, centeredCountVector γ ω i) =
        (∑ i, ω i : ℕ) - n + γ * n := by
      simp only [centeredCountVector, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
      ring
    change (∑ i, centeredCountVector γ ω i) ∈ Set.Ioc (γ * n - 2) (γ * n - 1) ↔
      (∑ i, ω i) + 1 = n
    rw [hsum]
    constructor
    · intro h
      have hlo : n < (∑ i, ω i) + 2 := by
        exact_mod_cast (show (n : ℝ) < (∑ i, ω i : ℕ) + 2 by linarith [h.1])
      have hhi : (∑ i, ω i) + 1 ≤ n := by
        exact_mod_cast (show (∑ i, ω i : ℕ) + 1 ≤ (n : ℝ) by linarith [h.2])
      omega
    · intro h
      have heq : (∑ i, ω i : ℕ) + 1 = (n : ℝ) := by exact_mod_cast h
      constructor <;> linarith
  have hA : MeasurableSet A := measurableSet_Ioc.preimage
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
  change (Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ).real A = _
  rw [← hmap, map_measureReal_apply (measurable_of_countable _) hA,
    hpre, measureReal_def, ← natCast_mul_bienaymeLaw_sizeEvent_eq_pi, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, measureReal_def]

omit [IsProbabilityMeasure μ] in
private lemma centered_window_atom_real (γ : ℝ) (n : ℕ) (hx : 0 ≤ γ * ((n : ℝ) - 1)) :
    (centeredIncrementLaw μ γ).real (Set.Ioc (γ * n - 2) (γ * n - 1)) =
      μ.real {⌊γ * ((n : ℝ) - 1)⌋₊} := by
  rw [centeredIncrementLaw, map_measureReal_apply (measurable_of_countable _) measurableSet_Ioc]
  congr 1
  ext k
  let x := γ * ((n : ℝ) - 1)
  change (γ * (n : ℝ) - 2 < (k : ℝ) - 1 + γ ∧
    (k : ℝ) - 1 + γ ≤ γ * n - 1) ↔ k = ⌊x⌋₊
  rw [eq_comm, Nat.floor_eq_iff hx]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma size_mass_polynomial_lower (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-θ - 3) ≤ (bienaymeLaw μ).real (sizeEvent n) := by
  have hγ0 : 0 < γ := by linarith [h.mean_lt_one]
  have hγ1 : γ ≤ 1 := by linarith [h.mean_pos]
  have hN : Tendsto (fun n : ℕ => γ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hγ0
  let k (n : ℕ) := ⌊γ * ((n : ℝ) - 1)⌋₊
  have hkT : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_atTop_add_const_right _ (-γ) hN).congr fun n => by ring)
  have hL := ((SlowVariation.slow_rpow_mul_tendsto_atTop h.measurable
    (fun x hx => h.nonneg x hx.le) h.slowlyVarying (show 0 < (1 : ℝ) by norm_num)).comp
    tendsto_natCast_atTop_atTop).comp hkT
  have hratio := h.window_sum_ratio_linear hγ (γ / 2) (by positivity)
    (1 / 2) (by norm_num)
  filter_upwards [hratio, hN.eventually_ge_atTop 4, hL.eventually_ge_atTop 1,
    hkT.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)] with n hr hn hLn hn1 hn2
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hx : 0 ≤ γ * ((n : ℝ) - 1) := mul_nonneg hγ0.le (by linarith)
  have hkR : (0 : ℝ) < k n := by exact_mod_cast (show 0 < k n by omega)
  have hkn : (k n : ℝ) ≤ n := by
    refine (Nat.floor_le hx).trans ?_
    exact (mul_le_mul_of_nonneg_right hγ1 (by linarith)).trans (by linarith)
  have hLn' : (k n : ℝ) * L (k n) ≥ 1 := by
    simpa only [Function.comp_apply, Real.rpow_one] using hLn
  have hatom : (n : ℝ) ^ (-θ - 2) ≤ μ.real {k n} := by
    rw [h.atom _ hn1]
    refine (Real.rpow_le_rpow_of_nonpos hkR hkn (by linarith [h.one_lt])).trans ?_
    have he : (k n : ℝ) ^ (-θ - 2) = (k n : ℝ)⁻¹ / (k n : ℝ) ^ (1 + θ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_sub hkR]
      congr 1
      ring
    rw [he]
    apply div_le_div_of_nonneg_right ?_ (by positivity)
    rw [inv_le_iff_one_le_mul₀ hkR]
    simpa only [mul_comm] using hLn'
  have hatom0 : 0 < μ.real {k n} := (Real.rpow_pos_of_pos hnR _).trans_le hatom
  have he := hr (γ * (n : ℝ) - 2) (by linarith)
  rw [show γ * (n : ℝ) - 2 + 1 = γ * n - 1 by ring, centered_bridge_window_real,
    centered_window_atom_real _ _ hx, mul_div_mul_left _ _ hnR.ne'] at he
  have hhalf : μ.real {k n} / 2 ≤ (bienaymeLaw μ).real (sizeEvent n) := by
    have hdiv := (abs_le.mp he).1
    have hle : (1 / 2 : ℝ) ≤ (bienaymeLaw μ).real (sizeEvent n) / μ.real {k n} := by
      linarith
    have hh := (le_div_iff₀ hatom0).mp hle
    linarith
  refine le_trans ?_ ((div_le_div_of_nonneg_right hatom (by norm_num)).trans hhalf)
  rw [show -θ - 3 = (-θ - 2) + -1 by ring, Real.rpow_add hnR, Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ hnR).2 (by linarith)) (by positivity)

end BGW.LocallyFinite.NongenericHeight
