/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxAssembly

/-!
# Uniform triangular Gaussian local limit theorem

The signed lattice error and its uniform multiplicative-window formulation for a triangular
array of natural-valued step laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

/-- The **signed** triangular-LLT error at row `n`, step count `k` and lattice point `z`: the
probability is centered by the actual row mean, spatially normalized by `√n`, and compared with a
Gaussian of variance `σ²k/n`. -/
noncomputable def triangularLLTError (ν : ℕ → PMF ℕ) (σ : ℝ)
    (n k : ℕ) (z : ℤ) : ℝ :=
  Real.sqrt (n : ℝ) * (sumMeasureZ (ν n) k {z}).toReal -
    normalDensity (σ ^ 2 * (k : ℝ) / (n : ℝ))
      (((z : ℝ) - (k : ℝ) * stepMean (ν n)) / Real.sqrt (n : ℝ))

/-- The uniform lattice Gaussian LLT: for every fixed `0<δ≤T`, the absolute signed error tends to
zero uniformly over all step counts `k∈[δn,Tn]` and all integer points `z`. No endpoint sequence,
endpoint deviation or fixed time is part of this interface. -/
def UniformTriangularGaussianLLT (ν : ℕ → PMF ℕ) (σ : ℝ) : Prop :=
  ∀ {δ T : ℝ}, 0 < δ → δ ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    δ * (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ T * (n : ℝ) → ∀ z : ℤ,
      |triangularLLTError ν σ n k z| < ε


/-- **Triangular Gaussian lattice LLT.** Fixed base weights with positive atoms at zero and one, an
exponential-moment neighborhood and tilts tending to zero imply the signed-error LLT uniformly on
multiplicative windows of step counts and all lattice points. It needs neither an endpoint sequence
nor an endpoint-deviation limit. -/
theorem triangularGaussianLLT (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hμ0 : μ 0 ≠ 0) (hμ1 : μ 1 ≠ 0)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2) :
    UniformTriangularGaussianLLT (movingStepLaw μ θ hθsum) σ := by
  rcases hμexp with ⟨η, hη, hμ⟩
  let ν : ℕ → PMF ℕ := movingStepLaw μ θ hθsum
  have hvlim : Tendsto (fun n => stepCentralVariance (ν n)) atTop (𝓝 (σ ^ 2)) := by
    have h := tendsto_stepCentralVariance_tilted μ hμ0 hη hμ θ hθ hθsum
    rw [hvar] at h
    exact h
  have hDlim : Tendsto (fun n => |stepCentralVariance (ν n) - σ ^ 2|) atTop (𝓝 0) := by
    convert (hvlim.sub_const (σ ^ 2)).norm using 1; simp
  obtain ⟨a0, c, ha0, hc, hlocal0⟩ := exists_local_centeredStepCharFun_bound μ hμ0 hη hμ
    θ hθ hθsum (sq_pos_of_pos hσ) hvlim
  let a : ℝ := min a0 (Real.pi / 2)
  have ha : 0 < a := lt_min ha0 (by positivity)
  have haa0 : a ≤ a0 := min_le_left _ _
  have hapi : a < Real.pi := by
    exact (min_le_right _ _).trans_lt (by nlinarith [Real.pi_pos])
  obtain ⟨r, hr0, hr1, hrfar⟩ := exists_eventual_stepCharFun_radius μ hμ0 hμ1 hη hμ θ hθ
    hθsum ha hapi
  let R : ℝ := max r (1 / 2)
  have hrR : r ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
  have hR1 : R < 1 := max_lt hr1 (by norm_num)
  intro δ T hδ hδT ε hε
  let e : ℝ := 2 * Real.pi * ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  have hExpLim : Tendsto (fun A : ℝ => 4 * Real.exp (-A)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h4 := h.const_mul 4
    simpa only [Function.comp_apply, mul_zero] using h4
  have hExpSmall : ∀ᶠ A : ℝ in atTop, 4 * Real.exp (-A) < e :=
    hExpLim.eventually (gt_mem_nhds he)
  let A0 : ℝ := max 1 (max ((c * δ)⁻¹) ((σ ^ 2 * δ / 2)⁻¹))
  obtain ⟨A, hAmax, hAe⟩ := ((eventually_ge_atTop A0).and hExpSmall).exists
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hAmax
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hcA0 : (c * δ)⁻¹ ≤ A :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hAmax
  have hqA0 : (σ ^ 2 * δ / 2)⁻¹ ≤ A :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hAmax
  have hcA : 1 ≤ (c * δ) * A := by
    calc
      1 = (c * δ) * (c * δ)⁻¹ := (mul_inv_cancel₀ (mul_pos hc hδ).ne').symm
      _ ≤ (c * δ) * A := mul_le_mul_of_nonneg_left hcA0 (mul_pos hc hδ).le
  obtain ⟨C, hC0, hcentral⟩ := eventually_scaled_centered_pow_bound μ hμ0 hη hμ θ hθ
    hθsum (sq_pos_of_pos hσ) hvlim hA0 (hδ.le.trans hδT)
  have hAb : ∀ᶠ n : ℕ in atTop, A ≤ a * Real.sqrt (n : ℝ) := by
    have htop := Tendsto.const_mul_atTop ha
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact htop.eventually (eventually_ge_atTop A)
  have hsqrtInv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hNatInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ +
      |stepCentralVariance (ν n) - σ ^ 2| + (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [add_assoc, zero_add] using hsqrtInv.add (hDlim.add hNatInv)
  have hCentralSmall : ∀ᶠ n : ℕ in atTop,
      2 * A * (C * ((Real.sqrt (n : ℝ))⁻¹ + |stepCentralVariance (ν n) - σ ^ 2| +
        (n : ℝ)⁻¹)) < e := by
    have h := hE.const_mul (2 * A * C)
    have h' : Tendsto (fun n : ℕ => 2 * A * (C * ((Real.sqrt (n : ℝ))⁻¹ +
        |stepCentralVariance (ν n) - σ ^ 2| + (n : ℝ)⁻¹))) atTop (𝓝 0) := by
      convert h using 1
      · funext n
        ring
      · simp
    exact h'.eventually (gt_mem_nhds he)
  have hFarSmall : ∀ᶠ n : ℕ in atTop, 2 * Real.pi * Real.sqrt (n : ℝ) *
      R ^ (Nat.floor (δ * (n : ℝ))) < e := by
    have h := (tendsto_sqrt_nat_mul_pow_floor δ R hδ hR0 hR1).const_mul (2 * Real.pi)
    have h' : Tendsto (fun n : ℕ => 2 * Real.pi * Real.sqrt (n : ℝ) *
        R ^ (Nat.floor (δ * (n : ℝ)))) atTop (𝓝 0) := by
      convert h using 1
      · funext n
        ring
      · simp
    exact h'.eventually (gt_mem_nhds he)
  filter_upwards [hlocal0, hrfar, hcentral, hAb, hCentralSmall, hFarSmall,
    eventually_ge_atTop 1] with n hloc hfar hcen hAn hCsmall hFsmall hn1 k hkδ hkT z
  have hn : 0 < n := hn1
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkpos : 0 < (k : ℝ) := (mul_pos hδ hN).trans_le hkδ
  let q : ℝ := σ ^ 2 * (k : ℝ) / (n : ℝ)
  let Y : ℝ := ((z : ℝ) - (k : ℝ) * stepMean (ν n)) / Real.sqrt n
  have hq : 0 < q := by dsimp [q]; positivity
  have hkδn : δ ≤ (k : ℝ) / (n : ℝ) := (le_div_iff₀ hN).mpr hkδ
  have hqA : 1 ≤ (q / 2) * A := by
    have hq0 : σ ^ 2 * δ / 2 ≤ q / 2 := by
      dsimp [q]
      have hmul := mul_le_mul_of_nonneg_left hkδn (sq_nonneg σ)
      exact div_le_div_of_nonneg_right (by convert hmul using 1; ring) (by norm_num)
    calc
      1 = (σ ^ 2 * δ / 2) * (σ ^ 2 * δ / 2)⁻¹ :=
        (mul_inv_cancel₀ (by positivity : σ ^ 2 * δ / 2 ≠ 0)).symm
      _ ≤ (σ ^ 2 * δ / 2) * A := mul_le_mul_of_nonneg_left hqA0 (by positivity)
      _ ≤ (q / 2) * A := by gcongr
  have hscaled0 := scaled_sumMeasureZ_atom (ν n) hn k z
  have hscaled : ((Real.sqrt (n : ℝ) * (sumMeasureZ (ν n) k {z}).toReal : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in -(Real.sqrt n * Real.pi)..(Real.sqrt n * Real.pi),
          Complex.exp (-Y * t * Complex.I) *
            centeredStepCharFun (ν n) (t / Real.sqrt n) ^ k := by
    convert hscaled0 using 1
    congr 1
    apply intervalIntegral.integral_congr
    intro t _ht
    dsimp [Y]
    push_cast
    ring
  have hbound := abs_scaled_sub_normalDensity_le (ν n) z Y q A a c δ R
    (C * ((Real.sqrt (n : ℝ))⁻¹ + |stepCentralVariance (ν n) - σ ^ 2| + (n : ℝ)⁻¹))
    hn hq hδ hkδ ha hapi hc hR0.le hR1 hA0 hA1 hcA hqA hAn
    (fun u hu => hloc u (hu.trans haa0))
    (fun u hau huπ => (hfar u hau huπ).trans hrR)
    (fun t ht => by
      have hexp : Complex.exp (-q * t ^ 2 / 2) =
          Complex.exp (-((σ ^ 2 : ℝ) : ℂ) * ((k : ℝ) : ℂ) / ((n : ℝ) : ℂ) * t ^ 2 / 2) := by
        dsimp [q]
        congr 1
        push_cast
        ring
      rw [hexp]
      simpa only [ν, movingStepLaw] using hcen k hkT t ht) hscaled
  change |triangularLLTError ν σ n k z| ≤ (2 * Real.pi)⁻¹ *
    (2 * A * (C * ((Real.sqrt (n : ℝ))⁻¹ + |stepCentralVariance (ν n) - σ ^ 2| + (n : ℝ)⁻¹)) +
      4 * Real.exp (-A) + 2 * Real.pi * Real.sqrt n * R ^ k) at hbound
  have hfloor : Nat.floor (δ * (n : ℝ)) ≤ k := by
    have hfloor' : (Nat.floor (δ * (n : ℝ)) : ℝ) ≤ (k : ℝ) :=
      (Nat.floor_le (mul_nonneg hδ.le (Nat.cast_nonneg n))).trans hkδ
    exact_mod_cast hfloor'
  have hRpow : R ^ k ≤ R ^ (Nat.floor (δ * (n : ℝ))) :=
    pow_le_pow_of_le_one hR0.le hR1.le hfloor
  have hF : 2 * Real.pi * Real.sqrt n * R ^ k < e := by
    apply lt_of_le_of_lt _ hFsmall
    exact mul_le_mul_of_nonneg_left hRpow (by positivity)
  apply hbound.trans_lt
  have hsum : 2 * A * (C * ((Real.sqrt (n : ℝ))⁻¹ + |stepCentralVariance (ν n) - σ ^ 2| +
      (n : ℝ)⁻¹)) + 4 * Real.exp (-A) + 2 * Real.pi * Real.sqrt n * R ^ k < 3 * e := by
    linarith
  calc
    (2 * Real.pi)⁻¹ * (2 * A * (C * ((Real.sqrt (n : ℝ))⁻¹ +
        |stepCentralVariance (ν n) - σ ^ 2| + (n : ℝ)⁻¹)) + 4 * Real.exp (-A) +
        2 * Real.pi * Real.sqrt n * R ^ k) < (2 * Real.pi)⁻¹ * (3 * e) :=
      mul_lt_mul_of_pos_left hsum (by positivity)
    _ = ε := by
      dsimp [e]
      field_simp [Real.pi_ne_zero]

end BGW.Probability.BridgeConvergence
