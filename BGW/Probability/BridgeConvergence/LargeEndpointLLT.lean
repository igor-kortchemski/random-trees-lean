/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.Complex.AlgebraicSingularity
public import BGW.Probability.BridgeConvergence.LargeEndpointLLTAux
public import BGW.Probability.BridgeConvergence.SmallEndpointLLT

import all BGW.Probability.BridgeConvergence.LargeEndpointLLTAuxFourier
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Large-endpoint Gaussian local limit theorem

This module defines scale-generic and large-endpoint lattice errors. Under an algebraic
singularity at the radius, it proves the tilt moment asymptotics, the characteristic-function
bounds on the central band and on fixed arcs away from zero, the all-integer Gaussian lattice
approximation at the scale `x n / √(α n)`, and transport of a uniform tilted Gaussian
approximation back to the original step law. The exponential tilt factor applies to every
attainable integer endpoint. Totalized real divisions and series retain their values on
degenerate rows; eventual hypotheses in the asymptotic interface make those rows irrelevant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex BGW.Probability.RandomWalk

/-- The complex probability generating function of a natural-valued PMF, totalized to zero when
its series is not summable. Full-disc agreement with an analytic algebraic singularity forces
summability throughout the disc: an interior nonsummable annulus would otherwise make `G` vanish
there, contrary to analyticity and the nonzero PGF near zero. -/
noncomputable def complexStepPGF (μ : PMF ℕ) (w : ℂ) : ℂ :=
  ∑' j : ℕ, ((μ j).toReal : ℂ) * w ^ j

/-- Relative distance from a tilt `b n` to the candidate radius `ρ`. Eventual `0 < b n < ρ` makes
this positive. At `ρ = 0`, totalized division gives `largeEndpointDelta 0 b n = 1`. -/
noncomputable def largeEndpointDelta (ρ : ℝ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - b n / ρ

/-- The large-endpoint Gaussian scale `x n / √(α * n)`. At `n = 0` or `α ≤ 0`, totalized real
square roots and division make the norm zero; the asymptotic hypotheses make it positive
eventually. -/
noncomputable def largeEndpointNorm (α : ℝ) (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  (x n : ℝ) / Real.sqrt (α * (n : ℝ))

/-- Signed lattice error with an arbitrary real scale `B`. All integer offsets are included. At a
zero scale, totalized division gives the value `-normalDensity 1 0`. -/
noncomputable def endpointLLTError (ν : ℕ → PMF ℕ) (B : ℕ → ℝ) (x : ℕ → ℕ)
    (n : ℕ) (z : ℤ) : ℝ :=
  B n * (sumMeasureZ (ν n) n {(x n : ℤ) + z}).toReal - normalDensity 1 ((z : ℝ) / B n)

/-- Eventual Gaussian lattice approximation at an arbitrary real scale, with one threshold for
each tolerance and uniformity over every integer offset. -/
def UniformGaussianLLT (ν : ℕ → PMF ℕ) (B : ℕ → ℝ) (x : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ, |endpointLLTError ν B x n z| < ε

/-- The scale-generic lattice error specialized to `B n = x n / √(α n)`. -/
noncomputable def largeEndpointLLTError (ν : ℕ → PMF ℕ) (α : ℝ) (x : ℕ → ℕ)
    (n : ℕ) (z : ℤ) : ℝ :=
  endpointLLTError ν (largeEndpointNorm α x) x n z

/-- The scale-generic all-integer Gaussian approximation specialized to the large-endpoint norm. -/
def UniformLargeEndpointGaussianLLT (ν : ℕ → PMF ℕ) (α : ℝ) (x : ℕ → ℕ) : Prop :=
  UniformGaussianLLT ν (largeEndpointNorm α x) x

private theorem summable_complexStepPGF_terms_of_norm_le (μ : PMF ℕ) {w : ℂ} {r : ℝ}
    (hwr : ‖w‖ ≤ r) (hr : Summable (fun j : ℕ => (μ j).toReal * r ^ j)) :
    Summable (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) := by
  apply hr.of_norm_bounded
  intro j
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwr j)
    ENNReal.toReal_nonneg

private theorem summable_realStepPGF_terms_of_le (μ : PMF ℕ) {q r : ℝ}
    (hqr : q ≤ r) (hq : 0 ≤ q)
    (hr : Summable (fun j : ℕ => (μ j).toReal * r ^ j)) :
    Summable (fun j : ℕ => (μ j).toReal * q ^ j) := by
  apply hr.of_nonneg_of_le (fun j => by positivity)
  intro j
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqr j) ENNReal.toReal_nonneg

section LargeEndpointSupplier

variable (μ : PMF ℕ) (G : ℂ → ℂ) (ρ c α : ℝ) (b : ℕ → ℝ)
  (hc : 0 < c) (hα : 0 < α)
  (hθ : ∀ n, Summable (fun k : ℕ =>
    Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)) (x : ℕ → ℕ)

include hc hα

/-- The candidate radius is the actual convergence radius. Inside, the PGF terms have sum `G w`;
at every positive real `r > ρ`, the nonnegative coefficient series is nonsummable. -/
theorem complexStepPGF_radius
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w) :
    (∀ w : ℂ, ‖w‖ < ρ → HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w)) ∧
      ∀ r : ℝ, ρ < r → ¬ Summable (fun j : ℕ => (μ j).toReal * r ^ j) := by
  have hρ : 0 < ρ := hΔ.1
  have hreal : Tendsto (fun z : ℝ => (z : ℂ)) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝[{z : ℂ | 0 < z.re}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0)]
      with z hz
    simpa using hz
  have hnonzero : ∀ᶠ z : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      G ((ρ : ℂ) - (z : ℂ)) ≠ 0 := by
    have he : ∀ᶠ z : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
        ‖((fun z : ℂ => G ((ρ : ℂ) - z)) - fun z : ℂ => (c : ℂ) * z ^ (-(α : ℂ)))
          (z : ℂ)‖ ≤ 1 / 2 * ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ :=
      hreal (Asymptotics.isLittleO_iff.mp hG.isLittleO (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [he,
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0)] with z hz hzpos
    have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzpos.ne'
    have hp : (c : ℂ) * (z : ℂ) ^ (-(α : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
        (Complex.cpow_ne_zero_iff.mpr (Or.inl hz0))
    intro hzero
    change ‖G ((ρ : ℂ) - (z : ℂ)) - (c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ ≤
      1 / 2 * ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ at hz
    rw [hzero, zero_sub, norm_neg] at hz
    have hp0 : 0 < ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ := norm_pos_iff.mpr hp
    linarith
  constructor
  · intro w hw
    by_cases hs : Summable (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j)
    · rw [hPGF w hw]
      exact hs.hasSum
    · exfalso
      have hzero : ∀ᶠ z : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
          G ((ρ : ℂ) - (z : ℂ)) = 0 := by
        have hδ : (0 : ℝ) < (ρ - ‖w‖) / 2 := by linarith
        filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0),
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with z hzpos hzsmall
        change 0 < z at hzpos
        change z < (ρ - ‖w‖) / 2 at hzsmall
        have hq : ‖w‖ ≤ ρ - z := by linarith
        have hqρ : ρ - z < ρ := by linarith
        have hnot : ¬ Summable (fun j : ℕ => ((μ j).toReal : ℂ) * (ρ - z : ℝ) ^ j) := by
          intro hs'
          have hsreal : Summable (fun j : ℕ => (μ j).toReal * (ρ - z) ^ j) :=
            Complex.summable_ofReal.mp (by simpa using hs')
          exact hs (summable_complexStepPGF_terms_of_norm_le μ hq hsreal)
        rw [show (ρ : ℂ) - (z : ℂ) = ((ρ - z : ℝ) : ℂ) by push_cast; rfl]
        rw [hPGF ((ρ - z : ℝ) : ℂ) (by
          rw [Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg w).trans hq)]
          exact hqρ), complexStepPGF, tsum_eq_zero_of_not_summable hnot]
      obtain ⟨z, hz0, hzG⟩ := (hnonzero.and hzero).exists
      exact hz0 hzG
  · intro r hρr hr
    obtain ⟨D, hD⟩ := hG.isBigO_symm.bound
    have hDR : ∀ᶠ z : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
        ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ ≤
      D * ‖G ((ρ : ℂ) - (z : ℂ))‖ := hreal hD
    have hmodel : Tendsto
        (fun z : ℝ => ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖)
        (𝓝[Set.Ioi (0 : ℝ)] 0) atTop := by
      have ht := (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hα)).const_mul_atTop hc
      apply ht.congr'
      filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0)]
        with z hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
        Complex.norm_cpow_eq_rpow_re_of_pos hz]
      rfl
    let S : ℝ := ∑' j : ℕ, (μ j).toReal * r ^ j
    have hbound : ∀ᶠ z : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
        ‖G ((ρ : ℂ) - (z : ℂ))‖ ≤ S := by
      filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hρr)),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with z hzpos hzr' hzρ'
      change 0 < z at hzpos
      change z < r - ρ at hzr'
      change z < ρ at hzρ'
      have hq : 0 < ρ - z := by linarith
      have hqr : ρ - z < r := by linarith
      have hsum := summable_realStepPGF_terms_of_le μ hqr.le hq.le hr
      have hsumC : Summable (fun j : ℕ => ((μ j).toReal : ℂ) * (ρ - z : ℝ) ^ j) := by
        simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using Complex.summable_ofReal.mpr hsum
      rw [show (ρ : ℂ) - (z : ℂ) = ((ρ - z : ℝ) : ℂ) by push_cast; rfl]
      rw [hPGF ((ρ - z : ℝ) : ℂ) (by
        rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
        linarith), complexStepPGF]
      calc
        ‖∑' j : ℕ, ((μ j).toReal : ℂ) * (ρ - z : ℝ) ^ j‖ ≤
            ∑' j : ℕ, ‖((μ j).toReal : ℂ) * (ρ - z : ℝ) ^ j‖ :=
          norm_tsum_le_tsum_norm hsumC.norm
        _ = ∑' j : ℕ, (μ j).toReal * (ρ - z) ^ j := by
          apply tsum_congr
          intro j
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
            norm_pow, Real.norm_of_nonneg hq.le]
        _ ≤ S := hsum.tsum_le_tsum (fun j =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hqr.le j)
            ENNReal.toReal_nonneg) hr
    have hev : ∀ᶠ z : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
        0 < z ∧ ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ ≤
          D * ‖G ((ρ : ℂ) - (z : ℂ))‖ ∧
          |D| * S + S < ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ ∧
            ‖G ((ρ : ℂ) - (z : ℂ))‖ ≤ S := by
      filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0),
        hDR, hmodel.eventually (eventually_gt_atTop (|D| * S + S)), hbound]
        with z hzpos hzD hzM hzB
      exact ⟨hzpos, hzD, hzM, hzB⟩
    obtain ⟨z, hzpos, hzD, hzM, hzB⟩ := hev.exists
    have hS : 0 ≤ S := by
      apply tsum_nonneg
      intro j
      exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hρ.le.trans hρr.le) j)
    have hgt : |D| * S + S < ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ := hzM
    have hle : ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ ≤ |D| * S := by
      calc
        ‖(c : ℂ) * (z : ℂ) ^ (-(α : ℂ))‖ ≤ D * ‖G ((ρ : ℂ) - (z : ℂ))‖ := hzD
        _ ≤ |D| * ‖G ((ρ : ℂ) - (z : ℂ))‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _)
        _ ≤ |D| * S := mul_le_mul_of_nonneg_left hzB (abs_nonneg D)
    linarith


omit hc hα b in
private theorem isEquivalent_re_ofReal {ι : Type*} {l : Filter ι}
    {u : ι → ℂ} {v : ι → ℝ}
    (h : u ~[l] fun x => (v x : ℂ)) : (fun x => (u x).re) ~[l] v := by
  unfold Asymptotics.IsEquivalent at h ⊢
  rw [Asymptotics.isLittleO_iff] at h ⊢
  intro ε hε
  filter_upwards [h hε] with x hx
  change |(u x).re - v x| ≤ ε * |v x|
  calc
    |(u x).re - v x| ≤ ‖u x - (v x : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (u x - (v x : ℂ))
    _ ≤ ε * ‖(v x : ℂ)‖ := hx
    _ = ε * |v x| := by rw [Complex.norm_real, Real.norm_eq_abs]

omit hc hα b in
private theorem largeEndpoint_iteratedDeriv_re_asymptotic (G : ℂ → ℂ)
    {ρ c α : ℝ} (hα : 0 < α)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α) (p : ℕ) :
    (fun z : ℝ => (iteratedDeriv p G ((ρ : ℂ) - (z : ℂ))).re) ~[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun z : ℝ => c * (ascPochhammer ℝ p).eval α * z ^ (-α - (p : ℝ))) := by
  have hD := algebraicSingularity_iteratedDeriv_real G ρ c α hΔ hG hα p
  apply isEquivalent_re_ofReal
  apply hD.congr_right
  filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0)]
    with z hz
  have he : -(α : ℂ) - (p : ℂ) = ((-α - (p : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Complex.ofReal_mul, Complex.ofReal_mul, he, ← Complex.ofReal_cpow hz.le]

omit hc hα b in
private theorem largeEndpointFallingMoment_asymptotic (μ : PMF ℕ) (G : ℂ → ℂ)
    (ρ c α : ℝ)
    (hc : 0 < c) (hα : 0 < α) (b : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal)) (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) (p : ℕ) :
    (fun n => (∑' j : ℕ, (j.descFactorial p : ℝ) * (μ j).toReal * b n ^ j) /
      tiltMass μ (Real.log (b n))) ~[atTop]
      (fun n => (ascPochhammer ℝ p).eval α * (largeEndpointDelta ρ b n) ^ (-(p : ℤ))) := by
  have hρ : 0 < ρ := hΔ.1
  have hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w) :=
    (complexStepPGF_radius μ G ρ c α hc hα hΔ hG hPGF).1
  have hm : Tendsto (fun n => stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n))
      atTop atTop := hx.congr' (hmatch.mono fun n hn => hn.symm)
  have hbLim : Tendsto b atTop (𝓝[Set.Iio ρ] ρ) :=
    tendsto_tilt_toRadius_of_tendsto_mean_atTop μ G hρ hF b hθ hb hm
  have hbLim' : Tendsto b atTop (𝓝 ρ) := hbLim.mono_right nhdsWithin_le_nhds
  let z : ℕ → ℝ := fun n => ρ - b n
  have hz : Tendsto z atTop (𝓝[Set.Ioi (0 : ℝ)] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun n => ρ - b n) atTop (𝓝 (ρ - ρ)) := tendsto_const_nhds.sub hbLim'
      simpa using ht
    · exact hb.mono fun n hn => sub_pos.mpr hn.2
  have hD := (largeEndpoint_iteratedDeriv_re_asymptotic G hα hΔ hG p).comp_tendsto hz
  have h0 := (largeEndpoint_iteratedDeriv_re_asymptotic G hα hΔ hG 0).comp_tendsto hz
  have h0' : (fun n => (G ((ρ : ℂ) - (z n : ℂ))).re) ~[atTop]
      (fun n => c * z n ^ (-α)) := by
    simpa [Function.comp_def] using h0
  have hpos : 0 < (ascPochhammer ℝ p).eval α := ascPochhammer_pos p α hα
  have hdiv := hD.div h0'
  have hmodel : (fun n => (c * (ascPochhammer ℝ p).eval α * z n ^ (-α - (p : ℝ))) /
      (c * z n ^ (-α))) =ᶠ[atTop]
      (fun n => (ascPochhammer ℝ p).eval α * z n ^ (-(p : ℝ))) := by
    filter_upwards [hb] with n hn
    have hzn : 0 < z n := sub_pos.mpr hn.2
    have hpow : z n ^ (-α - (p : ℝ)) / z n ^ (-α) = z n ^ (-(p : ℝ)) := by
      rw [← Real.rpow_sub hzn]
      congr 1
      ring
    calc
      _ = (ascPochhammer ℝ p).eval α * (z n ^ (-α - (p : ℝ)) / z n ^ (-α)) := by
        field_simp [hc.ne', (Real.rpow_pos_of_pos hzn (-α)).ne']
      _ = _ := by rw [hpow]
  have hdiv' := hdiv.congr_right hmodel
  have hbPow : (fun n => b n ^ p) ~[atTop] (fun _ => ρ ^ p) :=
    Asymptotics.isEquivalent_const_iff_tendsto (pow_ne_zero p hρ.ne') |>.mpr (hbLim'.pow p)
  have hscaled := hdiv'.mul hbPow
  have hR : (fun n => (∑' j : ℕ, (j.descFactorial p : ℝ) * (μ j).toReal * b n ^ j) /
      tiltMass μ (Real.log (b n))) =ᶠ[atTop]
      (fun n => (((b n : ℂ) ^ p * iteratedDeriv p G ((ρ : ℂ) - (z n : ℂ))).re) /
        (G ((ρ : ℂ) - (z n : ℂ))).re) := by
    filter_upwards [hb] with n hn
    have hbn : 0 < b n := hn.1
    have hbr : b n < ρ := hn.2
    have hbz : (b n : ℂ) = (ρ : ℂ) - (z n : ℂ) := by
      dsimp [z]
      push_cast
      ring
    have hnorm : ‖(b n : ℂ)‖ < ρ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hbn.le]
      exact hbr
    have hnum := (hasSum_descFactorial_real_of_hasSum_ball
      (fun j => (μ j).toReal) G hρ hF hbn hbr p).tsum_eq
    have hmass : tiltMass μ (Real.log (b n)) = (G (b n : ℂ)).re := by
      rw [tiltMass_eq_tsum_natPower μ hbn]
      simpa [← Complex.ofReal_pow] using (Complex.hasSum_re (hF (b n : ℂ) hnorm)).tsum_eq
    rw [hbz] at hnum hmass ⊢
    rw [hnum, hmass]
  have hleft : (((fun y : ℝ => (iteratedDeriv p G ((ρ : ℂ) - (y : ℂ))).re) ∘ z /
      (fun n => (G ((ρ : ℂ) - (z n : ℂ))).re)) * fun n => b n ^ p) =ᶠ[atTop]
      (fun n => (((b n : ℂ) ^ p * iteratedDeriv p G ((ρ : ℂ) - (z n : ℂ))).re) /
        (G ((ρ : ℂ) - (z n : ℂ))).re) := by
    filter_upwards with n
    have hbz : (b n : ℂ) = (ρ : ℂ) - (z n : ℂ) := by
      dsimp [z]
      push_cast
      ring
    simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]
    rw [← hbz]
    simp [← Complex.ofReal_pow, Complex.mul_re]
    ring
  have htarget : (fun n => (ascPochhammer ℝ p).eval α * z n ^ (-(p : ℝ)) * ρ ^ p) =ᶠ[atTop]
      (fun n => (ascPochhammer ℝ p).eval α * (largeEndpointDelta ρ b n) ^ (-(p : ℤ))) := by
    filter_upwards [hb] with n hn
    have hzn : 0 < z n := sub_pos.mpr hn.2
    have hδeq : largeEndpointDelta ρ b n = z n / ρ := by
      dsimp [largeEndpointDelta, z]
      field_simp [hρ.ne']
    rw [hδeq, Real.rpow_neg_natCast]
    have hpow2 : (z n / ρ) ^ (-(p : ℤ)) = ρ ^ p * (z n ^ p)⁻¹ := by
      rw [zpow_neg, div_zpow]
      simp only [zpow_natCast, div_eq_mul_inv, mul_inv_rev, inv_inv]
    rw [hpow2, zpow_neg]
    simp only [zpow_natCast]
    ring
  have hfinal := (hscaled.congr_left hleft).congr_right htarget
  exact hfinal.congr_left hR.symm

/-- The relative distance to the radius is asymptotic to `α * n / x n` under exact mean matching.
This supplies the common scale conversion for all tilt moment statements. -/
theorem largeEndpointDelta_asymptotic
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    largeEndpointDelta ρ b ~[atTop]
      (fun n => α * (n : ℝ) / (x n : ℝ)) := by
  have hmean := largeEndpointFallingMoment_asymptotic μ G ρ c α hc hα b hθ x
    hΔ hG hPGF hb hmatch hx 1
  have hmean_eq : (fun n => stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) =ᶠ[atTop]
      (fun n => (∑' j : ℕ, (j.descFactorial 1 : ℝ) * (μ j).toReal * b n ^ j) /
        tiltMass μ (Real.log (b n))) := by
    filter_upwards [hb] with n hn
    change stepMean (tiltedStepLaw μ (Real.log (b n)) (hθ n)) = _
    rw [stepMean_tilt_eq_natPower μ hn.1]
    congr 2
    funext j
    simp
    funext j
    rw [exp_log_mul_natCast hn.1]
    ring
  have hδ := hmean.congr_left hmean_eq.symm
  have hδm := hδ.congr_left hmatch
  have hαrefl : (fun _ : ℕ => α) ~[atTop] (fun _ => α) := Asymptotics.IsEquivalent.refl
  have hscale := hαrefl.mul hδm.symm.inv
  have hleft : (fun _ : ℕ => α) * (fun n =>
      (ascPochhammer ℝ 1).eval α * (largeEndpointDelta ρ b n) ^ (-(1 : ℤ)))⁻¹ =ᶠ[atTop]
      largeEndpointDelta ρ b := by
    filter_upwards [hb] with n hn
    have hδpos : 0 < largeEndpointDelta ρ b n := by
      dsimp [largeEndpointDelta]
      have hr : 0 < ρ := hΔ.1
      exact sub_pos.mpr ((div_lt_iff₀ hr).mpr (by simpa using hn.2))
    simp only [Pi.mul_apply, Pi.inv_apply, ascPochhammer_one, Polynomial.eval_X,
      zpow_neg, zpow_one]
    field_simp [hα.ne', hδpos.ne']
  refine (hscale.congr_left hleft).congr_right ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    intro hzero
    rw [hzero] at hn
    simp at hn
  have hx0 : (x n : ℝ) ≠ 0 := by
    intro hzero
    rw [hzero] at hn
    simp at hn
  simp only [Pi.mul_apply, Pi.inv_apply]
  field_simp [hn0, hx0]


omit hc hα b in
private theorem stepRawMoment_tilt_eq_stirling_falling (μ : PMF ℕ) (G : ℂ → ℂ) {ρ b : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (hbρ : b < ρ)
    (hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w))
    (hθ : Summable (fun k : ℕ => Real.exp (Real.log b * (k : ℝ)) * (μ k).toReal)) (p : ℕ) :
    stepRawMoment (tiltedStepLaw μ (Real.log b) hθ) p =
      ∑ k ∈ Finset.range (p + 1), (Nat.stirlingSecond p k : ℝ) *
        ((∑' j : ℕ, (j.descFactorial k : ℝ) * (μ j).toReal * b ^ j) /
          tiltMass μ (Real.log b)) := by
  have hdesc (k : ℕ) := hasSum_descFactorial_real_of_hasSum_ball
    (fun j => (μ j).toReal) G hρ hF hb hbρ k
  have hnum : (∑' j : ℕ, (j : ℝ) ^ p * (μ j).toReal * b ^ j) =
      ∑ k ∈ Finset.range (p + 1), (Nat.stirlingSecond p k : ℝ) *
        (∑' j : ℕ, (j.descFactorial k : ℝ) * (μ j).toReal * b ^ j) := by
    calc
      (∑' j : ℕ, (j : ℝ) ^ p * (μ j).toReal * b ^ j) =
          ∑' j : ℕ, ∑ k ∈ Finset.range (p + 1), (Nat.stirlingSecond p k : ℝ) *
            ((j.descFactorial k : ℝ) * (μ j).toReal * b ^ j) := by
        apply tsum_congr
        intro j
        rw [← Nat.cast_pow, Nat.pow_eq_sum_stirlingSecond_mul_descFactorial, Nat.cast_sum]
        simp_rw [Nat.cast_mul]
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        rw [Summable.tsum_finsetSum (fun k hk =>
          (hdesc k).summable.mul_left (Nat.stirlingSecond p k : ℝ))]
        apply Finset.sum_congr rfl
        intro k hk
        rw [tsum_mul_left]
  have hnum' : (∑' j : ℕ, (j : ℝ) ^ p * b ^ j * (μ j).toReal) =
      ∑ k ∈ Finset.range (p + 1), (Nat.stirlingSecond p k : ℝ) *
        (∑' j : ℕ, (j.descFactorial k : ℝ) * (μ j).toReal * b ^ j) := by
    convert hnum using 1
    apply tsum_congr
    intro j
    ring
  rw [stepRawMoment_tiltedStepLaw]
  simp_rw [exp_log_mul_natCast hb]
  rw [hnum', tiltMass_eq_tsum_natPower μ hb, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← tsum_mul_left, tsum_mul_left, mul_div_assoc]

/-- Every raw tilt moment is asymptotic to the ascending Pochhammer coefficient times the
corresponding negative power of the relative radius distance. Order zero gives `1 ~ 1`. -/
theorem largeEndpointRawMoment_asymptotic
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) (p : ℕ) :
    (fun n => stepRawMoment (movingStepLaw μ (fun n => Real.log (b n)) hθ n) p) ~[atTop]
      (fun n => (ascPochhammer ℝ p).eval α * (largeEndpointDelta ρ b n) ^ (-(p : ℤ))) := by
  have hρ : 0 < ρ := hΔ.1
  have hF : ∀ w : ℂ, ‖w‖ < ρ →
      HasSum (fun j : ℕ => ((μ j).toReal : ℂ) * w ^ j) (G w) :=
    (complexStepPGF_radius μ G ρ c α hc hα hΔ hG hPGF).1
  have hδasymp := largeEndpointDelta_asymptotic μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hb hmatch hx
  have hinv : Tendsto (fun n => ((x n : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 0) :=
    hx.inv_tendsto_atTop
  have hmodel : Tendsto (fun n : ℕ => α * (n : ℝ) / (x n : ℝ)) atTop (𝓝 0) := by
    have hm0 := (tendsto_const_nhds (x := α)).mul hinv
    simpa only [Pi.mul_apply, Pi.inv_apply, mul_zero, div_eq_mul_inv, mul_inv_rev,
      inv_inv, mul_assoc] using hm0
  have hδzero : Tendsto (largeEndpointDelta ρ b) atTop (𝓝 0) :=
    hδasymp.symm.tendsto_nhds hmodel
  let D : ℕ → ℝ := largeEndpointDelta ρ b
  let R : ℕ → ℕ → ℝ := fun k n =>
    (∑' j : ℕ, (j.descFactorial k : ℝ) * (μ j).toReal * b n ^ j) /
      tiltMass μ (Real.log (b n))
  let A : ℕ → ℝ := fun k => (ascPochhammer ℝ k).eval α
  let T : ℕ → ℝ := fun n => A p * D n ^ (-(p : ℤ))
  have hmain : R p ~[atTop] T := largeEndpointFallingMoment_asymptotic μ G ρ c α hc hα b hθ x
    hΔ hG hPGF hb hmatch hx p
  have hAll : (∑ k ∈ Finset.range p,
    (fun n => (Nat.stirlingSecond p k : ℝ) * R k n)) =o[atTop]
      T := by
    apply Asymptotics.IsLittleO.sum
    intro k hk
    have hkp : k < p := Finset.mem_range.mp hk
    have hRk0 := largeEndpointFallingMoment_asymptotic μ G ρ c α hc hα b hθ x
      hΔ hG hPGF hb hmatch hx k
    have hS : (fun _ : ℕ => (Nat.stirlingSecond p k : ℝ)) ~[atTop]
        (fun _ => (Nat.stirlingSecond p k : ℝ)) := Asymptotics.IsEquivalent.refl
    have hRk : (fun n => (Nat.stirlingSecond p k : ℝ) * R k n) ~[atTop]
        (fun n => (Nat.stirlingSecond p k : ℝ)) *
          (fun n => A k * D n ^ (-(k : ℤ))) := hS.mul hRk0
    refine hRk.trans_isLittleO ?_
    have hdk : 0 < p - k := Nat.sub_pos_of_lt hkp
    have hone : (fun y : ℝ => y) =o[𝓝 0] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff _).2 tendsto_id
    have hpow : (fun y : ℝ => y ^ (p - k)) =o[𝓝 0] fun _ => (1 : ℝ) := by
      simpa using hone.pow hdk
    let U : ℕ → ℝ := fun n => D n ^ (-(p : ℤ))
    have hmul := (hpow.comp_tendsto hδzero).mul_isBigO (Asymptotics.isBigO_refl U atTop)
    have hmul' : (fun n => D n ^ (p - k) * D n ^ (-(p : ℤ))) =o[atTop] U := by
      simpa [D, U, Function.comp_def] using hmul
    have hscaled := hmul'.const_mul_left ((Nat.stirlingSecond p k : ℝ) * A k)
    have hmodelU : ((fun n => (Nat.stirlingSecond p k : ℝ)) *
        (fun n => A k * D n ^ (-(k : ℤ)))) =o[atTop] U := by
      apply hscaled.congr' _ (Filter.EventuallyEq.refl _ _)
      filter_upwards [hb] with n hn
      have hDpos : 0 < D n := by
        dsimp [D, largeEndpointDelta]
        exact sub_pos.mpr ((div_lt_iff₀ hρ).mpr (by simpa using hn.2))
      simp only [Pi.mul_apply]
      show (Nat.stirlingSecond p k : ℝ) * A k * (D n ^ (p - k) * D n ^ (-(p : ℤ))) =
        (Nat.stirlingSecond p k : ℝ) * (A k * D n ^ (-(k : ℤ)))
      calc
        _ = (Nat.stirlingSecond p k : ℝ) * A k * D n ^ (-(k : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ hDpos.ne']
          congr 2
          omega
        _ = _ := by ring
    have hpos : A p ≠ 0 := (ascPochhammer_pos p α hα).ne'
    exact (Asymptotics.isLittleO_const_mul_right_iff hpos).mpr hmodelU
  have hlittle : (fun n => ∑ k ∈ Finset.range p,
    (Nat.stirlingSecond p k : ℝ) * R k n) =o[atTop]
      T := by
    apply hAll.congr' _ (Filter.EventuallyEq.refl _ _)
    filter_upwards with n
    simp
  have hsum := hmain.add_isLittleO hlittle
  apply hsum.congr_left
  filter_upwards [hb] with n hn
  symm
  change stepRawMoment (tiltedStepLaw μ (Real.log (b n)) (hθ n)) p = _
  rw [stepRawMoment_tilt_eq_stirling_falling μ G hρ hn.1 hn.2 hF (hθ n) p]
  simp only [Finset.sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, one_mul]
  dsimp [R, A, T]
  exact add_comm _ _


omit hc hα b in
private theorem ascPochhammer_two_eval_eq (α : ℝ) :
    (ascPochhammer ℝ 2).eval α = α * (α + 1) := by
  rw [ascPochhammer_succ_eval]
  simp

omit hc hα b in
private theorem ascPochhammer_three_eval_eq (α : ℝ) :
    (ascPochhammer ℝ 3).eval α = α * (α + 1) * (α + 2) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
  simp

/-- The tilt variance is asymptotic to `α / δ_n²`. Subtracting the squared mean leaves the
leading coefficient `α(α + 1) - α² = α`; in particular the variance is positive eventually. -/
theorem largeEndpointVariance_asymptotic
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    (fun n => stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) ~[atTop]
      (fun n => α * (largeEndpointDelta ρ b n) ^ (-2 : ℤ)) := by
  have h2 := largeEndpointRawMoment_asymptotic μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hb hmatch hx 2
  have h1 := largeEndpointRawMoment_asymptotic μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hb hmatch hx 1
  have hmean := h1.congr_left (Filter.Eventually.of_forall fun n => stepRawMoment_one _)
  let D : ℕ → ℝ := fun n => largeEndpointDelta ρ b n ^ (-2 : ℤ)
  have hmModel : ((fun n => (ascPochhammer ℝ 1).eval α *
      largeEndpointDelta ρ b n ^ (-(1 : ℤ))) ^ 2) =ᶠ[atTop]
      (fun n => (ascPochhammer ℝ 1).eval α ^ 2 * D n) := by
    filter_upwards with n
    simp only [D, Pi.pow_apply, ascPochhammer_one, Polynomial.eval_X, mul_pow]
    congr 1
    rw [← zpow_natCast, ← zpow_mul]
    norm_num
  have h2ne : (ascPochhammer ℝ 2).eval α ≠ 0 := by
    rw [ascPochhammer_two_eval_eq]
    positivity
  have h1ne : (ascPochhammer ℝ 1).eval α ^ 2 ≠ 0 := by
    simp only [ascPochhammer_one, Polynomial.eval_X]
    positivity
  have he2 : (fun n => stepRawMoment (movingStepLaw μ (fun n => Real.log (b n)) hθ n) 2 -
      (ascPochhammer ℝ 2).eval α * D n) =o[atTop] D := by
    exact (Asymptotics.isLittleO_const_mul_right_iff h2ne).mp h2.isLittleO
  have hmPow := (hmean.pow 2).congr_right hmModel
  have hem : ((fun n => stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) ^ 2 -
      fun n => (ascPochhammer ℝ 1).eval α ^ 2 * D n) =o[atTop] D := by
    exact (Asymptotics.isLittleO_const_mul_right_iff h1ne).mp hmPow.isLittleO
  show (fun n => stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n) -
    α * D n) =o[atTop] (fun n => α * D n)
  apply (Asymptotics.isLittleO_const_mul_right_iff hα.ne').mpr
  apply (he2.sub hem).congr' _ (Filter.EventuallyEq.refl _ _)
  filter_upwards with n
  simp only [D, Pi.sub_apply, Pi.pow_apply]
  unfold stepVariance
  rw [← stepRawMoment_two, ← stepRawMoment_one, ascPochhammer_two_eval_eq]
  simp only [ascPochhammer_one, Polynomial.eval_X, zpow_neg]
  ring

/-- The tilt standard deviation is asymptotic to `√α / δ_n`, equivalently to the large-endpoint
scale divided by `√n`. -/
theorem largeEndpointSigma_asymptotic
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    (fun n => Real.sqrt (stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n))) ~[atTop]
      (fun n => Real.sqrt α / largeEndpointDelta ρ b n) := by
  have hvar := largeEndpointVariance_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  let D : ℕ → ℝ := largeEndpointDelta ρ b
  have hnonneg : 0 ≤ fun n => α * D n ^ (-2 : ℤ) := by
    intro n
    change 0 ≤ α * D n ^ (-2 : ℤ)
    rw [show D n ^ (-2 : ℤ) = (D n ^ 2)⁻¹ by norm_num [zpow_neg, zpow_natCast]]
    positivity
  have hs0 := Asymptotics.IsEquivalent.rpow hnonneg hvar (r := 1 / (2 : ℝ))
  have hs : (fun n => Real.sqrt (stepVariance (movingStepLaw μ
      (fun n => Real.log (b n)) hθ n))) ~[atTop]
      (fun n => Real.sqrt (α * D n ^ (-2 : ℤ))) := by
    apply (hs0.congr_left ?_).congr_right
    · filter_upwards with n
      exact (Real.sqrt_eq_rpow _).symm
    · filter_upwards with n
      exact (Real.sqrt_eq_rpow _).symm
  apply hs.congr_right
  filter_upwards [hb] with n hn
  have hDpos : 0 < D n := by
    dsimp [D, largeEndpointDelta]
    exact sub_pos.mpr ((div_lt_iff₀ hΔ.1).mpr (by simpa using hn.2))
  rw [Real.sqrt_eq_rpow, zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
    Real.mul_rpow hα.le (by positivity)]
  rw [← Real.sqrt_eq_rpow]
  have hinv : (D n ^ 2)⁻¹ = D n ^ (-2 : ℝ) := by
    rw [Real.rpow_neg_ofNat]
    norm_num [zpow_neg, zpow_natCast]
  rw [hinv, ← Real.rpow_mul hDpos.le]
  norm_num [Real.rpow_neg_one]
  rw [div_eq_mul_inv]

/-- The normalized second raw moment tends to `α + 1`, correcting the printed `(α + 1)/2`
at TeX line 454 of [KortchemskiMarzouk2021]. -/
theorem largeEndpointRawMoment_two_div_variance
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    Tendsto (fun n => stepRawMoment (movingStepLaw μ (fun n => Real.log (b n)) hθ n) 2 /
      stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) atTop
      (𝓝 (α + 1)) := by
  have h2 := largeEndpointRawMoment_asymptotic μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hb hmatch hx 2
  have hv := largeEndpointVariance_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  have hlim := h2.div hv
  have hconst : (fun n => ((ascPochhammer ℝ 2).eval α *
    (largeEndpointDelta ρ b n) ^ (-2 : ℤ)) /
      (α * (largeEndpointDelta ρ b n) ^ (-2 : ℤ))) =ᶠ[atTop] (fun _ => α + 1) := by
    filter_upwards [hb] with n hn
    have hD : largeEndpointDelta ρ b n ≠ 0 := by
      dsimp [largeEndpointDelta]
      have hpos : 0 < 1 - b n / ρ :=
        sub_pos.mpr ((div_lt_iff₀ hΔ.1).mpr (by simpa using hn.2))
      exact hpos.ne'
    rw [ascPochhammer_two_eval_eq]
    field_simp [hα.ne', hD]
  exact (hlim.congr_right hconst).tendsto_const

/-- The normalized third raw moment tends to `(α + 1)(α + 2) / √α`. The denominator uses the
third power of the standard deviation, not the variance. -/
theorem largeEndpointRawMoment_three_div_sigma
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    Tendsto (fun n => stepRawMoment (movingStepLaw μ (fun n => Real.log (b n)) hθ n) 3 /
      Real.sqrt (stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) ^ 3) atTop
      (𝓝 ((α + 1) * (α + 2) / Real.sqrt α)) := by
  have h3 := largeEndpointRawMoment_asymptotic μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hb hmatch hx 3
  have hs := largeEndpointSigma_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  have hlim := h3.div (hs.pow 3)
  have hconst : (fun n => ((ascPochhammer ℝ 3).eval α *
    (largeEndpointDelta ρ b n) ^ (-3 : ℤ)) /
      (Real.sqrt α / largeEndpointDelta ρ b n) ^ 3) =ᶠ[atTop]
      (fun _ => (α + 1) * (α + 2) / Real.sqrt α) := by
    filter_upwards [hb] with n hn
    have hDpos : 0 < largeEndpointDelta ρ b n := by
      dsimp [largeEndpointDelta]
      exact sub_pos.mpr ((div_lt_iff₀ hΔ.1).mpr (by simpa using hn.2))
    rw [ascPochhammer_three_eval_eq]
    field_simp [hα.ne', hDpos.ne', (Real.sqrt_pos.2 hα).ne']
    rw [Real.sq_sqrt hα.le]
  have hlim' : (fun n => stepRawMoment (movingStepLaw μ
      (fun n => Real.log (b n)) hθ n) 3 /
      Real.sqrt (stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) ^ 3) ~[atTop]
      (fun _ => (α + 1) * (α + 2) / Real.sqrt α) := hlim.congr_right hconst
  exact hlim'.tendsto_const

/-- The supplied Gaussian norm is asymptotic to `σ_n * √n`. -/
theorem largeEndpointNorm_isEquivalent
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    largeEndpointNorm α x ~[atTop]
      (fun n => Real.sqrt (stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) *
        Real.sqrt (n : ℝ)) := by
  have hδ := largeEndpointDelta_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  have hsqrt : (fun n : ℕ => Real.sqrt (α * (n : ℝ))) ~[atTop]
      (fun n => Real.sqrt (α * (n : ℝ))) := Asymptotics.IsEquivalent.refl
  have hmul := hδ.symm.inv.mul hsqrt
  have hleft : ((fun n : ℕ => α * (n : ℝ) / (x n : ℝ))⁻¹ *
      fun n : ℕ => Real.sqrt (α * (n : ℝ))) =ᶠ[atTop]
      largeEndpointNorm α x := by
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      intro hzero
      rw [hzero] at hn
      simp at hn
    have hx0 : (x n : ℝ) ≠ 0 := by
      intro hzero
      rw [hzero] at hn
      simp at hn
    have hspos : 0 < Real.sqrt (α * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
    simp only [Pi.mul_apply, Pi.inv_apply, largeEndpointNorm]
    field_simp [hn0, hx0, hspos.ne']
    rw [Real.sq_sqrt (mul_nonneg hα.le (Nat.cast_nonneg n))]
  have hright : (fun n => (largeEndpointDelta ρ b n)⁻¹ * Real.sqrt (α * (n : ℝ))) =ᶠ[atTop]
      (fun n => (Real.sqrt α / largeEndpointDelta ρ b n) * Real.sqrt (n : ℝ)) := by
    filter_upwards with n
    rw [Real.sqrt_mul hα.le, div_eq_mul_inv]
    ring
  have hs := largeEndpointSigma_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  have hsqrtN : (fun n : ℕ => Real.sqrt (n : ℝ)) ~[atTop] (fun n => Real.sqrt (n : ℝ)) :=
    Asymptotics.IsEquivalent.refl
  exact ((hmul.congr_left hleft).congr_right hright).trans (hs.symm.mul hsqrtN)

/-- In standardized frequency there are fixed positive `C`, `K` and `η` for which the tilted
characteristic function is bounded by `C * (1 + s²/K) ^ (-α/2)` on the central band. -/
theorem largeEndpointCharFun_kernel_bound
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    ∃ C K η : ℝ, 0 < C ∧ 0 < K ∧ 0 < η ∧ ∀ᶠ n in atTop, ∀ s : ℝ,
      |s| ≤ η * Real.sqrt (stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) →
      ‖stepCharFun (movingStepLaw μ (fun n => Real.log (b n)) hθ n)
        (s / Real.sqrt (stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)))‖ ≤
        C * (1 + s ^ 2 / K) ^ (-α / 2) := by
  have hF := (complexStepPGF_radius μ G ρ c α hc hα hΔ hG hPGF).1
  obtain ⟨hlim, hσδ⟩ := tilt_limits_of μ G hΔ.1 hθ hF hb hmatch hx
    (largeEndpointSigma_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx)
  obtain ⟨η, hη, hev⟩ := eventually_kernel μ G hc hα hΔ.1 hθ hG hF hb hlim hσδ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨(1 + 1 / 2) / (1 - 1 / 2), 2 * Real.pi ^ 2 * α, η, by norm_num, by positivity, hη,
    hev.mono fun n hn => hn.2⟩

/-- On every fixed closed arc away from the origin, the characteristic modulus is eventually at
most a constant times `σ_n ^ (-α)`, uniformly up to `π`. Analyticity in the dent bounds the PGF
numerator and singular growth controls its positive-radius denominator. For `η > π`, the arc is
empty. -/
theorem largeEndpointCharFun_far_bound
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s : ℝ,
      η * Real.sqrt (stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) ≤ |s| →
      |s| ≤ Real.pi * Real.sqrt
        (stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)) →
      ‖stepCharFun (movingStepLaw μ (fun n => Real.log (b n)) hθ n)
        (s / Real.sqrt (stepVariance (movingStepLaw μ (fun n => Real.log (b n)) hθ n)))‖ ≤
        C * (Real.sqrt (stepVariance
          (movingStepLaw μ (fun n => Real.log (b n)) hθ n))) ^ (-α) := by
  have hF := (complexStepPGF_radius μ G ρ c α hc hα hΔ hG hPGF).1
  obtain ⟨hlim, hσδ⟩ := tilt_limits_of μ G hΔ.1 hθ hF hb hmatch hx
    (largeEndpointSigma_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx)
  exact eventually_far μ G hc hα hθ hΔ hG hF hb hlim hσδ hη

/-- **Large-endpoint Gaussian LLT**, [KortchemskiMarzouk2021], Theorem 1.1(iii). Full-disc PGF
agreement, an algebraic singularity, summable tilts, exact mean matching and `x n / n → ∞`
give an all-integer uniform approximation. Span one of support differences is retained as the source
standing assumption, although it is implied by the analytic hypotheses. -/
@[nolint unusedArguments]
theorem largeEndpointGaussianLLT
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (_hspan : HasSpan (stepIntegerMeasure μ) 1)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop,
      stepMean (movingStepLaw μ (fun n => Real.log (b n)) hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop) :
    UniformLargeEndpointGaussianLLT (movingStepLaw μ (fun n => Real.log (b n)) hθ) α x := by
  intro ε hε
  exact uniform_llt_of μ G ρ c α b hc hα hθ x hΔ hG
    (complexStepPGF_radius μ G ρ c α hc hα hΔ hG hPGF).1 hb hmatch hx
    (largeEndpointDelta_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx)
    (largeEndpointSigma_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx)
    (largeEndpointRawMoment_two_div_variance μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx)
    (largeEndpointRawMoment_three_div_sigma μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx)
    (largeEndpointNorm α x)
    (largeEndpointNorm_isEquivalent μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx) ε hε

end LargeEndpointSupplier

/-- Scale-generic untilting. The all-integer tilted approximation transports to the original atom
with factor `exp (θ n * (x n + z)) / tiltMass μ (θ n) ^ n`, uniformly for `z ≥ -x n`. The proof
uses `sumMeasureZ_tiltedStepLaw_atom`; offsets below the boundary are outside the conclusion. -/
theorem uniformGaussianLLT_untilt (μ : PMF ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (B : ℕ → ℝ) (x : ℕ → ℕ)
    (h : UniformGaussianLLT (movingStepLaw μ θ hθ) B x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ, -(x n : ℤ) ≤ z →
      |B n * (Real.exp (θ n * ((x n : ℝ) + (z : ℝ))) / tiltMass μ (θ n) ^ n) *
          (sumMeasureZ μ n {(x n : ℤ) + z}).toReal -
        normalDensity 1 ((z : ℝ) / B n)| < ε := by
  intro ε hε
  filter_upwards [h ε hε] with n hn z hz
  have hend : 0 ≤ (x n : ℤ) + z := by omega
  have hcast := Int.toNat_of_nonneg hend
  have ha := sumMeasureZ_tiltedStepLaw_atom μ (θ n) (hθ n) n
    (↑(((x n : ℤ) + z).toNat) : ℤ)
  rw [hcast] at ha
  have he := hn z
  unfold endpointLLTError at he
  change |B n * (sumMeasureZ (tiltedStepLaw μ (θ n) (hθ n)) n
    {(x n : ℤ) + z}).toReal - normalDensity 1 ((z : ℝ) / B n)| < ε at he
  rw [ha] at he
  convert he using 1; push_cast; ring_nf

/-- **Untilting at large endpoints**, specialized from `uniformGaussianLLT_untilt` with
`θ n = log (b n)`. The exponential factor and exact offset boundary are those of
[KortchemskiMarzouk2021]. -/
theorem largeEndpointLLT (μ : PMF ℕ) (b : ℕ → ℝ)
    (hθ : ∀ n, Summable (fun k : ℕ =>
      Real.exp (Real.log (b n) * (k : ℝ)) * (μ k).toReal))
    (α : ℝ) (x : ℕ → ℕ)
    (h : UniformLargeEndpointGaussianLLT (movingStepLaw μ (fun n => Real.log (b n)) hθ) α x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℤ, -(x n : ℤ) ≤ z →
      |largeEndpointNorm α x n *
          (Real.exp (Real.log (b n) * ((x n : ℝ) + (z : ℝ))) /
            tiltMass μ (Real.log (b n)) ^ n) *
          (sumMeasureZ μ n {(x n : ℤ) + z}).toReal -
        normalDensity 1 ((z : ℝ) / largeEndpointNorm α x n)| < ε := by
  exact uniformGaussianLLT_untilt μ (fun n => Real.log (b n)) hθ
    (largeEndpointNorm α x) x h

end BGW.Probability.BridgeConvergence
