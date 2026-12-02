/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algebraic singularities of analytic functions

This module encodes analyticity in a dented disc and algebraic blow-up at a finite positive
candidate radius. Principal complex powers are used, and asymptotics are restricted to the
punctured right half-plane.
-/

@[expose] public section

open Filter Set
open scoped Asymptotics Topology

namespace BGW.Analysis.Complex

/-- `G` is analytic in a dented disc around its finite positive candidate radius `ρ`.
The strict inequalities choose an actual dent, and `w ≠ ρ` excludes the candidate singular
point. -/
def DeltaAnalyticAtRadius (G : ℂ → ℂ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∃ R φ : ℝ, ρ < R ∧ 0 < φ ∧ φ < Real.pi / 2 ∧
    AnalyticOnNhd ℂ G {w : ℂ | ‖w‖ < R ∧ w ≠ (ρ : ℂ) ∧
      φ < |_root_.Complex.arg (w - (ρ : ℂ))|}

/-- On the punctured right half-plane at zero, `G (ρ - z)` is asymptotic to `c * z ^ (-α)`,
using the principal complex power. No positivity hypothesis is bundled into this analytic
predicate; the probability supplier assumes positive `c` and `α` separately. -/
def AlgebraicSingularityAtRadius (G : ℂ → ℂ) (ρ c α : ℝ) : Prop :=
  (fun z : ℂ => G ((ρ : ℂ) - z)) ~[𝓝[{z : ℂ | 0 < z.re}] 0]
    (fun z : ℂ => (c : ℂ) * z ^ (-(α : ℂ)))

private theorem half_pi_le_abs_arg_neg_of_re_pos {y : ℂ} (hy : 0 < y.re) :
    Real.pi / 2 ≤ |Complex.arg (-y)| := by
  have ha0 : |Complex.arg y| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  have heq : |Complex.arg (-y)| = Real.pi - |Complex.arg y| := by
    by_cases hi : 0 < y.im
    · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi]
      have ha : 0 ≤ Complex.arg y := Complex.arg_nonneg_iff.mpr hi.le
      rw [abs_of_nonpos (sub_nonpos.mpr (Complex.arg_le_pi y)), abs_of_nonneg ha]
      ring
    · by_cases hi' : y.im < 0
      · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi']
        have ha : Complex.arg y < 0 := Complex.arg_neg_iff.mpr hi'
        rw [abs_of_nonpos ha.le, abs_of_nonneg (by linarith [Complex.neg_pi_lt_arg y])]
        ring
      · have hi0 : y.im = 0 := le_antisymm (le_of_not_gt hi) (le_of_not_gt hi')
        have ha : Complex.arg y = 0 := Complex.arg_eq_zero_iff.mpr ⟨hy.le, hi0⟩
        have ha' : Complex.arg (-y) = Real.pi := by
          apply Complex.arg_eq_pi_iff.mpr
          constructor <;> simp [hi0, hy]
        rw [ha, ha']
        simp
  rw [heq]
  linarith

private theorem norm_algebraicModel_zero {c α : ℝ} (z : ℂ) :
    ‖(c : ℂ) * z ^ (-(α : ℂ))‖ = |c| * ‖z‖ ^ (-α) := by
  rw [show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring]
  rw [norm_mul, Complex.norm_real, Complex.norm_cpow_real, Real.norm_eq_abs]

private theorem norm_algebraicModel {c α : ℝ} (hα : 0 < α) (p : ℕ) (z : ℂ) :
    ‖(c : ℂ) * (((ascPochhammer ℝ p).eval α : ℝ) : ℂ) *
      z ^ (-(α : ℂ) - (p : ℂ))‖ =
      |c| * (ascPochhammer ℝ p).eval α * ‖z‖ ^ (-α - (p : ℝ)) := by
  rw [show -(α : ℂ) - (p : ℂ) = ((-α - (p : ℝ) : ℝ) : ℂ) by push_cast; ring]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (ascPochhammer_pos p α hα).le, Complex.norm_cpow_real,
    Real.norm_eq_abs]

private theorem re_ge_norm_mul_cos_of_abs_arg_le {z : ℂ} {ψ : ℝ}
    (hψ : ψ ≤ Real.pi) (hz : |Complex.arg z| ≤ ψ) : ‖z‖ * Real.cos ψ ≤ z.re := by
  rw [← Complex.norm_mul_cos_arg z, ← Real.cos_abs (Complex.arg z)]
  exact mul_le_mul_of_nonneg_left
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hψ hz) (norm_nonneg z)

private theorem iteratedDeriv_algebraicModel (ρ c α : ℝ) (p : ℕ) {w : ℂ}
    (hw : 0 < ((ρ : ℂ) - w).re) :
    iteratedDeriv p (fun v : ℂ => (c : ℂ) * ((ρ : ℂ) - v) ^ (-(α : ℂ))) w =
      (c : ℂ) * (((ascPochhammer ℝ p).eval α : ℝ) : ℂ) *
        ((ρ : ℂ) - w) ^ (-(α : ℂ) - (p : ℂ)) := by
  induction p generalizing w with
  | zero => simp [iteratedDeriv_zero]
  | succ p ih =>
      rw [iteratedDeriv_succ]
      have hopen : IsOpen {v : ℂ | 0 < ((ρ : ℂ) - v).re} :=
        isOpen_lt continuous_const (by fun_prop)
      have heq : iteratedDeriv p
          (fun v : ℂ => (c : ℂ) * ((ρ : ℂ) - v) ^ (-(α : ℂ))) =ᶠ[𝓝 w]
          fun v : ℂ => (c : ℂ) * (((ascPochhammer ℝ p).eval α : ℝ) : ℂ) *
            ((ρ : ℂ) - v) ^ (-(α : ℂ) - (p : ℂ)) := by
        filter_upwards [hopen.mem_nhds hw] with v hv
        exact ih hv
      rw [heq.deriv_eq]
      have hd : HasDerivAt (fun v : ℂ => (ρ : ℂ) - v) (-1) w := by
        simpa using (hasDerivAt_id w).const_sub (ρ : ℂ)
      have hpow := hd.cpow_const (c := -(α : ℂ) - (p : ℂ))
        (Complex.mem_slitPlane_iff.mpr (Or.inl hw))
      have hd' := hpow.const_mul
        ((c : ℂ) * (((ascPochhammer ℝ p).eval α : ℝ) : ℂ))
      rw [hd'.deriv]
      have hexp : -(α : ℂ) - (p : ℂ) - 1 = -(α : ℂ) - ((p + 1 : ℕ) : ℂ) := by
        push_cast
        ring
      rw [hexp, ascPochhammer_succ_eval]
      push_cast
      ring

/-- Algebraic singularity differentiation uniformly on each closed proper subsector of the
right half-plane. The angular restriction is essential; no full tangential claim is made. -/
theorem algebraicSingularity_iteratedDeriv_sector (G : ℂ → ℂ) (ρ c α : ℝ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hα : 0 < α) (p : ℕ) (ψ : ℝ) (hψ : ψ < Real.pi / 2) :
    (fun z : ℂ => iteratedDeriv p G ((ρ : ℂ) - z)) ~[
      𝓝[{z : ℂ | 0 < z.re ∧ |_root_.Complex.arg z| ≤ ψ}] 0]
      (fun z : ℂ => (c : ℂ) * (((ascPochhammer ℝ p).eval α : ℝ) : ℂ) *
        z ^ (-(α : ℂ) - (p : ℂ))) := by
  rcases p with _ | p
  · simpa [iteratedDeriv_zero] using hG.mono (nhdsWithin_mono 0 (fun z hz => hz.1))
  by_cases hψ0 : ψ < 0
  · have hempty : {z : ℂ | 0 < z.re ∧ |_root_.Complex.arg z| ≤ ψ} = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      exact (not_le_of_gt hψ0) ((abs_nonneg _).trans hz.2)
    rw [hempty, nhdsWithin_empty]
    change (fun z : ℂ => iteratedDeriv (p + 1) G ((ρ : ℂ) - z) -
      (c : ℂ) * (((ascPochhammer ℝ (p + 1)).eval α : ℝ) : ℂ) *
        z ^ (-(α : ℂ) - ((p + 1 : ℕ) : ℂ))) =o[⊥]
      (fun z : ℂ => (c : ℂ) * (((ascPochhammer ℝ (p + 1)).eval α : ℝ) : ℂ) *
        z ^ (-(α : ℂ) - ((p + 1 : ℕ) : ℂ)))
    apply Asymptotics.isLittleO_bot
  have hψnonneg : 0 ≤ ψ := le_of_not_gt hψ0
  have hq : 0 < Real.cos ψ / 2 := by
    apply div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ⟩) (by norm_num)
  let A : ℝ := (ascPochhammer ℝ (p + 1)).eval α
  let q : ℝ := Real.cos ψ / 2
  let K : ℝ := (p + 1).factorial * q ^ (-α - (p + 1 : ℕ)) / A
  have hA : 0 < A := ascPochhammer_pos (p + 1) α hα
  have hq' : 0 < q := hq
  have hqpow : 0 < q ^ (-α - (p + 1 : ℕ)) := Real.rpow_pos_of_pos hq' _
  have hK : 0 < K := div_pos (mul_pos (by positivity) hqpow) hA
  rcases hΔ with ⟨hρ, R, φ, hρR, hφ, hφpi, hAn⟩
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  let δ : ℝ := ε / K
  have hδ : 0 < δ := div_pos hε hK
  have he := Asymptotics.isLittleO_iff.mp hG.isLittleO hδ
  rcases Metric.mem_nhdsWithin_iff.mp he with ⟨d, hd, hdsub⟩
  let d₀ : ℝ := min d (R - ρ) / 2
  have hd₀ : 0 < d₀ := by
    apply div_pos (lt_min hd (sub_pos.mpr hρR)) (by norm_num)
  have hnorm : Tendsto (fun z : ℂ => ‖z‖)
      (𝓝[{z : ℂ | 0 < z.re ∧ |_root_.Complex.arg z| ≤ ψ}] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using continuous_norm.tendsto (0 : ℂ)
  filter_upwards [(self_mem_nhdsWithin :
    {z : ℂ | 0 < z.re ∧ |_root_.Complex.arg z| ≤ ψ} ∈
      𝓝[{z : ℂ | 0 < z.re ∧ |_root_.Complex.arg z| ≤ ψ}] 0),
    hnorm.eventually (Iio_mem_nhds hd₀)] with z hz hzsmall
  have hz' : 0 < z.re := hz.1
  have hzψ : |Complex.arg z| ≤ ψ := hz.2
  have hz0 : z ≠ 0 := by
    intro hz0
    subst z
    simp at hz'
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hreLower : ‖z‖ * Real.cos ψ ≤ z.re :=
    re_ge_norm_mul_cos_of_abs_arg_le (by linarith [Real.pi_pos]) hzψ
  let L : ℝ := q * ‖z‖
  have hL : 0 < L := mul_pos hq' hznorm
  have hLr : L ≤ z.re / 2 := by
    dsimp [L, q]
    nlinarith
  let w : ℂ := (ρ : ℂ) - z
  let r : ℝ := z.re / 2
  have hr : 0 < r := half_pos hz'
  have hLr' : L ≤ r := hLr
  have hrnorm : r ≤ ‖z‖ / 2 := by
    dsimp [r]
    exact div_le_div_of_nonneg_right (Complex.re_le_norm z) (by norm_num)
  have hy_of_mem (v : ℂ) (hv : v ∈ Metric.closedBall w r) :
      let y := (ρ : ℂ) - v
      0 < y.re ∧ ‖y‖ < d ∧ ‖y‖ < R - ρ ∧ L ≤ ‖y‖ ∧
        ‖y‖ ≤ 3 / 2 * ‖z‖ := by
    intro y
    have hyz : ‖y - z‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      calc
        ‖y - z‖ = ‖z - y‖ := norm_sub_rev _ _
        _ = ‖v - w‖ := by congr 1; dsimp [y, w]; abel
        _ ≤ r := hv
    have hyre : r ≤ y.re := by
      have ha := Complex.abs_re_le_norm (y - z)
      have ha' := (abs_le.mp ha).1
      simp only [Complex.sub_re] at ha'
      dsimp [r] at *
      linarith
    have hyre0 : 0 < y.re := hr.trans_le hyre
    have hyRL : r ≤ ‖y‖ := hyre.trans (Complex.re_le_norm y)
    have hynorm : ‖y‖ ≤ 3 / 2 * ‖z‖ := by
      calc
        ‖y‖ = ‖(y - z) + z‖ := by congr 1; abel
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ r + ‖z‖ := by linarith
        _ ≤ 3 / 2 * ‖z‖ := by nlinarith [hrnorm]
    have hyD : ‖y‖ < d := by
      have hdmin : min d (R - ρ) ≤ d := min_le_left _ _
      dsimp [d₀] at hzsmall
      nlinarith
    have hyR : ‖y‖ < R - ρ := by
      have hdmin : min d (R - ρ) ≤ R - ρ := min_le_right _ _
      dsimp [d₀] at hzsmall
      nlinarith
    exact ⟨hyre0, hyD, hyR, hLr'.trans hyRL, hynorm⟩
  have hyre : 0 < z.re := hz'
  have hyD : ‖z‖ < d := by
    have hdmin : min d (R - ρ) ≤ d := min_le_left _ _
    dsimp [d₀] at hzsmall
    linarith
  have hyR : ‖z‖ < R - ρ := by
    have hdmin : min d (R - ρ) ≤ R - ρ := min_le_right _ _
    dsimp [d₀] at hzsmall
    linarith
  have hwD : w ∈ {v : ℂ | ‖v‖ < R ∧ v ≠ (ρ : ℂ) ∧
      φ < |_root_.Complex.arg (v - (ρ : ℂ))|} := by
    have hnormw : ‖w‖ < R := by
      rw [show w = (ρ : ℂ) - z by rfl, norm_sub_rev]
      calc
        ‖z - (ρ : ℂ)‖ ≤ ‖z‖ + ‖(ρ : ℂ)‖ := norm_sub_le _ _
        _ < R := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
    refine ⟨hnormw, ?_, ?_⟩
    · simp [w, hz0]
    · rw [show w - (ρ : ℂ) = -z by dsimp [w]; ring]
      exact hφpi.trans_le (half_pi_le_abs_arg_neg_of_re_pos hyre)
  have hdiffH : DifferentiableOn ℂ
      (fun v : ℂ => (c : ℂ) * ((ρ : ℂ) - v) ^ (-(α : ℂ)))
      {v : ℂ | 0 < ((ρ : ℂ) - v).re} := by
    intro v hv
    exact (DifferentiableAt.const_mul
      (differentiableAt_id.const_sub (ρ : ℂ) |>.cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl hv))) (c : ℂ)).differentiableWithinAt
  have hopen : IsOpen {v : ℂ | 0 < ((ρ : ℂ) - v).re} :=
    isOpen_lt continuous_const (by fun_prop)
  have hwre : 0 < ((ρ : ℂ) - w).re := by
    simpa [w] using hyre
  have hHcont : ContDiffAt ℂ (p + 1)
      (fun v : ℂ => (c : ℂ) * ((ρ : ℂ) - v) ^ (-(α : ℂ))) w :=
    ((hdiffH.analyticOnNhd hopen) w hwre).contDiffAt
  have hFcont : ContDiffAt ℂ (p + 1) G w := (hAn w hwD).contDiffAt
  have hdiffE : DifferentiableOn ℂ
      (fun v => G v - (c : ℂ) * ((ρ : ℂ) - v) ^ (-(α : ℂ)))
      (Metric.closedBall w r) := by
    intro v hv
    have hyprop := hy_of_mem v hv
    let y := (ρ : ℂ) - v
    have hyre' : 0 < y.re := hyprop.1
    have hyR' : ‖y‖ < R - ρ := hyprop.2.2.1
    have hvD : v ∈ {v : ℂ | ‖v‖ < R ∧ v ≠ (ρ : ℂ) ∧
        φ < |_root_.Complex.arg (v - (ρ : ℂ))|} := by
      refine ⟨?_, ?_, ?_⟩
      · rw [show v = (ρ : ℂ) - y by dsimp [y]; ring]
        calc
          ‖(ρ : ℂ) - y‖ ≤ ‖(ρ : ℂ)‖ + ‖y‖ := norm_sub_le _ _
          _ < R := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
      · intro hv0
        have hy0 : y = 0 := by dsimp [y]; rw [hv0]; ring
        rw [hy0] at hyre'
        simp at hyre'
      · rw [show v - (ρ : ℂ) = -y by dsimp [y]; ring]
        exact hφpi.trans_le (half_pi_le_abs_arg_neg_of_re_pos hyre')
    exact (hAn v hvD).differentiableAt.differentiableWithinAt.sub
      ((hdiffH v hyre').mono (fun u hu => (hy_of_mem u hu).1))
  have hC : ∀ v ∈ Metric.sphere w r,
      ‖G v - (c : ℂ) * ((ρ : ℂ) - v) ^ (-(α : ℂ))‖ ≤ δ * (|c| * L ^ (-α)) := by
    intro v hv
    let y := (ρ : ℂ) - v
    have hyprop := hy_of_mem v (Metric.sphere_subset_closedBall hv)
    have hyre' : 0 < y.re := hyprop.1
    have hyD' : ‖y‖ < d := hyprop.2.1
    have hyL : L ≤ ‖y‖ := hyprop.2.2.2.1
    have hev : y ∈ Metric.ball 0 d ∩ {z : ℂ | 0 < z.re} := by
      refine ⟨?_, hyre'⟩
      simpa [dist_eq_norm] using hyD'
    have hbound := hdsub hev
    change ‖G ((ρ : ℂ) - y) - (c : ℂ) * y ^ (-(α : ℂ))‖ ≤
      δ * ‖(c : ℂ) * y ^ (-(α : ℂ))‖ at hbound
    rw [show (ρ : ℂ) - y = v by dsimp [y]; ring] at hbound
    rw [norm_algebraicModel_zero] at hbound
    apply hbound.trans
    have hp : ‖y‖ ^ (-α) ≤ L ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hL hyL (neg_nonpos.mpr hα.le)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (abs_nonneg c)) hδ.le
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (p + 1) hr (hdiffE.diffContOnCl_ball Set.Subset.rfl) hC
  have herror : iteratedDeriv (p + 1)
      (fun v => G v - (c : ℂ) * ((ρ : ℂ) - v) ^ (-(α : ℂ))) w =
      iteratedDeriv (p + 1) G w -
        (c : ℂ) * (((ascPochhammer ℝ (p + 1)).eval α : ℝ) : ℂ) *
          ((ρ : ℂ) - w) ^ (-(α : ℂ) - ((p + 1 : ℕ) : ℂ)) := by
    have hfun : (fun v => G v - (c : ℂ) * ((ρ : ℂ) - v) ^ (-(α : ℂ))) =
        G - (fun v => (c : ℂ) * ((ρ : ℂ) - v) ^ (-(α : ℂ))) := by
      ext v
      rfl
    rw [hfun, iteratedDeriv_sub hFcont hHcont]
    rw [iteratedDeriv_algebraicModel ρ c α (p + 1) hwre]
  change ‖iteratedDeriv (p + 1) G ((ρ : ℂ) - z) -
    (c : ℂ) * (((ascPochhammer ℝ (p + 1)).eval α : ℝ) : ℂ) *
      z ^ (-(α : ℂ) - ((p + 1 : ℕ) : ℂ))‖ ≤ ε *
    ‖(c : ℂ) * (((ascPochhammer ℝ (p + 1)).eval α : ℝ) : ℂ) *
      z ^ (-(α : ℂ) - ((p + 1 : ℕ) : ℂ))‖
  dsimp [w] at herror
  simp only [sub_sub_cancel] at herror
  rw [← herror]
  apply hcauchy.trans
  have hrpow : L ^ (-α) / L ^ (p + 1) = L ^ (-α - (p + 1 : ℕ)) := by
    rw [← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg hL.le,
      ← Real.rpow_add hL]
    congr 1
  calc
    (p + 1).factorial * (δ * (|c| * L ^ (-α))) / r ^ (p + 1) ≤
        (p + 1).factorial * (δ * (|c| * L ^ (-α))) / L ^ (p + 1) := by
      apply div_le_div_of_nonneg_left (by positivity) (pow_pos hL (p + 1))
      exact pow_le_pow_left₀ hL.le hLr' (p + 1)
    _ = (p + 1).factorial * (δ * |c|) * L ^ (-α - (p + 1 : ℕ)) := by
      rw [← hrpow]
      ring
    _ = (p + 1).factorial * (δ * |c|) *
        (q ^ (-α - (p + 1 : ℕ)) * ‖z‖ ^ (-α - (p + 1 : ℕ))) := by
      rw [show L = q * ‖z‖ by rfl, Real.mul_rpow hq'.le (norm_nonneg z)]
    _ = ε * ‖(c : ℂ) * (((ascPochhammer ℝ (p + 1)).eval α : ℝ) : ℂ) *
        z ^ (-(α : ℂ) - ((p + 1 : ℕ) : ℂ))‖ := by
      rw [norm_algebraicModel hα]
      dsimp [δ, K, A]
      field_simp [hK.ne', hA.ne', hqpow.ne', (Real.rpow_pos_of_pos hznorm _).ne']

/-- Algebraic singularity differentiation on the positive real radius. Order zero is the original
equivalence. The coefficient is Mathlib's ascending Pochhammer polynomial evaluated at `α`. -/
theorem algebraicSingularity_iteratedDeriv_real (G : ℂ → ℂ) (ρ c α : ℝ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hα : 0 < α) (p : ℕ) :
    (fun z : ℝ => iteratedDeriv p G ((ρ : ℂ) - (z : ℂ))) ~[𝓝[Set.Ioi (0 : ℝ)] 0]
      (fun z : ℝ => (c : ℂ) * (((ascPochhammer ℝ p).eval α : ℝ) : ℂ) *
        (z : ℂ) ^ (-(α : ℂ) - (p : ℂ))) := by
  have hreal : Tendsto (fun z : ℝ => (z : ℂ)) (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝[{z : ℂ | 0 < z.re ∧ |_root_.Complex.arg z| ≤ 0}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ioi (0 : ℝ)] 0)]
      with z hz
    constructor
    · exact hz
    · rw [Complex.arg_ofReal_of_nonneg hz.le, abs_zero]
  exact (algebraicSingularity_iteratedDeriv_sector G ρ c α hΔ hG hα p 0
    (by linarith [Real.pi_pos])).comp_tendsto hreal

private theorem abs_arg_sub_arg_lt_of_norm_div_sub_one_lt {y z : ℂ} {τ : ℝ}
    (hz : z ≠ 0) (hzarg : |Complex.arg z| < Real.pi / 2)
    (hτ : 0 < τ) (hτpi : τ ≤ Real.pi / 2)
    (h : ‖y / z - 1‖ < Real.sin τ) : |Complex.arg y - Complex.arg z| < τ := by
  let w := y / z
  have hs : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ
    (hτpi.trans_lt (by linarith [Real.pi_pos]))
  have hs1 : Real.sin τ ≤ 1 := Real.sin_le_one τ
  have hw1 : ‖w - 1‖ < 1 := h.trans_le hs1
  have hre : 0 < w.re := by
    have ha := (Complex.abs_re_le_norm (w - 1)).trans_lt hw1
    simp only [Complex.sub_re, Complex.one_re, abs_lt] at ha
    linarith
  have hw : w ≠ 0 := by
    intro hw
    rw [hw] at hre
    simp at hre
  have hy : y ≠ 0 := by
    intro hy
    subst y
    simp [w] at hre
  have hzy : z * w = y := by
    dsimp [w]
    rw [mul_comm, div_mul_cancel₀ _ hz]
  have hargw : |Complex.arg w| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hsum : Complex.arg z + Complex.arg w ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [abs_lt] at hargw
    have hlo := hargw.1
    have hhi := hargw.2
    rw [abs_lt] at hzarg
    have hzlo := hzarg.1
    have hzhi := hzarg.2
    constructor
    · have hz' := Complex.neg_pi_lt_arg z
      linarith [Real.pi_pos]
    · have hz' := Complex.arg_le_pi z
      linarith [Real.pi_pos]
  have hargy : Complex.arg y = Complex.arg z + Complex.arg w := by
    rw [← hzy, Complex.arg_mul hz hw hsum]
  suffices |Complex.arg w| < τ by
    rw [hargy, add_sub_cancel_left]
    exact this
  by_contra hn
  have hτθ : τ ≤ |Complex.arg w| := le_of_not_gt hn
  have hsin : Real.sin τ ≤ Real.sin |Complex.arg w| := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · exact hargw.le
    · exact hτθ
  have hid : ‖w - 1‖ ^ 2 =
      (‖w‖ - Real.cos (Complex.arg w)) ^ 2 + Real.sin (Complex.arg w) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    rw [← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
    calc
      (‖w‖ * Real.cos (Complex.arg w) - 1) * (‖w‖ * Real.cos (Complex.arg w) - 1) +
          (‖w‖ * Real.sin (Complex.arg w) - 0) * (‖w‖ * Real.sin (Complex.arg w) - 0) =
          ‖w‖ ^ 2 * (Real.sin (Complex.arg w) ^ 2 + Real.cos (Complex.arg w) ^ 2) -
            2 * ‖w‖ * Real.cos (Complex.arg w) + 1 := by ring
      _ = (‖w‖ - Real.cos (Complex.arg w)) ^ 2 + Real.sin (Complex.arg w) ^ 2 := by
        have ht : Real.cos (Complex.arg w) ^ 2 + Real.sin (Complex.arg w) ^ 2 = 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (Complex.arg w)]
        linear_combination (‖w‖ ^ 2) * ht - ht
  have hsq : Real.sin τ ^ 2 ≤ ‖w - 1‖ ^ 2 := by
    calc
      Real.sin τ ^ 2 ≤ Real.sin |Complex.arg w| ^ 2 := by
        have h0 : 0 ≤ Real.sin |Complex.arg w| := by
          rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi w)]
          exact abs_nonneg _
        nlinarith
      _ = Real.sin (Complex.arg w) ^ 2 := by
        rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi w), sq_abs]
      _ ≤ ‖w - 1‖ ^ 2 := by
        rw [hid]
        nlinarith [sq_nonneg (‖w‖ - Real.cos (Complex.arg w))]
  have hnorm : 0 ≤ ‖w - 1‖ := norm_nonneg _
  nlinarith

end BGW.Analysis.Complex
