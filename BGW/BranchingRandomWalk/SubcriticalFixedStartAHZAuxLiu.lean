/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLiuDefect
public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxRenewal
public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLiuLaw
import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxTree
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The Liu tail of the subcritical d-ary law

Implementation helpers for the subcritical fixed-start AHZ asymptotic: Liu's tail of the
normalized ρ₋-martingale limit, [AidekonHuZindy2013], (8.18), via the implicit renewal theorem of
[JelenkovicOlvera2012], Theorem 4.2. With `r = ρ₋`, `s = ρ₊` and `α = s / r`, the Liu limit `R`
satisfies `t^α P(R > t) → H` with
`H = E[(Σ_j C_j R_j)^α - Σ_j (C_j R_j)^α] / (s (1/(1-s) - 1/(λ+s)))`, where `C_j = exp (r X_j)`
are the root weights and `R_j` the Liu limits of the root subfields, and `H > 0`.

The proof follows the route study: the tail `f(t) = exp (s t) P(R > exp (r t))` solves the
renewal equation `f = g + f * p` for the ρ₊-tilted displacement law `p`, the two-sided exponential
law of decays `1 - s` and `λ + s`; the defect `g` is integrable by splitting at the largest
summand and is computed by Fubini; `tendsto_of_twoSided_renewal` gives the limit; strict
superadditivity of `x ↦ x^α` on two positive weights gives `H > 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite SubcriticalProgenyEstimatesAux

/-! ## Exponential profiles on level sets -/

private def indExp (r s c t : ℝ) : ℝ :=
  {t : ℝ | Real.exp (r * t) < c}.indicator (fun t => Real.exp (s * t)) t

private theorem indExp_eq_ite (r s c t : ℝ) :
    indExp r s c t = if Real.exp (r * t) < c then Real.exp (s * t) else 0 := by
  simp only [indExp, Set.indicator_apply, Set.mem_ofPred_eq]

private theorem indExp_nonneg (r s c t : ℝ) : 0 ≤ indExp r s c t := by
  rw [indExp_eq_ite]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem indExp_mono (r s : ℝ) {c c' : ℝ} (h : c ≤ c') (t : ℝ) :
    indExp r s c t ≤ indExp r s c' t := by
  rw [indExp_eq_ite, indExp_eq_ite]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem measurable_indExp_comp {β : Type*} [MeasurableSpace β] (r s : ℝ)
    {c τ : β → ℝ} (hc : Measurable c) (hτ : Measurable τ) :
    Measurable fun b => indExp r s (c b) (τ b) := by
  simp_rw [indExp_eq_ite]
  exact Measurable.ite (measurableSet_lt (by fun_prop) hc) (by fun_prop) measurable_const

private theorem exp_lt_set_eq {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    {t : ℝ | Real.exp (r * t) < c} = Iio (Real.log c / r) := by
  ext t
  simp only [mem_ofPred_eq, mem_Iio]
  rw [lt_div_iff₀ hr, mul_comm t r, Real.lt_log_iff_exp_lt hc]

private theorem exp_lt_set_empty (r : ℝ) {c : ℝ} (hc : c ≤ 0) :
    {t : ℝ | Real.exp (r * t) < c} = ∅ := by
  ext t
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
  exact hc.trans (Real.exp_pos _).le

private theorem integrable_indExp {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (c : ℝ) :
    Integrable (indExp r s c) := by
  unfold indExp
  rcases le_or_gt c 0 with hc | hc
  · rw [exp_lt_set_empty r hc, indicator_empty]
    exact integrable_zero _ _ _
  · rw [exp_lt_set_eq hr hc, integrable_indicator_iff measurableSet_Iio]
    exact (integrableOn_exp_mul_Iic hs _).mono_set Iio_subset_Iic_self

private theorem integral_indExp {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {c : ℝ} (hc : 0 ≤ c) :
    ∫ t, indExp r s c t = c ^ (s / r) / s := by
  unfold indExp
  rcases eq_or_lt_of_le hc with rfl | hc
  · simp only [exp_lt_set_empty r le_rfl, indicator_empty, integral_zero,
      Real.zero_rpow (div_pos hs hr).ne', zero_div]
  · rw [exp_lt_set_eq hr hc, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
      integral_exp_mul_Iic hs, Real.rpow_def_of_pos hc]
    congr 2
    ring

/-! ## The renewal defect of one configuration -/

private theorem rpow_sub_rpow_le {q S M : ℝ} (hq : 1 ≤ q) (hM : 0 ≤ M) (hMS : M ≤ S) :
    S ^ q - M ^ q ≤ q * S ^ (q - 1) * (S - M) := by
  have hq0 : q ≠ 0 := by linarith
  rcases eq_or_lt_of_le (hM.trans hMS) with hS | hSpos
  · have hM0 : M = 0 := le_antisymm (hS ▸ hMS) hM
    rw [← hS, hM0, Real.zero_rpow hq0]
    simp
  · have hSne : S ≠ 0 := hSpos.ne'
    have hs : -1 ≤ M / S - 1 := by
      have := div_nonneg hM hSpos.le
      linarith
    have hb := one_add_mul_self_le_rpow_one_add hs hq
    have e0 : 1 + (M / S - 1) = M / S := by ring
    rw [e0, Real.div_rpow hM hSpos.le] at hb
    have hSq : 0 < S ^ q := Real.rpow_pos_of_pos hSpos q
    have h2 := mul_le_mul_of_nonneg_left hb hSq.le
    rw [mul_div_cancel₀ _ hSq.ne'] at h2
    have e1 : S ^ q * (1 + q * (M / S - 1)) = S ^ q + q * S ^ (q - 1) * (M - S) := by
      rw [Real.rpow_sub_one hSne]
      field_simp
    rw [e1] at h2
    linarith

private theorem rpow_le_mul_rpow {q y M : ℝ} (hq : 1 ≤ q) (hy : 0 ≤ y) (hyM : y ≤ M) :
    y ^ q ≤ M ^ (q - 1) * y := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · rw [Real.zero_rpow (by linarith), mul_zero]
  · have e : y ^ q = y ^ (q - 1) * y := by
      rw [Real.rpow_sub_one hypos.ne', div_mul_cancel₀ _ hypos.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy hyM (by linarith)) hy

/-- The signed integral of the defect of one nonnegative configuration. -/
private theorem integral_defect {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (d : ℕ) (y : ℕ → ℝ)
    (hy : ∀ j, 0 ≤ y j) :
    ∫ t, (indExp r s (∑ j ∈ Finset.range d, y j) t - ∑ j ∈ Finset.range d, indExp r s (y j) t) =
      ((∑ j ∈ Finset.range d, y j) ^ (s / r) - ∑ j ∈ Finset.range d, y j ^ (s / r)) / s := by
  rw [integral_sub (integrable_indExp hr hs _)
      (integrable_finsetSum _ fun j _ => integrable_indExp hr hs _),
    integral_finsetSum _ fun j _ => integrable_indExp hr hs _,
    integral_indExp hr hs (Finset.sum_nonneg fun j _ => hy j),
    Finset.sum_congr rfl fun j _ => integral_indExp hr hs (hy j), ← Finset.sum_div, sub_div]

/-- The absolute defect of one nonnegative configuration, split at its largest summand. -/
private theorem lintegral_abs_defect_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hα : 1 ≤ s / r)
    {d : ℕ} (hd : 0 < d) (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j) :
    ∫⁻ t, ENNReal.ofReal |indExp r s (∑ j ∈ Finset.range d, y j) t -
        ∑ j ∈ Finset.range d, indExp r s (y j) t| ≤
      ENNReal.ofReal ((s / r * (d : ℝ) ^ (s / r - 1) + 1) *
        (∑ i ∈ Finset.range d, ∑ j ∈ (Finset.range d).erase i, y i ^ (s / r - 1) * y j) / s) := by
  set α := s / r with hαdef
  obtain ⟨i₀, hi₀, hmax⟩ :=
    Finset.exists_max_image (Finset.range d) y ⟨0, Finset.mem_range.mpr hd⟩
  set S := ∑ j ∈ Finset.range d, y j with hS
  set M := y i₀ with hM
  have hsplit : S = M + ∑ j ∈ (Finset.range d).erase i₀, y j :=
    (Finset.add_sum_erase _ _ hi₀).symm
  have hM0 : 0 ≤ M := hy i₀
  have hrest : 0 ≤ ∑ j ∈ (Finset.range d).erase i₀, y j := Finset.sum_nonneg fun j _ => hy j
  have hMS : M ≤ S := by linarith
  set g : ℝ → ℝ := fun t => indExp r s S t - indExp r s M t +
    ∑ j ∈ (Finset.range d).erase i₀, indExp r s (y j) t with hg
  have hpt (t : ℝ) : |indExp r s S t - ∑ j ∈ Finset.range d, indExp r s (y j) t| ≤ g t := by
    rw [← Finset.add_sum_erase (Finset.range d) (fun j => indExp r s (y j) t) hi₀]
    have hmono := indExp_mono r s hMS t
    have hb : 0 ≤ ∑ j ∈ (Finset.range d).erase i₀, indExp r s (y j) t :=
      Finset.sum_nonneg fun j _ => indExp_nonneg r s _ t
    simp only [hg]
    rw [abs_le]
    constructor <;> linarith
  have hgi : Integrable g :=
    ((integrable_indExp hr hs S).sub (integrable_indExp hr hs M)).add
      (integrable_finsetSum _ fun j _ => integrable_indExp hr hs _)
  have hg0 (t : ℝ) : 0 ≤ g t := (abs_nonneg _).trans (hpt t)
  have hgint : ∫ t, g t = S ^ α / s - M ^ α / s +
      ∑ j ∈ (Finset.range d).erase i₀, y j ^ α / s := by
    simp only [hg]
    have hi1 : Integrable (fun t => indExp r s S t - indExp r s M t) :=
      (integrable_indExp hr hs S).sub (integrable_indExp hr hs M)
    have hi2 : Integrable (fun t => ∑ j ∈ (Finset.range d).erase i₀, indExp r s (y j) t) :=
      integrable_finsetSum _ fun j _ => integrable_indExp hr hs _
    rw [integral_add hi1 hi2,
      integral_sub (integrable_indExp hr hs S) (integrable_indExp hr hs M),
      integral_finsetSum _ fun j _ => integrable_indExp hr hs _,
      integral_indExp hr hs (hM0.trans hMS), integral_indExp hr hs hM0]
    rw [Finset.sum_congr rfl fun j _ => integral_indExp hr hs (hy j)]
  calc ∫⁻ t, ENNReal.ofReal |indExp r s S t - ∑ j ∈ Finset.range d, indExp r s (y j) t|
      ≤ ∫⁻ t, ENNReal.ofReal (g t) := lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hpt t)
    _ = ENNReal.ofReal (∫ t, g t) :=
        (ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hgint]
        set T := ∑ j ∈ (Finset.range d).erase i₀, M ^ (α - 1) * y j with hT
        have hTle : T ≤ ∑ i ∈ Finset.range d, ∑ j ∈ (Finset.range d).erase i, y i ^ (α - 1) * y j :=
          Finset.single_le_sum (f := fun i => ∑ j ∈ (Finset.range d).erase i,
            y i ^ (α - 1) * y j)
            (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hy i) _)
              (hy j)) hi₀
        have h1 : S ^ α - M ^ α ≤ α * (d : ℝ) ^ (α - 1) * T := by
          have hb := rpow_sub_rpow_le hα hM0 hMS
          have hSd : S ≤ (d : ℝ) * M := by
            calc S = ∑ j ∈ Finset.range d, y j := rfl
              _ ≤ ∑ _j ∈ Finset.range d, M :=
                  Finset.sum_le_sum fun j hj => hmax j hj
              _ = (d : ℝ) * M := by simp
          have hpow : S ^ (α - 1) ≤ (d : ℝ) ^ (α - 1) * M ^ (α - 1) := by
            rw [← Real.mul_rpow (Nat.cast_nonneg d) hM0]
            exact Real.rpow_le_rpow (hM0.trans hMS) hSd (by linarith)
          have hTeq : T = M ^ (α - 1) * (S - M) := by
            rw [hT, ← Finset.mul_sum, hsplit]
            ring
          rw [hTeq]
          have hα0 : 0 ≤ α := by linarith
          have hSM : 0 ≤ S - M := by linarith
          calc S ^ α - M ^ α ≤ α * S ^ (α - 1) * (S - M) := hb
            _ ≤ α * ((d : ℝ) ^ (α - 1) * M ^ (α - 1)) * (S - M) := by gcongr
            _ = α * (d : ℝ) ^ (α - 1) * (M ^ (α - 1) * (S - M)) := by ring
        have h2 : ∑ j ∈ (Finset.range d).erase i₀, y j ^ α ≤ T :=
          Finset.sum_le_sum fun j hj =>
            rpow_le_mul_rpow hα (hy j) (hmax j (Finset.mem_of_mem_erase hj))
        have hd1 : 0 ≤ (d : ℝ) ^ (α - 1) := Real.rpow_nonneg (Nat.cast_nonneg d) _
        have hα0 : 0 ≤ α := by linarith
        have hk : 0 ≤ α * (d : ℝ) ^ (α - 1) := mul_nonneg hα0 hd1
        rw [← sub_div, ← Finset.sum_div, ← add_div]
        apply div_le_div_of_nonneg_right _ hs.le
        nlinarith [mul_le_mul_of_nonneg_left hTle hk]

/-- Strict superadditivity of `x ↦ x^α`, `α > 1`, on two positive summands. -/
private theorem sum_rpow_le {α : ℝ} (hα : 1 ≤ α) (d : ℕ) (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j) :
    ∑ j ∈ Finset.range d, y j ^ α ≤ (∑ j ∈ Finset.range d, y j) ^ α := by
  set S := ∑ j ∈ Finset.range d, y j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hy j
  have hyS (j : ℕ) (hj : j ∈ Finset.range d) : y j ≤ S :=
    Finset.single_le_sum (f := y) (fun j _ => hy j) hj
  calc ∑ j ∈ Finset.range d, y j ^ α ≤ ∑ j ∈ Finset.range d, S ^ (α - 1) * y j :=
        Finset.sum_le_sum fun j hj => rpow_le_mul_rpow hα (hy j) (hyS j hj)
    _ = S ^ (α - 1) * S := by rw [← Finset.mul_sum]
    _ = S ^ α := by
        rcases eq_or_lt_of_le hS0 with h | h
        · rw [← h, mul_zero, Real.zero_rpow (by linarith)]
        · rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']

private theorem sum_rpow_lt {α : ℝ} (hα : 1 < α) {d : ℕ} (hd : 2 ≤ d) (y : ℕ → ℝ)
    (hy : ∀ j, 0 ≤ y j) (h0 : 0 < y 0) (h1 : 0 < y 1) :
    ∑ j ∈ Finset.range d, y j ^ α < (∑ j ∈ Finset.range d, y j) ^ α := by
  set S := ∑ j ∈ Finset.range d, y j with hS
  have h0d : 0 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  have h1d : 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  have hyS (j : ℕ) (hj : j ∈ Finset.range d) : y j ≤ S :=
    Finset.single_le_sum (f := y) (fun j _ => hy j) hj
  have h01 : y 0 + y 1 ≤ S := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := y)
      (show ({0, 1} : Finset ℕ) ⊆ Finset.range d from by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact h0d
        · exact h1d) (fun j _ _ => hy j)
    rwa [Finset.sum_pair (by norm_num)] at this
  have hSpos : 0 < S := by linarith
  have hlt0 : y 0 < S := by linarith
  calc ∑ j ∈ Finset.range d, y j ^ α < ∑ j ∈ Finset.range d, S ^ (α - 1) * y j := by
        apply Finset.sum_lt_sum
        · exact fun j hj => rpow_le_mul_rpow hα.le (hy j) (hyS j hj)
        · refine ⟨0, h0d, ?_⟩
          have e : y 0 ^ α = y 0 ^ (α - 1) * y 0 := by
            rw [Real.rpow_sub_one h0.ne', div_mul_cancel₀ _ h0.ne']
          rw [e]
          exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow h0.le hlt0 (by linarith)) h0
    _ = S ^ (α - 1) * S := by rw [← Finset.mul_sum]
    _ = S ^ α := by rw [Real.rpow_sub_one hSpos.ne', div_mul_cancel₀ _ hSpos.ne']

/-! ## The Liu tail -/

/-- JOC's constant for the Liu tail of the subcritical d-ary law ([JelenkovicOlvera2012],
Theorem 4.2): with `C_j = exp (ρ₋ X_j)` the root weights, `R_j` the Liu limits of the root
subfields, `α = ρ₊ / ρ₋`, it is `E[(Σ_j C_j R_j)^α - Σ_j (C_j R_j)^α] / (α μ)`, where
`α μ = ρ₊ (1/(1-ρ₊) - 1/(λ+ρ₊)) = ρ₊ ψ'(ρ₊)` and `μ = E Σ_j C_j^α log C_j`. The integrand is
integrable (`integrable_subcriticalLiuDefect`); off the probabilistic domain this is only a total
expression. -/
def subcriticalLiuConstant (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) : ℝ :=
  (∫ ω, ((∑ j ∈ Finset.range d, Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
        subcriticalLiuLimit d lam (subfield ω (j + 1))) ^
          (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) -
      ∑ j ∈ Finset.range d, (Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
        subcriticalLiuLimit d lam (subfield ω (j + 1))) ^
          (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam))
    ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) /
  (sharedShiftRhoPlus d lam *
    (1 / (1 - sharedShiftRhoPlus d lam) - 1 / (lam + sharedShiftRhoPlus d lam)))

section LiuTail

variable (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)

private def liuY (ω : ReproductionField) (j : ℕ) : ℝ :=
  Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) * subcriticalLiuLimit d lam (subfield ω (j + 1))

private def liuS (ω : ReproductionField) : ℝ := ∑ j ∈ Finset.range d, liuY d lam ω j

private def liuTail (v : ℝ) : ℝ :=
  (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).real
    {ω | v < subcriticalLiuLimit d lam ω}

private def liuF (t : ℝ) : ℝ :=
  Real.exp (sharedShiftRhoPlus d lam * t) *
    liuTail d hd lam hlam hsub (Real.exp (sharedShiftRhoMinus d lam * t))

private def liuPhi (t : ℝ) (ω : ReproductionField) : ℝ :=
  indExp (sharedShiftRhoMinus d lam) (sharedShiftRhoPlus d lam) (liuS d lam ω) t -
    ∑ j ∈ Finset.range d,
      indExp (sharedShiftRhoMinus d lam) (sharedShiftRhoPlus d lam) (liuY d lam ω j) t

private def liuDefect (ω : ReproductionField) : ℝ :=
  (∑ j ∈ Finset.range d, Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
      subcriticalLiuLimit d lam (subfield ω (j + 1))) ^
        (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) -
    ∑ j ∈ Finset.range d, (Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
      subcriticalLiuLimit d lam (subfield ω (j + 1))) ^
        (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam)

private theorem measurable_liuY (j : ℕ) : Measurable fun ω => liuY d lam ω j :=
  (Real.measurable_exp.comp (measurable_const.mul ((measurable_pi_apply j).comp
    (measurable_snd.comp (measurable_pi_apply []))))).mul
    ((measurable_additiveMartingaleLimit _).comp (measurable_subfield (j + 1)))

private theorem measurable_liuS : Measurable (liuS d lam) :=
  Finset.measurable_sum _ fun j _ => measurable_liuY d lam j

private theorem ae_liuY_nonneg :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      ∀ j, 0 ≤ liuY d lam ω j := by
  filter_upwards [ae_subcriticalLiuLimit_subfield_nonneg d hd lam hlam hsub] with ω hω j
  exact mul_nonneg (Real.exp_pos _).le (hω (j + 1))

private theorem liuTail_anti : Antitone (liuTail d hd lam hlam hsub) := fun v v' hvv' =>
  measureReal_mono fun ω (hω : v' < _) => lt_of_le_of_lt hvv' hω

private theorem liuTail_nonneg (v : ℝ) : 0 ≤ liuTail d hd lam hlam hsub v := measureReal_nonneg

private theorem liuTail_le_one (v : ℝ) : liuTail d hd lam hlam hsub v ≤ 1 := by
  rw [liuTail, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

private theorem liuTail_le_of_moment {q X : ℝ} (hq : 0 < q)
    (hX : ∫⁻ ω, ENNReal.ofReal (subcriticalLiuLimit d lam ω ^ q)
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) ≤ ENNReal.ofReal X)
    {v : ℝ} (hv : 0 < v) : liuTail d hd lam hlam hsub v ≤ max X 0 / v ^ q := by
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  have hvq : 0 < v ^ q := Real.rpow_pos_of_pos hv q
  have hsub' : {ω | v < subcriticalLiuLimit d lam ω} ⊆
      {ω | ENNReal.ofReal (v ^ q) ≤ ENNReal.ofReal (subcriticalLiuLimit d lam ω ^ q)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hv.le (le_of_lt hω) hq.le)
  have hmk := mul_meas_ge_le_lintegral (μ := P)
    (((measurable_additiveMartingaleLimit (sharedShiftRhoMinus d lam)).pow_const q).ennreal_ofReal)
    (ENNReal.ofReal (v ^ q))
  have h1 : ENNReal.ofReal (v ^ q) * P {ω | v < subcriticalLiuLimit d lam ω} ≤
      ENNReal.ofReal (max X 0) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub') zero_le).trans
      ((hmk.trans hX).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hvq.le,
    ENNReal.toReal_ofReal (le_max_right _ _)] at h2
  rw [liuTail, measureReal_def, le_div_iff₀ hvq, mul_comm]
  exact h2

private theorem liuF_nonneg (t : ℝ) : 0 ≤ liuF d hd lam hlam hsub t :=
  mul_nonneg (Real.exp_pos _).le (liuTail_nonneg d hd lam hlam hsub _)

private theorem measurable_liuF : Measurable (liuF d hd lam hlam hsub) :=
  (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
    ((liuTail_anti d hd lam hlam hsub).measurable.comp
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)))

private theorem liuF_anti :
    Antitone fun t => Real.exp (-(sharedShiftRhoPlus d lam * t)) * liuF d hd lam hlam hsub t := by
  obtain ⟨hr0, -, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  intro t t' htt'
  simp only [liuF, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact liuTail_anti d hd lam hlam hsub
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htt' hr0.le))

private theorem liuF_le {h q X : ℝ} (hh : h ≤ sharedShiftRhoPlus d lam) (hq : 0 < q)
    (hqh : sharedShiftRhoMinus d lam * q = sharedShiftRhoPlus d lam - h)
    (hX : ∫⁻ ω, ENNReal.ofReal (subcriticalLiuLimit d lam ω ^ q)
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) ≤ ENNReal.ofReal X)
    (t : ℝ) : liuF d hd lam hlam hsub t ≤ max 1 X * Real.exp (h * t) := by
  have hK1 : 1 ≤ max 1 X := le_max_left _ _
  rcases le_or_gt t 0 with ht | ht
  · calc liuF d hd lam hlam hsub t ≤ Real.exp (sharedShiftRhoPlus d lam * t) * 1 :=
          mul_le_mul_of_nonneg_left (liuTail_le_one d hd lam hlam hsub _) (Real.exp_pos _).le
      _ ≤ 1 * Real.exp (h * t) := by
          rw [mul_one, one_mul]
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ max 1 X * Real.exp (h * t) :=
          mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le
  · have hb := liuTail_le_of_moment d hd lam hlam hsub hq hX (Real.exp_pos
      (sharedShiftRhoMinus d lam * t))
    rw [← Real.exp_mul] at hb
    calc liuF d hd lam hlam hsub t ≤ Real.exp (sharedShiftRhoPlus d lam * t) *
          (max X 0 / Real.exp (sharedShiftRhoMinus d lam * t * q)) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = max X 0 * Real.exp (h * t) := by
          rw [mul_div_assoc', mul_comm (Real.exp _) (max X 0), mul_div_assoc, ← Real.exp_sub]
          congr 2
          linear_combination (-t) * hqh
      _ ≤ max 1 X * Real.exp (h * t) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact max_le (le_max_right _ _) (zero_le_one.trans hK1)

private theorem liuTail_eq_liuS (v : ℝ) :
    liuTail d hd lam hlam hsub v =
      (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).real
        {ω | v < liuS d lam ω} := by
  refine measureReal_congr ?_
  filter_upwards [ae_subcriticalLiuLimit_eq_sum d hd lam hlam hsub] with ω hω
  rw [hω]
  rfl

private theorem measure_liuY_lt (t : ℝ) (i : Fin d) :
    fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
        {ω | Real.exp (sharedShiftRhoMinus d lam * t) < liuY d lam ω i} =
      ∫⁻ ρ, ENNReal.ofReal (liuTail d hd lam hlam hsub
        (Real.exp (sharedShiftRhoMinus d lam * (t - ρ.2 i))))
        ∂sharedShiftSubcriticalDaryLaw d hd lam hlam hsub := by
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set r := sharedShiftRhoMinus d lam
  set E : Set (Reproduction × (Fin d → ReproductionField)) :=
    {p | Real.exp (r * t) < Real.exp (r * p.1.2 i) * subcriticalLiuLimit d lam (p.2 i)} with hE
  have hRm := measurable_additiveMartingaleLimit (sharedShiftRhoMinus d lam)
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const ((Real.measurable_exp.comp (measurable_const.mul
      ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)))).mul
      (hRm.comp ((measurable_pi_apply i).comp measurable_snd)))
  have hYm : MeasurableSet {ω | Real.exp (r * t) < liuY d lam ω i} :=
    measurableSet_lt measurable_const (measurable_liuY d lam i)
  have h1 : P {ω | Real.exp (r * t) < liuY d lam ω i} =
      ∫⁻ ω, E.indicator 1 (ω [], fun k : Fin d => subfield ω (k.val + 1)) ∂P := by
    rw [← lintegral_indicator_one hYm]
    rfl
  rw [h1, lintegral_splitField'' (sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub)
    (measurable_one.indicator hEm)]
  refine lintegral_congr fun ρ => ?_
  have hsec : MeasurableSet {ω | Real.exp (r * t) < Real.exp (r * ρ.2 i) *
      subcriticalLiuLimit d lam ω} :=
    measurableSet_lt measurable_const (measurable_const.mul hRm)
  show ∫⁻ f, (Prod.mk ρ ⁻¹' E).indicator 1 f ∂_ = _
  rw [lintegral_indicator_one (measurable_prodMk_left hEm)]
  have hpre : Prod.mk ρ ⁻¹' E = (fun f : Fin d → ReproductionField => f i) ⁻¹'
      {ω | Real.exp (r * t) < Real.exp (r * ρ.2 i) * subcriticalLiuLimit d lam ω} := rfl
  rw [hpre, (measurePreserving_eval (fun _ : Fin d => P) i).measure_preimage
    hsec.nullMeasurableSet, liuTail, ofReal_measureReal]
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [show r * (t - ρ.2 i) = r * t - r * ρ.2 i by ring, Real.exp_sub,
    div_lt_iff₀ (Real.exp_pos _), mul_comm (subcriticalLiuLimit d lam ω)]

private theorem integral_liuF_conv (t : ℝ) :
    ∫ x, liuF d hd lam hlam hsub (t - x) *
        twoSidedExpDensity (1 - sharedShiftRhoPlus d lam) (lam + sharedShiftRhoPlus d lam) x =
      Real.exp (sharedShiftRhoPlus d lam * t) * ∑ j ∈ Finset.range d,
        (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).real
          {ω | Real.exp (sharedShiftRhoMinus d lam * t) < liuY d lam ω j} := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set r := sharedShiftRhoMinus d lam
  set s := sharedShiftRhoPlus d lam
  have hpm : Measurable (twoSidedExpDensity (1 - s) (lam + s)) := by
    unfold twoSidedExpDensity
    exact measurable_const.mul (Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop))
  have hp0 (x : ℝ) : 0 ≤ twoSidedExpDensity (1 - s) (lam + s) x := by
    unfold twoSidedExpDensity
    have h1 : 0 < 1 - s := by linarith
    have h2 : 0 < lam + s := by linarith
    split_ifs <;> positivity
  have hTm : Measurable fun y : ℝ =>
      ENNReal.ofReal (liuTail d hd lam hlam hsub (Real.exp (r * (t - y)))) :=
    ((liuTail_anti d hd lam hlam hsub).measurable.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.sub measurable_id)))).ennreal_ofReal
  have hFm : Measurable fun y : ℝ => ENNReal.ofReal (liuF d hd lam hlam hsub (t - y)) :=
    ((measurable_liuF d hd lam hlam hsub).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hmm : AEStronglyMeasurable (fun x => liuF d hd lam hlam hsub (t - x) *
      twoSidedExpDensity (1 - s) (lam + s) x) volume :=
    (((measurable_liuF d hd lam hlam hsub).comp (measurable_const.sub measurable_id)).mul
      hpm).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (liuF_nonneg d hd lam hlam hsub _) (hp0 x)) hmm]
  have key : ∫⁻ x, ENNReal.ofReal (liuF d hd lam hlam hsub (t - x) *
      twoSidedExpDensity (1 - s) (lam + s) x) =
      ENNReal.ofReal (Real.exp (s * t)) * ∑ j ∈ Finset.range d,
        P {ω | Real.exp (r * t) < liuY d lam ω j} := by
    calc ∫⁻ x, ENNReal.ofReal (liuF d hd lam hlam hsub (t - x) *
          twoSidedExpDensity (1 - s) (lam + s) x)
        = ∫⁻ x, ENNReal.ofReal (twoSidedExpDensity (1 - s) (lam + s) x) *
            ENNReal.ofReal (liuF d hd lam hlam hsub (t - x)) :=
          lintegral_congr fun x => by
            rw [ENNReal.ofReal_mul (liuF_nonneg d hd lam hlam hsub _), mul_comm]
      _ = ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) *
            ENNReal.ofReal (liuF d hd lam hlam hsub (t - y))
            ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) :=
          (lintegral_intensity_exp_rhoPlus_mul d hd lam hlam hsub hFm).symm
      _ = ∫⁻ y, ENNReal.ofReal (Real.exp (s * t)) *
            ENNReal.ofReal (liuTail d hd lam hlam hsub (Real.exp (r * (t - y))))
            ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) := by
          refine lintegral_congr fun y => ?_
          rw [liuF, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
          congr 4
          ring
      _ = ENNReal.ofReal (Real.exp (s * t)) * ∫⁻ y, ENNReal.ofReal
            (liuTail d hd lam hlam hsub (Real.exp (r * (t - y))))
            ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) :=
          lintegral_const_mul _ hTm
      _ = ENNReal.ofReal (Real.exp (s * t)) * ∫⁻ ρ, ∑ i : Fin d, ENNReal.ofReal
            (liuTail d hd lam hlam hsub (Real.exp (r * (t - ρ.2 i))))
            ∂sharedShiftSubcriticalDaryLaw d hd lam hlam hsub := by
          congr 1
          have h := lintegral_root_sum (sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub) 0
            (g := fun u => ENNReal.ofReal (liuTail d hd lam hlam hsub (Real.exp (r * (t - u)))))
            hTm
          simp only [zero_add] at h
          exact h.symm
      _ = ENNReal.ofReal (Real.exp (s * t)) * ∑ j ∈ Finset.range d,
            P {ω | Real.exp (r * t) < liuY d lam ω j} := by
          congr 1
          have hTi (i : Fin d) : Measurable fun ρ : Reproduction => ENNReal.ofReal
              (liuTail d hd lam hlam hsub (Real.exp (r * (t - ρ.2 i)))) :=
            hTm.comp ((measurable_pi_apply _).comp measurable_snd)
          rw [lintegral_finsetSum _ fun i _ => hTi i,
            ← Fin.sum_univ_eq_sum_range (fun j => P {ω | Real.exp (r * t) < liuY d lam ω j})]
          exact Finset.sum_congr rfl fun i _ => (measure_liuY_lt d hd lam hlam hsub t i).symm
  rw [key, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
  rfl

private theorem integrable_indExp_omega {c : ReproductionField → ℝ} (hc : Measurable c)
    (t : ℝ) : Integrable (fun ω => indExp (sharedShiftRhoMinus d lam) (sharedShiftRhoPlus d lam)
      (c ω) t) (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) := by
  have h : (fun ω => indExp (sharedShiftRhoMinus d lam) (sharedShiftRhoPlus d lam) (c ω) t) =
      {ω | Real.exp (sharedShiftRhoMinus d lam * t) < c ω}.indicator
        (fun _ => Real.exp (sharedShiftRhoPlus d lam * t)) := by
    funext ω
    by_cases hω : Real.exp (sharedShiftRhoMinus d lam * t) < c ω
    · rw [indExp_eq_ite, ite_eq_left hω, indicator_of_mem (show ω ∈ {ω | _ < c ω} from hω)]
    · rw [indExp_eq_ite, ite_eq_right hω, indicator_of_notMem (show ω ∉ {ω | _ < c ω} from hω)]
  rw [h]
  exact (integrable_const _).indicator (measurableSet_lt measurable_const hc)

private theorem integral_indExp_omega {c : ReproductionField → ℝ} (hc : Measurable c)
    (t : ℝ) : ∫ ω, indExp (sharedShiftRhoMinus d lam) (sharedShiftRhoPlus d lam) (c ω) t
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      Real.exp (sharedShiftRhoPlus d lam * t) *
        (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).real
          {ω | Real.exp (sharedShiftRhoMinus d lam * t) < c ω} := by
  have h : (fun ω => indExp (sharedShiftRhoMinus d lam) (sharedShiftRhoPlus d lam) (c ω) t) =
      {ω | Real.exp (sharedShiftRhoMinus d lam * t) < c ω}.indicator
        (fun _ => Real.exp (sharedShiftRhoPlus d lam * t)) := by
    funext ω
    by_cases hω : Real.exp (sharedShiftRhoMinus d lam * t) < c ω
    · rw [indExp_eq_ite, ite_eq_left hω, indicator_of_mem (show ω ∈ {ω | _ < c ω} from hω)]
    · rw [indExp_eq_ite, ite_eq_right hω, indicator_of_notMem (show ω ∉ {ω | _ < c ω} from hω)]
  rw [h, integral_indicator_const _ (measurableSet_lt measurable_const hc), smul_eq_mul,
    mul_comm]

private theorem liuG_eq (t : ℝ) :
    liuF d hd lam hlam hsub t - ∫ x, liuF d hd lam hlam hsub (t - x) *
        twoSidedExpDensity (1 - sharedShiftRhoPlus d lam) (lam + sharedShiftRhoPlus d lam) x =
      ∫ ω, liuPhi d lam t ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) := by
  rw [integral_liuF_conv d hd lam hlam hsub t]
  unfold liuPhi
  rw [integral_sub (integrable_indExp_omega d hd lam hlam hsub (measurable_liuS d lam) t)
      (integrable_finsetSum _ fun j _ =>
        integrable_indExp_omega d hd lam hlam hsub (measurable_liuY d lam j) t),
    integral_finsetSum _ fun j _ =>
      integrable_indExp_omega d hd lam hlam hsub (measurable_liuY d lam j) t,
    integral_indExp_omega d hd lam hlam hsub (measurable_liuS d lam) t,
    Finset.sum_congr rfl fun j _ =>
      integral_indExp_omega d hd lam hlam hsub (measurable_liuY d lam j) t,
    liuF, liuTail_eq_liuS, Finset.mul_sum]

private theorem lintegral_liuY_pair_lt_top {i j : ℕ} (hi : i < d) (hj : j < d) (hij : i ≠ j) :
    ∫⁻ ω, ENNReal.ofReal (liuY d lam ω i ^
        (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam - 1) * liuY d lam ω j)
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) < ⊤ := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set L := sharedShiftSubcriticalDaryLaw d hd lam hlam hsub
  set r := sharedShiftRhoMinus d lam
  set s := sharedShiftRhoPlus d lam
  set α := s / r with hαdef
  set R := subcriticalLiuLimit d lam
  have hs0 : 0 < s := hr0.trans hrs
  have hα1 : 1 < α := by rw [hαdef, lt_div_iff₀ hr0]; linarith
  have hRm : Measurable R := measurable_additiveMartingaleLimit _
  set c : Reproduction → ℕ → ℝ := fun ρ k => Real.exp (r * ρ.2 k) with hc
  have hcpos (ρ : Reproduction) (k : ℕ) : 0 < c ρ k := Real.exp_pos _
  have hcm (k : ℕ) : Measurable fun ρ : Reproduction => c ρ k :=
    Real.measurable_exp.comp (measurable_const.mul ((measurable_pi_apply k).comp measurable_snd))
  -- the moment of order `α - 1`
  set q₀ := max ((α + 1) / 2) (α - 1 / 2) with hq₀
  have hq1 : 1 < q₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hqα : q₀ < α := max_lt (by linarith) (by linarith)
  have hq₀' : α - 1 ≤ q₀ := le_trans (by linarith) (le_max_right _ _)
  obtain ⟨X₀, hX₀⟩ := exists_lintegral_rpow_subcriticalLiuLimit_le d hd lam hlam hsub hq1 hqα
  have hRα : ∫⁻ ω, ENNReal.ofReal (R ω ^ (α - 1)) ∂P < ⊤ := by
    calc ∫⁻ ω, ENNReal.ofReal (R ω ^ (α - 1)) ∂P ≤ ∫⁻ ω, (1 + ENNReal.ofReal (R ω ^ q₀)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_subcriticalLiuLimit_nonneg d hd lam hlam hsub] with ω hω
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hω _)]
          apply ENNReal.ofReal_le_ofReal
          rcases le_or_gt (R ω) 1 with h | h
          · have := Real.rpow_le_one hω h (by linarith : (0 : ℝ) ≤ α - 1)
            have := Real.rpow_nonneg hω q₀
            linarith
          · have := Real.rpow_le_rpow_of_exponent_le h.le hq₀'
            linarith
      _ = 1 + ∫⁻ ω, ENNReal.ofReal (R ω ^ q₀) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 + ENNReal.ofReal X₀ := add_le_add le_rfl hX₀
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩
  have hR1 : ∫⁻ ω, ENNReal.ofReal (R ω) ∂P = 1 := lintegral_subcriticalLiuLimit d hd lam hlam hsub
  -- the weight factor
  have hcount := sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub
  have hroot : ∫⁻ ρ, ∑ k : Fin d, ENNReal.ofReal (c ρ k ^ α) ∂L = 1 := by
    have h := lintegral_root_sum hcount 0 (g := fun u => ENNReal.ofReal (Real.exp (s * u)))
      (by fun_prop)
    simp only [zero_add] at h
    have hE := exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub (θ := s) (Or.inr rfl)
    rw [exponentialIntensity] at hE
    rw [← hE, ← h]
    refine lintegral_congr fun ρ => Finset.sum_congr rfl fun k _ => ?_
    rw [hc, ← Real.exp_mul]
    congr 2
    rw [hαdef]
    field_simp
  have hcw : ∫⁻ ρ, ENNReal.ofReal (c ρ i ^ (α - 1) * c ρ j) ∂L ≤ 1 := by
    rw [← hroot]
    refine lintegral_mono fun ρ => ?_
    have hci := (hcpos ρ i).le
    have hcj := (hcpos ρ j).le
    have hle : c ρ i ^ (α - 1) * c ρ j ≤ c ρ i ^ α + c ρ j ^ α := by
      rcases le_total (c ρ i) (c ρ j) with h | h
      · calc c ρ i ^ (α - 1) * c ρ j ≤ c ρ j ^ (α - 1) * c ρ j :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hci h (by linarith)) hcj
          _ = c ρ j ^ α := by
              rw [Real.rpow_sub_one (hcpos ρ j).ne', div_mul_cancel₀ _ (hcpos ρ j).ne']
          _ ≤ c ρ i ^ α + c ρ j ^ α := le_add_of_nonneg_left (Real.rpow_nonneg hci _)
      · calc c ρ i ^ (α - 1) * c ρ j ≤ c ρ i ^ (α - 1) * c ρ i :=
              mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hci _)
          _ = c ρ i ^ α := by
              rw [Real.rpow_sub_one (hcpos ρ i).ne', div_mul_cancel₀ _ (hcpos ρ i).ne']
          _ ≤ c ρ i ^ α + c ρ j ^ α := le_add_of_nonneg_right (Real.rpow_nonneg hcj _)
    have hne : (⟨i, hi⟩ : Fin d) ≠ ⟨j, hj⟩ := fun h => hij (Fin.mk.inj h)
    calc ENNReal.ofReal (c ρ i ^ (α - 1) * c ρ j) ≤
          ENNReal.ofReal (c ρ i ^ α) + ENNReal.ofReal (c ρ j ^ α) := by
          rw [← ENNReal.ofReal_add (Real.rpow_nonneg hci _) (Real.rpow_nonneg hcj _)]
          exact ENNReal.ofReal_le_ofReal hle
      _ = ∑ k ∈ ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin d)), ENNReal.ofReal (c ρ k ^ α) := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ k : Fin d, ENNReal.ofReal (c ρ k ^ α) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  -- factorization over the independent root subfields
  have hg : Measurable fun ρ : Reproduction => ENNReal.ofReal (c ρ i ^ (α - 1) * c ρ j) :=
    (((hcm i).pow_const _).mul (hcm j)).ennreal_ofReal
  have hh₁ : Measurable fun ω => ENNReal.ofReal (R ω ^ (α - 1)) :=
    (hRm.pow_const _).ennreal_ofReal
  have hh₂ : Measurable fun ω => ENNReal.ofReal (R ω) := hRm.ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (liuY d lam ω i ^ (α - 1) * liuY d lam ω j) ∂P
      = ∫⁻ ω, ENNReal.ofReal (c (ω []) i ^ (α - 1) * c (ω []) j) *
          (ENNReal.ofReal (R (subfield ω (i + 1)) ^ (α - 1)) *
            ENNReal.ofReal (R (subfield ω (j + 1)))) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_subcriticalLiuLimit_subfield_nonneg d hd lam hlam hsub] with ω hω
        simp only [liuY]
        rw [Real.mul_rpow (Real.exp_pos _).le (hω (i + 1)), mul_mul_mul_comm,
          ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
            (Real.exp_pos _).le),
          ENNReal.ofReal_mul (Real.rpow_nonneg (hω (i + 1)) _)]
    _ = (∫⁻ ρ, ENNReal.ofReal (c ρ i ^ (α - 1) * c ρ j) ∂L) *
          ((∫⁻ ω, ENNReal.ofReal (R ω ^ (α - 1)) ∂P) * ∫⁻ ω, ENNReal.ofReal (R ω) ∂P) :=
        lintegral_root_pair_nat hcount (g := fun ρ => ENNReal.ofReal (c ρ i ^ (α - 1) * c ρ j))
          hg (h₁ := fun ω => ENNReal.ofReal (R ω ^ (α - 1))) hh₁
          (h₂ := fun ω => ENNReal.ofReal (R ω)) hh₂ hi hj hij
    _ < ⊤ := by
        rw [hR1, mul_one]
        exact ENNReal.mul_lt_top (lt_of_le_of_lt hcw ENNReal.one_lt_top) hRα

private theorem integrable_liuPhi :
    Integrable (Function.uncurry (liuPhi d lam))
      (volume.prod (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub))) := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set r := sharedShiftRhoMinus d lam
  set s := sharedShiftRhoPlus d lam
  have hs0 : 0 < s := hr0.trans hrs
  have hα1 : 1 < s / r := by rw [lt_div_iff₀ hr0]; linarith
  have hd0 : 0 < d := by omega
  have h1 : Measurable fun p : ℝ × ReproductionField => indExp r s (liuS d lam p.2) p.1 :=
    measurable_indExp_comp r s ((measurable_liuS d lam).comp measurable_snd) measurable_fst
  have h2 : Measurable fun p : ℝ × ReproductionField =>
      ∑ j ∈ Finset.range d, indExp r s (liuY d lam p.2 j) p.1 :=
    Finset.measurable_sum _ fun j _ =>
      measurable_indExp_comp r s ((measurable_liuY d lam j).comp measurable_snd) measurable_fst
  have hmeas : Measurable (Function.uncurry (liuPhi d lam)) := h1.sub h2
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  show ∫⁻ p, ‖Function.uncurry (liuPhi d lam) p‖ₑ ∂(volume.prod P) < ⊤
  rw [lintegral_prod_symm _ hmeas.enorm.aemeasurable]
  set K := s / r * (d : ℝ) ^ (s / r - 1) + 1 with hK
  have hK0 : 0 ≤ K := add_nonneg (mul_nonneg (div_nonneg hs0.le hr0.le)
    (Real.rpow_nonneg (Nat.cast_nonneg d) _)) zero_le_one
  have hYm (i j : ℕ) : Measurable fun ω =>
      ENNReal.ofReal (liuY d lam ω i ^ (s / r - 1) * liuY d lam ω j) :=
    (((measurable_liuY d lam i).pow_const _).mul (measurable_liuY d lam j)).ennreal_ofReal
  calc ∫⁻ ω, ∫⁻ t, ‖Function.uncurry (liuPhi d lam) (t, ω)‖ₑ ∂volume ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (K * (∑ i ∈ Finset.range d, ∑ j ∈ (Finset.range d).erase i,
          liuY d lam ω i ^ (s / r - 1) * liuY d lam ω j) / s) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_liuY_nonneg d hd lam hlam hsub] with ω hω
        calc ∫⁻ t, ‖Function.uncurry (liuPhi d lam) (t, ω)‖ₑ ∂volume
            = ∫⁻ t, ENNReal.ofReal |liuPhi d lam t ω| ∂volume :=
              lintegral_congr fun t => Real.enorm_eq_ofReal_abs _
          _ ≤ _ := lintegral_abs_defect_le hr0 hs0 hα1.le hd0 (liuY d lam ω) hω
    _ = ∫⁻ ω, ENNReal.ofReal (K / s) * ∑ i ∈ Finset.range d, ∑ j ∈ (Finset.range d).erase i,
          ENNReal.ofReal (liuY d lam ω i ^ (s / r - 1) * liuY d lam ω j) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_liuY_nonneg d hd lam hlam hsub] with ω hω
        rw [mul_div_right_comm, ENNReal.ofReal_mul (div_nonneg hK0 hs0.le),
          ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (Real.rpow_nonneg (hω i) _) (hω j))]
        congr 1
        exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg
          (fun j _ => mul_nonneg (Real.rpow_nonneg (hω i) _) (hω j))
    _ = ENNReal.ofReal (K / s) * ∑ i ∈ Finset.range d, ∑ j ∈ (Finset.range d).erase i,
          ∫⁻ ω, ENNReal.ofReal (liuY d lam ω i ^ (s / r - 1) * liuY d lam ω j) ∂P := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
            Finset.measurable_sum _ fun j _ => hYm i j),
          lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hYm i j]
        congr 1
        exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun j _ => hYm i j
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun i hi =>
          ENNReal.sum_lt_top.mpr fun j hj => ?_)
        exact lintegral_liuY_pair_lt_top d hd lam hlam hsub (Finset.mem_range.mp hi)
          (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm

private theorem ae_integral_liuPhi :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      ∫ t, liuPhi d lam t ω = liuDefect d lam ω / sharedShiftRhoPlus d lam := by
  obtain ⟨hr0, hrs, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  filter_upwards [ae_liuY_nonneg d hd lam hlam hsub] with ω hω
  exact integral_defect hr0 (hr0.trans hrs) d (liuY d lam ω) hω

private theorem integral_liuG :
    ∫ t, (∫ ω, liuPhi d lam t ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) =
      (∫ ω, liuDefect d lam ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) /
        sharedShiftRhoPlus d lam := by
  rw [integral_integral_swap (integrable_liuPhi d hd lam hlam hsub),
    integral_congr_ae (ae_integral_liuPhi d hd lam hlam hsub), integral_div]

end LiuTail

/-- The renewal defect `(Σ_j C_j R_j)^α - Σ_j (C_j R_j)^α` of the Liu limit is integrable
([JelenkovicOlvera2012], proof of Theorem 4.2: integrability of the combined numerator). -/
private theorem integrable_subcriticalLiuDefect (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    Integrable (fun ω : ReproductionField =>
      (∑ j ∈ Finset.range d, Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
          subcriticalLiuLimit d lam (subfield ω (j + 1))) ^
            (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) -
        ∑ j ∈ Finset.range d, (Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
          subcriticalLiuLimit d lam (subfield ω (j + 1))) ^
            (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam))
      (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) := by
  obtain ⟨hr0, hrs, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have h1 := (integrable_liuPhi d hd lam hlam hsub).integral_prod_right
  refine (h1.const_mul (sharedShiftRhoPlus d lam)).congr ?_
  filter_upwards [ae_integral_liuPhi d hd lam hlam hsub] with ω hω
  show sharedShiftRhoPlus d lam * ∫ t, liuPhi d lam t ω = liuDefect d lam ω
  rw [hω, mul_div_cancel₀ _ (hr0.trans hrs).ne']

private theorem tendsto_liuF (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    Tendsto (liuF d hd lam hlam hsub) atTop (𝓝 (subcriticalLiuConstant d hd lam hlam hsub)) := by
  obtain ⟨hr0, hrs, hs1, -, hab⟩ := subcriticalDary_roots d hd hlam hsub
  have hs0 : 0 < sharedShiftRhoPlus d lam := hr0.trans hrs
  have ha : 0 < 1 - sharedShiftRhoPlus d lam := by linarith
  obtain ⟨h, hh0, hhb, hhs⟩ : ∃ h : ℝ, 0 < h ∧
      h < (lam + sharedShiftRhoPlus d lam) - (1 - sharedShiftRhoPlus d lam) ∧
      h < sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam := by
    refine ⟨min ((lam + sharedShiftRhoPlus d lam) - (1 - sharedShiftRhoPlus d lam))
      (sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam) / 2, ?_, ?_, ?_⟩
    · have := lt_min (show (0 : ℝ) < (lam + sharedShiftRhoPlus d lam) -
          (1 - sharedShiftRhoPlus d lam) by linarith)
        (show (0 : ℝ) < sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam by linarith)
      linarith
    · have := min_le_left ((lam + sharedShiftRhoPlus d lam) - (1 - sharedShiftRhoPlus d lam))
        (sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam)
      have := lt_min (show (0 : ℝ) < (lam + sharedShiftRhoPlus d lam) -
          (1 - sharedShiftRhoPlus d lam) by linarith)
        (show (0 : ℝ) < sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam by linarith)
      linarith
    · have := min_le_right ((lam + sharedShiftRhoPlus d lam) - (1 - sharedShiftRhoPlus d lam))
        (sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam)
      have := lt_min (show (0 : ℝ) < (lam + sharedShiftRhoPlus d lam) -
          (1 - sharedShiftRhoPlus d lam) by linarith)
        (show (0 : ℝ) < sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam by linarith)
      linarith
  obtain ⟨q, hq1, hqα, hqh⟩ : ∃ q : ℝ, 1 < q ∧
      q < sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam ∧
      sharedShiftRhoMinus d lam * q = sharedShiftRhoPlus d lam - h := by
    refine ⟨(sharedShiftRhoPlus d lam - h) / sharedShiftRhoMinus d lam, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hr0]
      linarith
    · exact div_lt_div_of_pos_right (by linarith) hr0
    · field_simp
  obtain ⟨X, hX⟩ := exists_lintegral_rpow_subcriticalLiuLimit_le d hd lam hlam hsub hq1 hqα
  have hGint : Integrable fun t => liuF d hd lam hlam hsub t -
      ∫ x, liuF d hd lam hlam hsub (t - x) *
        twoSidedExpDensity (1 - sharedShiftRhoPlus d lam) (lam + sharedShiftRhoPlus d lam) x := by
    have h1 := (integrable_liuPhi d hd lam hlam hsub).integral_prod_left
    refine h1.congr (ae_of_all _ fun t => ?_)
    exact (liuG_eq d hd lam hlam hsub t).symm
  have hF := tendsto_of_twoSided_renewal ha hab (measurable_liuF d hd lam hlam hsub)
    (liuF_nonneg d hd lam hlam hsub) hh0 hhb
    (liuF_le d hd lam hlam hsub (h := h) (by linarith) (by linarith) hqh hX) hs0.le
    (liuF_anti d hd lam hlam hsub) hGint
  have hI : ∫ ω, liuDefect d lam ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ∫ ω, ((∑ j ∈ Finset.range d, Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
        subcriticalLiuLimit d lam (subfield ω (j + 1))) ^
          (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) -
      ∑ j ∈ Finset.range d, (Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
        subcriticalLiuLimit d lam (subfield ω (j + 1))) ^
          (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam))
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) := by
    simp only [liuDefect]
  have hval : (1 / (1 - sharedShiftRhoPlus d lam) - 1 / (lam + sharedShiftRhoPlus d lam))⁻¹ *
      ∫ t, (liuF d hd lam hlam hsub t - ∫ x, liuF d hd lam hlam hsub (t - x) *
        twoSidedExpDensity (1 - sharedShiftRhoPlus d lam) (lam + sharedShiftRhoPlus d lam) x) =
      subcriticalLiuConstant d hd lam hlam hsub := by
    rw [integral_congr_ae (ae_of_all _ fun t => liuG_eq d hd lam hlam hsub t),
      integral_liuG d hd lam hlam hsub, hI, subcriticalLiuConstant, inv_mul_eq_div, div_div]
  rwa [hval] at hF

/-- Liu's tail of the normalized ρ₋-martingale limit ([AidekonHuZindy2013], (8.18), via
[JelenkovicOlvera2012], Theorem 4.2): with `α = ρ₊ / ρ₋`, `t^α P(R > t) → H`, `H` the JOC
constant `subcriticalLiuConstant`. -/
theorem tendsto_rpow_mul_subcriticalLiuLimit_tail (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    Tendsto (fun t : ℝ => t ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
        (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).real
          {ω | t < subcriticalLiuLimit d lam ω})
      atTop (𝓝 (subcriticalLiuConstant d hd lam hlam hsub)) := by
  obtain ⟨hr0, -, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hlog : Tendsto (fun t : ℝ => Real.log t / sharedShiftRhoMinus d lam) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const hr0
  refine ((tendsto_liuF d hd lam hlam hsub).comp hlog).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, liuF, liuTail]
  rw [show sharedShiftRhoMinus d lam * (Real.log t / sharedShiftRhoMinus d lam) = Real.log t by
    field_simp, Real.exp_log ht, Real.rpow_def_of_pos ht]
  congr 2
  ring

/-- JOC's Liu constant is strictly positive: every root weight is positive, `d ≥ 2`, and the
first two subfields have positive Liu limits with positive probability, so strict superadditivity
of `x ↦ x^α` applies ([JelenkovicOlvera2012], Theorem 4.2, positivity clause). -/
theorem subcriticalLiuConstant_pos (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    0 < subcriticalLiuConstant d hd lam hlam hsub := by
  obtain ⟨hr0, hrs, hs1, -, hab⟩ := subcriticalDary_roots d hd hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set R := subcriticalLiuLimit d lam
  have hs0 : 0 < sharedShiftRhoPlus d lam := hr0.trans hrs
  have hα1 : 1 < sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam := by
    rw [lt_div_iff₀ hr0]
    linarith
  have hμ : 0 < 1 / (1 - sharedShiftRhoPlus d lam) - 1 / (lam + sharedShiftRhoPlus d lam) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hab)
  unfold subcriticalLiuConstant
  refine div_pos ?_ (mul_pos hs0 hμ)
  have hnn : 0 ≤ᵐ[P] fun ω : ReproductionField =>
      (∑ j ∈ Finset.range d, Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
          R (subfield ω (j + 1))) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) -
        ∑ j ∈ Finset.range d, (Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
          R (subfield ω (j + 1))) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) := by
    filter_upwards [ae_liuY_nonneg d hd lam hlam hsub] with ω hω
    exact sub_nonneg.mpr (sum_rpow_le hα1.le d (liuY d lam ω) hω)
  rw [integral_pos_iff_support_of_nonneg_ae hnn
    (integrable_subcriticalLiuDefect d hd lam hlam hsub)]
  have hRm : Measurable R := measurable_additiveMartingaleLimit _
  set A := {ω : ReproductionField | 0 < R ω} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hRm
  have hApos : 0 < P A := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ P A) with h0 | h0
    · exfalso
      have hz : ∫⁻ ω, ENNReal.ofReal (R ω) ∂P = 0 := by
        rw [lintegral_eq_zero_iff hRm.ennreal_ofReal]
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0.symm] with ω hω
        simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero]
        exact not_lt.mp hω
      rw [lintegral_subcriticalLiuLimit d hd lam hlam hsub] at hz
      exact one_ne_zero hz
    · exact h0
  set E := {ω : ReproductionField | 0 < R (subfield ω 1) ∧ 0 < R (subfield ω 2)} with hE
  have hEm : MeasurableSet E :=
    (measurableSet_lt measurable_const (hRm.comp (measurable_subfield 1))).inter
      (measurableSet_lt measurable_const (hRm.comp (measurable_subfield 2)))
  have hEval : P E = P A * P A := by
    calc P E = ∫⁻ ω, E.indicator 1 ω ∂P := (lintegral_indicator_one hEm).symm
      _ = ∫⁻ ω, (fun _ : Reproduction => (1 : ℝ≥0∞)) (ω []) *
            (A.indicator 1 (subfield ω (0 + 1)) * A.indicator 1 (subfield ω (1 + 1))) ∂P := by
          refine lintegral_congr fun ω => ?_
          by_cases h1 : 0 < R (subfield ω 1) <;> by_cases h2 : 0 < R (subfield ω 2) <;>
            simp [Set.indicator, hE, hA, h1, h2]
      _ = (∫⁻ ρ, (fun _ : Reproduction => (1 : ℝ≥0∞)) ρ
            ∂sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) *
            ((∫⁻ ω, A.indicator 1 ω ∂P) * ∫⁻ ω, A.indicator 1 ω ∂P) :=
          lintegral_root_pair_nat (sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub)
            (g := fun _ => (1 : ℝ≥0∞)) measurable_const (h₁ := A.indicator 1)
            (measurable_one.indicator hAm) (h₂ := A.indicator 1)
            (measurable_one.indicator hAm) (by omega) (by omega) (by omega)
      _ = P A * P A := by
          rw [lintegral_indicator_one hAm]
          simp
  have hEpos : 0 < P E := by
    rw [hEval]
    exact ENNReal.mul_pos hApos.ne' hApos.ne'
  refine lt_of_lt_of_le hEpos (measure_mono_ae ?_)
  filter_upwards [ae_liuY_nonneg d hd lam hlam hsub] with ω hω hωE
  have h0 : 0 < liuY d lam ω 0 := mul_pos (Real.exp_pos _) hωE.1
  have h1 : 0 < liuY d lam ω 1 := mul_pos (Real.exp_pos _) hωE.2
  have := sum_rpow_lt hα1 hd (liuY d lam ω) hω h0 h1
  exact (sub_pos.mpr this).ne'

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
