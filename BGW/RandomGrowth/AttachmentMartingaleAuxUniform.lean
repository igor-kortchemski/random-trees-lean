/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.AttachmentMartingaleAuxEnergy
public import BGW.RandomGrowth.AttachmentMartingaleAuxDiagonal
public import BGW.RandomGrowth.AttachmentMartingaleAuxRows
import BGW.RandomGrowth.AttachmentMartingaleAuxFinite
import BGW.RandomGrowth.AttachmentMartingaleAuxUpper
import Mathlib.Algebra.Order.Chebyshev

/-!
# Bounding the energy of the triangular correction

Predict the next martingale value by using the next coefficients with the current
observables. The error only involves observable increments.
-/

public section

namespace BGW.RandomGrowth.AttachmentMartingale

open MeasureTheory Filter
open scoped Classical BigOperators

private theorem square_mean_sum_le {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Finset I) (u : I → ℝ) (f : I → Ω → ℝ) (hf : ∀ i ∈ B, MemLp (f i) 2 μ) :
    (∫ ω, (∑ i ∈ B, u i * f i ω) ^ 2 ∂μ) ≤
      (B.card : ℝ) * ∑ i ∈ B, (u i) ^ 2 * ∫ ω, f i ω ^ 2 ∂μ := by
  have hg : MemLp (fun ω => ∑ i ∈ B, u i * f i ω) 2 μ :=
    memLp_finsetSum B (fun i hi => (hf i hi).const_mul _)
  have hI (i : I) (hi : i ∈ B) : Integrable (fun ω => u i ^ 2 * f i ω ^ 2) μ :=
    (hf i hi).integrable_sq.const_mul _
  calc
    _ ≤ ∫ ω, (B.card : ℝ) * ∑ i ∈ B, (u i) ^ 2 * f i ω ^ 2 ∂μ := by
      apply integral_mono hg.integrable_sq
        ((integrable_finsetSum B hI).const_mul _)
      intro ω
      simpa only [mul_pow] using sq_sum_le_card_mul_sum_sq (s := B)
        (f := fun i => u i * f i ω)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ hI]
      simp only [integral_const_mul]

private theorem successor_diagonal_bound (τ : DecoratedTree) :
    PowerLogBound (fun m => paperDiagonal τ.weight (m + 1)) (-attachmentExponent τ) := by
  obtain ⟨_, C, _, hC, h⟩ := (diagonal_estimates τ).1
  apply PowerLogBound.of_bound hC
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  rw [abs_of_pos (paperDiagonal_positive τ _ (by omega))]
  refine (h _ (by omega)).2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [Nat.cast_succ]
  exact Real.rpow_le_rpow_of_nonpos hm₀ (by linarith) (by
    have := one_le_attachmentExponent τ
    linarith)

private theorem fixed_sum_energy_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Finset DecoratedTree) (u : ℕ → DecoratedTree → ℝ) (τ : DecoratedTree) (s : ℕ)
    (X : DecoratedTree → ℕ → Ω → ℝ)
    (hac : ∀ σ ∈ B, PowerLogBound (fun m => u m σ) 0)
    (hmem : ∀ σ n, MemLp (X σ n) 2 μ)
    (hinc : ∀ σ ∈ B, PowerLogBound
      (fun m => ∫ ω, (X σ (m - s + 1) ω - X σ (m - s) ω) ^ 2 ∂μ)
      (2 * attachmentExponent τ - 3 / 2)) :
    PowerLogBound (fun m => ∫ ω, (paperDiagonal τ.weight (m + 1) *
      ∑ σ ∈ B, u (m + 1) σ * (X σ (m - s + 1) ω - X σ (m - s) ω)) ^ 2 ∂μ) (-3 / 2) := by
  let δ (σ : DecoratedTree) (n : ℕ) (ω : Ω) := X σ (n + 1) ω - X σ n ω
  let d (m : ℕ) := ∑ σ ∈ B, u (m + 1) σ ^ 2 * ∫ ω, δ σ (m - s) ω ^ 2 ∂μ
  have hd : PowerLogBound d (2 * attachmentExponent τ - 3 / 2) := by
    apply PowerLogBound.sum
    intro σ hσ
    have hc := (hac σ hσ).shift
    simpa only [zero_add, ← pow_two] using (hc.mul hc).mul (hinc σ hσ)
  have ha := successor_diagonal_bound τ
  have hh := (ha.mul ha).mul ((PowerLogBound.const (B.card : ℝ)).mul hd)
  rw [zero_add, show -attachmentExponent τ + -attachmentExponent τ +
    (2 * attachmentExponent τ - 3 / 2) = (-3 / 2 : ℝ) by ring] at hh
  apply hh.of_nonneg_le
  apply Eventually.of_forall
  intro m
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  simp only [mul_pow, integral_const_mul, ← pow_two]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact square_mean_sum_le B (u (m + 1)) (fun σ => δ σ (m - s))
    (fun σ _ => (hmem σ (m - s + 1)).sub (hmem σ (m - s)))

/-- Square-increment power bounds for the observables give a uniform second moment for the
triangular martingale. -/
theorem triangular_martingale_secondMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : DecoratedTree → ℕ → Ω → ℝ) (s : ℕ) (τ : DecoratedTree)
    (a : ℕ → DecoratedTree → DecoratedTree →₀ ℝ)
    (ha : ∀ n ρ σ, a n ρ σ ≠ 0 → σ < ρ)
    (hac : ∀ σ, PowerLogBound (fun m => a m τ σ) 0)
    (had : ∀ σ, StronglyAdapted F (X σ))
    (hmem : ∀ σ n, MemLp (X σ n) 2 μ)
    (hinc : ∀ σ, PowerLogBound
      (fun m => ∫ ω, (X σ (m - s + 1) ω - X σ (m - s) ω) ^ 2 ∂μ)
      (2 * attachmentExponent σ - 3 / 2))
    (hM : Martingale (fun n ω => paperDiagonal τ.weight (s + n) *
      (X τ n ω - ∑ σ ∈ (a (s + n) τ).support, a (s + n) τ σ * X σ n ω)) F μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (∫ ω, (paperDiagonal τ.weight (s + n) *
        (X τ n ω - ∑ σ ∈ (a (s + n) τ).support, a (s + n) τ σ * X σ n ω)) ^ 2 ∂μ) ≤ C := by
  let T := (finite_predecessors τ).toFinset
  let B := insert τ T
  have hτ : τ ∉ T := fun h => (lt_irrefl τ) ((finite_predecessors τ).mem_toFinset.mp h)
  have hsub (m : ℕ) : (a m τ).support ⊆ T := fun σ h =>
    (finite_predecessors τ).mem_toFinset.mpr (ha m τ σ (Finsupp.mem_support_iff.mp h))
  let u (m : ℕ) (σ : DecoratedTree) : ℝ := if σ = τ then 1 else -(a m τ σ)
  have hsum (m : ℕ) (f : DecoratedTree → ℝ) :
      (∑ σ ∈ B, u m σ * f σ) = f τ - ∑ σ ∈ (a m τ).support, a m τ σ * f σ := by
    dsimp only [B]
    rw [Finset.sum_insert hτ, show u m τ = 1 from ite_eq_left rfl, one_mul]
    have he : (∑ σ ∈ T, u m σ * f σ) = ∑ σ ∈ T, -(a m τ σ * f σ) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      have hne : σ ≠ τ := fun he => hτ (he ▸ hσ)
      simp only [u, ite_eq_right hne, neg_mul]
    rw [he, Finset.sum_neg_distrib, ← Finset.sum_subset (hsub m), sub_eq_add_neg]
    intro σ _ hz
    rw [Finsupp.notMem_support_iff.mp hz, zero_mul]
  let M (n : ℕ) (ω : Ω) := paperDiagonal τ.weight (s + n) *
    (X τ n ω - ∑ σ ∈ (a (s + n) τ).support, a (s + n) τ σ * X σ n ω)
  let G (n : ℕ) (ω : Ω) := paperDiagonal τ.weight (s + n + 1) *
    (∑ σ ∈ B, u (s + n + 1) σ * X σ n ω)
  have hMmem (n : ℕ) : MemLp (M n) 2 μ := by
    have hsum := memLp_finsetSum (a (s + n) τ).support (fun σ _ =>
      (hmem σ n).const_mul (a (s + n) τ σ))
    exact ((hmem τ n).sub hsum).const_mul (paperDiagonal τ.weight (s + n))
  have hGmem (n : ℕ) : MemLp (G n) 2 μ := by
    have hsum := memLp_finsetSum B (fun σ _ => (hmem σ n).const_mul (u (s + n + 1) σ))
    exact hsum.const_mul (paperDiagonal τ.weight (s + n + 1))
  have hGad (n : ℕ) : StronglyMeasurable[F n] (G n) := by
    have hh : StronglyMeasurable[F n] (∑ σ ∈ B, u (s + n + 1) σ • X σ n) :=
      Finset.stronglyMeasurable_sum _ (fun σ _ => (had σ n).const_smul _)
    convert hh.const_smul (paperDiagonal τ.weight (s + n + 1)) using 1
    funext ω
    simp only [G, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  let E (n : ℕ) := ∫ ω, (M (n + 1) ω - M n ω) ^ 2 ∂μ
  have hu (σ : DecoratedTree) : PowerLogBound (fun m => u m σ) 0 := by
    by_cases hσ : σ = τ
    · simpa only [u, ite_eq_left hσ] using PowerLogBound.const 1
    · simpa only [u, ite_eq_right hσ, PowerLogBound, abs_neg] using hac σ
  have hi (σ : DecoratedTree) (hσ : σ ∈ B) :
      attachmentExponent σ ≤ attachmentExponent τ := by
    rcases Finset.mem_insert.mp hσ with rfl | hσ
    · rfl
    · exact attachmentExponent_le ((finite_predecessors τ).mem_toFinset.mp hσ)
  have hEnergy := fixed_sum_energy_power B u τ s X (fun σ _ => hu σ) hmem
    (fun σ hσ => (hinc σ).weaken (by linarith [hi σ hσ]))
  have hE : PowerLogBound (fun m => E (m - s)) (-3 / 2) := by
    apply hEnergy.of_nonneg_le
    filter_upwards [eventually_ge_atTop s] with m hm
    let n := m - s
    have hn : s + n = m := Nat.add_sub_of_le hm
    refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
    have horth := martingale_prediction_energy hM n (hMmem n) (hMmem (n + 1))
      (G n) (hGmem n) (hGad n)
    have hle : E n ≤ ∫ ω, (M (n + 1) ω - G n ω) ^ 2 ∂μ := by
      rw [horth]
      exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))
    refine hle.trans_eq (integral_congr_ae (Eventually.of_forall (fun ω => ?_)))
    have h₁ : s + (n + 1) = m + 1 := by omega
    have h' := hsum (m + 1) (fun σ => X σ (n + 1) ω)
    have hMw : M (n + 1) ω = paperDiagonal τ.weight (m + 1) *
        ∑ σ ∈ B, u (m + 1) σ * X σ (n + 1) ω := by
      dsimp only [M]
      rw [h₁, h']
    change (M (n + 1) ω - G n ω) ^ 2 = _
    dsimp only [G]
    rw [hMw, hn, ← mul_sub, ← Finset.sum_sub_distrib]
    apply congrArg (fun y : ℝ => (paperDiagonal τ.weight (m + 1) * y) ^ 2)
    exact Finset.sum_congr rfl (fun σ _ => (mul_sub _ _ _).symm)
  have hEs : Summable E := by
    have he := (summable_nat_add_iff s).mpr (hE.summable (by norm_num))
    simpa only [Nat.add_sub_cancel] using he
  exact martingale_secondMoment_le hM hMmem hEs

/-- A finite degree-weighted comparison transfers the upper mean bounds to square increments. -/
theorem power_bound_of_graft_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : DecoratedTree → ℕ → Ω → ℝ) (s : ℕ) (τ : DecoratedTree) (hτ : 1 < τ.weight)
    (c : DecoratedTree →₀ ℝ) (hc : ∀ σ ∈ c.support, σ.weight ≤ 2 * τ.weight - 1)
    (hmean : ∀ σ, PowerLogBound (fun m => ∫ ω, X σ (m - s) ω ∂μ) (attachmentExponent σ))
    (hstep : ∀ n,
      (∫ ω, (X τ (n + 1) ω - X τ n ω) ^ 2 ∂μ) ≤
        (2 * (s + n : ℝ) - 2)⁻¹ * ∑ σ ∈ c.support, c σ * ∫ ω, X σ n ω ∂μ) :
    PowerLogBound (fun m => ∫ ω, (X τ (m - s + 1) ω - X τ (m - s) ω) ^ 2 ∂μ)
      ((τ.weight : ℝ) - 3 / 2) := by
  have hs : PowerLogBound (fun m => ∑ σ ∈ c.support, c σ * ∫ ω, X σ (m - s) ω ∂μ)
      ((τ.weight : ℝ) - 1 / 2) := by
    apply PowerLogBound.sum
    intro σ hσ
    have hp : attachmentExponent σ ≤ (τ.weight : ℝ) - 1 / 2 := by
      have hτ' : (2 : ℝ) ≤ τ.weight := by exact_mod_cast hτ
      unfold attachmentExponent
      split_ifs
      · linarith
      · have hc' : (σ.weight : ℝ) + 1 ≤ 2 * (τ.weight : ℝ) := by
          exact_mod_cast (show σ.weight + 1 ≤ 2 * τ.weight by have := hc σ hσ; omega)
        linarith
    have h := (PowerLogBound.const (c σ)).mul ((hmean σ).weaken hp)
    simpa only [zero_add] using h
  have h := inverse_totalDegree_bound.mul hs
  rw [show (-1 : ℝ) + ((τ.weight : ℝ) - 1 / 2) = (τ.weight : ℝ) - 3 / 2 by ring] at h
  apply h.of_nonneg_le
  filter_upwards [eventually_ge_atTop s] with m hm
  constructor
  · exact integral_nonneg (fun _ => sq_nonneg _)
  have he : (s : ℝ) + ((m - s : ℕ) : ℝ) = m := by exact_mod_cast (Nat.add_sub_of_le hm)
  simpa only [he] using hstep (m - s)

/-- Integrating the total-degree process gives a linear mean bound in absolute time. -/
theorem totalDegree_mean_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : ℕ) (hs : 2 ≤ s) (X : ℕ → Ω → ℝ)
    (hX : ∀ n, ∀ᵐ ω ∂μ, X n ω = 2 * (s + n : ℝ) - 2) :
    PowerLogBound (fun m => ∫ ω, X (m - s) ω ∂μ) 1 := by
  apply PowerLogBound.of_bound (show (0 : ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop s] with m hm
  have he : (s : ℝ) + ((m - s : ℕ) : ℝ) = m := by exact_mod_cast (Nat.add_sub_of_le hm)
  have h₂ : (2 : ℝ) ≤ m := by exact_mod_cast hs.trans hm
  have hn : 0 ≤ 2 * (m : ℝ) - 2 := by linarith
  rw [integral_congr_ae (hX (m - s)), he, integral_const, probReal_univ,
    one_smul, abs_of_nonneg hn, Real.rpow_one]
  linarith

/-- Total degree has constant increments, which satisfy the square increment bound at
exponent one half. -/
theorem totalDegree_increment_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : ℕ) (X : ℕ → Ω → ℝ)
    (hX : ∀ n, ∀ᵐ ω ∂μ, X n ω = 2 * (s + n : ℝ) - 2) :
    PowerLogBound (fun m => ∫ ω, (X (m - s + 1) ω - X (m - s) ω) ^ 2 ∂μ)
      (2 * 1 - 3 / 2) := by
  apply (PowerLogBound.const 4).weaken (by norm_num) |>.congr
  refine Eventually.of_forall (fun m => ?_)
  have he : (fun _ : Ω => (4 : ℝ)) =ᵐ[μ]
      (fun ω => (X (m - s + 1) ω - X (m - s) ω) ^ 2) := by
    filter_upwards [hX (m - s), hX (m - s + 1)] with ω h₀ h₁
    rw [h₀, h₁, Nat.cast_succ]
    ring
  change (4 : ℝ) = ∫ ω, (X (m - s + 1) ω - X (m - s) ω) ^ 2 ∂μ
  rw [← integral_congr_ae he, integral_const, probReal_univ, one_smul]

/-- A conditional comparison by a finite linear combination of integrable terms gives the
same comparison between integrals. -/
theorem integral_le_of_condExp_weighted_le {Ω I : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (f : Ω → ℝ) (T : Finset I) (u : I → ℝ) (b : ℝ) (g : I → Ω → ℝ)
    (hg : ∀ i ∈ T, Integrable (g i) μ)
    (h : μ[f | m] ≤ᵐ[μ] fun ω => b * ∑ i ∈ T, u i * g i ω) :
    (∫ ω, f ω ∂μ) ≤ b * ∑ i ∈ T, u i * ∫ ω, g i ω ∂μ := by
  let x (i : I) (ω : Ω) := u i * g i ω
  have hx (i : I) (hi : i ∈ T) : Integrable (x i) μ := (hg i hi).const_mul _
  rw [← integral_condExp hm]
  calc
    _ ≤ ∫ ω, b * ∑ i ∈ T, x i ω ∂μ :=
      integral_mono_ae integrable_condExp ((integrable_finsetSum T hx).const_mul _) h
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ hx]; simp only [x, integral_const_mul]

private theorem inverse_diagonal_bound (τ : DecoratedTree) :
    PowerLogBound (fun m => (paperDiagonal τ.weight m)⁻¹) (attachmentExponent τ) := by
  obtain ⟨C, _, hC, _, h⟩ := (diagonal_estimates τ).1
  apply PowerLogBound.of_bound (inv_pos.mpr hC)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [abs_of_pos (inv_pos.mpr (paperDiagonal_positive τ m hm))]
  calc
    _ ≤ (C * (m : ℝ) ^ (-attachmentExponent τ))⁻¹ :=
      inv_anti₀ (mul_pos hC (Real.rpow_pos_of_pos hm₀ _)) (h m hm).1
    _ = C⁻¹ * (m : ℝ) ^ attachmentExponent τ := by
      rw [mul_inv_rev, Real.rpow_neg hm₀.le, inv_inv, mul_comm]

/-- The observable second-moment bounds follow by triangular induction from the uniform
second moments of the corrected processes. -/
theorem observable_secondMoment_from_correction {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : DecoratedTree → ℕ → Ω → ℝ) (s : ℕ) (hs : 2 ≤ s)
    (a : ℕ → DecoratedTree → DecoratedTree →₀ ℝ)
    (ha : ∀ n ρ σ, a n ρ σ ≠ 0 → σ < ρ)
    (hac : ∀ ρ σ, PowerLogBound (fun m => a m ρ σ) 0)
    (hmem : ∀ σ n, MemLp (X σ n) 2 μ)
    (hMbound : ∀ τ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (∫ ω, (paperDiagonal τ.weight (s + n) *
        (X τ n ω - ∑ σ ∈ (a (s + n) τ).support, a (s + n) τ σ * X σ n ω)) ^ 2 ∂μ) ≤ C) :
    ∀ τ, PowerLogBound (fun m => ∫ ω, X τ (m - s) ω ^ 2 ∂μ) (2 * attachmentExponent τ) := by
  have hwf : WellFounded ((· < ·) : DecoratedTree → DecoratedTree → Prop) := by
    refine Subrelation.wf ?_ (InvImage.wf
      (fun σ : DecoratedTree => (σ.weight, σ.vertexCount)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
    intro σ τ h
    rcases h with ⟨h, _⟩ | ⟨h, hv⟩
    · exact Prod.Lex.left _ _ h
    · exact Prod.lex_def.mpr (Or.inr ⟨h, hv⟩)
  intro τ
  induction τ using hwf.induction with
  | h τ ih =>
    let T := (finite_predecessors τ).toFinset
    let M (n : ℕ) (ω : Ω) := paperDiagonal τ.weight (s + n) *
      (X τ n ω - ∑ σ ∈ (a (s + n) τ).support, a (s + n) τ σ * X σ n ω)
    have hMmem (n : ℕ) : MemLp (M n) 2 μ := by
      have hsum := memLp_finsetSum (a (s + n) τ).support (fun σ _ =>
        (hmem σ n).const_mul (a (s + n) τ σ))
      exact ((hmem τ n).sub hsum).const_mul (paperDiagonal τ.weight (s + n))
    obtain ⟨C, hC, hM⟩ := hMbound τ
    have hu : PowerLogBound (fun m => ∫ ω, M (m - s) ω ^ 2 ∂μ) 0 := by
      apply (PowerLogBound.const C).of_nonneg_le
      exact Eventually.of_forall (fun m => ⟨integral_nonneg (fun _ => sq_nonneg _), hM _⟩)
    let L (m : ℕ) := (paperDiagonal τ.weight m)⁻¹ ^ 2 * ∫ ω, M (m - s) ω ^ 2 ∂μ
    have hL : PowerLogBound L (2 * attachmentExponent τ) := by
      have h := ((inverse_diagonal_bound τ).mul (inverse_diagonal_bound τ)).mul hu
      simpa only [L, add_zero, ← two_mul, pow_two] using h
    let V (m : ℕ) := ∑ σ ∈ T, a m τ σ ^ 2 * ∫ ω, X σ (m - s) ω ^ 2 ∂μ
    have hV : PowerLogBound V (2 * attachmentExponent τ) := by
      apply PowerLogBound.sum
      intro σ hσ
      have hlt := (finite_predecessors τ).mem_toFinset.mp hσ
      have hp := attachmentExponent_le hlt
      have hh := ((hac τ σ).mul (hac τ σ)).mul ((ih σ hlt).weaken
        (show 2 * attachmentExponent σ ≤ 2 * attachmentExponent τ by linarith))
      simpa only [zero_add, ← pow_two] using hh
    have h := (PowerLogBound.const 2).mul
      (hL.add (by simpa only [zero_add] using (PowerLogBound.const (T.card : ℝ)).mul hV))
    rw [zero_add] at h
    apply h.of_nonneg_le
    filter_upwards [eventually_ge_atTop s] with m hm
    refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
    let n := m - s
    have he : s + n = m := Nat.add_sub_of_le hm
    let p := (paperDiagonal τ.weight m)⁻¹
    let g (ω : Ω) := ∑ σ ∈ T, a m τ σ * X σ n ω
    have hg : MemLp g 2 μ := memLp_finsetSum T (fun σ _ => (hmem σ n).const_mul (a m τ σ))
    have hsum (ω : Ω) : (∑ σ ∈ (a m τ).support, a m τ σ * X σ n ω) = g ω := by
      apply Finset.sum_subset
        (fun σ hσ => (finite_predecessors τ).mem_toFinset.mpr
          (ha m τ σ (Finsupp.mem_support_iff.mp hσ)))
      intro σ _ hz
      rw [Finsupp.notMem_support_iff.mp hz, zero_mul]
    have hx (ω : Ω) : X τ n ω = p * M n ω + g ω := by
      dsimp only [M]
      rw [he, hsum]
      dsimp only [p]
      rw [← mul_assoc, inv_mul_cancel₀ (paperDiagonal_positive τ m (hs.trans hm)).ne', one_mul]
      ring
    have hi : Integrable (fun ω => p ^ 2 * M n ω ^ 2 + g ω ^ 2) μ :=
      ((hMmem n).integrable_sq.const_mul _).add hg.integrable_sq
    calc
      _ ≤ ∫ ω, (2 : ℝ) * (p ^ 2 * M n ω ^ 2 + g ω ^ 2) ∂μ := by
        apply integral_mono (hmem τ n).integrable_sq (hi.const_mul _)
        intro ω
        change X τ n ω ^ 2 ≤ 2 * (p ^ 2 * M n ω ^ 2 + g ω ^ 2)
        rw [hx]
        nlinarith [sq_nonneg (p * M n ω - g ω)]
      _ = 2 * (L m + ∫ ω, g ω ^ 2 ∂μ) := by
        rw [integral_const_mul,
          integral_add ((hMmem n).integrable_sq.const_mul (p ^ 2)) hg.integrable_sq,
          integral_const_mul]
      _ ≤ _ := by
        have hg' := square_mean_sum_le T (a m τ) (fun σ => X σ n) (fun σ _ => hmem σ n)
        exact mul_le_mul_of_nonneg_left (add_le_add_right hg' _) (by norm_num)

/-- Evaluating a comparison at a finite shift changes only its logarithmic constant. -/
theorem polylog_le_translate (s : ℕ) {f g : ℕ → ℝ}
    (h : ∃ C > 0, ∃ γ : ℝ, ∀ᶠ m in atTop, |f m| ≤ C * Real.log m ^ γ * |g m|) :
    ∃ C > 0, ∃ γ : ℝ, ∀ᶠ n in atTop,
      |f (s + n)| ≤ C * Real.log n ^ γ * |g (s + n)| := by
  obtain ⟨C, hC, γ, h⟩ := h
  let a := max 0 γ
  refine ⟨C * 2 ^ a, by positivity, a, ?_⟩
  have hshift := (tendsto_add_atTop_nat s).eventually (h.and eventually_one_le_log_nat)
  filter_upwards [hshift, eventually_one_le_log_nat, eventually_ge_atTop (max 2 s)]
    with n hn hnlog hn₂
  have hs : s ≤ n := (le_max_right _ _).trans hn₂
  have hn₂' : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left 2 s |>.trans hn₂)
  have hn₀ : (0 : ℝ) < n := by linarith
  have hsn : ((n + s : ℕ) : ℝ) ≤ (n : ℝ) * n := by
    push_cast
    have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
    nlinarith
  have hlog : Real.log ((n + s : ℕ) : ℝ) ≤ 2 * Real.log n := by
    rw [two_mul, ← Real.log_mul hn₀.ne' hn₀.ne']
    exact Real.log_le_log (by exact_mod_cast (show 0 < n + s by omega)) hsn
  have ha := Real.rpow_le_rpow_of_exponent_le hn.2 (le_max_right 0 γ)
  have hpow := Real.rpow_le_rpow (zero_le_one.trans hn.2) hlog (le_max_left 0 γ)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hnlog)] at hpow
  rw [Nat.add_comm s n, mul_assoc C]
  exact hn.1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ha.trans hpow) hC.le) (abs_nonneg _))

private theorem time_power_bound (p : ℝ) : PowerLogBound (fun m => (m : ℝ) ^ p) p := by
  apply PowerLogBound.of_bound one_pos
  exact Eventually.of_forall (fun m => by
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul])

private theorem scaled_sq_ge_mul (a b r : ℝ) (hr : 0 < r) :
    a * b ≤ (r * a ^ 2 + r⁻¹ * b ^ 2) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_mul_iff_of_pos_left hr).mp
  rw [mul_add, ← mul_assoc r r⁻¹, mul_inv_cancel₀ hr.ne', one_mul]
  nlinarith [sq_nonneg (r * a - b)]

/-- Square mean bounds control the expectation of any nonnegative part of a product. -/
theorem power_bound_of_pair_comparison {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : ℕ) (X Y Z : ℕ → Ω → ℝ) (p q : ℝ)
    (hx : PowerLogBound (fun m => ∫ ω, X (m - s) ω ^ 2 ∂μ) (2 * p))
    (hy : PowerLogBound (fun m => ∫ ω, Y (m - s) ω ^ 2 ∂μ) (2 * q))
    (hiX : ∀ n, MemLp (X n) 2 μ) (hiY : ∀ n, MemLp (Y n) 2 μ)
    (hiZ : ∀ n, Integrable (Z n) μ)
    (hz : ∀ n ω, 0 ≤ Z n ω ∧ Z n ω ≤ X n ω * Y n ω) :
    PowerLogBound (fun m => ∫ ω, Z (m - s) ω ∂μ) (p + q) := by
  let A (m : ℕ) := (m : ℝ) ^ (q - p) * ∫ ω, X (m - s) ω ^ 2 ∂μ
  let B (m : ℕ) := (m : ℝ) ^ (p - q) * ∫ ω, Y (m - s) ω ^ 2 ∂μ
  have hA : PowerLogBound A (p + q) := by
    rw [show p + q = q - p + 2 * p by ring]
    exact (time_power_bound (q - p)).mul hx
  have hB : PowerLogBound B (p + q) := by
    rw [show p + q = p - q + 2 * q by ring]
    exact (time_power_bound (p - q)).mul hy
  have hAB := (PowerLogBound.const (1 / 2)).mul (hA.add hB)
  rw [zero_add] at hAB
  apply hAB.of_nonneg_le
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  let n := m - s
  let r := (m : ℝ) ^ (q - p)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos hm₀ _
  have hri : r⁻¹ = (m : ℝ) ^ (p - q) := by
    rw [show p - q = -(q - p) by ring, Real.rpow_neg hm₀.le]
  refine ⟨integral_nonneg (fun ω => (hz n ω).1), ?_⟩
  have hX := (hiX n).integrable_sq.const_mul r
  have hY := (hiY n).integrable_sq.const_mul r⁻¹
  calc
    _ ≤ ∫ ω, (1 / 2 : ℝ) * (r * X n ω ^ 2 + r⁻¹ * Y n ω ^ 2) ∂μ := by
      apply integral_mono (hiZ n) ((hX.add hY).const_mul _)
      intro ω
      change Z n ω ≤ (1 / 2 : ℝ) * (r * X n ω ^ 2 + r⁻¹ * Y n ω ^ 2)
      exact ((hz n ω).2.trans (scaled_sq_ge_mul _ _ _ hr)).trans_eq (by ring)
    _ = _ := by
      rw [integral_const_mul, integral_add hX hY, integral_const_mul, integral_const_mul, hri]

/-- A power upper bound and two power lower bounds give the comparison with the product
of the two means. -/
theorem polylog_le_mul_of_power {z x y : ℕ → ℝ} {p q : ℝ}
    (hz : PowerLogBound z (p + q))
    (hx : ∃ A > 0, ∃ a : ℝ, ∀ᶠ m : ℕ in atTop, |(m : ℝ) ^ p| ≤ A * Real.log m ^ a * |x m|)
    (hy : ∃ B > 0, ∃ b : ℝ, ∀ᶠ m : ℕ in atTop, |(m : ℝ) ^ q| ≤ B * Real.log m ^ b * |y m|) :
    ∃ C > 0, ∃ γ : ℝ, ∀ᶠ m : ℕ in atTop,
      |z m| ≤ C * Real.log m ^ γ * |x m * y m| := by
  obtain ⟨D, hD, d, _, hz⟩ := hz
  obtain ⟨A, hA, a, hx⟩ := hx
  obtain ⟨B, hB, b, hy⟩ := hy
  refine ⟨D * A * B, by positivity, d + (a + b), ?_⟩
  filter_upwards [hz, hx, hy, eventually_one_le_log_nat, eventually_ge_atTop (1 : ℕ)]
    with m hz hx hy hlog hm
  have he : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog₀ := zero_lt_one.trans_le hlog
  have hxy := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  simp only [abs_of_nonneg (Real.rpow_nonneg he.le _)] at hxy
  rw [← Real.rpow_add he] at hxy
  refine hz.trans ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans_eq ?_)
  rw [Real.rpow_add hlog₀, Real.rpow_add hlog₀, abs_mul]
  ring

/-- The total degree also provides a lower bound at exponent one. -/
theorem totalDegree_mean_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : ℕ) (hs : 2 ≤ s) (X : ℕ → Ω → ℝ)
    (hX : ∀ n, ∀ᵐ ω ∂μ, X n ω = 2 * (s + n : ℝ) - 2) :
    ∃ C > 0, ∃ γ : ℝ, ∀ᶠ m : ℕ in atTop,
      |(m : ℝ) ^ (1 : ℝ)| ≤ C * Real.log m ^ γ * |∫ ω, X (m - s) ω ∂μ| := by
  refine ⟨1, one_pos, 0, ?_⟩
  filter_upwards [eventually_ge_atTop s] with m hm
  have he : (s : ℝ) + ((m - s : ℕ) : ℝ) = m := by exact_mod_cast (Nat.add_sub_of_le hm)
  have h₂ : (2 : ℝ) ≤ m := by exact_mod_cast hs.trans hm
  have hn : 0 ≤ 2 * (m : ℝ) - 2 := by linarith
  rw [integral_congr_ae (hX (m - s)), he, integral_const, probReal_univ, one_smul,
    Real.rpow_one, Real.rpow_zero, one_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg hn]
  linarith

end BGW.RandomGrowth.AttachmentMartingale
