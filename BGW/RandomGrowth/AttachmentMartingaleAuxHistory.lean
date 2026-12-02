/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.AttachmentMartingaleAuxTriangular
import BGW.RandomGrowth.AttachmentMartingaleAuxUpper
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Probability.Martingale.Basic

/-!
# The triangular correction on a filtered history

The coefficient identity is a linear identity of finitely supported rows. Applying
it to the conditional recurrence gives the martingale property.
-/

public section

namespace BGW.RandomGrowth.AttachmentMartingale

open MeasureTheory Filter
open scoped Classical BigOperators

/-- The recurrence row of a pattern, before diagonal normalization. -/
noncomputable def recurrenceRow (c : DecoratedTree → DecoratedTree →₀ ℝ)
    (m : ℕ) (τ : DecoratedTree) : DecoratedTree →₀ ℝ :=
  Finsupp.single τ (1 + attachmentExponent τ / ((m : ℝ) - 1)) +
    (2 * (m : ℝ) - 2)⁻¹ • c τ

private theorem triangular_row_identity (c : DecoratedTree → DecoratedTree →₀ ℝ)
    (m : ℕ) (τ : DecoratedTree) (a b : DecoratedTree →₀ ℝ)
    (h : ∀ σ,
      (1 + attachmentExponent σ / ((m : ℝ) - 1)) * b σ =
        (1 + attachmentExponent τ / ((m : ℝ) - 1)) * a σ +
          (2 * (m : ℝ) - 2)⁻¹ * (c τ σ - ∑ ρ ∈ b.support, b ρ * c ρ σ)) :
    Finsupp.linearCombination ℝ (recurrenceRow c m) (Finsupp.single τ 1 - b) =
      (1 + attachmentExponent τ / ((m : ℝ) - 1)) • (Finsupp.single τ 1 - a) := by
  let d (σ : DecoratedTree) : ℝ := 1 + attachmentExponent σ / ((m : ℝ) - 1)
  let e : ℝ := (2 * (m : ℝ) - 2)⁻¹
  ext σ
  simp only [map_sub, Finsupp.linearCombination_single, one_smul, Finsupp.sub_apply,
    recurrenceRow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have hsum :
      Finsupp.linearCombination ℝ (recurrenceRow c m) b σ =
        ∑ ρ ∈ b.support, b ρ * ((Finsupp.single ρ (d ρ) σ) + e * c ρ σ) := by
    change (∑ ρ ∈ b.support, b ρ • recurrenceRow c m ρ) σ = _
    rw [← Finsupp.lapply_apply (R := ℝ) σ, map_sum]
    simp only [Finsupp.lapply_apply, Finsupp.smul_apply, recurrenceRow, d, e,
      Finsupp.add_apply, smul_eq_mul]
  have hd : (∑ ρ ∈ b.support, b ρ * Finsupp.single ρ (d ρ) σ) = b σ * d σ := by
    rw [Finset.sum_eq_single σ]
    · rw [Finsupp.single_eq_same]
    · intro ρ _ hρ
      rw [Finsupp.single_eq_of_ne (Ne.symm hρ), mul_zero]
    · intro hσ
      rw [Finsupp.notMem_support_iff.mp hσ, zero_mul]
  have hs : Finsupp.linearCombination ℝ (recurrenceRow c m) b σ =
      b σ * d σ + e * ∑ ρ ∈ b.support, b ρ * c ρ σ := by
    rw [hsum]
    simp_rw [mul_add, mul_left_comm (b _) e, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hd]
  have hsingle : Finsupp.single τ (d τ) σ = d τ * Finsupp.single τ (1 : ℝ) σ := by
    by_cases heq : σ = τ
    · subst σ
      simp
    · rw [Finsupp.single_eq_of_ne heq, Finsupp.single_eq_of_ne heq, mul_zero]
  change Finsupp.single τ (d τ) σ + e * c τ σ - _ =
    d τ * (Finsupp.single τ 1 σ - a σ)
  rw [hs, hsingle]
  have hh := h σ
  change d σ * b σ = d τ * a σ + e * (c τ σ - _) at hh
  linear_combination -hh

private theorem condExp_linearCombination {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (m : MeasurableSpace Ω) (x y : ι → Ω → ℝ)
    (hint : ∀ i, Integrable (x i) μ) (hy : ∀ i, μ[x i | m] =ᵐ[μ] y i)
    (q : ι →₀ ℝ) :
    μ[Finsupp.linearCombination ℝ x q | m] =ᵐ[μ] Finsupp.linearCombination ℝ y q := by
  change μ[∑ i ∈ q.support, q i • x i | m] =ᵐ[μ] ∑ i ∈ q.support, q i • y i
  apply (condExp_finsetSum (fun i _ => (hint i).smul _) m).trans
  have hh (i : ι) : μ[q i • x i | m] =ᵐ[μ] q i • y i :=
    (condExp_smul (q i) (x i) m).trans ((hy i).const_smul (q i))
  filter_upwards [(eventually_all_finset q.support).mpr (fun i _ => hh i)] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl hω

/-- The triangular row equation yields a martingale whenever the observable recurrence holds. -/
theorem martingale_of_triangular_row {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (x : DecoratedTree → ℕ → Ω → ℝ) (s : ℕ) (hs : 2 ≤ s)
    (c : DecoratedTree → DecoratedTree →₀ ℝ)
    (a : ℕ → DecoratedTree → DecoratedTree →₀ ℝ) (τ : DecoratedTree)
    (had : ∀ σ, StronglyAdapted F (x σ))
    (hi : ∀ σ n, Integrable (x σ n) μ)
    (hrec : ∀ σ n, μ[x σ (n + 1) | F n] =ᵐ[μ]
      Finsupp.linearCombination ℝ (fun ρ => x ρ n) (recurrenceRow c (s + n) σ))
    (hrow : ∀ (m : ℕ), 2 ≤ m → ∀ σ,
      (1 + attachmentExponent σ / ((m : ℝ) - 1)) * a (m + 1) τ σ =
        (1 + attachmentExponent τ / ((m : ℝ) - 1)) * a m τ σ +
          (2 * (m : ℝ) - 2)⁻¹ *
            (c τ σ - ∑ ρ ∈ (a (m + 1) τ).support, a (m + 1) τ ρ * c ρ σ)) :
    Martingale (fun n ω => paperDiagonal τ.weight (s + n) *
      (x τ n ω - ∑ σ ∈ (a (s + n) τ).support, a (s + n) τ σ * x σ n ω)) F μ := by
  let q (m : ℕ) := Finsupp.single τ (1 : ℝ) - a m τ
  let M (n : ℕ) : Ω → ℝ := paperDiagonal τ.weight (s + n) •
    Finsupp.linearCombination ℝ (fun σ => x σ n) (q (s + n))
  have hM (n : ℕ) (ω : Ω) : M n ω = paperDiagonal τ.weight (s + n) *
      (x τ n ω - ∑ σ ∈ (a (s + n) τ).support, a (s + n) τ σ * x σ n ω) := by
    simp only [M, q, map_sub, Finsupp.linearCombination_single, one_smul]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply, Pi.sub_apply,
      Finset.sum_apply, smul_eq_mul]
  simp_rw [← hM]
  apply martingale_nat
  · intro n
    change StronglyMeasurable[F n] (paperDiagonal τ.weight (s + n) •
      ∑ σ ∈ (q (s + n)).support, q (s + n) σ • x σ n)
    exact (Finset.stronglyMeasurable_sum _ (fun σ _ => (had σ n).const_smul _)).const_smul _
  · intro n
    change Integrable (paperDiagonal τ.weight (s + n) •
      ∑ σ ∈ (q (s + n)).support, q (s + n) σ • x σ n) μ
    exact (integrable_finsetSum' _ (fun σ _ => (hi σ n).smul _)).smul _
  · intro n
    symm
    let m := s + n
    let L := Finsupp.linearCombination ℝ (fun ρ => x ρ n)
    have hm : 2 ≤ m := by dsimp [m]; omega
    have hr := triangular_row_identity c m τ (a m τ) (a (m + 1) τ) (hrow m hm)
    change μ[M (n + 1) | F n] =ᵐ[μ] M n
    have hx := condExp_linearCombination (F n) (fun σ => x σ (n + 1))
      (L ∘ recurrenceRow c m) (fun σ => hi σ (n + 1)) (fun σ => hrec σ n) (q (m + 1))
    refine (condExp_smul _ _ _).trans ((hx.const_smul _).trans ?_)
    apply EventuallyEq.of_eq
    change paperDiagonal τ.weight (m + 1) •
      Finsupp.linearCombination ℝ (L ∘ recurrenceRow c m) (q (m + 1)) =
        paperDiagonal τ.weight m • L (q m)
    rw [Finsupp.linearCombination_linear_comp ℝ L, LinearMap.comp_apply]
    change paperDiagonal τ.weight (m + 1) •
      L (Finsupp.linearCombination ℝ (recurrenceRow c m) (Finsupp.single τ 1 - a (m + 1) τ)) =
        paperDiagonal τ.weight m • L (q m)
    rw [hr, map_smul, smul_smul, (diagonal_estimates τ).2 m hm]

/-- The conditional recurrence also has the same diagonal form at weight one, with the
total-degree exponent one. -/
theorem condExp_eq_recurrenceRow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (x : DecoratedTree → ℕ → Ω → ℝ) (s : ℕ) (hs : 2 ≤ s)
    (c : DecoratedTree → DecoratedTree →₀ ℝ)
    (hc : ∀ τ σ, c τ σ ≠ 0 → σ < τ)
    (hone : ∀ n, ∀ᵐ ω ∂μ, x weightOne n ω = 2 * (s + n : ℝ) - 2)
    (hrec : ∀ σ, 1 < σ.weight → ∀ n, μ[x σ (n + 1) | F n] =ᵐ[μ] fun ω =>
      (1 + (σ.weight : ℝ) / (2 * (s + n : ℝ) - 2)) * x σ n ω +
        (2 * (s + n : ℝ) - 2)⁻¹ * ∑ ρ ∈ (c σ).support, c σ ρ * x ρ n ω) :
    ∀ σ n, μ[x σ (n + 1) | F n] =ᵐ[μ]
      Finsupp.linearCombination ℝ (fun ρ => x ρ n) (recurrenceRow c (s + n) σ) := by
  intro σ n
  let m : ℝ := s + n
  have hdiag (ω : Ω) :
      Finsupp.linearCombination ℝ (fun ρ => x ρ n) (recurrenceRow c (s + n) σ) ω =
        (1 + attachmentExponent σ / (m - 1)) * x σ n ω +
          (2 * m - 2)⁻¹ * ∑ ρ ∈ (c σ).support, c σ ρ * x ρ n ω := by
    simp only [recurrenceRow, map_add, map_smul, Finsupp.linearCombination_single,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, m]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  by_cases hw : 1 < σ.weight
  · apply (hrec σ hw n).trans
    filter_upwards with ω
    rw [hdiag, attachmentExponent, ite_eq_right (ne_of_gt hw), div_div]
    rw [show 2 * (m - 1) = 2 * m - 2 by ring]
  · obtain rfl := eq_weightOne_of_weight_le_one σ (by omega)
    have hc₀ : c weightOne = 0 := by
      ext ρ
      by_contra hz
      exact not_lt_weightOne ρ (hc _ _ hz)
    have hconst : μ[x weightOne (n + 1) | F n] =ᵐ[μ]
        (fun _ => 2 * ((s : ℝ) + ((n + 1 : ℕ) : ℝ)) - 2) :=
      (condExp_congr_ae (hone (n + 1))).trans
        (EventuallyEq.of_eq (condExp_const (μ := μ) (F.le n) _))
    filter_upwards [hconst, hone n] with ω hω hω'
    rw [hω, hdiag, hω', hc₀]
    simp only [attachmentExponent, weightOne_weight, ite_true, Finsupp.support_zero,
      Finset.sum_empty, mul_zero, add_zero, Nat.cast_succ]
    have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hn' : 0 < m - 1 := by dsimp [m]; linarith
    rw [← add_assoc (s : ℝ) (n : ℝ) 1]
    change 2 * (m + 1) - 2 = (1 + 1 / (m - 1)) * (2 * m - 2)
    field_simp [hn'.ne']
    ring

end BGW.RandomGrowth.AttachmentMartingale
