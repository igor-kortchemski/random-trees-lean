/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.DecoratedEmbedding
import BGW.RandomGrowth.AttachmentMartingaleAuxNormalization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Diagonal normalizations for the attachment recurrence

The singleton of label one has exponent one, just as a pattern of weight two does.
Its normalization is half the diagonal product at that exponent.
-/

@[expose] public section

namespace BGW.RandomGrowth.AttachmentMartingale

open scoped Classical BigOperators

/-- The exponent of the observable, with the total-degree case assigned exponent one. -/
noncomputable def attachmentExponent (τ : DecoratedTree) : ℝ :=
  if τ.weight = 1 then 1 else (τ.weight : ℝ) / 2

private theorem weight_pos (τ : DecoratedTree) : 0 < τ.weight := by
  let _ : Nonempty (Fin τ.vertexCount) := τ.isTree.connected.nonempty
  exact Finset.sum_pos (fun u _ => (τ.label u).property) Finset.univ_nonempty

/-- Every attachment exponent is at least one. -/
theorem one_le_attachmentExponent (τ : DecoratedTree) : 1 ≤ attachmentExponent τ := by
  have hw := weight_pos τ
  unfold attachmentExponent
  split_ifs with h
  · exact le_rfl
  · have hτ : (2 : ℝ) ≤ τ.weight := by exact_mod_cast (show 2 ≤ τ.weight by omega)
    linarith

/-- Attachment exponents respect the triangular order, with equality allowed. -/
theorem attachmentExponent_le {σ τ : DecoratedTree} (h : σ < τ) :
    attachmentExponent σ ≤ attachmentExponent τ := by
  have hwt : σ.weight ≤ τ.weight := by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  by_cases hσ : σ.weight = 1
  · simpa only [attachmentExponent, ite_eq_left hσ] using one_le_attachmentExponent τ
  · have hτ : τ.weight ≠ 1 := by have := weight_pos σ; omega
    simp only [attachmentExponent, ite_eq_right hσ, ite_eq_right hτ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hwt) (by norm_num)

/-- The diagonal normalization as a function of weight and absolute time.
Its intended domain is positive `w` and `2 ≤ n`. For `1 < w`, the product is empty, hence
`1`, when `n ≤ 2`; for `w = 1`, the displayed formula is used at every time, including
the early times `n < 2`. -/
noncomputable def paperDiagonal (w n : ℕ) : ℝ :=
  if w = 1 then (2 * (n : ℝ) - 2)⁻¹ else
    ∏ j ∈ Finset.Ico 2 n, (1 + (w : ℝ) / (2 * (j : ℝ) - 2))⁻¹

private theorem diagonal_eq_product (τ : DecoratedTree) {n : ℕ} (hn : 2 ≤ n) :
    paperDiagonal τ.weight n =
      (if τ.weight = 1 then (1 / 2 : ℝ) else 1) *
        ∏ j ∈ Finset.Ico 2 n, (1 + attachmentExponent τ / ((j : ℝ) - 1))⁻¹ := by
  by_cases hw : τ.weight = 1
  · simp only [paperDiagonal, hw, ite_true, attachmentExponent]
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.prod_Ico_succ_top hn, ← mul_assoc, ← ih, Nat.cast_succ]
      have he : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have hsub : 0 < (n : ℝ) - 1 := by linarith
      have hden : 0 < 2 * (n : ℝ) - 2 := by linarith
      have hden' : 0 < 2 * ((n : ℝ) + 1) - 2 := by linarith
      have hstep : 0 < 1 + 1 / ((n : ℝ) - 1) := by positivity
      field_simp [hsub.ne', hden.ne', hden'.ne', hstep.ne']
      simp [show (n : ℝ) ≠ 0 by linarith]
  · simp only [paperDiagonal, attachmentExponent, ite_eq_right hw, one_mul]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [div_div, show 2 * ((j : ℝ) - 1) = 2 * (j : ℝ) - 2 by ring]

/-- Two-sided power bounds and the diagonal one-step equality, in the paper's normalization. -/
theorem diagonal_estimates (τ : DecoratedTree) :
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (n : ℕ), 2 ≤ n →
      A * (n : ℝ) ^ (-attachmentExponent τ) ≤ paperDiagonal τ.weight n ∧
      paperDiagonal τ.weight n ≤ B * (n : ℝ) ^ (-attachmentExponent τ)) ∧
    (∀ (n : ℕ), 2 ≤ n → paperDiagonal τ.weight (n + 1) *
        (1 + attachmentExponent τ / ((n : ℝ) - 1)) = paperDiagonal τ.weight n) := by
  let k : ℝ := if τ.weight = 1 then 1 / 2 else 1
  have hk : 0 < k := by dsimp [k]; split_ifs <;> norm_num
  constructor
  · obtain ⟨A, B, hA, hB, h⟩ :=
      AttachmentMartingaleAux.normalization_product_power_bounds (one_le_attachmentExponent τ)
    refine ⟨k * A, k * B, mul_pos hk hA, mul_pos hk hB, fun n hn => ?_⟩
    rw [diagonal_eq_product τ hn, ← show k = _ from rfl, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (h n hn).1 hk.le,
      mul_le_mul_of_nonneg_left (h n hn).2 hk.le⟩
  · intro n hn
    rw [diagonal_eq_product τ (by omega : 2 ≤ n + 1), diagonal_eq_product τ hn,
      Finset.prod_Ico_succ_top hn]
    have hn₀ : (0 : ℝ) < (n : ℝ) - 1 := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hp := zero_lt_one.trans_le (one_le_attachmentExponent τ)
    have hfactor : 0 < 1 + attachmentExponent τ / ((n : ℝ) - 1) := by positivity
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hfactor.ne', mul_one]

/-- The diagonal is positive throughout the range where the recurrence is used. -/
theorem paperDiagonal_positive (τ : DecoratedTree) (n : ℕ) (hn : 2 ≤ n) :
    0 < paperDiagonal τ.weight n := by
  obtain ⟨A, _, hA, _, h⟩ := (diagonal_estimates τ).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact (mul_pos hA (Real.rpow_pos_of_pos hn' _)).trans_le (h n hn).1

end BGW.RandomGrowth.AttachmentMartingale
