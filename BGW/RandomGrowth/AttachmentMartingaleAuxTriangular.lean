/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.AttachmentMartingaleAuxRows
public import BGW.RandomGrowth.AttachmentMartingaleAuxDiagonal
import BGW.RandomGrowth.AttachmentMartingaleAuxFinite
public import Mathlib.Data.Finsupp.Defs

/-!
# Seed-independent triangular coefficient rows

Solve each row from the maximal columns down. The strict triangularity of the
observable recurrence makes a column depend only on strictly larger columns.
The scalar equation uses the negative-tail primitive at a strict exponent gap.
-/

public section

namespace BGW.RandomGrowth.AttachmentMartingale

open Filter
open scoped Classical BigOperators

private theorem inverse_step_bound {p : ℝ} (hp : 1 ≤ p) :
    PowerLogBound (fun n => (2 * ((n : ℝ) - 1 + p))⁻¹) (-1) := by
  apply PowerLogBound.of_bound one_pos
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) ≤ 2 * ((n : ℝ) - 1 + p) := by linarith
  have hpos : (0 : ℝ) < n := by linarith
  rw [abs_of_pos (inv_pos.mpr (hpos.trans_le h)), Real.rpow_neg_one, one_mul]
  exact inv_anti₀ hpos h

private theorem diagonal_coefficient_eq (τ σ : DecoratedTree) (n : ℕ) (hn : 2 ≤ n)
    (x y z : ℝ)
    (h : paperDiagonal τ.weight (n + 1) / paperDiagonal σ.weight (n + 1) * x -
        paperDiagonal τ.weight n / paperDiagonal σ.weight n * y =
      paperDiagonal τ.weight n / paperDiagonal σ.weight n *
        (2 * ((n : ℝ) - 1 + attachmentExponent τ))⁻¹ * z) :
    (1 + attachmentExponent σ / ((n : ℝ) - 1)) * x =
      (1 + attachmentExponent τ / ((n : ℝ) - 1)) * y +
        (2 * (n : ℝ) - 2)⁻¹ * z := by
  have ha := (diagonal_estimates τ).2 n hn
  have hb := (diagonal_estimates σ).2 n hn
  have hp := one_le_attachmentExponent τ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have he : (1 + attachmentExponent τ / ((n : ℝ) - 1)) *
      (2 * ((n : ℝ) - 1 + attachmentExponent τ))⁻¹ = (2 * (n : ℝ) - 2)⁻¹ := by
    have h₁ : (0 : ℝ) < 2 * ((n : ℝ) - 1 + attachmentExponent τ) := by linarith
    have h₂ : (0 : ℝ) < 2 * (n : ℝ) - 2 := by linarith
    field_simp [hn₀.ne', h₁.ne', h₂.ne']
  have hσ (j : ℕ) (hj : 2 ≤ j) := (paperDiagonal_positive σ j hj).ne'
  have hτ := (paperDiagonal_positive τ (n + 1) (by omega)).ne'
  apply mul_left_cancel₀ hτ
  have hh := congrArg (fun v : ℝ => paperDiagonal σ.weight n * v) h
  have hrat : paperDiagonal σ.weight n *
      (paperDiagonal τ.weight (n + 1) / paperDiagonal σ.weight (n + 1)) =
      paperDiagonal τ.weight (n + 1) * (1 + attachmentExponent σ / ((n : ℝ) - 1)) := by
    rw [← hb]
    field_simp [hσ (n + 1) (by omega)]
  have hin : paperDiagonal σ.weight n *
      (paperDiagonal τ.weight n / paperDiagonal σ.weight n) = paperDiagonal τ.weight n := by
    field_simp [hσ n hn]
  have hout : paperDiagonal τ.weight n *
      (2 * ((n : ℝ) - 1 + attachmentExponent τ))⁻¹ =
      paperDiagonal τ.weight (n + 1) * (2 * (n : ℝ) - 2)⁻¹ := by
    rw [← ha, mul_assoc, he]
  simp only [mul_sub, ← mul_assoc, hrat, hin, hout] at hh
  rw [← ha] at hh
  linear_combination hh

private theorem exists_triangular_row (c : DecoratedTree → DecoratedTree →₀ ℝ)
    (hc : ∀ τ σ, c τ σ ≠ 0 → σ < τ) (τ : DecoratedTree) :
    ∃ a : ℕ → DecoratedTree →₀ ℝ,
      (∀ n σ, a n σ ≠ 0 → σ < τ) ∧
      (∀ σ, PowerLogBound (fun n => a n σ) 0) ∧
      (∀ σ, PowerLogBound (fun n => a (n + 1) σ - a n σ) (-1)) ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ σ,
        (1 + attachmentExponent σ / ((n : ℝ) - 1)) * a (n + 1) σ =
          (1 + attachmentExponent τ / ((n : ℝ) - 1)) * a n σ +
            (2 * (n : ℝ) - 2)⁻¹ *
              (c τ σ - ∑ ρ ∈ (a (n + 1)).support, a (n + 1) ρ * c ρ σ) := by
  classical
  let I := Set.Iio τ
  let hI : I.Finite := finite_predecessors τ
  let _ : Fintype I := hI.fintype
  let r (ρ σ : I) : Prop := σ.val < ρ.val
  let _ : IsTrans I r := ⟨fun _ _ _ h₁ h₂ => lt_trans h₂ h₁⟩
  let _ : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  let wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  let C := {b : ℕ → ℝ // PowerLogBound b 0 ∧
    PowerLogBound (fun n => b (n + 1) - b n) (-1)}
  let step (σ : I) (prev : ∀ ρ, r ρ σ → C) (n : ℕ) : ℝ :=
    c τ σ.val - ∑ ρ : I, if h : r ρ σ then (prev ρ h).val (n + 1) * c ρ.val σ.val else 0
  let g (n : ℕ) : ℝ := (2 * ((n : ℝ) - 1 + attachmentExponent τ))⁻¹
  have hstep (σ : I) (prev : ∀ ρ, r ρ σ → C) :
      ∃ b : C, ∀ (n : ℕ), 2 ≤ n →
        (1 + attachmentExponent σ.val / ((n : ℝ) - 1)) * b.val (n + 1) =
          (1 + attachmentExponent τ / ((n : ℝ) - 1)) * b.val n +
            (2 * (n : ℝ) - 2)⁻¹ * step σ prev n := by
    have hsum : PowerLogBound (fun n => step σ prev n) 0 := by
      apply (PowerLogBound.const _).sub
      apply PowerLogBound.sum
      intro ρ _
      by_cases h : r ρ σ
      · simp only [dite_eq_left h]
        simpa only [add_zero] using
          ((prev ρ h).property.1.shift.mul (PowerLogBound.const (c ρ.val σ.val)))
      · simp only [dite_eq_right h]
        exact PowerLogBound.zero 0
    have hf : PowerLogBound (fun n => g n * step σ prev n) (-1) := by
      simpa only [add_zero] using
        (inverse_step_bound (one_le_attachmentExponent τ)).mul hsum
    obtain ⟨b, hb, hb', hrec⟩ := exists_bounded_coefficient (paperDiagonal τ.weight)
      (paperDiagonal σ.val.weight) (fun n => g n * step σ prev n)
      (one_le_attachmentExponent σ.val) (attachmentExponent_le σ.property)
      (fun n hn => ⟨paperDiagonal_positive τ n hn, paperDiagonal_positive σ.val n hn⟩)
      (diagonal_estimates τ).1 (diagonal_estimates σ.val).1
      (diagonal_estimates τ).2 (diagonal_estimates σ.val).2 hf
    refine ⟨⟨b, hb, hb'⟩, fun n hn => diagonal_coefficient_eq τ σ.val n hn _ _ _ ?_⟩
    simpa only [g, mul_assoc] using hrec n hn
  let F (σ : I) (prev : ∀ ρ, r ρ σ → C) : C := (hstep σ prev).choose
  let b : I → C := wf.fix F
  have hb (σ : I) (n : ℕ) (hn : 2 ≤ n) :
      (1 + attachmentExponent σ.val / ((n : ℝ) - 1)) * (b σ).val (n + 1) =
        (1 + attachmentExponent τ / ((n : ℝ) - 1)) * (b σ).val n +
          (2 * (n : ℝ) - 2)⁻¹ *
            (c τ σ.val - ∑ ρ : I, (b ρ).val (n + 1) * c ρ.val σ.val) := by
    have h := (hstep σ (fun ρ _ => b ρ)).choose_spec n hn
    change (1 + _ / _) * (F σ (fun ρ _ => b ρ)).val (n + 1) =
      (1 + _ / _) * (F σ (fun ρ _ => b ρ)).val n + _ * _ at h
    rw [← wf.fix_eq F σ] at h
    have hs : step σ (fun ρ _ => b ρ) n =
        c τ σ.val - ∑ ρ : I, (b ρ).val (n + 1) * c ρ.val σ.val := by
      unfold step
      congr 1
      apply Finset.sum_congr rfl
      intro ρ _
      by_cases h : r ρ σ
      · exact dite_eq_left h
      · rw [dite_eq_right h, show c ρ.val σ.val = 0 from not_not.mp (mt (hc _ _) h), mul_zero]
    rw [hs] at h
    exact h
  let a (n : ℕ) : DecoratedTree →₀ ℝ :=
    Finsupp.onFinset hI.toFinset (fun σ => if h : σ < τ then (b ⟨σ, h⟩).val n else 0)
      (fun σ hn => hI.mem_toFinset.mpr (by
        by_contra h
        exact hn (dite_eq_right h)))
  have ha (n : ℕ) (σ : DecoratedTree) :
      a n σ = if h : σ < τ then (b ⟨σ, h⟩).val n else 0 := Finsupp.onFinset_apply
  have halt (n : ℕ) (σ : DecoratedTree) (h : a n σ ≠ 0) : σ < τ := by
    by_contra hlt
    apply h
    rw [ha, dite_eq_right hlt]
  have hsum (n : ℕ) (σ : DecoratedTree) :
      (∑ ρ ∈ (a n).support, a n ρ * c ρ σ) = ∑ ρ : I, (b ρ).val n * c ρ.val σ := by
    calc
      _ = ∑ ρ ∈ hI.toFinset, a n ρ * c ρ σ := by
        apply Finset.sum_subset Finsupp.support_onFinset_subset
        intro ρ _ hρ
        rw [Finsupp.notMem_support_iff.mp hρ, zero_mul]
      _ = ∑ ρ : I, a n ρ.val * c ρ.val σ :=
        Finset.sum_subtype hI.toFinset (fun ρ => hI.mem_toFinset) _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ρ _
        have hρ : ρ.val < τ := ρ.property
        rw [ha, dite_eq_left hρ]
  refine ⟨a, halt, ?_, ?_, fun n hn σ => ?_⟩
  · intro σ
    by_cases hσ : σ < τ
    · simpa only [ha, dite_eq_left hσ] using (b ⟨σ, hσ⟩).property.1
    · simpa only [ha, dite_eq_right hσ] using PowerLogBound.zero 0
  · intro σ
    by_cases hσ : σ < τ
    · simpa only [ha, dite_eq_left hσ] using (b ⟨σ, hσ⟩).property.2
    · simpa only [ha, dite_eq_right hσ, sub_self] using PowerLogBound.zero (-1)
  · rw [hsum n.succ σ]
    by_cases hσ : σ < τ
    · simpa only [ha, dite_eq_left hσ] using hb ⟨σ, hσ⟩ n hn
    · have hz : c τ σ = 0 := not_not.mp (mt (hc _ _) hσ)
      have hz' (ρ : I) : c ρ.val σ = 0 :=
        not_not.mp (mt (fun h => lt_trans (hc _ _ h) ρ.property) hσ)
      simp [ha, dite_eq_right hσ, hz, hz']

/-- The recurrence admits a seed-independent correction family with the bounds needed for
square-integrable martingales. The equation is the coefficient of each observable in the
one-step conditional expectation. -/
theorem exists_triangular_coefficients (c : DecoratedTree → DecoratedTree →₀ ℝ)
    (hc : ∀ τ σ, c τ σ ≠ 0 → σ < τ) :
    ∃ a : ℕ → DecoratedTree → DecoratedTree →₀ ℝ,
      (∀ n τ σ, a n τ σ ≠ 0 → σ < τ) ∧
      (∀ τ σ, PowerLogBound (fun n => a n τ σ) 0) ∧
      (∀ τ σ, PowerLogBound (fun n => a (n + 1) τ σ - a n τ σ) (-1)) ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ τ σ,
        (1 + attachmentExponent σ / ((n : ℝ) - 1)) * a (n + 1) τ σ =
          (1 + attachmentExponent τ / ((n : ℝ) - 1)) * a n τ σ +
            (2 * (n : ℝ) - 2)⁻¹ *
              (c τ σ - ∑ ρ ∈ (a (n + 1) τ).support, a (n + 1) τ ρ * c ρ σ) := by
  choose a ha hpow hdiff hstep using exists_triangular_row c hc
  exact ⟨fun n τ => a τ n, fun n τ σ => ha τ n σ, hpow, hdiff, fun n hn τ σ => hstep τ n hn σ⟩

end BGW.RandomGrowth.AttachmentMartingale
