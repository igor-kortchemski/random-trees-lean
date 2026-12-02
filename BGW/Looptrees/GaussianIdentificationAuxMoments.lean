/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.Trunk
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Discrete moment helpers for the Gaussian trunk identification

These private lemmas reindex spine steps by degree and child and convert weighted moment sums
into integrability statements for probability mass functions.
-/

@[expose] public section

noncomputable section

open BGW BGW.PlaneTree BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Classical ENNReal NNReal

namespace BGW.Looptrees.GaussianIdentification

open BGW.Spine

/-- Spine steps are pairs of a degree and a zero-based child index. -/
private def stepEquiv : SpineStep ≃ Σ k : ℕ, Fin k where
  toFun p := ⟨p.1.1, ⟨p.1.2 - 1, by omega⟩⟩
  invFun p := ⟨(p.1, p.2.1 + 1), by omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Nat.sub_add_cancel p.2.1
  right_inv := by
    rintro ⟨k, j⟩
    apply Sigma.ext rfl
    simp

/-- A summable weighted real series is integrable against a probability mass function. -/
private theorem integrable_pmf_of_summable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (ν : PMF α) (f : α → ℝ)
    (h : Summable (fun x => (ν x).toReal * ‖f x‖)) : Integrable f ν.toMeasure := by
  have hi := integrable_sum_dirac (x := fun x : α => x) (c := fun x => ν x)
    (fun x => PMF.apply_ne_top ν x) h
  rw [← Measure.sum_smul_dirac ν.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

/-- The weighted moment on spine steps is summable when a linear pointwise bound is dominated
by offspring first and second moments. -/
private theorem summable_spineStep_of_moments {μ : PMF ℕ} {f : SpineStep → ℝ} {A C : ℝ}
    (hf : ∀ st, ‖f st‖ ≤ A * (st.1.1 : ℝ) + C)
    (hsq : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal))
    (hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal)) :
    Summable (fun st : SpineStep => (μ st.1.1).toReal * ‖f st‖) := by
  let g : SpineStep → ℝ := fun st => (μ st.1.1).toReal * ‖f st‖
  let G : ℕ → ℝ := fun k => A * ((k : ℝ) ^ 2 * (μ k).toReal) +
    C * ((k : ℝ) * (μ k).toReal)
  have hG : Summable G := (hsq.mul_left A).add (hmean.mul_left C)
  have hnonneg (x : Σ k : ℕ, Fin k) : 0 ≤ g (stepEquiv.symm x) := by
    dsimp [g]
    positivity
  rw [show (fun st : SpineStep => (μ st.1.1).toReal * ‖f st‖) = g from rfl]
  rw [← stepEquiv.symm.summable_iff]
  change Summable (fun x : Σ k : ℕ, Fin k => g (stepEquiv.symm x))
  rw [summable_sigma_of_nonneg hnonneg]
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  apply Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hG
  have hchild (j : Fin k) :
      (stepEquiv.symm ⟨k, j⟩ : SpineStep).1.1 = k := rfl
  have hsymm (j : Fin k) :
      stepEquiv.symm ⟨k, j⟩ = (⟨(k, j.1 + 1), by omega⟩ : SpineStep) := rfl
  calc
    (∑' j : Fin k, g (stepEquiv.symm ⟨k, j⟩)) =
        ∑ j : Fin k, (μ k).toReal * ‖f (stepEquiv.symm ⟨k, j⟩)‖ := by
      simp only [tsum_fintype, g, hchild]
    _ ≤ ∑ _j : Fin k, (μ k).toReal * (A * (k : ℝ) + C) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left ((hf _).trans_eq (by rw [hchild]))
        (ENNReal.toReal_nonneg)
    _ = G k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, G]
      ring

/-- A constant pointwise bound and the offspring first moment give a summable weighted
spine-step moment. -/
private theorem summable_spineStep_of_const_bound {μ : PMF ℕ} {f : SpineStep → ℝ} {C : ℝ}
    (hf : ∀ st, ‖f st‖ ≤ C)
    (hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal)) :
    Summable (fun st : SpineStep => (μ st.1.1).toReal * ‖f st‖) := by
  let g : SpineStep → ℝ := fun st => (μ st.1.1).toReal * ‖f st‖
  let G : ℕ → ℝ := fun k => C * ((k : ℝ) * (μ k).toReal)
  have hG : Summable G := hmean.mul_left C
  have hsymm (k : ℕ) (j : Fin k) :
      stepEquiv.symm ⟨k, j⟩ = (⟨(k, j.1 + 1), by omega⟩ : SpineStep) := rfl
  have hnonneg (x : Σ k : ℕ, Fin k) : 0 ≤ g (stepEquiv.symm x) := by
    dsimp [g]
    positivity
  rw [show (fun st : SpineStep => (μ st.1.1).toReal * ‖f st‖) = g from rfl]
  rw [← stepEquiv.symm.summable_iff]
  change Summable (fun x : Σ k : ℕ, Fin k => g (stepEquiv.symm x))
  rw [summable_sigma_of_nonneg hnonneg]
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  apply Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hG
  calc
    (∑' j : Fin k, g (stepEquiv.symm ⟨k, j⟩)) =
        ∑ j : Fin k, (μ k).toReal * ‖f (stepEquiv.symm ⟨k, j⟩)‖ := by
      simp only [tsum_fintype, g, hsymm]
    _ ≤ ∑ _j : Fin k, (μ k).toReal * C := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hf _) ENNReal.toReal_nonneg
    _ = G k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, G]
      ring

/-- Reindex a summable signed weighted spine-step series by degree and child. -/
private theorem tsum_spineStep_weighted {μ : PMF ℕ} {f : SpineStep → ℝ}
    (h : Summable (fun st : SpineStep => (μ st.1.1).toReal * ‖f st‖)) :
    (∑' st : SpineStep, (μ st.1.1).toReal * f st) =
      ∑' k : ℕ, (μ k).toReal * ∑ j : Fin k,
        f ⟨(k, j.1 + 1), by omega⟩ := by
  let g : SpineStep → ℝ := fun st => (μ st.1.1).toReal * f st
  have hg : Summable g := by
    apply Summable.of_norm
    convert h using 1
    ext st
    simp only [g, norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hsymm (k : ℕ) (j : Fin k) :
      stepEquiv.symm ⟨k, j⟩ = (⟨(k, j.1 + 1), by omega⟩ : SpineStep) := rfl
  calc
    (∑' st : SpineStep, (μ st.1.1).toReal * f st) =
        ∑' x : Σ k : ℕ, Fin k, g (stepEquiv.symm x) := (stepEquiv.symm.tsum_eq g).symm
    _ = ∑' k : ℕ, ∑' j : Fin k, g (stepEquiv.symm ⟨k, j⟩) := by
      have hgs : Summable (g ∘ stepEquiv.symm) :=
        stepEquiv.symm.summable_iff.mpr hg
      simpa only [Function.comp_def] using hgs.tsum_sigma
    _ = _ := by
      apply tsum_congr
      intro k
      simp only [tsum_fintype, g, hsymm, Finset.mul_sum]

private theorem abs_sub_two_le (x z : ℝ) : |x - z| ≤ |x| + |z| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    by_cases hz : 0 ≤ z
    · rw [abs_of_nonneg hz]
      by_cases hxz : 0 ≤ x - z
      · rw [abs_of_nonneg hxz]
        linarith
      · rw [abs_of_nonpos (le_of_not_ge hxz)]
        linarith
    · rw [abs_of_nonpos (le_of_not_ge hz)]
      by_cases hxz : 0 ≤ x - z
      · rw [abs_of_nonneg hxz]
        linarith
      · rw [abs_of_nonpos (le_of_not_ge hxz)]
        linarith
  · rw [abs_of_nonpos (le_of_not_ge hx)]
    by_cases hz : 0 ≤ z
    · rw [abs_of_nonneg hz]
      by_cases hxz : 0 ≤ x - z
      · rw [abs_of_nonneg hxz]
        linarith
      · rw [abs_of_nonpos (le_of_not_ge hxz)]
        linarith
    · rw [abs_of_nonpos (le_of_not_ge hz)]
      by_cases hxz : 0 ≤ x - z
      · rw [abs_of_nonneg hxz]
        linarith
      · rw [abs_of_nonpos (le_of_not_ge hxz)]
        linarith

end BGW.Looptrees.GaussianIdentification
