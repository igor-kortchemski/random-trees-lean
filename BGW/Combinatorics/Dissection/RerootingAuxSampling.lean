/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TailMoments
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Sampling with replacement on a finite row

Each coordinate has the original law. The probability that every entry lies
in a fixed event is the corresponding power. Coverage uses a union bound
over omitted values.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.Combinatorics.Dissection

/-- A finite row of independent samples. `Fin.cons` records the first draw followed recursively
by the remaining draws; the empty row is pure. Private body helper. -/
private def iidFinPMF {α : Type} (p : PMF α) : (m : ℕ) → PMF (Fin m → α)
  | 0 => PMF.pure Fin.elim0
  | m + 1 => p.bind fun a => (iidFinPMF p m).map (Fin.cons a)

private theorem iidFinPMF_marginal {α : Type} (p : PMF α) (m : ℕ) (j : Fin m) :
    (iidFinPMF p m).map (fun row => row j) = p := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [iidFinPMF, PMF.map_bind]
    refine Fin.cases ?_ (fun i => ?_) j
    · have h (a : α) :
        ((iidFinPMF p m).map (Fin.cons a)).map (fun row : Fin (m + 1) → α => row 0) =
          PMF.pure a := by
        rw [PMF.map_comp]
        exact PMF.map_const _ _
      simp only [h, PMF.bind_pure]
    · have h (a : α) :
          ((iidFinPMF p m).map (Fin.cons a)).map (fun row : Fin (m+1) → α => row i.succ) = p := by
        rw [PMF.map_comp]
        simpa only [Function.comp_def, Fin.cons_succ] using ih i
      simp only [h, PMF.bind_const]

private theorem iidFinPMF_all {α : Type} (p : PMF α) (E : Set α) (m : ℕ) :
    (iidFinPMF p m).toOuterMeasure {row | ∀ j, row j ∈ E} = (p.toOuterMeasure E) ^ m := by
  classical
  induction m with
  | zero =>
    rw [iidFinPMF, PMF.toOuterMeasure_pure_apply, pow_zero]
    exact ite_eq_left (fun j => j.elim0)
  | succ m ih =>
    rw [iidFinPMF, PMF.toOuterMeasure_bind_apply]
    simp only [PMF.toOuterMeasure_map_apply]
    have h (a : α) : (Fin.cons a) ⁻¹' {row | ∀ j, row j ∈ E} =
        if a ∈ E then {row : Fin m → α | ∀ j, row j ∈ E} else ∅ := by
      ext row
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      by_cases ha : a ∈ E <;> simp [ha]
    calc
      _ = ∑' a, E.indicator p a * (p.toOuterMeasure E) ^ m := by
        apply tsum_congr
        intro a
        rw [h]
        by_cases ha : a ∈ E
        · simp [ha, ih]
        · simp [ha]
      _ = (p.toOuterMeasure E) ^ (m + 1) := by
        rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, pow_succ, mul_comm]

private theorem pmf_avoid_atom {α : Type} (p : PMF α) (a : α) :
    p.toOuterMeasure {x | x ≠ a} = 1 - p a := by
  let : MeasurableSpace α := ⊤
  have h : MeasurableSet ({a} : Set α) := trivial
  have hfin : p.toMeasure {a} ≠ ∞ := measure_ne_top _ _
  change p.toOuterMeasure ({a} : Set α)ᶜ = _
  rw [← p.toMeasure_apply_eq_toOuterMeasure_apply h.compl, measure_compl h hfin, measure_univ,
    p.toMeasure_apply_eq_toOuterMeasure_apply h, p.toOuterMeasure_apply_singleton]

private theorem sampled_event_bound {Ω A : Type} [Fintype A] {m : ℕ}
    (P : PMF (Ω × (Fin m → A))) (bad : Ω → A → Prop) (η θ : ℝ≥0∞)
    (hbad : ∀ j, P.toOuterMeasure {x | bad x.1 (x.2 j)} ≤ η)
    (hmiss : ∀ a, P.toOuterMeasure {x | ∀ j, x.2 j ≠ a} ≤ θ) :
    P.toOuterMeasure {x | ∃ a, bad x.1 a} ≤
      (m : ℝ≥0∞) * η + (Fintype.card A : ℝ≥0∞) * θ := by
  classical
  let badRow := ⋃ j : Fin m, {x : Ω × (Fin m → A) | bad x.1 (x.2 j)}
  let missing := ⋃ a : A, {x : Ω × (Fin m → A) | ∀ j, x.2 j ≠ a}
  have hsub : {x | ∃ a, bad x.1 a} ⊆ badRow ∪ missing := by
    rintro x ⟨a, ha⟩
    by_cases h : ∃ j, x.2 j = a
    · obtain ⟨j, hj⟩ := h
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, by simpa only [Set.mem_ofPred_eq, hj] using ha⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨a, fun j hj => h ⟨j, hj⟩⟩)
  have hbadRow : P.toOuterMeasure badRow ≤ (m : ℝ≥0∞) * η := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hbad).trans_eq ?_)
    simp [tsum_fintype, nsmul_eq_mul]
  have hmissing : P.toOuterMeasure missing ≤ (Fintype.card A : ℝ≥0∞) * θ := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hmiss).trans_eq ?_)
    simp [tsum_fintype, nsmul_eq_mul]
  exact (P.toOuterMeasure.mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hbadRow hmissing))

private theorem coverage_pow_le_exp (n : ℕ) :
    (1 - ((((n + 1 : ℕ) : ℝ≥0∞)) ^ 2)⁻¹) ^ (n + 1) ^ 3 ≤
      ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ))) := by
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.succ_pos n
  have hNpos : 0 < N := by linarith
  have hs : (0 : ℝ) < N ^ 2 := pow_pos hNpos _
  have hu : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN)
  have hnonneg : 0 ≤ 1 - (N ^ 2)⁻¹ := sub_nonneg.mpr hu
  have hcast : ENNReal.ofReal (1 - (N ^ 2)⁻¹) =
      1 - ((((n + 1 : ℕ) : ℝ≥0∞)) ^ 2)⁻¹ := by
    rw [ENNReal.ofReal_sub _ (inv_nonneg.mpr hs.le), ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos hs, ENNReal.ofReal_pow hNpos.le, ENNReal.ofReal_natCast]
  rw [← hcast, ← ENNReal.ofReal_pow hnonneg]
  apply ENNReal.ofReal_le_ofReal
  have hb := BGW.Probability.one_sub_pow_le_exp hu ((n + 1) ^ 3)
  have hprod : (((n + 1) ^ 3 : ℕ) : ℝ) * (N ^ 2)⁻¹ = N := by
    rw [Nat.cast_pow]
    change N ^ 3 * (N ^ 2)⁻¹ = N
    field_simp
  rwa [hprod] at hb

end BGW.Combinatorics.Dissection
