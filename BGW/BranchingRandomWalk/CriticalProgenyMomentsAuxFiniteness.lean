/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxWalk

/-!
# Almost-sure extinction of the critical killed branching random walk
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite

private theorem present_take {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j u ih =>
    cases k with
    | zero => simp
    | succ k =>
      change Present T (j :: u.take k)
      rw [present_cons]
      exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩

private theorem generation_take {ω : ReproductionField} {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) {k : ℕ} (hk : k ≤ u.length) :
    u.take k ∈ generation (tree ω) k := by
  rw [mem_generation] at hu ⊢
  exact ⟨present_take hu.1 k, by simp [hk]⟩

private theorem ae_totalSurvivingProgenyAux_ne_top (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLawAux, totalSurvivingProgenyAux x ω ≠ ⊤ := by
  by_cases hx : 0 ≤ x
  · let A (n : ℕ) : Set ReproductionField := {ω | (survivingGeneration x ω n).Nonempty}
    have hanti : Antitone A := by
      intro k n hkn ω hω
      obtain ⟨u, hu⟩ := hω
      obtain ⟨hgen, hsurv⟩ := (mem_survivingGeneration _ _ _ _).mp hu
      have hlen := ((mem_generation _ _ _).mp hgen).2
      have hk : k ≤ u.length := by omega
      refine ⟨u.take k, (mem_survivingGeneration _ _ _ _).mpr ⟨generation_take hgen hk, ?_⟩⟩
      intro j
      have hj : j.val ≤ k := Nat.lt_succ_iff.mp (by
        simpa [List.length_take, hk] using j.isLt)
      rw [List.take_take, min_eq_left hj]
      exact hsurv ⟨j.val, by have := j.isLt; simp [List.length_take, hk] at this; omega⟩
    have hsub (n : ℕ) : {ω | ¬totalSurvivingProgenyAux x ω ≠ ⊤} ⊆ A n := by
      intro ω hω
      by_contra hn
      have hempty (k : ℕ) (hk : n ≤ k) : survivingGeneration x ω k = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp (fun h => hn (hanti hk h))
      have hfin : totalSurvivingProgenyAux x ω ≠ ⊤ := by
        unfold totalSurvivingProgenyAux
        rw [tsum_eq_sum (s := Finset.range n)]
        · exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.natCast_ne_top _)
        · intro k hk
          simp [hempty k (by simpa using hk)]
      exact hω hfin
    let P := fieldLaw sharedShiftCriticalBinaryLawAux
    rw [ae_iff]
    have hlim : Filter.Tendsto (fun n => ∫⁻ ω, (survivingGeneration x ω n).card ∂P)
        Filter.atTop (nhds 0) :=
      tendsto_lintegral_card_survivingGeneration x hx
    apply nonpos_iff_eq_zero.mp
    refine ge_of_tendsto' hlim (fun n => ?_)
    refine (measure_mono (hsub n)).trans ?_
    have hm : Measurable (fun ω : ReproductionField =>
        ((survivingGeneration x ω n).card : ℝ≥0∞)) :=
      (measurable_of_countable fun k : ℕ => (k : ℝ≥0∞)).comp
        (measurable_card_survivingGeneration x n)
    have he : A n = {ω | (1 : ℝ≥0∞) ≤ (survivingGeneration x ω n).card} := by
      ext ω
      simp [A, ← Finset.card_pos, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    rw [he]
    simpa using mul_meas_ge_le_lintegral₀ hm.aemeasurable (1 : ℝ≥0∞)
  · exact Filter.Eventually.of_forall fun ω => by
      rw [totalSurvivingProgenyAux_eq_zero_of_neg_aux (lt_of_not_ge hx)]
      exact ENNReal.zero_ne_top

end BGW.BranchingRandomWalk.CriticalProgenyMoments
