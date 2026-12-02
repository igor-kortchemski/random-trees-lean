/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxBounds

/-!
# The finite-depth count of exits with a failed sibling test
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite
local notation "R" => sharedShiftCriticalBinaryLawAux

/-- An exit occurring after at least one failed edge test. -/
private def BadExitAt (box exit : Set ℝ) (edge : ℝ → Reproduction → ℕ → Prop)
    (x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  ExitAt box exit (fun _ _ _ => True) x ω u ∧ ¬ExitAt box exit edge x ω u

private theorem badExitAt_cons_in_box {box exit : Set ℝ}
    {edge : ℝ → Reproduction → ℕ → Prop}
    {x : ℝ} (hx : x ∈ box) (ω : ReproductionField) (j : ℕ) (u : Address) :
    BadExitAt box exit edge x ω (j :: u) ↔ if edge x (ω []) j then
      BadExitAt box exit edge (x + (ω []).2 (j - 1)) (subfield ω j) u
    else ExitAt box exit (fun _ _ _ => True) (x + (ω []).2 (j - 1)) (subfield ω j) u := by
  by_cases he : edge x (ω []) j <;> simp [BadExitAt, exitAt_cons, hx, he]

/-- The number of bad exits through a finite depth. -/
private def badExitCount (box exit : Set ℝ) (edge : ℝ → Reproduction → ℕ → Prop)
    (n : ℕ) (x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ((testedGeneration ω (BadExitAt box exit edge x ω) k).card : ℝ≥0∞)

private theorem badAtRoot (box exit : Set ℝ) (edge : ℝ → Reproduction → ℕ → Prop)
    (x : ℝ) (ω : ReproductionField) :
    testedGeneration ω (BadExitAt box exit edge x ω) 0 = ∅ := by
  simp [testedGeneration, generation, Finset.filter_singleton, BadExitAt, ExitAt]

private theorem badExitCount_succ {box exit : Set ℝ} {edge : ℝ → Reproduction → ℕ → Prop}
    (n : ℕ) (x : ℝ) (ω : ReproductionField) (hbin : (ω []).1 = 2) :
    badExitCount box exit edge (n + 1) x ω =
      if x ∈ box then ∑ i : Fin 2, if edge x (ω []) (i.val + 1) then
        badExitCount box exit edge n (x + (ω []).2 i.val) (subfield ω (i.val + 1))
      else exitCount box exit (fun _ _ _ => True) n
        (x + (ω []).2 i.val) (subfield ω (i.val + 1))
      else 0 := by
  unfold badExitCount exitCount
  rw [Finset.sum_range_succ', badAtRoot]
  simp only [Finset.card_empty, Nat.cast_zero, add_zero, testedGeneration_succ ω _ hbin,
    Nat.cast_add]
  by_cases hb : x ∈ box
  · simp_rw [badExitAt_cons_in_box hb]
    simp only [hb, ite_true, Fin.sum_univ_two]
    by_cases h₁ : edge x (ω []) 1 <;> by_cases h₂ : edge x (ω []) 2 <;>
      simp [h₁, h₂, Finset.sum_add_distrib]
  · simp [hb, testedGeneration, BadExitAt, exitAt_cons]

private theorem lintegral_tsum_bad_le {box exit : Set ℝ}
    {edge : ℝ → Reproduction → ℕ → Prop} (x : ℝ) {b : ℝ≥0∞}
    (hm : ∀ n, Measurable (badExitCount box exit edge n x))
    (hb : ∀ n, (∫⁻ ω, badExitCount box exit edge n x ω ∂P) ≤ b) :
    (∫⁻ ω, ∑' n, ((testedGeneration ω (BadExitAt box exit edge x ω) n).card : ℝ≥0∞) ∂P) ≤ b := by
  have he (ω : ReproductionField) :
      (∑' n, ((testedGeneration ω (BadExitAt box exit edge x ω) n).card : ℝ≥0∞)) =
        ⨆ n, badExitCount box exit edge n x ω := by
    have ht : Filter.Tendsto (fun n : ℕ => n + 1) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop.2
      intro n
      exact Filter.eventually_atTop.2 ⟨n, fun m hm => by omega⟩
    rw [ENNReal.tsum_eq_iSup_nat' ht]
    rfl
  simp_rw [he]
  rw [lintegral_iSup hm (fun _ _ hnm _ => Finset.sum_le_sum_of_subset
    (Finset.range_mono (Nat.succ_le_succ hnm)))]
  exact iSup_le hb

private theorem lintegral_bad_children_le {B C : ℝ → ReproductionField → ℝ≥0∞}
    (hm : Measurable (fun p : ℝ × ReproductionField => C p.1 p.2))
    (hb : Measurable (fun p : ℝ × ReproductionField => B p.1 p.2))
    {edge : ℝ → Reproduction → ℕ → Prop} (hE : ∀ x j, MeasurableSet {r | edge x r j})
    {F G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hmean : ∀ z, (∫⁻ ω, C z ω ∂P) ≤ F z) (ih : ∀ z, (∫⁻ ω, B z ω ∂P) ≤ G z) (x : ℝ) :
    (∫⁻ ω, ∑ i : Fin 2, if edge x (ω []) (i.val + 1) then
      B (x + (ω []).2 i.val) (subfield ω (i.val + 1)) else
      C (x + (ω []).2 i.val) (subfield ω (i.val + 1)) ∂P) ≤
      (∫⁻ u, G (x + u) ∂intensity R) +
        (∫⁻ r, ∑ i : Fin 2, if edge x r (i.val + 1) then 0 else F (x + r.2 i.val) ∂R) := by
  let f (i : Fin 2) (r : Reproduction) (ω : ReproductionField) :=
    if edge x r (i.val + 1) then B (x + r.2 i.val) ω else C (x + r.2 i.val) ω
  have hf (i : Fin 2) : Measurable
      (fun p : Reproduction × (Fin 2 → ReproductionField) => f i p.1 (p.2 i)) := by
    have hi : Measurable (fun p : Reproduction × (Fin 2 → ReproductionField) =>
        (x + p.1.2 i.val, p.2 i)) := by fun_prop
    exact Measurable.ite ((hE x (i.val + 1)).preimage measurable_fst)
      (hb.comp hi) (hm.comp hi)
  rw [lintegral_splitField (F := fun p => ∑ i : Fin 2, f i p.1 (p.2 i))
    (Finset.measurable_fun_sum _ fun i _ => hf i)]
  have hinner (r : Reproduction) :
      (∫⁻ p, ∑ i : Fin 2, f i r (p i) ∂(Measure.pi fun _ : Fin 2 => P)) ≤
        ∑ i : Fin 2, (G (x + r.2 i.val) +
          if edge x r (i.val + 1) then 0 else F (x + r.2 i.val)) := by
    have hfr (i : Fin 2) : Measurable (fun p : Fin 2 → ReproductionField => f i r (p i)) :=
      (hf i).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_finsetSum _ (fun i _ => hfr i)]
    apply Finset.sum_le_sum
    intro i _
    by_cases hei : edge x r (i.val + 1)
    · simp only [f, ite_eq_left hei, add_zero]
      have hmi : Measurable (B (x + r.2 i.val)) :=
        hb.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_map hmi (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin 2 => P) i).map_eq]
      exact ih _
    · simp only [f, ite_eq_right hei]
      have hmi : Measurable (C (x + r.2 i.val)) :=
        hm.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_map hmi (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin 2 => P) i).map_eq]
      exact (hmean _).trans (by simp)
  refine (lintegral_mono hinner).trans ?_
  have hGsum : Measurable (fun r : Reproduction => ∑ i : Fin 2, G (x + r.2 i.val)) :=
    Finset.measurable_fun_sum _ fun _ _ => hG.comp (by fun_prop)
  simp_rw [Finset.sum_add_distrib]
  have hg : Measurable (fun u => G (x + u)) := hG.comp (measurable_const.add measurable_id)
  rw [lintegral_add_left hGsum, lintegral_root_two hg]


private theorem lintegral_badExitCount_le {box exit : Set ℝ}
    {edge : ℝ → Reproduction → ℕ → Prop}
    (hm : ∀ n, Measurable (fun p : ℝ × ReproductionField =>
      exitCount box exit (fun _ _ _ => True) n p.1 p.2))
    (hb : ∀ n, Measurable (fun p : ℝ × ReproductionField =>
      badExitCount box exit edge n p.1 p.2))
    (hE : ∀ x j, MeasurableSet {r | edge x r j})
    {F G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hmean : ∀ n z, (∫⁻ ω, exitCount box exit (fun _ _ _ => True) n z ω ∂P) ≤ F z)
    (hstep : ∀ x ∈ box, (∫⁻ u, G (x + u) ∂intensity R) +
      (∫⁻ r, ∑ i : Fin 2, if edge x r (i.val + 1) then 0 else F (x + r.2 i.val) ∂R) ≤ G x)
    (n : ℕ) (x : ℝ) : (∫⁻ ω, badExitCount box exit edge n x ω ∂P) ≤ G x := by
  let B := badExitCount box exit edge
  let C := exitCount box exit (fun _ _ _ => True)
  induction n generalizing x with
  | zero => simp [badExitCount, badAtRoot]
  | succ n ih =>
    by_cases hx : x ∈ box
    · have hC : (fun ω => B (n + 1) x ω) =ᵐ[P] fun ω =>
          ∑ i : Fin 2, if edge x (ω []) (i.val + 1) then
            B n (x + (ω []).2 i.val) (subfield ω (i.val + 1))
          else C n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) := by
        filter_upwards [ae_binary] with ω hω
        simp [C, B, badExitCount_succ n x ω (hω []), hx]
      rw [lintegral_congr_ae hC]
      exact (lintegral_bad_children_le (B := B n) (C := C n)
        (hm n) (hb n) hE hG (hmean n) ih x).trans (hstep x hx)
    · have hC : (fun ω => B (n + 1) x ω) =ᵐ[P] fun _ => 0 := by
        filter_upwards [ae_binary] with ω hω
        simp [B, badExitCount_succ n x ω (hω []), hx]
      rw [lintegral_congr_ae hC]
      simp

end BGW.BranchingRandomWalk.CriticalProgenyMoments
