/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxBounds

/-!
# The finite-depth second-moment recursion
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

local notation "R" => sharedShiftCriticalBinaryLawAux

private theorem lintegral_splitField_two
    {F : Reproduction × (ReproductionField × ReproductionField) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ ω, F (ω [], subfield ω 1, subfield ω 2) ∂P) =
      ∫⁻ r, ∫⁻ f, F (r, f) ∂(P.prod P) ∂R := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ReproductionField)
  have hm : Measurable (fun p : Reproduction × (Fin 2 → ReproductionField) =>
      F (p.1, e p.2)) :=
    hF.comp (measurable_fst.prodMk (e.measurable.comp measurable_snd))
  rw [show (fun ω : ReproductionField => F (ω [], subfield ω 1, subfield ω 2)) =
    (fun ω => F (ω [], e (fun i => subfield ω (i.val + 1)))) by rfl]
  rw [lintegral_splitField hm]
  apply lintegral_congr
  intro r
  have hFr : Measurable (fun f => F (r, f)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_map hFr e.measurable, (measurePreserving_piFinTwo
    (fun _ : Fin 2 => P)).map_eq]

private theorem exitCount_square_mono (box exit : Set ℝ)
    (x : ℝ) (ω : ReproductionField) :
    Monotone (fun n => exitCount box exit (fun _ _ _ => True) n x ω ^ 2) := by
  intro n m hnm
  change exitCount box exit (fun _ _ _ => True) n x ω ^ 2 ≤
    exitCount box exit (fun _ _ _ => True) m x ω ^ 2
  apply pow_le_pow_left' _ 2
  unfold exitCount
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))

private theorem lintegral_tsum_exit_sq_le (box exit : Set ℝ) (x : ℝ) {b : ℝ≥0∞}
    (hm : ∀ n, Measurable (exitCount box exit (fun _ _ _ => True) n x))
    (hb : ∀ n, (∫⁻ ω, exitCount box exit (fun _ _ _ => True) n x ω ^ 2 ∂P) ≤ b) :
    (∫⁻ ω, (∑' n, ((testedGeneration ω
      (ExitAt box exit (fun _ _ _ => True) x ω) n).card : ℝ≥0∞)) ^ 2 ∂P) ≤ b := by
  have he (ω : ReproductionField) :
      (⨆ n, exitCount box exit (fun _ _ _ => True) n x ω) ^ 2 =
        ⨆ n, exitCount box exit (fun _ _ _ => True) n x ω ^ 2 := by
    let f := fun n => exitCount box exit (fun _ _ _ => True) n x ω
    have hmono : Monotone f := by
      intro n m hnm
      dsimp [f, exitCount]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))
    change (⨆ n, f n) ^ 2 = ⨆ n, f n ^ 2
    simp only [pow_two, ENNReal.iSup_mul, ENNReal.mul_iSup]
    refine le_antisymm (iSup_le fun n => iSup_le fun m => ?_)
      (iSup_le fun n => (le_iSup (fun m => f m * f n) n).trans
        (le_iSup (fun k => ⨆ m, f m * f k) n))
    exact (mul_le_mul' (hmono (le_max_right n m)) (hmono (le_max_left n m))).trans
      (le_iSup (fun k => f k * f k) (max n m))
  simp_rw [← iSup_exitCount, he]
  rw [lintegral_iSup (fun n => (hm n).pow_const 2)
    (fun _ _ hnm ω => exitCount_square_mono box exit x ω hnm)]
  exact iSup_le hb

private theorem lintegral_two_children_sq_le {C : ℝ → ReproductionField → ℝ≥0∞}
    (hm : Measurable (fun p : ℝ × ReproductionField => C p.1 p.2))
    {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hmean : ∀ z, (∫⁻ ω, C z ω ∂P) ≤ F z) (ih : ∀ z, (∫⁻ ω, C z ω ^ 2 ∂P) ≤ G z)
    (x : ℝ) :
    (∫⁻ ω, (C (x + (ω []).2 0) (subfield ω 1) + C (x + (ω []).2 1) (subfield ω 2)) ^ 2
      ∂P) ≤ (∫⁻ u, G (x + u) ∂intensity R) +
        2 * (∫⁻ r, F (x + r.2 0) * F (x + r.2 1) ∂R) := by
  let c₀ := fun (p : Reproduction × (ReproductionField × ReproductionField)) =>
    C (x + p.1.2 0) p.2.1
  let c₁ := fun (p : Reproduction × (ReproductionField × ReproductionField)) =>
    C (x + p.1.2 1) p.2.2
  have hm₀ : Measurable c₀ := hm.comp
    (show Measurable (fun p : Reproduction × (ReproductionField × ReproductionField) =>
      (x + p.1.2 0, p.2.1)) by fun_prop)
  have hm₁ : Measurable c₁ := hm.comp
    (show Measurable (fun p : Reproduction × (ReproductionField × ReproductionField) =>
      (x + p.1.2 1, p.2.2)) by fun_prop)
  rw [lintegral_splitField_two (F := fun p => (c₀ p + c₁ p) ^ 2) ((hm₀.add hm₁).pow_const 2)]
  have hinner (r : Reproduction) :
      (∫⁻ p, (c₀ (r, p) + c₁ (r, p)) ^ 2 ∂(P.prod P)) ≤
        G (x + r.2 0) + G (x + r.2 1) + 2 * (F (x + r.2 0) * F (x + r.2 1)) := by
    let g₀ := C (x + r.2 0)
    let g₁ := C (x + r.2 1)
    have h₀ : Measurable g₀ := hm.comp (measurable_const.prodMk measurable_id)
    have h₁ : Measurable g₁ := hm.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ p, (g₀ p.1 + g₁ p.2) ^ 2 ∂(P.prod P)) ≤ _
    simp_rw [show ∀ a b : ℝ≥0∞, (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) by
      intro a b; ring]
    have h₀m : Measurable (fun p : ReproductionField × ReproductionField => g₀ p.1 ^ 2) :=
      (h₀.comp measurable_fst).pow_const 2
    have h₁m : Measurable (fun p : ReproductionField × ReproductionField => g₁ p.2 ^ 2) :=
      (h₁.comp measurable_snd).pow_const 2
    have hsm : Measurable (fun p : ReproductionField × ReproductionField =>
        g₀ p.1 ^ 2 + g₁ p.2 ^ 2) := h₀m.add h₁m
    have hprod : Measurable (fun p : ReproductionField × ReproductionField =>
        g₀ p.1 * g₁ p.2) := (h₀.comp measurable_fst).mul (h₁.comp measurable_snd)
    rw [lintegral_add_left hsm, lintegral_add_left h₀m,
      ← lintegral_map (h₀.pow_const 2) measurable_fst, Measure.map_fst_prod,
      ← lintegral_map (h₁.pow_const 2) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, lintegral_const_mul _ hprod,
      lintegral_prod_mul h₀.aemeasurable h₁.aemeasurable]
    exact add_le_add (add_le_add (ih _) (ih _))
      (mul_le_mul_right (mul_le_mul' (hmean _) (hmean _)) 2)
  refine (lintegral_mono hinner).trans ?_
  have hGs : Measurable (fun r : Reproduction => G (x + r.2 0) + G (x + r.2 1)) :=
    (hG.comp (by fun_prop)).add (hG.comp (by fun_prop))
  have hFs : Measurable (fun r : Reproduction => F (x + r.2 0) * F (x + r.2 1)) :=
    (hF.comp (by fun_prop)).mul (hF.comp (by fun_prop))
  rw [lintegral_add_left hGs, lintegral_const_mul _ hFs]
  have hg : Measurable (fun u => G (x + u)) := hG.comp (measurable_const.add measurable_id)
  apply le_of_eq
  simpa [Fin.sum_univ_two] using
    congrArg (fun z => z + 2 * (∫⁻ r, F (x + r.2 0) * F (x + r.2 1) ∂R))
      (lintegral_root_two hg)

private theorem lintegral_exitCount_sq_le
    {box exit : Set ℝ} (hdisj : Disjoint box exit)
    (hm : ∀ n, Measurable (fun p : ℝ × ReproductionField =>
      exitCount box exit (fun _ _ _ => True) n p.1 p.2))
    {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hmean : ∀ n z, (∫⁻ ω, exitCount box exit (fun _ _ _ => True) n z ω ∂P) ≤ F z)
    (hterm : ∀ x ∈ exit, 1 ≤ G x)
    (hstep : ∀ x ∈ box, (∫⁻ u, G (x + u) ∂intensity R) +
      2 * (∫⁻ r, F (x + r.2 0) * F (x + r.2 1) ∂R) ≤ G x)
    (n : ℕ) (x : ℝ) :
    (∫⁻ ω, exitCount box exit (fun _ _ _ => True) n x ω ^ 2 ∂P) ≤ G x := by
  let C := exitCount box exit (fun _ _ _ => True)
  have hbase (z : ℝ) : ((if z ∈ exit then 1 else 0) : ℝ≥0∞) ^ 2 ≤ G z := by
    by_cases hz : z ∈ exit
    · simpa [hz] using hterm z hz
    · simp [hz]
  induction n generalizing x with
  | zero => simpa only [exitCount_zero, lintegral_const, measure_univ, mul_one] using hbase x
  | succ n ih =>
    by_cases hx : x ∈ box
    · have hnx : x ∉ exit := disjoint_left.mp hdisj hx
      have hC : (fun ω => C (n + 1) x ω ^ 2) =ᵐ[P] fun ω =>
          (C n (x + (ω []).2 0) (subfield ω 1) +
            C n (x + (ω []).2 1) (subfield ω 2)) ^ 2 := by
        filter_upwards [ae_binary] with ω hω
        simp [C, exitCount_succ n x ω (hω []), hx, hnx, Fin.sum_univ_two]
      rw [lintegral_congr_ae hC]
      exact (lintegral_two_children_sq_le (C := C n) (hm n) hF hG (hmean n) ih x).trans
        (hstep x hx)
    · have hC : (fun ω => C (n + 1) x ω ^ 2) =ᵐ[P]
          fun _ => ((if x ∈ exit then 1 else 0) : ℝ≥0∞) ^ 2 := by
        filter_upwards [ae_binary] with ω hω
        simp [C, exitCount_succ n x ω (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      exact hbase x

end BGW.BranchingRandomWalk.CriticalProgenyMoments
