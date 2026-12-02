/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.UniformDissection

/-! # Narrow checks for uniform dissections -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.StableTrees BGW.StableTrees.Attraction
open BGW.LocallyFinite hiding leafCountEvent
open BGW.StableTrees.LeafConditioning
open BGW.Combinatorics.Dissection
open scoped ENNReal NNReal Topology BGW.Laminations

namespace BGW.Laminations

noncomputable section

private theorem acceptance_triangle_diagonals_empty (D : PolygonDissection 2) :
    D.diagonals = ∅ := by
  let _ : DecidablePred (IsDiagonal (n := 2)) := fun e => by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hdiag := D.isDiagonal e he
  revert hdiag
  refine Sym2.inductionOn e (fun a b => ?_)
  intro hdiag
  fin_cases a <;> fin_cases b <;> revert hdiag <;> decide

private theorem acceptance_triangle_cases (D : PolygonDissection 2) :
    D = PolygonDissection.empty 2 :=
  PolygonDissection.ext (acceptance_triangle_diagonals_empty D)

private def acceptanceQuadrilateral13 : PolygonDissection 3 :=
  PolygonDissection.singleton s(1,3) (by
    let _ : Decidable (IsDiagonal (n := 3) s(1,3)) := by
      unfold IsDiagonal IsBoundary boundarySide
      infer_instance
    decide)

/-- The quadrilateral split by its `(0,2)` diagonal. -/
private def acceptanceQuadrilateral02 : PolygonDissection 3 :=
  PolygonDissection.singleton s(0,2) (by
    let _ : Decidable (IsDiagonal (n := 3) s(0,2)) := by
      unfold IsDiagonal IsBoundary boundarySide
      infer_instance
    decide)

private theorem acceptance_quad_diagonal_choices {e : Sym2 (Fin 4)}
    (he : IsDiagonal (n := 3) e) : e = s(0,2) ∨ e = s(1,3) := by
  let _ : DecidablePred (IsDiagonal (n := 3)) := fun e => by
    unfold IsDiagonal IsBoundary boundarySide
    infer_instance
  revert he
  refine Sym2.inductionOn e (fun a b => ?_)
  intro hdiag
  fin_cases a <;> fin_cases b <;> revert hdiag <;> decide

private theorem acceptance_crossQuad : Cross (n := 3) s(0,2) s(1,3) := by
  let _ : Decidable (Cross (n := 3) s(0,2) s(1,3)) := by
    unfold Cross CyclicBetween
    infer_instance
  decide

private theorem acceptance_quad_cases (D : PolygonDissection 3) :
    D = PolygonDissection.empty 3 ∨ D = acceptanceQuadrilateral02 ∨
      D = acceptanceQuadrilateral13 := by
  by_cases h02 : s(0,2) ∈ D.diagonals
  · by_cases h13 : s(1,3) ∈ D.diagonals
    · exact False.elim (D.noncrossing _ h02 _ h13 acceptance_crossQuad)
    · have hs : D.diagonals = {s(0,2)} := by
        apply Finset.Subset.antisymm
        · intro e he
          rcases acceptance_quad_diagonal_choices (D.isDiagonal e he) with rfl | rfl
          · exact Finset.mem_singleton_self _
          · exact False.elim (h13 he)
        · exact Finset.singleton_subset_iff.mpr h02
      exact Or.inr (Or.inl (PolygonDissection.ext hs))
  · by_cases h13 : s(1,3) ∈ D.diagonals
    · have hs : D.diagonals = {s(1,3)} := by
        apply Finset.Subset.antisymm
        · intro e he
          rcases acceptance_quad_diagonal_choices (D.isDiagonal e he) with rfl | rfl
          · exact False.elim (h02 he)
          · exact Finset.mem_singleton_self _
        · exact Finset.singleton_subset_iff.mpr h13
      exact Or.inr (Or.inr (PolygonDissection.ext hs))
    · have hs : D.diagonals = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        rcases acceptance_quad_diagonal_choices (D.isDiagonal e he) with rfl | rfl
        · exact h02 he
        · exact h13 he
      exact Or.inl (PolygonDissection.ext hs)

private def acceptanceDissectionOfFin3 (i : Fin 3) : PolygonDissection 3 :=
  if i = 0 then PolygonDissection.empty 3
  else if i = 1 then acceptanceQuadrilateral02 else acceptanceQuadrilateral13

private noncomputable def acceptanceFinThreeEquivDissection : Fin 3 ≃ PolygonDissection 3 :=
  Equiv.ofBijective acceptanceDissectionOfFin3 (by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [acceptanceDissectionOfFin3, acceptanceQuadrilateral02,
          acceptanceQuadrilateral13, PolygonDissection.ext_iff, PolygonDissection.singleton]
    · intro D
      rcases acceptance_quad_cases D with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩)

private theorem UniformDissection_geometricTailRealMean {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ∑' j : ℕ, (j : ℝ) * (geometricTailOffspring hc j).toReal =
      c * (2 - c) / (1 - c) ^ 2 := by
  let f : ℕ → ℝ := fun k => k * (geometricTailOffspring hc k).toReal
  have hc0 : 0 ≤ c := hc.1.le
  have hc1 : c < 1 := by linarith [hc.2]
  have hcNorm : ‖c‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1
  have h0 : HasSum (fun k : ℕ => c ^ k) (1 - c)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hcNorm
  have h1 : HasSum (fun k : ℕ => (k : ℝ) * c ^ k) (c / (1 - c) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hcNorm
  have htail : HasSum (fun k : ℕ => f (k + 2))
      (c * (c / (1 - c) ^ 2) + 2 * c * (1 - c)⁻¹) := by
    have h := (h1.mul_left c).add (h0.mul_left (2 * c))
    apply HasSum.congr_fun h
    intro k
    simp only [f, geometricTailOffspring_add_two, ENNReal.toReal_ofReal (pow_nonneg hc0 _)]
    push_cast
    ring
  have hsum : HasSum f
      (c * (c / (1 - c) ^ 2) + 2 * c * (1 - c)⁻¹ + ∑ k ∈ Finset.range 2, f k) :=
    (hasSum_nat_add_iff 2).1 htail
  have hne : 1 - c ≠ 0 := by linarith
  rw [show ∑ k ∈ Finset.range 2, f k = 0 by
      norm_num [f, Finset.sum_range_succ, geometricTailOffspring_one], add_zero,
    show c * (c / (1 - c) ^ 2) + 2 * c * (1 - c)⁻¹ =
      c * (2 - c) / (1 - c) ^ 2 by field_simp; ring] at hsum
  exact hsum.tsum_eq

/-- The noncritical parameter used to test parameter independence. -/
private def acceptanceNoncriticalParam : ℝ :=
  1 / 4

/-- The noncritical test parameter belongs to the [CurienKortchemski2014NonCrossing] range. -/
private theorem acceptanceNoncriticalParam_mem :
    acceptanceNoncriticalParam ∈ Set.Ioo 0 (1 / 2 : ℝ) := by
  norm_num [acceptanceNoncriticalParam]

/-- The triangle has no diagonal, hence exactly one dissection. -/
private theorem acceptance_card_polygon_two : Fintype.card (PolygonDissection 2) = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨PolygonDissection.empty 2, acceptance_triangle_cases⟩

/-- The quadrilateral has the empty dissection and two one-diagonal dissections. -/
private theorem acceptance_card_polygon_three : Fintype.card (PolygonDissection 3) = 3 := by
  simpa using (Fintype.card_congr acceptanceFinThreeEquivDissection).symm

/-- First consumer of the premise-free Brownian uniform-dissection theorem. -/
private theorem acceptance_tendsto_uniformDissectionLaw_brownianTriangulation :
    Tendsto uniformDissectionLaw atTop (𝓝 brownianTriangulationLaw) := by
  exact tendsto_uniformDissectionLaw_brownianTriangulation

/-- On the triangle, the geometric uniform law is the Dirac law at the empty dissection. -/
private theorem acceptance_uniformDissectionLaw_two :
    uniformDissectionLaw 2 =
      ⟨Measure.dirac (polygonDissectionCompact (PolygonDissection.empty 2)),
        inferInstance⟩ := by
  have hpmf : uniformDissectionPMF 2 = PMF.pure (PolygonDissection.empty 2) := by
    ext D
    rw [acceptance_triangle_cases D, uniformDissectionPMF_apply,
      acceptance_card_polygon_two]
    simp
  apply ProbabilityMeasure.toMeasure_injective
  change ((uniformDissectionPMF 2).map polygonDissectionCompact).toMeasure =
    Measure.dirac (polygonDissectionCompact (PolygonDissection.empty 2))
  rw [hpmf, PMF.pure_map, PMF.toMeasure_pure]

/-- The empty and `(0,2)`-split quadrilaterals have distinct compact images, each of mass
`1/3`. -/
private theorem acceptance_uniformDissectionLaw_three_atoms :
    polygonDissectionCompact (PolygonDissection.empty 3) ≠
        polygonDissectionCompact acceptanceQuadrilateral02 ∧
    (uniformDissectionLaw 3 : Measure (NonemptyCompacts ClosedDisk))
        {polygonDissectionCompact (PolygonDissection.empty 3)} = (3 : ℝ≥0∞)⁻¹ ∧
    (uniformDissectionLaw 3 : Measure (NonemptyCompacts ClosedDisk))
        {polygonDissectionCompact acceptanceQuadrilateral02} = (3 : ℝ≥0∞)⁻¹ := by
  have hne : PolygonDissection.empty 3 ≠ acceptanceQuadrilateral02 := by
    intro h
    have hd := congrArg PolygonDissection.diagonals h
    have hm : s(0,2) ∈ acceptanceQuadrilateral02.diagonals := by
      simp [acceptanceQuadrilateral02, PolygonDissection.singleton]
    rw [← hd] at hm
    simp at hm
  refine ⟨fun h => hne (polygonDissectionCompact_injective (by omega) h), ?_, ?_⟩
  · simpa [acceptance_card_polygon_three] using
      uniformDissectionLaw_apply_polygonDissectionCompact (by omega)
        (PolygonDissection.empty 3)
  · simpa [acceptance_card_polygon_three] using
      uniformDissectionLaw_apply_polygonDissectionCompact (by omega) acceptanceQuadrilateral02

/-- The zero-offspring atom at the critical parameter has the explicit radical form. -/
private theorem test_geometricTailCriticalOffspring_zero :
    geometricTailCriticalOffspring 0 = ENNReal.ofReal (2 - Real.sqrt 2) := by
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hne : Real.sqrt 2 - 1 ≠ 0 := by
    have hs1 : 1 < Real.sqrt 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    linarith
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hzero : (1 - 2 * (1 - (Real.sqrt 2)⁻¹)) /
      (1 - (1 - (Real.sqrt 2)⁻¹)) = 2 - Real.sqrt 2 := by
    field_simp [ne_of_gt hs0, hne]
    nlinarith
  rw [geometricTailCriticalOffspring, geometricTailOffspring_zero, geometricTailCriticalParam, hzero]

/-- At `c = 1/4`, the mean of [CurienKortchemski2014NonCrossing] is `7/9`;
in particular, that law is not critical. -/
private theorem test_geometricTailOffspring_noncritical :
    (∑' j : ℕ, (j : ℝ≥0∞) * geometricTailOffspring acceptanceNoncriticalParam_mem j) = 7 / 9 ∧
      ¬ IsCritical (geometricTailOffspring acceptanceNoncriticalParam_mem) := by
  have hreal := UniformDissection_geometricTailRealMean acceptanceNoncriticalParam_mem
  have hvalue : acceptanceNoncriticalParam * (2 - acceptanceNoncriticalParam) /
      (1 - acceptanceNoncriticalParam) ^ 2 = 7 / 9 := by
    norm_num [acceptanceNoncriticalParam]
  rw [hvalue] at hreal
  have htoReal : (∑' j : ℕ, (j : ℝ≥0∞) *
      geometricTailOffspring acceptanceNoncriticalParam_mem j).toReal = 7 / 9 := by
    rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (by finiteness)
      ((geometricTailOffspring acceptanceNoncriticalParam_mem).apply_ne_top j))]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using hreal
  have htop : (∑' j : ℕ, (j : ℝ≥0∞) *
      geometricTailOffspring acceptanceNoncriticalParam_mem j) ≠ ∞ := by
    intro h
    rw [h] at htoReal
    norm_num at htoReal
  have hmean : (∑' j : ℕ, (j : ℝ≥0∞) *
      geometricTailOffspring acceptanceNoncriticalParam_mem j) = 7 / 9 := by
    apply (ENNReal.toReal_eq_toReal_iff' htop (by finiteness)).mp
    simpa [ENNReal.toReal_div] using htoReal
  refine ⟨hmean, ?_⟩
  change (∑' j : ℕ, (j : ℝ≥0∞) * geometricTailOffspring acceptanceNoncriticalParam_mem j) ≠ 1
  rw [hmean]
  intro h
  have hr := congrArg ENNReal.toReal h
  norm_num [ENNReal.toReal_div] at hr

/-- The compact uniform-law identification applies at a noncritical parameter. -/
private theorem acceptance_uniformDissectionLaw_eq_leafConditioned_noncritical {n : ℕ}
    (hn : 2 ≤ n) :
    uniformDissectionLaw n =
      leafConditionedDissectionLaw (geometricTailOffspring acceptanceNoncriticalParam_mem) n := by
  exact uniformDissectionLaw_eq_leafConditioned acceptanceNoncriticalParam_mem hn

/-- The same compact uniform-law identification applies at the critical parameter. -/
private theorem acceptance_uniformDissectionLaw_eq_leafConditioned_critical {n : ℕ}
    (hn : 2 ≤ n) :
    uniformDissectionLaw n = leafConditionedDissectionLaw geometricTailCriticalOffspring n := by
  exact uniformDissectionLaw_eq_leafConditioned geometricTailCriticalParam_mem hn

end

end BGW.Laminations
