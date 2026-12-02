/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.LaplaceReverseExitLhutAuxWalk

/-!
Finite-history strip transforms for arbitrary affine positive Laplace walks.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Classical Topology
namespace BGW.BranchingRandomWalk

open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

private theorem laplace_measurable_stripRewardReal (b L : ℝ) {k : ℕ} :
    Measurable (LhutTransform.stripRewardReal b L (k := k)) := by
  have hset : MeasurableSet {V : Fin (k + 1) → ℝ | LhutWalk.stripPrefix L V} := by
    have heq : {V : Fin (k + 1) → ℝ | LhutWalk.stripPrefix L V} =
        ⋂ j : Fin (k + 1), {V | V j ∈ Set.Icc 0 L} := by
      ext V
      simp only [LhutWalk.stripPrefix, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply j)
  apply Measurable.ite hset
  · unfold LhutOcc.reward
    fun_prop
  · exact measurable_const

/-- One strip reward under an affine positive transform equals the ordinary weighted average.
Private to the occupation proof. Twin: `LhutTransform.positive_stripRewardReal_eq`. -/
private theorem laplace_positive_stripRewardReal_eq {a : ℝ} (ha : 0 < a)
    {x b L : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (Q : Measure (ℕ → ℝ))
    (hQ : letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
      IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x) (k : ℕ) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    (∫ ξ, LhutTransform.stripRewardReal b L (fun i : Fin (k + 1) =>
      walkPositions x ξ i.1) ∂Q) =
    (∫ ξ, (if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then
        laplacePositiveWalkWeight a (walkPositions x ξ k) else 0) *
      LhutTransform.stripRewardReal b L (fun i : Fin (k + 1) => walkPositions x ξ i.1)
      ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a)) / laplacePositiveWalkWeight a x := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  have _ := hx
  exact hQ.2 k (LhutTransform.stripRewardReal b L)
    (laplace_measurable_stripRewardReal b L)
    ⟨1, by
      intro V
      by_cases hV : LhutWalk.stripPrefix L V
      · have hlast := hV (Fin.last k)
        simp only [LhutTransform.stripRewardReal, hV, ite_true, LhutOcc.reward,
          abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hlast.2)
      · simp [LhutTransform.stripRewardReal, hV]⟩


/-- Lintegral form of the per-term positive-to-ordinary strip bound, private to the occupation
proof. Twin: `LhutTransform.positive_stripReward_lintegral_le`. -/
private theorem laplace_positive_stripReward_lintegral_le {a : ℝ} (ha : 0 < a)
    {x b L : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hL : 0 ≤ L)
    (Q : Measure (ℕ → ℝ))
    (hQ : letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
      IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x) (k : ℕ) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    (∫⁻ ξ, ENNReal.ofReal (LhutTransform.stripRewardReal b L
      (fun i : Fin (k + 1) => walkPositions x ξ i.1)) ∂Q) ≤
    (ENNReal.ofReal (laplacePositiveWalkWeight a L) /
      ENNReal.ofReal (laplacePositiveWalkWeight a x)) *
      ∫⁻ ξ, ENNReal.ofReal (LhutTransform.stripRewardReal b L
        (fun i : Fin (k + 1) => walkPositions x ξ i.1))
        ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  let _ : IsProbabilityMeasure Q := hQ.1
  have _ := hx
  let P := Measure.infinitePi (fun _ : ℕ => laplaceLaw a)
  let f : (ℕ → ℝ) → ℝ := fun ξ => LhutTransform.stripRewardReal b L
    (fun i : Fin (k + 1) => walkPositions x ξ i.1)
  let g : (ℕ → ℝ) → ℝ := f
  let w : (ℕ → ℝ) → ℝ := fun ξ => (if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then
    laplacePositiveWalkWeight a (walkPositions x ξ k) else 0) * g ξ
  have hf : Measurable f := (laplace_measurable_stripRewardReal b L).comp <|
    Measurable.of_eval fun i => measurable_walkPositions x i.1
  have hg : Measurable g := hf
  have hnonneg : ∀ V : Fin (k + 1) → ℝ, 0 ≤ LhutTransform.stripRewardReal b L V := by
    intro V
    unfold LhutTransform.stripRewardReal
    split_ifs
    · exact Real.exp_nonneg _
    · exact le_rfl
  have habs : ∀ V : Fin (k + 1) → ℝ, |LhutTransform.stripRewardReal b L V| ≤ 1 := by
    intro V
    by_cases hV : LhutWalk.stripPrefix L V
    · have hlast := hV (Fin.last k)
      simp only [LhutTransform.stripRewardReal, hV, ite_true, LhutOcc.reward,
        abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hlast.2)
    · simp [LhutTransform.stripRewardReal, hV]
  have hfI : Integrable f Q := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun ξ => habs _)
  have hgI : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun ξ => habs _)
  have hwmeas : AEMeasurable w P := by
    apply Measurable.aemeasurable
    apply Measurable.mul _ hg
    exact Measurable.ite (by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const (measurable_walkPositions x j))
      ((measurable_laplacePositiveWalkWeight a).comp (measurable_walkPositions x k))
      measurable_const
  have hwbound (ξ : ℕ → ℝ) : |w ξ| ≤ laplacePositiveWalkWeight a L := by
    by_cases hV : LhutWalk.stripPrefix L (fun i : Fin (k + 1) => walkPositions x ξ i.1)
    · have hn : ∀ j ≤ k, 0 ≤ walkPositions x ξ j := fun j hj => (hV ⟨j, by omega⟩).1
      have hk := hV (Fin.last k)
      have hfactor : (if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then
          laplacePositiveWalkWeight a (walkPositions x ξ k) else 0) =
          laplacePositiveWalkWeight a (walkPositions x ξ k) := ite_eq_left hn
      have hk' : walkPositions x ξ k ∈ Set.Icc 0 L := hk
      dsimp only [w, g, f]
      rw [hfactor]
      simp only [LhutTransform.stripRewardReal, hV, ite_true, LhutOcc.reward]
      rw [abs_of_nonneg (mul_nonneg (by
        rw [laplacePositiveWalkWeight_eq hk'.1]
        exact add_nonneg zero_le_one (mul_nonneg ha.le hk'.1)) (Real.exp_nonneg _)),
        laplacePositiveWalkWeight_eq hk'.1, laplacePositiveWalkWeight_eq hL]
      calc
        (1 + a * walkPositions x ξ k) * Real.exp (-b * (L - walkPositions x ξ k)) ≤
            (1 + a * L) * 1 := by
          apply mul_le_mul
          · linarith [mul_le_mul_of_nonneg_left hk'.2 ha.le]
          · rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hk.2)
          · positivity
          · positivity
        _ = 1 + a * L := mul_one _
    · have hn : 0 ≤ laplacePositiveWalkWeight a L := by
        rw [laplacePositiveWalkWeight_eq hL]
        positivity
      simp [w, g, f, LhutTransform.stripRewardReal, hV, hn]
  have hwI : Integrable w P := Integrable.of_bound hwmeas.aestronglyMeasurable
    (laplacePositiveWalkWeight a L) (ae_of_all _ hwbound)
  have hreal := laplace_positive_stripRewardReal_eq (L := L) ha hx hb Q hQ k
  have hpoint (ξ : ℕ → ℝ) : w ξ ≤ laplacePositiveWalkWeight a L * g ξ := by
    by_cases hV : LhutWalk.stripPrefix L (fun i : Fin (k + 1) => walkPositions x ξ i.1)
    · have hn : ∀ j ≤ k, 0 ≤ walkPositions x ξ j := fun j hj => (hV ⟨j, by omega⟩).1
      have hk := hV (Fin.last k)
      have hk' : walkPositions x ξ k ∈ Set.Icc 0 L := hk
      rw [show w ξ = laplacePositiveWalkWeight a (walkPositions x ξ k) * g ξ by
        dsimp only [w]
        rw [ite_eq_left hn]]
      rw [laplacePositiveWalkWeight_eq hk'.1, laplacePositiveWalkWeight_eq hL]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left hk'.2 ha.le]) (hnonneg _)
    · simp [w, g, f, LhutTransform.stripRewardReal, hV]
  have hint : (∫ ξ, w ξ ∂P) ≤ laplacePositiveWalkWeight a L * ∫ ξ, g ξ ∂P :=
    (integral_mono hwI (hgI.const_mul _) hpoint).trans_eq (integral_const_mul _ _)
  calc
    (∫⁻ ξ, ENNReal.ofReal (f ξ) ∂Q) = ENNReal.ofReal (∫ ξ, f ξ ∂Q) :=
      (ofReal_integral_eq_lintegral_ofReal hfI (ae_of_all _ fun ξ => hnonneg _)).symm
    _ = ENNReal.ofReal ((∫ ξ, w ξ ∂P) / laplacePositiveWalkWeight a x) := by
      rw [hreal]
    _ = ENNReal.ofReal (∫ ξ, w ξ ∂P) / ENNReal.ofReal (laplacePositiveWalkWeight a x) :=
      ENNReal.ofReal_div_of_pos (laplacePositiveWalkWeight_pos ha hx)
    _ ≤ ENNReal.ofReal (laplacePositiveWalkWeight a L * ∫ ξ, g ξ ∂P) /
        ENNReal.ofReal (laplacePositiveWalkWeight a x) := by gcongr
    _ = (ENNReal.ofReal (laplacePositiveWalkWeight a L) /
        ENNReal.ofReal (laplacePositiveWalkWeight a x)) * ENNReal.ofReal (∫ ξ, g ξ ∂P) := by
      rw [ENNReal.ofReal_mul (by
        rw [laplacePositiveWalkWeight_eq hL]
        positivity),
        div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl
    _ = (ENNReal.ofReal (laplacePositiveWalkWeight a L) /
        ENNReal.ofReal (laplacePositiveWalkWeight a x)) * ∫⁻ ξ, ENNReal.ofReal (g ξ) ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ fun ξ => hnonneg _)]



end BGW.BranchingRandomWalk
