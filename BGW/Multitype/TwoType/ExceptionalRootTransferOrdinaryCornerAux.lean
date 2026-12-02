/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferCornerBoundAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux
import Mathlib.Order.LatticeIntervals

/-!
# Ordinary black-corner tails by rerooting and domination

The deterministic reduced-tree estimate controls a large black right-corner maximum by the
reduced height and Łukasiewicz maximum. Exact rerooting transports the event to white-rooted
cells, where normalized domination transfers the ordinary tail bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

private theorem outerMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (ENNReal.tsum_le_tsum fun a => Set.indicator_le_self s p a).trans (le_of_eq p.tsum_coe)

private theorem rerooted_outerMeasure_le (w : VertexType → ℕ → ℝ≥0)
    (N A : ℕ) (C : ℝ≥0) (hN : 0 < N) (hA : 0 < A)
    (hb : 0 < countNormalizer w .even N A) (ho : 0 < countNormalizer w .odd N A)
    (hdom : ∀ t, rerootedWhiteRootPMF w N A
      (rerootedWhiteRootNormalizer_pos w N A hN hA hb) t ≤
        (C : ℝ≥0∞) * countPMF w .odd N A ho t)
    (δ scale : ℝ) :
    (countPMF w .even N A hb).toOuterMeasure
      {t | δ ≤ (lukasiewiczMaximum (reducedWhiteSubtree t.1.tree) : ℝ) / scale ∨
        δ ≤ ((reducedWhiteSubtree t.1.tree).treeHeight : ℝ) / scale} ≤
      (C : ℝ≥0∞) * (countPMF w .odd N A ho).toOuterMeasure
        {t | δ ≤ (lukasiewiczMaximum (reduceEvenDepth t.1.tree) : ℝ) / scale ∨
          δ ≤ ((reduceEvenDepth t.1.tree).treeHeight : ℝ) / scale} := by
  classical
  let e := rerootCountCellEquiv N A hN hA
  let S : Set (CountCell .odd N A) :=
    {t | δ ≤ (lukasiewiczMaximum (reduceEvenDepth t.1.tree) : ℝ) / scale ∨
      δ ≤ ((reduceEvenDepth t.1.tree).treeHeight : ℝ) / scale}
  have hset : e ⁻¹' S = {t : CountCell .even N A |
      δ ≤ (lukasiewiczMaximum (reducedWhiteSubtree t.1.tree) : ℝ) / scale ∨
        δ ≤ ((reducedWhiteSubtree t.1.tree).treeHeight : ℝ) / scale} := by
    ext t
    rfl
  calc
    _ = ((countPMF w .even N A hb).map e).toOuterMeasure S := by
      rw [PMF.toOuterMeasure_map_apply, hset]
    _ = (rerootedWhiteRootPMF w N A
        (rerootedWhiteRootNormalizer_pos w N A hN hA hb)).toOuterMeasure S := by
      rw [map_rerootedWhiteRootPMF]
    _ ≤ _ := by
      simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro t
      by_cases ht : t ∈ S
      · have htS := ht
        change δ ≤ (lukasiewiczMaximum (reduceEvenDepth t.1.tree) : ℝ) / scale ∨
          δ ≤ ((reduceEvenDepth t.1.tree).treeHeight : ℝ) / scale at ht
        have ht' : t ∈ {t : CountCell .odd N A |
            δ ≤ (lukasiewiczMaximum (reduceEvenDepth t.1.tree) : ℝ) / scale ∨
              δ ≤ ((reduceEvenDepth t.1.tree).treeHeight : ℝ) / scale} := ht
        simpa only [Set.indicator, htS, ht', ↓reduceIte] using hdom t
      · simp [Set.indicator, ht]

/-- Ordinary corner estimate from the white-rooted ordinary excursion. The reduced-walk maximum
bound at line 3615 is the consequence of colour-exchanged ordinary `prop:final` needed here.
The prefix deviation estimate above also supplies height and maximum bounds jointly on the
size scale via the polynomial normalizer lower bound. Exact rerooting and domination transfer
these bounds to the black-rooted cell. -/
theorem ordinary_blackRightCornerMax_div_tendsto
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ)
    (hN : ∀ n, 0 < N n) (hA : ∀ n, 0 < A n)
    (hb : ∀ n, 0 < countNormalizer (w n) .even (N n) (A n))
    (ho : ∀ n, 0 < countNormalizer (w n) .odd (N n) (A n))
    (C : ℝ≥0)
    (hdom : ∀ n t, rerootedWhiteRootPMF (w n) (N n) (A n)
      (rerootedWhiteRootNormalizer_pos (w n) (N n) (A n) (hN n) (hA n) (hb n)) t ≤
        (C : ℝ≥0∞) * countPMF (w n) .odd (N n) (A n) (ho n) t)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hwhite : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      ((countPMF (w n) .odd (N n) (A n) (ho n)).toOuterMeasure
        {t | δ ≤ (lukasiewiczMaximum (reduceEvenDepth t.1.tree) : ℝ) / scale n ∨
          δ ≤ ((reduceEvenDepth t.1.tree).treeHeight : ℝ) / scale n}).toReal) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ((countPMF (w n) .even (N n) (A n) (hb n)).toOuterMeasure
      {t | ε ≤ (countCellBlackRightCornerMax t : ℝ) / scale n}).toReal) atTop (𝓝 0) := by
  let P : ℕ → ℝ := fun n => ((countPMF (w n) .even (N n) (A n) (hb n)).toOuterMeasure
    {t | ε ≤ (countCellBlackRightCornerMax t : ℝ) / scale n}).toReal
  let Q : ℕ → ℝ := fun n =>
    ((C : ℝ≥0∞) * (countPMF (w n) .odd (N n) (A n) (ho n)).toOuterMeasure
    {t | ε / 4 ≤ (lukasiewiczMaximum (reduceEvenDepth t.1.tree) : ℝ) / scale n ∨
      ε / 4 ≤ ((reduceEvenDepth t.1.tree).treeHeight : ℝ) / scale n}).toReal
  have hQ : Tendsto Q atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := (C : ℝ≥0∞).toReal)).mul
      (hwhite (ε / 4) (by positivity))
    simpa only [Q, ENNReal.toReal_mul, zero_mul, mul_zero] using hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ
    (Eventually.of_forall fun n => ENNReal.toReal_nonneg)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hscale.eventually_ge_atTop (8 / ε))
  refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
  have hn' := hn₀ n hn
  have hs : 0 < scale n := by
    have h8 : 0 < 8 / ε := by positivity
    linarith
  have hδ : ε / 4 * scale n ≥ 2 := by
    rw [div_le_iff₀ hε] at hn'
    nlinarith
  let E := {t : CountCell .even (N n) (A n) |
    ε ≤ (countCellBlackRightCornerMax t : ℝ) / scale n}
  let S := {t : CountCell .even (N n) (A n) |
    ε / 4 ≤ (lukasiewiczMaximum (reducedWhiteSubtree t.1.tree) : ℝ) / scale n ∨
      ε / 4 ≤ ((reducedWhiteSubtree t.1.tree).treeHeight : ℝ) / scale n}
  have hsub : E ⊆ S := by
    intro t ht
    have ht' : ε * scale n ≤ countCellBlackRightCornerMax t := by
      exact (le_div_iff₀ hs).mp ht
    have hc := blackRightCornerMax_le_reducedHeight_add_lukasiewicz t
    have hr := blackRootDegree_le_reducedMaximum_add_two t.1.tree
    have hwa : (rootGraftData t.1.tree).whiteDegree = t.1.tree.rootDegree := by
      cases t.1.tree with
      | node ts => simp [rootGraftData, RootGraftData.whiteDegree]
    rw [← hwa] at hr
    have hcR : (countCellBlackRightCornerMax t : ℝ) ≤
        (reducedWhiteSubtree t.1.tree).treeHeight +
          2 * lukasiewiczMaximum (reducedWhiteSubtree t.1.tree) + 2 := by
      have hc' : countCellBlackRightCornerMax t ≤
          (reducedWhiteSubtree t.1.tree).treeHeight +
            2 * lukasiewiczMaximum (reducedWhiteSubtree t.1.tree) + 2 := by
        omega
      exact_mod_cast hc'
    by_contra hnot
    have hnL : lukasiewiczMaximum (reducedWhiteSubtree t.1.tree) < ε / 4 * scale n := by
      have hfin : ¬ε / 4 ≤
          (lukasiewiczMaximum (reducedWhiteSubtree t.1.tree) : ℝ) / scale n := by
        intro hmem
        exact hnot (Or.inl hmem)
      exact (div_lt_iff₀ hs).mp (lt_of_not_ge hfin)
    have hnH : (reducedWhiteSubtree t.1.tree).treeHeight < ε / 4 * scale n := by
      have hfin : ¬ε / 4 ≤ ((reducedWhiteSubtree t.1.tree).treeHeight : ℝ) / scale n := by
        intro hmem
        exact hnot (Or.inr hmem)
      exact (div_lt_iff₀ hs).mp (lt_of_not_ge hfin)
    nlinarith
  have hle := (measure_mono hsub).trans (rerooted_outerMeasure_le (w n) (N n) (A n) C
    (hN n) (hA n) (hb n) (ho n) (hdom n) (ε / 4) (scale n))
  have hfin : (C : ℝ≥0∞) * (countPMF (w n) .odd (N n) (A n) (ho n)).toOuterMeasure
      {t | ε / 4 ≤ (lukasiewiczMaximum (reduceEvenDepth t.1.tree) : ℝ) / scale n ∨
        ε / 4 ≤ ((reduceEvenDepth t.1.tree).treeHeight : ℝ) / scale n} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (outerMeasure_le_one _ _))
  have hleR := ENNReal.toReal_mono hfin hle
  exact hleR

end BGW.Multitype.TwoType
