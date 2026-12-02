/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LeafConditioning.ForestLaw.Factorization
import BGW.StableTrees.LeafConditioning.ForestLaw.Transport
import BGW.StableTrees.LeafConditioning.MarkedForest.Proof
public import BGW.StableTrees.LeafConditioning.Passage.Defs

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/Passage/Kemperman.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.Passage.Kemperman

open BGW.StableTrees.LeafConditioning
open MeasureTheory ProbabilityTheory BGW
open scoped ENNReal

private theorem pi_bienaymeLaw_forestSizeEvent (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (j p : ℕ) :
    Measure.pi (fun _ : Fin j => LocallyFinite.bienaymeLaw μ) (forestSizeEvent j p) =
      BGW.forestWeight (fun d => μ {d}) j p :=
  LocallyFinite.forestLaw_forestSizeEvent μ j p

/-- Marked Kemperman identity for the total progeny and leaf count of a forest. -/
theorem kemperman_leafMarked (μ : Measure ℕ) [IsProbabilityMeasure μ] {j p n : ℕ}
    (hj : 1 ≤ j) (hp : 1 ≤ p) :
    (Measure.pi fun _ : Fin j => LocallyFinite.bienaymeLaw μ) (forestEvent j p n) =
      ((j : ℝ≥0∞) / p) *
        Measure.pi (fun _ : Fin p => μ) (leafMarkedForestBridges j p n) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpT : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hbridge :
      ∑' ω : Fin p → ℕ,
        (leafMarkedForestBridges j p n).indicator (fun ω => ∏ i, μ {ω i}) ω =
          Measure.pi (fun _ : Fin p => μ) (leafMarkedForestBridges j p n) :=
    (BGW.pi_eq_tsum_indicator μ (leafMarkedForestBridges j p n)).symm
  have hkey :=
    MarkedForest.Proof.natCast_mul_forestLeafWeight_eq_natCast_mul_tsum_leafMarkedForestBridges (fun
    d => μ {d}) hj p n
  rw [hbridge] at hkey
  calc
    (Measure.pi fun _ : Fin j => LocallyFinite.bienaymeLaw μ) (forestEvent j p n) =
        forestLeafWeight (fun d => μ {d}) j p n :=
      ForestLaw.Transport.pi_bienaymeLaw_forestEvent μ j p n
    _ = (p : ℝ≥0∞)⁻¹ *
          ((p : ℝ≥0∞) * forestLeafWeight (fun d => μ {d}) j p n) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 hpT, one_mul]
    _ = (p : ℝ≥0∞)⁻¹ *
          ((j : ℝ≥0∞) * Measure.pi (fun _ : Fin p => μ)
            (leafMarkedForestBridges j p n)) := by rw [hkey]
    _ = ((j : ℝ≥0∞) / p) *
          Measure.pi (fun _ : Fin p => μ) (leafMarkedForestBridges j p n) := by
      rw [div_eq_mul_inv]
      ring

/-- Unmarked Kemperman identity for the total progeny of a forest. -/
theorem kemperman_forestSize (μ : Measure ℕ) [IsProbabilityMeasure μ] {j p : ℕ}
    (hj : 1 ≤ j) (hp : 1 ≤ p) :
    (Measure.pi fun _ : Fin j => LocallyFinite.bienaymeLaw μ) (forestSizeEvent j p) =
      ((j : ℝ≥0∞) / p) * Measure.pi (fun _ : Fin p => μ) (countForestBridges j p) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpT : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hkey := BGW.natCast_mul_forestWeight_eq_pi μ hj p
  calc
    (Measure.pi fun _ : Fin j => LocallyFinite.bienaymeLaw μ) (forestSizeEvent j p) =
        BGW.forestWeight (fun d => μ {d}) j p :=
      pi_bienaymeLaw_forestSizeEvent μ j p
    _ = (p : ℝ≥0∞)⁻¹ *
          ((p : ℝ≥0∞) * BGW.forestWeight (fun d => μ {d}) j p) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 hpT, one_mul]
    _ = (p : ℝ≥0∞)⁻¹ *
          ((j : ℝ≥0∞) * Measure.pi (fun _ : Fin p => μ) (countForestBridges j p)) := by
      rw [hkey]
    _ = ((j : ℝ≥0∞) / p) *
          Measure.pi (fun _ : Fin p => μ) (countForestBridges j p) := by
      rw [div_eq_mul_inv]
      ring

/-- One-tree form of Proposition 1.6, the formula `eq:f` in the introduction. -/
theorem bienaymeLaw_treeSizeLeavesEvent_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} ≠ 1)
    {p n : ℕ}
    (hp : 1 ≤ p) (hn : n ≤ p) :
    LocallyFinite.bienaymeLaw μ (treeSizeLeavesEvent p n) =
      ((1 : ℝ≥0∞) / p) * ((p.choose n : ℝ≥0∞) * μ {0} ^ n * (1 - μ {0}) ^ (p - n)) *
        Measure.pi (fun _ : Fin (p - n) => eta μ) {ω | ∑ i, ω i + 1 = n} := by
  have hevent : forestEvent 1 p n =
      (MeasurableEquiv.funUnique (Fin 1) LocallyFinite.Tree) ⁻¹'
        treeSizeLeavesEvent p n := by
    ext F
    simp only [forestEvent, treeSizeLeavesEvent, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨ts, hpF, hnF, hF⟩
      refine ⟨ts 0, ?_, ?_, ?_⟩
      · simpa only [Fin.sum_univ_one] using hpF
      · simpa only [Fin.sum_univ_one] using hnF
      · simpa [MeasurableEquiv.funUnique] using congrFun hF 0
    · rintro ⟨t, ht, hnT, hT⟩
      refine ⟨fun _ : Fin 1 => t, ?_, ?_, ?_⟩
      · simpa only [Fin.sum_univ_one] using ht
      · simpa only [Fin.sum_univ_one] using hnT
      · have h0 : F 0 = t.toLocallyFinite := by
          simpa [MeasurableEquiv.funUnique] using hT
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        simpa [hi] using h0
  have hmeasure :
      (Measure.pi fun _ : Fin 1 => LocallyFinite.bienaymeLaw μ) (forestEvent 1 p n) =
        LocallyFinite.bienaymeLaw μ (treeSizeLeavesEvent p n) := by
    rw [hevent]
    calc
      (Measure.pi fun _ : Fin 1 => LocallyFinite.bienaymeLaw μ)
          ((MeasurableEquiv.funUnique (Fin 1) LocallyFinite.Tree) ⁻¹'
            treeSizeLeavesEvent p n) =
          Measure.map (MeasurableEquiv.funUnique (Fin 1) LocallyFinite.Tree)
            (Measure.pi fun _ : Fin 1 => LocallyFinite.bienaymeLaw μ)
            (treeSizeLeavesEvent p n) :=
              (MeasurableEquiv.funUnique (Fin 1) LocallyFinite.Tree).map_apply _ |>.symm
      _ = LocallyFinite.bienaymeLaw μ (treeSizeLeavesEvent p n) := by
        exact congrArg (fun ν : Measure LocallyFinite.Tree =>
          ν (treeSizeLeavesEvent p n))
            (MeasureTheory.measurePreserving_funUnique
              (LocallyFinite.bienaymeLaw μ) (Fin 1)).map_eq
  rw [← hmeasure, kemperman_leafMarked μ (by omega) hp,
    ForestLaw.Factorization.pi_leafMarkedBridges μ h0 (by omega) hn]
  ring_nf

end BGW.StableTrees.LeafConditioning.Passage.Kemperman

end
