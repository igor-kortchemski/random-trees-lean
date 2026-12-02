/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tightness of the residual forest under root-modified conditioning

The finite-union estimate is parameterized by the conditioned measure, the event inclusion,
and the size-mass, degree and complement bounds; the home module supplies them.
-/

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Classical ENNReal BigOperators Topology

noncomputable section

namespace BGW.Laminations.RootModifiedResidualWalk

private theorem residual_tail_of_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (S : ℕ → Set Ω) (hS : ∀ q, MeasurableSet (S q)) (N : ℕ → ℝ)
    (hN : ∀ q, 0 < q → 0 < N q) (deg : Ω → ℕ) (G : ℕ → ℕ → Set Ω)
    (Ecomp : ℕ → ℕ → ℕ → Set Ω)
    (hincl : ∀ q K J L T, J ≤ K → T ∈ S q → T ∈ G q K → deg T = L →
      T ∉ ⋃ m ∈ Finset.range J, Ecomp q L m)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in atTop,
      P (S q) ≠ 0 → c ≤ N q * (P (S q)).toReal)
    (hdeg : ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ᶠ q : ℕ in atTop,
      P (S q) ≠ 0 → ((P[|S q]) {x | A ≤ deg x}).toReal < ε)
    (hcomp : ∀ (L : ℕ) {δ : ℝ}, 0 < δ → ∃ K : ℕ, ∀ᶠ q : ℕ in atTop,
      N q * P.real ((S q ∩ {x | deg x = L}) \ ⋃ m ∈ Finset.range K, Ecomp q L m) < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ q : ℕ in atTop, P (S q) ≠ 0 → ((P[|S q]) (G q K)).toReal < ε := by
  obtain ⟨c, hc, hclower⟩ := hlower
  obtain ⟨A, hA⟩ := hdeg (ε / 2) (by positivity)
  let δ := c * ε / (2 * ((A : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose J hJ using fun L => hcomp L hδ
  let K := (Finset.range A).sup J
  refine ⟨K, ?_⟩
  have hfs := (eventually_all_finite (Finset.range A).finite_toSet).2
    (fun L _ => hJ L)
  filter_upwards [hfs, hA, hclower, eventually_gt_atTop 0] with q hqs hqA hqcl hq1 hq
  let C := P[|S q]
  let E (L : ℕ) : Set Ω :=
    (S q ∩ {x | deg x = L}) \ ⋃ m ∈ Finset.range (J L), Ecomp q L m
  have hZ : 0 < (P (S q)).toReal := ENNReal.toReal_pos hq (measure_ne_top _ _)
  have hqB : 0 < N q := hN q hq1
  have hqZ : c ≤ N q * (P (S q)).toReal := hqcl hq
  let _ : IsProbabilityMeasure C := cond_isProbabilityMeasure hq
  have hterm (L : ℕ) (hL : L ∈ Finset.range A) :
      C.real (E L) ≤ ε / (2 * ((A : ℝ) + 1)) := by
    have hsub : E L ⊆ S q := sdiff_subset.trans inter_subset_left
    have hh : N q * P.real (E L) < δ := hqs L hL
    have he : C.real (E L) = P.real (E L) / (P (S q)).toReal := by
      change ((P[|S q]) (E L)).toReal = _
      rw [cond_apply (hS q), inter_eq_right.mpr hsub, ← ENNReal.div_eq_inv_mul,
        ENNReal.toReal_div]
      rfl
    rw [he, div_le_iff₀ hZ]
    have hnum : N q * P.real (E L) ≤
        (ε / (2 * ((A : ℝ) + 1))) * (N q * (P (S q)).toReal) := by
      refine hh.le.trans ?_
      rw [show δ = ε / (2 * ((A : ℝ) + 1)) * c by dsimp [δ]; ring]
      exact mul_le_mul_of_nonneg_left hqZ (by positivity)
    refine (le_of_mul_le_mul_left (a := N q) ?_ hqB)
    convert hnum using 1
    ring
  let H : Set Ω := {x | A ≤ deg x}
  have hsub : ∀ᵐ T ∂C, T ∈ G q K → T ∈ H ∪ ⋃ L ∈ Finset.range A, E L := by
    filter_upwards [ae_cond_mem (μ := P) (hS q)] with T hT hG
    by_cases hdeg' : A ≤ deg T
    · exact Or.inl hdeg'
    · have hL : deg T ∈ Finset.range A := Finset.mem_range.mpr (by omega)
      right
      apply Set.mem_iUnion₂.mpr
      exact ⟨deg T, hL, ⟨hT, rfl⟩,
        hincl q K (J (deg T)) (deg T) T (Finset.le_sup hL) hT hG rfl⟩
  refine (ENNReal.toReal_mono (measure_ne_top C _) (measure_mono_ae hsub)).trans_lt ?_
  change C.real (H ∪ ⋃ L ∈ Finset.range A, E L) < ε
  refine (measureReal_union_le _ _).trans_lt ?_
  have hsum := (measureReal_biUnion_finset_le (μ := C) (Finset.range A) E).trans
    (Finset.sum_le_sum hterm)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hsum' : C.real (⋃ L ∈ Finset.range A, E L) ≤ ε / 2 := by
    refine hsum.trans ?_
    have hle : (A : ℝ) / ((A : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      linarith
    calc
      (A : ℝ) * (ε / (2 * ((A : ℝ) + 1))) = (ε / 2) * (A / ((A : ℝ) + 1)) := by
        field_simp
      _ ≤ ε / 2 := mul_le_of_le_one_right (by positivity) hle
  have hh := hqA hq
  change C.real H < ε / 2 at hh
  linarith

end BGW.Laminations.RootModifiedResidualWalk
