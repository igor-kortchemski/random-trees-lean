/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SizeConditioning
public import BGW.Tree.SimplyGenerated

/-!
# Simply generated trees and size-conditioned Bienaymé laws

Under an explicit correspondence between offspring masses and nonnegative weights, the mass of a
fixed-size event is the total weight of the finite plane trees of that size. Transporting the
normalized simply generated law to locally finite trees gives the Bienaymé law conditioned on the
same size.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.LocallyFinite

/-- The mass of the size-`n` Bienaymé event is exactly the finite normalizer of the simply
generated law, under the explicit correspondence between offspring masses and weights. Here the
sum ranges over the fixed-size carrier `{t : PlaneTree // t.size = n}`; for `n = 0` this carrier is
empty and both sides are `0`. -/
theorem bienaymeLaw_sizeEvent_eq_sum_weight_coe (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p : ℕ → ℝ≥0) (hμ : ∀ k, μ {k} = (p k : ℝ≥0∞)) (n : ℕ) :
    bienaymeLaw μ (sizeEvent n) =
      ∑ t : {t : BGW.PlaneTree // t.size = n},
        BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1 := by
  rw [bienaymeLaw_sizeEvent]
  simp_rw [hμ]
  have hsum : ∑' t : BGW.PlaneTree,
      (if t.size = n then BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t else 0) =
      ∑' t : {t : BGW.PlaneTree // t.size = n},
        BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1 := by
    have h := tsum_subtype {t : BGW.PlaneTree | t.size = n}
      (BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)))
    have h' : ∑' t : BGW.PlaneTree,
        (if t.size = n then BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t else 0) =
        ∑' t : BGW.PlaneTree, Set.indicator {t : BGW.PlaneTree | t.size = n}
          (BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞))) t :=
      tsum_congr fun t => by by_cases ht : t.size = n <;> simp [Set.indicator, ht]
    rw [h']
    exact h.symm
  rw [hsum, tsum_fintype]

/-- Positive normalization is the same condition on the Bienaymé side and on the simply generated
side. Since the sum is finite, `≠ 0` is equivalent to `0 <`; the PMF uses the displayed form. The
sum is over `{t : PlaneTree // t.size = n}`. This is the sum form used by
`simplyGeneratedPMF`. -/
theorem bienaymeLaw_sizeEvent_ne_zero_iff_sum_weight_coe_ne_zero
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (p : ℕ → ℝ≥0)
    (hμ : ∀ k, μ {k} = (p k : ℝ≥0∞)) (n : ℕ) :
    bienaymeLaw μ (sizeEvent n) ≠ 0 ↔
      ∑ t : {t : BGW.PlaneTree // t.size = n},
        BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1 ≠ 0 := by
  rw [bienaymeLaw_sizeEvent_eq_sum_weight_coe μ p hμ n]

private theorem measure_eq_sum_dirac_sizeEvent (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p : ℕ → ℝ≥0) (hμ : ∀ k, μ {k} = (p k : ℝ≥0∞)) (n : ℕ) :
    (bienaymeLaw μ).restrict (sizeEvent n) =
      Measure.sum fun t : {t : BGW.PlaneTree // t.size = n} =>
        BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1 •
          Measure.dirac t.1.toLocallyFinite := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.sum_apply _ hA]
  have hset : A ∩ sizeEvent n =
      ⋃ t : {t : BGW.PlaneTree // t.size = n}, A ∩ {t.1.toLocallyFinite} := by
    ext T
    constructor
    · rintro ⟨hTA, hTsize⟩
      rw [sizeEvent_eq_image] at hTsize
      obtain ⟨t, ht, rfl⟩ := hTsize
      exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hTA, rfl⟩
    · intro hT
      obtain ⟨t, hTA, hTt⟩ := Set.mem_iUnion.mp hT
      have hT : T = t.1.toLocallyFinite := hTt
      subst T
      exact ⟨hTA, (toLocallyFinite_mem_sizeEvent_iff t.1 n).mpr t.2⟩
  rw [hset, measure_iUnion]
  · refine tsum_congr fun t => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    by_cases ht : t.1.toLocallyFinite ∈ A
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ht), bienaymeLaw_toLocallyFinite]
      simp [ht, hμ]
    · rw [Set.inter_singleton_eq_empty.mpr ht]
      simp [ht]
  · intro s t hst
    apply Set.disjoint_left.mpr
    intro T hTs hTt
    have hTs' : T = s.1.toLocallyFinite := hTs.2
    have hTt' : T = t.1.toLocallyFinite := hTt.2
    apply hst
    apply Subtype.ext
    apply BGW.PlaneTree.toLocallyFinite_injective
    exact hTs'.symm.trans hTt'
  · exact fun t => hA.inter (measurableSet_singleton _)

/-- Pushing the simply generated PMF through the finite-to-locally-finite tree bridge gives the
Bienaymé measure conditioned on the same total size. The hypothesis `h` says the size-`n`
normalizer is nonzero. By `bienaymeLaw_sizeEvent_ne_zero_iff_sum_weight_coe_ne_zero` this is
equivalent to `bienaymeLaw μ (sizeEvent n) ≠ 0`, so the conditioning in `ProbabilityTheory.cond`
is never taken on a null event. Offspring masses agree with the weights pointwise via `hμ`.
Together with `IsProbabilityMeasure μ`, `hμ` forces `∑' k, p k = 1`. No measurable-space
instance on `PlaneTree` is required. -/
theorem map_simplyGeneratedPMF_toMeasure_eq_cond_sizeEvent
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (p : ℕ → ℝ≥0)
    (hμ : ∀ k, μ {k} = (p k : ℝ≥0∞)) (n : ℕ)
    (h : ∑ t : {t : BGW.PlaneTree // t.size = n},
      BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1 ≠ 0) :
    ((BGW.PlaneTree.simplyGeneratedPMF p n h).map
        fun t => t.1.toLocallyFinite).toMeasure =
      (bienaymeLaw μ)[|sizeEvent n] := by
  classical
  let Z : ℝ≥0∞ := ∑ t : {t : BGW.PlaneTree // t.size = n},
    BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1
  have hZ : bienaymeLaw μ (sizeEvent n) = Z :=
    bienaymeLaw_sizeEvent_eq_sum_weight_coe μ p hμ n
  ext A hA
  let B : Set {t : BGW.PlaneTree // t.size = n} :=
    (fun t => t.1.toLocallyFinite) ⁻¹' A
  calc
    ((BGW.PlaneTree.simplyGeneratedPMF p n h).map
        fun t => t.1.toLocallyFinite).toMeasure A =
        ∑ t : {t : BGW.PlaneTree // t.size = n},
          B.indicator (fun s =>
            BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) s.1 / Z) t := by
      rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA,
        PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hta : t.1.toLocallyFinite ∈ A <;>
        simp [B, Set.indicator, hta, BGW.PlaneTree.simplyGeneratedPMF,
          BGW.Probability.weightedFinitePMF_apply, Z]
    _ = Z⁻¹ * ∑ t : {t : BGW.PlaneTree // t.size = n},
          B.indicator (fun s =>
            BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) s.1) t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      change (if t.1.toLocallyFinite ∈ A then
        BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1 / Z else 0) =
        Z⁻¹ * (if t.1.toLocallyFinite ∈ A then
          BGW.PlaneTree.weight (fun k => (p k : ℝ≥0∞)) t.1 else 0)
      by_cases hta : t.1.toLocallyFinite ∈ A <;>
        simp [hta, div_eq_mul_inv, mul_comm]
    _ = Z⁻¹ * (bienaymeLaw μ).restrict (sizeEvent n) A := by
      rw [measure_eq_sum_dirac_sizeEvent μ p hμ n, Measure.sum_apply _ hA, tsum_fintype]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hta : t.1.toLocallyFinite ∈ A <;>
        simp [B, Set.indicator, hta, Measure.smul_apply, Measure.dirac_apply' _ hA,
          smul_eq_mul]
    _ = (bienaymeLaw μ)[|sizeEvent n] A := by
      rw [cond_apply (measurableSet_sizeEvent n), hZ, Measure.restrict_apply hA, Set.inter_comm]

end BGW.LocallyFinite
