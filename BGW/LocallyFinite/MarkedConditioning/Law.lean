/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.MarkedConditioning.Basic

/-!
# Conditional marked-size laws and cyclic bridge transport

At positive joint-event mass the conditional Bienaymé law is a probability measure. Its finite-tree
atoms are normalized product weights. Rotation-invariant events transport to the actual iid bridge
law at the same size and marked degree count, including the zero-measure null-conditioning case.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

attribute [local instance] Classical.propDecidable

/-- At positive joint-event mass, the actual conditional Bienaymé measure is a probability
measure. -/
theorem isProbabilityMeasure_cond_markedSizeEvent (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (n m : ℕ) (h : bienaymeLaw μ (markedSizeEvent A n m) ≠ 0) :
    IsProbabilityMeasure ((bienaymeLaw μ)[|markedSizeEvent A n m]) := by
  exact cond_isProbabilityMeasure h

/-- At positive joint-event mass the conditional law assigns mass one to its conditioning event. -/
theorem cond_markedSizeEvent_self (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (n m : ℕ) (h : bienaymeLaw μ (markedSizeEvent A n m) ≠ 0) :
    (bienaymeLaw μ)[|markedSizeEvent A n m] (markedSizeEvent A n m) = 1 := by
  exact cond_apply_self h (measure_ne_top _ _)

/-- Conditional finite-tree atoms use division by the actual joint mass, with zero value both
outside the event and at zero conditioning mass. -/
theorem cond_markedSizeEvent_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (n m : ℕ) (t : PlaneTree) :
    (bienaymeLaw μ)[|markedSizeEvent A n m] {t.toLocallyFinite} =
      if t.size = n ∧ PlaneTree.treeACount A t = m then
        PlaneTree.weight (fun d => μ {d}) t / bienaymeLaw μ (markedSizeEvent A n m)
      else 0 := by
  classical
  rw [cond_apply (measurableSet_markedSizeEvent A n m)]
  by_cases ht : t.size = n ∧ PlaneTree.treeACount A t = m
  · rw [ite_eq_left ht, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr
      ((toLocallyFinite_mem_markedSizeEvent_iff A n m t).mpr ht)),
      bienaymeLaw_toLocallyFinite, ENNReal.div_eq_inv_mul]
  · rw [ite_eq_right ht, Set.inter_singleton_eq_empty.mpr
      (fun h => ht ((toLocallyFinite_mem_markedSizeEvent_iff A n m t).mp h)),
      measure_empty, mul_zero]

private theorem bienaymeLaw_markedSizeEvent_inter_image (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (A : Set ℕ) (n m : ℕ) (P : List ℤ → Prop) :
    bienaymeLaw μ (markedSizeEvent A n m ∩
        PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments}) =
      ∑' t : {t : PlaneTree // t.size = n}, PlaneTree.weight (fun d => μ {d}) t.val *
        (if PlaneTree.treeACount A t.val = m ∧ P t.val.increments then 1 else 0) := by
  classical
  let E := markedSizeEvent A n m ∩
    PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments}
  have hP (t : PlaneTree) :
      t.toLocallyFinite ∈ PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments} ↔
        P t.increments := PlaneTree.toLocallyFinite_injective.mem_set_image
  have hA : MeasurableSet E :=
    (measurableSet_markedSizeEvent A n m).inter
      (((Set.to_countable {t : PlaneTree | P t.increments}).image _).measurableSet)
  have hsub : E ⊆ {T | FiniteVertices T} := fun T hT =>
    (markedSizeEvent_subset_sizeEvent A n m hT.1).1
  have h : bienaymeLaw μ E = (bienaymeLaw μ).restrict {T | FiniteVertices T} E := by
    rw [Measure.restrict_apply hA, Set.inter_eq_left.mpr hsub]
  change bienaymeLaw μ E = _
  rw [h, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hA]
  trans ∑' t : PlaneTree, Set.indicator {t : PlaneTree | t.size = n}
    (fun t => PlaneTree.weight (fun d => μ {d}) t *
      (if PlaneTree.treeACount A t = m ∧ P t.increments then 1 else 0)) t
  · apply tsum_congr
    intro t
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    by_cases hn : t.size = n
    · by_cases hm : PlaneTree.treeACount A t = m
      · by_cases hp : P t.increments
        · simp [E, Set.indicator, hn, hm, hp, toLocallyFinite_mem_markedSizeEvent_iff, hP]
        · simp [E, Set.indicator, hn, hm, hp, toLocallyFinite_mem_markedSizeEvent_iff, hP]
      · simp [E, Set.indicator, hn, hm, toLocallyFinite_mem_markedSizeEvent_iff]
    · simp [E, Set.indicator, hn, toLocallyFinite_mem_markedSizeEvent_iff]
  · exact (tsum_subtype {t : PlaneTree | t.size = n} _).symm

private theorem natCast_mul_marked_numerator (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (n m : ℕ) (P : List ℤ → Prop)
    (hrot : ∀ (x : List ℤ) (i : ℕ), P (x.rotate i) ↔ P x) :
    (n : ℝ≥0∞) * bienaymeLaw μ (markedSizeEvent A n m ∩
        PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments}) =
      Measure.pi (fun _ : Fin n => μ)
        (PlaneForest.markedForestBridges A 1 n m ∩ {ω | P (BGW.stepWord ω)}) := by
  classical
  rw [bienaymeLaw_markedSizeEvent_inter_image]
  let g : List ℤ → ℝ≥0∞ := fun x =>
    if BGW.wordACount A x = m ∧ P x then 1 else 0
  calc
    (n : ℝ≥0∞) * (∑' t : {t : PlaneTree // t.size = n},
        PlaneTree.weight (fun d => μ {d}) t.val *
          (if PlaneTree.treeACount A t.val = m ∧ P t.val.increments then 1 else 0)) =
        ∑' q : {t : PlaneTree // t.size = n} × Fin n,
          PlaneTree.weight (fun d => μ {d}) q.1.val * g (q.1.val.increments.rotate q.2) := by
      simp only [g, BGW.wordACount_rotate, PlaneTree.wordACount_increments, hrot]
      rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      simp [tsum_fintype]
    _ = ∑' x : List ℤ, Set.indicator (BGW.bridgeWords n)
        (fun x => BGW.walkWeight (fun d => μ {d}) x * g x) x := by
      rw [BGW.tsum_shift_weight_mul]
    _ = ∑' ω : Fin n → ℕ, Set.indicator (BGW.countBridges n)
        (fun ω => (∏ i, μ {ω i}) * g (BGW.stepWord ω)) ω := by
      rw [BGW.tsum_bridgeWords_walkWeight_mul]
    _ = ∑' ω : Fin n → ℕ,
        Set.indicator (PlaneForest.markedForestBridges A 1 n m ∩
          {ω | P (BGW.stepWord ω)}) (fun ω => ∏ i, μ {ω i}) ω := by
      apply tsum_congr
      intro ω
      by_cases hb : ω ∈ BGW.countBridges n
      · by_cases hm : BGW.wordACount A (BGW.stepWord ω) = m
        · have hB := (mem_markedForestBridges_one_iff A n m ω).mpr ⟨hb, hm⟩
          by_cases hp : P (BGW.stepWord ω)
          · simp [Set.indicator, hb, hm, hp, g, hB]
          · simp [Set.indicator, hb, hm, hp, g, hB]
        · have hB : ω ∉ PlaneForest.markedForestBridges A 1 n m := by
            intro h
            exact hm ((mem_markedForestBridges_one_iff A n m ω).mp h).2
          simp [Set.indicator, hb, hm, g, hB]
      · have hB : ω ∉ PlaneForest.markedForestBridges A 1 n m := by
          intro h
          exact hb ((mem_markedForestBridges_one_iff A n m ω).mp h).1
        simp [Set.indicator, hb, hB]
    _ = Measure.pi (fun _ : Fin n => μ)
        (PlaneForest.markedForestBridges A 1 n m ∩ {ω | P (BGW.stepWord ω)}) := by
      rw [pi_eq_tsum_indicator]

/-- Actual conditional-law transport.  For a rotation-invariant predicate `P` on increment words,
the conditioned Bienaymé mass of its finite-tree event equals the conditioned iid bridge mass of
step words satisfying `P`.  The size and mark count are fixed on both sides by the event and by
`markedForestBridges A 1 n m`; periodicity only repeats rotations.  No positivity or nonzero-size
hypothesis is required, so at null conditioning both sides are zero. -/
theorem cond_markedSizeEvent_bridge_of_rotation_invariant
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (A : Set ℕ) (n m : ℕ)
    (P : List ℤ → Prop)
    (hrot : ∀ (x : List ℤ) (i : ℕ), P (x.rotate i) ↔ P x) :
    (bienaymeLaw μ)[|markedSizeEvent A n m]
        (PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments}) =
      (Measure.pi (fun _ : Fin n => μ))[|PlaneForest.markedForestBridges A 1 n m]
        {ω | P (stepWord ω)} := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hE : markedSizeEvent A 0 m = ∅ := Set.eq_empty_of_subset_empty
      (sizeEvent_zero ▸ markedSizeEvent_subset_sizeEvent A 0 m)
    have hB : PlaneForest.markedForestBridges A 1 0 m = ∅ := by
      ext ω
      simp [PlaneForest.markedForestBridges]
    simp [hE, hB]
  · rw [cond_apply (measurableSet_markedSizeEvent A n m),
      cond_apply (Set.to_countable _).measurableSet,
      ← natCast_mul_bienaymeLaw_markedSizeEvent μ A n m,
      ← natCast_mul_marked_numerator μ A n m P hrot]
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
    rw [ENNReal.mul_inv (Or.inl hn0) (Or.inl hntop)]
    calc
      (bienaymeLaw μ (markedSizeEvent A n m))⁻¹ *
          bienaymeLaw μ (markedSizeEvent A n m ∩
            PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments}) =
          (n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞) *
            ((bienaymeLaw μ (markedSizeEvent A n m))⁻¹ *
              bienaymeLaw μ (markedSizeEvent A n m ∩
                PlaneTree.toLocallyFinite '' {t : PlaneTree | P t.increments})) := by
        rw [ENNReal.inv_mul_cancel hn0 hntop, one_mul]
      _ = _ := by ring

end BGW.LocallyFinite
