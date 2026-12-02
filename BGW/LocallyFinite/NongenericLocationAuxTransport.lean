/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.LocallyFinite.BridgeStatistics

/-!
# Cyclic transport between tree and bridge events

The uniform cyclic shift formula and uniqueness of the tree-excursion rotation identify arbitrary
size-conditioned increment events with a factor-`n` multiple of their bridge-excursion events.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW (IsTreeExcursion)
open BGW.Probability.WordStatistics

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem conditioned_increment_eq_mul_bridge (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (P : List ℤ → Prop) :
    (bienaymeLaw μ)[|sizeEvent n] (finiteIncrementEvent P) =
      (n : ℝ≥0∞) * ((Measure.pi fun _ : Fin n => μ)[|countBridges n]
        {ω | P (stepWord ω) ∧ IsTreeExcursion (stepWord ω)}) := by
  let A : Set (Fin n → ℕ) := {ω | P (stepWord ω) ∧ IsTreeExcursion (stepWord ω)}
  rw [cond_pi_countBridges_apply_eq_tsum, conditioned_finiteIncrementEvent,
    ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun (t : {t : PlaneTree // t.size = n}) => ?_
  have htpos : 0 < n := by
    have ht : t.1.size = n := t.2
    rw [← ht]
    exact PlaneTree.size_pos t.1
  let iz : Fin n := ⟨0, htpos⟩
  have hx : t.1.increments ∈ bridgeWords n := by
    exact ⟨by simp [PlaneTree.length_increments, t.2],
      fun a ha => PlaneTree.neg_one_le_increment t.1 ha, PlaneTree.sum_increments t.1⟩
  obtain ⟨j, ⟨hj, hje⟩, hju⟩ := BGW.exists_unique_rotate_isTreeExcursion hx
  have hj0 : j = 0 := by
    exact (hju 0 ⟨htpos, by simpa using PlaneTree.isTreeExcursion_increments t.1⟩).symm
  subst j
  have huniq (i : Fin n) (hi : IsTreeExcursion (t.1.increments.rotate i)) :
      i = iz := by
    have h := hju i.val ⟨i.isLt, hi⟩
    apply Fin.ext
    simpa only [iz] using h
  rw [← ENNReal.tsum_mul_left, tsum_fintype]
  have hind (i : Fin n) :
      Set.indicator A (1 : (Fin n → ℕ) → ℝ≥0∞)
        (countsOfWord n (t.1.increments.rotate i)) =
        if P (t.1.increments.rotate i) ∧ IsTreeExcursion (t.1.increments.rotate i)
          then 1 else 0 := by
    simp only [Set.indicator_apply, Pi.one_apply, A, Set.mem_ofPred_eq,
      stepWord_countsOfWord_rotated_increments t.1 t.2 i]
  have hsum : (∑ i : Fin n, (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
      (if P (t.1.increments.rotate i) ∧ IsTreeExcursion (t.1.increments.rotate i)
        then 1 else 0)) =
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} *
          (if P t.1.increments then 1 else 0) := by
    by_cases hP : P t.1.increments
    · rw [Finset.sum_eq_single iz]
      · simp [hP, PlaneTree.isTreeExcursion_increments, iz]
      · intro b hb hb0
        have hnot : ¬(P (t.1.increments.rotate b) ∧
            IsTreeExcursion (t.1.increments.rotate b)) := fun h => hb0 (huniq b h.2)
        simp [hnot]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hP]
      · intro b hb
        have hnot : ¬(P (t.1.increments.rotate b) ∧
            IsTreeExcursion (t.1.increments.rotate b)) := by
          intro h
          have hb0 : b = iz := huniq b h.2
          subst b
          exact hP (by simpa only [iz, List.rotate_zero] using h.1)
        simp [hnot]
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [A] at hind ⊢
  let a₀ : ℝ≥0∞ := (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite}
  let c : ℝ≥0∞ := if P (t.1.increments.rotate i) ∧
      IsTreeExcursion (t.1.increments.rotate i) then 1 else 0
  let x : ℝ≥0∞ := Set.indicator {ω | P (stepWord ω) ∧ IsTreeExcursion (stepWord ω)}
    1 (countsOfWord n (t.1.increments.rotate i))
  have hxi : x = c := hind i
  change a₀ * c = (n : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * a₀ * x)
  have hn : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast htpos.ne'
  calc
    a₀ * c = (n : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * a₀ * c) := by
      symm
      calc
        (n : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * a₀ * c) =
            ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) * (a₀ * c) := by ring
        _ = a₀ * c := by rw [ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top n), one_mul]
    _ = (n : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * a₀ * x) :=
      congrArg (fun y : ℝ≥0∞ =>
        (n : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * a₀ * y)) hxi.symm

private theorem conditioned_degree_eq_mul_bridge (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (Q : List ℕ → Prop) :
    (bienaymeLaw μ)[|sizeEvent n] (finiteDegreeEvent Q) =
      (n : ℝ≥0∞) * ((Measure.pi fun _ : Fin n => μ)[|countBridges n]
        {ω | Q (List.ofFn ω) ∧ IsTreeExcursion (stepWord ω)}) := by
  simpa only [finiteDegreeEvent_eq_finiteIncrementEvent, wordDegrees_stepWord] using
    conditioned_increment_eq_mul_bridge μ n (fun x => Q (wordDegrees x))

private theorem conditioned_degree_eq_mul_bridge_real
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) (Q : List ℕ → Prop) :
    ((bienaymeLaw μ)[|sizeEvent n]).real (finiteDegreeEvent Q) =
      (n : ℝ) * ((Measure.pi fun _ : Fin n => μ)[|countBridges n]).real
        {ω | Q (List.ofFn ω) ∧ IsTreeExcursion (stepWord ω)} := by
  have h := congrArg ENNReal.toReal (conditioned_degree_eq_mul_bridge μ n Q)
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast] using h


end

end BGW.LocallyFinite
