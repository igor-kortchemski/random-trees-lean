/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxTree

/-!
# Strict records on the first-child lineage

At every fixed prefix, finiteness of the zero-start killed progeny forces the
first-child lineage in the remaining field to cross below the prefix position.
-/

public section

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private theorem ae_binaryCounts :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u, (ω u).1 = 2 := by
  rw [ae_all_iff]
  intro u
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  have hmap : (fieldLaw sharedShiftCriticalBinaryLaw).map
      (fun ω : ReproductionField => (ω u).1) = Measure.dirac 2 := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u),
      show (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω u) =
        sharedShiftCriticalBinaryLaw from Measure.infinitePi_map_eval _ u,
      sharedShiftCriticalBinaryLaw_map_fst]
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

private theorem present_replicate (ω : ReproductionField) (h : ∀ u, (ω u).1 = 2)
    (n : ℕ) : Present (tree ω) (List.replicate n 1) := by
  induction n with
  | zero => exact present_nil _
  | succ n ih =>
    rw [List.replicate_succ', present_snoc]
    refine ⟨ih, le_rfl, ?_⟩
    rw [count_eq_degree ω ih, h]
    decide

private theorem position_replicate (ω : ReproductionField) (n : ℕ) :
    position 0 ω (List.replicate n 1) =
      walkPositions 0 (fun i => (ω (List.replicate i 1)).2 0) n := by
  induction n with
  | zero => simp [walkPositions, BGW.Probability.RealWalk.partialSum]
  | succ n ih =>
    rw [List.replicate_succ', position_snoc, walkPositions_succ, ih]

private theorem position_append (x : ℝ) (ω : ReproductionField) (a b : Address) :
    position x ω (a ++ b) = position (position x ω a) (criticalDescendantField ω a) b := by
  induction a generalizing x ω with
  | nil => rfl
  | cons j a ih =>
    simp only [List.cons_append, position_cons, criticalDescendantField_cons]
    exact ih _ _

private theorem exists_firstChild_below (ω : ReproductionField)
    (hbin : ∀ u, (ω u).1 = 2) (hfinite : totalSurvivingProgeny 0 ω ≠ ⊤) :
    ∃ n : ℕ, position 0 ω (List.replicate n 1) < 0 := by
  by_contra! h
  apply hfinite
  apply top_unique
  calc
    ⊤ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ totalSurvivingProgeny 0 ω := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hm : List.replicate n 1 ∈ survivingGeneration 0 ω n := by
        refine (mem_survivingGeneration _ _ _ _).2
          ⟨(mem_generation _ _ _).2
            ⟨present_replicate ω hbin n, List.length_replicate⟩, ?_⟩
        intro k
        have hk : k.val ≤ n := by
          simpa only [List.length_replicate] using (Nat.le_of_lt_succ k.isLt)
        rw [List.take_replicate, Nat.min_eq_left hk]
        exact h k.val
      exact_mod_cast Finset.card_pos.mpr ⟨_, hm⟩

private theorem ae_firstChild_strictDrop :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ m : ℕ,
      ∃ n > m, position 0 ω (List.replicate n 1) < position 0 ω (List.replicate m 1) := by
  have hfinite : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ a : Address,
      totalSurvivingProgeny 0 (criticalDescendantField ω a) ≠ ⊤ := by
    rw [ae_all_iff]
    intro a
    have hm : Measurable (fun ω => criticalDescendantField ω a) :=
      Measurable.of_eval fun b => by
        simpa only [criticalDescendantField_apply] using measurable_pi_apply (a ++ b)
    have h := ae_totalSurvivingProgeny_ne_top 0
    rw [← map_descendantField a] at h
    exact ae_of_ae_map hm.aemeasurable h
  filter_upwards [ae_binaryCounts, hfinite] with ω hbin hw
  intro m
  let a : Address := List.replicate m 1
  obtain ⟨k, hk⟩ := exists_firstChild_below (criticalDescendantField ω a)
    (fun v => by rw [criticalDescendantField_apply, hbin]) (hw a)
  have hkpos : 0 < k := by
    by_contra! h
    have he : k = 0 := Nat.eq_zero_of_le_zero h
    simp [he] at hk
  refine ⟨m + k, by omega, ?_⟩
  rw [← List.replicate_append_replicate, position_append,
    position_eq_add_sum_increments (position 0 ω a)]
  rw [position_eq_add_sum_increments, zero_add] at hk
  exact add_lt_of_neg_right _ hk

private theorem firstRecord_times (x : ℕ → ℝ) (h : ∀ m, ∃ n > m, x n < x m) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ τ 0 = 0 ∧
      (∀ n, (∀ j < τ (n + 1), x (τ n) ≤ x j) ∧ x (τ (n + 1)) < x (τ n)) := by
  classical
  let next (m : ℕ) := @Nat.find (fun j => j > m ∧ x j < x m) (Classical.decPred _) (h m)
  let τ : ℕ → ℕ := Nat.rec 0 fun _ m => next m
  have hstep (n : ℕ) : τ n < τ (n + 1) ∧ x (τ (n + 1)) < x (τ n) := by
    change τ n < next (τ n) ∧ x (next (τ n)) < x (τ n)
    exact @Nat.find_spec (fun j => j > τ n ∧ x j < x (τ n)) (Classical.decPred _) (h (τ n))
  have hnext {m j : ℕ} (hmj : m < j) (hj : j < next m) : x m ≤ x j := by
    refine le_of_not_gt fun hlt => ?_
    exact @Nat.find_min (fun k => k > m ∧ x k < x m) (Classical.decPred _) (h m)
      j hj ⟨hmj, hlt⟩
  have hmin (n : ℕ) : ∀ j < τ n, x (τ n) ≤ x j := by
    induction n with
    | zero => simp [τ]
    | succ n ih =>
      intro j hj
      apply (hstep n).2.le.trans
      rcases lt_trichotomy j (τ n) with hlt | heq | hgt
      · exact ih j hlt
      · rw [heq]
      · exact hnext hgt hj
  refine ⟨τ, strictMono_nat_of_lt_succ (fun n => (hstep n).1), rfl,
    fun n => ⟨?_, (hstep n).2⟩⟩
  intro j hj
  rcases lt_trichotomy j (τ n) with hlt | heq | hgt
  · exact hmin n j hlt
  · rw [heq]
  · exact hnext hgt hj

/-- Successive strict records on the original first-child lineage embed into the ladder. -/
theorem ae_firstChild_records :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      let ξ := fun n => (ω (List.replicate n 1)).2 0
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ τ 0 = 0 ∧
        (∀ n, (∀ j < τ (n + 1), walkPositions 0 ξ (τ n) ≤ walkPositions 0 ξ j) ∧
          walkPositions 0 ξ (τ (n + 1)) < walkPositions 0 ξ (τ n)) ∧
        ∀ n : ℕ, List.replicate (τ n) 1 ∈ ⋃ m : ℕ, Nat.rec ({[]} : Set Address)
          (fun _ prev => {v | ∃ a ∈ prev, v ∈ ladderChildren ω a}) m := by
  filter_upwards [ae_firstChild_strictDrop, ae_binaryCounts] with ω hdrop hbin
  let x := fun n => position 0 ω (List.replicate n 1)
  obtain ⟨τ, hτ, hzero, hstep⟩ := firstRecord_times x hdrop
  refine ⟨τ, hτ, hzero, ?_, ?_⟩
  · simpa only [x, position_replicate] using hstep
  · intro n
    apply Set.mem_iUnion.mpr
    refine ⟨n, ?_⟩
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      refine ⟨_, ih, ?_, by simpa only [List.length_replicate] using hτ (Nat.lt_succ_self n),
        present_replicate ω hbin _, ?_, (hstep n).2⟩
      · refine ⟨List.replicate (τ (n + 1) - τ n) 1, ?_⟩
        rw [List.replicate_append_replicate, Nat.add_sub_of_le (hτ.monotone (Nat.le_succ n))]
      · intro j _ hj
        rw [List.length_replicate] at hj
        rw [List.take_replicate, min_eq_left hj.le]
        exact (hstep n).1 j hj

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
