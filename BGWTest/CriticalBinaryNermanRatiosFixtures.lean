/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryNermanRatios

/-!
# Infinite-comb consumers of the critical-binary Nerman interface

A flat comb shows that each regrouping fails without the finite-line hypothesis. A descending-tooth
comb has an infinite strict line whose direct remainder is nevertheless positive and summable.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.NermanRatioFixtures

open BGW.LocallyFinite

private theorem tilt_pos : 0 < criticalBinaryTilt :=
  criticalBinaryTilt_pos

private def combSpine (n : ℕ) : Address := 2 :: List.replicate n 1

private def combTooth (n : ℕ) : Address := combSpine n ++ [2]

private def combField (a : ℝ) (d : ℕ → ℝ) : ReproductionField := fun u =>
  if u = [] then (2, fun i => if i = 0 then a else -1)
  else if u = combSpine (u.length - 1) then
    (2, fun i => if i = 0 then 0 else d (u.length - 1))
  else (0, fun _ => 0)

private def flatField : ReproductionField := combField (-2) (fun _ => -1)

private def descendingField : ReproductionField :=
  combField (-1) (fun n => -1 - (n : ℝ))

private theorem combSpine_length (n : ℕ) : (combSpine n).length = n + 1 := by
  simp [combSpine]

private theorem combTooth_length (n : ℕ) : (combTooth n).length = n + 2 := by
  simp [combTooth, combSpine_length]

private theorem combSpine_succ (n : ℕ) : combSpine (n + 1) = combSpine n ++ [1] := by
  simpa only [combSpine, List.cons_append, List.replicate_one] using
    congrArg (List.cons 2) (List.replicate_add n 1 1)

private theorem combSpine_ne_nil (n : ℕ) : combSpine n ≠ [] := by
  simp [combSpine]

private theorem combTooth_injective : Function.Injective combTooth := by
  intro m n h
  have hlen := congrArg List.length h
  rw [combTooth_length, combTooth_length] at hlen
  omega

private theorem combField_root_degree (a : ℝ) (d : ℕ → ℝ) : (combField a d []).1 = 2 := by
  simp [combField]

private theorem combField_a_degree (a : ℝ) (d : ℕ → ℝ) : (combField a d [1]).1 = 0 := by
  simp [combField, combSpine]

private theorem combField_spine_degree (a : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    (combField a d (combSpine n)).1 = 2 := by
  simp [combField, combSpine]

private theorem combField_tooth_degree (a : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    (combField a d (combTooth n)).1 = 0 := by
  have hne : combTooth n ≠ combSpine ((combTooth n).length - 1) := by
    intro h
    have hm : (2 : ℕ) ∈ (combTooth n).tail := by simp [combTooth, combSpine]
    rw [h] at hm
    simp [combSpine] at hm
  unfold combField
  rw [ite_eq_right (by simp [combTooth, combSpine]), ite_eq_right hne]

private theorem present_snoc (T : Tree) (u : Address) (j : ℕ) :
    Present T (u ++ [j]) ↔ Present T u ∧ 1 ≤ j ∧ j ≤ T.val u := by
  induction u generalizing T with
  | nil => simp [present_cons, degree]
  | cons i u ih =>
    simp only [List.cons_append, present_cons, ih (child T i), child_offspring]
    tauto

private theorem count_eq_degree (ω : ReproductionField) {u : Address}
    (hu : Present (tree ω) u) : (tree ω).val u = (ω u).1 := by
  induction u generalizing ω with
  | nil => rfl
  | cons j u ih =>
    have hj : 1 ≤ j ∧ j ≤ (ω []).1 :=
      ⟨hu.1, by simpa only [degree_tree] using hu.2.1⟩
    rw [← child_offspring, child_tree_eq ω hj]
    exact ih _ (by simpa only [← child_tree_eq ω hj] using hu.2.2)

private theorem comb_a_present (a : ℝ) (d : ℕ → ℝ) :
    Present (tree (combField a d)) [1] := by
  refine ⟨by norm_num, ?_, by simp⟩
  norm_num [degree_tree, combField]

private theorem comb_spine_present (a : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    Present (tree (combField a d)) (combSpine n) := by
  induction n with
  | zero =>
      refine ⟨by norm_num, ?_, by simp⟩
      norm_num [degree_tree, combField, combSpine]
  | succ n ih =>
      rw [combSpine_succ, present_snoc]
      have hval : (tree (combField a d)).val (combSpine n) = 2 := by
        rw [count_eq_degree _ ih]
        exact combField_spine_degree a d n
      exact ⟨ih, by norm_num, by rw [hval]; norm_num⟩

private theorem comb_tooth_present (a : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    Present (tree (combField a d)) (combTooth n) := by
  rw [combTooth, present_snoc]
  have hval : (tree (combField a d)).val (combSpine n) = 2 := by
    rw [count_eq_degree _ (comb_spine_present a d n)]
    exact combField_spine_degree a d n
  exact ⟨comb_spine_present a d n, by norm_num, by rw [hval]⟩

private theorem comb_present_cases (a : ℝ) (d : ℕ → ℝ) (u : Address)
    (hu : Present (tree (combField a d)) u) :
    u = [] ∨ u = [1] ∨ (∃ n, u = combSpine n) ∨ ∃ n, u = combTooth n := by
  induction u using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton u j ih =>
      obtain ⟨hp, hj0, hjn⟩ := (present_snoc _ _ _).mp hu
      rcases ih hp with rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have hj2 : j ≤ 2 := by
          rw [count_eq_degree _ hp, combField_root_degree] at hjn
          exact hjn
        have hj : j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
      · have hz : (tree (combField a d)).val [1] = 0 := by
          rw [count_eq_degree _ hp]
          exact combField_a_degree a d
        omega
      · have hj2 : j ≤ 2 := by
          rw [count_eq_degree _ hp, combField_spine_degree] at hjn
          exact hjn
        have hj : j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨n + 1, (combSpine_succ n).symm⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))
      · have hz : (tree (combField a d)).val (combTooth n) = 0 := by
          rw [count_eq_degree _ hp]
          exact combField_tooth_degree a d n
        omega

private theorem position_snoc (x : ℝ) (ω : ReproductionField) (u : Address) (j : ℕ) :
    position x ω (u ++ [j]) = position x ω u + (ω u).2 (j - 1) := by
  induction u generalizing x ω with
  | nil => simp [position]
  | cons i u ih =>
    simp only [List.cons_append, position_cons]
    rw [ih]
    rfl

private theorem comb_a_position (a : ℝ) (d : ℕ → ℝ) :
    position 0 (combField a d) [1] = a := by
  norm_num [position, combField]

private theorem comb_spine_position (a : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    position 0 (combField a d) (combSpine n) = -1 := by
  induction n with
  | zero => norm_num [combSpine, position, combField]
  | succ n ih =>
      rw [combSpine_succ, position_snoc, ih]
      simp [combField, combSpine_length, combSpine_ne_nil]

private theorem comb_tooth_position (a : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    position 0 (combField a d) (combTooth n) = -1 + d n := by
  rw [combTooth, position_snoc, comb_spine_position]
  simp [combField, combSpine_length, combSpine_ne_nil]

private theorem combTooth_take_succ (n k : ℕ) (hk : k ≤ n) :
    (combTooth n).take (k + 1) = combSpine k := by
  simp only [combTooth, combSpine]
  rw [List.take_append_of_le_length (by simpa using hk)]
  simp [List.take_replicate, Nat.min_eq_left hk]

private theorem comb_tooth_mem_line (a : ℝ) (d : ℕ → ℝ) (n : ℕ)
    (hd : -1 + d n < -1) : combTooth n ∈ criticalStoppedLine 1 (combField a d) := by
  refine ⟨comb_tooth_present a d n, ?_, ?_⟩
  · intro k hk
    cases k with
    | zero => simp
    | succ k =>
        have hkn : k ≤ n := by rw [combTooth_length] at hk; omega
        rw [combTooth_take_succ n k hkn, comb_spine_position]
  · rw [comb_tooth_position]
    exact hd

private theorem comb_a_mem_line_of_lt (a : ℝ) (d : ℕ → ℝ) (ha : a < -1) :
    [1] ∈ criticalStoppedLine (1 : ℝ) (combField a d) := by
  refine ⟨comb_a_present a d, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    norm_num
  · rw [comb_a_position]
    exact ha

private theorem flat_line_one : criticalStoppedLine 1 flatField =
    {[1]} ∪ Set.range combTooth := by
  ext u
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · intro hu
    rcases comb_present_cases _ _ u hu.1 with rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exfalso
      have hp := hu.2.2
      norm_num at hp
    · exact Or.inl rfl
    · exfalso
      have hp := hu.2.2
      rw [flatField, comb_spine_position] at hp
      norm_num at hp
    · exact Or.inr ⟨n, rfl⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact comb_a_mem_line_of_lt _ _ (by norm_num [flatField])
    · exact comb_tooth_mem_line _ _ n (by norm_num [flatField])

private theorem descending_line_one : criticalStoppedLine 1 descendingField =
    Set.range combTooth := by
  ext u
  simp only [Set.mem_range]
  constructor
  · intro hu
    rcases comb_present_cases _ _ u hu.1 with rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exfalso
      have hp := hu.2.2
      norm_num at hp
    · exfalso
      have hp := hu.2.2
      rw [descendingField, comb_a_position] at hp
      norm_num [descendingField] at hp
    · exfalso
      have hp := hu.2.2
      rw [descendingField, comb_spine_position] at hp
      norm_num at hp
    · exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact comb_tooth_mem_line _ _ n (by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)

private theorem flat_line_zero : criticalStoppedLine 0 flatField = {[1], [2]} := by
  ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hu
    rcases comb_present_cases _ _ u hu.1 with rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exfalso
      have hp := hu.2.2
      norm_num at hp
    · exact Or.inl rfl
    · cases n with
      | zero => exact Or.inr rfl
      | succ n =>
          exfalso
          have hp := hu.2.1 1 (by simp [combSpine])
          rw [show (combSpine (n + 1)).take 1 = combSpine 0 by
            simp [combSpine, List.replicate_succ], flatField, comb_spine_position] at hp
          norm_num at hp
    · exfalso
      have hp := hu.2.1 1 (by simp [combTooth_length])
      rw [combTooth_take_succ n 0 (Nat.zero_le n), flatField,
        comb_spine_position] at hp
      norm_num at hp
  · rintro (rfl | rfl)
    · refine ⟨comb_a_present _ _, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by simpa using hk
        subst k
        norm_num
      · rw [flatField, comb_a_position]
        norm_num
    · refine ⟨by simpa [flatField, combSpine] using
        comb_spine_present (-2 : ℝ) (fun _ => -1) 0, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by simpa using hk
        subst k
        norm_num
      · rw [show [2] = combSpine 0 from rfl, flatField, comb_spine_position]
        norm_num

private theorem line_count_eq_top_of_comb (a : ℝ) (d : ℕ → ℝ)
    (hmem : ∀ n, combTooth n ∈ criticalStoppedLine 1 (combField a d)) :
    criticalStoppedLineCount 1 (combField a d) = ⊤ := by
  have hinf : (criticalStoppedLine 1 (combField a d)).Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := combTooth) combTooth_injective hmem
  have hcount : criticalStoppedLineCount 1 (combField a d) =
      (criticalStoppedLine 1 (combField a d)).encard := by
    rw [criticalStoppedLineCount, ← tsum_subtype]
    exact ENNReal.tsum_set_one _
  rw [hcount, ENat.toENNReal_eq_top, Set.encard_eq_top_iff]
  exact hinf

example : criticalTiltOneStoppedLineCount criticalBinaryTilt flatField = ⊤ := by
  rw [criticalTiltOneStoppedLineCount, div_self tilt_pos.ne']
  exact line_count_eq_top_of_comb _ _ fun n =>
    comb_tooth_mem_line _ _ n (by norm_num [flatField])

example : criticalTiltOneStoppedLineCount criticalBinaryTilt descendingField = ⊤ := by
  rw [criticalTiltOneStoppedLineCount, div_self tilt_pos.ne']
  exact line_count_eq_top_of_comb _ _ fun n =>
    comb_tooth_mem_line _ _ n (by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)


private theorem present_take {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j u ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [present_cons] at hu ⊢
      exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩

private theorem present_of_prefix {T : Tree} {u v : Address} (h : u <+: v)
    (hv : Present T v) : Present T u := by
  rw [List.prefix_iff_eq_take] at h
  rw [h]
  exact present_take hv _

private theorem comb_no_ladderChild_of_degree_zero (a : ℝ) (d : ℕ → ℝ) {u v : Address}
    (hpresent : Present (tree (combField a d)) u) (hzero : (combField a d u).1 = 0)
    (hchild : criticalLadderChild (combField a d) u v) : False := by
  obtain ⟨w, hw⟩ := hchild.1
  subst v
  have hlen := hchild.2.1
  have hpresv := hchild.2.2.1
  cases w with
  | nil => simp at hlen
  | cons j w =>
      have hpref : u ++ [j] <+: u ++ (j :: w) := by
        refine ⟨w, ?_⟩
        simp
      have hpres := present_of_prefix hpref hpresv
      have hs := (present_snoc _ _ _).mp hpres
      have hval : (tree (combField a d)).val u = 0 := by
        rw [count_eq_degree _ hpresent, hzero]
      omega

private theorem flat_root_child_iff (v : Address) :
    criticalLadderChild flatField [] v ↔ v = [1] ∨ v = [2] := by
  have h := congrArg (fun S : Set Address => v ∈ S)
    (criticalLadderGeneration_one flatField)
  rw [flat_line_zero] at h
  simpa [criticalLadderGeneration] using h

private theorem flat_generation_one : criticalLadderGeneration flatField 1 = {[1], [2]} := by
  rw [criticalLadderGeneration_one, flat_line_zero]

private theorem flat_b_ladderChild_tooth (n : ℕ) :
    criticalLadderChild flatField (combSpine 0) (combTooth n) := by
  refine ⟨?_, ?_, comb_tooth_present _ _ n, ?_, ?_⟩
  · rw [List.prefix_iff_eq_take]
    have h := combTooth_take_succ n 0 (Nat.zero_le n)
    change combSpine 0 = (combTooth n).take 1
    simpa using h.symm
  · rw [combSpine_length, combTooth_length]
    omega
  · intro k hk hk'
    cases k with
    | zero => simp [combSpine_length] at hk
    | succ k =>
        have hkn : k ≤ n := by rw [combTooth_length] at hk'; omega
        simp only [combTooth_take_succ n k hkn, flatField, comb_spine_position]
        norm_num
  · simp only [flatField, comb_tooth_position, comb_spine_position]
    norm_num

private theorem flat_generation_two : criticalLadderGeneration flatField 2 =
    Set.range combTooth := by
  ext v
  change (∃ u, u ∈ criticalLadderGeneration flatField 1 ∧
    criticalLadderChild flatField u v) ↔ ∃ n, combTooth n = v
  constructor
  · rintro ⟨u, hu, hc⟩
    rw [flat_generation_one] at hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact (comb_no_ladderChild_of_degree_zero _ _ (comb_a_present _ _)
        (combField_a_degree _ _) hc).elim
    · rcases comb_present_cases _ _ v hc.2.2.1 with rfl | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have hl := hc.2.1
        simp at hl
      · have hl := hc.2.1
        simp at hl
      · have he := hc.2.2.2.2
        rw [show [2] = combSpine 0 from rfl] at he
        norm_num [flatField, comb_spine_position] at he
      · exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨combSpine 0, ?_, flat_b_ladderChild_tooth n⟩
    rw [flat_generation_one]
    simp [combSpine]

private theorem flat_generation_three : criticalLadderGeneration flatField 3 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  change ∃ u, u ∈ criticalLadderGeneration flatField 2 ∧
    criticalLadderChild flatField u v at hv
  rcases hv with ⟨u, hu, hc⟩
  rw [flat_generation_two] at hu
  rcases hu with ⟨n, rfl⟩
  exact comb_no_ladderChild_of_degree_zero _ _ (comb_tooth_present _ _ n)
    (combField_tooth_degree _ _ n) hc

private theorem flat_generation_add_three (n : ℕ) :
    criticalLadderGeneration flatField (n + 3) = ∅ := by
  induction n with
  | zero => exact flat_generation_three
  | succ n ih =>
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, criticalLadderGeneration, ih]
      simp

private theorem flat_ladderTree_cases {u : Address} (hu : u ∈ criticalLadderTree flatField) :
    u = [] ∨ u = [1] ∨ u = combSpine 0 ∨ ∃ n, u = combTooth n := by
  rw [criticalLadderTree, Set.mem_iUnion] at hu
  rcases hu with ⟨n, hn⟩
  cases n with
  | zero =>
      left
      simpa [criticalLadderGeneration] using hn
  | succ n =>
      cases n with
      | zero =>
          rw [flat_generation_one] at hn
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
          rcases hn with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
      | succ n =>
          cases n with
          | zero =>
              rw [flat_generation_two] at hn
              rcases hn with ⟨n, rfl⟩
              exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))
          | succ n =>
              rw [flat_generation_add_three n] at hn
              simp at hn

private theorem flat_ladderPosition_root : criticalLadderPosition flatField [] = 0 := by
  simp [criticalLadderPosition]

private theorem flat_a_position : position 0 flatField [1] = -2 := by
  rw [flatField, comb_a_position]

private theorem flat_b_position : position 0 flatField (combSpine 0) = -1 := by
  rw [flatField, comb_spine_position]

private theorem flat_tooth_position (n : ℕ) : position 0 flatField (combTooth n) = -2 := by
  rw [flatField, comb_tooth_position]
  norm_num

private theorem flat_ladderPosition_a : criticalLadderPosition flatField [1] =
    2 * criticalBinaryTilt := by
  rw [criticalLadderPosition, flat_a_position]
  ring

private theorem flat_ladderPosition_b : criticalLadderPosition flatField (combSpine 0) =
    criticalBinaryTilt := by
  rw [criticalLadderPosition, flat_b_position]
  ring

private theorem flat_ladderPosition_tooth (n : ℕ) :
    criticalLadderPosition flatField (combTooth n) = 2 * criticalBinaryTilt := by
  rw [criticalLadderPosition, flat_tooth_position]
  ring

private theorem flat_root_cross_set :
    {v | criticalLadderChild flatField [] v ∧ criticalBinaryTilt <
      criticalLadderPosition flatField v - criticalLadderPosition flatField []} = {[1]} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hx⟩
    rcases (flat_root_child_iff v).mp hc with rfl | rfl
    · rfl
    · rw [show [2] = combSpine 0 from rfl, flat_ladderPosition_b,
        flat_ladderPosition_root] at hx
      linarith
  · rintro rfl
    refine ⟨(flat_root_child_iff [1]).mpr (Or.inl rfl), ?_⟩
    rw [flat_ladderPosition_a, flat_ladderPosition_root]
    nlinarith [tilt_pos]

private theorem flat_root_count :
    criticalLadderCountCharacteristic flatField [] criticalBinaryTilt = 1 := by
  classical
  unfold criticalLadderCountCharacteristic
  rw [ite_eq_left tilt_pos.le, flat_root_cross_set]
  simp

private theorem flat_root_exp :
    criticalLadderExponentialCharacteristic flatField [] criticalBinaryTilt =
      Real.exp (-criticalBinaryTilt) := by
  classical
  unfold criticalLadderExponentialCharacteristic
  rw [ite_eq_left tilt_pos.le, flat_root_cross_set]
  simp only [Set.indicator_singleton, flat_ladderPosition_a, flat_ladderPosition_root]
  rw [tsum_eq_single [1] (by intro v hv; simp [hv])]
  simp; ring_nf

private theorem flat_root_remainder :
    criticalLadderRemainderCharacteristic flatField [] criticalBinaryTilt =
      criticalBinaryTilt * Real.exp (-criticalBinaryTilt) := by
  classical
  unfold criticalLadderRemainderCharacteristic
  rw [ite_eq_left tilt_pos.le, flat_root_cross_set]
  simp only [Set.indicator_singleton, flat_ladderPosition_a, flat_ladderPosition_root]
  rw [tsum_eq_single [1] (by intro v hv; simp [hv])]
  simp; ring_nf

private theorem notSummable_of_tooth_constant {f : Address → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hf : ∀ n, f (combTooth n) = c) : ¬Summable f := by
  intro hs
  have hcomp := hs.comp_injective combTooth_injective
  have hconst : Summable (fun _ : ℕ => c) := hcomp.congr hf
  have hone : Summable (fun _ : ℕ => (1 : ℝ)) := by
    convert hconst.mul_left c⁻¹ using 1
    simp [hc]
  have hfin : (Set.univ : Set ℕ).Finite := Set.Finite.of_summable_const zero_lt_one hone
  exact Set.infinite_univ.not_finite hfin

private theorem flat_b_cross (n : ℕ) : combTooth n ∈
    {v | criticalLadderChild flatField (combSpine 0) v ∧
      criticalBinaryTilt - criticalLadderPosition flatField (combSpine 0) <
        criticalLadderPosition flatField v - criticalLadderPosition flatField (combSpine 0)} := by
  refine ⟨flat_b_ladderChild_tooth n, ?_⟩
  rw [flat_ladderPosition_tooth, flat_ladderPosition_b]
  nlinarith [tilt_pos]

private theorem flat_b_count :
    criticalLadderCountCharacteristic flatField (combSpine 0)
      (criticalBinaryTilt - criticalLadderPosition flatField (combSpine 0)) = 0 := by
  classical
  have hx : 0 ≤ criticalBinaryTilt - criticalLadderPosition flatField (combSpine 0) := by
    rw [flat_ladderPosition_b]
    simp
  simp only [criticalLadderCountCharacteristic, ite_eq_left hx]
  rw [tsum_eq_zero_of_not_summable]
  apply notSummable_of_tooth_constant one_ne_zero
  intro n
  rw [Set.indicator_of_mem (flat_b_cross n)]

private theorem flat_b_exp :
    criticalLadderExponentialCharacteristic flatField (combSpine 0)
      (criticalBinaryTilt - criticalLadderPosition flatField (combSpine 0)) = 0 := by
  classical
  have hx : 0 ≤ criticalBinaryTilt - criticalLadderPosition flatField (combSpine 0) := by
    rw [flat_ladderPosition_b]
    simp
  simp only [criticalLadderExponentialCharacteristic, ite_eq_left hx]
  rw [tsum_eq_zero_of_not_summable]
  apply notSummable_of_tooth_constant (c := Real.exp (-criticalBinaryTilt))
    (Real.exp_ne_zero _)
  intro n
  rw [Set.indicator_of_mem (flat_b_cross n), flat_ladderPosition_tooth,
    flat_ladderPosition_b]
  congr 1
  ring

private theorem flat_b_remainder :
    criticalLadderRemainderCharacteristic flatField (combSpine 0)
      (criticalBinaryTilt - criticalLadderPosition flatField (combSpine 0)) = 0 := by
  classical
  have hx : 0 ≤ criticalBinaryTilt - criticalLadderPosition flatField (combSpine 0) := by
    rw [flat_ladderPosition_b]
    simp
  simp only [criticalLadderRemainderCharacteristic, ite_eq_left hx]
  rw [tsum_eq_zero_of_not_summable]
  apply notSummable_of_tooth_constant
    (c := criticalBinaryTilt * Real.exp (-criticalBinaryTilt))
    (mul_ne_zero tilt_pos.ne' (Real.exp_ne_zero _))
  intro n
  rw [Set.indicator_of_mem (flat_b_cross n), flat_ladderPosition_tooth,
    flat_ladderPosition_b]
  ring_nf

private theorem flat_char_zero_of_neg_two (u : Address) (hu : position 0 flatField u = -2) :
    criticalLadderCountCharacteristic flatField u
        (criticalBinaryTilt - criticalLadderPosition flatField u) = 0 ∧
      criticalLadderExponentialCharacteristic flatField u
        (criticalBinaryTilt - criticalLadderPosition flatField u) = 0 ∧
      criticalLadderRemainderCharacteristic flatField u
        (criticalBinaryTilt - criticalLadderPosition flatField u) = 0 := by
  have hp : criticalLadderPosition flatField u = 2 * criticalBinaryTilt := by
    rw [criticalLadderPosition, hu]
    ring
  have hx : criticalBinaryTilt - criticalLadderPosition flatField u < 0 := by
    rw [hp]
    nlinarith [tilt_pos]
  have hnx : ¬0 ≤ criticalBinaryTilt - criticalLadderPosition flatField u :=
    not_le_of_gt hx
  simp [criticalLadderCountCharacteristic, criticalLadderExponentialCharacteristic,
    criticalLadderRemainderCharacteristic, hnx]

private theorem flat_root_mem_ladderTree : [] ∈ criticalLadderTree flatField := by
  rw [criticalLadderTree, Set.mem_iUnion]
  exact ⟨0, by simp [criticalLadderGeneration]⟩

private theorem flat_global_count :
    criticalLadderCountCharacteristicSum criticalBinaryTilt flatField = 1 := by
  classical
  unfold criticalLadderCountCharacteristicSum
  rw [tsum_eq_single []]
  · rw [Set.indicator_of_mem flat_root_mem_ladderTree, flat_ladderPosition_root, sub_zero]
    exact flat_root_count
  · intro u hu
    by_cases hut : u ∈ criticalLadderTree flatField
    · rw [Set.indicator_of_mem hut]
      rcases flat_ladderTree_cases hut with rfl | rfl | rfl | ⟨n, rfl⟩
      · exact (hu rfl).elim
      · exact (flat_char_zero_of_neg_two [1] flat_a_position).1
      · exact flat_b_count
      · exact (flat_char_zero_of_neg_two _ (flat_tooth_position n)).1
    · exact Set.indicator_of_notMem hut _

private theorem flat_global_exp :
    criticalLadderExponentialCharacteristicSum criticalBinaryTilt flatField =
      Real.exp (-criticalBinaryTilt) := by
  classical
  unfold criticalLadderExponentialCharacteristicSum
  rw [tsum_eq_single []]
  · rw [Set.indicator_of_mem flat_root_mem_ladderTree, flat_ladderPosition_root, sub_zero]
    exact flat_root_exp
  · intro u hu
    by_cases hut : u ∈ criticalLadderTree flatField
    · rw [Set.indicator_of_mem hut]
      rcases flat_ladderTree_cases hut with rfl | rfl | rfl | ⟨n, rfl⟩
      · exact (hu rfl).elim
      · exact (flat_char_zero_of_neg_two [1] flat_a_position).2.1
      · exact flat_b_exp
      · exact (flat_char_zero_of_neg_two _ (flat_tooth_position n)).2.1
    · exact Set.indicator_of_notMem hut _

private theorem flat_global_remainder :
    criticalLadderRemainderCharacteristicSum criticalBinaryTilt flatField =
      criticalBinaryTilt * Real.exp (-criticalBinaryTilt) := by
  classical
  unfold criticalLadderRemainderCharacteristicSum
  rw [tsum_eq_single []]
  · rw [Set.indicator_of_mem flat_root_mem_ladderTree, flat_ladderPosition_root, sub_zero]
    exact flat_root_remainder
  · intro u hu
    by_cases hut : u ∈ criticalLadderTree flatField
    · rw [Set.indicator_of_mem hut]
      rcases flat_ladderTree_cases hut with rfl | rfl | rfl | ⟨n, rfl⟩
      · exact (hu rfl).elim
      · exact (flat_char_zero_of_neg_two [1] flat_a_position).2.2
      · exact flat_b_remainder
      · exact (flat_char_zero_of_neg_two _ (flat_tooth_position n)).2.2
    · exact Set.indicator_of_notMem hut _

private theorem flat_direct_exp :
    criticalTiltOneStoppedLineExponentialSum criticalBinaryTilt flatField = 0 := by
  classical
  unfold criticalTiltOneStoppedLineExponentialSum
  rw [criticalTiltOneStoppedLine, div_self tilt_pos.ne', tsum_eq_zero_of_not_summable]
  apply notSummable_of_tooth_constant (c := Real.exp (-criticalBinaryTilt))
    (Real.exp_ne_zero _)
  intro n
  have hm : combTooth n ∈ criticalStoppedLine 1 flatField := by
    rw [flat_line_one]
    exact Or.inr ⟨n, rfl⟩
  rw [Set.indicator_of_mem hm, flat_tooth_position]
  congr 1
  ring

private theorem flat_direct_remainder :
    criticalTiltOneStoppedLineRemainder criticalBinaryTilt flatField = 0 := by
  classical
  unfold criticalTiltOneStoppedLineRemainder
  rw [criticalTiltOneStoppedLine, div_self tilt_pos.ne']
  rw [tsum_eq_zero_of_not_summable]
  · simp
  · apply notSummable_of_tooth_constant
      (c := -criticalBinaryTilt * Real.exp (-criticalBinaryTilt))
      (mul_ne_zero (neg_ne_zero.mpr tilt_pos.ne') (Real.exp_ne_zero _))
    intro n
    have hm : combTooth n ∈ criticalStoppedLine 1 flatField := by
      rw [flat_line_one]
      exact Or.inr ⟨n, rfl⟩
    rw [Set.indicator_of_mem hm, flat_tooth_position]
    ring_nf

example : criticalLadderCountCharacteristicSum criticalBinaryTilt flatField ≠
    (criticalTiltOneStoppedLineCount criticalBinaryTilt flatField).toReal := by
  rw [flat_global_count]
  have hc : criticalTiltOneStoppedLineCount criticalBinaryTilt flatField = ⊤ := by
    rw [criticalTiltOneStoppedLineCount, div_self tilt_pos.ne']
    exact line_count_eq_top_of_comb _ _ fun n =>
      comb_tooth_mem_line _ _ n (by norm_num [flatField])
  rw [hc]
  norm_num

example : criticalLadderExponentialCharacteristicSum criticalBinaryTilt flatField ≠
    criticalTiltOneStoppedLineExponentialSum criticalBinaryTilt flatField := by
  rw [flat_global_exp, flat_direct_exp]
  exact Real.exp_ne_zero _

example : criticalLadderRemainderCharacteristicSum criticalBinaryTilt flatField ≠
    criticalTiltOneStoppedLineRemainder criticalBinaryTilt flatField := by
  rw [flat_global_remainder, flat_direct_remainder]
  exact mul_ne_zero tilt_pos.ne' (Real.exp_ne_zero _)


private theorem descending_tooth_position (n : ℕ) :
    position 0 descendingField (combTooth n) = -2 - (n : ℝ) := by
  rw [descendingField, comb_tooth_position]
  ring

private theorem descending_exponent (n : ℕ) :
    criticalBinaryTilt * position 0 descendingField (combTooth n) + criticalBinaryTilt =
      -criticalBinaryTilt * ((n + 1 : ℕ) : ℝ) := by
  rw [descending_tooth_position]
  push_cast
  ring

private theorem descending_exp (n : ℕ) :
    Real.exp (criticalBinaryTilt * position 0 descendingField (combTooth n) +
      criticalBinaryTilt) = Real.exp (-criticalBinaryTilt) ^ (n + 1) := by
  rw [descending_exponent]
  rw [show -criticalBinaryTilt * ((n + 1 : ℕ) : ℝ) =
    ((n + 1 : ℕ) : ℝ) * (-criticalBinaryTilt) by ring]
  exact Real.exp_nat_mul _ _

private def descendingRaw (u : Address) : ℝ :=
  (criticalTiltOneStoppedLine criticalBinaryTilt descendingField).indicator (fun u =>
    (criticalBinaryTilt * position 0 descendingField u + criticalBinaryTilt) *
      Real.exp (criticalBinaryTilt * position 0 descendingField u + criticalBinaryTilt)) u

private theorem descendingRaw_eq (n : ℕ) : descendingRaw (combTooth n) =
    -(criticalBinaryTilt * ((n + 1 : ℕ) : ℝ) *
      Real.exp (-criticalBinaryTilt) ^ (n + 1)) := by
  have hm : combTooth n ∈ criticalTiltOneStoppedLine criticalBinaryTilt descendingField := by
    rw [criticalTiltOneStoppedLine, div_self tilt_pos.ne', descending_line_one]
    exact ⟨n, rfl⟩
  rw [descendingRaw, Set.indicator_of_mem hm, descending_exp, descending_exponent]
  ring

private theorem descendingRaw_eq_zero_of_notMem {u : Address}
    (hu : u ∉ Set.range combTooth) : descendingRaw u = 0 := by
  unfold descendingRaw
  apply Set.indicator_of_notMem
  intro hline
  apply hu
  rw [criticalTiltOneStoppedLine, div_self tilt_pos.ne', descending_line_one] at hline
  exact hline

private theorem descending_tooth_hasSum : HasSum
    (fun n : ℕ => criticalBinaryTilt * ((n + 1 : ℕ) : ℝ) *
      Real.exp (-criticalBinaryTilt) ^ (n + 1))
    (criticalBinaryTilt * Real.exp (-criticalBinaryTilt) /
      (1 - Real.exp (-criticalBinaryTilt)) ^ 2) := by
  have hq1 : Real.exp (-criticalBinaryTilt) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr tilt_pos)
  have hnorm : ‖Real.exp (-criticalBinaryTilt)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hq1
  have h0 := hasSum_geometric_of_norm_lt_one hnorm
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hrewrite :
      (fun n : ℕ => criticalBinaryTilt * ((n + 1 : ℕ) : ℝ) *
        Real.exp (-criticalBinaryTilt) ^ (n + 1)) =
      (fun n : ℕ => criticalBinaryTilt * Real.exp (-criticalBinaryTilt) *
        (Real.exp (-criticalBinaryTilt) ^ n +
          (n : ℝ) * Real.exp (-criticalBinaryTilt) ^ n)) := by
    funext n
    rw [pow_succ]
    push_cast
    ring
  rw [hrewrite]
  have hvalue : criticalBinaryTilt * Real.exp (-criticalBinaryTilt) *
      ((1 - Real.exp (-criticalBinaryTilt))⁻¹ +
        Real.exp (-criticalBinaryTilt) / (1 - Real.exp (-criticalBinaryTilt)) ^ 2) =
      criticalBinaryTilt * Real.exp (-criticalBinaryTilt) /
        (1 - Real.exp (-criticalBinaryTilt)) ^ 2 := by
    field_simp [(sub_pos.mpr hq1).ne'] ; ring
  rw [← hvalue]
  exact (h0.add h1).mul_left _

private theorem descendingRaw_hasSum : HasSum (fun n => descendingRaw (combTooth n))
    (-(criticalBinaryTilt * Real.exp (-criticalBinaryTilt) /
      (1 - Real.exp (-criticalBinaryTilt)) ^ 2)) := by
  apply HasSum.congr_fun descending_tooth_hasSum.neg
  intro n
  exact descendingRaw_eq n

private theorem descendingRaw_support : Function.support descendingRaw ⊆ Set.range combTooth := by
  intro u hu
  by_contra hur
  exact hu (descendingRaw_eq_zero_of_notMem hur)

private theorem descendingRaw_summable : Summable descendingRaw := by
  apply (combTooth_injective.summable_iff
    (fun _ hu => descendingRaw_eq_zero_of_notMem hu)).mp
  exact descendingRaw_hasSum.summable

private theorem descending_remainder_eq :
    criticalTiltOneStoppedLineRemainder criticalBinaryTilt descendingField =
      criticalBinaryTilt * Real.exp (-criticalBinaryTilt) /
        (1 - Real.exp (-criticalBinaryTilt)) ^ 2 := by
  change -(∑' u, descendingRaw u) = _
  rw [(combTooth_injective.tsum_eq descendingRaw_support).symm,
    descendingRaw_hasSum.tsum_eq]
  simp

private theorem descending_remainder_pos :
    0 < criticalTiltOneStoppedLineRemainder criticalBinaryTilt descendingField := by
  rw [descending_remainder_eq]
  have hq1 : Real.exp (-criticalBinaryTilt) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr tilt_pos)
  exact div_pos (mul_pos tilt_pos (Real.exp_pos _)) (pow_pos (sub_pos.mpr hq1) 2)

example : criticalTiltOneStoppedLineRemainder criticalBinaryTilt descendingField =
      criticalBinaryTilt * Real.exp (-criticalBinaryTilt) /
        (1 - Real.exp (-criticalBinaryTilt)) ^ 2 ∧
    0 < criticalTiltOneStoppedLineRemainder criticalBinaryTilt descendingField ∧
    Summable descendingRaw :=
  ⟨descending_remainder_eq, descending_remainder_pos, descendingRaw_summable⟩

end BGW.BranchingRandomWalk.NermanRatioFixtures
