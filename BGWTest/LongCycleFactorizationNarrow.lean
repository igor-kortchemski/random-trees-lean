/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.LongCycleFactorization
public import BGW.Multitype.TwoType.LongCycleFactorization
public import BGWTest.LongCycleFactorizationFixtures
import BGW.Multitype.TwoType.LongCycleFactorizationAuxFinite

/-!
# Narrow checks for the [FerayKortchemski2018] factorization and bitype laws

This consumer checks the private parity/count bridges and explicit size-three fixtures,
then proves the public [FerayKortchemski2018] dual-tree law and its evaluation form.
-/

@[expose] public section

open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators ENNReal NNReal

namespace BGW.Multitype.TwoType.LongCycleFactorization

open BGW.Combinatorics.NonCrossing
open scoped BGW.Combinatorics.NonCrossing BGW.Multitype.TwoType

private theorem parityLengthFilterBlocks (ts : List PlaneTree) (r : ℕ) (hr : r < 2)
    (f : ℕ → ℕ) :
    (((ts.mapIdx fun i t => t.vertices.map (List.cons (f i))).flatten).filter
      fun u => u.length % 2 = r).length =
    (ts.map fun t => ((t.vertices.filter
      fun u => u.length % 2 = (r + 1) % 2)).length).sum := by
  induction ts generalizing r f with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append,
        List.length_append, List.map_cons, List.sum_cons]
      rw [ih r hr fun i => f (i + 1)]
      congr 1
      simp only [List.filter_map, Function.comp_def, List.length_map, List.length_cons]
      apply congrArg List.length
      apply List.filter_congr
      intro u hu
      simp only [decide_eq_decide]
      omega

private theorem parityLengthFilterVertices (t : PlaneTree) :
    (t.vertices.filter fun u => u.length % 2 = 0).length = (parityDegrees t).1.length ∧
      (t.vertices.filter fun u => u.length % 2 = 1).length = (parityDegrees t).2.length := by
  induction t with
  | node ts ih =>
      constructor
      · simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_true, ite_true, List.length_cons, parityDegrees_node,
          List.length_flatten]
        have hb : (((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 0).length =
            (ts.map fun t => ((t.vertices.filter
              fun u => u.length % 2 = (0 + 1) % 2)).length).sum := by
          simpa only [id_eq] using parityLengthFilterBlocks ts 0 (by decide) id
        rw [hb]
        simp only [Nat.zero_add, Nat.one_mod, List.map_map, Function.comp_def]
        congr 1
        apply congrArg List.sum
        apply List.map_congr_left
        intro t ht
        exact (ih t ht).2
      · simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_eq_true_eq, parityDegrees_node, List.length_flatten]
        rw [ite_eq_right (by decide)]
        have hb : (((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 1).length =
            (ts.map fun t => ((t.vertices.filter
              fun u => u.length % 2 = (1 + 1) % 2)).length).sum := by
          simpa only [id_eq] using parityLengthFilterBlocks ts 1 (by decide) id
        rw [hb]
        norm_num only [Nat.add_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add]
        apply congrArg List.sum
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro t ht
        exact (ih t ht).1

private theorem blackVertexCount_eq_filter_length (t : PlaneTree) :
    blackVertexCount t =
      (t.vertices.filter fun u => decide (u.length % 2 = 0)).length := by
  simpa only [blackVertexCount] using
    (List.countP_eq_length_filter
      (p := fun u : List ℕ => decide (u.length % 2 = 0)) (l := t.vertices))

private theorem whiteVertexCount_eq_filter_length (t : PlaneTree) :
    whiteVertexCount t =
      (t.vertices.filter fun u => decide (u.length % 2 = 1)).length := by
  simpa only [whiteVertexCount] using
    (List.countP_eq_length_filter
      (p := fun u : List ℕ => decide (u.length % 2 = 1)) (l := t.vertices))

private theorem blackVertexCount_eq_parity_length (t : PlaneTree) :
    blackVertexCount t = (parityDegrees t).1.length := by
  rw [blackVertexCount_eq_filter_length]
  exact (parityLengthFilterVertices t).1

private theorem whiteVertexCount_eq_parity_length (t : PlaneTree) :
    whiteVertexCount t = (parityDegrees t).2.length := by
  rw [whiteVertexCount_eq_filter_length]
  exact (parityLengthFilterVertices t).2

private theorem blackVertexCount_eq_count (t : PlaneTree) :
    blackVertexCount t = count (⟨t, .even⟩ : TwoTypeTree) .even := by
  rw [blackVertexCount_eq_parity_length, count_mk_even_even]

private theorem whiteVertexCount_eq_count (t : PlaneTree) :
    whiteVertexCount t = count (⟨t, .even⟩ : TwoTypeTree) .odd := by
  rw [whiteVertexCount_eq_parity_length, count_mk_even_odd]

private theorem borelWeight_factorizationWeight (a b : ℝ≥0) (i : ℕ) :
    borelWeight a b i = a * b ^ i * factorizationWeight (i + 1) := by
  simp [borelWeight, factorizationWeight, mul_div_assoc]

private theorem parts_cyclePartition_finRotate_three :
    (cyclePartition (finRotate 3)).parts = {Finset.univ} := by
  classical
  have hpart (i : Fin 3) : (cyclePartition (finRotate 3)).part i = Finset.univ := by
    ext j
    simp only [mem_cyclePartition_part_iff, Finset.mem_univ, iff_true]
    have hs (k : Fin 3) : finRotate 3 k ≠ k := by
      apply Equiv.Perm.mem_support.mp
      rw [support_finRotate]
      exact Finset.mem_univ _
    exact isCycle_finRotate.sameCycle (hs i) (hs j)
  apply Finset.eq_singleton_iff_unique_mem.mpr
  constructor
  · have hm := (cyclePartition (finRotate 3)).part_mem.mpr (Finset.mem_univ (0 : Fin 3))
    simpa only [hpart] using hm
  · intro B hB
    obtain ⟨i, hi⟩ := (cyclePartition (finRotate 3)).nonempty_of_mem_parts hB
    exact ((cyclePartition (finRotate 3)).part_eq_of_mem hB hi).symm.trans (hpart i)

private theorem factorizationNonCrossing_ext {n : ℕ} {P Q : NonCrossingPartition n}
    (h : ∀ i j, j ∈ P.1.part i ↔ j ∈ Q.1.part i) : P = Q := by
  have hpart (i : Fin n) : P.1.part i = Q.1.part i := by
    ext j
    exact h i j
  apply Subtype.ext
  apply Finpartition.ext
  apply Finset.ext
  intro B
  constructor
  · intro hB
    obtain ⟨i, hi⟩ := P.1.nonempty_of_mem_parts hB
    have heq : B = Q.1.part i := (P.1.part_eq_of_mem hB hi).symm.trans (hpart i)
    rw [heq]
    exact Q.1.part_mem.mpr (Finset.mem_univ _)
  · intro hB
    obtain ⟨i, hi⟩ := Q.1.nonempty_of_mem_parts hB
    have heq : B = P.1.part i := (Q.1.part_eq_of_mem hB hi).symm.trans (hpart i).symm
    rw [heq]
    exact P.1.part_mem.mpr (Finset.mem_univ _)

private theorem explicitFactorization3_exists :
    ∃ f : MinimalFactorization (finRotate 3),
      f.1.1 = [Equiv.swap 0 1, Equiv.swap 0 2] := by
  classical
  let f : MinimalFactorization (finRotate 3) :=
    ⟨⟨[Equiv.swap 0 1, Equiv.swap 0 2], by
        simp [parts_cyclePartition_finRotate_three]⟩, by
      constructor
      · intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl <;> simp [Equiv.Perm.swap_isSwap_iff]
      · ext i
        fin_cases i <;> decide⟩
  exact ⟨f, rfl⟩

private noncomputable def explicitFactorization3 : MinimalFactorization (finRotate 3) :=
  explicitFactorization3_exists.choose

private noncomputable def finpartitionFixture01_2 :
    Finpartition (Finset.univ : Finset (Fin 3)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker fun i : Fin 3 =>
    if i = 2 then (1 : Fin 2) else 0)

private theorem isNonCrossing_finpartitionFixture01_2 : IsNonCrossing finpartitionFixture01_2 := by
  intro B hB C hC a b c d hab hbc hcd
  omega

private noncomputable def factorizationFixture01_2 : NonCrossingPartition 3 :=
  ⟨finpartitionFixture01_2, isNonCrossing_finpartitionFixture01_2⟩

private noncomputable def finpartitionFixture0_12 :
    Finpartition (Finset.univ : Finset (Fin 3)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker fun i : Fin 3 =>
    if i = 0 then (0 : Fin 2) else 1)

private theorem isNonCrossing_finpartitionFixture0_12 : IsNonCrossing finpartitionFixture0_12 := by
  intro B hB C hC a b c d hab hbc hcd
  omega

private noncomputable def factorizationFixture0_12 : NonCrossingPartition 3 :=
  ⟨finpartitionFixture0_12, isNonCrossing_finpartitionFixture0_12⟩

private noncomputable def finpartitionFixture02_1 :
    Finpartition (Finset.univ : Finset (Fin 3)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker fun i : Fin 3 =>
    if i = 1 then (1 : Fin 2) else 0)

private theorem isNonCrossing_finpartitionFixture02_1 : IsNonCrossing finpartitionFixture02_1 := by
  intro B hB C hC a b c d hab hbc hcd
  omega

private noncomputable def factorizationFixture02_1 : NonCrossingPartition 3 :=
  ⟨finpartitionFixture02_1, isNonCrossing_finpartitionFixture02_1⟩

private def factorizationPath : PlaneTree :=
  .node [.node [.node [.node []]]]

private def factorizationForkLeft : PlaneTree :=
  .node [.node [.node []], .node []]

private def factorizationForkRight : PlaneTree :=
  .node [.node [], .node [.node []]]

private def factorizationSizedPath : {t : PlaneTree // t.size = 4} :=
  ⟨factorizationPath, by decide⟩

private def factorizationSizedForkLeft : {t : PlaneTree // t.size = 4} :=
  ⟨factorizationForkLeft, by decide⟩

private def factorizationSizedForkRight : {t : PlaneTree // t.size = 4} :=
  ⟨factorizationForkRight, by decide⟩

private def factorizationPathCell : CountCell .even 2 2 :=
  ⟨⟨factorizationPath, .even⟩, rfl, by decide, by decide⟩

private def factorizationForkLeftCell : CountCell .even 2 2 :=
  ⟨⟨factorizationForkLeft, .even⟩, rfl, by decide, by decide⟩

private def factorizationForkRightCell : CountCell .even 2 2 :=
  ⟨⟨factorizationForkRight, .even⟩, rfl, by decide, by decide⟩

private noncomputable abbrev factorizationUnitRootNormalizerPos3 :
    0 < rootCountNormalizer
      (Function.update (borelWeights 1 1 1 1) .even
        (degreeShift ((borelWeights 1 1 1 1) .even)))
      (borelWeights 1 1 1 1) .even 2 2 :=
  borelRootCountNormalizer_pos (n := 3) (K := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem blackCornerPartitionOfTree_Path :
    blackCornerPartitionOfTree 3 factorizationSizedPath = factorizationFixture01_2 := by
  classical
  apply factorizationNonCrossing_ext
  intro i j
  rw [mem_blackCornerPartitionOfTree_part_iff]
  change _ ↔ j ∈ (Finpartition.ofSetoid (Setoid.ker
    fun i : Fin 3 => if i = 2 then (1 : Fin 2) else 0)).part i
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  fin_cases i <;> fin_cases j <;>
    norm_num [contourBlackCorner, contourBlackCorners, factorizationSizedPath, factorizationPath, Setoid.ker]

private theorem blackCornerPartitionOfTree_ForkLeft :
    blackCornerPartitionOfTree 3 factorizationSizedForkLeft = factorizationFixture0_12 := by
  classical
  apply factorizationNonCrossing_ext
  intro i j
  rw [mem_blackCornerPartitionOfTree_part_iff]
  change _ ↔ j ∈ (Finpartition.ofSetoid (Setoid.ker
    fun i : Fin 3 => if i = 0 then (0 : Fin 2) else 1)).part i
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  fin_cases i <;> fin_cases j <;>
    norm_num [contourBlackCorner, contourBlackCorners, factorizationSizedForkLeft, factorizationForkLeft, Setoid.ker]

private theorem blackCornerPartitionOfTree_ForkRight :
    blackCornerPartitionOfTree 3 factorizationSizedForkRight = factorizationFixture02_1 := by
  classical
  apply factorizationNonCrossing_ext
  intro i j
  rw [mem_blackCornerPartitionOfTree_part_iff]
  change _ ↔ j ∈ (Finpartition.ofSetoid (Setoid.ker
    fun i : Fin 3 => if i = 1 then (1 : Fin 2) else 0)).part i
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  fin_cases i <;> fin_cases j <;>
    norm_num [contourBlackCorner, contourBlackCorners, factorizationSizedForkRight, factorizationForkRight, Setoid.ker]

private theorem krewerasComplement_fixture :
    krewerasComplement factorizationFixture01_2 = factorizationFixture0_12 := by
  classical
  have ht : blackCornerDualTreeEquiv 3 factorizationFixture01_2 = factorizationSizedPath := by
    rw [← blackCornerPartitionOfTree_Path]
    exact blackCornerDualTreeEquiv_blackCornerPartitionOfTree factorizationSizedPath
  apply factorizationNonCrossing_ext
  intro i j
  have h := (blackCornerDualTreeEquiv_degrees factorizationFixture01_2).2.1 i j
  rw [ht] at h
  rw [h]
  change _ ↔ j ∈ (Finpartition.ofSetoid (Setoid.ker
    fun i : Fin 3 => if i = 0 then (0 : Fin 2) else 1)).part i
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  fin_cases i <;> fin_cases j <;>
    norm_num [contourWhiteCorner, contourWhiteCorners, factorizationSizedPath, factorizationPath, Setoid.ker]

private theorem factorizationSameCycle_swap01 (i j : Fin 3) :
    (Equiv.swap 0 1).SameCycle i j ↔ (i = 2 ↔ j = 2) := by
  have hc : (Equiv.swap (0 : Fin 3) 1).IsCycle :=
    Equiv.Perm.isCycle_swap (by decide)
  have h02 (h : (Equiv.swap (0 : Fin 3) 1).SameCycle 0 2) : False := by
    have hh := (Equiv.Perm.isCycle_iff_sameCycle (f := Equiv.swap (0 : Fin 3) 1)
      (x := 0) (by decide)).mp hc (y := 2)
    exact (hh.mp h) (by decide)
  have hne {i j : Fin 3} (h : (Equiv.swap (0 : Fin 3) 1).SameCycle i j)
      (hi : i ≠ 2) : j ≠ 2 := by
    intro hj
    subst j
    by_cases hi0 : i = 0
    · subst i
      exact h02 h
    · have hi1 : i = 1 := by omega
      subst i
      exact h02 (Equiv.Perm.sameCycle_apply_left.mp h)
  have h01 : (Equiv.swap (0 : Fin 3) 1).SameCycle 0 1 :=
    ((Equiv.Perm.isCycle_iff_sameCycle (f := Equiv.swap (0 : Fin 3) 1)
      (x := 0) (by decide)).mp hc (y := 1)).mpr (by decide)
  constructor
  · intro h
    constructor
    · intro hi
      subst i
      by_contra hj
      exact hne h.symm hj rfl
    · intro hj
      subst j
      by_contra hi
      exact hne h hi rfl
  · intro h
    by_cases hi : i = 2
    · have hj : j = 2 := h.mp hi
      subst i
      subst j
      exact Equiv.Perm.SameCycle.refl _ _
    · have hj : j ≠ 2 := by
        intro hj
        exact hi (h.mpr hj)
      have hij : i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact h01
      · exact h01.symm

example :
    explicitFactorization3.1.1 = [Equiv.swap 0 1, Equiv.swap 0 2] ∧
      krewerasComplement (prefixPartition 3 1 explicitFactorization3) = factorizationFixture0_12 := by
  classical
  refine ⟨explicitFactorization3_exists.choose_spec, ?_⟩
  have hp : prefixPartition 3 1 explicitFactorization3 = factorizationFixture01_2 := by
    apply factorizationNonCrossing_ext
    intro i j
    rw [prefixPartition_eq_cyclePartition, mem_cyclePartition_part_iff]
    have hw : List.take 1 explicitFactorization3.1.1 = [Equiv.swap 0 1] := by
      generalize hF : explicitFactorization3 = f
      have hf : f.1.1 = [Equiv.swap 0 1, Equiv.swap 0 2] := by
        rw [← hF]
        exact explicitFactorization3_exists.choose_spec
      rw [hf]
      rfl
    rw [hw]
    change _ ↔ j ∈ (Finpartition.ofSetoid (Setoid.ker
      fun i : Fin 3 => if i = 2 then (1 : Fin 2) else 0)).part i
    rw [Finpartition.mem_part_ofSetoid_iff_rel]
    fin_cases i <;> fin_cases j <;>
      simp [factorizationSameCycle_swap01]
  rw [hp]
  exact krewerasComplement_fixture

example : krewerasComplement factorizationFixture01_2 = factorizationFixture0_12 := by
  exact krewerasComplement_fixture

private theorem factorizationWeight_of_card_le_two {k : ℕ}
    (hk : 1 ≤ k) (hk2 : k ≤ 2) : factorizationWeight k = 1 := by
  interval_cases k <;> simp [factorizationWeight]

private theorem factorizationBlockWeight_one_three (P : NonCrossingPartition 3)
    (hP : blockCount P = 2) : blockWeight factorizationWeight P = 1 := by
  classical
  apply Finset.prod_eq_one
  intro B hB
  apply factorizationWeight_of_card_le_two
  · exact Finset.card_pos.mpr (P.1.nonempty_of_mem_parts hB)
  · have hex : (P.1.parts.erase B).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hB]
      change P.1.parts.card - 1 > 0
      change P.1.parts.card = 2 at hP
      omega
    obtain ⟨C, hC⟩ := hex
    have hCparts : C ∈ P.1.parts := Finset.mem_of_mem_erase hC
    have hCpos : 1 ≤ C.card :=
      Finset.card_pos.mpr (P.1.nonempty_of_mem_parts hCparts)
    have hCsum : C.card ≤ ∑ D ∈ P.1.parts.erase B, D.card :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC
    have hsum := P.1.sum_card_parts
    change (∑ D ∈ P.1.parts, D.card) = 3 at hsum
    rw [← Finset.sum_erase_add _ _ hB] at hsum
    omega

private theorem prefixPartitionLaw_three_one_atom (P : NonCrossingPartition 3)
    (hP : blockCount P = 2) :
    prefixPartitionLaw 3 1 ⟨explicitFactorization3⟩ P = 1 / 3 := by
  rw [prefixPartitionLaw_apply (by omega) (by omega)]
  simp only [hP, ↓reduceIte]
  have hK : blockCount (krewerasComplement P) = 2 := by
    have hc := blockCount_krewerasComplement (n := 3) (by omega) P
    omega
  rw [factorizationBlockWeight_one_three P hP,
    factorizationBlockWeight_one_three (krewerasComplement P) hK]
  norm_num [Nat.factorial]

private theorem factorizationFixture01_2_blockCount : blockCount factorizationFixture01_2 = 2 := by
  have hc := (blackCornerDualTreeEquiv_counts (n := 3) (by omega) factorizationFixture01_2).1
  have hd : blackCornerDualTreeEquiv 3 factorizationFixture01_2 = factorizationSizedPath := by
    rw [← blackCornerPartitionOfTree_Path]
    exact blackCornerDualTreeEquiv_blackCornerPartitionOfTree factorizationSizedPath
  rw [hd] at hc
  rw [← hc]
  decide

private theorem factorizationFixture0_12_blockCount : blockCount factorizationFixture0_12 = 2 := by
  have hc := (blackCornerDualTreeEquiv_counts (n := 3) (by omega) factorizationFixture0_12).1
  have hd : blackCornerDualTreeEquiv 3 factorizationFixture0_12 = factorizationSizedForkLeft := by
    rw [← blackCornerPartitionOfTree_ForkLeft]
    exact blackCornerDualTreeEquiv_blackCornerPartitionOfTree factorizationSizedForkLeft
  rw [hd] at hc
  rw [← hc]
  decide

private theorem factorizationFixture02_1_blockCount : blockCount factorizationFixture02_1 = 2 := by
  have hc := (blackCornerDualTreeEquiv_counts (n := 3) (by omega) factorizationFixture02_1).1
  have hd : blackCornerDualTreeEquiv 3 factorizationFixture02_1 = factorizationSizedForkRight := by
    rw [← blackCornerPartitionOfTree_ForkRight]
    exact blackCornerDualTreeEquiv_blackCornerPartitionOfTree factorizationSizedForkRight
  rw [hd] at hc
  rw [← hc]
  decide

example :
    prefixPartitionLaw 3 1 ⟨explicitFactorization3⟩ factorizationFixture01_2 = 1 / 3 ∧
      prefixPartitionLaw 3 1 ⟨explicitFactorization3⟩ factorizationFixture0_12 = 1 / 3 ∧
      prefixPartitionLaw 3 1 ⟨explicitFactorization3⟩ factorizationFixture02_1 = 1 / 3 := by
  exact ⟨prefixPartitionLaw_three_one_atom _ factorizationFixture01_2_blockCount,
    prefixPartitionLaw_three_one_atom _ factorizationFixture0_12_blockCount,
    prefixPartitionLaw_three_one_atom _ factorizationFixture02_1_blockCount⟩

example :
    rootCountPMF
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) .even 2 2 factorizationUnitRootNormalizerPos3 factorizationPathCell = 1 / 3 ∧
      rootCountPMF
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) .even 2 2 factorizationUnitRootNormalizerPos3 factorizationForkLeftCell = 1 / 3 ∧
      rootCountPMF
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) .even 2 2 factorizationUnitRootNormalizerPos3 factorizationForkRightCell = 1 / 3 ∧
      rootCountPMF
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) .even 2 2 factorizationUnitRootNormalizerPos3 factorizationPathCell = 1 / 3 ∧
      rootCountPMF
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) .even 2 2 factorizationUnitRootNormalizerPos3 factorizationForkLeftCell = 1 / 3 := by
  have hw (t : CountCell .even 2 2) :
      rootTwoTypeWeight
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) t = 1 := by
    rcases LongCycleFactorizationAuxFinite.cell_two_two_cases t with rfl | rfl | rfl <;>
      norm_num [LongCycleFactorizationAuxFinite.pathCell,
        LongCycleFactorizationAuxFinite.forkLeftCell, LongCycleFactorizationAuxFinite.forkRightCell,
        LongCycleFactorizationAuxFinite.pathFour, LongCycleFactorizationAuxFinite.forkLeftFour,
        LongCycleFactorizationAuxFinite.forkRightFour, rootTwoTypeWeight, borelWeights, borelWeight]
  have hnorm : rootCountNormalizer
      (Function.update (borelWeights 1 1 1 1) .even
        (degreeShift ((borelWeights 1 1 1 1) .even)))
      (borelWeights 1 1 1 1) .even 2 2 = 3 := by
    rw [rootCountNormalizer, ← Equiv.sum_comp LongCycleFactorizationAuxFinite.cellTwoTwoEquiv.symm]
    norm_num [LongCycleFactorizationAuxFinite.cellTwoTwoEquiv,
      LongCycleFactorizationAuxFinite.pathCell, LongCycleFactorizationAuxFinite.forkLeftCell,
      LongCycleFactorizationAuxFinite.forkRightCell, LongCycleFactorizationAuxFinite.pathFour,
      LongCycleFactorizationAuxFinite.forkLeftFour, LongCycleFactorizationAuxFinite.forkRightFour,
      Fin.sum_univ_three, rootTwoTypeWeight, borelWeights, borelWeight]
  have hatom (t : CountCell .even 2 2) :
      rootCountPMF
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) .even 2 2 factorizationUnitRootNormalizerPos3 t = 1 / 3 := by
    rw [rootCountPMF_apply, hw, hnorm]
    norm_num
  have hpath :
      rootCountPMF
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) .even 2 2 factorizationUnitRootNormalizerPos3 factorizationPathCell = 1 / 3 := by
    rw [borelShiftedRootAtom 1 1 1 1 2 2 factorizationUnitRootNormalizerPos3 factorizationPathCell 0
      (by decide), hnorm]
    norm_num [factorizationPathCell, factorizationPath, LongCycleFactorizationAuxFinite.pathCell,
      LongCycleFactorizationAuxFinite.pathFour, borelWeights, borelWeight, parityDegrees]
  have hfork :
      rootCountPMF
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) .even 2 2 factorizationUnitRootNormalizerPos3 factorizationForkLeftCell = 1 / 3 := by
    rw [borelShiftedRootAtom 1 1 1 1 2 2 factorizationUnitRootNormalizerPos3 factorizationForkLeftCell 1
      (by decide), hnorm]
    norm_num [factorizationForkLeftCell, factorizationForkLeft, LongCycleFactorizationAuxFinite.forkLeftCell,
      LongCycleFactorizationAuxFinite.forkLeftFour, borelWeights, borelWeight, parityDegrees]
  exact ⟨hatom _, hatom _, hatom _, hpath, hfork⟩

example (w : ℕ → ℝ≥0) (i : ℕ) :
    degreeShift w 0 = 0 ∧ degreeShift w (i + 1) = w i := by
  exact ⟨degreeShift_zero w, degreeShift_succ w i⟩

private noncomputable def factorizationTwoBlockEquiv :
    {P : NonCrossingPartition 3 // blockCount P = 2} ≃ CountCell .even 2 2 := by
  classical
  let toCell : {P : NonCrossingPartition 3 // blockCount P = 2} →
      CountCell .even 2 2 := fun P =>
    ⟨⟨(blackCornerDualTreeEquiv 3 P.1).1, .even⟩, rfl, by
      rw [← blackVertexCount_eq_count, (blackCornerDualTreeEquiv_counts (by omega) P.1).1, P.2], by
      rw [← whiteVertexCount_eq_count, (blackCornerDualTreeEquiv_counts (by omega) P.1).2]
      have hc := blockCount_krewerasComplement (n := 3) (by omega) P.1
      omega⟩
  let ofCell : CountCell .even 2 2 →
      {P : NonCrossingPartition 3 // blockCount P = 2} := fun t =>
    ⟨(blackCornerDualTreeEquiv 3).symm ⟨t.1.tree, by
      have ht : t.1.tree.size = 4 := countCell_size t
      exact ht⟩, by
      let P := (blackCornerDualTreeEquiv 3).symm ⟨t.1.tree, by
        have ht : t.1.tree.size = 4 := countCell_size t
        exact ht⟩
      have hc := blackCornerDualTreeEquiv_counts (n := 3) (by omega) P
      simp only [P, Equiv.apply_symm_apply] at hc
      change blockCount P = 2
      rw [← hc.1, blackVertexCount_eq_count]
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [htroot]
      exact t.2.2.1⟩
  exact
    { toFun := toCell
      invFun := ofCell
      left_inv := by
        intro P
        apply Subtype.ext
        exact (blackCornerDualTreeEquiv 3).symm_apply_apply P.1
      right_inv := by
        intro t
        apply Subtype.ext
        apply TwoTypeTree.ext
        · change ((blackCornerDualTreeEquiv 3) ((blackCornerDualTreeEquiv 3).symm _)).1 = t.1.tree
          rw [Equiv.apply_symm_apply]
        · exact t.2.1.symm }

/-- At `n = 3, K = 1`, there are three partitions and three `(2,2)`
trees, with all source and unit-Borel conditional atoms equal to `1/3`. -/
theorem borel_prop_bitype_n3 :
    ∃ (hF : Nonempty (MinimalFactorization (finRotate 3)))
      (hR : 0 < rootCountNormalizer
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) .even 2 2),
      Fintype.card {P : NonCrossingPartition 3 // blockCount P = 2} = 3 ∧
      Fintype.card (CountCell .even 2 2) = 3 ∧
      (∀ P : NonCrossingPartition 3, blockCount P = 2 →
        prefixPartitionLaw 3 1 hF P = 1 / 3) ∧
      ∀ t : CountCell .even 2 2,
        rootCountPMF
          (Function.update (borelWeights 1 1 1 1) .even
            (degreeShift ((borelWeights 1 1 1 1) .even)))
          (borelWeights 1 1 1 1) .even 2 2 hR t = 1 / 3 := by
  refine ⟨⟨explicitFactorization3⟩, factorizationUnitRootNormalizerPos3, ?_,
    LongCycleFactorizationAuxFinite.card_cell_two_two, ?_, ?_⟩
  · rw [Fintype.card_congr factorizationTwoBlockEquiv,
      LongCycleFactorizationAuxFinite.card_cell_two_two]
  · intro P hP
    exact prefixPartitionLaw_three_one_atom P hP
  · intro t
    have hw : rootTwoTypeWeight
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) t = 1 := by
      rcases LongCycleFactorizationAuxFinite.cell_two_two_cases t with rfl | rfl | rfl <;>
        norm_num [LongCycleFactorizationAuxFinite.pathCell,
          LongCycleFactorizationAuxFinite.forkLeftCell, LongCycleFactorizationAuxFinite.forkRightCell,
          LongCycleFactorizationAuxFinite.pathFour, LongCycleFactorizationAuxFinite.forkLeftFour,
          LongCycleFactorizationAuxFinite.forkRightFour, rootTwoTypeWeight, borelWeights, borelWeight]
    have hnorm : rootCountNormalizer
        (Function.update (borelWeights 1 1 1 1) .even
          (degreeShift ((borelWeights 1 1 1 1) .even)))
        (borelWeights 1 1 1 1) .even 2 2 = 3 := by
      rw [rootCountNormalizer,
        ← Equiv.sum_comp LongCycleFactorizationAuxFinite.cellTwoTwoEquiv.symm]
      norm_num [LongCycleFactorizationAuxFinite.cellTwoTwoEquiv,
        LongCycleFactorizationAuxFinite.pathCell, LongCycleFactorizationAuxFinite.forkLeftCell,
        LongCycleFactorizationAuxFinite.forkRightCell, LongCycleFactorizationAuxFinite.pathFour,
        LongCycleFactorizationAuxFinite.forkLeftFour, LongCycleFactorizationAuxFinite.forkRightFour,
        Fin.sum_univ_three, rootTwoTypeWeight, borelWeights, borelWeight]
    rw [rootCountPMF_apply, hw, hnorm]
    norm_num

private theorem prefixPartitionLaw_map_blackCornerDualTreeEquiv_apply {n K : ℕ}
    (hF : Nonempty (MinimalFactorization (finRotate n))) (P : NonCrossingPartition n) :
    (prefixPartitionLaw n K hF).map (fun Q =>
        (⟨(blackCornerDualTreeEquiv n Q).1, .even⟩ : TwoTypeTree))
      (⟨(blackCornerDualTreeEquiv n P).1, .even⟩ : TwoTypeTree) =
        prefixPartitionLaw n K hF P := by
  classical
  apply LongCycleFactorizationAuxFinite.map_apply_of_injective
  intro Q R h
  apply (blackCornerDualTreeEquiv n).injective
  apply Subtype.ext
  exact congrArg TwoTypeTree.tree h

private theorem rootCountPMF_map_val_apply {rootW w : VertexType → ℕ → ℝ≥0}
    {N A : ℕ} (hR : 0 < rootCountNormalizer rootW w .even N A)
    (t : CountCell .even N A) :
    (rootCountPMF rootW w .even N A hR).map (fun s : CountCell .even N A => s.1) t.1 =
      rootCountPMF rootW w .even N A hR t := by
  classical
  exact LongCycleFactorizationAuxFinite.map_apply_of_injective Subtype.val_injective _ t

private noncomputable def fiberCellEquiv {n K : ℕ} (hKn : K < n) :
    {P : NonCrossingPartition n // blockCount P = n - K} ≃
      CountCell .even (n - K) (K + 1) := by
  classical
  let toCell : {P : NonCrossingPartition n // blockCount P = n - K} →
      CountCell .even (n - K) (K + 1) := fun P =>
    ⟨⟨(blackCornerDualTreeEquiv n P.1).1, .even⟩, rfl, by
      rw [← blackVertexCount_eq_count, (blackCornerDualTreeEquiv_counts (by omega) P.1).1, P.2], by
      rw [← whiteVertexCount_eq_count, (blackCornerDualTreeEquiv_counts (by omega) P.1).2]
      have hc := blockCount_krewerasComplement (n := n) (by omega) P.1
      omega⟩
  let ofCell : CountCell .even (n - K) (K + 1) →
      {P : NonCrossingPartition n // blockCount P = n - K} := fun t =>
    ⟨(blackCornerDualTreeEquiv n).symm ⟨t.1.tree, by
      have ht : t.1.tree.size = (n - K) + (K + 1) := by
        simpa only [size] using countCell_size t
      omega⟩, by
      let P := (blackCornerDualTreeEquiv n).symm ⟨t.1.tree, by
        have ht : t.1.tree.size = (n - K) + (K + 1) := by
          simpa only [size] using countCell_size t
        omega⟩
      have hc := blackCornerDualTreeEquiv_counts (n := n) (by omega) P
      simp only [P, Equiv.apply_symm_apply] at hc
      change blockCount P = n - K
      rw [← hc.1, blackVertexCount_eq_count]
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [htroot]
      exact t.2.2.1⟩
  exact
    { toFun := toCell
      invFun := ofCell
      left_inv := by
        intro P
        apply Subtype.ext
        exact (blackCornerDualTreeEquiv n).symm_apply_apply P.1
      right_inv := by
        intro t
        apply Subtype.ext
        apply TwoTypeTree.ext
        · change ((blackCornerDualTreeEquiv n) ((blackCornerDualTreeEquiv n).symm _)).1 = t.1.tree
          rw [Equiv.apply_symm_apply]
        · exact t.2.1.symm }

private theorem borelWeight_prod (a b : ℝ≥0) (l : List ℕ) :
    (l.map (borelWeight a b)).prod =
      a ^ l.length * b ^ l.sum * (l.map fun i => factorizationWeight (i + 1)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih,
        borelWeight_factorizationWeight]
      ring

/-- Evaluation of the finite bitype law at a tree in the prescribed count cell. -/
theorem borel_prop_bitype_apply {aBullet bBullet aCirc bCirc : ℝ≥0}
    (haBullet : 0 < aBullet) (hbBullet : 0 < bBullet)
    (haCirc : 0 < aCirc) (hbCirc : 0 < bCirc) {n K : ℕ}
    (hK : 1 ≤ K) (hKn : K < n)
    (hF : Nonempty (MinimalFactorization (finRotate n)))
    (t : CountCell .even (n - K) (K + 1)) :
    rootCountPMF
      (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
        (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
      (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1)
      (borelRootCountNormalizer_pos haBullet hbBullet haCirc hbCirc hKn) t =
    prefixPartitionLaw n K hF ((blackCornerDualTreeEquiv n).symm ⟨t.1.tree, by
      have ht : t.1.tree.size = (n - K) + (K + 1) := countCell_size t
      omega⟩) := by
  classical
  let c : ℝ≥0 := aBullet ^ (n - K) * bBullet ^ K *
    aCirc ^ (K + 1) * bCirc ^ (n - K - 1)
  let C : ℝ≥0 := ((Nat.factorial K : ℝ≥0) * (Nat.factorial (n - K - 1) : ℝ≥0)) /
    (n : ℝ≥0) ^ (n - 2)
  let d : ℝ≥0 := c / C
  have hC : 0 < C := by
    have hn : (0 : ℝ≥0) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [C]
    positivity
  have hCd : d * C = c := by
    dsimp [d]
    exact div_mul_cancel₀ c hC.ne'
  have hfactor (t : CountCell .even (n - K) (K + 1)) :
      (rootTwoTypeWeight
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) t.1 : ℝ≥0∞) =
        (d : ℝ≥0∞) * prefixPartitionLaw n K hF ((blackCornerDualTreeEquiv n).symm
          ⟨t.1.tree, by
            have ht : t.1.tree.size = (n - K) + (K + 1) := by
              simpa only [size] using countCell_size t
            omega⟩) := by
    let s : {u : PlaneTree // u.size = n + 1} := ⟨t.1.tree, by
      have ht : t.1.tree.size = (n - K) + (K + 1) := by
        simpa only [size] using countCell_size t
      omega⟩
    let P := (blackCornerDualTreeEquiv n).symm s
    have hd : blackCornerDualTreeEquiv n P = s := (blackCornerDualTreeEquiv n).apply_symm_apply s
    have hroot : 0 < s.1.rootDegree := by
      rw [← hd, blackCornerDualTreeEquiv_rootDegree (by omega) P]
      exact Finset.card_pos.mpr (P.1.nonempty_of_mem_parts
        (P.1.part_mem.mpr (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))))
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hroot.ne'
    let B := (parityDegrees t.1.tree).1.tail
    let W := (parityDegrees t.1.tree).2
    have hhead := parityDegrees_fst_eq_cons t.1.tree
    have hBN : (parityDegrees t.1.tree).1.length = n - K := by
      rw [← count_mk_even_even]
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [htroot]
      exact t.2.2.1
    have hWK : W.length = K + 1 := by
      rw [← count_mk_even_odd]
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [htroot]
      exact t.2.2.2
    have hBlen : B.length + 1 = n - K := by
      rw [hhead, List.length_cons] at hBN
      simpa only [B] using hBN
    have hBsum : i + B.sum = K := by
      have hs : t.1.tree.rootDegree + B.sum = W.length := by
        have hh := congrArg List.sum hhead
        simp only [List.sum_cons] at hh
        rw [(parityDegrees_sums t.1.tree).1] at hh
        exact hh.symm
      rw [show t.1.tree.rootDegree = i + 1 from hi, hWK] at hs
      omega
    have hWsum : W.sum + 1 = n - K := by
      exact (parityDegrees_sums t.1.tree).2.trans hBN
    have hb := LongCycleFactorizationFixtures.blockWeight_blackDegrees (by omega) P factorizationWeight
    have hw := LongCycleFactorizationFixtures.blockWeight_whiteDegrees P factorizationWeight
    rw [hd] at hb hw
    change blockWeight factorizationWeight P = factorizationWeight t.1.tree.rootDegree *
      (B.map fun j => factorizationWeight (j + 1)).prod at hb
    change blockWeight factorizationWeight (krewerasComplement P) =
      (W.map fun j => factorizationWeight (j + 1)).prod at hw
    have hweight : rootTwoTypeWeight
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) t.1 =
        d * (C * blockWeight factorizationWeight P *
          blockWeight factorizationWeight (krewerasComplement P)) := by
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [← htroot, rootTwoTypeWeight_mk_even, Function.update_self]
      change s.1.rootDegree = i + 1 at hi
      rw [hi, degreeShift_succ]
      simp only [borelWeights]
      rw [borelWeight_factorizationWeight]
      change aBullet * bBullet ^ i * factorizationWeight (i + 1) *
        ((B.map (borelWeight aBullet bBullet)).prod *
          (W.map (borelWeight aCirc bCirc)).prod) = _
      rw [borelWeight_prod, borelWeight_prod, hb, hw]
      change s.1.rootDegree = i + 1 at hi
      rw [hi]
      have ha : aBullet * aBullet ^ B.length = aBullet ^ (n - K) := by
        calc
          _ = aBullet ^ (B.length + 1) := by rw [pow_succ]; ac_rfl
          _ = _ := by rw [hBlen]
      have hp : bBullet ^ i * bBullet ^ B.sum = bBullet ^ K := by
        calc
          _ = bBullet ^ (i + B.sum) := (pow_add _ _ _).symm
          _ = bBullet ^ K := by rw [hBsum]
      have hq : bCirc ^ W.sum = bCirc ^ (n - K - 1) := by
        exact congrArg (fun k => bCirc ^ k) (by omega)
      calc
        _ = (aBullet * aBullet ^ B.length) * (bBullet ^ i * bBullet ^ B.sum) *
            (aCirc ^ W.length * bCirc ^ W.sum) * (factorizationWeight (i + 1) *
              (B.map fun j => factorizationWeight (j + 1)).prod *
              (W.map fun j => factorizationWeight (j + 1)).prod) := by ring
        _ = c * (factorizationWeight (i + 1) *
              (B.map fun j => factorizationWeight (j + 1)).prod *
              (W.map fun j => factorizationWeight (j + 1)).prod) := by
          rw [ha, hp, hWK, hq]
          dsimp [c]
          ring
        _ = d * (C * (factorizationWeight (i + 1) *
              (B.map fun j => factorizationWeight (j + 1)).prod) *
              (W.map fun j => factorizationWeight (j + 1)).prod) := by
          rw [← hCd]
          ring
    have hP : blockCount P = n - K := by
      have hc := (blackCornerDualTreeEquiv_counts (n := n) (by omega) P).1
      rw [hd, blackVertexCount_eq_count] at hc
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [htroot] at hc
      exact hc.symm.trans t.2.2.1
    have hprefix : prefixPartitionLaw n K hF P =
        (((C * blockWeight factorizationWeight P *
          blockWeight factorizationWeight (krewerasComplement P) : ℝ≥0) : ℝ≥0∞)) := by
      rw [prefixPartitionLaw_apply hK hKn]
      simp only [hP, ↓reduceIte, C]
    have hweightENN : (rootTwoTypeWeight
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) t.1 : ℝ≥0∞) =
        (d : ℝ≥0∞) * prefixPartitionLaw n K hF P := by
      calc
        _ = ((d * (C * blockWeight factorizationWeight P *
            blockWeight factorizationWeight (krewerasComplement P)) : ℝ≥0) : ℝ≥0∞) :=
          congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hweight
        _ = (d : ℝ≥0∞) * ((C * blockWeight factorizationWeight P *
            blockWeight factorizationWeight (krewerasComplement P) : ℝ≥0) : ℝ≥0∞) := by
          simp only [ENNReal.coe_mul]
        _ = (d : ℝ≥0∞) * prefixPartitionLaw n K hF P := by rw [← hprefix]
    exact hweightENN
  let e := fiberCellEquiv hKn
  have hsum : ∑ P : {P : NonCrossingPartition n // blockCount P = n - K},
      prefixPartitionLaw n K hF P.1 = 1 := by
    have hz : ∑ P : {P : NonCrossingPartition n // ¬ blockCount P = n - K},
        prefixPartitionLaw n K hF P.1 = 0 := by
      apply Finset.sum_eq_zero
      intro P hP
      rw [prefixPartitionLaw_apply hK hKn]
      simp only [P.2, ↓reduceIte]
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun P : NonCrossingPartition n => blockCount P = n - K)
      (prefixPartitionLaw n K hF)
    rw [hz, add_zero] at hsplit
    rw [hsplit]
    simpa only [tsum_fintype] using (PMF.tsum_coe (prefixPartitionLaw n K hF))
  have hnorm : (rootCountNormalizer
      (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
        (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
      (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1) : ℝ≥0∞) =
      (d : ℝ≥0∞) := by
    change ((∑ u : CountCell .even (n - K) (K + 1), rootTwoTypeWeight
      (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
        (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
      (borelWeights aBullet bBullet aCirc bCirc) u.1 : ℝ≥0) : ℝ≥0∞) = (d : ℝ≥0∞)
    rw [ENNReal.ofNNReal_finsetSum]
    let V : CountCell .even (n - K) (K + 1) → ℝ≥0∞ := fun u =>
      (rootTwoTypeWeight
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) u.1 : ℝ≥0∞)
    change (∑ u : CountCell .even (n - K) (K + 1), V u) = (d : ℝ≥0∞)
    calc
      (∑ t : CountCell .even (n - K) (K + 1), V t) =
          ∑ Q : {Q : NonCrossingPartition n // blockCount Q = n - K}, V (e Q) :=
        (Equiv.sum_comp e V).symm
      _ = ∑ Q : {Q : NonCrossingPartition n // blockCount Q = n - K},
          (d : ℝ≥0∞) * prefixPartitionLaw n K hF Q.1 := by
        apply Finset.sum_congr rfl
        intro Q hQ
        have hh := hfactor (e Q)
        convert hh using 1
        apply congrArg ((d : ℝ≥0∞) * ·)
        apply congrArg (prefixPartitionLaw n K hF)
        apply Subtype.ext
        exact congrArg Subtype.val ((blackCornerDualTreeEquiv n).symm_apply_apply Q.1).symm
      _ = (d : ℝ≥0∞) * ∑ Q : {Q : NonCrossingPartition n // blockCount Q = n - K},
          prefixPartitionLaw n K hF Q.1 := by rw [Finset.mul_sum]
      _ = (d : ℝ≥0∞) := by rw [hsum, mul_one]
  rw [rootCountPMF_apply, hnorm, hfactor]
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (div_pos (by dsimp [c]; positivity) hC).ne'
  have hdt : (d : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  simpa using (ENNReal.mul_div_mul_left
    (prefixPartitionLaw n K hF ((blackCornerDualTreeEquiv n).symm
      ⟨t.1.tree, by
        have ht : t.1.tree.size = (n - K) + (K + 1) := by
          simpa only [size] using countCell_size t
        omega⟩)) 1 hd0 hdt)

/-- [FerayKortchemski2018, Proposition 2.5]: the dual-tree pushforward equals the
shifted-root Borel law, conditioned on `n-K` black and `K+1` white vertices. Mapping the cell
law by `Subtype.val` avoids a junk value for partitions outside the prescribed fibre. -/
theorem borel_prop_bitype {aBullet bBullet aCirc bCirc : ℝ≥0}
    (haBullet : 0 < aBullet) (hbBullet : 0 < bBullet)
    (haCirc : 0 < aCirc) (hbCirc : 0 < bCirc) {n K : ℕ}
    (hK : 1 ≤ K) (hKn : K < n)
    (hF : Nonempty (MinimalFactorization (finRotate n))) :
    (prefixPartitionLaw n K hF).map (fun P =>
        (⟨(blackCornerDualTreeEquiv n P).1, .even⟩ : TwoTypeTree)) =
      (rootCountPMF
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1)
        (borelRootCountNormalizer_pos haBullet hbBullet haCirc hbCirc hKn)).map
          (fun t : CountCell .even (n - K) (K + 1) => t.1) := by
  classical
  apply PMF.ext
  intro u
  by_cases hu : ∃ t : CountCell .even (n - K) (K + 1), t.1 = u
  · obtain ⟨t, rfl⟩ := hu
    let s : {t : PlaneTree // t.size = n + 1} :=
      ⟨t.1.tree, by
        have ht : t.1.tree.size = (n - K) + (K + 1) := by
          simpa only [size] using countCell_size t
        omega⟩
    let P := (blackCornerDualTreeEquiv n).symm s
    have hs : blackCornerDualTreeEquiv n P = s := (blackCornerDualTreeEquiv n).apply_symm_apply s
    have hPt : (⟨(blackCornerDualTreeEquiv n P).1, .even⟩ : TwoTypeTree) = t.1 := by
      apply TwoTypeTree.ext
      · rw [hs]
      · exact t.2.1.symm
    rw [← hPt, prefixPartitionLaw_map_blackCornerDualTreeEquiv_apply]
    rw [hPt, rootCountPMF_map_val_apply]
    exact (borel_prop_bitype_apply haBullet hbBullet haCirc hbCirc hK hKn hF t).symm
  · have hz : (rootCountPMF
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1)
        (borelRootCountNormalizer_pos haBullet hbBullet haCirc hbCirc hKn)).map
          (fun t : CountCell .even (n - K) (K + 1) => t.1) u = 0 := by
      rw [PMF.map_apply]
      apply ENNReal.tsum_eq_zero.mpr
      intro t
      have h : u ≠ t.1 := by
        intro h
        exact hu ⟨t, h.symm⟩
      simp [h]
    rw [hz, PMF.map_apply]
    apply ENNReal.tsum_eq_zero.mpr
    intro P
    by_cases h : u = (⟨(blackCornerDualTreeEquiv n P).1, .even⟩ : TwoTypeTree)
    · rw [ite_eq_left h]
      have hcount : blockCount P ≠ n - K := by
        intro hc
        apply hu
        have hcomp := blockCount_krewerasComplement (n := n) (by omega) P
        have hb := (blackCornerDualTreeEquiv_counts (n := n) (by omega) P).1
        have hw := (blackCornerDualTreeEquiv_counts (n := n) (by omega) P).2
        let t : CountCell .even (n - K) (K + 1) :=
          ⟨⟨(blackCornerDualTreeEquiv n P).1, .even⟩, rfl, by
            rw [← blackVertexCount_eq_count, hb, hc], by
            rw [← whiteVertexCount_eq_count, hw]
            omega⟩
        exact ⟨t, h.symm⟩
      rw [prefixPartitionLaw_apply hK hKn]
      simp [hcount]
    · simp [h]

example :
    (prefixPartitionLaw 3 1 ⟨explicitFactorization3⟩).map (fun P =>
        (⟨(blackCornerDualTreeEquiv 3 P).1, .even⟩ : TwoTypeTree)) =
      (rootCountPMF
        (Function.update (borelWeights 2 3 5 7) .even
          (degreeShift ((borelWeights 2 3 5 7) .even)))
        (borelWeights 2 3 5 7) .even 2 2
        (borelRootCountNormalizer_pos (n := 3) (K := 1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))).map
            (fun t : CountCell .even 2 2 => t.1) := by
  exact borel_prop_bitype (n := 3) (K := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide) ⟨explicitFactorization3⟩

end BGW.Multitype.TwoType.LongCycleFactorization
