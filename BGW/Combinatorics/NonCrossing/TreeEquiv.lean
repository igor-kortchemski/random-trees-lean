/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Sibling
public import BGW.Combinatorics.NonCrossing.Word
public import BGW.Tree.Excursion
public import BGW.Tree.Decode

/-!
# The equivalence between non-crossing partitions and plane trees

The sibling construction associates a non-crossing partition to every plane tree. Decoding the
block-minimum word as a Łukasiewicz excursion gives the inverse construction.
-/

@[expose] public section

namespace BGW.Combinatorics.NonCrossingPartition

/-- Mapped natural-number increments have the expected integer sum. -/
private theorem sum_map_natCast_sub_one (ds : List ℕ) :
    (ds.map (fun (d : ℕ) => (d : ℤ) - 1)).sum = (ds.sum : ℤ) - (ds.length : ℤ) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, ih]
    omega

/-- The centered block-minimum word is a tree excursion. -/
private theorem isTreeExcursion_blockWord {n : ℕ} (P : NonCrossingPartition n) :
    IsTreeExcursion ((blockWord P.1).map (fun d : ℕ => (d : ℤ) - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
    omega
  · rw [sum_map_natCast_sub_one, length_blockWord, sum_blockWord]
    omega
  · intro i hi
    rw [← List.map_take, sum_map_natCast_sub_one]
    have hi' : i < (blockWord P.1).length := by simpa using hi
    have htake : ((blockWord P.1).take i).length = i := by
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi')]
    rw [htake]
    have hp := le_sum_take_blockWord P.1 (show i ≤ n by
      rw [length_blockWord] at hi'
      omega)
    omega

/-- A tree with exactly one vertex is the leaf. -/
private theorem eq_leaf_of_size_eq_one {t : PlaneTree} (ht : t.size = 1) : t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
      simpa only [List.length_map] using
        List.length_le_sum_of_one_le (ts.map PlaneTree.size) (by
          intro m hm
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
          exact PlaneTree.size_pos s)
    have hnil : ts = [] := List.length_eq_zero_iff.mp (by omega)
    simp [PlaneTree.leaf, hnil]

/-- The non-crossing partition of `Fin n` given by the siblings of a plane tree with `n + 1`
vertices (the paper's `P∘`). -/
noncomputable def ofPlaneTree {n : ℕ} (t : {t : PlaneTree // t.size = n + 1}) :
    NonCrossingPartition n :=
  ⟨siblingPartition t.1 n, isNonCrossing_siblingPartition t.1 t.2⟩

/-- **Main result (i).** The sibling partition is a bijection from plane trees with `n + 1`
vertices onto non-crossing partitions of `Fin n` ([KortchemskiMarzouk2015NonCrossing] l.
    794–806). -/
theorem bijective_ofPlaneTree (n : ℕ) : Function.Bijective (ofPlaneTree (n := n)) := by
  constructor
  · intro s t h
    apply Subtype.ext
    apply PlaneTree.degrees_injective
    rw [← blockWord_siblingPartition s.1 s.2, ← blockWord_siblingPartition t.1 t.2]
    have h' := congrArg (fun u : NonCrossingPartition n => u.1) h
    exact congrArg blockWord h'
  · intro P
    let xs := (blockWord P.1).map (fun d : ℕ => (d : ℤ) - 1)
    have hx : IsTreeExcursion xs := isTreeExcursion_blockWord P
    obtain ⟨t, ht⟩ := PlaneTree.exists_ofIncrements?_eq_some xs hx
    have hcode := PlaneTree.ofIncrements?_eq_some_iff.mp ht
    change t.degrees.map (fun d : ℕ => (d : ℤ) - 1) = xs at hcode
    have hf : Function.Injective (fun d : ℕ => (d : ℤ) - 1) := by
      intro a b hab
      have hab' : (a : ℤ) = (b : ℤ) := sub_left_inj.mp hab
      exact_mod_cast hab'
    have hdeg : t.degrees = blockWord P.1 := by
      apply List.map_injective_iff.mpr hf
      simpa only [xs] using hcode
    have hsize : t.size = n + 1 := by
      rw [← PlaneTree.length_degrees t, hdeg, length_blockWord]
    refine ⟨⟨t, hsize⟩, ?_⟩
    apply blockWord_injective
    change blockWord (siblingPartition t n) = blockWord P.1
    rw [blockWord_siblingPartition t hsize, hdeg]

/-- The tree of a non-crossing partition: the inverse of `ofPlaneTree`. -/
noncomputable def equivPlaneTree (n : ℕ) : NonCrossingPartition n ≃ {t : PlaneTree // t.size = n + 1} :=
  (Equiv.ofBijective _ (bijective_ofPlaneTree n)).symm

@[simp] theorem ofPlaneTree_equivPlaneTree {n : ℕ} (P : NonCrossingPartition n) :
    ofPlaneTree (equivPlaneTree n P) = P := by
  exact Equiv.ofBijective_apply_symm_apply _ _ P

@[simp] theorem equivPlaneTree_ofPlaneTree {n : ℕ} (t : {t : PlaneTree // t.size = n + 1}) :
    equivPlaneTree n (ofPlaneTree t) = t := by
  exact Equiv.ofBijective_symm_apply_apply _ _ t

/-- **Main result (i), characterization.** The outdegree sequence of the tree of `P` is the
block-minimum word of `P`. -/
theorem degrees_equivPlaneTree {n : ℕ} (P : NonCrossingPartition n) :
    (equivPlaneTree n P).1.degrees = blockWord P.1 := by
  rw [← blockWord_siblingPartition (equivPlaneTree n P).1 (equivPlaneTree n P).2]
  change blockWord (ofPlaneTree (equivPlaneTree n P)).1 = blockWord P.1
  rw [ofPlaneTree_equivPlaneTree]

/-- The empty partition corresponds to the one-vertex tree. -/
theorem equivPlaneTree_zero (P : NonCrossingPartition 0) : (equivPlaneTree 0 P).1 = PlaneTree.leaf := by
  exact eq_leaf_of_size_eq_one (equivPlaneTree 0 P).2

end BGW.Combinatorics.NonCrossingPartition
