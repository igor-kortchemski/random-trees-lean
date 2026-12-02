/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Weight
public import BGW.Combinatorics.NonCrossing.GeodesicKreweras
import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxContour
import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxInverse
import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPerm
import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPrefix
public import BGW.Probability.WeightedFinite
public import BGW.Tree.ContourVertices
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Vector
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.List
/-!
# Minimal factorizations and [FerayKortchemski2018] dual trees
This module develops cycle partitions, minimal transposition factorizations, Kreweras
complementation, the prefix-partition law, and the black-corner dual-tree equivalence.
Black labels follow retained even-depth corners in contour order. The initial root visit is
dropped, so the final retained corner of a tree with an edge is its final root visit.
-/
@[expose] public section
open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators ENNReal NNReal
namespace BGW.Combinatorics.NonCrossing
open LongCycleFactorizationAuxPerm LongCycleFactorizationAuxContour LongCycleFactorizationAuxInverse
open LongCycleFactorizationAuxPrefix
noncomputable section
open scoped BGW.Combinatorics.NonCrossing
/-- Pushforward of the uniform minimal-factorization law to the `K`-prefix cycle partition. -/
noncomputable def prefixPartitionLaw (n K : ℕ)
    (h : Nonempty (MinimalFactorization (finRotate n))) : PMF (NonCrossingPartition n) := by
  classical
  letI : Nonempty (MinimalFactorization (finRotate n)) := h
  exact (BGW.Probability.weightedFinitePMFNNReal
    (fun _ : MinimalFactorization (finRotate n) => 1)
    (by simpa using
      (Fintype.card_pos : 0 < Fintype.card (MinimalFactorization (finRotate n))))).map
        (prefixPartition n K)
/-- [FerayKortchemski2018, Proposition 1.1]: the exact prefix-partition atom, and zero outside
the `n - K` block-count fibre. -/
theorem prefixPartitionLaw_apply {n K : ℕ} (hK : 1 ≤ K) (hKn : K < n)
    (h : Nonempty (MinimalFactorization (finRotate n))) (P : NonCrossingPartition n) :
    prefixPartitionLaw n K h P =
      if blockCount P = n - K then
        (((((Nat.factorial K : ℝ≥0) * (Nat.factorial (n - K - 1) : ℝ≥0)) /
          (n : ℝ≥0) ^ (n - 2)) * blockWeight factorizationWeight P *
          blockWeight factorizationWeight (krewerasComplement P) : ℝ≥0) : ℝ≥0∞)
      else 0 := by
  classical
  rw [prefixPartitionLaw, uniformMap_apply (prefixPartition n K)]
  by_cases hP : blockCount P = n - K
  · have hPle : blockCount P ≤ n := by
      change P.1.parts.card ≤ n
      simpa using P.1.card_parts_le_card
    have hK' : K = n - blockCount P := by omega
    have hnP : n - P.1.parts.card = K := by
      change n - blockCount P = K
      omega
    have hnComp : n - (krewerasComplement P).1.parts.card = n - K - 1 := by
      have hb := blockCount_krewerasComplement (by omega) P
      change P.1.parts.card + (krewerasComplement P).1.parts.card = n + 1 at hb
      omega
    have hfiberNN :
        (Fintype.card {f : MinimalFactorization (finRotate n) //
          prefixPartition n K f = P} : ℝ≥0) =
          (Nat.factorial K : ℝ≥0) * (Nat.factorial (n - K - 1) : ℝ≥0) *
            blockWeight factorizationWeight P *
              blockWeight factorizationWeight (krewerasComplement P) := by
      rw [card_prefixFactorizationFiber (by omega) P hK', Nat.cast_mul,
        card_minimalFactorization (increasingCyclePerm P.1),
        card_minimalFactorization_finRotate_mul_symm (increasingCyclePerm P.1),
        card_minimalFactorization (krewerasPerm (increasingCyclePerm P.1))]
      simp only [← increasingCyclePerm_krewerasComplement P,
        cyclePartition_increasingCyclePerm]
      rw [hnP, hnComp]
      simp only [blockWeight]
      ring
    have hfiberENN :
        (Fintype.card {f : MinimalFactorization (finRotate n) //
          prefixPartition n K f = P} : ℝ≥0∞) =
          (((Nat.factorial K : ℝ≥0) * (Nat.factorial (n - K - 1) : ℝ≥0) *
            blockWeight factorizationWeight P *
              blockWeight factorizationWeight (krewerasComplement P) : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast hfiberNN
    have hden : (Fintype.card (MinimalFactorization (finRotate n)) : ℝ≥0∞) =
        (((n : ℝ≥0) ^ (n - 2) : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast (card_longCycleFactorization (n := n))
    have hnpos : 0 < (n : ℝ≥0) := by
      exact_mod_cast (show 0 < n by omega)
    simp only [hP, ↓reduceIte]
    rw [hfiberENN, hden, ← ENNReal.coe_div (pow_ne_zero (n - 2) hnpos.ne')]
    apply congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
    ring
  · have hcard : Fintype.card {f : MinimalFactorization (finRotate n) //
        prefixPartition n K f = P} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun z => hP (z.2 ▸ blockCount_prefixPartition_of_lt hKn z.1)⟩
    simp only [hP, ↓reduceIte]
    rw [hcard]
    simp
/-- Black corners in contour order. For a tree with an edge, dropping the initial visit makes
the final root visit the last retained corner. -/
def contourBlackCorners (t : PlaneTree) : List (List ℕ) :=
  t.vertexContour.tail.filter fun u => decide (u.length % 2 = 0)
/-- White corners in the same contour convention. -/
def contourWhiteCorners (t : PlaneTree) : List (List ℕ) :=
  t.vertexContour.tail.filter fun u => decide (u.length % 2 = 1)
private theorem length_vertexContour_black_full (t : PlaneTree) :
    (t.vertexContour.filter fun u => decide (u.length % 2 = 0)).length =
      (contourBlackCorners t).length + 1 := by
  have hne := PlaneTree.vertexContour_ne_nil t
  have hhead := PlaneTree.head?_vertexContour t
  cases h : t.vertexContour with
  | nil => exact (hne h).elim
  | cons u l =>
    simp only [h, List.head?_cons, Option.some.injEq] at hhead
    subst u
    simp [contourBlackCorners, h]

private theorem length_vertexContour_white_full (t : PlaneTree) :
    (t.vertexContour.filter fun u => decide (u.length % 2 = 1)).length =
      (contourWhiteCorners t).length := by
  have hne := PlaneTree.vertexContour_ne_nil t
  have hhead := PlaneTree.head?_vertexContour t
  cases h : t.vertexContour with
  | nil => exact (hne h).elim
  | cons u l =>
    simp only [h, List.head?_cons, Option.some.injEq] at hhead
    subst u
    simp [contourWhiteCorners, h]

private theorem length_contourCorners_pair (t : PlaneTree) :
    (contourBlackCorners t).length + 1 = t.size ∧
      (contourWhiteCorners t).length + 1 = t.size := by
  induction t with
  | node ts ih =>
    have hb := length_parityFilteredContourBlocks (ts.map PlaneTree.vertexContour) 0 (by decide) id
    have hw := length_parityFilteredContourBlocks (ts.map PlaneTree.vertexContour) 1 (by decide) id
    rw [ite_eq_right (by decide)] at hw
    have hb' : (contourBlackCorners (.node ts)).length =
        (ts.map fun s => (contourWhiteCorners s).length).sum + ts.length := by
      rw [contourBlackCorners, PlaneTree.vertexContour_node]
      simpa only [List.tail_cons, id_eq, Nat.zero_add, Nat.one_mod, ↓reduceIte,
        mapIdx_vertexContour, Function.comp_def, List.map_map, List.length_map,
        length_vertexContour_white_full]
        using hb
    have hw' : (contourWhiteCorners (.node ts)).length =
        (ts.map fun s => (contourBlackCorners s).length + 1).sum := by
      rw [contourWhiteCorners, PlaneTree.vertexContour_node]
      simpa only [List.tail_cons, id_eq, Nat.add_mod, Nat.one_mod, Nat.mod_self,
        Nat.zero_add, ↓reduceIte, mapIdx_vertexContour, Function.comp_def, List.map_map,
        List.length_map, add_zero, length_vertexContour_black_full] using hw
    rw [hb', hw']
    constructor
    · rw [sum_map_add_length]
      have hm : (ts.map fun s => (contourWhiteCorners s).length + 1) = ts.map PlaneTree.size := by
        apply List.map_congr_left
        intro s hs
        exact (ih s hs).2
      rw [hm, PlaneTree.size_node]
      omega
    · have hm : (ts.map fun s => (contourBlackCorners s).length + 1) = ts.map PlaneTree.size := by
        apply List.map_congr_left
        intro s hs
        exact (ih s hs).1
      rw [hm, PlaneTree.size_node]
      omega

/-- A sized tree has exactly `n` black corners when it has `n + 1` vertices. -/
theorem length_contourBlackCorners {n : ℕ} (t : {t : PlaneTree // t.size = n + 1}) :
    (contourBlackCorners t.1).length = n := by
  have h := (length_contourCorners_pair t.1).1
  omega

/-- A sized tree has exactly `n` white corners when it has `n + 1` vertices. -/
theorem length_contourWhiteCorners {n : ℕ} (t : {t : PlaneTree // t.size = n + 1}) :
    (contourWhiteCorners t.1).length = n := by
  have h := (length_contourCorners_pair t.1).2
  omega

private theorem count_root_parityFilteredContourBlocks (cs : List (List (List ℕ)))
    (f : ℕ → ℕ) :
    (((cs.mapIdx fun i c => c.map (List.cons (f i)) ++ [[]]).flatten).filter
      fun u => decide (u.length % 2 = 0)).count [] = cs.length := by
  induction cs generalizing f with
  | nil => simp
  | cons c cs ih =>
    simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append,
      List.count_append, List.length_cons]
    have hroot (l : List (List ℕ)) :
        (l.filter fun u => decide (u.length % 2 = 0)).count [] = l.count [] :=
      List.count_filter (by decide)
    rw [hroot, hroot, hroot]
    have hrest :
        List.count [] (List.mapIdx
          (fun i c => c.map (List.cons (f (i + 1))) ++ [[]]) cs).flatten = cs.length := by
      rw [← hroot]
      exact ih fun i => f (i + 1)
    rw [hrest]
    have hzero : List.count [] (c.map (List.cons (f 0))) = 0 :=
      List.count_eq_zero_of_not_mem (by simp)
    rw [hzero]
    simp [Nat.add_comm]

private theorem count_root_contourBlackCorners (t : PlaneTree) :
    (contourBlackCorners t).count [] = t.rootDegree := by
  cases t with
  | node ts =>
    simpa only [contourBlackCorners, PlaneTree.vertexContour_node, List.tail_cons,
      mapIdx_vertexContour, id_eq, PlaneTree.rootDegree_node,
      List.length_map] using
      count_root_parityFilteredContourBlocks (ts.map PlaneTree.vertexContour) id

/-- The black vertex address carrying a zero-based [FerayKortchemski2018] label. -/
def contourBlackCorner {n : ℕ} (t : {t : PlaneTree // t.size = n + 1}) (i : Fin n) : List ℕ :=
  (contourBlackCorners t.1).get (Fin.cast (length_contourBlackCorners t).symm i)

/-- The white vertex address carrying a zero-based complementary [FerayKortchemski2018] label. Left
    rotation makes
this the white corner immediately following the black corner with the same label. -/
def contourWhiteCorner {n : ℕ} (t : {t : PlaneTree // t.size = n + 1}) (i : Fin n) : List ℕ :=
  ((contourWhiteCorners t.1).rotate 1).get
    (Fin.cast (by simpa using (length_contourWhiteCorners t).symm) i)

private theorem getLast?_filter_even_root (l : List (List ℕ))
    (h : l.getLast? = some []) :
    (l.filter fun u => decide (u.length % 2 = 0)).getLast? = some [] := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l a =>
    simp at h
    subst a
    simp

private theorem getLast?_contourBlackCorners {n : ℕ} (hn : 1 ≤ n)
    (t : {t : PlaneTree // t.size = n + 1}) :
    (contourBlackCorners t.1).getLast? = some [] := by
  apply getLast?_filter_even_root
  rw [List.getLast?_tail, PlaneTree.getLast?_vertexContour]
  have hlen : t.1.vertexContour.length ≠ 1 := by
    rw [PlaneTree.length_vertexContour, t.2]
    omega
  rw [ite_eq_right hlen]

private theorem contourBlackCorner_last {n : ℕ} (hn : 1 ≤ n)
    (t : {t : PlaneTree // t.size = n + 1}) :
    contourBlackCorner t ⟨n - 1, by omega⟩ = [] := by
  have hne : contourBlackCorners t.1 ≠ [] := by
    intro h
    have hlen := length_contourBlackCorners t
    rw [h] at hlen
    simp at hlen
    omega
  have h := getLast?_contourBlackCorners hn t
  rw [List.getLast?_eq_getLast_of_ne_nil hne] at h
  have h' := Option.some.inj h
  change (contourBlackCorners t.1)[n - 1]'(by
    simp only [length_contourBlackCorners t]
    omega) = []
  simpa only [List.getLast_eq_getElem, length_contourBlackCorners t,
    Nat.add_sub_cancel] using h'

/-- The raw partition recovered by grouping equal black-corner vertex addresses. -/
private noncomputable def blackCornerFinpartitionOfTree {n : ℕ}
    (t : {t : PlaneTree // t.size = n + 1}) : Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker (contourBlackCorner t))

/-- The black-corner inverse produces a noncrossing partition. -/
private theorem isNonCrossing_blackCornerFinpartitionOfTree {n : ℕ}
    (t : {t : PlaneTree // t.size = n + 1}) : IsNonCrossing (blackCornerFinpartitionOfTree t) := by
  classical
  intro B hB C hC a b c d hab hbc hcd ha hc hb hd
  have hBa := (blackCornerFinpartitionOfTree t).part_eq_of_mem hB ha
  have hCb := (blackCornerFinpartitionOfTree t).part_eq_of_mem hC hb
  have hac : contourBlackCorner t a = contourBlackCorner t c := by
    have hm : c ∈ (blackCornerFinpartitionOfTree t).part a := hBa ▸ hc
    change c ∈ (Finpartition.ofSetoid (Setoid.ker (contourBlackCorner t))).part a at hm
    exact Finpartition.mem_part_ofSetoid_iff_rel.mp hm
  have hbd : contourBlackCorner t b = contourBlackCorner t d := by
    have hm : d ∈ (blackCornerFinpartitionOfTree t).part b := hCb ▸ hd
    change d ∈ (Finpartition.ofSetoid (Setoid.ker (contourBlackCorner t))).part b at hm
    exact Finpartition.mem_part_ofSetoid_iff_rel.mp hm
  let u := contourBlackCorner t a
  let v := contourBlackCorner t b
  have hlookup (i : Fin n) :
      t.1.vertexContour[2 * (i.1 + 1)]? = some (contourBlackCorner t i) := by
    rw [← LongCycleFactorizationAuxContour.getElem?_blackCorners]
    change (contourBlackCorners t.1)[i.1]? = some (contourBlackCorner t i)
    rw [List.getElem?_eq_getElem]
    · simp only [contourBlackCorner, List.get_eq_getElem, Fin.val_cast]
    · simpa only [length_contourBlackCorners] using i.2
  have ha' : t.1.vertexContour[2 * (a.1 + 1)]? = some u := hlookup a
  have hb' : t.1.vertexContour[2 * (b.1 + 1)]? = some v := hlookup b
  have hc' : t.1.vertexContour[2 * (c.1 + 1)]? = some u := by
    rw [hlookup c, ← hac]
  have hd' : t.1.vertexContour[2 * (d.1 + 1)]? = some v := by
    rw [hlookup d, ← hbd]
  have heq : u = v := LongCycleFactorizationAuxContour.eq_of_alternating_vertexContour
    (by exact hab) (by exact hbc) (by exact hcd) ha' hb' hc' hd'
  have hmem : b ∈ (blackCornerFinpartitionOfTree t).part a := by
    change b ∈ (Finpartition.ofSetoid (Setoid.ker (contourBlackCorner t))).part a
    exact Finpartition.mem_part_ofSetoid_iff_rel.mpr heq
  exact (blackCornerFinpartitionOfTree t).eq_of_mem_parts hB hC (hBa ▸ hmem) hb

/-- The [FerayKortchemski2018] black-corner inverse, with labels ending at the root corner. -/
@[no_expose]
noncomputable def blackCornerPartitionOfTree (n : ℕ) (t : {t : PlaneTree // t.size = n + 1}) :
    NonCrossingPartition n :=
  ⟨blackCornerFinpartitionOfTree t, isNonCrossing_blackCornerFinpartitionOfTree t⟩

/-- Two labels belong to the same block containing a given label exactly when their black-corner
addresses agree. -/
theorem mem_blackCornerPartitionOfTree_part_iff {n : ℕ}
    (t : {t : PlaneTree // t.size = n + 1}) (i j : Fin n) :
    j ∈ (blackCornerPartitionOfTree n t).1.part i ↔
      contourBlackCorner t i = contourBlackCorner t j := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- The black-corner inverse is bijective on trees with `n + 1` vertices. -/
private theorem bijective_blackCornerPartitionOfTree (n : ℕ) :
    Function.Bijective (blackCornerPartitionOfTree n) := by
  have hleft (t : {t : PlaneTree // t.size = n + 1}) :
      decodePartition (blackCornerPartitionOfTree n t).1 = t.1 := by
    apply decodePartition_of_corners t.1 (contourBlackCorner t) ?_ _
      (mem_blackCornerPartitionOfTree_part_iff t)
    change List.ofFn (contourBlackCorner t) = contourBlackCorners t.1
    apply List.ext_getElem (by rw [List.length_ofFn, length_contourBlackCorners])
    intro i hi _
    simp only [List.getElem_ofFn]
    rfl
  have hinj : Function.Injective (blackCornerPartitionOfTree n) := by
    intro s t h
    have ht := hleft t
    rw [← h] at ht
    exact Subtype.ext ((hleft s).symm.trans ht)
  refine ⟨hinj, fun P => ?_⟩
  obtain ⟨t, rfl⟩ := hinj.surjective_of_finite (equivPlaneTree n).symm P
  have hsize : (decodePartition (blackCornerPartitionOfTree n t).1).size = n + 1 := by
    rw [hleft t]
    exact t.2
  exact ⟨⟨_, hsize⟩, congrArg (blackCornerPartitionOfTree n) (Subtype.ext (hleft t))⟩

/-- The [FerayKortchemski2018] equivalence between noncrossing partitions and plane trees, built
    from the
black-corner inverse rather than the [KortchemskiMarzouk2015NonCrossing] sibling coding. -/
@[no_expose]
noncomputable def blackCornerDualTreeEquiv (n : ℕ) :
    NonCrossingPartition n ≃ {t : PlaneTree // t.size = n + 1} :=
  (Equiv.ofBijective _ (bijective_blackCornerPartitionOfTree n)).symm

/-- Recovering a partition from its [FerayKortchemski2018] dual tree is the identity. -/
theorem blackCornerPartitionOfTree_blackCornerDualTreeEquiv {n : ℕ} (P : NonCrossingPartition n) :
    blackCornerPartitionOfTree n (blackCornerDualTreeEquiv n P) = P := by
  exact (Equiv.ofBijective _ (bijective_blackCornerPartitionOfTree n)).apply_symm_apply P

/-- Taking the dual tree of a recovered partition is the identity. -/
theorem blackCornerDualTreeEquiv_blackCornerPartitionOfTree {n : ℕ} (t : {t : PlaneTree // t.size = n + 1}) :
    blackCornerDualTreeEquiv n (blackCornerPartitionOfTree n t) = t := by
  exact (Equiv.ofBijective _ (bijective_blackCornerPartitionOfTree n)).symm_apply_apply t

/-- The number of even-depth (black) vertices, using canonical root-black bicoloration. -/
def blackVertexCount (t : PlaneTree) : ℕ :=
  t.vertices.countP fun u => decide (u.length % 2 = 0)

/-- The number of odd-depth (white) vertices, using canonical root-black bicoloration. -/
def whiteVertexCount (t : PlaneTree) : ℕ :=
  t.vertices.countP fun u => decide (u.length % 2 = 1)

/-- Black and white dual-tree counts are the block counts of the two complementary partitions. -/
private theorem count_eq_decidableEq {α : Type*} [BEq α] [LawfulBEq α]
    [DecidableEq α] (l : List α) (a : α) :
    @List.count α instBEqOfDecidableEq a l = List.count a l := by
  simp only [List.count_eq_countP]
  apply List.countP_congr
  intro x hx
  exact (@beq_iff_eq α instBEqOfDecidableEq _ x a).trans
    (@beq_iff_eq α ‹BEq α› _ x a).symm

private theorem blackCornerPartitionOfTree_part_card {n : ℕ}
    (t : {t : PlaneTree // t.size = n + 1}) (i : Fin n) :
    ((blackCornerPartitionOfTree n t).1.part i).card =
      (contourBlackCorners t.1).count (contourBlackCorner t i) := by
  classical
  let v : List.Vector (List ℕ) n := ⟨contourBlackCorners t.1, length_contourBlackCorners t⟩
  have hcorner (j : Fin n) : contourBlackCorner t j = v.get j := rfl
  have hpart : (blackCornerPartitionOfTree n t).1.part i =
      Finset.univ.filter fun j => v.get j = v.get i := by
    ext j
    rw [mem_blackCornerPartitionOfTree_part_iff, hcorner, hcorner]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  rw [hpart]
  calc
    (Finset.univ.filter fun j => v.get j = v.get i).card =
        @List.count (List ℕ) instBEqOfDecidableEq (v.get i) v.toList :=
      Fin.card_filter_univ_eq_vector_get_eq_count (v.get i) v
    _ = (contourBlackCorners t.1).count (contourBlackCorner t i) := by
      simpa only [v, List.Vector.toList_mk, hcorner] using
        count_eq_decidableEq (contourBlackCorners t.1) (contourBlackCorner t i)

private theorem count_root_vertexContour (t : PlaneTree) :
    t.vertexContour.count [] = t.rootDegree + 1 := by
  have hne := PlaneTree.vertexContour_ne_nil t
  have hhead := PlaneTree.head?_vertexContour t
  cases h : t.vertexContour with
  | nil => exact (hne h).elim
  | cons u l =>
    simp only [h, List.head?_cons, Option.some.injEq] at hhead
    subst u
    have hb := count_root_contourBlackCorners t
    rw [contourBlackCorners, h, List.tail_cons, List.count_filter (by decide)] at hb
    simpa [h] using hb

private theorem count_vertexContour_of_fringe (t : PlaneTree) (u : List ℕ) (s : PlaneTree)
    (hs : t.fringe? u = some s) :
    t.vertexContour.count u = s.rootDegree + 1 := by
  induction t generalizing u s with
  | node ts ih =>
    cases u with
    | nil =>
      simp only [PlaneTree.fringe?_nil, Option.some.injEq] at hs
      subst s
      exact count_root_vertexContour (.node ts)
    | cons i v =>
      simp only [PlaneTree.fringe?_node_cons] at hs
      cases hc : ts[i]? with
      | none => simp [hc] at hs
      | some r =>
        simp only [hc, Option.bind_some] at hs
        have hi : i < ts.length := (List.getElem?_eq_some_iff.mp hc).1
        have hget : ts[i]'hi = r := (List.getElem?_eq_some_iff.mp hc).2
        rw [PlaneTree.vertexContour_node, List.count_cons_of_ne (by simp),
          ← mapIdx_vertexContour]
        have hcount := count_cons_vertexContourBlocks (ts.map PlaneTree.vertexContour) 0 i v
        simp only [Nat.add_zero, List.length_map, hi, List.getElem_map, hget] at hcount
        simp at hcount
        rw [hcount, ih r (hget ▸ List.getElem_mem hi) v s hs]

private theorem contourBlackCorner_mem_vertices {n : ℕ}
    (t : {t : PlaneTree // t.size = n + 1}) (i : Fin n) :
    contourBlackCorner t i ∈ t.1.vertices.toFinset.filter
      (fun u => u.length % 2 = 0) := by
  have hm : contourBlackCorner t i ∈ contourBlackCorners t.1 := by
    exact List.get_mem _ _
  have hm' := List.mem_filter.mp hm
  have hv : t.1.IsVertex (contourBlackCorner t i) :=
    (PlaneTree.mem_vertexContour_iff _ _).mp
      (List.mem_of_mem_tail (List.mem_of_mem_filter hm))
  apply Finset.mem_filter.mpr
  refine ⟨List.mem_toFinset.mpr ((PlaneTree.mem_vertices_iff _ _).mpr hv), ?_⟩
  exact of_decide_eq_true hm'.2

private theorem mem_contourBlackCorners_of_vertex {n : ℕ} (hn : 1 ≤ n)
    (t : {t : PlaneTree // t.size = n + 1}) (u : List ℕ)
    (hu : t.1.IsVertex u) (hp : u.length % 2 = 0) :
    u ∈ contourBlackCorners t.1 := by
  by_cases hu0 : u = []
  · subst u
    have hne : contourBlackCorners t.1 ≠ [] := by
      intro h
      have hlen := length_contourBlackCorners t
      rw [h] at hlen
      simp at hlen
      omega
    have hlast := getLast?_contourBlackCorners hn t
    rw [List.getLast?_eq_getLast_of_ne_nil hne] at hlast
    have h := Option.some.inj hlast
    rw [← h]
    exact List.getLast_mem hne
  · rw [contourBlackCorners, List.mem_filter]
    refine ⟨?_, by simp [hp]⟩
    have hcont := (PlaneTree.mem_vertexContour_iff t.1 u).mpr hu
    cases hc : t.1.vertexContour with
    | nil => exact (PlaneTree.vertexContour_ne_nil t.1 hc).elim
    | cons a l =>
      have hhead := PlaneTree.head?_vertexContour t.1
      rw [hc] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      simp only [hc, List.mem_cons] at hcont
      exact hcont.resolve_left hu0

private theorem blackVertexCount_eq_card_partitionParts {n : ℕ} (hn : 1 ≤ n)
    (t : {t : PlaneTree // t.size = n + 1}) :
    blackVertexCount t.1 = (blackCornerPartitionOfTree n t).1.parts.card := by
  classical
  rw [blackVertexCount, ← (PlaneTree.nodup_vertices t.1).card_eq_countP]
  symm
  apply Finset.card_bij (s := (blackCornerPartitionOfTree n t).1.parts)
    (t := t.1.vertices.toFinset.filter (fun u => u.length % 2 = 0))
    (fun B hB => contourBlackCorner t
      (B.min' ((blackCornerPartitionOfTree n t).1.nonempty_of_mem_parts hB)))
  · intro B hB
    exact contourBlackCorner_mem_vertices t _
  · intro B₁ h₁ B₂ h₂ h
    let i := B₁.min' ((blackCornerPartitionOfTree n t).1.nonempty_of_mem_parts h₁)
    let j := B₂.min' ((blackCornerPartitionOfTree n t).1.nonempty_of_mem_parts h₂)
    have hij : j ∈ (blackCornerPartitionOfTree n t).1.part i :=
      (mem_blackCornerPartitionOfTree_part_iff t i j).mpr h
    have hi : i ∈ B₁ := B₁.min'_mem _
    have hj : j ∈ B₂ := B₂.min'_mem _
    have hpart : (blackCornerPartitionOfTree n t).1.part i = B₁ :=
      (blackCornerPartitionOfTree n t).1.part_eq_of_mem h₁ hi
    exact (blackCornerPartitionOfTree n t).1.eq_of_mem_parts h₁ h₂ (hpart ▸ hij) hj
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hv := (PlaneTree.mem_vertices_iff t.1 u).mp (List.mem_toFinset.mp hu'.1)
    obtain ⟨k, hk, hku⟩ := List.getElem_of_mem
      (mem_contourBlackCorners_of_vertex hn t u hv hu'.2)
    let i : Fin n := ⟨k, by rw [length_contourBlackCorners] at hk; omega⟩
    let B := (blackCornerPartitionOfTree n t).1.part i
    have hB : B ∈ (blackCornerPartitionOfTree n t).1.parts :=
      (blackCornerPartitionOfTree n t).1.part_mem.mpr (Finset.mem_univ i)
    refine ⟨B, hB, ?_⟩
    let j := B.min' ((blackCornerPartitionOfTree n t).1.nonempty_of_mem_parts hB)
    have hj : j ∈ B := B.min'_mem _
    have hc : contourBlackCorner t i = contourBlackCorner t j :=
      (mem_blackCornerPartitionOfTree_part_iff t i j).mp hj
    have hi : contourBlackCorner t i = u := by
      change (contourBlackCorners t.1)[k] = u
      exact hku
    exact hc.symm.trans hi

/-- Black and white dual-tree counts are the block counts of the two complementary partitions. -/
theorem blackCornerDualTreeEquiv_counts {n : ℕ} (hn : 1 ≤ n) (P : NonCrossingPartition n) :
    blackVertexCount (blackCornerDualTreeEquiv n P).1 = blockCount P ∧
      whiteVertexCount (blackCornerDualTreeEquiv n P).1 = blockCount (krewerasComplement P) := by
  refine ⟨?_, ?_⟩
  · have h := blackVertexCount_eq_card_partitionParts hn (blackCornerDualTreeEquiv n P)
    rwa [blackCornerPartitionOfTree_blackCornerDualTreeEquiv P] at h
  · have hb := blackVertexCount_eq_card_partitionParts hn (blackCornerDualTreeEquiv n P)
    rw [blackCornerPartitionOfTree_blackCornerDualTreeEquiv P] at hb
    have hsum : blackVertexCount (blackCornerDualTreeEquiv n P).1 +
        whiteVertexCount (blackCornerDualTreeEquiv n P).1 = n + 1 := by
      have hcomp : (blackCornerDualTreeEquiv n P).1.vertices.countP
          (fun u => decide (u.length % 2 = 0)) =
          (blackCornerDualTreeEquiv n P).1.vertices.countP
            (fun u => !decide (u.length % 2 = 1)) := by
        apply List.countP_congr
        intro u hu
        rw [← decide_not]
        simp only [decide_eq_true_eq]
        omega
      have hlen := List.length_eq_length_filter_add
        (l := (blackCornerDualTreeEquiv n P).1.vertices)
        (fun u => decide (u.length % 2 = 1))
      simp only [← List.countP_eq_length_filter] at hlen
      calc
        _ = (blackCornerDualTreeEquiv n P).1.vertices.countP
            (fun u => decide (u.length % 2 = 1)) +
          (blackCornerDualTreeEquiv n P).1.vertices.countP
            (fun u => !decide (u.length % 2 = 1)) := by
          unfold blackVertexCount whiteVertexCount
          rw [hcomp, Nat.add_comm]
        _ = (blackCornerDualTreeEquiv n P).1.vertices.length := hlen.symm
        _ = (blackCornerDualTreeEquiv n P).1.size := PlaneTree.length_vertices _
        _ = n + 1 := (blackCornerDualTreeEquiv n P).2
    have hc := blockCount_krewerasComplement hn P
    change blackVertexCount (blackCornerDualTreeEquiv n P).1 = blockCount P at hb
    change whiteVertexCount (blackCornerDualTreeEquiv n P).1 =
      blockCount (krewerasComplement P)
    change blockCount P + blockCount (krewerasComplement P) = n + 1 at hc
    omega

private theorem rootDegree_eq_card_lastBlackCornerPart {n : ℕ} (hn : 1 ≤ n)
    (t : {t : PlaneTree // t.size = n + 1}) :
    t.1.rootDegree = ((blackCornerPartitionOfTree n t).1.part ⟨n - 1, by omega⟩).card := by
  classical
  let v : List.Vector (List ℕ) n := ⟨contourBlackCorners t.1, length_contourBlackCorners t⟩
  have hcorner (j : Fin n) : contourBlackCorner t j = v.get j := rfl
  have vlast : v.get ⟨n - 1, by omega⟩ = [] := by
    rw [← hcorner]
    exact contourBlackCorner_last hn t
  have hpart : (blackCornerPartitionOfTree n t).1.part ⟨n - 1, by omega⟩ =
      Finset.univ.filter fun j => v.get j = [] := by
    ext j
    rw [mem_blackCornerPartitionOfTree_part_iff, hcorner, hcorner, vlast]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  rw [← count_root_contourBlackCorners t.1, hpart]
  calc
    (contourBlackCorners t.1).count [] =
        @List.count (List ℕ) instBEqOfDecidableEq [] v.toList := by
      simpa only [v, List.Vector.toList_mk] using
        (count_eq_decidableEq (contourBlackCorners t.1) ([] : List ℕ)).symm
    _ = (Finset.univ.filter fun j => v.get j = []).card :=
      (Fin.card_filter_univ_eq_vector_get_eq_count [] v).symm

/-- The black root outdegree is the size of the block containing the final label. -/
theorem blackCornerDualTreeEquiv_rootDegree {n : ℕ} (hn : 1 ≤ n) (P : NonCrossingPartition n) :
    (blackCornerDualTreeEquiv n P).1.rootDegree = (P.1.part ⟨n - 1, by omega⟩).card := by
  have h := rootDegree_eq_card_lastBlackCornerPart hn (blackCornerDualTreeEquiv n P)
  rwa [blackCornerPartitionOfTree_blackCornerDualTreeEquiv P] at h

private theorem contourWhiteCorner_mem_vertices {n : ℕ}
    (t : {t : PlaneTree // t.size = n + 1}) (i : Fin n) :
    contourWhiteCorner t i ∈ t.1.vertices.toFinset.filter
      (fun u => u.length % 2 = 1) := by
  have hm : contourWhiteCorner t i ∈ (contourWhiteCorners t.1).rotate 1 :=
    List.get_mem _ _
  have hm' : contourWhiteCorner t i ∈ contourWhiteCorners t.1 :=
    List.mem_rotate.mp hm
  have hm'' := List.mem_filter.mp hm'
  have hv : t.1.IsVertex (contourWhiteCorner t i) :=
    (PlaneTree.mem_vertexContour_iff _ _).mp
      (List.mem_of_mem_tail (List.mem_of_mem_filter hm'))
  apply Finset.mem_filter.mpr
  refine ⟨List.mem_toFinset.mpr ((PlaneTree.mem_vertices_iff _ _).mpr hv), ?_⟩
  exact of_decide_eq_true hm''.2

private theorem contourWhiteCorner_part_card {n : ℕ}
    (t : {t : PlaneTree // t.size = n + 1}) (Q : NonCrossingPartition n) (i : Fin n)
    (hmem : ∀ j, j ∈ Q.1.part i ↔ contourWhiteCorner t i = contourWhiteCorner t j) :
    (Q.1.part i).card = (contourWhiteCorners t.1).count (contourWhiteCorner t i) := by
  classical
  let v : List.Vector (List ℕ) n := ⟨(contourWhiteCorners t.1).rotate 1, by
    simpa using length_contourWhiteCorners t⟩
  have hcorner (j : Fin n) : contourWhiteCorner t j = v.get j := rfl
  have hpart : Q.1.part i = Finset.univ.filter fun j => v.get j = v.get i := by
    ext j
    rw [hmem, hcorner, hcorner]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  rw [hpart]
  calc
    (Finset.univ.filter fun j => v.get j = v.get i).card =
        @List.count (List ℕ) instBEqOfDecidableEq (v.get i) v.toList :=
      Fin.card_filter_univ_eq_vector_get_eq_count (v.get i) v
    _ = ((contourWhiteCorners t.1).rotate 1).count (contourWhiteCorner t i) := by
      simpa only [v, List.Vector.toList_mk, hcorner] using
        count_eq_decidableEq ((contourWhiteCorners t.1).rotate 1) (contourWhiteCorner t i)
    _ = (contourWhiteCorners t.1).count (contourWhiteCorner t i) :=
      (List.rotate_perm (contourWhiteCorners t.1) 1).count_eq _

private theorem exists_fringe_blackPartCard_eq_rootDegree_add_one {n : ℕ}
    (t : {t : PlaneTree // t.size = n + 1}) (i : Fin n)
    (hi : contourBlackCorner t i ≠ []) :
    ∃ s : PlaneTree, t.1.fringe? (contourBlackCorner t i) = some s ∧
      ((blackCornerPartitionOfTree n t).1.part i).card = s.rootDegree + 1 := by
  have hm := Finset.mem_filter.mp (contourBlackCorner_mem_vertices t i)
  have hp : (contourBlackCorner t i).length % 2 = 0 := hm.2
  have hv := (PlaneTree.mem_vertices_iff t.1 _).mp (List.mem_toFinset.mp hm.1)
  obtain ⟨s, hs⟩ := hv
  refine ⟨s, hs, ?_⟩
  rw [blackCornerPartitionOfTree_part_card, contourBlackCorners, List.count_filter (by simp [hp])]
  have hfull := count_vertexContour_of_fringe t.1 (contourBlackCorner t i) s hs
  have hhead := PlaneTree.head?_vertexContour t.1
  cases hc : t.1.vertexContour with
  | nil => exact (PlaneTree.vertexContour_ne_nil t.1 hc).elim
  | cons a l =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hhead
    subst a
    rw [hc, List.count_cons_of_ne (Ne.symm hi)] at hfull
    exact hfull

private theorem exists_fringe_whitePartCard_eq_rootDegree_add_one {n : ℕ}
    (t : {t : PlaneTree // t.size = n + 1}) (Q : NonCrossingPartition n)
    (hmem : ∀ i j, j ∈ Q.1.part i ↔ contourWhiteCorner t i = contourWhiteCorner t j)
    (i : Fin n) :
    ∃ s : PlaneTree, t.1.fringe? (contourWhiteCorner t i) = some s ∧
      (Q.1.part i).card = s.rootDegree + 1 := by
  have hm := Finset.mem_filter.mp (contourWhiteCorner_mem_vertices t i)
  have hp : (contourWhiteCorner t i).length % 2 = 1 := hm.2
  have hi : contourWhiteCorner t i ≠ [] := by
    intro h
    rw [h] at hp
    simp at hp
  have hv := (PlaneTree.mem_vertices_iff t.1 _).mp (List.mem_toFinset.mp hm.1)
  obtain ⟨s, hs⟩ := hv
  refine ⟨s, hs, ?_⟩
  rw [contourWhiteCorner_part_card t Q i (hmem i), contourWhiteCorners,
    List.count_filter (by simp [hp])]
  have hfull := count_vertexContour_of_fringe t.1 (contourWhiteCorner t i) s hs
  have hhead := PlaneTree.head?_vertexContour t.1
  cases hc : t.1.vertexContour with
  | nil => exact (PlaneTree.vertexContour_ne_nil t.1 hc).elim
  | cons a l =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hhead
    subst a
    rw [hc, List.count_cons_of_ne (Ne.symm hi)] at hfull
    exact hfull

/-- Nonroot black vertices and all white vertices have block size equal to outdegree plus one.
The corner label selects the corresponding block in `P` or its Kreweras complement. Equal white
corners are exactly the labels in the same complementary block. -/
theorem blackCornerDualTreeEquiv_degrees {n : ℕ} (P : NonCrossingPartition n) :
    (∀ i : Fin n, contourBlackCorner (blackCornerDualTreeEquiv n P) i ≠ [] →
      ∃ s : PlaneTree,
        (blackCornerDualTreeEquiv n P).1.fringe? (contourBlackCorner (blackCornerDualTreeEquiv n P) i) = some s ∧
          (P.1.part i).card = s.rootDegree + 1) ∧
    (∀ i j : Fin n, j ∈ (krewerasComplement P).1.part i ↔
      contourWhiteCorner (blackCornerDualTreeEquiv n P) i =
        contourWhiteCorner (blackCornerDualTreeEquiv n P) j) ∧
    ∀ i : Fin n, ∃ s : PlaneTree,
      (blackCornerDualTreeEquiv n P).1.fringe? (contourWhiteCorner (blackCornerDualTreeEquiv n P) i) = some s ∧
        ((krewerasComplement P).1.part i).card = s.rootDegree + 1 := by
  have hmem : ∀ i j : Fin n, j ∈ (krewerasComplement P).1.part i ↔
      contourWhiteCorner (blackCornerDualTreeEquiv n P) i =
        contourWhiteCorner (blackCornerDualTreeEquiv n P) j := by
    classical
    let t := blackCornerDualTreeEquiv n P
    let W : Fin n → List ℕ := contourWhiteCorner t
    let σ := krewerasPerm (increasingCyclePerm P.1)
    have hstep : ∀ i : Fin n, W (σ i) = W i := by
      intro i
      let B := contourBlackCorner t
      let p := σ i
      have hp : increasingCyclePerm P.1 p = finRotate n i :=
        (increasingCyclePerm P.1).apply_symm_apply _
      have hordered := partition_product_ordered_step P.1 p
      change let y := increasingCyclePerm P.1 p
        y ∈ P.1.part p ∧
          ((p < y ∧ ∀ z ∈ P.1.part p, ¬ (p < z ∧ z < y)) ∨
            ((∀ z ∈ P.1.part p, z ≤ p) ∧ ∀ z ∈ P.1.part p, y ≤ z)) at hordered
      dsimp only at hordered
      rw [hp] at hordered
      have hmem (j : Fin n) : j ∈ P.1.part p ↔ B p = B j := by
        rw [← blackCornerPartitionOfTree_blackCornerDualTreeEquiv P]
        exact mem_blackCornerPartitionOfTree_part_iff t p j
      refine white_of_ordered_black_step t.2 B W ?_ ?_ i p ((hmem _).mp hordered.1) ?_
      · intro j
        rw [← getElem?_blackCorners]
        exact List.getElem?_eq_getElem (show j.val < (contourBlackCorners t.1).length by
          simpa only [length_contourBlackCorners t] using j.isLt)
      · intro j
        have := j.neZero
        have hj : (finRotate n j).val = (j.val + 1) % n := by
          rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        have hlt : (finRotate n j).val < (contourWhiteCorners t.1).length := by
          simpa only [length_contourWhiteCorners t] using (finRotate n j).isLt
        rw [← getElem?_whiteCorners]
        change (contourWhiteCorners t.1)[(finRotate n j).val]? =
          some (((contourWhiteCorners t.1).rotate 1)[j.val]'(by
            simpa only [List.length_rotate, length_contourWhiteCorners t] using j.isLt))
        rw [List.getElem?_eq_getElem hlt, List.getElem_rotate]
        exact congrArg some (getElem_congr_idx (by rw [hj, length_contourWhiteCorners]))
      · have hmem' (j : Fin n) : j ∈ P.1.part p ↔ B j = B p := (hmem j).trans eq_comm
        simpa only [hmem'] using hordered.2
    by_cases hn : 1 ≤ n
    · let Q : Finpartition (Finset.univ : Finset (Fin n)) :=
        Finpartition.ofSetoid (Setoid.ker W)
      let V := t.1.vertices.toFinset.filter (fun u => u.length % 2 = 1)
      have hQ : Q.parts.card = V.card := by
        apply Finset.card_bij (fun B hB => W (B.min' (Q.nonempty_of_mem_parts hB)))
        · intro B hB
          exact contourWhiteCorner_mem_vertices t _
        · intro B₁ h₁ B₂ h₂ h
          let i := B₁.min' (Q.nonempty_of_mem_parts h₁)
          let j := B₂.min' (Q.nonempty_of_mem_parts h₂)
          have hij : j ∈ Q.part i := Finpartition.mem_part_ofSetoid_iff_rel.mpr h
          exact Q.eq_of_mem_parts h₁ h₂
            ((Q.part_eq_of_mem h₁ (B₁.min'_mem _)).symm ▸ hij) (B₂.min'_mem _)
        · intro u hu
          have hu' := Finset.mem_filter.mp hu
          have hv := (PlaneTree.mem_vertices_iff t.1 u).mp (List.mem_toFinset.mp hu'.1)
          have hu0 : u ≠ [] := by
            intro h
            subst u
            simp at hu'
          have hm : u ∈ contourWhiteCorners t.1 := by
            rw [contourWhiteCorners, List.mem_filter]
            refine ⟨?_, by simp [hu'.2]⟩
            have hcont := (PlaneTree.mem_vertexContour_iff t.1 u).mpr hv
            cases hc : t.1.vertexContour with
            | nil => exact (PlaneTree.vertexContour_ne_nil t.1 hc).elim
            | cons a l =>
              have hhead := PlaneTree.head?_vertexContour t.1
              rw [hc] at hhead
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst a
              simp only [hc, List.mem_cons] at hcont
              exact hcont.resolve_left hu0
          have hmrot : u ∈ (contourWhiteCorners t.1).rotate 1 := by
            simpa using hm
          obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hmrot
          let i : Fin n := ⟨k, by
            rw [List.length_rotate, length_contourWhiteCorners] at hk
            exact hk⟩
          let B := Q.part i
          have hB : B ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ i)
          refine ⟨B, hB, ?_⟩
          have hmin : B.min' (Q.nonempty_of_mem_parts hB) ∈ Q.part i := by
            exact B.min'_mem _
          have hc : W i = W (B.min' (Q.nonempty_of_mem_parts hB)) :=
            Finpartition.mem_part_ofSetoid_iff_rel.mp hmin
          have hi : W i = u := by
            change ((contourWhiteCorners t.1).rotate 1)[k] = u
            exact hku
          exact hc.symm.trans hi
      have hle : (krewerasComplement P).1 ≤ Q := by
        intro B hB
        let i := B.min' ((krewerasComplement P).1.nonempty_of_mem_parts hB)
        refine ⟨Q.part i, Q.part_mem.mpr (Finset.mem_univ i), ?_⟩
        intro j hj
        have hpart : (krewerasComplement P).1.part i = B :=
          (krewerasComplement P).1.part_eq_of_mem hB (B.min'_mem _)
        have hj' : j ∈ (krewerasComplement P).1.part i := hpart.symm ▸ hj
        rw [krewerasComplement_eq_cyclePartition] at hj'
        have hij : σ.SameCycle i j := (mem_cyclePartition_part_iff σ i j).mp hj'
        exact Finpartition.mem_part_ofSetoid_iff_rel.mpr
          (eq_of_sameCycle_of_apply_eq hstep hij)
      have hcard : (krewerasComplement P).1.parts.card = Q.parts.card := by
        have hw := (blackCornerDualTreeEquiv_counts hn P).2
        change whiteVertexCount t.1 = (krewerasComplement P).1.parts.card at hw
        have hVQ : Q.parts.card = whiteVertexCount t.1 := by
          simpa only [hQ, V, whiteVertexCount] using
            (PlaneTree.nodup_vertices t.1).card_eq_countP
        exact hw.symm.trans hVQ.symm
      have heq : (krewerasComplement P).1 = Q :=
        Finpartition.eq_of_le_of_card_eq hle hcard
      intro i j
      change j ∈ (krewerasComplement P).1.part i ↔ W i = W j
      rw [heq]
      exact Finpartition.mem_part_ofSetoid_iff_rel
    · have hn0 : n = 0 := by omega
      subst n
      intro i
      exact Fin.elim0 i
  refine ⟨?_, hmem, ?_⟩
  · intro i hi
    have h := exists_fringe_blackPartCard_eq_rootDegree_add_one (blackCornerDualTreeEquiv n P) i hi
    rwa [blackCornerPartitionOfTree_blackCornerDualTreeEquiv P] at h
  · exact exists_fringe_whitePartCard_eq_rootDegree_add_one (blackCornerDualTreeEquiv n P)
      (krewerasComplement P) hmem

end

end BGW.Combinatorics.NonCrossing
