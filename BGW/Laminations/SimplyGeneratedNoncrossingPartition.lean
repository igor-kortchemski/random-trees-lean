/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Law
public import BGW.Laminations.Finite
public import BGW.Laminations.ConditionedDissection
public import BGW.StableTrees.ExactPlaneTreeLaw
import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxBlocks
import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxCoupling
import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxStable
import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxBrownian
import BGW.Laminations.ConditionedDissectionBrownianAux

/-!
# Simply generated noncrossing partitions

Compact realizations of simply generated noncrossing partitions, their exact
size-conditioned tree and walk laws, and their stable Hausdorff limits.
-/

@[expose] public section

namespace BGW.Laminations

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.Combinatorics BGW.Looptrees BGW.Skorokhod BGW.StableTrees
open BGW.StableTrees.DiscreteForest
open BGW.Combinatorics.NonCrossingPartition
open scoped ENNReal NNReal Topology

noncomputable section

/-- Positive-degree block weight `μ k / μ 0` for [KortchemskiMarzouk2015NonCrossing] lines
1137--1144.
`withUnitLeaf` sets the leaf weight to one. When `μ 0 = 0`, totalized division
gives the all-zero sequence. The conditioned-tree interpretation uses `μ 0 ≠ 0`. -/
def offspringBlockWeights (μ : PMF ℕ) : ℕ → ℝ≥0 :=
  fun k => (μ k).toNNReal / (μ 0).toNNReal

/-- Assigning unit leaf weight preserves each positive-degree ratio in
[KortchemskiMarzouk2015NonCrossing] lines 1137--1144. -/
theorem withUnitLeaf_offspringBlockWeights_of_pos (μ : PMF ℕ) {k : ℕ} (hk : 0 < k) :
    withUnitLeaf (offspringBlockWeights μ) k = offspringBlockWeights μ k := by
  exact Function.update_of_ne (Nat.ne_of_gt hk) _ _

/-- With nonzero leaf mass, the offspring atoms are the tilt with `a = μ 0`,
`b = 1` of the unit-leaf normalized block weights. This is the pointwise
hypothesis of the S3_R20 transport at every degree, including zero. -/
theorem coe_pmf_eq_mul_withUnitLeaf_offspringBlockWeights (μ : PMF ℕ)
    (hμ0 : μ 0 ≠ 0) (k : ℕ) :
    (μ k : ℝ≥0∞) = μ 0 * (withUnitLeaf (offspringBlockWeights μ) k : ℝ≥0∞) := by
  by_cases hk : k = 0
  · subst k
    simp [withUnitLeaf]
  · rw [withUnitLeaf_offspringBlockWeights_of_pos μ (Nat.pos_of_ne_zero hk)]
    have h0 : (μ 0).toNNReal ≠ 0 := by
      intro hz
      apply hμ0
      rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top μ 0), hz, ENNReal.coe_zero]
    rw [offspringBlockWeights, ENNReal.coe_div h0,
      ENNReal.coe_toNNReal (PMF.apply_ne_top μ k),
      ENNReal.coe_toNNReal (PMF.apply_ne_top μ 0)]
    rw [mul_comm, ENNReal.div_mul_cancel hμ0 (PMF.apply_ne_top μ 0)]

/-- Boundary time `i / (x.length - 1)` from [KortchemskiMarzouk2015NonCrossing] line 1640. The clamp
is inactive
at child indices of a tree word. Words of length at most one give time zero
for every index by totalized division. (F, private) -/
private def lukasiewiczTime (x : List ℤ) (i : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((i : ℝ) / (x.length - 1 : ℕ))

/-- The first hit of the level of child number `r` (starting at one) of parent `j`,
bounded by the last vertex index, as in [KortchemskiMarzouk2015NonCrossing] line 1636. The relation
below supplies
the parent and child-number bounds. (F, private) -/
private def IsLukasiewiczChildIndex (x : List ℤ) (j r i : ℕ) : Prop :=
  let level := (x.take (j + 1)).sum - (r - 1 : ℕ)
  j + 1 ≤ i ∧ i ≤ x.length - 1 ∧ (x.take i).sum = level ∧
    ∀ m : ℕ, j + 1 ≤ m → m < i → (x.take m).sum ≠ level

/-- The symmetric cyclic child relation from [KortchemskiMarzouk2015NonCrossing] lines 1634--1640
and 1653--1659.
The last child is paired with the first, which has index `j + 1`. On tree words
each group of child indices is exactly one sibling block. A missing first hit
on an arbitrary word contributes no pair for that witness. (F, private) -/
private def lukasiewiczChordRelation (x : List ℤ) : Set (unitInterval × unitInterval) :=
  {p | ∃ j r l m : ℕ,
    let k := (x[j]! + 1).toNat
    j < x.length - 1 ∧ 1 ≤ r ∧ r ≤ k ∧ IsLukasiewiczChildIndex x j r l ∧
      (if r = k then m = j + 1 else IsLukasiewiczChildIndex x j (r + 1) m) ∧
      (p = (lukasiewiczTime x l, lukasiewiczTime x m) ∨
        p = (lukasiewiczTime x m, lukasiewiczTime x l))}

/-- The compact coding of the cyclic child chords in [KortchemskiMarzouk2015NonCrossing] lines
1639--1649.
It is meaningful on tree increments (`IsTreeExcursion`). On other words it codes
whatever bounded first-hit witnesses exist; a missing witness contributes no
pair. The compact coder includes the time-zero point, so an empty relation gives
`{boundaryPoint 0}`. For words of length at most one this is the entire compact,
agreeing with `finiteCompacts` at size zero. -/
@[no_expose]
noncomputable def lukasiewiczCompacts (x : List ℤ) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (lukasiewiczChordRelation x)

open SimplyGeneratedNoncrossingPartition

private theorem childIndex_firstHit {n : ℕ} {t s : PlaneTree} {u : List ℕ}
    {j : ℕ} (ht : t.size = n + 1) (hj : t.vertices[j]? = some u)
    (hs : t.fringe? u = some s) (r : Fin s.rootDegree) :
    IsLukasiewiczChildIndex t.increments j (r.val + 1) (childIndex j s (r.val + 1)) := by
  have hb := (childLabel ht hj hs r).isLt
  have he := childLabel_succ ht hj hs r
  obtain ⟨hl, hbefore⟩ := child_level hj hs (Nat.succ_pos r.val) r.isLt
  refine ⟨by simp [childIndex], ?_, hl, ?_⟩
  · rw [PlaneTree.length_increments, ht]
    omega
  · intro m hm hmi
    exact (hbefore m hm hmi).ne'

private theorem firstHit_unique {x : List ℤ} {j r a b : ℕ}
    (ha : IsLukasiewiczChildIndex x j r a) (hb : IsLukasiewiczChildIndex x j r b) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (hb.2.2.2 a ha.1 h ha.2.2.1).elim
  · exact h
  · exact (ha.2.2.2 b hb.1 h hb.2.2.1).elim

private theorem time_label {n : ℕ} {t : PlaneTree} (ht : t.size = n + 1) (a : Fin n) :
    lukasiewiczTime t.increments (a.val + 1) = labelTime a := by
  unfold lukasiewiczTime
  rw [PlaneTree.length_increments, ht, Nat.add_sub_cancel]
  exact Set.projIcc_val zero_le_one (labelTime a)

private theorem parent_degree {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (hi : j < t.increments.length) :
    (t.increments[j]! + 1).toNat = s.rootDegree := by
  have hg := parent_increment hj hs
  rw [getElem!_pos t.increments j hi]
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hg
  rw [hg]
  omega

private theorem time_childLabel {n : ℕ} {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (ht : t.size = n + 1) (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (r : Fin s.rootDegree) :
    lukasiewiczTime t.increments (childIndex j s (r.val + 1)) =
      labelTime (childLabel ht hj hs r) := by
  rw [← childLabel_succ ht hj hs r]
  exact time_label ht _

/-- Sibling blocks are the fibres of the parent address. -/
private theorem mem_sibling_part {n : ℕ} (t : PlaneTree) (a b : Fin n) :
    b ∈ (siblingPartition t n).part a ↔
      (t.vertices[a.1 + 1]?).map List.dropLast =
        (t.vertices[b.1 + 1]?).map List.dropLast := by
  let : DecidableRel (Setoid.ker fun a : Fin n =>
      (t.vertices[a.1 + 1]?).map List.dropLast).r := fun _ _ =>
    inferInstanceAs (Decidable (_ = _))
  exact Finpartition.mem_part_ofSetoid_iff_rel

private theorem mem_childLabel_part {n : ℕ} {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (ht : t.size = n + 1) (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (r : Fin s.rootDegree) (a : Fin n) :
    a ∈ (siblingPartition t n).part (childLabel ht hj hs r) ↔
      ∃ b : Fin s.rootDegree, childLabel ht hj hs b = a := by
  rw [mem_sibling_part, childLabel_lookup]
  simp only [Option.map_some, List.dropLast_concat]
  constructor
  · intro h
    have hb : a.val + 1 < t.vertices.length := by rw [PlaneTree.length_vertices, ht]; omega
    let v := t.vertices[a.val + 1]
    have ha : t.vertices[a.val + 1]? = some v := List.getElem?_eq_getElem hb
    rw [ha, Option.map_some] at h
    exact label_of_lookup ht hj hs ha (Option.some.inj h.symm)
  · rintro ⟨b, rfl⟩
    simp [childLabel_lookup]

private theorem cyclicSuccessor_childLabel {n : ℕ} {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (ht : t.size = n + 1) (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (r : Fin s.rootDegree) :
    cyclicSuccessor ((siblingPartition t n).part (childLabel ht hj hs r))
      (childLabel ht hj hs r) =
      childLabel ht hj hs (if h : r.val + 1 < s.rootDegree then ⟨r.val + 1, h⟩
        else ⟨0, Nat.zero_lt_of_lt r.isLt⟩) :=
  cyclicSuccessor_of_childLabels ht hj hs r _ (mem_childLabel_part ht hj hs r)

private theorem chordRelation_child {n : ℕ} {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (ht : t.size = n + 1) (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (r : Fin s.rootDegree) :
    let a := childLabel ht hj hs r
    let b := cyclicSuccessor ((siblingPartition t n).part a) a
    (labelTime a, labelTime b) ∈ lukasiewiczChordRelation t.increments := by
  have hidx : j < t.increments.length := by
    simpa only [PlaneTree.length_increments, PlaneTree.length_vertices] using
      (List.getElem?_eq_some_iff.mp hj).1
  have hval := parent_degree hj hs hidx
  have hf := childIndex_firstHit ht hj hs r
  have hjlt : j < t.increments.length - 1 := by have := hf.1; have := hf.2.1; omega
  dsimp only
  rw [cyclicSuccessor_childLabel ht hj hs r, ← time_childLabel ht hj hs r]
  by_cases h : r.val + 1 < s.rootDegree
  · rw [dite_eq_left h, ← time_childLabel ht hj hs ⟨r.val + 1, h⟩]
    refine ⟨j, r.val + 1, _, _, hjlt, Nat.succ_pos _, ?_, hf, ?_, Or.inl rfl⟩
    · rw [hval]
      exact r.isLt
    · rw [hval, ite_eq_right h.ne]
      exact childIndex_firstHit ht hj hs ⟨r.val + 1, h⟩
  · let r0 : Fin s.rootDegree := ⟨0, Nat.zero_lt_of_lt r.isLt⟩
    rw [dite_eq_right h, ← time_childLabel ht hj hs r0]
    refine ⟨j, r.val + 1, _, _, hjlt, Nat.succ_pos _, ?_, hf, ?_, Or.inl rfl⟩
    · rw [hval]
      exact r.isLt
    · rw [hval, ite_eq_left (show r.val + 1 = s.rootDegree by have := r.isLt; omega)]
      simp [childIndex, r0]

private theorem chordRelation_eq_symmetric {n : ℕ} (t : {t : PlaneTree // t.size = n + 1})
    (p : unitInterval × unitInterval) :
    p ∈ lukasiewiczChordRelation t.val.increments ↔
      p ∈ finiteChordRelation (ofPlaneTree t) ∨
        p.swap ∈ finiteChordRelation (ofPlaneTree t) := by
  constructor
  · rintro ⟨j, r, l, m, hj, hr, hk, hl, hm, hp⟩
    have hb : j < t.val.vertices.length := by
      simpa only [PlaneTree.length_vertices, PlaneTree.length_increments] using
        (show j < t.val.increments.length by omega)
    let u := t.val.vertices[j]
    have hu : t.val.vertices[j]? = some u := List.getElem?_eq_getElem hb
    obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t.val u).mp (List.mem_of_getElem? hu)
    have hidx : j < t.val.increments.length := by omega
    have hval := parent_degree hu hs hidx
    rw [hval] at hk hm
    let a : Fin s.rootDegree := ⟨r - 1, by omega⟩
    have ha : a.val + 1 = r := by dsimp [a]; omega
    have hfirst := childIndex_firstHit t.property hu hs a
    rw [ha] at hfirst
    have hle := firstHit_unique hl hfirst
    have htL : lukasiewiczTime t.val.increments l = labelTime (childLabel t.property hu hs a) := by
      rw [hle, ← ha, time_childLabel]
    have htM : lukasiewiczTime t.val.increments m =
        labelTime (cyclicSuccessor ((siblingPartition t.val n).part
          (childLabel t.property hu hs a)) (childLabel t.property hu hs a)) := by
      rw [cyclicSuccessor_childLabel t.property hu hs a]
      rw [ha]
      by_cases he : r = s.rootDegree
      · rw [ite_eq_left he] at hm
        rw [dite_eq_right (by omega), hm]
        let z : Fin s.rootDegree := ⟨0, by omega⟩
        simpa [childIndex, z] using time_childLabel t.property hu hs z
      · rw [ite_eq_right he] at hm
        rw [dite_eq_left (by omega)]
        let b : Fin s.rootDegree := ⟨r, by omega⟩
        rw [firstHit_unique hm (childIndex_firstHit t.property hu hs b)]
        exact time_childLabel t.property hu hs b
    rw [htL, htM] at hp
    rcases hp with h | h
    · exact Or.inl ⟨childLabel t.property hu hs a, h.symm⟩
    · exact Or.inr ⟨childLabel t.property hu hs a, by rw [h]; rfl⟩
  · have hforward {q : unitInterval × unitInterval}
        (hq : q ∈ finiteChordRelation (ofPlaneTree t)) :
        q ∈ lukasiewiczChordRelation t.val.increments := by
      obtain ⟨a, rfl⟩ := hq
      obtain ⟨j, u, s, hu, hs, r, hr⟩ := exists_childLabel t.property a
      rw [← hr]
      exact chordRelation_child t.property hu hs r
    rintro (hp | hp)
    · exact hforward hp
    · obtain ⟨j, r, l, m, hj, hr, hk, hl, hm, h | h⟩ := hforward hp
      · exact ⟨j, r, l, m, hj, hr, hk, hl, hm,
          Or.inr (by simpa using congrArg Prod.swap h)⟩
      · exact ⟨j, r, l, m, hj, hr, hk, hl, hm,
          Or.inl (by simpa using congrArg Prod.swap h)⟩

private theorem chord_swap (p : unitInterval × unitInterval) :
    chord p.swap.1 p.swap.2 = chord p.1 p.2 := by
  unfold chord
  rw [Prod.fst_swap, Prod.snd_swap, segment_symm ℝ (boundaryPoint p.2 : ℂ)]

/-- The finite partition equals the index-clock coding of its size-`n + 1` tree's
walk ([KortchemskiMarzouk2015NonCrossing] lines 1645--1659). The cyclic child chords include the
last-to-first
edge and the diagonal at the child of a unary vertex. -/
theorem finiteCompacts_eq_lukasiewiczCompacts_equivPlaneTree {n : ℕ}
    (P : NonCrossingPartition n) :
    finiteCompacts P = lukasiewiczCompacts (equivPlaneTree n P).1.increments := by
  let t := equivPlaneTree n P
  conv_lhs => rw [← ofPlaneTree_equivPlaneTree P]
  change finiteCompacts (ofPlaneTree t) = lukasiewiczCompacts t.val.increments
  apply NonemptyCompacts.ext
  change closure (codedSet _) = closure (codedSet _)
  congr 1
  unfold codedSet
  congr 1
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨p, hp, hz⟩
    exact ⟨p, (chordRelation_eq_symmetric t p).mpr (Or.inl hp), hz⟩
  · rintro ⟨p, hp, hz⟩
    rcases (chordRelation_eq_symmetric t p).mp hp with h | h
    · exact ⟨p, h, hz⟩
    · exact ⟨p.swap, h, chord_swap p ▸ hz⟩

private theorem sizeEvent_mass (μ : PMF ℕ) (n : ℕ) (hμ0 : μ 0 ≠ 0) :
    LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent (n + 1)) =
      (μ 0) ^ (n + 1) * (partitionFunction (offspringBlockWeights μ) n : ℝ≥0∞) := by
  simpa only [one_pow, mul_one] using
    bienaymeLaw_sizeEvent_eq μ.toMeasure (offspringBlockWeights μ) (μ 0) 1
      (fun k => by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        simpa using coe_pmf_eq_mul_withUnitLeaf_offspringBlockWeights μ hμ0 k) n

/-- Admissibility of tree size `n + 1` gives the positivity needed by the normalized
finite partition law ([KortchemskiMarzouk2015NonCrossing] lines 1137--1144 and 1382--1385). It
already implies positive
leaf mass because every finite tree has a leaf; `hμ0` is retained to make the
normalized-weight domain explicit in the statement. -/
theorem partitionFunction_offspringBlockWeights_pos (μ : PMF ℕ) (n : ℕ)
    (hμ0 : μ 0 ≠ 0) (hn : Admissible μ (n + 1)) :
    0 < partitionFunction (offspringBlockWeights μ) n := by
  rw [Admissible, sizeEvent_mass μ n hμ0] at hn
  by_contra! h
  have he : partitionFunction (offspringBlockWeights μ) n = 0 := le_antisymm h (by positivity)
  simp [he] at hn

/-- Under positive leaf mass, the finite partition law is defined exactly at
admissible shifted tree sizes ([KortchemskiMarzouk2015NonCrossing] lines 1137--1144, 1382--1385 and
1673--1674). -/
theorem partitionFunction_offspringBlockWeights_pos_iff (μ : PMF ℕ) (n : ℕ)
    (hμ0 : μ 0 ≠ 0) :
    0 < partitionFunction (offspringBlockWeights μ) n ↔ Admissible μ (n + 1) := by
  unfold Admissible
  rw [sizeEvent_mass μ n hμ0]
  simp [pow_ne_zero _ hμ0, pos_iff_ne_zero]

/-- The normalized simply generated partition law pushed through `finiteCompacts`
([KortchemskiMarzouk2015NonCrossing] lines 1137--1140 and 1382--1385). The explicit guard is
partition-function
positivity. There is no fallback. At size zero the empty product gives a singleton
law even when the leaf atom vanishes. -/
def simplyGeneratedNoncrossingPartitionLaw (μ : PMF ℕ) (n : ℕ)
    (hn : 0 < partitionFunction (offspringBlockWeights μ) n) :
    ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨((simplyGeneratedPMF (offspringBlockWeights μ) n hn).map finiteCompacts).toMeasure,
    inferInstance⟩

/-- With positive leaf mass, the sibling-block bijection identifies the normalized
finite partition law with the Bienaymé tree conditioned on size `n + 1`
([KortchemskiMarzouk2015NonCrossing] lines 1137--1144). At `n = 0` this conditions on the one-vertex
tree. -/
theorem toMeasure_map_simplyGeneratedPMF_offspringBlockWeights (μ : PMF ℕ) (n : ℕ)
    (hμ0 : μ 0 ≠ 0) (hn : 0 < partitionFunction (offspringBlockWeights μ) n) :
    ((simplyGeneratedPMF (offspringBlockWeights μ) n hn).map fun P =>
        (equivPlaneTree n P).1.toLocallyFinite).toMeasure =
      (LocallyFinite.bienaymeLaw μ.toMeasure)[|LocallyFinite.sizeEvent (n + 1)] := by
  apply toMeasure_map_simplyGeneratedPMF μ.toMeasure (offspringBlockWeights μ)
    (μ 0) 1 hμ0 (PMF.apply_ne_top _ _) one_ne_zero ENNReal.one_ne_top ?_ n hn
  intro k
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simpa using coe_pmf_eq_mul_withUnitLeaf_offspringBlockWeights μ hμ0 k

private theorem partition_planeTree_measure (μ : PMF ℕ) (n : ℕ)
    (hμ0 : μ 0 ≠ 0) (hn : Admissible μ (n + 1)) :
    letI : MeasurableSpace PlaneTree := planeTreeMeasurableSpace
    ((simplyGeneratedPMF (offspringBlockWeights μ) n
        (partitionFunction_offspringBlockWeights_pos μ n hμ0 hn)).map
      (fun P => (equivPlaneTree n P).1)).toMeasure =
      (exactPlaneTreeLaw μ (n + 1) : Measure PlaneTree) := by
  let : MeasurableSpace PlaneTree := planeTreeMeasurableSpace
  have he := toMeasure_map_simplyGeneratedPMF_offspringBlockWeights μ n hμ0
    (partitionFunction_offspringBlockWeights_pos μ n hμ0 hn)
  rw [← exactTreeLaw_toMeasure μ (n + 1) hn] at he
  change _ = Measure.map finiteTreeOrLeaf _
  rw [← he, PMF.toMeasure_map _ _ measurable_finiteTreeOrLeaf, PMF.map_comp]
  congr 2
  funext P
  exact (finiteTreeOrLeaf_toLocallyFinite _).symm

/-- The scaled Łukasiewicz path has the exact size-`n + 1` conditioned walk law
([KortchemskiMarzouk2015NonCrossing] lines 1673--1684). The exact equality uses the library's
full-word clock and
size-indexed norming `B (n + 1)`. If `B (n + 1) = 0`, both laws concentrate on
the zero path by totalized division. Admissibility already implies positive leaf mass
because every finite tree has a leaf; `hμ0` is retained to make the normalized-weight
domain explicit in the statement. -/
theorem map_stepPath_simplyGeneratedPMF_offspringBlockWeights (μ : PMF ℕ)
    (B : ℕ → ℝ) (n : ℕ) (hμ0 : μ 0 ≠ 0) (hn : Admissible μ (n + 1)) :
    ((simplyGeneratedPMF (offspringBlockWeights μ) n
        (partitionFunction_offspringBlockWeights_pos μ n hμ0 hn)).map fun P =>
          stepPath (equivPlaneTree n P).1.increments (B (n + 1))).toMeasure =
      (DiscreteBridge.exactWalkLaw μ B (n + 1) hn : Measure (D 1 ℝ)) := by
  let : MeasurableSpace PlaneTree := planeTreeMeasurableSpace
  let p := simplyGeneratedPMF (offspringBlockWeights μ) n
    (partitionFunction_offspringBlockWeights_pos μ n hμ0 hn)
  have hp := partition_planeTree_measure μ n hμ0 hn
  let f : PlaneTree → D 1 ℝ := fun t => stepPath t.increments (B (n + 1))
  let g : NonCrossingPartition n → PlaneTree := fun P => (equivPlaneTree n P).1
  change (p.map (f ∘ g)).toMeasure = _
  rw [← PMF.map_comp, ← PMF.toMeasure_map _ _ measurable_from_top, hp]
  exact congrArg ProbabilityMeasure.toMeasure (map_stepPath_exactPlaneTreeLaw hn)

/-- The compact finite law is the index-clock coding of the exact plane-tree law
at size `n + 1` ([KortchemskiMarzouk2015NonCrossing] lines 1137--1144 and 1645--1659). Admissibility
gives genuine
size conditioning, and the tree measure uses the supplier's discrete sigma-algebra.
It already implies positive leaf mass because every finite tree has a leaf; `hμ0` is
retained to make the normalized-weight domain explicit in the statement. -/
theorem simplyGeneratedNoncrossingPartitionLaw_eq_map_lukasiewiczCompacts (μ : PMF ℕ)
    (n : ℕ) (hμ0 : μ 0 ≠ 0) (hn : Admissible μ (n + 1)) :
    letI : MeasurableSpace PlaneTree := planeTreeMeasurableSpace
    (simplyGeneratedNoncrossingPartitionLaw μ n
        (partitionFunction_offspringBlockWeights_pos μ n hμ0 hn) :
      Measure (NonemptyCompacts ClosedDisk)) =
        (exactPlaneTreeLaw μ (n + 1) : Measure PlaneTree).map
          (fun t => lukasiewiczCompacts t.increments) := by
  let : MeasurableSpace PlaneTree := planeTreeMeasurableSpace
  let p := simplyGeneratedPMF (offspringBlockWeights μ) n
    (partitionFunction_offspringBlockWeights_pos μ n hμ0 hn)
  change (p.map finiteCompacts).toMeasure = _
  rw [← partition_planeTree_measure μ n hμ0 hn, PMF.toMeasure_map _ _ measurable_from_top,
    PMF.map_comp]
  congr 2
  funext P
  exact finiteCompacts_eq_lukasiewiczCompacts_equivPlaneTree P

private theorem parent_closing {t s : PlaneTree} {u : List ℕ} {j : ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (hk : 0 < s.rootDegree) :
    IsClosingPair t.increments j (childIndex j s s.rootDegree) := by
  have hi : j < t.increments.length := by
    simpa only [PlaneTree.length_increments, PlaneTree.length_vertices] using
      (List.getElem?_eq_some_iff.mp hj).1
  have hg := parent_increment hj hs
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hg
  have hstep := List.sum_take_succ t.increments j hi
  rw [hg] at hstep
  obtain ⟨hl, hbefore⟩ := child_level hj hs hk (le_refl _)
  change (t.increments.take (childIndex j s s.rootDegree)).sum =
    (t.increments.take (j + 1)).sum - (s.rootDegree - 1 : ℕ) at hl
  have hb := (List.getElem?_eq_some_iff.mp (child_lookup hj hs hk (le_refl _))).1
  rw [PlaneTree.length_vertices, ← PlaneTree.length_increments] at hb
  have he : (t.increments.take (childIndex j s s.rootDegree)).sum =
      (t.increments.take j).sum := by omega
  refine ⟨by simp [childIndex], by omega, he, ?_⟩
  intro i hi' hil
  rw [hl]
  exact hbefore i hi' hil

private theorem exists_closingChord (t : PlaneTree) {j : ℕ}
    (hj : j < t.increments.length) (h : t.increments[j] ≠ -1) :
    ∃ m, IsClosingPair t.increments j m ∧
      (indexTime (t.increments.length - 1) (j + 1),
       indexTime (t.increments.length - 1) m) ∈ lukasiewiczChordRelation t.increments := by
  have hb : j < t.vertices.length := by
    simpa only [PlaneTree.length_increments, PlaneTree.length_vertices] using hj
  let u := t.vertices[j]
  have hu : t.vertices[j]? = some u := List.getElem?_eq_getElem hb
  obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t u).mp (List.mem_of_getElem? hu)
  have hg := parent_increment hu hs
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hg
  have hk : 0 < s.rootDegree := by omega
  have hp := parent_closing hu hs hk
  let r : Fin s.rootDegree := ⟨s.rootDegree - 1, by omega⟩
  let n := t.size - 1
  have ht : t.size = n + 1 := by dsimp [n]; have := t.size_pos; omega
  have hr : r.val + 1 = s.rootDegree := by dsimp [r]; omega
  have hch := childIndex_firstHit ht hu hs r
  rw [hr] at hch
  refine ⟨_, hp, j, s.rootDegree, _, j + 1, ?_, hk, ?_, hch, ?_, Or.inr rfl⟩
  · have := hp.1
    have := hp.2.1
    omega
  · rw [parent_degree hu hs hj]
  · rw [parent_degree hu hs hj, ite_eq_left rfl]

private theorem successor_unique {x : List ℤ} {l a b : ℕ}
    (ha : IsLevelSuccessor x l a) (hb : IsLevelSuccessor x l b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (hb.2.2 a ha.1 h ha.2.1).elim
  · exact h
  · exact (ha.2.2 b hb.1 h hb.2.1).elim

private theorem children_successor {t s : PlaneTree} {u : List ℕ} {j r : ℕ}
    (hj : t.vertices[j]? = some u) (hs : t.fringe? u = some s)
    (hr : 1 ≤ r) (hk : r < s.rootDegree) :
    IsLevelSuccessor t.increments (childIndex j s r) (childIndex j s (r + 1)) := by
  have hlt := childIndex_lt hj hs hr (Nat.lt_succ_self r) (Nat.succ_le_of_lt hk)
  obtain ⟨hstart, _⟩ := child_level hj hs hr hk.le
  obtain ⟨hend, hbefore⟩ :=
    child_level hj hs (r := r + 1) (Nat.succ_pos r) (Nat.succ_le_of_lt hk)
  have he : t.lukasiewicz (childIndex j s (r + 1)) =
      t.lukasiewicz (childIndex j s r) - 1 := by omega
  refine ⟨hlt.le, he, ?_⟩
  intro m hm hml hEq
  have hjm : j + 1 ≤ m := (show j + 1 ≤ childIndex j s r by simp [childIndex]).trans hm
  have hbefore' := hbefore m hjm hml
  change t.lukasiewicz m = t.lukasiewicz (childIndex j s r) - 1 at hEq
  omega

/-- Take the earliest vertex at the successor's level whose fringe still contains the initial
vertex. That earliest vertex has a next sibling, since a last child has the same level as its
parent and permits extending the interval to the parent. -/
private theorem chord_of_successor_above {t : PlaneTree} {a l m : ℕ} (ha : a ≤ l)
    (hdrop : (t.increments.take a).sum < (t.increments.take l).sum)
    (hm : m ≤ t.increments.length) (hm' : IsLevelSuccessor t.increments l m) :
    ∃ i, a < i ∧ i ≤ l ∧ i ≤ t.increments.length - 1 ∧ m ≤ t.increments.length - 1 ∧
      (indexTime (t.increments.length - 1) i, indexTime (t.increments.length - 1) m) ∈
        lukasiewiczChordRelation t.increments := by
  classical
  let W := t.lukasiewicz
  let A := fun i => i ≤ l ∧ W i = W l ∧ ∀ k, i ≤ k → k ≤ l → W l ≤ W k
  have hA : ∃ i, A i := ⟨l, le_rfl, rfl, fun k hk hk' => (hk.antisymm hk') ▸ le_rfl⟩
  let i := Nat.find hA
  have hi : A i := Nat.find_spec hA
  have hai : a < i := by
    by_contra! h
    exact hdrop.not_ge (hi.2.2 a h ha)
  have hlm : l < m := by
    have he := hm'.2.1
    rcases hm'.1.lt_or_eq with h | rfl
    · exact h
    · omega
  have hin : i - 1 < t.size - 1 := by
    rw [PlaneTree.length_increments] at hm
    have := hi.1
    omega
  let b : Fin (t.size - 1) := ⟨i - 1, hin⟩
  have ht : t.size = t.size - 1 + 1 := by have := t.size_pos; omega
  obtain ⟨j, u, s, hj, hs, r, hr⟩ := exists_childLabel ht b
  have hir : childIndex j s (r.val + 1) = i := by
    rw [← childLabel_succ ht hj hs r, hr]
    change i - 1 + 1 = i
    omega
  have hjlt : j < i := by
    have h := childIndex_firstHit ht hj hs r
    rw [hir] at h
    exact h.1
  have hnonlast : r.val + 1 < s.rootDegree := by
    by_contra! h
    have he : r.val + 1 = s.rootDegree := Nat.le_antisymm r.isLt h
    have hc := parent_closing hj hs (Nat.zero_lt_of_lt r.isLt)
    rw [← he, hir] at hc
    apply Nat.find_min hA hjlt
    have hW : W j = W l := hc.2.2.1.symm.trans hi.2.1
    refine ⟨hjlt.le.trans hi.1, hW, ?_⟩
    intro k hkj hkl
    rcases hkj.eq_or_lt with rfl | hkj
    · exact hW.ge
    rcases lt_or_ge k i with hki | hik
    · exact hi.2.1.ge.trans (hc.2.2.2 k hkj hki).le
    · exact hi.2.2 k hik hkl
  let r' : Fin s.rootDegree := ⟨r.val + 1, hnonlast⟩
  have hsucc := children_successor hj hs (r := r.val + 1) (Nat.succ_pos _) hnonlast
  rw [hir] at hsucc
  have him : IsLevelSuccessor t.increments i m := by
    change l ≤ m ∧ W m = W l - 1 ∧ ∀ k, l ≤ k → k < m → W k ≠ W l - 1 at hm'
    change i ≤ m ∧ W m = W i - 1 ∧ ∀ k, i ≤ k → k < m → W k ≠ W i - 1
    refine ⟨hi.1.trans hlm.le, by rw [hi.2.1, hm'.2.1], ?_⟩
    rw [hi.2.1]
    intro k hik hkm
    rcases le_or_gt k l with hk | hk
    · have hge := hi.2.2 k hik hk
      omega
    · exact hm'.2.2 k hk.le hkm
  have hmi := successor_unique him hsucc
  have hbound := childIndex_firstHit ht hj hs r'
  change IsLukasiewiczChildIndex t.increments j (r.val + 1 + 1)
    (childIndex j s (r.val + 1 + 1)) at hbound
  rw [← hmi] at hbound
  refine ⟨i, hai, hi.1, by have := hbound.2.1; omega, hbound.2.1, ?_⟩
  have hChord := chordRelation_child ht hj hs r
  dsimp only at hChord
  rw [cyclicSuccessor_childLabel ht hj hs r, dite_eq_left hnonlast,
    ← time_childLabel ht hj hs r, ← time_childLabel ht hj hs r', hir] at hChord
  rwa [← hmi] at hChord

private def augmentedChildRelation (x : List ℤ) : Set (unitInterval × unitInterval) :=
  lukasiewiczChordRelation x ∪ vertexDiagonals x

private theorem augmentedChildRelation_symm (x : List ℤ) (p : unitInterval × unitInterval)
    (hp : p ∈ augmentedChildRelation x) : p.swap ∈ augmentedChildRelation x := by
  rcases hp with ⟨j, r, a, b, hj, hr, hk, ha, hb, h | h⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨j, r, a, b, hj, hr, hk, ha, hb, Or.inr (congrArg Prod.swap h)⟩
  · exact Or.inl ⟨j, r, a, b, hj, hr, hk, ha, hb, Or.inl (congrArg Prod.swap h)⟩
  · exact Or.inr ⟨i, rfl⟩

private theorem augmentedChildRelation_compacts (t : PlaneTree) :
    codedCompactsOfRelation (augmentedChildRelation t.increments) =
      lukasiewiczCompacts t.increments := by
  let n := t.size - 1
  let u : {u : PlaneTree // u.size = n + 1} :=
    ⟨t, by dsimp [n]; have := t.size_pos; omega⟩
  apply NonemptyCompacts.ext
  change closure (codedSet (augmentedChildRelation t.increments)) =
    closure (codedSet (lukasiewiczChordRelation t.increments))
  congr 1
  ext z
  simp only [codedSet, Set.mem_union, Set.mem_iUnion, augmentedChildRelation]
  constructor
  · rintro (hz | ⟨p, hp | ⟨i, rfl⟩, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨p, hp, hz⟩
    by_cases h : i.val = 0
    · left
      have ht : indexTime (t.increments.length - 1) i.val = 0 := by
        apply Subtype.ext
        simp [indexTime, h]
      simpa only [ht] using hz
    have hd : t.size = n + 1 := u.property
    have hi : i.val < n + 1 := by
      simpa only [PlaneTree.length_increments, hd] using i.isLt
    let a : Fin n := ⟨i.val - 1, by omega⟩
    have ht : indexTime (t.increments.length - 1) i.val = labelTime a := by
      have he : a.val + 1 = i.val := by dsimp [a]; omega
      change lukasiewiczTime t.increments i.val = labelTime a
      rw [← he]
      exact time_label u.property a
    let b := cyclicSuccessor ((ofPlaneTree u).1.part a) a
    have hpair := (chordRelation_eq_symmetric u (labelTime a, labelTime b)).mpr
      (Or.inl ⟨a, rfl⟩)
    refine Or.inr ⟨_, hpair, ?_⟩
    change z ∈ chord (indexTime (t.increments.length - 1) i.val)
      (indexTime (t.increments.length - 1) i.val) at hz
    rw [ht] at hz
    have hpoint : z = boundaryPoint (labelTime a) := by
      apply Subtype.ext
      simpa [chord] using hz
    rw [hpoint]
    exact left_mem_segment ℝ _ _
  · rintro (hz | ⟨p, hp, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨p, Or.inl hp, hz⟩

private theorem nonCrossingPair_swap_left (p q : unitInterval × unitInterval) :
    NonCrossingPair p.swap q ↔ NonCrossingPair p q := by
  have he : openChord p.swap.1 p.swap.2 = openChord p.1 p.2 := by
    unfold openChord
    rw [Prod.fst_swap, Prod.snd_swap, openSegment_symm ℝ (boundaryPoint p.2 : ℂ)]
  unfold NonCrossingPair
  rw [chord_swap, he]

private theorem nonCrossingFamily_augmentedChildRelation (t : PlaneTree) :
    NonCrossingFamily (augmentedChildRelation t.increments) := by
  let u : {u : PlaneTree // u.size = (t.size - 1) + 1} :=
    ⟨t, by have := t.size_pos; omega⟩
  have hn := nonCrossingFamily_finiteChordRelation (ofPlaneTree u)
  intro p hp q hq
  rcases hp with hp | ⟨i, rfl⟩
  · rcases hq with hq | ⟨i, rfl⟩
    · rcases (chordRelation_eq_symmetric u p).mp hp with hp | hp
      · rcases (chordRelation_eq_symmetric u q).mp hq with hq | hq
        · exact hn _ hp _ hq
        · exact ((nonCrossingPair_swap_left q p).mp (hn _ hp _ hq).symm).symm
      · apply (nonCrossingPair_swap_left p q).mp
        rcases (chordRelation_eq_symmetric u q).mp hq with hq | hq
        · exact hn _ hp _ hq
        · exact ((nonCrossingPair_swap_left q p.swap).mp (hn _ hp _ hq).symm).symm
    · exact (nonCrossingPair_diag _ p).symm
  · exact nonCrossingPair_diag _ q

private theorem sorted_child_times (x : List ℤ) {l m : ℕ} (h : l ≤ m)
    {p : unitInterval × unitInterval}
    (hp : p = (lukasiewiczTime x l, lukasiewiczTime x m) ∨
      p = (lukasiewiczTime x m, lukasiewiczTime x l)) :
    min p.1 p.2 = indexTime (x.length - 1) l ∧
      max p.1 p.2 = indexTime (x.length - 1) m := by
  have hle : lukasiewiczTime x l ≤ lukasiewiczTime x m :=
    Set.monotone_projIcc zero_le_one
      (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))
  rcases hp with rfl | rfl
  · exact ⟨min_eq_left hle, max_eq_right hle⟩
  · exact ⟨min_eq_right hle, max_eq_left hle⟩

private theorem child_relation_interval (t : PlaneTree) (p : unitInterval × unitInterval)
    (hp : p ∈ augmentedChildRelation t.increments) :
    ∃ j l m, IsChildInterval t.increments j l m ∧
      min p.1 p.2 = indexTime (t.increments.length - 1) l ∧
      max p.1 p.2 = indexTime (t.increments.length - 1) m := by
  rcases hp with ⟨j, r, l, m, hj, hr, hk, hl, hm, hp⟩ | ⟨i, rfl⟩
  · have hb : j < t.vertices.length := by
      rw [PlaneTree.length_vertices, ← PlaneTree.length_increments]
      omega
    let u := t.vertices[j]
    have hu : t.vertices[j]? = some u := List.getElem?_eq_getElem hb
    obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t u).mp (List.mem_of_getElem? hu)
    have hval := parent_degree hu hs (by omega)
    rw [hval] at hk hm
    let n := t.size - 1
    have ht : t.size = n + 1 := by dsimp [n]; have := t.size_pos; omega
    let a : Fin s.rootDegree := ⟨r - 1, by omega⟩
    have ha : a.val + 1 = r := by dsimp [a]; omega
    have hf := childIndex_firstHit ht hu hs a
    rw [ha] at hf
    have hL := firstHit_unique hl hf
    by_cases h : r = s.rootDegree
    · rw [ite_eq_left h] at hm
      subst m
      have hc := parent_closing hu hs (show 0 < s.rootDegree by omega)
      rw [← h, ← hL] at hc
      refine ⟨j, j + 1, l, ⟨Nat.le_succ _, hc.1, hc.2.1, le_rfl, ?_, ?_⟩,
        sorted_child_times _ hc.1 (hp.elim Or.inr Or.inl)⟩
      · intro i hi hil
        rcases hi.eq_or_lt with rfl | hi
        · exact hc.2.2.1.le
        rcases hil.lt_or_eq with hil | rfl
        · exact (hc.2.2.2 i hi hil).le
        · exact le_rfl
      · have := hc.2.2.1
        omega
    · rw [ite_eq_right h] at hm
      let b : Fin s.rootDegree := ⟨r, by omega⟩
      have hM := firstHit_unique hm (childIndex_firstHit ht hu hs b)
      have hsuc := children_successor hu hs hr (lt_of_le_of_ne hk h)
      change IsLevelSuccessor t.increments (childIndex j s r)
        (childIndex j s (r + 1)) at hsuc
      rw [← hL, ← hM] at hsuc
      refine ⟨l, l, m, ⟨le_rfl, hsuc.1, hm.2.1, Nat.le_succ _, ?_, ?_⟩,
        sorted_child_times _ hsuc.1 hp⟩
      · exact fun i hi him => prefix_ge_of_levelSuccessor t.isTreeExcursion_increments.1
          (hm.2.1.trans (Nat.sub_le _ _)) hsuc hi him
      · have := hsuc.2.1
        omega
  · refine ⟨i.val, i.val, i.val, ⟨le_rfl, le_rfl, by have := i.isLt; omega,
      Nat.le_succ _, ?_, by omega⟩, min_self _, max_self _⟩
    intro m hm hm'
    rw [hm.antisymm hm']

private theorem tendsto_partition_of_walkLimit
    {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (hB : StableDomain μ α B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k + 1))
    (hmeas : AEMeasurable cadlagCompacts (levyExcLaw α : Measure (D 1 ℝ)))
    (hdet : ∀ᵐ Z ∂(levyExcLaw α : Measure (D 1 ℝ)),
      ∀ T : ℕ → PlaneTree, (∀ k, (T k).size = q k + 1) →
        Tendsto (fun k => stepPath (T k).increments (B (q k + 1))) atTop (𝓝 Z) →
        Tendsto (fun k => lukasiewiczCompacts (T k).increments) atTop (𝓝 (cadlagCompacts Z))) :
    Tendsto (fun k => simplyGeneratedNoncrossingPartitionLaw μ (q k)
      (partitionFunction_offspringBlockWeights_pos μ (q k)
        (hB.critical.apply_zero_ne_zero hB.nondegenerate) (hq k))) atTop
      (𝓝 (stableLaminationLaw α)) := by
  let : MeasurableSpace PlaneTree := planeTreeMeasurableSpace
  let P (k : ℕ) := exactPlaneTreeLaw μ (q k + 1)
  have hsize k : ∀ᵐ τ ∂(P k : Measure PlaneTree), τ.size = q k + 1 := by
    change ∀ᵐ τ ∂(exactPlaneTreeLaw μ (q k + 1) : Measure PlaneTree), τ.size = q k + 1
    rw [exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
      ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable MeasurableSet.of_discrete]
    exact (ae_exactTreeLaw_finite_size (hq k)).mono fun _ ht => ht.2
  obtain ⟨T, Z, hT, hZ, hTlaw, hZlaw, hconv⟩ :=
    exists_supported_walk_coupling P (levyExcLaw α) (fun k => q k + 1)
      (fun k => B (q k + 1)) (fun k => (hB.pos _ (Nat.succ_pos (q k))).ne') hsize
      (tendsto_exactPlaneTree_stepPath hB ((tendsto_add_atTop_nat 1).comp hqtop) hq)
  let f := fun t : PlaneTree => lukasiewiczCompacts t.increments
  have hf : Measurable f := measurable_from_top
  have hmeas' : AEMeasurable cadlagCompacts (Measure.map Z (volume : Measure unitInterval)) :=
    hZlaw ▸ hmeas
  apply ConditionedDissection.tendsto_of_compact_sample_laws
    (Y := fun n => f ∘ T n) (V := cadlagCompacts ∘ Z)
    (fun n => (hf.comp (hT n)).aemeasurable) (hmeas'.comp_aemeasurable hZ.aemeasurable)
  · intro n
    rw [← Measure.map_map hf (hT n), hTlaw n]
    exact (simplyGeneratedNoncrossingPartitionLaw_eq_map_lukasiewiczCompacts μ (q n)
      (hB.critical.apply_zero_ne_zero hB.nondegenerate) (hq n)).symm
  · rw [← hmeas'.map_map_of_aemeasurable hZ.aemeasurable, hZlaw,
      stableLaminationLaw, ProbabilityMeasure.toMeasure_map]
  · rw [← hZlaw] at hdet
    filter_upwards [hconv, ae_of_ae_map hZ.aemeasurable hdet] with ω hω hgood
    exact hgood (fun n => T n ω) hω.1 hω.2

private theorem tendsto_wordLengths {T : ℕ → PlaneTree} {q : ℕ → ℕ}
    (hsize : ∀ n, (T n).size = q n + 1) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => (T n).increments.length) atTop atTop := by
  simpa only [PlaneTree.length_increments, hsize, Function.comp_def] using
    (tendsto_add_atTop_nat 1).comp hq

/-- [KortchemskiMarzouk2015NonCrossing] lines 1381--1388, ordinary stable case: along admissible
sizes the compact
simply generated partitions converge weakly in the Hausdorff topology to the
ordinary stable lamination. [KortchemskiMarzouk2015NonCrossing] lines 1673--1684 prescribe the
size-`n + 1`
conditioned walk used in the proof. -/
theorem tendsto_simplyGeneratedNoncrossingPartitionLaw_stable
    {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (hB : StableDomain μ α B)
    (hα : α < 2) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k + 1)) :
    Tendsto (fun k => simplyGeneratedNoncrossingPartitionLaw μ (q k)
      (partitionFunction_offspringBlockWeights_pos μ (q k)
        (hB.critical.apply_zero_ne_zero hB.nondegenerate) (hq k))) atTop
      (𝓝 (stableLaminationLaw α)) := by
  have hθ : 1 < α ∧ α < 2 := ⟨hB.alpha_mem.1, hα⟩
  apply tendsto_partition_of_walkLimit hB hqtop hq (aemeasurable_cadlagCompacts_levyExcLaw hθ)
  filter_upwards [levyExcLaw_endpoints_pos hB.alpha_mem,
    ae_leftLim_le_levyExcLaw hB.alpha_mem, ae_stableLaminationRegularity_levyExcLaw hθ]
    with Z hend hjump hreg T hT hwalk
  have hnorm : Tendsto (fun n => 1 / B (q n + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp ((Scalar.tendsto_atTop hB).comp
        ((tendsto_add_atTop_nat 1).comp hqtop))
  have hdiagonal (s : unitInterval) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∃ p ∈ augmentedChildRelation (T n).increments, dist (s, s) p < ε := by
    filter_upwards [approx_vertexDiagonals (tendsto_wordLengths hT hqtop) s hε] with n hn
    obtain ⟨p, hp, hd⟩ := hn
    exact ⟨p, Or.inr hp, hd⟩
  have hlim := tendsto_childRelations_stable Z (fun n => (T n).increments)
    (fun n => B (q n + 1)) (fun n => (T n).isTreeExcursion_increments)
    (fun n => hB.pos _ (Nat.succ_pos (q n))) hwalk (tendsto_wordLengths hT hqtop) hnorm
    hend.1 hend.2.2.1 hend.2.1 hjump hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2.1 hreg.2.2.2.2
    hdiagonal (fun n => augmentedChildRelation_symm (T n).increments)
    (fun n j hj hn => by
      obtain ⟨m, hm, hp⟩ := exists_closingChord (T n) hj hn
      exact ⟨m, hm, Or.inl hp⟩)
    (fun n => child_relation_interval (T n))
  exact hlim.congr fun n => augmentedChildRelation_compacts (T n)

/-- [KortchemskiMarzouk2015NonCrossing] lines 1381--1388 and 1671--1684, Brownian endpoint: the same
finite compact
laws along admissible sizes converge weakly for Hausdorff distance to Aldous'
Brownian triangulation, again through the size-`n + 1` conditioned walk. -/
theorem tendsto_simplyGeneratedNoncrossingPartitionLaw_brownian
    {μ : PMF ℕ} {B : ℕ → ℝ} (hB : StableDomain μ 2 B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k + 1)) :
    Tendsto (fun k => simplyGeneratedNoncrossingPartitionLaw μ (q k)
      (partitionFunction_offspringBlockWeights_pos μ (q k)
        (hB.critical.apply_zero_ne_zero hB.nondegenerate) (hq k))) atTop
      (𝓝 brownianTriangulationLaw) := by
  rw [← stableLaminationLaw_two]
  apply tendsto_partition_of_walkLimit hB hqtop hq aemeasurable_cadlagCompacts_levyExcLaw_two
  obtain ⟨g, -, -, hgood⟩ := ConditionedDissection.exists_brownian_path_section
  filter_upwards [hgood] with Z hZ T hT hwalk
  obtain ⟨heq, hf, hloop, hmin⟩ := hZ
  let f := Real.sqrt 2 • g Z
  have hwalk' : Tendsto (fun k => stepPath (T k).increments (B (q k + 1))) atTop
      (𝓝 (ofContinuous (T := 1) f)) := heq ▸ hwalk
  have hdiagonal (s : unitInterval) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∃ p ∈ augmentedChildRelation (T n).increments, dist (s, s) p < ε := by
    filter_upwards [approx_vertexDiagonals (tendsto_wordLengths hT hqtop) s hε] with n hn
    obtain ⟨p, hp, hd⟩ := hn
    exact ⟨p, Or.inr hp, hd⟩
  rw [heq, cadlagCompacts_ofContinuous_of_regular _ hf.1 hloop hmin]
  have hlim := tendsto_childRelations_brownian f (fun n => (T n).increments)
    (fun n => B (q n + 1)) (fun n => (T n).isTreeExcursion_increments)
    (fun n => hB.pos _ (Nat.succ_pos (q n))) hwalk' (tendsto_wordLengths hT hqtop)
    hf.1 hloop hmin hdiagonal (fun n => augmentedChildRelation_symm (T n).increments)
    (fun n => nonCrossingFamily_augmentedChildRelation (T n))
    (fun n _ _ _ ha hdrop hm hsucc => by
      obtain ⟨i, hi, hil, hib, hmb, hp⟩ := chord_of_successor_above (t := T n) ha hdrop hm hsucc
      exact ⟨i, hi, hil, hib, hmb, Or.inl hp⟩)
  exact hlim.congr fun n => augmentedChildRelation_compacts (T n)

private def fixtureHit (x : List ℤ) (j r i : ℕ) : Prop :=
  let level := (x.take (j + 1)).sum - (r - 1 : ℕ)
  j + 1 ≤ i ∧ i ≤ x.length - 1 ∧ (x.take i).sum = level ∧
    ∀ m : Fin x.length, j + 1 ≤ m.val → m.val < i → (x.take m.val).sum ≠ level

@[instance_reducible]
private def fixtureHitDecidable (x : List ℤ) (j r i : ℕ) : Decidable (fixtureHit x j r i) := by
  unfold fixtureHit
  infer_instance

attribute [local instance] fixtureHitDecidable

private theorem fixtureHit_iff (x : List ℤ) (j r i : ℕ) :
    fixtureHit x j r i ↔ IsLukasiewiczChildIndex x j r i := by
  constructor
  · intro ⟨hj, hi, he, h⟩
    exact ⟨hj, hi, he, fun m hm hmi => h ⟨m, by omega⟩ hm hmi⟩
  · intro ⟨hj, hi, he, h⟩
    exact ⟨hj, hi, he, fun m hm hmi => h m.val hm hmi⟩

private def fixtureEdge (x : List ℤ) (j r l m : Fin x.length) : Prop :=
  let k := (x[j.val]! + 1).toNat
  j.val < x.length - 1 ∧ 1 ≤ r.val ∧ r.val ≤ k ∧ fixtureHit x j.val r.val l.val ∧
    (if r.val = k then m.val = j.val + 1 else fixtureHit x j.val (r.val + 1) m.val)

@[instance_reducible]
private def fixtureEdgeDecidable (x : List ℤ) (j r l m : Fin x.length) :
    Decidable (fixtureEdge x j r l m) := by
  by_cases h : r.val = (x[j.val]! + 1).toNat
  · simp only [fixtureEdge, h, ite_true]
    infer_instance
  · simp only [fixtureEdge, h, ite_false]
    infer_instance

attribute [local instance] fixtureEdgeDecidable

private def fixtureCompacts (x : List ℤ) (edges : List (Fin x.length × Fin x.length)) :
    NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation
    ((fun (p : Fin x.length × Fin x.length) => (lukasiewiczTime x p.1, lukasiewiczTime x p.2)) ''
      {p | p ∈ edges})

private theorem fixture_computes (x : List ℤ) (edges : List (Fin x.length × Fin x.length))
    (hdeg : ∀ j : Fin x.length, (x[j.val]! + 1).toNat < x.length)
    (hedges : ∀ l m : Fin x.length, (l, m) ∈ edges ↔
      ∃ j r : Fin x.length, fixtureEdge x j r l m ∨ fixtureEdge x j r m l) :
    lukasiewiczCompacts x = fixtureCompacts x edges := by
  unfold lukasiewiczCompacts fixtureCompacts
  congr 1
  ext p
  constructor
  · rintro ⟨j, r, l, m, hj, hr, hk, hl, hm, hp⟩
    let j' : Fin x.length := ⟨j, by omega⟩
    let r' : Fin x.length := ⟨r, hk.trans_lt (hdeg j')⟩
    let l' : Fin x.length := ⟨l, by have := hl.1; have := hl.2.1; omega⟩
    have hmb : m < x.length := by
      split_ifs at hm
      · omega
      · have := hm.2.1
        omega
    let m' : Fin x.length := ⟨m, hmb⟩
    have h : fixtureEdge x j' r' l' m' := by
      refine ⟨hj, hr, hk, (fixtureHit_iff _ _ _ _).mpr hl, ?_⟩
      change (if r = (x[j]! + 1).toNat then m = j + 1 else fixtureHit x j (r + 1) m)
      split_ifs at hm ⊢
      · exact hm
      · exact (fixtureHit_iff _ _ _ _).mpr hm
    rcases hp with rfl | rfl
    · exact ⟨(l', m'), (hedges l' m').mpr ⟨j', r', Or.inl h⟩, rfl⟩
    · exact ⟨(m', l'), (hedges m' l').mpr ⟨j', r', Or.inr h⟩, rfl⟩
  · rintro ⟨⟨l, m⟩, hp, rfl⟩
    obtain ⟨j, r, h | h⟩ := (hedges l m).mp hp
    · obtain ⟨hj, hr, hk, hl, hm⟩ := h
      refine ⟨j.val, r.val, l.val, m.val, hj, hr, hk,
        (fixtureHit_iff _ _ _ _).mp hl, ?_, Or.inl rfl⟩
      split_ifs at hm ⊢
      · exact hm
      · exact (fixtureHit_iff _ _ _ _).mp hm
    · obtain ⟨hj, hr, hk, hl, hm⟩ := h
      refine ⟨j.val, r.val, m.val, l.val, hj, hr, hk,
        (fixtureHit_iff _ _ _ _).mp hl, ?_, Or.inr rfl⟩
      split_ifs at hm ⊢
      · exact hm
      · exact (fixtureHit_iff _ _ _ _).mp hm

private theorem fixture_unary :
    lukasiewiczCompacts [0, 0, -1] = fixtureCompacts [0, 0, -1] [(1, 1), (2, 2)] :=
  fixture_computes _ _ (by decide) (by decide)

private theorem fixture_ternary :
    lukasiewiczCompacts [2, -1, -1, -1] =
      fixtureCompacts [2, -1, -1, -1] [(1, 2), (2, 3), (3, 1), (2, 1), (3, 2), (1, 3)] :=
  fixture_computes _ _ (by decide) (by decide)

private theorem fixture_twoBranches :
    lukasiewiczCompacts [1, 0, -1, 0, -1] =
      fixtureCompacts [1, 0, -1, 0, -1] [(1, 3), (3, 1), (2, 2), (4, 4)] :=
  fixture_computes _ _ (by decide) (by decide)

private theorem fixture_leaf : (lukasiewiczCompacts [-1] : Set ClosedDisk) = {boundaryPoint 0} := by
  rw [fixture_computes [-1] [] (by decide) (by decide)]
  change closure (codedSet _) = _
  have he : (fun p : Fin ([-1] : List ℤ).length × Fin ([-1] : List ℤ).length =>
      (lukasiewiczTime [-1] p.1, lukasiewiczTime [-1] p.2)) '' {p | p ∈ ([] : List _)} = ∅ := by
    simp
  rw [he]
  have hpoint : chord 0 0 = {boundaryPoint 0} := by
    ext z
    simp [chord, Subtype.ext_iff]
  simp [codedSet, hpoint]

end

end BGW.Laminations
