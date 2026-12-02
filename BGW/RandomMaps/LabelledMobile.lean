/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.LabelledMobileAuxBase
public import BGW.RandomMaps.LabelledMobileAuxContour
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Fin.Rotate
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxFaces
import all BGW.RandomMaps.LabelledMobileAuxBlackVisits
import all BGW.RandomMaps.LabelledMobileAuxBridgeLaw
import all BGW.RandomMaps.LabelledMobileAuxForward
import all BGW.RandomMaps.LabelledMobileAuxGeometry
import all BGW.RandomMaps.LabelledMobileAuxCanonicalGeometry
import all BGW.RandomMaps.LabelledMobileAuxTreeTraversal
import all BGW.RandomMaps.LabelledMobileAuxInverseContour
import all BGW.RandomMaps.LabelledMobileAuxContourEnumeration
import all BGW.RandomMaps.LabelledMobileAuxInverseCounts
import all BGW.RandomMaps.LabelledMobileAuxWhite
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxReinsertion
import all BGW.RandomMaps.LabelledMobileAuxOrientation
import all BGW.RandomMaps.LabelledMobileAuxContourLabels
import all BGW.RandomMaps.LabelledMobileAuxDFSLabels
import all BGW.RandomMaps.LabelledMobileAuxForwardFaces
import all BGW.RandomMaps.LabelledMobileAuxForwardContour
import all BGW.RandomMaps.LabelledMobileAuxForwardTree
import all BGW.RandomMaps.LabelledMobileAuxReinsertRotation
import all BGW.RandomMaps.LabelledMobileAuxRecoveredTurns

/-!
# Labelled mobiles and the BDG/JS correspondence

[Mar18a], *On scaling limits of planar maps with stable face-degrees*, §§2.2--2.3, supplies the
root-zero well-labelling, direct DFS successors, and negative rooting. [Mar18b], *Scaling limits of
random bipartite planar maps with a prescribed degree sequence*, §§2.3--2.4, supplies the expanded
white-contour/JS construction. [KortchemskiMarzouk2021] supplies the biconditioned law.

The angle of each source corner is retained during dart insertion. The terminal DFS position
identifies with corner zero. Sign `true` orients the edge from source zero to its successor.
The map carrier records the dart rotations and root and point data up to their isomorphisms.
The inverse uses ordered distance-descent incidences and JS collapse.
-/

public section

open BGW.PlaneTree
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace BGW.RandomMaps

open scoped LabelBridge LabelledMobileCell OrientedPointedMapCell OrientedRootedMapCell

open BGW.Multitype.TwoType (jsCollapseEven jsExpandEven jsCollapseEven_jsExpandEven
  jsExpandEven_jsCollapseEven size_jsCollapseEven size_jsExpandEven)

private theorem rawExpandedMobile_size {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawExpandedMobile R).size = m + 1 := by
  exact rawExpandedMobile_size_of_incidence R

private theorem rawContourDart_bound {m : ℕ} (R : RawOrientedPointedMap m) (i : Fin m) :
    2 * i.1 < (rawMobileData R).contourDarts.length := by
  have h : (rawMobileData R).contourDarts.length + 2 = 2 * (rawExpandedMobile R).size :=
    rawMobileDataAux_length_add_two R m true true (rawRootSource R)
  rw [rawExpandedMobile_size] at h
  have hi := i.2
  omega

/-- The descending map dart at an ordinary white contour corner of the recovered mobile. -/
def bdgjsSourceDart {m : ℕ} (R : RawOrientedPointedMap m) (i : Fin m) :
    Fin (2 * m) :=
  (rawMobileData R).contourDarts[2 * i.1]'(rawContourDart_bound R i)

private def rawInverseTree {m : ℕ} (R : RawOrientedPointedMap m) : PlaneTree :=
  jsCollapseEven (rawExpandedMobile R)

-- JS identifies the collapsed DFS index with the white contour index. The final
-- index returns to the root white vertex. Recenter each distance at that vertex.
private def rawRecoveredLabel {n : ℕ}
    (R : RawOrientedPointedMap (n - 1)) (u : (rawInverseTree R).Vertex) : ℤ :=
  let j := (rawInverseTree R).dfsEquiv.symm u
  let d := if hj : j.1 < n - 1 then bdgjsSourceDart R ⟨j.1, hj⟩ else rawRootSource R
  rawDistance R d - rawDistance R (rawRootSource R)

private theorem rawInverseTree_cell_size {n : ℕ} (R : RawOrientedPointedMap (n - 1))
    (hn : 2 ≤ n) : (rawInverseTree R).size = n := by
  change (jsCollapseEven (rawExpandedMobile R)).size = n
  rw [size_jsCollapseEven, rawExpandedMobile_size]
  omega

private theorem rawRecoveredLabel_corner {n : ℕ} (_hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (a : (rawInverseTree R).Vertex) :
    rawRecoveredLabel R a =
      rawCornerDistance R ((rawInverseTree R).dfsEquiv.symm a).val -
        rawDistance R (rawRootSource R) := by
  let j := (rawInverseTree R).dfsEquiv.symm a
  change rawDistance R (if hj : j.1 < n - 1 then bdgjsSourceDart R ⟨j.1, hj⟩
    else rawRootSource R) - rawDistance R (rawRootSource R) = _
  unfold rawCornerDistance
  by_cases hj : j.1 < n - 1
  · rw [dite_eq_left hj, List.getElem?_eq_getElem (rawContourDart_bound R ⟨j.1, hj⟩)]
    rfl
  · have hbound : (rawMobileData R).contourDarts.length ≤ 2 * j.1 := by
      rw [rawContourDarts_length]
      omega
    rw [dite_eq_right hj, List.getElem?_eq_none hbound]
    rfl

private theorem rawRecoveredLabel_root {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) :
    rawRecoveredLabel R ⟨[], isVertex_nil (rawInverseTree R)⟩ = 0 := by
  let t := rawInverseTree R
  let u : t.Vertex := ⟨[], isVertex_nil t⟩
  have hroot : t.dfsEquiv ⟨0, t.size_pos⟩ = u := Subtype.ext (dfsEquiv_zero_val t)
  change rawRecoveredLabel R u = 0
  rw [rawRecoveredLabel_corner hn R u, ← hroot, Equiv.symm_apply_apply]
  change rawCornerDistance R 0 - rawDistance R (rawRootSource R) = 0
  rw [rawCornerDistance_zero R (by omega), sub_self]

private theorem rawRecoveredLabel_chain {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) :
    let t := rawInverseTree R
    t.vertices.IsChain (fun a b =>
      addressLabelOf (rawRecoveredLabel R) b ≥
        addressLabelOf (rawRecoveredLabel R) a - 1) := by
  let t := rawInverseTree R
  have ht : t.size = n := rawInverseTree_cell_size R hn
  apply List.isChain_iff_getElem.mpr
  intro j hj
  have hb : j + 1 < t.size := by simpa only [length_vertices] using hj
  let i : Fin t.size := ⟨j, by omega⟩
  let k : Fin t.size := ⟨j + 1, hb⟩
  rw [← dfsEquiv_apply_val t i, ← dfsEquiv_apply_val t k,
    addressLabelOf_vertex _ (t.dfsEquiv k), addressLabelOf_vertex _ (t.dfsEquiv i),
    rawRecoveredLabel_corner hn R, rawRecoveredLabel_corner hn R, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  have he := rawCornerDistance_succ R j (by omega)
  change rawCornerDistance R (j + 1) - rawDistance R (rawRootSource R) ≥
    rawCornerDistance R j - rawDistance R (rawRootSource R) - 1
  omega

private theorem rawRecoveredLabel_last {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (u : (rawInverseTree R).Vertex)
    (h : 0 < outdegree u) :
    rawRecoveredLabel R (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) =
      rawRecoveredLabel R u := by
  let t := rawInverseTree R
  let v := childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩
  have ht : t.size = n := rawInverseTree_cell_size R hn
  have hb (a : t.Vertex) : (t.dfsEquiv.symm a).val ≤ n - 1 := by
    have ha := (t.dfsEquiv.symm a).isLt
    omega
  change rawRecoveredLabel R v = _
  rw [rawRecoveredLabel_corner hn R, rawRecoveredLabel_corner hn R,
    rawCornerDistance_congr R _ _ (hb v) (hb u)
      (collapsed_last_child_corner_eq (rawExpandedMobile R) u h)]

private theorem rawRecoveredLabel_first {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (u : (rawInverseTree R).Vertex)
    (h : 0 < outdegree u) :
    rawRecoveredLabel R (childVertex u ⟨0, h⟩) ≥ rawRecoveredLabel R u - 1 := by
  exact (dfs_child_bounds (rawRecoveredLabel R) (rawRecoveredLabel_chain hn R)
    (rawRecoveredLabel_last hn R) u).1 h

private theorem rawRecoveredLabel_step {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (u : (rawInverseTree R).Vertex)
    (i : ℕ) (hi : i + 1 < outdegree u) :
    rawRecoveredLabel R (childVertex u ⟨i + 1, hi⟩) ≥
      rawRecoveredLabel R (childVertex u ⟨i, by omega⟩) - 1 := by
  exact (dfs_child_bounds (rawRecoveredLabel R) (rawRecoveredLabel_chain hn R)
    (rawRecoveredLabel_last hn R) u).2 i hi

private noncomputable def rawRecoveredLabelled {n : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) : WellLabelledPlaneTree where
  tree := rawInverseTree R
  label := rawRecoveredLabel R
  label_root := rawRecoveredLabel_root hn R
  label_first := rawRecoveredLabel_first hn R
  label_step := rawRecoveredLabel_step hn R
  label_last := rawRecoveredLabel_last hn R

private theorem rawRecoveredLabelled_leaves {n K : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (hV : rawVertexCount R.rotation = K + 1) :
    (rawRecoveredLabelled hn R).tree.degreeCount 0 = K := by
  have h := rawInverseTree_degreeCount_zero R
  rw [hV] at h
  change (jsCollapseEven (rawExpandedMobile R)).degreeCount 0 = K
  omega

private theorem rawRecoveredLabelled_mem {n K : ℕ} (hn : 2 ≤ n)
    (R : RawOrientedPointedMap (n - 1)) (hV : rawVertexCount R.rotation = K + 1) :
    (rawRecoveredLabelled hn R).tree.size = n ∧
      (rawRecoveredLabelled hn R).tree.degreeCount 0 = K := by
  constructor
  · exact rawInverseTree_cell_size R hn
  · exact rawRecoveredLabelled_leaves hn R hV

private theorem bdgjsSourceDart_map {m : ℕ} {R S : RawOrientedPointedMap m}
    (e : Equiv.Perm (Fin (2 * m)))
    (h : (rawMobileData R).contourDarts.map e = (rawMobileData S).contourDarts)
    (i : Fin m) : e (bdgjsSourceDart R i) = bdgjsSourceDart S i := by
  have he := congrArg (fun l : List (Fin (2 * m)) => l[2 * i.1]?) h
  rw [List.getElem?_map, List.getElem?_eq_getElem (rawContourDart_bound R i),
    List.getElem?_eq_getElem (rawContourDart_bound S i)] at he
  exact Option.some.inj he

private theorem rawInverseIso {n : ℕ} (hn : 2 ≤ n) {R S : RawOrientedPointedMap (n - 1)}
    (h : RawOrientedMapIso R S) :
    (rawRecoveredLabelled hn R, rawRootSign R) =
      (rawRecoveredLabelled hn S, rawRootSign S) := by
  obtain ⟨e, hα, hσ, hr, hp⟩ := h
  have hsign : rawRootSign R = rawRootSign S := by
    unfold rawRootSign
    rw [isDescent_congr e hα hσ hp, hr]
  have hroot : e (rawRootSource R) = rawRootSource S := by
    unfold rawRootSource
    rw [hsign]
    cases rawRootSign S
    · exact (hα _).trans (congrArg S.rotation.edge hr)
    · exact hr
  have hdata := rawMobileDataAux_iso e hα hσ hp (n - 1) true true (rawRootSource R)
  rw [hroot] at hdata
  have htree : rawInverseTree R = rawInverseTree S :=
    congrArg jsCollapseEven hdata.1
  have hsource (i : Fin (n - 1)) : e (bdgjsSourceDart R i) = bdgjsSourceDart S i :=
    bdgjsSourceDart_map e hdata.2 i
  have hdistRoot : rawDistance R (rawRootSource R) = rawDistance S (rawRootSource S) := by
    rw [rawDistance_congr e hα hσ hp, hroot]
  refine Prod.ext (wellLabelled_ext_address htree ?_) hsign
  intro a ha hb
  let jR := (rawInverseTree R).dfsEquiv.symm ⟨a, ha⟩
  let jS := (rawInverseTree S).dfsEquiv.symm ⟨a, hb⟩
  have hj : jR.1 = jS.1 := dfs_index_eq htree a ha hb
  change rawRecoveredLabel R ⟨a, ha⟩ = rawRecoveredLabel S ⟨a, hb⟩
  unfold rawRecoveredLabel
  change rawDistance R (if h : jR.1 < n - 1 then bdgjsSourceDart R ⟨jR.1, h⟩
      else rawRootSource R) - rawDistance R (rawRootSource R) =
    rawDistance S (if h : jS.1 < n - 1 then bdgjsSourceDart S ⟨jS.1, h⟩
      else rawRootSource S) - rawDistance S (rawRootSource S)
  by_cases hR : jR.1 < n - 1
  · have hS : jS.1 < n - 1 := hj ▸ hR
    have hfin : (⟨jR.1, hR⟩ : Fin (n - 1)) = ⟨jS.1, hS⟩ := Fin.ext hj
    rw [dite_eq_left hR, dite_eq_left hS, rawDistance_congr e hα hσ hp, hsource, hfin, hdistRoot]
  · have hS : ¬ jS.1 < n - 1 := hj ▸ hR
    rw [dite_eq_right hR, dite_eq_right hS, hdistRoot]

private def bdgjsInverseRaw {n : ℕ} (hn : 2 ≤ n) :
    OrientedRootedPointedBipartiteMap (n - 1) → WellLabelledPlaneTree × Bool :=
  OrientedRootedPointedBipartiteMap.elim (fun R => (rawRecoveredLabelled hn R, rawRootSign R))
    (fun _ _ => rawInverseIso hn)

private theorem bdgjsInverseRaw_mem {n K : ℕ} (hn : 2 ≤ n)
    (M : OrientedPointedMapCell n K) :
    (bdgjsInverseRaw hn M.1).1.tree.size = n ∧
      (bdgjsInverseRaw hn M.1).1.tree.degreeCount 0 = K := by
  obtain ⟨M, hV⟩ := M
  revert hV
  exact Quotient.inductionOn M (fun R hV => rawRecoveredLabelled_mem hn R hV)

private def bdgjsInverseFunction {n K : ℕ} (hn : 2 ≤ n) :
    OrientedPointedMapCell n K → OrientedLabelledMobileCell n K :=
  fun M =>
    let x := bdgjsInverseRaw hn M.1
    (⟨x.1, bdgjsInverseRaw_mem hn M⟩, x.2)

private theorem rawExpandedMobile_forward {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    rawExpandedMobile (bdgjsRawMap hn T ε) = jsExpandEven T.1.tree := by
  exact expandedTree_forward hn T ε

-- Raw contour enumeration is intrinsic to the root, including on renumbered representatives.
private theorem rawContourSource_forward {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (i : Fin (n - 1)) :
    bdgjsSourceDart (bdgjsRawMap hn T ε) i = sourceDart i := by
  exact (closedInverseDarts_even _ i).symm.trans (forwardContour_even hn T ε i.1 i.2)

private theorem bdgjsMapFunction_leftInverse {n K : ℕ} (hn : 2 ≤ n) :
    Function.LeftInverse (@bdgjsInverseFunction n K hn) (@bdgjsMapFunction n K hn) := by
  rintro ⟨T, ε⟩
  let R := bdgjsRawMap hn T ε
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  change (⟨rawRecoveredLabelled hn R, _⟩, rawRootSign R) = (T, ε)
  refine Prod.ext (Subtype.ext (wellLabelled_ext_address ?_ ?_)) (rawRootSign_forward hn T ε)
  · change rawInverseTree R = T.1.tree
    rw [rawInverseTree, rawExpandedMobile_forward, jsCollapseEven_jsExpandEven]
  · have ht : rawInverseTree R = T.1.tree := by
      rw [rawInverseTree, rawExpandedMobile_forward, jsCollapseEven_jsExpandEven]
    have hroot : rawRootSource R = sourceDart i₀ := by
      unfold rawRootSource
      rw [rawRootSign_forward]
      cases ε
      · exact paired_target i₀
      · rfl
    have hs (i : Fin (n - 1)) : rawDistance R (sourceDart i) =
        T.1.label (T.1.tree.dfsEquiv (sourceCorner T.1 (cellSource T i))) -
          (minLabel T.1 - 1) := by
      rw [rawDistance_forward, cellDartVertex, cellCorner_source]
      change T.1.label (bdgjsWhiteContourLeaf T.1 _).1 - (minLabel T.1 - 1) = _
      rw [bdgjs_whiteContour_label]
    have hj₀ : sourceCorner T.1 (cellSource T i₀) = ⟨0, T.1.tree.size_pos⟩ := Fin.ext rfl
    have hlabel₀ : T.1.tree.dfsEquiv ⟨0, T.1.tree.size_pos⟩ =
        ⟨[], isVertex_nil T.1.tree⟩ := Subtype.ext (dfsEquiv_zero_val T.1.tree)
    have hd₀ : rawDistance R (rawRootSource R) = -(minLabel T.1 - 1) := by
      rw [hroot, hs, hj₀, hlabel₀, T.1.label_root, zero_sub]
    intro a ha hb
    let u : T.1.tree.Vertex := ⟨a, hb⟩
    let j := (rawInverseTree R).dfsEquiv.symm ⟨a, ha⟩
    let j' := T.1.tree.dfsEquiv.symm u
    have hj : j.1 = j'.1 := dfs_index_eq ht a ha hb
    change rawRecoveredLabel R ⟨a, ha⟩ = T.1.label u
    change rawDistance R (if h : j.1 < n - 1 then bdgjsSourceDart R ⟨j.1, h⟩
      else rawRootSource R) - rawDistance R (rawRootSource R) = T.1.label u
    by_cases h : j.1 < n - 1
    · have hi : sourceCorner T.1 (cellSource T ⟨j.1, h⟩) = j' := Fin.ext hj
      rw [dite_eq_left h, rawContourSource_forward, hs, hi, Equiv.apply_symm_apply, hd₀]
      omega
    · have hlast : j' = ⟨T.1.tree.size - 1, by have := T.1.tree.size_pos; omega⟩ :=
        Fin.ext (by
          change j'.1 = T.1.tree.size - 1
          have hj' := j'.2
          have hsize := T.2.1
          omega)
      have hu : T.1.tree.dfsEquiv j' = u := T.1.tree.dfsEquiv.apply_symm_apply u
      rw [dite_eq_right h, sub_self, ← hu, hlast, ← bdgjs_whiteContour_label,
        bdgjs_whiteContour_projection, rightmostLeafProjection_terminal,
        ← bdgjs_whiteContour_projection, bdgjs_whiteContour_label, hlabel₀, T.1.label_root]

private theorem bdgjsMapFunction_rightInverse {n K : ℕ} (hn : 2 ≤ n) :
    Function.RightInverse (@bdgjsInverseFunction n K hn) (@bdgjsMapFunction n K hn) := by
  rintro ⟨M, hM⟩
  revert hM
  refine Quotient.inductionOn M ?_
  intro R hR
  have hV : rawVertexCount R.rotation = K + 1 := hR
  let T : LabelledMobileCell n K :=
    ⟨rawRecoveredLabelled hn R, rawRecoveredLabelled_mem hn R hV⟩
  change bdgjsMapFunction hn (T, rawRootSign R) =
    ⟨OrientedRootedPointedBipartiteMap.ofRaw R, hR⟩
  apply Subtype.ext
  apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
  let S := bdgjsRawMap hn T (rawRootSign R)
  change RawOrientedMapIso S R
  let e := rawContourDescentEquiv R
  have he (i : Fin (n - 1)) : (e i).1 = bdgjsSourceDart R i := rfl
  have hlabel (i : Fin (n - 1)) : whiteContourLabel T.1 (cellSource T i) =
      rawDistance R (bdgjsSourceDart R i) - rawDistance R (rawRootSource R) := by
    change T.1.label (bdgjsWhiteContourLeaf T.1 (sourceCorner T.1 (cellSource T i))).1 = _
    rw [bdgjs_whiteContour_label]
    have hs : (rawInverseTree R).size = n := T.2.1
    let j : Fin (rawInverseTree R).size := ⟨i.1, by have := i.2; omega⟩
    change rawRecoveredLabel R ((rawInverseTree R).dfsEquiv j) = _
    rw [rawRecoveredLabel_corner hn R, Equiv.symm_apply_apply]
    unfold rawCornerDistance
    rw [List.getElem?_eq_getElem (rawContourDart_bound R i)]
    rfl
  suffices hσ : ∀ d, pairedRelabel R e (S.rotation.vertex d) =
      R.rotation.vertex (pairedRelabel R e d) by
    refine ⟨pairedRelabel R e, pairedRelabel_edge R e, hσ, ?_, ?_⟩
    · let i : Fin (n - 1) := ⟨0, by omega⟩
      change pairedRelabel R e (if rawRootSign R then sourceDart i else targetDart i) = R.rootDart
      apply pairedRelabel_root R e i
      rw [he]
      have hhead := rawRootContour_head R i.pos
      have hbound : 0 < (rawMobileData R).contourDarts.length := rawContourDart_bound R i
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hbound] at hhead
      exact Option.some.inj hhead
    · have hsize : 1 < T.1.tree.size := by rw [T.2.1]; omega
      let a := minimumSource T.1 hsize
      let w := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) a
      change orbit R.rotation.vertex (pairedRelabel R e (targetDart w)) = R.point
      rw [pairedRelabel_target]
      apply minimal_descending_target
      have hm : whiteContourLabel T.1 (cellSource T w) = minLabel T.1 := by
        rw [show cellSource T w = a from Fin.ext rfl]
        exact minimumSource_minimal T.1 hsize
      intro d
      obtain ⟨i, rfl⟩ := e.surjective d
      have hle : minLabel T.1 ≤ whiteContourLabel T.1 (cellSource T i) := by
        apply Finset.min'_le
        exact Finset.mem_image.mpr
          ⟨(whiteContourLeaf T.1 (cellSource T i)).1, Finset.mem_univ _, rfl⟩
      rw [← hm, hlabel w, hlabel i] at hle
      rw [he w, he i]
      omega
  refine reinsert_rotation_vertex hn T R (rawRootSign R)
    (jsExpandEven_jsCollapseEven (rawExpandedMobile R)).symm
    (-rawDistance R (rawRootSource R) - (minLabel T.1 - 1)) ?_
  intro i
  rw [rawDistance_forward, cellDartVertex, cellCorner_source]
  change whiteContourLabel T.1 (cellSource T i) - (minLabel T.1 - 1) = _
  rw [hlabel, he]
  omega

/-- The constructive cellwise BDG/JS equivalence. -/
def bdgjs_orientedEquiv {n K : ℕ} (hn : 2 ≤ n) :
    OrientedLabelledMobileCell n K ≃ OrientedPointedMapCell n K where
  toFun := bdgjsMapFunction hn
  invFun := bdgjsInverseFunction hn
  left_inv := bdgjsMapFunction_leftInverse hn
  right_inv := bdgjsMapFunction_rightInverse hn

/-- Existence is a corollary of the construction, not its specification. -/
theorem bdgjs_orientedEquiv_exists {n K : ℕ} (hn : 2 ≤ n) :
    Nonempty (OrientedLabelledMobileCell n K ≃ OrientedPointedMapCell n K) := by
  exact ⟨bdgjs_orientedEquiv hn⟩

/-- Construct an oriented pointed map from a labelled tree and a sign. -/
def bdgjsMap {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool) :
    OrientedPointedMapCell n K := bdgjs_orientedEquiv hn (T, ε)

/--
Recover the root-zero labelled tree through BDG inversion and JS collapse.

On a one-edge negative map, e₋ is the distinguished point and there is no next face, so Mar18a's
literal first-child rule cannot be applied. The implemented inverse instead normalizes to the
descending dart, roots the incidence tree at e₊ with the root-dart incidence first, then applies
JS collapse.
-/
def bdgjsTree {n K : ℕ} (hn : 2 ≤ n) (M : OrientedPointedMapCell n K) :
    LabelledMobileCell n K := (bdgjsInverseFunction hn M).1

/-- Recover the root orientation by distance descent across its root edge. -/
def bdgjsSign {n K : ℕ} (hn : 2 ≤ n) (M : OrientedPointedMapCell n K) : Bool :=
  (bdgjsInverseFunction hn M).2

/-- Tree-map-tree inversion with the same external sign. -/
theorem bdgjsTree_bdgjsMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) : bdgjsTree hn (bdgjsMap hn T ε) = T := by
  exact congrArg Prod.fst ((bdgjs_orientedEquiv hn).left_inv (T, ε))

/-- Map-tree-map inversion, including the root dart. -/
theorem bdgjsMap_bdgjsTree {n K : ℕ} (hn : 2 ≤ n) (M : OrientedPointedMapCell n K) :
    bdgjsMap hn (bdgjsTree hn M) (bdgjsSign hn M) = M := by
  exact (bdgjs_orientedEquiv hn).right_inv M

/-- The distance test recovers the sign used to orient the root. -/
theorem bdgjsSign_bdgjsMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) : bdgjsSign hn (bdgjsMap hn T ε) = ε := by
  exact rawRootSign_forward hn T ε

/-- Changing only the sign reverses the root dart. -/
theorem bdgjsMap_not {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool) :
    (bdgjsMap hn T (!ε)).1 = reverseRootOrientation (bdgjsMap hn T ε).1 := by
  cases ε with
  | false =>
    apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
    refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, orbitMap_refl _⟩
    change pairedDart (targetDart ⟨0, by omega⟩) = sourceDart ⟨0, by omega⟩
    apply Fin.ext
    simp [pairedDart, sourceDart, targetDart]
  | true =>
    apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
    refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, orbitMap_refl _⟩
    change pairedDart (sourceDart ⟨0, by omega⟩) = targetDart ⟨0, by omega⟩
    apply Fin.ext
    simp [pairedDart, sourceDart, targetDart]

/-- Both signs forget to the same un-oriented pointed map. -/
theorem forgetRootOrientation_bdgjsMap {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) :
    forgetRootOrientation (bdgjsMap hn T ε).1 =
      forgetRootOrientation (bdgjsMap hn T (!ε)).1 := by
  rw [bdgjsMap_not, forgetRootOrientation_reverseRootOrientation]

/-- The two signs produce different oriented images. -/
theorem bdgjsMap_true_ne_false {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) :
    bdgjsMap hn T true ≠ bdgjsMap hn T false := by
  intro h
  have hs := congrArg (fun M => bdgjsSign hn M) h
  rw [bdgjsSign_bdgjsMap, bdgjsSign_bdgjsMap] at hs
  contradiction

/-- An un-oriented pointed map has exactly two oriented roots. -/
theorem card_rootOrientations {m : ℕ} (M : RootedPointedBipartiteMap m) :
    Nat.card (rootOrientations M) = 2 := by
  exact card_rootOrientations_proof M

/-- Every signed oriented fibre above an un-oriented pointed-map cell has two elements. -/
theorem bdgjs_twoToOne {n K : ℕ} (M : RootedPointedMapCell n K) :
    Nat.card {O : OrientedPointedMapCell n K //
      forgetRootOrientation O.1 = M.1} = 2 := by
  have hcount (P : OrientedRootedPointedBipartiteMap (n - 1)) :
      rootedVertexCount (forgetRootOrientation P) = orientedVertexCount P := by
    induction P using Quotient.inductionOn with
    | _ R => rfl
  let E : {O : OrientedPointedMapCell n K // forgetRootOrientation O.1 = M.1} ≃
      rootOrientations M.1 :=
    { toFun := fun P => ⟨P.1.1, P.2⟩
      invFun := fun P => ⟨⟨P.1, by
        rw [← hcount]
        exact (congrArg rootedVertexCount P.2).trans M.2⟩, P.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr E).trans (card_rootOrientations M.1)

/-- An edge orbit has the two prescribed endpoint vertex orbits. -/
def EdgeConnects {m : ℕ} (R : BDGJSRotationSystem m)
    (e : OrbitClass R.edge) (v w : OrbitClass R.vertex) : Prop :=
  ∃ d, orbit R.edge d = e ∧
    ((orbit R.vertex d = v ∧ orbit R.vertex (R.edge d) = w) ∨
      (orbit R.vertex d = w ∧ orbit R.vertex (R.edge d) = v))

/-- Incidence of a facial corner with a map vertex. -/
def FaceCorner {m : ℕ} (R : BDGJSRotationSystem m)
    (f : OrbitClass (facePerm R)) (v : OrbitClass R.vertex) : Prop :=
  ∃ d, orbit (facePerm R) d = f ∧ orbit R.vertex d = v

/-- The cardinality of one face orbit, counted with corner multiplicity. -/
def faceDegree {m : ℕ} {R : BDGJSRotationSystem m} (f : OrbitClass (facePerm R)) : ℕ :=
  Nat.card {d // orbit (facePerm R) d = f}

/-- The degree of a face is the number of darts in its face orbit. -/
theorem faceDegree_eq_natCard_orbit {m : ℕ} {R : BDGJSRotationSystem m}
    (f : OrbitClass (facePerm R)) :
    faceDegree f = Nat.card {d : Fin (2 * m) // orbit (facePerm R) d = f} := by
  rw [faceDegree]

/--
The edge, face, and vertex correspondences over a raw representative of the BDG image.
The right face of a descending dart `d` is `orbit (facePerm R) (R.edge d)`.
-/
theorem bdgjs_geometry {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T ε).1) :
    ∃ (e : Fin (n - 1) ≃ OrbitClass R.rotation.edge)
      (f : InternalVertex T.1.tree ≃ OrbitClass (facePerm R.rotation))
      (v : LeafVertex T.1.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point}),
      (∀ u,
        let j := T.1.tree.dfsEquiv.symm u.1
        let i : Fin (n - 1) := ⟨j.1 % (n - 1), Nat.mod_lt _ (by omega)⟩
        f u = orbit (facePerm R.rotation) (R.rotation.edge (bdgjsSourceDart R i))) ∧
      (∀ u, faceDegree (f u) = 2 * outdegree u.1) ∧
      (∀ u, shiftedLabel T.1 u.1 =
        ((mapSimpleGraph R.rotation).dist (v u).1 R.point : ℤ)) ∧
      (∀ i : Fin (n - 1),
        let d := bdgjsSourceDart R i
        let a : Fin (T.1.tree.size - 1) := ⟨i.1, by simpa only [T.2.1] using i.2⟩
        let source := (v (rightmostLeafProjection T.1 ⟨a.1, by omega⟩)).1
        let target := match bdgjsSuccessor T.1 a with
          | some j => (v (rightmostLeafProjection T.1 ⟨j.1, by omega⟩)).1
          | none => R.point
        e i = orbit R.rotation.edge d ∧
          orbit R.rotation.vertex d = source ∧
          orbit R.rotation.vertex (R.rotation.edge d) = target) ∧
      (∀ u, let j := T.1.tree.dfsEquiv.symm u.1
        FaceCorner R.rotation (f u) (v (rightmostLeafProjection T.1 j)).1) ∧
      (∀ h : 0 < n - 1,
        let i : Fin (n - 1) := ⟨0, h⟩
        let d := bdgjsSourceDart R i
        R.rootDart = (if ε then d else R.rotation.edge d) ∧
          orbit R.rotation.edge R.rootDart = e i) := by
  let S := bdgjsRawMap hn T ε
  have hSR : OrientedRootedPointedBipartiteMap.ofRaw S =
      OrientedRootedPointedBipartiteMap.ofRaw R := hR.symm
  obtain ⟨p, hα, hσ, hr, hp⟩ := OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp hSR
  suffices hS : rawMobileGeometry hn T ε S (bdgjsSourceDart S) by
    have he : (rawMobileData S).contourDarts.map p = (rawMobileData R).contourDarts := by
      have hc := (rawMobileDataAux_iso p hα hσ hp (n - 1) true true (rawRootSource S)).2
      rw [rawRootSource_iso p hα hσ hr hp] at hc
      exact hc
    have hs (i : Fin (n - 1)) : p (bdgjsSourceDart S i) = bdgjsSourceDart R i := by
      have h := congrArg (fun ds : List (Fin (2 * (n - 1))) => ds[2 * i.1]?) he
      rw [List.getElem?_map, List.getElem?_eq_getElem (rawContourDart_bound S i),
        List.getElem?_eq_getElem (rawContourDart_bound R i)] at h
      exact Option.some.inj h
    exact rawMobileGeometry_iso hn T ε p hα hσ hr hp _ _ hs hS
  suffices hFaces : ∃ f : InternalVertex T.1.tree ≃ OrbitClass (facePerm S.rotation),
      (∀ u, let j := T.1.tree.dfsEquiv.symm u.1
        let i : Fin (n - 1) := ⟨j.1 % (n - 1), Nat.mod_lt _ (by omega)⟩
        f u = orbit (facePerm S.rotation) (targetDart i)) ∧
      (∀ u, faceDegree (f u) = 2 * outdegree u.1) by
    obtain ⟨f, hf, hd⟩ := hFaces
    rw [show bdgjsSourceDart S = sourceDart from funext (rawContourSource_forward hn T ε)]
    exact rawMobileGeometry_forward_of_faces hn T ε f hf hd
  obtain ⟨f, hf, hd⟩ := forwardFaces_degrees hn T ε
  refine ⟨f, ?_, hd⟩
  intro u
  dsimp only
  rw [hf u]
  congr 2
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (firstChildCorner T u).2).symm

/-- Face degrees and face incidence project from the full geometry. -/
theorem bdgjs_faceDegree {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T ε).1) :
    ∃ (f : InternalVertex T.1.tree ≃ OrbitClass (facePerm R.rotation))
      (v : LeafVertex T.1.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point}),
      (∀ u, faceDegree (f u) = 2 * outdegree u.1) ∧
      (∀ u, let j := T.1.tree.dfsEquiv.symm u.1
        FaceCorner R.rotation (f u) (v (rightmostLeafProjection T.1 j)).1) := by
  obtain ⟨e, f, v, hsource, hdegree, hdist, hedge, hface, hroot⟩ :=
    bdgjs_geometry hn T ε R hR
  exact ⟨f, v, hdegree, hface⟩

/-- Shifted leaf labels are distances to the distinguished vertex. -/
theorem bdgjs_shiftedLabel_eq_dist {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (ε : Bool) (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T ε).1) :
    ∃ v : LeafVertex T.1.tree ≃ {w : OrbitClass R.rotation.vertex // w ≠ R.point},
      ∀ u, shiftedLabel T.1 u.1 =
        ((mapSimpleGraph R.rotation).dist (v u).1 R.point : ℤ) := by
  obtain ⟨e, f, v, hsource, hdegree, hdist, hedge, hface, hroot⟩ :=
    bdgjs_geometry hn T ε R hR
  exact ⟨v, hdist⟩
/-- The offspring weights transformed by the local bridge counts. -/
def mobileTheta (q : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => 1
  | k + 1 => Nat.choose (2 * (k + 1) - 1) k * q (k + 1)

/-- The product of the local bridge-space cardinalities, including value one at leaves. -/
noncomputable def bridgeChoiceWeight (L : WellLabelledPlaneTree) : ℝ≥0 :=
  ∏ u : L.tree.Vertex, Nat.card (LabelBridge (outdegree u))

/-- Every bridge denominator is positive. -/
theorem bridgeChoiceWeight_pos (L : WellLabelledPlaneTree) : 0 < bridgeChoiceWeight L := by
  apply Finset.prod_pos
  intro u _
  exact_mod_cast (Nat.card_pos (α := LabelBridge (outdegree u)))

/-- The unnormalized labelled-tree atom after independent uniform local bridges. -/
noncomputable def labelledMobileWeight {n K : ℕ} (q : ℕ → ℝ≥0)
    (T : LabelledMobileCell n K) : ℝ≥0 :=
  (T.1.tree.weight (fun k => (mobileTheta q k : ℝ≥0∞))).toNNReal / bridgeChoiceWeight T.1

private noncomputable def rawFaceWeight {m : ℕ} (q : ℕ → ℝ≥0)
    (R : BDGJSRotationSystem m) : ℝ≥0 := by
  classical
  letI := Fintype.ofFinite (OrbitClass (facePerm R))
  exact ∏ f : OrbitClass (facePerm R), q (faceDegree f / 2)

private theorem rawFaceWeight_of_dartIso {m : ℕ} {R S : BDGJSRotationSystem m}
    (q : ℕ → ℝ≥0) (e : Equiv.Perm (Fin (2 * m)))
    (hα : ∀ d, e (R.edge d) = S.edge (e d))
    (hσ : ∀ d, e (R.vertex d) = S.vertex (e d)) :
    rawFaceWeight q R = rawFaceWeight q S := by
  classical
  let h := facePerm_congr e hα hσ
  let E : OrbitClass (facePerm R) ≃ OrbitClass (facePerm S) := orbitEquiv e h
  let _ : Fintype (OrbitClass (facePerm R)) := Fintype.ofFinite _
  let _ : Fintype (OrbitClass (facePerm S)) := Fintype.ofFinite _
  unfold rawFaceWeight
  apply Fintype.prod_equiv E
  intro f
  have hdeg : faceDegree f = faceDegree (E f) := by
    apply Nat.card_congr (e.subtypeEquiv ?_)
    intro d
    change orbit (facePerm R) d = f ↔ E (orbit (facePerm R) d) = E f
    exact E.injective.eq_iff.symm
  rw [hdeg]

private theorem rawFaceWeight_orientedIso {m : ℕ} {R S : RawOrientedPointedMap m}
    (q : ℕ → ℝ≥0) (h : RawOrientedMapIso R S) :
    rawFaceWeight q R.rotation = rawFaceWeight q S.rotation := by
  obtain ⟨e, hα, hσ, _⟩ := h
  exact rawFaceWeight_of_dartIso q e hα hσ

private theorem rawFaceWeight_orientedRootedIso {m : ℕ} {R S : RawOrientedRootedMap m}
    (q : ℕ → ℝ≥0) (h : RawOrientedRootedMapIso R S) :
    rawFaceWeight q R.rotation = rawFaceWeight q S.rotation := by
  obtain ⟨e, hα, hσ, _⟩ := h
  exact rawFaceWeight_of_dartIso q e hα hσ

private noncomputable def orientedMapWeight {m : ℕ} (q : ℕ → ℝ≥0) :
    OrientedRootedPointedBipartiteMap m → ℝ≥0 :=
  OrientedRootedPointedBipartiteMap.elim (fun R => rawFaceWeight q R.rotation)
    (fun _ _ => rawFaceWeight_orientedIso q)

/-- Face weight of an oriented rooted map before pointing. -/
noncomputable def orientedRootedMapWeight {m : ℕ} (q : ℕ → ℝ≥0) :
    OrientedRootedBipartiteMap m → ℝ≥0 :=
  OrientedRootedBipartiteMap.elim (fun R => rawFaceWeight q R.rotation)
    (fun _ _ => rawFaceWeight_orientedRootedIso q)

/-- The quotient-invariant Boltzmann product of face weights. -/
noncomputable def pointedMapWeight {n K : ℕ} (q : ℕ → ℝ≥0)
    (M : OrientedPointedMapCell n K) : ℝ≥0 := orientedMapWeight q M.1

/-- The unnormalized atomwise weight identity under BDG/JS. -/
theorem bdgjs_weight {n K : ℕ} (hn : 2 ≤ n) (q : ℕ → ℝ≥0)
    (T : LabelledMobileCell n K) (ε : Bool) :
    pointedMapWeight q (bdgjsMap hn T ε) = labelledMobileWeight q T := by
  classical
  let R := bdgjsRawMap hn T ε
  let t := T.1.tree
  obtain ⟨f, _, hdeg, _⟩ := bdgjs_faceDegree hn T ε R rfl
  have hface : rawFaceWeight q R.rotation = ∏ u : InternalVertex t, q (outdegree u.1) := by
    let _ : Fintype (OrbitClass (facePerm R.rotation)) := Fintype.ofFinite _
    unfold rawFaceWeight
    symm
    apply Fintype.prod_equiv f
    intro u
    rw [hdeg]
    congr 1
    omega
  let a (u : t.Vertex) := if 0 < outdegree u then q (outdegree u) else 1
  let b (u : t.Vertex) : ℝ≥0 := Nat.card (LabelBridge (outdegree u))
  have hprod : (∏ u : InternalVertex t, q (outdegree u.1)) = ∏ u : t.Vertex, a u := by
    unfold a
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype (p := fun u : t.Vertex => 0 < outdegree u)
      (Finset.univ.filter (fun u => 0 < outdegree u)) (fun u => by simp)
      (fun u => q (outdegree u))).symm
  have hθ (u : t.Vertex) : mobileTheta q (outdegree u) = a u * b u := by
    unfold a b
    cases hd : outdegree u with
    | zero =>
      rw [card_labelBridge_zero]
      simp [mobileTheta]
    | succ k =>
      rw [card_labelBridge (Nat.succ_pos k)]
      simp [mobileTheta, mul_comm]
  change rawFaceWeight q R.rotation = labelledMobileWeight q T
  rw [hface, hprod, labelledMobileWeight, weight_eq_prod_outdegree, ENNReal.toNNReal_prod]
  simp only [ENNReal.toNNReal_coe, hθ, Finset.prod_mul_distrib]
  apply (eq_div_iff (bridgeChoiceWeight_pos T.1).ne').mpr
  rfl

/-- Atomwise rescaling by the reciprocal vertex count, not the full pointing law. -/
theorem bdgjs_weight_uniformPoint {n K : ℕ} (hn : 2 ≤ n) (q : ℕ → ℝ≥0)
    (T : LabelledMobileCell n K) (ε : Bool) :
    pointedMapWeight q (bdgjsMap hn T ε) / (K + 1) =
      (K + 1 : ℝ≥0)⁻¹ * labelledMobileWeight q T := by
  rw [bdgjs_weight, div_eq_inv_mul]

/-- Total unnormalized map mass equals total signed labelled-tree mass. -/
theorem bdgjs_sum_weight {n K : ℕ} (hn : 2 ≤ n) (q : ℕ → ℝ≥0) :
    ∑ M : OrientedPointedMapCell n K, pointedMapWeight q M =
      ∑ x : OrientedLabelledMobileCell n K, labelledMobileWeight q x.1 := by
  classical
  calc
    _ = ∑ x : OrientedLabelledMobileCell n K,
        pointedMapWeight q (bdgjs_orientedEquiv hn x) := (Equiv.sum_comp _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      rintro ⟨T, ε⟩ _
      exact bdgjs_weight hn q T ε

/-- Normalized weighted-law transport; target positivity follows from `hT` and sum transport. -/
theorem bdgjs_law {n K : ℕ} (hn : 2 ≤ n) (q : ℕ → ℝ≥0)
    (hT : 0 < ∑ x : OrientedLabelledMobileCell n K, labelledMobileWeight q x.1) :
    (BGW.Probability.weightedFinitePMFNNReal
      (fun x : OrientedLabelledMobileCell n K => labelledMobileWeight q x.1) hT).map
        (bdgjs_orientedEquiv hn) =
      BGW.Probability.weightedFinitePMFNNReal (pointedMapWeight q) (by
        rw [bdgjs_sum_weight hn q]
        exact hT) := by
  classical
  let hMap : 0 < ∑ M : OrientedPointedMapCell n K, pointedMapWeight q M := by
    rw [bdgjs_sum_weight hn q]
    exact hT
  change (BGW.Probability.weightedFinitePMF
    (fun x : OrientedLabelledMobileCell n K => (labelledMobileWeight q x.1 : ℝ≥0∞)) _ _).map
      (bdgjs_orientedEquiv hn) = BGW.Probability.weightedFinitePMF
        (fun M : OrientedPointedMapCell n K => (pointedMapWeight q M : ℝ≥0∞)) _ _
  exact (BGW.Probability.map_weightedFinitePMF (bdgjs_orientedEquiv hn)
    (fun x : OrientedLabelledMobileCell n K => (labelledMobileWeight q x.1 : ℝ≥0∞))
    (fun M : OrientedPointedMapCell n K => (pointedMapWeight q M : ℝ≥0∞))
    (fun x => by rcases x with ⟨T, ε⟩; exact_mod_cast bdgjs_weight hn q T ε)
    (by rw [← ENNReal.ofNNReal_finsetSum]; exact_mod_cast hT.ne')
    (by rw [← ENNReal.ofNNReal_finsetSum]; exact ENNReal.coe_ne_top)
    (by rw [← ENNReal.ofNNReal_finsetSum]; exact_mod_cast hMap.ne')
    (by rw [← ENNReal.ofNNReal_finsetSum]; exact ENNReal.coe_ne_top)).2

/-- One-line atomwise corollary of normalized weighted-law transport. -/
theorem bdgjs_law_atom {n K : ℕ} (hn : 2 ≤ n) (q : ℕ → ℝ≥0)
    (hT : 0 < ∑ x : OrientedLabelledMobileCell n K, labelledMobileWeight q x.1)
    (T : LabelledMobileCell n K) (ε : Bool) :
    BGW.Probability.weightedFinitePMFNNReal
      (fun x : OrientedLabelledMobileCell n K => labelledMobileWeight q x.1) hT (T, ε) =
      BGW.Probability.weightedFinitePMFNNReal (pointedMapWeight q) (by
        rw [bdgjs_sum_weight hn q]
        exact hT) (bdgjsMap hn T ε) := by
  have h := congrArg (fun ν : PMF (OrientedPointedMapCell n K) =>
    ν (bdgjsMap hn T ε)) (bdgjs_law hn q hT)
  classical
  rw [← h, PMF.map_apply, tsum_fintype]
  let e := bdgjs_orientedEquiv (n := n) (K := K) hn
  have hroot : bdgjsMap hn T ε = e (T, ε) := rfl
  rw [hroot, Finset.sum_eq_single (T, ε)]
  · exact (ite_eq_left rfl).symm
  · intro b _ hb
    exact ite_eq_right (fun he => hb (e.injective he.symm))
  · intro hb
    exact (hb (Finset.mem_univ _)).elim

/-- An unlabelled fixed size-and-leaf shape. -/
abbrev MobileShapeCell (n K : ℕ) :=
  {t : PlaneTree // t.size = n ∧ t.degreeCount 0 = K}

private theorem finite_mobileShapeCell (n K : ℕ) : Finite (MobileShapeCell n K) := by
  let _ : Fintype {t : PlaneTree // t.size = n} := (PlaneTree.finite_size_eq n).fintype
  exact Finite.of_injective (fun t : MobileShapeCell n K =>
    (⟨t.1, t.2.1⟩ : {t : PlaneTree // t.size = n}))
    (fun _ _ h => Subtype.ext (congrArg (fun t : {t : PlaneTree // t.size = n} => t.1) h))

/-- Finiteness of the unlabelled size-and-leaf cell. -/
noncomputable scoped instance MobileShapeCell.instFinite (n K : ℕ) :
    Finite (MobileShapeCell n K) := finite_mobileShapeCell n K

/-- Finite enumeration of the unlabelled size-and-leaf cell. -/
noncomputable scoped instance MobileShapeCell.instFintype (n K : ℕ) :
    Fintype (MobileShapeCell n K) := by
  classical
  let _ := MobileShapeCell.instFinite n K
  exact Fintype.ofFinite _

private noncomputable scoped instance BridgeChoices.instFintype (t : PlaneTree) :
    Fintype (BridgeChoices t) := by
  classical
  infer_instance

private noncomputable scoped instance BridgeChoices.instNonempty (t : PlaneTree) :
    Nonempty (BridgeChoices t) := by
  classical
  infer_instance

/-- The shape, its local bridges, and its independent orientation sign. -/
abbrev ShapeBridgeSignCell (n K : ℕ) :=
  Σ s : MobileShapeCell n K, BridgeChoices s.1 × Bool

/-- Finite enumeration of shapes, bridge families and signs. -/
noncomputable scoped instance ShapeBridgeSignCell.instFintype (n K : ℕ) :
    Fintype (ShapeBridgeSignCell n K) := by
  classical
  let _ := MobileShapeCell.instFinite n K
  exact Fintype.ofFinite _

private def labelledOfChoices {n K : ℕ} (x : ShapeBridgeSignCell n K) :
    WellLabelledPlaneTree where
  tree := x.1.1
  label := labelOfChoices x.2.1
  label_root := labelOfChoices_root x.2.1
  label_first := labelOfChoices_first x.2.1
  label_step := labelOfChoices_step x.2.1
  label_last := labelOfChoices_last x.2.1

/-- Encode a shape, independent local bridges, and a sign as a labelled cell. -/
def bdgjsShapeBridgeSign {n K : ℕ} (x : ShapeBridgeSignCell n K) :
    OrientedLabelledMobileCell n K :=
  (⟨labelledOfChoices x, x.1.2.1, x.1.2.2⟩, x.2.2)

open scoped MobileShapeCell BridgeChoices ShapeBridgeSignCell

/-- The shape law followed by independent uniform local bridges and a fair sign. -/
noncomputable def shapeBridgeSignLaw {n K : ℕ} (q : ℕ → ℝ≥0)
    (hShape : 0 < ∑ s : MobileShapeCell n K,
      (s.1.weight (fun k => (mobileTheta q k : ℝ≥0∞))).toNNReal) :
    PMF (OrientedLabelledMobileCell n K) :=
  (BGW.Probability.weightedFinitePMFNNReal (fun s : MobileShapeCell n K =>
    (s.1.weight (fun k => (mobileTheta q k : ℝ≥0∞))).toNNReal) hShape).bind
    (fun s => (uniformFinitePMF (BridgeChoices s.1)).bind fun b =>
      (uniformFinitePMF Bool).map fun ε => bdgjsShapeBridgeSign ⟨s, b, ε⟩)
/-- The signed labelled-tree total mass is twice the shape total mass. -/
theorem bdgjs_sum_labelledMobileWeight {n K : ℕ} (q : ℕ → ℝ≥0) :
    ∑ x : OrientedLabelledMobileCell n K, labelledMobileWeight q x.1 =
      2 * ∑ s : MobileShapeCell n K,
        (s.1.weight (fun k => (mobileTheta q k : ℝ≥0∞))).toNNReal := by
  let e := bridgeSignEquiv n K
  apply sum_signed_choices e _ _
  intro x
  rw [labelledMobileWeight, card_BridgeChoices_product]
  change _ = _ / bridgeChoiceWeight (e x).1.1 * bridgeChoiceWeight (e x).1.1
  rw [div_mul_cancel₀ _ (bridgeChoiceWeight_pos (e x).1.1).ne']
  rfl
/-- Exact shape/bridge/sign encoding and its independent-product probability law. -/
theorem bdgjs_shapeBridgeSign_law {n K : ℕ} (q : ℕ → ℝ≥0)
    (hShape : 0 < ∑ s : MobileShapeCell n K,
      (s.1.weight (fun k => (mobileTheta q k : ℝ≥0∞))).toNNReal) :
    Function.Bijective (@bdgjsShapeBridgeSign n K) ∧
      shapeBridgeSignLaw q hShape =
        BGW.Probability.weightedFinitePMFNNReal
          (fun x : OrientedLabelledMobileCell n K => labelledMobileWeight q x.1) (by
            rw [bdgjs_sum_labelledMobileWeight]
            positivity) := by
  have hT : 0 < ∑ x : OrientedLabelledMobileCell n K, labelledMobileWeight q x.1 := by
    rw [bdgjs_sum_labelledMobileWeight]
    positivity
  let e := bridgeSignEquiv n K
  refine ⟨e.bijective, ?_⟩
  apply uniform_signed_choices_law e _ _ hShape hT
  intro x
  rw [labelledMobileWeight, card_BridgeChoices_product]
  change _ = _ / bridgeChoiceWeight (e x).1.1 * bridgeChoiceWeight (e x).1.1
  rw [div_mul_cancel₀ _ (bridgeChoiceWeight_pos (e x).1.1).ne']
  rfl

/-- Independently choose a uniform vertex orbit above an oriented rooted map. -/
def bdgjsUniformPointPMF (m : ℕ) : OrientedRootedBipartiteMap m →
      PMF (OrientedRootedPointedBipartiteMap m) :=
  OrientedRootedBipartiteMap.elim rawUniformPointPMF (fun _ _ => rawUniformPointPMF_iso)

private theorem forgetPoint_fibre_card {n K : ℕ} (M : OrientedRootedMapCell n K) :
    Nat.card {P : OrientedRootedPointedBipartiteMap (n - 1) //
      forgetPoint P = M.1} = K + 1 := by
  obtain ⟨M, hM⟩ := M
  revert hM
  refine Quotient.inductionOn M ?_
  intro R hR
  exact (Nat.card_congr (forgetPoint_rawFibreEquiv R).symm).trans hR

/-- The pointing kernel is uniform on the fibre over its unpointed map. -/
theorem bdgjsUniformPointPMF_apply {n K : ℕ}
    (M : OrientedRootedMapCell n K) (P : OrientedRootedPointedBipartiteMap (n - 1)) :
    bdgjsUniformPointPMF (n - 1) M.1 P = (by
      classical
      exact if forgetPoint P = M.1 then (K + 1 : ℝ≥0∞)⁻¹ else 0) := by
  obtain ⟨M, hM⟩ := M
  revert hM
  refine Quotient.inductionOn M ?_
  intro R hR
  change Nat.card (OrbitClass R.rotation.vertex) = K + 1 at hR
  change rawUniformPointPMF R P = _
  rw [rawUniformPointPMF_apply, hR, Nat.cast_add, Nat.cast_one]
  rfl

private theorem pointedMapWeight_forgetPoint {n K : ℕ} (q : ℕ → ℝ≥0)
    (P : OrientedPointedMapCell n K) :
    pointedMapWeight q P = orientedRootedMapWeight q (forgetPoint P.1) := by
  change orientedMapWeight q P.1 = orientedRootedMapWeight q (forgetPoint P.1)
  induction P.1 using Quotient.inductionOn with
  | _ R => rfl

private theorem sum_pointedMapWeight {n K : ℕ} (q : ℕ → ℝ≥0) :
    ∑ P : OrientedPointedMapCell n K, pointedMapWeight q P =
      (K + 1) * ∑ M : OrientedRootedMapCell n K, orientedRootedMapWeight q M.1 := by
  simp only [pointedMapWeight_forgetPoint]
  exact sum_weight_forgetPointCell (fun M => orientedRootedMapWeight q M.1) forgetPoint_fibre_card

/-- Sampling a uniform vertex independently identifies the pointed PMF through `forgetPoint`. -/
theorem bdgjs_uniformPoint_law {n K : ℕ} (q : ℕ → ℝ≥0)
    (hR : 0 < ∑ M : OrientedRootedMapCell n K, orientedRootedMapWeight q M.1) :
    (BGW.Probability.weightedFinitePMFNNReal (fun M : OrientedRootedMapCell n K =>
      orientedRootedMapWeight q M.1) hR).bind (fun M => bdgjsUniformPointPMF (n - 1) M.1) =
      (BGW.Probability.weightedFinitePMFNNReal (pointedMapWeight (n := n) (K := K) q) (by
        rw [sum_pointedMapWeight]
        positivity)).map Subtype.val := by
  classical
  let W (M : OrientedRootedMapCell n K) := orientedRootedMapWeight q M.1
  let r := BGW.Probability.weightedFinitePMFNNReal W hR
  let p := BGW.Probability.weightedFinitePMFNNReal (pointedMapWeight (n := n) (K := K) q)
    (by rw [sum_pointedMapWeight]; positivity)
  ext P
  rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  change (∑ M, r M * bdgjsUniformPointPMF (n - 1) M.1 P) =
    ∑ X : OrientedPointedMapCell n K, if P = X.1 then p X else 0
  simp_rw [bdgjsUniformPointPMF_apply]
  by_cases hP : orientedVertexCount P = K + 1
  · let X : OrientedPointedMapCell n K := ⟨P, hP⟩
    let M := forgetPointCell X
    have hM : forgetPoint P = M.1 := rfl
    rw [Finset.sum_eq_single M]
    · rw [ite_eq_left hM, Finset.sum_eq_single X]
      · rw [ite_eq_left (show P = X.1 from rfl)]
        dsimp only [r, p]
        unfold BGW.Probability.weightedFinitePMFNNReal
        rw [BGW.Probability.weightedFinitePMF_apply, BGW.Probability.weightedFinitePMF_apply,
          ← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum, sum_pointedMapWeight,
          pointedMapWeight_forgetPoint, hM, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_natCast,
          ENNReal.coe_one]
        change (W M : ℝ≥0∞) / ↑(∑ B, W B) * ((K : ℝ≥0∞) + 1)⁻¹ =
          (W M : ℝ≥0∞) / (((K : ℝ≥0∞) + 1) * ↑(∑ B, W B))
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp))]
        ac_rfl
      · intro Y _ hy
        exact ite_eq_right (fun he => hy (Subtype.ext he.symm))
      · intro hx
        exact (hx (Finset.mem_univ _)).elim
    · intro B _ hb
      rw [ite_eq_right (fun he => hb (Subtype.ext (he.symm.trans hM))), mul_zero]
    · intro hm
      exact (hm (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro X _
      exact ite_eq_right (fun he => hP ((congrArg orientedVertexCount he).trans X.2))
    · intro M _
      have hne : forgetPoint P ≠ M.1 := fun he =>
        hP ((forgetPoint_vertexCount P).symm.trans
          ((congrArg unpointedVertexCount he).trans M.2))
      rw [ite_eq_right hne, mul_zero]

end BGW.RandomMaps
