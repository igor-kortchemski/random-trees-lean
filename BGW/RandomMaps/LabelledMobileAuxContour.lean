/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.LabelledMobileAuxBase
public import BGW.Tree.ContourVertices
public import BGW.Tree.Height
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxJS
import all BGW.RandomMaps.LabelledMobileAuxWhite

/-!
# Labelled mobiles: expanded white contour and corner insertion

Janson–Stefánsson vertex addresses, the white-contour label successor, and the explicit dart
rotation used by the forward BDG/JS construction.
-/
public section

open BGW.PlaneTree
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace BGW.RandomMaps
open BGW.Multitype.TwoType (jsCollapseEven jsExpandEven jsCollapseEven_jsExpandEven
  jsExpandEven_jsCollapseEven size_jsCollapseEven size_jsExpandEven)

private theorem vertex_length_lt_size {t : PlaneTree} {a : List ℕ}
    (ha : t.IsVertex a) : a.length < t.size := by
  induction t generalizing a with
  | node cs ih =>
    cases a with
    | nil => simp
    | cons i a =>
      obtain ⟨s, hs, ha⟩ := (isVertex_append_iff (node cs) [i] a).mp (by simpa using ha)
      have hs' : cs[i]? = some s := by simpa [PlaneTree.fringe?] using hs
      have hmem : s ∈ cs := List.mem_of_getElem? hs'
      have hlt := ih s hmem ha
      have hsle : s.size ≤ (cs.map PlaneTree.size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      rw [PlaneTree.size_node]
      simp only [List.length_cons]
      omega

private theorem outdegree_lt_subtree_size {t : PlaneTree} (u : t.Vertex) :
    outdegree u < (subtree u).size := by
  cases hs : subtree u with
  | node cs =>
    simp only [outdegree, hs, PlaneTree.rootDegree_node, PlaneTree.size_node]
    have hlen : (cs.map PlaneTree.size).length ≤ (cs.map PlaneTree.size).sum :=
      List.length_le_sum_of_one_le _ (by
        intro d hd
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
        exact PlaneTree.size_pos r)
    simp only [List.length_map] at hlen
    omega

private theorem subtree_size_le {t : PlaneTree} (u : t.Vertex) : (subtree u).size ≤ t.size := by
  have hlookup := t.getElem?_vertices_dfsEquiv (t.dfsEquiv.symm u)
  rw [Equiv.apply_symm_apply] at hlookup
  have h := fringe_end_le_size hlookup (fringe_subtree u)
  omega

private theorem labelBridge_bounded_below {k : ℕ} (b : LabelBridge k) (i : Fin (k + 1)) :
    -(i.1 : ℤ) ≤ b.value i := by
  induction i using Fin.induction with
  | zero => simp [b.start]
  | succ i ih =>
    have h := b.step i
    simp only [Fin.val_succ, Fin.val_castSucc] at *
    omega

private theorem labelBridge_bounded_above {k : ℕ} (b : LabelBridge k) (i : Fin (k + 1)) :
    b.value i ≤ (k : ℤ) - i.1 := by
  induction i using Fin.reverseInduction with
  | last => simp [b.finish]
  | cast i ih =>
    have h := b.step i
    simp only [Fin.val_succ, Fin.val_castSucc] at *
    omega

private theorem label_abs_le_address (L : WellLabelledPlaneTree) (a : List ℕ)
    (ha : L.tree.IsVertex a) : |L.label ⟨a, ha⟩| ≤ (a.length * L.tree.size : ℕ) := by
  induction a using List.reverseRecOn with
  | nil => simp [L.label_root]
  | append_singleton a i ih =>
    have hua : L.tree.IsVertex a := ha.prefix
    let u : L.tree.Vertex := ⟨a, hua⟩
    have hi : i < outdegree u := (isVertex_append_singleton_iff (fringe_subtree u) i).mp ha
    let j : Fin (outdegree u) := ⟨i, hi⟩
    let v : InternalVertex L.tree := ⟨u, by omega⟩
    have hv : (labelBridgeAt L v).value j.succ =
        L.label (childVertex u j) - L.label u := (labelBridgeAt_value L v).2 j
    have hl : -(j.succ.1 : ℤ) ≤ (labelBridgeAt L v).value j.succ :=
      labelBridge_bounded_below (labelBridgeAt L v) j.succ
    have hu : (labelBridgeAt L v).value j.succ ≤ (outdegree u : ℤ) - j.succ.1 :=
      labelBridge_bounded_above (labelBridgeAt L v) j.succ
    have hcv : (⟨a ++ [i], ha⟩ : L.tree.Vertex) = childVertex u j := rfl
    have hrel : L.label ⟨a ++ [i], ha⟩ = L.label u + (labelBridgeAt L v).value j.succ := by
      rw [hcv, hv]
      omega
    rw [hrel]
    have hb : |(labelBridgeAt L v).value j.succ| ≤ (outdegree u : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    have hparent := ih hua
    have hout : outdegree u ≤ L.tree.size :=
      (outdegree_lt_subtree_size u).le.trans (subtree_size_le u)
    calc
      |L.label u + (labelBridgeAt L v).value j.succ| ≤
          |L.label u| + |(labelBridgeAt L v).value j.succ| := abs_add_le _ _
      _ ≤ (a.length * L.tree.size : ℕ) + outdegree u := add_le_add hparent hb
      _ ≤ ((a ++ [i]).length * L.tree.size : ℕ) := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_mul,
          add_mul, one_mul]
        omega

private theorem label_mobile_abs_le {n K : ℕ} (L : LabelledMobileCell n K)
    (u : L.1.tree.Vertex) : |L.1.label u| ≤ (n * n : ℕ) := by
  have h := label_abs_le_address L.1 u.1 u.2
  have hlen := vertex_length_lt_size u.2
  have hs := L.2.1
  have hlenN : u.1.length ≤ n := hlen.le.trans hs.le
  have hp : u.1.length * L.1.tree.size ≤ n * n := calc
    u.1.length * L.1.tree.size ≤ u.1.length * n := Nat.mul_le_mul_left _ hs.le
    _ ≤ n * n := Nat.mul_le_mul_right n hlenN
  apply h.trans
  exact_mod_cast hp

private theorem natCard_leaves (t : PlaneTree) :
    Nat.card (LeafVertex t) = t.degreeCount 0 := by
  classical
  let E : LeafVertex t ≃ {u // u ∈ t.vertices.toFinset.filter (fun u => t.IsLeaf u)} :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff t v.1.1).mpr v.1.2), v.2⟩⟩
      invFun := fun u =>
        have hu := Finset.mem_filter.mp u.2
        ⟨⟨u.1, (mem_vertices_iff t u.1).mp (List.mem_toFinset.mp hu.1)⟩, hu.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let degree (a : List ℕ) := ((t.fringe? a).map PlaneTree.rootDegree).getD 0
  have hd : t.degrees = t.vertices.map degree := by
    have h := congrArg (List.map (fun d : Option ℕ => d.getD 0))
      (map_fringe?_vertices_rootDegree t)
    simpa [degree, List.map_map, Function.comp_def] using h.symm
  calc
    Nat.card (LeafVertex t) = (t.vertices.toFinset.filter (fun u => t.IsLeaf u)).card := by
      rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = List.countP (fun u => decide (t.IsLeaf u)) t.vertices :=
      (nodup_vertices t).card_eq_countP
    _ = t.degreeCount 0 := by
      rw [PlaneTree.degreeCount, hd, List.count, List.countP_map]
      apply List.countP_congr
      intro a ha
      obtain ⟨r, hr⟩ := (mem_vertices_iff t a).mp ha
      have hleaf : t.IsLeaf a ↔ degree a = 0 := by
        change t.fringe? a = some leaf ↔ ((t.fringe? a).map PlaneTree.rootDegree).getD 0 = 0
        rw [hr]
        cases r with
        | node ts => simp [PlaneTree.leaf, PlaneTree.node_inj]
      simp [hleaf]

private theorem finite_labelledMobileCell_proof (n K : ℕ) :
    Finite (LabelledMobileCell n K) := by
  classical
  let _ : Fintype {t : PlaneTree // t.size = n} := (PlaneTree.finite_size_eq n).fintype
  let encode : LabelledMobileCell n K →
      Σ t : {t : PlaneTree // t.size = n}, t.1.Vertex → Fin (2 * n * n + 1) := fun L =>
    ⟨⟨L.1.tree, L.2.1⟩, fun u =>
      let hb := abs_le.mp (label_mobile_abs_le L u)
      let z := L.1.label u + (n * n : ℕ)
      ⟨z.toNat, by
        have hlo : 0 ≤ z := by dsimp only [z]; nlinarith [hb.1, hb.2]
        have hhi : z ≤ (2 * n * n : ℕ) := by
          dsimp only [z]
          have hb2 := hb.2
          push_cast at hb2 ⊢
          nlinarith
        apply (Int.toNat_lt_of_ne_zero (by omega : 2 * n * n + 1 ≠ 0)).2
        have hstep : ((2 * n * n : ℕ) : ℤ) < ((2 * n * n + 1 : ℕ) : ℤ) := by omega
        exact lt_of_le_of_lt hhi hstep⟩⟩
  apply Finite.of_injective encode
  rintro ⟨⟨t, l, lr, lf, ls, ll⟩, ht⟩ ⟨⟨t', l', lr', lf', ls', ll'⟩, ht'⟩ h
  have htree : t = t' := congrArg (fun x => x.1.1) h
  subst t'
  injection h with hfirst hfun
  have hlabels : l = l' := by
    funext u
    have hu := congrArg Fin.val (congrFun hfun u)
    let T : LabelledMobileCell n K := ⟨WellLabelledPlaneTree.mk t l lr lf ls ll, ht⟩
    let T' : LabelledMobileCell n K := ⟨WellLabelledPlaneTree.mk t l' lr' lf' ls' ll', ht'⟩
    have hb := abs_le.mp (label_mobile_abs_le T u)
    have hb' := abs_le.mp (label_mobile_abs_le T' u)
    dsimp [encode] at hu
    have hz : l u + (n * n : ℕ) = l' u + (n * n : ℕ) := by
      rw [← Int.toNat_of_nonneg (show 0 ≤ l u + (n * n : ℕ) by
          dsimp only [T] at hb
          have hb1 := hb.1
          push_cast at hb1 ⊢
          nlinarith),
        ← Int.toNat_of_nonneg (show 0 ≤ l' u + (n * n : ℕ) by
          dsimp only [T'] at hb'
          have hb1' := hb'.1
          push_cast at hb1' ⊢
          nlinarith)]
      exact_mod_cast hu
    omega
  apply Subtype.ext
  cases hlabels
  rfl

/-- Finiteness on a fixed labelled size-and-leaf cell. -/
noncomputable scoped instance LabelledMobileCell.instFinite (n K : ℕ) :
    Finite (LabelledMobileCell n K) := finite_labelledMobileCell_proof n K

/-- Finite enumeration of a labelled size-and-leaf cell. -/
noncomputable scoped instance LabelledMobileCell.instFintype (n K : ℕ) :
    Fintype (LabelledMobileCell n K) := by
  classical
  let _ := LabelledMobileCell.instFinite n K
  exact Fintype.ofFinite _

open scoped LabelledMobileCell


/-- Adjacency in the simplification of a rotation system. -/
def mapAdj {m : ℕ} (R : BDGJSRotationSystem m)
    (v w : OrbitClass R.vertex) : Prop :=
  ∃ d, orbit R.vertex d = v ∧ orbit R.vertex (R.edge d) = w

private theorem mapAdj_symm {m : ℕ} (R : BDGJSRotationSystem m) :
    Std.Symm (mapAdj R) := by
  constructor
  rintro v w ⟨d, rfl, rfl⟩
  exact ⟨R.edge d, rfl, by rw [R.edge_involutive]⟩

private theorem mapAdj_irrefl {m : ℕ} (R : BDGJSRotationSystem m) :
    Std.Irrefl (mapAdj R) := by
  constructor
  rintro v ⟨d, hv, hvd⟩
  obtain ⟨c, hα, hσ⟩ := R.bipartite
  have hc (i : ℤ) (x : Fin (2 * m)) : c ((R.vertex ^ i) x) = c x := by
    induction i using Int.induction_on generalizing x with
    | zero => rfl
    | succ i ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact (ih (R.vertex x)).trans (hσ x)
    | pred i ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      have hi : c (R.vertex.symm x) = c x := by
        rw [← hσ]
        simp
      exact (ih (R.vertex.symm x)).trans hi
  have horb : orbit R.vertex d = orbit R.vertex (R.edge d) :=
    hv.trans hvd.symm
  obtain ⟨i, hi⟩ := Quotient.eq.mp horb
  have hcd := hc i d
  rw [hi] at hcd
  have hflip := hα d
  rw [hcd] at hflip
  cases hd : c d <;> simp [hd] at hflip

/-- The simple graph used only for distances. -/
def mapSimpleGraph {m : ℕ} (R : BDGJSRotationSystem m) : SimpleGraph (OrbitClass R.vertex) where
  Adj := mapAdj R
  symm := mapAdj_symm R
  loopless := mapAdj_irrefl R

private theorem mapSimpleGraph_connected {m : ℕ} (R : BDGJSRotationSystem m) :
    (mapSimpleGraph R).Connected := by
  cases m with
  | zero =>
    have hv : IsEmpty (OrbitClass R.vertex) :=
      ⟨fun q => Quotient.inductionOn q (fun d => Fin.elim0 d)⟩
    have hf : IsEmpty (OrbitClass (facePerm R)) :=
      ⟨fun q => Quotient.inductionOn q (fun d => Fin.elim0 d)⟩
    have h := R.genus_zero
    have hvc : Nat.card (OrbitClass R.vertex) = 0 := @Nat.card_of_isEmpty _ hv
    have hfc : Nat.card (OrbitClass (facePerm R)) = 0 := @Nat.card_of_isEmpty _ hf
    change Nat.card (OrbitClass R.vertex) + Nat.card (OrbitClass (facePerm R)) = 2 at h
    rw [hvc, hfc] at h
    omega
  | succ m =>
    let root : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    refine { nonempty := ⟨orbit R.vertex root⟩, preconnected := ?_ }
    intro v w
    induction v using Quotient.inductionOn with
    | _ d =>
      induction w using Quotient.inductionOn with
      | _ e =>
        obtain ⟨gs, hgs, hd⟩ := R.connected d e
        have hstep (g : Equiv.Perm (Fin (2 * (m + 1)))) (hg : g ∈ gs)
            (x : Fin (2 * (m + 1))) :
            (mapSimpleGraph R).Reachable (orbit R.vertex x)
              (orbit R.vertex (g x)) := by
          rcases hgs g hg with rfl | rfl | rfl | rfl
          · exact (show (mapSimpleGraph R).Adj _ _ from ⟨x, rfl, rfl⟩).reachable
          · have ha : (mapSimpleGraph R).Adj (orbit R.vertex (R.edge.symm x))
                (orbit R.vertex x) :=
              ⟨R.edge.symm x, rfl, by rw [R.edge.apply_symm_apply]⟩
            exact ha.reachable.symm
          · have he : orbit R.vertex (R.vertex x) = orbit R.vertex x :=
              Quotient.sound (show R.vertex.SameCycle (R.vertex x) x from ⟨-1, by
              change R.vertex.symm (R.vertex x) = x
              exact R.vertex.symm_apply_apply x⟩)
            rw [he]
          · have he : orbit R.vertex (R.vertex.symm x) = orbit R.vertex x :=
              Quotient.sound (show R.vertex.SameCycle (R.vertex.symm x) x from ⟨1, by
              change R.vertex (R.vertex.symm x) = x
              exact R.vertex.apply_symm_apply x⟩)
            rw [he]
        have hreach : ∀ (l : List (Equiv.Perm (Fin (2 * (m + 1))))), l ⊆ gs →
            ∀ x : Fin (2 * (m + 1)), (mapSimpleGraph R).Reachable
              (orbit R.vertex x)
              (orbit R.vertex (l.foldl (fun x g => g x) x)) := by
          intro l
          induction l with
          | nil => intro hl x; exact .rfl
          | cons g l ih =>
            intro hl x
            exact (hstep g (hl (List.mem_cons_self)) x).trans
              (ih (fun a ha => hl (List.mem_cons_of_mem g ha)) (g x))
        rw [← hd]
        exact hreach gs (fun _ h => h) d

private theorem isVertex_rightmostLeaf {t : PlaneTree} (u : t.Vertex) :
    t.IsVertex (u.1 ++ rightmostLeafAddress (subtree u)) := by
  refine ⟨leaf, ?_⟩
  rw [fringe?_append, fringe_subtree, Option.bind_some, fringe_rightmostLeafAddress]

private theorem isLeaf_rightmostLeaf {t : PlaneTree} (u : t.Vertex) :
    t.IsLeaf (u.1 ++ rightmostLeafAddress (subtree u)) := by
  change t.fringe? _ = _
  rw [fringe?_append, fringe_subtree, Option.bind_some, fringe_rightmostLeafAddress]

/-- The rightmost-leaf representative of the expanded white corner at a DFS position. -/
def rightmostLeafProjection (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    LeafVertex L.tree :=
  let u := L.tree.dfsEquiv j
  ⟨⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩,
    isLeaf_rightmostLeaf u⟩

private def sourceCorner (L : WellLabelledPlaneTree) (i : Fin (L.tree.size - 1)) :
    Fin L.tree.size := ⟨i.1, by omega⟩

private abbrev ExpandedWhiteVertex (t : PlaneTree) :=
  {u : t.Vertex // Even u.1.length}

private def jsWhiteLeafEquiv (t : PlaneTree) :
    ExpandedWhiteVertex t ≃ LeafVertex (jsCollapseEven t) :=
  (Equiv.ofBijective (jsVertexMap t) (jsVertexMap_bijective t)).subtypeEquiv
    (isLeaf_jsVertexMap_iff t)

private def expandedLeafEquiv (t : PlaneTree) :
    ExpandedWhiteVertex (jsExpandEven t) ≃ LeafVertex t :=
  (jsWhiteLeafEquiv (jsExpandEven t)).trans
    (Equiv.cast (congrArg LeafVertex (jsCollapseEven_jsExpandEven t)))

-- The complete address contour, by the fold from BGW.Tree.ContourVertices.
private def mobileContour : PlaneTree → List (List ℕ) := PlaneTree.vertexContour

private theorem mobileContour_length (t : PlaneTree) :
    (mobileContour t).length = 2 * (t.size - 1) + 1 := by
  exact PlaneTree.length_vertexContour t

private theorem mobileContour_white_bound (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    2 * j.1 < (mobileContour (jsExpandEven L.tree)).length := by
  rw [mobileContour_length, size_jsExpandEven]
  have hj := j.2
  omega

private theorem mobileContour_white_get (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    let a := (mobileContour (jsExpandEven L.tree))[2 * j.1]'(mobileContour_white_bound L j)
    (jsExpandEven L.tree).IsVertex a ∧ Even a.length := by
  dsimp only
  constructor
  · exact (mem_vertexContour_iff _ _).mp (List.getElem_mem _)
  · have h := vertexContour_parity (jsExpandEven L.tree) (2 * j.1) (mobileContour_white_bound L j)
    change Even ((jsExpandEven L.tree).vertexContour[2 * j.1]'(
      mobileContour_white_bound L j)).length
    rw [Nat.even_iff]
    omega

private def expandedWhiteCorner (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    ExpandedWhiteVertex (jsExpandEven L.tree) :=
  ⟨⟨(mobileContour (jsExpandEven L.tree))[2 * j.1]'(mobileContour_white_bound L j),
      (mobileContour_white_get L j).1⟩, (mobileContour_white_get L j).2⟩

/-- The leaf associated by JS collapse to a visit of the expanded white contour. -/
def bdgjsWhiteContourLeaf (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    LeafVertex L.tree :=
  expandedLeafEquiv L.tree (expandedWhiteCorner L j)

private theorem leafCast_address {t s : PlaneTree} (h : t = s) (u : LeafVertex t) :
    (Equiv.cast (congrArg LeafVertex h) u).1.1 = u.1.1 := by
  subst s
  rfl

/-- JS identifies white contour position `j` with the rightmost leaf at DFS position `j`. -/
theorem bdgjs_whiteContour_projection (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    bdgjsWhiteContourLeaf L j = rightmostLeafProjection L j := by
  have h := jsEvenAddress_whiteAddresses (jsExpandEven L.tree)
  rw [jsCollapseEven_jsExpandEven] at h
  have he := congrArg (fun l : List (List ℕ) => l[j.1]?) h
  have hidx : 2 * j.1 < (jsExpandEven L.tree).vertexContour.length :=
    mobileContour_white_bound L j
  rw [List.getElem?_map, getElem?_whiteAddresses, List.getElem?_eq_getElem hidx] at he
  rw [projectedDFS, List.getElem?_map, getElem?_vertices_dfsEquiv L.tree j] at he
  simp only [Option.map_some, Option.some.injEq] at he
  apply Subtype.ext
  apply Subtype.ext
  change (Equiv.cast (congrArg LeafVertex (jsCollapseEven_jsExpandEven L.tree))
    (jsWhiteLeafEquiv (jsExpandEven L.tree) (expandedWhiteCorner L j))).1.1 =
      (L.tree.dfsEquiv j).1 ++ rightmostLeafAddress (subtree (L.tree.dfsEquiv j))
  rw [leafCast_address (jsCollapseEven_jsExpandEven L.tree)]
  change jsEvenAddress (jsExpandEven L.tree) ((jsExpandEven L.tree).vertexContour[2 * j.1]'hidx) = _
  simpa only [projectedAddress, fringe_subtree (L.tree.dfsEquiv j), Option.map_some,
    Option.getD_some] using he

private theorem label_rightmostLeaf_aux (L : WellLabelledPlaneTree) (t : PlaneTree) :
    ∀ (u : L.tree.Vertex), subtree u = t →
      L.label ⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩ =
        L.label u := by
  induction t with
  | node ts ih =>
    intro u hu
    cases ts using List.reverseRecOn with
    | nil =>
      have hac : rightmostLeafAddress (subtree u) = [] := by rw [hu]; rfl
      exact congrArg L.label (Subtype.ext (by simp [hac]))
    | append_singleton ts t =>
      have hd : outdegree u = ts.length + 1 := by simp [outdegree, hu]
      let v := childVertex u ⟨ts.length, by omega⟩
      have hfr : L.tree.fringe? v.1 = some t := by
        change L.tree.fringe? (u.1 ++ [ts.length]) = _
        rw [fringe?_append, fringe_subtree, hu, Option.bind_some, fringe?_node_cons]
        simp
      have hv : subtree v = t := by
        rw [fringe_subtree] at hfr
        exact Option.some.inj hfr
      have hlast : L.label v = L.label u := by
        have hp : 0 < outdegree u := by omega
        have he : (⟨ts.length, by omega⟩ : Fin (outdegree u)) =
            ⟨outdegree u - 1, Nat.sub_lt hp zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        dsimp only [v]
        rw [he]
        exact L.label_last u hp
      refine Eq.trans (congrArg L.label (Subtype.ext ?_))
        ((ih t (by simp) v hv).trans hlast)
      change u.1 ++ rightmostLeafAddress (subtree u) =
        (u.1 ++ [ts.length]) ++ rightmostLeafAddress (subtree v)
      rw [hu, hv, rightmostLeafAddress_node, List.append_assoc]
      rfl

private theorem label_rightmostLeaf (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    L.label ⟨u.1 ++ rightmostLeafAddress (subtree u), isVertex_rightmostLeaf u⟩ =
      L.label u := label_rightmostLeaf_aux L (subtree u) u rfl

/-- The white contour has the same label as the corresponding DFS position. -/
theorem bdgjs_whiteContour_label (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    L.label (bdgjsWhiteContourLeaf L j).1 =
      L.label (L.tree.dfsEquiv j) := by
  rw [bdgjs_whiteContour_projection]
  exact label_rightmostLeaf L _

private theorem vertices_last_rightmostLeaf (t : PlaneTree) :
    t.vertices.getLast? = some (rightmostLeafAddress t) := by
  induction t with
  | node ts ih =>
    cases ts using List.reverseRecOn with
    | nil => rfl
    | append_singleton ts t =>
      rw [vertices_node, List.mapIdx_concat, List.flatten_append, List.flatten_singleton,
        ← List.cons_append, List.getLast?_append, List.getLast?_map, ih t (by simp),
        rightmostLeafAddress_node]
      rfl

private theorem dfs_terminal_rightmostLeaf (t : PlaneTree) :
    (t.dfsEquiv ⟨t.size - 1, by have hs := t.size_pos; omega⟩).1 =
      rightmostLeafAddress t := by
  have h := vertices_last_rightmostLeaf t
  rw [List.getLast?_eq_getElem?, length_vertices] at h
  exact Option.some.inj ((getElem?_vertices_dfsEquiv t
    ⟨t.size - 1, by have hs := t.size_pos; omega⟩).symm.trans h)

/-- The terminal DFS corner has the same rightmost-leaf projection as corner zero. -/
theorem rightmostLeafProjection_terminal (L : WellLabelledPlaneTree) :
    rightmostLeafProjection L ⟨L.tree.size - 1, by
      have hs := L.tree.size_pos; omega⟩ =
      rightmostLeafProjection L ⟨0, L.tree.size_pos⟩ := by
  let t := L.tree
  let u := t.dfsEquiv ⟨t.size - 1, by have hs := t.size_pos; omega⟩
  let v := t.dfsEquiv ⟨0, t.size_pos⟩
  have hu : u.1 = rightmostLeafAddress t := dfs_terminal_rightmostLeaf t
  have hv : v.1 = [] := dfsEquiv_zero_val t
  have hsubU : subtree u = leaf := by
    have h := fringe_subtree u
    rw [hu, fringe_rightmostLeafAddress] at h
    exact (Option.some.inj h).symm
  have hsubV : subtree v = t := by
    have h := fringe_subtree v
    rw [hv, fringe?_nil] at h
    exact (Option.some.inj h).symm
  apply Subtype.ext
  apply Subtype.ext
  change u.1 ++ rightmostLeafAddress (subtree u) =
    v.1 ++ rightmostLeafAddress (subtree v)
  rw [hu, hv, hsubU, hsubV]
  change rightmostLeafAddress t ++ [] = [] ++ rightmostLeafAddress t
  simp

private def whiteContourLeaf (L : WellLabelledPlaneTree)
    (i : Fin (L.tree.size - 1)) : LeafVertex L.tree :=
  bdgjsWhiteContourLeaf L (sourceCorner L i)

private def whiteContourLabel (L : WellLabelledPlaneTree) (i : Fin (L.tree.size - 1)) : ℤ :=
  L.label (whiteContourLeaf L i).1

private def cyclicWhiteContour (L : WellLabelledPlaneTree)
    (i : Fin (L.tree.size - 1)) : List (Fin (L.tree.size - 1)) :=
  (List.range (L.tree.size - 1)).map fun s =>
    ⟨(i.1 + 1 + s) % (L.tree.size - 1), Nat.mod_lt _ (by have hi := i.2; omega)⟩

/-- The first strictly later label-descent corner on the expanded white contour. -/
def bdgjsSuccessor (L : WellLabelledPlaneTree) (i : Fin (L.tree.size - 1)) :
    Option (Fin (L.tree.size - 1)) :=
  if whiteContourLabel L i = minLabel L then none else
    (cyclicWhiteContour L i).find? fun j =>
      decide (whiteContourLabel L j = whiteContourLabel L i - 1)

private def minimumSourceFind (L : WellLabelledPlaneTree) : Option (Fin (L.tree.size - 1)) :=
  (List.finRange (L.tree.size - 1)).find? fun i =>
    decide (whiteContourLabel L i = minLabel L)

private theorem minimumSourceFind_isSome (L : WellLabelledPlaneTree)
    (h : 1 < L.tree.size) : (minimumSourceFind L).isSome := by
  have hmem := Finset.min'_mem (labelRange L) (labelRange_nonempty L)
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
  let j := L.tree.dfsEquiv.symm u
  have hj : L.label (bdgjsWhiteContourLeaf L j).1 = minLabel L := by
    rw [bdgjs_whiteContour_label, Equiv.apply_symm_apply]
    exact hu
  unfold minimumSourceFind
  apply List.find?_isSome.mpr
  by_cases hlt : j.1 < L.tree.size - 1
  · exact ⟨⟨j.1, hlt⟩, List.mem_finRange _, decide_eq_true hj⟩
  · have hval : j.1 = L.tree.size - 1 := by have hb := j.2; omega
    refine ⟨⟨0, by omega⟩, List.mem_finRange _, decide_eq_true ?_⟩
    change L.label (bdgjsWhiteContourLeaf L ⟨0, L.tree.size_pos⟩).1 = minLabel L
    have he : j = ⟨L.tree.size - 1, by omega⟩ := Fin.ext hval
    rw [bdgjs_whiteContour_projection, ← rightmostLeafProjection_terminal]
    rw [bdgjs_whiteContour_projection, he] at hj
    exact hj

private def minimumSource (L : WellLabelledPlaneTree) (h : 1 < L.tree.size) :
    Fin (L.tree.size - 1) := (minimumSourceFind L).get (minimumSourceFind_isSome L h)

private theorem minimumSource_minimal (L : WellLabelledPlaneTree)
    (h : 1 < L.tree.size) : whiteContourLabel L (minimumSource L h) = minLabel L := by
  have he : minimumSourceFind L = some (minimumSource L h) :=
    Option.eq_some_of_isSome (minimumSourceFind_isSome L h)
  exact of_decide_eq_true (List.find?_some
    (p := fun i => decide (whiteContourLabel L i = minLabel L)) he)

private def addressLabel (L : WellLabelledPlaneTree) (a : List ℕ) : ℤ := by
  classical
  exact if h : L.tree.IsVertex a then L.label ⟨a, h⟩ else 0

private theorem addressLabel_of_vertex (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    addressLabel L u.1 = L.label u := dite_eq_left u.2

private theorem dfs_addresses_label_chain (L : WellLabelledPlaneTree) (t : PlaneTree) :
    ∀ a, L.tree.fringe? a = some t →
      (t.vertices.map (a ++ ·)).IsChain (fun u v => addressLabel L v ≥ addressLabel L u - 1) := by
  induction t with
  | node ts ih =>
    intro a ha
    let u : L.tree.Vertex := ⟨a, ⟨node ts, ha⟩⟩
    have hsub : subtree u = node ts := Option.some.inj ((fringe_subtree u).symm.trans ha)
    have hdegree : outdegree u = ts.length := by simp [outdegree, hsub]
    let block (i : ℕ) (s : PlaneTree) := s.vertices.map ((a ++ [i]) ++ ·)
    let blocks := [a] :: ts.mapIdx block
    have hflatten : ((node ts).vertices.map (a ++ ·)) = blocks.flatten := by
      simp only [vertices_node, blocks, List.map_cons, List.append_nil, List.map_flatten,
        List.flatten_cons, List.singleton_append]
      congr 1
      apply congrArg List.flatten
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, block,
        Function.comp_def, List.append_assoc, List.singleton_append]
    have hhead (i : ℕ) (hi : i < ts.length) :
        (block i ts[i]).head? = some (a ++ [i]) := by
      have h (s : PlaneTree) : s.vertices.head? = some [] := by cases s; simp
      simp [block, List.head?_map, h]
    have hlast (i : ℕ) (hi : i < ts.length) :
        (block i ts[i]).getLast? = some ((a ++ [i]) ++ rightmostLeafAddress ts[i]) := by
      simp [block, List.getLast?_map, vertices_last_rightmostLeaf]
    have hchild (i : ℕ) (hi : i < ts.length) :
        L.tree.fringe? (a ++ [i]) = some ts[i] := by
      rw [fringe?_append, ha, Option.bind_some, fringe?_node_cons,
        List.getElem?_eq_getElem hi]
      rfl
    have hchildLabel (i : ℕ) (hi : i < ts.length) :
        addressLabel L (a ++ [i]) = L.label (childVertex u ⟨i, by omega⟩) :=
      addressLabel_of_vertex L (childVertex u ⟨i, by omega⟩)
    have hlastLabel (i : ℕ) (hi : i < ts.length) :
        addressLabel L ((a ++ [i]) ++ rightmostLeafAddress ts[i]) =
          L.label (childVertex u ⟨i, by omega⟩) := by
      let v := childVertex u ⟨i, by omega⟩
      have hv : subtree v = ts[i] :=
        Option.some.inj ((fringe_subtree v).symm.trans (hchild i hi))
      rw [← hv]
      change addressLabel L (v.1 ++ rightmostLeafAddress (subtree v)) = L.label v
      exact (addressLabel_of_vertex L
        ⟨v.1 ++ rightmostLeafAddress (subtree v), isVertex_rightmostLeaf v⟩).trans
          (label_rightmostLeaf L v)
    have hne : [] ∉ blocks := by
      intro hb
      rcases List.mem_cons.mp hb with he | he
      · simp at he
      · obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp he
        have hh := hhead i hi
        rw [heq] at hh
        simp at hh
    rw [hflatten]
    apply (List.isChain_flatten hne).mpr
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.IsChain.singleton a
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
        exact ih ts[i] (List.getElem_mem hi) _ (hchild i hi)
    · apply List.isChain_iff_getElem.mpr
      intro i hi x hx y hy
      have hi' : i < ts.length := by simpa [blocks] using hi
      have hy' : y = a ++ [i] := by
        rw [show blocks[i + 1] = block i ts[i] from by
          simp only [blocks, List.getElem_cons_succ, List.getElem_mapIdx], hhead i hi'] at hy
        simpa [eq_comm] using hy
      subst y
      cases i with
      | zero =>
        change x ∈ (some a : Option (List ℕ)) at hx
        have hx' : x = a := by simpa [eq_comm] using hx
        subst x
        rw [hchildLabel 0 hi', addressLabel_of_vertex L u]
        exact L.label_first u (by omega)
      | succ i =>
        have hi₀ : i < ts.length := by omega
        rw [show blocks[i + 1] = block i ts[i] from by
          simp only [blocks, List.getElem_cons_succ, List.getElem_mapIdx], hlast i hi₀] at hx
        have hx' : x = (a ++ [i]) ++ rightmostLeafAddress ts[i] := by simpa [eq_comm] using hx
        subst x
        rw [hchildLabel (i + 1) hi', hlastLabel i hi₀]
        exact L.label_step u i (by omega)

private theorem whiteContourLabel_succ (L : WellLabelledPlaneTree)
    (i : Fin (L.tree.size - 1)) :
    L.label (bdgjsWhiteContourLeaf L ⟨i.1 + 1, by omega⟩).1 ≥ whiteContourLabel L i - 1 := by
  have hc : L.tree.vertices.IsChain (fun u v => addressLabel L v ≥ addressLabel L u - 1) := by
    simpa using dfs_addresses_label_chain L L.tree [] rfl
  let a : Fin L.tree.size := sourceCorner L i
  let b : Fin L.tree.size := ⟨i.1 + 1, by omega⟩
  have h := List.isChain_iff_getElem.mp hc i.1 (by rw [length_vertices]; omega)
  have ha : L.tree.vertices[i.1]'(by rw [length_vertices]; omega) = (L.tree.dfsEquiv a).1 :=
    (dfsEquiv_apply_val L.tree a).symm
  have hb : L.tree.vertices[i.1 + 1]'(by rw [length_vertices]; omega) =
      (L.tree.dfsEquiv b).1 := (dfsEquiv_apply_val L.tree b).symm
  rw [ha, hb, addressLabel_of_vertex, addressLabel_of_vertex] at h
  change L.label (bdgjsWhiteContourLeaf L b).1 ≥ L.label (bdgjsWhiteContourLeaf L a).1 - 1
  rwa [bdgjs_whiteContour_label, bdgjs_whiteContour_label]

private theorem whiteContourLabel_cyclic_step (L : WellLabelledPlaneTree)
    (i : Fin (L.tree.size - 1)) :
    whiteContourLabel L ⟨(i.1 + 1) % (L.tree.size - 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ≥
      whiteContourLabel L i - 1 := by
  let next : Fin (L.tree.size - 1) :=
    ⟨(i.1 + 1) % (L.tree.size - 1), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  change L.label (bdgjsWhiteContourLeaf L (sourceCorner L next)).1 ≥ whiteContourLabel L i - 1
  have h := whiteContourLabel_succ L i
  by_cases hi : i.1 + 1 < L.tree.size - 1
  · have he : sourceCorner L next = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rwa [he]
  · have hlast : i.1 + 1 = L.tree.size - 1 := by omega
    have he : (⟨i.1 + 1, by omega⟩ : Fin L.tree.size) =
        ⟨L.tree.size - 1, by omega⟩ := Fin.ext hlast
    have hnext : sourceCorner L next = ⟨0, L.tree.size_pos⟩ :=
      Fin.ext (by change (i.1 + 1) % (L.tree.size - 1) = 0; rw [hlast, Nat.mod_self])
    rw [he, bdgjs_whiteContour_projection, rightmostLeafProjection_terminal,
      ← bdgjs_whiteContour_projection] at h
    rwa [hnext]

/-- Precisely the minimum-labelled source corners are sent to the distinguished point. -/
theorem bdgjsSuccessor_none_iff (L : WellLabelledPlaneTree)
    (i : Fin (L.tree.size - 1)) :
    bdgjsSuccessor L i = none ↔
      L.label (bdgjsWhiteContourLeaf L ⟨i.1, by omega⟩).1 = minLabel L := by
  have hdef : L.label (bdgjsWhiteContourLeaf L ⟨i.1, by omega⟩).1 =
      whiteContourLabel L i := rfl
  rw [hdef]
  by_cases hi : whiteContourLabel L i = minLabel L
  · simp [bdgjsSuccessor, hi]
  · rw [bdgjsSuccessor, ite_eq_right hi, iff_false_intro hi, iff_false]
    intro hnone
    have hN : 0 < L.tree.size - 1 := by have h := i.2; omega
    let j := minimumSource L (by omega)
    have hj : whiteContourLabel L j = minLabel L := minimumSource_minimal L (by omega)
    have hle : minLabel L ≤ whiteContourLabel L i := by
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨(whiteContourLeaf L i).1, Finset.mem_univ _, rfl⟩
    let f (k : ℕ) : ℤ := whiteContourLabel L
      ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩
    have hf0 : f 0 = whiteContourLabel L i := by simp [f, Nat.mod_eq_of_lt i.2]
    have hf (k : ℕ) : f (k + 1) ≥ f k - 1 := by
      have h := whiteContourLabel_cyclic_step L
        ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩
      simpa only [f, Nat.mod_add_mod, Nat.add_assoc] using h
    let k := (j.1 + (L.tree.size - 1) - i.1) % (L.tree.size - 1)
    have hk : k < L.tree.size - 1 := Nat.mod_lt _ hN
    have he : ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩ = j := by
      apply Fin.ext
      dsimp only [k]
      rw [Nat.add_mod_mod, show i.1 + (j.1 + (L.tree.size - 1) - i.1) =
        j.1 + (L.tree.size - 1) by have hib := i.2; omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.2]
    have hfk : f k < f 0 := by
      rw [hf0]
      change whiteContourLabel L ⟨(i.1 + k) % (L.tree.size - 1), Nat.mod_lt _ hN⟩ < _
      rw [he, hj]
      omega
    have hex : ∃ k, f k < f 0 := ⟨k, hfk⟩
    let r := Nat.find hex
    have hr : f r < f 0 := Nat.find_spec hex
    have hrle : r ≤ k := Nat.find_min' hex hfk
    have hrp : 0 < r := by
      by_contra! h
      have heq : r = 0 := by omega
      rw [heq] at hr
      exact lt_irrefl _ hr
    have hprev : f 0 ≤ f (r - 1) :=
      not_lt.mp (Nat.find_min hex (by change r - 1 < r; omega))
    have hdrop := hf (r - 1)
    rw [show r - 1 + 1 = r by omega] at hdrop
    apply List.find?_eq_none.mp hnone ⟨(i.1 + r) % (L.tree.size - 1), Nat.mod_lt _ hN⟩
    · apply List.mem_map.mpr
      refine ⟨r - 1, List.mem_range.mpr (by omega), Fin.ext ?_⟩
      change (i.1 + 1 + (r - 1)) % (L.tree.size - 1) = _
      congr 1
      omega
    · apply decide_eq_true
      change f r = whiteContourLabel L i - 1
      omega

private theorem internalSource_bound (L : WellLabelledPlaneTree)
    (u : InternalVertex L.tree) : (L.tree.dfsEquiv.symm u.1).1 < L.tree.size - 1 := by
  let j := L.tree.dfsEquiv.symm u.1
  by_contra! h
  have hlast : j = ⟨L.tree.size - 1, by have hs := L.tree.size_pos; omega⟩ := Fin.ext (by
    change j.1 = L.tree.size - 1
    change L.tree.size - 1 ≤ j.1 at h
    have hj := j.2
    omega)
  have hu : u.1.1 = rightmostLeafAddress L.tree := by
    have hdu : L.tree.dfsEquiv j = u.1 := Equiv.apply_symm_apply _ _
    rw [← hdu, hlast]
    exact dfs_terminal_rightmostLeaf L.tree
  have hleaf : subtree u.1 = leaf := by
    have hf := fringe_subtree u.1
    rw [hu, fringe_rightmostLeafAddress] at hf
    exact (Option.some.inj hf).symm
  have hd := u.2
  simp [outdegree, hleaf, PlaneTree.leaf] at hd

/-- Independent local bridge choices at all internal vertices of a shape. -/
abbrev BridgeChoices (t : PlaneTree) := ∀ u : InternalVertex t, LabelBridge (outdegree u.1)

private def choiceIncrement {t : PlaneTree} (b : BridgeChoices t) (u : t.Vertex)
    (k i : ℕ) : ℤ := by
  classical
  exact if hu : t.IsVertex (u.1.take k) then
    let v : t.Vertex := ⟨u.1.take k, hu⟩
    if hi : i < outdegree v then
      (b ⟨v, by omega⟩).value
        ⟨i + 1, by change i + 1 < outdegree v + 1; omega⟩
    else 0
  else 0

/-- Reconstruct a root-zero label by summing selected bridge increments along each address. -/
private def labelOfChoices {t : PlaneTree} (b : BridgeChoices t) (u : t.Vertex) : ℤ :=
  (u.1.mapIdx fun k i => choiceIncrement b u k i).sum

private theorem labelOfChoices_root {t : PlaneTree} (b : BridgeChoices t) :
    labelOfChoices b ⟨[], isVertex_nil t⟩ = 0 := by
  simp [labelOfChoices]

private def incrementAtPrefix {t : PlaneTree} (b : BridgeChoices t)
    (a : List ℕ) (i : ℕ) : ℤ := by
  classical
  exact if ha : t.IsVertex a then
    let v : t.Vertex := ⟨a, ha⟩
    if hi : i < outdegree v then
      (b ⟨v, by omega⟩).value ⟨i + 1, by change i + 1 < outdegree v + 1; omega⟩
    else 0
  else 0

private theorem choiceIncrement_eq_prefix {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (k i : ℕ) :
    choiceIncrement b u k i = incrementAtPrefix b (u.1.take k) i := rfl

private theorem labelOfChoices_child {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (i : Fin (outdegree u)) :
    labelOfChoices b (childVertex u i) =
      labelOfChoices b u + (b ⟨u, Nat.zero_lt_of_lt i.2⟩).value i.succ := by
  let v := childVertex u i
  change ((u.1 ++ [i.1]).mapIdx (fun k j => choiceIncrement b v k j)).sum = _
  rw [List.mapIdx_concat, List.sum_append, List.sum_singleton]
  have hmap : u.1.mapIdx (fun k j => choiceIncrement b v k j) =
      u.1.mapIdx (fun k j => choiceIncrement b u k j) := by
    apply List.ext_getElem (by simp)
    intro k hk _
    have hkle : k ≤ u.1.length := by simp only [List.length_mapIdx] at hk; omega
    simp only [List.getElem_mapIdx]
    have ht : v.1.take k = u.1.take k := List.take_append_of_le_length hkle
    rw [choiceIncrement_eq_prefix, choiceIncrement_eq_prefix, ht]
  rw [hmap]
  change labelOfChoices b u + choiceIncrement b v u.1.length i.1 = _
  congr 1
  have htake : v.1.take u.1.length = u.1 := List.take_left
  rw [choiceIncrement_eq_prefix, htake]
  unfold incrementAtPrefix
  rw [dite_eq_left u.2]
  exact dite_eq_left i.2

private theorem labelOfChoices_first {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (h : 0 < outdegree u) :
    labelOfChoices b (childVertex u ⟨0, h⟩) ≥ labelOfChoices b u - 1 := by
  rw [labelOfChoices_child]
  let i : Fin (outdegree u) := ⟨0, h⟩
  have hs := (b ⟨u, h⟩).step i
  rw [show i.castSucc = 0 from rfl, (b ⟨u, h⟩).start] at hs
  change _ ≤ labelOfChoices b u + (b ⟨u, h⟩).value i.succ
  omega

private theorem labelOfChoices_step {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (i : ℕ) (hi : i + 1 < outdegree u) :
    labelOfChoices b (childVertex u ⟨i + 1, hi⟩) ≥
      labelOfChoices b (childVertex u ⟨i, by omega⟩) - 1 := by
  rw [labelOfChoices_child, labelOfChoices_child]
  let j : Fin (outdegree u) := ⟨i + 1, hi⟩
  let k : Fin (outdegree u) := ⟨i, by omega⟩
  have hs := (b ⟨u, by omega⟩).step j
  change (b ⟨u, by omega⟩).value j.succ ≥ (b ⟨u, by omega⟩).value k.succ - 1 at hs
  change labelOfChoices b u + (b ⟨u, by omega⟩).value j.succ ≥
    labelOfChoices b u + (b ⟨u, by omega⟩).value k.succ - 1
  omega

private theorem labelOfChoices_last {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (h : 0 < outdegree u) :
    labelOfChoices b (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) =
      labelOfChoices b u := by
  rw [labelOfChoices_child]
  let i : Fin (outdegree u) := ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩
  change labelOfChoices b u + (b ⟨u, h⟩).value i.succ = _
  have hi : i.succ = Fin.last (outdegree u) := Fin.ext (by
    change outdegree u - 1 + 1 = outdegree u
    omega)
  rw [hi, (b ⟨u, h⟩).finish, add_zero]

private theorem card_labelBridge_zero : Nat.card (LabelBridge 0) = 1 := by
  let _ : Subsingleton (LabelBridge 0) :=
    ⟨fun b c => by
      have he : b.value = c.value := by
        funext i
        obtain rfl : i = 0 := Fin.ext (by have hi := i.2; change i.1 = 0; omega)
        exact b.start.trans c.start.symm
      cases b
      cases c
      cases he
      rfl⟩
  exact Nat.card_unique

private def degreeAtAddress (t : PlaneTree) (a : List ℕ) : ℕ :=
  ((t.fringe? a).map PlaneTree.rootDegree).getD 0

private theorem degrees_eq_map_address (t : PlaneTree) :
    t.degrees = t.vertices.map (degreeAtAddress t) := by
  induction t with
  | node ts ih =>
    rw [degrees_node, vertices_node, List.map_cons, List.map_flatten]
    have hroot : degreeAtAddress (node ts) [] = ts.length := by
      simp [degreeAtAddress]
    rw [hroot]
    congr 2
    apply List.ext_getElem (by simp)
    intro i hi _
    have hit : i < ts.length := by simpa only [List.length_map] using hi
    simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, ih _ (List.getElem_mem hit)]
    apply List.map_congr_left
    intro a _
    rw [Function.comp_apply]
    simp [degreeAtAddress, List.getElem?_eq_getElem hit]

private theorem weight_eq_prod_outdegree (t : PlaneTree) (w : ℕ → ℝ≥0∞) :
    t.weight w = ∏ u : t.Vertex, w (outdegree u) := by
  have hf : t.vertices.map (fun a => w (degreeAtAddress t a)) =
      List.ofFn (fun i : Fin t.size => w (outdegree (t.dfsEquiv i))) := by
    apply List.ext_getElem (by simp [length_vertices])
    intro i hi hi'
    let j : Fin t.size := ⟨i, by simpa using hi'⟩
    have hit : i < t.vertices.length := by simpa only [List.length_map] using hi
    simp only [List.getElem_map, List.getElem_ofFn]
    change w (degreeAtAddress t (t.vertices[i]'hit)) = w (outdegree (t.dfsEquiv j))
    rw [← show (t.dfsEquiv j).1 = t.vertices[i]'hit from dfsEquiv_apply_val t j]
    simp [degreeAtAddress, fringe_subtree, outdegree]
  rw [PlaneTree.weight, degrees_eq_map_address, List.map_map, Function.comp_def, hf,
    List.prod_ofFn]
  exact Equiv.prod_comp t.dfsEquiv (fun u => w (outdegree u))

end BGW.RandomMaps
