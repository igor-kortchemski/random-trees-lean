/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux11
public import BGW.Combinatorics.Dissection.Geodesic
public import BGW.Tree.GraphMetric
public import BGW.Tree.VertexFinite
public import BGW.MetricMeasure.RootedScalingBase
public import BGW.MetricMeasure.ScaledGHDist
public import BGW.Graph.Distance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.GromovHausdorff
import BGW.Combinatorics.Dissection.GeodesicAux

/-!
# Deterministic dissection metric transport

Root-aware planted leaves carry the induced tree metric. Their finite logarithmic approximation
bound and the [CurienHaasKortchemski2015] boundary distortion control the associated
    Gromov–Hausdorff distances in
[CurienHaasKortchemski2015], Proposition utile.
-/

@[expose] public section

noncomputable section

open Metric
open BGW.MetricMeasure
open scoped Topology

namespace BGW.Combinatorics.Dissection

/-- Vertices retained in [CurienHaasKortchemski2015] leaf space: the planted root or an ordinary
    leaf. -/
structure PlantedLeafPoint (t : PlantedTree) where
  /-- The underlying vertex of the planted tree. -/
  val : t.1.Vertex
  /-- The vertex is the planted root or an ordinary leaf. -/
  property : val.1 = [] ∨ t.1.IsLeaf val.1

namespace PlantedLeafPoint

/-- The planted root, retained even though it need not have outdegree zero. -/
def root (t : PlantedTree) : PlantedLeafPoint t :=
  ⟨⟨[], BGW.PlaneTree.isVertex_nil t.1⟩, Or.inl rfl⟩

/-- The retained leaf space is nonempty via its planted root. -/
instance instNonempty (t : PlantedTree) : Nonempty (PlantedLeafPoint t) := ⟨root t⟩

/-- The retained leaf space inherits finiteness through its injective vertex projection. -/
noncomputable instance instFintype (t : PlantedTree) : Fintype (PlantedLeafPoint t) :=
  Fintype.ofInjective PlantedLeafPoint.val (fun x y h => by
    cases x
    cases y
    cases h
    rfl)

/-- The retained leaf space carries the metric induced by its vertex projection. -/
noncomputable instance instMetricSpace (t : PlantedTree) : MetricSpace (PlantedLeafPoint t) :=
  MetricSpace.induced PlantedLeafPoint.val (fun x y h => by
    cases x
    cases y
    cases h
    rfl) inferInstance

/-- Distance on retained leaves is exactly their induced tree distance. -/
@[simp] theorem dist_eq (t : PlantedTree) (l l' : PlantedLeafPoint t) :
    dist l l' = dist l.1 l'.1 := rfl

end PlantedLeafPoint

/-- Minimum induced tree distance from a vertex to the root-aware planted leaf space. -/
def leafApproximationDist (t : PlantedTree) (v : t.1.Vertex) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun l : PlantedLeafPoint t => dist v l.1

/-- The nearest-leaf distance is bounded by the distance to each retained leaf. -/
theorem leafApproximationDist_le_dist (t : PlantedTree) (v : t.1.Vertex)
    (l : PlantedLeafPoint t) : leafApproximationDist t v ≤ dist v l.1 := by
  exact Finset.inf'_le _ (Finset.mem_univ l)

/-- Finiteness makes the nearest-leaf distance an attained minimum. -/
theorem exists_dist_eq_leafApproximationDist (t : PlantedTree) (v : t.1.Vertex) :
    ∃ l : PlantedLeafPoint t, dist v l.1 = leafApproximationDist t v := by
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun l : PlantedLeafPoint t => dist v l.1)
  exact ⟨l, hl.symm⟩

/-- A retained leaf has nearest-leaf distance zero. -/
@[simp] theorem leafApproximationDist_coe_self (t : PlantedTree)
    (l : PlantedLeafPoint t) : leafApproximationDist t l.1 = 0 := by
  apply le_antisymm
  · simpa using leafApproximationDist_le_dist t l.1 l
  · obtain ⟨l', hl'⟩ := exists_dist_eq_leafApproximationDist t l.1
    rw [← hl']
    exact dist_nonneg

/-- Nearest-leaf distance is nonnegative. -/
theorem leafApproximationDist_nonneg (t : PlantedTree) (v : t.1.Vertex) :
    0 ≤ leafApproximationDist t v := by
  obtain ⟨l, hl⟩ := exists_dist_eq_leafApproximationDist t v
  rw [← hl]
  exact dist_nonneg


open BGW.PlaneTree Internal

attribute [local instance 1000] Classical.propDecidable


private def plantedLeafOptionEquiv (t : PlantedTree) :
    PlantedLeafPoint t ≃ Option {v : t.1.Vertex // t.1.IsLeaf v.1} where
  toFun l := if h : l.1.1 = [] then none else some ⟨l.1, l.2.resolve_left h⟩
  invFun x := match x with
    | none => PlantedLeafPoint.root t
    | some v => ⟨v.1, Or.inr v.2⟩
  left_inv l := by
    dsimp
    split_ifs with h
    · cases l with
      | mk val hp =>
        cases val with
        | mk u hu =>
          dsimp at h
          subst u
          rfl
    · rfl
  right_inv x := by
    cases x with
    | none => rfl
    | some v =>
      dsimp
      split_ifs with h
      · have hz : t.1 = BGW.PlaneTree.leaf := (BGW.PlaneTree.isLeaf_nil_iff t.1).mp (h ▸ v.2)
        have hd := t.2
        rw [hz] at hd
        simp [BGW.PlaneTree.leaf, BGW.PlaneTree.rootDegree] at hd
      · rfl

private theorem isLeaf_iff_degreeAt {t : BGW.PlaneTree} {u : List ℕ}
    (hu : t.IsVertex u) : t.IsLeaf u ↔ t.degreeAt u = 0 := by
  obtain ⟨s, hs⟩ := hu
  rw [degreeAt_of_fringe hs]
  constructor
  · intro h
    rw [show s = BGW.PlaneTree.leaf by
      exact Option.some.inj (hs.symm.trans h)]
    rfl
  · intro h
    have hz : s = BGW.PlaneTree.leaf := by
      cases s with
      | node ts =>
        apply BGW.PlaneTree.ext
        simpa [BGW.PlaneTree.rootDegree, BGW.PlaneTree.leaf] using h
    rw [hz] at hs
    exact hs

private theorem card_isLeaf (t : BGW.PlaneTree) :
    Fintype.card {v : t.Vertex // t.IsLeaf v.1} = t.degreeCount 0 := by
  classical
  let e : {v : t.Vertex // t.IsLeaf v.1} ≃
      {u // u ∈ t.vertices.toFinset.filter (fun u => t.IsLeaf u)} :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff t v.1.1).mpr v.1.2), v.2⟩⟩
      invFun := fun u =>
        have hu := Finset.mem_filter.mp u.2
        ⟨⟨u.1, (mem_vertices_iff t u.1).mp (List.mem_toFinset.mp hu.1)⟩, hu.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Fintype.card {v : t.Vertex // t.IsLeaf v.1} = Fintype.card
        {u // u ∈ t.vertices.toFinset.filter (fun u => t.IsLeaf u)} := Fintype.card_congr e
    _ = (t.vertices.toFinset.filter (fun u => t.IsLeaf u)).card := Fintype.card_coe _
    _ = List.countP (fun u => decide (t.IsLeaf u)) t.vertices :=
      (nodup_vertices t).card_eq_countP
    _ = t.degreeCount 0 := by
      rw [BGW.PlaneTree.degreeCount, ← map_degreeAt_vertices, List.count, List.countP_map]
      apply List.countP_congr
      intro u hu
      have hvertex : t.IsVertex u := (mem_vertices_iff t u).mp hu
      simp [isLeaf_iff_degreeAt hvertex]

private theorem card_plantedLeafPoint (t : PlantedTree) :
    Fintype.card (PlantedLeafPoint t) = t.1.degreeCount 0 + 1 := by
  classical
  rw [Fintype.card_congr (plantedLeafOptionEquiv t), Fintype.card_option, card_isLeaf]

private theorem degreeCount_eq_card (t : BGW.PlaneTree) (k : ℕ) :
    t.degreeCount k = Fintype.card {v : t.Vertex // t.degreeAt v.1 = k} := by
  classical
  let e : {v : t.Vertex // t.degreeAt v.1 = k} ≃
      {u // u ∈ t.vertices.toFinset.filter (fun u => t.degreeAt u = k)} :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff t v.1.1).mpr v.1.2), v.2⟩⟩
      invFun := fun u =>
        have hu := Finset.mem_filter.mp u.2
        ⟨⟨u.1, (mem_vertices_iff t u.1).mp (List.mem_toFinset.mp hu.1)⟩, hu.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    t.degreeCount k = List.countP (fun u => decide (t.degreeAt u = k)) t.vertices := by
      rw [BGW.PlaneTree.degreeCount, ← map_degreeAt_vertices, List.count, List.countP_map]
      apply List.countP_congr
      intro u hu
      simp
    _ = (t.vertices.toFinset.filter (fun u => t.degreeAt u = k)).card :=
      (nodup_vertices t).card_eq_countP.symm
    _ = Fintype.card {u // u ∈ t.vertices.toFinset.filter
        (fun u => t.degreeAt u = k)} := (Fintype.card_coe _).symm
    _ = Fintype.card {v : t.Vertex // t.degreeAt v.1 = k} := Fintype.card_congr e.symm

private theorem degreeCount_mirror (t : BGW.PlaneTree) (k : ℕ) :
    t.mirror.degreeCount k = t.degreeCount k := by
  rw [degreeCount_eq_card, degreeCount_eq_card]
  apply Fintype.card_congr
  refine ((reverseVertexEquiv PlaneTree.mirror mirror_node t).subtypeEquiv ?_).symm
  intro u
  obtain ⟨s, hs⟩ := u.2
  rw [degreeAt_of_fringe hs]
  have hm := mirroredPlantVertex_degree hs
  change t.mirror.degreeAt
    (reverseVertexEquiv PlaneTree.mirror mirror_node t u).1 = s.rootDegree at hm
  rw [hm]

private theorem card_plantedLeafPoint_plant (s : BGW.PlaneTree) :
    Fintype.card (PlantedLeafPoint (plantTree s)) = leafNumber s + 1 := by
  rw [card_plantedLeafPoint]
  simp [plantTree, BGW.PlaneTree.plant, BGW.PlaneTree.degreeCount, leafNumber]


private theorem length_mul_le_sum {l : List BGW.PlaneTree} {m : ℕ}
    (h : ∀ t ∈ l, m ≤ leafNumber t) : l.length * m ≤ (l.map leafNumber).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem a ht))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    omega

private theorem exists_leaf_length_le_log (t : BGW.PlaneTree) (ht : UnaryFree t) :
    ∃ u, t.IsLeaf u ∧ (u.length : ℝ) ≤ Real.log (leafNumber t) / Real.log 2 := by
  suffices ∀ n (s : BGW.PlaneTree), leafNumber s = n → UnaryFree s →
      ∃ u, s.IsLeaf u ∧ (u.length : ℝ) ≤ Real.log (leafNumber s) / Real.log 2 by
    exact this (leafNumber t) t rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hsn hs
    cases s with
    | node ts =>
      cases ts with
      | nil =>
        refine ⟨[], rfl, ?_⟩
        simp [leafNumber]
      | cons a l =>
        have hne : (a :: l).length ≠ 1 := by
          simpa using rootDegree_ne_one (node (a :: l)) hs
        have hlen : 2 ≤ (a :: l).length := by
          simp only [List.length_cons] at hne ⊢
          omega
        obtain ⟨i, hi⟩ := Finite.exists_min (fun i : Fin (a :: l).length =>
          leafNumber (a :: l)[i.1])
        have hic : (a :: l)[i.1]? = some (a :: l)[i.1] :=
          List.getElem?_eq_getElem i.2
        have hmin : ∀ q ∈ a :: l, leafNumber (a :: l)[i.1] ≤ leafNumber q := by
          intro q hq
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
          exact hi ⟨j, hj⟩
        have hsum := length_mul_le_sum hmin
        have hleaves := leafNumber_eq_sum_children (t := node (a :: l)) (by simp)
        have hhalf : 2 * leafNumber (a :: l)[i.1] ≤ leafNumber (node (a :: l)) := by
          simp only [children_node] at hleaves
          rw [hleaves]
          have hmul : 2 * leafNumber (a :: l)[i.1] ≤
              (a :: l).length * leafNumber (a :: l)[i.1] :=
            Nat.mul_le_mul_right _ hlen
          omega
        have hlt : leafNumber (a :: l)[i.1] < n := by
          rw [← hsn]
          exact leafNumber_child_lt (i := i.1) hs (by
            simpa only [children_node] using hic)
        obtain ⟨u, hu, hlog⟩ := ih _ hlt (a :: l)[i.1] rfl
          (unaryFree_child hs (by simpa only [children_node] using List.getElem_mem i.2))
        refine ⟨i.1 :: u, ?_, ?_⟩
        · change (node (a :: l)).fringe? (i.1 :: u) = some BGW.PlaneTree.leaf
          rw [fringe?_node_cons, hic, Option.bind_some]
          exact hu
        · have hcpos : 0 < leafNumber (a :: l)[i.1] := leafNumber_pos _
          have hhalfR : (2 : ℝ) * (leafNumber (a :: l)[i.1] : ℝ) ≤
              (leafNumber (node (a :: l)) : ℝ) := by exact_mod_cast hhalf
          have hmono := Real.log_le_log (by
            positivity : (0 : ℝ) < 2 * (leafNumber (a :: l)[i.1] : ℝ)) hhalfR
          rw [Real.log_mul (by norm_num) (by exact_mod_cast (Nat.ne_of_gt hcpos))] at hmono
          have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlog' := (le_div_iff₀ htwo).1 hlog
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          apply (le_div_iff₀ htwo).2
          nlinarith

private theorem exists_leaf_plant (s : BGW.PlaneTree) (hs : UnaryFree s)
    (v : (plantTree s).1.Vertex) :
    ∃ l : PlantedLeafPoint (plantTree s),
      @dist _ (BGW.PlaneTree.vertexMetricSpace _).toDist v l.1 ≤
        Real.log (leafNumber s) / Real.log 2 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases v with ⟨u, hu⟩
  cases u with
  | nil =>
      refine ⟨PlantedLeafPoint.root _, ?_⟩
      have hzero : @dist _ (BGW.PlaneTree.vertexMetricSpace _).toDist
          (⟨[], hu⟩ : (plantTree s).1.Vertex)
          (PlantedLeafPoint.root (plantTree s)).1 = 0 := dist_self _
      rw [hzero]
      apply div_nonneg _ htwo.le
      apply Real.log_nonneg
      exact_mod_cast leafNumber_pos s
  | cons i u =>
      obtain ⟨q, hq⟩ := hu
      have hi : i = 0 := by
        cases i with
        | zero => rfl
        | succ i => simp [plantTree, BGW.PlaneTree.plant] at hq
      subst i
      have hv : (plantTree s).1.IsVertex (0 :: u) := ⟨q, hq⟩
      have hsu : s.IsVertex u := ⟨q, by simpa [plantTree, BGW.PlaneTree.plant] using hq⟩
      obtain ⟨r, hr⟩ := hsu
      cases hloc : locate s 0 u with
      | none =>
          have hmap := locate_map_tree s 0 u
          rw [hloc] at hmap
          simp at hmap
          rw [← hmap] at hr
          contradiction
      | some z =>
          have hrz : s.fringe? u = some z.2 := by
            rw [← locate_map_tree s 0 u, hloc]
            rfl
          obtain ⟨w, hw, hbound⟩ := exists_leaf_length_le_log z.2
            (locate_unaryFree hs hloc)
          have hle : leafNumber z.2 ≤ leafNumber s := by
            have hb := locate_bounds hloc
            omega
          have hsw : s.IsLeaf (u ++ w) := by
            change s.fringe? (u ++ w) = some BGW.PlaneTree.leaf
            rw [fringe?_append, hrz]
            exact hw
          have hpw : (plantTree s).1.IsLeaf (0 :: (u ++ w)) := by
            change (BGW.PlaneTree.node [s]).fringe? (0 :: (u ++ w)) =
              some BGW.PlaneTree.leaf
            exact hsw
          let l : PlantedLeafPoint (plantTree s) :=
            ⟨⟨0 :: (u ++ w), hpw.isVertex⟩, Or.inr hpw⟩
          have hlca : lca (0 :: u) (0 :: (u ++ w)) = 0 :: u :=
            (lca_eq_left_iff _ _).mpr (List.cons_prefix_cons.mpr
              ⟨rfl, List.prefix_append u w⟩)
          have hdist : @dist _ (BGW.PlaneTree.vertexMetricSpace _).toDist
            (⟨0 :: u, hv⟩ : (plantTree s).1.Vertex) l.1 = w.length := by
            change (graphDist (0 :: u) (0 :: (u ++ w)) : ℝ) = w.length
            rw [graphDist, hlca]
            congr 1
            simp only [List.length_cons, List.length_append]
            omega
          refine ⟨l, ?_⟩
          change @dist _ (BGW.PlaneTree.vertexMetricSpace _).toDist
            (⟨0 :: u, hv⟩ : (plantTree s).1.Vertex) l.1 ≤ _
          calc
            _ = (w.length : ℝ) := hdist
            _ ≤ Real.log (leafNumber z.2) / Real.log 2 := hbound
            _ ≤ Real.log (leafNumber s) / Real.log 2 :=
              div_le_div_of_nonneg_right
                (Real.log_le_log (by exact_mod_cast leafNumber_pos z.2)
                  (by exact_mod_cast hle)) htwo.le

/-- Descendant-leaf counting bounds every vertex by the base-two logarithm of the number of
root-aware planted leaves, provided the unplanted tree has no unary vertex. -/
theorem leafApproximationDist_le_log (t : PlantedTree)
    (hunary : (unplantTree t).degreeCount 1 = 0) (v : t.1.Vertex) :
    leafApproximationDist t v ≤
      Real.log (Fintype.card (PlantedLeafPoint t) : ℝ) / Real.log 2 := by
  generalize hsdef : unplantTree t = s at hunary
  have he : plantTree s = t := by
    rw [← hsdef]
    exact plantTree_unplantTree t
  subst t
  have hs : UnaryFree s := hunary
  obtain ⟨l, hl⟩ := exists_leaf_plant s hs v
  refine (leafApproximationDist_le_dist _ _ l).trans ?_
  rw [card_plantedLeafPoint_plant]
  refine hl.trans (div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le)
  apply Real.log_le_log (by exact_mod_cast leafNumber_pos s)
  exact_mod_cast Nat.le_add_right (leafNumber s) 1

/-- The root-aware planted leaf space approximates all vertices in GH distance by the same
logarithm of planted-leaf cardinality. -/
theorem ghDist_leafTree_le_log (t : PlantedTree)
    (hunary : (unplantTree t).degreeCount 1 = 0) :
    GromovHausdorff.ghDist (PlantedLeafPoint t) t.1.Vertex ≤
      Real.log (Fintype.card (PlantedLeafPoint t) : ℝ) / Real.log 2 := by
  classical
  simpa only [zero_add, zero_div] using
    (GromovHausdorff.ghDist_le_of_approx_subsets
      (X := PlantedLeafPoint t) (Y := t.1.Vertex) (s := Set.univ)
      (fun l => l.1.1) (ε₁ := 0) (ε₂ := 0)
      (ε₃ := Real.log (Fintype.card (PlantedLeafPoint t) : ℝ) / Real.log 2)
      (fun x => ⟨x, Set.mem_univ x, by simp⟩)
      (fun v => by
        obtain ⟨l, hl⟩ := exists_dist_eq_leafApproximationDist t v
        exact ⟨⟨l, Set.mem_univ _⟩, by
          change dist v l.1 ≤ _
          rw [hl]
          exact leafApproximationDist_le_log t hunary v⟩)
      (fun x y => by
        change |dist x.1 y.1 - dist x.1.1 y.1.1| ≤ 0
        simp only [PlantedLeafPoint.dist_eq, sub_self, abs_zero, le_refl]))

/-- Every nonzero boundary index labels an ordinary leaf of the drawn planted dual. -/
private theorem isLeaf_clockwiseBoundaryDual {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    {k : Fin (n + 1)} (hk : k ≠ 0) :
    (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.IsLeaf (clockwiseBoundaryDual hn D k).1 := by
  exact (isLeaf_iff_degreeAt (clockwiseBoundaryDual hn D k).2).2
    (degreeAt_clockwiseBoundaryDual hn D hk)

/-- Package a boundary address with its root-or-ordinary-leaf certificate. -/
private def clockwiseBoundaryLeaf {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror) :=
  ⟨clockwiseBoundaryDual hn D k, by
    by_cases hk : k = 0
    · left
      subst k
      rw [clockwiseBoundaryDual_zero]
    · exact Or.inr (isLeaf_clockwiseBoundaryDual hn D hk)⟩

/-- Equality of retained leaves is equality of their vertex projections. -/
@[ext] theorem PlantedLeafPoint.ext {t : PlantedTree} {x y : PlantedLeafPoint t}
    (h : x.1 = y.1) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- The boundary addresses retain distinct polygon indices. -/
private theorem clockwiseBoundaryLeaf_injective {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) : Function.Injective (clockwiseBoundaryLeaf hn D) := by
  intro k l h
  have h' : clockwiseBoundaryDual hn D k = clockwiseBoundaryDual hn D l := congrArg
    PlantedLeafPoint.val h
  let label := Classical.choose (exists_isClockwiseMirroredPlantedDualLabel hn D)
  have hlabel : IsClockwiseMirroredPlantedDualLabel D (plantTree (clockwiseSuccessorDualTree hn D).mirror) label :=
    Classical.choose_spec (exists_isClockwiseMirroredPlantedDualLabel hn D)
  have hl := congrArg label h'
  rw [label_clockwiseBoundaryDual hn D k hlabel, label_clockwiseBoundaryDual hn D l hlabel] at hl
  exact Sum.inr.inj hl

/-- The drawn [CurienHaasKortchemski2015] dual has exactly one retained planted leaf per polygon
    vertex. -/
@[simp] theorem card_plantedLeafPoint_clockwiseMirroredDual {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) :
    Fintype.card (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror)) = n + 1 := by
  rw [card_plantedLeafPoint_plant]
  change (clockwiseSuccessorDualTree hn D).mirror.degreeCount 0 + 1 = n + 1
  rw [degreeCount_mirror, degreeCount_zero_clockwiseSuccessorDualTree]

/-- Every root-aware planted leaf occurs at some boundary index. -/
private theorem clockwiseBoundaryLeaf_surjective {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) : Function.Surjective (clockwiseBoundaryLeaf hn D) := by
  let e := (Fintype.equivFinOfCardEq (card_plantedLeafPoint_clockwiseMirroredDual hn D)).symm
  let f := e.symm ∘ clockwiseBoundaryLeaf hn D
  have hf : Function.Injective f := e.symm.injective.comp (clockwiseBoundaryLeaf_injective hn D)
  have hs := Finite.injective_iff_surjective.mp hf
  intro l
  obtain ⟨k, hk⟩ := hs (e.symm l)
  refine ⟨k, e.symm.injective ?_⟩
  exact hk

/-- The full boundary correspondence between polygon indices and root-aware planted leaves. -/
@[no_expose] noncomputable def clockwiseVertexEquivPlantedDualLeaf {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) :
    Fin (n + 1) ≃ PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror) :=
  Equiv.ofBijective (clockwiseBoundaryLeaf hn D)
    ⟨clockwiseBoundaryLeaf_injective hn D, clockwiseBoundaryLeaf_surjective hn D⟩

/-- The boundary equivalence has exactly `clockwiseBoundaryDual` as its underlying vertex map. -/
@[simp] theorem clockwiseVertexEquivPlantedDualLeaf_apply {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1)) :
    ((clockwiseVertexEquivPlantedDualLeaf hn D) k).1 = clockwiseBoundaryDual hn D k := by
  rfl

/-- Boundary index zero is sent to the planted root. -/
theorem clockwiseVertexEquivPlantedDualLeaf_zero {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) :
    (clockwiseVertexEquivPlantedDualLeaf hn D) 0 =
      PlantedLeafPoint.root (plantTree (clockwiseSuccessorDualTree hn D).mirror) := by
  apply PlantedLeafPoint.ext
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  exact clockwiseBoundaryDual_zero hn D

/-- [CurienHaasKortchemski2015] nearest-leaf estimate, with the logarithm in polygon cardinality. -/
theorem leafApproximationDist_clockwiseMirroredDual_le_log {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1))
    (v : (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.Vertex) :
    leafApproximationDist (plantTree (clockwiseSuccessorDualTree hn D).mirror) v ≤
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 := by
  have hum : UnaryFree (clockwiseSuccessorDualTree hn D).mirror := by
    change (clockwiseSuccessorDualTree hn D).mirror.degreeCount 1 = 0
    rw [degreeCount_mirror, degreeCount_one_clockwiseSuccessorDualTree]
  have h := leafApproximationDist_le_log (plantTree (clockwiseSuccessorDualTree hn D).mirror) hum v
  rwa [card_plantedLeafPoint_clockwiseMirroredDual hn D] at h

/-- [CurienHaasKortchemski2015] leaf-space GH estimate, with the logarithm in polygon
    cardinality. -/
theorem ghDist_clockwiseMirroredDual_leaves_vertices_le_log {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    GromovHausdorff.ghDist (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror))
        (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.Vertex ≤
      Real.log ((n + 1 : ℕ) : ℝ) / Real.log 2 := by
  have hum : UnaryFree (clockwiseSuccessorDualTree hn D).mirror := by
    change (clockwiseSuccessorDualTree hn D).mirror.degreeCount 1 = 0
    rw [degreeCount_mirror, degreeCount_one_clockwiseSuccessorDualTree]
  have h := ghDist_leafTree_le_log (plantTree (clockwiseSuccessorDualTree hn D).mirror) hum
  rwa [card_plantedLeafPoint_clockwiseMirroredDual hn D] at h

/-- Maximum ordered-pair distortion between the native dissection distance and the positively
scaled induced metric on the root-aware planted leaves of the drawn mirrored dual. -/
noncomputable def clockwiseBoundaryDistortion {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (c : Set.Ioi (0 : ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin (n + 1) × Fin (n + 1) =>
    |((ClockwiseDissection.graph hn D).dist p.1 p.2 : ℝ) -
      (c : ℝ) * dist ((clockwiseVertexEquivPlantedDualLeaf hn D) p.1)
        ((clockwiseVertexEquivPlantedDualLeaf hn D) p.2)|

/-- Every ordered pair is bounded by the finite boundary distortion. -/
theorem abs_clockwiseGraph_dist_sub_scaledLeafDist_le {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (c : Set.Ioi (0 : ℝ)) (k l : Fin (n + 1)) :
    |((ClockwiseDissection.graph hn D).dist k l : ℝ) -
      (c : ℝ) * dist ((clockwiseVertexEquivPlantedDualLeaf hn D) k)
        ((clockwiseVertexEquivPlantedDualLeaf hn D) l)| ≤ clockwiseBoundaryDistortion hn D c := by
  let f : Fin (n + 1) × Fin (n + 1) → ℝ := fun p =>
    |((ClockwiseDissection.graph hn D).dist p.1 p.2 : ℝ) -
      (c : ℝ) * dist ((clockwiseVertexEquivPlantedDualLeaf hn D) p.1)
        ((clockwiseVertexEquivPlantedDualLeaf hn D) p.2)|
  change f (k, l) ≤ Finset.univ.sup' Finset.univ_nonempty f
  exact Finset.le_sup' _ (Finset.mem_univ (k, l))

/-- A uniform ordered-pair estimate bounds the finite boundary distortion. -/
theorem clockwiseBoundaryDistortion_le {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (c : Set.Ioi (0 : ℝ)) {δ : ℝ}
    (hδ : ∀ k l : Fin (n + 1),
      |((ClockwiseDissection.graph hn D).dist k l : ℝ) -
        (c : ℝ) * dist ((clockwiseVertexEquivPlantedDualLeaf hn D) k)
          ((clockwiseVertexEquivPlantedDualLeaf hn D) l)| ≤ δ) :
    clockwiseBoundaryDistortion hn D c ≤ δ := by
  exact Finset.sup'_le _ _ (fun p _ => hδ p.1 p.2)

/-- Boundary distortion is nonnegative, since it is a finite maximum of absolute values. -/
theorem clockwiseBoundaryDistortion_nonneg {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (c : Set.Ioi (0 : ℝ)) :
    0 ≤ clockwiseBoundaryDistortion hn D c := by
  exact (abs_nonneg _).trans (abs_clockwiseGraph_dist_sub_scaledLeafDist_le hn D c 0 0)

/-- The full indexed boundary correspondence gives the sharp half-distortion GH bound. -/
theorem ghDist_clockwiseDissection_le_boundaryDistortion {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (c : Set.Ioi (0 : ℝ)) :
    letI := (ClockwiseDissection.graph_connected hn D).metricSpace
    GromovHausdorff.ghDist (Fin (n + 1))
        (ScaledMetric c (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror))) ≤
      clockwiseBoundaryDistortion hn D c / 2 := by
  let _ := (ClockwiseDissection.graph_connected hn D).metricSpace
  apply ghDist_le_half_of_equiv_distortion
    ((clockwiseVertexEquivPlantedDualLeaf hn D).trans (ScaledMetric.equiv c _))
  intro k l
  change |((ClockwiseDissection.graph hn D).dist k l : ℝ) -
    dist (ScaledMetric.toScaled c ((clockwiseVertexEquivPlantedDualLeaf hn D) k))
      (ScaledMetric.toScaled c ((clockwiseVertexEquivPlantedDualLeaf hn D) l))| ≤ _
  rw [ScaledMetric.dist_toScaled]
  exact abs_clockwiseGraph_dist_sub_scaledLeafDist_le hn D c k l

/-- If the [CurienHaasKortchemski2015] boundary distortions tend to zero, so do the associated GH
    distances. Polygon
sizes, dissections and positive scales may all vary; nonnegativity is supplied by the finite
maximum and the GH metric rather than by redundant hypotheses. -/
theorem tendsto_ghDist_clockwiseDissection_of_boundaryDistortion (N : ℕ → ℕ) (hN : ∀ i, 2 ≤ N i)
    (D : ∀ i, ClockwiseDissection (N i + 1)) (c : ℕ → Set.Ioi (0 : ℝ))
    (hδ : Filter.Tendsto (fun i => clockwiseBoundaryDistortion (hN i) (D i) (c i))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun i =>
      letI := (ClockwiseDissection.graph_connected (hN i) (D i)).metricSpace
      GromovHausdorff.ghDist (Fin (N i + 1))
        (ScaledMetric (c i)
          (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree (hN i) (D i)).mirror))))
      Filter.atTop (𝓝 0) := by
  have hhalf := hδ.div_const 2
  rw [zero_div] at hhalf
  apply Filter.Tendsto.squeeze tendsto_const_nhds hhalf
  · intro i
    dsimp only
    unfold GromovHausdorff.ghDist
    exact dist_nonneg
  · intro i
    exact ghDist_clockwiseDissection_le_boundaryDistortion (hN i) (D i) (c i)

end BGW.Combinatorics.Dissection
