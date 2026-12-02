/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Tree.BranchingOff
public import BGW.Spine.SizeBias
public import BGW.StableTrees.OffspringMean
import Mathlib.Data.List.Indexes
/-!
# Leaf-pointed trees and generation size-biasing
Weights of leaf-pointed trees, their cut-and-graft identities, and the branching-off law along
an ancestral spine.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
namespace BGW.Spine.HeightTailAux
open BGW BGW.PlaneTree
private theorem tsum_pi_fin_prod_aux (g : ℕ) (D : Fin g → Type)
    (w : ∀ i, D i → ℝ≥0∞) :
    (∑' x : ∀ i, D i, ∏ i, w i (x i)) = ∏ i, ∑' y : D i, w i y := by
  induction g with
  | zero => simp
  | succ g ih =>
    calc
      _ = ∑' p : D 0 × (∀ i : Fin g, D i.succ),
          w 0 ((Fin.consEquiv D) p 0) *
            ∏ i : Fin g, w i.succ ((Fin.consEquiv D) p i.succ) :=
        by simpa only [Fin.prod_univ_succ] using
          ((Fin.consEquiv D).tsum_eq (fun x => ∏ i, w i (x i))).symm
      _ = ∑' p : D 0 × (∀ i : Fin g, D i.succ),
          w 0 p.1 * ∏ i : Fin g, w i.succ (p.2 i) := by
        apply tsum_congr
        intro p
        simp [Fin.consEquiv]
      _ = ∑' x : D 0, ∑' y : ∀ i : Fin g, D i.succ,
          w 0 x * ∏ i : Fin g, w i.succ (y i) :=
        @ENNReal.tsum_prod (D 0) (∀ i : Fin g, D i.succ)
          (fun x y => w 0 x * ∏ i : Fin g, w i.succ (y i))
      _ = ∑' x : D 0, w 0 x * ∏ i : Fin g, ∑' z : D i.succ, w i.succ z := by
        apply tsum_congr
        intro x
        rw [ENNReal.tsum_mul_left]
        exact congrArg (w 0 x * ·)
          (ih (fun i : Fin g => D i.succ) (fun i => w i.succ))
      _ = _ := by rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ]
private theorem tsum_family_size (g Q : ℕ) (D : Fin g → Type)
    (s : ∀ i, D i → ℕ) (w : ∀ i, D i → ℝ≥0∞) :
    (∑' x : ∀ i, D i, if ∑ i, s i (x i) = Q then ∏ i, w i (x i) else 0) =
      ∑' q : Fin g → ℕ, if ∑ i, q i = Q then
        ∏ i, (∑' x : D i, if s i x = q i then w i x else 0) else 0 := by classical
  symm
  calc
    _ = ∑' q : Fin g → ℕ, ∑' x : ∀ i, D i,
        if (∑ i, q i = Q) ∧ (∀ i, s i (x i) = q i) then ∏ i, w i (x i) else 0 := by
      apply tsum_congr
      intro q
      by_cases hq : ∑ i, q i = Q
      · simp only [hq, true_and, ite_true]
        rw [← tsum_pi_fin_prod_aux]
        apply tsum_congr
        intro x
        by_cases hx : ∀ i, s i (x i) = q i
        · simp [hx]
        · rw [ite_eq_right hx]
          push Not at hx
          obtain ⟨i, hi⟩ := hx
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      · simp [hq]
    _ = ∑' x : ∀ i, D i, ∑' q : Fin g → ℕ,
        if (∑ i, q i = Q) ∧ (∀ i, s i (x i) = q i) then ∏ i, w i (x i) else 0 :=
      ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro x
      rw [tsum_eq_single (fun i => s i (x i))]
      · simp
      · intro q hq
        rw [ite_eq_right]
        rintro ⟨-, hx⟩
        exact hq (funext fun i => (hx i).symm)
private def treeVectorEquiv (d : ℕ) :
    (Fin d → PlaneTree) ≃ {ts : PlaneForest // ts.length = d} where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun ts i := ts.1[i.val]'(by simpa only [ts.2] using i.isLt)
  left_inv f := by
    funext i
    simp only [List.getElem_ofFn]
  right_inv ts := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp only [List.length_ofFn, ts.2]
    · intro n hn hn'
      simp only [List.getElem_ofFn]
private theorem tsum_treeVector (μ : PMF ℕ) (d q : ℕ) :
    (∑' ts : Fin d → PlaneTree,
      if ∑ i, (ts i).size = q then ∏ i, weight μ (ts i) else 0) =
        forestWeight μ d q := by classical
  let F : {ts : PlaneForest // ts.length = d} → ℝ≥0∞ := fun ts =>
    if PlaneForest.size ts.1 = q then (ts.1.map (weight μ)).prod else 0
  let A : Set PlaneForest := {ts | ts.length = d}
  unfold forestWeight
  calc
    (∑' ts : Fin d → PlaneTree,
        if ∑ i, (ts i).size = q then ∏ i, weight μ (ts i) else 0) =
      ∑' ts : Fin d → PlaneTree, F (treeVectorEquiv d ts) := by
      apply tsum_congr
      intro ts
      simp only [F, treeVectorEquiv, Equiv.coe_fn_mk, PlaneForest.size, List.map_ofFn,
        Function.comp_apply, List.sum_ofFn, List.prod_ofFn]
    _ = ∑' ts : {ts : PlaneForest // ts.length = d}, F ts :=
      (treeVectorEquiv d).tsum_eq F
    _ = ∑' ts : PlaneForest, A.indicator
        (fun ts => if PlaneForest.size ts = q then (ts.map (weight μ)).prod else 0) ts :=
      (@tsum_subtype ℝ≥0∞ PlaneForest _ _ A
        (fun ts => if PlaneForest.size ts = q then (ts.map (weight μ)).prod else 0))
    _ = ∑' ts : PlaneForest,
        if ts.length = d ∧ PlaneForest.size ts = q then (ts.map (weight μ)).prod else 0 := by
      apply tsum_congr
      intro ts
      by_cases hd : ts.length = d <;> simp [A, Set.indicator, hd]
private theorem tsum_offSpine (μ : PMF ℕ) (g q : ℕ) (d : Fin g → ℕ) :
    (∑' off : ∀ i, Fin (d i) → PlaneTree,
      if ∑ i, ∑ j : Fin (d i), (off i j).size = q then
        ∏ i, ∏ j : Fin (d i), weight μ (off i j) else 0) =
      forestWeight μ (∑ i, d i) q := by
  rw [tsum_family_size g q (fun i => Fin (d i) → PlaneTree)
    (fun i off => ∑ j : Fin (d i), (off j).size)
    (fun i off => ∏ j : Fin (d i), weight μ (off j))]
  simp_rw [tsum_treeVector]
  exact forestWeight_vec μ d q
end BGW.Spine.HeightTailAux
namespace BGW.Spine
open BGW BGW.PlaneTree BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.Survival
/-- Leaf-pointed plane trees whose distinguished address has the prescribed height. -/
abbrev LeafPointedAtHeight (h : ℕ) :=
  {p : PlaneTree × List ℕ // p.1.IsLeaf p.2 ∧ p.2.length = h}
/-- Product of the offspring masses away from a distinguished address. This total function
requires no lookup or leaf premise; its probabilistic identities use `IsLeaf` explicitly. An absent
mark omits no vertex, so `pointedWeight` is then equal to the ordinary tree weight. -/
def pointedWeight (μ : PMF ℕ) (t : PlaneTree) (v : List ℕ) : ℝ≥0∞ :=
  ((t.vertices.filter fun w => w ≠ v).map fun w => μ (t.degreeAt w)).prod
private theorem filter_map_cons {t : PlaneTree} {i j : ℕ} {w : List ℕ} :
    (t.vertices.map (fun u => j :: u)).filter (fun z => z ≠ i :: w) =
      if j = i then (t.vertices.filter (fun u => u ≠ w)).map (fun u => i :: u)
      else t.vertices.map (fun u => j :: u) := by
  by_cases hji : j = i
  · subst j
    simp only [ite_true, List.filter_map]
    apply congrArg (List.map (fun u => i :: u))
    apply List.filter_congr
    intro u hu
    simp
  · rw [ite_eq_right hji, List.filter_eq_self]
    intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    simp [hji]
private theorem pointedWeight_cons {μ : PMF ℕ} {ts : List PlaneTree} {r : PlaneTree}
    {i : ℕ} {w : List ℕ} (hi : ts[i]? = some r) :
    pointedWeight μ (node ts) (i :: w) = μ ts.length *
      ∏ j : Fin ts.length, if j.val = i then pointedWeight μ r w else weight μ ts[j.val] := by
  have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
  have hfilter := filter_map_cons (t := r) (i := i) (j := i) (w := w)
  simp only [pointedWeight, vertices_node, List.filter_cons, List.filter_flatten]
  simp only [List.mapIdx_eq_ofFn, List.map_ofFn]
  simp [degreeAt, weight]
  apply congrArg (μ ts.length * ·)
  simp only [← List.prod_ofFn]
  apply congrArg List.prod
  apply List.ofFn_inj.mpr
  funext j
  by_cases h : j.val = i
  · subst i
    have htr : ts[j.val] = r := Option.some.inj
      ((List.getElem?_eq_getElem j.isLt).symm.trans hi)
    simp [List.filter_map, List.map_map, Function.comp_def, htr]
  · simp [h, List.filter_map, List.map_map, Function.comp_def]
    rw [← map_degreeAt_vertices]
    simp only [List.map_map, Function.comp_def, degreeAt]
private theorem prod_modify (μ : PMF ℕ) (ts : List PlaneTree) (i : ℕ)
    (f : PlaneTree → PlaneTree) :
    (((ts.modify i f).map (weight μ)).prod) =
      ∏ j : Fin ts.length,
        if j.val = i then weight μ (f ts[j.val]) else weight μ ts[j.val] := by
  induction ts generalizing i with
  | nil => cases i <;> simp
  | cons t ts ih =>
    cases i with
    | zero => simp [List.modify, Fin.prod_univ_succ]
    | succ i =>
      simp [List.modify, Fin.prod_univ_succ]
      change weight μ t * (((ts.modify i f).map (weight μ)).prod) = _
      rw [ih]
/-- Grafting at a leaf multiplies the pointed cut weight by the inserted tree weight. -/
theorem weight_graft_eq (μ : PMF ℕ) {t s : PlaneTree} {v : List ℕ}
    (hv : t.IsLeaf v) :
    weight μ (t.graft v s) = pointedWeight μ t v * weight μ s := by
  induction v generalizing t with
  | nil =>
    have ht : t = PlaneTree.leaf := by simpa using hv
    subst t
    simp [pointedWeight]
  | cons i w ih =>
    cases t with
    | node ts =>
      simp only [IsLeaf, fringe?_node_cons] at hv
      cases hi : ts[i]? with
      | none => simp [hi] at hv
      | some r =>
        simp only [hi, Option.bind_some] at hv
        rw [graft_cons, weight_node]
        simp only [children_node]
        rw [prod_modify]
        simp only [List.length_modify]
        rw [pointedWeight_cons hi, mul_assoc]
        apply congrArg (μ ts.length * ·)
        have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
        let j : Fin ts.length := ⟨i, hi'⟩
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j) (fun j =>
          if j.val = i then weight μ (ts[j.val].graft w s) else weight μ ts[j.val]),
          Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j) (fun j =>
          if j.val = i then pointedWeight μ r w else weight μ ts[j.val])]
        have htail : (∏ x ∈ Finset.univ \ {j},
            if x.val = i then weight μ (ts[x.val].graft w s) else weight μ ts[x.val]) =
            ∏ x ∈ Finset.univ \ {j},
              if x.val = i then pointedWeight μ r w else weight μ ts[x.val] := by
          apply Finset.prod_congr rfl
          intro x hx
          have hne : x.val ≠ i := by
            have hxj : x ≠ j := by simpa using hx
            intro he
            apply hxj
            apply Fin.ext
            simpa only [j] using he
          simp [hne]
        simp only [j, ite_true]
        have htr : ts[i] = r := Option.some.inj
          ((List.getElem?_eq_getElem hi').symm.trans hi)
        rw [htail, htr, ih hv]
        ac_rfl
private theorem pointedWeight_cons_modify (μ : PMF ℕ) {ts : List PlaneTree} {r : PlaneTree}
    {i : ℕ} {w : List ℕ} (f : PlaneTree → PlaneTree) (hi : ts[i]? = some r) :
    pointedWeight μ (node (ts.modify i f)) (i :: w) = μ ts.length *
      ∏ j : Fin ts.length,
        if j.val = i then pointedWeight μ (f r) w else weight μ ts[j.val] := by
  have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
  have htr : ts[i] = r := Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hi)
  rw [pointedWeight_cons (μ := μ) (ts := ts.modify i f) (r := f r) (i := i) (w := w) (by
    simp [hi])]
  simp only [List.length_modify]
  apply congrArg (μ ts.length * ·)
  simp only [← List.prod_ofFn]
  apply congrArg List.prod
  apply List.ext_getElem?
  intro j
  by_cases h : j = i
  · simp [List.getElem?_ofFn, h]
  · by_cases hj : j < ts.length
    · have heq : (ts.modify i f)[j]'(by simpa using hj) = ts[j]'hj :=
        List.getElem_modify_ne f ts (Ne.symm h) (by simpa using hj)
      simp [h, hj, heq]
    · simp [hj]
private abbrev VertexAtHeight (t : PlaneTree) (h : ℕ) :=
  {v // v ∈ t.vertices.toFinset.filter (fun v => v.length = h)}
private abbrev CutPoint (h : ℕ) := Σ t : PlaneTree, VertexAtHeight t h
private abbrev LP (h : ℕ) :=
  {p : PlaneTree × List ℕ // p.1.IsLeaf p.2 ∧ p.2.length = h}
private theorem heq_vertexAtHeight {t₁ t₂ : PlaneTree} {h : ℕ}
    (ht : t₁ = t₂) {v : List ℕ}
    (p₁ : v ∈ t₁.vertices.toFinset.filter (fun v => v.length = h))
    (p₂ : v ∈ t₂.vertices.toFinset.filter (fun v => v.length = h)) :
    (⟨v, p₁⟩ : VertexAtHeight t₁ h) ≍ (⟨v, p₂⟩ : VertexAtHeight t₂ h) := by
  subst t₂
  rfl
private theorem vertex_graft {t : PlaneTree} {v : List ℕ} (hv : t.IsLeaf v) (s : PlaneTree) :
    (t.graft v s).IsVertex v := ⟨s, fringe?_graft hv.isVertex s⟩
private noncomputable def cutGraftEquiv (h : ℕ) :
    CutPoint h ≃ (LeafPointedAtHeight h × PlaneTree) where
  toFun z :=
    let t := z.1
    let v := z.2.1
    have hv : v ∈ t.vertices.toFinset.filter (fun v => v.length = h) := z.2.2
    have hv' : t.IsVertex v := (mem_vertices_iff t v).mp (List.mem_toFinset.mp
      (Finset.mem_filter.mp hv).1)
    let ptr : LeafPointedAtHeight h :=
      ⟨(t.cut v, v), isLeaf_cut hv', (Finset.mem_filter.mp hv).2⟩
    ⟨ptr, (t.fringe? v).getD PlaneTree.leaf⟩
  invFun
    | ⟨⟨⟨t, v⟩, hv, hlen⟩, s⟩ =>
      let cp : CutPoint h := ⟨t.graft v s, ⟨v, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff _ _).mpr (vertex_graft hv s)),
        hlen⟩⟩⟩
      cp
  left_inv z := by
    rcases z with ⟨t, v, hv⟩
    have hv' : t.IsVertex v := (mem_vertices_iff t v).mp (List.mem_toFinset.mp
      (Finset.mem_filter.mp hv).1)
    obtain ⟨r, hr⟩ := hv'
    have hs : (t.fringe? v).getD PlaneTree.leaf = r := by simp [hr]
    have ht : (t.cut v).graft v r = t := graft_cut hr
    have ht' : (t.cut v).graft v ((t.fringe? v).getD PlaneTree.leaf) = t := by
      rw [hs]
      exact ht
    apply Sigma.ext ht'
    apply heq_vertexAtHeight ht' 
  right_inv z := by
    rcases z with ⟨⟨⟨t, v⟩, hv, hlen⟩, s⟩
    have ht : (t.graft v s).cut v = t := by
      rw [cut, graft_graft, graft_fringe hv]
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext ht
      rfl
    · change ((t.graft v s).fringe? v).getD PlaneTree.leaf = s
      rw [fringe?_graft hv.isVertex]
      rfl
private theorem cutGraftEquiv_symm_apply (h : ℕ) (t : PlaneTree) (v : List ℕ)
    (hv : t.IsLeaf v) (hlen : v.length = h) (s : PlaneTree) :
    (cutGraftEquiv h).symm (⟨⟨t, v⟩, hv, hlen⟩, s) =
      ⟨t.graft v s, ⟨v, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((mem_vertices_iff _ _).mpr (vertex_graft hv s)),
          hlen⟩⟩⟩ := rfl
private theorem cutGraftEquiv_apply (h : ℕ) (t : PlaneTree) (v : List ℕ)
    (hv : v ∈ t.vertices.toFinset.filter (fun v => v.length = h)) :
    cutGraftEquiv h ⟨t, ⟨v, hv⟩⟩ =
      let hv' : t.IsVertex v := (mem_vertices_iff t v).mp (List.mem_toFinset.mp
        (Finset.mem_filter.mp hv).1)
      (⟨⟨t.cut v, v⟩, isLeaf_cut hv', (Finset.mem_filter.mp hv).2⟩,
        (t.fringe? v).getD PlaneTree.leaf) := rfl
/-- [Kortchemski2017], `eq:sizeb`, in joint cut–vertex–fringe form. The left sum runs over all
trees and their vertices at height `h`; the right sum runs over leaf-pointed cuts and an
independent fringe weight. No uniform-vertex normalization or `jointLaw` is involved. -/
theorem tsum_weight_sum_generation_eq (μ : PMF ℕ) (h : ℕ)
    (G : PlaneTree → List ℕ → PlaneTree → ℝ≥0∞) :
    (∑' τ : PlaneTree, weight μ τ *
      ∑ v ∈ τ.vertices.toFinset.filter (fun v => v.length = h),
        G (τ.cut v) v ((τ.fringe? v).getD leaf)) =
      ∑' p : LeafPointedAtHeight h, pointedWeight μ p.1.1 p.1.2 *
        ∑' s : PlaneTree, weight μ s * G p.1.1 p.1.2 s := by
  have hl : (∑' τ : PlaneTree, weight μ τ *
      ∑ v ∈ τ.vertices.toFinset.filter (fun v => v.length = h),
        G (τ.cut v) v ((τ.fringe? v).getD PlaneTree.leaf)) =
      ∑' z : CutPoint h, weight μ z.1 *
        G (z.1.cut z.2.1) z.2.1 ((z.1.fringe? z.2.1).getD PlaneTree.leaf) := by
    calc
      _ = ∑' τ : PlaneTree, weight μ τ * ∑' v : VertexAtHeight τ h,
          G (τ.cut v.1) v.1 ((τ.fringe? v.1).getD PlaneTree.leaf) := by
        apply tsum_congr
        intro t
        apply congrArg (weight μ t * ·)
        exact (Finset.tsum_subtype _ _).symm
      _ = ∑' τ : PlaneTree, ∑' v : VertexAtHeight τ h, weight μ τ *
          G (τ.cut v.1) v.1 ((τ.fringe? v.1).getD PlaneTree.leaf) := by
        simp only [ENNReal.tsum_mul_left]
      _ = ∑' z : CutPoint h, weight μ z.1 *
          G (z.1.cut z.2.1) z.2.1 ((z.1.fringe? z.2.1).getD PlaneTree.leaf) :=
        (ENNReal.tsum_sigma' (fun z : CutPoint h => weight μ z.1 *
          G (z.1.cut z.2.1) z.2.1 ((z.1.fringe? z.2.1).getD PlaneTree.leaf))).symm
  have hr : (∑' p : LeafPointedAtHeight h, pointedWeight μ p.1.1 p.1.2 *
      ∑' s : PlaneTree, weight μ s * G p.1.1 p.1.2 s) =
      ∑' z : LeafPointedAtHeight h × PlaneTree, pointedWeight μ z.1.1.1 z.1.1.2 *
        (weight μ z.2 * G z.1.1.1 z.1.1.2 z.2) := by
    calc
      _ = ∑' p : LeafPointedAtHeight h, ∑' s : PlaneTree, pointedWeight μ p.1.1 p.1.2 *
          (weight μ s * G p.1.1 p.1.2 s) := by
        simp only [ENNReal.tsum_mul_left]
      _ = _ := (@ENNReal.tsum_prod (LeafPointedAtHeight h) PlaneTree (fun p s =>
        pointedWeight μ p.1.1 p.1.2 * (weight μ s * G p.1.1 p.1.2 s))).symm
  rw [hl, hr]
  symm
  rw [← (cutGraftEquiv h).symm.tsum_eq]
  apply tsum_congr
  rintro ⟨⟨⟨t, v⟩, hv, hlen⟩, s⟩
  rw [cutGraftEquiv_symm_apply, weight_graft_eq μ hv, fringe?_graft hv.isVertex,
    show (t.graft v s).cut v = t by rw [cut, graft_graft, graft_fringe hv]]
  rw [mul_assoc]
  rfl
  · exact hv
  · exact hlen
/-- Pointed weight factorizes at an ancestor into a pointed lower cut and pointed upper
fringe. The distinguished leaf itself is omitted exactly once. -/
theorem pointedWeight_split (μ : PMF ℕ) {t s : PlaneTree} {u w : List ℕ}
    (hu : t.fringe? u = some s) :
    pointedWeight μ t (u ++ w) =
      pointedWeight μ (t.cut u) u * pointedWeight μ s w := by
  induction u generalizing t with
  | nil =>
    have ht : t = s := by simpa using hu
    subst t
    simp [pointedWeight, cut]
  | cons i z ih =>
    cases t with
    | node ts =>
      simp only [fringe?_node_cons] at hu
      cases hi : ts[i]? with
      | none => simp [hi] at hu
      | some r =>
        simp only [hi, Option.bind_some] at hu
        rw [List.cons_append, pointedWeight_cons hi, ih hu]
        simp only [cut, graft_cons, children_node]
        rw [pointedWeight_cons_modify μ (fun r => r.graft z PlaneTree.leaf) hi]
        let j : Fin ts.length := ⟨i, (List.getElem?_eq_some_iff.mp hi).1⟩
        conv_rhs => rw [mul_assoc]
        apply congrArg (μ ts.length * ·)
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j) (fun j =>
          if j.val = i then pointedWeight μ (r.graft z PlaneTree.leaf) z * pointedWeight μ s w
          else weight μ ts[j.val]),
          Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j) (fun j =>
          if j.val = i then pointedWeight μ (r.graft z PlaneTree.leaf) z else weight μ ts[j.val])]
        have htail : (∏ x ∈ Finset.univ \ {j},
            if x.val = i then pointedWeight μ (r.graft z PlaneTree.leaf) z * pointedWeight μ s w
            else weight μ ts[x.val]) =
            ∏ x ∈ Finset.univ \ {j},
              if x.val = i then pointedWeight μ (r.graft z PlaneTree.leaf) z
              else weight μ ts[x.val] := by
          apply Finset.prod_congr rfl
          intro x hx
          have hne : x.val ≠ i := by
            have hxj : x ≠ j := by simpa using hx
            intro he
            apply hxj
            apply Fin.ext
            simpa only [j] using he
          simp [hne]
        simp only [j, ite_true]
        rw [htail]
        ac_rfl
/-- Law of the sum of `g` independent size-biased degrees minus one in each coordinate.
Zero coordinates have size-biased mass zero, so the truncated subtraction is ordinary almost
surely; criticality supplies the mean-one normalization. -/
noncomputable def spineBranchingLaw (μ : PMF ℕ) (hμ : IsCritical μ) (g : ℕ) : Measure ℕ :=
  let hm : offspringMean μ.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one μ).mp hμ
  (Measure.pi fun _ : Fin g =>
    (sizeBiased μ.toMeasure (by rw [hm]; exact one_ne_zero)
      (by rw [hm]; exact ENNReal.one_ne_top)).toMeasure).map
    (fun x : Fin g → ℕ => ∑ i, (x i - 1))
/-- The finite product and its natural-sum image form a probability measure. -/
instance (μ : PMF ℕ) (hμ : IsCritical μ) (g : ℕ) :
    IsProbabilityMeasure (spineBranchingLaw μ hμ g) := by
  unfold spineBranchingLaw
  dsimp only
  infer_instance
/-- At generation zero the empty product is mapped to the point mass at zero. -/
theorem spineBranchingLaw_zero (μ : PMF ℕ) (hμ : IsCritical μ) :
    spineBranchingLaw μ hμ 0 = Measure.dirac 0 := by
  simp [spineBranchingLaw]
/-- A degree minus one, a distinguished child, and the off-spine children. -/
private abbrev SpineData := Σ d : ℕ, Fin (d + 1) × (Fin d → PlaneTree)
/-- Children assembled around the distinguished child. -/
private def spineStepChildren {d : ℕ} (i : Fin (d + 1)) (off : Fin d → PlaneTree)
    (r : PlaneTree) : Fin (d + 1) → PlaneTree := i.insertNth r off
/-- Reconstruct a tree from a list of spinal steps. -/
private def spineTree : List SpineData → PlaneTree
  | [] => leaf
  | z :: c => node (List.ofFn (spineStepChildren z.2.1 z.2.2 (spineTree c)))
/-- The distinguished address in the reconstructed tree. -/
private def spineAddress (c : List SpineData) : List ℕ := c.map fun z => z.2.1.val
private theorem fringe_spineTree (c : List SpineData) :
    (spineTree c).fringe? (spineAddress c) = some PlaneTree.leaf := by
  induction c with
  | nil => rfl
  | cons z c ih =>
    simp only [spineTree, spineAddress, List.map_cons, fringe?_node_cons]
    rw [List.getElem?_ofFn]
    simp only [z.2.1.isLt, dite_true, spineStepChildren, Fin.insertNth_apply_same,
      Option.bind_some]
    exact ih
private theorem isLeaf_spineTree (c : List SpineData) :
    (spineTree c).IsLeaf (spineAddress c) := fringe_spineTree c
private theorem branchingOff_cons {ts : List PlaneTree} {r : PlaneTree} {i : ℕ}
    {w : List ℕ} (hi : ts[i]? = some r) :
    branchingOff (node ts) (i :: w) = ts.length - 1 + branchingOff r w := by
  rw [branchingOff, List.length_cons, List.range_succ_eq_map, List.map_cons]
  simp only [List.take_zero, degreeAt, fringe?_nil, Option.map_some, rootDegree_node,
    Option.getD_some]
  rw [List.sum_cons]
  congr 1
  rw [branchingOff]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  simp only [List.take_succ_cons]
  have hf : (node ts).fringe? (i :: w.take l) = r.fringe? (w.take l) := by
    simp [hi]
  cases h : r.fringe? (w.take l) <;> simp [degreeAt, hf, h]
private theorem branchingOff_spineTree (c : List SpineData) :
    branchingOff (spineTree c) (spineAddress c) = (c.map fun z => z.1).sum := by
  induction c with
  | nil => rfl
  | cons z c ih =>
    have hi : (List.ofFn (spineStepChildren z.2.1 z.2.2 (spineTree c)))[z.2.1.val]? =
        some (spineTree c) := by
      rw [List.getElem?_ofFn]
      simp only [z.2.1.isLt, dite_true, spineStepChildren, Fin.insertNth_apply_same]
    simp only [spineTree, spineAddress, List.map_cons, branchingOff_cons hi,
      List.length_ofFn, List.sum_cons, Nat.add_sub_cancel]
    change z.1 + branchingOff (spineTree c) (spineAddress c) =
      z.1 + (c.map fun z => z.1).sum
    rw [ih]
private theorem size_spineTree (c : List SpineData) :
    (spineTree c).size = 1 + c.length +
      (c.map fun z => ∑ j, (z.2.2 j).size).sum := by
  induction c with
  | nil => rfl
  | cons z c ih =>
    rw [spineTree, size_node, List.map_ofFn, List.sum_ofFn]
    rw [Fin.sum_univ_succAbove _ z.2.1]
    simp only [Function.comp_apply, spineStepChildren, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    rw [ih]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega
private theorem pointedWeight_spineTree (μ : PMF ℕ) (c : List SpineData) :
    pointedWeight μ (spineTree c) (spineAddress c) =
      (c.map fun z => μ (z.1 + 1) * ∏ j, weight μ (z.2.2 j)).prod := by
  induction c with
  | nil => simp [spineTree, spineAddress, pointedWeight]
  | cons z c ih =>
    have hi : (List.ofFn (spineStepChildren z.2.1 z.2.2 (spineTree c)))[z.2.1.val]? =
        some (spineTree c) := by
      rw [List.getElem?_ofFn]
      simp only [z.2.1.isLt, dite_true, spineStepChildren, Fin.insertNth_apply_same]
    rw [spineTree, spineAddress, List.map_cons, pointedWeight_cons hi]
    simp only [List.length_ofFn, List.map_cons, List.prod_cons, mul_assoc]
    apply congrArg (μ (z.1 + 1) * ·)
    have hlen : (List.ofFn
        (spineStepChildren z.2.1 z.2.2 (spineTree c))).length = z.1 + 1 :=
      List.length_ofFn
    have hprod : (∏ j : Fin (List.ofFn
          (spineStepChildren z.2.1 z.2.2 (spineTree c))).length,
        if j.val = z.2.1.val then pointedWeight μ (spineTree c) (spineAddress c)
        else weight μ (List.ofFn
          (spineStepChildren z.2.1 z.2.2 (spineTree c)))[j.val]) =
        ∏ j : Fin (z.1 + 1),
          if j.val = z.2.1.val then pointedWeight μ (spineTree c) (spineAddress c)
          else weight μ (spineStepChildren z.2.1 z.2.2 (spineTree c) j) := by
      apply Fintype.prod_equiv (finCongr hlen)
      intro j
      have hj : finCongr hlen j = ⟨j.val, by simpa using j.isLt⟩ := Fin.ext rfl
      rw [hj, List.getElem_ofFn]
    have haddr : (c.map fun z => z.2.1.val) = spineAddress c := rfl
    rw [haddr, hprod, Fin.prod_univ_succAbove _ z.2.1]
    have hne (j : Fin z.1) : (z.2.1.succAbove j).val ≠ z.2.1.val := by
      intro hj
      exact Fin.succAbove_ne z.2.1 j (Fin.ext hj)
    simp only [spineStepChildren, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      hne, ite_false, ite_true]
    rw [ih]
    ac_rfl
private def pointedOfSpine (g : ℕ) (c : {c : List SpineData // c.length = g}) :
    LeafPointedAtHeight g :=
  ⟨(spineTree c.1, spineAddress c.1), isLeaf_spineTree c.1, by simpa [spineAddress] using c.2⟩
private theorem exists_spine_of_pointed {g : ℕ} (p : LeafPointedAtHeight g) :
    ∃ c : List SpineData, c.length = g ∧
      spineTree c = p.1.1 ∧ spineAddress c = p.1.2 := by
  induction g with
  | zero =>
    have hv : p.1.2 = [] := List.length_eq_zero_iff.mp p.2.2
    have ht : p.1.1 = PlaneTree.leaf := by simpa [hv] using p.2.1
    exact ⟨[], rfl, by simp [ht, spineTree], by simp [hv, spineAddress]⟩
  | succ g ih =>
    rcases p with ⟨⟨t, v⟩, hv, hlen⟩
    cases t with
    | node ts =>
    cases v with
    | nil => simp at hlen
    | cons i w =>
      have hw : w.length = g := by simp only [List.length_cons] at hlen; omega
      simp only [IsLeaf, fringe?_node_cons] at hv
      cases hi : ts[i]? with
      | none => simp [hi] at hv
      | some r =>
        simp only [hi, Option.bind_some] at hv
        obtain ⟨c, hc, hct, hca⟩ := ih ⟨(r, w), hv, hw⟩
        have hctr : spineTree c = r := hct
        have hcaw : spineAddress c = w := hca
        have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show ts.length ≠ 0 by omega)
        let j : Fin ts.length := ⟨i, hi'⟩
        let j' : Fin (d + 1) := finCongr hd j
        let F : Fin (d + 1) → PlaneTree := fun k => ts[(finCongr hd.symm k).val]
        have hjr : ts[j.val] = r := Option.some.inj
          ((List.getElem?_eq_getElem j.isLt).symm.trans hi)
        have hFj : F j' = r := by simpa [F, j', j] using hjr
        let z : SpineData := ⟨d, j', j'.removeNth F⟩
        have hins : spineStepChildren z.2.1 z.2.2 (spineTree c) = F := by
          change j'.insertNth (spineTree c) (j'.removeNth F) = F
          rw [hctr, ← hFj, Fin.insertNth_self_removeNth]
        have hF : List.ofFn F = ts := by
          apply List.ext_getElem
          · simp [hd]
          · intro n hn hn'
            simp only [List.getElem_ofFn, F]
            congr 2
        refine ⟨z :: c, by simp [hc], ?_, ?_⟩
        · simp only [spineTree]
          rw [hins, hF]
        · simp only [spineAddress, List.map_cons]
          apply congrArg (fun l => i :: l)
          exact hcaw
private theorem spine_data_injective {c₁ c₂ : List SpineData}
    (ht : spineTree c₁ = spineTree c₂) (ha : spineAddress c₁ = spineAddress c₂) :
    c₁ = c₂ := by
  induction c₁ generalizing c₂ with
  | nil => cases c₂ <;> simp_all [spineTree, spineAddress]
  | cons z c ih =>
    cases c₂ with
    | nil => simp [spineAddress] at ha
    | cons z' c' =>
      have ha' := List.cons.inj ha
      have hc : List.ofFn (spineStepChildren z.2.1 z.2.2 (spineTree c)) =
          List.ofFn (spineStepChildren z'.2.1 z'.2.2 (spineTree c')) :=
        PlaneTree.node_inj.mp ht
      have hd : z.1 = z'.1 := by
        have hl := congrArg List.length hc
        simp only [List.length_ofFn] at hl
        omega
      cases z with
      | mk d z =>
        cases z' with
        | mk d' z' =>
          dsimp only at hd ha' hc
          subst d'
          have hi : z.1 = z'.1 := Fin.ext ha'.1
          cases z with
          | mk i off =>
            cases z' with
            | mk i' off' =>
              dsimp only at hi hc ha' ht
              subst i'
              have hf := List.ofFn_inj.mp hc
              have htail : spineTree c = spineTree c' := by
                have hh := congrFun hf i
                simpa only [spineStepChildren, Fin.insertNth_apply_same] using hh
              have hoff : off = off' := by
                have hh := congrArg (Fin.removeNth i) hf
                simpa only [spineStepChildren, Fin.removeNth_insertNth] using hh
              have hcc : c = c' := ih htail ha'.2
              subst c'
              subst off'
              rfl
private noncomputable def pointedSpineEquiv (g : ℕ) :
    {c : List SpineData // c.length = g} ≃ LeafPointedAtHeight g :=
  Equiv.ofBijective (pointedOfSpine g) ⟨by
    intro c₁ c₂ he
    apply Subtype.ext
    exact spine_data_injective (congrArg (fun p => p.1.1) he) (congrArg (fun p => p.1.2) he),
    fun p => by
      obtain ⟨c, hc, ht, ha⟩ := exists_spine_of_pointed p
      exact ⟨⟨c, hc⟩, Subtype.ext (Prod.ext ht ha)⟩⟩
private def spineTupleEquiv (g : ℕ) :
    {c : List SpineData // c.length = g} ≃ (Fin g → SpineData) where
  toFun c i := c.1[i.val]'(by simpa only [c.2] using i.isLt)
  invFun z := ⟨List.ofFn z, List.length_ofFn⟩
  left_inv c := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp only [List.length_ofFn, c.2]
    · intro n hn hn'
      simp only [List.getElem_ofFn]
  right_inv z := by
    funext i
    simp only [List.getElem_ofFn]
private def spineDepEquiv (g : ℕ) : (Fin g → SpineData) ≃
    Σ d : Fin g → ℕ, (∀ i, Fin (d i + 1)) × (∀ i, Fin (d i) → PlaneTree) where
  toFun z := ⟨fun i => (z i).1, fun i => (z i).2.1, fun i => (z i).2.2⟩
  invFun x i := ⟨x.1 i, x.2.1 i, x.2.2 i⟩
  left_inv _z := rfl
  right_inv _x := rfl
private noncomputable def pointedDepEquiv (g : ℕ) :
    (Σ d : Fin g → ℕ, (∀ i, Fin (d i + 1)) × (∀ i, Fin (d i) → PlaneTree)) ≃
      LeafPointedAtHeight g :=
  spineDepEquiv g |>.symm |>.trans ((spineTupleEquiv g).symm.trans (pointedSpineEquiv g))
private theorem pointedDepEquiv_tree (g : ℕ)
    (x : Σ d : Fin g → ℕ, (∀ i, Fin (d i + 1)) × (∀ i, Fin (d i) → PlaneTree)) :
    (pointedDepEquiv g x).1.1 = spineTree (List.ofFn fun i =>
      (⟨x.1 i, x.2.1 i, x.2.2 i⟩ : SpineData)) := rfl
private theorem pointedDepEquiv_address (g : ℕ)
    (x : Σ d : Fin g → ℕ, (∀ i, Fin (d i + 1)) × (∀ i, Fin (d i) → PlaneTree)) :
    (pointedDepEquiv g x).1.2 = spineAddress (List.ofFn fun i =>
      (⟨x.1 i, x.2.1 i, x.2.2 i⟩ : SpineData)) := rfl
private theorem tsum_index_offSpine (μ : PMF ℕ) (g q : ℕ) (d : Fin g → ℕ)
    (A B : ℝ≥0∞) :
    (∑' _i : ∀ i, Fin (d i + 1), ∑' off : ∀ i, Fin (d i) → PlaneTree,
      if ∑ i, ∑ j : Fin (d i), (off i j).size = q then
        A * (∏ i, ∏ j : Fin (d i), weight μ (off i j)) * B else 0) =
      A * ((∏ i, (d i + 1 : ℕ) : ℝ≥0∞) * (forestWeight μ (∑ i, d i) q * B)) := by classical
  have hinner : (∑' off : ∀ i, Fin (d i) → PlaneTree,
      if ∑ i, ∑ j : Fin (d i), (off i j).size = q then
        A * (∏ i, ∏ j : Fin (d i), weight μ (off i j)) * B else 0) =
      A * (forestWeight μ (∑ i, d i) q * B) := by
    rw [← HeightTailAux.tsum_offSpine μ g q d]
    calc
      _ = A * ∑' off : ∀ i, Fin (d i) → PlaneTree,
          if ∑ i, ∑ j : Fin (d i), (off i j).size = q then
            (∏ i, ∏ j : Fin (d i), weight μ (off i j)) * B else 0 := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro off
        by_cases h : ∑ i, ∑ j : Fin (d i), (off i j).size = q <;> simp [h, mul_assoc]
      _ = A * ((∑' off : ∀ i, Fin (d i) → PlaneTree,
          if ∑ i, ∑ j : Fin (d i), (off i j).size = q then
            ∏ i, ∏ j : Fin (d i), weight μ (off i j) else 0) * B) := by
        apply congrArg (A * ·)
        rw [← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro off
        by_cases h : ∑ i, ∑ j : Fin (d i), (off i j).size = q <;> simp [h]
  simp_rw [hinner]
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_prod]
  ac_rfl
private theorem spineBranchingLaw_singleton (μ : PMF ℕ) (hμ : IsCritical μ) (g m : ℕ) :
    spineBranchingLaw μ hμ g {m} = ∑' x : Fin g → ℕ,
      if ∑ i, (x i - 1) = m then ∏ i, ((x i : ℝ≥0∞) * μ (x i)) else 0 := by classical
  have hm : offspringMean μ.toMeasure = 1 := (isCritical_iff_offspringMean_eq_one μ).mp hμ
  unfold spineBranchingLaw
  dsimp only
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m)]
  rw [← Measure.tsum_indicator_apply_singleton _ _ ((Set.to_countable _).measurableSet)]
  simp only [Measure.pi_singleton]
  apply tsum_congr
  intro x
  by_cases hx : ∑ i, (x i - 1) = m <;>
    simp [Set.indicator, hx, sizeBiased_apply, hm, PMF.toMeasure_apply_singleton]
/-- Spine/forest decomposition at exact sizes. On the left, `q` is the total size of all
branching-off forests, so the pointed tree size is `1+g+q`; on the right it indexes
`forestWeight μ m q`. This form has no natural-subtraction underflow. -/
theorem tsum_pointedWeight_size_eq (μ : PMF ℕ) (hμ : IsCritical μ) (g q : ℕ)
    (f : ℕ → ℝ≥0∞) :
    (∑' p : LeafPointedAtHeight g,
      if p.1.1.size = 1 + g + q then
        pointedWeight μ p.1.1 p.1.2 * f (branchingOff p.1.1 p.1.2) else 0) =
      ∑' m : ℕ, spineBranchingLaw μ hμ g {m} * forestWeight μ m q * f m := by
  classical
  have hleft : (∑' p : LeafPointedAtHeight g,
      if p.1.1.size = 1 + g + q then
        pointedWeight μ p.1.1 p.1.2 * f (branchingOff p.1.1 p.1.2) else 0) =
      ∑' d : Fin g → ℕ, (∏ i, μ (d i + 1)) *
        ((∏ i, (d i + 1 : ℕ) : ℝ≥0∞) *
          (forestWeight μ (∑ i, d i) q * f (∑ i, d i))) := by
    rw [← (pointedDepEquiv g).tsum_eq]
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro d
    simp_rw [pointedDepEquiv_tree, pointedDepEquiv_address]
    refine (@ENNReal.tsum_prod (∀ i, Fin (d i + 1)) (∀ i, Fin (d i) → PlaneTree)
      (fun i off => if
        (spineTree (List.ofFn fun k => (⟨d k, i k, off k⟩ : SpineData))).size = 1 + g + q then
        pointedWeight μ (spineTree (List.ofFn fun k => (⟨d k, i k, off k⟩ : SpineData)))
          (spineAddress (List.ofFn fun k => (⟨d k, i k, off k⟩ : SpineData))) *
          f (branchingOff (spineTree (List.ofFn fun k => (⟨d k, i k, off k⟩ : SpineData)))
            (spineAddress (List.ofFn fun k =>
              (⟨d k, i k, off k⟩ : SpineData)))) else 0)).trans ?_
    simp_rw [size_spineTree, branchingOff_spineTree, pointedWeight_spineTree]
    simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn, List.prod_ofFn,
      Function.comp_apply]
    simp_rw [Finset.prod_mul_distrib]
    have hq : ∀ off : ∀ i, Fin (d i) → PlaneTree,
        (1 + g + ∑ i, ∑ j : Fin (d i), (off i j).size = 1 + g + q) ↔
          (∑ i, ∑ j : Fin (d i), (off i j).size = q) := by
      intro off
      omega
    simp_rw [hq]
    exact tsum_index_offSpine μ g q d (∏ i, μ (d i + 1)) (f (∑ i, d i))
  have hright : (∑' m : ℕ, spineBranchingLaw μ hμ g {m} * forestWeight μ m q * f m) =
      ∑' d : Fin g → ℕ, (∏ i, μ (d i + 1)) *
        ((∏ i, (d i + 1 : ℕ) : ℝ≥0∞) *
          (forestWeight μ (∑ i, d i) q * f (∑ i, d i))) := by
    simp_rw [spineBranchingLaw_singleton]
    calc
      _ = ∑' m : ℕ, ∑' x : Fin g → ℕ,
        (if ∑ i, (x i - 1) = m then ∏ i, ((x i : ℝ≥0∞) * μ (x i)) else 0) *
          forestWeight μ m q * f m := by
        apply tsum_congr
        intro m
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      _ = ∑' x : Fin g → ℕ, ∑' m : ℕ,
        (if ∑ i, (x i - 1) = m then ∏ i, ((x i : ℝ≥0∞) * μ (x i)) else 0) *
          forestWeight μ m q * f m := ENNReal.tsum_comm
      _ = _ := by
        let F : (Fin g → ℕ) → ℝ≥0∞ := fun x =>
          (∏ i, ((x i : ℝ≥0∞) * μ (x i))) *
          forestWeight μ (∑ i, (x i - 1)) q * f (∑ i, (x i - 1))
        have hx (x : Fin g → ℕ) : (∑' m : ℕ,
            (if ∑ i, (x i - 1) = m then ∏ i, ((x i : ℝ≥0∞) * μ (x i)) else 0) *
              forestWeight μ m q * f m) = F x := by
          rw [tsum_eq_single (∑ i, (x i - 1))]
          · simp [F]
          · intro m hm
            rw [ite_eq_right (Ne.symm hm), zero_mul, zero_mul]
        simp_rw [hx]
        have hpos : Function.Injective (fun d : Fin g → ℕ => fun i => d i + 1) := by
          intro d₁ d₂ hd
          funext i
          have hi := congrFun hd i
          exact Nat.succ.inj (by simpa using hi)
        have hrange : Function.support F ⊆
            Set.range (fun d : Fin g → ℕ => fun i => d i + 1) := by
          intro x hx
          by_cases h : ∀ i, 1 ≤ x i
          · exact ⟨fun i => x i - 1, funext fun i => by dsimp; have := h i; omega⟩
          · push Not at h
            obtain ⟨i, hi⟩ := h
            have hxi : x i = 0 := by omega
            exfalso
            apply hx
            simp only [F]
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hxi]), zero_mul, zero_mul]
        rw [← hpos.tsum_eq hrange]
        apply tsum_congr
        intro d
        simp only [F, Nat.add_sub_cancel, Finset.prod_mul_distrib]
        ac_rfl
  exact hleft.trans hright.symm
private theorem generationSize_graft (t s : PlaneTree) (v : List ℕ) :
    (t.graft v s).generationSize v.length = (t.cut v).generationSize v.length := by
  induction v generalizing t with
  | nil => simp [cut]
  | cons i w ih =>
    cases t with
    | node ts =>
      simp only [List.length_cons, graft_cons, cut, generationSize_node_succ]
      have aux : ∀ (us : List PlaneTree) (j : ℕ),
          (((us.modify j fun r => r.graft w s).map fun r =>
            r.generationSize w.length).sum) =
          (((us.modify j fun r => r.graft w PlaneTree.leaf).map fun r =>
            r.generationSize w.length).sum) := by
        intro us j
        induction us generalizing j with
        | nil => simp
        | cons r us ihlist =>
          cases j with
          | zero => simpa [cut] using ih r
          | succ j =>
            change r.generationSize w.length + (((us.modify j fun r => r.graft w s).map
              fun r => r.generationSize w.length).sum) = r.generationSize w.length +
                (((us.modify j fun r => r.graft w PlaneTree.leaf).map
                  fun r => r.generationSize w.length).sum)
            rw [ihlist]
      simpa only [children_node] using aux ts i
private theorem card_vertices_length (t : PlaneTree) (g : ℕ) :
    (t.vertices.toFinset.filter fun v => v.length = g).card = t.generationSize g := by
  have hcard := List.toFinset_card_of_nodup ((nodup_vertices t).filter
    (fun v => decide (v.length = g)))
  have hfin : (t.vertices.filter fun v => decide (v.length = g)).toFinset =
      t.vertices.toFinset.filter (fun v => v.length = g) := by
    ext v
    simp
  rw [← hfin]
  simpa only [PlaneTree.generationSize] using hcard.trans List.countP_eq_length_filter.symm
private theorem weight_pmf_toMeasure (μ : PMF ℕ) (t : PlaneTree) :
    weight μ t = weight (fun d => μ.toMeasure {d}) t := by
  unfold weight
  apply congrArg List.prod
  apply List.map_congr_left
  intro d hd
  exact (PMF.toMeasure_apply_singleton μ d (measurableSet_singleton d)).symm
private theorem tsum_weight_event (μ : PMF ℕ) (A : Set PlaneTree) :
    (∑' t : PlaneTree, A.indicator (weight μ) t) =
      bienaymeLaw μ.toMeasure (PlaneTree.toLocallyFinite '' A) := by
  classical
  have hcount : (PlaneTree.toLocallyFinite '' A).Countable := (Set.to_countable A).image _
  have hA : MeasurableSet (PlaneTree.toLocallyFinite '' A) := hcount.measurableSet
  have hmem (t : PlaneTree) : t.toLocallyFinite ∈ PlaneTree.toLocallyFinite '' A ↔ t ∈ A := by
    constructor
    · rintro ⟨u, hu, hut⟩
      simpa only [PlaneTree.toLocallyFinite_injective hut] using hu
    · exact fun ht => ⟨t, ht, rfl⟩
  have hrestrict : bienaymeLaw μ.toMeasure (PlaneTree.toLocallyFinite '' A) =
      (bienaymeLaw μ.toMeasure).restrict {T | FiniteVertices T}
        (PlaneTree.toLocallyFinite '' A) := by
    rw [Measure.restrict_apply hA]
    exact congrArg (bienaymeLaw μ.toMeasure) (Set.inter_eq_left.mpr (by
      rintro T ⟨t, ht, rfl⟩
      exact t.finiteVertices_toLocallyFinite)).symm
  rw [hrestrict, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hA]
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases ht : t ∈ A <;>
    simp [Set.indicator, hmem t, ht, PMF.toMeasure_apply_singleton]
/-- Under almost-sure finiteness, reciprocal generation mass recovers ordinary survival. At
height zero the only pointed tree is the leaf and both sides equal one. -/
theorem tsum_pointedWeight_inv_generationSize (μ : PMF ℕ)
    (hfin : bienaymeLaw μ.toMeasure {T | FiniteVertices T} = 1) (g : ℕ) :
    (∑' p : LeafPointedAtHeight g,
      pointedWeight μ p.1.1 p.1.2 / (p.1.1.generationSize g : ℝ≥0∞)) =
        ENNReal.ofReal (survivalProb μ g) := by
  classical
  have hsum : ∑' t : PlaneTree, weight μ t = 1 := by
    have hs := LocallyFinite.bienaymeLaw_finiteVertices μ.toMeasure
    rw [hfin] at hs
    calc
      (∑' t : PlaneTree, weight μ t) =
          ∑' t : PlaneTree, weight (fun d => μ.toMeasure {d}) t :=
        tsum_congr (weight_pmf_toMeasure μ)
      _ = 1 := hs.symm
  have hae : ∀ᵐ T ∂bienaymeLaw μ.toMeasure, FiniteVertices T := by
    have hfin' := hfin
    rw [← prob_compl_eq_zero_iff measurableSet_finiteVertices] at hfin'
    exact hfin'
  let G : PlaneTree → List ℕ → PlaneTree → ℝ≥0∞ := fun t v s =>
    ((t.graft v s).generationSize g : ℝ≥0∞)⁻¹
  have hj := tsum_weight_sum_generation_eq μ g G
  have hright : (∑' p : LeafPointedAtHeight g, pointedWeight μ p.1.1 p.1.2 *
      ∑' s : PlaneTree, weight μ s * G p.1.1 p.1.2 s) =
      ∑' p : LeafPointedAtHeight g,
        pointedWeight μ p.1.1 p.1.2 / (p.1.1.generationSize g : ℝ≥0∞) := by
    apply tsum_congr
    intro p
    have hp (s : PlaneTree) : G p.1.1 p.1.2 s =
        (p.1.1.generationSize g : ℝ≥0∞)⁻¹ := by
      change ((p.1.1.graft p.1.2 s).generationSize g : ℝ≥0∞)⁻¹ = _
      have hgen : (p.1.1.graft p.1.2 s).generationSize g =
          (p.1.1.cut p.1.2).generationSize g := by
        simpa only [p.2.2] using generationSize_graft p.1.1 s p.1.2
      rw [hgen, cut, graft_fringe p.2.1]
    simp_rw [hp]
    calc
      pointedWeight μ p.1.1 p.1.2 *
          ∑' s : PlaneTree, weight μ s * (p.1.1.generationSize g : ℝ≥0∞)⁻¹ =
          pointedWeight μ p.1.1 p.1.2 * ((p.1.1.generationSize g : ℝ≥0∞)⁻¹ *
            ∑' s : PlaneTree, weight μ s) := by
        apply congrArg (pointedWeight μ p.1.1 p.1.2 * ·)
        exact ENNReal.tsum_mul_right.trans (mul_comm _ _)
      _ = pointedWeight μ p.1.1 p.1.2 / (p.1.1.generationSize g : ℝ≥0∞) := by
        rw [hsum, mul_one, div_eq_mul_inv]
  have hleft : (∑' τ : PlaneTree, weight μ τ *
      ∑ v ∈ τ.vertices.toFinset.filter (fun v => v.length = g),
        G (τ.cut v) v ((τ.fringe? v).getD leaf)) =
      ∑' τ : PlaneTree, {t : PlaneTree | 0 < t.generationSize g}.indicator (weight μ) τ := by
    apply tsum_congr
    intro τ
    calc
      weight μ τ * ∑ v ∈ τ.vertices.toFinset.filter (fun v => v.length = g),
          G (τ.cut v) v ((τ.fringe? v).getD leaf) =
          weight μ τ * ∑ _v ∈ τ.vertices.toFinset.filter (fun v => v.length = g),
            (τ.generationSize g : ℝ≥0∞)⁻¹ := by
        apply congrArg (weight μ τ * ·)
        apply Finset.sum_congr rfl
        intro v hv
        have hv' : v ∈ τ.vertices := List.mem_toFinset.mp (Finset.mem_filter.mp hv).1
        obtain ⟨r, hr⟩ := (mem_vertices_iff τ v).mp hv'
        have hget : (τ.fringe? v).getD leaf = r := by rw [hr]; rfl
        dsimp [G]
        rw [hget, graft_cut hr]
      _ = weight μ τ * if 0 < τ.generationSize g then 1 else 0 := by
        rw [Finset.sum_const, card_vertices_length, nsmul_eq_mul]
        by_cases ht : 0 < τ.generationSize g
        · rw [ite_eq_left ht, mul_one]
          rw [ENNReal.mul_inv_cancel (by exact_mod_cast Nat.ne_of_gt ht)
            (ENNReal.natCast_ne_top _), mul_one]
        · have ht0 : τ.generationSize g = 0 := Nat.eq_zero_of_not_pos ht
          simp [ht0]
      _ = {t : PlaneTree | 0 < t.generationSize g}.indicator (weight μ) τ := by
        by_cases ht : 0 < τ.generationSize g <;> simp [Set.indicator, ht]
  rw [hleft, hright] at hj
  rw [← hj, tsum_weight_event]
  have himage : PlaneTree.toLocallyFinite '' {t : PlaneTree | 0 < t.generationSize g} =
      (extinctBy g)ᶜ ∩ {T | FiniteVertices T} := by
    ext T
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, t.finiteVertices_toLocallyFinite⟩
      rw [Set.mem_compl_iff, toLocallyFinite_mem_extinctBy_iff, not_lt]
      exact (generationSize_pos_iff t g).mp ht
    · rintro ⟨hT, hfinT⟩
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hfinT
      refine ⟨t, ?_, rfl⟩
      apply (generationSize_pos_iff t g).mpr
      simpa only [Set.mem_compl_iff, toLocallyFinite_mem_extinctBy_iff, not_lt] using hT
  rw [himage, Set.inter_comm]
  rw [Measure.measure_inter_eq_of_ae (μ := bienaymeLaw μ.toMeasure)
    (t := {T | FiniteVertices T}) (s := (extinctBy g)ᶜ) hae]
  rw [← heightTail_toReal, heightTail]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
end BGW.Spine
