/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux14
public import BGW.Combinatorics.Dissection.DualTreeAux16

/-!
# Reflection of ordered dual labellings

The planted mirrored tree has the same adjacency as the tree with an extra root vertex.
The local reversal of child indices compensates for the reversed child-order test.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree
open BGW.PlaneTree.Internal

variable {n : ℕ} {D : PolygonDissection n}

/-- The clockwise child-order test at a nonroot face of a planted tree. -/
def ClockwiseTreeOrder (M : ClockwiseFaceModel D) (t : BGW.PlaneTree)
    (label : t.Vertex ≃ ClockwiseLabel M) : Prop :=
  ∀ (p u : t.Vertex) (k : ℕ) (F : clockwiseFaces M),
    p.1 ++ [k] = u.1 → label u = Sum.inl F →
    ∀ a ∈ F.1, clockwiseConnects M a (label p) →
      ∀ (v w : t.Vertex) (i j : ℕ),
        v.1 = u.1 ++ [i] → w.1 = u.1 ++ [j] →
        (i < j ↔ clockwiseChildPair M F a (label v) (label w))

/-- The native planted specification, with the clockwise face model supplied as data. -/
def ClockwiseOrderedDual (M : ClockwiseFaceModel D) (t : BGW.PlaneTree) : Prop :=
  ∃ label : t.Vertex ≃ ClockwiseLabel M,
    label ⟨[], isVertex_nil t⟩ = Sum.inr 0 ∧
    (∀ u v, t.vertexGraph.Adj u v ↔ clockwiseAdj M (label u) (label v)) ∧
    ClockwiseTreeOrder M t label

section Reflection

variable (M : ClockwiseFaceModel D) (R : BGW.PlaneTree → BGW.PlaneTree)
variable (hR : ∀ xs, R (node xs) = node (xs.map R).reverse)
variable {t : BGW.PlaneTree}

private noncomputable def reflectedPlantVertex (t : BGW.PlaneTree) :
    Unit ⊕ t.Vertex ≃ (node [R t]).Vertex :=
  (Equiv.sumCongr (Equiv.refl Unit) (reverseVertexEquiv R hR t)).trans (prefixedVertexEquiv (R t))

local notation "plantVertex" => reflectedPlantVertex R hR t

private theorem root_vertex :
    plantVertex (Sum.inl ()) = ⟨[],isVertex_nil (node [R t])⟩ := rfl

private theorem old_vertex (u : t.Vertex) :
    plantVertex (Sum.inr u) = prefixedVertex (R t) (reverseVertexEquiv R hR t u) := rfl

private theorem old_vertex_nil_iff (u : t.Vertex) :
    (plantVertex (Sum.inr u)).1 = [0] ↔ u.1 = [] := by
  rw [old_vertex]
  change 0 :: (reverseVertexEquiv R hR t u).1 = [0] ↔ _
  simp only [List.cons.injEq, true_and]
  constructor
  · intro h
    have he : reverseVertexEquiv R hR t u = reverseVertexEquiv R hR t ⟨[],isVertex_nil t⟩ :=
      (Subtype.ext h).trans (reverseVertexEquiv_root R hR).symm
    exact congrArg (fun u : t.Vertex => u.1) ((reverseVertexEquiv R hR t).injective he)
  · intro h
    have he : u = ⟨[],isVertex_nil t⟩ := Subtype.ext h
    rw [he, reverseVertexEquiv_root R hR]

private theorem old_vertex_child (u v : t.Vertex) {s : BGW.PlaneTree} {i : ℕ}
    (hs : t.fringe? u.1 = some s) (h : v.1 = u.1 ++ [i]) :
    (plantVertex (Sum.inr v)).1 = (plantVertex (Sum.inr u)).1 ++ [reversedIndex s i] := by
  rw [old_vertex,old_vertex]
  change (0 :: (reverseVertexEquiv R hR t v).1) =
    0 :: ((reverseVertexEquiv R hR t u).1 ++ [reversedIndex s i])
  exact congrArg (0 :: ·) (reverseVertexEquiv_child R hR hs h)

private theorem old_vertex_child_inv (u v : t.Vertex) {s : BGW.PlaneTree} {j : ℕ}
    (hs : t.fringe? u.1 = some s)
    (h : (plantVertex (Sum.inr v)).1 = (plantVertex (Sum.inr u)).1 ++ [j]) :
    ∃ i, v.1 = u.1 ++ [i] ∧ j = reversedIndex s i := by
  rw [old_vertex,old_vertex] at h
  exact reverseVertexEquiv_child_inv R hR hs (List.cons.inj h).2

private theorem plant_vertex_adj (x y : Unit ⊕ t.Vertex) :
    (node [R t]).vertexGraph.Adj (plantVertex x) (plantVertex y) ↔
      match x,y with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl _, Sum.inr v => v.1 = []
      | Sum.inr u, Sum.inl _ => u.1 = []
      | Sum.inr u, Sum.inr v => t.vertexGraph.Adj u v := by
  rcases x with ⟨⟩ | u <;> rcases y with ⟨⟩ | v
  · rw [root_vertex]
    exact iff_false_intro (node [R t]).vertexGraph.irrefl
  · rw [root_vertex, old_vertex, prefixedVertex_root_adj]
    simpa only [old_vertex,prefixedVertex,List.cons.injEq,true_and]
      using old_vertex_nil_iff R hR v
  · rw [root_vertex, old_vertex]
    refine (SimpleGraph.adj_comm (node [R t]).vertexGraph _ _).trans ?_
    rw [prefixedVertex_root_adj]
    simpa only [old_vertex,prefixedVertex,List.cons.injEq,true_and]
      using old_vertex_nil_iff R hR u
  · rw [old_vertex, old_vertex, prefixedVertex_adj, reverseVertexEquiv_adj R hR]

private noncomputable def liftClockwiseLabel (label : t.Vertex ≃ FaceSideLabel D) :
    (node [R t]).Vertex ≃ ClockwiseLabel M :=
  (plantVertex).symm.trans ((Equiv.sumCongr (Equiv.refl Unit) label).trans (clockwiseLabelEquiv M))

local notation "liftLabel" => liftClockwiseLabel M R hR

private theorem liftLabel_at (label : t.Vertex ≃ FaceSideLabel D) (u : Unit ⊕ t.Vertex) :
    liftLabel label (plantVertex u) =
      clockwiseLabelEquiv M ((Equiv.sumCongr (Equiv.refl Unit) label) u) := by
  simp [liftClockwiseLabel]

private theorem liftLabel_old (label : t.Vertex ≃ FaceSideLabel D) (u : t.Vertex) :
    liftLabel label (plantVertex (Sum.inr u)) =
      clockwiseLabelEquiv M (Sum.inr (label u)) :=
  liftLabel_at M R hR label _

private theorem liftLabel_root (label : t.Vertex ≃ FaceSideLabel D) :
    liftLabel label (plantVertex (Sum.inl ())) = Sum.inr 0 := by
  rw [liftLabel_at]
  exact clockwiseLabelEquiv_root M

private theorem liftLabel_adj_iff (label : t.Vertex ≃ FaceSideLabel D) :
    (∀ u v, (node [R t]).vertexGraph.Adj u v ↔ clockwiseAdj M (liftLabel label u)
      (liftLabel label v)) ↔
    (label ⟨[],isVertex_nil t⟩ = faceRoot D ∧
      ∀ u v, t.vertexGraph.Adj u v ↔ faceSideAdj D (label u) (label v)) := by
  constructor
  · intro h
    have he := h (plantVertex (Sum.inl ())) (plantVertex (Sum.inr ⟨[],isVertex_nil t⟩))
    rw [plant_vertex_adj, liftLabel_at, liftLabel_at, clockwiseAdj_iff] at he
    refine ⟨he.mp rfl, fun u v => ?_⟩
    have hv := h (plantVertex (Sum.inr u)) (plantVertex (Sum.inr v))
    rw [plant_vertex_adj, liftLabel_old, liftLabel_old, clockwiseAdj_iff] at hv
    exact hv
  · rintro ⟨hroot,hadj⟩ u v
    obtain ⟨x,rfl⟩ := (plantVertex).surjective u
    obtain ⟨y,rfl⟩ := (plantVertex).surjective v
    rw [plant_vertex_adj,liftLabel_at,liftLabel_at,clockwiseAdj_iff]
    rcases x with ⟨⟩ | a <;> rcases y with ⟨⟩ | b
    · rfl
    · exact ⟨fun h => (congrArg label (Subtype.ext h)).trans hroot,
        fun h => congrArg Subtype.val (label.injective (h.trans hroot.symm))⟩
    · exact ⟨fun h => (congrArg label (Subtype.ext h)).trans hroot,
        fun h => congrArg Subtype.val (label.injective (h.trans hroot.symm))⟩
    · exact hadj a b

private theorem reversedPair_iff (label : t.Vertex ≃ FaceSideLabel D)
    {u v w : t.Vertex} {s : BGW.PlaneTree} {i j : ℕ}
    (hs : t.fringe? u.1 = some s) (hi : v.1 = u.1 ++ [i]) (hj : w.1 = u.1 ++ [j])
    {F : faces D} {a : Dart n} (ha : a ∈ F.1) :
    (reversedIndex s i < reversedIndex s j ↔
      clockwiseChildPair M (clockwiseFaceEquiv M F) (flipDart a)
        (liftLabel label (plantVertex (Sum.inr v))) (liftLabel label (plantVertex (Sum.inr w)))) ↔
    (j < i ↔ ∃ b ∈ incidentDarts D F (label w),
      ∃ c ∈ incidentDarts D F (label v), faceBefore D F a b c) := by
  have hil := (isVertex_append_singleton_iff hs i).mp (hi ▸ v.2)
  have hjl := (isVertex_append_singleton_iff hs j).mp (hj ▸ w.2)
  have he : reversedIndex s i < reversedIndex s j ↔ j < i := by
    unfold reversedIndex
    omega
  rw [he, liftLabel_old, liftLabel_old, clockwiseChildPair_iff M F ha]

private theorem liftLabel_order_forward (label : t.Vertex ≃ FaceSideLabel D)
    (hroot : ∀ u F, u.1 = [] → label u = Sum.inl F →
      childrenOrderedFrom D t F (rootDart n) label u)
    (hchild : ∀ p u k F, p.1 ++ [k] = u.1 → label u = Sum.inl F →
      ∀ a ∈ incidentDarts D F (label p), childrenOrderedFrom D t F a label u) :
    ClockwiseTreeOrder M (node [R t]) (liftLabel label) := by
  classical
  intro p u k F hpu hu a ha hp v w i j hvi hwj
  obtain ⟨up,rfl⟩ := (plantVertex).surjective u
  cases up with
  | inl x => cases x; rw [liftLabel_root] at hu; cases hu
  | inr u =>
    rw [liftLabel_old] at hu
    cases hfu : label u with
    | inr x => rw [hfu,clockwiseLabelEquiv_side] at hu; cases hu
    | inl G =>
      rw [hfu, clockwiseLabelEquiv_face] at hu
      obtain rfl : clockwiseFaceEquiv M G = F := Sum.inl.inj hu
      let b := flipDart a
      have hab : flipDart b = a := flipDart_flipDart a
      rw [← hab] at ha hp
      have hb : b ∈ G.1 := by
        rw [clockwiseFaceEquiv_val] at ha
        exact mem_image_flipDart.mp ha
      rw [← hab]
      have hOrder : childrenOrderedFrom D t G b label u := by
        obtain ⟨q,rfl⟩ := (plantVertex).surjective p
        rw [liftLabel_at] at hp
        have hp' := (clockwiseConnects_iff M b _).mp hp
        cases q with
        | inl x =>
          cases x
          have hu' : u.1 = [] := by
            apply (old_vertex_nil_iff R hR u).mp
            rw [root_vertex] at hpu
            have hh := hpu.symm
            rw [old_vertex] at hh
            have h0 : k = 0 := by simpa [prefixedVertex] using congrArg List.head? hh.symm
            simpa [h0] using hpu.symm
          change b = rootDart n at hp'
          rw [hp']
          exact hroot u G hu' hfu
        | inr p =>
          obtain ⟨r,hr⟩ := p.2
          obtain ⟨k',hk',_⟩ := old_vertex_child_inv R hR p u hr hpu.symm
          apply hchild p u k' G hk'.symm hfu
          rw [incidentDarts, Finset.mem_filter]
          exact ⟨hb,hp'⟩
      obtain ⟨vp,rfl⟩ := (plantVertex).surjective v
      cases vp with
      | inl x => cases x; simp [root_vertex,old_vertex,prefixedVertex] at hvi
      | inr v =>
        obtain ⟨wp,rfl⟩ := (plantVertex).surjective w
        cases wp with
        | inl x => cases x; simp [root_vertex,old_vertex,prefixedVertex] at hwj
        | inr w =>
          obtain ⟨s,hs⟩ := u.2
          obtain ⟨i',hi',rfl⟩ := old_vertex_child_inv R hR u v hs hvi
          obtain ⟨j',hj',rfl⟩ := old_vertex_child_inv R hR u w hs hwj
          exact (reversedPair_iff M R hR label hs hi' hj' hb).mpr (hOrder w v j' i' hj' hi')

private theorem liftLabel_order_backward (label : t.Vertex ≃ FaceSideLabel D)
    (hlroot : label ⟨[],isVertex_nil t⟩ = faceRoot D)
    (h : ClockwiseTreeOrder M (node [R t]) (liftLabel label)) :
    (∀ u F, u.1 = [] → label u = Sum.inl F →
      childrenOrderedFrom D t F (rootDart n) label u) ∧
    (∀ p u k F, p.1 ++ [k] = u.1 → label u = Sum.inl F →
      ∀ a ∈ incidentDarts D F (label p), childrenOrderedFrom D t F a label u) := by
  classical
  have hOrder (q : Unit ⊕ t.Vertex) (u : t.Vertex) (k : ℕ) (F : faces D) (a : Dart n)
      (hqu : (plantVertex q).1 ++ [k] = (plantVertex (Sum.inr u)).1)
      (hu : label u = Sum.inl F) (ha : a ∈ F.1)
      (hc : plantedConnects a ((Equiv.sumCongr (Equiv.refl Unit) label) q)) :
      childrenOrderedFrom D t F a label u := by
    intro v w i j hi hj
    obtain ⟨s,hs⟩ := u.2
    have he : liftLabel label (plantVertex (Sum.inr u)) = Sum.inl (clockwiseFaceEquiv M F) := by
      rw [liftLabel_old, hu, clockwiseLabelEquiv_face]
    have ha' : flipDart a ∈ (clockwiseFaceEquiv M F).1 := by
      rw [clockwiseFaceEquiv_val]
      exact Finset.mem_image_of_mem _ ha
    have hc' : clockwiseConnects M (flipDart a) (liftLabel label (plantVertex q)) := by
      rw [liftLabel_at]
      exact (clockwiseConnects_iff M a _).mpr hc
    have hn := h (plantVertex q) (plantVertex (Sum.inr u)) k _ hqu he (flipDart a) ha' hc'
      (plantVertex (Sum.inr w)) (plantVertex (Sum.inr v)) _ _
      (old_vertex_child R hR u w hs hj) (old_vertex_child R hR u v hs hi)
    exact (reversedPair_iff M R hR label hs hj hi ha).mp hn
  constructor
  · intro u F hu hf
    have hp : (plantVertex (Sum.inl ())).1 ++ [0] = (plantVertex (Sum.inr u)).1 := by
      rw [root_vertex]
      exact ((old_vertex_nil_iff R hR u).mpr hu).symm
    have ha : rootDart n ∈ F.1 := by
      have he : label u = faceRoot D := (congrArg label (Subtype.ext hu)).trans hlroot
      obtain rfl : F = ⟨rootFace D,rootFace_mem_faces⟩ := Sum.inl.inj (hf.symm.trans he)
      exact mem_faceOf_self (rootDart_mem_darts D)
    exact hOrder (Sum.inl ()) u 0 F (rootDart n) hp hf ha rfl
  · intro p u k F hpu hu a ha
    rw [incidentDarts, Finset.mem_filter] at ha
    obtain ⟨s,hs⟩ := p.2
    exact hOrder (Sum.inr p) u (reversedIndex s k) F a
      (old_vertex_child R hR p u hs hpu.symm).symm hu ha.1 ha.2

private def sumRightEquiv (α : Type*) : α ≃ {x : Unit ⊕ α // x ≠ Sum.inl ()} where
  toFun a := ⟨Sum.inr a, by simp⟩
  invFun x := match hx : x.1 with
    | Sum.inl u => (x.2 (by simpa using hx)).elim
    | Sum.inr a => a
  left_inv _ := rfl
  right_inv := by
    rintro ⟨u,hu⟩
    cases u with
    | inl x => cases x; exact (hu rfl).elim
    | inr a => rfl

private theorem exists_liftLabel_of_root (L : (node [R t]).Vertex ≃ ClockwiseLabel M)
    (hr : L ⟨[],isVertex_nil _⟩ = Sum.inr 0) :
    ∃ label : t.Vertex ≃ FaceSideLabel D, liftLabel label = L := by
  let e := (plantVertex).trans (L.trans (clockwiseLabelEquiv M).symm)
  have hr' : e (Sum.inl ()) = Sum.inl () := by
    apply (clockwiseLabelEquiv M).injective
    change clockwiseLabelEquiv M ((clockwiseLabelEquiv M).symm
      (L (plantVertex (Sum.inl ())))) = clockwiseLabelEquiv M (Sum.inl ())
    rw [Equiv.apply_symm_apply, root_vertex, clockwiseLabelEquiv_root]
    exact hr
  have hne (x : Unit ⊕ t.Vertex) : x ≠ Sum.inl () ↔ e x ≠ Sum.inl () := by
    rw [← hr', e.injective.ne_iff]
  let label : t.Vertex ≃ FaceSideLabel D :=
    (sumRightEquiv _).trans ((e.subtypeEquiv hne).trans (sumRightEquiv _).symm)
  have he (u : t.Vertex) : e (Sum.inr u) = Sum.inr (label u) := by
    exact (congrArg Subtype.val ((sumRightEquiv _).apply_symm_apply
      (e.subtypeEquiv hne (sumRightEquiv _ u)))).symm
  refine ⟨label, Equiv.ext ?_⟩
  intro u
  obtain ⟨x,rfl⟩ := (plantVertex).surjective u
  rw [liftLabel_at]
  have h := (clockwiseLabelEquiv M).apply_symm_apply (L (plantVertex x))
  change clockwiseLabelEquiv M (e x) = _ at h
  rcases x with x | u
  · cases x
    change clockwiseLabelEquiv M (Sum.inl ()) = _
    rwa [hr'] at h
  · change clockwiseLabelEquiv M (Sum.inr (label u)) = _
    rwa [he u] at h

include hR in
/-- Negation and reversal of children convert the ordered unplanted dual to the native
planted dual, and the conversion preserves the full ordered-labelling specification. -/
theorem clockwiseOrderedDual_iff (t : BGW.PlaneTree) :
    ClockwiseOrderedDual M (node [R t]) ↔ OrderedFaceDual D t := by
  constructor
  · rintro ⟨L,hr,ha,ho⟩
    obtain ⟨label,rfl⟩ := exists_liftLabel_of_root M R hR L hr
    obtain ⟨hroot,hadj⟩ := (liftLabel_adj_iff M R hR label).mp ha
    exact ⟨label,hroot,hadj,liftLabel_order_backward M R hR label hroot ho⟩
  · rintro ⟨label,hroot,hadj,hro,hco⟩
    refine ⟨liftLabel label, ?_, (liftLabel_adj_iff M R hR label).mpr ⟨hroot,hadj⟩,
      liftLabel_order_forward M R hR label hro hco⟩
    rw [← root_vertex R hR, liftLabel_root]

end Reflection

end BGW.Combinatorics.Dissection.Internal
