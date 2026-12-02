/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux17
public import BGW.Combinatorics.Dissection.DualTree
public import BGW.Combinatorics.Dissection.Exploration

/-!
# Interval coordinates for the [CurienHaasKortchemski2015] geodesic comparison

In reflected polygon coordinates, the ancestral cuts are nested intervals. Noncrossing makes
their endpoints separators. The distances to both endpoints satisfy a recurrence along the
ancestral intervals that matches the exploration automaton.
-/

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree BGW.PlaneTree.Internal

attribute [local instance 1000] Classical.propDecidable

variable {n : ℕ} {D : ClockwiseDissection (n + 1)}

/-- The clockwise face data in the two polygon coordinate systems. -/
@[expose] public noncomputable def geodesicFaceModel (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    ClockwiseFaceModel (reflect D.dissection) where
  diagonals := D.dissection.diagonals
  validDarts := clockwiseDarts D
  face := clockwiseFaceOf D
  next := clockwiseNextDart D
  mem_valid := mem_darts_negDart D
  map_face _ := faceOf_negDart hn D
  map_diagonal d := by
    have hmap (e : Sym2 (Fin (n + 1))) :
        Sym2.map Neg.neg (Sym2.map Neg.neg e) = e := by
      induction e using Sym2.ind with
      | h a b => simp
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨s(d.1, d.2), h, rfl⟩
    · intro h
      obtain ⟨e, he, hde⟩ := Finset.mem_image.mp h
      have heq := congrArg (Sym2.map Neg.neg) hde
      simp only [hmap, flipDart, Sym2.map_mk, neg_neg] at heq
      exact heq ▸ he
  map_iterate _ := iterate_nextDart_negDart hn D

private def sumRight (A : Type) : A ≃ {x : Unit ⊕ A // x ≠ Sum.inl ()} where
  toFun a := ⟨Sum.inr a, by simp⟩
  invFun x := match h : x.1 with
    | Sum.inl () => (x.2 h).elim
    | Sum.inr a => a
  left_inv _ := rfl
  right_inv := by
    rintro ⟨(_ | a), h⟩
    · exact (h (by congr)).elim
    · rfl

private noncomputable def removeRoot {A B : Type}
    (e : Unit ⊕ A ≃ Unit ⊕ B) (h : e (Sum.inl ()) = Sum.inl ()) : A ≃ B :=
  (sumRight A).trans
    ((e.subtypeEquiv (fun _ => by rw [← h, e.injective.ne_iff])).trans (sumRight B).symm)

private theorem removeRoot_apply {A B : Type}
    (e : Unit ⊕ A ≃ Unit ⊕ B) (h : e (Sum.inl ()) = Sum.inl ()) (a : A) :
    e (Sum.inr a) = Sum.inr (removeRoot e h a) :=
  (congrArg Subtype.val ((sumRight B).apply_symm_apply
    (e.subtypeEquiv (fun _ => by rw [← h, e.injective.ne_iff]) (sumRight A a)))).symm

/-- The address correspondence when planting and reversing child orders. -/
@[expose] public noncomputable def mirroredPlantVertex (t : PlaneTree) :
    Unit ⊕ t.Vertex ≃ (plantTree t.mirror).1.Vertex :=
  (Equiv.sumCongr (Equiv.refl Unit)
    (reverseVertexEquiv PlaneTree.mirror mirror_node t)).trans (prefixedVertexEquiv _)

@[simp] private theorem mirroredPlantVertex_root (t : PlaneTree) :
    mirroredPlantVertex t (Sum.inl ()) = ⟨[], isVertex_nil _⟩ := rfl

/-- The nonroot vertices have the reversed address with the planting index prepended. -/
private theorem mirroredPlantVertex_val (t : PlaneTree) (u : t.Vertex) :
    (mirroredPlantVertex t (Sum.inr u)).1 =
      0 :: (reverseVertexEquiv PlaneTree.mirror mirror_node t u).1 := rfl

/-- Child steps reverse their index among the children of the corresponding fringe. -/
private theorem mirroredPlantVertex_child {t : PlaneTree} {u v : t.Vertex} {s : PlaneTree}
    (hs : t.fringe? u.1 = some s) {i : ℕ} (h : v.1 = u.1 ++ [i]) :
    (mirroredPlantVertex t (Sum.inr v)).1 =
      (mirroredPlantVertex t (Sum.inr u)).1 ++ [s.rootDegree - 1 - i] :=
  congrArg (0 :: ·) (reverseVertexEquiv_child PlaneTree.mirror mirror_node hs h)

/-- The corresponding nonroot fringes are mirrors and have the same degree. -/
public theorem mirroredPlantVertex_degree {t : PlaneTree} {u : t.Vertex} {s : PlaneTree}
    (hs : t.fringe? u.1 = some s) :
    (plantTree t.mirror).1.degreeAt (mirroredPlantVertex t (Sum.inr u)).1 =
      s.rootDegree := by
  have hf : (plantTree t.mirror).1.fringe? (mirroredPlantVertex t (Sum.inr u)).1 =
      some s.mirror := by
    change t.mirror.fringe? (reverseVertexEquiv PlaneTree.mirror mirror_node t u).1 = _
    rw [fringe_reverseVertexEquiv PlaneTree.mirror mirror_node, hs]
    rfl
  rw [degreeAt_of_fringe hf]
  cases s
  simp [mirror_node, rootDegree]

private theorem mirrorPlant_adj (t : PlaneTree) (u v : t.Vertex) :
    (plantTree t.mirror).1.vertexGraph.Adj
      (mirroredPlantVertex t (Sum.inr u)) (mirroredPlantVertex t (Sum.inr v)) ↔
      t.vertexGraph.Adj u v :=
  (prefixedVertex_adj _ _).trans (reverseVertexEquiv_adj PlaneTree.mirror mirror_node u v)

local notation "M[" hn ", " D "]" => geodesicFaceModel hn D

/-- A clockwise labelling determines an ordered span labelling in reflected coordinates.
The correspondence preserves the supplied label at each particular address. -/
public theorem exists_mirroredSpanLabel (hn : 2 ≤ n) (t : PlaneTree)
    (L : (plantTree t.mirror).1.Vertex ≃ ClockwiseLabel M[hn, D])
    (hr : L ⟨[], isVertex_nil _⟩ = Sum.inr 0)
    (ha : ∀ u v, (plantTree t.mirror).1.vertexGraph.Adj u v ↔
      clockwiseAdj M[hn, D] (L u) (L v))
    (ho : ClockwiseTreeOrder M[hn, D] (plantTree t.mirror).1 L) :
    ∃ e : t.Vertex ≃ Span (reflect D.dissection),
      e ⟨[], isVertex_nil t⟩ = top hn _ ∧
      (∀ u v, t.vertexGraph.Adj u v ↔ e v ∈ kids (e u) ∨ e u ∈ kids (e v)) ∧
      SpanLabelOrdered e ∧
      ∀ u, L (mirroredPlantVertex t (Sum.inr u)) =
        clockwiseLabelEquiv M[hn, D] (Sum.inr (spanNodeEquiv hn _ (e u))) := by
  let E := clockwiseLabelEquiv M[hn, D]
  let f := (mirroredPlantVertex t).trans (L.trans E.symm)
  have hfr : f (Sum.inl ()) = Sum.inl () := by
    apply E.injective
    exact (E.apply_symm_apply _).trans (hr.trans (clockwiseLabelEquiv_root _).symm)
  let label := removeRoot f hfr
  have hL (u : t.Vertex) : L (mirroredPlantVertex t (Sum.inr u)) =
      E (Sum.inr (label u)) := by
    rw [← removeRoot_apply f hfr u]
    exact (E.apply_symm_apply _).symm
  have hroot : label ⟨[], isVertex_nil t⟩ = faceRoot _ := by
    let r : t.Vertex := ⟨[], isVertex_nil t⟩
    have he : (mirroredPlantVertex t (Sum.inr r)).1 = [0] := by
      rw [mirroredPlantVertex_val, reverseVertexEquiv_root]
    have h := (ha (mirroredPlantVertex t (Sum.inl ()))
      (mirroredPlantVertex t (Sum.inr r))).mp (adj_of_child_address he)
    rw [mirroredPlantVertex_root, hr, hL, ← clockwiseLabelEquiv_root M[hn, D],
      clockwiseAdj_iff] at h
    exact h
  have hadj (u v : t.Vertex) : t.vertexGraph.Adj u v ↔
      faceSideAdj (reflect D.dissection) (label u) (label v) := by
    rw [← mirrorPlant_adj, ha, hL, hL, clockwiseAdj_iff]
    rfl
  have horder (q : Unit ⊕ t.Vertex) (u : t.Vertex) (k : ℕ)
      (hqu : (mirroredPlantVertex t q).1 ++ [k] = (mirroredPlantVertex t (Sum.inr u)).1)
      (F : faces (reflect D.dissection)) (hu : label u = Sum.inl F) (a : Dart n) (ha' : a ∈ F.1)
      (hc : clockwiseConnects M[hn, D] (flipDart a) (L (mirroredPlantVertex t q))) :
      childrenOrderedFrom _ t F a label u := by
    intro v w i j hi hj
    obtain ⟨s, hs⟩ := u.2
    have hi' := (isVertex_append_singleton_iff hs i).mp (hi ▸ v.2)
    have hj' := (isVertex_append_singleton_iff hs j).mp (hj ▸ w.2)
    have hF : L (mirroredPlantVertex t (Sum.inr u)) =
        Sum.inl (clockwiseFaceEquiv M[hn, D] F) := by
      rw [hL, hu, clockwiseLabelEquiv_face]
    have hn' := ho _ _ k _ hqu hF (flipDart a)
      (by rw [clockwiseFaceEquiv_val]; exact Finset.mem_image_of_mem _ ha') hc
      _ _ _ _ (mirroredPlantVertex_child hs hj) (mirroredPlantVertex_child hs hi)
    rw [hL, hL, clockwiseChildPair_iff _ _ ha'] at hn'
    exact (show i < j ↔ s.rootDegree - 1 - j < s.rootDegree - 1 - i by omega).trans hn'
  have hro (u : t.Vertex) (F : faces (reflect D.dissection))
      (hu : u.1 = []) (hF : label u = Sum.inl F) :
      childrenOrderedFrom _ t F (rootDart n) label u := by
    have hqu : (mirroredPlantVertex t (Sum.inl ())).1 ++ [0] =
        (mirroredPlantVertex t (Sum.inr u)).1 := by
      have he : u = ⟨[], isVertex_nil t⟩ := Subtype.ext hu
      change [0] = 0 :: (reverseVertexEquiv PlaneTree.mirror mirror_node t u).1
      rw [he, reverseVertexEquiv_root]
    have hFa : rootDart n ∈ F.1 := by
      have he := (congrArg label (Subtype.ext hu :
        u = ⟨[], isVertex_nil t⟩)).trans hroot
      have hEq : F = ⟨rootFace _, rootFace_mem_faces⟩ := Sum.inl.inj (hF.symm.trans he)
      rw [hEq]
      exact mem_faceOf_self (rootDart_mem_darts _)
    apply horder (Sum.inl ()) u 0 hqu F hF _ hFa
    rw [mirroredPlantVertex_root, hr, ← clockwiseLabelEquiv_root M[hn, D]]
    exact (clockwiseConnects_iff _ _ _).mpr rfl
  have hco (p u : t.Vertex) (i : ℕ) (F : faces (reflect D.dissection))
      (hpu : p.1 ++ [i] = u.1) (hu : label u = Sum.inl F)
      (a : Dart n) (ha' : a ∈ incidentDarts _ F (label p)) :
      childrenOrderedFrom _ t F a label u := by
    obtain ⟨s, hs⟩ := p.2
    rw [incidentDarts, Finset.mem_filter] at ha'
    apply horder (Sum.inr p) u _ (mirroredPlantVertex_child hs hpu.symm).symm F hu a ha'.1
    rw [hL]
    exact (clockwiseConnects_iff _ _ _).mpr ha'.2
  obtain ⟨her, hea, heo⟩ := ordered_span_label hn label hroot hadj hro hco
  exact ⟨label.trans (spanNodeEquiv hn _).symm, her, hea, heo, fun u => by
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hL u⟩

/-- Agreement of rooted ordered span labellings on the same tree. -/
public theorem orderedSpanLabelling_eq {E : PolygonDissection n} {t : PlaneTree}
    (hn : 2 ≤ n) (e f : t.Vertex ≃ Span E)
    (he : e ⟨[], isVertex_nil t⟩ = top hn E)
    (hae : ∀ u v, t.vertexGraph.Adj u v ↔ e v ∈ kids (e u) ∨ e u ∈ kids (e v))
    (hoe : SpanLabelOrdered e)
    (hf : f ⟨[], isVertex_nil t⟩ = top hn E)
    (haf : ∀ u v, t.vertexGraph.Adj u v ↔ f v ∈ kids (f u) ∨ f u ∈ kids (f v))
    (hof : SpanLabelOrdered f) (u : t.Vertex) :
    e u = f u :=
  Option.some.inj ((label_eq_spanAt hn e he hae hoe u).symm.trans
    (label_eq_spanAt hn f hf haf hof u))

/-- Read a native polygon vertex in the reflected cut coordinate system. -/
@[expose] public def geodesicChart (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun a := -cutVertex a
  invFun x := -x - 1
  left_inv a := by simp [cutVertex]
  right_inv x := by simp [cutVertex]

/-- The endpoints' unsigned edges are carried to the native clockwise dissection. -/
public theorem geodesicChart_isEdge (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (a b : Fin (n + 1)) :
    IsEdge D.dissection s(geodesicChart n a, geodesicChart n b) ↔
      IsEdge (reflect D.dissection) s(cutVertex a, cutVertex b) := by
  have hb (x y : Fin (n + 1)) : IsBoundary s(x,y) → IsBoundary s(-x,-y) := by
    rintro ⟨i, hi⟩
    refine ⟨-(i + 1), ?_⟩
    have he := congrArg (Sym2.map Neg.neg) hi
    rw [Sym2.map_mk, boundarySide, Sym2.map_mk] at he
    rw [he, boundarySide, Sym2.eq_swap]
    congr 1
    abel
  have hbd : IsBoundary s(geodesicChart n a, geodesicChart n b) ↔
      IsBoundary s(cutVertex a, cutVertex b) := by
    constructor
    · intro h
      simpa [geodesicChart] using hb _ _ h
    · exact hb _ _
  have hd := (geodesicFaceModel hn D).map_diagonal (geodesicChart n a, geodesicChart n b)
  have hd' : s(geodesicChart n a, geodesicChart n b) ∈ D.dissection.diagonals ↔
      s(-geodesicChart n a, -geodesicChart n b) ∈ (reflect D.dissection).diagonals := hd
  have hneg (x : Fin (n + 1)) : -geodesicChart n x = cutVertex x := by
    change -(-cutVertex x) = cutVertex x
    exact neg_neg _
  rw [hneg, hneg] at hd'
  exact or_congr hbd hd'

/-- The final endpoint of the reflected top span is the native root vertex. -/
@[simp] public theorem geodesicChart_last (n : ℕ) : geodesicChart n (Fin.last n) = 0 := by
  simp [geodesicChart, cutVertex]

/-- A nonroot exterior label corresponds to a unit interval, with its index at the reflected
interval's lower endpoint. -/
public theorem span_of_exterior (hn : 2 ≤ n) (P : Span (reflect D.dissection))
    {k : Fin (n + 1)}
    (h : clockwiseLabelEquiv M[hn, D] (Sum.inr (spanNodeEquiv hn _ P)) = Sum.inr k) :
    width P = 1 ∧ geodesicChart n (lo P) = k := by
  by_cases hP : 1 < width P
  · rw [spanNodeEquiv_face hn _ hP, clockwiseLabelEquiv_face] at h
    cases h
  · rw [spanNodeEquiv_side hn _ hP, clockwiseLabelEquiv_side] at h
    have hp := span_width_pos P
    exact ⟨by omega, Sum.inr.inj h⟩

section Distances

variable {E : PolygonDissection n} (G : SimpleGraph (Fin (n + 1)))
variable (V : Fin (n + 1) ≃ Fin (n + 1))
variable (hG : G.Connected)
variable (hV : ∀ a b, G.Adj (V a) (V b) ↔ IsEdge E s(cutVertex a, cutVertex b))
variable (z : Fin (n + 1))

include hV in
private theorem of_span_adj (P : Span E) : G.Adj (V (lo P)) (V (hi P)) :=
  (hV _ _).mpr P.2.2

include hG in
private theorem dist_succ_of_adj {x y : Fin (n + 1)} (h : G.Adj x y) :
    G.dist z y ≤ G.dist z x + 1 := by
  have he := SimpleGraph.dist_eq_one_iff_adj.mpr h
  simpa only [he] using hG.dist_triangle (u := z) (v := x) (w := y)

private theorem chain_le {m : ℕ} (f : Fin (m + 1) → ℕ)
    (hf : ∀ i : Fin m, f i.succ ≤ f i.castSucc + 1) (i : Fin (m + 1)) :
    f i ≤ f 0 + i.val := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have h := hf j
    simp only [Fin.val_castSucc] at ih
    change f j.succ ≤ f 0 + (j.val + 1)
    omega

private theorem chain_le_last {m : ℕ} (f : Fin (m + 1) → ℕ)
    (hf : ∀ i : Fin m, f i.castSucc ≤ f i.succ + 1) (i : Fin (m + 1)) :
    f i ≤ f (Fin.last m) + (m - i.val) := by
  have h := chain_le (f ∘ Fin.rev) (fun j => by
    simpa only [Function.comp_apply, Fin.rev_succ, Fin.rev_castSucc] using hf j.rev) i.rev
  simpa [Fin.val_rev] using h

private theorem outside_or_inside {P R : Span E}
    (hnR : ¬ inside R P) :
    ¬(lo P < lo R ∧ lo R < hi P) ∧ ¬(lo P < hi R ∧ hi R < hi P) := by
  have hp : lo P < hi P := P.2.1
  have hr : lo R < hi R := R.2.1
  constructor
  · rintro ⟨hl, hh⟩
    have h := lt_of_not_ge (fun h => hnR ⟨hl.le, h⟩)
    exact no_interleave_v hl hh h P.2.2 R.2.2
  · rintro ⟨hl, hh⟩
    have h := lt_of_not_ge (fun h => hnR ⟨h, hh.le⟩)
    exact no_interleave_v h hl hh R.2.2 P.2.2

include hV in
/-- A walk to a vertex in nested ancestral intervals first enters each at an endpoint.
These entry indices increase weakly from the outer intervals to the inner ones, with ties
possible at shared endpoints. -/
private theorem ancestralInterval_firstEntries {m : ℕ} (P : Fin m → Span E)
    (hnest : ∀ i j, i ≤ j → inside (P j) (P i)) {y : Fin (n + 1)}
    (hy : ∀ i, lo (P i) ≤ y ∧ y ≤ hi (P i)) (w : G.Walk (V (Fin.last n)) (V y)) :
    let x := fun j => V.symm (w.getVert j)
    ∃ entry : Fin m → ℕ, Monotone entry ∧ ∀ i,
      entry i ≤ w.length ∧ (x (entry i) = lo (P i) ∨ x (entry i) = hi (P i)) ∧
        ∀ j < entry i, ¬ (lo (P i) ≤ x j ∧ x j ≤ hi (P i)) := by
  dsimp only
  let x := fun j => V.symm (w.getVert j)
  let C := fun i j => lo (P i) ≤ x j ∧ x j ≤ hi (P i)
  have hlast (i : Fin m) : C i w.length := by
    simpa only [C, x, w.getVert_length, Equiv.symm_apply_apply] using hy i
  have hex (i : Fin m) : ∃ j, C i j := ⟨w.length, hlast i⟩
  let entry := fun i => Nat.find (hex i)
  have hentry (i : Fin m) : C i (entry i) := Nat.find_spec (hex i)
  have hle (i : Fin m) : entry i ≤ w.length := Nat.find_min' (hex i) (hlast i)
  refine ⟨entry, ?_, fun i => ⟨hle i, ?_, fun j hj => Nat.find_min (hex i) hj⟩⟩
  · intro i j hij
    have hn := hnest i j hij
    exact Nat.find_min' (hex i) ⟨hn.1.trans (hentry j).1, (hentry j).2.trans hn.2⟩
  · have hstrict : ¬ (lo (P i) < x (entry i) ∧ x (entry i) < hi (P i)) := by
      cases hj : entry i with
      | zero =>
        rw [show x 0 = Fin.last n by simp only [x, w.getVert_zero, Equiv.symm_apply_apply]]
        exact fun h => (not_lt_of_ge (Fin.le_last _)) h.2
      | succ j =>
        have hjlt : j < entry i := hj.symm ▸ Nat.lt_succ_self j
        have hprev : ¬ C i j := Nat.find_min (hex i) hjlt
        have hadj : G.Adj (V (x j)) (V (x (j + 1))) := by
          simpa only [x, Equiv.apply_symm_apply] using w.adj_getVert_succ (hjlt.trans_le (hle i))
        have hne : x j ≠ x (j + 1) := fun h => hadj.ne (congrArg V h)
        intro h
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let R : Span E := ⟨(x j, x (j + 1)), hlt, (hV _ _).mp hadj⟩
          have hin : inside R (P i) := by
            by_contra hn
            exact (outside_or_inside hn).2 h
          exact hprev ⟨hin.1, hlt.le.trans hin.2⟩
        · let R : Span E := ⟨(x (j + 1), x j), hgt, (hV _ _).mp hadj.symm⟩
          have hin : inside R (P i) := by
            by_contra hn
            exact (outside_or_inside hn).1 h
          exact hprev ⟨hin.1.trans hgt.le, hin.2⟩
    exact (not_and_or.mp hstrict).imp
      (fun h => le_antisymm (le_of_not_gt h) (hentry i).1)
      (fun h => le_antisymm (hentry i).2 (le_of_not_gt h))

private noncomputable def intervalRank {m : ℕ}
    (b : Fin (m + 1) → Fin (n + 1)) (x : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun i => b i ≤ x).sup Fin.val

private theorem le_intervalRank {m : ℕ} {b : Fin (m + 1) → Fin (n + 1)}
    {i : Fin (m + 1)} {x : Fin (n + 1)} (h : b i ≤ x) :
    i.val ≤ intervalRank b x :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private theorem intervalRank_le {m : ℕ} {b : Fin (m + 1) → Fin (n + 1)}
    (hb : StrictMono b) {i : Fin (m + 1)} {x : Fin (n + 1)} (h : x ≤ b i) :
    intervalRank b x ≤ i.val :=
  Finset.sup_le fun _ hj => hb.le_iff_le.mp ((Finset.mem_filter.mp hj).2.trans h)

private theorem intervalRank_at {m : ℕ} {b : Fin (m + 1) → Fin (n + 1)}
    (hb : StrictMono b) (i : Fin (m + 1)) : intervalRank b (b i) = i.val :=
  le_antisymm (intervalRank_le hb le_rfl) (le_intervalRank le_rfl)

private theorem faceCost_le_succ (a b m i j : ℕ) (hi : i ≤ m) (hj : j ≤ m)
    (h₁ : i ≤ j + 1) (h₂ : j ≤ i + 1) :
    min (a + i) (b + (m - i)) ≤ min (a + j) (b + (m - j)) + 1 := by
  omega

private theorem potential_walk {α : Type} {G' : SimpleGraph α} (F : α → ℕ)
    (h : ∀ x y, G'.Adj x y → F y ≤ F x + 1) {x y : α} (w : G'.Walk x y) :
    F y ≤ F x + w.length := by
  induction w with
  | nil => simp
  | @cons x y z hadj p ih =>
    have he := h x y hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

include hG hV in
/-- The distance to each face vertex is the lesser of the two costs along the face, starting
from the two endpoints of the parent interval with their actual distances. -/
private theorem dist_on_face (P : Span E) {m : ℕ} {b : Fin (m + 1) → Fin (n + 1)}
    (hb : StrictMono b) (hlo : b 0 = lo P) (hhi : b (Fin.last m) = hi P)
    (hm : (kids P).length = m)
    (hstep : ∀ i : Fin (kids P).length,
      ((kids P).get i).val = (b (i.cast hm).castSucc, b (i.cast hm).succ))
    (hz : ¬(lo P < V.symm z ∧ V.symm z < hi P)) (i : Fin (m + 1)) :
    G.dist z (V (b i)) =
      min (G.dist z (V (lo P)) + i.val) (G.dist z (V (hi P)) + (m - i.val)) := by
  let a := G.dist z (V (lo P))
  let c := G.dist z (V (hi P))
  let cost := fun j : ℕ => min (a + j) (c + (m - j))
  have eP := of_span_adj G V hV P
  have hac : a ≤ c + 1 := dist_succ_of_adj G hG z eP.symm
  have hca : c ≤ a + 1 := dist_succ_of_adj G hG z eP
  have hm' : 0 < m := by
    by_contra! h
    have hzero : Fin.last m = 0 := Fin.ext (by simp; omega)
    have he := (congrArg b hzero).trans hlo
    rw [hhi] at he
    exact P.2.1.ne he.symm
  have h0 : cost 0 = a := by dsimp [cost]; omega
  have hmCost : cost m = c := by dsimp [cost]; omega
  have hEdges (j : Fin m) : G.Adj (V (b j.castSucc)) (V (b j.succ)) := by
    let k := j.cast hm.symm
    have h := (hV _ _).mp (of_span_adj G V hV ((kids P).get k))
    change IsEdge E s(cutVertex (((kids P).get k).val.1),
      cutVertex (((kids P).get k).val.2)) at h
    rw [hstep k] at h
    exact (hV _ _).mpr h
  apply le_antisymm
  · apply le_min
    · have h := chain_le (G.dist z ∘ V ∘ b)
        (fun j => dist_succ_of_adj G hG z (hEdges j)) i
      simpa [Function.comp_apply, hlo] using h
    · have h := chain_le_last (G.dist z ∘ V ∘ b)
        (fun j => dist_succ_of_adj G hG z (hEdges j).symm) i
      simpa [Function.comp_apply, hhi] using h
  let F (x : Fin (n + 1)) :=
    if lo P ≤ x ∧ x ≤ hi P then cost (intervalRank b x) else G.dist z (V x)
  have hFoutside (x : Fin (n + 1)) (hx : ¬(lo P < x ∧ x < hi P)) :
      F x = G.dist z (V x) := by
    by_cases h : lo P ≤ x ∧ x ≤ hi P
    · have he : x = lo P ∨ x = hi P := by
        exact (not_and_or.mp hx).imp
          (fun h' => le_antisymm (le_of_not_gt h') h.1)
          (fun h' => le_antisymm h.2 (le_of_not_gt h'))
      rcases he with rfl | rfl
      · dsimp only [F]
        rw [ite_eq_left h, ← hlo, intervalRank_at hb]
        simpa only [Fin.val_zero, hlo] using h0
      · dsimp only [F]
        rw [ite_eq_left h, ← hhi, intervalRank_at hb]
        simpa only [Fin.val_last, hhi] using hmCost
    · exact ite_eq_right h
  have hFedge (x y : Fin (n + 1)) (hxy : x < y) (he : G.Adj (V x) (V y)) :
      F y ≤ F x + 1 ∧ F x ≤ F y + 1 := by
    let R : Span E := ⟨(x, y), hxy, (hV _ _).mp he⟩
    by_cases hout : ¬ (lo P < x ∧ x < hi P) ∧ ¬ (lo P < y ∧ y < hi P)
    · rw [hFoutside _ hout.1, hFoutside _ hout.2]
      exact ⟨dist_succ_of_adj G hG z he, dist_succ_of_adj G hG z he.symm⟩
    have hR : inside R P := by
      by_contra h
      exact hout (outside_or_inside h)
    have hne : R ≠ P := by
      intro h
      apply hout
      change ¬(lo P < lo R ∧ lo R < hi P) ∧ ¬(lo P < hi R ∧ hi R < hi P)
      simp [h]
    obtain ⟨Q, ⟨hQ, hRQ⟩, _⟩ := existsUnique_kid_containing hR hne
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hQ
    let k := j.cast hm
    have hl : b k.castSucc ≤ x := by
      have h := hRQ.1
      change ((kids P).get j).val.1 ≤ x at h
      rwa [hstep j] at h
    have hu : y ≤ b k.succ := by
      have h := hRQ.2
      change y ≤ ((kids P).get j).val.2 at h
      rwa [hstep j] at h
    have hx : lo P ≤ x ∧ x ≤ hi P := ⟨hR.1, hxy.le.trans hR.2⟩
    have hy : lo P ≤ y ∧ y ≤ hi P := ⟨hR.1.trans hxy.le, hR.2⟩
    have hlx := le_intervalRank hl
    have hly := le_intervalRank (hl.trans hxy.le)
    have hux := intervalRank_le hb (hxy.le.trans hu)
    have huy := intervalRank_le hb hu
    have hk := k.isLt
    simp only [Fin.val_castSucc, Fin.val_succ] at hlx hly hux huy
    dsimp only [F]
    rw [ite_eq_left hx, ite_eq_left hy]
    exact ⟨faceCost_le_succ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      faceCost_le_succ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)⟩
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist z (V (b i))
  have hwalk := potential_walk (F ∘ V.symm) (fun x y h => by
    have he : G.Adj (V (V.symm x)) (V (V.symm y)) := by simpa using h
    rcases lt_or_gt_of_ne (V.symm.injective.ne h.ne) with hlt | hgt
    · exact (hFedge _ _ hlt he).1
    · exact (hFedge _ _ hgt he.symm).2) w
  change F (V.symm (V (b i))) ≤ F (V.symm z) + w.length at hwalk
  rw [Equiv.symm_apply_apply, hFoutside _ hz, Equiv.apply_symm_apply, SimpleGraph.dist_self,
    zero_add, hw] at hwalk
  have hbI : lo P ≤ b i ∧ b i ≤ hi P := by
    rw [← hlo, ← hhi]
    exact ⟨hb.monotone (Fin.zero_le _), hb.monotone (Fin.le_last _)⟩
  dsimp only [F] at hwalk
  rwa [ite_eq_left hbI, intervalRank_at hb] at hwalk

include hG hV in
private theorem dist_child (P : Span E) (hP : 1 < width P)
    (hz : ¬(lo P < V.symm z ∧ V.symm z < hi P)) (i : Fin (kids P).length) :
    let Q := (kids P).get i
    let a := G.dist z (V (hi P))
    let b := G.dist z (V (lo P))
    let g := (kids P).length - 1 - i.val
    let d := i.val
    (G.dist z (V (hi Q)), G.dist z (V (lo Q))) =
      (min (a + g) (b + d + 1), min (b + d) (a + g + 1)) := by
  obtain ⟨f, hf, h0, hlast, hstep⟩ := kids_chain P hP
  have hh := dist_on_face G V hG hV z P hf h0 hlast rfl hstep hz i.succ
  have hl := dist_on_face G V hG hV z P hf h0 hlast rfl hstep hz i.castSucc
  simp only [Fin.val_succ, Fin.val_castSucc] at hh hl
  change G.dist z (V (f i.succ)) = _ at hh
  have heh := congrArg Prod.snd (hstep i)
  have hel := congrArg Prod.fst (hstep i)
  change hi ((kids P).get i) = f i.succ at heh
  change lo ((kids P).get i) = f i.castSucc at hel
  rw [← heh] at hh
  rw [← hel] at hl
  have hi := i.isLt
  dsimp only
  apply Prod.ext
  · dsimp only
    rw [hh]
    omega
  · dsimp only
    rw [hl]
    omega

end Distances

private def heightState (t : PlaneTree) (u : List ℕ) : ℕ × ExplorationPosition :=
  (explorationHeight t u,
    (explorationRun (fun i => (ancestralData t u i).1)
      (fun i => (ancestralData t u i).2) (u.length - 1)).2)

private theorem heightState_append (t : PlaneTree) {u : List ℕ} (hu : 0 < u.length) (j : ℕ) :
    let old := heightState t u
    let next := explorationStep old.2 j (t.degreeAt u - 1 - j)
    heightState t (u ++ [j]) = (old.1 + next.1, next.2) := by
  let v := u ++ [j]
  have hv : v.length = u.length + 1 := by simp [v]
  have hdata (i : ℕ) (hi : i + 1 < u.length) :
      ancestralData t v i = ancestralData t u i := by
    have hi' : i + 1 < v.length := by omega
    simp only [ancestralData, hi, hi', ite_true, v, List.getD,
      List.getElem?_append_left hi, List.take_append_of_le_length hi.le]
  let run (a : List ℕ) :=
    explorationRun (fun i => (ancestralData t a i).1) (fun i => (ancestralData t a i).2)
  have hrun (i : ℕ) (hi : i < u.length) : run v i = run u i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [run, explorationRun_succ]
      rw [show (run v i).2 = (run u i).2 from congrArg Prod.snd (ih (by omega)), hdata i hi]
  have hlast : ancestralData t v (u.length - 1) = (j, t.degreeAt u - 1 - j) := by
    have hidx : u.length - 1 + 1 = u.length := by omega
    simp [ancestralData, hidx, v, List.getD]
  have hnext : run v u.length =
      explorationStep (run u (u.length - 1)).2 j (t.degreeAt u - 1 - j) := by
    have h := hrun (u.length - 1) (by omega)
    have he := explorationRun_succ (fun i => (ancestralData t v i).1)
      (fun i => (ancestralData t v i).2) (u.length - 1)
    change run v (u.length - 1 + 1) =
      explorationStep (run v (u.length - 1)).2
        (ancestralData t v (u.length - 1)).1 (ancestralData t v (u.length - 1)).2 at he
    rw [h, hlast, show u.length - 1 + 1 = u.length by omega] at he
    exact he
  have hsum : (∑ i ∈ Finset.range u.length, (run v i).1) =
      ∑ i ∈ Finset.range (u.length - 1 + 1), (run u i).1 := by
    rw [show u.length - 1 + 1 = u.length by omega]
    exact Finset.sum_congr rfl fun i hi => congrArg Prod.fst (hrun i (Finset.mem_range.mp hi))
  have hlen : v.length - 1 = u.length := by omega
  change (explorationHeight t v, (run v (v.length - 1)).2) = _
  simp only [heightState]
  rw [hlen, explorationHeight_of_length_pos t (show 0 < v.length by omega),
    explorationHeight_of_length_pos t hu, hlen]
  change ((∑ i ∈ Finset.range (u.length + 1), (run v i).1), (run v u.length).2) =
    ((∑ i ∈ Finset.range (u.length - 1 + 1), (run u i).1) +
      (explorationStep (run u (u.length - 1)).2 j (t.degreeAt u - 1 - j)).1,
      (explorationStep (run u (u.length - 1)).2 j (t.degreeAt u - 1 - j)).2)
  rw [Finset.sum_range_succ, hsum, hnext]

open ExplorationPosition

private def endpointDistances (s : ℕ) : ExplorationPosition → ℕ × ℕ
  | L => (s, s + 1)
  | R => (s + 1, s)
  | U => (s, s)

private theorem endpointDistances_step (s : ℕ) (p : ExplorationPosition) (g d : ℕ) :
    let a := (endpointDistances s p).1
    let b := (endpointDistances s p).2
    let next := explorationStep p g d
    (min (a + g) (b + d + 1), min (b + d) (a + g + 1)) =
      endpointDistances (s + next.1) next.2 := by
  dsimp only
  cases p with
  | L =>
    rcases lt_trichotomy g (d + 1) with h | h | h
    · rw [explorationStep_L_of_lt h]
      simp only [endpointDistances]
      exact Prod.ext (by omega) (by omega)
    · rw [explorationStep_L_of_tie h]
      simp only [endpointDistances]
      exact Prod.ext (by omega) (by omega)
    · rw [explorationStep_L_of_gt h]
      simp only [endpointDistances]
      exact Prod.ext (by omega) (by omega)
  | R =>
    rcases lt_trichotomy d (g + 1) with h | h | h
    · rw [explorationStep_R_of_lt h]
      simp only [endpointDistances]
      exact Prod.ext (by omega) (by omega)
    · rw [explorationStep_R_of_tie h]
      simp only [endpointDistances]
      exact Prod.ext (by omega) (by omega)
    · rw [explorationStep_R_of_gt h]
      simp only [endpointDistances]
      exact Prod.ext (by omega) (by omega)
  | U =>
    rcases lt_trichotomy g d with h | h | h
    · rw [explorationStep_U_of_gt h]
      simp only [endpointDistances]
      exact Prod.ext (by omega) (by omega)
    · rw [explorationStep_U_of_tie h]
      simp only [endpointDistances]
      exact Prod.ext (by omega) (by omega)
    · rw [explorationStep_U_of_lt h]
      simp only [endpointDistances]
      exact Prod.ext (by omega) (by omega)

section Exploration

variable {E : PolygonDissection n} {G : SimpleGraph (Fin (n + 1))}
variable {V : Fin (n + 1) ≃ Fin (n + 1)} {t : PlaneTree}
variable (hn : 2 ≤ n) (hG : G.Connected)
variable (hV : ∀ a b, G.Adj (V a) (V b) ↔ IsEdge E s(cutVertex a, cutVertex b))
variable (e : t.Vertex ≃ Span E)
variable (he : e ⟨[], isVertex_nil t⟩ = top hn E)
variable (ha : ∀ u v, t.vertexGraph.Adj u v ↔ e v ∈ kids (e u) ∨ e u ∈ kids (e v))
variable (ho : SpanLabelOrdered e)

include hG hV he ha ho in
private theorem dist_endpoints (u : t.Vertex) :
    let v := (mirroredPlantVertex t (Sum.inr u)).1
    let z := V (Fin.last n)
    (G.dist z (V (hi (e u))), G.dist z (V (lo (e u)))) =
      endpointDistances (heightState (plantTree t.mirror).1 v).1
        (heightState (plantTree t.mirror).1 v).2 := by
  suffices H : ∀ (a : List ℕ) (hv : t.IsVertex a),
      (G.dist (V (Fin.last n)) (V (hi (e ⟨a, hv⟩))),
        G.dist (V (Fin.last n)) (V (lo (e ⟨a, hv⟩)))) =
        endpointDistances
          (heightState (plantTree t.mirror).1 (mirroredPlantVertex t (Sum.inr ⟨a, hv⟩)).1).1
          (heightState (plantTree t.mirror).1 (mirroredPlantVertex t (Sum.inr ⟨a, hv⟩)).1).2
    from H u.1 u.2
  intro a
  induction a using List.reverseRecOn with
  | nil =>
    intro hv
    let r : t.Vertex := ⟨[], hv⟩
    have hr : (mirroredPlantVertex t (Sum.inr r)).1 = [0] := by
      change 0 :: (reverseVertexEquiv PlaneTree.mirror mirror_node t r).1 = _
      rw [show r = ⟨[], isVertex_nil t⟩ from Subtype.ext rfl, reverseVertexEquiv_root]
    have hadj := (of_span_adj _ _ hV (top hn E)).symm
    change G.Adj (V (Fin.last n)) (V 0) at hadj
    change (_, _) = endpointDistances (heightState _ (mirroredPlantVertex t (Sum.inr r)).1).1
      (heightState _ (mirroredPlantVertex t (Sum.inr r)).1).2
    rw [he, hr]
    change (G.dist (V (Fin.last n)) (V (Fin.last n)), G.dist (V (Fin.last n)) (V 0)) = (0, 1)
    rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  | append_singleton a i ih =>
    intro hv
    let p : t.Vertex := ⟨a, hv.prefix⟩
    let u : t.Vertex := ⟨a ++ [i], hv⟩
    let T := (plantTree t.mirror).1
    let vp := (mirroredPlantVertex t (Sum.inr p)).1
    let vu := (mirroredPlantVertex t (Sum.inr u)).1
    obtain ⟨s, hs⟩ := p.2
    have hiIdx := (isVertex_append_singleton_iff hs i).mp hv
    obtain ⟨hdeg, hkids⟩ := spanLabel_child_indices hn e he ha ho p hs
    obtain ⟨hi', hget⟩ := List.getElem?_eq_some_iff.mp (hkids u i rfl)
    let j : Fin (kids (e p)).length := ⟨i, hi'⟩
    have hj : ((kids (e p)).get j) = e u := hget
    have hP : 1 < width (e p) := width_one_lt_of_mem_kids (hj ▸ List.get_mem _ j)
    have hz : ¬ (lo (e p) < V.symm (V (Fin.last n)) ∧ V.symm (V (Fin.last n)) < hi (e p)) := by
      rw [Equiv.symm_apply_apply]
      exact fun h => (not_lt_of_ge (Fin.le_last _)) h.2
    have hdist := dist_child G V hG hV (V (Fin.last n)) (e p) hP hz j
    dsimp only at hdist
    rw [hj] at hdist
    let st := heightState T vp
    have hp : (G.dist (V (Fin.last n)) (V (hi (e p))),
        G.dist (V (Fin.last n)) (V (lo (e p)))) = endpointDistances st.1 st.2 := ih p.2
    have hpL : G.dist (V (Fin.last n)) (V (hi (e p))) =
        (endpointDistances st.1 st.2).1 := congrArg Prod.fst hp
    have hpR : G.dist (V (Fin.last n)) (V (lo (e p))) =
        (endpointDistances st.1 st.2).2 := congrArg Prod.snd hp
    let g := s.rootDegree - 1 - i
    have hext : vu = vp ++ [g] := mirroredPlantVertex_child hs rfl
    have hpositive : 0 < vp.length := by
      change 0 < (0 :: (reverseVertexEquiv PlaneTree.mirror mirror_node t p).1).length
      simp
    have hst := heightState_append T hpositive g
    have hd : T.degreeAt vp - 1 - g = i := by
      rw [mirroredPlantVertex_degree hs]
      dsimp [g]
      omega
    change (G.dist (V (Fin.last n)) (V (hi (e u))), G.dist (V (Fin.last n)) (V (lo (e u)))) =
      endpointDistances (heightState T vu).1 (heightState T vu).2
    have hleft : (kids (e p)).length - 1 - j.val = g := by
      change (kids (e p)).length - 1 - i = s.rootDegree - 1 - i
      rw [← hdeg]
    rw [hext, hst, hd, hdist, hpL, hpR, hleft]
    exact endpointDistances_step st.1 st.2 g i

include hG hV he ha ho in
/-- The distance to the lower coordinate endpoint of the ancestral cut lies between the
exploration height `H` and `H + 1`. -/
public theorem explorationHeight_le_dist_lo (u : t.Vertex) :
    let H := explorationHeight (plantTree t.mirror).1 (mirroredPlantVertex t (Sum.inr u)).1
    let d := G.dist (V (Fin.last n)) (V (lo (e u)))
    H ≤ d ∧ d ≤ H + 1 := by
  let v := (mirroredPlantVertex t (Sum.inr u)).1
  let T := (plantTree t.mirror).1
  have h := congrArg Prod.snd (dist_endpoints hn hG hV e he ha ho u)
  change G.dist (V (Fin.last n)) (V (lo (e u))) =
    (endpointDistances (explorationHeight T v) (heightState T v).2).2 at h
  change explorationHeight T v ≤ G.dist (V (Fin.last n)) (V (lo (e u))) ∧
    G.dist (V (Fin.last n)) (V (lo (e u))) ≤ explorationHeight T v + 1
  rw [h]
  cases (heightState T v).2 <;> simp [endpointDistances]

end Exploration

end BGW.Combinatorics.Dissection.Internal
