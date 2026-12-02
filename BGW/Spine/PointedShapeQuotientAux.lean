/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.PointedShapeAux
public import Mathlib.Topology.Maps.Basic

/-!
# Re-planted representatives and the pointed quotient map

A rooted graph isomorphism between two depth-`k` truncations is realized by re-planting the
source tree: below depth `k` the target ball is copied, and the subtree hanging at each depth-`k`
vertex is moved along the isomorphism. This gives a raw representative with a prescribed finite
ball. Consequently a raw neighbourhood, saturated under rooted marked isomorphism, contains every
raw tree whose finite ball is close to that of its centre, which makes the projection to pointed
shapes a quotient map.
-/

public section

noncomputable section

open Filter Topology
open BGW BGW.LocallyFinite

namespace BGW.Spine

/-- Presence of a one-step extension of an address. -/
private theorem present_append_singleton_iff (T : Tree) (v : Address) (j : ℕ) :
    Present T (v ++ [j]) ↔ Present T v ∧ 1 ≤ j ∧ j ≤ T.val v := by
  induction v generalizing T with
  | nil => simp [present_cons, degree]
  | cons i v ih =>
    simp only [List.cons_append, present_cons, ih (child T i), child_offspring]
    tauto

/-- Presence is closed under prefixes. -/
private theorem present_of_present_append {T : Tree} {u v : Address}
    (h : Present T (u ++ v)) : Present T u := by
  induction u generalizing T with
  | nil => exact present_nil T
  | cons j u ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- Presence passes to every initial segment. -/
private theorem present_take {T : Tree} {u : Address} (h : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  rw [← List.take_append_drop k u] at h
  exact present_of_present_append h

/-- A rooted graph isomorphism of finite plane trees. -/
private def RootedIso {t s : PlaneTree} (h : t.Vertex ≃ s.Vertex) : Prop :=
  h ⟨[], PlaneTree.isVertex_nil t⟩ = ⟨[], PlaneTree.isVertex_nil s⟩ ∧
    ∀ u v, t.vertexGraph.Adj u v ↔ s.vertexGraph.Adj (h u) (h v)

private theorem RootedIso.symm {t s : PlaneTree} {h : t.Vertex ≃ s.Vertex}
    (hh : RootedIso h) : RootedIso h.symm := by
  refine ⟨h.symm_apply_eq.mpr hh.1.symm, fun u v => ?_⟩
  simpa only [h.apply_symm_apply] using (hh.2 (h.symm u) (h.symm v)).symm

private theorem RootedIso.trans {t s r : PlaneTree} {h : t.Vertex ≃ s.Vertex}
    {h' : s.Vertex ≃ r.Vertex} (hh : RootedIso h) (hh' : RootedIso h') :
    RootedIso (h.trans h') := by
  refine ⟨?_, fun u v => (hh.2 u v).trans (hh'.2 (h u) (h v))⟩
  change h' (h _) = _
  rw [hh.1, hh'.1]

variable {X Y : Tree} {k : ℕ}

/-- Move an address of depth at most `k` along a truncation isomorphism; other addresses are
left unchanged. -/
private def replantHead (h : (truncate k X).Vertex ≃ (truncate k Y).Vertex) (w : Address) :
    Address :=
  open scoped Classical in
  if hw : (truncate k X).IsVertex (w.map Nat.pred) then
    PlaneTree.positiveAddress (h ⟨w.map Nat.pred, hw⟩).1
  else w

/-- Move the depth-`k` prefix of an address along a truncation isomorphism, keeping its suffix. -/
private def replantMap (h : (truncate k X).Vertex ≃ (truncate k Y).Vertex) (u : Address) :
    Address :=
  replantHead h (u.take k) ++ u.drop k

private theorem replantHead_of_isVertex (h : (truncate k X).Vertex ≃ (truncate k Y).Vertex)
    {w : Address} (hw : (truncate k X).IsVertex (w.map Nat.pred)) :
    replantHead h w = PlaneTree.positiveAddress (h ⟨w.map Nat.pred, hw⟩).1 :=
  dite_eq_left hw

private theorem length_replantHead {h : (truncate k X).Vertex ≃ (truncate k Y).Vertex}
    (hh : RootedIso h) (w : Address) : (replantHead h w).length = w.length := by
  unfold replantHead
  split_ifs with hw
  · have hl := pointed_planeIso_length h hh.1 hh.2 ⟨w.map Nat.pred, hw⟩
    simp only [PlaneTree.positiveAddress, List.length_map] at hl ⊢
    exact hl
  · rfl

private theorem length_replantMap {h : (truncate k X).Vertex ≃ (truncate k Y).Vertex}
    (hh : RootedIso h) (u : Address) : (replantMap h u).length = u.length := by
  rw [replantMap, List.length_append, length_replantHead hh, ← List.length_append,
    List.take_append_drop]

private theorem take_drop_append_of_length {a u : Address}
    (ha : a.length = (u.take k).length) :
    (a ++ u.drop k).take k = a ∧ (a ++ u.drop k).drop k = u.drop k := by
  rw [List.length_take] at ha
  by_cases hk : k ≤ u.length
  · have hak : a.length = k := by omega
    rw [List.take_append_of_le_length hak.ge, List.drop_append_of_le_length hak.ge,
      List.take_of_length_le hak.le, List.drop_of_length_le hak.le, List.nil_append]
    exact ⟨rfl, rfl⟩
  · have hdrop : u.drop k = [] := List.drop_of_length_le (by omega)
    rw [hdrop, List.append_nil, List.take_of_length_le (by omega),
      List.drop_of_length_le (by omega)]
    exact ⟨rfl, rfl⟩

private theorem take_replantMap {h : (truncate k X).Vertex ≃ (truncate k Y).Vertex}
    (hh : RootedIso h) (u : Address) :
    (replantMap h u).take k = replantHead h (u.take k) :=
  (take_drop_append_of_length (by rw [length_replantHead hh])).1

private theorem drop_replantMap {h : (truncate k X).Vertex ≃ (truncate k Y).Vertex}
    (hh : RootedIso h) (u : Address) : (replantMap h u).drop k = u.drop k :=
  (take_drop_append_of_length (by rw [length_replantHead hh])).2

/-- A present address of depth at most `k` is a vertex of the depth-`k` truncation. -/
private theorem isVertex_map_pred {w : Address} (hw : Present X w) (hk : w.length ≤ k) :
    (truncate k X).IsVertex (w.map Nat.pred) :=
  (pointed_isVertex_truncate_iff X k _).mpr
    ⟨by rw [pointed_positiveAddress_map_pred_of_present hw]; exact hw, by simpa using hk⟩

private theorem present_replantHead (h : (truncate k X).Vertex ≃ (truncate k Y).Vertex)
    {w : Address} (hw : Present X w) (hk : w.length ≤ k) :
    Present Y (replantHead h w) := by
  rw [replantHead_of_isVertex h (isVertex_map_pred hw hk)]
  exact ((pointed_isVertex_truncate_iff Y k _).mp (h _).2).1

private theorem map_pred_positiveAddress (c : List ℕ) :
    (PlaneTree.positiveAddress c).map Nat.pred = c := by
  simp [PlaneTree.positiveAddress, List.map_map, Function.comp_def]

private theorem replantHead_symm (h : (truncate k X).Vertex ≃ (truncate k Y).Vertex)
    {w : Address} (hw : Present X w) (hk : w.length ≤ k) :
    replantHead h.symm (replantHead h w) = w := by
  have hv := isVertex_map_pred hw hk
  let a : (truncate k X).Vertex := ⟨_, hv⟩
  rw [replantHead_of_isVertex h hv]
  change replantHead h.symm (PlaneTree.positiveAddress (h a).1) = w
  have hv' : (truncate k Y).IsVertex
      ((PlaneTree.positiveAddress (h a).1).map Nat.pred) := by
    rw [map_pred_positiveAddress]
    exact (h a).2
  rw [replantHead_of_isVertex h.symm hv']
  have he : (⟨(PlaneTree.positiveAddress (h a).1).map Nat.pred, hv'⟩ :
      (truncate k Y).Vertex) = h a := Subtype.ext (map_pred_positiveAddress _)
  have hsymm : h.symm (h a) = a := h.symm_apply_apply a
  rw [he, hsymm]
  exact pointed_positiveAddress_map_pred_of_present hw

private theorem replantMap_symm {h : (truncate k X).Vertex ≃ (truncate k Y).Vertex}
    (hh : RootedIso h) {u : Address} (hu : Present X (u.take k)) :
    replantMap h.symm (replantMap h u) = u := by
  rw [replantMap, take_replantMap hh, drop_replantMap hh,
    replantHead_symm h hu (List.length_take_le _ _), List.take_append_drop]

private theorem present_take_replantMap {h : (truncate k X).Vertex ≃ (truncate k Y).Vertex}
    (hh : RootedIso h) {u : Address} (hu : Present X (u.take k)) :
    Present Y ((replantMap h u).take k) := by
  rw [take_replantMap hh]
  exact present_replantHead h hu (List.length_take_le _ _)

private theorem replantMap_append_of_le (h : (truncate k X).Vertex ≃ (truncate k Y).Vertex)
    {v : Address} (hv : k ≤ v.length) (j : ℕ) :
    replantMap h (v ++ [j]) = replantMap h v ++ [j] := by
  rw [replantMap, replantMap, List.take_append_of_le_length hv,
    List.drop_append_of_le_length hv, List.append_assoc]

/-- Inside the finite ball, a child is sent to a child of the image of its parent. -/
private theorem replantHead_append {h : (truncate k X).Vertex ≃ (truncate k Y).Vertex}
    (hh : RootedIso h) {v : Address} {j : ℕ} (hv : Present X (v ++ [j]))
    (hk : (v ++ [j]).length ≤ k) :
    ∃ j', replantHead h (v ++ [j]) = replantHead h v ++ [j'] := by
  have ha := isVertex_map_pred hv hk
  have hb := isVertex_map_pred (k := k) (present_of_present_append hv)
    (by simp only [List.length_append, List.length_singleton] at hk; omega)
  let a : (truncate k X).Vertex := ⟨_, ha⟩
  let b : (truncate k X).Vertex := ⟨_, hb⟩
  have hab : (truncate k X).vertexGraph.Adj a b := by
    rw [pointed_vertexGraph_adj_iff]
    exact Or.inl (pointed_ne_dropLast_eq_iff.mpr ⟨Nat.pred j, by simp [a, b]⟩)
  have hab' := (hh.2 a b).mp hab
  rw [pointed_vertexGraph_adj_iff] at hab'
  have hla := pointed_planeIso_length h hh.1 hh.2 a
  have hlb := pointed_planeIso_length h hh.1 hh.2 b
  rw [replantHead_of_isVertex h ha, replantHead_of_isVertex h hb]
  rcases hab' with hab' | hba
  · obtain ⟨i, hi⟩ := pointed_ne_dropLast_eq_iff.mp hab'
    refine ⟨i + 1, ?_⟩
    change PlaneTree.positiveAddress (h a).1 = PlaneTree.positiveAddress (h b).1 ++ [i + 1]
    rw [hi]
    simp [PlaneTree.positiveAddress]
  · exfalso
    have hlen := congrArg List.length hba.2
    have hpos := List.length_pos_iff.mpr hba.1
    simp only [List.length_dropLast, a, b, List.length_map, List.length_append,
      List.length_singleton] at hla hlb hlen hpos
    omega

/-- A one-step extension is sent to a one-step extension. -/
private theorem replantMap_append {h : (truncate k X).Vertex ≃ (truncate k Y).Vertex}
    (hh : RootedIso h) {v : Address} {j : ℕ} (hv : Present X ((v ++ [j]).take k)) :
    ∃ j', replantMap h (v ++ [j]) = replantMap h v ++ [j'] := by
  by_cases hk : k ≤ v.length
  · exact ⟨j, replantMap_append_of_le h hk j⟩
  · have hk' : (v ++ [j]).length ≤ k := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [List.take_of_length_le hk'] at hv
    obtain ⟨j', hj'⟩ := replantHead_append hh hv hk'
    refine ⟨j', ?_⟩
    rw [replantMap, replantMap, List.take_of_length_le hk', List.drop_of_length_le hk',
      List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil,
      List.append_nil, hj']

/-- The source tree `A` re-planted along `g`: its depth-`k` ball is that of `B`, and each
subtree hanging at depth `k` is copied from the corresponding vertex of `A`. -/
private def replantTree (A B : Tree) (k : ℕ)
    (g : (truncate k A).Vertex ≃ (truncate k B).Vertex) : Tree :=
  ⟨fun v => open scoped Classical in
    if v.length < k then B.val v
    else if Present B (v.take k) then A.val (replantMap g.symm v) else 0, by
    classical
    intro v j hj
    dsimp only at hj ⊢
    by_cases h1 : (v ++ [j]).length < k
    · have h0 : v.length < k := by
        simp only [List.length_append, List.length_singleton] at h1
        omega
      rw [ite_eq_left h0] at hj
      rw [ite_eq_left h1]
      exact B.property v j hj
    · rw [ite_eq_right h1]
      by_cases h0 : v.length < k
      · rw [ite_eq_left h0] at hj
        have hlen : (v ++ [j]).length ≤ k := by
          simp only [List.length_append, List.length_singleton] at h1 ⊢
          omega
        rw [List.take_of_length_le hlen, ite_eq_right]
        intro hp
        exact hj ((present_append_singleton_iff B v j).mp hp).2
      · have hk : k ≤ v.length := by omega
        rw [ite_eq_right h0] at hj
        rw [List.take_append_of_le_length hk, replantMap_append_of_le _ hk]
        split_ifs at hj ⊢ with hp
        · exact A.property _ j hj
        · rfl⟩

private theorem replantTree_val_of_lt (A B : Tree)
    (g : (truncate k A).Vertex ≃ (truncate k B).Vertex)
    {v : Address} (hv : v.length < k) : (replantTree A B k g).val v = B.val v :=
  ite_eq_left hv

private theorem replantTree_val_of_le (A B : Tree)
    (g : (truncate k A).Vertex ≃ (truncate k B).Vertex)
    {v : Address} (hv : k ≤ v.length) :
    (replantTree A B k g).val v =
      open scoped Classical in
      if Present B (v.take k) then A.val (replantMap g.symm v) else 0 :=
  ite_eq_right (by omega)

private theorem present_replantTree_iff (A B : Tree)
    (g : (truncate k A).Vertex ≃ (truncate k B).Vertex) (v : Address) :
    Present (replantTree A B k g) v ↔
      Present B (v.take k) ∧ Present A (replantMap g.symm v) := by
  classical
  have hshort : ∀ w : Address, w.length ≤ k → Present B w →
      Present A (replantMap g.symm w) := by
    intro w hw hp
    rw [replantMap, List.take_of_length_le hw, List.drop_of_length_le hw, List.append_nil]
    exact present_replantHead g.symm hp hw
  induction v using List.reverseRecOn with
  | nil =>
    simp only [present_nil, List.take_nil, true_and, true_iff]
    exact hshort [] (Nat.zero_le k) (present_nil B)
  | append_singleton v j ih =>
    have ih' : Present (replantTree A B k g) v ↔
        Present B (v.take k) ∧ Present A (replantMap g.symm v) := ih
    rw [present_append_singleton_iff, ih']
    by_cases hk : k ≤ v.length
    · rw [List.take_append_of_le_length hk, replantMap_append_of_le _ hk,
        present_append_singleton_iff, replantTree_val_of_le A B g hk]
      constructor
      · rintro ⟨⟨hB, hA⟩, h1, h2⟩
        exact ⟨hB, hA, h1, by rwa [ite_eq_left hB] at h2⟩
      · rintro ⟨hB, hA, h1, h2⟩
        exact ⟨⟨hB, hA⟩, h1, by rwa [ite_eq_left hB]⟩
    · have hlen : (v ++ [j]).length ≤ k := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [replantTree_val_of_lt A B g (by omega), List.take_of_length_le hlen,
        List.take_of_length_le (by omega : v.length ≤ k)]
      constructor
      · rintro ⟨⟨hB, -⟩, h1, h2⟩
        have hp := (present_append_singleton_iff B v j).mpr ⟨hB, h1, h2⟩
        exact ⟨hp, hshort _ hlen hp⟩
      · rintro ⟨hp, -⟩
        obtain ⟨hB, h1, h2⟩ := (present_append_singleton_iff B v j).mp hp
        exact ⟨⟨hB, hshort _ (by omega) hB⟩, h1, h2⟩

/-- Re-planting: a rooted isomorphism of depth-`k` truncations is realized by a raw tree whose
offspring below depth `k` are those of `B`, together with a rooted graph isomorphism onto `A`
that extends the inverse truncation isomorphism. -/
private theorem exists_replant (A B : Tree) (k : ℕ)
    (g : (truncate k A).Vertex ≃ (truncate k B).Vertex) (hg : RootedIso g) :
    ∃ (T : Tree) (e : {u : Address // Present T u} ≃ {u : Address // Present A u}),
      (∀ v : Address, v.length < k → T.val v = B.val v) ∧
      (e ⟨[], present_nil T⟩ = ⟨[], present_nil A⟩ ∧
        ∀ u v, PointedParentAdjacent T u.1 v.1 ↔ PointedParentAdjacent A (e u).1 (e v).1) ∧
      ∀ (v : Address) (hv : Present T v), v.length ≤ k →
        ∃ hw : (truncate k B).IsVertex (v.map Nat.pred),
          (e ⟨v, hv⟩).1 = PlaneTree.positiveAddress (g.symm ⟨v.map Nat.pred, hw⟩).1 := by
  have hP := present_replantTree_iff A B g
  let T := replantTree A B k g
  let e : {u : Address // Present T u} ≃ {u : Address // Present A u} := {
    toFun := fun v => ⟨replantMap g.symm v.1, ((hP v.1).mp v.2).2⟩
    invFun := fun u => ⟨replantMap g u.1, (hP _).mpr
      ⟨present_take_replantMap hg (present_take u.2 k), by
        rw [replantMap_symm hg (present_take u.2 k)]
        exact u.2⟩⟩
    left_inv := fun v => Subtype.ext (replantMap_symm hg.symm ((hP v.1).mp v.2).1)
    right_inv := fun u => Subtype.ext (replantMap_symm hg (present_take u.2 k)) }
  have key : ∀ a b : Address, Present T a → Present T b →
      ((a ≠ [] ∧ a.dropLast = b) ↔
        (replantMap g.symm a ≠ [] ∧ (replantMap g.symm a).dropLast = replantMap g.symm b)) := by
    intro a b ha hb
    rw [pointed_ne_dropLast_eq_iff, pointed_ne_dropLast_eq_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact replantMap_append hg.symm ((hP _).mp ha).1
    · rintro ⟨j, hj⟩
      have hA : Present A (replantMap g.symm a) := ((hP a).mp ha).2
      rw [hj] at hA
      obtain ⟨j', hj'⟩ := replantMap_append hg (present_take hA k)
      refine ⟨j', ?_⟩
      calc
        a = replantMap g (replantMap g.symm a) :=
          (replantMap_symm hg.symm ((hP a).mp ha).1).symm
        _ = replantMap g (replantMap g.symm b ++ [j]) := by rw [hj]
        _ = replantMap g (replantMap g.symm b) ++ [j'] := hj'
        _ = b ++ [j'] := by
          have hb' : replantMap g (replantMap g.symm b) = b :=
            replantMap_symm hg.symm ((hP b).mp hb).1
          rw [hb']
  refine ⟨T, e, fun v hv => replantTree_val_of_lt A B g hv, ⟨?_, ?_⟩, ?_⟩
  · apply Subtype.ext
    change replantMap g.symm [] = []
    exact List.eq_nil_of_length_eq_zero (by rw [length_replantMap hg.symm]; rfl)
  · intro u v
    constructor
    · rintro ⟨-, -, h⟩
      refine ⟨(e u).2, (e v).2, ?_⟩
      rcases h with h | h
      · exact Or.inl ((key _ _ u.2 v.2).mp h)
      · exact Or.inr ((key _ _ v.2 u.2).mp h)
    · rintro ⟨-, -, h⟩
      refine ⟨u.2, v.2, ?_⟩
      rcases h with h | h
      · exact Or.inl ((key _ _ u.2 v.2).mpr h)
      · exact Or.inr ((key _ _ v.2 u.2).mpr h)
  · intro v hv hk
    have hB : Present B v := by
      have := ((hP v).mp hv).1
      rwa [List.take_of_length_le hk] at this
    refine ⟨isVertex_map_pred hB hk, ?_⟩
    change replantMap g.symm v = _
    rw [replantMap, List.take_of_length_le hk, List.drop_of_length_le hk, List.append_nil,
      replantHead_of_isVertex]

/-- Every non-root vertex of a finite plane tree has a non-root DFS index. -/
private theorem exists_nonRootDfsAddress_eq {t : PlaneTree} {u : List ℕ} (hu : t.IsVertex u)
    (hne : u ≠ []) : ∃ i, nonRootDfsAddress t i = u := by
  have hmem := (PlaneTree.mem_vertices_iff t u).mpr hu
  have htail : u ∈ t.vertices.tail := by
    cases t with
    | node ts =>
      rw [PlaneTree.vertices_node] at hmem ⊢
      exact (List.mem_cons.mp hmem).resolve_left hne
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp htail
  exact ⟨Fin.cast (by simp) n, by simpa [nonRootDfsAddress] using hn⟩

/-- Rooted matching of finite normalized representatives, with a relation between matched
genuine labels. -/
private def RepRel (R : ℝ → ℝ → Prop) (y z : Σ t : PlaneTree, (Fin (t.size - 1) → ℝ)) :
    Prop :=
  ∃ f : y.1.Vertex ≃ z.1.Vertex,
    (f ⟨[], PlaneTree.isVertex_nil y.1⟩ = ⟨[], PlaneTree.isVertex_nil z.1⟩ ∧
      ∀ u v, y.1.vertexGraph.Adj u v ↔ z.1.vertexGraph.Adj (f u) (f v)) ∧
    ∀ i, ∃ j, (f ⟨nonRootDfsAddress y.1 i, (PlaneTree.mem_vertices_iff _ _).mp
        (List.mem_of_mem_tail (nonRootDfsAddress_mem y.1 i))⟩).1 = nonRootDfsAddress z.1 j ∧
      R (y.2 i) (z.2 j)

/-- Rooted marked graph isomorphism of raw locally finite marked trees. -/
private def RawIso (x x' : EdgeMarkedTree ℝ) : Prop :=
  ∃ f : {u : Address // Present x.1 u} ≃ {u : Address // Present x'.1 u},
    (f ⟨[], present_nil x.1⟩ = ⟨[], present_nil x'.1⟩ ∧
      ∀ u v, PointedParentAdjacent x.1 u.1 v.1 ↔ PointedParentAdjacent x'.1 (f u).1 (f v).1) ∧
    ∀ (u : Address) (hu : Present x.1 u), u ≠ [] → x.2 u = x'.2 (f ⟨u, hu⟩).1

/-- A raw neighbourhood of `x` contains a re-planted copy of every raw tree whose depth-`k`
ball matches the ball of `x` up to label errors below `ε`. -/
private theorem exists_rep_mem_nhds (x : EdgeMarkedTree ℝ) {N : Set (EdgeMarkedTree ℝ)}
    (hN : N ∈ 𝓝 x) :
    ∃ k : ℕ, ∃ ε > 0, ∀ (x' : EdgeMarkedTree ℝ) (y : Σ t : PlaneTree, (Fin (t.size - 1) → ℝ)),
      RepRel Eq y ⟨truncate k x'.1, edgeMarkVector (truncate k x'.1) x'.2⟩ →
      RepRel (fun a b => dist a b < ε) y
        ⟨truncate k x.1, edgeMarkVector (truncate k x.1) x.2⟩ →
      ∃ x'' ∈ N, RawIso x'' x' := by
  classical
  rcases x with ⟨T₀, ℓ₀⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨U, hU, hUA⟩ := (mem_nhds_induced Subtype.val T₀ A).mp hA
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hIt⟩ := hU
  have hTree : ∀ S : Tree, (∀ u ∈ I, S.val u = T₀.val u) → S ∈ A := by
    intro S hS
    apply hUA
    apply hIt
    intro u hu
    change S.val u ∈ t u
    rw [hS u hu]
    exact mem_of_mem_nhds (ht u)
  rw [nhds_pi, Filter.mem_pi'] at hB
  obtain ⟨I', t', ht', hIt'⟩ := hB
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ I', Metric.ball (ℓ₀ u) δ ⊆ t' u := by
    rw [Filter.eventually_all_finset]
    intro u _
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ht' u)
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr)] with δ hδ
    exact (Metric.ball_subset_ball hδ.le).trans hball
  obtain ⟨δ, hδ, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hMarks : ∀ ℓ : EdgeMarks ℝ, (∀ u ∈ I', dist (ℓ u) (ℓ₀ u) < δ) → ℓ ∈ B := by
    intro ℓ hℓ
    apply hIt'
    intro u hu
    exact hδ u hu (Metric.mem_ball.mpr (hℓ u hu))
  let k := (I ∪ I').sup List.length + 1
  have hlen : ∀ u ∈ I ∪ I', u.length < k := fun u hu => Nat.lt_succ_of_le (Finset.le_sup hu)
  refine ⟨k, δ, hδpos, ?_⟩
  intro x' y hiso hclose
  obtain ⟨f₁, hf₁, hm₁⟩ := hiso
  obtain ⟨f₂, hf₂, hm₂⟩ := hclose
  have hg : RootedIso (f₁.symm.trans f₂) := (RootedIso.symm hf₁).trans hf₂
  obtain ⟨T, e, hval, ⟨hroot, hadj⟩, hmark⟩ := exists_replant x'.1 T₀ k _ hg
  let ℓ : EdgeMarks ℝ := fun v =>
    if h : Present T v ∧ v ≠ [] then x'.2 (e ⟨v, h.1⟩).1 else ℓ₀ v
  refine ⟨(T, ℓ), hAB ⟨hTree T fun u hu => hval u (hlen u (Finset.mem_union_left _ hu)),
    hMarks ℓ ?_⟩, e, ⟨hroot, hadj⟩, fun u hu hne => ?_⟩
  · intro u hu
    by_cases hp : Present T u ∧ u ≠ []
    · have hk : u.length ≤ k := (hlen u (Finset.mem_union_right _ hu)).le
      obtain ⟨hw, he⟩ := hmark u hp.1 hk
      have hpos := pointed_positiveAddress_map_pred_of_present hp.1
      let w : (truncate k T₀).Vertex := ⟨u.map Nat.pred, hw⟩
      let a := f₂.symm w
      have hwne : w ≠ ⟨[], PlaneTree.isVertex_nil _⟩ := by
        intro hw0
        apply hp.2
        have h0 := congrArg Subtype.val hw0
        simpa [w] using h0
      have hane : a.1 ≠ [] := by
        intro ha0
        apply hwne
        have ha : a = ⟨[], PlaneTree.isVertex_nil _⟩ := Subtype.ext ha0
        rw [← f₂.apply_symm_apply w]
        change f₂ a = _
        rw [ha, hf₂.1]
      obtain ⟨i, hi⟩ := exists_nonRootDfsAddress_eq a.2 hane
      have hai : (⟨nonRootDfsAddress y.1 i, (PlaneTree.mem_vertices_iff _ _).mp
          (List.mem_of_mem_tail (nonRootDfsAddress_mem y.1 i))⟩ : y.1.Vertex) = a :=
        Subtype.ext hi
      obtain ⟨j, hj, hd⟩ := hm₂ i
      obtain ⟨j', hj', hy⟩ := hm₁ i
      rw [hai] at hj hj'
      have hf₂a : (f₂ a).1 = u.map Nat.pred := by
        change (f₂ (f₂.symm w)).1 = _
        rw [f₂.apply_symm_apply]
      have hℓ : ℓ u = y.2 i := by
        simp only [ℓ, dite_eq_left hp, he]
        rw [hy]
        change x'.2 _ = x'.2 (PlaneTree.positiveAddress (nonRootDfsAddress _ j'))
        rw [← hj']
        rfl
      have hℓ₀ : edgeMarkVector (truncate k T₀) ℓ₀ j = ℓ₀ u := by
        change ℓ₀ (PlaneTree.positiveAddress (nonRootDfsAddress _ j)) = ℓ₀ u
        rw [← hj, hf₂a, hpos]
      rw [hℓ, ← hℓ₀]
      exact hd
    · simp only [ℓ, dite_eq_right hp, dist_self]
      exact hδpos
  · simp only [ℓ, dite_eq_left (⟨hu, hne⟩ : Present T u ∧ u ≠ [])]

/-- A projection from raw locally finite marked trees is a quotient map for the initial
topology of its finite-ball maps, provided that equal images are exactly rooted marked
isomorphisms, the finite balls are computed by truncation, equal finite balls are exactly
rooted matchings with equal labels, and finite-ball neighbourhoods contain all close rooted
matchings. -/
theorem pointed_isQuotientMap_of_truncate {Q Z : Type*} [tZ : TopologicalSpace Z]
    [tQ : TopologicalSpace Q] (π : EdgeMarkedTree ℝ → Q) (τ : ℕ → Q → Z)
    (mk : (Σ t : PlaneTree, (Fin (t.size - 1) → ℝ)) → Z)
    (htop : tQ = ⨅ k, TopologicalSpace.induced (τ k) tZ)
    (hsurj : Function.Surjective π) (hcont : Continuous π)
    (hπ : ∀ x x', π x = π x' ↔
      ∃ f : {u : Address // Present x.1 u} ≃ {u : Address // Present x'.1 u},
        (f ⟨[], present_nil x.1⟩ = ⟨[], present_nil x'.1⟩ ∧
          ∀ u v, PointedParentAdjacent x.1 u.1 v.1 ↔
            PointedParentAdjacent x'.1 (f u).1 (f v).1) ∧
        ∀ (u : Address) (hu : Present x.1 u), u ≠ [] → x.2 u = x'.2 (f ⟨u, hu⟩).1)
    (hτ : ∀ k x, τ k (π x) = mk ⟨truncate k x.1, edgeMarkVector (truncate k x.1) x.2⟩)
    (hmk : ∀ y z, mk y = mk z ↔
      ∃ f : y.1.Vertex ≃ z.1.Vertex,
        (f ⟨[], PlaneTree.isVertex_nil y.1⟩ = ⟨[], PlaneTree.isVertex_nil z.1⟩ ∧
          ∀ u v, y.1.vertexGraph.Adj u v ↔ z.1.vertexGraph.Adj (f u) (f v)) ∧
        ∀ i, ∃ j, (f ⟨nonRootDfsAddress y.1 i, (PlaneTree.mem_vertices_iff _ _).mp
            (List.mem_of_mem_tail (nonRootDfsAddress_mem y.1 i))⟩).1 =
              nonRootDfsAddress z.1 j ∧ y.2 i = z.2 j)
    (hball : ∀ ε > 0, ∀ y, mk '' {z |
      ∃ f : z.1.Vertex ≃ y.1.Vertex,
        (f ⟨[], PlaneTree.isVertex_nil z.1⟩ = ⟨[], PlaneTree.isVertex_nil y.1⟩ ∧
          ∀ u v, z.1.vertexGraph.Adj u v ↔ y.1.vertexGraph.Adj (f u) (f v)) ∧
        ∀ i, ∃ j, (f ⟨nonRootDfsAddress z.1 i, (PlaneTree.mem_vertices_iff _ _).mp
            (List.mem_of_mem_tail (nonRootDfsAddress_mem z.1 i))⟩).1 =
              nonRootDfsAddress y.1 j ∧ dist (z.2 i) (y.2 j) < ε} ∈ 𝓝 (mk y)) :
    IsQuotientMap π := by
  refine ⟨isCoinducing_iff.mpr fun U => ⟨fun hU => ?_, fun hU => hU.preimage hcont⟩, hsurj⟩
  refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
  obtain ⟨x, rfl⟩ := hsurj q
  obtain ⟨k, ε, hε, hcore⟩ := exists_rep_mem_nhds x (hU.mem_nhds hq)
  rw [htop, nhds_iInf]
  refine mem_iInf_of_mem k ?_
  rw [nhds_induced, hτ]
  refine ⟨_, hball ε hε _, fun q' hq' => ?_⟩
  obtain ⟨x', rfl⟩ := hsurj q'
  rw [Set.mem_preimage, hτ] at hq'
  obtain ⟨z, hz, hzeq⟩ := hq'
  obtain ⟨x'', hx'', hiso⟩ := hcore x' z ((hmk _ _).mp hzeq) hz
  rw [Set.mem_preimage, (hπ x'' x').mpr hiso] at hx''
  exact hx''

end BGW.Spine

end
