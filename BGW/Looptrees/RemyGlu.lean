/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.MarchalChainGraft
public import BGW.Graph.Distance
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.NormNum

/-!
Rémy's gluing of leaf-labelled trees. For a tree with leaves `A_0, …, A_n`
and no degree-two vertex, `Glu` identifies each leaf `A_i`, `1 ≤ i ≤ n`, with the vertex
`p_i` of `Span(A_0, …, A_{i-1})` closest to it, where `p_1 = A_0`. The glued classes are
stars, one per vertex other than `A_1, …, A_n`. Every tree edge remains an edge of the
glued multigraph, possibly a loop or one of several parallel edges; the observed graph is
its simplification with its graph metric, and its isomorphism class descends to Marchal
states.
-/

@[expose] public section

namespace BGW.Looptrees

/-- A simple graph on an initial segment `Fin card` of the natural numbers. -/
structure FinSimpleGraph where
  /-- The number of vertices. -/
  card : ℕ
  /-- The graph on `Fin card`. -/
  graph : SimpleGraph (Fin card)

/-- Graph isomorphism of simple graphs on initial segments. -/
instance FinSimpleGraph.isoSetoid : Setoid FinSimpleGraph where
  r A B := Nonempty (A.graph ≃g B.graph)
  iseqv :=
    ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Isomorphism classes of finite simple graphs. -/
def GraphIsoClass : Type := Quotient FinSimpleGraph.isoSetoid

/-- The isomorphism class of a simple graph on a finite vertex type. -/
noncomputable def graphIsoClass {V : Type*} [Finite V] (G : SimpleGraph V) : GraphIsoClass :=
  Quotient.mk _ ⟨Nat.card V, G.map (Finite.equivFin V)⟩

/-- Two finite simple graphs have the same class exactly when they are isomorphic. -/
theorem graphIsoClass_eq_iff {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) : graphIsoClass G = graphIsoClass H ↔ Nonempty (G ≃g H) := by
  constructor
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    exact ⟨(SimpleGraph.Iso.map (Finite.equivFin W) H).symm.comp
      (e.comp (SimpleGraph.Iso.map (Finite.equivFin V) G))⟩
  · rintro ⟨e⟩
    apply Quotient.sound
    exact ⟨(SimpleGraph.Iso.map (Finite.equivFin W) H).comp
      (e.comp (SimpleGraph.Iso.map (Finite.equivFin V) G).symm)⟩

variable {n : ℕ}

open StableTrees.Marchal

/-- In [CurienDuquesneKortchemskiManolescu2015], `Span(A_0, …, A_i)` in a labelled tree is
the set of vertices lying on a geodesic between two of the leaves `A_0, …, A_i`. -/
def remySpan (T : LTree n) (i : Fin n) : Set (Fin T.m) :=
  {v | ∃ j k : Fin (n + 1), j ≤ i.castSucc ∧ k ≤ i.castSucc ∧
    T.G.dist (T.labels j) v + T.G.dist v (T.labels k) = T.G.dist (T.labels j) (T.labels k)}

/-- The leaf `A_0` lies in every span. -/
theorem labels_zero_mem_remySpan (T : LTree n) (i : Fin n) : T.labels 0 ∈ remySpan T i := by
  exact ⟨0, 0, Fin.zero_le _, Fin.zero_le _, by simp⟩

/-- The gluing target `p_{i+1}` of [CurienDuquesneKortchemskiManolescu2015]: the vertex of
`Span(A_0, …, A_i)` closest to `A_{i+1}`. -/
noncomputable def remyProjection (T : LTree n) (i : Fin n) : Fin T.m :=
  Function.argminOn (fun v => T.G.dist v (T.labels i.succ)) (remySpan T i)
    ⟨T.labels 0, labels_zero_mem_remySpan T i⟩

/-- The gluing target lies in the span. -/
theorem remyProjection_mem_remySpan (T : LTree n) (i : Fin n) :
    remyProjection T i ∈ remySpan T i := by
  exact Function.argminOn_mem (fun v => T.G.dist v (T.labels i.succ)) _ _

/-- The gluing target minimizes the distance to `A_{i+1}` over the span. -/
theorem dist_remyProjection_le (T : LTree n) (i : Fin n) {v : Fin T.m}
    (hv : v ∈ remySpan T i) :
    T.G.dist (remyProjection T i) (T.labels i.succ) ≤ T.G.dist v (T.labels i.succ) := by
  exact Function.argminOn_le (fun v => T.G.dist v (T.labels i.succ)) _ hv

private noncomputable def treePath {V : Type*} (G : SimpleGraph V) (hG : G.IsTree)
    (v w : V) : G.Walk v w :=
  (hG.connected.exists_path_of_dist v w).choose

private theorem treePath_isPath {V : Type*} (G : SimpleGraph V) (hG : G.IsTree) (v w : V) :
    (treePath G hG v w).IsPath :=
  (hG.connected.exists_path_of_dist v w).choose_spec.1

private theorem treePath_length {V : Type*} (G : SimpleGraph V) (hG : G.IsTree) (v w : V) :
    (treePath G hG v w).length = G.dist v w :=
  (hG.connected.exists_path_of_dist v w).choose_spec.2

private theorem dist_add_of_mem_treePath {V : Type*} (G : SimpleGraph V) (hG : G.IsTree)
    {v w z : V} (hz : z ∈ (treePath G hG v w).support) :
    G.dist v z + G.dist z w = G.dist v w := by
  classical
  let p := treePath G hG v w
  have hleft := SimpleGraph.length_eq_dist_of_subwalk (p₁ := p) (treePath_length G hG v w)
    (p.isSubwalk_takeUntil hz)
  have hright := SimpleGraph.length_eq_dist_of_subwalk (p₁ := p) (treePath_length G hG v w)
    (p.isSubwalk_dropUntil hz)
  have hlen : p.length = (p.takeUntil z hz).length + (p.dropUntil z hz).length := by
    rw [← SimpleGraph.Walk.length_append, p.take_spec]
  rw [hleft, hright, treePath_length G hG v w] at hlen
  exact hlen.symm

private theorem mem_treePath_of_dist_add {V : Type*} (G : SimpleGraph V) (hG : G.IsTree)
    {v w z : V} (hz : G.dist v z + G.dist z w = G.dist v w) :
    z ∈ (treePath G hG v w).support := by
  classical
  let p := treePath G hG v z
  let q := treePath G hG z w
  have hlen : (p.append q).length = G.dist v w := by
    rw [SimpleGraph.Walk.length_append, treePath_length, treePath_length, hz]
  have hp : (p.append q).IsPath := (p.append q).isPath_of_length_eq_dist hlen
  have heq : treePath G hG v w = p.append q := by
    exact congrArg Subtype.val (hG.isAcyclic.subsingleton_path v w |>.elim
      ⟨treePath G hG v w, treePath_isPath G hG v w⟩ ⟨p.append q, hp⟩)
  rw [heq]
  exact SimpleGraph.Walk.mem_support_append_iff p q |>.mpr (Or.inl p.end_mem_support)

private theorem mem_treePath_append_bypass {V : Type*} (G : SimpleGraph V) (hG : G.IsTree)
    {v w z : V} (hz : z ∈ (treePath G hG v w).support) (q : G.Walk v w) :
    z ∈ q.support := by
  classical
  have heq : treePath G hG v w = q.bypass := by
    exact congrArg Subtype.val (hG.isAcyclic.subsingleton_path v w |>.elim
      ⟨treePath G hG v w, treePath_isPath G hG v w⟩ ⟨q.bypass, q.bypass_isPath⟩)
  rw [heq] at hz
  exact q.support_bypass_subset_support hz

private theorem mem_remySpan_of_mem_left {T : LTree n} {a b v z : Fin T.m}
    (hv : T.G.dist a v + T.G.dist v b = T.G.dist a b)
    (hz : z ∈ (treePath T.G T.tree a v).support) :
    T.G.dist a z + T.G.dist z b = T.G.dist a b := by
  have hza := dist_add_of_mem_treePath T.G T.tree hz
  have htri := T.tree.connected.dist_triangle (u := a) (v := z) (w := b)
  have htri' := T.tree.connected.dist_triangle (u := z) (v := v) (w := b)
  omega

private theorem mem_remySpan_of_mem_treePath {T : LTree n} {i : Fin n} {v w z : Fin T.m}
    (hv : v ∈ remySpan T i) (hw : w ∈ remySpan T i)
    (hz : z ∈ (treePath T.G T.tree v w).support) : z ∈ remySpan T i := by
  obtain ⟨a, b, ha, hb, hv⟩ := hv
  obtain ⟨c, d, hc, hd, hw⟩ := hw
  let p := (treePath T.G T.tree (T.labels a) v).reverse.append
    ((treePath T.G T.tree (T.labels a) (T.labels c)).append
      (treePath T.G T.tree (T.labels c) w))
  have hz' := mem_treePath_append_bypass T.G T.tree hz p
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hz'
  rcases hz' with hz' | hz' | hz'
  · rw [SimpleGraph.Walk.support_reverse] at hz'
    exact ⟨a, b, ha, hb, mem_remySpan_of_mem_left hv (List.mem_reverse.mp hz')⟩
  · exact ⟨a, c, ha, hc, dist_add_of_mem_treePath T.G T.tree hz'⟩
  · exact ⟨c, d, hc, hd, mem_remySpan_of_mem_left hw hz'⟩

private theorem eq_of_remySpan_min {T : LTree n} {i : Fin n} {v w : Fin T.m}
    (hv : v ∈ remySpan T i) (hw : w ∈ remySpan T i)
    (hvm : ∀ z ∈ remySpan T i, T.G.dist v (T.labels i.succ) ≤ T.G.dist z (T.labels i.succ))
    (hwm : ∀ z ∈ remySpan T i, T.G.dist w (T.labels i.succ) ≤ T.G.dist z (T.labels i.succ)) :
    v = w := by
  let q := T.labels i.succ
  let p := treePath T.G T.tree v w
  have hd : T.G.dist v q = T.G.dist w q := le_antisymm (hvm w hw) (hwm v hv)
  by_cases hp : p.length ≤ 1
  · interval_cases hlen : p.length
    · have hz := treePath_length T.G T.tree v w
      change p.length = T.G.dist v w at hz
      rw [hlen] at hz
      exact (T.tree.connected.dist_eq_zero_iff.mp hz.symm)
    · have hadj := p.adj_getVert_succ (i := 0) (by omega)
      rw [p.getVert_zero, show p.getVert 1 = w by
        rw [show 1 = p.length from hlen.symm, p.getVert_length]] at hadj
      have hd' := hd
      rw [T.G.dist_comm (u := v) (v := q), T.G.dist_comm (u := w) (v := q)] at hd'
      exact (T.tree.dist_ne_of_adj q hadj hd').elim
  · have hp2 : 2 ≤ p.length := by omega
    let z := p.getVert 1
    have hzmem : z ∈ p.support := p.getVert_mem_support 1
    have hzspan : z ∈ remySpan T i := mem_remySpan_of_mem_treePath hv hw hzmem
    have hzne_v : z ≠ v := by
      intro h
      have hinj := (treePath_isPath T.G T.tree v w).getVert_injOn
        (show 1 ∈ {k | k ≤ p.length} by simp; omega)
        (show 0 ∈ {k | k ≤ p.length} by simp)
      have h10 : (1 : ℕ) ≠ 0 := by omega
      apply h10
      apply hinj
      change p.getVert 1 = p.getVert 0
      simpa [z, p.getVert_zero] using h
    have hzne_w : z ≠ w := by
      intro h
      have hinj := (treePath_isPath T.G T.tree v w).getVert_injOn
        (show 1 ∈ {k | k ≤ p.length} by simp; omega)
        (show p.length ∈ {k | k ≤ p.length} by simp)
      have : (1 : ℕ) = p.length := by
        apply hinj
        change p.getVert 1 = p.getVert p.length
        simpa [z, p.getVert_length] using h
      omega
    let p' := (treePath T.G T.tree v q).append (treePath T.G T.tree q w)
    have hz' := mem_treePath_append_bypass T.G T.tree hzmem p'
    rw [SimpleGraph.Walk.mem_support_append_iff] at hz'
    rcases hz' with hz' | hz'
    · have hdist := dist_add_of_mem_treePath T.G T.tree hz'
      have hmin := hvm z hzspan
      dsimp [q] at hdist hmin
      have hzero : T.G.dist v z = 0 := by omega
      exact (hzne_v (T.tree.connected.dist_eq_zero_iff.mp hzero).symm).elim
    · have hdist := dist_add_of_mem_treePath T.G T.tree hz'
      rw [T.G.dist_comm (u := q) (v := z), T.G.dist_comm (u := q) (v := w)] at hdist
      have hmin := hwm z hzspan
      dsimp [q] at hdist hmin
      have hzero : T.G.dist z w = 0 := by omega
      exact (hzne_w (T.tree.connected.dist_eq_zero_iff.mp hzero)).elim

/-- In a tree the closest point of the span is unique. -/
theorem eq_remyProjection_of_forall_le {T : LTree n} {i : Fin n} {v : Fin T.m}
    (hv : v ∈ remySpan T i)
    (hmin : ∀ w ∈ remySpan T i, T.G.dist v (T.labels i.succ) ≤ T.G.dist w (T.labels i.succ)) :
    v = remyProjection T i := by
  exact eq_of_remySpan_min hv (remyProjection_mem_remySpan T i) hmin
    (fun w hw => dist_remyProjection_le T i hw)

private theorem not_mem_remySpan_labels_succ (T : LTree n) (i : Fin n) :
    T.labels i.succ ∉ remySpan T i := by
  classical
  intro h
  obtain ⟨a, b, ha, hb, hdist⟩ := h
  have haj : T.labels a ≠ T.labels i.succ := by
    intro heq
    have hidx := T.labels.injective heq
    subst a
    have hle : (i : ℕ) + 1 ≤ (i : ℕ) := ha
    have hi := i.isLt
    omega
  have hbj : T.labels b ≠ T.labels i.succ := by
    intro heq
    have hidx := T.labels.injective heq
    subst b
    have hle : (i : ℕ) + 1 ≤ (i : ℕ) := hb
    have hi := i.isLt
    omega
  let p := treePath T.G T.tree (T.labels a) (T.labels b)
  have hmem : T.labels i.succ ∈ p.support := mem_treePath_of_dist_add T.G T.tree hdist
  obtain ⟨r, hr, hrN⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
  have hr0 : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    rw [hr', p.getVert_zero] at hr
    exact haj hr
  have hrN' : r < p.length := by
    by_contra hn
    have hr' : r = p.length := by omega
    rw [hr', p.getVert_length] at hr
    exact hbj hr
  have hdeg : T.G.degree (T.labels i.succ) = 1 :=
    (T.leaf _).mpr ⟨i.succ, rfl⟩
  obtain ⟨u, _, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hx : T.G.Adj (p.getVert (r - 1)) (T.labels i.succ) := by
    have hadj := p.adj_getVert_succ (i := r - 1) (by omega)
    rw [show r - 1 + 1 = r by omega, hr] at hadj
    exact hadj
  have hy : T.G.Adj (T.labels i.succ) (p.getVert (r + 1)) := by
    have hadj := p.adj_getVert_succ (i := r) hrN'
    rw [hr] at hadj
    exact hadj
  have heq : p.getVert (r - 1) = p.getVert (r + 1) := by
    rw [hu _ hx.symm, hu _ hy]
  have hidx := (treePath_isPath T.G T.tree (T.labels a) (T.labels b)).getVert_injOn
    (show r - 1 ∈ {k | k ≤ p.length} by simp; omega)
    (show r + 1 ∈ {k | k ≤ p.length} by simp; omega) heq
  omega

/-- The convention `p_1 = A_0` in [CurienDuquesneKortchemskiManolescu2015]. -/
theorem remyProjection_eq_labels_zero (T : LTree n) (i : Fin n) (hi : (i : ℕ) = 0) :
    remyProjection T i = T.labels 0 := by
  symm
  apply eq_remyProjection_of_forall_le (labels_zero_mem_remySpan T i)
  intro w hw
  obtain ⟨j, k, hj, hk, hd⟩ := hw
  have hj0 : j = 0 := by
    apply Fin.ext
    have hle := Fin.val_le_of_le hj
    simp only [Fin.val_castSucc, hi] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hk0 : k = 0 := by
    apply Fin.ext
    have hle := Fin.val_le_of_le hk
    simp only [Fin.val_castSucc, hi] at hle
    exact Nat.eq_zero_of_le_zero hle
  subst j
  subst k
  simp only [T.G.dist_self] at hd
  have hw0 : T.G.dist w (T.labels 0) = 0 := by
    simpa [T.G.dist_comm] using hd
  have hw' : w = T.labels 0 := by
    simpa [T.G.dist_comm] using T.tree.connected.dist_eq_zero_iff.mp hw0
  subst w
  simp

/-- The new leaf is never its own gluing target. -/
theorem remyProjection_ne_labels_succ (T : LTree n) (i : Fin n) :
    remyProjection T i ≠ T.labels i.succ := by
  intro heq
  exact not_mem_remySpan_labels_succ T i (heq ▸ remyProjection_mem_remySpan T i)

private theorem dist_eq_dist_add_one_of_leaf {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {q r z : V} [Fintype (G.neighborSet q)] (hq : G.degree q = 1)
    (hz : G.Adj q z) (hr : r ≠ q) :
    G.dist r q = G.dist r z + 1 := by
  classical
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist r q
  have hnil : ¬p.Nil := by
    intro hnil
    exact hr (SimpleGraph.Walk.Nil.eq hnil)
  obtain ⟨u, _, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hq
  have hpen : p.penultimate = z := by
    rw [hu _ (p.adj_penultimate hnil).symm, hu _ hz]
  have hle : G.dist r z ≤ p.dropLast.length := by
    simpa using SimpleGraph.dist_le (p.dropLast.copy rfl hpen)
  apply le_antisymm
  · calc
      G.dist r q ≤ G.dist r z + G.dist z q := hG.connected.dist_triangle
      _ = G.dist r z + 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hz.symm]
  · calc
      G.dist r q = p.length := hp.symm
      _ = p.dropLast.length + 1 := (p.length_dropLast_add_one hnil).symm
      _ ≥ G.dist r z + 1 := by omega

private theorem eq_of_remyProjection_eq_labels_succ {T : LTree n} {i j : Fin n}
    (heq : remyProjection T i = T.labels j.succ) : i = j := by
  classical
  by_contra hij
  have hnew : T.labels i.succ ≠ T.labels j.succ := by
    intro h
    apply hij
    apply Fin.succ_injective
    exact T.labels.injective h
  have hqspan : T.labels j.succ ∈ remySpan T i := heq ▸ remyProjection_mem_remySpan T i
  have hq0 : T.labels j.succ ≠ T.labels 0 := by
    intro h
    have hidx := T.labels.injective h
    exact (Fin.succ_ne_zero j) hidx
  let p := treePath T.G T.tree (T.labels j.succ) (T.labels 0)
  have hp : 0 < p.length := by
    by_contra hlen
    have hlen0 : p.length = 0 := by omega
    have hl := treePath_length T.G T.tree (T.labels j.succ) (T.labels 0)
    change p.length = T.G.dist (T.labels j.succ) (T.labels 0) at hl
    rw [hlen0] at hl
    exact hq0 (T.tree.connected.dist_eq_zero_iff.mp hl.symm)
  let z := p.getVert 1
  have hzspan : z ∈ remySpan T i :=
    mem_remySpan_of_mem_treePath hqspan (labels_zero_mem_remySpan T i) (p.getVert_mem_support 1)
  have hz : T.G.Adj (T.labels j.succ) z := by
    have hadj := p.adj_getVert_succ (i := 0) hp
    rwa [p.getVert_zero] at hadj
  have hmin : T.G.dist (T.labels j.succ) (T.labels i.succ) ≤
      T.G.dist z (T.labels i.succ) := by
    rw [← heq]
    exact dist_remyProjection_le T i hzspan
  have hdist := dist_eq_dist_add_one_of_leaf T.tree
    ((T.leaf _).mpr ⟨j.succ, rfl⟩) hz hnew
  rw [T.G.dist_comm (u := T.labels i.succ) (v := T.labels j.succ),
    T.G.dist_comm (u := T.labels i.succ) (v := z)] at hdist
  omega

private theorem edgeOld_injective {m : ℕ} :
    Function.Injective (edgeOld (m := m)) :=
  fun _ _ h => Fin.ext (congrArg (fun z : Fin (m + 2) => z.val) h)

private theorem edgeOld_ne_mid {m : ℕ} (x : Fin m) : edgeOld x ≠ edgeMidpoint m := by
  intro h
  have hv : x.val = m := congrArg Fin.val h
  omega

private theorem edgeOld_ne_new {m : ℕ} (x : Fin m) : edgeOld x ≠ edgeNewLeaf m := by
  intro h
  have hv : x.val = m + 1 := congrArg Fin.val h
  omega

open scoped Classical in
private noncomputable def expandGraftWalk {m : ℕ} {G : SimpleGraph (Fin m)}
    (e : G.edgeSet) : {x y : Fin m} → G.Walk x y →
    (graftGraph G (.inl e)).Walk (edgeOld x) (edgeOld y)
  | _, _, .nil => .nil
  | a, _, .cons (v := b) h p =>
    if he : s(a, b) = e.val then
      .cons ((graftGraph_inl_adj_old_mid G e a).mpr (he ▸ Sym2.mem_mk_left a b))
        (.cons ((graftGraph_inl_adj_mid_old G e b).mpr (he ▸ Sym2.mem_mk_right a b))
          (expandGraftWalk e p))
    else .cons ((graftGraph_inl_adj_old_old G e a b).mpr ⟨h, he⟩) (expandGraftWalk e p)

private theorem expandGraftWalk_support {m : ℕ} {G : SimpleGraph (Fin m)}
    (e : G.edgeSet) {x y : Fin m} (p : G.Walk x y) :
    (∀ z, edgeOld z ∈ (expandGraftWalk e p).support ↔ z ∈ p.support) ∧
      (edgeMidpoint m ∈ (expandGraftWalk e p).support ↔ e.val ∈ p.edges) ∧
      edgeNewLeaf m ∉ (expandGraftWalk e p).support := by
  classical
  have hmid : edgeMidpoint m ≠ edgeNewLeaf m := by
    intro h
    have hv : m = m + 1 := congrArg Fin.val h
    omega
  induction p with
  | nil =>
    simp [expandGraftWalk, edgeOld_injective.eq_iff, Ne.symm, edgeOld_ne_mid, edgeOld_ne_new]
  | @cons a b _ h p ih =>
    by_cases he : s(a, b) = e.val
    · simp [expandGraftWalk, he, ih.1, ih.2.2, edgeOld_injective.eq_iff, edgeOld_ne_mid,
        Ne.symm, edgeOld_ne_new, hmid]
    · simp [expandGraftWalk, he, ih.1, ih.2.1, ih.2.2, edgeOld_injective.eq_iff,
        edgeOld_ne_mid, Ne.symm, edgeOld_ne_new]

private theorem expandGraftWalk_isPath {m : ℕ} {G : SimpleGraph (Fin m)}
    (e : G.edgeSet) {x y : Fin m} (p : G.Walk x y) (hp : p.IsPath) :
    (expandGraftWalk e p).IsPath := by
  classical
  induction p with
  | nil => simp [expandGraftWalk]
  | @cons a b _ h p ih =>
    obtain ⟨hpath, ha⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    have hs := expandGraftWalk_support e p
    by_cases he : s(a, b) = e.val
    · have hm : edgeMidpoint m ∉ (expandGraftWalk e p).support := by
        rw [hs.2.1, ← he]
        exact (List.nodup_cons.mp hp.edges_nodup).1
      simp [expandGraftWalk, he, SimpleGraph.Walk.cons_isPath_iff, ih hpath,
        edgeOld_ne_mid, hs.1, hm, ha]
    · simp [expandGraftWalk, he, SimpleGraph.Walk.cons_isPath_iff, ih hpath, hs.1, ha]

private theorem treePath_graft_old (T : LTree n) (e : T.G.edgeSet) (x y : Fin T.m) :
    treePath (graft T (.inl e)).G (graft T (.inl e)).tree (edgeOld x) (edgeOld y) =
      expandGraftWalk e (treePath T.G T.tree x y) :=
  ((graft T (.inl e)).tree.existsUnique_path _ _).unique
    (treePath_isPath _ _ _ _) (expandGraftWalk_isPath _ _ (treePath_isPath _ _ _ _))

private theorem edgeNew_not_label_range (T : LTree n) :
    edgeNewLeaf T.m ∉ Set.range (T.labels.trans (Fin.castAddEmb 2)) := by
  rintro ⟨i, hi⟩
  exact edgeOld_ne_new (T.labels i) hi

private theorem graft_edge_label_old (T : LTree n) (e : T.G.edgeSet) (i : Fin (n + 1)) :
    (graft T (.inl e)).labels i.castSucc = edgeOld (T.labels i) :=
  extendLast_apply_old _ _ (edgeNew_not_label_range T) i

private theorem liftSpanIndex (i : Fin n) (j : Fin (n + 2)) (hj : j ≤ i.castSucc.castSucc) :
    ∃ k : Fin (n + 1), k ≤ i.castSucc ∧ j = k.castSucc := by
  have hi : i.val < n := i.isLt
  change j.val ≤ i.val at hj
  exact ⟨⟨j.val, by omega⟩, hj, rfl⟩

private theorem remySpan_graft_old_iff (T : LTree n) (e : T.G.edgeSet) (i : Fin n)
    (x : Fin T.m) :
    edgeOld x ∈ remySpan (graft T (.inl e)) i.castSucc ↔ x ∈ remySpan T i := by
  let S := graft T (.inl e)
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := liftSpanIndex i a ha
    obtain ⟨b, hb, rfl⟩ := liftSpanIndex i b hb
    rw [graft_edge_label_old, graft_edge_label_old] at h
    have hm := mem_treePath_of_dist_add S.G S.tree h
    change edgeOld x ∈ (treePath (graft T (.inl e)).G (graft T (.inl e)).tree _ _).support at hm
    rw [treePath_graft_old] at hm
    exact ⟨a, b, ha, hb, dist_add_of_mem_treePath T.G T.tree
      ((expandGraftWalk_support e _).1 x |>.mp hm)⟩
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a.castSucc, b.castSucc, ha, hb, ?_⟩
    rw [graft_edge_label_old, graft_edge_label_old]
    apply dist_add_of_mem_treePath S.G S.tree
    change edgeOld x ∈ (treePath (graft T (.inl e)).G (graft T (.inl e)).tree _ _).support
    rw [treePath_graft_old]
    exact (expandGraftWalk_support e _).1 x |>.mpr (mem_treePath_of_dist_add T.G T.tree h)

private theorem remyProjection_path_inter_span (T : LTree n) (i : Fin n) {x : Fin T.m}
    (hx : x ∈ remySpan T i)
    (hp : x ∈ (treePath T.G T.tree (T.labels i.succ) (remyProjection T i)).support) :
    x = remyProjection T i := by
  have hd := dist_add_of_mem_treePath T.G T.tree hp
  have hmin := dist_remyProjection_le T i hx
  rw [T.G.dist_comm (u := x), T.G.dist_comm (u := remyProjection T i)] at hmin
  exact T.tree.connected.dist_eq_zero_iff.mp (by omega)

private theorem graft_path_inter_span (T : LTree n) (e : T.G.edgeSet) (i : Fin n)
    {x : Fin ((graft T (.inl e)).m)}
    (hx : x ∈ remySpan (graft T (.inl e)) i.castSucc)
    (hp : x ∈ (treePath (graft T (.inl e)).G (graft T (.inl e)).tree
      (edgeOld (T.labels i.succ)) (edgeOld (remyProjection T i))).support) :
    x = edgeOld (remyProjection T i) := by
  let S := graft T (.inl e)
  rw [treePath_graft_old] at hp
  revert hx hp
  change ∀ (_ : x ∈ remySpan S i.castSucc)
    (_ : x ∈ (expandGraftWalk e (treePath T.G T.tree _ _)).support), _
  refine Fin.lastCases ?_ (fun y => ?_) x
  · intro _ hp
    exact ((expandGraftWalk_support e _).2.2 hp).elim
  · refine Fin.lastCases ?_ (fun z => ?_) y
    · intro hx hp
      have he := (expandGraftWalk_support e _).2.1.mp hp
      have hends (v : Fin T.m) (hv : v ∈ e.val) : v = remyProjection T i := by
        have hpath := SimpleGraph.Walk.mem_support_of_mem_edges he hv
        obtain ⟨a, b, ha, hb, hd⟩ := hx
        obtain ⟨a, ha, rfl⟩ := liftSpanIndex i a ha
        obtain ⟨b, hb, rfl⟩ := liftSpanIndex i b hb
        rw [graft_edge_label_old, graft_edge_label_old] at hd
        have hm := mem_treePath_of_dist_add S.G S.tree hd
        change edgeMidpoint T.m ∈
          (treePath (graft T (.inl e)).G (graft T (.inl e)).tree _ _).support at hm
        rw [treePath_graft_old] at hm
        have hem := (expandGraftWalk_support e _).2.1.mp hm
        exact remyProjection_path_inter_span T i
          ⟨a, b, ha, hb, dist_add_of_mem_treePath T.G T.tree
            (SimpleGraph.Walk.mem_support_of_mem_edges hem hv)⟩ hpath
      have hadj : T.G.Adj e.val.out.1 e.val.out.2 := by
        apply T.G.mem_edgeSet.mp
        simpa only [Sym2.mk_fst_out_snd_out] using e.property
      have hne := hadj.ne
      exact (hne ((hends _ (Sym2.out_fst_mem _)).trans (hends _ (Sym2.out_snd_mem _)).symm)).elim
    · intro hx hp
      exact congrArg edgeOld (remyProjection_path_inter_span T i
        ((remySpan_graft_old_iff T e i z).mp hx)
        ((expandGraftWalk_support e _).1 z |>.mp hp))

/-- Edge grafting at `A_{n+1}` keeps every earlier gluing target. -/
theorem remyProjection_graft_castSucc (T : LTree n) (e : T.G.edgeSet) (i : Fin n) :
    remyProjection (graft T (.inl e)) i.castSucc = edgeOld (remyProjection T i) := by
  classical
  let S := graft T (.inl e)
  let v : Fin S.m := edgeOld (remyProjection T i)
  let q : Fin S.m := edgeOld (T.labels i.succ)
  have hq : S.labels i.castSucc.succ = q := graft_edge_label_old T e i.succ
  have hv : v ∈ remySpan S i.castSucc :=
    (remySpan_graft_old_iff T e i _).mpr (remyProjection_mem_remySpan T i)
  symm
  apply eq_remyProjection_of_forall_le hv
  intro w hw
  rw [hq]
  let p := treePath S.G S.tree q v
  let r := treePath S.G S.tree v w
  have hpr : (p.append r).IsPath := by
    rw [SimpleGraph.Walk.isPath_append]
    refine ⟨treePath_isPath _ _ _ _, (treePath_isPath _ _ _ _).tail, ?_⟩
    intro x hp hx
    have hr : x ∈ r.support := (r.mem_support_iff).2 (Or.inr hx)
    have he := graft_path_inter_span T e i (mem_remySpan_of_mem_treePath hv hw hr) hp
    subst x
    have hn := (treePath_isPath S.G S.tree v w).support_nodup
    change r.support.Nodup at hn
    rw [← r.cons_tail_support] at hn
    exact (List.nodup_cons.mp hn).1 hx
  have hm : v ∈ (treePath S.G S.tree q w).support := by
    rw [S.tree.existsUnique_path q w |>.unique (treePath_isPath _ _ _ _) hpr]
    exact (SimpleGraph.Walk.mem_support_append_iff p r).mpr (Or.inl p.end_mem_support)
  have hd := dist_add_of_mem_treePath S.G S.tree hm
  rw [S.G.dist_comm (u := v), S.G.dist_comm (u := w)]
  omega

private theorem endpoints_of_longest_path {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.IsTree) {x y : Fin m} {p : G.Walk x y} (hp : p.IsPath) (hn : ¬p.Nil)
    {e : Sym2 (Fin m)} (he : e ∈ p.edges)
    (hmax : ∀ {a b : Fin m} (q : G.Walk a b), q.IsPath → e ∈ q.edges →
      q.length ≤ p.length) : ∃! z, G.Adj y z := by
  classical
  refine ⟨p.penultimate, (p.adj_penultimate hn).symm, fun z hz => ?_⟩
  by_contra hne
  have hnot : z ∉ p.support := fun hm => hne
    (hG.isAcyclic.eq_penultimate_of_adj_end hp hz hm)
  have hle := hmax (p.concat hz) (hp.concat hnot hz) (by simp [SimpleGraph.Walk.edges_concat, he])
  simp at hle

/-- After an edge graft the new leaf is glued to the new midpoint. -/
theorem remyProjection_graft_last (T : LTree n) (e : T.G.edgeSet) :
    remyProjection (graft T (.inl e)) (Fin.last n) = edgeMidpoint T.m := by
  classical
  let S := graft T (.inl e)
  let lengths := {l : ℕ | ∃ (a b : Fin T.m) (p : T.G.Walk a b),
    p.IsPath ∧ e.val ∈ p.edges ∧ p.length = l}
  have hf : lengths.Finite := (Set.finite_le_nat T.m).subset (by
    rintro l ⟨a, b, p, hp, _, rfl⟩
    have hl : p.length + 1 ≤ T.m := by
      simpa using hp.support_nodup.length_le_card
    exact (Nat.le_of_succ_le hl))
  have he : T.G.Adj e.val.out.1 e.val.out.2 := by
    apply T.G.mem_edgeSet.mp
    simpa only [Sym2.mk_fst_out_snd_out] using e.property
  obtain ⟨_, ⟨a, b, p, hp, hep, rfl⟩, hmax⟩ := hf.exists_maximal
    (show lengths.Nonempty from ⟨1, _, _, he.toWalk,
      SimpleGraph.Walk.IsPath.nil.cons (h := he) (by simpa using he.ne),
      by simp [Sym2.mk_fst_out_snd_out], rfl⟩)
  have hmax' {x y : Fin T.m} (q : T.G.Walk x y) (hq : q.IsPath) (heq : e.val ∈ q.edges) :
      q.length ≤ p.length := by
    exact le_of_not_gt (fun hh => (not_le_of_gt hh)
      (hmax ⟨x, y, q, hq, heq, rfl⟩ hh.le))
  have hb := endpoints_of_longest_path T.tree hp (by intro h; cases p <;> simp_all) hep @hmax'
  have har : e.val ∈ p.reverse.edges := by simpa [SimpleGraph.Walk.edges_reverse]
  have ha := endpoints_of_longest_path T.tree hp.reverse
    (by intro h; cases p <;> simp_all) har (by simpa using @hmax')
  obtain ⟨j, rfl⟩ := (T.leaf a).mp (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ha)
  obtain ⟨k, rfl⟩ := (T.leaf b).mp (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr hb)
  have hm : edgeMidpoint T.m ∈ remySpan S (Fin.last n) := by
    refine ⟨j.castSucc, k.castSucc, Fin.le_last j, Fin.le_last k, ?_⟩
    change (graft T (.inl e)).G.dist ((graft T (.inl e)).labels j.castSucc) _ +
      (graft T (.inl e)).G.dist _ ((graft T (.inl e)).labels k.castSucc) = _
    rw [graft_edge_label_old, graft_edge_label_old]
    apply dist_add_of_mem_treePath
    change edgeMidpoint T.m ∈ (treePath S.G S.tree (edgeOld _) (edgeOld _)).support
    rw [treePath_graft_old, T.tree.existsUnique_path _ _ |>.unique (treePath_isPath _ _ _ _) hp]
    exact (expandGraftWalk_support e p).2.1.mpr hep
  symm
  apply eq_remyProjection_of_forall_le hm
  intro w hw
  have hleaf : S.labels (Fin.last n).succ = edgeNewLeaf T.m := by
    change (graft T (.inl e)).labels (Fin.last (n + 1)) = _
    exact extendLast_apply_last _ _ (edgeNew_not_label_range T)
  have hw' : w ≠ edgeNewLeaf T.m := by
    rw [← hleaf]
    exact fun heq => not_mem_remySpan_labels_succ S (Fin.last n) (heq ▸ hw)
  rw [hleaf]
  have hadj : S.G.Adj (edgeMidpoint T.m) (edgeNewLeaf T.m) :=
    graftGraph_inl_adj_mid_new T.G e
  exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le.trans
    (Nat.pos_of_ne_zero (S.tree.connected.dist_eq_zero_iff.not.mpr hw'))

/-- The generating relation of `Glu`: `A_{i+1}` is related to `p_{i+1}`. -/
def remyGluRel (T : LTree n) (x y : Fin T.m) : Prop :=
  ∃ i : Fin n, x = T.labels i.succ ∧ y = remyProjection T i

/-- The equivalence relation generated by the identifications `A_{i+1} ~ p_{i+1}`. -/
def remyGluSetoid (T : LTree n) : Setoid (Fin T.m) :=
  Relation.EqvGen.setoid (remyGluRel T)

/-- The points of `Glu(T)`: classes of tree vertices under the identifications. -/
def RemyGluPoint (T : LTree n) : Type :=
  Quotient (remyGluSetoid T)

/-- The quotient map from tree vertices to glued points. -/
def toRemyGlu (T : LTree n) : Fin T.m → RemyGluPoint T :=
  Quotient.mk (remyGluSetoid T)

/-- `Glu(T)` is finite. -/
instance RemyGluPoint.instFinite (T : LTree n) : Finite (RemyGluPoint T) :=
  Quotient.finite _

/-- Every glued point has a vertex representative. -/
theorem toRemyGlu_surjective (T : LTree n) : Function.Surjective (toRemyGlu T) := by
  exact Quotient.mk_surjective

/-- Equality of glued points is the generated equivalence. -/
theorem toRemyGlu_eq_iff (T : LTree n) (x y : Fin T.m) :
    toRemyGlu T x = toRemyGlu T y ↔ Relation.EqvGen (remyGluRel T) x y := by
  exact Quotient.eq

/-- Each leaf `A_{i+1}` is glued to `p_{i+1}`. -/
theorem toRemyGlu_labels_succ (T : LTree n) (i : Fin n) :
    toRemyGlu T (T.labels i.succ) = toRemyGlu T (remyProjection T i) := by
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩)

/-- Glued classes are stars: two vertices are identified exactly when they are equal, when one is
a leaf `A_{i+1}` and the other its target `p_{i+1}`, or when both are leaves with a common
target. -/
theorem toRemyGlu_eq_iff_star (T : LTree n) (x y : Fin T.m) :
    toRemyGlu T x = toRemyGlu T y ↔
      x = y ∨ (∃ i : Fin n, x = T.labels i.succ ∧ y = remyProjection T i) ∨
        (∃ i : Fin n, y = T.labels i.succ ∧ x = remyProjection T i) ∨
        ∃ i j : Fin n, x = T.labels i.succ ∧ y = T.labels j.succ ∧
          remyProjection T i = remyProjection T j := by
  constructor
  · intro h
    rw [toRemyGlu_eq_iff] at h
    induction h with
    | rel x y h => exact Or.inr (Or.inl h)
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | h | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · obtain ⟨i, j, hi, hj, hp⟩ := h
        exact Or.inr (Or.inr (Or.inr ⟨j, i, hj, hi, hp.symm⟩))
    | trans x y z _ _ hxy hyz =>
      have hp : ∀ i j : Fin n, remyProjection T i ≠ T.labels j.succ := by
        intro i j heq
        have hij := eq_of_remyProjection_eq_labels_succ heq
        subst j
        exact remyProjection_ne_labels_succ T i heq
      have hp' : ∀ i j : Fin n, T.labels j.succ ≠ remyProjection T i :=
        fun i j => (hp i j).symm
      rcases hxy with rfl | hxy | hxy | hxy <;> rcases hyz with rfl | hyz | hyz | hyz
      all_goals aesop
  · intro h
    rcases h with rfl | h | h | h
    · rfl
    · exact Quotient.sound (Relation.EqvGen.rel _ _ h)
    · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))
    · obtain ⟨i, j, hx, hy, hp⟩ := h
      apply Quotient.sound
      apply Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨i, hx, rfl⟩)
      rw [hp]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨j, hy, rfl⟩)

private theorem projection_ne_any_labels_succ (T : LTree n) (i j : Fin n) :
    remyProjection T i ≠ T.labels j.succ := by
  intro heq
  have hij := eq_of_remyProjection_eq_labels_succ heq
  subst j
  exact remyProjection_ne_labels_succ T i heq

private noncomputable def remyGluPointEquiv (T : LTree n) :
    {v : Fin T.m // ∀ j : Fin n, v ≠ T.labels j.succ} ≃ RemyGluPoint T :=
  Equiv.ofBijective (fun v => toRemyGlu T v.1) (by
    constructor
    · intro x y hxy
      apply Subtype.ext
      rw [toRemyGlu_eq_iff_star] at hxy
      rcases hxy with h | ⟨i, hi, _⟩ | ⟨i, hi, _⟩ | ⟨i, _, hi, _⟩
      · exact h
      · exact (x.property i hi).elim
      · exact (y.property i hi).elim
      · exact (x.property i hi).elim
    · intro q
      induction q using Quotient.inductionOn with
      | _ x =>
        by_cases hx : ∀ j : Fin n, x ≠ T.labels j.succ
        · exact ⟨⟨x, hx⟩, rfl⟩
        · push Not at hx
          obtain ⟨j, hj⟩ := hx
          refine ⟨⟨remyProjection T j, projection_ne_any_labels_succ T j⟩, ?_⟩
          subst x
          exact (toRemyGlu_labels_succ T j).symm)

/-- `Glu(T)` has `m - n` points: one per vertex other than `A_1, …, A_n`. -/
theorem card_remyGluPoint (T : LTree n) : Nat.card (RemyGluPoint T) = T.m - n := by
  classical
  let _ : Fintype (RemyGluPoint T) := Fintype.ofFinite _
  let f : Fin n ↪ Fin T.m := (Fin.succEmb n).trans T.labels
  let E : {v : Fin T.m // ∀ j : Fin n, v ≠ T.labels j.succ} ≃
      {v : Fin T.m // v ∉ Set.range f} :=
    Equiv.subtypeEquivRight (fun v => by
      constructor
      · intro hv hr
        obtain ⟨j, hj⟩ := hr
        exact hv j (by simpa [f] using hj.symm)
      · intro hv j hj
        exact hv ⟨j, by simpa [f] using hj.symm⟩)
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (remyGluPointEquiv T).symm,
    Fintype.card_congr E]
  change Fintype.card (↥(Set.range f)ᶜ) = T.m - n
  rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]

open scoped Classical in
/-- A binary tree with leaves `A_0, …, A_n` glues to `n` points. -/
theorem card_remyGluPoint_of_binary (T : LTree n)
    (hb : ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3) : Nat.card (RemyGluPoint T) = n := by
  classical
  rw [card_remyGluPoint]
  let L := {v : Fin T.m // T.G.degree v = 1}
  let I := {v : Fin T.m // T.G.degree v ≠ 1}
  let eL : Fin (n + 1) ≃ L :=
    Equiv.ofBijective (fun i => ⟨T.labels i, (T.leaf _).mpr ⟨i, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact T.labels.injective (congrArg Subtype.val h)
      · intro v
        obtain ⟨i, hi⟩ := (T.leaf v.val).mp v.property
        exact ⟨i, Subtype.ext hi⟩)
  have hL : Fintype.card L = n + 1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr eL).symm
  have hV : Fintype.card L + Fintype.card I = T.m := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_id, Fintype.card_fin] using
      Fintype.sum_subtype_add_sum_subtype (fun v : Fin T.m => T.G.degree v = 1)
        (fun _ => (1 : ℕ))
  have hE : Fintype.card T.G.edgeSet + 1 = T.m := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_fin] using T.tree.card_edgeFinset
  have hLeafSum : (∑ v : L, T.G.degree v.val) = n + 1 := by
    calc
      _ = ∑ _v : L, (1 : ℕ) := Finset.sum_congr rfl (fun v _ => v.property)
      _ = n + 1 := by simp [hL]
  have hInternalSum : (∑ v : I, T.G.degree v.val) = 3 * Fintype.card I := by
    calc
      _ = ∑ _v : I, (3 : ℕ) := Finset.sum_congr rfl (fun v _ =>
        (hb v.val).resolve_left v.property)
      _ = _ := by simp [Nat.mul_comm]
  have hdegree := Fintype.sum_subtype_add_sum_subtype
    (fun v : Fin T.m => T.G.degree v = 1) (fun v => T.G.degree v)
  rw [T.G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card] at hdegree
  change (∑ v : L, T.G.degree v.val) + (∑ v : I, T.G.degree v.val) = _ at hdegree
  rw [hLeafSum, hInternalSum] at hdegree
  omega

/-- The ends in `Glu(T)` of a tree edge: an edge of the glued multigraph, possibly a loop. -/
def remyGluEnds (T : LTree n) (e : T.G.edgeSet) : Sym2 (RemyGluPoint T) :=
  Sym2.map (toRemyGlu T) e.1

/-- The simplified graph of `Glu(T)`: distinct classes joined by some tree edge. -/
def remyGluGraph (T : LTree n) : SimpleGraph (RemyGluPoint T) :=
  T.G.map (toRemyGlu T)

/-- Adjacency in `Glu(T)` is a tree edge between representatives of two distinct classes. -/
theorem remyGluGraph_adj_iff (T : LTree n) (a b : RemyGluPoint T) :
    (remyGluGraph T).Adj a b ↔
      a ≠ b ∧ ∃ x y : Fin T.m, T.G.Adj x y ∧ toRemyGlu T x = a ∧ toRemyGlu T y = b := by
  exact Iff.rfl

/-- `remyGluGraph T` is the simplification of the glued multigraph `(T.G.edgeSet,
remyGluEnds T)`: loops are dropped and parallel edges merged. -/
theorem remyGluGraph_adj_iff_ends (T : LTree n) (a b : RemyGluPoint T) :
    (remyGluGraph T).Adj a b ↔ a ≠ b ∧ ∃ e : T.G.edgeSet, remyGluEnds T e = s(a, b) := by
  rw [remyGluGraph_adj_iff]
  constructor
  · rintro ⟨hne, x, y, hadj, rfl, rfl⟩
    exact ⟨hne, ⟨s(x, y), hadj⟩, rfl⟩
  · rintro ⟨hne, ⟨e, he⟩, hends⟩
    induction e using Sym2.ind with
    | _ x y =>
      change Sym2.map (toRemyGlu T) s(x, y) = s(a, b) at hends
      rw [Sym2.map_mk, Sym2.eq_iff] at hends
      rcases hends with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨hne, x, y, he, hx, hy⟩
      · exact ⟨hne, y, x, he.symm, hy, hx⟩

/-- `Glu(T)` is connected. -/
theorem remyGluGraph_connected (T : LTree n) : (remyGluGraph T).Connected := by
  let _ : Nonempty (RemyGluPoint T) := ⟨toRemyGlu T (T.labels 0)⟩
  apply SimpleGraph.Connected.mk
  intro a b
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      obtain ⟨p⟩ := T.tree.connected x y
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w hadj p ih =>
        by_cases h : toRemyGlu T u = toRemyGlu T v
        · change (remyGluGraph T).Reachable (toRemyGlu T u) (toRemyGlu T w)
          exact h.symm ▸ ih
        · exact (SimpleGraph.map_adj_apply' hadj h).reachable.trans ih

/-- `Glu(T)` with its graph metric. -/
noncomputable instance RemyGluPoint.instMetricSpace (T : LTree n) :
    MetricSpace (RemyGluPoint T) :=
  (remyGluGraph_connected T).metricSpace

/-- The metric of `Glu(T)` is the real cast of its graph distance. -/
theorem dist_remyGlu_eq (T : LTree n) (a b : RemyGluPoint T) :
    dist a b = ((remyGluGraph T).dist a b : ℝ) := by
  rfl

private theorem dist_map_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (e : G ≃g H) (u v : V) : H.dist (e u) (e v) ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist u v
  rw [← hp]
  simpa using SimpleGraph.dist_le (p.map e.toHom)

private theorem dist_iso_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (e : G ≃g H) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  have hH : H.IsTree := e.isTree_iff.mp hG
  apply le_antisymm (dist_map_le hG e u v)
  simpa using dist_map_le hH e.symm (e u) (e v)

private theorem remyProjection_congr {T T' : LTree n} (e : T.G ≃g T'.G)
    (he : ∀ i, e (T.labels i) = T'.labels i) (i : Fin n) :
    e (remyProjection T i) = remyProjection T' i := by
  have hspan : ∀ x : Fin T.m, x ∈ remySpan T i → e x ∈ remySpan T' i := by
    intro x hx
    obtain ⟨j, k, hj, hk, hd⟩ := hx
    refine ⟨j, k, hj, hk, ?_⟩
    rw [← he j, ← he k, dist_iso_eq T.tree e, dist_iso_eq T.tree e,
      dist_iso_eq T.tree e]
    exact hd
  apply eq_remyProjection_of_forall_le (hspan _ (remyProjection_mem_remySpan T i))
  intro w hw
  let x := e.symm w
  have hx : x ∈ remySpan T i := by
    obtain ⟨j, k, hj, hk, hd⟩ := hw
    refine ⟨j, k, hj, hk, ?_⟩
    have hd' := hd
    rw [← he j, ← he k] at hd'
    have hd1 := dist_iso_eq T.tree e (T.labels j) x
    have hd2 := dist_iso_eq T.tree e x (T.labels k)
    have hd3 := dist_iso_eq T.tree e (T.labels j) (T.labels k)
    rw [e.apply_symm_apply] at hd1 hd2
    rw [← hd1, ← hd2, ← hd3]
    exact hd'
  calc
    T'.G.dist (e (remyProjection T i)) (T'.labels i.succ) =
        T.G.dist (remyProjection T i) (T.labels i.succ) := by
      rw [← he i.succ]
      exact dist_iso_eq T.tree e (remyProjection T i) (T.labels i.succ)
    _ ≤ T.G.dist x (T.labels i.succ) := dist_remyProjection_le T i hx
    _ = T'.G.dist w (T'.labels i.succ) := by
      rw [← dist_iso_eq T.tree e x (T.labels i.succ), he i.succ, e.apply_symm_apply]

private theorem remyGluRel_congr {T T' : LTree n} (e : T.G ≃g T'.G)
    (he : ∀ i, e (T.labels i) = T'.labels i) {x y : Fin T.m}
    (h : remyGluRel T x y) : remyGluRel T' (e x) (e y) := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact ⟨i, he i.succ, remyProjection_congr e he i⟩

private theorem eqvGen_remyGluRel_congr {T T' : LTree n} (e : T.G ≃g T'.G)
    (he : ∀ i, e (T.labels i) = T'.labels i) {x y : Fin T.m}
    (h : Relation.EqvGen (remyGluRel T) x y) :
    Relation.EqvGen (remyGluRel T') (e x) (e y) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (remyGluRel_congr e he h)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ hxy hyz => exact Relation.EqvGen.trans _ _ _ hxy hyz

private noncomputable def remyGluPointCongr {T T' : LTree n} (e : T.G ≃g T'.G)
    (he : ∀ i, e (T.labels i) = T'.labels i) : RemyGluPoint T ≃ RemyGluPoint T' where
  toFun := Quotient.map e (fun _ _ h => eqvGen_remyGluRel_congr e he h)
  invFun := Quotient.map e.symm (fun _ _ h => eqvGen_remyGluRel_congr e.symm (fun i => by
    rw [← he i]
    simp) h)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change toRemyGlu T (e.symm (e x)) = toRemyGlu T x
      rw [e.symm_apply_apply]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change toRemyGlu T' (e (e.symm x)) = toRemyGlu T' x
      rw [e.apply_symm_apply]

/-- A labelled isomorphism induces an equivalence commuting with the quotient maps. -/
theorem RemyGlu.exists_pointCongr {T T' : LTree n} (e : T.G ≃g T'.G)
    (he : ∀ i, e (T.labels i) = T'.labels i) :
    ∃ f : RemyGluPoint T ≃ RemyGluPoint T', ∀ x, f (toRemyGlu T x) = toRemyGlu T' (e x) :=
  ⟨remyGluPointCongr e he, fun _ => rfl⟩

private noncomputable def remyGluGraphCongr {T T' : LTree n} (e : T.G ≃g T'.G)
    (he : ∀ i, e (T.labels i) = T'.labels i) : remyGluGraph T ≃g remyGluGraph T' where
  toEquiv := remyGluPointCongr e he
  map_rel_iff' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        change (remyGluGraph T').Adj (toRemyGlu T' (e x)) (toRemyGlu T' (e y)) ↔
          (remyGluGraph T).Adj (toRemyGlu T x) (toRemyGlu T y)
        rw [remyGluGraph_adj_iff, remyGluGraph_adj_iff]
        constructor
        · rintro ⟨hne, u, v, huv, hu, hv⟩
          have hne' : toRemyGlu T x ≠ toRemyGlu T y := by
            intro hxy
            apply hne
            exact congrArg (remyGluPointCongr e he) hxy
          refine ⟨hne', e.symm u, e.symm v, e.symm.map_rel_iff.mpr huv, ?_, ?_⟩
          · apply (remyGluPointCongr e he).injective
            change toRemyGlu T' (e (e.symm u)) = toRemyGlu T' (e x)
            rw [e.apply_symm_apply]
            exact hu
          · apply (remyGluPointCongr e he).injective
            change toRemyGlu T' (e (e.symm v)) = toRemyGlu T' (e y)
            rw [e.apply_symm_apply]
            exact hv
        · rintro ⟨hne, u, v, huv, hu, hv⟩
          refine ⟨(remyGluPointCongr e he).injective.ne hne,
            e u, e v, e.map_rel_iff.mpr huv, ?_, ?_⟩
          · exact congrArg (remyGluPointCongr e he) hu
          · exact congrArg (remyGluPointCongr e he) hv

/-- Labelled-isomorphic trees have isomorphic glued graphs. -/
theorem remyGluGraph_congr {T T' : LTree n} (h : T ≈ T') :
    Nonempty (remyGluGraph T ≃g remyGluGraph T') := by
  obtain ⟨⟨e, he⟩⟩ := h
  exact ⟨remyGluGraphCongr e he⟩

/-- The observed `Glu` of a Marchal state: the isomorphism class of the simplified glued
graph. -/
noncomputable def remyGluClass : State n → GraphIsoClass :=
  Quotient.lift (fun T => graphIsoClass (remyGluGraph T)) fun _ _ h =>
    (graphIsoClass_eq_iff _ _).2 (remyGluGraph_congr h)

/-- `remyGluClass` on a representative. -/
@[simp] theorem remyGluClass_mk (T : LTree n) :
    remyGluClass (⟦T⟧ : State n) = graphIsoClass (remyGluGraph T) := by
  rfl

end BGW.Looptrees
