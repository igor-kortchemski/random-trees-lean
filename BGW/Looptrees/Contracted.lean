/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.Discrete
public import BGW.Tree.AttachedForestHeight
public import Mathlib.Topology.MetricSpace.GromovHausdorff

import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

/-!
# The contracted discrete looptree

Last-child chains of `Loop′(τ)` are contracted to points. The simplified quotient graph is
connected and finite, its quotient map is nonexpanding, and its fibres have diameter at most the
edge-based tree height. The induced quotient correspondence proves the [CurienKortchemski2015]
Gromov–Hausdorff bound.
-/

@[expose] public section

namespace BGW.Looptrees

/-- A directed parent-to-last-child step in `τ`. The positivity premise excludes the
formula's truncated-subtraction junk value at a leaf. -/
def lastChildRel (τ : BGW.PlaneTree) (x y : LoopPrimePoint τ) : Prop :=
  0 < childCount τ x.val.1 ∧
    y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1]

/-- The setoid whose classes are precisely last-child chains. -/
def lastChildSetoid (τ : BGW.PlaneTree) : Setoid (LoopPrimePoint τ) :=
  Relation.EqvGen.setoid (lastChildRel τ)

/-- Points of the contracted discrete looptree. -/
def ContractedLoopPoint (τ : BGW.PlaneTree) : Type :=
  Quotient (lastChildSetoid τ)

/-- The canonical quotient map on looptree vertices. -/
def toContracted (τ : BGW.PlaneTree) : LoopPrimePoint τ → ContractedLoopPoint τ :=
  Quotient.mk (lastChildSetoid τ)

/-- Every contracted point has a vertex representative. -/
theorem toContracted_surjective (τ : BGW.PlaneTree) :
    Function.Surjective (toContracted τ) := by
  intro a
  exact Quotient.exists_rep a

/-- Equality in the quotient is precisely the equivalence closure of last-child steps. -/
theorem toContracted_eq_iff (τ : BGW.PlaneTree) (x y : LoopPrimePoint τ) :
    toContracted τ x = toContracted τ y ↔ Relation.EqvGen (lastChildRel τ) x y := by
  exact Quotient.eq

/-- A parent and its last child are joined by an edge of `loopPrimeGraph`. -/
theorem loopPrimeGraph_adj_of_lastChildRel {τ : BGW.PlaneTree} {x y : LoopPrimePoint τ}
    (h : lastChildRel τ x y) : (loopPrimeGraph τ).Adj x y := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inr h))⟩
  intro hxy
  subst y
  have hlen := congrArg List.length h.2
  simp at hlen

/-- The simplified quotient graph of `loopPrimeGraph τ`. Quotient adjacency requires an
edge between some representatives and two distinct image classes. -/
def contractedGraph (τ : BGW.PlaneTree) : SimpleGraph (ContractedLoopPoint τ) :=
  (loopPrimeGraph τ).map (toContracted τ)

/-- Characterization of contracted adjacency by representative edges. -/
theorem contractedGraph_adj_iff (τ : BGW.PlaneTree) (a b : ContractedLoopPoint τ) :
    (contractedGraph τ).Adj a b ↔
      a ≠ b ∧ ∃ x y : LoopPrimePoint τ, (loopPrimeGraph τ).Adj x y ∧
        toContracted τ x = a ∧ toContracted τ y = b := by
  exact SimpleGraph.map_adj' _ _ a b

private theorem reachable_toContracted {τ : BGW.PlaneTree} {x y : LoopPrimePoint τ}
    (h : (loopPrimeGraph τ).Reachable x y) :
    (contractedGraph τ).Reachable (toContracted τ x) (toContracted τ y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons u v w huv p ih =>
    by_cases heq : toContracted τ u = toContracted τ v
    · rw [heq]
      exact ih
    · have hadj : (contractedGraph τ).Adj (toContracted τ u) (toContracted τ v) :=
        (contractedGraph_adj_iff τ _ _).2 ⟨heq, u, v, huv, rfl, rfl⟩
      exact hadj.reachable.trans ih

/-- Contraction preserves connectedness. The vertex map need not be a `SimpleGraph.Hom`: in a
two-vertex unary tree it collapses the edge. Source walks project to quotient walks after deleting
collapsed steps. Surjectivity supplies representatives, and the root supplies nonemptiness. -/
theorem contractedGraph_connected (τ : BGW.PlaneTree) :
    (contractedGraph τ).Connected := by
  let r : LoopPrimePoint τ := ⟨⟨[], BGW.PlaneTree.isVertex_nil τ⟩⟩
  refine { preconnected := ?_, nonempty := ⟨toContracted τ r⟩ }
  intro a b
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  exact reachable_toContracted (loopPrimeGraph_connected τ x y)

/-- The contracted carrier is finite, using a surjection from the finite vertex carrier. -/
noncomputable instance ContractedLoopPoint.instFinite (τ : BGW.PlaneTree) :
    Finite (ContractedLoopPoint τ) :=
  Finite.of_surjective (toContracted τ) (toContracted_surjective τ)

/-- The contracted carrier is nonempty because `LoopPrimePoint τ` contains the root. -/
instance ContractedLoopPoint.instNonempty (τ : BGW.PlaneTree) :
    Nonempty (ContractedLoopPoint τ) :=
  (nonempty_quotient_iff (lastChildSetoid τ)).2 inferInstance

/-- The graph metric on the contracted discrete looptree. -/
noncomputable instance ContractedLoopPoint.instMetricSpace (τ : BGW.PlaneTree) :
    MetricSpace (ContractedLoopPoint τ) :=
  (contractedGraph_connected τ).metricSpace

/-- The contracted metric is the real cast of contracted graph distance. -/
theorem dist_contracted_eq (τ : BGW.PlaneTree) (a b : ContractedLoopPoint τ) :
    dist a b = ((contractedGraph τ).dist a b : ℝ) := by
  rfl

/-- The quotient map is 1-Lipschitz for the graph metrics: `dist` on `LoopPrimePoint τ` is the
real-cast `loopPrimeGraph τ` distance (`LoopPrimePoint.instMetricSpace`), and `dist` on
`ContractedLoopPoint τ` is the `contractedGraph τ` distance. -/
theorem dist_toContracted_le (τ : BGW.PlaneTree) (x y : LoopPrimePoint τ) :
    dist (toContracted τ x) (toContracted τ y) ≤ dist x y := by
  have hstep : ∀ u v : LoopPrimePoint τ, (loopPrimeGraph τ).Adj u v →
      |dist (toContracted τ x) (toContracted τ u) -
        dist (toContracted τ x) (toContracted τ v)| ≤ 1 := by
    intro u v huv
    by_cases heq : toContracted τ u = toContracted τ v
    · simp [heq]
    · have hadj : (contractedGraph τ).Adj (toContracted τ u) (toContracted τ v) :=
        (contractedGraph_adj_iff τ _ _).2 ⟨heq, u, v, huv, rfl, rfl⟩
      have hd : dist (toContracted τ u) (toContracted τ v) = 1 := by
        rw [dist_contracted_eq, SimpleGraph.dist_eq_one_iff_adj.mpr hadj, Nat.cast_one]
      have hd' : dist (toContracted τ v) (toContracted τ u) = 1 := by
        rw [dist_comm]
        exact hd
      rw [abs_sub_le_iff]
      constructor <;>
        linarith [dist_triangle (toContracted τ x) (toContracted τ u) (toContracted τ v),
          dist_triangle (toContracted τ x) (toContracted τ v) (toContracted τ u)]
  have h := (loopPrimeGraph_connected τ x y).abs_sub_le_dist hstep
  rw [dist_loopPrime_eq]
  simpa [abs_of_nonneg dist_nonneg] using h

private theorem lastChildRel_right_unique (τ : BGW.PlaneTree) :
    Relator.RightUnique (lastChildRel τ) := by
  intro x y z hxy hxz
  apply LoopPrimePoint.ext
  apply Subtype.ext
  exact hxy.2.trans hxz.2.symm

private theorem lastChildRel_left_unique (τ : BGW.PlaneTree) :
    Relator.LeftUnique (lastChildRel τ) := by
  intro x y z hxz hyz
  apply LoopPrimePoint.ext
  apply Subtype.ext
  have heq := hxz.2.symm.trans hyz.2
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_singleton] at hlen
  exact List.append_inj_left heq (by omega)

private theorem common_ancestor_of_reflTransGen {τ : BGW.PlaneTree} {x y z : LoopPrimePoint τ}
    (hxz : Relation.ReflTransGen (lastChildRel τ) x z)
    (hyz : Relation.ReflTransGen (lastChildRel τ) y z) :
    Relation.ReflTransGen (lastChildRel τ) x y ∨
      Relation.ReflTransGen (lastChildRel τ) y x := by
  induction hxz generalizing y with
  | refl => exact Or.inr hyz
  | @tail w z hxw hwz ih =>
    rcases hyz.cases_tail with rfl | ⟨v, hyv, hvz⟩
    · exact Or.inl (hxw.tail hwz)
    · have hwv : w = v := lastChildRel_left_unique τ hwz hvz
      subst v
      exact ih hyv

private theorem exists_common_ancestor_of_eqvGen {τ : BGW.PlaneTree} {x y : LoopPrimePoint τ}
    (h : Relation.EqvGen (lastChildRel τ) x y) :
    ∃ z : LoopPrimePoint τ, Relation.ReflTransGen (lastChildRel τ) z x ∧
      Relation.ReflTransGen (lastChildRel τ) z y := by
  induction h with
  | rel x y h => exact ⟨x, .refl, .single h⟩
  | refl x => exact ⟨x, .refl, .refl⟩
  | symm x y h ih =>
    obtain ⟨z, hzx, hzy⟩ := ih
    exact ⟨z, hzy, hzx⟩
  | trans x y z hxy hyz ihx ihy =>
    obtain ⟨a, hax, hay⟩ := ihx
    obtain ⟨b, hby, hbz⟩ := ihy
    rcases common_ancestor_of_reflTransGen hay hby with hab | hba
    · exact ⟨a, hax, hab.trans hbz⟩
    · exact ⟨b, hba.trans hax, hbz⟩

private theorem length_le_of_reflTransGen {τ : BGW.PlaneTree} {x y : LoopPrimePoint τ}
    (h : Relation.ReflTransGen (lastChildRel τ) x y) : x.val.1.length ≤ y.val.1.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | @tail y z hxy hyz ih =>
    have hlen : z.val.1.length = y.val.1.length + 1 := by
      rw [hyz.2]
      simp
    omega

private theorem dist_le_length_sub_of_reflTransGen {τ : BGW.PlaneTree}
    {x y : LoopPrimePoint τ} (h : Relation.ReflTransGen (lastChildRel τ) x y) :
    (loopPrimeGraph τ).dist x y ≤ y.val.1.length - x.val.1.length := by
  induction h with
  | refl => simp
  | @tail y z hxy hyz ih =>
    have htriangle : (loopPrimeGraph τ).dist x z ≤
        (loopPrimeGraph τ).dist x y + (loopPrimeGraph τ).dist y z :=
      (loopPrimeGraph_connected τ).dist_triangle
    have hstep : (loopPrimeGraph τ).dist y z = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (loopPrimeGraph_adj_of_lastChildRel hyz)
    have hlen : z.val.1.length = y.val.1.length + 1 := by
      rw [hyz.2]
      simp
    have hxylen := length_le_of_reflTransGen hxy
    omega

/-- Two representatives of one last-child-chain class are at distance at most the tree height.
Here `τ.treeHeight` is the maximum vertex depth, so the bound also covers `x = y` and singleton
classes, where it reads `0 ≤ treeHeight τ`. -/
theorem dist_le_treeHeight_of_toContracted_eq (τ : BGW.PlaneTree)
    {x y : LoopPrimePoint τ} (h : toContracted τ x = toContracted τ y) :
    dist x y ≤ (τ.treeHeight : ℝ) := by
  obtain ⟨z, hzx, hzy⟩ := exists_common_ancestor_of_eqvGen ((toContracted_eq_iff τ x y).1 h)
  rcases Relation.ReflTransGen.total_of_right_unique (lastChildRel_right_unique τ) hzx hzy with
    hxy | hyx
  · have hd := (dist_le_length_sub_of_reflTransGen hxy).trans
      ((Nat.sub_le _ _).trans (BGW.PlaneTree.vertex_length_le_treeHeight y.val.property))
    rw [dist_loopPrime_eq]
    exact_mod_cast hd
  · have hd := (dist_le_length_sub_of_reflTransGen hyx).trans
      ((Nat.sub_le _ _).trans (BGW.PlaneTree.vertex_length_le_treeHeight x.val.property))
    rw [dist_loopPrime_eq, SimpleGraph.dist_comm]
    exact_mod_cast hd



private theorem prefix_of_reflTransGen {τ : BGW.PlaneTree} {x y : LoopPrimePoint τ}
    (h : Relation.ReflTransGen (lastChildRel τ) x y) : x.val.1 <+: y.val.1 := by
  induction h with
  | refl => exact List.prefix_rfl
  | @tail y z hxy hyz ih =>
    exact ih.trans (hyz.2 ▸ List.prefix_append _ _)

private theorem prefix_of_toContracted_eq_of_length_lt {τ : BGW.PlaneTree}
    {x y : LoopPrimePoint τ} (h : toContracted τ y = toContracted τ x)
    (hlen : y.val.1.length < x.val.1.length) : y.val.1 <+: x.val.1 := by
  obtain ⟨z, hzy, hzx⟩ := exists_common_ancestor_of_eqvGen ((toContracted_eq_iff τ y x).1 h)
  rcases Relation.ReflTransGen.total_of_right_unique (lastChildRel_right_unique τ) hzy hzx with
    hyx | hxy
  · exact prefix_of_reflTransGen hyx
  · exact False.elim ((Nat.not_le_of_lt hlen) (length_le_of_reflTransGen hxy))

private theorem dist_le_length_sub_of_toContracted_eq {τ : BGW.PlaneTree}
    {x y : LoopPrimePoint τ} (h : toContracted τ x = toContracted τ y)
    (hlen : x.val.1.length ≤ y.val.1.length) :
    (loopPrimeGraph τ).dist x y ≤ y.val.1.length - x.val.1.length := by
  obtain ⟨z, hzx, hzy⟩ := exists_common_ancestor_of_eqvGen ((toContracted_eq_iff τ x y).1 h)
  rcases Relation.ReflTransGen.total_of_right_unique (lastChildRel_right_unique τ) hzx hzy with
    hxy | hyx
  · exact dist_le_length_sub_of_reflTransGen hxy
  · have hyx' := length_le_of_reflTransGen hyx
    have hzero : x = y := by
      apply LoopPrimePoint.ext
      apply Subtype.ext
      exact ((prefix_of_reflTransGen hyx).eq_of_length_le (by omega)).symm
    subst y
    simp

private theorem dist_le_depth_add_depth_of_toContracted_eq {τ : BGW.PlaneTree}
    {x y : LoopPrimePoint τ} (h : toContracted τ x = toContracted τ y) :
    (loopPrimeGraph τ).dist x y ≤ x.val.1.length + y.val.1.length := by
  rcases le_total x.val.1.length y.val.1.length with hxy | hyx
  · exact (dist_le_length_sub_of_toContracted_eq h hxy).trans (by omega)
  · rw [SimpleGraph.dist_comm]
    exact (dist_le_length_sub_of_toContracted_eq h.symm hyx).trans (by omega)

private theorem exists_fibre_walk_of_eqvGen {τ : BGW.PlaneTree} {x y : LoopPrimePoint τ}
    (h : Relation.EqvGen (lastChildRel τ) x y) :
    ∃ p : (loopPrimeGraph τ).Walk x y,
      ∀ z ∈ p.support, toContracted τ z = toContracted τ x := by
  induction h with
  | rel x y h =>
    have hxy : toContracted τ x = toContracted τ y := (toContracted_eq_iff τ x y).2 (.rel _ _ h)
    refine ⟨(loopPrimeGraph_adj_of_lastChildRel h).toWalk, ?_⟩
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · rfl
    · exact hxy.symm
  | refl x => exact ⟨.nil, by simp⟩
  | symm x y h ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.reverse, ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact (hp z hz).trans ((toContracted_eq_iff τ x y).2 h)
  | trans x y z hxy hyz ihx ihy =>
    obtain ⟨p, hp⟩ := ihx
    obtain ⟨q, hq⟩ := ihy
    have hxy' : toContracted τ x = toContracted τ y := (toContracted_eq_iff τ x y).2 hxy
    refine ⟨p.append q, ?_⟩
    intro w hw
    rw [SimpleGraph.Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw
    · exact hp w hw
    · exact (hq w hw).trans hxy'.symm

private theorem exists_fibre_walk {τ : BGW.PlaneTree} {x y : LoopPrimePoint τ}
    (h : toContracted τ x = toContracted τ y) :
    ∃ p : (loopPrimeGraph τ).Walk x y,
      ∀ z ∈ p.support, toContracted τ z = toContracted τ x :=
  exists_fibre_walk_of_eqvGen ((toContracted_eq_iff τ x y).1 h)

private theorem lift_contracted_walk {τ : BGW.PlaneTree} {a b : ContractedLoopPoint τ}
    (p : (contractedGraph τ).Walk a b) (x y : LoopPrimePoint τ)
    (hx : toContracted τ x = a) (hy : toContracted τ y = b) :
    ∃ w : (loopPrimeGraph τ).Walk x y,
      ∀ z ∈ w.support, toContracted τ z ∈ p.support := by
  induction p generalizing x with
  | nil =>
    obtain ⟨w, hw⟩ := exists_fibre_walk (hx.trans hy.symm)
    exact ⟨w, by simpa [← hx] using hw⟩
  | @cons a b c hab p ih =>
    obtain ⟨hne, u, v, huv, hu, hv⟩ := (contractedGraph_adj_iff τ a b).1 hab
    obtain ⟨wxu, hwxu⟩ := exists_fibre_walk (hx.trans hu.symm)
    obtain ⟨wvy, hwvy⟩ := ih v hv hy
    refine ⟨wxu.append (huv.toWalk.append wvy), ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · have hza := (hwxu z hz).trans hx
      simp [hza]
    · rw [SimpleGraph.Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · simp at hz
        rcases hz with rfl | rfl
        · simp [hu]
        · simp [hv]
      · exact List.mem_cons_of_mem _ (hwvy z hz)


private theorem length_le_add_one_of_adj {τ : BGW.PlaneTree} {x y : LoopPrimePoint τ}
    (h : (loopPrimeGraph τ).Adj x y) : y.val.1.length ≤ x.val.1.length + 1 := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · rcases h with ⟨p, a, hx, hy⟩ | hy | hy
    · rw [hx, hy]
      simp
    · rw [hy]
      simp
    · rw [hy.2]
      simp
  · rcases h with ⟨p, a, hy, hx⟩ | hx | hx
    · rw [hx, hy]
      simp
    · rw [hx]
      simp only [List.length_append, List.length_singleton]
      omega
    · rw [hx.2]
      simp only [List.length_append, List.length_singleton]
      omega

private theorem prefix_of_adj_of_prefix_of_length_lt {τ : BGW.PlaneTree}
    {x y z : LoopPrimePoint τ} (h : (loopPrimeGraph τ).Adj x z)
    (hy : y.val.1 <+: x.val.1) (hlen : y.val.1.length < x.val.1.length) :
    y.val.1 <+: z.val.1 := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · rcases h with ⟨p, a, hx, hz⟩ | hz | hz
    · have hp : p <+: x.val.1 := by rw [hx]; exact List.prefix_append _ _
      have hxlen : x.val.1.length = p.length + 1 := by rw [hx]; simp
      have hyp : y.val.1 <+: p := List.prefix_of_prefix_length_le hy hp (by omega)
      rw [hz]
      exact hyp.trans (List.prefix_append _ _)
    · rw [hz]
      exact hy.trans (List.prefix_append _ _)
    · rw [hz.2]
      exact hy.trans (List.prefix_append _ _)
  · rcases h with ⟨p, a, hz, hx⟩ | hx | hx
    · have hp : p <+: x.val.1 := by rw [hx]; exact List.prefix_append _ _
      have hxlen : x.val.1.length = p.length + 1 := by rw [hx]; simp
      have hyp : y.val.1 <+: p := List.prefix_of_prefix_length_le hy hp (by omega)
      rw [hz]
      exact hyp.trans (List.prefix_append _ _)
    · have hp : z.val.1 <+: x.val.1 := by rw [hx]; exact List.prefix_append _ _
      have hxlen : x.val.1.length = z.val.1.length + 1 := by rw [hx]; simp
      exact List.prefix_of_prefix_length_le hy hp (by omega)
    · have hp : z.val.1 <+: x.val.1 := by rw [hx.2]; exact List.prefix_append _ _
      have hxlen : x.val.1.length = z.val.1.length + 1 := by rw [hx.2]; simp
      exact List.prefix_of_prefix_length_le hy hp (by omega)

private theorem mem_support_of_walk_of_prefix {τ : BGW.PlaneTree} {x y z : LoopPrimePoint τ}
    (p : (loopPrimeGraph τ).Walk x z) (hy : y.val.1 <+: x.val.1)
    (hylen : y.val.1.length < x.val.1.length) (hzlen : z.val.1.length ≤ y.val.1.length) :
    y ∈ p.support := by
  induction p with
  | nil => omega
  | @cons x w z hxw p ih =>
    have hyw : y.val.1 <+: w.val.1 := prefix_of_adj_of_prefix_of_length_lt hxw hy hylen
    by_cases hwy : w = y
    · subst w
      simp
    · have hywlen : y.val.1.length < w.val.1.length := by
        have hle := hyw.length_le
        by_contra hnot
        apply hwy
        apply LoopPrimePoint.ext
        apply Subtype.ext
        exact (hyw.eq_of_length_le (by omega)).symm
      exact List.mem_cons_of_mem _ (ih hyw hywlen hzlen)

private theorem mem_support_of_contracted_walk_of_prefix {τ : BGW.PlaneTree}
    {a c : ContractedLoopPoint τ} (p : (contractedGraph τ).Walk a c)
    (x y z : LoopPrimePoint τ) (hx : toContracted τ x = a) (hz : toContracted τ z = c)
    (hy : y.val.1 <+: x.val.1) (hylen : y.val.1.length < x.val.1.length)
    (hzlen : z.val.1.length ≤ y.val.1.length) : toContracted τ y ∈ p.support := by
  obtain ⟨w, hw⟩ := lift_contracted_walk p x z hx hz
  exact hw y (mem_support_of_walk_of_prefix w hy hylen hzlen)

private theorem dist_add_le_dist_of_prefix {τ : BGW.PlaneTree}
    (x y z : LoopPrimePoint τ) (hy : y.val.1 <+: x.val.1)
    (hylen : y.val.1.length < x.val.1.length) (hzlen : z.val.1.length ≤ y.val.1.length) :
    (contractedGraph τ).dist (toContracted τ x) (toContracted τ y) +
      (contractedGraph τ).dist (toContracted τ y) (toContracted τ z) ≤
        (contractedGraph τ).dist (toContracted τ x) (toContracted τ z) := by
  obtain ⟨p, hp⟩ := (contractedGraph_connected τ).exists_walk_length_eq_dist
    (toContracted τ x) (toContracted τ z)
  have hmem := mem_support_of_contracted_walk_of_prefix p x y z rfl rfl hy hylen hzlen
  obtain ⟨q, r, hqr⟩ := p.mem_support_iff_exists_append.1 hmem
  have hq := (contractedGraph τ).dist_le q
  have hr := (contractedGraph τ).dist_le r
  rw [hqr, SimpleGraph.Walk.length_append] at hp
  omega



private theorem prefix_of_adj_of_length_lt {τ : BGW.PlaneTree} {x y : LoopPrimePoint τ}
    (h : (loopPrimeGraph τ).Adj x y) (hlen : x.val.1.length < y.val.1.length) :
    x.val.1 <+: y.val.1 := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · rcases h with ⟨p, a, hx, hy⟩ | hy | hy
    · rw [hx, hy] at hlen
      simp at hlen
    · rw [hy]
      exact List.prefix_append _ _
    · rw [hy.2]
      exact List.prefix_append _ _
  · rcases h with ⟨p, a, hy, hx⟩ | hx | hx
    · rw [hx, hy] at hlen
      simp at hlen
    · rw [hx] at hlen
      simp at hlen
    · rw [hx.2] at hlen
      simp at hlen

private theorem exists_minimal_fibre_rep (τ : BGW.PlaneTree) (y : LoopPrimePoint τ) :
    ∃ z : LoopPrimePoint τ, toContracted τ z = toContracted τ y ∧
      ∀ u : LoopPrimePoint τ, toContracted τ u = toContracted τ y →
        z.val.1.length ≤ u.val.1.length := by
  classical
  let S : Set ℕ := {n | ∃ z : LoopPrimePoint τ,
    toContracted τ z = toContracted τ y ∧ z.val.1.length = n}
  have hne : S.Nonempty := ⟨y.val.1.length, y, rfl, rfl⟩
  obtain ⟨z, hzq, hzlen⟩ := Nat.find_spec hne
  refine ⟨z, hzq, ?_⟩
  intro u hu
  rw [hzlen]
  exact Nat.find_le (show u.val.1.length ∈ S from ⟨u, hu, rfl⟩)

private theorem exists_first_step_length_le {τ : BGW.PlaneTree} {x y : LoopPrimePoint τ}
    (hne : toContracted τ x ≠ toContracted τ y) (hlen : x.val.1.length ≤ y.val.1.length)
    (hmin : ∀ u : LoopPrimePoint τ, toContracted τ u = toContracted τ y →
      y.val.1.length ≤ u.val.1.length) :
    ∃ b : ContractedLoopPoint τ, ∃ u v : LoopPrimePoint τ,
      (contractedGraph τ).Adj (toContracted τ y) b ∧
        toContracted τ u = toContracted τ y ∧ toContracted τ v = b ∧
        (loopPrimeGraph τ).Adj u v ∧ u.val.1.length ≤ y.val.1.length ∧
        v.val.1.length ≤ u.val.1.length ∧
        (contractedGraph τ).dist b (toContracted τ x) + 1 =
          (contractedGraph τ).dist (toContracted τ y) (toContracted τ x) := by
  obtain ⟨p, hp⟩ := (contractedGraph_connected τ).exists_walk_length_eq_dist
    (toContracted τ y) (toContracted τ x)
  have hpos : 0 < (contractedGraph τ).dist (toContracted τ y) (toContracted τ x) :=
    (contractedGraph_connected τ).pos_dist_of_ne hne.symm
  have hnil : ¬p.Nil := by
    intro h
    have hz : p.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.2 h
    omega
  have hab := p.adj_snd hnil
  obtain ⟨hb, u, v, huv, hu, hv⟩ := (contractedGraph_adj_iff τ _ _).1 hab
  have htri := (contractedGraph_connected τ).dist_triangle
    (u := toContracted τ y) (v := p.snd) (w := toContracted τ x)
  have hbd : (contractedGraph τ).dist (toContracted τ y) (p.snd) = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr hab
  have hple := (contractedGraph τ).dist_le p.tail
  have hplen : p.tail.length + 1 =
      (contractedGraph τ).dist (toContracted τ y) (toContracted τ x) :=
    (p.length_tail_add_one hnil).trans hp
  have hdist : (contractedGraph τ).dist (p.snd) (toContracted τ x) + 1 =
      (contractedGraph τ).dist (toContracted τ y) (toContracted τ x) := by
    omega
  have hulen : u.val.1.length ≤ y.val.1.length := by
    by_contra hnle
    have hulen : y.val.1.length < u.val.1.length := by omega
    have hyu : y.val.1 <+: u.val.1 :=
      prefix_of_toContracted_eq_of_length_lt hu.symm hulen
    have hyv : y.val.1 <+: v.val.1 := prefix_of_adj_of_prefix_of_length_lt huv hyu hulen
    have hvlen : y.val.1.length < v.val.1.length := by
      have hlo := length_le_add_one_of_adj huv.symm
      by_contra hn
      have hyveq : y.val.1 = v.val.1 := hyv.eq_of_length_le (by omega)
      have hyv' : y = v := LoopPrimePoint.ext (Subtype.ext hyveq)
      apply hb
      rw [← hv, ← hyv']
    have hsplit := dist_add_le_dist_of_prefix v y x hyv hvlen hlen
    rw [hv] at hsplit
    have hbd' : (contractedGraph τ).dist (p.snd) (toContracted τ y) = 1 := by
      rw [SimpleGraph.dist_comm]
      exact hbd
    omega
  have huy : u = y := by
    have hd := dist_le_length_sub_of_toContracted_eq hu hulen
    have hd0 : (loopPrimeGraph τ).dist u y = 0 := by
      have hym := hmin u hu
      omega
    exact ((loopPrimeGraph_connected τ).dist_eq_zero_iff).1 hd0
  refine ⟨p.snd, u, v, hab, hu, hv, huv, hulen, ?_, hdist⟩
  by_contra hnle
  have hvgt : u.val.1.length < v.val.1.length := by omega
  have hyv : y.val.1 <+: v.val.1 := by
    rw [← huy]
    exact prefix_of_adj_of_length_lt huv hvgt
  have hvlen : y.val.1.length < v.val.1.length := by
    rw [← huy]
    exact hvgt
  have hsplit := dist_add_le_dist_of_prefix v y x hyv hvlen hlen
  rw [hv] at hsplit
  have hbd' : (contractedGraph τ).dist p.snd (toContracted τ y) = 1 := by
    rw [SimpleGraph.dist_comm]
    exact hbd
  omega

private theorem sourceDist_le_contractedDist_add_depths (τ : BGW.PlaneTree) :
    ∀ n : ℕ, ∀ x y : LoopPrimePoint τ,
      (contractedGraph τ).dist (toContracted τ x) (toContracted τ y) ≤ n →
      (loopPrimeGraph τ).dist x y ≤
        (contractedGraph τ).dist (toContracted τ x) (toContracted τ y) +
          x.val.1.length + y.val.1.length := by
  intro n
  induction n with
  | zero =>
    intro x y hxy
    have hzero : (contractedGraph τ).dist (toContracted τ x) (toContracted τ y) = 0 :=
      Nat.eq_zero_of_le_zero hxy
    have hq : toContracted τ x = toContracted τ y :=
      ((contractedGraph_connected τ).dist_eq_zero_iff).1 hzero
    rw [hzero]
    simpa using dist_le_depth_add_depth_of_toContracted_eq hq
  | succ n ih =>
    have ordered : ∀ x y : LoopPrimePoint τ, x.val.1.length ≤ y.val.1.length →
        (∀ u : LoopPrimePoint τ, toContracted τ u = toContracted τ y →
          y.val.1.length ≤ u.val.1.length) →
        (contractedGraph τ).dist (toContracted τ x) (toContracted τ y) ≤ n + 1 →
        (loopPrimeGraph τ).dist x y ≤
          (contractedGraph τ).dist (toContracted τ x) (toContracted τ y) +
            x.val.1.length + y.val.1.length := by
      intro x y hlen hmin hxy
      by_cases hq : toContracted τ x = toContracted τ y
      · have hbase := dist_le_depth_add_depth_of_toContracted_eq hq
        omega
      · obtain ⟨b, u, v, hab, hu, hv, huv, hulen, hvlen, hdist⟩ :=
          exists_first_step_length_le hq hlen hmin
        rw [SimpleGraph.dist_comm] at hxy
        have hnext : (contractedGraph τ).dist (toContracted τ v) (toContracted τ x) ≤ n := by
          rw [hv]
          omega
        have hrec := ih v x hnext
        have hyu : (loopPrimeGraph τ).dist y u ≤ y.val.1.length - u.val.1.length := by
          rw [SimpleGraph.dist_comm]
          exact dist_le_length_sub_of_toContracted_eq hu hulen
        have huv' : (loopPrimeGraph τ).dist u v = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr huv
        have htri₁ := (loopPrimeGraph_connected τ).dist_triangle
          (u := y) (v := u) (w := x)
        have htri₂ := (loopPrimeGraph_connected τ).dist_triangle
          (u := u) (v := v) (w := x)
        rw [hv] at hrec
        rw [SimpleGraph.dist_comm (G := loopPrimeGraph τ),
          SimpleGraph.dist_comm (G := contractedGraph τ)]
        omega
    intro x y hxy
    obtain ⟨w, hwq, hwmin⟩ := exists_minimal_fibre_rep τ x
    obtain ⟨z, hzq, hzmin⟩ := exists_minimal_fibre_rep τ y
    have hwxlen := hwmin x rfl
    have hzylen := hzmin y rfl
    have hxw : (loopPrimeGraph τ).dist x w ≤ x.val.1.length - w.val.1.length := by
      rw [SimpleGraph.dist_comm]
      exact dist_le_length_sub_of_toContracted_eq hwq hwxlen
    have hzy : (loopPrimeGraph τ).dist z y ≤ y.val.1.length - z.val.1.length :=
      dist_le_length_sub_of_toContracted_eq hzq hzylen
    have hordered : (loopPrimeGraph τ).dist w z ≤
        (contractedGraph τ).dist (toContracted τ w) (toContracted τ z) +
          w.val.1.length + z.val.1.length := by
      have hqnext : (contractedGraph τ).dist (toContracted τ w) (toContracted τ z) ≤
          n + 1 := by rw [hwq, hzq]; exact hxy
      rcases le_total w.val.1.length z.val.1.length with hwz | hzw
      · exact ordered w z hwz (fun u hu => hzmin u (hzq ▸ hu)) hqnext
      · have hqnext' : (contractedGraph τ).dist (toContracted τ z) (toContracted τ w) ≤
            n + 1 := by rw [SimpleGraph.dist_comm]; exact hqnext
        have h := ordered z w hzw (fun u hu => hwmin u (hwq ▸ hu)) hqnext'
        calc
          (loopPrimeGraph τ).dist w z = (loopPrimeGraph τ).dist z w :=
            SimpleGraph.dist_comm
          _ ≤ (contractedGraph τ).dist (toContracted τ z) (toContracted τ w) +
              z.val.1.length + w.val.1.length := h
          _ = (contractedGraph τ).dist (toContracted τ w) (toContracted τ z) +
              w.val.1.length + z.val.1.length := by
            rw [SimpleGraph.dist_comm]
            omega
    rw [hwq, hzq] at hordered
    have htri₁ := (loopPrimeGraph_connected τ).dist_triangle
      (u := x) (v := w) (w := y)
    have htri₂ := (loopPrimeGraph_connected τ).dist_triangle
      (u := w) (v := z) (w := y)
    omega

private theorem sourceDist_le_contractedDist_add_two_mul_treeHeight (τ : BGW.PlaneTree)
    (x y : LoopPrimePoint τ) :
    (loopPrimeGraph τ).dist x y ≤
      (contractedGraph τ).dist (toContracted τ x) (toContracted τ y) + 2 * τ.treeHeight := by
  have h := sourceDist_le_contractedDist_add_depths τ
    ((contractedGraph τ).dist (toContracted τ x) (toContracted τ y)) x y (Nat.le_refl _)
  have hx := BGW.PlaneTree.vertex_length_le_treeHeight x.val.property
  have hy := BGW.PlaneTree.vertex_length_le_treeHeight y.val.property
  omega


private theorem dist_le_contracted_add_two_mul_treeHeight (τ : BGW.PlaneTree)
    (x y : LoopPrimePoint τ) :
    dist x y ≤ dist (toContracted τ x) (toContracted τ y) + 2 * (τ.treeHeight : ℝ) := by
  rw [dist_loopPrime_eq, dist_contracted_eq]
  exact_mod_cast sourceDist_le_contractedDist_add_two_mul_treeHeight τ x y

/-- The canonical correspondence has distortion at most twice the tree height. Together with
`dist_toContracted_le`, this controls both sides of the metric quotient comparison. -/
theorem toContracted_distortion_le_two_mul_treeHeight (τ : BGW.PlaneTree)
    (x y : LoopPrimePoint τ) :
    |dist x y - dist (toContracted τ x) (toContracted τ y)| ≤
      2 * (τ.treeHeight : ℝ) := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [dist_le_contracted_add_two_mul_treeHeight τ x y]
  · linarith [dist_toContracted_le τ x y]


/-- The critical-case `2H` display in the proof of `thm:scalingperco` in
[CurienKortchemski2015], with `H = τ.treeHeight` the edge-based tree height. -/
theorem ghDist_loopPrime_contracted_le (τ : BGW.PlaneTree) :
    GromovHausdorff.ghDist (LoopPrimePoint τ) (ContractedLoopPoint τ) ≤
      2 * (τ.treeHeight : ℝ) := by
  have hgh := GromovHausdorff.ghDist_le_of_approx_subsets
    (s := Set.univ) (fun x : (Set.univ : Set (LoopPrimePoint τ)) => toContracted τ x.1)
    (ε₁ := 0) (ε₂ := 2 * (τ.treeHeight : ℝ)) (ε₃ := 0) (by
      intro x
      exact ⟨x, Set.mem_univ _, by simp⟩) (by
      intro a
      obtain ⟨x, rfl⟩ := toContracted_surjective τ a
      exact ⟨⟨x, Set.mem_univ _⟩, by simp⟩) (by
      intro x y
      exact toContracted_distortion_le_two_mul_treeHeight τ x.1 y.1)
  have hH : 0 ≤ (τ.treeHeight : ℝ) := Nat.cast_nonneg _
  linarith

end BGW.Looptrees
