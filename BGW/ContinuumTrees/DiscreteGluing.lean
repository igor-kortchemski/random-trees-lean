/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Gluing
public import BGW.Graph.Distance
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import all BGW.ContinuumTrees.DiscreteGluingAux

/-!
# Discrete gluing of labelled trees

A label is identified with its nearest vertex in the span of the preceding labels.
The quotient carries the shortest-path metric of the simplified image graph. This metric
agrees with the chain pseudometric on vertex representatives. For finite trees, discarding
attachments after a prefix costs at most twice the net radius of the retained labels.

The construction and prefix estimate follow [CurienDuquesneKortchemskiManolescu2015].
-/

@[expose] public section

open Set Metric
open scoped ENNReal NNReal

namespace BGW.ContinuumTrees.RealTree

open DiscreteGluingAux

open BGW.MetricMeasure

variable {V : Type*} {G : SimpleGraph V}

/-- Vertices on geodesics between labels `x₀, …, xᵢ`. For disconnected `G`, `G.dist` uses
zero on unreachable pairs, so this definition need not represent a geodesic span; the intended
domain is connected `G`. -/
def discreteSpan (G : SimpleGraph V) (x : ℕ → V) (i : ℕ) : Set V :=
  {v | ∃ j k : Fin (i + 1),
    G.dist (x j) v + G.dist v (x k) = G.dist (x j) (x k)}

/-- The zeroth label belongs to every preceding-label span. -/
theorem label_zero_mem_discreteSpan (G : SimpleGraph V) (x : ℕ → V) (i : ℕ) :
    x 0 ∈ discreteSpan G x i := by
  exact ⟨0, 0, by simp⟩

/-- Nearest-point projection onto the span through `x i`, using graph distance. The choice is
canonical only under the tree uniqueness theorem; without `hG`, tied minima need not be unique. -/
noncomputable def discreteSpanProjection (G : SimpleGraph V) (x : ℕ → V)
    (i : ℕ) (u : V) : V :=
  Function.argminOn (fun v => G.dist v u) (discreteSpan G x i)
    ⟨x 0, label_zero_mem_discreteSpan G x i⟩

/-- The span projection lies in the span. -/
theorem discreteSpanProjection_mem (G : SimpleGraph V) (x : ℕ → V) (i : ℕ) (u : V) :
    discreteSpanProjection G x i u ∈ discreteSpan G x i := by
  exact Function.argminOn_mem (fun v => G.dist v u) _ _

/-- The span projection minimizes distance to its argument over the span. -/
theorem dist_discreteSpanProjection_le (G : SimpleGraph V) (x : ℕ → V) (i : ℕ) {u v : V}
    (hv : v ∈ discreteSpan G x i) :
    G.dist (discreteSpanProjection G x i u) u ≤ G.dist v u := by
  exact Function.argminOn_le (fun w => G.dist w u) _ hv

private theorem discreteSpan_path_closed (hG : G.IsTree) (x : ℕ → V) (i : ℕ)
    {v w z : V} (hv : v ∈ discreteSpan G x i) (hw : w ∈ discreteSpan G x i)
    (hz : z ∈ (treePath hG v w).support) : z ∈ discreteSpan G x i := by
  obtain ⟨a, b, hv⟩ := hv
  obtain ⟨c, d, hw⟩ := hw
  let p := (treePath hG (x a) v).reverse.append
    ((treePath hG (x a) (x c)).append (treePath hG (x c) w))
  have hz' := mem_walk_of_mem_treePath hG hz p
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hz'
  rcases hz' with hz' | hz' | hz'
  · rw [SimpleGraph.Walk.support_reverse] at hz'
    exact ⟨a, b, dist_add_of_mem_left hG hv (List.mem_reverse.mp hz')⟩
  · exact ⟨a, c, dist_add_of_mem hG hz'⟩
  · exact ⟨c, d, dist_add_of_mem_left hG hw hz'⟩

private theorem discreteSpan_min_dist_add (hG : G.IsTree) (x : ℕ → V) (i : ℕ)
    {u p w : V} (hp : p ∈ discreteSpan G x i) (hw : w ∈ discreteSpan G x i)
    (hmin : ∀ z ∈ discreteSpan G x i, G.dist p u ≤ G.dist z u) :
    G.dist u p + G.dist p w = G.dist u w :=
  dist_add_of_min hG (fun _ ha _ hb _ hz => discreteSpan_path_closed hG x i ha hb hz)
    hp hw hmin

private theorem discreteSpanProjection_dist_add (hG : G.IsTree) (x : ℕ → V) (i : ℕ)
    (u : V) {w : V} (hw : w ∈ discreteSpan G x i) :
    G.dist u (discreteSpanProjection G x i u) +
      G.dist (discreteSpanProjection G x i u) w = G.dist u w :=
  discreteSpan_min_dist_add hG x i (discreteSpanProjection_mem G x i u) hw
    (fun _ hz => dist_discreteSpanProjection_le G x i hz)

/-- Closest points of a preceding-label span in a tree are unique. -/
theorem eq_discreteSpanProjection_of_forall_le (hG : G.IsTree) (x : ℕ → V) (i : ℕ) {u v : V}
    (hv : v ∈ discreteSpan G x i)
    (hmin : ∀ w ∈ discreteSpan G x i, G.dist v u ≤ G.dist w u) :
    v = discreteSpanProjection G x i u := by
  let p := discreteSpanProjection G x i u
  have ha : G.dist u v + G.dist v p = G.dist u p :=
    discreteSpan_min_dist_add hG x i hv (discreteSpanProjection_mem G x i u) hmin
  have hb : G.dist u p ≤ G.dist u v := by
    rw [G.dist_comm (u := u) (v := p), G.dist_comm (u := u) (v := v)]
    exact dist_discreteSpanProjection_le G x i hv
  have hle : G.dist u v + G.dist v p ≤ G.dist u v + 0 := by
    rw [ha, Nat.add_zero]
    exact hb
  exact hG.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left hle))

/-- The attachment of `x (i+1)` is its projection onto the span through `x i`. On a tree,
`discreteAttachment_zero` gives `x 0`; for repeated labels in the preceding span the pair is
diagonal. -/
noncomputable def discreteAttachment (G : SimpleGraph V) (x : ℕ → V) (i : ℕ) : V :=
  discreteSpanProjection G x i (x (i + 1))

/-- The initial attachment convention `p₁ = x₀`. -/
theorem discreteAttachment_zero (G : SimpleGraph V) (hG : G.IsTree) (x : ℕ → V) :
    discreteAttachment G x 0 = x 0 := by
  have hm := discreteSpanProjection_mem G x 0 (x (0 + 1))
  obtain ⟨a, b, hab⟩ := hm
  have ha : (a : ℕ) = 0 := by have := a.isLt; omega
  have hb : (b : ℕ) = 0 := by have := b.isLt; omega
  rw [ha, hb, SimpleGraph.dist_self] at hab
  change G.dist (x 0) (discreteAttachment G x 0) + G.dist (discreteAttachment G x 0) (x 0) =
    0 at hab
  exact hG.connected.dist_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hab).2

/-- Projection fixes every point of the span, including repeated labels. -/
theorem discreteSpanProjection_of_mem (hG : G.IsTree) (x : ℕ → V) (i : ℕ) {u : V}
    (hu : u ∈ discreteSpan G x i) : discreteSpanProjection G x i u = u := by
  have h := dist_discreteSpanProjection_le G x i (u := u) hu
  rw [SimpleGraph.dist_self] at h
  exact hG.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)

/-- Span projection is idempotent. -/
theorem discreteSpanProjection_idempotent (hG : G.IsTree) (x : ℕ → V) (i : ℕ) (u : V) :
    discreteSpanProjection G x i (discreteSpanProjection G x i u) =
      discreteSpanProjection G x i u := by
  exact discreteSpanProjection_of_mem hG x i (discreteSpanProjection_mem G x i u)

/-- Span projection is 1-Lipschitz for the graph metric; use under
`letI := hG.connected.metricSpace`. -/
theorem lipschitzWith_discreteSpanProjection (hG : G.IsTree) (x : ℕ → V) (i : ℕ) :
    letI := hG.connected.metricSpace
    LipschitzWith 1 (discreteSpanProjection G x i) := by
  let _ := hG.connected.metricSpace
  apply LipschitzWith.mk_one
  intro u v
  let p := discreteSpanProjection G x i u
  let q := discreteSpanProjection G x i v
  change (G.dist p q : ℝ) ≤ (G.dist u v : ℝ)
  exact_mod_cast (show G.dist p q ≤ G.dist u v by
    have hp := discreteSpanProjection_dist_add hG x i u (discreteSpanProjection_mem G x i v)
    have hq := discreteSpanProjection_dist_add hG x i v (discreteSpanProjection_mem G x i u)
    change G.dist u p + G.dist p q = G.dist u q at hp
    change G.dist v q + G.dist q p = G.dist v p at hq
    have ht := hG.connected.dist_triangle (u := u) (v := v) (w := q)
    have ht' := hG.connected.dist_triangle (u := v) (v := u) (w := p)
    rw [G.dist_comm (u := q) (v := p)] at hq
    rw [G.dist_comm (u := v) (v := u)] at ht'
    omega)

/-- The oriented generating identifications of discrete `Glu`. -/
def discreteGluRel (G : SimpleGraph V) (x : ℕ → V) (N : ℕ∞) : V → V → Prop :=
  fun u v => ∃ i : GluIndex N, u = x (i.1 + 1) ∧ v = discreteAttachment G x i.1

/-- The equivalence generated by the active discrete attachments. -/
def discreteGluSetoid (G : SimpleGraph V) (x : ℕ → V) (N : ℕ∞) : Setoid V :=
  Relation.EqvGen.setoid (discreteGluRel G x N)

/-- Vertices of discrete `Glu`: generated equivalence classes of tree vertices. The tree proof
is part of the carrier so that its canonical graph metric can be inferred. `G` is determined by
`_hG`; the quotient relation is independent of the proof of `_hG`. -/
@[nolint unusedArguments]
def DiscreteGlu (_hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) :=
  Quotient (discreteGluSetoid G x N)

/-- Canonical projection from tree vertices to discrete glued points. -/
def discreteGluProj (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) : V → DiscreteGlu hG x N :=
  Quotient.mk (discreteGluSetoid G x N)

/-- Discrete glued quotients are finite. -/
instance DiscreteGlu.instFinite [Finite V] (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) :
    Finite (DiscreteGlu hG x N) :=
  Quotient.finite _

/-- Labels make every discrete glued quotient nonempty. -/
instance DiscreteGlu.instNonempty (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) :
    Nonempty (DiscreteGlu hG x N) :=
  ⟨discreteGluProj hG x N (x 0)⟩

/-- Every glued point has a tree-vertex representative. -/
theorem discreteGluProj_surjective (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) :
    Function.Surjective (discreteGluProj hG x N) := by
  exact Quotient.mk_surjective

/-- Equality of projected representatives is exactly the generated equivalence. -/
theorem discreteGluProj_eq_iff (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) (u v : V) :
    discreteGluProj hG x N u = discreteGluProj hG x N v ↔
      Relation.EqvGen (discreteGluRel G x N) u v := by
  exact Quotient.eq

/-- Every active label is identified with its attachment. -/
theorem discreteGluProj_label_eq (hG : G.IsTree) (x : ℕ → V) {N : ℕ∞}
    (i : GluIndex N) :
    discreteGluProj hG x N (x (i.1 + 1)) =
      discreteGluProj hG x N (discreteAttachment G x i.1) := by
  exact (discreteGluProj_eq_iff hG x N _ _).mpr (.rel _ _ ⟨i, rfl, rfl⟩)

/-- The simplified graph image of the tree under the gluing projection. -/
def discreteGluGraph (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) :
    SimpleGraph (DiscreteGlu hG x N) :=
  G.map (discreteGluProj hG x N)

/-- Adjacency is a tree edge between representatives of two distinct glued classes. -/
theorem discreteGluGraph_adj_iff (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞)
    (a b : DiscreteGlu hG x N) :
    (discreteGluGraph hG x N).Adj a b ↔
      a ≠ b ∧ ∃ u v : V, G.Adj u v ∧ discreteGluProj hG x N u = a ∧
        discreteGluProj hG x N v = b := by
  rfl

/-- The simplified discrete glued graph is connected. -/
theorem discreteGluGraph_connected (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) :
    (discreteGluGraph hG x N).Connected := by
  apply SimpleGraph.Connected.mk
  intro a b
  obtain ⟨u, rfl⟩ := discreteGluProj_surjective hG x N a
  obtain ⟨v, rfl⟩ := discreteGluProj_surjective hG x N b
  obtain ⟨p⟩ := hG.connected u v
  exact reachable_map_walk (discreteGluProj hG x N) p

/-- Discrete `Glu` with its simplified-graph metric. -/
noncomputable instance DiscreteGlu.instMetricSpace (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) :
    MetricSpace (DiscreteGlu hG x N) :=
  (discreteGluGraph_connected hG x N).metricSpace

/-- The metric of discrete `Glu` is the real cast of simplified graph distance. -/
theorem dist_discreteGlu_eq (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞)
    (a b : DiscreteGlu hG x N) :
    dist a b = ((discreteGluGraph hG x N).dist a b : ℝ) := by
  rfl

private theorem discreteGluProj_lipschitz (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) :
    letI := hG.connected.metricSpace
    LipschitzWith 1 (discreteGluProj hG x N) := by
  let _ := hG.connected.metricSpace
  apply LipschitzWith.mk_one
  intro u v
  rw [dist_discreteGlu_eq]
  change ((G.map (discreteGluProj hG x N)).dist _ _ : ℝ) ≤ (G.dist u v : ℝ)
  exact_mod_cast dist_map_le hG.connected _ (discreteGluGraph_connected hG x N) u v

/-- On projected vertices, simplified graph distance is the chain pseudometric. -/
theorem dist_discreteGlu_eq_chain (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) (u v : V) :
    letI := hG.connected.metricSpace
    dist (discreteGluProj hG x N u) (discreteGluProj hG x N v) =
      IdentificationQuotient.chainNNDist (gluLeft x N)
        (fun i : GluIndex N => discreteAttachment G x i.1) u v := by
  let _ := hG.connected.metricSpace
  let a := gluLeft x N
  let b := fun i : GluIndex N => discreteAttachment G x i.1
  let f := discreteGluProj hG x N
  let q := IdentificationQuotient.proj a b
  change dist (f u) (f v) = _
  rw [← IdentificationQuotient.dist_proj a b]
  have hq (z w : V) (h : Relation.EqvGen (discreteGluRel G x N) z w) : q z = q w := by
    induction h with
    | rel z w h =>
      obtain ⟨i, rfl, rfl⟩ := h
      exact IdentificationQuotient.proj_left_eq_right a b i
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let F : DiscreteGlu hG x N → IdentificationQuotient.Space a b := Quotient.lift q hq
  apply le_antisymm
  · exact IdentificationQuotient.le_dist_proj a b f (discreteGluProj_lipschitz hG x N)
      (fun i => dist_eq_zero.mpr (discreteGluProj_label_eq hG x i)) u v
  · change dist (F (f u)) (F (f v)) ≤ _
    have hedge {z w} (h : (discreteGluGraph hG x N).Adj z w) : dist (F z) (F w) ≤ 1 := by
      obtain ⟨_, z', w', hzw, rfl, rfl⟩ := (discreteGluGraph_adj_iff hG x N z w).mp h
      change dist (q z') (q w') ≤ 1
      apply (IdentificationQuotient.dist_proj_le a b z' w').trans
      change (G.dist z' w' : ℝ) ≤ 1
      simp [SimpleGraph.dist_eq_one_iff_adj.mpr hzw]
    have hwalk {z w} (p : (discreteGluGraph hG x N).Walk z w) :
        dist (F z) (F w) ≤ (p.length : ℝ) := by
      induction p with
      | nil => simp
      | @cons z w t h p ih =>
        rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [dist_triangle (F z) (F w) (F t), hedge h]
    obtain ⟨p, hp⟩ := (discreteGluGraph_connected hG x N).exists_walk_length_eq_dist (f u) (f v)
    rw [dist_discreteGlu_eq, ← hp]
    exact hwalk p

/-- On an arbitrary tree, `chainNNDist` vanishes exactly on generated-equivalent
representatives. -/
theorem dist_discreteGluProj_eq_zero_iff (hG : G.IsTree) (x : ℕ → V) (N : ℕ∞) (u v : V) :
    letI := hG.connected.metricSpace
    IdentificationQuotient.chainNNDist (gluLeft x N)
        (fun i : GluIndex N => discreteAttachment G x i.1) u v = 0 ↔
      Relation.EqvGen (discreteGluRel G x N) u v := by
  let _ := hG.connected.metricSpace
  rw [← discreteGluProj_eq_iff hG x N]
  refine NNReal.coe_eq_zero.symm.trans ?_
  rw [← dist_discreteGlu_eq_chain hG x N u v, dist_eq_zero]

/-- Discarding attachments after a prefix costs at most twice its net radius. -/
theorem ghDist_discreteGlu_prefix_le [Finite V] (hG : G.IsTree) (x : ℕ → V) {N : ℕ∞}
    {k : ℕ}
    (hN : (k + 1 : ℕ∞) ≤ N) :
    letI := hG.connected.metricSpace
    GromovHausdorff.ghDist (DiscreteGlu hG x (k + 1 : ℕ∞)) (DiscreteGlu hG x N) ≤
      2 * netRadius (fun j : Fin (k + 1) => x j) := by
  let _ := hG.connected.metricSpace
  let K : ℕ∞ := k + 1
  let f := discreteGluProj hG x K
  let g := discreteGluProj hG x N
  let r := discreteSpanProjection G x k
  let R := netRadius (fun j : Fin (k + 1) => x j)
  have hr := lipschitzWith_discreteSpanProjection hG x k
  have hR : 0 ≤ R := netRadius_nonneg _
  have hlabel (j : Fin (k + 1)) : x j ∈ discreteSpan G x k := ⟨j, j, by simp⟩
  have hmono {i : ℕ} (hi : i ≤ k) : discreteSpan G x i ⊆ discreteSpan G x k := by
    rintro w ⟨j, l, h⟩
    exact ⟨⟨j, by have := j.isLt; omega⟩, ⟨l, by have := l.isLt; omega⟩, h⟩
  have hclose (u : V) : dist u (r u) ≤ R := by
    apply le_csInf
    · obtain ⟨C, hC⟩ := isCompact_univ.isBounded.subset_closedBall (x 0)
      refine ⟨max 1 (C + 1), zero_lt_one.trans_le (le_max_left _ _), fun v => ⟨0, ?_⟩⟩
      exact (hC (Set.mem_univ v)).trans_lt
        ((lt_add_one C).trans_le (le_max_right _ _))
    · rintro ε ⟨_, hε⟩
      obtain ⟨j, hj⟩ := hε u
      apply le_of_lt (lt_of_le_of_lt ?_ hj)
      rw [dist_comm u (r u), dist_comm u (x j)]
      change (G.dist (r u) u : ℝ) ≤ (G.dist (x j) u : ℝ)
      exact_mod_cast dist_discreteSpanProjection_le G x k (u := u) (hlabel j)
  have hrespect (u v : V) (h : Relation.EqvGen (discreteGluRel G x K) u v) :
      g u = g v := by
    induction h with
    | rel u v hp =>
      obtain ⟨i, rfl, rfl⟩ := hp
      exact discreteGluProj_label_eq hG x (N := N) ⟨i.1, i.2.trans_le hN⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let F : DiscreteGlu hG x K → DiscreteGlu hG x N := Quotient.lift g hrespect
  have hfwd (u v : V) : dist (g u) (g v) ≤ dist (f u) (f v) := by
    rw [dist_discreteGlu_eq_chain hG x K, ← IdentificationQuotient.dist_proj]
    exact IdentificationQuotient.le_dist_proj (gluLeft x K)
      (fun i : GluIndex K => discreteAttachment G x i.1) g (discreteGluProj_lipschitz hG x N)
      (fun i => dist_eq_zero.mpr
        (discreteGluProj_label_eq hG x (N := N) ⟨i.1, i.2.trans_le hN⟩)) u v
  have hback (u v : V) : dist (f (r u)) (f (r v)) ≤ dist (g u) (g v) := by
    rw [dist_discreteGlu_eq_chain hG x N, ← IdentificationQuotient.dist_proj]
    apply IdentificationQuotient.le_dist_proj _ _ (f ∘ r)
      (by simpa using (discreteGluProj_lipschitz hG x K).comp hr) ?_ u v
    intro i
    apply dist_eq_zero.mpr
    change f (r (x (i.1 + 1))) = f (r (discreteAttachment G x i.1))
    by_cases hi : (i.1 + 1 : ℕ∞) < K
    · have hcast : (i.1 + 1 : ℕ∞) < (k + 1 : ℕ∞) := hi
      have hi' : i.1 + 1 < k + 1 := by exact_mod_cast hcast
      have hi₀ : i.1 ≤ k := by omega
      rw [show r (x (i.1 + 1)) = x (i.1 + 1) from
        discreteSpanProjection_of_mem hG x k (hlabel ⟨i.1 + 1, hi'⟩),
        show r (discreteAttachment G x i.1) = discreteAttachment G x i.1 from
          discreteSpanProjection_of_mem hG x k
            (hmono hi₀ (discreteSpanProjection_mem G x i.1 _))]
      exact discreteGluProj_label_eq hG x (N := K) ⟨i.1, hi⟩
    · have hcast : (k + 1 : ℕ∞) ≤ (i.1 + 1 : ℕ∞) := not_lt.mp hi
      have hi' : k + 1 ≤ i.1 + 1 := by exact_mod_cast hcast
      let u := x (i.1 + 1)
      let p := discreteAttachment G x i.1
      have hs (z : V) (hz : z ∈ discreteSpan G x k) :
          G.dist u p + G.dist p z = G.dist u z :=
        discreteSpanProjection_dist_add hG x i.1 u (by
          obtain ⟨a, b, hab⟩ := hz
          exact ⟨⟨a, a.isLt.trans_le hi'⟩, ⟨b, b.isLt.trans_le hi'⟩, hab⟩)
      congr 1
      apply eq_discreteSpanProjection_of_forall_le hG x k
      · exact discreteSpanProjection_mem G x k u
      · intro w hw
        have hmin := dist_discreteSpanProjection_le G x k (u := u) hw
        have ha := hs (r u) (discreteSpanProjection_mem G x k u)
        have hb := hs w hw
        change G.dist (r u) u ≤ G.dist w u at hmin
        change G.dist (r u) p ≤ G.dist w p
        rw [G.dist_comm (u := r u), G.dist_comm (u := w)] at hmin ⊢
        omega
  calc
    _ ≤ 0 + (2 * R) / 2 + R := by
      apply GromovHausdorff.ghDist_le_of_approx_subsets (s := Set.univ) (fun y => F y.1)
      · intro y
        exact ⟨y, Set.mem_univ _, by simp⟩
      · intro y
        obtain ⟨u, rfl⟩ := discreteGluProj_surjective hG x N y
        refine ⟨⟨f u, Set.mem_univ _⟩, ?_⟩
        change dist (g u) (g u) ≤ R
        simpa only [dist_self] using hR
      · rintro ⟨y, _⟩ ⟨z, _⟩
        obtain ⟨u, rfl⟩ := discreteGluProj_surjective hG x K y
        obtain ⟨v, rfl⟩ := discreteGluProj_surjective hG x K z
        change |dist (f u) (f v) - dist (g u) (g v)| ≤ 2 * R
        rw [abs_of_nonneg (sub_nonneg.mpr (hfwd u v))]
        have hu := ((discreteGluProj_lipschitz hG x K).dist_le_mul u (r u))
        have hv := ((discreteGluProj_lipschitz hG x K).dist_le_mul v (r v))
        simp only [NNReal.coe_one, one_mul] at hu hv
        rw [dist_comm (f v) (f (r v))] at hv
        linarith [hclose u, hclose v, hback u v, dist_triangle4 (f u) (f (r u)) (f (r v)) (f v)]
    _ = 2 * R := by ring

end BGW.ContinuumTrees.RealTree
