/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.PlanePreferential
public import BGW.RandomGrowth.DecoratedEmbedding
public import BGW.RandomGrowth.AttachmentMartingaleAuxLeaf
import BGW.RandomGrowth.DecoratedEmbeddingAux
import BGW.RandomGrowth.AttachmentMartingaleAuxNormalization
public import BGW.Tree.GraphMetric
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import all BGW.Tree.GraphRecoveryAux

/-!
# Grafting one graph leaf

Private implementation lemmas for the graph underlying a plane graft.
-/

@[expose] public section

namespace BGW.RandomGrowth.AttachmentMartingaleAux

open BGW BGW.Looptrees BGW.RandomGrowth.PlanePreferential
open BGW.Combinatorics.NonCrossingTree

open scoped Classical

/-- A plane graft is obtained from the old graph by adjoining its new leaf. -/
theorem planeGraft_vertexGraph_iso_adjoinLeaf (t : PlaneTree) (c : PlaneCorner t) :
    Nonempty (adjoinLeafGraph t.vertexGraph c.1 ≃g (planeGraft t c).vertexGraph) := by
  let f : Option t.Vertex → (planeGraft t c).Vertex
    | none => ⟨c.1.1 ++ [(c.2 : ℕ)], (isLeaf_planeGraft t c).isVertex⟩
    | some v => ⟨shiftAddress c.1.1 c.2 v.1,
        isVertex_planeGraft_shiftAddress t c v.2⟩
  have hshift (v w : t.Vertex) (h : f (some v) = f (some w)) : v = w := by
    apply Subtype.ext
    exact shiftAddress_injective _ _ (congrArg Subtype.val h)
  have hf : Function.Injective f := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        exfalso
        exact shiftAddress_ne_insert _ _ _ (congrArg Subtype.val hxy).symm
    | some x =>
      cases y with
      | none =>
        exfalso
        exact shiftAddress_ne_insert _ _ _ (congrArg Subtype.val hxy)
      | some y => exact congrArg some (hshift x y hxy)
  have hc : Fintype.card (Option t.Vertex) = Fintype.card (planeGraft t c).Vertex := by
    simp [BGW.ContinuumTrees.FiniteTree.card_vertex]
  let E : Option t.Vertex ≃ (planeGraft t c).Vertex :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hc⟩)
  have hparent (v w : t.Vertex) (i : ℕ) (hi : w.1 = v.1 ++ [i]) :
      ∃ k, (f (some w)).1 = (f (some v)).1 ++ [k] := by
    by_cases hv : v = c.1
    · subst v
      refine ⟨if (c.2 : ℕ) ≤ i then i + 1 else i, ?_⟩
      dsimp [f]
      rw [shiftAddress_self, hi, shiftAddress_child]
    · refine ⟨i, ?_⟩
      dsimp [f]
      rw [hi, shiftAddress_append_child (fun h => hv (Subtype.ext h))]
  have hold (v w : t.Vertex) :
      (planeGraft t c).vertexGraph.Adj (f (some v)) (f (some w)) ↔
        t.vertexGraph.Adj v w := by
    constructor
    · intro h
      let g : t.vertexGraph →g (planeGraft t c).vertexGraph :=
        { toFun := fun v => f (some v)
          map_rel' := by
            intro x y hxy
            rw [PlaneTree.vertexGraph_adj_iff] at hxy ⊢
            refine ⟨fun he => hxy.1 (hshift x y he), ?_⟩
            rcases hxy.2 with ⟨i, hi⟩ | ⟨i, hi⟩
            · exact Or.inl (hparent x y i hi)
            · exact Or.inr (hparent y x i hi) }
      have hg : Function.Injective g := fun _ _ h => hshift _ _ h
      let p := (t.vertexGraph_connected v w).some.toPath
      have hp : (p.1.map g).IsPath := p.2.map hg
      have heq : (⟨p.1.map g, hp⟩ : (planeGraft t c).vertexGraph.Path
          (f (some v)) (f (some w))) = SimpleGraph.Path.singleton h :=
        (planeGraft t c).vertexGraph_isTree.isAcyclic.subsingleton_path _ _ |>.elim _ _
      apply p.1.adj_of_length_eq_one
      have hl := congrArg (fun q => q.1.length) heq
      simpa [p] using hl
    · intro h
      rw [PlaneTree.vertexGraph_adj_iff] at h ⊢
      refine ⟨fun he => h.1 (hshift v w he), ?_⟩
      rcases h.2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl (hparent v w i hi)
      · exact Or.inr (hparent w v i hi)
  have hcenter : (planeGraft t c).vertexGraph.Adj (f (some c.1)) (f none) := by
    apply (PlaneTree.vertexGraph_adj_iff _ _ _).mpr
    refine ⟨?_, Or.inl ⟨(c.2 : ℕ), ?_⟩⟩
    · intro h
      exact shiftAddress_ne_insert _ _ _ (congrArg Subtype.val h)
    · dsimp [f]
      rw [shiftAddress_self]
  have hnew (v : t.Vertex) :
      (planeGraft t c).vertexGraph.Adj (f none) (f (some v)) ↔ v = c.1 := by
    constructor
    · intro h
      rw [PlaneTree.vertexGraph_adj_iff] at h
      rcases h.2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hs : (planeGraft t c).fringe? (c.1.1 ++ [(c.2 : ℕ)]) =
            some PlaneTree.leaf := isLeaf_planeGraft t c
        have hv : (planeGraft t c).IsVertex
            ((c.1.1 ++ [(c.2 : ℕ)]) ++ [i]) := by
          rw [← hi]
          exact (f (some v)).2
        have := (PlaneTree.isVertex_append_singleton_iff hs i).mp hv
        simp [PlaneTree.rootDegree] at this
      · have hx := congrArg List.dropLast hi
        dsimp [f] at hx
        simp at hx
        apply Subtype.ext
        apply shiftAddress_injective c.1.1 c.2
        rw [shiftAddress_self]
        exact hx.symm
    · rintro rfl
      exact hcenter.symm
  refine ⟨{ toEquiv := E, map_rel_iff' := ?_ }⟩
  intro x y
  change (planeGraft t c).vertexGraph.Adj (f x) (f y) ↔
    (adjoinLeafGraph t.vertexGraph c.1).Adj x y
  cases x with
  | none =>
    cases y with
    | none => simp [adjoinLeafGraph]
    | some v => simpa [adjoinLeafGraph, SimpleGraph.map_adj', SimpleGraph.edge_adj] using hnew v
  | some v =>
    cases y with
    | none =>
      rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := adjoinLeafGraph _ _)]
      simpa [adjoinLeafGraph, SimpleGraph.map_adj', SimpleGraph.edge_adj] using hnew v
    | some w =>
      have hadj : t.vertexGraph.Adj v w ↔ v ≠ w ∧ t.vertexGraph.Adj v w :=
        ⟨fun h => ⟨h.ne, h⟩, fun h => h.2⟩
      simpa [adjoinLeafGraph, SimpleGraph.map_adj', SimpleGraph.edge_adj] using
        (hold v w).trans hadj

/-- Every finite graph tree with at least two vertices has a plane representative. -/
theorem exists_planeTree_vertexGraph_iso {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (hV : 2 ≤ Fintype.card V) :
    ∃ t : PlaneTree, 2 ≤ t.size ∧ t.size = Fintype.card V ∧
      Nonempty (t.vertexGraph ≃g G) := by
  let _ := LinearOrder.lift' (Finite.equivFin V) (Finite.equivFin V).injective
  have hVnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let r : V := Classical.choice hVnonempty
  have address_of_down {a b : List ℕ} (ha : (graphShape hG r).IsVertex a)
      (hb : (graphShape hG r).IsVertex b)
      (h : Down hG r (graphLabel hG r a) (graphLabel hG r b)) : ∃ i, b = a ++ [i] := by
    have hfa := graphLabel_spec ha
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (mem_orderedKids.mpr h)
    have hf : follow (orderedKids hG r) r (a ++ [i]) = some (graphLabel hG r b) := by
      rw [follow_append, hfa]
      simp [follow, hi]
    have hc : (graphShape hG r).IsVertex (a ++ [i]) := by
      refine ⟨recoverTree (orderedKids hG r) (fun _ _ => mem_orderedKids)
        (graphLabel hG r b), ?_⟩
      rw [graphShape, recoverTree_fringe, hf]
      rfl
    have hlabel : graphLabel hG r (a ++ [i]) = graphLabel hG r b := by
      have hspec := graphLabel_spec hc
      rw [hf] at hspec
      exact (Option.some.inj hspec).symm
    have hv : (⟨a ++ [i], hc⟩ : (graphShape hG r).Vertex) = ⟨b, hb⟩ :=
      (graphLabelEquiv hG r).injective hlabel
    exact ⟨i, (congrArg Subtype.val hv).symm⟩
  refine ⟨graphShape hG r, ?_, graphShape_size hG r, ?_⟩
  · rw [graphShape_size hG r]
    exact hV
  · have adj_iff (a b : (graphShape hG r).Vertex) :
        (graphShape hG r).vertexGraph.Adj a b ↔
          G.Adj (graphLabel hG r a.1) (graphLabel hG r b.1) := by
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      constructor
      · intro hab
        have hab' := ((graphShape hG r).vertexGraph_adj_iff ⟨a, ha⟩ ⟨b, hb⟩).mp hab
        rcases hab'.2 with ⟨i, hi⟩ | ⟨i, hi⟩
        · change b = a ++ [i] at hi
          subst b
          exact down_adj (graphLabel_child hb)
        · change a = b ++ [i] at hi
          subst a
          exact down_adj (graphLabel_child ha) |>.symm
      · intro hab
        apply ((graphShape hG r).vertexGraph_adj_iff ⟨a, ha⟩ ⟨b, hb⟩).mpr
        have hne : (⟨a, ha⟩ : (graphShape hG r).Vertex) ≠ ⟨b, hb⟩ := by
          intro he
          have heq : a = b := congrArg Subtype.val he
          subst b
          exact hab.ne rfl
        refine ⟨hne, ?_⟩
        rcases down_or_down_of_adj hab with h | h
        · exact Or.inl (address_of_down ha hb h)
        · exact Or.inr (address_of_down hb ha h)
    exact ⟨{
      toEquiv := graphLabelEquiv hG r
      map_rel_iff' := by
        intro a b
        exact (adj_iff a b).symm }⟩

private def graftOldHom (t : PlaneTree) (v : t.Vertex) :
    t.vertexGraph →g adjoinLeafGraph t.vertexGraph v :=
  ⟨some, fun {_ _} h => (adjoinLeaf_adj_some _ _ _ _).mpr h⟩

private theorem reachable_embedding
    (P : PlaneTree → Prop) (S : PlaneTree) (hS : P S)
    (hstep : ∀ t, P t → ∀ v : t.Vertex, ∃ s, P s ∧
      Nonempty (adjoinLeafGraph t.vertexGraph v ≃g s.vertexGraph))
    (m : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = m → G.IsTree →
      ∃ t, P t ∧ ∃ f : G →g t.vertexGraph, Function.Injective f := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ G hm hG
    by_cases hV : Nontrivial V
    · obtain ⟨w, hw⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨a, ha, hua⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw
      let A : Set V := {w}ᶜ
      have hA : Fintype.card A < m := by
        have hc : Fintype.card A = Fintype.card V - 1 := by
          calc
            _ = Fintype.card {x : V // ¬ x = w} := Fintype.card_congr (Equiv.refl _)
            _ = _ := by
              rw [Fintype.card_subtype_compl (fun x : V => x = w), Fintype.card_subtype_eq]
        rw [hc, hm]
        have : 0 < m := hm ▸ Fintype.card_pos_iff.mpr hG.connected.nonempty
        omega
      obtain ⟨t, ht, f, hf⟩ := ih _ hA A (G.induce A) rfl
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hw, hG.isAcyclic.induce _⟩
      let a' : A := ⟨a, ha.ne.symm⟩
      obtain ⟨s, hs, ⟨e⟩⟩ := hstep t ht (f a')
      let g := extendLeafHom G t.vertexGraph (f a') w a ha hua f rfl
      exact ⟨s, hs, e.toHom.comp g, e.injective.comp
        (extendLeafHom_injective G t.vertexGraph (f a') w a ha hua f rfl hf)⟩
    · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
      let root : S.Vertex := ⟨[], PlaneTree.isVertex_nil S⟩
      exact ⟨S, hS, ⟨fun _ => root, fun {_ _} h => (h.ne (Subsingleton.elim _ _)).elim⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩

private theorem reachable_raise_degree
    (P : PlaneTree → Prop)
    (hstep : ∀ t, P t → ∀ v : t.Vertex, ∃ s, P s ∧
      Nonempty (adjoinLeafGraph t.vertexGraph v ≃g s.vertexGraph))
    (τ : DecoratedTree) (k : ℕ) (u : Fin τ.vertexCount) :
    ∀ t, P t → ∀ f : DecoratedEmbedding τ t.vertexGraph,
      ∃ s, P s ∧ ∃ g : DecoratedEmbedding τ s.vertexGraph,
        t.vertexGraph.degree (f.1 u) + k ≤ s.vertexGraph.degree (g.1 u) ∧
        ∀ v, t.vertexGraph.degree (f.1 v) ≤ s.vertexGraph.degree (g.1 v) := by
  classical
  induction k with
  | zero => exact fun t ht f => ⟨t, ht, f, by simp, fun _ => le_rfl⟩
  | succ k ih =>
    intro t ht f
    obtain ⟨s, hs, g, hgu, hgv⟩ := ih t ht f
    obtain ⟨r, hr, ⟨e⟩⟩ := hstep s hs (g.1 u)
    let j := graftOldHom s (g.1 u)
    let p : DecoratedEmbedding τ r.vertexGraph :=
      ⟨e.toHom.comp (j.comp g.1), e.injective.comp (Option.some_injective _ |>.comp g.2)⟩
    have hp (v : Fin τ.vertexCount) : r.vertexGraph.degree (p.1 v) =
        s.vertexGraph.degree (g.1 v) + if g.1 v = g.1 u then 1 else 0 := by
      change r.vertexGraph.degree (e (some (g.1 v))) = _
      exact (DecoratedEmbeddingAux.degree_iso _ _ e (some (g.1 v))).trans
        (degree_adjoinLeaf_some _ _ _)
    refine ⟨r, hr, p, ?_, fun v => (hgv v).trans ?_⟩
    · rw [hp, ite_eq_left rfl, ← Nat.add_assoc]
      exact Nat.succ_le_succ hgu
    · rw [hp]
      exact Nat.le_add_right _ _

private theorem reachable_positive_observable
    (P : PlaneTree → Prop) (S : PlaneTree) (hS : P S)
    (hstep : ∀ t, P t → ∀ v : t.Vertex, ∃ s, P s ∧
      Nonempty (adjoinLeafGraph t.vertexGraph v ≃g s.vertexGraph))
    (τ : DecoratedTree) :
    ∃ t, P t ∧ 0 < decoratedObservable τ t.vertexGraph := by
  classical
  obtain ⟨t, ht, f, hf⟩ :=
    reachable_embedding P S hS hstep τ.vertexCount _ τ.graph (Fintype.card_fin _) τ.isTree
  have hlabels (A : Finset (Fin τ.vertexCount)) :
      ∃ s, P s ∧ ∃ g : DecoratedEmbedding τ s.vertexGraph,
        ∀ u ∈ A, (τ.label u : ℕ) ≤ s.vertexGraph.degree (g.1 u) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨t, ht, ⟨f, hf⟩, by simp⟩
    | insert u A _ ih =>
      obtain ⟨s, hs, g, hg⟩ := ih
      obtain ⟨r, hr, p, hpu, hpv⟩ := reachable_raise_degree P hstep τ (τ.label u) u s hs g
      refine ⟨r, hr, p, fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (Nat.le_add_left _ _).trans hpu
      · exact (hg v hv).trans (hpv v)
  obtain ⟨s, hs, g, hg⟩ := hlabels Finset.univ
  refine ⟨s, hs, ?_⟩
  let weight (φ : DecoratedEmbedding τ s.vertexGraph) : ℕ :=
    ∏ u, (s.vertexGraph.degree (φ.1 u)).descFactorial (τ.label u : ℕ)
  change 0 < ∑ φ, weight φ
  have hprod : 0 < weight g :=
    Finset.prod_pos (fun u hu => Nat.descFactorial_pos.mpr (hg u hu))
  have hle : weight g ≤ ∑ φ, weight φ :=
    Finset.single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  exact hprod.trans_le hle

private theorem decoratedObservable_pos_adjoinLeaf (τ : DecoratedTree) (t : PlaneTree)
    (v : t.Vertex) (h : 0 < decoratedObservable τ t.vertexGraph) :
    0 < decoratedObservable τ (adjoinLeafGraph t.vertexGraph v) := by
  classical
  unfold decoratedObservable at h
  obtain ⟨f, _, hf⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h
  let g : DecoratedEmbedding τ (adjoinLeafGraph t.vertexGraph v) :=
    ⟨(graftOldHom t v).comp f.1, (Option.some_injective _).comp f.2⟩
  let weight (φ : DecoratedEmbedding τ (adjoinLeafGraph t.vertexGraph v)) : ℕ :=
    ∏ u, ((adjoinLeafGraph t.vertexGraph v).degree (φ.1 u)).descFactorial (τ.label u : ℕ)
  change 0 < ∑ φ, weight φ
  have hprod : 0 < weight g := by
    apply Finset.prod_pos
    intro u hu
    have hfu := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mp hf.ne' u hu)
    apply Nat.descFactorial_pos.mpr
    exact (Nat.descFactorial_pos.mp hfu).trans
      ((Nat.le_add_right _ _).trans_eq (degree_adjoinLeaf_some _ _ _).symm)
  have hle : weight g ≤ ∑ φ, weight φ :=
    Finset.single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  exact hprod.trans_le hle

open scoped ENNReal in
open MeasureTheory ProbabilityTheory in
private theorem eventually_pos_of_grafting
    [MeasurableSpace PlaneTree] [MeasurableSingletonClass PlaneTree]
    (μ : Measure (ℕ → PlaneTree)) [IsProbabilityMeasure μ]
    (κ : (n : ℕ) → Kernel (Π _i : Finset.Iic n, PlaneTree) PlaneTree)
    [∀ n, IsMarkovKernel (κ n)] (step : PlaneTree → Measure PlaneTree)
    (hκ : ∀ n h, κ n h = step (h ⟨n, by simp⟩))
    (hpair : ∀ n, μ.map (Preorder.frestrictLe n) ⊗ₘ κ n =
      μ.map (fun ω => (Preorder.frestrictLe n ω, ω (n + 1))))
    (S : PlaneTree) (hS : 0 < μ {ω | ω 0 = S})
    (hsize : ∀ n, ∀ᵐ ω ∂μ, 2 ≤ (ω n).size)
    (hstep : ∀ t, 2 ≤ t.size → ∀ v : t.Vertex, ∃ s, 0 < step t {s} ∧
      Nonempty (adjoinLeafGraph t.vertexGraph v ≃g s.vertexGraph))
    (τ : DecoratedTree)
    (hint : ∀ n, Integrable (fun ω => (decoratedObservable τ (ω n).vertexGraph : ℝ)) μ) :
    ∀ᶠ n in Filter.atTop,
      0 < ∫ ω, (decoratedObservable τ (ω n).vertexGraph : ℝ) ∂μ := by
  let R (n : ℕ) (t : PlaneTree) := 0 < μ {ω | ω n = t}
  have next (n : ℕ) (t : PlaneTree) (ht : R n t) (v : t.Vertex) :
      ∃ s, R (n + 1) s ∧ Nonempty (adjoinLeafGraph t.vertexGraph v ≃g s.vertexGraph) := by
    have ht' : 2 ≤ t.size := by
      by_contra! h
      have hnull := ae_iff.mp (hsize n)
      exact ht.ne' (measure_mono_null (fun ω (hw : ω n = t) => by
        change ¬2 ≤ (ω n).size
        rw [hw]
        exact not_le.mpr h) hnull)
    obtain ⟨s, hs, he⟩ := hstep t ht' v
    refine ⟨s, ?_, he⟩
    let A : Set (Π _i : Finset.Iic n, PlaneTree) := {h | h ⟨n, by simp⟩ = t}
    have hA : MeasurableSet A := by
      let i : Finset.Iic n := ⟨n, by simp⟩
      have heval : Measurable (fun h : (Π _i : Finset.Iic n, PlaneTree) => h i) :=
        measurable_pi_apply i
      exact heval (measurableSet_singleton t)
    have hsingle : MeasurableSet ({s} : Set PlaneTree) := measurableSet_singleton _
    have hprefix := Preorder.measurable_frestrictLe (X := fun _ : ℕ => PlaneTree) n
    have hrect :
        0 < (μ.map (Preorder.frestrictLe n) ⊗ₘ κ n) (A ×ˢ ({s} : Set PlaneTree)) := by
      rw [Measure.compProd_apply_prod hA hsingle]
      have heq : (fun h => κ n h {s}) =ᵐ[(μ.map (Preorder.frestrictLe n)).restrict A]
          fun _ => step t {s} := by
        filter_upwards [ae_restrict_mem hA] with h (hh : h ⟨n, by simp⟩ = t)
        rw [hκ, hh]
      rw [lintegral_congr_ae heq, setLIntegral_const, Measure.map_apply hprefix hA]
      exact ENNReal.mul_pos hs.ne' ht.ne'
    rw [hpair n, Measure.map_apply (hprefix.prodMk (measurable_pi_apply _))
      (hA.prod hsingle)] at hrect
    exact hrect.trans_le (measure_mono (fun _ h => h.2))
  obtain ⟨t, ⟨N, hN⟩, ht⟩ := reachable_positive_observable (fun t => ∃ n, R n t) S
    ⟨0, hS⟩ (by
      intro t ht v
      obtain ⟨n, hn⟩ := ht
      obtain ⟨s, hs, he⟩ := next n t hn v
      exact ⟨s, ⟨n + 1, hs⟩, he⟩) τ
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hpos : ∃ s, R n s ∧ 0 < decoratedObservable τ s.vertexGraph := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨t, hN, ht⟩
    | succ n _ ih =>
      obtain ⟨s, hs, hobs⟩ := ih
      obtain ⟨r, hr, ⟨e⟩⟩ := next n s hs ⟨[], PlaneTree.isVertex_nil s⟩
      exact ⟨r, hr, (decoratedObservable_congr τ _ _ e) ▸
        decoratedObservable_pos_adjoinLeaf τ s _ hobs⟩
  obtain ⟨s, hs, hobs⟩ := hpos
  rw [integral_pos_iff_support_of_nonneg (fun _ => Nat.cast_nonneg _) (hint n)]
  exact hs.trans_le (measure_mono (fun ω (hω : ω n = s) => by
    change (decoratedObservable τ (ω n).vertexGraph : ℝ) ≠ 0
    rw [hω]
    exact_mod_cast hobs.ne'))

open MeasureTheory in
private noncomputable def iicZeroMeasurableEquiv
    [MeasurableSpace PlaneTree] :
    (Π _i : Finset.Iic 0, PlaneTree) ≃ᵐ PlaneTree where
  toFun h := h ⟨0, by simp⟩
  invFun t _ := t
  left_inv h := by
    funext i
    have hi : i = ⟨0, by simp⟩ := by
      apply Subtype.ext
      simpa using Finset.mem_Iic.mp i.2
    subst i
    rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := .of_eval (fun _ => measurable_id)

open scoped ENNReal in
open MeasureTheory in
private theorem graft_mean_eq_sum_apply [MeasurableSpace PlaneTree]
    [MeasurableSingletonClass PlaneTree] [Countable PlaneTree]
    (τ : DecoratedTree) (F : ℝ → ℝ) (t : PlaneTree) {C : Type*} [Fintype C]
    (p : PMF C) (graft : C → PlaneTree) (center : C → t.Vertex)
    (hg : ∀ c, Nonempty (adjoinLeafGraph t.vertexGraph (center c) ≃g (graft c).vertexGraph))
    (hp : ∀ u, (p.map center) u =
      (t.vertexGraph.degree u : ℝ≥0∞) / ((2 * t.size - 2 : ℕ) : ℝ≥0∞)) :
    (∫ s, F (decoratedObservable τ s.vertexGraph : ℝ) ∂(p.map graft).toMeasure) =
      ((2 * t.size - 2 : ℕ) : ℝ)⁻¹ *
        ∑ u : t.Vertex, (t.vertexGraph.degree u : ℝ) *
          F (decoratedObservable τ (adjoinLeafGraph t.vertexGraph u) : ℝ) := by
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ => trivial⟩
  let : MeasurableSpace t.Vertex := ⊤
  let : MeasurableSingletonClass t.Vertex := ⟨fun _ => trivial⟩
  let f (u : t.Vertex) : ℝ := F (decoratedObservable τ (adjoinLeafGraph t.vertexGraph u) : ℝ)
  calc
    _ = ∫ c, F (decoratedObservable τ (graft c).vertexGraph : ℝ) ∂p.toMeasure := by
      rw [← PMF.toMeasure_map graft p (measurable_of_countable graft)]
      exact integral_map (measurable_of_countable graft).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable
    _ = ∫ c, f (center c) ∂p.toMeasure := by
      apply integral_congr_ae
      filter_upwards with c
      obtain ⟨e⟩ := hg c
      exact congrArg (fun k : ℕ => F (k : ℝ)) (decoratedObservable_congr τ _ _ e.symm)
    _ = ∫ u, f u ∂(p.map center).toMeasure := by
      rw [← PMF.toMeasure_map center p (measurable_of_countable center),
        integral_map (measurable_of_countable center).aemeasurable
          (measurable_of_countable f).aestronglyMeasurable]
    _ = _ := by
      rw [integral_fintype (.of_finite (μ := (p.map center).toMeasure))]
      simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        hp,
        div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul,
        Finset.mul_sum, f]
      apply Finset.sum_congr rfl
      intro u _
      ring

private theorem power_le_of_mean_step (f : ℕ → ℝ) {p : ℝ} (hp : 1 ≤ p)
    (N : ℕ) (hN : 2 ≤ N) (hpos : 0 < f N)
    (hstep : ∀ n ≥ N, (1 + p / ((n : ℝ) - 1)) * f n ≤ f (n + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ N, (n : ℝ) ^ p ≤ C * f n := by
  let a (n : ℕ) : ℝ := ∏ j ∈ Finset.Ico 2 n, (1 + p / ((j : ℝ) - 1))⁻¹
  have hp₀ : 0 < p := by linarith
  have hbase {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) - 1 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ha (n : ℕ) : 0 < a n := by
    apply Finset.prod_pos
    intro j hj
    have := hbase (Finset.mem_Ico.mp hj).1
    positivity
  have hmon (n : ℕ) (hn : N ≤ n) : a N * f N ≤ a n * f n := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hk := hbase (hN.trans hn)
      have hq : 0 < 1 + p / ((n : ℝ) - 1) := by positivity
      have he : a (n + 1) = a n / (1 + p / ((n : ℝ) - 1)) := by
        simp only [a, Finset.prod_Ico_succ_top (hN.trans hn), div_eq_mul_inv]
      apply ih.trans
      rw [he, div_mul_eq_mul_div, le_div_iff₀ hq, mul_assoc, mul_comm (f n)]
      exact mul_le_mul_of_nonneg_left (hstep n hn) (ha n).le
  obtain ⟨_, B, _, hB, hb⟩ := normalization_product_power_bounds hp
  have hden : 0 < a N * f N := mul_pos (ha N) hpos
  refine ⟨B / (a N * f N), div_pos hB hden, ?_⟩
  intro n hn
  have hh := hmon n hn
  have hnn : 0 < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hf : 0 < f n := pos_of_mul_pos_right (hden.trans_le hh) (ha n).le
  have hbound : a n * f n ≤ (B / (n : ℝ) ^ p) * f n := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hnn.le]
    exact mul_le_mul_of_nonneg_right (hb n (hN.trans hn)).2 hf.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  have hw := (le_div_iff₀ (Real.rpow_pos_of_pos hnn p)).mp
    (hh.trans (hbound.trans_eq (div_mul_eq_mul_div _ _ _)))
  simpa [mul_comm ((n : ℝ) ^ p)] using hw

private theorem power_le_of_relative_mean_step (f : ℕ → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (s : ℕ) (hs : 2 ≤ s) (hpos : ∀ᶠ n in Filter.atTop, 0 < f n)
    (hnonneg : ∀ n, 0 ≤ f n)
    (hstep : ∀ n : ℕ, (1 + p / ((s + n : ℝ) - 1)) * f n ≤ f (n + 1)) :
    ∃ C > 0, ∃ γ : ℝ, ∀ᶠ m : ℕ in Filter.atTop,
      |(m : ℝ) ^ p| ≤ C * Real.log m ^ γ * |f (m - s)| := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpos
  let q (m : ℕ) := f (m - s)
  obtain ⟨C, hC, hb⟩ := power_le_of_mean_step q hp (s + N) (by omega)
    (by simpa only [q, Nat.add_sub_cancel_left] using hN N le_rfl) (by
      intro m hm
      let n := m - s
      have h₁ : s + n = m := by omega
      have h₂ : m + 1 - s = n + 1 := by omega
      have h₃ : (s + n : ℝ) = m := by exact_mod_cast h₁
      simpa only [q, h₂, h₃] using hstep n)
  refine ⟨C, hC, 0, Filter.eventually_atTop.mpr ⟨s + N, fun m hm => ?_⟩⟩
  simpa only [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.rpow_zero, mul_one, abs_of_nonneg (hnonneg _), q] using hb m hm

open MeasureTheory in
private theorem mul_mean_le_next {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (f g : Ω → ℝ) (a : ℝ) (hf : Integrable f μ)
    (h : (fun ω => a * f ω) ≤ᵐ[μ] μ[g | m]) :
    a * (∫ ω, f ω ∂μ) ≤ ∫ ω, g ω ∂μ := by
  rw [← integral_const_mul, ← integral_condExp (f := g) hm]
  exact integral_mono_ae (hf.const_mul a) integrable_condExp h

end BGW.RandomGrowth.AttachmentMartingaleAux
