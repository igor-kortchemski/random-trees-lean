/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomGrowth.DecoratedEmbedding
import BGW.RandomGrowth.AttachmentMartingale

/-! Consumer checks for unplanted linear preferential attachment. -/

namespace BGW.RandomGrowth

open MeasureTheory ProbabilityTheory
open scoped BGW.RandomGrowth BGW.RandomGrowth.LpamCorner BigOperators ENNReal NNReal

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.graphIsoClassMeasurableSpace

private def edgeSeed : PlaneTree := PlaneTree.node [PlaneTree.leaf]

private def endpointSeed : PlaneTree := PlaneTree.node [edgeSeed]

private def centerSeed : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

/-- The size-two seed has total degree two at coordinate zero. -/
theorem twoVertex_seed (S : PlaneTree) (hS : S.size = 2) :
    ∀ᵐ ω ∂(seededLpamLaw S), observableProcess weightOne 0 ω = 2 := by
  filter_upwards [observableProcess_weightOne S 0] with ω hω
  norm_num [hS] at hω
  exact hω

example : lpamStep PlaneTree.leaf = PMF.pure edgeSeed := lpamStep_singleton

example : Fintype.card (LpamCorner edgeSeed) = 2 := card_lpamCorner edgeSeed

example : twoVertex.weight = 2 := twoVertex_weight

open scoped Classical in
private def twoVertexRecurrenceAt (S : PlaneTree) : Prop :=
  ∀ n, (seededLpamLaw S)[fun ω => observableProcess twoVertex (n + 1) ω |
      Filtration.piLE (X := fun _ : ℕ => PlaneTree) n] =ᵐ[seededLpamLaw S]
    fun ω => (1 + (2 : ℝ) / (2 * (S.size + n : ℝ) - 2)) *
        observableProcess twoVertex n ω +
      (2 * (S.size + n : ℝ) - 2)⁻¹ *
        (2 * observableProcess singletonLabelTwo n ω + 4 * observableProcess weightOne n ω)

example : twoVertexRecurrenceAt edgeSeed ∧ twoVertexRecurrenceAt endpointSeed ∧
    twoVertexRecurrenceAt centerSeed :=
  ⟨twoVertex_recurrence edgeSeed (by decide), twoVertex_recurrence endpointSeed (by decide),
    twoVertex_recurrence centerSeed (by decide)⟩

open scoped Classical in
private theorem next_mean (S : PlaneTree) (hS : 2 ≤ S.size) :
    (∫ ω, observableProcess twoVertex 1 ω ∂(seededLpamLaw S)) =
      (1 + (2 : ℝ) / (2 * (S.size : ℝ) - 2)) *
        (decoratedObservable twoVertex S.vertexGraph : ℝ) +
      (2 * (S.size : ℝ) - 2)⁻¹ *
        (2 * (decoratedObservable singletonLabelTwo S.vertexGraph : ℝ) +
          4 * (2 * (S.size : ℝ) - 2)) := by
  let μ := seededLpamLaw S
  have hzero : ∀ᵐ ω ∂μ, ω 0 = S := by
    have heval : Measurable (fun ω : ℕ → PlaneTree => ω 0) := measurable_pi_apply 0
    apply ae_of_ae_map heval.aemeasurable (p := (· = S))
    change ∀ᵐ t ∂(seededLpamLaw S).map (fun ω => ω 0), t = S
    rw [seededLpamLaw_map_zero S]
    simp
  rw [← integral_condExp ((Filtration.piLE (X := fun _ : ℕ => PlaneTree)).le 0)]
  calc
    _ = ∫ _ : ℕ → PlaneTree,
        ((1 + (2 : ℝ) / (2 * (S.size : ℝ) - 2)) * decoratedObservable twoVertex S.vertexGraph +
          (2 * (S.size : ℝ) - 2)⁻¹ *
            (2 * (decoratedObservable singletonLabelTwo S.vertexGraph : ℝ) +
              4 * (2 * (S.size : ℝ) - 2))) ∂μ := by
      apply integral_congr_ae
      filter_upwards [twoVertex_recurrence S hS 0, observableProcess_weightOne S 0, hzero]
        with ω hrec hweight hseed
      have hobs (τ : DecoratedTree) :
          observableProcess τ 0 ω = (decoratedObservable τ S.vertexGraph : ℝ) := by
        unfold observableProcess
        rw [hseed]
      rw [hweight, hobs twoVertex, hobs singletonLabelTwo] at hrec
      simpa only [Nat.cast_zero, add_zero] using hrec
    _ = _ := by simp [μ]

open scoped Classical in
private theorem degree_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.degree v = ∑ w, if G.Adj v w then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_eq_sum_ones, Finset.sum_filter]

open scoped Classical in
/-- The adjacent label-one pattern is enumerated by ordered adjacent pairs. -/
private theorem twoVertex_observable_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    decoratedObservable twoVertex G =
      ∑ u, ∑ v, if G.Adj u v then G.degree u * G.degree v else 0 := by
  classical
  let A := {p : V × V // G.Adj p.1 p.2}
  let pair (p : A) : Fin 2 → V := Fin.cases p.1.1 (fun _ => p.1.2)
  have adj01 : twoVertex.graph.Adj (0 : Fin 2) (1 : Fin 2) := by
    change (SimpleGraph.pathGraph 2).Adj 0 1
    simp [SimpleGraph.pathGraph_adj]
  let e : DecoratedEmbedding twoVertex G ≃ A :=
    { toFun φ := ⟨(φ.1 (0 : Fin 2), φ.1 (1 : Fin 2)), φ.1.map_rel adj01⟩
      invFun p :=
        ⟨{ toFun := pair p
           map_rel' := by
             intro x y h
             change (SimpleGraph.pathGraph 2).Adj x y at h
             fin_cases x <;> fin_cases y
             · exact ((SimpleGraph.pathGraph 2).irrefl h).elim
             · exact p.2
             · exact p.2.symm
             · exact ((SimpleGraph.pathGraph 2).irrefl h).elim },
          by
            intro x y h
            change pair p x = pair p y at h
            fin_cases x <;> fin_cases y
            · rfl
            · exact (p.2.ne h).elim
            · exact (p.2.ne h.symm).elim
            · rfl⟩
      left_inv φ := by
        apply Subtype.ext
        ext u
        change pair _ (u : Fin 2) = φ.1 u
        fin_cases u <;> rfl
      right_inv _ := rfl }
  unfold decoratedObservable
  calc
    _ = ∑ p : A, G.degree p.1.1 * G.degree p.1.2 := by
      apply Fintype.sum_equiv e
      intro φ
      change (∏ u : Fin 2, (G.degree (φ.1 u)).descFactorial 1) =
        G.degree (φ.1 (0 : Fin 2)) * G.degree (φ.1 (1 : Fin 2))
      simp [Fin.prod_univ_two]
    _ = ∑ p : V × V, if G.Adj p.1 p.2 then G.degree p.1 * G.degree p.2 else 0 := by
      change (∑ p : {p : V × V // G.Adj p.1 p.2}, G.degree p.1.1 * G.degree p.1.2) = _
      rw [← Finset.subtype_univ (fun p : V × V => G.Adj p.1 p.2)]
      rw [Finset.sum_subtype_eq_sum_filter (fun p : V × V => G.degree p.1 * G.degree p.2),
        Finset.sum_filter]
    _ = _ := Fintype.sum_prod_type _

open scoped Classical in
/-- The singleton of label two counts falling factorials of the target degrees. -/
private theorem singletonLabelTwo_observable_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    decoratedObservable singletonLabelTwo G = ∑ v, (G.degree v).descFactorial 2 := by
  classical
  let e : DecoratedEmbedding singletonLabelTwo G ≃ V :=
    { toFun φ := φ.1 (0 : Fin 1)
      invFun v :=
        ⟨{ toFun := fun _ => v
           map_rel' := by
             intro x y h
             have hxy : x = y := @Subsingleton.elim (Fin 1) inferInstance x y
             exact (singletonLabelTwo.graph.irrefl (hxy ▸ h)).elim },
          fun x y _ => @Subsingleton.elim (Fin 1) inferInstance x y⟩
      left_inv φ := by
        apply Subtype.ext
        ext u
        change φ.1 (0 : Fin 1) = φ.1 u
        rw [@Subsingleton.elim (Fin 1) inferInstance 0 u]
      right_inv _ := rfl }
  unfold decoratedObservable
  refine Fintype.sum_equiv e _ _ (fun φ => ?_)
  change (∏ u : Fin 1, (G.degree (φ.1 u)).descFactorial 2) =
    (G.degree (φ.1 (0 : Fin 1))).descFactorial 2
  simp

private theorem pathIso {n : ℕ} {S : PlaneTree} (e : Fin n ≃ S.Vertex)
    (address : Fin n → List ℕ) (ha : ∀ i, (e i).val = address i)
    (hc : ∀ i j, (i ≠ j ∧ ((∃ k, address j = address i ++ [k]) ∨
      ∃ k, address i = address j ++ [k])) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    Nonempty (SimpleGraph.pathGraph n ≃g S.vertexGraph) := by
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro i j
  rw [SimpleGraph.pathGraph_adj, PlaneTree.vertexGraph_adj_iff, ne_eq, e.injective.eq_iff]
  change (i ≠ j ∧ ((∃ k, (e j).val = (e i).val ++ [k]) ∨
    ∃ k, (e i).val = (e j).val ++ [k])) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
  rw [ha i, ha j]
  exact hc i j

private theorem edgePathIso : Nonempty (SimpleGraph.pathGraph 2 ≃g edgeSeed.vertexGraph) := by
  let e : Fin 2 ≃ edgeSeed.Vertex := edgeSeed.dfsEquiv
  refine pathIso e (fun i => if i.val = 0 then [] else [0]) ?_ ?_
  · intro i
    fin_cases i <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp

private theorem endpointPathIso :
    Nonempty (SimpleGraph.pathGraph 3 ≃g endpointSeed.vertexGraph) := by
  let e : Fin 3 ≃ endpointSeed.Vertex := endpointSeed.dfsEquiv
  refine pathIso e (fun i => if i.val = 0 then [] else if i.val = 1 then [0] else [0, 0]) ?_ ?_
  · intro i
    fin_cases i <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp

private theorem centerPathIso :
    Nonempty (SimpleGraph.pathGraph 3 ≃g centerSeed.vertexGraph) := by
  let e : Fin 3 ≃ centerSeed.Vertex := (Equiv.swap 0 1).trans centerSeed.dfsEquiv
  refine pathIso e (fun i => if i.val = 0 then [0] else if i.val = 1 then [] else [1]) ?_ ?_
  · intro i
    fin_cases i <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp

open scoped Classical in
private theorem pathTwo_values :
    decoratedObservable twoVertex (SimpleGraph.pathGraph 2) = 2 ∧
    decoratedObservable singletonLabelTwo (SimpleGraph.pathGraph 2) = 0 := by
  rw [twoVertex_observable_eq, singletonLabelTwo_observable_eq]
  have hd (G : SimpleGraph (Fin 2)) (h : G = SimpleGraph.pathGraph 2) (v : Fin 2) :
      G.degree v = 1 := by
    have ha (i j : Fin 2) : G.Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
      rw [h, SimpleGraph.pathGraph_adj]
    rw [degree_eq_sum G v]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ha]
    fin_cases v <;> norm_num
  simp_rw [hd _ rfl, SimpleGraph.pathGraph_adj]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Nat.descFactorial_succ]

open scoped Classical in
private theorem pathThree_values :
    decoratedObservable twoVertex (SimpleGraph.pathGraph 3) = 8 ∧
    decoratedObservable singletonLabelTwo (SimpleGraph.pathGraph 3) = 2 := by
  rw [twoVertex_observable_eq, singletonLabelTwo_observable_eq]
  have hd (G : SimpleGraph (Fin 3)) (h : G = SimpleGraph.pathGraph 3) (v : Fin 3) :
      G.degree v = (if v = 1 then 2 else 1) := by
    have ha (i j : Fin 3) : G.Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
      rw [h, SimpleGraph.pathGraph_adj]
    rw [degree_eq_sum G v]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ha]
    fin_cases v <;> norm_num
  simp_rw [hd _ rfl, SimpleGraph.pathGraph_adj]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Nat.descFactorial_succ]

open scoped Classical in
/-- From a single edge, the next adjacent-pair observable has mean eight. -/
theorem twoVertex_mean_edge_seed :
    ∫ ω, observableProcess twoVertex 1 ω
      ∂(seededLpamLaw (PlaneTree.node [PlaneTree.leaf])) = 8 := by
  obtain ⟨e⟩ := edgePathIso
  change (∫ ω, observableProcess twoVertex 1 ω ∂(seededLpamLaw edgeSeed)) = 8
  rw [next_mean edgeSeed (by decide), ← decoratedObservable_congr twoVertex _ _ e,
    ← decoratedObservable_congr singletonLabelTwo _ _ e, pathTwo_values.1, pathTwo_values.2]
  norm_num [show edgeSeed.size = 2 from rfl]

open scoped Classical in
/-- Starting at the endpoint-rooted three-vertex path gives next mean seventeen. -/
theorem twoVertex_mean_pathThree_endpoint :
    ∫ ω, observableProcess twoVertex 1 ω
      ∂(seededLpamLaw (PlaneTree.node [PlaneTree.node [PlaneTree.leaf]])) = 17 := by
  obtain ⟨e⟩ := endpointPathIso
  change (∫ ω, observableProcess twoVertex 1 ω ∂(seededLpamLaw endpointSeed)) = 17
  rw [next_mean endpointSeed (by decide), ← decoratedObservable_congr twoVertex _ _ e,
    ← decoratedObservable_congr singletonLabelTwo _ _ e, pathThree_values.1, pathThree_values.2]
  norm_num [show endpointSeed.size = 3 from rfl]

open scoped Classical in
/-- Starting at the center-rooted three-vertex path gives next mean seventeen. -/
theorem twoVertex_mean_pathThree_center :
    ∫ ω, observableProcess twoVertex 1 ω
      ∂(seededLpamLaw (PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf])) = 17 := by
  obtain ⟨e⟩ := centerPathIso
  change (∫ ω, observableProcess twoVertex 1 ω ∂(seededLpamLaw centerSeed)) = 17
  rw [next_mean centerSeed (by decide), ← decoratedObservable_congr twoVertex _ _ e,
    ← decoratedObservable_congr singletonLabelTwo _ _ e, pathThree_values.1, pathThree_values.2]
  norm_num [show centerSeed.size = 3 from rfl]

open scoped Classical in
private def recurrenceAt (c : DecoratedTree → DecoratedTree →₀ ℝ) (S : PlaneTree) : Prop :=
  ∀ τ, 1 < τ.weight → ∀ n,
    (seededLpamLaw S)[fun ω => observableProcess τ (n + 1) ω |
      Filtration.piLE (X := fun _ : ℕ => PlaneTree) n] =ᵐ[seededLpamLaw S]
    fun ω => (1 + (τ.weight : ℝ) / (2 * (S.size + n : ℝ) - 2)) *
        observableProcess τ n ω +
      (2 * (S.size + n : ℝ) - 2)⁻¹ *
        ∑ σ ∈ (c τ).support, c τ σ * observableProcess σ n ω

example :
    ∃ c : DecoratedTree → DecoratedTree →₀ ℝ,
      recurrenceAt c edgeSeed ∧ recurrenceAt c endpointSeed ∧ recurrenceAt c centerSeed := by
  obtain ⟨c, _, _, hc⟩ := exists_decorated_recurrence
  exact ⟨c, hc edgeSeed (by decide), hc endpointSeed (by decide), hc centerSeed (by decide)⟩

private def martingaleAt (a : ℕ → DecoratedTree → DecoratedTree →₀ ℝ) (S : PlaneTree) :
    Prop :=
  ∀ τ, Martingale (attachmentProcess a τ S)
      (Filtration.piLE (X := fun _ : ℕ => PlaneTree)) (seededLpamLaw S) ∧
    ∃ R : ℝ≥0, ∀ n,
      eLpNorm (attachmentProcess a τ S n) 2 (seededLpamLaw S) ≤ (R : ℝ≥0∞)

private def normalizedWeightOneAt (a : ℕ → DecoratedTree → DecoratedTree →₀ ℝ)
    (S : PlaneTree) : Prop :=
  ∀ n, ∀ᵐ ω ∂(seededLpamLaw S), attachmentProcess a weightOne S n ω = 1

example :
    ∃ a : ℕ → DecoratedTree → DecoratedTree →₀ ℝ,
      martingaleAt a edgeSeed ∧ martingaleAt a endpointSeed ∧ martingaleAt a centerSeed ∧
      normalizedWeightOneAt a edgeSeed ∧ normalizedWeightOneAt a endpointSeed ∧
      normalizedWeightOneAt a centerSeed := by
  obtain ⟨a, htriangular, _, _, ha⟩ := exists_attachmentMartingale
  refine ⟨a, ha edgeSeed (by decide), ha endpointSeed (by decide), ha centerSeed (by decide),
    attachmentProcess_weightOne a htriangular edgeSeed (by decide),
    attachmentProcess_weightOne a htriangular endpointSeed (by decide),
    attachmentProcess_weightOne a htriangular centerSeed (by decide)⟩

end BGW.RandomGrowth
