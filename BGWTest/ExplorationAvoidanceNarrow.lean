/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.ShapeExplorationLimit

/-!
# Narrow consumer for exploration avoidance

Whole-law convergence, budget arithmetic, measurable-map evaluation, and deterministic finite
signed-label fixtures exercise the public interface through ordinary imports.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.LocallyFinite
open scoped Topology unitInterval

namespace BGW.Spine

example : Tendsto (fun n : ℕ => (scaledUniformEdgeOrderPoissonShapeLaw n).map
    (pointedFindOFind ((n + 1) / 2) (n / 2))) atTop
    (𝓝 (poissonOnePointedUnitIidEdgeMarkLaw.map pointedFindOFindInfty)) :=
  tendsto_findOfind_shapeLaw

example : ((0 + 1) / 2, 0 / 2, 0 + 1) = (0, 0, 1) := by norm_num
example : ((1 + 1) / 2, 1 / 2, 1 + 1) = (1, 0, 2) := by norm_num
example : ((2 + 1) / 2, 2 / 2, 2 + 1) = (1, 1, 3) := by norm_num
example (n : ℕ) : (n + 1) / 2 + n / 2 + 1 = n + 1 := by omega

example : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (2 * m)] with n hn
  omega

example : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (2 * m)] with n hn
  omega

example (n : ℕ) : AEMeasurable (pointedFindOFind ((n + 1) / 2) (n / 2))
    (scaledUniformEdgeOrderPoissonShapeLaw n).toMeasure :=
  (measurable_pointedFindOFind ((n + 1) / 2) (n / 2)).aemeasurable

example : AEMeasurable pointedFindOFindInfty
    poissonOnePointedUnitIidEdgeMarkLaw.toMeasure :=
  aemeasurable_pointedFindOFindInfty_poissonOne

local instance : MeasurableSingletonClass VertexLabel :=
  ⟨fun _ => MeasurableSet.of_discrete⟩

private def rootOneCylinder : Set PointedEVTree := {q | q.rootLabel = some 1}

private theorem continuous_rootLabel : Continuous (fun q : PointedEVTree => q.rootLabel) := by
  rw [continuous_iff_seqContinuous]
  intro q z hz
  apply tendsto_nhds_of_eventually_eq
  exact (tendsto_pointedEV_iff z).mp hz |>.1.mono fun n hn => hn

private theorem measurableSet_rootOneCylinder : MeasurableSet rootOneCylinder := by
  change MeasurableSet ((fun q : PointedEVTree => q.rootLabel) ⁻¹' {some 1})
  exact continuous_rootLabel.measurable MeasurableSet.of_discrete

private theorem finite_rootLabel_one (k' : ℕ) (x : EdgeMarkedTree ℝ) :
    (pointedFindOFind 1 k' (pointedShape x)).rootLabel = some 1 := by
  change findOFindLabel 1 k' x [] = some 1
  norm_num [findOFindLabel, findLabel]

private theorem infinite_rootLabel_one (x : EdgeMarkedTree ℝ) :
    (pointedFindOFindInfty (pointedShape x)).rootLabel = some 1 := by
  change findOFindLabelInfty x [] = some 1
  have h : ∃ i, (findStep x)^[i] [] = [] := ⟨0, rfl⟩
  have hz : Nat.find h = 0 := (Nat.find_eq_zero h).mpr rfl
  simp [findOFindLabelInfty, findLabelInfty, h, hz]

private def fixtureEligible (inc : Bool) (x : EdgeMarkedTree ℝ)
    (b : Option ℝ) (v w : Address) : Prop :=
  TreeAdjacent x.1 v w ∧ ∀ r, b = some r →
    if inc then r < edgeLabel x v w else edgeLabel x v w < r

private def fixtureCandidate (inc : Bool) (x : EdgeMarkedTree ℝ)
    (b : Option ℝ) (v w : Address) : Prop :=
  fixtureEligible inc x b v w ∧ ∀ z, fixtureEligible inc x b v z →
    if inc then edgeLabel x v w ≤ edgeLabel x v z else edgeLabel x v z ≤ edgeLabel x v w

private def fixtureTransition (inc : Bool) (x : EdgeMarkedTree ℝ)
    (s t : Option ℝ × Address) : Prop :=
  (∃! w, fixtureCandidate inc x s.1 s.2 w) ∧ fixtureCandidate inc x s.1 s.2 t.2 ∧
    t.1 = some (edgeLabel x s.2 t.2)

private theorem fixtureTransition_of_one {inc : Bool} {x : EdgeMarkedTree ℝ}
    {b : Option ℝ} {v w : Address} (h : fixtureEligible inc x b v w)
    (huniq : ∀ z, fixtureEligible inc x b v z → z = w) :
    fixtureTransition inc x (b, v) (some (edgeLabel x v w), w) := by
  have hc : fixtureCandidate inc x b v w := ⟨h, fun z hz => by
    rw [huniq z hz]
    cases inc <;> simp⟩
  exact ⟨⟨w, hc, fun z hz => huniq z hz.1⟩, hc, rfl⟩

private theorem fixtureTransition_of_candidate {inc : Bool} {x : EdgeMarkedTree ℝ}
    {b : Option ℝ} {v w : Address} (hc : fixtureCandidate inc x b v w)
    (huniq : ∀ z, fixtureCandidate inc x b v z → z = w) :
    fixtureTransition inc x (b, v) (some (edgeLabel x v w), w) :=
  ⟨⟨w, hc, huniq⟩, hc, rfl⟩

private theorem fixtureTransition_of_find_min {x : EdgeMarkedTree ℝ}
    {b : Option ℝ} {v w : Address} (hw : fixtureEligible true x b v w)
    (hmin : ∀ z, fixtureEligible true x b v z → z ≠ w →
      edgeLabel x v w < edgeLabel x v z) :
    fixtureTransition true x (b, v) (some (edgeLabel x v w), w) := by
  apply fixtureTransition_of_candidate
  · refine ⟨hw, fun z hz => ?_⟩
    by_cases hzw : z = w
    · subst z; exact le_rfl
    · exact (hmin z hz hzw).le
  · intro z hz
    by_contra hzw
    have hlt := hmin z hz.1 hzw
    exact (not_le_of_gt hlt) (hz.2 w hw)

private theorem fixtureTransition_of_ofind_max {x : EdgeMarkedTree ℝ}
    {b : Option ℝ} {v w : Address} (hw : fixtureEligible false x b v w)
    (hmax : ∀ z, fixtureEligible false x b v z → z ≠ w →
      edgeLabel x v z < edgeLabel x v w) :
    fixtureTransition false x (b, v) (some (edgeLabel x v w), w) := by
  apply fixtureTransition_of_candidate
  · refine ⟨hw, fun z hz => ?_⟩
    by_cases hzw : z = w
    · subst z; exact le_rfl
    · exact (hmax z hz hzw).le
  · intro z hz
    by_contra hzw
    have hlt := hmax z hz.1 hzw
    exact (not_le_of_gt hlt) (hz.2 w hw)

private theorem fixtureTerminal_unique {inc : Bool} {x : EdgeMarkedTree ℝ}
    {p s t : Option ℝ × Address} (hs : Relation.ReflTransGen (fixtureTransition inc x) p s)
    (ht : Relation.ReflTransGen (fixtureTransition inc x) p t)
    (hs' : ∀ z, ¬fixtureEligible inc x s.1 s.2 z)
    (ht' : ∀ z, ¬fixtureEligible inc x t.1 t.2 z) : s = t := by
  induction hs using Relation.ReflTransGen.head_induction_on generalizing t with
  | refl =>
    rcases ht.cases_head with h | ⟨_, h, _⟩
    · exact h
    · exact (hs' _ h.2.1.1).elim
  | @head p q hp hq ih =>
    rcases ht.cases_head with rfl | ⟨b, hb, hbt⟩
    · exact (ht' _ hp.2.1.1).elim
    · obtain ⟨w, _, huniq⟩ := hp.1
      have hqb : q.2 = b.2 := (huniq _ hp.2.1).trans (huniq _ hb.2.1).symm
      have heq : q = b := Prod.ext (by rw [hp.2.2, hb.2.2, hqb]) hqb
      exact ih (heq.symm ▸ hbt) ht'

private theorem fixtureFindStep {x : EdgeMarkedTree ℝ} {v w : Address} {b : Option ℝ}
    (hchain : Relation.ReflTransGen (fixtureTransition true x) (none, v) (b, w))
    (hp : Present x.1 w) (hstop : ∀ z, ¬fixtureEligible true x b w z) :
    findStep x v = w := by
  have hreach : FindReaches x v w := (findReaches_iff _ _ _).mpr ⟨b, hchain, hp, hstop⟩
  refine findStep_eq ⟨_, hreach, fun z hz => ?_⟩ hreach
  obtain ⟨c, hzc, _, hzs⟩ := (findReaches_iff _ _ _).mp hz
  exact congrArg Prod.snd (fixtureTerminal_unique (inc := true) (x := x) hzc hchain hzs hstop)

private theorem fixtureOFindStep {x : EdgeMarkedTree ℝ} {v w : Address} {b : Option ℝ}
    (hchain : Relation.ReflTransGen (fixtureTransition false x) (none, v) (b, w))
    (hp : Present x.1 w) (hstop : ∀ z, ¬fixtureEligible false x b w z) :
    ofindStep x v = w := by
  have hreach : OFindReaches x v w := (ofindReaches_iff _ _ _).mpr ⟨b, hchain, hp, hstop⟩
  refine ofindStep_eq ⟨_, hreach, fun z hz => ?_⟩ hreach
  obtain ⟨c, hzc, _, hzs⟩ := (ofindReaches_iff _ _ _).mp hz
  exact congrArg Prod.snd (fixtureTerminal_unique (inc := false) (x := x) hzc hchain hzs hstop)

private theorem not_findReaches_of_two_candidates {x : EdgeMarkedTree ℝ} {v a b : Address}
    (ha : fixtureCandidate true x none v a) (hb : fixtureCandidate true x none v b)
    (hab : a ≠ b) : ¬∃ w, FindReaches x v w := by
  rintro ⟨w, h⟩
  obtain ⟨c, hchain, _, hstop⟩ := (findReaches_iff _ _ _).mp h
  rcases hchain.cases_head with heq | ⟨_, hfirst, _⟩
  · cases heq
    exact hstop a ha.1
  · obtain ⟨u, _, huniq⟩ := hfirst.1
    exact hab ((huniq a ha).trans (huniq b hb).symm)

private theorem not_ofindReaches_of_two_candidates {x : EdgeMarkedTree ℝ} {v a b : Address}
    (ha : fixtureCandidate false x none v a) (hb : fixtureCandidate false x none v b)
    (hab : a ≠ b) : ¬∃ w, OFindReaches x v w := by
  rintro ⟨w, h⟩
  obtain ⟨c, hchain, _, hstop⟩ := (ofindReaches_iff _ _ _).mp h
  rcases hchain.cases_head with heq | ⟨_, hfirst, _⟩
  · cases heq
    exact hstop a ha.1
  · obtain ⟨u, _, huniq⟩ := hfirst.1
    exact hab ((huniq a ha).trans (huniq b hb).symm)

private theorem present_finite (t : PlaneTree) (u : Address) :
    Present t.toLocallyFinite u ↔ u ∈ t.vertices.map PlaneTree.positiveAddress := by
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present h
    exact List.mem_map.mpr ⟨v, (PlaneTree.mem_vertices_iff _ _).mpr
      ((PlaneTree.present_toLocallyFinite _ _).mp h), rfl⟩
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact (PlaneTree.present_toLocallyFinite _ _).mpr ((PlaneTree.mem_vertices_iff _ _).mp hv)

private noncomputable def finiteNeighbors (t : PlaneTree) (u : Address) : List Address :=
  (t.vertices.map PlaneTree.positiveAddress).filter fun v =>
    u ∈ t.vertices.map PlaneTree.positiveAddress ∧
      ((u ≠ [] ∧ u.dropLast = v) ∨ (v ≠ [] ∧ v.dropLast = u))

private theorem mem_finiteNeighbors {t : PlaneTree} {u v : Address} :
    v ∈ finiteNeighbors t u ↔ TreeAdjacent t.toLocallyFinite u v := by
  simp only [finiteNeighbors, List.mem_filter]
  rw [TreeAdjacent, present_finite, present_finite]
  aesop

private theorem fixtureTreeAdjacent_comm {T : Tree} {u v : Address}
    (h : TreeAdjacent T u v) : TreeAdjacent T v u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem fixtureEdgeLabel_eq_left {x : EdgeMarkedTree ℝ} {u v : Address}
    (hadj : TreeAdjacent x.1 u v) (hu : u ≠ []) (h : v = u.dropLast) :
    edgeLabel x u v = x.2 u := by
  rw [edgeLabel, ite_eq_left hadj, ite_eq_left ⟨hu, h⟩]

private theorem fixtureEdgeLabel_eq_right {x : EdgeMarkedTree ℝ} {u v : Address}
    (hadj : TreeAdjacent x.1 u v) (hv : v ≠ []) (h : u = v.dropLast) :
    edgeLabel x u v = x.2 v := by
  rw [edgeLabel, ite_eq_left hadj, ite_eq_right]
  rintro ⟨-, heq⟩
  have hlen := congrArg List.length heq
  have hlen' := congrArg List.length h
  simp only [List.length_dropLast] at hlen hlen'
  have hpos : 0 < v.length := List.length_pos_iff.mpr hv
  omega

private theorem fixtureEdgeLabel_comm {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : edgeLabel x u v = edgeLabel x v u := by
  have hs := fixtureTreeAdjacent_comm h
  rcases h.2.2 with huv | hvu
  · rw [fixtureEdgeLabel_eq_left h huv.1 huv.2.symm,
      fixtureEdgeLabel_eq_right hs huv.1 huv.2.symm]
  · rw [fixtureEdgeLabel_eq_right h hvu.1 hvu.2.symm,
      fixtureEdgeLabel_eq_left hs hvu.1 hvu.2.symm]

private def singletonPlane : PlaneTree := .leaf
private def singletonTree : EdgeMarkedTree ℝ := (singletonPlane.toLocallyFinite, fun _ => 0)

private theorem singleton_noNeighbor (z : Address) : ¬TreeAdjacent singletonTree.1 [] z := by
  intro h
  have hz := mem_finiteNeighbors.mpr h
  simp [finiteNeighbors, singletonPlane] at hz

private theorem singleton_find : findStep singletonTree [] = [] := by
  apply fixtureFindStep (b := none) Relation.ReflTransGen.refl (present_nil _)
  intro z hz
  exact singleton_noNeighbor z hz.1

private theorem singleton_ofind : ofindStep singletonTree [] = [] := by
  apply fixtureOFindStep (b := none) Relation.ReflTransGen.refl (present_nil _)
  intro z hz
  exact singleton_noNeighbor z hz.1

example : findOFindLabel 0 0 singletonTree [] = some 0 := by
  norm_num [findOFindLabel, findLabel, ofindLabel, singleton_ofind]

example : (pointedEVTruncate 0 (pointedFindOFind 0 0 (pointedShape singletonTree))).1 =
    some 0 := by
  change findOFindLabel 0 0 singletonTree [] = some 0
  norm_num [findOFindLabel, findLabel, ofindLabel, singleton_ofind]

example (u : Address) (hu : Present (truncate 0 singletonTree.1).toLocallyFinite u) : u = [] := by
  rw [present_finite] at hu
  simpa [singletonTree, singletonPlane, truncate] using hu

private theorem singleton_distinct : GenuineLabelsDistinct singletonTree := by
  intro u v hu hv hp hq _
  change Present singletonPlane.toLocallyFinite u at hp
  rw [present_finite] at hp
  simp [singletonPlane, PlaneTree.positiveAddress] at hp
  exact (hu hp).elim

example : ∃! i : Fin (vertexCount singletonTree.1),
    (findStep singletonTree)^[i.1] [] = [] :=
  findStep_iterate_unique_of_finite singletonTree
    (PlaneTree.finiteVertices_toLocallyFinite _) singleton_distinct (present_nil _)

private def pathPlane : PlaneTree := .node [.node [.leaf]]

private def pathMark (a b : ℝ) (u : Address) : ℝ :=
  if u = [1] then a else if u = [1, 1] then b else 0

private def pathTree₂ (a b : ℝ) : EdgeMarkedTree ℝ :=
  (pathPlane.toLocallyFinite, pathMark a b)

private theorem path_adjacent {a b : ℝ} {u v : Address}
    (h : v ∈ finiteNeighbors pathPlane u) : TreeAdjacent (pathTree₂ a b).1 u v :=
  mem_finiteNeighbors.mp h

private theorem path_present (a b : ℝ) (u : Address) :
    Present (pathTree₂ a b).1 u ↔ u = [] ∨ u = [1] ∨ u = [1, 1] := by
  change Present pathPlane.toLocallyFinite u ↔ _
  rw [present_finite]
  simp [pathPlane, PlaneTree.positiveAddress]

private theorem path_edge_root_one (a b : ℝ) : edgeLabel (pathTree₂ a b) [] [1] = a := by
  have h : TreeAdjacent (pathTree₂ a b).1 [] [1] := path_adjacent (by
    simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_right h (by simp) rfl]
  simp [pathTree₂, pathMark]

private theorem path_edge_one_root (a b : ℝ) : edgeLabel (pathTree₂ a b) [1] [] = a := by
  have h : TreeAdjacent (pathTree₂ a b).1 [1] [] := path_adjacent (by
    simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left h (by simp) rfl]
  simp [pathTree₂, pathMark]

private theorem path_edge_one_two (a b : ℝ) : edgeLabel (pathTree₂ a b) [1] [1, 1] = b := by
  have h : TreeAdjacent (pathTree₂ a b).1 [1] [1, 1] := path_adjacent (by
    simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_right h (by simp) rfl]
  simp [pathTree₂, pathMark]

private theorem path_edge_two_one (a b : ℝ) : edgeLabel (pathTree₂ a b) [1, 1] [1] = b := by
  have h : TreeAdjacent (pathTree₂ a b).1 [1, 1] [1] := path_adjacent (by
    simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress])
  rw [fixtureEdgeLabel_eq_left h (by simp) rfl]
  simp [pathTree₂, pathMark]

private theorem path_initial (inc : Bool) (a b : ℝ) :
    fixtureTransition inc (pathTree₂ a b) (none, [])
      (some (edgeLabel (pathTree₂ a b) [] [1]), [1]) := by
  apply fixtureTransition_of_one
  · exact ⟨path_adjacent (by
      simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress]), by simp⟩
  · intro z hz
    have hzz := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] using hzz

private theorem path_ofind_root_of_lt {a b : ℝ} (hab : a < b) :
    ofindStep (pathTree₂ a b) [] = [1] := by
  apply fixtureOFindStep (Relation.ReflTransGen.single (path_initial false a b))
    ((path_present a b _).mpr (Or.inr (Or.inl rfl)))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
  rcases hzz with rfl | rfl
  · rw [path_edge_root_one, path_edge_one_root] at hlt
    exact (lt_irrefl a hlt).elim
  · rw [path_edge_root_one, path_edge_one_two] at hlt
    exact (not_lt_of_ge hab.le hlt).elim

private theorem path_ofind_middle_of_lt {a b : ℝ} (hab : a < b) :
    ofindStep (pathTree₂ a b) [1] = [1, 1] := by
  have h0 : fixtureTransition false (pathTree₂ a b) (none, [1])
      (some (edgeLabel (pathTree₂ a b) [1] [1, 1]), [1, 1]) := by
    apply fixtureTransition_of_ofind_max
    · exact ⟨path_adjacent (by
        simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz hne
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl
      · rw [path_edge_one_root, path_edge_one_two]
        exact hab
      · exact (hne rfl).elim
  apply fixtureOFindStep (Relation.ReflTransGen.single h0)
    ((path_present a b _).mpr (Or.inr (Or.inr rfl)))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz : z = [1] := by
    have h := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] using h
  subst z
  rw [path_edge_one_two, path_edge_two_one] at hlt
  exact (lt_irrefl b hlt).elim

private theorem path_ofind_root_of_gt {a b : ℝ} (hba : b < a) :
    ofindStep (pathTree₂ a b) [] = [1, 1] := by
  have h1 : fixtureTransition false (pathTree₂ a b)
      (some (edgeLabel (pathTree₂ a b) [] [1]), [1])
      (some (edgeLabel (pathTree₂ a b) [1] [1, 1]), [1, 1]) := by
    apply fixtureTransition_of_one
    · refine ⟨path_adjacent (by
        simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress]), ?_⟩
      intro r hr
      obtain rfl := Option.some.inj hr
      rw [path_edge_root_one, path_edge_one_two]
      exact hba
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
      rcases hzz with rfl | rfl
      · have hlt : _ < _ := hz.2 _ rfl
        rw [path_edge_root_one, path_edge_one_root] at hlt
        exact (lt_irrefl a hlt).elim
      · rfl
  apply fixtureOFindStep ((Relation.ReflTransGen.single (path_initial false a b)).tail h1)
    ((path_present a b _).mpr (Or.inr (Or.inr rfl)))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz : z = [1] := by
    have h := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] using h
  subst z
  rw [path_edge_one_two, path_edge_two_one] at hlt
  exact (lt_irrefl b hlt).elim

private theorem path_ofind_last_of_gt {a b : ℝ} (hba : b < a) :
    ofindStep (pathTree₂ a b) [1, 1] = [1] := by
  have h0 : fixtureTransition false (pathTree₂ a b) (none, [1, 1])
      (some (edgeLabel (pathTree₂ a b) [1, 1] [1]), [1]) := by
    apply fixtureTransition_of_one
    · exact ⟨path_adjacent (by
        simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress]), by simp⟩
    · intro z hz
      have hzz := mem_finiteNeighbors.mpr hz.1
      simpa [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] using hzz
  apply fixtureOFindStep (Relation.ReflTransGen.single h0)
    ((path_present a b _).mpr (Or.inr (Or.inl rfl)))
  intro z hz
  have hlt : _ < _ := hz.2 _ rfl
  have hzz := mem_finiteNeighbors.mpr hz.1
  simp [finiteNeighbors, pathPlane, PlaneTree.positiveAddress] at hzz
  rcases hzz with rfl | rfl
  · rw [path_edge_two_one, path_edge_one_root] at hlt
    exact (not_lt_of_ge hba.le hlt).elim
  · rw [path_edge_two_one, path_edge_one_two] at hlt
    exact (lt_irrefl b hlt).elim

example : ((scaledUniformEdgeOrderPoissonShapeLaw 0).map
    (pointedFindOFind ((0 + 1) / 2) (0 / 2))) rootOneCylinder = 0 := by
  change ((scaledUniformEdgeOrderPoissonShapeLaw 0).map (pointedFindOFind 0 0))
    rootOneCylinder = 0
  let q₀ := pointedShape (LocallyFinite.leaf, fun _ => (0 : ℝ))
  have hleaf : (LocallyFinite.leaf, fun _ => (0 : ℝ)) = singletonTree := by
    apply Prod.ext
    · exact PlaneTree.toLocallyFinite_leaf.symm
    · rfl
  rw [ProbabilityMeasure.map_apply _ (measurable_pointedFindOFind 0 0).aemeasurable
    measurableSet_rootOneCylinder]
  change ((scaledUniformEdgeOrderPoissonShapeLaw 0).toMeasure
    ((pointedFindOFind 0 0) ⁻¹' rootOneCylinder)).toNNReal = 0
  have hzero : (scaledUniformEdgeOrderPoissonShapeLaw 0).toMeasure = Measure.dirac q₀ :=
    congrArg (fun P : ProbabilityMeasure (PointedEdgeMarkedTree ℝ) => P.toMeasure)
      scaledUniformEdgeOrderPoissonShapeLaw_zero
  rw [hzero, Measure.dirac_apply' _ ((measurable_pointedFindOFind 0 0)
    measurableSet_rootOneCylinder)]
  have hnot : q₀ ∉ (pointedFindOFind 0 0) ⁻¹' rootOneCylinder := by
    change (pointedFindOFind 0 0 q₀).rootLabel ≠ (some 1 : VertexLabel)
    dsimp only [q₀]
    rw [hleaf]
    change findOFindLabel 0 0 singletonTree [] ≠ some 1
    norm_num [findOFindLabel, findLabel, ofindLabel, singleton_ofind]
  simp [hnot]

example : ((scaledUniformEdgeOrderPoissonShapeLaw 1).map
    (pointedFindOFind ((1 + 1) / 2) (1 / 2))) rootOneCylinder = 1 := by
  rw [ProbabilityMeasure.map_apply _ (measurable_pointedFindOFind 1 0).aemeasurable
    measurableSet_rootOneCylinder]
  have hpre : (pointedFindOFind 1 0) ⁻¹' rootOneCylinder = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    exact Quotient.inductionOn q (fun x => finite_rootLabel_one 0 x)
  rw [hpre, ProbabilityMeasure.coeFn_univ]

example : ((scaledUniformEdgeOrderPoissonShapeLaw 2).map
    (pointedFindOFind ((2 + 1) / 2) (2 / 2))) rootOneCylinder = 1 := by
  rw [ProbabilityMeasure.map_apply _ (measurable_pointedFindOFind 1 1).aemeasurable
    measurableSet_rootOneCylinder]
  have hpre : (pointedFindOFind 1 1) ⁻¹' rootOneCylinder = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    exact Quotient.inductionOn q (fun x => finite_rootLabel_one 1 x)
  rw [hpre, ProbabilityMeasure.coeFn_univ]

example : (poissonOnePointedUnitIidEdgeMarkLaw.map pointedFindOFindInfty)
    rootOneCylinder = 1 := by
  rw [ProbabilityMeasure.map_apply _ aemeasurable_pointedFindOFindInfty_poissonOne
    measurableSet_rootOneCylinder]
  have hpre : pointedFindOFindInfty ⁻¹' rootOneCylinder = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    exact Quotient.inductionOn q infinite_rootLabel_one
  rw [hpre, ProbabilityMeasure.coeFn_univ]

private theorem noIncreasing_of_finite {x : EdgeMarkedTree ℝ} (hfin : FiniteVertices x.1) :
    NoInfiniteIncreasingPath x := by
  rintro ⟨p, hp, hpath⟩
  exact (Set.infinite_of_injective_forall_mem hp (fun n => (hpath n).1.1)) hfin

private theorem noDecreasing_of_finite {x : EdgeMarkedTree ℝ} (hfin : FiniteVertices x.1) :
    NoInfiniteDecreasingPath x := by
  rintro ⟨p, hp, hpath⟩
  exact (Set.infinite_of_injective_forall_mem hp (fun n => (hpath n).1.1)) hfin

example : NoInfiniteIncreasingPath singletonTree ∧ NoInfiniteDecreasingPath singletonTree :=
  ⟨noIncreasing_of_finite (PlaneTree.finiteVertices_toLocallyFinite _),
    noDecreasing_of_finite (PlaneTree.finiteVertices_toLocallyFinite _)⟩

private def twoVertexPlane : PlaneTree := .node [.leaf]
private def twoVertexTree : EdgeMarkedTree ℝ :=
  (twoVertexPlane.toLocallyFinite, fun _ => 1 / 2)

example : NoInfiniteIncreasingPath twoVertexTree ∧ NoInfiniteDecreasingPath twoVertexTree :=
  ⟨noIncreasing_of_finite (PlaneTree.finiteVertices_toLocallyFinite _),
    noDecreasing_of_finite (PlaneTree.finiteVertices_toLocallyFinite _)⟩

private theorem twoVertex_present (u : Address) :
    Present twoVertexTree.1 u ↔ u = [] ∨ u = [1] := by
  change Present twoVertexPlane.toLocallyFinite u ↔ _
  rw [present_finite]
  simp [twoVertexPlane, PlaneTree.positiveAddress]

private theorem twoVertex_initial (inc : Bool) :
    fixtureTransition inc twoVertexTree (none, [])
      (some (edgeLabel twoVertexTree [] [1]), [1]) := by
  apply fixtureTransition_of_one
  · refine ⟨mem_finiteNeighbors.mp ?_, by simp⟩
    simp [finiteNeighbors, twoVertexPlane, PlaneTree.positiveAddress]
  · intro z hz
    have hzz := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, twoVertexPlane, PlaneTree.positiveAddress] using hzz

private theorem twoVertex_find : findStep twoVertexTree [] = [1] := by
  apply fixtureFindStep (Relation.ReflTransGen.single (twoVertex_initial true))
    ((twoVertex_present [1]).mpr (Or.inr rfl))
  intro z hz
  have hznil : z = [] := by
    have hzz := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, twoVertexPlane, PlaneTree.positiveAddress] using hzz
  subst z
  have hlt := hz.2 (edgeLabel twoVertexTree [] [1]) rfl
  rw [fixtureEdgeLabel_comm hz.1] at hlt
  exact (lt_irrefl _ hlt)

private theorem twoVertex_ofind : ofindStep twoVertexTree [] = [1] := by
  apply fixtureOFindStep (Relation.ReflTransGen.single (twoVertex_initial false))
    ((twoVertex_present [1]).mpr (Or.inr rfl))
  intro z hz
  have hznil : z = [] := by
    have hzz := mem_finiteNeighbors.mpr hz.1
    simpa [finiteNeighbors, twoVertexPlane, PlaneTree.positiveAddress] using hzz
  subst z
  have hlt := hz.2 (edgeLabel twoVertexTree [] [1]) rfl
  rw [fixtureEdgeLabel_comm hz.1] at hlt
  exact (lt_irrefl _ hlt)

private theorem twoVertex_labels :
    findOFindLabel 1 0 twoVertexTree [] = some 1 ∧
      findOFindLabel 1 0 twoVertexTree [1] = some 0 := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop, List.find?,
      Function.iterate_succ_apply', twoVertex_find, twoVertex_ofind]

example (a b : ℝ) : NoInfiniteIncreasingPath (pathTree₂ a b) ∧
    NoInfiniteDecreasingPath (pathTree₂ a b) :=
  ⟨noIncreasing_of_finite (PlaneTree.finiteVertices_toLocallyFinite _),
    noDecreasing_of_finite (PlaneTree.finiteVertices_toLocallyFinite _)⟩

private theorem singleton_labels : findOFindLabel 0 0 singletonTree [] = some 0 := by
  norm_num [findOFindLabel, findLabel, ofindLabel, singleton_ofind]

example (a b : ℝ) : pointedFindOFind 1 1 (pointedShape (pathTree₂ a b)) =
    pointedEVShape (findOFindLabel 1 1 (pathTree₂ a b)) (pathTree₂ a b) := by
  rw [pointedFindOFind_shape]

private theorem pointedFindOFind_eq_concrete (x : EdgeMarkedTree ℝ) (k k' : ℕ)
    (root : VertexLabel) (marks : Address → ℝ × VertexLabel)
    (hroot : findOFindLabel k k' x [] = root)
    (hlabels : ∀ u, Present x.1 u → u ≠ [] →
      (x.2 u, findOFindLabel k k' x u) = marks u) :
    pointedFindOFind k k' (pointedShape x) =
      ⟨root, pointedShape (x.1, marks)⟩ := by
  apply PointedEVTree.ext
  · exact hroot
  · apply (pointedShape_eq_iff _ _).mpr
    refine ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, ?_⟩
    intro u hu hne
    simp only [Equiv.refl_apply]
    simp only [hne, ↓reduceIte]
    exact hlabels u hu hne

example : pointedFindOFind 0 0 (pointedShape singletonTree) =
    ⟨some 0, pointedShape (singletonTree.1, fun _ => ((0 : ℝ), none))⟩ := by
  apply pointedFindOFind_eq_concrete _ _ _ _ _ singleton_labels
  intro u hu hne
  exfalso
  apply hne
  change Present singletonPlane.toLocallyFinite u at hu
  rw [present_finite] at hu
  simpa [singletonTree, singletonPlane, PlaneTree.positiveAddress] using hu

example : pointedFindOFind 1 0 (pointedShape twoVertexTree) =
    ⟨some 1, pointedShape (twoVertexTree.1, fun u =>
      if u = [] then ((1 : ℝ) / 2, none)
      else if u = [1] then ((1 : ℝ) / 2, some 0) else ((1 : ℝ) / 2, none))⟩ := by
  apply pointedFindOFind_eq_concrete _ _ _ _ _ twoVertex_labels.1
  intro u hu hne
  rcases (twoVertex_present u).mp hu with rfl | rfl
  · exact (hne rfl).elim
  · apply Prod.ext
    · simp [twoVertexTree]
    · exact twoVertex_labels.2

private theorem ascending_labels :
    findOFindLabel 1 1 (pathTree₂ (1 / 3) (2 / 3)) [] = some 1 ∧
    findOFindLabel 1 1 (pathTree₂ (1 / 3) (2 / 3)) [1] = some 0 ∧
    findOFindLabel 1 1 (pathTree₂ (1 / 3) (2 / 3)) [1, 1] = some (-1) := by
  have h0 := path_ofind_root_of_lt (show (1 : ℝ) / 3 < 2 / 3 by norm_num)
  have h1 := path_ofind_middle_of_lt (show (1 : ℝ) / 3 < 2 / 3 by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop, List.find?,
      Function.iterate_succ_apply', h0, h1]

example : pointedFindOFind 1 1 (pointedShape (pathTree₂ (1 / 3) (2 / 3))) =
    ⟨some 1, pointedShape ((pathTree₂ (1 / 3) (2 / 3)).1, fun u =>
      if u = [] then ((0 : ℝ), none)
      else if u = [1] then ((1 : ℝ) / 3, some 0)
      else if u = [1, 1] then ((2 : ℝ) / 3, some (-1))
      else ((0 : ℝ), none))⟩ := by
  apply pointedFindOFind_eq_concrete _ _ _ _ _ ascending_labels.1
  intro u hu hne
  rcases (path_present _ _ u).mp hu with rfl | rfl | rfl
  · exact (hne rfl).elim
  · apply Prod.ext
    · simp [pathTree₂, pathMark]
    · exact ascending_labels.2.1
  · apply Prod.ext
    · simp [pathTree₂, pathMark]
    · exact ascending_labels.2.2

private theorem descending_labels :
    findOFindLabel 1 1 (pathTree₂ (2 / 3) (1 / 3)) [] = some 1 ∧
    findOFindLabel 1 1 (pathTree₂ (2 / 3) (1 / 3)) [1] = some (-1) ∧
    findOFindLabel 1 1 (pathTree₂ (2 / 3) (1 / 3)) [1, 1] = some 0 := by
  have h0 := path_ofind_root_of_gt (show (1 : ℝ) / 3 < 2 / 3 by norm_num)
  have h1 := path_ofind_last_of_gt (show (1 : ℝ) / 3 < 2 / 3 by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [findOFindLabel, findLabel, ofindLabel, List.range, List.range.loop, List.find?,
      Function.iterate_succ_apply', h0, h1]

example : pointedFindOFind 1 1 (pointedShape (pathTree₂ (2 / 3) (1 / 3))) =
    ⟨some 1, pointedShape ((pathTree₂ (2 / 3) (1 / 3)).1, fun u =>
      if u = [] then ((0 : ℝ), none)
      else if u = [1] then ((2 : ℝ) / 3, some (-1))
      else if u = [1, 1] then ((1 : ℝ) / 3, some 0)
      else ((0 : ℝ), none))⟩ := by
  apply pointedFindOFind_eq_concrete _ _ _ _ _ descending_labels.1
  intro u hu hne
  rcases (path_present _ _ u).mp hu with rfl | rfl | rfl
  · exact (hne rfl).elim
  · apply Prod.ext
    · simp [pathTree₂, pathMark]
    · exact descending_labels.2.1
  · apply Prod.ext
    · simp [pathTree₂, pathMark]
    · exact descending_labels.2.2

/--
The two root fields are deliberately separate: the EV root is stored separately, whereas
parent-edge label storage puts `none` in the root junk coordinate.
-/
example (label : Address → VertexLabel) (x : EdgeMarkedTree ℝ) :
    (pointedEVShape label x).body =
      pointedShape (x.1, fun u => (x.2 u, if u = [] then none else label u)) := rfl

example (label : Address → VertexLabel) (x : EdgeMarkedTree ℝ) :
    (pointedEVShape label x).rootLabel = label [] := rfl

end BGW.Spine

end
