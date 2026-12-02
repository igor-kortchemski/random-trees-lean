/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.Exploration
public import BGW.Spine.PointedShape
public import Mathlib.Topology.Instances.Discrete
import all BGW.Spine.ExplorationCore
import all BGW.Spine.ExplorationCycleAux
import all BGW.Spine.ExplorationLabelAux
import all BGW.Spine.PointedShapeAux
import Mathlib.Basic.Denumerable
import all BGW.Spine.PointedShapeQuotientAux

/-!
# Pointed explored shapes

Optional signed vertex labels on pointed marked quotients, finite-ball truncation, finite and
infinite Find/OFind constructions, and their local continuity interfaces.
-/

@[expose] public section

noncomputable section

open Filter Set
open BGW BGW.LocallyFinite
open scoped Topology

namespace BGW.Spine

/-! ## Pointed explored shapes -/

/-- Signed optional vertex labels with their own discrete topology; `none` means unlabelled.
-/
def VertexLabel := Option ℤ

/-- The discrete topology on optional signed vertex labels. -/
instance vertexLabelTopologicalSpace : TopologicalSpace VertexLabel := ⊥

/-- Every vertex-label subset is open. -/
instance vertexLabelDiscreteTopology : DiscreteTopology VertexLabel := ⟨rfl⟩

/-- Optional signed vertex labels are countable. -/
instance vertexLabelCountable : Countable VertexLabel :=
  inferInstanceAs (Countable (Option ℤ))

/-- The discrete measurable structure on optional signed vertex labels. -/
instance vertexLabelMeasurableSpace : MeasurableSpace VertexLabel := ⊤

/-- A pointed quotient tree with a separate root vertex label and every non-root vertex label
carried by its parent-edge mark. -/
@[ext] structure PointedEVTree where
  /-- The optional signed label of the root. -/
  rootLabel : VertexLabel
  /-- The pointed tree whose parent-edge marks carry the non-root vertex labels. -/
  body : PointedEdgeMarkedTree (ℝ × VertexLabel)

/-- Finite pointed EV balls reuse the existing finite marked quotient. -/
abbrev PointedEVPlaneTree := VertexLabel × PointedEdgeMarkedPlaneTree (ℝ × VertexLabel)

/-- The product equivalence used only to inherit topology and measurability. -/
private def pointedEVEquiv : PointedEVTree ≃
    VertexLabel × PointedEdgeMarkedTree (ℝ × VertexLabel) where
  toFun q := (q.rootLabel, q.body)
  invFun q := ⟨q.1, q.2⟩
  left_inv q := by cases q; rfl
  right_inv q := by cases q; rfl

/-- The EV quotient topology is the product topology through `pointedEVEquiv`. -/
@[no_expose]
instance pointedEVTopologicalSpace : TopologicalSpace PointedEVTree :=
  TopologicalSpace.induced pointedEVEquiv inferInstance

/-- EV pointed trees inherit Hausdorff separation from the existing marked quotient. -/
instance pointedEVT2Space : T2Space PointedEVTree :=
  T2Space.of_injective_continuous pointedEVEquiv.injective continuous_induced_dom

/-- EV pointed trees inherit second countability from the existing marked quotient. -/
instance pointedEVSecondCountableTopology : SecondCountableTopology PointedEVTree :=
  TopologicalSpace.secondCountableTopology_induced _ _ _

/-- The measurable structure is pulled back along the product equivalence. -/
@[no_expose]
instance pointedEVMeasurableSpace : MeasurableSpace PointedEVTree :=
  MeasurableSpace.comap pointedEVEquiv inferInstance

/-- The product equivalence is measurable in both directions. -/
private def pointedEVMeasurableEquiv : PointedEVTree ≃ᵐ
    VertexLabel × PointedEdgeMarkedTree (ℝ × VertexLabel) where
  toEquiv := pointedEVEquiv
  measurable_toFun := by
    intro s hs
    exact ⟨s, hs, rfl⟩
  measurable_invFun := by
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    have heq : pointedEVEquiv.symm ⁻¹' (pointedEVEquiv ⁻¹' t) = t := by
      ext z
      simp [pointedEVEquiv]
    rw [heq]
    exact ht

/-- The measurable EV structure is precisely its Borel structure. -/
instance pointedEVBorelSpace : BorelSpace PointedEVTree :=
  pointedEVMeasurableEquiv.measurableEmbedding.borelSpace ⟨rfl⟩

/-- Map every raw edge mark while preserving the underlying plane representative and quotient.
-/
def pointedMapMarks {α β : Type*} (f : α → β) :
    PointedEdgeMarkedTree α → PointedEdgeMarkedTree β :=
  Quotient.lift (fun x : EdgeMarkedTree α => pointedShape (x.1, fun u => f (x.2 u))) (by
    rintro x y ⟨e, he, hmarks⟩
    apply (pointedShape_eq_iff _ _).mpr
    refine ⟨e, he, ?_⟩
    intro u hu hne
    exact congrArg f (hmarks u hu hne))

/-- Mapping marks commutes with the quotient projection. -/
@[simp] theorem pointedMapMarks_shape {α β : Type*} (f : α → β) (x : EdgeMarkedTree α) :
    pointedMapMarks f (pointedShape x) = pointedShape (x.1, fun u => f (x.2 u)) := by
  rfl

/-- Map marks on a finite normalized pointed representative. -/
private def pointedPlaneMapMarks {α β : Type*} (f : α → β) :
    PointedEdgeMarkedPlaneTree α → PointedEdgeMarkedPlaneTree β :=
  Quotient.lift (fun x : PointedPlaneRep α =>
    pointedPlaneMk ⟨x.1, fun i => f (x.2 i)⟩) (by
      rintro x y ⟨e, he, hmarks⟩
      apply (pointedPlaneMk_eq_iff _ _).mpr
      refine ⟨e, he, ?_⟩
      intro i
      obtain ⟨j, hj, hmark⟩ := hmarks i
      exact ⟨j, hj, congrArg f hmark⟩)

/-- Mapping marks on a finite pointed quotient is continuous. -/
private theorem continuous_pointedPlaneMapMarks {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Continuous f) :
    Continuous (pointedPlaneMapMarks f) := by
  apply continuous_quot_lift
  apply continuous_sigma_iff.mpr
  intro t
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_pi fun i => hf.comp (continuous_apply i)))

/-- A continuous mark transformation descends to a continuous pointed-quotient map. -/
theorem continuous_pointedMapMarks {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Continuous f) : Continuous (pointedMapMarks f) := by
  rw [continuous_iInf_rng]
  intro k
  apply continuous_induced_rng.mpr
  change Continuous (pointedTruncate k ∘ pointedMapMarks f)
  have hfun : pointedTruncate k ∘ pointedMapMarks f =
      pointedPlaneMapMarks f ∘ pointedTruncate k := by
    funext q
    refine Quotient.inductionOn q ?_
    intro x
    rfl
  rw [hfun]
  exact (continuous_pointedPlaneMapMarks hf).comp (continuous_pointedTruncate k)

/-- Forget all vertex labels while retaining the pointed real-edge-marked quotient. -/
def forgetVertexLabels (q : PointedEVTree) : PointedEdgeMarkedTree ℝ :=
  pointedMapMarks Prod.fst q.body

/-- Forgetting vertex labels is continuous. -/
theorem continuous_forgetVertexLabels : Continuous forgetVertexLabels := by
  have hb : Continuous (fun q : PointedEVTree => q.body) :=
    continuous_snd.comp (f := pointedEVEquiv) continuous_induced_dom
  exact (continuous_pointedMapMarks continuous_fst).comp hb

/-- Forgetful projection commutes with the edge-map quotient projection for any root label. -/
@[simp] theorem pointedShape_forgetVertexLabels
    (r : VertexLabel) (x : EdgeMarkedTree (ℝ × VertexLabel)) :
    forgetVertexLabels ⟨r, pointedShape x⟩ =
      pointedShape (x.1, fun u => (x.2 u).1) := by
  rfl

/-- Truncate an EV tree by retaining its root label and the existing pointed body ball. -/
def pointedEVTruncate (k : ℕ) (q : PointedEVTree) : PointedEVPlaneTree :=
  (q.rootLabel, pointedTruncate k q.body)

/-- An EV truncation computes on a raw representative, retaining its arbitrary root label. -/
@[simp] theorem pointedEVTruncate_mk (k : ℕ) (r : VertexLabel)
    (x : EdgeMarkedTree (ℝ × VertexLabel)) :
    pointedEVTruncate k ⟨r, pointedShape x⟩ =
      (r, pointedPlaneShape (markedTruncate k x)) := by
  rfl
/-- Local EV convergence is eventual equality of the discrete root label together with local
convergence of the marked body. -/
theorem tendsto_pointedEV_iff {ι : Type*} {l : Filter ι}
    {q : ι → PointedEVTree} (y : PointedEVTree) :
    Tendsto q l (𝓝 y) ↔
      (∀ᶠ n in l, (q n).rootLabel = y.rootLabel) ∧
        ∀ k, Tendsto (fun n => pointedEVTruncate k (q n)) l
          (𝓝 (pointedEVTruncate k y)) := by
  rw [nhds_induced, tendsto_comap_iff]
  change Tendsto (fun n => ((q n).rootLabel, (q n).body)) l
    (𝓝 (y.rootLabel, y.body)) ↔ _
  rw [nhds_prod_eq]
  constructor
  · intro h
    have hroot := Filter.Tendsto.fst h
    have hbody := Filter.Tendsto.snd h
    refine ⟨?_, fun k => ?_⟩
    · exact (hroot.eventually (mem_nhds_discrete.mpr rfl)).mono fun n hn => hn.symm
    · have hk := (tendsto_pointed_iff y.body).mp hbody k
      exact hroot.prodMk_nhds hk
  · rintro ⟨hroot, hEV⟩
    apply Filter.Tendsto.prodMk (tendsto_nhds_of_eventually_eq hroot)
    exact (tendsto_pointed_iff y.body).mpr fun k => by
      have hk := hEV k
      rw [pointedEVTruncate, nhds_prod_eq] at hk
      exact Filter.Tendsto.snd hk

/-- Construct one pointed EV representative by attaching `label` to the root and parent edges.
-/
def pointedEVShape (label : Address → VertexLabel)
    (x : EdgeMarkedTree ℝ) : PointedEVTree :=
  ⟨label [], pointedShape (x.1, fun u => (x.2 u, if u = [] then none else label u))⟩

/-- Forgetting the vertex labels of a raw EV representative returns its real-marked shape. -/
@[simp] theorem forgetVertexLabels_pointedEVShape
    (label : Address → VertexLabel) (x : EdgeMarkedTree ℝ) :
    forgetVertexLabels (pointedEVShape label x) = pointedShape x := by
  rfl

/-- Rooted marked isomorphism preserves the finite composite EV representative. -/
private theorem pointedEVShape_findOFind_congr {x y : EdgeMarkedTree ℝ}
    (h : PointedMarkedIso x y) (k k' : ℕ) :
    pointedEVShape (findOFindLabel k k' x) x =
      pointedEVShape (findOFindLabel k k' y) y := by
  obtain ⟨f, hf, hmarks⟩ := h
  apply PointedEVTree.ext
  · change findOFindLabel k k' x [] = findOFindLabel k k' y []
    have hroot : (f ⟨[], present_nil x.1⟩).1 = [] := congrArg Subtype.val hf.1
    simpa only [hroot] using findOFindLabel_map_iso hf hmarks k k' [] (present_nil x.1)
  · apply (pointedShape_eq_iff _ _).mpr
    refine ⟨f, hf, fun u hu hne => ?_⟩
    apply Prod.ext
    · exact hmarks u hu hne
    · have hne' : (f ⟨u, hu⟩).1 ≠ [] := by
        intro himg
        have hroot : f ⟨u, hu⟩ = f ⟨[], present_nil x.1⟩ :=
          Subtype.ext (himg.trans (congrArg Subtype.val hf.1).symm)
        exact hne (congrArg Subtype.val (f.injective hroot))
      change (if u = [] then none else findOFindLabel k k' x u) =
        if (f ⟨u, hu⟩).1 = [] then none else findOFindLabel k k' y (f ⟨u, hu⟩).1
      rw [ite_eq_right hne, ite_eq_right hne']
      exact findOFindLabel_map_iso hf hmarks k k' u hu

private theorem findLabelInfty_map {x y : EdgeMarkedTree ℝ}
    {f : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u}}
    (hf : IsRootedTreeIso f)
    (hmarks : ∀ (u : Address) (hu : Present x.1 u), u ≠ [] →
      x.2 u = y.2 (f ⟨u, hu⟩).1) (u : Address) (hu : Present x.1 u) :
    findLabelInfty x u = findLabelInfty y (f ⟨u, hu⟩).1 := by
  have hroot : (f ⟨[], present_nil x.1⟩).1 = [] := congrArg Subtype.val hf.1
  have hiff : ∀ i, (findStep x)^[i] [] = u ↔
      (findStep y)^[i] [] = (f ⟨u, hu⟩).1 := by
    intro i
    obtain ⟨hi, hiter⟩ := findIterate_map hf hmarks i [] (present_nil x.1)
    rw [hroot] at hiter
    constructor
    · intro heq
      exact hiter.trans (congrArg (fun a => (f a).1) (Subtype.ext heq))
    · intro heq
      rw [hiter] at heq
      exact congrArg Subtype.val (f.injective (Subtype.ext heq))
  by_cases hx : ∃ i, (findStep x)^[i] [] = u
  · have hy : ∃ i, (findStep y)^[i] [] = (f ⟨u, hu⟩).1 :=
      ⟨hx.choose, (hiff _).mp hx.choose_spec⟩
    rw [findLabelInfty, findLabelInfty, dite_eq_left hx, dite_eq_left hy]
    congr 2
    have hfind : Nat.find hx = Nat.find hy := Nat.find_congr (x := Nat.find hx)
      (Nat.find_spec hx) (fun i _ => hiff i)
    exact congrArg (fun i : ℕ => (i : ℤ)) hfind
  · have hy : ¬∃ i, (findStep y)^[i] [] = (f ⟨u, hu⟩).1 := by
      intro hy
      exact hx ⟨hy.choose, (hiff hy.choose).mpr hy.choose_spec⟩
    rw [findLabelInfty, findLabelInfty, dite_eq_right hx, dite_eq_right hy]

private theorem ofindLabelInfty_map {x y : EdgeMarkedTree ℝ}
    {f : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u}}
    (hf : IsRootedTreeIso f)
    (hmarks : ∀ (u : Address) (hu : Present x.1 u), u ≠ [] →
      x.2 u = y.2 (f ⟨u, hu⟩).1) (u : Address) (hu : Present x.1 u) :
    ofindLabelInfty x u = ofindLabelInfty y (f ⟨u, hu⟩).1 := by
  have hroot : (f ⟨[], present_nil x.1⟩).1 = [] := congrArg Subtype.val hf.1
  have hiff : ∀ i, (ofindStep x)^[i + 1] [] = u ↔
      (ofindStep y)^[i + 1] [] = (f ⟨u, hu⟩).1 := by
    intro i
    obtain ⟨hi, hiter⟩ := ofindIterate_map hf hmarks (i + 1) [] (present_nil x.1)
    rw [hroot] at hiter
    constructor
    · intro heq
      exact hiter.trans (congrArg (fun a => (f a).1) (Subtype.ext heq))
    · intro heq
      rw [hiter] at heq
      exact congrArg Subtype.val (f.injective (Subtype.ext heq))
  by_cases hx : ∃ i, (ofindStep x)^[i + 1] [] = u
  · have hy : ∃ i, (ofindStep y)^[i + 1] [] = (f ⟨u, hu⟩).1 :=
      ⟨hx.choose, (hiff _).mp hx.choose_spec⟩
    rw [ofindLabelInfty, ofindLabelInfty, dite_eq_left hx,
      dite_eq_left hy]
    congr 2
    have hfind : Nat.find hx = Nat.find hy := Nat.find_congr (x := Nat.find hx)
      (Nat.find_spec hx) (fun i _ => hiff i)
    exact congrArg (fun i : ℕ => (i : ℤ)) hfind
  · have hy : ¬∃ i, (ofindStep y)^[i + 1] [] = (f ⟨u, hu⟩).1 := by
      intro hy
      exact hx ⟨hy.choose, (hiff hy.choose).mpr hy.choose_spec⟩
    rw [ofindLabelInfty, ofindLabelInfty, dite_eq_right hx, dite_eq_right hy]

private theorem findOFindLabelInfty_map {x y : EdgeMarkedTree ℝ}
    {f : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u}}
    (hf : IsRootedTreeIso f)
    (hmarks : ∀ (u : Address) (hu : Present x.1 u), u ≠ [] →
      x.2 u = y.2 (f ⟨u, hu⟩).1) (u : Address) (hu : Present x.1 u) :
    findOFindLabelInfty x u = findOFindLabelInfty y (f ⟨u, hu⟩).1 := by
  exact congrArg₂ (· <|> ·) (findLabelInfty_map hf hmarks u hu)
    (ofindLabelInfty_map hf hmarks u hu)

/-- Rooted marked isomorphism preserves the infinite composite EV representative. -/
private theorem pointedEVShape_findOFindInfty_congr {x y : EdgeMarkedTree ℝ}
    (h : PointedMarkedIso x y) :
    pointedEVShape (findOFindLabelInfty x) x =
      pointedEVShape (findOFindLabelInfty y) y := by
  obtain ⟨f, hf, hmarks⟩ := h
  apply PointedEVTree.ext
  · change findOFindLabelInfty x [] = findOFindLabelInfty y []
    have hroot : (f ⟨[], present_nil x.1⟩).1 = [] := congrArg Subtype.val hf.1
    simpa only [hroot] using findOFindLabelInfty_map hf hmarks [] (present_nil x.1)
  · apply (pointedShape_eq_iff _ _).mpr
    refine ⟨f, hf, fun u hu hne => ?_⟩
    apply Prod.ext
    · exact hmarks u hu hne
    · have hne' : (f ⟨u, hu⟩).1 ≠ [] := by
        intro himg
        have hroot : f ⟨u, hu⟩ = f ⟨[], present_nil x.1⟩ :=
          Subtype.ext (himg.trans (congrArg Subtype.val hf.1).symm)
        exact hne (congrArg Subtype.val (f.injective hroot))
      change (if u = [] then none else findOFindLabelInfty x u) =
        if (f ⟨u, hu⟩).1 = [] then none else findOFindLabelInfty y (f ⟨u, hu⟩).1
      rw [ite_eq_right hne, ite_eq_right hne']
      exact findOFindLabelInfty_map hf hmarks u hu

/-- The finite composite exploration descends to pointed non-plane edge-marked trees. -/
def pointedFindOFind (k k' : ℕ) : PointedEdgeMarkedTree ℝ → PointedEVTree :=
  Quotient.lift (fun x => pointedEVShape (findOFindLabel k k' x) x) (by
    intro x y h
    exact pointedEVShape_findOFind_congr h k k')

/-- The infinite composite exploration descends to pointed non-plane edge-marked trees. -/
def pointedFindOFindInfty : PointedEdgeMarkedTree ℝ → PointedEVTree :=
  Quotient.lift (fun x => pointedEVShape (findOFindLabelInfty x) x) (by
    intro x y h
    exact pointedEVShape_findOFindInfty_congr h)

/-- The finite pointed construction computes on raw representatives. -/
@[simp] theorem pointedFindOFind_shape (k k' : ℕ) (x : EdgeMarkedTree ℝ) :
    pointedFindOFind k k' (pointedShape x) = pointedEVShape (findOFindLabel k k' x) x := by
  rfl

/-- The infinite pointed construction computes on raw representatives. -/
@[simp] theorem pointedFindOFindInfty_shape (x : EdgeMarkedTree ℝ) :
    pointedFindOFindInfty (pointedShape x) = pointedEVShape (findOFindLabelInfty x) x := by
  rfl

/-- Finite exploration changes only vertex labels, not the pointed real-edge-marked tree. -/
@[simp] theorem forgetVertexLabels_pointedFindOFind (k k' : ℕ)
    (q : PointedEdgeMarkedTree ℝ) : forgetVertexLabels (pointedFindOFind k k' q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  rfl

/-- Infinite exploration changes only vertex labels, not the pointed real-edge-marked tree. -/
@[simp] theorem forgetVertexLabels_pointedFindOFindInfty (q : PointedEdgeMarkedTree ℝ) :
    forgetVertexLabels (pointedFindOFindInfty q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  rfl

/-- One-endedness descended from raw pointed representatives. -/
def PointedOneEnded (q : PointedEdgeMarkedTree ℝ) : Prop :=
  ∃ x, pointedShape x = q ∧ OneEnded x.1

/-- Property (I) descended from raw pointed representatives. -/
def PointedNoInfiniteIncreasingPath (q : PointedEdgeMarkedTree ℝ) : Prop :=
  ∃ x, pointedShape x = q ∧ NoInfiniteIncreasingPath x

/-- Property (D) descended from raw pointed representatives. -/
def PointedNoInfiniteDecreasingPath (q : PointedEdgeMarkedTree ℝ) : Prop :=
  ∃ x, pointedShape x = q ∧ NoInfiniteDecreasingPath x

/-- Finiteness of the present-vertex set descended from raw pointed representatives. -/
def PointedFiniteVertices {α : Type*} (q : PointedEdgeMarkedTree α) : Prop :=
  ∃ x, pointedShape x = q ∧ FiniteVertices x.1

/-- Finiteness of present vertices computes on a raw quotient representative. -/
@[simp] theorem pointedFiniteVertices_shape {α : Type*} (x : EdgeMarkedTree α) :
    PointedFiniteVertices (pointedShape x) ↔ FiniteVertices x.1 := by
  constructor
  · rintro ⟨y, hy, hfin⟩
    obtain ⟨f, _, _⟩ := (pointedShape_eq_iff y x).mp hy
    change {u | Present y.1 u}.Finite at hfin
    change {u | Present x.1 u}.Finite
    rw [← Set.finite_coe_iff] at hfin ⊢
    exact (Equiv.finite_iff f).mp hfin
  · intro hfin
    exact ⟨x, rfl, hfin⟩

private theorem map_isInfiniteRay {x y : EdgeMarkedTree ℝ}
    {f : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u}}
    (hf : IsRootedTreeIso f) {r : ℕ → ℕ} (hr : IsInfiniteRay x.1 r) :
    ∃ q : ℕ → ℕ, IsInfiniteRay y.1 q ∧ ∀ n,
      rayAddress q n = (f ⟨rayAddress r n, hr n⟩).1 := by
  let A : ℕ → Address := fun n => (f ⟨rayAddress r n, hr n⟩).1
  have hrlen : ∀ n, (rayAddress r n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [rayAddress, List.length_append, List.length_singleton, ih]
  have hAstep : ∀ n, A (n + 1) = A n ++
      [(A (n + 1)).getLast (by
        apply List.ne_nil_of_length_pos
        rw [pointed_rootedIso_length f hf.1 hf.2 (rayAddress r (n + 1)) (hr (n + 1)), hrlen]
        omega)] := by
    intro n
    have hadj : TreeAdjacent x.1 (rayAddress r n) (rayAddress r (n + 1)) := by
      refine ⟨hr n, hr (n + 1), Or.inr ⟨?_, ?_⟩⟩
      · intro hnil
        have hlen := congrArg List.length hnil
        simp only [rayAddress, List.length_append, List.length_singleton,
          List.length_nil] at hlen
        omega
      · simp only [rayAddress, List.dropLast_concat]
    have hmap := treeAdjacent_map hf (hr n) (hr (n + 1)) hadj
    have hne : A (n + 1) ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [pointed_rootedIso_length f hf.1 hf.2 (rayAddress r (n + 1)) (hr (n + 1)), hrlen]
      omega
    have hdrop : A n = (A (n + 1)).dropLast := by
      rcases hmap.2.2 with h | h
      · exfalso
        have hlen := congrArg List.length h.2
        have hlen' : (rayAddress r n).length - 1 = (rayAddress r (n + 1)).length := by
          calc
            _ = (A n).length - 1 := congrArg (· - 1)
              (pointed_rootedIso_length f hf.1 hf.2 _ (hr n)).symm
            _ = (A n).dropLast.length := List.length_dropLast.symm
            _ = (A (n + 1)).length := hlen
            _ = _ := pointed_rootedIso_length f hf.1 hf.2 _ (hr (n + 1))
        rw [hrlen, hrlen] at hlen'
        omega
      · exact h.2.symm
    have hs := List.dropLast_append_getLast hne
    rw [← hdrop] at hs
    exact hs.symm
  let q : ℕ → ℕ := fun n => (A (n + 1)).getLast (by
    apply List.ne_nil_of_length_pos
    rw [pointed_rootedIso_length f hf.1 hf.2 (rayAddress r (n + 1)) (hr (n + 1)), hrlen]
    omega)
  have hmap : ∀ n, rayAddress q n = A n := by
    intro n
    induction n with
    | zero => exact (congrArg Subtype.val hf.1).symm
    | succ n ih =>
      rw [rayAddress, hAstep, ih]
  refine ⟨q, fun n => ?_, hmap⟩
  rw [hmap n]
  exact (f ⟨rayAddress r n, hr n⟩).2

/-- One-endedness computes on a raw quotient representative. -/
@[simp] theorem pointedOneEnded_shape (x : EdgeMarkedTree ℝ) :
    PointedOneEnded (pointedShape x) ↔ OneEnded x.1 := by
  constructor
  · rintro ⟨y, hy, r, hr, huniq⟩
    obtain ⟨f, hf, _⟩ := (pointedShape_eq_iff y x).mp hy
    obtain ⟨q, hq, hqmap⟩ :=
      map_isInfiniteRay hf hr
    refine ⟨q, hq, fun s hs => ?_⟩
    obtain ⟨t, ht, htmap⟩ :=
      map_isInfiniteRay (isRootedTreeIso_symm hf) hs
    have htr := huniq t ht
    funext n
    have heq : (f.symm ⟨rayAddress q (n + 1), hq (n + 1)⟩).1 =
        (f.symm ⟨rayAddress s (n + 1), hs (n + 1)⟩).1 := by
      calc
        _ = rayAddress r (n + 1) := by
          simp only [hqmap (n + 1), f.symm_apply_apply]
        _ = rayAddress t (n + 1) := by rw [htr]
        _ = _ := htmap (n + 1)
    have haddr := (congrArg Subtype.val (f.symm.injective (Subtype.ext heq))).symm
    have hlast := congrArg List.getLast? haddr
    simpa only [rayAddress, List.getLast?_concat, Option.some.injEq] using hlast
  · intro hone
    exact ⟨x, rfl, hone⟩

/-- Property (I) computes on a raw quotient representative. -/
@[simp] theorem pointedNoInfiniteIncreasingPath_shape (x : EdgeMarkedTree ℝ) :
    PointedNoInfiniteIncreasingPath (pointedShape x) ↔ NoInfiniteIncreasingPath x := by
  constructor
  · rintro ⟨y, hy, hno⟩
    obtain ⟨f, hf, hmarks⟩ := (pointedShape_eq_iff y x).mp hy
    rintro ⟨p, hp, hpath⟩
    apply hno
    refine ⟨fun n => f.symm ⟨p n, (hpath n).1.1⟩, ?_, fun n =>
      ⟨treeAdjacent_map (isRootedTreeIso_symm hf) _ _ (hpath n).1, ?_⟩⟩
    · intro i j hij
      exact hp (congrArg Subtype.val (f.symm.injective (Subtype.ext hij)))
    · rw [← edgeLabel_map (isRootedTreeIso_symm hf) (hmarks_symm hf hmarks) (hpath n).1,
        ← edgeLabel_map (isRootedTreeIso_symm hf) (hmarks_symm hf hmarks) (hpath (n + 1)).1]
      exact (hpath n).2
  · intro hno
    exact ⟨x, rfl, hno⟩

/-- Property (D) computes on a raw quotient representative. -/
@[simp] theorem pointedNoInfiniteDecreasingPath_shape (x : EdgeMarkedTree ℝ) :
    PointedNoInfiniteDecreasingPath (pointedShape x) ↔ NoInfiniteDecreasingPath x := by
  constructor
  · rintro ⟨y, hy, hno⟩
    obtain ⟨f, hf, hmarks⟩ := (pointedShape_eq_iff y x).mp hy
    rintro ⟨p, hp, hpath⟩
    apply hno
    refine ⟨fun n => f.symm ⟨p n, (hpath n).1.1⟩, ?_, fun n =>
      ⟨treeAdjacent_map (isRootedTreeIso_symm hf) _ _ (hpath n).1, ?_⟩⟩
    · intro i j hij
      exact hp (congrArg Subtype.val (f.symm.injective (Subtype.ext hij)))
    · rw [← edgeLabel_map (isRootedTreeIso_symm hf) (hmarks_symm hf hmarks) (hpath (n + 1)).1,
        ← edgeLabel_map (isRootedTreeIso_symm hf) (hmarks_symm hf hmarks) (hpath n).1]
      exact (hpath n).2
  · intro hno
    exact ⟨x, rfl, hno⟩

/-- Quotient-lifted number of present addresses, with value zero on an infinite tree. -/
def pointedSize {α : Type*} : PointedEdgeMarkedTree α → ℕ :=
  Quotient.lift (fun x => vertexCount x.1) (by
    intro x y h
    obtain ⟨f, _, _⟩ := h
    apply Set.ncard_congr (fun u hu => (f ⟨u, hu⟩).1)
    · intro u hu
      exact (f ⟨u, hu⟩).2
    · intro a b ha hb hab
      exact congrArg Subtype.val (f.injective (Subtype.ext hab))
    · intro b hb
      let a := f.symm ⟨b, hb⟩
      exact ⟨a.1, a.2, by simp only [a, f.apply_symm_apply]⟩)

/-- Quotient size computes on raw representatives. -/
@[simp] theorem pointedSize_shape {α : Type*} (x : EdgeMarkedTree α) :
    pointedSize (pointedShape x) = vertexCount x.1 := by
  rfl

private def enumeratedAddresses (m : ℕ) : List Address :=
  (List.range m).map (Denumerable.ofNat Address)

private def replantNeighborhood (k m : ℕ) (x₀ : EdgeMarkedTree ℝ) :
    Set (EdgeMarkedTree ℝ) :=
  {z | truncate k z.1 = truncate k x₀.1} ∩
    {z | ∀ u ∈ enumeratedAddresses m, dist (z.2 u) (x₀.2 u) < 1 / (m + 1 : ℝ)}

private theorem isOpen_replantNeighborhood (k m : ℕ) (x₀ : EdgeMarkedTree ℝ) :
    IsOpen (replantNeighborhood k m x₀) := by
  apply IsOpen.inter
  · exact (pointed_isOpen_truncate_eq k (truncate k x₀.1)).preimage continuous_fst
  · rw [show {z : EdgeMarkedTree ℝ | ∀ u ∈ enumeratedAddresses m,
        dist (z.2 u) (x₀.2 u) < 1 / (m + 1 : ℝ)} =
        ⋂ u ∈ (enumeratedAddresses m).toFinset,
          {z : EdgeMarkedTree ℝ | dist (z.2 u) (x₀.2 u) < 1 / (m + 1 : ℝ)} by
      ext z
      simp]
    exact isOpen_biInter_finset fun u hu =>
      isOpen_lt (((continuous_apply u).comp continuous_snd).dist continuous_const)
        continuous_const

private theorem mem_replantNeighborhood {k m : ℕ} {x₀ z : EdgeMarkedTree ℝ} :
    z ∈ replantNeighborhood k m x₀ ↔ truncate k z.1 = truncate k x₀.1 ∧
      ∀ u ∈ enumeratedAddresses m, dist (z.2 u) (x₀.2 u) < 1 / (m + 1 : ℝ) := Iff.rfl

private theorem exists_replant_mem_nhds {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀)))
    {N : Set (EdgeMarkedTree ℝ)} (hN : N ∈ 𝓝 x₀) :
    ∀ᶠ n in atTop, ∃ z ∈ N, PointedMarkedIso z (x n) := by
  classical
  obtain ⟨r, ε, hε, hrep⟩ := exists_rep_mem_nhds x₀ hN
  have hk := (tendsto_pointed_iff (pointedShape x₀)).mp h r
  let X₀ : PointedPlaneRep ℝ :=
    ⟨truncate r x₀.1, edgeMarkVector (truncate r x₀.1) x₀.2⟩
  have hk' := (tendsto_pointedPlaneMk_iff X₀).mp hk
  filter_upwards [hk' ε hε] with n hn
  obtain ⟨y, heq, hclose⟩ := hn
  let X : PointedPlaneRep ℝ := ⟨truncate r (x n).1,
    edgeMarkVector (truncate r (x n).1) (x n).2⟩
  have hEq : RepRel Eq y X := by
    apply (pointedPlaneMk_eq_iff y X).mp
    exact heq.symm
  have hClose : RepRel (fun a b => dist a b < ε) y
      ⟨truncate r x₀.1, edgeMarkVector (truncate r x₀.1) x₀.2⟩ := hclose
  obtain ⟨z, hz, hiso⟩ := hrep (x n) y hEq hClose
  exact ⟨z, hz, hiso⟩

private noncomputable def replantBound {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀)))
    (k m : ℕ) : ℕ :=
  Classical.choose (eventually_atTop.mp (exists_replant_mem_nhds h
    ((isOpen_replantNeighborhood k m x₀).mem_nhds (by
      refine ⟨rfl, fun u hu => ?_⟩
      have hp : 0 < 1 / (m + 1 : ℝ) := by positivity
      simpa using hp))))

private theorem replantBound_spec {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀))) (k m n : ℕ)
    (hn : replantBound h k m ≤ n) :
    ∃ z ∈ replantNeighborhood k m x₀, PointedMarkedIso z (x n) := by
  have hev := exists_replant_mem_nhds h ((isOpen_replantNeighborhood k m x₀).mem_nhds (by
    refine ⟨rfl, fun u hu => ?_⟩
    have hp : 0 < 1 / (m + 1 : ℝ) := by positivity
    simpa using hp))
  have hall := (eventually_atTop.mp hev).choose_spec
  exact hall n hn

private noncomputable def replantLevel {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀)))
    (k n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => m = 0 ∨ replantBound h k m ≤ n) n

private theorem replantLevel_spec {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀))) (k n : ℕ) :
    replantLevel h k n = 0 ∨ replantBound h k (replantLevel h k n) ≤ n := by
  unfold replantLevel
  exact Nat.findGreatest_spec (P := fun m => m = 0 ∨ replantBound h k m ≤ n)
    (m := 0) (n := n) (Nat.zero_le n) (Or.inl rfl)

private theorem le_replantLevel {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀))) {k m n : ℕ}
    (hmn : m ≤ n) (hb : replantBound h k m ≤ n) : m ≤ replantLevel h k n := by
  apply Nat.le_findGreatest hmn
  exact Or.inr hb

private noncomputable def replanted {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀))) (k n : ℕ) :
    EdgeMarkedTree ℝ :=
  open scoped Classical in
  if hn : ∃ z ∈ replantNeighborhood k (replantLevel h k n) x₀, PointedMarkedIso z (x n) then
    Classical.choose hn
  else x n

private theorem replanted_spec {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀))) {k n : ℕ}
    (hn : ∃ z ∈ replantNeighborhood k (replantLevel h k n) x₀, PointedMarkedIso z (x n)) :
    replanted h k n ∈ replantNeighborhood k (replantLevel h k n) x₀ ∧
      PointedMarkedIso (replanted h k n) (x n) := by
  simpa only [replanted, dite_eq_left hn] using
    ⟨Classical.choose_spec hn |>.1, Classical.choose_spec hn |>.2⟩

private theorem truncate_eq_of_samePresentWithin {x y : Tree} {b : ℕ}
    (h : SamePresentWithin b x y) : truncate b y = truncate b x := by
  induction b generalizing x y with
  | zero => rfl
  | succ b ih =>
    have hd : degree y = degree x := by
      apply le_antisymm
      · by_contra! hn
        have hp : Present y [degree y] := ⟨by omega, le_rfl, trivial⟩
        exact (not_le_of_gt hn) ((h _ (by simp)).mpr hp).2.1
      · by_contra! hn
        have hp : Present x [degree x] := ⟨by omega, le_rfl, trivial⟩
        exact (not_le_of_gt hn) ((h _ (by simp)).mp hp).2.1
    apply PlaneTree.ext
    simp only [truncate, PlaneTree.children_node]
    apply List.ext_getElem
    · simp [hd]
    · intro i hy hx
      simp only [List.length_ofFn] at hy hx
      simp only [List.getElem_ofFn]
      apply ih
      intro u hu
      simpa only [present_cons, Nat.succ_le_succ_iff, Nat.zero_le, true_and,
        Nat.succ_le_of_lt hy, Nat.succ_le_of_lt hx] using
        h ((i + 1) :: u) (by simp only [List.length_cons]; omega)

private noncomputable def diagonalReplantRadius
    {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀)))
    (k n : ℕ) : ℕ :=
  Nat.findGreatest (fun r => k ≤ r ∧ replantBound h r r ≤ n) n

private theorem le_diagonalReplantRadius
    {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀)))
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (hb : replantBound h m m ≤ n) :
    m ≤ diagonalReplantRadius h k n :=
  Nat.le_findGreatest hmn ⟨hkm, hb⟩

private theorem diagonalReplantRadius_spec
    {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀)))
    {k n : ℕ} (hk : k ≤ n) (hb : replantBound h k k ≤ n) :
    k ≤ diagonalReplantRadius h k n ∧
      replantBound h (diagonalReplantRadius h k n) (diagonalReplantRadius h k n) ≤ n := by
  exact Nat.findGreatest_spec (P := fun r => k ≤ r ∧ replantBound h r r ≤ n)
    (m := k) (n := n) hk ⟨le_rfl, hb⟩

private noncomputable def diagonalReplanted
    {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀))) (k n : ℕ) :
    EdgeMarkedTree ℝ :=
  open scoped Classical in
  let r := diagonalReplantRadius h k n
  if hn : ∃ z ∈ replantNeighborhood r r x₀, PointedMarkedIso z (x n) then
    Classical.choose hn
  else x n

private theorem diagonalReplanted_spec
    {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀)))
    {k n : ℕ} (hk : k ≤ n) (hb : replantBound h k k ≤ n) :
    diagonalReplanted h k n ∈ replantNeighborhood (diagonalReplantRadius h k n)
        (diagonalReplantRadius h k n) x₀ ∧
      PointedMarkedIso (diagonalReplanted h k n) (x n) := by
  have hr := diagonalReplantRadius_spec h hk hb
  have hn : ∃ z ∈ replantNeighborhood (diagonalReplantRadius h k n)
      (diagonalReplantRadius h k n) x₀, PointedMarkedIso z (x n) :=
    replantBound_spec h _ _ n hr.2
  simpa only [diagonalReplanted, dite_eq_left hn] using
    ⟨Classical.choose_spec hn |>.1, Classical.choose_spec hn |>.2⟩

private noncomputable def resetReplantMarks (z x₀ : EdgeMarkedTree ℝ) : EdgeMarkedTree ℝ :=
  open scoped Classical in
  (z.1, fun u => if u = [] ∨ ¬Present z.1 u then x₀.2 u else z.2 u)

private theorem pointedMarkedIso_resetReplantMarks {z y x₀ : EdgeMarkedTree ℝ}
    (h : PointedMarkedIso z y) : PointedMarkedIso (resetReplantMarks z x₀) y := by
  classical
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨f, hf, ?_⟩
  intro u hu hne
  change Present z.1 u at hu
  change (if u = [] ∨ ¬Present z.1 u then x₀.2 u else z.2 u) = y.2 (f ⟨u, hu⟩).1
  rw [ite_eq_right (not_or_intro hne (not_not_intro hu))]
  exact hm u hu hne

/-- After quotient convergence, representatives can eventually be replanted isomorphically to
match the limiting `k`-truncation literally, with pointwise mark convergence. The replanted
sequence may depend on `k`. Root and absent-address marks take the limiting raw values and their
convergence is eventually constant. -/
theorem exists_replant_tendsto_of_tendsto_pointedShape
    {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    (h : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀))) (k : ℕ) :
    ∃ z : ℕ → EdgeMarkedTree ℝ,
      (∀ᶠ n in atTop, PointedMarkedIso (z n) (x n)) ∧
      (∀ᶠ n in atTop, truncate k (z n).1 = truncate k x₀.1) ∧
      ∀ u, Tendsto (fun n => (z n).2 u) atTop (𝓝 (x₀.2 u)) := by
  classical
  let z : ℕ → EdgeMarkedTree ℝ := fun n => resetReplantMarks (diagonalReplanted h k n) x₀
  refine ⟨z, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max k (replantBound h k k))] with n hn
    have hk : k ≤ n := le_trans (le_max_left _ _) hn
    have hb : replantBound h k k ≤ n := le_trans (le_max_right _ _) hn
    exact pointedMarkedIso_resetReplantMarks (diagonalReplanted_spec h hk hb).2
  · filter_upwards [eventually_ge_atTop (max k (replantBound h k k))] with n hn
    have hk : k ≤ n := le_trans (le_max_left _ _) hn
    have hb : replantBound h k k ≤ n := le_trans (le_max_right _ _) hn
    have hs := (diagonalReplanted_spec h hk hb).1
    have ht := (mem_replantNeighborhood.mp hs).1
    have hpres := samePresentWithin_of_truncate_eq ht
    have hkR : k ≤ diagonalReplantRadius h k n :=
      (diagonalReplantRadius_spec h hk hb).1
    exact truncate_eq_of_samePresentWithin (samePresentWithin_mono hpres hkR)
  · intro u
    by_cases hu : u = []
    · subst u
      apply tendsto_nhds_of_eventually_eq
      exact Filter.Eventually.of_forall fun n => by
        change (if [] = ([] : Address) ∨ ¬Present (diagonalReplanted h k n).1 [] then
          x₀.2 [] else (diagonalReplanted h k n).2 []) = x₀.2 []
        rw [ite_eq_left (Or.inl rfl)]
    by_cases hu₀ : Present x₀.1 u
    · have hraw : Tendsto (fun n => (diagonalReplanted h k n).2 u) atTop (𝓝 (x₀.2 u)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        let M := max k (max (max m (Encodable.encode u + 1)) 1)
        refine ⟨max (max k (replantBound h k k)) (max M (replantBound h M M)),
          fun n hn => ?_⟩
        have hn₀ : max k (replantBound h k k) ≤ n := le_trans (le_max_left _ _) hn
        have hk : k ≤ n := le_trans (le_max_left _ _) hn₀
        have hb : replantBound h k k ≤ n := le_trans (le_max_right _ _) hn₀
        have hnM : max M (replantBound h M M) ≤ n := le_trans (le_max_right _ _) hn
        have hMn : M ≤ n := le_trans (le_max_left _ _) hnM
        have hMb : replantBound h M M ≤ n := le_trans (le_max_right _ _) hnM
        have hMR : M ≤ diagonalReplantRadius h k n :=
          le_diagonalReplantRadius h (le_max_left _ _) hMn hMb
        have hmem := (mem_replantNeighborhood.mp (diagonalReplanted_spec h hk hb).1).2
        dsimp [M] at hMR
        have hu' : u ∈ enumeratedAddresses (diagonalReplantRadius h k n) := by
          unfold enumeratedAddresses
          apply List.mem_map.mpr
          refine ⟨Encodable.encode u, ?_, Denumerable.ofNat_encode u⟩
          apply List.mem_range.mpr
          have henc : Encodable.encode u + 1 ≤ diagonalReplantRadius h k n := by
            omega
          exact henc
        have hdist := hmem u hu'
        have hmR : m ≤ diagonalReplantRadius h k n := by
          omega
        have hfrac : 1 / (diagonalReplantRadius h k n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by
          apply one_div_le_one_div_of_le
          · exact_mod_cast (show 0 < m + 1 by omega)
          · exact_mod_cast (Nat.add_le_add_right hmR 1)
        exact lt_trans (lt_of_lt_of_le hdist hfrac) hm
      apply hraw.congr'
      let L := max k u.length
      filter_upwards [eventually_ge_atTop (max (max k (replantBound h k k))
        (max L (replantBound h L L)))] with n hn
      have hn₀ : max k (replantBound h k k) ≤ n := le_trans (le_max_left _ _) hn
      have hk : k ≤ n := le_trans (le_max_left _ _) hn₀
      have hb : replantBound h k k ≤ n := le_trans (le_max_right _ _) hn₀
      have hnL : max L (replantBound h L L) ≤ n := le_trans (le_max_right _ _) hn
      have hLR : L ≤ diagonalReplantRadius h k n :=
        le_diagonalReplantRadius h (le_max_left _ _)
          (le_trans (le_max_left _ _) hnL) (le_trans (le_max_right _ _) hnL)
      have ht := (mem_replantNeighborhood.mp (diagonalReplanted_spec h hk hb).1).1
      have hpres := samePresentWithin_of_truncate_eq ht
      have hlen : u.length ≤ diagonalReplantRadius h k n :=
        le_trans (le_max_right _ _) hLR
      have hup : Present (diagonalReplanted h k n).1 u := (hpres u hlen).mp hu₀
      change (diagonalReplanted h k n).2 u =
        if u = [] ∨ ¬Present (diagonalReplanted h k n).1 u then
          x₀.2 u else (diagonalReplanted h k n).2 u
      rw [ite_eq_right (not_or_intro hu (not_not_intro hup))]
    · apply tendsto_const_nhds.congr'
      let L := max k u.length
      filter_upwards [eventually_ge_atTop (max (max k (replantBound h k k))
        (max L (replantBound h L L)))] with n hn
      have hn₀ : max k (replantBound h k k) ≤ n := le_trans (le_max_left _ _) hn
      have hk : k ≤ n := le_trans (le_max_left _ _) hn₀
      have hb : replantBound h k k ≤ n := le_trans (le_max_right _ _) hn₀
      have hnL : max L (replantBound h L L) ≤ n := le_trans (le_max_right _ _) hn
      have hLR : L ≤ diagonalReplantRadius h k n :=
        le_diagonalReplantRadius h (le_max_left _ _)
          (le_trans (le_max_left _ _) hnL) (le_trans (le_max_right _ _) hnL)
      have ht := (mem_replantNeighborhood.mp (diagonalReplanted_spec h hk hb).1).1
      have hpres := samePresentWithin_of_truncate_eq ht
      have hlen : u.length ≤ diagonalReplantRadius h k n :=
        le_trans (le_max_right _ _) hLR
      have hup : ¬Present (diagonalReplanted h k n).1 u := fun hp => hu₀ ((hpres u hlen).mpr hp)
      change x₀.2 u = if u = [] ∨ ¬Present (diagonalReplanted h k n).1 u then
        x₀.2 u else (diagonalReplanted h k n).2 u
      rw [ite_eq_left (Or.inr hup)]

private theorem findOFindLabel_eq_of_iterates {x y : EdgeMarkedTree ℝ} (K : ℕ)
    (hf : ∀ i < K, (findStep y)^[i] [] = (findStep x)^[i] [])
    (ho : ∀ i < K + 2, (ofindStep y)^[i] [] = (ofindStep x)^[i] []) (u : Address) :
    findOFindLabel K K y u = findOFindLabel K K x u := by
  classical
  unfold findOFindLabel findLabel ofindLabel
  apply congrArg₂ (· <|> ·)
  · apply congrArg (fun o : Option ℕ => o.map (fun i => (i : ℤ) + 1))
    apply List.find?_congr
    intro i hi
    rw [hf i (List.mem_range.mp hi)]
  · apply congrArg (fun o : Option ℕ => o.map (fun i => -(i : ℤ)))
    apply List.find?_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [ho (i + 1) (by omega)]

private theorem exists_replant_explored_ball
    {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ} {k k' : ℕ → ℕ}
    (hq : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀)))
    (hone : OneEnded x₀.1) (hI : NoInfiniteIncreasingPath x₀)
    (hD : NoInfiniteDecreasingPath x₀) (hd : GenuineLabelsDistinct x₀)
    (hfin : ∀ n, FiniteVertices (x n).1) (hdn : ∀ n, GenuineLabelsDistinct (x n))
    (hk : Tendsto k atTop atTop) (hk' : Tendsto k' atTop atTop)
    (hb : ∀ n, k n + k' n + 1 ≤ vertexCount (x n).1) (b : ℕ) :
    ∃ z : ℕ → EdgeMarkedTree ℝ,
      (∀ᶠ n in atTop, PointedMarkedIso (z n) (x n) ∧
        truncate b (z n).1 = truncate b x₀.1 ∧
        ∀ u, Present (truncate b x₀.1).toLocallyFinite u →
          findOFindLabel (k n) (k' n) (z n) u = findOFindLabelInfty x₀ u) ∧
      ∀ u, Tendsto (fun n => (z n).2 u) atTop (𝓝 (x₀.2 u)) := by
  classical
  let t := truncate b x₀.1
  let s : Finset Address := t.finiteVertices_toLocallyFinite.toFinset
  have hlocal (u : Address) (hu : u ∈ s) :
      ∃ K, ∀ k k', K ≤ k → K ≤ k' →
        findOFindLabel k k' x₀ u = findOFindLabelInfty x₀ u ∧
          findOFindLabel k k' x₀ u ≠ none := by
    have hp : Present t.toLocallyFinite u := t.finiteVertices_toLocallyFinite.mem_toFinset.mp hu
    obtain ⟨w, hw, _⟩ := findOFindInfty_label_exists_unique x₀ hone hI hD hd
      (present_of_present_truncate hp)
    apply findOFindLabel_eventually_budget
    exact hw.elim (fun h => Or.inl ⟨w, h⟩) (fun h => Or.inr ⟨w, h⟩)
  choose budget hbudget using hlocal
  let K := s.attach.sup fun u => budget u.1 u.2
  obtain ⟨a, ha⟩ := locallyDetermined_iterates (inc := true)
    (no_infinite_findChain x₀ hI) K
  obtain ⟨a', ha'⟩ := locallyDetermined_iterates (inc := false)
    (no_infinite_ofindChain x₀ hD) (K + 2)
  let R := max (max a a') b
  obtain ⟨z, hz, hs, hmarks⟩ := exists_replant_tendsto_of_tendsto_pointedShape hq R
  have horder : ∀ᶠ n in atTop, SameOrderOn (truncAddresses R x₀) x₀.2 (z n).2 := by
    apply eventually_sameOrderOn (fun u _ => hmarks u)
    intro u hu v hv hne
    obtain ⟨hu₀, hu₁⟩ := mem_truncAddresses.mp hu
    obtain ⟨hv₀, hv₁⟩ := mem_truncAddresses.mp hv
    exact hd u v hu₀ hv₀ (present_of_present_truncate hu₁)
      (present_of_present_truncate hv₁) hne
  refine ⟨z, ?_, hmarks⟩
  filter_upwards [hz, hs, horder, hk.eventually_ge_atTop K, hk'.eventually_ge_atTop K]
    with n hiso hshape hord hK hK'
  have hpres := samePresentWithin_of_truncate_eq hshape
  have aR : a ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have aR' : a' ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have heq := findOFindLabel_eq_of_iterates K
    (ha (z n) (samePresentWithin_mono hpres aR) (sameOrderOn_mono (truncAddresses_mono aR) hord))
    (ha' (z n) (samePresentWithin_mono hpres aR')
      (sameOrderOn_mono (truncAddresses_mono aR') hord))
  have hzn : pointedShape (z n) = pointedShape (x n) := (pointedShape_eq_iff _ _).mpr hiso
  have hzfin : FiniteVertices (z n).1 := by
    apply (pointedFiniteVertices_shape (z n)).mp
    rw [hzn]
    exact (pointedFiniteVertices_shape (x n)).mpr (hfin n)
  have hzd : GenuineLabelsDistinct (z n) := by
    apply (pointedGenuineLabelsDistinct_shape (z n)).mp
    rw [hzn]
    exact (pointedGenuineLabelsDistinct_shape (x n)).mpr (hdn n)
  have hzb : k n + k' n + 1 ≤ vertexCount (z n).1 := by
    rw [← pointedSize_shape, hzn, pointedSize_shape]
    exact hb n
  refine ⟨hiso, ?_, fun u hu => ?_⟩
  · exact truncate_eq_of_samePresentWithin (samePresentWithin_mono hpres (le_max_right _ _))
  · have hus : u ∈ s := t.finiteVertices_toLocallyFinite.mem_toFinset.mpr hu
    have hKu : budget u hus ≤ K := Finset.le_sup (f := fun w => budget w.1 w.2)
      (s.mem_attach ⟨u, hus⟩)
    obtain ⟨hlim, hsome⟩ := hbudget u hus K K hKu hKu
    rw [findOFindLabel_mono_of_some hzfin hzd hK hK' hzb (by rw [heq]; exact hsome), heq, hlim]

private theorem tendsto_replanted_explored_ball {z : ℕ → EdgeMarkedTree ℝ}
    {x₀ : EdgeMarkedTree ℝ} {label : ℕ → Address → VertexLabel}
    {label₀ : Address → VertexLabel}
    (b : ℕ) (hshape : ∀ᶠ n in atTop, truncate b (z n).1 = truncate b x₀.1)
    (hlabel : ∀ᶠ n in atTop, ∀ u, Present (truncate b x₀.1).toLocallyFinite u →
      label n u = label₀ u)
    (hmarks : ∀ u, Tendsto (fun n => (z n).2 u) atTop (𝓝 (x₀.2 u))) :
    Tendsto (fun n => pointedEVTruncate b (pointedEVShape (label n) (z n))) atTop
      (𝓝 (pointedEVTruncate b (pointedEVShape label₀ x₀))) := by
  let t := truncate b x₀.1
  let m (n : ℕ) : EdgeMarks (ℝ × VertexLabel) := fun u =>
    ((z n).2 u, if u = [] then none else label n u)
  let m₀ : EdgeMarks (ℝ × VertexLabel) := fun u =>
    (x₀.2 u, if u = [] then none else label₀ u)
  have hroot : Tendsto (fun n => label n []) atTop (𝓝 (label₀ [])) :=
    tendsto_nhds_of_eventually_eq (hlabel.mono fun n hn => hn [] (present_nil _))
  have hvec : Tendsto (fun n => edgeMarkVector t (m n)) atTop (𝓝 (edgeMarkVector t m₀)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    let u := PlaneTree.positiveAddress (nonRootDfsAddress t i)
    have hu : Present t.toLocallyFinite u :=
      (PlaneTree.present_toLocallyFinite t _).mpr (nonRootDfsAddress_isVertex t i)
    have hcoord : ∀ᶠ n in atTop, (m n u).2 = (m₀ u).2 :=
      hlabel.mono fun n hn => by simp only [m, m₀, hn u hu]
    exact (hmarks u).prodMk_nhds (tendsto_nhds_of_eventually_eq hcoord)
  have hmk : Continuous
      (fun v : Fin (t.size - 1) → ℝ × VertexLabel => pointedPlaneMk ⟨t, v⟩) :=
    continuous_quot_mk.comp continuous_sigmaMk
  have hrep := hmk.continuousAt.tendsto.comp hvec
  apply (hroot.prodMk_nhds hrep).congr'
  filter_upwards [hshape] with n hn
  change (label n [], pointedPlaneMk ⟨t, edgeMarkVector t (m n)⟩) =
    (label n [], pointedPlaneShape (markedTruncate b ((z n).1, m n)))
  rw [pointedPlaneShape, markedTruncate_fst, edgeMarkVector_eq_planeEdgeMarkVector_markedTruncate]
  exact congrArg (fun T => (label n [], pointedPlaneMk ⟨T, edgeMarkVector T (m n)⟩)) hn.symm

/-- Generalized `Find_Continuous` ([FerayKortchemski2019], Lemma 2.11): diverging exploration
budgets on finite, globally distinctly labelled approximants converge to the infinite labels at
a one-ended limit satisfying (I)/(D) and global genuine-label distinctness. -/
theorem tendsto_pointedFindOFind_of_tendsto
    {q : ℕ → PointedEdgeMarkedTree ℝ} {q₀ : PointedEdgeMarkedTree ℝ} {k k' : ℕ → ℕ}
    (hq : Tendsto q atTop (𝓝 q₀))
    (hone : PointedOneEnded q₀)
    (hI : PointedNoInfiniteIncreasingPath q₀)
    (hD : PointedNoInfiniteDecreasingPath q₀)
    (hdistinct : pointedGenuineLabelsDistinct q₀)
    (hfin : ∀ n, PointedFiniteVertices (q n))
    (hdistinctn : ∀ n, pointedGenuineLabelsDistinct (q n))
    (hk : Tendsto k atTop atTop) (hk' : Tendsto k' atTop atTop)
    (hbudget : ∀ n, k n + k' n + 1 ≤ pointedSize (q n)) :
    Tendsto (fun n => pointedFindOFind (k n) (k' n) (q n)) atTop
      (𝓝 (pointedFindOFindInfty q₀)) := by
  obtain ⟨x₀, hx₀, hone₀⟩ := hone
  rw [← hx₀] at hq hI hD hdistinct ⊢
  have hraw : ∀ n, ∃ x : EdgeMarkedTree ℝ, pointedShape x = q n :=
    fun n => Quotient.mk_surjective (q n)
  choose x hx using hraw
  have hqx : Tendsto (fun n => pointedShape (x n)) atTop (𝓝 (pointedShape x₀)) := by
    simpa only [hx] using hq
  have hball := exists_replant_explored_ball hqx hone₀
    ((pointedNoInfiniteIncreasingPath_shape x₀).mp hI)
    ((pointedNoInfiniteDecreasingPath_shape x₀).mp hD)
    ((pointedGenuineLabelsDistinct_shape x₀).mp hdistinct)
    (fun n => (pointedFiniteVertices_shape (x n)).mp (by rw [hx n]; exact hfin n))
    (fun n => (pointedGenuineLabelsDistinct_shape (x n)).mp (by rw [hx n]; exact hdistinctn n))
    hk hk' (fun n => by rw [← pointedSize_shape, hx n]; exact hbudget n)
  refine (tendsto_pointedEV_iff (q := fun n => pointedFindOFind (k n) (k' n) (q n))
    (pointedFindOFindInfty (pointedShape x₀))).mpr ⟨?_, ?_⟩
  · obtain ⟨z, hz, _⟩ := hball 0
    filter_upwards [hz] with n hn
    have hiso := (pointedShape_eq_iff _ _).mpr hn.1
    simp only [← hx n, ← hiso, pointedFindOFind_shape, pointedFindOFindInfty_shape,
      pointedEVShape]
    exact hn.2.2 [] (present_nil _)
  · intro b
    obtain ⟨z, hz, hm⟩ := hball b
    have ht := tendsto_replanted_explored_ball
      (label := fun n => findOFindLabel (k n) (k' n) (z n))
      (label₀ := findOFindLabelInfty x₀) b
      (hz.mono fun _ hn => hn.2.1) (hz.mono fun _ hn => hn.2.2) hm
    rw [pointedFindOFindInfty_shape]
    apply ht.congr'
    filter_upwards [hz] with n hn
    have hiso := (pointedShape_eq_iff _ _).mpr hn.1
    simp only [← hx n, ← hiso, pointedFindOFind_shape]

/-- The half-and-half budgets of [FerayKortchemski2019], Lemma 2.11, on `(n+1)`-vertex
approximants, with no natural-subtraction or zero-size edge case. -/
theorem tendsto_pointedFindOFind_half_of_tendsto
    {q : ℕ → PointedEdgeMarkedTree ℝ} {q₀ : PointedEdgeMarkedTree ℝ}
    (hq : Tendsto q atTop (𝓝 q₀))
    (hone : PointedOneEnded q₀)
    (hI : PointedNoInfiniteIncreasingPath q₀)
    (hD : PointedNoInfiniteDecreasingPath q₀)
    (hdistinct : pointedGenuineLabelsDistinct q₀)
    (hdistinctn : ∀ n, pointedGenuineLabelsDistinct (q n))
    (hsize : ∀ n, pointedSize (q n) = n + 1) :
    Tendsto (fun n => pointedFindOFind ((n + 1) / 2) (n / 2) (q n)) atTop
      (𝓝 (pointedFindOFindInfty q₀)) := by
  refine tendsto_pointedFindOFind_of_tendsto hq hone hI hD hdistinct ?_ hdistinctn ?_ ?_ ?_
  · intro n
    obtain ⟨x, hx⟩ : ∃ x : EdgeMarkedTree ℝ, pointedShape x = q n :=
      Quotient.mk_surjective (q n)
    have hp := hsize n
    rw [← hx, pointedSize_shape] at hp
    rw [← hx, pointedFiniteVertices_shape]
    apply Set.finite_of_ncard_pos
    change 0 < vertexCount x.1
    rw [hp]
    exact Nat.succ_pos n
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (2 * m)] with n hn
    omega
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (2 * m)] with n hn
    omega
  · intro n
    rw [hsize n]
    omega

end BGW.Spine

end
