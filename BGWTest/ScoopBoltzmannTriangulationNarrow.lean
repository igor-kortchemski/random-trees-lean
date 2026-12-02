/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopBoltzmannTriangulation
public import Mathlib.Probability.ConditionalProbability

/-! # Narrow checks for exposure-Boltzmann triangulations -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open BGW.PlaneTree BGW.Looptrees
open scoped ENNReal NNReal BGW.RandomMaps.ExposureDiscrete

namespace BGW.RandomMaps

/-! ## Test fixtures and consumers -/

private theorem acceptance_forest_eq_nil_of_sizes_sum_zero (ts : List PlaneTree)
    (h : (ts.map PlaneTree.size).sum = 0) : ts = [] := by
  have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
    simpa only [List.length_map] using List.length_le_sum_of_one_le (ts.map PlaneTree.size)
      (by
        intro m hm
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
        exact PlaneTree.size_pos s)
  rw [h] at hle
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem acceptance_eq_leaf_of_size_one {t : PlaneTree} (ht : t.size = 1) : t = .leaf := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hzero : (ts.map PlaneTree.size).sum = 0 := by omega
    rw [acceptance_forest_eq_nil_of_sizes_sum_zero ts hzero]
    rfl

private theorem acceptance_eq_chain_of_size_two {t : PlaneTree} (ht : t.size = 2) :
    t = .node [.node []] := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    cases ts with
    | nil => simp at ht
    | cons s ts =>
      have hs : s.size = 1 := by
        simp only [List.map_cons, List.sum_cons] at ht
        have := PlaneTree.size_pos s
        have := PlaneTree.size_pos (t := .node ts)
        omega
      have hzero : (ts.map PlaneTree.size).sum = 0 := by
        simp only [List.map_cons, List.sum_cons, hs] at ht
        omega
      rw [acceptance_forest_eq_nil_of_sizes_sum_zero ts hzero, acceptance_eq_leaf_of_size_one hs]
      rfl

/-- The three-vertex white--black--white chain coding `singleEdge`. (Fixture) -/
def singleEdgeTree : PlaneTree := PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]

/-- Scooping the single-edge map gives the three-vertex chain. (Fixture) -/
theorem exposureScoopTree_singleEdge :
    ExposureBoundaryMap.scoopTree (some ⟨1, singleEdge⟩) = singleEdgeTree := by
  rw [ExposureBoundaryMap.scoopTree_some, BoundaryMap.scoopSplit_fst_fst]
  obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective singleEdge
  have h := (eq_singleEdge_iff singleEdge).mp rfl
  rw [← hR] at h ⊢
  rw [BoundaryMap.scoopTree_ofRaw]
  have hp : R.perimeter = 2 := by simpa using h.2.1
  have he : Nat.card R.ExteriorVertex = 2 := by
    have hs : R.IsSimpleBoundary := by simpa using h.1
    change Nat.card R.ExteriorVertex = R.perimeter at hs
    omega
  have hc : Nat.card R.Component = 1 := by
    have hc' := R.natCard_component_add_natCard_exteriorVertex
    rw [he, hp] at hc'
    omega
  have hb : Nat.card (BlackVertex R.scoopTree) = 1 := by
    rw [R.natCard_blackVertex_scoopTree, hc]
  have hsize : R.scoopTree.size = 3 := by rw [R.size_scoopTree, hp]
  generalize ht : R.scoopTree = t at hb hsize ⊢
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at hsize
    | cons s ts =>
      cases ts with
      | nil =>
        have hs : s.size = 2 := by
          simp only [PlaneTree.size_node, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil] at hsize
          omega
        rw [acceptance_eq_chain_of_size_two hs]
        rfl
      | cons u us =>
        exfalso
        let b₀ : BlackVertex (PlaneTree.node (s :: u :: us)) :=
          ⟨⟨[0], (PlaneTree.isVertex_singleton_iff _ _).mpr (by simp)⟩, ⟨0, rfl⟩⟩
        let b₁ : BlackVertex (PlaneTree.node (s :: u :: us)) :=
          ⟨⟨[1], (PlaneTree.isVertex_singleton_iff _ _).mpr (by simp)⟩, ⟨0, rfl⟩⟩
        obtain ⟨b, hbu⟩ := Nat.card_eq_one_iff_exists.mp hb
        have heq : b₀ = b₁ := (hbu b₀).trans (hbu b₁).symm
        have ha := congrArg (fun b : BlackVertex (PlaneTree.node (s :: u :: us)) =>
          b.1.1) heq
        simp [b₀, b₁] at ha

/-- `singleEdge` has two total vertices, two exposed vertices and perimeter two. (Fixture) -/
theorem criticalExposureWeight_singleEdge (a : ℝ≥0) :
    criticalExposureWeight a (some ⟨1, singleEdge⟩) =
      criticalExposureRadius ^ 2 * (12 : ℝ≥0)⁻¹ ^ 2 * a ^ 2 := by
  obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective singleEdge
  have h := (eq_singleEdge_iff singleEdge).mp rfl
  rw [← hR] at h ⊢
  simp only [criticalExposureWeight_some_apply, h.2.2.1, ↓reduceIte,
    ExposureBoundaryMap.totalVertexCount_some,
    ExposureBoundaryMap.exposedVertexCount_some_ofRaw, BoundaryMap.innerVertexCount_ofRaw,
    BoundaryMap.perimeter_ofRaw]
  have hp : R.perimeter = 2 := by simpa using h.2.1
  have he : Nat.card R.ExteriorVertex = 2 := by
    have hs : R.IsSimpleBoundary := by simpa using h.1
    change Nat.card R.ExteriorVertex = R.perimeter at hs
    omega
  have hi : R.innerVertexCount = 0 := by simpa using h.2.2.2
  rw [hi, he, hp]

/-- Mass of the whole three-vertex tree fibre (all perimeter-two simple fillings). The
`singleEdge` map is one atom of weight `r_c^2 * 12^(-2) * a^2`. (Fixture) -/
theorem scoopTree_gwQ_singleEdge {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) :
    exposureTreeFibreMass a singleEdgeTree =
      ((criticalExposureTreeFactor a ^ 3 *
        ((1 - criticalExposureXi a) ^ 2 * criticalExposureXi a *
          criticalBlackOffspring 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [gwQ_treeAtom ha0 ha1]
  norm_num [exposureTreeWeight_def, singleEdgeTree, exposureTwoTypeWeights_def,
    BGW.Multitype.TwoType.twoTypeWeight, BGW.Multitype.TwoType.geometricWeights,
    PlaneTree.leaf, BGW.Multitype.TwoType.parityWeights_even_node,
    BGW.Multitype.TwoType.parityWeights_odd_node]
  ring

/-- The unique plane tree of size two: the perimeter-one conditioned tree is a point mass.
(Fixture) -/
def perimeterOneConditionedTree : PlaneTree := PlaneTree.node [PlaneTree.leaf]

/-- The actual perimeter-one conditioned transport, using only ordinary imports and the exported
`ExposureDiscrete` scope for the plane-tree and size-cell spaces. The size-two tree is unique, so
its transported size-two `sizePMF` law is the displayed point mass. (Fixture) -/
theorem map_scoopTree_cond_criticalExposureMeasure_perimeter_one
    {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) :
    Measure.map ExposureBoundaryMap.scoopTree
        ((criticalExposureMeasure a)[|{M | ExposureBoundaryMap.perimeter M = 1}]) =
      Measure.dirac perimeterOneConditionedTree := by
  rw [map_scoopTree_cond_criticalExposureMeasure ha0 ha1 1 (by decide)]
  have hcell (t : BGW.Multitype.TwoType.SizeCell .even 2) :
      t.1.tree = perimeterOneConditionedTree := by
    apply acceptance_eq_chain_of_size_two
    exact t.2.2
  simp_rw [hcell]
  rw [Measure.map_const]
  simp

/-- The explicit monogon edge permutation used by the narrow test witness. (Fixture) -/
private def acceptanceMonogonEdge : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

/-- The explicit monogon vertex permutation used by the narrow test witness. (Fixture) -/
private def acceptanceMonogonVertex : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 0 2

private theorem acceptance_sameCycle_invariant {D ι : Type*} [Finite D]
    (f : Equiv.Perm D) (c : D → ι) (hc : ∀ d, c (f d) = c d) {a b : D}
    (hab : f.SameCycle a b) : c a = c b := by
  obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
  have hp (n : ℕ) : c ((f ^ n) a) = c a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hc]
      exact ih
  rw [← hn, hp]

/-- Private restatement of `Scoop.orbit_eq_mk`; the arrow is opaque through `ScoopAuxSplit`. -/
private theorem acceptance_orbit_eq_mk {D : Type*} (f : Equiv.Perm D) (d : D) :
    orbit f d = Quotient.mk _ d := by
  exact orbit_eq_mk f d

/-- Private restatement of `Scoop.rotationConnected_iff`, avoiding a new import. -/
private theorem acceptance_rotationConnected_iff {D : Type*} (α σ : Equiv.Perm D) :
    RotationConnected α σ ↔ ∀ d e : D, ∃ gs : List (Equiv.Perm D),
      (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
        gs.foldl (fun x g => g x) d = e := by
  exact rotationConnected_iff α σ

private theorem acceptance_orbitCard_of_representatives {D : Type*} [Finite D]
    (f : Equiv.Perm D) {k : ℕ} (label : D → Fin k) (representative : Fin k → D)
    (hlabel : ∀ d, label (f d) = label d)
    (hrep : ∀ d, f.SameCycle d (representative (label d)))
    (hround : ∀ i, label (representative i) = i) : Nat.card (OrbitClass f) = k := by
  let e : OrbitClass f ≃ Fin k :=
    { toFun v := Quotient.liftOn v label (by
        intro a b hab
        exact acceptance_sameCycle_invariant f label hlabel hab)
      invFun i := Quotient.mk _ (representative i)
      left_inv v := by
        refine Quotient.inductionOn v ?_
        intro d
        change ⟦representative (label d)⟧ = ⟦d⟧
        exact Quotient.sound (hrep d).symm
      right_inv i := by
        change label (representative i) = i
        exact hround i }
  exact (Nat.card_congr e).trans (Nat.card_fin k)

private theorem acceptance_orbit_card_of_flag {D : Type*} [Fintype D]
    (p : Equiv.Perm D) (flag : D → Bool) (hinv : ∀ d, flag (p d) = flag d)
    (root : D) (side : Bool) (hr : flag root = side)
    (hcover : ∀ d, flag d = side → p.SameCycle root d) :
    Nat.card {d // orbit p d = orbit p root} = Fintype.card {d // flag d = side} := by
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro d
  rw [acceptance_orbit_eq_mk, acceptance_orbit_eq_mk, Quotient.eq]
  change p.SameCycle d root ↔ flag d = side
  constructor
  · intro hd
    exact (acceptance_sameCycle_invariant p flag hinv hd).trans hr
  · exact fun hd => (hcover d hd).symm

private theorem acceptanceMonogon_connected :
    RotationConnected acceptanceMonogonEdge acceptanceMonogonVertex := by
  apply (acceptance_rotationConnected_iff _ _).mpr
  intro d e
  fin_cases d <;> fin_cases e <;>
    first
    | exact ⟨[], by simp, by decide⟩
    | exact ⟨[acceptanceMonogonEdge], by simp, by decide⟩
    | exact ⟨[acceptanceMonogonVertex], by simp, by decide⟩
    | exact ⟨[acceptanceMonogonVertex, acceptanceMonogonVertex], by simp, by decide⟩
    | exact ⟨[acceptanceMonogonVertex, acceptanceMonogonEdge], by simp, by decide⟩
    | exact ⟨[acceptanceMonogonEdge, acceptanceMonogonVertex], by simp, by decide⟩
    | exact ⟨[acceptanceMonogonVertex, acceptanceMonogonVertex,
        acceptanceMonogonEdge], by simp, by decide⟩
    | exact ⟨[acceptanceMonogonEdge, acceptanceMonogonVertex,
        acceptanceMonogonVertex], by simp, by decide⟩

private theorem acceptanceMonogon_vertex_card :
    Nat.card (OrbitClass acceptanceMonogonVertex) = 2 := by
  apply acceptance_orbitCard_of_representatives _
    (fun d : Fin 4 => if d = 3 then 1 else 0)
    (fun i : Fin 2 => if i = 1 then 3 else 0)
  · intro d
    fin_cases d <;> decide +revert
  · intro d
    fin_cases d <;>
      first
      | exact Equiv.Perm.SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
  · intro i
    fin_cases i <;> decide

private theorem acceptanceMonogon_face_card :
    Nat.card (OrbitClass (acceptanceMonogonEdge.trans acceptanceMonogonVertex)) = 2 := by
  apply acceptance_orbitCard_of_representatives _
    (fun d : Fin 4 => if d = 0 then 0 else 1)
    (fun i : Fin 2 => if i = 0 then 0 else 1)
  · intro d
    fin_cases d <;> decide +revert
  · intro d
    fin_cases d <;>
      first
      | exact Equiv.Perm.SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
  · intro i
    fin_cases i <;> decide

/-- The explicit raw monogon from `BGWTest/ScoopGlueNarrow.lean`. (Fixture) -/
private def acceptanceMonogonMap : RawBoundaryMap 2 :=
  { rotation :=
      { edge := acceptanceMonogonEdge
        vertex := acceptanceMonogonVertex
        edge_involutive := by decide
        edge_fixedPointFree := by decide
        connected := acceptanceMonogon_connected
        genus_zero := by rw [acceptanceMonogon_vertex_card, acceptanceMonogon_face_card] }
    rootDart := 1 }

private theorem acceptanceMonogon_isExternal (d : Fin 4) :
    acceptanceMonogonMap.IsExternal d ↔ d = 0 := by
  change Equiv.Perm.SameCycle
    (acceptanceMonogonEdge.trans acceptanceMonogonVertex) (acceptanceMonogonEdge 1) d ↔ _
  let label : Fin 4 → Bool := fun d => decide (d = 0)
  have hinv : ∀ d,
      label ((acceptanceMonogonEdge.trans acceptanceMonogonVertex) d) = label d := by decide
  constructor
  · intro hd
    have he := acceptance_sameCycle_invariant _ label hinv hd
    have hr : label (acceptanceMonogonEdge 1) = true := by decide
    exact of_decide_eq_true (he.symm.trans hr)
  · rintro rfl
    exact Equiv.Perm.SameCycle.refl _ _

private theorem acceptanceMonogon_perimeter_raw : acceptanceMonogonMap.perimeter = 1 := by
  rw [RawBoundaryMap.perimeter,
    Nat.card_congr (Equiv.subtypeEquivRight acceptanceMonogon_isExternal)]
  exact Nat.card_unique

private theorem acceptanceMonogon_exterior_card :
    Nat.card acceptanceMonogonMap.ExteriorVertex = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨orbit acceptanceMonogonMap.rotation.vertex 0,
    ⟨0, (acceptanceMonogon_isExternal 0).mpr rfl, rfl⟩⟩, ?_⟩
  rintro ⟨v, d, hd, rfl⟩
  apply Subtype.ext
  have hzero : d = 0 := (acceptanceMonogon_isExternal d).mp hd
  subst d
  rfl

private theorem acceptance_card_exterior_add_inner {m : ℕ} (R : RawBoundaryMap m) :
    Nat.card R.ExteriorVertex + R.innerVertexCount =
      Nat.card (OrbitClass R.rotation.vertex) := by
  classical
  let E : R.ExteriorVertex ⊕ {v : OrbitClass R.rotation.vertex //
      ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d} ≃
      OrbitClass R.rotation.vertex :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun v => by
      constructor
      · intro h hex
        obtain ⟨d, he, hd⟩ := hex
        exact h d hd he
      · intro h d hd he
        exact h ⟨d, he, hd⟩))).trans
      (Equiv.sumCompl fun v : OrbitClass R.rotation.vertex =>
        ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v)
  rw [RawBoundaryMap.innerVertexCount, ← Nat.card_congr E, Nat.card_sum]

/-- Construct the boundary-map monogon explicitly; no fixture parameter is accepted. (Fixture) -/
def acceptanceMonogon : BoundaryMap 2 := BoundaryMap.ofRaw acceptanceMonogonMap

/-- The explicit monogon has simple boundary. (Fixture) -/
theorem acceptanceMonogon_simple : acceptanceMonogon.IsSimpleBoundary := by
  rw [acceptanceMonogon, BoundaryMap.isSimpleBoundary_ofRaw,
    RawBoundaryMap.IsSimpleBoundary, acceptanceMonogon_exterior_card,
    acceptanceMonogon_perimeter_raw]

/-- The explicit monogon has perimeter one. (Fixture) -/
theorem acceptanceMonogon_perimeter : acceptanceMonogon.perimeter = 1 := by
  rw [acceptanceMonogon, BoundaryMap.perimeter_ofRaw, acceptanceMonogon_perimeter_raw]

/-- The explicit monogon is triangulated: its nonexternal face has degree three. (Fixture) -/
theorem acceptanceMonogon_triangulation : acceptanceMonogon.IsTriangulation := by
  rw [acceptanceMonogon, BoundaryMap.isTriangulation_ofRaw]
  intro f
  refine Quotient.inductionOn f ?_
  intro d hd
  change ⟦d⟧ ≠ acceptanceMonogonMap.externalFace at hd
  rw [← acceptance_orbit_eq_mk] at hd
  have hi := mt ((acceptanceMonogonMap.orbit_eq_externalFace_iff d).mpr) hd
  let flag : Fin 4 → Bool := fun e => decide (e ≠ 0)
  have hr : flag d = true := by simpa [flag, acceptanceMonogon_isExternal] using hi
  rw [PlanarRotationSystem.faceDegree, ← acceptance_orbit_eq_mk]
  rw [acceptance_orbit_card_of_flag _ flag (by decide) d true hr]
  · decide
  · intro e he
    fin_cases d <;> fin_cases e <;> first
      | exact False.elim ((by decide : ¬_) hr)
      | exact False.elim ((by decide : ¬_) he)
      | exact Equiv.Perm.SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩

/-- The explicit monogon has one inner vertex. (Fixture) -/
theorem acceptanceMonogon_innerVertexCount : acceptanceMonogon.innerVertexCount = 1 := by
  rw [acceptanceMonogon, BoundaryMap.innerVertexCount_ofRaw]
  have h := acceptance_card_exterior_add_inner acceptanceMonogonMap
  rw [acceptanceMonogon_exterior_card] at h
  have hv : Nat.card (OrbitClass acceptanceMonogonMap.rotation.vertex) = 2 := by
    simpa [acceptanceMonogonMap] using acceptanceMonogon_vertex_card
  rw [hv] at h
  omega

/-- The four-vertex alternating tree of the edge--monogon fibre. (Fixture) -/
def edgeMonogonTree : PlaneTree := PlaneTree.node [PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]]

private def edgeMonogonBlackAt (i : Fin 2) : BlackVertex edgeMonogonTree := by
  refine ⟨⟨if i = 0 then [0] else [0, 0, 0], ?_⟩, ?_⟩
  · apply (PlaneTree.mem_vertices_iff _ _).mp
    fin_cases i <;> simp [edgeMonogonTree]
  · fin_cases i <;> decide

private theorem edgeMonogonBlack_address (b : BlackVertex edgeMonogonTree) :
    b.1.1 = [0] ∨ b.1.1 = [0, 0, 0] := by
  have h := (PlaneTree.mem_vertices_iff _ _).mpr b.1.2
  change b.1.1 ∈ [[], [0], [0, 0], [0, 0, 0]] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · have ho := b.2
    rw [h] at ho
    exact (by decide : ¬ Odd ([ ] : List ℕ).length) ho |>.elim
  · exact Or.inl h
  · have ho := b.2
    rw [h] at ho
    exact (by decide : ¬ Odd ([0, 0] : List ℕ).length) ho |>.elim
  · exact Or.inr h

private theorem edgeMonogonBlack_eq_zero {b : BlackVertex edgeMonogonTree}
    (h : b.1.1 = [0]) : b = edgeMonogonBlackAt 0 := Subtype.ext (Subtype.ext h)

private theorem edgeMonogonBlack_eq_one {b : BlackVertex edgeMonogonTree}
    (h : b.1.1 = [0, 0, 0]) : b = edgeMonogonBlackAt 1 := Subtype.ext (Subtype.ext h)

/-- At the first black vertex use `singleEdge`; at the second use the known monogon. (Fixture) -/
def edgeMonogonFilling (b : BlackVertex edgeMonogonTree) :
    Σ m, BoundaryMap m :=
  if b.1.1 = [0] then ⟨1, singleEdge⟩ else ⟨2, acceptanceMonogon⟩

private theorem edgeMonogonFilling_zero :
    edgeMonogonFilling (edgeMonogonBlackAt 0) = ⟨1, singleEdge⟩ := by
  simp [edgeMonogonFilling, edgeMonogonBlackAt]

private theorem edgeMonogonFilling_one :
    edgeMonogonFilling (edgeMonogonBlackAt 1) = ⟨2, acceptanceMonogon⟩ := by
  simp [edgeMonogonFilling, edgeMonogonBlackAt]

private theorem edgeMonogonFilling_simple
    (b : BlackVertex edgeMonogonTree) : (edgeMonogonFilling b).2.IsSimpleBoundary := by
  rcases edgeMonogonBlack_address b with hb | hb
  · rw [edgeMonogonBlack_eq_zero hb, edgeMonogonFilling_zero]
    exact ((eq_singleEdge_iff singleEdge).mp rfl).1
  · rw [edgeMonogonBlack_eq_one hb, edgeMonogonFilling_one]
    exact acceptanceMonogon_simple

private theorem edgeMonogonFilling_perimeter
    (b : BlackVertex edgeMonogonTree) :
    (edgeMonogonFilling b).2.perimeter = childCount edgeMonogonTree b.1.1 + 1 := by
  rcases edgeMonogonBlack_address b with hb | hb
  · rw [edgeMonogonBlack_eq_zero hb, edgeMonogonFilling_zero]
    exact ((eq_singleEdge_iff singleEdge).mp rfl).2.1
  · rw [edgeMonogonBlack_eq_one hb, edgeMonogonFilling_one]
    exact acceptanceMonogon_perimeter

/-- The concrete fibre member built from the single edge and the monogon. (Fixture) -/
def edgeMonogonData : ScoopData :=
  ⟨⟨edgeMonogonTree, by decide⟩, fun b =>
    ⟨edgeMonogonFilling b, edgeMonogonFilling_simple b,
      edgeMonogonFilling_perimeter b⟩⟩

/-- The edge--monogon member of the fibre over its prescribed four-vertex tree. (Fixture) -/
def edgeMonogonFibre :
    ScoopFibre ⟨edgeMonogonTree, by decide⟩ :=
  ⟨edgeMonogonData, rfl⟩

/-- Scooping the glued edge--monogon atom recovers its tree. (Fixture) -/
theorem edgeMonogon_scoopTree :
    ExposureBoundaryMap.scoopTree (some (edgeMonogonData).glue) = edgeMonogonTree := by
  rw [ExposureBoundaryMap.scoopTree_some, ScoopData.scoopSplit_glue]
  rfl

/-- Gluing followed by resplitting returns the edge--monogon fibre data. (Fixture) -/
theorem edgeMonogon_glue_resplit :
    (edgeMonogonData).glue.2.scoopSplit = edgeMonogonData := by
  exact ScoopData.scoopSplit_glue (edgeMonogonData)

/-- Both filling atoms are positive, so the fibre member has positive weight. (Fixture) -/
theorem criticalScoopWeight_edgeMonogon_pos :
    0 < criticalScoopWeight (edgeMonogonData) := by
  rw [criticalScoopWeight_def]
  change 0 < ∏ᶠ b : BlackVertex edgeMonogonTree,
    criticalFillingWeight (edgeMonogonFilling b)
  classical
  let _ : Finite (BlackVertex edgeMonogonTree) :=
    Finite.of_injective (fun b : BlackVertex edgeMonogonTree => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex edgeMonogonTree)
  rw [finprod_eq_prod_of_fintype]
  apply Finset.prod_pos
  intro b _
  rw [criticalFillingWeight_apply]
  rcases edgeMonogonBlack_address b with hb | hb
  · rw [edgeMonogonBlack_eq_zero hb, edgeMonogonFilling_zero]
    rw [ite_eq_left ((eq_singleEdge_iff singleEdge).mp rfl).2.2.1]
    exact pow_pos criticalExposureRadius_pos _
  · rw [edgeMonogonBlack_eq_one hb, edgeMonogonFilling_one]
    rw [ite_eq_left acceptanceMonogon_triangulation]
    exact pow_pos criticalExposureRadius_pos _

/-- The whole edge--monogon fibre has positive mass, witnessed by `edgeMonogonFibre`. (Fixture) -/
theorem criticalScoopedTreeWeight_edgeMonogon_pos :
    0 < criticalScoopedTreeWeight ⟨edgeMonogonTree, by decide⟩ := by
  rw [criticalScoopedTreeWeight_def]
  apply lt_of_lt_of_le (b := (criticalScoopWeight edgeMonogonData : ℝ≥0∞))
  · exact_mod_cast criticalScoopWeight_edgeMonogon_pos
  · simpa only [edgeMonogonFibre] using
      (ENNReal.le_tsum
        (f := fun D : ScoopFibre ⟨edgeMonogonTree, by decide⟩ =>
          (criticalScoopWeight D.1 : ℝ≥0∞)) edgeMonogonFibre)

/-- The two filling partitions occur at perimeters two and one, not twice at perimeter two.
(Fixture) -/
theorem criticalBlackFillingWeight_edgeMonogonTree :
    criticalBlackFillingWeight edgeMonogonTree =
      criticalFillingPartition 2 * criticalFillingPartition 1 := by
  classical
  let _ : Finite (BlackVertex edgeMonogonTree) :=
    Finite.of_injective (fun b : BlackVertex edgeMonogonTree => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex edgeMonogonTree)
  rw [criticalBlackFillingWeight_def, finprod_eq_prod_of_fintype]
  let e : Fin 2 ≃ BlackVertex edgeMonogonTree :=
    { toFun := edgeMonogonBlackAt
      invFun := fun b => if b.1.1 = [0] then 0 else 1
      left_inv := by
        intro i
        fin_cases i <;> rfl
      right_inv := by
        intro b
        rcases edgeMonogonBlack_address b with hb | hb
        · simp only [hb, ↓reduceIte]
          exact (edgeMonogonBlack_eq_zero hb).symm
        · simp only [hb]
          exact (edgeMonogonBlack_eq_one hb).symm }
  rw [← e.prod_comp]
  simp only [Fin.prod_univ_two]
  change criticalFillingPartition (childCount edgeMonogonTree [0] + 1) *
    criticalFillingPartition (childCount edgeMonogonTree [0, 0, 0] + 1) = _
  norm_num [childCount, PlaneTree.rootDegree, edgeMonogonTree]

/-- The edge--monogon atom has two exposed vertices. (Fixture) -/
theorem edgeMonogon_exposedVertexCount :
    ExposureBoundaryMap.exposedVertexCount (some (edgeMonogonData).glue) = 2 := by
  rw [ExposureBoundaryMap.exposedVertexCount_def, edgeMonogon_scoopTree]
  let whiteAt (i : Fin 2) : WhiteVertex edgeMonogonTree := by
    refine ⟨⟨if i = 0 then [] else [0, 0], ?_⟩, ?_⟩
    · apply (PlaneTree.mem_vertices_iff _ _).mp
      fin_cases i <;> simp [edgeMonogonTree]
    · fin_cases i <;> decide
  have white_address (w : WhiteVertex edgeMonogonTree) :
      w.1.1 = [] ∨ w.1.1 = [0, 0] := by
    have h := (PlaneTree.mem_vertices_iff _ _).mpr w.1.2
    change w.1.1 ∈ [[], [0], [0, 0], [0, 0, 0]] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · exact Or.inl h
    · have ho : ¬ Even ([0] : List ℕ).length := by decide
      exact (ho (h ▸ w.2)).elim
    · exact Or.inr h
    · have ho : ¬ Even ([0, 0, 0] : List ℕ).length := by decide
      exact (ho (h ▸ w.2)).elim
  let e : Fin 2 ≃ WhiteVertex edgeMonogonTree :=
    { toFun := whiteAt
      invFun := fun w => if w.1.1 = [] then 0 else 1
      left_inv := by
        intro i
        fin_cases i <;> rfl
      right_inv := by
        intro w
        rcases white_address w with hw | hw
        change whiteAt (if w.1.1 = [] then (0 : Fin 2) else 1) = w
        · have hi : (if w.1.1 = [] then (0 : Fin 2) else 1) = 0 := by simp [hw]
          rw [hi]
          apply Subtype.ext
          apply Subtype.ext
          exact hw.symm
        · change whiteAt (if w.1.1 = [] then (0 : Fin 2) else 1) = w
          have hne : w.1.1 ≠ [] := by rw [hw]; decide
          have hi : (if w.1.1 = [] then (0 : Fin 2) else 1) = 1 := by rw [ite_eq_right hne]
          rw [hi]
          apply Subtype.ext
          apply Subtype.ext
          exact hw.symm }
  exact (Nat.card_congr e).symm.trans (Nat.card_fin 2)

/-- The edge--monogon atom has three total vertices, including the monogon's inner vertex.
(Fixture) -/
theorem edgeMonogon_totalVertexCount :
    ExposureBoundaryMap.totalVertexCount (some (edgeMonogonData).glue) = 3 := by
  rw [ExposureBoundaryMap.totalVertexCount_some, edgeMonogon_exposedVertexCount,
    ScoopData.innerVertexCount_glue]
  change (∑ᶠ b : BlackVertex edgeMonogonTree,
    (edgeMonogonFilling b).2.innerVertexCount) + 2 = 3
  classical
  let _ : Finite (BlackVertex edgeMonogonTree) :=
    Finite.of_injective (fun b : BlackVertex edgeMonogonTree => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex edgeMonogonTree)
  rw [finsum_eq_sum_of_fintype]
  let e : Fin 2 ≃ BlackVertex edgeMonogonTree :=
    { toFun := edgeMonogonBlackAt
      invFun := fun b => if b.1.1 = [0] then 0 else 1
      left_inv := by
        intro i
        fin_cases i <;> rfl
      right_inv := by
        intro b
        rcases edgeMonogonBlack_address b with hb | hb
        · simp only [hb, ↓reduceIte]
          exact (edgeMonogonBlack_eq_zero hb).symm
        · simp only [hb]
          exact (edgeMonogonBlack_eq_one hb).symm }
  rw [← e.sum_comp]
  simp only [Fin.sum_univ_two]
  change (edgeMonogonFilling (edgeMonogonBlackAt 0)).2.innerVertexCount +
    (edgeMonogonFilling (edgeMonogonBlackAt 1)).2.innerVertexCount + 2 = 3
  rw [edgeMonogonFilling_zero, edgeMonogonFilling_one,
    acceptanceMonogon_innerVertexCount,
    ((eq_singleEdge_iff singleEdge).mp rfl).2.2.2]

/-- The edge--monogon fibre has perimeter three. (Fixture) -/
theorem edgeMonogon_perimeter :
    ExposureBoundaryMap.perimeter (some (edgeMonogonData).glue) = 3 := by
  rw [ExposureBoundaryMap.perimeter_some]
  have h := ScoopData.perimeter_glue edgeMonogonData
  change (edgeMonogonData).glue.2.perimeter + 1 = edgeMonogonTree.size at h
  norm_num [edgeMonogonTree] at h
  omega

/-- The edge--monogon exposure atom has total-vertex exponent three, perimeter three and two
exposed vertices. (Fixture) -/
theorem criticalExposureWeight_edgeMonogon (a : ℝ≥0) :
    criticalExposureWeight a (some (edgeMonogonData).glue) =
      criticalExposureRadius ^ 3 * (12 : ℝ≥0)⁻¹ ^ 3 * a ^ 2 := by
  have htri : (edgeMonogonData).glue.2.IsTriangulation := by
    apply (ScoopData.isTriangulation_glue_iff edgeMonogonData).mpr
    intro b
    rcases edgeMonogonBlack_address b with hb | hb
    · rw [edgeMonogonBlack_eq_zero hb]
      change (edgeMonogonFilling (edgeMonogonBlackAt 0)).2.IsTriangulation
      rw [edgeMonogonFilling_zero]
      exact ((eq_singleEdge_iff singleEdge).mp rfl).2.2.1
    · rw [edgeMonogonBlack_eq_one hb]
      change (edgeMonogonFilling (edgeMonogonBlackAt 1)).2.IsTriangulation
      rw [edgeMonogonFilling_one]
      exact acceptanceMonogon_triangulation
  simp only [criticalExposureWeight_some_apply, htri, ↓reduceIte]
  rw [edgeMonogon_totalVertexCount, edgeMonogon_exposedVertexCount]
  change criticalExposureRadius ^ 3 * (12 : ℝ≥0)⁻¹ ^
    (edgeMonogonData).glue.2.perimeter * a ^ 2 = _
  rw [← ExposureBoundaryMap.perimeter_some (edgeMonogonData).glue,
    edgeMonogon_perimeter]


end BGW.RandomMaps

end
