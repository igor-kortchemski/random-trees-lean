/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopLaw

/-! Narrow numerical and regression checks for the scoop-law transport API. -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory GromovHausdorff
open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

/-- Discrete measurable structure on the map carrier. -/
local instance optionalBoundaryMapTestMeasurableSpace : MeasurableSpace OptionalBoundaryMap := ⊤
/-- Borel measurable structure on Gromov–Hausdorff space. -/
local instance ghAcceptanceMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace

private theorem acceptanceScoopLaw_singleEdge_perimeter : singleEdge.perimeter = 2 :=
  ((eq_singleEdge_iff singleEdge).mp rfl).2.1

example : (⟨1, singleEdge⟩ : Σ m, BoundaryMap m) = ⟨1, singleEdge⟩ ↔
    singleEdge.IsSimpleBoundary ∧ singleEdge.perimeter = 2 ∧
      singleEdge.IsTriangulation ∧ singleEdge.innerVertexCount = 0 :=
  eq_singleEdge_iff _

example : some (⟨1, singleEdge⟩ : Σ m, BoundaryMap m) ∈ perimeterEvent 1 :=
  (some_mem_perimeterEvent _ _).mpr acceptanceScoopLaw_singleEdge_perimeter

example : perimeterEvent 0 = {none} := perimeterEvent_zero

example (q : ℕ → ℝ≥0) : mapBoltzmannMeasure q (perimeterEvent 0) = 1 :=
  mapPerimeterMass_zero q

example : scoopGH none = toGHSpace PUnit.{1} := scoopGH_none

example : scoopGH (some ⟨1, singleEdge⟩) =
    toGHSpace (LoopPrimePoint (PlaneTree.node [PlaneTree.leaf])) :=
  scoopGH_singleEdge

private theorem acceptanceScoopLaw_vertex_pushforward (q : ℕ → ℝ≥0) :
    Measure.map scoopGH ((mapBoltzmannMeasure q)[|perimeterEvent 0]) =
      Measure.dirac (toGHSpace PUnit.{1}) := by
  rw [ProbabilityTheory.cond, mapPerimeterMass_zero, inv_one, one_smul, perimeterEvent_zero,
    Measure.restrict_singleton, mapBoltzmannMeasure_singleton, mapWeight_none, ENNReal.coe_one,
    one_smul, Measure.map_dirac' measurable_scoopGH, scoopGH_none]

example (q : ℕ → ℝ≥0) (R : Ric17ScoopIdentification q) :
    Measure.map (contractedGH ∘ finiteTreeOrLeaf)
        ((BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure)[|BGW.LocallyFinite.sizeEvent 1]) =
      Measure.dirac (toGHSpace PUnit.{1}) := by
  rw [← scoopPerimeterLaw q R 0 (by simp [mapPerimeterMass_zero]),
    acceptanceScoopLaw_vertex_pushforward]

example (q : ℕ → ℝ≥0) (R : Ric17ScoopIdentification q) (k : ℕ) (κ : ℝ≥0) (hκ : 0 < κ)
    (hCompatible : ∀ j : ℕ, mapBoltzmannMeasure q (perimeterEvent j) =
      (κ : ℝ≥0∞) * BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
        (BGW.LocallyFinite.sizeEvent (2 * j + 1)))
    (hCell : mapBoltzmannMeasure q (perimeterEvent k) ≠ 0)
    (hMap : mapBoltzmannMeasure q (atLeastPerimeterEvent k) ≠ 0)
    (hMapTop : mapBoltzmannMeasure q (atLeastPerimeterEvent k) ≠ ∞)
    (hTree : BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
      (BGW.StableTrees.Attraction.sizeGeEvent (2 * k + 1)) ≠ 0) :
    (Measure.map scoopGH ((mapBoltzmannMeasure q)[|perimeterEvent k]) =
      Measure.map (contractedGH ∘ finiteTreeOrLeaf)
        ((BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure)[|
          BGW.LocallyFinite.sizeEvent (2 * k + 1)])) ∧
    Measure.map scoopGH ((mapBoltzmannMeasure q)[|atLeastPerimeterEvent k]) =
      Measure.map (contractedGH ∘ finiteTreeOrLeaf)
        (BGW.StableTrees.DiscreteForest.tailTreeLaw R.ν (2 * k + 1)).toMeasure :=
  ⟨scoopPerimeterLaw q R k hCell,
    scoopAtLeastPerimeterLaw q R k κ hκ hCompatible hMap hMapTop hTree⟩

private theorem acceptanceScoopLaw_freeAdmissibility (q : ℕ → ℝ≥0)
    (R : Ric17ScoopIdentification q) : Ric17FreePerimeterAdmissibility q (R.ρ ^ 2) := by
  constructor <;> rw [ric17FreePerimeterPartition_eq_inv q _ R rfl]
  · exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
  · exact ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr R.a_pos.ne')

example (q : ℕ → ℝ≥0) (R : Ric17ScoopIdentification q) :
    IsProbabilityMeasure (ric17FreePerimeterLaw q (R.ρ ^ 2)
      (acceptanceScoopLaw_freeAdmissibility q R)) :=
  ric17FreePerimeterLaw_isProbabilityMeasure q _ _

example (q : ℕ → ℝ≥0) (R : Ric17ScoopIdentification q) :
    (ric17FreePerimeterLaw q (R.ρ ^ 2) (acceptanceScoopLaw_freeAdmissibility q R))[|
        perimeterEvent 0] =
      (mapBoltzmannMeasure q)[|perimeterEvent 0] := by
  apply ric17FreePerimeterLaw_cond_perimeterEvent
  · rw [ric17FreePerimeterLaw_perimeterEvent_eq_bienaymeSize _ _ _ R rfl]
    have hAtom : BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
        {PlaneTree.leaf.toLocallyFinite} = (R.a : ℝ≥0∞) := by
      rw [BGW.LocallyFinite.bienaymeLaw_toLocallyFinite, PlaneTree.weight_leaf,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), R.ν_zero]
    have hsub : {PlaneTree.leaf.toLocallyFinite} ⊆
        BGW.LocallyFinite.sizeEvent (2 * 0 + 1) :=
      Set.singleton_subset_iff.mpr
        ((BGW.LocallyFinite.toLocallyFinite_mem_sizeEvent_iff _ _).mpr PlaneTree.size_leaf)
    exact ne_zero_of_lt ((ENNReal.coe_pos.mpr R.a_pos).trans_le (hAtom ▸ measure_mono hsub))
  · let _ := ric17FreePerimeterLaw_isProbabilityMeasure q (R.ρ ^ 2)
      (acceptanceScoopLaw_freeAdmissibility q R)
    exact measure_ne_top _ _
  · simp [mapPerimeterMass_zero]
  · simp [mapPerimeterMass_zero]

private def acceptanceScoopLaw_pathEdge : Equiv.Perm (Fin (2 * 2)) :=
  (Equiv.swap 0 1).trans (Equiv.swap 2 3)

private def acceptanceScoopLaw_pathVertex : Equiv.Perm (Fin (2 * 2)) := Equiv.swap 1 2

private theorem acceptanceScoopLaw_pathFaceCycle (d e : Fin (2 * 2)) :
    Equiv.Perm.SameCycle (acceptanceScoopLaw_pathEdge.trans acceptanceScoopLaw_pathVertex) d e := by
  fin_cases d <;> fin_cases e <;> first
    | exact Equiv.Perm.SameCycle.refl _ _
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩

private theorem acceptanceScoopLaw_pathVertexCard :
    Nat.card (OrbitClass acceptanceScoopLaw_pathVertex) = 3 := by
  let label : Fin (2 * 2) → Fin 3 := fun d => if d = 0 then 0 else if d = 3 then 2 else 1
  let rep : Fin 3 → Fin (2 * 2) := fun i => if i = 0 then 0 else if i = 1 then 1 else 3
  let E : OrbitClass acceptanceScoopLaw_pathVertex ≃ Fin 3 :=
    { toFun := Quotient.lift label (by
        intro d e h
        change acceptanceScoopLaw_pathVertex.SameCycle d e at h
        by_cases hd : acceptanceScoopLaw_pathVertex d = d
        · rw [h.eq_of_left hd]
        by_cases he : acceptanceScoopLaw_pathVertex e = e
        · rw [h.eq_of_right he]
        fin_cases d <;> fin_cases e <;> first
          | rfl
          | exact (hd (by decide)).elim
          | exact (he (by decide)).elim)
      invFun := fun i => Quotient.mk _ (rep i)
      left_inv := by
        intro v
        induction v using Quotient.inductionOn with
        | h d =>
          apply Quotient.sound
          change acceptanceScoopLaw_pathVertex.SameCycle (rep (label d)) d
          fin_cases d <;> first
            | exact Equiv.Perm.SameCycle.refl _ _
            | exact ⟨1, by decide⟩
      right_inv := by
        intro i
        change label (rep i) = i
        fin_cases i <;> rfl }
  simpa using Nat.card_congr E

private def acceptanceScoopLaw_pathRotation : PlanarRotationSystem 2 where
  edge := acceptanceScoopLaw_pathEdge
  vertex := acceptanceScoopLaw_pathVertex
  edge_involutive d := by fin_cases d <;> decide
  edge_fixedPointFree d := by fin_cases d <;> decide
  connected := by
    rw [rotationConnected_iff]
    intro d e
    let α := acceptanceScoopLaw_pathEdge
    let σ := acceptanceScoopLaw_pathVertex
    fin_cases d <;> fin_cases e <;> first
      | exact ⟨[], by simp, rfl⟩
      | exact ⟨[α, σ], by simp [α, σ], by decide⟩
      | exact ⟨[α, σ, α, σ], by simp [α, σ], by decide⟩
      | exact ⟨[α, σ, α, σ, α, σ], by simp [α, σ], by decide⟩
  genus_zero := by
    let _ : Subsingleton (OrbitClass
        (acceptanceScoopLaw_pathEdge.trans acceptanceScoopLaw_pathVertex)) := by
      constructor
      intro f g
      obtain ⟨d, rfl⟩ := Quotient.exists_rep f
      obtain ⟨e, rfl⟩ := Quotient.exists_rep g
      exact Quotient.sound (acceptanceScoopLaw_pathFaceCycle d e)
    rw [acceptanceScoopLaw_pathVertexCard, Nat.card_unique]

private def acceptanceScoopLaw_twoEdgePath : RawBoundaryMap 2 :=
  ⟨acceptanceScoopLaw_pathRotation, 0⟩

private theorem acceptanceScoopLaw_face_of_full_perimeter {m : ℕ}
    (R : RawBoundaryMap m) (hp : R.perimeter = 2 * m)
    (f : OrbitClass R.rotation.facePerm) : f = R.externalFace := by
  classical
  let i : R.ExternalDart → Fin (2 * m) := Subtype.val
  have hi : Function.Surjective i := by
    by_contra hn
    have h := Fintype.card_lt_of_injective_not_surjective i Subtype.val_injective hn
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin] at h
    change R.perimeter < 2 * m at h
    omega
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f
  rw [← orbit_eq_mk]
  obtain ⟨⟨e, he⟩, h⟩ := hi d
  change e = d at h
  exact h ▸ (R.orbit_eq_externalFace_iff e).mpr he

private theorem acceptanceScoopLaw_weight_of_full_perimeter (q : ℕ → ℝ≥0) {m : ℕ}
    (R : RawBoundaryMap m) (hp : R.perimeter = 2 * m) :
    rawMapWeight q R = q m := by
  classical
  have huniv : (Finset.univ : Finset (OrbitClass R.rotation.facePerm)) = {R.externalFace} := by
    ext f
    simp [acceptanceScoopLaw_face_of_full_perimeter R hp f]
  have hDeg := R.perimeter_eq_faceDegree
  rw [hp] at hDeg
  rw [rawMapWeight_eq_faceProduct, huniv, Finset.prod_singleton, ← hDeg]
  simp

private theorem acceptanceScoopLaw_twoEdge_perimeter :
    acceptanceScoopLaw_twoEdgePath.perimeter = 4 := by
  have h (d : Fin (2 * 2)) : acceptanceScoopLaw_twoEdgePath.IsExternal d :=
    acceptanceScoopLaw_pathFaceCycle _ _
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv h)).trans (Nat.card_fin 4)

private theorem acceptanceScoopLaw_pathCells (q : ℕ → ℝ≥0) (h₁ : 0 < q 1) (h₂ : 0 < q 2) :
    0 < (q 1 : ℝ≥0∞) * scoopTreeCellMass q (2 * 1 + 1) ∧
      0 < (q 2 : ℝ≥0∞) * scoopTreeCellMass q (2 * 2 + 1) ∧
      mapBoltzmannMeasure q (atLeastPerimeterEvent 1) =
        ∑' j : {j : ℕ // 1 ≤ j}, (q j.1 : ℝ≥0∞) * scoopTreeCellMass q (2 * j.1 + 1) := by
  rw [← mapPerimeterMass_eq q (by decide : 0 < 1), ← mapPerimeterMass_eq q (by decide : 0 < 2)]
  have atom_le {m : ℕ} (R : RawBoundaryMap m) (hp : R.perimeter = 2 * m) :
      (q m : ℝ≥0∞) ≤ mapBoltzmannMeasure q (perimeterEvent m) := by
    let M : OptionalBoundaryMap := some ⟨m, BoundaryMap.ofRaw R⟩
    have hM : M ∈ perimeterEvent m := by
      simp [M, hp, BoundaryMap.perimeter_ofRaw]
    calc
      (q m : ℝ≥0∞) = mapBoltzmannMeasure q {M} := by
        rw [mapBoltzmannMeasure_singleton, mapWeight_some, boundaryMapWeight_ofRaw,
          acceptanceScoopLaw_weight_of_full_perimeter q R hp]
      _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr hM)
  obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective singleEdge
  have hRper : R.perimeter = 2 * 1 := by
    rw [← BoundaryMap.perimeter_ofRaw, hR, acceptanceScoopLaw_singleEdge_perimeter]
  exact ⟨(ENNReal.coe_pos.mpr h₁).trans_le (atom_le R hRper),
    (ENNReal.coe_pos.mpr h₂).trans_le
      (atom_le acceptanceScoopLaw_twoEdgePath acceptanceScoopLaw_twoEdge_perimeter),
    mapAtLeastPerimeterMass_eq q (by decide)⟩

/-- Binary offspring law with atoms `ν 0 = 2/3` and `ν 2 = 1/3`. -/
private def acceptanceScoopLawBinaryLaw : PMF ℕ :=
  PMF.ofFinset
    (fun n => if n = 0 then (2 / 3 : ℝ≥0∞) else if n = 2 then 1 / 3 else 0)
    {0, 2}
    (by
      norm_num
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.one_ne_top).mp
      norm_num [ENNReal.toReal_add, ENNReal.div_ne_top, ENNReal.toReal_div])
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rcases ha with ⟨ha0, ha2⟩
      simp [ha0, ha2])

private theorem acceptanceScoopLawBinaryLaw_apply (n : ℕ) :
    acceptanceScoopLawBinaryLaw n =
      if n = 0 then (2 / 3 : ℝ≥0∞) else if n = 2 then 1 / 3 else 0 := by
  rfl

private theorem acceptanceScoopLawBinaryMeasure_apply (n : ℕ) :
    acceptanceScoopLawBinaryLaw.toMeasure {n} =
      if n = 0 then (2 / 3 : ℝ≥0∞) else if n = 2 then 1 / 3 else 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
  exact acceptanceScoopLawBinaryLaw_apply n

private inductive AcceptanceScoopLawFullBinaryTree : PlaneTree → Prop
  | leaf : AcceptanceScoopLawFullBinaryTree PlaneTree.leaf
  | node {a b : PlaneTree} : AcceptanceScoopLawFullBinaryTree a →
      AcceptanceScoopLawFullBinaryTree b →
      AcceptanceScoopLawFullBinaryTree (PlaneTree.node [a, b])

open AcceptanceScoopLawFullBinaryTree in
private theorem acceptanceScoopLaw_fullBinaryTree_of_weight_ne_zero {t : PlaneTree}
    (hw : PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) t ≠ 0) :
    AcceptanceScoopLawFullBinaryTree t := by
  let p : ℕ → ℝ≥0∞ := fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}
  induction t with
  | node ts ih =>
    have hall := (PlaneTree.weight_ne_zero_iff p _).mp hw
    have hroot : p ts.length ≠ 0 := hall ts.length (by simp [PlaneTree.degrees_node])
    have hlen : ts.length = 0 ∨ ts.length = 2 := by
      by_cases h0 : ts.length = 0
      · exact Or.inl h0
      by_cases h2 : ts.length = 2
      · exact Or.inr h2
      exfalso
      apply hroot
      dsimp [p]
      simp [acceptanceScoopLawBinaryMeasure_apply, h0, h2]
    have hchild (s : PlaneTree) (hs : s ∈ ts) : PlaneTree.weight p s ≠ 0 := by
      intro hz
      obtain ⟨d, hd, hpd⟩ := (PlaneTree.weight_eq_zero_iff p s).mp hz
      apply hall d
      · simp only [PlaneTree.degrees_node, List.mem_cons]
        exact Or.inr (List.mem_flatten.mpr
          ⟨s.degrees, List.mem_map.mpr ⟨s, hs, rfl⟩, hd⟩)
      · exact hpd
    rcases hlen with hlen | hlen
    · have hnil : ts = [] := List.length_eq_zero_iff.mp hlen
      subst ts
      exact leaf
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
      exact node (ih a (by simp) (hchild a (by simp)))
        (ih b (by simp) (hchild b (by simp)))

private def acceptanceScoopLaw_binaryCount (t : PlaneTree) : ℕ :=
  t.degrees.countP (fun d => d == 2)

private theorem acceptanceScoopLaw_count_node (a b : PlaneTree) :
    acceptanceScoopLaw_binaryCount (PlaneTree.node [a, b]) =
      1 + acceptanceScoopLaw_binaryCount a + acceptanceScoopLaw_binaryCount b := by
  classical
  simp [acceptanceScoopLaw_binaryCount, PlaneTree.degrees_node, List.countP_append]
  omega

private theorem acceptanceScoopLaw_eq_leaf_of_count_zero {t : PlaneTree}
    (hf : AcceptanceScoopLawFullBinaryTree t)
    (hc : acceptanceScoopLaw_binaryCount t = 0) : t = PlaneTree.leaf := by
  cases hf with
  | leaf => rfl
  | node ha hb =>
    rw [acceptanceScoopLaw_count_node] at hc
    omega

private theorem acceptanceScoopLaw_size_eq {t : PlaneTree}
    (hf : AcceptanceScoopLawFullBinaryTree t) :
    t.size = 2 * acceptanceScoopLaw_binaryCount t + 1 := by
  induction hf with
  | leaf => norm_num [acceptanceScoopLaw_binaryCount, PlaneTree.leaf]
  | @node a b ha hb iha ihb =>
    rw [acceptanceScoopLaw_count_node]
    simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    omega

private theorem acceptanceScoopLaw_eq_corolla_of_size_three {t : PlaneTree}
    (hf : AcceptanceScoopLawFullBinaryTree t) (hs : t.size = 3) :
    t = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] := by
  rw [acceptanceScoopLaw_size_eq hf] at hs
  have hc : acceptanceScoopLaw_binaryCount t = 1 := by omega
  cases hf with
  | leaf => simp [acceptanceScoopLaw_binaryCount, PlaneTree.leaf] at hc
  | @node a b ha hb =>
    rw [acceptanceScoopLaw_count_node] at hc
    have hca : acceptanceScoopLaw_binaryCount a = 0 := by omega
    have hcb : acceptanceScoopLaw_binaryCount b = 0 := by omega
    rw [acceptanceScoopLaw_eq_leaf_of_count_zero ha hca,
      acceptanceScoopLaw_eq_leaf_of_count_zero hb hcb]

private def acceptanceScoopLawSizeFiveLeft : PlaneTree :=
  PlaneTree.node [PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf], PlaneTree.leaf]

private def acceptanceScoopLawSizeFiveRight : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]]

private theorem acceptanceScoopLaw_size_five_shapes {t : PlaneTree}
    (hf : AcceptanceScoopLawFullBinaryTree t) (hs : t.size = 5) :
    t = acceptanceScoopLawSizeFiveLeft ∨ t = acceptanceScoopLawSizeFiveRight := by
  rw [acceptanceScoopLaw_size_eq hf] at hs
  have hc : acceptanceScoopLaw_binaryCount t = 2 := by omega
  cases hf with
  | leaf => simp [acceptanceScoopLaw_binaryCount, PlaneTree.leaf] at hc
  | @node a b ha hb =>
    rw [acceptanceScoopLaw_count_node] at hc
    have hsza : a.size = 2 * acceptanceScoopLaw_binaryCount a + 1 :=
      acceptanceScoopLaw_size_eq ha
    have hszb : b.size = 2 * acceptanceScoopLaw_binaryCount b + 1 :=
      acceptanceScoopLaw_size_eq hb
    by_cases hca0 : acceptanceScoopLaw_binaryCount a = 0
    · right
      have hb0 := acceptanceScoopLaw_eq_leaf_of_count_zero ha hca0
      have hbsize : b.size = 3 := by omega
      rw [hb0, acceptanceScoopLaw_eq_corolla_of_size_three hb hbsize]
      rfl
    · left
      have hcb0 : acceptanceScoopLaw_binaryCount b = 0 := by omega
      have hasize : a.size = 3 := by omega
      rw [acceptanceScoopLaw_eq_corolla_of_size_three ha hasize,
        acceptanceScoopLaw_eq_leaf_of_count_zero hb hcb0]
      rfl

/-- Test regression tree: the three-vertex chain. -/
private def acceptanceScoopLawRegressionTree : PlaneTree :=
  PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]

private def acceptanceScoopLawCorollaThree : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

private def acceptanceScoopLawChainThree : PlaneTree :=
  PlaneTree.node [PlaneTree.node [PlaneTree.leaf]]

private theorem acceptanceScoopLaw_corolla_vertices (u : List ℕ)
    (hu : acceptanceScoopLawCorollaThree.IsVertex u) :
    u = [] ∨ u = [0] ∨ u = [1] := by
  have hm := (PlaneTree.mem_vertices_iff acceptanceScoopLawCorollaThree u).mpr hu
  simpa [acceptanceScoopLawCorollaThree] using hm

private def acceptanceScoopLawCorolla_colour :
    ContractedLoopPoint acceptanceScoopLawCorollaThree → Fin 2 :=
  Quotient.lift (fun x => if x.val.1 = [0] then 0 else 1) (by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      rcases acceptanceScoopLaw_corolla_vertices x.val.1 x.val.2 with hx | hx | hx
      · have hy : y.val.1 = [1] := by
          have hh := h.2
          rw [hx] at hh
          simpa [childCount, acceptanceScoopLawCorollaThree] using hh
        simp [hx, hy]
      · have hc := h.1
        rw [hx] at hc
        simp [childCount, acceptanceScoopLawCorollaThree, PlaneTree.leaf,
          PlaneTree.rootDegree] at hc
      · have hc := h.1
        rw [hx] at hc
        simp [childCount, acceptanceScoopLawCorollaThree, PlaneTree.leaf,
          PlaneTree.rootDegree] at hc
    | refl x => rfl
    | symm x y h ih => exact ih.symm
    | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz)

private theorem acceptanceScoopLaw_corolla_cardinality :
    Nat.card (ContractedLoopPoint acceptanceScoopLawCorollaThree) = 2 := by
  let t := acceptanceScoopLawCorollaThree
  let p₀ : LoopPrimePoint t := ⟨⟨[], (PlaneTree.mem_vertices_iff _ _).mp (by
    simp [t, acceptanceScoopLawCorollaThree])⟩⟩
  let p₁ : LoopPrimePoint t := ⟨⟨[0], (PlaneTree.mem_vertices_iff _ _).mp (by
    simp [t, acceptanceScoopLawCorollaThree])⟩⟩
  let p₂ : LoopPrimePoint t := ⟨⟨[1], (PlaneTree.mem_vertices_iff _ _).mp (by
    simp [t, acceptanceScoopLawCorollaThree])⟩⟩
  have hrel : Relation.EqvGen (lastChildRel t) p₀ p₂ :=
    .rel _ _ ⟨by decide, rfl⟩
  let E : ContractedLoopPoint t ≃ Fin 2 :=
    { toFun := acceptanceScoopLawCorolla_colour
      invFun := fun i => if i = 0 then toContracted t p₁ else toContracted t p₀
      left_inv := by
        intro a
        obtain ⟨x, rfl⟩ := toContracted_surjective t a
        rcases acceptanceScoopLaw_corolla_vertices x.val.1 x.val.2 with hx | hx | hx
        · have hxp : x = p₀ := by
            apply LoopPrimePoint.ext
            apply Subtype.ext
            exact hx
          subst x
          rfl
        · have hxp : x = p₁ := by
            apply LoopPrimePoint.ext
            apply Subtype.ext
            exact hx
          subst x
          rfl
        · have hxp : x = p₂ := by
            apply LoopPrimePoint.ext
            apply Subtype.ext
            exact hx
          subst x
          change toContracted t p₀ = toContracted t p₂
          exact (toContracted_eq_iff t p₀ p₂).mpr hrel
      right_inv := by
        intro i
        fin_cases i <;> rfl }
  exact (Nat.card_congr E).trans (Nat.card_fin 2)

private theorem acceptanceScoopLaw_chain_vertices (u : List ℕ)
    (hu : acceptanceScoopLawChainThree.IsVertex u) :
    u = [] ∨ u = [0] ∨ u = [0, 0] := by
  have hm := (PlaneTree.mem_vertices_iff acceptanceScoopLawChainThree u).mpr hu
  simpa [acceptanceScoopLawChainThree] using hm

private theorem acceptanceScoopLaw_chain_subsingleton :
    Subsingleton (ContractedLoopPoint acceptanceScoopLawChainThree) := by
  let t := acceptanceScoopLawChainThree
  let p₀ : LoopPrimePoint t := ⟨⟨[], (PlaneTree.mem_vertices_iff _ _).mp (by
    simp [t, acceptanceScoopLawChainThree])⟩⟩
  let p₁ : LoopPrimePoint t := ⟨⟨[0], (PlaneTree.mem_vertices_iff _ _).mp (by
    simp [t, acceptanceScoopLawChainThree])⟩⟩
  let p₂ : LoopPrimePoint t := ⟨⟨[0, 0], (PlaneTree.mem_vertices_iff _ _).mp (by
    simp [t, acceptanceScoopLawChainThree])⟩⟩
  have h₀₁ : Relation.EqvGen (lastChildRel t) p₀ p₁ :=
    .rel _ _ ⟨by decide, rfl⟩
  have h₁₂ : Relation.EqvGen (lastChildRel t) p₁ p₂ :=
    .rel _ _ ⟨by decide, rfl⟩
  have hroot (x : LoopPrimePoint t) : toContracted t x = toContracted t p₀ := by
    apply (toContracted_eq_iff t x p₀).mpr
    rcases acceptanceScoopLaw_chain_vertices x.val.1 x.val.2 with hx | hx | hx
    · have hxp : x = p₀ := by
        apply LoopPrimePoint.ext
        apply Subtype.ext
        exact hx
      rw [hxp]
      exact .refl _
    · have hxp : x = p₁ := by
        apply LoopPrimePoint.ext
        apply Subtype.ext
        exact hx
      rw [hxp]
      exact h₀₁.symm
    · have hxp : x = p₂ := by
        apply LoopPrimePoint.ext
        apply Subtype.ext
        exact hx
      rw [hxp]
      exact (Relation.EqvGen.trans _ _ _ h₀₁ h₁₂).symm
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := toContracted_surjective t a
  obtain ⟨y, rfl⟩ := toContracted_surjective t b
  exact (hroot x).trans (hroot y).symm

/-- One JS collapse followed by last-child contraction leaves two points. -/
private theorem acceptanceScoopLaw_oneCollapse_cardinality :
    Nat.card (ContractedLoopPoint (jsCollapseEven acceptanceScoopLawRegressionTree)) = 2 := by
  have hfirst : jsCollapseEven acceptanceScoopLawRegressionTree =
      acceptanceScoopLawCorollaThree := by
    simp [acceptanceScoopLawRegressionTree, acceptanceScoopLawCorollaThree,
      PlaneTree.leaf, jsChain, appendLastChild]
  rw [hfirst]
  exact acceptanceScoopLaw_corolla_cardinality

/-- Two JS collapses followed by last-child contraction leave one point. -/
private theorem acceptanceScoopLaw_twoCollapses_cardinality :
    Nat.card (ContractedLoopPoint
      (jsCollapseEven (jsCollapseEven acceptanceScoopLawRegressionTree))) = 1 := by
  have hfirst : jsCollapseEven acceptanceScoopLawRegressionTree =
      acceptanceScoopLawCorollaThree := by
    simp [acceptanceScoopLawRegressionTree, acceptanceScoopLawCorollaThree,
      PlaneTree.leaf, jsChain, appendLastChild]
  rw [hfirst]
  change Nat.card (ContractedLoopPoint
    (jsCollapseEven (PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]))) = 1
  rw [jsCollapseEven_twoOddLeaves]
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨acceptanceScoopLaw_chain_subsingleton, inferInstance⟩

/-- The binary fixture has size-one mass `2/3`. -/
private theorem acceptanceScoopLaw_sizeOne_mass :
    BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure
      (BGW.LocallyFinite.sizeEvent 1) = 2 / 3 := by
  classical
  rw [BGW.LocallyFinite.bienaymeLaw_sizeEvent]
  calc
    (∑' t : PlaneTree, if t.size = 1 then
        PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) t else 0) =
        PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d})
          PlaneTree.leaf := by
      apply tsum_eq_single PlaneTree.leaf
      intro t hne
      by_cases hs : t.size = 1
      · rw [ite_eq_left hs]
        by_cases hw : PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) t = 0
        · exact hw
        · exact (hne (acceptanceScoopLaw_eq_leaf_of_count_zero
            (acceptanceScoopLaw_fullBinaryTree_of_weight_ne_zero hw)
            (by rw [acceptanceScoopLaw_size_eq
              (acceptanceScoopLaw_fullBinaryTree_of_weight_ne_zero hw)] at hs; omega))).elim
      · rw [ite_eq_right hs]
    _ = 2 / 3 := by
      norm_num [PlaneTree.weight, PlaneTree.leaf,
        acceptanceScoopLawBinaryMeasure_apply]

private theorem acceptanceScoopLaw_weight_ne_top (t : PlaneTree) :
    PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) t ≠ ∞ := by
  rw [PlaneTree.weight]
  induction t.degrees with
  | nil => simp
  | cons d l ih =>
    exact ENNReal.mul_ne_top (measure_ne_top acceptanceScoopLawBinaryLaw.toMeasure {d}) ih

/-- The binary fixture has size-three mass `4/27`. -/
private theorem acceptanceScoopLaw_sizeThree_mass :
    BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure
      (BGW.LocallyFinite.sizeEvent 3) = 4 / 27 := by
  classical
  rw [BGW.LocallyFinite.bienaymeLaw_sizeEvent]
  let u := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]
  calc
    (∑' t : PlaneTree, if t.size = 3 then
        PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) t else 0) =
        PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) u := by
      apply tsum_eq_single u
      intro t hne
      by_cases hs : t.size = 3
      · rw [ite_eq_left hs]
        by_cases hw : PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) t = 0
        · exact hw
        · exact (hne (acceptanceScoopLaw_eq_corolla_of_size_three
            (acceptanceScoopLaw_fullBinaryTree_of_weight_ne_zero hw) hs)).elim
      · rw [ite_eq_right hs]
    _ = 4 / 27 := by
      apply (ENNReal.toReal_eq_toReal_iff' (acceptanceScoopLaw_weight_ne_top _)
        (by finiteness)).mp
      norm_num [u, PlaneTree.weight, PlaneTree.degrees, PlaneTree.leaf,
        acceptanceScoopLawBinaryMeasure_apply, ENNReal.toReal_mul,
        ENNReal.toReal_div, ENNReal.toReal_inv]

private theorem acceptanceScoopLaw_sizeTwo_mass :
    BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure
      (BGW.LocallyFinite.sizeEvent 2) = 0 := by
  classical
  rw [BGW.LocallyFinite.bienaymeLaw_sizeEvent]
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  by_cases hs : t.size = 2
  · rw [ite_eq_left hs]
    by_cases hw : PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) t = 0
    · exact hw
    · have hf := acceptanceScoopLaw_fullBinaryTree_of_weight_ne_zero hw
      rw [acceptanceScoopLaw_size_eq hf] at hs
      omega
  · rw [ite_eq_right hs]

private theorem acceptanceScoopLaw_tail_compl :
    (BGW.StableTrees.Attraction.sizeGeEvent 3)ᶜ =
      BGW.LocallyFinite.sizeEvent 0 ∪
        (BGW.LocallyFinite.sizeEvent 1 ∪ BGW.LocallyFinite.sizeEvent 2) := by
  ext T
  simp only [Set.mem_compl_iff, BGW.StableTrees.Attraction.sizeGeEvent,
    Set.mem_ofPred_eq, Set.mem_union, not_or, not_not, not_le]
  constructor
  · rintro ⟨hfin, hn⟩
    by_cases h0 : {u | BGW.LocallyFinite.Present T u}.ncard = 0
    · exact Or.inl ⟨hfin, h0⟩
    by_cases h1 : {u | BGW.LocallyFinite.Present T u}.ncard = 1
    · exact Or.inr (Or.inl ⟨hfin, h1⟩)
    · exact Or.inr (Or.inr ⟨hfin, by omega⟩)
  · rintro (⟨hfin, hn⟩ | (⟨hfin, hn⟩ | ⟨hfin, hn⟩))
    · exact ⟨hfin, by omega⟩
    · exact ⟨hfin, by omega⟩
    · exact ⟨hfin, by omega⟩

private theorem acceptanceScoopLaw_tail_mass :
    BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure
      (BGW.StableTrees.Attraction.sizeGeEvent 3) = 1 / 3 := by
  let P := BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure
  have hdisj : Disjoint (BGW.LocallyFinite.sizeEvent 1)
      (BGW.LocallyFinite.sizeEvent 2) := by
    apply Set.disjoint_left.mpr
    intro T hT hT'
    have h1 := hT.2
    have h2 := hT'.2
    omega
  have hcomp : P (BGW.StableTrees.Attraction.sizeGeEvent 3)ᶜ = 2 / 3 := by
    rw [acceptanceScoopLaw_tail_compl, BGW.LocallyFinite.sizeEvent_zero,
      Set.empty_union, measure_union hdisj (BGW.LocallyFinite.measurableSet_sizeEvent 2),
      acceptanceScoopLaw_sizeOne_mass, acceptanceScoopLaw_sizeTwo_mass, add_zero]
  have hc := measure_compl (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent 3)
    (measure_ne_top P _)
  rw [measure_univ] at hc
  rw [hcomp] at hc
  calc
    P (BGW.StableTrees.Attraction.sizeGeEvent 3) =
        1 - (1 - P (BGW.StableTrees.Attraction.sizeGeEvent 3)) :=
      (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
    _ = 1 - 2 / 3 := by rw [← hc]
    _ = 1 / 3 := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      have hle : (2 / 3 : ℝ≥0∞) ≤ 1 :=
        (ENNReal.div_le_iff (by norm_num) (by finiteness)).2 (by norm_num)
      rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
      norm_num [ENNReal.toReal_div]

private theorem acceptanceScoopLaw_tail_inter_size {n : ℕ} (hn : 3 ≤ n) :
    BGW.StableTrees.Attraction.sizeGeEvent 3 ∩ BGW.LocallyFinite.sizeEvent n =
      BGW.LocallyFinite.sizeEvent n := by
  apply Set.inter_eq_right.mpr
  intro T hT
  exact Or.inr (by rw [hT.2]; exact hn)

/-- Conditional on size at least three, the size-three mass is `4/9`. -/
private theorem acceptanceScoopLaw_sizeThree_conditional_mass :
    ((BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure)[|
      BGW.StableTrees.Attraction.sizeGeEvent 3])
      (BGW.LocallyFinite.sizeEvent 3) = 4 / 9 := by
  rw [ProbabilityTheory.cond_apply
      (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent 3),
    acceptanceScoopLaw_tail_inter_size (n := 3) (by omega),
    acceptanceScoopLaw_tail_mass, acceptanceScoopLaw_sizeThree_mass]
  rw [ENNReal.inv_div (Or.inl (by finiteness)) (Or.inr one_ne_zero), div_one]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

/-- The binary fixture has size-five mass `16/243`, contributed by two trees. -/
private theorem acceptanceScoopLaw_sizeFive_mass :
    BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure
      (BGW.LocallyFinite.sizeEvent 5) = 16 / 243 := by
  classical
  rw [BGW.LocallyFinite.bienaymeLaw_sizeEvent]
  let w : PlaneTree → ℝ≥0∞ := fun t => if t.size = 5 then
    PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) t else 0
  calc
    (∑' t : PlaneTree, w t) = w acceptanceScoopLawSizeFiveLeft +
        ∑' t : PlaneTree, if t = acceptanceScoopLawSizeFiveLeft then 0 else w t := by
      exact ENNReal.tsum_eq_add_tsum_ite acceptanceScoopLawSizeFiveLeft
    _ = w acceptanceScoopLawSizeFiveLeft + w acceptanceScoopLawSizeFiveRight := by
      congr 1
      calc
        (∑' t : PlaneTree, if t = acceptanceScoopLawSizeFiveLeft then 0 else w t) =
            (if acceptanceScoopLawSizeFiveRight = acceptanceScoopLawSizeFiveLeft then 0
              else w acceptanceScoopLawSizeFiveRight) := by
          apply tsum_eq_single acceptanceScoopLawSizeFiveRight
          intro t hne
          by_cases hleft : t = acceptanceScoopLawSizeFiveLeft
          · rw [ite_eq_left hleft]
          · rw [ite_eq_right hleft]
            by_cases hs : t.size = 5
            · rw [show w t = PlaneTree.weight
                (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) t by simp [w, hs]]
              by_cases hw : PlaneTree.weight
                  (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d}) t = 0
              · exact hw
              · rcases acceptanceScoopLaw_size_five_shapes
                  (acceptanceScoopLaw_fullBinaryTree_of_weight_ne_zero hw) hs with h | h
                · exact (hleft h).elim
                · exact (hne h).elim
            · simp [w, hs]
        _ = _ := by
          have hne : acceptanceScoopLawSizeFiveRight ≠ acceptanceScoopLawSizeFiveLeft := by
            simp [acceptanceScoopLawSizeFiveRight, acceptanceScoopLawSizeFiveLeft, PlaneTree.leaf]
          rw [ite_eq_right hne]
    _ = 16 / 243 := by
      have hw (t : PlaneTree) : w t ≠ ∞ := by
        dsimp only [w]
        split
        · exact acceptanceScoopLaw_weight_ne_top _
        · exact ENNReal.zero_ne_top
      apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hw _, hw _⟩)
        (by finiteness)).mp
      rw [ENNReal.toReal_add (hw _) (hw _)]
      norm_num [w, acceptanceScoopLawSizeFiveLeft, acceptanceScoopLawSizeFiveRight,
        PlaneTree.weight, PlaneTree.degrees, PlaneTree.leaf, acceptanceScoopLawBinaryMeasure_apply,
        ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

/-- Conditional on size at least three, the size-five mass is `16/81`. -/
private theorem acceptanceScoopLaw_sizeFive_conditional_mass :
    ((BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure)[|
      BGW.StableTrees.Attraction.sizeGeEvent 3])
      (BGW.LocallyFinite.sizeEvent 5) = 16 / 81 := by
  rw [ProbabilityTheory.cond_apply
      (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent 3),
    acceptanceScoopLaw_tail_inter_size (n := 5) (by omega),
    acceptanceScoopLaw_tail_mass, acceptanceScoopLaw_sizeFive_mass]
  rw [ENNReal.inv_div (Or.inl (by finiteness)) (Or.inr one_ne_zero), div_one]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

example (q : ℕ → ℝ≥0) (k : ℕ)
    (hTail : mapBoltzmannMeasure q (atLeastPerimeterEvent k) = 0 ∨
      mapBoltzmannMeasure q (atLeastPerimeterEvent k) = ∞) :
    Measure.map scoopGH ((mapBoltzmannMeasure q)[|atLeastPerimeterEvent k]) =
      (mapBoltzmannMeasure q (atLeastPerimeterEvent k))⁻¹ •
        Measure.sum (fun j : {j : ℕ // k ≤ j ∧
          mapBoltzmannMeasure q (perimeterEvent j) ≠ 0} =>
          mapBoltzmannMeasure q (perimeterEvent j.1) •
            Measure.map scoopGH ((mapBoltzmannMeasure q)[|perimeterEvent j.1])) :=
  map_scoopGH_cond_atLeastPerimeterEvent_eq_mixture_of_tailMass_eq_zero_or_top q k hTail

private theorem acceptanceScoopLaw_binary_finite :
    ∀ᵐ T ∂BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure,
      BGW.LocallyFinite.FiniteVertices T := by
  classical
  change {T | BGW.LocallyFinite.FiniteVertices T} ∈
    ae (BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure)
  rw [mem_ae_iff_prob_eq_one BGW.LocallyFinite.measurableSet_finiteVertices,
    BGW.LocallyFinite.bienaymeLaw_finiteVertices]
  let w := PlaneTree.weight (fun d => acceptanceScoopLawBinaryLaw.toMeasure {d})
  let z : ℝ≥0∞ := ∑' t, w t
  change z = 1
  have hz : z ≤ 1 := by
    rw [show z = ∑' t, w t from rfl, ← BGW.LocallyFinite.bienaymeLaw_finiteVertices]
    exact prob_le_one
  let f : PlaneTree × PlaneTree → PlaneTree := fun p => PlaneTree.node [p.1, p.2]
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hab
    simpa [f] using hab
  let g : PlaneTree → ℝ≥0∞ := fun t => if t = PlaneTree.leaf then 0 else w t
  have hs : Function.support g ⊆ Set.range f := by
    intro t ht
    by_cases hl : t = PlaneTree.leaf
    · exact (ht (ite_eq_left hl)).elim
    have hw : w t ≠ 0 := by simpa only [Function.mem_support, g, ite_eq_right hl] using ht
    cases acceptanceScoopLaw_fullBinaryTree_of_weight_ne_zero hw with
    | leaf => exact (hl rfl).elim
    | @node a b _ _ => exact ⟨(a, b), rfl⟩
  have hsum : (∑' p : PlaneTree × PlaneTree, (1 / 3 : ℝ≥0∞) * (w p.1 * w p.2)) =
      ∑' t : PlaneTree, g t := by
    rw [← hf.tsum_eq hs]
    apply tsum_congr
    rintro ⟨a, b⟩
    simp [g, f, w, PlaneTree.leaf, PlaneTree.weight_node,
      acceptanceScoopLawBinaryMeasure_apply]
  have hrec : z = 2 / 3 + (1 / 3) * (z * z) := by
    conv_lhs => rw [show z = ∑' t, w t from rfl, ENNReal.tsum_eq_add_tsum_ite PlaneTree.leaf]
    change w PlaneTree.leaf + (∑' t, g t) = _
    rw [← hsum, ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    rw [show w PlaneTree.leaf = 2 / 3 by
      simp [w, PlaneTree.weight_leaf, acceptanceScoopLawBinaryMeasure_apply]]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
  have hfin : z ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hz
  have hReal := congrArg ENNReal.toReal hrec
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hReal
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one,
    ENNReal.toReal_mul] at hReal
  have hle : z.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hz
  apply (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_one]
  nlinarith [sq_nonneg (z.toReal - 1)]

private theorem acceptanceScoopLaw_binaryFilling_support {p : ℕ} (F : SimpleFilling p)
    (hF : fillingWeight (fun _ => 0) F.1 ≠ 0) :
    F.1 = (⟨1, singleEdge⟩ : Σ m, BoundaryMap m) := by
  classical
  rcases F with ⟨⟨m, M⟩, hSimple, _⟩
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [fillingWeight_ofRaw, rawFillingWeight] at hF
  have hFace (f : OrbitClass R.rotation.facePerm) : f = R.externalFace := by
    by_contra hf
    apply hF
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hf, Finset.mem_univ _⟩)
    simp
  have hDart (d : Fin (2 * m)) : R.IsExternal d :=
    (R.orbit_eq_externalFace_iff d).mp (hFace _)
  have hPer : R.perimeter = 2 * m :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv hDart)).trans (Nat.card_fin _)
  have hVert (v : OrbitClass R.rotation.vertex) :
      ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v := by
    obtain ⟨d, rfl⟩ := Quotient.exists_rep v
    exact ⟨d, hDart d, orbit_eq_mk _ _⟩
  rw [BoundaryMap.isSimpleBoundary_ofRaw] at hSimple
  have hCardV : Nat.card R.ExteriorVertex = Nat.card (OrbitClass R.rotation.vertex) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv hVert)
  change Nat.card R.ExteriorVertex = R.perimeter at hSimple
  have hCardF : Nat.card (OrbitClass R.rotation.facePerm) = 1 := by
    let _ : Subsingleton (OrbitClass R.rotation.facePerm) :=
      ⟨fun f g => (hFace f).trans (hFace g).symm⟩
    let _ : Nonempty (OrbitClass R.rotation.facePerm) := ⟨R.externalFace⟩
    exact Nat.card_unique
  have hEuler := R.rotation.genus_zero
  change Nat.card (OrbitClass R.rotation.vertex) +
    Nat.card (OrbitClass R.rotation.facePerm) = m + 2 at hEuler
  have hPos := R.perimeter_pos
  have hm : m = 1 := by omega
  apply (eq_singleEdge_iff _).mpr
  rw [BoundaryMap.isSimpleBoundary_ofRaw, BoundaryMap.perimeter_ofRaw,
    BoundaryMap.isTriangulation_ofRaw, BoundaryMap.innerVertexCount_ofRaw]
  refine ⟨hSimple, by omega, fun f hf => (hf (hFace f)).elim, ?_⟩
  rw [RawBoundaryMap.innerVertexCount]
  let _ : IsEmpty {v : OrbitClass R.rotation.vertex //
      ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d} :=
    ⟨fun v => by
      obtain ⟨d, hd, he⟩ := hVert v.1
      exact v.2 d he hd⟩
  simp

private theorem acceptanceScoopLaw_singleEdge_fillingWeight :
    fillingWeight (fun _ => 0) ⟨1, singleEdge⟩ = 1 := by
  classical
  obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective singleEdge
  have hp : R.perimeter = 2 * 1 := by
    rw [← BoundaryMap.perimeter_ofRaw, hR, acceptanceScoopLaw_singleEdge_perimeter]
  have hErase : Finset.univ.erase R.externalFace = ∅ := by
    ext f
    simp [acceptanceScoopLaw_face_of_full_perimeter R hp f]
  rw [← hR, fillingWeight_ofRaw, rawFillingWeight, hErase, Finset.prod_empty]

private theorem acceptanceScoopLaw_binaryFilling (p : ℕ) :
    fillingPartition (fun _ => 0) p = if p = 2 then 1 else 0 := by
  classical
  rw [fillingPartition]
  by_cases hp : p = 2
  · subst p
    let e : SimpleFilling 2 := ⟨⟨1, singleEdge⟩, ((eq_singleEdge_iff _).mp rfl).1,
      acceptanceScoopLaw_singleEdge_perimeter⟩
    rw [tsum_eq_single e]
    · simp only [e, acceptanceScoopLaw_singleEdge_fillingWeight, ENNReal.coe_one, ite_true]
    · intro F hF
      by_contra hf
      exact hF (Subtype.ext (acceptanceScoopLaw_binaryFilling_support F
        (ENNReal.coe_ne_zero.mp hf)))
  · rw [ite_eq_right hp]
    apply ENNReal.tsum_eq_zero.mpr
    intro F
    by_contra hF
    have he := acceptanceScoopLaw_binaryFilling_support F (ENNReal.coe_ne_zero.mp hF)
    have hper := F.2.2
    rw [he, acceptanceScoopLaw_singleEdge_perimeter] at hper
    exact hp hper.symm

private def acceptanceScoopLaw_binaryIdentification :
    Ric17ScoopIdentification (fun _ => 0) where
  a := 2 / 3
  b := 1 / 3
  μ := fun k => if k = 1 then 1 else 0
  ν := acceptanceScoopLawBinaryLaw
  ρ := NNReal.sqrt (2 / 9)
  a_pos := by norm_num
  ρ_pos := by rw [NNReal.sqrt_pos]; norm_num
  ν_zero := by norm_num [acceptanceScoopLawBinaryLaw_apply, ENNReal.coe_div]
  offspring_eq n := by
    cases n with
    | zero => norm_num [jsReducedOffspring, acceptanceScoopLawBinaryLaw_apply, ENNReal.coe_div]
    | succ n =>
      by_cases hn : n = 1
      · subst n
        norm_num [jsReducedOffspring, acceptanceScoopLawBinaryLaw_apply, ENNReal.coe_div]
      · have h2 : n + 1 ≠ 2 := by omega
        simp [jsReducedOffspring, acceptanceScoopLawBinaryLaw_apply, hn, h2]
  degree_eq p hp := by
    rw [acceptanceScoopLaw_binaryFilling, acceptanceScoopLawBinaryLaw_apply]
    by_cases h2 : p = 2
    · subst p
      rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.coe_div, ENNReal.toReal_mul, ENNReal.toReal_div]
    · have h0 : p ≠ 0 := by omega
      simp [h0, h2]
  finite_ae := acceptanceScoopLaw_binary_finite

private theorem acceptanceScoopLaw_zeroWeight_cell :
    mapBoltzmannMeasure (fun _ => 0) (perimeterEvent 1) = 0 := by
  rw [mapPerimeterMass_eq _ (by decide : 0 < 1)]
  simp

example : (mapBoltzmannMeasure (fun _ => 0))[|perimeterEvent 1] = 0 := by
  simp [ProbabilityTheory.cond, acceptanceScoopLaw_zeroWeight_cell,
    Measure.restrict_eq_zero.mpr acceptanceScoopLaw_zeroWeight_cell]

private theorem acceptanceScoopLaw_binaryTilt :
    acceptanceScoopLaw_binaryIdentification.ρ ^ 2 = 2 / 9 :=
  NNReal.sq_sqrt _

private theorem acceptanceScoopLaw_binaryAdmissibility :
    Ric17FreePerimeterAdmissibility (fun _ => 0) (2 / 9) := by
  rw [← acceptanceScoopLaw_binaryTilt]
  exact acceptanceScoopLaw_freeAdmissibility _ acceptanceScoopLaw_binaryIdentification

private theorem acceptanceScoopLaw_binaryFree_cells
    (h : Ric17FreePerimeterAdmissibility (fun _ => 0) (2 / 9)) :
    ric17FreePerimeterLaw (fun _ => 0) (2 / 9) h (perimeterEvent 1) = 4 / 27 ∧
    ric17FreePerimeterLaw (fun _ => 0) (2 / 9) h (perimeterEvent 2) = 16 / 243 := by
  have hr : (2 / 9 : ℝ≥0) = acceptanceScoopLaw_binaryIdentification.ρ ^ 2 :=
    (NNReal.sq_sqrt _).symm
  constructor
  · rw [ric17FreePerimeterLaw_perimeterEvent_eq_bienaymeSize _ _ h _ hr]
    exact acceptanceScoopLaw_sizeThree_mass
  · rw [ric17FreePerimeterLaw_perimeterEvent_eq_bienaymeSize _ _ h _ hr]
    exact acceptanceScoopLaw_sizeFive_mass

example :
    Measure.map scoopGH ((ric17FreePerimeterLaw (fun _ => 0) (2 / 9)
      acceptanceScoopLaw_binaryAdmissibility)[|atLeastPerimeterEvent 1]) =
        Measure.map (contractedGH ∘ finiteTreeOrLeaf)
          (BGW.StableTrees.DiscreteForest.tailTreeLaw acceptanceScoopLawBinaryLaw 3).toMeasure := by
  have hsub : perimeterEvent 1 ⊆ atLeastPerimeterEvent 1 := by
    rintro (_ | M) hM
    · simp at hM
    · exact (some_mem_atLeastPerimeterEvent 1 M).mpr
        ((some_mem_perimeterEvent 1 M).mp hM).ge
  have hpos : 0 < ric17FreePerimeterLaw (fun _ => 0) (2 / 9)
      acceptanceScoopLaw_binaryAdmissibility (atLeastPerimeterEvent 1) := by
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [(acceptanceScoopLaw_binaryFree_cells acceptanceScoopLaw_binaryAdmissibility).1]
    norm_num
  exact ric17ScoopAtLeastPerimeterLaw _ _ acceptanceScoopLaw_binaryAdmissibility
    acceptanceScoopLaw_binaryIdentification acceptanceScoopLaw_binaryTilt.symm 1 hpos.ne'

example :
    Measure.map scoopGH (ric17FreePerimeterLaw (fun _ => 0) (2 / 9)
      acceptanceScoopLaw_binaryAdmissibility) =
      Measure.map (contractedGH ∘ finiteTreeOrLeaf)
        (BGW.LocallyFinite.bienaymeLaw acceptanceScoopLawBinaryLaw.toMeasure) := by
  let _ := ric17FreePerimeterLaw_isProbabilityMeasure (fun _ => 0) (2 / 9)
    acceptanceScoopLaw_binaryAdmissibility
  have hMap : atLeastPerimeterEvent 0 = Set.univ := by
    ext M
    cases M <;> simp
  have hTree : BGW.StableTrees.Attraction.sizeGeEvent (2 * 0 + 1) = Set.univ := by
    ext T
    simp only [Set.mem_univ, iff_true]
    by_cases hT : BGW.LocallyFinite.FiniteVertices T
    · obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff T).mpr hT
      exact (BGW.StableTrees.DiscreteForest.toLocallyFinite_mem_sizeGe t _).mpr t.size_pos
    · exact Or.inl hT
  have htail := ric17ScoopAtLeastPerimeterLaw _ _ acceptanceScoopLaw_binaryAdmissibility
    acceptanceScoopLaw_binaryIdentification acceptanceScoopLaw_binaryTilt.symm 0 (by simp [hMap])
  rw [BGW.StableTrees.DiscreteForest.tailTreeLaw_toMeasure _ _ (by simp [hTree]),
    hMap, hTree] at htail
  simpa only [ProbabilityTheory.cond, measure_univ, inv_one, Measure.restrict_univ,
    one_smul, acceptanceScoopLaw_binaryIdentification] using htail

end BGW.RandomMaps

end
