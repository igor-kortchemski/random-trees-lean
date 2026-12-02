/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Reroot
public import BGW.Combinatorics.Dissection.Law
public import BGW.Combinatorics.Dissection.MetricTransport
public import BGW.Probability.TailMoments

import all BGW.Tree.Reroot
import all BGW.Combinatorics.Dissection.RerootingAuxOrder
import all BGW.Combinatorics.Dissection.RerootingAuxRotation
import all BGW.Combinatorics.Dissection.RerootingAuxSampling

/-!
# Planted dual rerooting

Retained points include the planted root and all ordinary leaves. Rerooting at
any retained point preserves their distances and the fixed-leaf weights.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.Combinatorics.Dissection

open BGW.LocallyFinite
open scoped BGW.LocallyFinite

/-- Reroot a planted tree at a retained root-or-leaf point. -/
def plantedReroot (t : PlantedTree) (l : PlantedLeafPoint t) : PlantedTree :=
  ⟨BGW.PlaneTree.reroot t.1 l.1.1,
    BGW.PlaneTree.rootDegree_reroot_eq_one t.1 t.2 l.2⟩

/-- Planted rerooting sends any retained point to a retained point of the new tree.
Private body helper. -/
private def plantedRerootPoint (t : PlantedTree) (l q : PlantedLeafPoint t) :
    PlantedLeafPoint (plantedReroot t l) :=
  ⟨BGW.PlaneTree.rerootVertexEquiv t.1 l.1.1 q.1, by
    simpa only [BGW.PlaneTree.rerootVertexEquiv_apply, plantedReroot] using
      (BGW.PlaneTree.rootOrIsLeaf_rerootAddress_iff t.1 t.2 l.2 q.1).2 q.2⟩

/-- The retained-point transport induced by planted rerooting is bijective. Private helper. -/
private theorem plantedRerootPoint_bijective (t : PlantedTree) (l : PlantedLeafPoint t) :
    Function.Bijective (plantedRerootPoint t l) := by
  let e := BGW.PlaneTree.rerootVertexEquiv t.1 l.1.1
  refine ⟨?_, ?_⟩
  · intro q r h
    apply PlantedLeafPoint.ext
    exact e.injective (congrArg PlantedLeafPoint.val h)
  · intro r
    let v := e.symm r.1
    have hv : e v = r.1 := e.apply_symm_apply _
    have h : PlaneTree.rerootAddress t.1 l.1.1 v.1 = r.1.1 := by
      rw [← PlaneTree.rerootVertexEquiv_apply, hv]
    let q : PlantedLeafPoint t :=
      ⟨v, (PlaneTree.rootOrIsLeaf_rerootAddress_iff t.1 t.2 l.2 v).1 (h ▸ r.2)⟩
    exact ⟨q, PlantedLeafPoint.ext hv⟩

/-- The root-aware leaf equivalence induced by planted rerooting. -/
@[no_expose] def plantedRerootLeafEquiv (t : PlantedTree) (l : PlantedLeafPoint t) :
    PlantedLeafPoint t ≃ PlantedLeafPoint (plantedReroot t l) :=
  Equiv.ofBijective _ (plantedRerootPoint_bijective t l)

/-- The selected retained leaf becomes the new planted root. -/
@[simp] theorem plantedRerootLeafEquiv_selected (t : PlantedTree) (l : PlantedLeafPoint t) :
    plantedRerootLeafEquiv t l l = PlantedLeafPoint.root (plantedReroot t l) := by
  apply PlantedLeafPoint.ext
  apply Subtype.ext
  change (PlaneTree.rerootVertexEquiv t.1 l.1.1 l.1).1 = []
  rw [PlaneTree.rerootVertexEquiv_apply]
  exact PlaneTree.rerootAddress_selected l.1.2

/-- The retained-leaf equivalence is an isometry. -/
theorem dist_plantedRerootLeafEquiv (t : PlantedTree) (l q q' : PlantedLeafPoint t) :
    dist (plantedRerootLeafEquiv t l q) (plantedRerootLeafEquiv t l q') = dist q q' := by
  simp only [PlantedLeafPoint.dist_eq, PlaneTree.dist_vertex_eq_graphDist]
  change ((PlaneTree.graphDist (PlaneTree.rerootVertexEquiv t.1 l.1.1 q.1).1
    (PlaneTree.rerootVertexEquiv t.1 l.1.1 q'.1).1 : ℕ) : ℝ) = _
  simp only [PlaneTree.rerootVertexEquiv_apply, PlaneTree.graphDist_rerootAddress]

/-- Removing a unary root deletes just the first degree from the depth-first list. -/
private theorem degrees_plantTree (t : PlaneTree) :
    (plantTree t).1.degrees = 1 :: t.degrees := by
  simp [plantTree, PlaneTree.plant]

private theorem unplant_reroot_degrees (t : PlantedTree) (l : PlantedLeafPoint t) :
    (unplantTree (plantedReroot t l)).degrees.Perm (unplantTree t).degrees := by
  have h := PlaneTree.degrees_reroot_perm t.1 t.2 l.2
  change (plantedReroot t l).1.degrees.Perm t.1.degrees at h
  have hd (P : PlantedTree) : P.1.degrees = 1 :: (unplantTree P).degrees :=
    (congrArg (fun Q : PlantedTree => Q.1.degrees) (plantTree_unplantTree P)).symm.trans
      (degrees_plantTree (unplantTree P))
  rw [hd (plantedReroot t l), hd t] at h
  exact h.cons_inv

/-- After deleting the new planted root, rerooting remains in the same no-unary fixed-leaf class.
Private body helper. -/
private theorem leafOnlyReroot_property {n : ℕ} (t : LeafOnlyTree n)
    (l : PlantedLeafPoint (plantTree t.1)) :
    ((unplantTree (plantedReroot (plantTree t.1) l)).degreeCount 0 = n ∧
      (unplantTree (plantedReroot (plantTree t.1) l)).degreeCount 1 = 0) := by
  have hp := unplant_reroot_degrees (plantTree t.1) l
  rw [unplantTree_plantTree] at hp
  exact ⟨(hp.count_eq 0).trans t.2.1, (hp.count_eq 1).trans t.2.2⟩

/-- Reroot a fixed-leaf tree at a planted leaf and remove the new unary planted root. -/
@[no_expose] def leafOnlyReroot {n : ℕ} (t : LeafOnlyTree n)
    (l : PlantedLeafPoint (plantTree t.1)) : LeafOnlyTree n :=
  ⟨unplantTree (plantedReroot (plantTree t.1) l), leafOnlyReroot_property t l⟩

/-- Fixed-leaf product weights are invariant under arbitrary planted-leaf rerooting. -/
@[simp] theorem leafOnlyWeight_leafOnlyReroot (w : ℕ → ℝ≥0∞) {n : ℕ}
    (t : LeafOnlyTree n) (l : PlantedLeafPoint (plantTree t.1)) :
    leafOnlyWeight w (leafOnlyReroot t l) = leafOnlyWeight w t := by
  have hp := unplant_reroot_degrees (plantTree t.1) l
  rw [unplantTree_plantTree] at hp
  exact (hp.map w).prod_eq

/-- Replanting a fixed-leaf rerooting recovers planted rerooting propositionally, using the
existing plant/unplant equivalence. -/
theorem plantTree_leafOnlyReroot {n : ℕ} (t : LeafOnlyTree n)
    (l : PlantedLeafPoint (plantTree t.1)) :
    plantTree (leafOnlyReroot t l).1 = plantedReroot (plantTree t.1) l :=
  by
  exact plantTree_unplantTree _

/-- Transport retained leaves directly between the fixed-leaf and rerooted planted trees. -/
def leafOnlyRerootLeafEquiv {n : ℕ} (t : LeafOnlyTree n)
    (l : PlantedLeafPoint (plantTree t.1)) :
    PlantedLeafPoint (plantTree t.1) ≃
      PlantedLeafPoint (plantTree (leafOnlyReroot t l).1) :=
  (plantedRerootLeafEquiv (plantTree t.1) l).trans
    (Equiv.cast (congrArg PlantedLeafPoint (plantTree_leafOnlyReroot t l).symm))

/-- The planted retained-point equivalence has the transported address as its projection. -/
@[simp] theorem plantedRerootLeafEquiv_apply_address (t : PlantedTree)
    (l q : PlantedLeafPoint t) :
    (plantedRerootLeafEquiv t l q).1.1 =
      PlaneTree.rerootAddress t.1 l.1.1 q.1.1 := by
  exact PlaneTree.rerootVertexEquiv_apply t.1 l.1.1 q.1

private theorem cast_retained_address {t t' : PlantedTree} (h : t = t')
    (q : PlantedLeafPoint t) :
    (Equiv.cast (congrArg PlantedLeafPoint h) q).1.1 = q.1.1 := by
  subst t'
  rfl

/-- The fixed-leaf retained-point equivalence has the transported address as its projection,
with the replanting cast eliminated by `plantTree_leafOnlyReroot`. -/
@[simp] theorem leafOnlyRerootLeafEquiv_apply_address {n : ℕ} (t : LeafOnlyTree n)
    (l q : PlantedLeafPoint (plantTree t.1)) :
    (leafOnlyRerootLeafEquiv t l q).1.1 =
      PlaneTree.rerootAddress (plantTree t.1).1 l.1.1 q.1.1 := by
  change ((Equiv.cast (congrArg PlantedLeafPoint (plantTree_leafOnlyReroot t l).symm))
    (plantedRerootLeafEquiv (plantTree t.1) l q)).1.1 = _
  exact (cast_retained_address (plantTree_leafOnlyReroot t l).symm _).trans
    (plantedRerootLeafEquiv_apply_address _ _ _)

/-- The fixed-leaf retained-point equivalence is an isometry. -/
theorem dist_leafOnlyRerootLeafEquiv {n : ℕ} (t : LeafOnlyTree n)
    (l q q' : PlantedLeafPoint (plantTree t.1)) :
    dist (leafOnlyRerootLeafEquiv t l q) (leafOnlyRerootLeafEquiv t l q') = dist q q' := by
  simp only [PlantedLeafPoint.dist_eq, PlaneTree.dist_vertex_eq_graphDist,
    leafOnlyRerootLeafEquiv_apply_address, PlaneTree.graphDist_rerootAddress]

/-- Unless the selected retained point is the old root, the transported old root is an ordinary
leaf of the replanted fixed-leaf rerooting. -/
theorem isLeaf_leafOnlyRerootLeafEquiv_root {n : ℕ} (t : LeafOnlyTree n)
    (l : PlantedLeafPoint (plantTree t.1)) (hl : l ≠ PlantedLeafPoint.root _) :
    (plantTree (leafOnlyReroot t l).1).1.IsLeaf
      (leafOnlyRerootLeafEquiv t l (PlantedLeafPoint.root _)).1.1 := by
  have hne : l.1.1 ≠ [] := by
    intro h
    exact hl (PlantedLeafPoint.ext (Subtype.ext h))
  have hselected := PlaneTree.rerootAddress_ne_root l.1.2 (PlaneTree.isVertex_nil _) hne.symm
  have hp := (PlaneTree.rootOrIsLeaf_rerootAddress_iff (plantTree t.1).1
    (plantTree t.1).2 l.2 (PlantedLeafPoint.root _).1).2 (Or.inl rfl)
  rw [leafOnlyRerootLeafEquiv_apply_address]
  have he : (plantTree (leafOnlyReroot t l).1).1 =
      PlaneTree.reroot (plantTree t.1).1 l.1.1 :=
    congrArg Subtype.val (plantTree_leafOnlyReroot t l)
  rw [he]
  exact hp.resolve_left hselected

/-- The dependent state for the leaf-marked rotational transport law. -/
abbrev RerootLeafPair (n : ℕ) :=
  Σ t : LeafOnlyTree n, PlantedLeafPoint (plantTree t.1) × PlantedLeafPoint (plantTree t.1)

/-- Forward leaf-marked map, with the dummy old-root leaf in the first output mark.
Private body helper. -/
private def rerootLeafPairMap {n : ℕ} : RerootLeafPair n → RerootLeafPair n
  | ⟨t, l, l'⟩ =>
      ⟨leafOnlyReroot t l, leafOnlyRerootLeafEquiv t l (PlantedLeafPoint.root _),
        leafOnlyRerootLeafEquiv t l l'⟩

/-- Normalization condition for the uniform law on the nonempty finite retained-leaf space.
Private body helper. -/
private theorem sum_uniformPlantedLeaf (t : PlantedTree) :
    ∑ _l : PlantedLeafPoint t, (Fintype.card (PlantedLeafPoint t) : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- The uniform PMF on all retained leaves, including the old planted root. -/
@[no_expose] def uniformPlantedLeafPMF (t : PlantedTree) : PMF (PlantedLeafPoint t) :=
  PMF.ofFintype _ (sum_uniformPlantedLeaf t)

/-- Every retained leaf has the inverse-cardinality atom. -/
@[simp] theorem uniformPlantedLeafPMF_apply (t : PlantedTree) (l : PlantedLeafPoint t) :
    uniformPlantedLeafPMF t l = (Fintype.card (PlantedLeafPoint t) : ℝ≥0∞)⁻¹ := by
  rfl

/-- On an [CurienHaasKortchemski2015] dual the uniform retained-leaf atom is exactly `(n+1)⁻¹`. -/
theorem uniformPlantedLeafPMF_clockwiseMirroredDual_apply {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1))
    (l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror)) :
    uniformPlantedLeafPMF (plantTree (clockwiseSuccessorDualTree hn D).mirror) l =
      (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  rw [uniformPlantedLeafPMF_apply, card_plantedLeafPoint_clockwiseMirroredDual]

/-- Independent ordered-pair sampling with replacement. -/
def independentPlantedLeafPairPMF (t : PlantedTree) :
    PMF (PlantedLeafPoint t × PlantedLeafPoint t) :=
  (uniformPlantedLeafPMF t).bind fun l =>
    (uniformPlantedLeafPMF t).map fun l' => (l, l')

/-- Ordered-pair atoms factor, including coincident samples. -/
@[simp] theorem independentPlantedLeafPairPMF_apply (t : PlantedTree)
    (p : PlantedLeafPoint t × PlantedLeafPoint t) :
    independentPlantedLeafPairPMF t p =
      uniformPlantedLeafPMF t p.1 * uniformPlantedLeafPMF t p.2 := by
  classical
  rcases p with ⟨x, y⟩
  rw [independentPlantedLeafPairPMF, PMF.bind_apply, tsum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro z hz
      simp [Ne.symm hz]
  · intro z hz
    simp [PMF.map_apply, Ne.symm hz]

/-- The common output space of [CurienHaasKortchemski2015] joint and root-leaf triple laws. -/
abbrev LeafDistanceTreeTriple (n : ℕ) := ℕ × ℕ × LeafOnlyTree n

/-- Exact joint law of dissection distance, planted-tree distance and the rerooted tree for two
independent retained leaves sampled with replacement conditional on the dissection. -/
def rerootedJointTripleLaw (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) : PMF (LeafDistanceTreeTriple n) :=
  (clockwiseDissectionPMF μ n h).bind fun D =>
    (independentPlantedLeafPairPMF (plantTree (clockwiseSuccessorDualTree hn D).mirror)).map fun p =>
      ((ClockwiseDissection.graph hn D).dist ((clockwiseVertexEquivPlantedDualLeaf hn D).symm p.1)
          ((clockwiseVertexEquivPlantedDualLeaf hn D).symm p.2),
        BGW.PlaneTree.graphDist p.1.1.1 p.2.1.1,
        leafOnlyReroot (clockwiseMirroredDualLeafTree hn D) p.1)

/-- Root-leaf law with one uniform retained leaf, the original fixed-leaf tree and the exact same
two dissection and tree distance normalizations as in `rerootedJointTripleLaw`. -/
def rootLeafTripleLaw (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) : PMF (LeafDistanceTreeTriple n) :=
  (clockwiseDissectionPMF μ n h).bind fun D =>
    (uniformPlantedLeafPMF (plantTree (clockwiseSuccessorDualTree hn D).mirror)).map fun l =>
      ((ClockwiseDissection.graph hn D).dist 0 ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l),
        BGW.PlaneTree.graphDist [] l.1.1, clockwiseMirroredDualLeafTree hn D)


private def rotationFaceEquiv {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1)) :
    ClockwiseDualFaces D ≃ ClockwiseDualFaces (clockwiseRotate D k) := by
  classical
  refine Equiv.ofBijective (fun F => ⟨F.1.image (rotationDart k), ?_⟩) ⟨?_, ?_⟩
  · rw [nativeFaces_rotate]
    exact Finset.mem_image_of_mem _ F.2
  · intro F G h
    exact Subtype.ext (rotationFace_injective k (congrArg Subtype.val h))
  · intro F
    have h := (congrArg (fun S => F.1 ∈ S) (nativeFaces_rotate D k)).mp F.2
    obtain ⟨G, hG, he⟩ := Finset.mem_image.mp h
    exact ⟨⟨G, hG⟩, Subtype.ext he⟩

private theorem rotationFaceEquiv_val {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1))
    (F : ClockwiseDualFaces D) :
    (rotationFaceEquiv D k F).1 = F.1.image (rotationDart k) := rfl

private theorem rotationFace_mem {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1))
    (F : ClockwiseDualFaces D) (a : Dart n) :
    rotationDart k a ∈ (rotationFaceEquiv D k F).1 ↔ a ∈ F.1 := by
  rw [rotationFaceEquiv_val]
  exact mem_image_iff_of_inj _ (rotationDart k).injective a

private theorem rotationFace_card {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1))
    (F : ClockwiseDualFaces D) : (rotationFaceEquiv D k F).1.card = F.1.card := by
  rw [rotationFaceEquiv_val, Finset.card_image_of_injective _ (rotationDart k).injective]

private def rotationLabel {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1)) :
    DualLabel D ≃ DualLabel (clockwiseRotate D k) :=
  Equiv.sumCongr (rotationFaceEquiv D k) (rotationIndex k)

private theorem connects_rotate_iff {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1))
    (d : Dart n) (x : DualLabel D) :
    ClockwiseDualConnects (clockwiseRotate D k) (rotationDart k d) (rotationLabel D k x) ↔
      ClockwiseDualConnects D d x := by
  cases x with
  | inl F =>
    exact and_congr (mem_diagonals_rotate D k s(d.1,d.2))
      (rotationFace_mem D k F (d.2,d.1))
  | inr i =>
    have h : rotationDart k (i, i - 1) = (i - k, i - k - 1) := by
      refine Prod.ext rfl ?_
      change i - 1 - k = i - k - 1
      abel
    change rotationDart k d = (i - k, i - k - 1) ↔ d = (i, i - 1)
    rw [← h, (rotationDart k).injective.eq_iff]

private theorem dualAdjacent_rotate_iff {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1))
    (x y : DualLabel D) :
    dualAdjacent (clockwiseRotate D k) (rotationLabel D k x) (rotationLabel D k y) ↔
      dualAdjacent D x y := by
  have h (F : ClockwiseDualFaces D) (z : DualLabel D) :
      (∃ d ∈ (rotationFaceEquiv D k F).1,
        ClockwiseDualConnects (clockwiseRotate D k) d (rotationLabel D k z)) ↔
        ∃ d ∈ F.1, ClockwiseDualConnects D d z := by
    constructor
    · rintro ⟨d, hd, hz⟩
      obtain ⟨a, rfl⟩ := (rotationDart k).surjective d
      exact ⟨a, (rotationFace_mem D k F a).1 hd, (connects_rotate_iff D k a z).1 hz⟩
    · rintro ⟨a, ha, hz⟩
      exact ⟨rotationDart k a, (rotationFace_mem D k F a).2 ha,
        (connects_rotate_iff D k a z).2 hz⟩
  rcases x with F | i
  · exact h F y
  rcases y with G | j
  · exact h G (Sum.inr i)
  · rfl

private theorem clockwiseNextDart_iterate_rotate {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1))
    (a : Dart n) (r : ℕ) :
    (clockwiseNextDart (clockwiseRotate D k))^[r] (rotationDart k a) =
      rotationDart k ((clockwiseNextDart D)^[r] a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, clockwiseNextDart_rotate, Function.iterate_succ_apply']

private theorem orderWits_rotate_iff {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1))
    (F : ClockwiseDualFaces D) (a : Dart n) (x y : DualLabel D) :
    (∃ b ∈ (rotationFaceEquiv D k F).1, ∃ c ∈ (rotationFaceEquiv D k F).1,
      ClockwiseDualConnects (clockwiseRotate D k) b (rotationLabel D k x) ∧
      ClockwiseDualConnects (clockwiseRotate D k) c (rotationLabel D k y) ∧
      ∃ r s : ℕ, 0 < r ∧ r < s ∧ s < (rotationFaceEquiv D k F).1.card ∧
        (clockwiseNextDart (clockwiseRotate D k))^[r] (rotationDart k a) = c ∧
        (clockwiseNextDart (clockwiseRotate D k))^[s] (rotationDart k a) = b) ↔
      ∃ b ∈ F.1, ∃ c ∈ F.1, ClockwiseDualConnects D b x ∧ ClockwiseDualConnects D c y ∧
        ∃ r s : ℕ, 0 < r ∧ r < s ∧ s < F.1.card ∧
          (clockwiseNextDart D)^[r] a = c ∧ (clockwiseNextDart D)^[s] a = b := by
  simp only [rotationFace_card, clockwiseNextDart_iterate_rotate]
  constructor
  · rintro ⟨b, hb, c, hc, hx, hy, r, s, hr, hrs, hs, hec, heb⟩
    obtain ⟨b, rfl⟩ := (rotationDart k).surjective b
    obtain ⟨c, rfl⟩ := (rotationDart k).surjective c
    exact ⟨b, (rotationFace_mem D k F b).1 hb, c, (rotationFace_mem D k F c).1 hc,
      (connects_rotate_iff D k b x).1 hx, (connects_rotate_iff D k c y).1 hy,
      r, s, hr, hrs, hs, (rotationDart k).injective hec, (rotationDart k).injective heb⟩
  · rintro ⟨b, hb, c, hc, hx, hy, r, s, hr, hrs, hs, hec, heb⟩
    exact ⟨rotationDart k b, (rotationFace_mem D k F b).2 hb,
      rotationDart k c, (rotationFace_mem D k F c).2 hc, (connects_rotate_iff D k b x).2 hx,
      (connects_rotate_iff D k c y).2 hy, r, s, hr, hrs, hs,
      congrArg (rotationDart k) hec, congrArg (rotationDart k) heb⟩

private theorem rotateDualLabel {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1))
    {t : PlantedTree} (L : ClockwiseDualLabelling D t)
    (hroot : L ⟨[], PlaneTree.isVertex_nil t.1⟩ = Sum.inr k)
    (hadj : ∀ v w, t.1.vertexGraph.Adj v w ↔ dualAdjacent D (L v) (L w))
    (horder : DualChildOrder L) :
    IsClockwiseMirroredPlantedDualLabel (clockwiseRotate D k) t (L.trans (rotationLabel D k)) := by
  refine ⟨?_, ?_, ?_⟩
  · change rotationLabel D k (L (⟨[], PlaneTree.isVertex_nil _⟩ : t.1.Vertex)) = _
    rw [hroot]
    change Sum.inr (k - k) = Sum.inr 0
    rw [sub_self]
  · intro v w
    exact (hadj v w).trans (dualAdjacent_rotate_iff D k (L v) (L w)).symm
  intro p u i F hpu hu a ha hap v w j l hv hw
  obtain ⟨F, rfl⟩ := (rotationFaceEquiv D k).surjective F
  obtain ⟨a, rfl⟩ := (rotationDart k).surjective a
  have hu' : L u = Sum.inl F := (rotationLabel D k).injective hu
  have hap' : ClockwiseDualConnects D a (L p) := (connects_rotate_iff D k a (L p)).1 hap
  exact (horder p u i F hpu hu' a ((rotationFace_mem D k F a).1 ha) hap' v w j l hv hw).trans
    (orderWits_rotate_iff D k F a (L v) (L w)).symm


private theorem rerootDualLabelling {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) :
    let t := plantTree (clockwiseSuccessorDualTree hn D).mirror
    let l := clockwiseVertexEquivPlantedDualLeaf hn D k
    ∃ L : ClockwiseDualLabelling (clockwiseRotate D k) (plantedReroot t l),
      IsClockwiseMirroredPlantedDualLabel (clockwiseRotate D k) (plantedReroot t l) L ∧
        ∀ j, L (plantedRerootLeafEquiv t l (clockwiseVertexEquivPlantedDualLeaf hn D j)).1 = Sum.inr (j - k) := by
  let t := plantTree (clockwiseSuccessorDualTree hn D).mirror
  let l := clockwiseVertexEquivPlantedDualLeaf hn D k
  let t' := plantedReroot t l
  change ∃ L : ClockwiseDualLabelling (clockwiseRotate D k) t',
    IsClockwiseMirroredPlantedDualLabel (clockwiseRotate D k) t' L ∧
      ∀ j, L (plantedRerootLeafEquiv t l (clockwiseVertexEquivPlantedDualLeaf hn D j)).1 = Sum.inr (j - k)
  obtain ⟨L, hL⟩ := exists_isClockwiseMirroredPlantedDualLabel hn D
  let e : t.1.Vertex ≃ t'.1.Vertex := PlaneTree.rerootVertexEquiv t.1 l.1.1
  let f := PlaneTree.rerootAddress t.1 l.1.1
  have hf (v : t.1.Vertex) : (e v).1 = f v.1 :=
    PlaneTree.rerootVertexEquiv_apply t.1 l.1.1 v
  let L' := e.symm.trans L
  have hl (v : t.1.Vertex) : L' (e v) = L v := by
    change L (e.symm (e v)) = L v
    rw [Equiv.symm_apply_apply]
  have hAdj (v w : t.1.Vertex) : t'.1.vertexGraph.Adj (e v) (e w) ↔ t.1.vertexGraph.Adj v w := by
    rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj,
      PlaneTree.vertexGraph_dist, PlaneTree.vertexGraph_dist, hf, hf,
      PlaneTree.graphDist_rerootAddress]
  have hAdj' (v w : t'.1.Vertex) : t'.1.vertexGraph.Adj v w ↔ dualAdjacent D (L' v) (L' w) := by
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    rw [hl, hl, hAdj]
    exact hL.2.1 v w
  have hcyc (v : t.1.Vertex) : List.IsRotated ((PlaneTree.neighborAddresses t.1 v.1).map f)
      (PlaneTree.neighborAddresses t'.1 (e v).1) := by
    rw [hf]
    exact PlaneTree.isRotated_map_rerootAddress_neighborAddresses t.1 l.1.2 v
  have horder := transferDualChildOrder hn L hL e L' hl hAdj' f hf hcyc
  have hboundary (j : Fin (n + 1)) : L (clockwiseVertexEquivPlantedDualLeaf hn D j).1 = Sum.inr j := by
    rw [clockwiseVertexEquivPlantedDualLeaf_apply]
    exact label_clockwiseBoundaryDual hn D j hL
  have hroot : L' ⟨[], PlaneTree.isVertex_nil t'.1⟩ = Sum.inr k := by
    have he : e l.1 = ⟨[], PlaneTree.isVertex_nil t'.1⟩ :=
      Subtype.ext ((hf l.1).trans (PlaneTree.rerootAddress_selected l.1.2))
    rw [← he, hl]
    exact hboundary k
  refine ⟨L'.trans (rotationLabel D k), rotateDualLabel D k L' hroot hAdj' horder, ?_⟩
  intro j
  change rotationLabel D k (L' (e (clockwiseVertexEquivPlantedDualLeaf hn D j).1)) = _
  rw [hl, hboundary]
  rfl

private theorem cast_dualLabelling {n : ℕ} {D : ClockwiseDissection (n + 1)}
    {t t' : PlantedTree} (h : t = t') (L : ClockwiseDualLabelling D t)
    (hL : IsClockwiseMirroredPlantedDualLabel D t L) :
    IsClockwiseMirroredPlantedDualLabel D t'
      ((Equiv.cast (congrArg (fun P : PlantedTree => P.1.Vertex) h)).symm.trans L) := by
  subst t'
  exact hL

private theorem cast_vertex_address {t t' : PlantedTree} (h : t = t')
    (v : t.1.Vertex) :
    ((Equiv.cast (congrArg (fun P : PlantedTree => P.1.Vertex) h)) v).1 = v.1 := by
  subst t'
  rfl

/-- The drawn dual after rotation at boundary leaf `k` is fixed-leaf rerooting at that leaf. -/
private theorem clockwiseMirroredDualLeafTree_clockwiseRotate {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1)) :
    clockwiseMirroredDualLeafTree hn (clockwiseRotate D k) =
      leafOnlyReroot (clockwiseMirroredDualLeafTree hn D) (clockwiseVertexEquivPlantedDualLeaf hn D k) := by
  obtain ⟨L, hL, _⟩ := rerootDualLabelling hn D k
  have ht := (isClockwiseMirroredPlantedDual_iff_eq_plant_mirror hn (clockwiseRotate D k) _).1
    ((isClockwiseMirroredPlantedDual_iff_exists_label (clockwiseRotate D k) _).2 ⟨hn, L, hL⟩)
  apply Subtype.ext
  exact (unplantTree_plantTree ((clockwiseSuccessorDualTree hn (clockwiseRotate D k)).mirror)).symm.trans
    (congrArg unplantTree ht.symm)

/-- Boundary labels and retained-leaf rerooting transport agree under polygon rotation. -/
private theorem clockwiseVertexEquivPlantedDualLeaf_clockwiseRotate {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n + 1)) (k j : Fin (n + 1)) :
    (leafOnlyRerootLeafEquiv (clockwiseMirroredDualLeafTree hn D) (clockwiseVertexEquivPlantedDualLeaf hn D k)
        (clockwiseVertexEquivPlantedDualLeaf hn D j)).1.1 =
      ((clockwiseVertexEquivPlantedDualLeaf hn (clockwiseRotate D k)) (j - k)).1.1 := by
  obtain ⟨L, hL, hmark⟩ := rerootDualLabelling hn D k
  have ht := (isClockwiseMirroredPlantedDual_iff_eq_plant_mirror hn (clockwiseRotate D k) _).1
    ((isClockwiseMirroredPlantedDual_iff_exists_label (clockwiseRotate D k) _).2 ⟨hn, L, hL⟩)
  let e := Equiv.cast (congrArg (fun P : PlantedTree => P.1.Vertex) ht)
  let L' := e.symm.trans L
  have hL' := cast_dualLabelling ht L hL
  let q := plantedRerootLeafEquiv (plantTree (clockwiseSuccessorDualTree hn D).mirror)
    (clockwiseVertexEquivPlantedDualLeaf hn D k) (clockwiseVertexEquivPlantedDualLeaf hn D j)
  have hq : L' (e q.1) = Sum.inr (j - k) := by
    change L (e.symm (e q.1)) = _
    rw [Equiv.symm_apply_apply]
    exact hmark j
  have hb := label_clockwiseBoundaryDual hn (clockwiseRotate D k) (j - k) hL'
  have he : e q.1 = clockwiseBoundaryDual hn (clockwiseRotate D k) (j - k) :=
    L'.injective (hq.trans hb.symm)
  have he' := congrArg (fun v => v.1) he
  rw [cast_vertex_address ht] at he'
  exact (leafOnlyRerootLeafEquiv_apply_address (clockwiseMirroredDualLeafTree hn D) _ _).trans
    ((plantedRerootLeafEquiv_apply_address _ _ _).symm.trans
      (he'.trans (congrArg Subtype.val
        (clockwiseVertexEquivPlantedDualLeaf_apply hn (clockwiseRotate D k) (j - k))).symm))


private theorem markedPair_ext {n : ℕ} {x y : RerootLeafPair n}
    (h : x.1 = y.1) (hl : x.2.1.1.1 = y.2.1.1.1) (hq : x.2.2.1.1 = y.2.2.1.1) :
    x = y := by
  rcases x with ⟨t, l, q⟩
  rcases y with ⟨s, m, r⟩
  dsimp only at h hl hq
  subst s
  have hl' : l = m := PlantedLeafPoint.ext (Subtype.ext hl)
  have hq' : q = r := PlantedLeafPoint.ext (Subtype.ext hq)
  rw [hl', hq']

private def rerootedMarkedPair {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k j : Fin (n + 1)) : RerootLeafPair n :=
  ⟨clockwiseMirroredDualLeafTree hn D, clockwiseVertexEquivPlantedDualLeaf hn D k, clockwiseVertexEquivPlantedDualLeaf hn D j⟩

private theorem rerootedMarkedPair_surjective {n : ℕ} (hn : 2 ≤ n) (x : RerootLeafPair n) :
    ∃ (D : ClockwiseDissection (n + 1)) (k j : Fin (n + 1)), rerootedMarkedPair hn D k j = x := by
  rcases x with ⟨t, l, q⟩
  obtain ⟨D, rfl⟩ := (clockwiseDissectionEquivLeafOnlyTree hn).surjective t
  let e := clockwiseVertexEquivPlantedDualLeaf hn D
  obtain ⟨k, rfl⟩ := e.surjective l
  obtain ⟨j, rfl⟩ := e.surjective q
  exact ⟨D, k, j, rfl⟩

private theorem rerootMarkedPair_rotate {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k j : Fin (n + 1)) :
    rerootLeafPairMap (rerootedMarkedPair hn D k j) = rerootedMarkedPair hn (clockwiseRotate D k) (-k) (j - k) := by
  apply markedPair_ext (clockwiseMirroredDualLeafTree_clockwiseRotate hn D k).symm
  · have h := clockwiseVertexEquivPlantedDualLeaf_clockwiseRotate hn D k 0
    rwa [clockwiseVertexEquivPlantedDualLeaf_zero hn D, zero_sub] at h
  · exact clockwiseVertexEquivPlantedDualLeaf_clockwiseRotate hn D k j

private theorem eq_leaf_of_size_bound (t : PlaneTree) (h : t.size ≤ 1) :
    t = PlaneTree.leaf := by
  cases t with
  | node cs =>
    cases cs with
    | nil => rfl
    | cons s cs =>
      simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at h
      have hs := PlaneTree.size_pos s
      omega

private theorem leafOnlyTree_eq_leaf {n : ℕ} (hn : n ≤ 1) (t : LeafOnlyTree n) :
    t.1 = PlaneTree.leaf := by
  apply eq_leaf_of_size_bound
  have hs := PlaneTree.size_add_one_le_two_mul_degreeCount_zero t.1 t.2.2
  rw [t.2.1] at hs
  omega

private theorem leafPlant_address {t : PlaneTree} (ht : t = PlaneTree.leaf)
    (v : (plantTree t).1.Vertex) : v.1 = [] ∨ v.1 = [0] := by
  subst t
  have hv := (PlaneTree.mem_vertices_iff _ _).2 v.2
  have he : (plantTree PlaneTree.leaf).1.vertices = [[], [0]] := by
    simp [plantTree, PlaneTree.plant, PlaneTree.leaf, List.mapIdx_cons]
  simpa only [he, List.mem_cons, List.not_mem_nil, or_false] using hv

/-- The dummy old-root leaf makes the leaf-marked transport involutive. Private helper. -/
private theorem rerootLeafPairMap_involutive (n : ℕ) :
    Function.Involutive (rerootLeafPairMap (n := n)) := by
  intro x
  by_cases hn : 2 ≤ n
  · obtain ⟨D, k, j, rfl⟩ := rerootedMarkedPair_surjective hn x
    rw [rerootMarkedPair_rotate, rerootMarkedPair_rotate, clockwiseRotate_rotate, add_neg_cancel,
      clockwiseRotate_zero, neg_neg, sub_neg_eq_add, sub_add_cancel]
  · rcases x with ⟨t, l, q⟩
    have hsmall : n ≤ 1 := by omega
    have ht := leafOnlyTree_eq_leaf hsmall t
    have hr := leafOnlyTree_eq_leaf hsmall (leafOnlyReroot t l)
    let a := l.1.1
    let b := q.1.1
    apply markedPair_ext
    · exact Subtype.ext ((leafOnlyTree_eq_leaf hsmall _).trans ht.symm)
    · simp only [rerootLeafPairMap, leafOnlyRerootLeafEquiv_apply_address]
      change PlaneTree.rerootAddress (plantTree (leafOnlyReroot t l).1).1
        (PlaneTree.rerootAddress (plantTree t.1).1 a []) [] = a
      rw [hr, ht]
      rcases (show a = [] ∨ a = [0] from leafPlant_address ht l.1) with hl | hl <;> rw [hl] <;> rfl
    · simp only [rerootLeafPairMap, leafOnlyRerootLeafEquiv_apply_address]
      change PlaneTree.rerootAddress (plantTree (leafOnlyReroot t l).1).1
        (PlaneTree.rerootAddress (plantTree t.1).1 a [])
        (PlaneTree.rerootAddress (plantTree t.1).1 a b) = b
      rw [hr, ht]
      rcases (show a = [] ∨ a = [0] from leafPlant_address ht l.1) with hl | hl <;>
        rcases (show b = [] ∨ b = [0] from leafPlant_address ht q.1) with hq | hq <;>
        rw [hl, hq] <;> rfl

/-- [CurienHaasKortchemski2015] dependent rotational equivalence, retaining the old root as a
    dummy leaf. -/
@[no_expose] def rerootLeafPairEquiv (n : ℕ) : RerootLeafPair n ≃ RerootLeafPair n :=
  Function.Involutive.toPerm _ (rerootLeafPairMap_involutive n)

/-- The dependent pair equivalence has the prescribed rerooted tree, dummy old-root leaf and
transported second leaf. -/
@[simp] theorem rerootLeafPairEquiv_apply {n : ℕ} (t : LeafOnlyTree n)
    (l l' : PlantedLeafPoint (plantTree t.1)) :
    rerootLeafPairEquiv n ⟨t, l, l'⟩ =
      ⟨leafOnlyReroot t l, leafOnlyRerootLeafEquiv t l (PlantedLeafPoint.root _),
        leafOnlyRerootLeafEquiv t l l'⟩ := by
  rfl

/-- The inverse has the same dependent formula: reroot at the dummy old-root leaf, retain the
transported current root as the new dummy, and transport the second mark back. -/
@[simp] theorem rerootLeafPairEquiv_symm {n : ℕ} (t : LeafOnlyTree n)
    (l l' : PlantedLeafPoint (plantTree t.1)) :
    (rerootLeafPairEquiv n).symm ⟨t, l, l'⟩ =
      ⟨leafOnlyReroot t l, leafOnlyRerootLeafEquiv t l (PlantedLeafPoint.root _),
        leafOnlyRerootLeafEquiv t l l'⟩ := by
  rfl


private theorem pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (x : β) :
    (p.map e) x = p (e.symm x) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · rw [e.apply_symm_apply, ite_eq_left rfl]
  · intro a ha
    have hne : x ≠ e a := fun h => ha (e.symm_apply_eq.mpr h).symm
    rw [ite_eq_right hne]

private theorem pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E ≤ 1 := by
  have h := (PMF.toOuterMeasure_apply_eq_one_iff p Set.univ).2 (Set.subset_univ _)
  rw [← h]
  exact p.toOuterMeasure.mono (Set.subset_univ _)

private def uniformBoundary (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun _ => (((n + 1 : ℕ) : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.succ_ne_zero n) (ENNReal.natCast_ne_top _))

private theorem uniformBoundary_rotate {n : ℕ} (k : Fin (n + 1)) :
    (uniformBoundary n).map (fun j => j - k) = uniformBoundary n := by
  apply PMF.ext
  intro j
  change ((uniformBoundary n).map (rotationIndex k)) j = _
  rw [pmf_map_equiv_apply]
  rfl

private theorem uniformBoundary_to_leaf {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) :
    (uniformBoundary n).map (clockwiseVertexEquivPlantedDualLeaf hn D) =
      uniformPlantedLeafPMF (plantTree (clockwiseSuccessorDualTree hn D).mirror) := by
  apply PMF.ext
  intro l
  rw [pmf_map_equiv_apply, uniformPlantedLeafPMF_clockwiseMirroredDual_apply]
  rfl

private def rerootedPairTriple {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k j : Fin (n + 1)) : LeafDistanceTreeTriple n :=
  ((ClockwiseDissection.graph hn D).dist k j,
    PlaneTree.graphDist (clockwiseVertexEquivPlantedDualLeaf hn D k).1.1 (clockwiseVertexEquivPlantedDualLeaf hn D j).1.1,
    leafOnlyReroot (clockwiseMirroredDualLeafTree hn D) (clockwiseVertexEquivPlantedDualLeaf hn D k))

private def rootLeafTriple {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (j : Fin (n + 1)) : LeafDistanceTreeTriple n :=
  ((ClockwiseDissection.graph hn D).dist 0 j,
    PlaneTree.graphDist [] (clockwiseVertexEquivPlantedDualLeaf hn D j).1.1,
    clockwiseMirroredDualLeafTree hn D)

private theorem rerootedPairTriple_rotate {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k j : Fin (n + 1)) : rerootedPairTriple hn D k j = rootLeafTriple hn (clockwiseRotate D k) (j - k) := by
  apply Prod.ext
  · change (ClockwiseDissection.graph hn D).dist k j =
      (ClockwiseDissection.graph hn (clockwiseRotate D k)).dist 0 (j - k)
    simpa only [sub_self] using (dist_clockwiseRotate hn D k k j).symm
  apply Prod.ext
  · let t := plantTree (clockwiseSuccessorDualTree hn D).mirror
    let v := (clockwiseVertexEquivPlantedDualLeaf hn D k).1
    let w := (clockwiseVertexEquivPlantedDualLeaf hn D j).1
    have hd := PlaneTree.graphDist_rerootAddress t.1 (u := v.1) v w
    have hw : PlaneTree.rerootAddress t.1 v.1 w.1 =
        (clockwiseVertexEquivPlantedDualLeaf hn (clockwiseRotate D k) (j - k)).1.1 :=
      (leafOnlyRerootLeafEquiv_apply_address (clockwiseMirroredDualLeafTree hn D) _ _).symm.trans
        (clockwiseVertexEquivPlantedDualLeaf_clockwiseRotate hn D k j)
    rw [PlaneTree.rerootAddress_selected v.2, hw] at hd
    exact hd.symm
  · exact (clockwiseMirroredDualLeafTree_clockwiseRotate hn D k).symm

private theorem clockwiseDissectionPMF_rotate (μ : PMF ℕ) {n : ℕ}
    (h : 0 < clockwiseDissectionNormalizer μ n) (k : Fin (n + 1)) :
    ((clockwiseDissectionPMF μ n h).map (clockwiseRotate · k)) = clockwiseDissectionPMF μ n h := by
  let e : ClockwiseDissection (n + 1) ≃ ClockwiseDissection (n + 1) :=
    { toFun := fun D => clockwiseRotate D k
      invFun := fun D => clockwiseRotate D (-k)
      left_inv D := by
        change clockwiseRotate (clockwiseRotate D k) (-k) = D
        rw [clockwiseRotate_rotate, add_neg_cancel, clockwiseRotate_zero]
      right_inv D := by
        change clockwiseRotate (clockwiseRotate D (-k)) k = D
        rw [clockwiseRotate_rotate, neg_add_cancel, clockwiseRotate_zero] }
  apply PMF.ext
  intro D
  change ((clockwiseDissectionPMF μ n h).map e) D = _
  rw [pmf_map_equiv_apply, clockwiseDissectionPMF_apply, clockwiseDissectionPMF_apply]
  change clockwiseDissectionWeight μ (clockwiseRotate D (-k)) / clockwiseDissectionNormalizer μ n = _
  rw [clockwiseDissectionWeight_clockwiseRotate]

private theorem rerootedJointTripleLaw_boundary (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) :
    rerootedJointTripleLaw μ hn h = (clockwiseDissectionPMF μ n h).bind (fun D =>
      (uniformBoundary n).bind fun k => (uniformBoundary n).map (rerootedPairTriple hn D k)) := by
  unfold rerootedJointTripleLaw
  congr 1
  funext D
  rw [independentPlantedLeafPairPMF, ← uniformBoundary_to_leaf hn D, PMF.map_bind, PMF.bind_map]
  congr 1
  funext k
  simp only [Function.comp_apply, PMF.map_comp, Function.comp_def, Equiv.symm_apply_apply]
  rfl

private theorem rootLeafTripleLaw_boundary (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) :
    rootLeafTripleLaw μ hn h = (clockwiseDissectionPMF μ n h).bind (fun D =>
      (uniformBoundary n).map (rootLeafTriple hn D)) := by
  unfold rootLeafTripleLaw
  congr 1
  funext D
  rw [← uniformBoundary_to_leaf hn D, PMF.map_comp]
  simp only [Function.comp_def, Equiv.symm_apply_apply]
  rfl

/-- [CurienHaasKortchemski2015], equation `eq:reroot`: the joint pair/rerooted-tree law and the
root-leaf/original-tree law are identical. Both laws use distances in the original dissection and
planted tree; the joint law stores the rerooted fixed-leaf tree in its third coordinate. -/
theorem rerootedJointTripleLaw_eq_rootLeafTripleLaw (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) :
    rerootedJointTripleLaw μ hn h = rootLeafTripleLaw μ hn h := by
  calc
    rerootedJointTripleLaw μ hn h = (clockwiseDissectionPMF μ n h).bind (fun D =>
        (uniformBoundary n).bind fun k =>
          (uniformBoundary n).map (rerootedPairTriple hn D k)) :=
      rerootedJointTripleLaw_boundary μ hn h
    _ = (uniformBoundary n).bind (fun k =>
        (clockwiseDissectionPMF μ n h).bind fun D =>
          (uniformBoundary n).map (rerootedPairTriple hn D k)) :=
      PMF.bind_comm _ _ _
    _ = (uniformBoundary n).bind (fun _ => rootLeafTripleLaw μ hn h) := by
      congr 1
      funext k
      calc
        _ = (clockwiseDissectionPMF μ n h).bind (fun D =>
            (uniformBoundary n).map (rootLeafTriple hn (clockwiseRotate D k))) := by
          congr 1
          funext D
          have he : rerootedPairTriple hn D k =
              rootLeafTriple hn (clockwiseRotate D k) ∘ (fun j => j - k) :=
            funext (rerootedPairTriple_rotate hn D k)
          rw [he, ← PMF.map_comp, uniformBoundary_rotate]
        _ = ((clockwiseDissectionPMF μ n h).map (clockwiseRotate · k)).bind
            (fun D => (uniformBoundary n).map (rootLeafTriple hn D)) := by
          rw [PMF.bind_map]
          rfl
        _ = _ := by rw [clockwiseDissectionPMF_rotate, rootLeafTripleLaw_boundary]
    _ = _ := PMF.bind_const _ _

/-- The two-distance deviation event, measured only from the first two triple components. -/
def pairDistanceBad (c δ : ℝ) {n : ℕ} (x : LeafDistanceTreeTriple n) : Prop :=
  δ ≤ |((x.1 : ℝ) - c * (x.2.1 : ℝ))|

/-- Transfer [CurienHaasKortchemski2015] root-existence numerical bound to a uniform ordered pair.
    The root bound is an
input here; its geometric proof belongs to the root-existence slice. -/
theorem dissection_pairBad_probability_le_rootExists (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c δ : ℝ) (η : ℝ≥0∞)
    (hroot : (clockwiseDissectionPMF μ n h).toOuterMeasure {D |
        ∃ l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror),
          δ ≤ |((((ClockwiseDissection.graph hn D).dist 0
              ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
            c * ((BGW.PlaneTree.graphDist [] l.1.1 : ℕ) : ℝ))|} ≤ η) :
    (rerootedJointTripleLaw μ hn h).toOuterMeasure {x | pairDistanceBad c δ x} ≤ η := by
  classical
  rw [rerootedJointTripleLaw_eq_rootLeafTripleLaw, rootLeafTripleLaw, PMF.toOuterMeasure_bind_apply]
  let E : Set (ClockwiseDissection (n + 1)) := {D |
    ∃ l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror),
      δ ≤ |((((ClockwiseDissection.graph hn D).dist 0
        ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
        c * ((PlaneTree.graphDist [] l.1.1 : ℕ) : ℝ))|}
  refine le_trans ?_ (show (clockwiseDissectionPMF μ n h).toOuterMeasure E ≤ η from hroot)
  rw [PMF.toOuterMeasure_apply]
  apply ENNReal.tsum_le_tsum
  intro D
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hD : D ∈ E
  · rw [Set.indicator_of_mem hD]
    exact mul_le_of_le_one_right' (pmf_toOuterMeasure_le_one _ _)
  · rw [Set.indicator_of_notMem hD]
    have he : {l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror) |
        pairDistanceBad c δ ((ClockwiseDissection.graph hn D).dist 0
          ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l), PlaneTree.graphDist [] l.1.1,
          clockwiseMirroredDualLeafTree hn D)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro l hl
      exact hD ⟨l, hl⟩
    rw [show _ ⁻¹' {x | pairDistanceBad c δ x} = _ from he]
    simp

/-- Draw `N^3` independent ordered pairs conditional on one shared [CurienHaasKortchemski2015]
    dissection, and expose
boundary indices. This is the law used for both the bad-pair union bound and pair coverage. -/
private def rerootedPairSampleLaw (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) : PMF
      (ClockwiseDissection (n + 1) × (Fin ((n + 1) ^ 3) → Fin (n + 1) × Fin (n + 1))) :=
  (clockwiseDissectionPMF μ n h).bind fun D =>
    (iidFinPMF (independentPlantedLeafPairPMF
      (plantTree (clockwiseSuccessorDualTree hn D).mirror)) ((n + 1) ^ 3)).map fun samples =>
        (D, fun j => ((clockwiseVertexEquivPlantedDualLeaf hn D).symm (samples j).1,
          (clockwiseVertexEquivPlantedDualLeaf hn D).symm (samples j).2))

/-- The first projection of the shared-dissection sample law is the dissection law.
Private body helper. -/
private theorem map_fst_rerootedPairSampleLaw (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) :
    (rerootedPairSampleLaw μ hn h).map Prod.fst = clockwiseDissectionPMF μ n h := by
  unfold rerootedPairSampleLaw
  rw [PMF.map_bind]
  have hmap (D : ClockwiseDissection (n + 1)) :
      ((iidFinPMF (independentPlantedLeafPairPMF (plantTree (clockwiseSuccessorDualTree hn D).mirror))
         ((n + 1) ^ 3)).map (fun samples =>
        (D, fun j => ((clockwiseVertexEquivPlantedDualLeaf hn D).symm (samples j).1,
          (clockwiseVertexEquivPlantedDualLeaf hn D).symm (samples j).2)))).map Prod.fst = PMF.pure D := by
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  simp only [hmap, PMF.bind_pure]


private def rerootedPairDistanceBad {n : ℕ} (hn : 2 ≤ n) (c δ : ℝ)
    (D : ClockwiseDissection (n + 1)) (p : Fin (n + 1) × Fin (n + 1)) : Prop :=
  pairDistanceBad c δ (rerootedPairTriple hn D p.1 p.2)

private theorem rerootedPairSample_bad {n : ℕ} (μ : PMF ℕ) (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c δ : ℝ) (i : Fin ((n + 1) ^ 3)) :
    (rerootedPairSampleLaw μ hn h).toOuterMeasure {x | rerootedPairDistanceBad hn c δ x.1 (x.2 i)} =
      (rerootedJointTripleLaw μ hn h).toOuterMeasure {x | pairDistanceBad c δ x} := by
  let bad : Set (ClockwiseDissection (n + 1) × (Fin (n + 1) × Fin (n + 1))) :=
    {x | rerootedPairDistanceBad hn c δ x.1 x.2}
  let f : (ClockwiseDissection (n + 1) × (Fin ((n + 1) ^ 3) → Fin (n + 1) × Fin (n + 1))) →
      ClockwiseDissection (n + 1) × (Fin (n + 1) × Fin (n + 1)) := fun x => (x.1, x.2 i)
  change (rerootedPairSampleLaw μ hn h).toOuterMeasure (f ⁻¹' bad) = _
  rw [← PMF.toOuterMeasure_map_apply, rerootedPairSampleLaw, PMF.map_bind, rerootedJointTripleLaw,
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  apply tsum_congr
  intro D
  congr 1
  let e := clockwiseVertexEquivPlantedDualLeaf hn D
  let r : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror) ×
      PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror) → _ :=
    fun p => (D, (e.symm p.1, e.symm p.2))
  rw [PMF.map_comp]
  change (((iidFinPMF _ ((n + 1) ^ 3)).map (r ∘ fun row => row i))).toOuterMeasure bad = _
  rw [← PMF.map_comp, iidFinPMF_marginal, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, bad, r, rerootedPairDistanceBad, pairDistanceBad,
    rerootedPairTriple, e, Equiv.apply_symm_apply]

private theorem rerootedPairSample_miss {n : ℕ} (μ : PMF ℕ) (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (p : Fin (n + 1) × Fin (n + 1)) :
    (rerootedPairSampleLaw μ hn h).toOuterMeasure {x | ∀ i, x.2 i ≠ p} =
      (1 - ((((n + 1 : ℕ) : ℝ≥0∞)) ^ 2)⁻¹) ^ (n + 1) ^ 3 := by
  rw [rerootedPairSampleLaw, PMF.toOuterMeasure_bind_apply]
  have hterm (D : ClockwiseDissection (n + 1)) :
      ((iidFinPMF (independentPlantedLeafPairPMF
        (plantTree (clockwiseSuccessorDualTree hn D).mirror)) ((n + 1) ^ 3)).map (fun samples =>
          (D, fun j => ((clockwiseVertexEquivPlantedDualLeaf hn D).symm (samples j).1,
            (clockwiseVertexEquivPlantedDualLeaf hn D).symm (samples j).2)))).toOuterMeasure
        {x | ∀ i, x.2 i ≠ p} = (1 - ((((n + 1 : ℕ) : ℝ≥0∞)) ^ 2)⁻¹) ^ (n + 1) ^ 3 := by
    let e := clockwiseVertexEquivPlantedDualLeaf hn D
    let fs := Equiv.prodCongr e.symm e.symm
    let a := (e p.1, e p.2)
    have ha : fs a = p := by simp [a, fs]
    rw [PMF.toOuterMeasure_map_apply]
    change (iidFinPMF _ ((n + 1) ^ 3)).toOuterMeasure {row | ∀ i, fs (row i) ≠ p} = _
    have he : {row : Fin ((n + 1) ^ 3) → _ | ∀ i, fs (row i) ≠ p} =
        {row | ∀ i, row i ∈ {x | x ≠ a}} := by
      simp only [← ha, fs.injective.ne_iff, Set.mem_ofPred_eq]
    rw [he, iidFinPMF_all, pmf_avoid_atom, independentPlantedLeafPairPMF_apply,
      uniformPlantedLeafPMF_clockwiseMirroredDual_apply, uniformPlantedLeafPMF_clockwiseMirroredDual_apply,
      ← pow_two, ← ENNReal.inv_pow]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- [CurienHaasKortchemski2015] fixed-threshold all-pairs comparison, transferred from the root
    estimate `hroot`.
The first estimate retains ordered-pair coverage and the second bounds it exponentially. Both use
`N=n+1`, not the unplanted leaf count `n`, with the same fixed `c`, `δ`, `η` and `hroot`. -/
theorem dissection_allPairs_probability_le (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (h : 0 < clockwiseDissectionNormalizer μ n) (c δ : ℝ) (η : ℝ≥0∞)
    (hroot : (clockwiseDissectionPMF μ n h).toOuterMeasure {D |
        ∃ l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn D).mirror),
          δ ≤ |((((ClockwiseDissection.graph hn D).dist 0
              ((clockwiseVertexEquivPlantedDualLeaf hn D).symm l) : ℕ) : ℝ) -
            c * ((BGW.PlaneTree.graphDist [] l.1.1 : ℕ) : ℝ))|} ≤ η) :
    let N : ℝ≥0∞ := n + 1
    let prob := (clockwiseDissectionPMF μ n h).toOuterMeasure {D |
      ∃ u v : Fin (n + 1),
        δ ≤ |((((ClockwiseDissection.graph hn D).dist u v : ℕ) : ℝ) -
          c * ((BGW.PlaneTree.graphDist
            ((clockwiseVertexEquivPlantedDualLeaf hn D) u).1.1
            ((clockwiseVertexEquivPlantedDualLeaf hn D) v).1.1 : ℕ) : ℝ))|}
    (prob ≤ N ^ 3 * η + N ^ 2 * (1 - (N ^ 2)⁻¹) ^ (n + 1) ^ 3) ∧
      (prob ≤ N ^ 3 * η + N ^ 2 * ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ)))) := by
  let Q := (clockwiseDissectionPMF μ n h)
  let P := rerootedPairSampleLaw μ hn h
  let B : Set (ClockwiseDissection (n + 1)) := {D | ∃ p, rerootedPairDistanceBad hn c δ D p}
  have hbad (i : Fin ((n + 1) ^ 3)) :
      P.toOuterMeasure {x | rerootedPairDistanceBad hn c δ x.1 (x.2 i)} ≤ η :=
    (rerootedPairSample_bad μ hn h c δ i).trans_le (dissection_pairBad_probability_le_rootExists μ hn h c δ η hroot)
  have hmiss (p : Fin (n + 1) × Fin (n + 1)) :
      P.toOuterMeasure {x | ∀ i, x.2 i ≠ p} ≤
        (1 - ((((n + 1 : ℕ) : ℝ≥0∞)) ^ 2)⁻¹) ^ (n + 1) ^ 3 :=
    (rerootedPairSample_miss μ hn h p).le
  have hb : Q.toOuterMeasure B ≤
      (((n + 1) ^ 3 : ℕ) : ℝ≥0∞) * η +
        (((n + 1 : ℕ) : ℝ≥0∞)) ^ 2 *
          (1 - ((((n + 1 : ℕ) : ℝ≥0∞)) ^ 2)⁻¹) ^ (n + 1) ^ 3 := by
    have hp := sampled_event_bound P (rerootedPairDistanceBad hn c δ) η _ hbad hmiss
    have hmap : (P.map Prod.fst).toOuterMeasure B = Q.toOuterMeasure B := by
      rw [map_fst_rerootedPairSampleLaw μ hn h]
    rw [PMF.toOuterMeasure_map_apply] at hmap
    change P.toOuterMeasure {x | ∃ p, rerootedPairDistanceBad hn c δ x.1 p} = _ at hmap
    rw [hmap, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← pow_two] at hp
    exact hp
  have hB : B = {D | ∃ u v : Fin (n + 1),
      δ ≤ |((((ClockwiseDissection.graph hn D).dist u v : ℕ) : ℝ) -
          c * ((PlaneTree.graphDist ((clockwiseVertexEquivPlantedDualLeaf hn D) u).1.1
            ((clockwiseVertexEquivPlantedDualLeaf hn D) v).1.1 : ℕ) : ℝ))|} := by
    ext D
    constructor
    · rintro ⟨⟨u, v⟩, huv⟩
      exact ⟨u, v, huv⟩
    · rintro ⟨u, v, huv⟩
      exact ⟨(u,v), huv⟩
  dsimp only
  rw [← hB]
  push_cast at hb ⊢
  refine ⟨hb, hb.trans ?_⟩
  gcongr
  simpa only [Nat.cast_add, Nat.cast_one] using coverage_pow_le_exp n

end BGW.Combinatorics.Dissection
