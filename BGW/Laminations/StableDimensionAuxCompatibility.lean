/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Basic
import BGW.Laminations.ChordCrossing
import all BGW.Laminations.StableDimensionAuxCover
import BGW.Laminations.StableDimensionAuxFaces

/-!
# Compatibility of chords contained in a coded disk set

A chord contained in a closed coded set of empty interior is compatible with every coded chord.
-/

open Set Topology
open scoped ENNReal

namespace BGW.Laminations.StableLaminationDimension

private theorem signed_eq_abs_of_mul_nonneg {x y : ℝ} (hx : x ≠ 0) (h : 0 ≤ x * y) :
    (if 0 ≤ x then 1 else -1) * y = |y| := by
  by_cases hp : 0 ≤ x
  · have hpos : 0 < x := lt_of_le_of_ne hp hx.symm
    have hy : 0 ≤ y := nonneg_of_mul_nonneg_right h hpos
    simp [hp, abs_of_nonneg hy]
  · have hneg : x < 0 := lt_of_not_ge hp
    have hy : y ≤ 0 := by
      by_contra! hy
      exact (mul_neg_of_neg_of_pos hneg hy).not_ge h
    simp [hp, abs_of_nonpos hy]

private theorem compatible_of_contained_chord_of_diagonal {K : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t : unitInterval, (t, t) ∈ K) (hK : IsClosed K) (hnc : NonCrossingFamily K)
    (hempty : interior (codedSet K) = ∅)
    (p : unitInterval × unitInterval) (hp : chord p.1 p.2 ⊆ codedSet K) :
    ∀ q ∈ K, NonCrossingPair p q := by
  intro q hq
  by_cases hpne : boundaryPoint p.1 = boundaryPoint p.2
  · exact BrownianAux.nonCrossingPair_of_boundaryPoint_eq hpne _
  by_cases hqne : boundaryPoint q.1 = boundaryPoint q.2
  · exact (BrownianAux.nonCrossingPair_of_boundaryPoint_eq hqne _).symm
  by_contra hcross
  obtain ⟨z, hzp, hzq⟩ := Set.not_disjoint_iff.mp (fun h => hcross (Or.inr h))
  let B := Metric.sphere (0 : ℂ) 1
  let F (x : ℂ) := |chordSide p x| + |chordSide q x|
  have hF : Continuous F := (continuous_chordSide p).abs.add (continuous_chordSide q).abs
  have hB : B.Nonempty := ⟨1, by simp [B]⟩
  obtain ⟨x, hxB, hx⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hB hF.continuousOn
  have hpos : 0 < F x := by
    by_contra! hx0
    have hxp : chordSide p x = 0 := abs_eq_zero.mp
      (le_antisymm (by dsimp [F] at hx0; linarith [abs_nonneg (chordSide q x)]) (abs_nonneg _))
    have hxq : chordSide q x = 0 := abs_eq_zero.mp
      (le_antisymm (by dsimp [F] at hx0; linarith [abs_nonneg (chordSide p x)]) (abs_nonneg _))
    let w : ClosedDisk := ⟨x, Metric.sphere_subset_closedBall hxB⟩
    have hwp := (chordSide_eq_zero_iff hpne w).mp hxp
    have hnorm : ‖x‖ = 1 := by simpa [B, Metric.mem_sphere, dist_zero_right] using hxB
    have he := BrownianAux.endpoint_mem_segment_of_norm_one
      (BrownianAux.norm_boundaryPoint p.1) (BrownianAux.norm_boundaryPoint p.2) hnorm hwp
    apply hcross ((nonCrossingPair_iff_chordSide hqne).2 ?_)
    rcases he with he | he
    · rw [← he, hxq, zero_mul]
    · rw [← he, hxq, mul_zero]
  let V : Set ClosedDisk := {w | F w < F x}
  have hV : IsOpen V := isOpen_lt (hF.comp continuous_subtype_val) continuous_const
  have hzV : z ∈ V := by
    dsimp [V, F]
    rw [(chordSide_eq_zero_iff hpne _).2 (openSegment_subset_segment ℝ _ _ hzp),
      (chordSide_eq_zero_iff hqne _).2 (openSegment_subset_segment ℝ _ _ hzq)]
    simpa using hpos
  obtain ⟨w, hw, hwV⟩ :=
    (interior_eq_empty_iff_dense_compl.mp hempty).exists_mem_open hV ⟨z, hzV⟩
  have hqsub : chord q.1 q.2 ⊆ codedSet K :=
    fun _ hz => Or.inr (mem_iUnion₂.mpr ⟨q, hq, hz⟩)
  have hpw : chordSide p w ≠ 0 := fun he => hw (hp ((chordSide_eq_zero_iff hpne _).mp he))
  have hqw : chordSide q w ≠ 0 := fun he => hw (hqsub ((chordSide_eq_zero_iff hqne _).mp he))
  let σ : ℝ := if 0 ≤ chordSide p w then 1 else -1
  let τ : ℝ := if 0 ≤ chordSide q w then 1 else -1
  let G (y : ℂ) := σ * chordSide p y + τ * chordSide q y
  let S : Set ℂ := {y | F x ≤ G y}
  have hG : Continuous G :=
    (continuous_const.mul (continuous_chordSide p)).add
      (continuous_const.mul (continuous_chordSide q))
  have hS : Convex ℝ S := by
    apply convex_iff_segment_subset.mpr
    intro y hy v hv a ha
    rw [segment_eq_image_lineMap] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    change F x ≤ G y at hy
    change F x ≤ G v at hv
    have h : G (AffineMap.lineMap y v t) = (1 - t) * G y + t * G v := by
      dsimp [G]
      rw [chordSide_lineMap, chordSide_lineMap]
      ring
    change F x ≤ G (AffineMap.lineMap y v t)
    rw [h]
    nlinarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hv ht.1]
  let U := closure (connectedComponentIn (codedSet K)ᶜ w)
  let C := (Subtype.val : ClosedDisk → ℂ) '' U
  have hGF (v : ClosedDisk) (hv : v ∈ U) : G v = F v := by
    dsimp only [G, F, σ, τ]
    rw [signed_eq_abs_of_mul_nonneg hpw
        (mul_chordSide_nonneg_of_mem_closure_component hw hv hp hpne),
      signed_eq_abs_of_mul_nonneg hqw
        (mul_chordSide_nonneg_of_mem_closure_component hw hv hqsub hqne)]
  have hCS : C ∩ B ⊆ S := by
    rintro y ⟨⟨v, hv, rfl⟩, hy⟩
    change F x ≤ G v
    rw [hGF v hv]
    exact (isMinOn_iff.mp hx) _ hy
  have hwC : (w : ℂ) ∈ C := ⟨w, subset_closure (mem_connectedComponentIn hw), rfl⟩
  have hCc : C ⊆ S := by
    have hHull : closure (convexHull ℝ (C ∩ B)) = C :=
      geomComponent_closure_eq_convexHull hdiag (isCompact_codedSet_of_isClosed hK).isClosed hnc hw
    exact hHull.symm.le.trans
      (closure_minimal (convexHull_min hCS hS) (isClosed_le continuous_const hG))
  have hle : F x ≤ G w := hCc hwC
  rw [hGF w (subset_closure (mem_connectedComponentIn hw))] at hle
  exact (show F w < F x from hwV).not_ge hle

/-- A whole chord contained in a closed coded set of empty interior is compatible with each
coded chord. Near a crossing, a complementary component cannot reach its circle points while
staying in both chord half-planes. Adding the circle allows the argument for any closed relation. -/
private theorem compatible_of_contained_chord {K : Set (unitInterval × unitInterval)}
    (hK : IsClosed K) (hnc : NonCrossingFamily K) (hempty : interior (codedSet K) = ∅)
    (p : unitInterval × unitInterval) (hp : chord p.1 p.2 ⊆ codedSet K) :
    ∀ q ∈ K, NonCrossingPair p q := by
  let R := K ∪ diagonal unitInterval
  have hdiag (t : unitInterval) : (t, t) ∈ R := Or.inr rfl
  have hR : IsClosed R := hK.union isClosed_diagonal
  have hNC : NonCrossingFamily R := by
    intro s hs t ht
    rcases hs with hs | hs
    · rcases ht with ht | ht
      · exact hnc s hs t ht
      · exact (BrownianAux.nonCrossingPair_of_boundaryPoint_eq
          (congrArg boundaryPoint (show t.1 = t.2 from ht)) s).symm
    · exact BrownianAux.nonCrossingPair_of_boundaryPoint_eq
        (congrArg boundaryPoint (show s.1 = s.2 from hs)) t
  have heq : codedSet R = codedSet K ∪ range boundaryPoint := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs, hz⟩ := (mem_codedSet_iff hdiag).mp hz
      rcases hs with hs | hs
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨s, hs, hz⟩))
      · right
        change (z : ℂ) ∈ segment ℝ (boundaryPoint s.1 : ℂ) (boundaryPoint s.2 : ℂ) at hz
        rw [← show s.1 = s.2 from hs, segment_same, mem_singleton_iff] at hz
        exact ⟨s.1, Subtype.ext hz.symm⟩
    · rintro (hz | hz)
      · rcases hz with hz | hz
        · exact Or.inl hz
        · obtain ⟨s, hs, hz⟩ := mem_iUnion₂.mp hz
          exact (mem_codedSet_iff hdiag).mpr ⟨s, Or.inl hs, hz⟩
      · obtain ⟨s, rfl⟩ := hz
        exact (mem_codedSet_iff hdiag).mpr ⟨(s, s), hdiag s, left_mem_segment ℝ _ _⟩
  have hcircle : interior (range boundaryPoint) = ∅ := by
    apply interior_eq_empty_of_dimH_lt_two
    rw [← image_univ, dimH_boundaryPoint_image, ← isometry_subtype_coe.dimH_image]
    exact (dimH_mono (subset_univ _)).trans_lt (by rw [Real.dimH_univ]; norm_num)
  have hemptyR : interior (codedSet R) = ∅ := by
    rw [heq, interior_union_isClosed_of_interior_empty
      (isCompact_codedSet_of_isClosed hK).isClosed hcircle, hempty]
  intro q hq
  apply compatible_of_contained_chord_of_diagonal hdiag hR hNC hemptyR p ?_ q (Or.inl hq)
  rw [heq]
  exact hp.trans subset_union_left

end BGW.Laminations.StableLaminationDimension
