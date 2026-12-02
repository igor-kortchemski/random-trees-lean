/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.ChordCrossing
public import Mathlib.Topology.MetricSpace.CoveringExponent
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import all BGW.Laminations.StableDimensionAuxCompatibility
import all BGW.Laminations.StableDimensionAuxCover
import BGW.Laminations.StableDimensionAuxFaces
import Mathlib.Data.Rat.Encodable

/-!
# Rational endpoint arcs and lamination dimensions

Separated rational arc pairs reduce the two lamination dimensions to endpoint covering estimates.
The covering-exponent bound on Hausdorff dimension is a hypothesis (`CoveringDimensionBound`),
which the importer supplies, so this module needs no generic dimension import.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal Topology

namespace BGW.Laminations.StableLaminationDimension

/-- A positive rational strictly below one. -/
abbrev InteriorRat := {q : ℚ // 0 < q ∧ q < 1}

/-- The unit-interval point associated with an interior rational. -/
noncomputable def ratTime (q : InteriorRat) : unitInterval :=
  ⟨(q.1 : ℝ), by exact_mod_cast q.2.1.le, by exact_mod_cast q.2.2.le⟩

private theorem exists_ratTime_between {u v : unitInterval} (huv : u < v) :
    ∃ q : InteriorRat, u < ratTime q ∧ ratTime q < v := by
  obtain ⟨q, huq, hqv⟩ := exists_rat_btwn (show (u : ℝ) < v from huv)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast u.2.1.trans_lt huq
  have hq1 : q < 1 := by exact_mod_cast hqv.trans_le v.2.2
  let q' : InteriorRat := ⟨q, by
    constructor
    · exact_mod_cast hq0
    · exact_mod_cast hq1⟩
  exact ⟨q', huq, hqv⟩

/-- Two ordered closed rational endpoint arcs, with the second arc after the first.
Each arc is empty when its endpoints are reversed. -/
abbrev ArcPair := {r : InteriorRat × InteriorRat × InteriorRat × InteriorRat //
  (r.2.1.1 : ℚ) < r.2.2.1.1}

/-- Chords of `K` joining the two arcs selected by `i`. -/
def arcPairChords (K : Set (unitInterval × unitInterval)) (i : ArcPair) :
    Set (unitInterval × unitInterval) :=
  K ∩ (Icc (ratTime i.1.1) (ratTime i.1.2.1) ×ˢ
    Icc (ratTime i.1.2.2.1) (ratTime i.1.2.2.2))

/-- Every ordered chord with interior endpoints is captured by a rational arc pair. -/
theorem exists_arcPairChords {K : Set (unitInterval × unitInterval)}
    {u v : unitInterval} (hu : 0 < u) (hv : v < 1) (huv : u < v) (hp : (u, v) ∈ K) :
    ∃ i : ArcPair, (u, v) ∈ arcPairChords K i := by
  obtain ⟨a, _, hau⟩ := exists_ratTime_between hu
  obtain ⟨b, hub, hbv⟩ := exists_ratTime_between huv
  obtain ⟨c, hbc, hcv⟩ := exists_ratTime_between hbv
  obtain ⟨e, hve, _⟩ := exists_ratTime_between hv
  have hbc' : (b.1 : ℚ) < c.1 := by exact_mod_cast (show (b.1 : ℝ) < c.1 from hbc)
  exact ⟨⟨(a, b, c, e), hbc'⟩, hp, ⟨hau.le, hub.le⟩, ⟨hcv.le, hve.le⟩⟩

/-- Times occurring as endpoints of nondegenerate chords contained in `R`. -/
def endpointTimesOn (R : Set ClosedDisk) : Set unitInterval :=
  {u | ∃ v : unitInterval, boundaryPoint u ≠ boundaryPoint v ∧ chord u v ⊆ R}

/-- Finite covering coefficients at every real exponent strictly above `α`. -/
def CoverAbove (α : ℝ) (A : Set ℝ) : Prop :=
  ∀ d : ℝ, α < d → ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent A c d

/-- The covering-exponent bound on Hausdorff dimension in `ℝ`: a finite covering coefficient at a
nonnegative exponent bounds the dimension by that exponent. The importer supplies it from
`BGW.Geometry.Dimension.dimH_le_of_hasCoveringExponent`. -/
abbrev CoveringDimensionBound : Prop :=
  ∀ ⦃A : Set ℝ⦄ ⦃c : ℝ≥0∞⦄ ⦃d : ℝ⦄, Metric.HasCoveringExponent A c d → c ≠ ∞ →
    0 ≤ d → dimH A ≤ ENNReal.ofReal d

/-- Restriction preserves the covering estimates above an exponent. -/
theorem coverAbove_subset {α : ℝ} (hα : 0 ≤ α) {A B : Set ℝ}
    (hA : CoverAbove α A) (hBA : B ⊆ A) : CoverAbove α B := by
  intro d hd
  obtain ⟨C, hC, h⟩ := hA d hd
  refine ⟨2 ^ d * C, by finiteness, h.subset hBA (by linarith)⟩

private theorem dimH_le_of_coverAbove (hbound : CoveringDimensionBound) {α : ℝ} (hα : 0 ≤ α)
    {A : Set ℝ} (hA : CoverAbove α A) : dimH A ≤ ENNReal.ofReal α := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hd : α < α + (ε : ℝ) := lt_add_of_pos_right _ hε
  obtain ⟨C, hC, hcover⟩ := hA _ hd
  have h := hbound hcover hC (hα.trans hd.le)
  rw [ENNReal.ofReal_add hα ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h
  exact h

/-- The common deterministic reduction of both lamination dimensions to arc estimates. -/
private theorem dimensions_of_countable_chords (hbound : CoveringDimensionBound)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {K : Set (unitInterval × unitInterval)}
    (hdiag : ∀ t, (t, t) ∈ K) (hclosed : IsClosed K) (hNC : NonCrossingFamily K)
    (hmemArc : ∀ p ∈ K, p.1 < p.2 → boundaryPoint p.1 ≠ boundaryPoint p.2 →
      ∃ i, p ∈ arcPairChords K i)
    (hcover : ∀ p ∈ K, boundaryPoint p.1 ≠ boundaryPoint p.2 →
      ∃ i, ∃ q ∈ arcPairChords K i, chord p.1 p.2 = chord q.1 q.2)
    (hP : ∀ i, CoverAbove α ((fun p : unitInterval × unitInterval => (p.1 : ℝ)) ''
      arcPairChords K i))
    (hQ : ∀ i, CoverAbove α ((fun p : unitInterval × unitInterval => (p.2 : ℝ)) ''
      arcPairChords K i))
    {R₀ : Set unitInterval} (hR₀ : dimH R₀ = ENNReal.ofReal α)
    (hchords : ∀ u ∈ R₀, ∃ v, u < v ∧ boundaryPoint u ≠ boundaryPoint v ∧
      (u, v) ∈ K) :
    dimH (boundaryPoint '' endpointTimesOn (codedSet K)) = ENNReal.ofReal α ∧
      dimH (codedSet K) = ENNReal.ofReal (α + 1) := by
  let R := codedSet K
  let P (i : ArcPair) := Prod.fst '' arcPairChords K i
  let Q (i : ArcPair) := Prod.snd '' arcPairChords K i
  let I (i : ArcPair) := ⋃ p ∈ arcPairChords K i, chord p.1 p.2
  let W := endpointTimesOn R
  have hsep (i : ArcPair) : ratTime i.1.2.1 < ratTime i.1.2.2.1 := by
    change (i.1.2.1.1 : ℝ) < i.1.2.2.1.1
    exact_mod_cast i.2
  have hleft (i : ArcPair) : 0 < ratTime i.1.1 := by
    change (0 : ℝ) < i.1.1.1
    exact_mod_cast i.1.1.2.1
  have hright (i : ArcPair) : ratTime i.1.2.2.2 < 1 := by
    change (i.1.2.2.2.1 : ℝ) < 1
    exact_mod_cast i.1.2.2.2.2.2
  let : Countable ArcPair := inferInstanceAs (Countable
    {r : InteriorRat × InteriorRat × InteriorRat × InteriorRat //
      (r.2.1.1 : ℚ) < r.2.2.1.1})
  have hPimage (i : ArcPair) :
      (Subtype.val : unitInterval → ℝ) '' P i =
        (fun p : unitInterval × unitInterval => (p.1 : ℝ)) '' arcPairChords K i :=
    image_image _ _ _
  have hQimage (i : ArcPair) :
      (Subtype.val : unitInterval → ℝ) '' Q i =
        (fun p : unitInterval × unitInterval => (p.2 : ℝ)) '' arcPairChords K i :=
    image_image _ _ _
  have hP' (i : ArcPair) : CoverAbove α ((Subtype.val : unitInterval → ℝ) '' P i) := by
    simpa only [hPimage] using hP i
  have hQ' (i : ArcPair) : CoverAbove α ((Subtype.val : unitInterval → ℝ) '' Q i) := by
    simpa only [hQimage] using hQ i
  have hUpper : dimH R ≤ ENNReal.ofReal (α + 1) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    let d : ℝ≥0 := ⟨α + (ε : ℝ), by positivity⟩
    have hd : α < d := lt_add_of_pos_right _ hε
    have h : dimH R ≤ (↑(d + 1) : ℝ≥0∞) := by
      apply StableLaminationDimension.dimH_codedSet_le_of_countable_chordCover (arcPairChords K) hcover
      intro i
      obtain ⟨C, hC, hcovP⟩ := hP i _ hd
      obtain ⟨D, hD, hcovQ⟩ := hQ i _ hd
      apply StableLaminationDimension.dimH_separatedChordUnion_upper (K := arcPairChords K i)
        (hleft i) (hsep i) (hright i)
        inter_subset_right (fun _ hp _ hq => hNC _ hp.1 _ hq.1) hC hD hcovP hcovQ
    have hd' : (↑(d + 1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (α + 1) + ε := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_add, NNReal.coe_one]
      rw [show (d : ℝ) + 1 = α + 1 + (ε : ℝ) by change α + (ε : ℝ) + 1 = _; ring]
      rw [ENNReal.ofReal_add (by positivity) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact h.trans_eq hd'
  have hEmpty : interior R = ∅ := StableLaminationDimension.interior_eq_empty_of_dimH_lt_two
    (hUpper.trans_lt (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)))
  have hW : boundaryPoint '' W ⊆ ⋃ i, boundaryPoint '' (P i ∪ Q i) := by
    rintro z ⟨u, ⟨v, huv, hsub⟩, rfl⟩
    have hCompat := StableLaminationDimension.compatible_of_contained_chord hclosed hNC hEmpty (u, v) hsub
    obtain ⟨w, hw⟩ := StableLaminationDimension.exists_mem_openChord u v
    have hwR := hsub (openSegment_subset_segment ℝ _ _ hw)
    obtain ⟨q, hq, he⟩ := StableLaminationDimension.compatibleChord_eq_of_mem hdiag (p := (u, v))
      huv hCompat hw hwR
    have hu' : boundaryPoint u ∈ chord u v := left_mem_segment ℝ _ _
    have hv' : boundaryPoint v ∈ chord u v := right_mem_segment ℝ _ _
    change chord u v = chord q.1 q.2 at he
    have hne : boundaryPoint q.1 ≠ boundaryPoint q.2 := by
      intro h
      have h₁ := StableLaminationDimension.boundary_endpoints_of_mem_chord (he ▸ hu')
      have h₂ := StableLaminationDimension.boundary_endpoints_of_mem_chord (he ▸ hv')
      rw [h] at h₁ h₂
      exact huv ((h₁.elim id id).trans (h₂.elim id id).symm)
    obtain ⟨i, r, hr, he'⟩ := hcover q hq hne
    have hu : boundaryPoint u ∈ chord r.1 r.2 := (he.trans he') ▸ hu'
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rcases StableLaminationDimension.boundary_endpoints_of_mem_chord hu with he | he
    · exact ⟨r.1, Or.inl ⟨r, hr, rfl⟩, he.symm⟩
    · exact ⟨r.2, Or.inr ⟨r, hr, rfl⟩, he.symm⟩
  have hWUpper : dimH (boundaryPoint '' W) ≤ ENNReal.ofReal α := by
    apply (dimH_mono hW).trans
    rw [dimH_iUnion]
    refine iSup_le fun i => ?_
    rw [StableLaminationDimension.dimH_boundaryPoint_image, dimH_union]
    exact max_le
      (isometry_subtype_coe.dimH_image (P i) ▸ dimH_le_of_coverAbove hbound hα.le (hP' i))
      (isometry_subtype_coe.dimH_image (Q i) ▸ dimH_le_of_coverAbove hbound hα.le (hQ' i))
  have hWLower : ENNReal.ofReal α ≤ dimH (boundaryPoint '' W) := by
    rw [StableLaminationDimension.dimH_boundaryPoint_image, ← hR₀]
    apply dimH_mono
    intro u hu
    obtain ⟨v, _, hne, hp⟩ := hchords u hu
    exact ⟨v, hne, fun z hz => (StableLaminationDimension.mem_codedSet_iff hdiag).mpr ⟨(u, v), hp, hz⟩⟩
  have hPbig : ENNReal.ofReal α ≤ ⨆ i, dimH (P i) := by
    rw [← hR₀, ← dimH_iUnion]
    apply dimH_mono
    intro u hu
    obtain ⟨v, huv, hne, hp⟩ := hchords u hu
    obtain ⟨i, hi⟩ := hmemArc (u, v) hp huv hne
    exact mem_iUnion.mpr ⟨i, (u, v), hi, rfl⟩
  have hLower (i : ArcPair) (hp : 0 < dimH (P i)) : dimH (P i) + 1 ≤ dimH R := by
    have hpEq : dimH ((fun p : unitInterval × unitInterval => (p.1 : ℝ)) ''
        arcPairChords K i) = dimH (P i) := by
      rw [← hPimage i, isometry_subtype_coe.dimH_image]
    have hd := StableLaminationDimension.dimH_separatedChordUnion_lower (K := arcPairChords K i)
      (hleft i) (hsep i) (hright i)
      inter_subset_right (fun _ hp _ hq => hNC _ hp.1 _ hq.1) (hpEq.symm ▸ hp)
    have hsub : I i ⊆ R := by
      intro z hz
      obtain ⟨p, hp, hz'⟩ := mem_iUnion₂.mp hz
      exact (StableLaminationDimension.mem_codedSet_iff hdiag).mpr ⟨p, hp.1, hz'⟩
    rw [hpEq] at hd
    exact hd.trans (dimH_mono hsub)
  have hR1 : 1 ≤ dimH R := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < dimH (P i) := by
      by_contra! h
      exact (show 0 < ENNReal.ofReal α by
        exact ENNReal.ofReal_pos.mpr hα).not_ge (hPbig.trans (iSup_le h))
    exact le_trans (by simp) (hLower i hi)
  have hRL : ENNReal.ofReal α ≤ dimH R - 1 := hPbig.trans (iSup_le fun i => by
    by_cases h : 0 < dimH (P i)
    · exact ENNReal.le_sub_of_add_le_right (by simp) (hLower i h)
    · rw [nonpos_iff_eq_zero.mp (le_of_not_gt h)]
      exact bot_le)
  have hRLower : ENNReal.ofReal (α + 1) ≤ dimH R := by
    have h : ENNReal.ofReal α + 1 ≤ dimH R := calc
      _ ≤ (dimH R - 1) + 1 := by gcongr
      _ = _ := tsub_add_cancel_of_le hR1
    rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hα.le (by norm_num)] at h
  exact ⟨le_antisymm hWUpper hWLower, le_antisymm hUpper hRLower⟩

end BGW.Laminations.StableLaminationDimension
