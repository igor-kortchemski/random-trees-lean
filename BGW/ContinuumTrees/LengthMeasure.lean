/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.ReducedTree
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

import Mathlib.Topology.Connected.PathConnected

/-!
# Length measure on real trees

One-dimensional Hausdorff measure restricted to the skeleton gives a length measure. Closed and
open metric segments have length equal to the distance between their endpoints. Following
[CurienDuquesneKortchemskiManolescu2015], the finite span is the union of pairwise segments,
and each new sample attaches at its nearest point in the span of the preceding samples.
Finite spans use `Fin n` sampled-distance stick coordinates, including zero coordinates from
repeated samples.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory

namespace BGW.ContinuumTrees.RealTree

open BGW.MetricMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem hausdorffMeasure_segment_of_isSegment (h4 : FourPoint X) {x y : X}
    (hxy : ∃ γ : ℝ → X, IsSegment x y γ) :
    μH[1] (segment x y) = ENNReal.ofReal (dist x y) := by
  obtain ⟨γ, hγ⟩ := hxy
  let f : ↥(Icc (0 : ℝ) (dist x y)) → X := fun a ↦ γ a.val
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro a b
    simpa only [f, Subtype.dist_eq, Real.dist_eq] using
      hγ.2.2 a.val a.property b.val b.property
  have himage : f '' univ = segment x y := by
    rw [segment_eq_image h4 hγ]
    ext z
    constructor
    · rintro ⟨a, -, rfl⟩
      exact ⟨a.val, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, mem_univ _, rfl⟩
  calc
    μH[1] (segment x y) = μH[1] (f '' univ) := by rw [himage]
    _ = μH[1] (univ : Set ↥(Icc (0 : ℝ) (dist x y))) :=
      hf.hausdorffMeasure_image (Or.inl zero_le_one) univ
    _ = μH[1] (((↑) : ↥(Icc (0 : ℝ) (dist x y)) → ℝ) '' univ) :=
      (isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) univ).symm
    _ = μH[1] (Icc (0 : ℝ) (dist x y)) := by rw [Subtype.coe_image_univ]
    _ = volume (Icc (0 : ℝ) (dist x y)) := by rw [hausdorffMeasure_real]
    _ = ENNReal.ofReal (dist x y) := by
      simpa only [sub_zero] using
        (Real.volume_Icc (a := (0 : ℝ)) (b := dist x y))

private theorem hausdorffMeasure_pair (x y : X) : μH[1] ({x, y} : Set X) = 0 := by
  let _ : NullSingletonClass (μH[1] : Measure X) :=
    MeasureTheory.Measure.nullSingletonClass_hausdorff X zero_lt_one
  rw [show ({x, y} : Set X) = {x} ∪ {y} by ext z; simp [or_comm]]
  exact measure_union_null (measure_singleton x) (measure_singleton y)

private theorem hausdorffMeasure_openSegment_of_isSegment (h4 : FourPoint X) {x y : X}
    (hxy : ∃ γ : ℝ → X, IsSegment x y γ) :
    μH[1] (openSegment x y) = ENNReal.ofReal (dist x y) := by
  rw [openSegment, measure_sdiff_null (hausdorffMeasure_pair x y)]
  exact hausdorffMeasure_segment_of_isSegment h4 hxy

/-- The skeletal length of a closed metric segment in a real tree is the distance between its
endpoints. Endpoints have zero one-dimensional Hausdorff measure, so restriction to the
skeleton does not change the length. Only a geodesic between `x` and `y` is assumed; for
`x = y` the segment is a singleton and both sides are `0`. -/
theorem lengthMeasure_segment (h4 : FourPoint X) {x y : X}
    (hxy : ∃ γ : ℝ → X, IsSegment x y γ) :
    lengthMeasure X (segment x y) = ENNReal.ofReal (dist x y) := by
  rw [lengthMeasure_apply (measurableSet_segment x y)]
  have hsub : openSegment x y ⊆ segment x y ∩ skeleton X := by
    intro z hz
    have hz' := hz
    rw [mem_openSegment_iff] at hz'
    exact ⟨hz'.1, mem_skeleton_iff_exists_mem_openSegment.mpr ⟨x, y, hz⟩⟩
  have hdiff : (segment x y ∩ skeleton X) \ openSegment x y ⊆ {x, y} := by
    intro z hz
    by_contra h
    exact hz.2 ⟨hz.1.1, h⟩
  have hnull : μH[1] ((segment x y ∩ skeleton X) \ openSegment x y) = 0 :=
    measure_mono_null hdiff (hausdorffMeasure_pair x y)
  exact (measure_eq_measure_of_null_sdiff hsub hnull).symm.trans
    (hausdorffMeasure_openSegment_of_isSegment h4 hxy)

/-- The skeletal length of an open metric segment is also the endpoint distance. In particular,
the open segment is a finite-length piece of the countable dense-endpoint skeleton cover. For
`x = y` the open segment is empty and both sides are `0`. Only a geodesic between `x` and `y` is
assumed. -/
theorem lengthMeasure_openSegment (h4 : FourPoint X) {x y : X}
    (hxy : ∃ γ : ℝ → X, IsSegment x y γ) :
    lengthMeasure X (openSegment x y) = ENNReal.ofReal (dist x y) := by
  rw [lengthMeasure_apply (measurableSet_openSegment x y)]
  have hsub : openSegment x y ⊆ skeleton X := by
    intro z hz
    exact mem_skeleton_iff_exists_mem_openSegment.mpr ⟨x, y, hz⟩
  rw [inter_eq_left.mpr hsub]
  exact hausdorffMeasure_openSegment_of_isSegment h4 hxy


private theorem lengthMeasure_singleton (z : X) : lengthMeasure X ({z} : Set X) = 0 := by
  rw [lengthMeasure_apply (measurableSet_singleton z)]
  apply measure_mono_null inter_subset_left
  simpa using hausdorffMeasure_pair z z

omit [MeasurableSpace X] [BorelSpace X] in
private theorem joinedIn_of_segment_subset (h4 : FourPoint X) {F : Set X} {a b : X}
    (hsub : segment a b ⊆ F) {γ : ℝ → X} (hγ : IsSegment a b γ) : JoinedIn F a b := by
  apply JoinedIn.ofLine (f := fun t ↦ γ (dist a b * t))
  · apply hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
    intro t ht
    exact ⟨mul_nonneg dist_nonneg ht.1, mul_le_of_le_one_right dist_nonneg ht.2⟩
  · simpa using hγ.1
  · simpa using hγ.2.1
  · rintro _ ⟨t, ht, rfl⟩
    apply hsub
    rw [segment_eq_image h4 hγ]
    exact ⟨dist a b * t, ⟨mul_nonneg dist_nonneg ht.1,
      mul_le_of_le_one_right dist_nonneg ht.2⟩, rfl⟩

/-- The empty finite sample spans the empty set, hence has zero skeletal length. -/
@[simp] theorem lengthMeasure_span_fin_zero (x : Fin 0 → X) : lengthMeasure X (span x) = 0 := by
  rw [span_fin_zero, measure_empty]

/-- Skeletal length is σ-finite on every separable real tree. The proof uses the cover of the
skeleton by open segments with endpoints in a countable dense set and the finite-length formula
for open segments. The countable cover of the whole space also includes the measurable complement
of the skeleton, which is `lengthMeasure`-null. -/
theorem sigmaFinite_lengthMeasure [TopologicalSpace.SeparableSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) : SigmaFinite (lengthMeasure X) := by
  obtain ⟨D, hDcount, hD⟩ := TopologicalSpace.exists_countable_dense X
  let T : Set (Set X) := (fun p : X × X ↦ openSegment p.1 p.2) '' (D ×ˢ D)
  apply Measure.sigmaFinite_of_countable (S := insert (skeleton X)ᶜ T)
  · exact ((hDcount.prod hDcount).image _).insert _
  · intro s hs
    rw [mem_insert_iff] at hs
    rcases hs with rfl | hs
    · rw [lengthMeasure_apply (measurableSet_skeleton h4).compl]
      simp
    · obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hs
      rw [lengthMeasure_openSegment h4 (hseg a b)]
      exact ENNReal.ofReal_lt_top
  · apply eq_univ_iff_forall.mpr
    intro z
    by_cases hz : z ∈ skeleton X
    · rw [skeleton_eq_iUnion_openSegment h4 hD] at hz
      simp only [mem_iUnion] at hz
      obtain ⟨a, ha, b, hb, hz⟩ := hz
      apply mem_sUnion_of_mem hz
      exact mem_insert_iff.mpr (Or.inr ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
    · exact mem_sUnion_of_mem hz (mem_insert _ _)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem span_eq_union_segment_spanProjection {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 2) → X) :
    span x = span (Fin.init x) ∪
      segment (spanProjection h4 hseg (Fin.init x) (x (Fin.last (n + 1))))
        (x (Fin.last (n + 1))) := by
  let z := x (Fin.last (n + 1))
  let S := span (Fin.init x)
  let p := spanProjection h4 hseg (Fin.init x) z
  have hpref : prefixSample x (Fin.last n) = Fin.init x := by
    ext i
    rfl
  have hp : p ∈ S := spanProjection_mem h4 hseg (Fin.init x) z
  have hSx : S ⊆ span x := by
    intro q hq
    apply span_prefix_subset_span x (Fin.last n)
    rwa [hpref]
  have hpX : p ∈ span x := hSx hp
  have hzX : z ∈ span x := sample_mem_span x (Fin.last (n + 1))
  have hnew {q : X} (hq : q ∈ S) : segment q z ⊆ S ∪ segment p z := by
    obtain ⟨γ, hγ⟩ := hseg q z
    obtain ⟨γqp, hγqp⟩ := hseg q p
    obtain ⟨γpz, hγpz⟩ := hseg p z
    have hqp : JoinedIn (S ∪ segment p z) q p :=
      joinedIn_of_segment_subset h4
        (fun _ hr ↦ Or.inl (segment_subset_span h4 hseg (Fin.init x) hq hp hr)) hγqp
    have hpz : JoinedIn (S ∪ segment p z) p z :=
      joinedIn_of_segment_subset h4 (fun _ hr ↦ Or.inr hr) hγpz
    intro w hw
    rw [segment_eq_image h4 hγ] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    obtain ⟨u, hu, heq⟩ := mem_image_of_isSegment h4 hγ
      (hqp.trans hpz).somePath.continuous_extend.continuousOn
      (hqp.trans hpz).somePath.extend_zero (hqp.trans hpz).somePath.extend_one ha
    rw [← heq, (hqp.trans hpz).somePath.extend_extends' ⟨u, hu⟩]
    exact (hqp.trans hpz).somePath_mem ⟨u, hu⟩
  apply Subset.antisymm
  · intro w hw
    simp only [span, mem_iUnion] at hw
    obtain ⟨i, j, hw⟩ := hw
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · exact Or.inl (segment_subset_span h4 hseg (Fin.init x)
          (sample_mem_span _ _) (sample_mem_span _ _) hw)
      · exact hnew (sample_mem_span _ _) hw
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · rw [segment_comm] at hw
        exact hnew (sample_mem_span _ _) hw
      · have hwz : w = z := by
          change dist z w + dist w z = dist z z at hw
          rw [dist_self] at hw
          have h₁ := dist_nonneg (x := z) (y := w)
          have h₂ := dist_nonneg (x := w) (y := z)
          exact dist_eq_zero.mp (by linarith)
        subst w
        exact Or.inr (right_mem_segment p z)
  · rintro w (hw | hw)
    · exact hSx hw
    · exact segment_subset_span h4 hseg x hpX hzX hw

/-- The skeletal length of a nonempty finite span is the sum of all its sampled-distance stick
coordinates, including zero sticks contributed by repeated samples or by points already in the
prefix span. The sum has `n` terms, indexed by `Fin n`, one for each non-initial sample; it is
empty when `n = 0`, where the span is a single point of length zero. The summands are
nonnegative by the upstream stick-nonnegativity lemma, so `ofReal` truncates nothing. -/
theorem lengthMeasure_span {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) :
    lengthMeasure X (span x) =
      ∑ i : Fin n, ENNReal.ofReal (stickCoordinates (distanceMatrix (n + 1) x) i) := by
  revert x
  induction n with
  | zero =>
      intro x
      have hspan : span x = ({x 0} : Set X) := by
        apply Subset.antisymm
        · intro q hq
          simp only [span, mem_iUnion] at hq
          obtain ⟨i, j, hq⟩ := hq
          have hi : i = 0 := Fin.eq_zero i
          have hj : j = 0 := Fin.eq_zero j
          subst i
          subst j
          change dist (x 0) q + dist q (x 0) = dist (x 0) (x 0) at hq
          rw [dist_self] at hq
          have h₁ := dist_nonneg (x := x 0) (y := q)
          have h₂ := dist_nonneg (x := q) (y := x 0)
          exact mem_singleton_iff.mpr (dist_eq_zero.mp (show dist q (x 0) = 0 by linarith))
        · intro q hq
          rw [mem_singleton_iff.mp hq]
          exact sample_mem_span x 0
      rw [hspan, lengthMeasure_singleton]
      simp
  | succ n ih =>
      intro x
      let z := x (Fin.last (n + 1))
      let S := span (Fin.init x)
      let p := spanProjection h4 hseg (Fin.init x) z
      have hpref : prefixSample x (Fin.last n) = Fin.init x := by
        ext i
        rfl
      have hp : p ∈ S := spanProjection_mem h4 hseg (Fin.init x) z
      have hinter : S ∩ segment p z = ({p} : Set X) := by
        apply Subset.antisymm
        · intro q hq
          have hmin := dist_spanProjection_le h4 hseg (Fin.init x) z hq.1
          have hsegq := hq.2
          rw [mem_segment_iff] at hsegq
          have hnonneg := dist_nonneg (x := p) (y := q)
          rw [dist_comm z p, dist_comm z q] at hmin
          apply mem_singleton_iff.mpr
          apply dist_eq_zero.mp
          show dist q p = 0
          rw [dist_comm]
          linarith
        · intro q hq
          rw [mem_singleton_iff.mp hq]
          exact ⟨hp, left_mem_segment p z⟩
      have hmeasure : lengthMeasure X (span x) =
          lengthMeasure X S + ENNReal.ofReal (dist p z) := by
        have hadd := measure_union_add_inter (μ := lengthMeasure X) S
          (measurableSet_segment p z)
        rw [← span_eq_union_segment_spanProjection h4 hseg x, hinter,
          lengthMeasure_singleton, add_zero, lengthMeasure_segment h4 (hseg p z)] at hadd
        exact hadd
      have hlast : ENNReal.ofReal (stickCoordinates (distanceMatrix (n + 2) x) (Fin.last n)) =
          ENNReal.ofReal (dist p z) := by
        change ENNReal.ofReal (stickLength (distanceMatrix (n + 1 + 1) x) (Fin.last n)) = _
        rw [stickLength_distanceMatrix h4 hseg x (Fin.last n), hpref, Fin.succ_last]
        change ENNReal.ofReal (infDist z S) = ENNReal.ofReal (dist p z)
        rw [← dist_spanProjection h4 hseg (Fin.init x) z, dist_comm]
      rw [hmeasure, Fin.sum_univ_castSucc, ih, hlast]
      apply congrArg₂ (· + ·) ?_ rfl
      apply Finset.sum_congr rfl
      intro i hi
      rfl

end BGW.ContinuumTrees.RealTree
