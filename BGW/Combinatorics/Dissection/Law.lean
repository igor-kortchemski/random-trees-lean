/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.MarkedConditioning.LeafOnly
public import BGW.Combinatorics.Dissection.LawAux
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted polygon dissections and transport to fixed-leaf trees

Products of face weights define finite laws on polygon dissections. Ordered duality transports
these laws to trees with a fixed number of leaves and no unary vertices. The same transport works
for [CurienHaasKortchemski2015] native clockwise dissections after reflection and mirroring, and is
    invariant under
nonzero finite tilts of degrees at least two.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section

namespace BGW.Combinatorics.Dissection

open BGW.LocallyFinite
open scoped BGW.LocallyFinite Classical

/-- Every polygon index carries the empty dissection. -/
instance PolygonDissection.instNonempty (n : ℕ) : Nonempty (PolygonDissection n) :=
  ⟨PolygonDissection.empty n⟩

/-- [CurienHaasKortchemski2015] dissections of an `m`-gon are the dissections of index `m - 1`,
    hence finite. -/
instance ClockwiseDissection.instFintype (m : ℕ) : Fintype (ClockwiseDissection m) :=
  Fintype.ofEquiv (PolygonDissection (m - 1))
    ⟨ClockwiseDissection.mk, ClockwiseDissection.dissection, fun _ => rfl, fun _ => rfl⟩

/-- The product of the offspring weights `w (faceDegree F - 1)` over the faces. For `n = 0, 1`
this uses the totalized faces of the dissection API; its geometric meaning requires
`2 ≤ n`. -/
def dissectionWeight (w : ℕ → ℝ≥0∞) {n : ℕ} (D : PolygonDissection n) : ℝ≥0∞ :=
  ∏ F ∈ faces D, w (faceDegree F - 1)

/-- The total face weight over the dissections of index `n`. For `n = 0, 1` this sums
weights built from the totalized faces and has no geometric meaning. -/
def dissectionNormalizer (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ D : PolygonDissection n, dissectionWeight w D

/-- Offspring probabilities make every face weight finite. -/
theorem dissectionWeight_ne_top (μ : PMF ℕ) {n : ℕ} (D : PolygonDissection n) :
    dissectionWeight μ D ≠ ∞ := by
  exact ENNReal.prod_ne_top (fun F _ => μ.apply_ne_top (faceDegree F - 1))

/-- Offspring probabilities make the face normalizer finite. -/
theorem dissectionNormalizer_ne_top (μ : PMF ℕ) (n : ℕ) :
    dissectionNormalizer μ n ≠ ∞ := by
  exact ENNReal.sum_ne_top.mpr (fun D _ => dissectionWeight_ne_top μ D)

/-- The face normalizer is positive exactly when some dissection has nonzero weight. -/
theorem dissectionNormalizer_pos_iff (w : ℕ → ℝ≥0∞) (n : ℕ) :
    0 < dissectionNormalizer w n ↔ ∃ D : PolygonDissection n, dissectionWeight w D ≠ 0 := by
  rw [dissectionNormalizer, Finset.sum_pos_iff_of_nonneg (fun _ _ => zero_le)]
  simp only [Finset.mem_univ, true_and, pos_iff_ne_zero]

/-- The normalized face-weight law for an arbitrary weight sequence. For `n = 0, 1` its
weights use the totalized faces and have no geometric meaning. -/
def weightedDissectionPMF (w : ℕ → ℝ≥0∞) (n : ℕ) (hpos : 0 < dissectionNormalizer w n)
    (htop : dissectionNormalizer w n ≠ ∞) : PMF (PolygonDissection n) :=
  BGW.Probability.weightedFinitePMF (dissectionWeight w) hpos.ne' htop

/-- Atom formula for normalized face weights. -/
theorem weightedDissectionPMF_apply (w : ℕ → ℝ≥0∞) (n : ℕ)
    (hpos : 0 < dissectionNormalizer w n) (htop : dissectionNormalizer w n ≠ ∞)
    (D : PolygonDissection n) :
    weightedDissectionPMF w n hpos htop D = dissectionWeight w D / dissectionNormalizer w n := by
  exact BGW.Probability.weightedFinitePMF_apply (dissectionWeight w) hpos.ne' htop D

/-- The Boltzmann face-weight law of an offspring distribution. For `n = 0, 1` its weights
use the totalized faces and have no geometric meaning. -/
def dissectionPMF (μ : PMF ℕ) (n : ℕ) (h : 0 < dissectionNormalizer μ n) :
    PMF (PolygonDissection n) :=
  weightedDissectionPMF μ n h (dissectionNormalizer_ne_top μ n)

/-- Atom formula for the Boltzmann face-weight law. -/
theorem dissectionPMF_apply (μ : PMF ℕ) (n : ℕ) (h : 0 < dissectionNormalizer μ n)
    (D : PolygonDissection n) :
    dissectionPMF μ n h D = dissectionWeight μ D / dissectionNormalizer μ n := by
  exact weightedDissectionPMF_apply μ n h (dissectionNormalizer_ne_top μ n) D

/-- The empty dissection has the single face weight `w n`. -/
theorem dissectionWeight_empty (w : ℕ → ℝ≥0∞) {n : ℕ} (hn : 2 ≤ n) :
    dissectionWeight w (PolygonDissection.empty n) = w n := by
  obtain ⟨F, hF⟩ := Finset.card_eq_one.mp (faces_empty hn)
  have hroot : rootFace (PolygonDissection.empty n) = F := by
    simpa only [hF, Finset.mem_singleton] using
      (rootFace_mem_faces (D := PolygonDissection.empty n))
  rw [dissectionWeight, hF, ← hroot]
  simp [faceDegree_rootFace_empty hn]

/-- The tree weight of the dual is the face weight times `w 0 ^ n` for the `n` leaves. -/
theorem leafOnlyWeight_dualLeafTree (w : ℕ → ℝ≥0∞) {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    leafOnlyWeight w (dualLeafTree hn D) = w 0 ^ n * dissectionWeight w D := by
  change (((dualTree hn D).degrees : Multiset ℕ).map w).prod = _
  have hdeg := congrArg (fun m : Multiset ℕ => (m.map w).prod) (degrees_dualTree hn D)
  simp only [dualDegreeMultiset, Multiset.map_add, Multiset.prod_add,
    Multiset.map_map, Multiset.map_replicate, Multiset.prod_replicate] at hdeg
  rw [hdeg, dissectionWeight, Finset.prod_eq_multiset_prod, Function.comp_def, mul_comm]

/-- The tree and face normalizers differ by the same factor `w 0 ^ n`. -/
theorem leafOnlyNormalizer_eq (w : ℕ → ℝ≥0∞) {n : ℕ} (hn : 2 ≤ n) :
    leafOnlyNormalizer w n = w 0 ^ n * dissectionNormalizer w n := by
  rw [leafOnlyNormalizer_eq_sum, dissectionNormalizer]
  calc
    ∑ t : LeafOnlyTree n, leafOnlyWeight w t =
        ∑ D : PolygonDissection n, leafOnlyWeight w (equivLeafTree hn D) :=
      (Equiv.sum_comp (equivLeafTree hn) (leafOnlyWeight w)).symm
    _ = ∑ D : PolygonDissection n, w 0 ^ n * dissectionWeight w D := by
      apply Finset.sum_congr rfl
      intro D _
      rw [equivLeafTree_apply, leafOnlyWeight_dualLeafTree w hn D]
    _ = w 0 ^ n * ∑ D : PolygonDissection n, dissectionWeight w D := by
      rw [Finset.mul_sum]

/-- A positive tree normalizer gives a positive face normalizer. -/
theorem dissectionNormalizer_pos_of_leafOnlyNormalizer_pos (w : ℕ → ℝ≥0∞) {n : ℕ}
    (hn : 2 ≤ n) (h : 0 < leafOnlyNormalizer w n) : 0 < dissectionNormalizer w n := by
  rw [leafOnlyNormalizer_eq w hn] at h
  exact (ENNReal.mul_pos_iff.mp h).2

/-- With a nonzero leaf weight, tree and face normalizers are positive together. -/
theorem leafOnlyNormalizer_pos_iff_dissection (w : ℕ → ℝ≥0∞) (hw0 : w 0 ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) : 0 < leafOnlyNormalizer w n ↔ 0 < dissectionNormalizer w n := by
  rw [leafOnlyNormalizer_eq w hn, ENNReal.mul_pos_iff]
  exact and_iff_right (pos_iff_ne_zero.mpr (pow_ne_zero n hw0))

/-- [CurienKortchemski2014NonCrossing] duality transports the Boltzmann face law to the
    fixed-leaf law. -/
theorem map_dissectionPMF_dualLeafTree (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (hT : 0 < leafOnlyNormalizer μ n) :
    (dissectionPMF μ n (dissectionNormalizer_pos_of_leafOnlyNormalizer_pos μ hn hT)).map
      (equivLeafTree hn) = leafOnlyPMF μ n hT := by
  have h0 := apply_zero_ne_zero_of_leafOnlyNormalizer_pos μ hT
  exact (BGW.Probability.map_weightedFinitePMF_of_smul (equivLeafTree hn)
    (dissectionWeight μ) (leafOnlyWeight μ) (μ 0 ^ n)
    (pow_ne_zero n h0) (ENNReal.pow_ne_top (μ.apply_ne_top 0))
    (fun D => by rw [equivLeafTree_apply, leafOnlyWeight_dualLeafTree μ hn D])
    (dissectionNormalizer_pos_of_leafOnlyNormalizer_pos μ hn hT).ne'
    (dissectionNormalizer_ne_top μ n)
    (by rw [← leafOnlyNormalizer_eq_sum]; exact hT.ne')
    (by rw [← leafOnlyNormalizer_eq_sum]; exact leafOnlyNormalizer_ne_top μ n)).2

/-- [CurienHaasKortchemski2015] drawn unplanted dual of a clockwise `(n+1)`-gon: the mirror of the
reflected ordered dual, with `n = (n+1) - 1` leaves. -/
def clockwiseMirroredDualLeafTree {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) : LeafOnlyTree n :=
  LeafOnlyTree.mirror (n := n)
    ⟨clockwiseSuccessorDualTree hn D, degreeCount_zero_clockwiseSuccessorDualTree hn D, degreeCount_one_clockwiseSuccessorDualTree hn D⟩

/-- The underlying tree of [CurienHaasKortchemski2015] drawn dual is `(clockwiseSuccessorDualTree hn D).mirror`. -/
@[simp] theorem val_clockwiseMirroredDualLeafTree {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    (clockwiseMirroredDualLeafTree hn D).1 = (clockwiseSuccessorDualTree hn D).mirror := by
  rfl

/-- [CurienHaasKortchemski2015] drawn dual satisfies [CurienHaasKortchemski2015] native dual
    specification. -/
theorem isClockwiseMirroredDual_clockwiseMirroredDualLeafTree {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    IsClockwiseMirroredDual D (clockwiseMirroredDualLeafTree hn D).1 := by
  exact (isClockwiseMirroredDual_iff_eq_mirror hn D _).mpr rfl

/-- [CurienHaasKortchemski2015] dissections and fixed-leaf trees correspond through reflection,
    [CurienKortchemski2014NonCrossing] duality and the
mirror. -/
def clockwiseDissectionEquivLeafOnlyTree {n : ℕ} (hn : 2 ≤ n) : ClockwiseDissection (n+1) ≃ LeafOnlyTree n :=
  ((reflectToClockwise (n := n)).symm.trans (equivLeafTree hn)).trans (LeafOnlyTree.mirrorEquiv n)

/-- The forward map of the [CurienHaasKortchemski2015] equivalence is [CurienHaasKortchemski2015]
    drawn dual. -/
@[simp] theorem clockwiseDissectionEquivLeafOnlyTree_apply {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n+1)) :
    clockwiseDissectionEquivLeafOnlyTree hn D = clockwiseMirroredDualLeafTree hn D := by
  rfl

/-- [CurienHaasKortchemski2015] face weights, computed on the reflected
    [CurienKortchemski2014NonCrossing] dissection. Geometrically meaningful for
`2 ≤ n`. For `n = 0, 1` the weight uses the totalized faces of `dissectionWeight`. -/
def clockwiseDissectionWeight (w : ℕ → ℝ≥0∞) {n : ℕ} (D : ClockwiseDissection (n+1)) : ℝ≥0∞ :=
  dissectionWeight w ((reflectToClockwise (n := n)).symm D)

private theorem negDart_involutive {n : ℕ} (d : Dart n) : negDart (negDart d) = d := by
  apply Prod.ext <;> simp [negDart]

private theorem negDart_injective {n : ℕ} : Function.Injective (negDart (n := n)) := by
  intro d e h
  have := congrArg negDart h
  simpa only [negDart_involutive] using this

/-- [CurienHaasKortchemski2015] face weights are products over the native clockwise faces, each
    counted once as part of
the image of the darts under `clockwiseFaceOf`. -/
theorem clockwiseDissectionWeight_eq_prod (w : ℕ → ℝ≥0∞) {n : ℕ} (hn : 2 ≤ n)
    (D : ClockwiseDissection (n+1)) :
    clockwiseDissectionWeight w D = ∏ F ∈ (clockwiseDarts D).image (clockwiseFaceOf D), w (faceDegree F - 1) := by
  classical
  rw [clockwiseDissectionWeight, dissectionWeight]
  apply Finset.prod_bij (fun F _ => F.image negDart)
  · intro F hF
    obtain ⟨d, hd, rfl⟩ := mem_faces.mp hF
    have hd' : negDart d ∈ clockwiseDarts D := by
      rw [mem_darts_negDart, negDart_involutive]
      exact hd
    rw [Finset.mem_image]
    refine ⟨negDart d, hd', ?_⟩
    simpa only [negDart_involutive] using (faceOf_negDart hn D hd').symm
  · intro F hF G hG h
    have hi := congrArg (fun H : Finset (Dart n) => H.image negDart) h
    simpa only [Finset.image_image, Function.comp_def, negDart_involutive,
      Finset.image_id'] using hi
  · intro G hG
    rw [Finset.mem_image] at hG
    obtain ⟨d, hd, rfl⟩ := hG
    have hd' : negDart d ∈ darts ((reflectToClockwise (n := n)).symm D) :=
      (mem_darts_negDart D d).mp hd
    refine ⟨faceOf ((reflectToClockwise (n := n)).symm D) (negDart d), ?_, ?_⟩
    · apply mem_faces.mpr
      exact ⟨negDart d, hd', rfl⟩
    · exact faceOf_negDart hn D hd
  · intro F hF
    simp only [faceDegree, Finset.card_image_of_injective _ negDart_injective]

/-- The total [CurienHaasKortchemski2015] face weight of the `(n+1)`-gon. Geometrically meaningful
    for `2 ≤ n`.
For `n = 0, 1` the normalizer uses the totalized faces of `dissectionWeight`. -/
def clockwiseDissectionNormalizer (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ D : ClockwiseDissection (n+1), clockwiseDissectionWeight w D

/-- Reflection identifies the [CurienHaasKortchemski2015] and [CurienKortchemski2014NonCrossing]
    face normalizers for every `n`
(for `n = 0, 1` both use totalized faces). -/
theorem clockwiseDissectionNormalizer_eq (w : ℕ → ℝ≥0∞) (n : ℕ) :
    clockwiseDissectionNormalizer w n = dissectionNormalizer w n := by
  simpa only [clockwiseDissectionNormalizer, dissectionNormalizer, clockwiseDissectionWeight,
    Equiv.symm_apply_apply] using
    (Equiv.sum_comp (reflectToClockwise (n := n)) (clockwiseDissectionWeight w)).symm

/-- Offspring probabilities make the [CurienHaasKortchemski2015] face normalizer finite. -/
theorem clockwiseDissectionNormalizer_ne_top (μ : PMF ℕ) (n : ℕ) :
    clockwiseDissectionNormalizer μ n ≠ ∞ := by
  rw [clockwiseDissectionNormalizer_eq]
  exact dissectionNormalizer_ne_top μ n

/-- A positive tree normalizer gives a positive [CurienHaasKortchemski2015] face normalizer. -/
theorem clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos (w : ℕ → ℝ≥0∞) {n : ℕ}
    (hn : 2 ≤ n) (h : 0 < leafOnlyNormalizer w n) : 0 < clockwiseDissectionNormalizer w n := by
  rw [clockwiseDissectionNormalizer_eq]
  exact dissectionNormalizer_pos_of_leafOnlyNormalizer_pos w hn h

/-- [CurienHaasKortchemski2015] Boltzmann face-weight law on `(n+1)`-gons, obtained by relabelling
    the [CurienKortchemski2014NonCrossing] law.
Geometrically meaningful for `2 ≤ n`. For `n = 0, 1` the law uses the totalized faces of
`dissectionWeight`. -/
def clockwiseDissectionPMF (μ : PMF ℕ) (n : ℕ) (h : 0 < clockwiseDissectionNormalizer μ n) :
    PMF (ClockwiseDissection (n+1)) :=
  (dissectionPMF μ n (by rw [← clockwiseDissectionNormalizer_eq μ n]; exact h)).map
    (reflectToClockwise (n := n))

private theorem clockwiseDissectionPMF_eq_weighted (μ : PMF ℕ) (n : ℕ)
    (h : 0 < clockwiseDissectionNormalizer μ n) :
    clockwiseDissectionPMF μ n h = BGW.Probability.weightedFinitePMF (clockwiseDissectionWeight μ)
      h.ne'
      (clockwiseDissectionNormalizer_ne_top μ n) := by
  exact (BGW.Probability.map_weightedFinitePMF (reflectToClockwise (n := n))
    (dissectionWeight μ) (clockwiseDissectionWeight μ) (fun D => by simp [clockwiseDissectionWeight])
    (by
      have hD : 0 < dissectionNormalizer μ n := by rwa [← clockwiseDissectionNormalizer_eq μ n]
      exact hD.ne')
    (dissectionNormalizer_ne_top μ n) h.ne' (clockwiseDissectionNormalizer_ne_top μ n)).2

/-- Atom formula for [CurienHaasKortchemski2015] face-weight law. -/
theorem clockwiseDissectionPMF_apply (μ : PMF ℕ) (n : ℕ) (h : 0 < clockwiseDissectionNormalizer μ n)
    (D : ClockwiseDissection (n+1)) :
    clockwiseDissectionPMF μ n h D = clockwiseDissectionWeight μ D / clockwiseDissectionNormalizer μ n := by
  rw [clockwiseDissectionPMF_eq_weighted]
  exact BGW.Probability.weightedFinitePMF_apply (clockwiseDissectionWeight μ) h.ne'
    (clockwiseDissectionNormalizer_ne_top μ n) D

/-- [CurienHaasKortchemski2015] drawn dual transports the [CurienHaasKortchemski2015] face law to
    the fixed-leaf law. -/
theorem map_clockwiseDissectionPMF_clockwiseDissectionEquivLeafOnlyTree (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (hT : 0 < leafOnlyNormalizer μ n) :
    (clockwiseDissectionPMF μ n (clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos μ hn hT)).map
      (clockwiseDissectionEquivLeafOnlyTree hn) = leafOnlyPMF μ n hT := by
  have h0 := apply_zero_ne_zero_of_leafOnlyNormalizer_pos μ hT
  rw [clockwiseDissectionPMF_eq_weighted]
  exact (BGW.Probability.map_weightedFinitePMF_of_smul (clockwiseDissectionEquivLeafOnlyTree hn)
    (clockwiseDissectionWeight μ) (leafOnlyWeight μ) (μ 0 ^ n)
    (pow_ne_zero n h0) (ENNReal.pow_ne_top (μ.apply_ne_top 0))
    (fun D => by
      rw [clockwiseDissectionEquivLeafOnlyTree_apply]
      change leafOnlyWeight μ (LeafOnlyTree.mirror
        (dualLeafTree hn ((reflectToClockwise (n := n)).symm D))) = _
      rw [leafOnlyWeight_mirror, leafOnlyWeight_dualLeafTree μ hn]
      rfl)
    (clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos μ hn hT).ne'
    (clockwiseDissectionNormalizer_ne_top μ n)
    (by rw [← leafOnlyNormalizer_eq_sum]; exact hT.ne')
    (by rw [← leafOnlyNormalizer_eq_sum]; exact leafOnlyNormalizer_ne_top μ n)).2

/-- [CurienHaasKortchemski2015], Proposition `prop:GW`, without criticality: for `μ 1 = 0` and
positive mass of `n` leaves, the drawn dual of an [CurienHaasKortchemski2015] Boltzmann dissection
    of the `(n+1)`-gon
is the Bienaymé tree conditioned on `n` leaves. -/
theorem map_clockwiseDissectionPMF_toMeasure_eq_cond_leafCountEvent (μ : PMF ℕ) (hμ1 : μ 1 = 0)
    {n : ℕ} (hn : 2 ≤ n) (h : 0 < bienaymeLaw μ.toMeasure (leafCountEvent n)) :
    ((clockwiseDissectionPMF μ n (clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos μ hn
        (leafOnlyNormalizer_pos_of_leafCountEvent_pos μ hμ1 h))).map
        fun D => (clockwiseMirroredDualLeafTree hn D).1.toLocallyFinite).toMeasure =
      (bienaymeLaw μ.toMeasure)[|leafCountEvent n] := by
  have hT := leafOnlyNormalizer_pos_of_leafCountEvent_pos μ hμ1 h
  let hR := clockwiseDissectionNormalizer_pos_of_leafOnlyNormalizer_pos μ hn hT
  have hfun : (fun D : ClockwiseDissection (n+1) => (clockwiseMirroredDualLeafTree hn D).1.toLocallyFinite) =
      (fun t : LeafOnlyTree n => t.1.toLocallyFinite) ∘ clockwiseDissectionEquivLeafOnlyTree hn := by
    funext D
    simp
  rw [hfun, ← PMF.map_comp, map_clockwiseDissectionPMF_clockwiseDissectionEquivLeafOnlyTree μ hn hT]
  exact map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent μ hμ1 n hT

private theorem two_le_faceDegree_sub_one {n : ℕ} (hn : 2 ≤ n)
    {D : PolygonDissection n} {F : Finset (Dart n)} (hF : F ∈ faces D) :
    2 ≤ faceDegree F - 1 := by
  have hm : faceDegree F - 1 ∈ (faces D).1.map (fun G => faceDegree G - 1) :=
    Multiset.mem_map.mpr ⟨F, Finset.mem_def.mpr hF, rfl⟩
  have hc0 : (dualDegreeMultiset D).count 0 = n := by
    rw [← degrees_dualTree hn D]
    simpa only [BGW.PlaneTree.degreeCount, Multiset.coe_count] using
      degreeCount_zero_dualTree hn D
  have hc1 : (dualDegreeMultiset D).count 1 = 0 := by
    rw [← degrees_dualTree hn D]
    simpa only [BGW.PlaneTree.degreeCount, Multiset.coe_count] using
      degreeCount_one_dualTree hn D
  simp [dualDegreeMultiset, Multiset.count_add, Multiset.count_replicate] at hc0 hc1
  have hz := hc0 F hF
  have ho : faceDegree F - 1 ≠ 1 := by
    intro h
    exact hc1 F hF (by omega)
  omega

/-- Tilting degrees at least two by `a^(k-1)` multiplies every face weight by `a^(n-1)`, the
power given by the face-defect sum. -/
theorem dissectionWeight_tilt (w v : ℕ → ℝ≥0∞) (a : ℝ≥0∞)
    (hv : ∀ k, 2 ≤ k → v k = a ^ (k - 1) * w k) {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) : dissectionWeight v D = a ^ (n - 1) * dissectionWeight w D := by
  rw [dissectionWeight, dissectionWeight]
  calc
    ∏ F ∈ faces D, v (faceDegree F - 1) =
        ∏ F ∈ faces D, a ^ (faceDegree F - 2) * w (faceDegree F - 1) := by
      apply Finset.prod_congr rfl
      intro F hF
      have hdeg := two_le_faceDegree_sub_one hn hF
      rw [hv (faceDegree F - 1) (by omega)]
      congr 2
    _ = (∏ F ∈ faces D, a ^ (faceDegree F - 2)) *
        ∏ F ∈ faces D, w (faceDegree F - 1) := by rw [Finset.prod_mul_distrib]
    _ = a ^ (n - 1) * ∏ F ∈ faces D, w (faceDegree F - 1) := by
      rw [Finset.prod_pow_eq_pow_sum, sum_faceDegree_sub_two hn D]

private theorem dissectionNormalizer_tilt (w v : ℕ → ℝ≥0∞) (a : ℝ≥0∞)
    (hv : ∀ k, 2 ≤ k → v k = a ^ (k - 1) * w k) {n : ℕ} (hn : 2 ≤ n) :
    dissectionNormalizer v n = a ^ (n - 1) * dissectionNormalizer w n := by
  rw [dissectionNormalizer, dissectionNormalizer, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  exact dissectionWeight_tilt w v a hv hn D

/-- A nonzero tilt preserves positivity of the face normalizer. -/
theorem dissectionNormalizer_pos_tilt_iff (w v : ℕ → ℝ≥0∞) (a : ℝ≥0∞)
    (ha0 : a ≠ 0)
    (hv : ∀ k, 2 ≤ k → v k = a ^ (k - 1) * w k) {n : ℕ} (hn : 2 ≤ n) :
    0 < dissectionNormalizer v n ↔ 0 < dissectionNormalizer w n := by
  rw [dissectionNormalizer_tilt w v a hv hn, ENNReal.mul_pos_iff]
  exact and_iff_right (pos_iff_ne_zero.mpr (pow_ne_zero (n - 1) ha0))

/-- Normalized face-weight laws are invariant under a nonzero finite tilt, as remarked before
Section 2.2 of [CurienHaasKortchemski2015]. -/
theorem weightedDissectionPMF_tilt (w v : ℕ → ℝ≥0∞) (a : ℝ≥0∞)
    (ha0 : a ≠ 0) (hatop : a ≠ ∞)
    (hv : ∀ k, 2 ≤ k → v k = a ^ (k - 1) * w k) {n : ℕ} (hn : 2 ≤ n)
    (hvpos : 0 < dissectionNormalizer v n) (hvtop : dissectionNormalizer v n ≠ ∞)
    (hwpos : 0 < dissectionNormalizer w n) (hwtop : dissectionNormalizer w n ≠ ∞) :
    weightedDissectionPMF v n hvpos hvtop = weightedDissectionPMF w n hwpos hwtop := by
  ext D
  rw [weightedDissectionPMF_apply, weightedDissectionPMF_apply, dissectionWeight_tilt w v a hv hn,
    dissectionNormalizer_tilt w v a hv hn]
  exact ENNReal.mul_div_mul_left _ _ (pow_ne_zero (n - 1) ha0)
    (ENNReal.pow_ne_top hatop)

/-- The face normalizer of the constant weight `1` counts the dissections for every `n`. -/
theorem dissectionNormalizer_one (n : ℕ) :
    dissectionNormalizer (fun _ => 1) n = Fintype.card (PolygonDissection n) := by
  simp [dissectionNormalizer, dissectionWeight]

/-- The uniform law on dissections, the normalized constant face weight. For `n = 0, 1` its
normalizer uses the totalized faces and has no geometric meaning. -/
def uniformDissectionPMF (n : ℕ) : PMF (PolygonDissection n) :=
  weightedDissectionPMF (fun _ => 1) n
    (by rw [dissectionNormalizer_one]; exact_mod_cast Fintype.card_pos)
    (by rw [dissectionNormalizer_one]; exact ENNReal.natCast_ne_top _)

/-- The uniform dissection atom is `1 / card`. -/
theorem uniformDissectionPMF_apply (n : ℕ) (D : PolygonDissection n) :
    uniformDissectionPMF n D = (Fintype.card (PolygonDissection n) : ℝ≥0∞)⁻¹ := by
  rw [uniformDissectionPMF, weightedDissectionPMF_apply, dissectionNormalizer_one]
  simp [dissectionWeight, div_eq_mul_inv]


/-- [CurienKortchemski2014NonCrossing] offspring coefficients at parameter `c`. Outside `0 < c <
    1/2` this is only a total
expression: `ENNReal.ofReal` clips negative values to `0` and real division by zero is `0`. -/
def geometricTailWeight (c : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then ENNReal.ofReal ((1 - 2 * c) / (1 - c))
    else if k = 1 then 0 else ENNReal.ofReal (c ^ (k - 1))

/-- [CurienKortchemski2014NonCrossing] coefficients sum to one for `0 < c < 1/2`, the tail
    summing to `c / (1-c)`. -/
theorem geometricTailWeight_hasSum {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    HasSum (geometricTailWeight c) 1 := by
  let f : ℕ → ℝ := fun k => if k = 0 then (1 - 2 * c) / (1 - c)
    else if k = 1 then 0 else c ^ (k - 1)
  have hc1 : c < 1 := by linarith [hc.2]
  have hgeo := (hasSum_geometric_of_lt_one hc.1.le hc1).mul_left c
  have htail : HasSum (fun k => f (k + 2)) (c * (1 - c)⁻¹) := by
    refine HasSum.congr_fun hgeo (fun k => ?_)
    have h0 : k + 2 ≠ 0 := by omega
    have h1 : k + 2 ≠ 1 := by omega
    simp only [f, h0, h1, ite_false]
    exact (pow_succ c k).trans (mul_comm _ _)
  have hr : HasSum f (c * (1 - c)⁻¹ + ∑ k ∈ Finset.range 2, f k) :=
    (hasSum_nat_add_iff 2).1 htail
  have hne : 1 - c ≠ 0 := by linarith
  have hf0 : f 0 = (1 - 2 * c) / (1 - c) := rfl
  have hf1 : f 1 = 0 := rfl
  have htotal : c * (1 - c)⁻¹ + (∑ k ∈ Finset.range 2, f k) = 1 := by
    rw [add_comm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      hf0, hf1, add_zero, zero_add]
    field_simp [hne]
    ring
  rw [htotal] at hr
  have hf_nonneg : ∀ k, 0 ≤ f k := by
    intro k
    rcases k with _ | _ | k
    · dsimp [f]
      exact div_nonneg (by linarith [hc.2]) (by linarith [hc.2])
    · simp [f]
    · simp [f, pow_nonneg hc.1.le]
  have hs := ENNReal.summable.hasSum (f := fun k => ENNReal.ofReal (f k))
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hr.summable, hr.tsum_eq,
    ENNReal.ofReal_one] at hs
  apply HasSum.congr_fun hs
  intro k
  simp only [geometricTailWeight, f]
  split_ifs <;> simp

/-- [CurienKortchemski2014NonCrossing] offspring distribution `μ⁽ᶜ⁾`. -/
def geometricTailOffspring {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) : PMF ℕ :=
  ⟨geometricTailWeight c, geometricTailWeight_hasSum hc⟩

/-- [CurienKortchemski2014NonCrossing] leaf mass. -/
@[simp] theorem geometricTailOffspring_zero {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    geometricTailOffspring hc 0 = ENNReal.ofReal ((1 - 2 * c) / (1 - c)) := by
  rfl

/-- [CurienKortchemski2014NonCrossing] unary mass is zero. -/
@[simp] theorem geometricTailOffspring_one {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    geometricTailOffspring hc 1 = 0 := by
  rfl

/-- [CurienKortchemski2014NonCrossing] mass at `k + 2` is `c^(k+1)`. -/
@[simp] theorem geometricTailOffspring_add_two {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) (k : ℕ) :
    geometricTailOffspring hc (k + 2) = ENNReal.ofReal (c ^ (k + 1)) := by
  change geometricTailWeight c (k + 2) = ENNReal.ofReal (c ^ (k + 1))
  simp [geometricTailWeight]

private theorem dissectionWeight_geometricTailOffspring_aux {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ}
    (hn : 2 ≤ n) (D : PolygonDissection n) :
    dissectionWeight (geometricTailOffspring hc) D = ENNReal.ofReal c ^ (n - 1) := by
  rw [dissectionWeight]
  calc
    ∏ F ∈ faces D, geometricTailOffspring hc (faceDegree F - 1) =
        ∏ F ∈ faces D, ENNReal.ofReal c ^ (faceDegree F - 2) := by
      apply Finset.prod_congr rfl
      intro F hF
      have hdeg := two_le_faceDegree_sub_one hn hF
      rw [show faceDegree F - 1 = (faceDegree F - 3) + 2 by omega,
        geometricTailOffspring_add_two, ← ENNReal.ofReal_pow hc.1.le]
      congr 2
      omega
    _ = ENNReal.ofReal c ^ (∑ F ∈ faces D, (faceDegree F - 2)) := by
      rw [Finset.prod_pow_eq_pow_sum]
    _ = ENNReal.ofReal c ^ (n - 1) := by rw [sum_faceDegree_sub_two hn D]

private theorem eq_leaf_of_size_le_one {t : BGW.PlaneTree} (ht : t.size ≤ 1) :
    t = BGW.PlaneTree.leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons s ss =>
      have hp := BGW.PlaneTree.size_pos s
      simp only [BGW.PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
      omega

private theorem geometricTailOffspring_zero_ne_zero {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    geometricTailOffspring hc 0 ≠ 0 := by
  rw [geometricTailOffspring_zero]
  exact ENNReal.ofReal_ne_zero_iff.mpr (div_pos (by linarith [hc.2]) (by linarith [hc.2]))

private theorem geometricTailOffspring_ofReal_c_ne_zero {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc.1

/-- Every fixed-leaf tree has the same [CurienKortchemski2014NonCrossing] weight. -/
theorem leafOnlyWeight_geometricTailOffspring {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ}
    (t : LeafOnlyTree n) :
    leafOnlyWeight (geometricTailOffspring hc) t = geometricTailOffspring hc 0 ^ n * ENNReal.ofReal c ^ (n - 1) := by
  rcases n with _ | _ | n
  · have hs := size_le_two_mul_sub_one t
    have hp := BGW.PlaneTree.size_pos t.1
    simp only [Nat.mul_zero] at hs
    omega
  · have hs := size_le_two_mul_sub_one t
    have ht := eq_leaf_of_size_le_one (by simpa only [Nat.mul_one, Nat.sub_zero] using hs)
    rw [leafOnlyWeight_def, ht, BGW.PlaneTree.weight_leaf]
    simp
  · let hn : 2 ≤ n + 2 := by omega
    let D : PolygonDissection (n + 2) := (equivLeafTree hn).symm t
    have hDt : dualLeafTree hn D = t := dualLeafTree_equivLeafTree_symm hn t
    rw [← hDt, leafOnlyWeight_dualLeafTree, dissectionWeight_geometricTailOffspring_aux hc hn]

/-- [CurienKortchemski2014NonCrossing] tree normalizer is positive on genuine polygons. -/
theorem leafOnlyNormalizer_geometricTailOffspring_pos {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ}
    (hn : 2 ≤ n) : 0 < leafOnlyNormalizer (geometricTailOffspring hc) n := by
  apply (leafOnlyNormalizer_pos_iff _ _).mpr
  refine ⟨leafOnlyStar hn, ?_⟩
  rw [leafOnlyWeight_geometricTailOffspring hc]
  exact mul_ne_zero (pow_ne_zero n (geometricTailOffspring_zero_ne_zero hc))
    (pow_ne_zero (n - 1) (geometricTailOffspring_ofReal_c_ne_zero hc))

/-- Every dissection has the same [CurienKortchemski2014NonCrossing] face weight `c^(n-1)`. -/
theorem dissectionWeight_geometricTailOffspring {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    dissectionWeight (geometricTailOffspring hc) D = ENNReal.ofReal c ^ (n - 1) := by
  exact dissectionWeight_geometricTailOffspring_aux hc hn D

/-- [CurienKortchemski2014NonCrossing] face normalizer is positive on genuine polygons. -/
theorem dissectionNormalizer_geometricTailOffspring_pos {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ}
    (hn : 2 ≤ n) : 0 < dissectionNormalizer (geometricTailOffspring hc) n := by
  apply (dissectionNormalizer_pos_iff _ _).mpr
  refine ⟨PolygonDissection.empty n, ?_⟩
  rw [dissectionWeight_geometricTailOffspring hc hn]
  exact pow_ne_zero (n - 1) (geometricTailOffspring_ofReal_c_ne_zero hc)

/-- [CurienKortchemski2014NonCrossing] fixed-leaf atoms are uniform. Open the `BGW.LocallyFinite`
    scope for the `Fintype`
instance. -/
theorem leafOnlyPMF_geometricTailOffspring_apply {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ}
    (hn : 2 ≤ n) (t : LeafOnlyTree n) :
    leafOnlyPMF (geometricTailOffspring hc) n (leafOnlyNormalizer_geometricTailOffspring_pos hc hn) t =
      (Fintype.card (LeafOnlyTree n) : ℝ≥0∞)⁻¹ := by
  have hW0 : geometricTailOffspring hc 0 ^ n * ENNReal.ofReal c ^ (n - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (geometricTailOffspring_zero_ne_zero hc))
      (pow_ne_zero (n - 1) (geometricTailOffspring_ofReal_c_ne_zero hc))
  have hWtop : geometricTailOffspring hc 0 ^ n * ENNReal.ofReal c ^ (n - 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ((geometricTailOffspring hc).apply_ne_top 0))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [leafOnlyPMF_apply, leafOnlyNormalizer_eq_sum]
  simp_rw [leafOnlyWeight_geometricTailOffspring hc]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ = 1 * (geometricTailOffspring hc 0 ^ n * ENNReal.ofReal c ^ (n - 1)) /
        ((Fintype.card (LeafOnlyTree n) : ℝ≥0∞) *
          (geometricTailOffspring hc 0 ^ n * ENNReal.ofReal c ^ (n - 1))) := by rw [one_mul]
    _ = 1 / (Fintype.card (LeafOnlyTree n) : ℝ≥0∞) :=
      ENNReal.mul_div_mul_right _ _ hW0 hWtop
    _ = _ := by rw [one_div]

/-- [CurienKortchemski2014NonCrossing] fixed-leaf law does not depend on `c`. -/
theorem leafOnlyPMF_geometricTailOffspring_eq {c d : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ))
    (hd : d ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ} (hn : 2 ≤ n) :
    leafOnlyPMF (geometricTailOffspring hc) n (leafOnlyNormalizer_geometricTailOffspring_pos hc hn) =
      leafOnlyPMF (geometricTailOffspring hd) n (leafOnlyNormalizer_geometricTailOffspring_pos hd hn) := by
  ext t
  rw [leafOnlyPMF_geometricTailOffspring_apply hc hn, leafOnlyPMF_geometricTailOffspring_apply hd hn]

/-- Face-law corollary of [CurienKortchemski2014NonCrossing] constant weight: its Boltzmann
    dissection law is uniform. -/
theorem dissectionPMF_geometricTailOffspring_eq_uniform {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ}
    (hn : 2 ≤ n) :
    dissectionPMF (geometricTailOffspring hc) n (dissectionNormalizer_geometricTailOffspring_pos hc hn) =
      uniformDissectionPMF n := by
  have hW0 : ENNReal.ofReal c ^ (n - 1) ≠ 0 :=
    pow_ne_zero (n - 1) (geometricTailOffspring_ofReal_c_ne_zero hc)
  have hWtop : ENNReal.ofReal c ^ (n - 1) ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  ext D
  rw [dissectionPMF_apply, uniformDissectionPMF_apply, dissectionNormalizer]
  simp_rw [dissectionWeight_geometricTailOffspring hc hn]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ = 1 * ENNReal.ofReal c ^ (n - 1) /
        ((Fintype.card (PolygonDissection n) : ℝ≥0∞) * ENNReal.ofReal c ^ (n - 1)) := by
      rw [one_mul]
    _ = 1 / (Fintype.card (PolygonDissection n) : ℝ≥0∞) :=
      ENNReal.mul_div_mul_right _ _ hW0 hWtop
    _ = _ := by rw [one_div]

/-- [CurienKortchemski2014NonCrossing], Proposition `prop:unif`: the dual of a uniform
dissection of the `(n+1)`-gon is [CurienKortchemski2014NonCrossing] Bienaymé tree conditioned on
    `n` leaves. -/
theorem map_uniformDissectionPMF_toMeasure_eq_cond_geometricTailOffspring {c : ℝ}
    (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ} (hn : 2 ≤ n) :
    ((uniformDissectionPMF n).map fun D => (dualLeafTree hn D).1.toLocallyFinite).toMeasure =
      (bienaymeLaw (geometricTailOffspring hc).toMeasure)[|leafCountEvent n] := by
  have hT := leafOnlyNormalizer_geometricTailOffspring_pos hc hn
  have hfun : (fun D : PolygonDissection n => (dualLeafTree hn D).1.toLocallyFinite) =
      (fun t : LeafOnlyTree n => t.1.toLocallyFinite) ∘ equivLeafTree hn := by
    funext D
    simp
  rw [hfun, ← PMF.map_comp, ← dissectionPMF_geometricTailOffspring_eq_uniform hc hn,
    map_dissectionPMF_dualLeafTree (geometricTailOffspring hc) hn hT]
  exact map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent
    (geometricTailOffspring hc) (geometricTailOffspring_one hc) n hT

/-- [CurienKortchemski2014NonCrossing], Proposition `prop:unif`: [CurienKortchemski2014NonCrossing]
    leaf-conditioned
Bienaymé law does not depend on `c`. -/
theorem cond_leafCountEvent_geometricTailOffspring_eq {c d : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ))
    (hd : d ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ} (hn : 2 ≤ n) :
    (bienaymeLaw (geometricTailOffspring hc).toMeasure)[|leafCountEvent n] =
      (bienaymeLaw (geometricTailOffspring hd).toMeasure)[|leafCountEvent n] := by
  rw [← map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent
      (geometricTailOffspring hc) (geometricTailOffspring_one hc) n (leafOnlyNormalizer_geometricTailOffspring_pos hc hn),
    ← map_leafOnlyPMF_toMeasure_eq_cond_leafCountEvent
      (geometricTailOffspring hd) (geometricTailOffspring_one hd) n (leafOnlyNormalizer_geometricTailOffspring_pos hd hn),
    leafOnlyPMF_geometricTailOffspring_eq hc hd hn]

end BGW.Combinatorics.Dissection
