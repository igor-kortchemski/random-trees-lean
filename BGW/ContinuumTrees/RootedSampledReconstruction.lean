/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.RealTree
public import BGW.ContinuumTrees.RootedSampledReconstructionAuxArcs
public import BGW.MetricMeasure.RootedMeasuredGHSpace
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Independence.InfinitePi
import BGW.ContinuumTrees.RootedSampledReconstructionAuxNets
import BGW.ContinuumTrees.RootedSampledReconstructionAuxFinite
import BGW.ContinuumTrees.RootedSampledReconstructionAuxHausdorff
import BGW.ContinuumTrees.RootedSampledReconstructionAuxWeakLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Prokhorov
import BGW.ContinuumTrees.RootedSampledReconstructionAuxTripod
import BGW.MetricMeasure.RootedSampledReconstructionAuxProbability

/-!
# Rooted sampled reconstruction

Glue the root arcs of a four-point distance array, separate points at distance zero,
and complete the resulting metric space. Positive sample labels carry empirical laws;
when they converge on a compact completion with dense range, the construction returns
the corresponding rooted measured GHP class, with a singleton fallback otherwise.

The construction follows Section 2 of *Coupling Bertoin's and Aldous-Pitman's
representations of the additive coalescent* (`eq:defnu`). Bertoin–Miermont (2013), `eqa1`,
supplies the one-based index shift between the cut and original matrices. Label `none` is
the cut root and `some 0` is the original-root mark; these distinct labels coincide in the
completion when their input distance is zero.
-/


@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

universe u

namespace BGW.MetricMeasure

open scoped RootedArcCompletion RootedSampledReconstruction


/-- The raw normalized measure of positive labels `1,…,n` in a one-based sequence.
It is the zero measure at size zero ([KortchemskiThevenin2023], §2, `eq:defnu`). -/
noncomputable def rootedEmpiricalMeasure {X : Type*} [MeasurableSpace X]
    (n : ℕ) (v : ℕ → X) : Measure X :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (v (i.1 + 1))

/-- The empty sample gives the zero measure. -/
@[simp] theorem rootedEmpiricalMeasure_zero {X : Type*} [MeasurableSpace X] (v : ℕ → X) :
    rootedEmpiricalMeasure 0 v = 0 := by
  simp [rootedEmpiricalMeasure]

/-- The normalized positive-label counting measure is a probability for nonzero `n`
([KortchemskiThevenin2023], §2, `eq:defnu`). -/
theorem rootedEmpiricalMeasure_isProbability {X : Type*} [MeasurableSpace X]
    (n : ℕ) [NeZero n] (v : ℕ → X) :
    IsProbabilityMeasure (rootedEmpiricalMeasure n v) := by
  rw [isProbabilityMeasure_iff]
  simp only [rootedEmpiricalMeasure, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (a := (n : ℝ≥0∞))
    (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n)

/-- The empirical probability law of positions `1,…,n` in a one-based sequence. -/
noncomputable def rootedEmpiricalLaw {X : Type*} [MeasurableSpace X]
    (n : ℕ) [NeZero n] (v : ℕ → X) : ProbabilityMeasure X :=
  ⟨rootedEmpiricalMeasure n v, rootedEmpiricalMeasure_isProbability n v⟩

/-- At sample size one the positive empirical law is exactly the Dirac mass at label 1
([KortchemskiThevenin2023], §2, `eq:defnu`). -/
@[simp] theorem rootedEmpiricalLaw_one {X : Type*} [MeasurableSpace X]
    (v : ℕ → X) : rootedEmpiricalLaw 1 v = diracProba (v 1) := by
  ext s hs
  simp only [rootedEmpiricalLaw, rootedEmpiricalMeasure, Nat.cast_one, inv_one, one_smul,
    Fin.sum_univ_one, ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ hs]
  exact (diracProba_toMeasure_apply' _ hs).symm

/-- The positive-labelled points in order, starting with label 1 at index zero. -/
noncomputable def rootedPositiveLabels (A : RootedFourPointArray) :
    ℕ → RootedArcCompletion A :=
  fun n ↦ rootedLabelPoint A (some (n + 1))

/-- The empirical law of labels `1,…,n+1` in the completed realization
([KortchemskiThevenin2023], §2, `eq:defnu`). -/
noncomputable def rootedEmpiricalPrefix (A : RootedFourPointArray) (n : ℕ) :
    ProbabilityMeasure (RootedArcCompletion A) :=
  rootedEmpiricalLaw (n + 1) (fun k ↦ rootedLabelPoint A (some k))

/-- Finite sample positions for the prefix law enumerate the positive labels directly. -/
theorem rootedEmpiricalPrefix_toMeasure (A : RootedFourPointArray) (n : ℕ) :
    (rootedEmpiricalPrefix A n : Measure (RootedArcCompletion A)) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ i : Fin (n + 1), Measure.dirac (rootedPositiveLabels A i.1) := by
  rfl

/-- The first law in the convergence sequence has all its mass at label 1. -/
@[simp] theorem rootedEmpiricalPrefix_zero (A : RootedFourPointArray) :
    rootedEmpiricalPrefix A 0 =
      diracProba (rootedLabelPoint A (some 1)) := by
  exact rootedEmpiricalLaw_one _

/-- Compactness of the completion, packaged over a valid raw array. -/
def RootedCompletionCompact (D : RootedDistanceArray) : Prop :=
  ∃ hD : IsRootedFourPointArray D,
    CompactSpace (RootedArcCompletion ⟨D, hD⟩)

/-- Density of the positive-labelled points ([KortchemskiThevenin2023], §2). -/
def RootedPositiveLabelDense (D : RootedDistanceArray) : Prop :=
  ∃ hD : IsRootedFourPointArray D,
    DenseRange (rootedPositiveLabels (⟨D, hD⟩ : RootedFourPointArray))

/-- Existence of a weak limit of the positive-label empirical laws ([KortchemskiThevenin2023], §2,
`eq:defnu`). -/
def RootedEmpiricalConverges (D : RootedDistanceArray) : Prop :=
  ∃ hD : IsRootedFourPointArray D,
    let A : RootedFourPointArray := ⟨D, hD⟩
    ∃ ν : ProbabilityMeasure (RootedArcCompletion A),
      Tendsto (rootedEmpiricalPrefix A) atTop (𝓝 ν)

/-- The simultaneous compactness, density and empirical-convergence event. -/
def RootedReconstructionGood (D : RootedDistanceArray) : Prop :=
  RootedCompletionCompact D ∧ RootedPositiveLabelDense D ∧ RootedEmpiricalConverges D

/-- Measurable array validity, by countable coordinate conditions. -/
theorem measurableSet_isRootedFourPointArray :
    MeasurableSet {D : RootedDistanceArray | IsRootedFourPointArray D} := by
  have heval (i j : RootedSampleLabel) :
      Measurable (fun D : RootedDistanceArray ↦ D i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hself : MeasurableSet {D : RootedDistanceArray | ∀ i, D i i = 0} := by
    simpa only [Set.ofPred_forall] using
      MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (heval i i)
        (measurable_const (a := (0 : ℝ)))
  have hsymm : MeasurableSet {D : RootedDistanceArray | ∀ i j, D i j = D j i} := by
    simpa only [Set.ofPred_forall] using
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_eq_fun (heval i j) (heval j i)
  have hfour : MeasurableSet {D : RootedDistanceArray | ∀ i j k l,
      D i j + D k l ≤ max (D i k + D j l) (D i l + D j k)} := by
    simpa only [Set.ofPred_forall, Pi.add_apply] using
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦
        measurableSet_le ((heval i j).add (heval k l))
          (((heval i k).add (heval j l)).max ((heval i l).add (heval j k)))
  have heq : {D : RootedDistanceArray | IsRootedFourPointArray D} =
      {D | (∀ i, D i i = 0)} ∩ {D | (∀ i j, D i j = D j i)} ∩
        {D | ∀ i j k l, D i j + D k l ≤ max (D i k + D j l) (D i l + D j k)} := by
    ext D
    exact ⟨fun h ↦ ⟨⟨h.dist_self, h.dist_comm⟩, h.fourPoint⟩,
      fun h ↦ ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [heq]
  exact (hself.inter hsymm).inter hfour

private noncomputable def clippedHeight (D : RootedDistanceArray)
    (i : RootedSampleLabel) (q : ℝ) : ℝ :=
  max 0 (min q (D none i))

private theorem clippedHeight_mem (A : RootedFourPointArray) (i : RootedSampleLabel)
    (q : ℝ) : clippedHeight A.distance i q ∈ Icc 0 (A.height i) :=
  ⟨le_max_left _ _, max_le (A.height_nonneg i) (min_le_right _ _)⟩

private noncomputable def rationalArcPoint (A : RootedFourPointArray)
    (p : RootedSampleLabel × ℚ) : RootedArcCompletion A :=
  rootedArcPoint A p.1 (clippedHeight_mem A p.1 p.2)

private theorem dist_same_rootArc (A : RootedFourPointArray) (i : RootedSampleLabel)
    {s t : ℝ} (hs : s ∈ Icc 0 (A.height i)) (ht : t ∈ Icc 0 (A.height i)) :
    dist (rootedArcPoint A i hs) (rootedArcPoint A i ht) = |s - t| := by
  let x : RootedArc A := ⟨(i, s), hs⟩
  let y : RootedArc A := ⟨(i, t), ht⟩
  change dist (rootedArcToCompletion x) (rootedArcToCompletion y) = |s - t|
  rw [dist_rootedArcToCompletion]
  have hb : A.branchHeight i i = A.height i := by
    unfold RootedFourPointArray.branchHeight
    rw [A.isFourPoint.dist_self]
    ring
  change s + t - 2 * min s (min t (A.branchHeight i i)) = |s - t|
  rw [hb, min_eq_left ht.2]
  rcases le_total s t with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem denseRange_rationalArcPoint (A : RootedFourPointArray) :
    DenseRange (rationalArcPoint A) := by
  have hd := denseRange_rootedArcToCompletion A
  apply isClosed_property hd isClosed_closure
  rintro ⟨⟨i, s⟩, hs⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show s - ε < s by linarith)
  have hc : clippedHeight A.distance i q ≤ s :=
    max_le hs.1 ((min_le_left _ _).trans hq₂.le)
  have hq : (q : ℝ) ≤ clippedHeight A.distance i q :=
    (le_of_eq (min_eq_left (hq₂.le.trans hs.2)).symm).trans (le_max_right _ _)
  refine ⟨rationalArcPoint A (i, q), mem_range_self _, ?_⟩
  change dist (rootedArcPoint A i hs)
    (rootedArcPoint A i (clippedHeight_mem A i q)) < ε
  rw [dist_same_rootArc, abs_of_nonneg (sub_nonneg.mpr hc)]
  linarith

private noncomputable def rawArcDistance (D : RootedDistanceArray)
    (i j : RootedSampleLabel) (s t : ℝ) : ℝ :=
  s + t - 2 * min s (min t ((D none i + D none j - D i j) / 2))

private theorem measurable_rawArcDistance (i j : RootedSampleLabel)
    {s t : RootedDistanceArray → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun D ↦ rawArcDistance D i j (s D) (t D)) := by
  have h (a b : RootedSampleLabel) : Measurable (fun D : RootedDistanceArray ↦ D a b) :=
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  exact (hs.add ht).sub (measurable_const.mul (hs.min (ht.min
    ((((h none i).add (h none j)).sub (h i j)).div_const 2))))

private theorem measurable_clippedHeight (i : RootedSampleLabel) (q : ℚ) :
    Measurable (fun D ↦ clippedHeight D i q) :=
  measurable_const.max (measurable_const.min
    ((measurable_pi_apply i).comp (measurable_pi_apply none)))

/-- Measurable transfer of compactness to the array event. -/
theorem measurableSet_rootedCompletionCompact :
    MeasurableSet {D : RootedDistanceArray | RootedCompletionCompact D} := by
  let P (D : RootedDistanceArray) (p q : RootedSampleLabel × ℚ) :=
    rawArcDistance D p.1 q.1 (clippedHeight D p.1 p.2) (clippedHeight D q.1 q.2)
  have h :
      {D : RootedDistanceArray | RootedCompletionCompact D} =
        {D | IsRootedFourPointArray D} ∩
          {D | ∀ n : ℕ, ∃ s : Finset (RootedSampleLabel × ℚ), ∀ p, ∃ q ∈ s,
            P D p q < 1 / (n + 1 : ℝ)} := by
    ext D
    refine ⟨fun ⟨hD, hc⟩ ↦ ⟨hD, ?_⟩, fun ⟨hD, hc⟩ ↦ ⟨hD, ?_⟩⟩
    all_goals
      let A : RootedFourPointArray := ⟨D, hD⟩
      have hdist (p q : RootedSampleLabel × ℚ) :
          dist (rationalArcPoint A p) (rationalArcPoint A q) = P D p q :=
        dist_rootedArcToCompletion _ _
      have hcompact := RootedSampledReconstruction.compactSpace_iff_finite_cover
        (denseRange_rationalArcPoint A)
    · simpa only [Set.mem_ofPred_eq, hdist] using hcompact.mp hc
    · exact hcompact.mpr (by simpa only [Set.mem_ofPred_eq, hdist] using hc)
  rw [h]
  apply measurableSet_isRootedFourPointArray.inter
  simp only [Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun s ↦
    MeasurableSet.iInter fun p ↦ MeasurableSet.iUnion fun q ↦
      (MeasurableSet.const _).inter ?_
  exact measurableSet_lt (measurable_rawArcDistance _ _ (measurable_clippedHeight p.1 p.2)
    (measurable_clippedHeight q.1 q.2)) measurable_const

/-- Measurable transfer of positive-label density to the array event
([KortchemskiThevenin2023], §2). -/
theorem measurableSet_rootedPositiveLabelDense :
    MeasurableSet {D : RootedDistanceArray | RootedPositiveLabelDense D} := by
  let P (D : RootedDistanceArray) (p : RootedSampleLabel × ℚ) (j : ℕ) :=
    rawArcDistance D p.1 (some (j + 1)) (clippedHeight D p.1 p.2) (D none (some (j + 1)))
  have h :
      {D : RootedDistanceArray | RootedPositiveLabelDense D} =
        {D | IsRootedFourPointArray D} ∩
          {D | ∀ n : ℕ, ∀ p, ∃ j, P D p j < 1 / (n + 1 : ℝ)} := by
    ext D
    refine ⟨fun ⟨hD, hc⟩ ↦ ⟨hD, ?_⟩, fun ⟨hD, hc⟩ ↦ ⟨hD, ?_⟩⟩
    all_goals
      let A : RootedFourPointArray := ⟨D, hD⟩
      have hdist (p : RootedSampleLabel × ℚ) (j : ℕ) :
          dist (rationalArcPoint A p) (rootedPositiveLabels A j) = P D p j :=
        dist_rootedArcToCompletion _ _
      have hdense := RootedSampledReconstruction.denseRange_iff_cover_dense
        (denseRange_rationalArcPoint A) (rootedPositiveLabels A)
    · simpa only [Set.mem_ofPred_eq, hdist] using hdense.mp hc
    · exact hdense.mpr (by simpa only [Set.mem_ofPred_eq, hdist] using hc)
  rw [h]
  apply measurableSet_isRootedFourPointArray.inter
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun p ↦
    MeasurableSet.iUnion fun j ↦ ?_
  exact measurableSet_lt (measurable_rawArcDistance _ _ (measurable_clippedHeight p.1 p.2)
    ((measurable_pi_apply _).comp (measurable_pi_apply none))) measurable_const

private noncomputable def prefixIndexLaw (n : ℕ) : ProbabilityMeasure (Fin (n + 1)) :=
  rootedEmpiricalLaw (n + 1) (fun k ↦ ⟨(k - 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)

private theorem prefixIndexLaw_map {Y : Type*} [MeasurableSpace Y]
    (n : ℕ) (f : Fin (n + 1) → Y) :
    (prefixIndexLaw n : Measure (Fin (n + 1))).map f =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (n + 1), Measure.dirac (f i) := by
  have hf : Measurable f := measurable_of_countable _
  change (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (n + 1),
    Measure.dirac (⟨(i.val + 1 - 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :
      Fin (n + 1))).map f = _
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_finset_sum' hf.aemeasurable]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_dirac' hf]
  have hi : ((⟨(i.val + 1 - 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :
      Fin (n + 1))) = i := by
    apply Fin.ext
    change (i.val + 1 - 1) % (n + 1) = i.val
    simpa only [Nat.add_sub_cancel] using Nat.mod_eq_of_lt i.isLt
  rw [hi]

private theorem prefixIndexLaw_map_positive (A : RootedFourPointArray) (n : ℕ) :
    (prefixIndexLaw n : Measure (Fin (n + 1))).map
      (fun i ↦ rootedPositiveLabels A i.val) = rootedEmpiricalPrefix A n := by
  rw [prefixIndexLaw_map, rootedEmpiricalPrefix_toMeasure]

local instance instMeasurableSingletonClassSum {J K : Type*}
    [MeasurableSpace J] [MeasurableSpace K] [MeasurableSingletonClass J]
    [MeasurableSingletonClass K] : MeasurableSingletonClass (J ⊕ K) where
  measurableSet_singleton s := by
    cases s with
    | inl j =>
      simpa only [Set.image_singleton] using (measurableSet_singleton j).inl_image
    | inr k =>
      simpa only [Set.image_singleton] using (measurableSet_singleton k).inr_image

private def pairLabel (n m : ℕ) : Fin (n + 1) ⊕ Fin (m + 1) → RootedSampleLabel :=
  Sum.elim (fun i ↦ some (i.val + 1)) (fun j ↦ some (j.val + 1))

private noncomputable def prefixDistance (D : RootedDistanceArray) (n m : ℕ) : ℝ :=
  RootedSampledReconstruction.matrixProkhorov
    ((prefixIndexLaw n).map (Sum.inl : Fin (n + 1) → Fin (n + 1) ⊕ Fin (m + 1)))
    ((prefixIndexLaw m).map Sum.inr)
    (fun i j ↦ D (pairLabel n m i) (pairLabel n m j))

private theorem measurable_prefixDistance (n m : ℕ) :
    Measurable (fun D ↦ prefixDistance D n m) :=
  (RootedSampledReconstruction.continuous_matrixProkhorov _ _).measurable.comp
    (Measurable.of_eval (fun _ ↦ Measurable.of_eval (fun _ ↦
      (measurable_pi_apply _).comp (measurable_pi_apply _))))

private theorem prefixDistance_eq (A : RootedFourPointArray) (n m : ℕ) :
    prefixDistance A.distance n m =
      levyProkhorovDist (rootedEmpiricalPrefix A n : Measure (RootedArcCompletion A))
        (rootedEmpiricalPrefix A m : Measure (RootedArcCompletion A)) := by
  let v := fun i ↦ rootedLabelPoint A (pairLabel n m i)
  unfold prefixDistance
  simp_rw [← dist_rootedLabelPoint A]
  rw [RootedSampledReconstruction.matrixProkhorov_eq (v := v)]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  exact congrArg₂ levyProkhorovDist (prefixIndexLaw_map_positive A n)
    (prefixIndexLaw_map_positive A m)

private theorem empiricalConverges_iff (A : RootedFourPointArray) :
    (∃ ν, Tendsto (rootedEmpiricalPrefix A) atTop (𝓝 ν)) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
        prefixDistance A.distance n m < 1 / (k + 1 : ℝ) := by
  let _ : TopologicalSpace.SeparableSpace (RootedArcCompletion A) :=
    .of_denseRange _ (denseRange_rationalArcPoint A)
  let F (n : ℕ) := range (fun i : Fin (n + 1) ↦ rootedPositiveLabels A i.val)
  have hmass (n : ℕ) : (rootedEmpiricalPrefix A n : Measure (RootedArcCompletion A))
      (F n)ᶜ = 0 := by
    let f := fun i : Fin (n + 1) ↦ rootedPositiveLabels A i.val
    rw [← prefixIndexLaw_map_positive A n, Measure.map_apply (measurable_of_countable _)
      (finite_range f).measurableSet.compl]
    have hpre : f ⁻¹' (F n)ᶜ = ∅ := by
      ext i
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact mem_range_self i
    change (prefixIndexLaw n : Measure (Fin (n + 1))) (f ⁻¹' (F n)ᶜ) = 0
    rw [hpre, measure_empty]
  rw [RootedSampledReconstruction.exists_tendsto_iff_cauchySeq
    (rootedEmpiricalPrefix A) F (fun _ ↦ finite_range _) hmass, Metric.cauchySeq_iff]
  constructor
  · intro h k
    simpa only [LevyProkhorov.dist_probabilityMeasure_def, ← prefixDistance_eq] using
      h (1 / (k + 1 : ℝ)) (by positivity)
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [LevyProkhorov.dist_probabilityMeasure_def, ← prefixDistance_eq]
    exact (hN n hn m hm).trans hk

/-- Measurable transfer of empirical convergence via finite-matrix Lévy–Prokhorov
Cauchy tests on the separable completion ([KortchemskiThevenin2023], §2, `eq:defnu`). -/
theorem measurableSet_rootedEmpiricalConverges :
    MeasurableSet {D : RootedDistanceArray | RootedEmpiricalConverges D} := by
  have h :
      {D : RootedDistanceArray | RootedEmpiricalConverges D} =
        {D | IsRootedFourPointArray D} ∩
          {D | ∀ k : ℕ, ∃ N : ℕ, ∀ n m : ℕ,
            N ≤ n → N ≤ m → prefixDistance D n m < 1 / (k + 1 : ℝ)} := by
    ext D
    refine ⟨fun ⟨hD, hc⟩ ↦ ⟨hD, ?_⟩, fun ⟨hD, hc⟩ ↦ ⟨hD, ?_⟩⟩
    · intro j
      obtain ⟨N, hN⟩ := (empiricalConverges_iff ⟨D, hD⟩).mp hc j
      exact ⟨N, fun n m hn hm ↦ hN n hn m hm⟩
    · apply (empiricalConverges_iff ⟨D, hD⟩).mpr
      intro k
      obtain ⟨N, hN⟩ := hc k
      exact ⟨N, fun n hn m hm ↦ hN n m hn hm⟩
  rw [h]
  apply measurableSet_isRootedFourPointArray.inter
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ ?_
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_prefixDistance n m) measurable_const

/-- The good event is measurable. -/
theorem measurableSet_rootedReconstructionGood :
    MeasurableSet {D : RootedDistanceArray | RootedReconstructionGood D} := by
  simpa only [RootedReconstructionGood, Set.ofPred_and] using
    measurableSet_rootedCompletionCompact.inter
      (measurableSet_rootedPositiveLabelDense.inter measurableSet_rootedEmpiricalConverges)

/-- The rooted singleton used only off the good event. -/
private noncomputable def rootedReconstructionSingleton : RootedMeasuredGHSpace.{u} := by
  letI : MeasurableSpace (ULift.{u} PUnit) := borel _
  letI : BorelSpace (ULift.{u} PUnit) := ⟨rfl⟩
  exact toRootedMeasuredGHSpace
    ⟨CompactMeasuredSpace.of (ULift.{u} PUnit) (diracProba (ULift.up PUnit.unit)),
      ULift.up PUnit.unit⟩

/-- On the good event, the represented compact space with its empirical limit;
off it, the singleton. This is the total rooted GHP reconstruction ([KortchemskiThevenin2023], §2).
-/
@[no_expose]
noncomputable def rootedSampledReconstruction (D : RootedDistanceArray) :
    RootedMeasuredGHSpace.{u} := by
  classical
  exact if h : RootedReconstructionGood D then
    let hD := h.2.2.choose
    let A : RootedFourPointArray := ⟨D, hD⟩
    letI : CompactSpace (RootedArcCompletion A) := h.1.choose_spec
    letI : Nonempty (RootedArcCompletion A) :=
      RootedArcCompletion.nonempty_rootedArcCompletion A
    let ν : ProbabilityMeasure (RootedArcCompletion A) := h.2.2.choose_spec.choose
    toRootedMeasuredGHSpace
      ⟨CompactMeasuredSpace.of (ULift.{u} (RootedArcCompletion A)) (ν.map ULift.up),
        ULift.up (rootedArcRoot A)⟩
  else rootedReconstructionSingleton

/-- On the good event, any weak limit supplies the law of the completed rooted arcs.
The explicit validity witness `hD` lets callers name their completion without
extracting a witness from `h`. -/
theorem rootedSampledReconstruction_of_good {D : RootedDistanceArray}
    (h : RootedReconstructionGood D) (hD : IsRootedFourPointArray D) :
    let A : RootedFourPointArray := ⟨D, hD⟩
    letI : CompactSpace (RootedArcCompletion A) := h.1.choose_spec
    letI : Nonempty (RootedArcCompletion A) :=
      RootedArcCompletion.nonempty_rootedArcCompletion A
    ∀ ν : ProbabilityMeasure (RootedArcCompletion A),
      Tendsto (rootedEmpiricalPrefix A) atTop (𝓝 ν) →
        rootedSampledReconstruction D =
          toRootedMeasuredGHSpace
            ⟨CompactMeasuredSpace.of (ULift.{u} (RootedArcCompletion A)) (ν.map ULift.up),
              ULift.up (rootedArcRoot A)⟩ := by
  classical
  dsimp only
  intro ν hν
  have hD_eq : h.2.2.choose = hD := Subsingleton.elim _ _
  cases hD_eq
  have hlim : ν = h.2.2.choose_spec.choose :=
    tendsto_nhds_unique hν h.2.2.choose_spec.choose_spec
  subst ν
  unfold rootedSampledReconstruction
  rw [dite_eq_left h]

private theorem rootedSampledReconstruction_eq_singleton {D : RootedDistanceArray}
    (h : ¬ RootedReconstructionGood D) :
    rootedSampledReconstruction.{u} D = rootedReconstructionSingleton.{u} := by
  unfold rootedSampledReconstruction
  rw [dite_eq_right h]

/-- Outside the good event, the reconstruction is the class of the Dirac singleton. -/
theorem rootedSampledReconstruction_of_not_good {D : RootedDistanceArray}
    (h : ¬ RootedReconstructionGood D) :
    letI : MeasurableSpace (ULift.{u} PUnit) := borel _
    letI : BorelSpace (ULift.{u} PUnit) := ⟨rfl⟩
    rootedSampledReconstruction D =
      toRootedMeasuredGHSpace
        ⟨CompactMeasuredSpace.of (ULift.{u} PUnit) (diracProba (ULift.up PUnit.unit)),
          ULift.up PUnit.unit⟩ := by
  exact (rootedSampledReconstruction_eq_singleton h).trans (by
    unfold rootedReconstructionSingleton
    apply RootedSampledReconstruction.subsingleton_class_eq
    all_goals exact inferInstanceAs (Subsingleton (ULift PUnit)))

private def rootedPrefixLabel (n : ℕ) : Fin (n + 1) ⊕ Fin 1 → RootedSampleLabel :=
  Sum.elim (fun i ↦ some (i.val + 1)) (fun _ ↦ none)

private noncomputable def rootedPrefixIndexLaw (n : ℕ) :
    ProbabilityMeasure (Fin (n + 1) ⊕ Fin 1) :=
  (prefixIndexLaw n).map Sum.inl

private noncomputable def rootedPrefixClass (n : ℕ) (D : RootedDistanceArray) :
    RootedMeasuredGHSpace.{u} :=
  RootedSampledReconstruction.matrixClass (rootedPrefixIndexLaw n) (Sum.inr 0)
    (fun i j ↦ D (rootedPrefixLabel n i) (rootedPrefixLabel n j))

private theorem measurable_rootedPrefixClass (n : ℕ) :
    Measurable (rootedPrefixClass.{u} n) :=
  (RootedSampledReconstruction.continuous_matrixClass
    (rootedPrefixIndexLaw n) (Sum.inr 0)).measurable.comp
      (Measurable.of_eval (fun _ ↦ Measurable.of_eval (fun _ ↦
        (measurable_pi_apply _).comp (measurable_pi_apply _))))

private theorem tendsto_rootedPrefixClass {D : RootedDistanceArray}
    (h : RootedReconstructionGood D) :
    Tendsto (fun n ↦ rootedPrefixClass.{u} n D) atTop (𝓝 (rootedSampledReconstruction D)) := by
  let A : RootedFourPointArray := ⟨D, h.2.2.choose⟩
  let _ : CompactSpace (RootedArcCompletion A) := h.1.choose_spec
  let _ : Nonempty (RootedArcCompletion A) := RootedArcCompletion.nonempty_rootedArcCompletion A
  let ν : ProbabilityMeasure (RootedArcCompletion A) := h.2.2.choose_spec.choose
  have hν : Tendsto (rootedEmpiricalPrefix A) atTop (𝓝 ν) := h.2.2.choose_spec.choose_spec
  let X := ULift.{u} (RootedArcCompletion A)
  let v (n : ℕ) : Fin (n + 1) ⊕ Fin 1 → X :=
    fun i ↦ ULift.up (rootedLabelPoint A (rootedPrefixLabel n i))
  have hd : DenseRange (fun k ↦ (ULift.up (rootedPositiveLabels A k) : X)) := by
    have H : DenseRange (rootedPositiveLabels A) := h.2.1.choose_spec
    exact ULift.up_surjective.denseRange.comp H continuous_uliftUp
  have hHaus := RootedSampledReconstruction.tendsto_hausdorffDist_prefix
    _ hd (fun n ↦ range (v n)) (fun n k hk ↦
      ⟨Sum.inl ⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩)
  have hmap (n : ℕ) : (rootedPrefixIndexLaw n : Measure _).map (v n) =
      ((rootedEmpiricalPrefix A n).map (ULift.up : RootedArcCompletion A → X) : Measure X) := by
    rw [rootedPrefixIndexLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rw [← prefixIndexLaw_map_positive A n,
      Measure.map_map continuous_uliftUp.measurable (measurable_of_countable _)]
    rfl
  have hLP := tendsto_levyProkhorovDist_of_tendsto
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν
      (continuous_uliftUp : Continuous (ULift.up : RootedArcCompletion A → X)))
  have hb (n : ℕ) : dist (rootedPrefixClass.{u} n D) (rootedSampledReconstruction D) ≤
      levyProkhorovDist ((rootedEmpiricalPrefix A n).map ULift.up : Measure X)
        (ν.map ULift.up : Measure X) + Metric.hausdorffDist (range (v n)) univ := by
    rw [rootedSampledReconstruction_of_good h A.isFourPoint ν hν]
    have hmat (i j : Fin (n + 1) ⊕ Fin 1) :
        dist (v n i) (v n j) = D (rootedPrefixLabel n i) (rootedPrefixLabel n j) :=
      dist_rootedLabelPoint A _ _
    have hbd := RootedSampledReconstruction.dist_matrixClass_le
      (rootedPrefixIndexLaw n) (Sum.inr 0) (v n) (ν.map ULift.up)
    rw [hmap n] at hbd
    simp only [hmat] at hbd
    exact hbd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa only [add_zero] using hLP.add hHaus) ε hε
  refine ⟨N, fun n hn ↦ (hb n).trans_lt ?_⟩
  have he := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (add_nonneg (by unfold levyProkhorovDist; positivity) Metric.hausdorffDist_nonneg)] at he
  exact he

/-- The measurable rooted GHP reconstruction map, with singleton fallback ([KortchemskiThevenin2023]
§2). -/
theorem measurable_rootedSampledReconstruction :
    Measurable (rootedSampledReconstruction.{u}) := by
  classical
  let f (n : ℕ) (D : RootedDistanceArray) : RootedMeasuredGHSpace.{u} :=
    if RootedReconstructionGood D then rootedPrefixClass n D else rootedReconstructionSingleton
  apply measurable_of_tendsto_metrizable (f := f)
    (fun n ↦ Measurable.ite measurableSet_rootedReconstructionGood
      (measurable_rootedPrefixClass n) measurable_const)
  apply tendsto_pi_nhds.mpr
  intro D
  by_cases h : RootedReconstructionGood D
  · simpa only [f, ite_eq_left h] using tendsto_rootedPrefixClass.{u} h
  · unfold rootedSampledReconstruction
    simpa only [f, ite_eq_right h, dite_eq_right h] using
      (tendsto_const_nhds (x := rootedReconstructionSingleton.{u}) (f := atTop (α := ℕ)))

/-- The root, original-root mark and positive samples in label order. -/
def rootedSamplePoint {X : Type*} (ρ u₀ : X) (v : ℕ → X) : RootedSampleLabel → X
  | none => ρ
  | some 0 => u₀
  | some (n + 1) => v n

/-- The array of distances between the root, the extra mark and the positive samples. -/
def rootedSampledDistanceArray {X : Type*} [PseudoMetricSpace X]
    (ρ u₀ : X) (v : ℕ → X) : RootedDistanceArray :=
  fun i j ↦ dist (rootedSamplePoint ρ u₀ v i) (rootedSamplePoint ρ u₀ v j)

/-- Restricting the four-point law to sampled labels gives a valid array. -/
theorem isRootedFourPointArray_rootedSampledDistanceArray {X : Type*} [MetricSpace X]
    (h4 : BGW.ContinuumTrees.RealTree.FourPoint X) (ρ u₀ : X) (v : ℕ → X) :
    IsRootedFourPointArray (rootedSampledDistanceArray ρ u₀ v) := by
  exact ⟨fun i ↦ dist_self _, fun i j ↦ dist_comm _ _,
    fun i j k l ↦ h4 _ _ _ _⟩

/-- Endpoint gluing preserves the distance from the root to the extra mark. -/
@[simp] theorem dist_rootedArcRoot_sampledMark {X : Type*} [PseudoMetricSpace X]
    {ρ u₀ : X} {v : ℕ → X}
    (hD : IsRootedFourPointArray (rootedSampledDistanceArray ρ u₀ v)) :
    dist (rootedArcRoot ⟨rootedSampledDistanceArray ρ u₀ v, hD⟩)
        (rootedLabelPoint ⟨rootedSampledDistanceArray ρ u₀ v, hD⟩ (some 0)) =
      dist ρ u₀ := by
  rw [rootedArcRoot, dist_rootedLabelPoint]
  rfl

/-- Measurability in the sequence is equivalent to joint measurability of distance on the
product σ-algebra of the given measurable space. -/
theorem measurable_rootedSampledDistanceArray_iff {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (ρ u₀ : X) :
    Measurable (rootedSampledDistanceArray ρ u₀) ↔
      Measurable (fun p : X × X ↦ dist p.1 p.2) := by
  constructor
  · intro h
    let g : X × X → (ℕ → X) := fun p n ↦
      if n = 0 then p.1 else if n = 1 then p.2 else ρ
    have hg : Measurable g := Measurable.of_eval fun n ↦ by
      by_cases hn0 : n = 0
      · simp only [g, hn0, ite_true]
        exact measurable_fst
      · by_cases hn1 : n = 1
        · simp only [g, hn1, ite_true]
          exact measurable_snd
        · simp only [g, hn0, hn1, ite_false]
          exact measurable_const
    have hcomp := (measurable_pi_apply (some 1) |>.comp h).comp hg
    have hcomp' := measurable_pi_apply (some 2) |>.comp hcomp
    simpa [Function.comp_def, g, rootedSampledDistanceArray, rootedSamplePoint] using hcomp'
  · intro h
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    have hi : Measurable (fun v : ℕ → X ↦ rootedSamplePoint ρ u₀ v i) := by
      cases i with
      | none => exact measurable_const
      | some n =>
          cases n with
          | zero => exact measurable_const
          | succ n => exact measurable_pi_apply n
    have hj : Measurable (fun v : ℕ → X ↦ rootedSamplePoint ρ u₀ v j) := by
      cases j with
      | none => exact measurable_const
      | some n =>
          cases n with
          | zero => exact measurable_const
          | succ n => exact measurable_pi_apply n
    exact h.comp (hi.prodMk hj)

/-- The sampled distance array is measurable for a second-countable pseudometric
space whose opens are measurable, by joint measurability of distance. -/
theorem measurable_rootedSampledDistanceArray {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] (ρ u₀ : X) :
    Measurable (rootedSampledDistanceArray ρ u₀) := by
  exact measurable_rootedSampledDistanceArray_iff ρ u₀ |>.mpr (by fun_prop)

/-- Almost surely the rooted arcs sampled from a compact full-support real tree complete
to that tree by an isometry taking every endpoint to its designated point. The weak
empirical limit pushes forward to the sampling law ([KortchemskiThevenin2023], §2, `eq:defnu`). -/
theorem ae_rootedSampledReconstruction_marked_recovery {X : Type u} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) [μ.toMeasure.IsOpenPosMeasure]
    (ρ u₀ : X)
    (hreal : BGW.ContinuumTrees.RealTree.IsRealTree X) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ ↦ (μ : Measure X)),
      ∃ hD : IsRootedFourPointArray (rootedSampledDistanceArray ρ u₀ v),
        let A : RootedFourPointArray := ⟨rootedSampledDistanceArray ρ u₀ v, hD⟩
        ∃ (ν : ProbabilityMeasure (RootedArcCompletion A)) (e : RootedArcCompletion A ≃ᵢ X),
          Tendsto (rootedEmpiricalPrefix A) atTop (𝓝 ν) ∧
          ν.map e = μ ∧ ∀ i, e (rootedLabelPoint A i) =
          rootedSamplePoint ρ u₀ v i := by
  filter_upwards [
    RootedSampledReconstructionAuxProbability.ae_exists_diracPrefix_tendsto_and_denseRange μ]
      with v hv
  obtain ⟨η, hη, hlim, hd⟩ := hv
  have hD := isRootedFourPointArray_rootedSampledDistanceArray
    (RootedSampledReconstruction.fourPoint_of_isRealTree hreal) ρ u₀ v
  let A : RootedFourPointArray := ⟨rootedSampledDistanceArray ρ u₀ v, hD⟩
  have hds : DenseRange (rootedSamplePoint ρ u₀ v) := hd.mono (by
    rintro _ ⟨n, rfl⟩
    exact ⟨some (n + 1), rfl⟩)
  obtain ⟨e, he⟩ := RootedSampledReconstruction.exists_isometry_arcCompletion
    hreal A (rootedSamplePoint ρ u₀ v) (fun _ _ ↦ rfl) hds
  have hpush (n : ℕ) : (η n).map e.symm = rootedEmpiricalPrefix A n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hη, rootedEmpiricalPrefix_toMeasure,
      Measure.map_smul _ e.symm.continuous.measurable.aemeasurable,
      Measure.map_finset_sum' e.symm.continuous.measurable.aemeasurable]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_dirac' e.symm.continuous.measurable]
    congr 1
    apply e.injective
    rw [e.apply_symm_apply]
    exact (he (some (i.val + 1))).symm
  refine ⟨hD, μ.map e.symm, e, ?_, ?_, he⟩
  · simpa only [hpush] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous η μ hlim e.symm.continuous
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    have hcomp : (e : RootedArcCompletion A → X) ∘ e.symm = id :=
      funext e.apply_symm_apply
    rw [hcomp, Measure.map_id]

/-- For a compact full-support real tree, iid mass samples almost surely put the array
on the good event and recover its rooted GHP class at `ρ`. This is the rooted quotient
of marked recovery, which retains the endpoint at `none` and the transported measure.
For each fixed auxiliary mark `u₀`, the target class is the same. -/
theorem ae_rootedSampledReconstruction_recovery {X : Type u} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) [μ.toMeasure.IsOpenPosMeasure]
    (ρ u₀ : X)
    (hreal : BGW.ContinuumTrees.RealTree.IsRealTree X) :
    ∀ᵐ v ∂(Measure.infinitePi fun _ : ℕ ↦ (μ : Measure X)),
      RootedReconstructionGood (rootedSampledDistanceArray ρ u₀ v) ∧
        rootedSampledReconstruction (rootedSampledDistanceArray ρ u₀ v) =
          toRootedMeasuredGHSpace
            ⟨@CompactMeasuredSpace.of X _ ⟨ρ⟩ _ _ _ μ, ρ⟩ := by
  filter_upwards [ae_rootedSampledReconstruction_marked_recovery μ ρ u₀ hreal,
    RootedSampledReconstructionAuxProbability.ae_exists_diracPrefix_tendsto_and_denseRange μ]
      with v hmarked hprob
  rcases hmarked with ⟨hD, ν, e, hlim, hmap, he⟩
  let A : RootedFourPointArray := ⟨rootedSampledDistanceArray ρ u₀ v, hD⟩
  let _ : CompactSpace (RootedArcCompletion A) := e.symm.toHomeomorph.compactSpace
  have hdenseV : DenseRange v := by
    obtain ⟨η, hη, hηlim, hd⟩ := hprob
    exact hd
  have hdense : DenseRange (rootedPositiveLabels A) := by
    rw [Metric.denseRange_iff]
    intro z r hr
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hdenseV (e z) r hr
    refine ⟨n, ?_⟩
    have he' := he (some (n + 1))
    change e (rootedLabelPoint A (some (n + 1))) = v n at he'
    calc
      dist z (rootedPositiveLabels A n) = dist (e z) (e (rootedPositiveLabels A n)) :=
        (e.dist_eq _ _).symm
      _ = dist (e z) (v n) := by rw [rootedPositiveLabels, he']
      _ < r := hn
  have hgood : RootedReconstructionGood (rootedSampledDistanceArray ρ u₀ v) :=
    ⟨⟨hD, inferInstance⟩, ⟨hD, hdense⟩, ⟨hD, ν, hlim⟩⟩
  refine ⟨hgood, ?_⟩
  rw [rootedSampledReconstruction_of_good hgood hD ν hlim]
  apply (RootedMeasuredGHSpace.toRootedMeasuredGHSpace_eq_iff _ _).2
  let E : ULift.{u} (RootedArcCompletion A) ≃ᵢ X :=
    { toFun := fun z ↦ e z.down
      invFun := fun x ↦ ULift.up (e.symm x)
      left_inv := fun z ↦ by cases z; simp
      right_inv := fun x ↦ by simp
      isometry_toFun := fun z w ↦ by
        change edist (e z.down) (e w.down) = edist z w
        rw [edist_dist, edist_dist, e.dist_eq, ULift.dist_eq] }
  refine ⟨E, ?_, ?_⟩
  · change ((ν : Measure (RootedArcCompletion A)).map ULift.up).map E = μ
    rw [Measure.map_map E.continuous.measurable continuous_uliftUp.measurable]
    change (ν : Measure (RootedArcCompletion A)).map e = μ
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg ProbabilityMeasure.toMeasure hmap
  · exact he none

end BGW.MetricMeasure
