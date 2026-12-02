/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.RootedSampledReconstruction
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Narrow consumer for rooted sampled reconstruction

Checks arc geometry, empirical laws, measurability, and marked recovery on explicit fixtures.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology unitInterval

namespace BGW.MetricMeasure

open scoped RootedArcCompletion

open BGW.ContinuumTrees.RealTree

private def fixtureIndex : RootedSampleLabel → Fin 3
  | none => 0
  | some 0 => 1
  | some (_ + 1) => 2

private def fixtureMatrix (a b c : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 0
  else if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then a
  else if i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 then b
  else a + b - 2 * c

private def fixtureDistance (a b c : ℝ) : RootedDistanceArray :=
  fun i j ↦ fixtureMatrix a b c (fixtureIndex i) (fixtureIndex j)

private theorem fixtureValid {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
    IsRootedFourPointArray (fixtureDistance a b c) := by
  have ha := hc.trans hca
  have hb := hc.trans hcb
  have hab : 0 ≤ a + b - 2 * c := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [fixtureDistance, fixtureMatrix]
  · intro i j
    change fixtureMatrix a b c (fixtureIndex i) (fixtureIndex j) =
      fixtureMatrix a b c (fixtureIndex j) (fixtureIndex i)
    generalize fixtureIndex i = i', fixtureIndex j = j'
    fin_cases i' <;> fin_cases j' <;> norm_num [fixtureMatrix]
  · intro i j k l
    change fixtureMatrix a b c (fixtureIndex i) (fixtureIndex j) +
      fixtureMatrix a b c (fixtureIndex k) (fixtureIndex l) ≤
        max (fixtureMatrix a b c (fixtureIndex i) (fixtureIndex k) +
             fixtureMatrix a b c (fixtureIndex j) (fixtureIndex l))
            (fixtureMatrix a b c (fixtureIndex i) (fixtureIndex l) +
             fixtureMatrix a b c (fixtureIndex j) (fixtureIndex k))
    generalize fixtureIndex i = i', fixtureIndex j = j', fixtureIndex k = k',
      fixtureIndex l = l'
    fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> fin_cases l' <;>
      norm_num [fixtureMatrix, le_max_iff] <;> first | linarith | left; linarith | right; linarith

private def fixture {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
    RootedFourPointArray :=
  ⟨fixtureDistance a b c, fixtureValid hc hca hcb⟩

private theorem fixture_distances {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    (j k : ℕ) :
    let A := fixture hc hca hcb
    dist (rootedArcRoot A) (rootedLabelPoint A (some 0)) = a ∧
    dist (rootedArcRoot A) (rootedPositiveLabels A k) = b ∧
    dist (rootedLabelPoint A (some 0)) (rootedPositiveLabels A k) = a + b - 2 * c ∧
    dist (rootedPositiveLabels A j) (rootedPositiveLabels A k) = 0 := by
  simp only [rootedArcRoot, rootedPositiveLabels, dist_rootedLabelPoint]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fixture_commonArc {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 b) :
    let A := fixture hc hca hcb
    rootedArcPoint A (some 0) (s := s) hs = rootedArcPoint A (some 1) (s := t) ht ↔
      s = t ∧ s ≤ c := by
  let A := fixture hc hca hcb
  have hs' : s ∈ Icc 0 (A.height (some 0)) := hs
  have ht' : t ∈ Icc 0 (A.height (some 1)) := ht
  have hb : A.branchHeight (some 0) (some 1) = c := by
    change (a + b - (a + b - 2 * c)) / 2 = c
    ring
  exact (rootedArcPoint_eq_iff A (some 0) (some 1) hs' ht').trans (by rw [hb])

example {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 b) :
    let A := fixture le_rfl ha hb
    rootedArcPoint A (some 0) (s := s) hs = rootedArcPoint A (some 1) (s := t) ht ↔
      s = t ∧ s ≤ 0 :=
  fixture_commonArc le_rfl ha hb hs ht

example {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 b) :
    let A := fixture (le_min ha hb) (min_le_left _ _) (min_le_right _ _)
    rootedArcPoint A (some 0) (s := s) hs = rootedArcPoint A (some 1) (s := t) ht ↔ s = t := by
  simpa only [and_iff_left_of_imp (fun h : s = t ↦ le_min hs.2 (h ▸ ht.2))]
    using fixture_commonArc (le_min ha hb) (min_le_left _ _) (min_le_right _ _) hs ht

example {b : ℝ} (hb : 0 ≤ b) :
    dist (rootedArcRoot (fixture le_rfl le_rfl hb))
      (rootedLabelPoint (fixture le_rfl le_rfl hb) (some 0)) = 0 :=
  (fixture_distances le_rfl le_rfl hb 0 0).1

example {a : ℝ} (ha : 0 ≤ a) :
    dist (rootedArcRoot (fixture le_rfl ha le_rfl))
      (rootedPositiveLabels (fixture le_rfl ha le_rfl) 0) = 0 :=
  (fixture_distances le_rfl ha le_rfl 0 0).2.1

example {b t : ℝ} (hb : 0 ≤ b) (ht : t ∈ Icc 0 b) :
    let A := fixture le_rfl le_rfl hb
    rootedArcPoint A (some 0) (s := 0) ⟨le_rfl, le_rfl⟩ =
      rootedArcPoint A (some 1) (s := t) ht ↔ t = 0 := by
  simpa only [le_refl, and_true, eq_comm (a := (0 : ℝ))] using
    fixture_commonArc le_rfl le_rfl hb (s := 0) ⟨le_rfl, le_rfl⟩ ht

example {a s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc 0 a) :
    let A := fixture le_rfl ha le_rfl
    rootedArcPoint A (some 0) (s := s) hs =
      rootedArcPoint A (some 1) (s := 0) ⟨le_rfl, le_rfl⟩ ↔ s = 0 := by
  exact (fixture_commonArc le_rfl ha le_rfl hs (t := 0) ⟨le_rfl, le_rfl⟩).trans
    (and_iff_left_of_imp (fun h : s = 0 ↦ h.le))

example {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
    IsRealTree (RootedArcCompletion (fixture hc hca hcb)) :=
  isRealTree_rootedArcCompletion _

example : IsRealTree (RootedArcCompletion (fixture (a := 2) (b := 3) (c := 1)
    (by norm_num) (by norm_num) (by norm_num))) :=
  isRealTree_rootedArcCompletion _

private theorem fixture_positive_eq {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    (j k : ℕ) :
    rootedPositiveLabels (fixture hc hca hcb) j = rootedPositiveLabels (fixture hc hca hcb) k :=
  eq_of_dist_eq_zero (fixture_distances hc hca hcb j k).2.2.2

private theorem fixture_limit {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
    Tendsto (rootedEmpiricalPrefix (fixture hc hca hcb)) atTop
      (𝓝 (diracProba (rootedPositiveLabels (fixture hc hca hcb) 0))) := by
  have he (n : ℕ) : rootedEmpiricalPrefix (fixture hc hca hcb) n =
      diracProba (rootedPositiveLabels (fixture hc hca hcb) 0) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [rootedEmpiricalPrefix_toMeasure]
    simp only [fixture_positive_eq hc hca hcb _ 0, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
    rw [ENNReal.inv_mul_cancel (by positivity) (by simp), one_smul]
    rfl
  have hf : rootedEmpiricalPrefix (fixture hc hca hcb) =
      fun _ ↦ diracProba (rootedPositiveLabels (fixture hc hca hcb) 0) := funext he
  rw [hf]
  exact tendsto_const_nhds

example {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
    RootedEmpiricalConverges (fixtureDistance a b c) :=
  ⟨fixtureValid hc hca hcb, _, fixture_limit hc hca hcb⟩

private def collapsedArray : RootedFourPointArray := fixture le_rfl le_rfl le_rfl

private theorem collapsedSubsingleton : Subsingleton (RootedArcCompletion collapsedArray) := by
  have heq : ∀ x : RootedArcCompletion collapsedArray, x = rootedArcRoot collapsedArray := by
    apply isClosed_property (denseRange_rootedArcToCompletion collapsedArray)
      (isClosed_eq continuous_id continuous_const)
    rintro ⟨⟨i, s⟩, hs⟩
    have hh : collapsedArray.height i = 0 := by
      change fixtureDistance 0 0 0 none i = 0
      cases i with
      | none => rfl
      | some n => cases n <;> rfl
    have hzero : s = 0 := le_antisymm (hs.2.trans_eq hh) hs.1
    subst s
    apply (rootedArcPoint_eq_iff collapsedArray i none hs
      (s := 0) (t := 0) ⟨le_rfl, collapsedArray.height_nonneg none⟩).mpr
    exact ⟨rfl, (collapsedArray.branchHeight_mem i none).1⟩
  exact ⟨fun x y ↦ (heq x).trans (heq y).symm⟩

private theorem fixture_density_iff {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
    RootedPositiveLabelDense (fixtureDistance a b c) ↔ a = 0 ∧ b = 0 := by
  constructor
  · rintro ⟨h, hd⟩
    let A := fixture hc hca hcb
    change DenseRange (rootedPositiveLabels A) at hd
    have hconst : range (rootedPositiveLabels A) ⊆ {rootedPositiveLabels A 0} := by
      rintro _ ⟨j, rfl⟩
      exact fixture_positive_eq hc hca hcb j 0
    have hall (x : RootedArcCompletion A) : x = rootedPositiveLabels A 0 :=
      closure_minimal hconst isClosed_singleton (hd x)
    have h := fixture_distances hc hca hcb 0 0
    exact ⟨by rw [← h.1, hall (rootedArcRoot A), hall (rootedLabelPoint A (some 0)),
                dist_self],
      by rw [← h.2.1, hall (rootedArcRoot A), dist_self]⟩
  · rintro ⟨rfl, rfl⟩
    have hzero : c = 0 := le_antisymm hca hc
    subst c
    let _ := collapsedSubsingleton
    have hs : Function.Surjective (rootedPositiveLabels collapsedArray) :=
      fun x ↦ ⟨0, Subsingleton.elim _ x⟩
    exact ⟨fixtureValid hc hca hcb, hs.denseRange⟩

private noncomputable def singletonClass : RootedMeasuredGHSpace.{0} := by
  letI : MeasurableSpace (ULift.{0} PUnit.{1}) := borel _
  letI : BorelSpace (ULift.{0} PUnit.{1}) := ⟨rfl⟩
  exact toRootedMeasuredGHSpace
    ⟨CompactMeasuredSpace.of _ (diracProba (ULift.up PUnit.unit)), ULift.up PUnit.unit⟩

example {a b c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (h : 0 < a ∨ 0 < b) :
    rootedSampledReconstruction (fixtureDistance a b c) = singletonClass := by
  apply rootedSampledReconstruction_of_not_good
  intro hg
  obtain ⟨ha, hb⟩ := (fixture_density_iff hc hca hcb).mp hg.2.1
  rcases h with h | h <;> simp_all

example : rootedSampledReconstruction (fixtureDistance 0 0 0) = singletonClass := by
  let _ := collapsedSubsingleton
  let _ : MeasurableSpace (ULift.{0} PUnit.{1}) := borel _
  let _ : BorelSpace (ULift.{0} PUnit.{1}) := ⟨rfl⟩
  have hcompact : CompactSpace (RootedArcCompletion collapsedArray) := inferInstance
  have hg : RootedReconstructionGood (fixtureDistance 0 0 0) :=
    ⟨⟨collapsedArray.isFourPoint, hcompact⟩,
      (fixture_density_iff le_rfl le_rfl le_rfl).mpr ⟨rfl, rfl⟩,
      ⟨collapsedArray.isFourPoint, _, fixture_limit le_rfl le_rfl le_rfl⟩⟩
  rw [rootedSampledReconstruction_of_good hg collapsedArray.isFourPoint _
    (fixture_limit le_rfl le_rfl le_rfl)]
  apply (RootedMeasuredGHSpace.toRootedMeasuredGHSpace_eq_iff _ _).mpr
  let e : ULift.{0} (RootedArcCompletion collapsedArray) ≃ᵢ ULift.{0} PUnit.{1} :=
    { toFun := fun _ ↦ ULift.up PUnit.unit
      invFun := fun _ ↦ ULift.up (rootedArcRoot collapsedArray)
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      isometry_toFun := isometry_subsingleton }
  refine ⟨e, ?_, rfl⟩
  change Measure.map (fun _ : ULift.{0} (RootedArcCompletion collapsedArray) ↦
      (ULift.up PUnit.unit : ULift.{0} PUnit.{1}))
    ((diracProba (rootedPositiveLabels collapsedArray 0)).map ULift.up : Measure _) =
      Measure.dirac (ULift.up PUnit.unit)
  rw [Measure.map_const, measure_univ, one_smul]

example : rootedEmpiricalMeasure 0 (fun _ : ℕ ↦ (0 : ℝ)) = 0 := by simp

example : rootedEmpiricalPrefix collapsedArray 0 =
    diracProba (rootedLabelPoint collapsedArray (some 1)) := by
  exact rootedEmpiricalPrefix_zero collapsedArray

noncomputable example (A : RootedFourPointArray) : ProbabilityMeasure (RootedArcCompletion A) :=
  diracProba (rootedArcRoot A)

example : Measurable (fun v : ℕ → unitInterval ↦
    rootedSampledReconstruction.{0} (rootedSampledDistanceArray 0 1 v)) :=
  measurable_rootedSampledReconstruction.comp
    (measurable_rootedSampledDistanceArray 0 1)

example : MeasurableSet {v : ℕ → unitInterval |
    RootedReconstructionGood (rootedSampledDistanceArray 0 1 v)} :=
  measurableSet_rootedReconstructionGood.preimage
    (measurable_rootedSampledDistanceArray 0 1)

private theorem real_fourPoint : FourPoint ℝ := by
  intro x y z w
  have hneg (t : ℝ) : -t ≤ |t| := by simpa only [abs_neg] using le_abs_self (-t)
  simp only [Real.dist_eq]
  rw [le_max_iff]
  rcases le_total x y with hxy | hyx <;> rcases le_total z w with hzw | hwz
  · right
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (sub_nonpos.mpr hzw)]
    linarith only [hneg (x - w), le_abs_self (y - z)]
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hwz)]
    linarith only [hneg (x - z), le_abs_self (y - w)]
  · left
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonpos (sub_nonpos.mpr hzw)]
    linarith only [le_abs_self (x - z), hneg (y - w)]
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (sub_nonneg.mpr hwz)]
    linarith only [le_abs_self (x - w), hneg (y - z)]

private theorem interval_fourPoint : FourPoint unitInterval :=
  fun x y z w ↦ real_fourPoint x.val y.val z.val w.val

private theorem interval_realTree : IsRealTree unitInterval := by
  apply isRealTree_of_fourPoint interval_fourPoint
  intro x y
  let m : unitInterval :=
    ⟨(x.val + y.val) / 2, by
      exact ⟨by linarith [x.property.1, y.property.1],
        by linarith [x.property.2, y.property.2]⟩⟩
  refine ⟨m, ?_, ?_⟩
  · change |x.val - (x.val + y.val) / 2| = |x.val - y.val| / 2
    rw [show x.val - (x.val + y.val) / 2 = (x.val - y.val) / 2 by ring, abs_div]
    norm_num
  · change |(x.val + y.val) / 2 - y.val| = |x.val - y.val| / 2
    rw [show (x.val + y.val) / 2 - y.val = (x.val - y.val) / 2 by ring, abs_div]
    norm_num

private noncomputable def intervalLaw : ProbabilityMeasure unitInterval :=
  ⟨volume, inferInstance⟩

private theorem intervalOpenPos : intervalLaw.toMeasure.IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨x, hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let d : ℝ := min (ε / 2) (1 / 2)
  have hdpos : 0 < d := lt_min (by positivity) (by norm_num)
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have hdhalf : d ≤ 1 / 2 := min_le_right _ _
  change (volume : Measure unitInterval) U ≠ 0
  apply ne_of_gt
  by_cases hxhalf : x.val ≤ 1 / 2
  · let y : unitInterval := ⟨x.val + d,
      ⟨by linarith [x.property.1], by linarith⟩⟩
    have hsub : Icc x y ⊆ U := by
      intro z hz
      apply hball
      change |z.val - x.val| < ε
      have h₁ : x.val ≤ z.val := hz.1
      have h₂ : z.val ≤ x.val + d := hz.2
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith
    have hpos : 0 < (volume : Measure unitInterval) (Icc x y) := by
      rw [unitInterval.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by change 0 < x.val + d - x.val; linarith)
    exact hpos.trans_le (measure_mono hsub)
  · let y : unitInterval := ⟨x.val - d,
      ⟨by linarith, by linarith [x.property.2]⟩⟩
    have hsub : Icc y x ⊆ U := by
      intro z hz
      apply hball
      change |z.val - x.val| < ε
      have h₁ : x.val - d ≤ z.val := hz.1
      have h₂ : z.val ≤ x.val := hz.2
      rw [abs_of_nonpos (sub_nonpos.mpr h₂)]
      linarith
    have hpos : 0 < (volume : Measure unitInterval) (Icc y x) := by
      rw [unitInterval.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by change 0 < x.val - (x.val - d); linarith)
    exact hpos.trans_le (measure_mono hsub)

private noncomputable def intervalSamples : ℕ → unitInterval
  | 0 => ⟨1 / 2, by constructor <;> norm_num⟩
  | _ + 1 => 0

example :
    let hD := isRootedFourPointArray_rootedSampledDistanceArray interval_fourPoint
      (0 : unitInterval) 1 intervalSamples
    let A : RootedFourPointArray := ⟨_, hD⟩
    rootedLabelPoint A (some 0) ≠ rootedLabelPoint A (some 1) ∧
    rootedLabelPoint A (some 1) ≠ rootedLabelPoint A (some 2) ∧
    rootedEmpiricalPrefix A 0 = diracProba (rootedLabelPoint A (some 1)) ∧
    rootedEmpiricalLaw 1 (fun k ↦ rootedLabelPoint A (some k)) =
      diracProba (rootedLabelPoint A (some 1)) := by
  let hD := isRootedFourPointArray_rootedSampledDistanceArray interval_fourPoint
    (0 : unitInterval) 1 intervalSamples
  let A : RootedFourPointArray := ⟨_, hD⟩
  have hne (i j : RootedSampleLabel) (h : A.distance i j ≠ 0) :
      rootedLabelPoint A i ≠ rootedLabelPoint A j := by
    intro he
    apply h
    rw [← dist_rootedLabelPoint, he, dist_self]
  refine ⟨hne _ _ ?_, hne _ _ ?_, rootedEmpiricalPrefix_zero _,
    rootedEmpiricalLaw_one _⟩
  · change |(1 : ℝ) - 1 / 2| ≠ 0
    norm_num
  · change |(1 / 2 : ℝ) - 0| ≠ 0
    norm_num

example :
    ∃ (v : ℕ → unitInterval) (hD : IsRootedFourPointArray (rootedSampledDistanceArray 0 1 v)),
      let A : RootedFourPointArray := ⟨_, hD⟩
      ∃ e : RootedArcCompletion A ≃ᵢ unitInterval,
        IsRealTree (RootedArcCompletion A) ∧
        e (rootedArcRoot A) = 0 ∧ e (rootedLabelPoint A (some 0)) = 1 ∧
        dist (rootedArcRoot A) (rootedLabelPoint A (some 0)) = 1 ∧
        RootedReconstructionGood (rootedSampledDistanceArray 0 1 v) ∧
        rootedSampledReconstruction.{0} (rootedSampledDistanceArray 0 1 v) =
          toRootedMeasuredGHSpace
            ⟨@CompactMeasuredSpace.of unitInterval _ ⟨0⟩ _ _ _ intervalLaw,
              (0 : unitInterval)⟩ := by
  let _ := intervalOpenPos
  obtain ⟨v, hmarked, hclass⟩ := ((ae_rootedSampledReconstruction_marked_recovery intervalLaw
    0 1 interval_realTree).and (ae_rootedSampledReconstruction_recovery intervalLaw
    0 1 interval_realTree)).exists
  obtain ⟨hD, ν, e, hlim, hmap, he⟩ := hmarked
  let h := isRootedFourPointArray_rootedSampledDistanceArray interval_fourPoint 0 1 v
  refine ⟨v, h, e, isRealTree_rootedArcCompletion _, he none, he (some 0), ?_, hclass⟩
  rw [dist_rootedArcRoot_sampledMark]
  change |(0 : ℝ) - 1| = 1
  norm_num

example :
    letI : MeasurableSpace PUnit.{1} := borel _
    letI : BorelSpace PUnit.{1} := ⟨rfl⟩
    let μ := diracProba PUnit.unit
    ∃ (v : ℕ → PUnit.{1})
      (hD : IsRootedFourPointArray (rootedSampledDistanceArray PUnit.unit PUnit.unit v)),
      let A : RootedFourPointArray := ⟨_, hD⟩
      ∃ e : RootedArcCompletion A ≃ᵢ PUnit.{1},
        IsRealTree (RootedArcCompletion A) ∧
        dist (rootedArcRoot A) (rootedLabelPoint A (some 0)) = 0 ∧
        e (rootedArcRoot A) = e (rootedLabelPoint A (some 0)) ∧
        RootedReconstructionGood (rootedSampledDistanceArray PUnit.unit PUnit.unit v) ∧
        rootedSampledReconstruction.{0} (rootedSampledDistanceArray PUnit.unit PUnit.unit v) =
          toRootedMeasuredGHSpace ⟨CompactMeasuredSpace.of PUnit.{1} μ, PUnit.unit⟩ := by
  let _ : MeasurableSpace PUnit.{1} := borel _
  let _ : BorelSpace PUnit.{1} := ⟨rfl⟩
  let μ := diracProba PUnit.unit
  let _ : μ.toMeasure.IsOpenPosMeasure := ⟨fun U _ hne ↦ by
    obtain ⟨x, hx⟩ := hne
    have hx' : PUnit.unit ∈ U := Subsingleton.elim x PUnit.unit ▸ hx
    simp [μ, diracProba_toMeasure_apply_of_mem hx']⟩
  have h4 : FourPoint PUnit.{1} := by
    intro x y z w
    simp [Subsingleton.elim y x, Subsingleton.elim z x, Subsingleton.elim w x]
  have ht : IsRealTree PUnit.{1} := isRealTree_of_fourPoint h4 (by
    intro x y
    cases x
    cases y
    exact ⟨PUnit.unit, by simp, by simp⟩)
  obtain ⟨v, hmarked, hclass⟩ := ((ae_rootedSampledReconstruction_marked_recovery μ
    PUnit.unit PUnit.unit ht).and (ae_rootedSampledReconstruction_recovery μ
    PUnit.unit PUnit.unit ht)).exists
  obtain ⟨hD, ν, e, hlim, hmap, he⟩ := hmarked
  refine ⟨v, hD, e, isRealTree_rootedArcCompletion _, ?_,
    (he none).trans (he (some 0)).symm, hclass⟩
  rw [dist_rootedArcRoot_sampledMark, dist_self]

end BGW.MetricMeasure
