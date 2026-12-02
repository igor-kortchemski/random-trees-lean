/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.PoissonRandomMeasure
public import BGW.Probability.NNRealLebesgue
public import BGW.Fragmentation.FiniteCuts
public import BGW.ContinuumTrees.LengthMeasure
public import BGW.Probability.PoissonCharacterizationBasic

/-!
Finite-span Poisson cut intensities on strict stick interiors, deterministic conversion from
finite timestamped enumerations to cut families, and their coherent one-step restriction.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory BigOperators

namespace BGW.Fragmentation

open BGW.ContinuumTrees.RealTree BGW.Fragmentation.FiniteCuts BGW.Probability
open BGW.MetricMeasure

/-- Length on nonnegative time, as the fragmentation alias of the shared `lebNN` measure.
This is not a global measure-space instance or a second definition of the measure. -/
noncomputable def nnrealTimeMeasure : Measure ℝ≥0 :=
  lebNN

/-- The nonnegative-time measure of `(0,T]` is `T`, including zero mass at `T = 0`. -/
theorem nnrealTimeMeasure_Ioc (T : ℝ≥0) :
    nnrealTimeMeasure (Ioc 0 T) = (T : ℝ≥0∞) := by
  rw [nnrealTimeMeasure, lebNN_Ioc, tsub_zero]

/-- Length intensity on the strict interiors of the sticks of an `(n+1)`-point sampled-distance
matrix `D`. There are exactly `n` sticks, indexed by `i : Fin n`; the sum runs over these `n` sticks
only, not over `Fin (n+1)`. Natural-number indices are universal across successive spans. -/
noncomputable def stickIntensity {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Measure (ℕ × ℝ) :=
  ∑ i : Fin n, (Measure.dirac (i : ℕ)).prod (volume.restrict (Ioo 0 (stickLength D i)))

/-- The total stick intensity sums nonnegative lengths over the `n` sticks `i : Fin n` of the
`(n+1)`-point matrix `D`, not over `Fin (n+1)`. Nonpositive lengths contribute zero. -/
theorem stickIntensity_univ {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) :
    stickIntensity D univ = ∑ i : Fin n, ENNReal.ofReal (stickLength D i) := by
  rw [stickIntensity, Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← univ_prod_univ, Measure.prod_prod]
  simp [Real.volume_Ioo]

/-- Time-length intensity for cuts on the finite sticks up to nonnegative time `T`. -/
noncomputable def timeLengthIntensity {n : ℕ} (T : ℝ≥0)
    (D : Fin (n + 1) → Fin (n + 1) → ℝ) : Measure (ℝ≥0 × (ℕ × ℝ)) :=
  (lebNN.restrict (Ioc 0 T)).prod (stickIntensity D)

/-- The total time-length intensity is `T` times the sum of nonnegative lengths over the `n`
sticks `i : Fin n` of the `(n+1)`-point matrix `D`, not over `Fin (n+1)`. -/
theorem timeLengthIntensity_univ {n : ℕ} (T : ℝ≥0)
    (D : Fin (n + 1) → Fin (n + 1) → ℝ) :
    timeLengthIntensity T D univ =
      (T : ℝ≥0∞) * ∑ i : Fin n, ENNReal.ofReal (stickLength D i) := by
  let _ : IsFiniteMeasure (stickIntensity D) :=
    ⟨by rw [stickIntensity_univ]; exact ENNReal.sum_lt_top.2 fun i hi => ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure (lebNN.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, lebNN_Ioc]; simp⟩
  rw [timeLengthIntensity, ← univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, lebNN_Ioc, tsub_zero, stickIntensity_univ]

private lemma stickIntensity_restrict_old {n : ℕ}
    (D : Fin (n + 2) → Fin (n + 2) → ℝ) :
    (stickIntensity D).restrict {p | p.1 < n} = stickIntensity (restrictMatrix D) := by
  classical
  let B : Set (ℕ × ℝ) := {p | p.1 < n}
  have hB : B = Iio n ×ˢ univ := by ext p; simp [B]
  have hBm : MeasurableSet B := measurableSet_lt measurable_fst measurable_const
  change (stickIntensity D).restrict B = stickIntensity (restrictMatrix D)
  unfold stickIntensity
  rw [← Measure.sum_fintype, Measure.restrict_sum _ hBm, Measure.sum_fintype]
  simp only [hB, ← Measure.prod_restrict (Iio n) univ,
    restrict_dirac, Measure.restrict_univ]
  rw [Fin.sum_univ_castSucc]
  simp [stickLength_restrictMatrix]

/-- Restricting the larger-span intensity to old natural stick indices gives exactly the intensity
of the restricted matrix, with no newest-stick junk branch. -/
theorem timeLengthIntensity_restrict_old {n : ℕ} (T : ℝ≥0)
    (D : Fin (n + 2) → Fin (n + 2) → ℝ) :
    (timeLengthIntensity T D).restrict {p | p.2.1 < n} =
      timeLengthIntensity T (restrictMatrix D) := by
  let B : Set (ℕ × ℝ) := {p | p.1 < n}
  have hB : {p : ℝ≥0 × (ℕ × ℝ) | p.2.1 < n} = univ ×ˢ B := by ext p; simp [B]
  rw [timeLengthIntensity, timeLengthIntensity, hB]
  change ((lebNN.restrict (Ioc 0 T)).prod (stickIntensity D)).restrict (univ ×ˢ B) = _
  let _ : IsFiniteMeasure (stickIntensity D) :=
    ⟨by rw [stickIntensity_univ]; exact ENNReal.sum_lt_top.2 fun i hi => ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure (lebNN.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, lebNN_Ioc]; simp⟩
  rw [← Measure.prod_restrict univ B]
  simp only [Measure.restrict_univ]
  congr 1
  exact stickIntensity_restrict_old D

/-- Convert a finite timestamped enumeration to a finite cut family. Time is ignored. Points with
stick index at least `n`, or offset outside `(0, stickLength D k)`, are discarded by
`cutFamilyOfOffsets`; taking a finset collapses multiplicities only after retention in
the measure. -/
noncomputable def cutsOfPoints {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (points : List (ℝ≥0 × (ℕ × ℝ))) : CutFamily D := by
  classical
  exact cutFamilyOfOffsets D fun k =>
    ((points.filter fun p => p.2.1 = (k : ℕ)).map fun p => p.2.2).toFinset

/-- Filtering a larger-span enumeration to old natural stick indices gives exactly the deterministic
one-step cut-family restriction, pointwise and including zero-length sticks. -/
theorem cutsOfPoints_restrict {n : ℕ} (D : Fin (n + 2) → Fin (n + 2) → ℝ)
    (points : List (ℝ≥0 × (ℕ × ℝ))) :
    cutsOfPoints (restrictMatrix D) (points.filter fun p => p.2.1 < n) =
      restrictCutFamily (cutsOfPoints D points) := by
  classical
  funext k
  ext c
  rw [mem_restrictCutFamily]
  constructor
  · intro hc
    have hoff := (mem_cutFamilyOfOffsets c).mp hc
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hoff
    obtain ⟨p, ⟨⟨hp, hold⟩, hk⟩, hpu⟩ := hoff
    let d : StickCut D k.castSucc :=
      ⟨c.offset, c.offset_pos, by rw [← stickLength_restrictMatrix]; exact c.offset_lt_length⟩
    refine ⟨d, ?_, ?_⟩
    · apply (mem_cutFamilyOfOffsets d).mpr
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨p, ⟨hp, by simpa [Fin.val_castSucc] using hk⟩, hpu⟩
    · apply StickCut.ext
      rfl
  · rintro ⟨d, hd, rfl⟩
    have hoff := (mem_cutFamilyOfOffsets d).mp hd
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hoff
    obtain ⟨p, ⟨hp, hk⟩, hpu⟩ := hoff
    apply (mem_cutFamilyOfOffsets (restrictStickCut d)).mpr
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter,
      restrictStickCut_offset]
    have hk' : p.2.1 = (k : ℕ) := by simpa using hk
    refine ⟨p, ⟨⟨hp, ?_⟩, ?_⟩, hpu⟩
    · simp [hk', k.is_lt]
    · simpa [Fin.val_castSucc] using hk

private lemma timeLengthIntensity_finite {n : ℕ} (T : ℝ≥0)
    (D : Fin (n + 1) → Fin (n + 1) → ℝ) :
    timeLengthIntensity T D univ < ⊤ := by
  rw [timeLengthIntensity_univ]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top)

private lemma natCount_dirac_sum {M : Type*} [MeasurableSpace M] {l : ℕ}
    (x : Fin l → ℝ≥0 × M) {A : Set (ℝ≥0 × M)} [DecidablePred fun i => x i ∈ A]
    (hA : MeasurableSet A) :
    natCount (∑ i, Measure.dirac (x i)) A = (Finset.univ.filter fun i => x i ∈ A).card := by
  have hmass : (∑ i, Measure.dirac (x i)) A =
      ((Finset.univ.filter fun i => x i ∈ A).card : ℝ≥0∞) := by
    rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x i ∈ A <;> simp [Measure.dirac_apply' _ hA, hi]
  simp [natCount, hmass]

/-- Construct finite-span Poisson cuts and their one-step predecessor on one probability space.
The total count has Poisson rate `T` times the sum of nonnegative lengths of the `n+1` sticks
`i : Fin (n+1)` of the `(n+2)`-point matrix `D`. The larger measure restricts to the old PRM and
filtering its list gives the old cut family. That final pointwise conjunct is the preceding
`cutsOfPoints_restrict` theorem instantiated at the constructed enumeration. -/
theorem exists_finitePoissonCuts {n : ℕ} (T : ℝ≥0)
    (D : Fin (n + 2) → Fin (n + 2) → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ)))
      (points : Ω → Σ k : ℕ, Fin k → ℝ≥0 × (ℕ × ℝ)),
      Measurable points ∧ IsPoissonRandomMeasure P ξ (timeLengthIntensity T D) ∧
      (∀ᵐ ω ∂P, ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i)) ∧
      (∀ᵐ ω ∂P, ξ ω univ < ⊤) ∧
      P.map (fun ω => natCount (ξ ω) univ) =
        poissonMeasure (T * ∑ i : Fin (n + 1), (stickLength D i).toNNReal) ∧
      IsPoissonRandomMeasure P (fun ω => (ξ ω).restrict {p | p.2.1 < n})
        (timeLengthIntensity T (restrictMatrix D)) ∧
      (∀ᵐ ω ∂P, (ξ ω).restrict {p | p.2.1 < n} =
        ∑ i : Fin (points ω).1,
          if ((points ω).2 i).2.1 < n then Measure.dirac ((points ω).2 i) else 0) ∧
      ∀ ω, cutsOfPoints (restrictMatrix D)
          ((List.ofFn (points ω).2).filter fun p => p.2.1 < n) =
        restrictCutFamily (cutsOfPoints D (List.ofFn (points ω).2)) := by
  let _ : IsFiniteMeasure (timeLengthIntensity T D) := ⟨timeLengthIntensity_finite T D⟩
  obtain ⟨Ω, mΩ, P, hP, ξ, points, hm, hξ, hpoints⟩ :=
    exists_isPoissonRandomMeasure (timeLengthIntensity T D)
  let B : Set (ℝ≥0 × (ℕ × ℝ)) := {p | p.2.1 < n}
  have hB : MeasurableSet B := measurableSet_lt
    (measurable_fst.comp measurable_snd) measurable_const
  refine ⟨Ω, mΩ, P, hP, ξ, points, hm, hξ, hpoints, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hpoints] with ω hω
    rw [hω, Measure.coe_finsetSum, Finset.sum_apply]
    simp
  · have h := hξ.poisson univ MeasurableSet.univ (timeLengthIntensity_finite T D)
    rw [timeLengthIntensity_univ, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe,
      ENNReal.toNNReal_sum (fun i _ => ENNReal.ofReal_ne_top)] at h
    simpa only [natCount, ENNReal.ofReal, ENNReal.toNNReal_coe] using h
  · simpa only [B, timeLengthIntensity_restrict_old] using hξ.restrict hB
  · classical
    filter_upwards [hpoints] with ω hω
    rw [hω, ← Measure.sum_fintype, Measure.restrict_sum _ hB, Measure.sum_fintype]
    simp_rw [restrict_dirac' hB]
    rfl
  · exact fun ω => cutsOfPoints_restrict D (List.ofFn (points ω).2)

private lemma cutDistance_zero_offset {X : Type*} [MetricSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) {i : Fin n} (c : StickCut (distanceMatrix (n + 1) x) i)
    (j : Fin (n + 1)) (hz : cutDistanceToSample c j = 0) :
    c.offset = dist (x i.succ) (x j) := by
  let a := dist (x 0) (x i.succ)
  let r := dist (x 0) (x j)
  let s := dist (x i.succ) (x j)
  change (a - c.offset) + r - 2 * min (a - c.offset) ((a + r - s) / 2) = 0 at hz
  have hg : (a + r - s) / 2 ≤ r := by
    have h := Metric.gromovProduct_le_dist_right (x 0) (x i.succ) (x j)
    simpa only [a, r, s, Metric.gromovProduct_eq] using h
  have hm₁ := min_le_left (a - c.offset) ((a + r - s) / 2)
  have hm₂ := min_le_right (a - c.offset) ((a + r - s) / 2)
  have hr : a - c.offset = r := by linarith
  have hgr : a - c.offset ≤ (a + r - s) / 2 := by linarith
  linarith

private lemma probabilityMeasure_of_isPoissonRandomMeasure {Ω M : Type*}
    [MeasurableSpace Ω] [MeasurableSpace M] {P : Measure Ω} {ξ : Ω → Measure M}
    {η : Measure M} (hξ : IsPoissonRandomMeasure P ξ η) : IsProbabilityMeasure P := by
  have h := hξ.poisson ∅ MeasurableSet.empty (by simp)
  have hu := congrArg (fun μ : Measure ℕ => μ univ) h
  exact ⟨by simpa [Measure.map_const] using hu⟩

private lemma timeLengthIntensity_offsets_null {n : ℕ} {T : ℝ≥0}
    {D : Fin (n + 1) → Fin (n + 1) → ℝ} (U : Finset ℝ) :
    timeLengthIntensity T D {p | p.2.2 ∈ U} = 0 := by
  let _ : IsFiniteMeasure (stickIntensity D) :=
    ⟨by rw [stickIntensity_univ]; exact ENNReal.sum_lt_top.2 fun i hi => ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure (lebNN.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, lebNN_Ioc]; simp⟩
  have hU : MeasurableSet {u : ℝ | u ∈ U} := U.measurableSet
  have hstick : stickIntensity D {p | p.2 ∈ U} = 0 := by
    rw [show {p : ℕ × ℝ | p.2 ∈ U} = univ ×ˢ {u | u ∈ U} by ext; simp]
    rw [stickIntensity, Measure.coe_finsetSum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Measure.prod_prod]
    have hvol : volume ({u : ℝ | u ∈ U} ∩ Ioo 0 (stickLength D i)) = 0 :=
      (U.finite_toSet.subset inter_subset_left).measure_zero volume
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (mem_univ _),
      Pi.one_apply, one_mul, Measure.restrict_apply hU]
    exact hvol
  rw [show {p : ℝ≥0 × (ℕ × ℝ) | p.2.2 ∈ U} =
    univ ×ˢ {p : ℕ × ℝ | p.2 ∈ U} by ext; simp]
  rw [timeLengthIntensity]
  rw [Measure.prod_prod, hstick, mul_zero]

private lemma ae_no_points_in {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Type*} [MeasurableSpace M] {η : Measure (ℝ≥0 × M)}
    {ξ : Ω → Measure (ℝ≥0 × M)} {points : Ω → Σ k : ℕ, Fin k → ℝ≥0 × M}
    (hξ : IsPoissonRandomMeasure P ξ η)
    (hpoints : ∀ᵐ ω ∂P,
      ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i))
    {B : Set (ℝ≥0 × M)} (hB : MeasurableSet B) (hzero : η B = 0) :
    ∀ᵐ ω ∂P, ∀ i, (points ω).2 i ∉ B := by
  classical
  have hm : Measurable (fun ω => natCount (ξ ω) B) := by
    apply Measurable.nat_floor
    exact ((Measure.measurable_coe hB).comp hξ.measurable).ennreal_toNNReal
  have hlaw : HasLaw (fun ω => natCount (ξ ω) B) (poissonMeasure 0) P := by
    refine ⟨hm.aemeasurable, ?_⟩
    simpa only [natCount, hzero, ENNReal.toNNReal_zero] using
      hξ.poisson B hB (by simp [hzero])
  have hp0 : poissonMeasure 0 = Measure.dirac 0 := by
    apply Measure.ext_iff_singleton.mpr
    intro m
    cases m <;> simp [poissonMeasure_singleton]
  have hNzero : ∀ᵐ ω ∂P, natCount (ξ ω) B = 0 :=
    (hlaw.ae_iff (p := fun m : ℕ => m = 0) Measurable.of_discrete).mpr
      (by rw [hp0, ae_dirac_eq]; exact Filter.eventually_pure.mpr rfl)
  filter_upwards [hpoints, hNzero] with ω hω hNω
  rw [hω, natCount_dirac_sum _ hB, Finset.card_eq_zero] at hNω
  intro i hi
  have hiB : i ∈ Finset.univ.filter (fun j => (points ω).2 j ∈ B) := by simp [hi]
  rw [hNω] at hiB
  exact Finset.notMem_empty i hiB

private lemma poisson_ge_two_le (r : ℝ≥0) :
    poissonMeasure r (Ici 2) ≤ (r : ℝ≥0∞) ^ 2 := by
  have hsingle (n : ℕ) :
      poissonMeasure r {n + 2} ≤ (r : ℝ≥0∞) ^ 2 * poissonMeasure r {n} := by
    simp only [poissonMeasure_singleton]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (show 0 ≤ (r : ℝ) by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ (r : ℝ) ^ 2 by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_add]
    have hle : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (show n ≤ n + 2 by omega)
    calc
      _ ≤ Real.exp (-(r : ℝ)) * ((r : ℝ) ^ n * (r : ℝ) ^ 2) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hle
      _ = _ := by ring
  have hu : (Ici (2 : ℕ)) = ⋃ n : ℕ, ({n + 2} : Set ℕ) := by
    ext k
    simp only [mem_Ici, mem_iUnion, mem_singleton_iff]
    constructor
    · intro hk
      exact ⟨k - 2, by omega⟩
    · rintro ⟨n, rfl⟩
      omega
  have hd : Pairwise (fun i j : ℕ => Disjoint ({i + 2} : Set ℕ) {j + 2}) := by
    intro i j hij
    exact Set.disjoint_singleton.2 (fun h => hij (Nat.add_right_cancel h))
  rw [hu, measure_iUnion hd (fun _ => measurableSet_singleton _)]
  calc
    _ ≤ ∑' n : ℕ, (r : ℝ≥0∞) ^ 2 * poissonMeasure r {n} := ENNReal.tsum_le_tsum hsingle
    _ = _ := by
      have hs : ∑' n : ℕ, poissonMeasure r {n} = 1 := by
        rw [← measure_iUnion (fun _ _ hij => Set.disjoint_singleton.mpr hij)
            (fun _ => measurableSet_singleton _), Set.iUnion_of_singleton, measure_univ]
      rw [ENNReal.tsum_mul_left, hs, mul_one]

private lemma timeLengthIntensity_offset_interval_le {n : ℕ} (T : ℝ≥0)
    (D : Fin (n + 1) → Fin (n + 1) → ℝ) (a b : ℝ) :
    timeLengthIntensity T D {p | p.2.2 ∈ Ico a b} ≤
      (T : ℝ≥0∞) * n * ENNReal.ofReal (b - a) := by
  let _ : IsFiniteMeasure (stickIntensity D) :=
    ⟨by rw [stickIntensity_univ]; exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure (lebNN.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, lebNN_Ioc]; simp⟩
  rw [show {p : ℝ≥0 × (ℕ × ℝ) | p.2.2 ∈ Ico a b} = univ ×ˢ (univ ×ˢ Ico a b) by
    ext p
    simp only [mem_ofPred_eq, Set.mem_prod, mem_univ, true_and]]
  rw [timeLengthIntensity, Measure.prod_prod, Measure.restrict_apply_univ, lebNN_Ioc, tsub_zero,
    stickIntensity, Measure.coe_finsetSum, Finset.sum_apply, mul_assoc]
  gcongr
  calc
    _ ≤ ∑ _ : Fin n, ENNReal.ofReal (b - a) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Measure.prod_prod, Measure.dirac_apply_of_mem (mem_univ _), one_mul,
        Measure.restrict_apply measurableSet_Ico, ← Real.volume_Ico]
      exact measure_mono inter_subset_left
    _ = _ := by simp [nsmul_eq_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Almost surely, a time-length PRM's finite enumeration has distinct projected `(stick, offset)`
pairs. Full timestamped points need not be asserted distinct: distinct timestamps can
share a cut. -/
theorem cuts_simple_ae {n : ℕ} {T : ℝ≥0}
    {D : Fin (n + 1) → Fin (n + 1) → ℝ}
    {ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ))}
    {points : Ω → Σ k : ℕ, Fin k → ℝ≥0 × (ℕ × ℝ)}
    (hξ : IsPoissonRandomMeasure P ξ (timeLengthIntensity T D))
    (hpoints : ∀ᵐ ω ∂P,
      ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i)) :
    ∀ᵐ ω ∂P, ((List.ofFn (points ω).2).map (fun p => p.2)).Nodup := by
  classical
  let _ : IsProbabilityMeasure P := probabilityMeasure_of_isPoissonRandomMeasure hξ
  let η := timeLengthIntensity T D
  let _ : IsFiniteMeasure η := ⟨timeLengthIntensity_finite T D⟩
  let Bad : Set Ω := {ω | ¬Function.Injective (fun i => ((points ω).2 i).2)}
  suffices hbad : P Bad = 0 by
    rw [ae_iff]
    simpa only [← List.ofFn_comp', List.nodup_ofFn] using hbad
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      P Bad ≤ ((T : ℝ≥0∞) * n * η univ) * ENNReal.ofReal δ := by
    let B : ℤ → Set (ℝ≥0 × (ℕ × ℝ)) := fun z => {p | ⌊p.2.2 / δ⌋ = z}
    have hB (z : ℤ) : B z = {p | p.2.2 ∈ Ico ((z : ℝ) * δ) (((z : ℝ) + 1) * δ)} := by
      ext p
      simp [B, Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
    have hmB (z : ℤ) : MeasurableSet (B z) := by
      rw [hB]
      exact measurableSet_Ico.preimage (measurable_snd.comp measurable_snd)
    let E : ℤ → Set Ω := fun z => {ω | 2 ≤ natCount (ξ ω) (B z)}
    have hE (z : ℤ) : P (E z) ≤ (η (B z)) ^ 2 := by
      have hm : Measurable (fun ω => natCount (ξ ω) (B z)) := by
        apply Measurable.nat_floor
        exact ((Measure.measurable_coe (hmB z)).comp hξ.measurable).ennreal_toNNReal
      have h := hξ.poisson (B z) (hmB z) (measure_lt_top η _)
      change P.map (fun ω => natCount (ξ ω) (B z)) = _ at h
      calc
        _ = poissonMeasure (η (B z)).toNNReal (Ici 2) := by
          rw [← h, Measure.map_apply hm measurableSet_Ici]
          rfl
        _ ≤ _ := by
          simpa only [ENNReal.coe_toNNReal (measure_ne_top η _)] using
            poisson_ge_two_le (η (B z)).toNNReal
    have hsub : Bad ⊆ (⋃ z, E z) ∪ {ω | ¬ξ ω =
        ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i)} := by
      intro ω hω
      by_cases hξω : ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i)
      · left
        obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hω
        let z : ℤ := ⌊((points ω).2 i).2.2 / δ⌋
        apply mem_iUnion.mpr
        refine ⟨z, ?_⟩
        change 2 ≤ natCount (ξ ω) (B z)
        rw [hξω, natCount_dirac_sum _ (hmB z)]
        have hset : {i, j} ⊆ Finset.univ.filter (fun k => (points ω).2 k ∈ B z) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · simp [B, z]
          · simp [B, z, congrArg Prod.snd hij]
        simpa [hne] using Finset.card_le_card hset
      · exact Or.inr hξω
    calc
      _ ≤ P (⋃ z, E z) := by
        apply (measure_mono hsub).trans
        simpa only [ae_iff.mp hpoints, add_zero] using
          measure_union_le (μ := P) (⋃ z, E z) {ω | ¬ξ ω =
            ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i)}
      _ ≤ ∑' z, P (E z) := measure_iUnion_le _
      _ ≤ ∑' z, ((T : ℝ≥0∞) * n * ENNReal.ofReal δ) * η (B z) := by
        apply ENNReal.tsum_le_tsum
        intro z
        have hcell : η (B z) ≤ (T : ℝ≥0∞) * n * ENNReal.ofReal δ := by
          rw [hB]
          have hle :=
            timeLengthIntensity_offset_interval_le T D ((z : ℝ) * δ) (((z : ℝ) + 1) * δ)
          rwa [show ((z : ℝ) + 1) * δ - (z : ℝ) * δ = δ by ring] at hle
        exact (hE z).trans ((pow_two _).le.trans (mul_le_mul_left hcell _))
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, mul_right_comm]
        have hmass : (∑' z, η (B z)) ≤ η univ :=
          (tsum_meas_le_meas_iUnion_of_disjoint η hmB (pairwise_disjoint_fiber
            (fun p : ℝ≥0 × (ℕ × ℝ) => ⌊p.2.2 / δ⌋))).trans (measure_mono (subset_univ _))
        exact mul_le_mul_left (mul_le_mul_right hmass _) _
  by_contra hn
  have hpos : 0 < (P Bad).toReal :=
    ENNReal.toReal_pos hn (measure_ne_top _ _)
  let C := (T : ℝ) * n * (η univ).toReal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := (P Bad).toReal / (C + 1)
  have hδ : 0 < δ := div_pos hpos (by positivity)
  have h := ENNReal.toReal_mono (b := ((T : ℝ≥0∞) * n * η univ) * ENNReal.ofReal δ)
    (by finiteness) (hbound δ hδ)
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hδ.le] at h
  change (P Bad).toReal ≤ C * ((P Bad).toReal / (C + 1)) at h
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  nlinarith

/-- Almost surely, valid distinct projected cuts account for the finite total count: the sum of the
per-stick cut cards is the existing `natCount` of the whole point measure. -/
theorem count_cuts {n : ℕ} {T : ℝ≥0} {D : Fin (n + 1) → Fin (n + 1) → ℝ}
    {ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ))}
    {points : Ω → Σ k : ℕ, Fin k → ℝ≥0 × (ℕ × ℝ)}
    (hξ : IsPoissonRandomMeasure P ξ (timeLengthIntensity T D))
    (hpoints : ∀ᵐ ω ∂P,
      ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i)) :
    ∀ᵐ ω ∂P, (∑ k : Fin n, (cutsOfPoints D (List.ofFn (points ω).2) k).card) =
      natCount (ξ ω) univ := by
  classical
  let X := ℝ≥0 × (ℕ × ℝ)
  let V : Set X := ⋃ k : Fin n, univ ×ˢ ({(k : ℕ)} ×ˢ Ioo 0 (stickLength D k))
  have hVm : MeasurableSet V := MeasurableSet.iUnion fun _ =>
    MeasurableSet.univ.prod ((measurableSet_singleton _).prod measurableSet_Ioo)
  have hV : timeLengthIntensity T D Vᶜ = 0 := by
    let W : Set (ℕ × ℝ) := ⋃ k : Fin n, {(k : ℕ)} ×ˢ Ioo 0 (stickLength D k)
    have hVW : Vᶜ = univ ×ˢ Wᶜ := by
      ext p
      have hp : p ∈ V ↔ p.2 ∈ W := by
        constructor
        · intro h
          obtain ⟨k, hk⟩ := mem_iUnion.mp h
          exact mem_iUnion.mpr ⟨k, hk.2⟩
        · intro h
          obtain ⟨k, hk⟩ := mem_iUnion.mp h
          exact mem_iUnion.mpr ⟨k, mem_univ _, hk⟩
      change (¬p ∈ V) ↔ p.1 ∈ (univ : Set ℝ≥0) ∧ ¬p.2 ∈ W
      simp only [hp, mem_univ, true_and]
    let _ : IsFiniteMeasure (stickIntensity D) :=
      ⟨by rw [stickIntensity_univ]; exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top⟩
    let _ : IsFiniteMeasure (lebNN.restrict (Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, lebNN_Ioc]; simp⟩
    rw [hVW, timeLengthIntensity, Measure.prod_prod]
    suffices stickIntensity D Wᶜ = 0 by rw [this, mul_zero]
    rw [stickIntensity, Measure.coe_finsetSum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    let Q : Set (ℕ × ℝ) := {(k : ℕ)} ×ˢ Ioo 0 (stickLength D k)
    have hQm : MeasurableSet Q := (measurableSet_singleton _).prod measurableSet_Ioo
    apply measure_mono_null (compl_subset_compl.mpr (subset_iUnion _ k))
    rw [measure_compl hQm]
    · rw [← univ_prod_univ, Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply_univ,
        Measure.restrict_apply_self]
      simp
    · rw [Measure.prod_prod, Measure.restrict_apply_self]
      simp [Real.volume_Ioo]
  filter_upwards [hpoints, cuts_simple_ae hξ hpoints, ae_no_points_in hξ hpoints hVm.compl hV]
    with ω hω hsimple hvalid
  simp only [← List.ofFn_comp', List.nodup_ofFn] at hsimple
  let x := (points ω).2
  have hv (i) : ∃ k : Fin n, (x i).2.1 = k ∧ (x i).2.2 ∈ Ioo 0 (stickLength D k) := by
    have h : x i ∈ V := not_not.mp (hvalid i)
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    exact ⟨k, hk.2.1, hk.2.2⟩
  let f (i : Fin (points ω).1) : Fin n := (hv i).choose
  have hf (i) : (x i).2.1 = (f i : ℕ) ∧ (x i).2.2 ∈ Ioo 0 (stickLength D (f i)) :=
    (hv i).choose_spec
  have hc (k : Fin n) :
      (Finset.univ.filter fun i => f i = k).card =
        (cutsOfPoints D (List.ofFn x) k).card := by
    let toCut (i : Fin (points ω).1) (hi : i ∈ Finset.univ.filter fun j => f j = k) :
        StickCut D k :=
      ⟨(x i).2.2, (hf i).2.1, (Finset.mem_filter.mp hi).2 ▸ (hf i).2.2⟩
    apply Finset.card_bij toCut
    · intro i hi
      apply (mem_cutFamilyOfOffsets (toCut i hi)).mpr
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨x i, ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩, rfl⟩
      rw [(hf i).1, (Finset.mem_filter.mp hi).2]
    · intro i hi j hj he
      apply hsimple
      apply Prod.ext
      · rw [(hf i).1, (hf j).1, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
      · exact congrArg StickCut.offset he
    · intro c hcm
      have hoff := (mem_cutFamilyOfOffsets c).mp hcm
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hoff
      obtain ⟨p, ⟨hp, hk⟩, hu⟩ := hoff
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have hei : f i = k := Fin.ext ((hf i).1.symm.trans hk)
      exact ⟨i, by simp [hei], StickCut.ext hu⟩
  rw [hω, natCount_dirac_sum _ MeasurableSet.univ]
  simp only [mem_univ, Finset.filter_true]
  change ∑ k : Fin n, (cutsOfPoints D (List.ofFn x) k).card = _
  simp_rw [← hc]
  exact (Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ =>
    Finset.mem_univ _)).symm

/-- For a fixed finite sample in a metric space, each fixed sample almost surely survives the cuts
constructed from its realized distance matrix. No random-tree mixing conclusion is included. -/
theorem sampleSurvives_ae {X : Type*} [MetricSpace X] {n : ℕ} {T : ℝ≥0}
    (x : Fin (n + 1) → X) {ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ))}
    {points : Ω → Σ k : ℕ, Fin k → ℝ≥0 × (ℕ × ℝ)}
    (hξ : IsPoissonRandomMeasure P ξ
      (timeLengthIntensity T (distanceMatrix (n + 1) x)))
    (hpoints : ∀ᵐ ω ∂P,
      ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i))
    (j : Fin (n + 1)) :
    ∀ᵐ ω ∂P, SampleSurvives
      (cutsOfPoints (distanceMatrix (n + 1) x) (List.ofFn (points ω).2)) j := by
  classical
  let U : Finset ℝ := Finset.univ.image fun k : Fin n => dist (x k.succ) (x j)
  have hU : MeasurableSet {p : ℝ≥0 × (ℕ × ℝ) | p.2.2 ∈ U} :=
    U.measurableSet.preimage (measurable_snd.comp measurable_snd)
  filter_upwards [ae_no_points_in hξ hpoints hU (timeLengthIntensity_offsets_null U)] with ω hno
  intro k c hc hz
  have hoffmem := (mem_cutFamilyOfOffsets c).mp hc
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hoffmem
  obtain ⟨p, ⟨hp, hk⟩, hpu⟩ := hoffmem
  obtain ⟨i, hip⟩ := List.mem_ofFn.mp hp
  subst p
  apply hno i
  have hoffset := cutDistance_zero_offset x c j hz
  rw [hpu, hoffset]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

end BGW.Fragmentation
