/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs

/-!
# Finite arc probes for the Brownian and Cayley cut rains
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- Length–time measure of the union of the tested arc strips. For each stick, the offset
interval is clipped to its strict interior. Equal offsets contribute zero length, whether
their common projection belongs to the arc or the arc misses the stick. The volume formula
is total on raw real matrices. -/
def cutArcExposure {m q : ℕ} (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) : ℝ :=
  ∑ r : Fin m,
    let offset (i : Fin (m + 1)) :=
      D 0 r.succ - FiniteCuts.rootGromovProduct D r i
    volume.real (⋃ l : Fin q,
      Ioc (0 : ℝ) (tests l).2.2 ×ˢ
        (Ioo 0 (stickLength D r) ∩
          Icc (min (offset (tests l).1) (offset (tests l).2.1))
            (max (offset (tests l).1) (offset (tests l).2.1))))

private theorem volumeReal_arcRect {ι : Type*} (u : Finset ι) (hu : u.Nonempty)
    (time lo hi : ι → ℝ) (L : ℝ) :
    volume.real (⋂ l ∈ u, Ioc 0 (time l) ×ˢ (Ioo 0 L ∩ Icc (lo l) (hi l))) =
      max (u.inf' hu time) 0 *
        max (min L (u.inf' hu hi) - max 0 (u.sup' hu lo)) 0 := by
  let a := max 0 (u.sup' hu lo)
  let b := min L (u.inf' hu hi)
  let T := u.inf' hu time
  let A := (⋂ l ∈ u, Ioc 0 (time l) ×ˢ (Ioo 0 L ∩ Icc (lo l) (hi l)))
  have hlo : Ioc 0 T ×ˢ Ioo a b ⊆ A := by
    intro z hz
    simp only [A, mem_iInter, mem_prod, mem_Ioc, mem_inter_iff, mem_Ioo, mem_Icc]
    intro l hl
    have h := Finset.inf'_le time hl
    have hL : b ≤ L := min_le_left _ _
    have hb : b ≤ hi l := (min_le_right _ _).trans (Finset.inf'_le hi hl)
    have ha : lo l ≤ a := (Finset.le_sup' lo hl).trans (le_max_right _ _)
    exact ⟨⟨hz.1.1, hz.1.2.trans h⟩, ⟨(le_max_left _ _).trans_lt hz.2.1,
      hz.2.2.trans_le hL⟩, ha.trans hz.2.1.le, hz.2.2.le.trans hb⟩
  have hhi : A ⊆ Ioc 0 T ×ˢ Icc a b := by
    intro z hz
    simp only [A, mem_iInter, mem_prod, mem_Ioc, mem_inter_iff, mem_Ioo, mem_Icc] at hz
    have hne := hu
    obtain ⟨i, hi_mem⟩ := hne
    exact ⟨⟨(hz i hi_mem).1.1,
        (Finset.le_inf'_iff hu time).mpr (fun j hj => (hz j hj).1.2)⟩,
      max_le (hz i hi_mem).2.1.1.le ((Finset.sup'_le_iff hu lo).mpr fun j hj => (hz j hj).2.2.1),
      le_min (hz i hi_mem).2.1.2.le ((Finset.le_inf'_iff hu hi).mpr fun j hj => (hz j hj).2.2.2)⟩
  have hlow :
      volume.real (Ioc 0 T ×ˢ Ioo a b) = max T 0 * max (b - a) 0 := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal',
      ENNReal.toReal_ofReal', sub_zero]
  have hhigh :
      volume.real (Ioc 0 T ×ˢ Icc a b) = max T 0 * max (b - a) 0 := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal',
      ENNReal.toReal_ofReal', sub_zero]
  have hfin : volume (Ioc 0 T ×ˢ Icc a b) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
    finiteness
  exact le_antisymm ((measureReal_mono hhi hfin).trans_eq hhigh)
    (hlow.symm.trans_le (measureReal_mono hlo (measure_ne_top_of_subset hhi hfin)))

/-- The arc-strip exposure is continuous in the raw matrix, including collapsed sticks and
coincident projections. Finite inclusion–exclusion reduces this to positive parts of
differences of interval endpoints. -/
private theorem continuous_cutArcExposure {m q : ℕ}
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    Continuous (fun D => cutArcExposure D tests) := by
  classical
  unfold cutArcExposure
  apply continuous_finsetSum
  intro r _
  let M := Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  let offset (D : M) (i : Fin (m + 1)) := D 0 r.succ - FiniteCuts.rootGromovProduct D r i
  let lo (D : M) (l : Fin q) := min (offset D (tests l).1) (offset D (tests l).2.1)
  let hi (D : M) (l : Fin q) := max (offset D (tests l).1) (offset D (tests l).2.1)
  let time (l : Fin q) := ((tests l).2.2 : ℝ)
  let R (D : M) (l : Fin q) := Ioc 0 (time l) ×ˢ
    (Ioo 0 (stickLength D r) ∩ Icc (lo D l) (hi D l))
  change Continuous (fun D : M => volume.real (⋃ l, R D l))
  have hs (D : M) (l : Fin q) : MeasurableSet (R D l) :=
    measurableSet_Ioc.prod (measurableSet_Ioo.inter measurableSet_Icc)
  have hf (D : M) (l : Fin q) : volume (R D l) ≠ ∞ := by
    apply measure_ne_top_of_subset (prod_mono_right inter_subset_left)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    finiteness
  have he (D : M) : volume.real (⋃ l, R D l) =
      ∑ u ∈ (Finset.univ : Finset (Fin q)).powerset with u.Nonempty,
        (-1 : ℝ) ^ (u.card + 1) * volume.real (⋂ l ∈ u, R D l) := by
    simpa only [Finset.mem_univ, iUnion_true] using
      (measureReal_biUnion_eq_sum_powerset (μ := (volume : Measure (ℝ × ℝ)))
        (t := (Finset.univ : Finset (Fin q))) (fun l _ => hs D l) (fun l _ => hf D l))
  simp_rw [he]
  apply continuous_finsetSum
  intro u hu
  have hne := (Finset.mem_filter.mp hu).2
  have hformula (D : M) : volume.real (⋂ l ∈ u, R D l) =
      max (u.inf' hne time) 0 *
        max (min (stickLength D r) (u.inf' hne (hi D)) - max 0 (u.sup' hne (lo D))) 0 :=
    volumeReal_arcRect u hne time (lo D) (hi D) (stickLength D r)
  simp_rw [hformula]
  have hL := continuous_stickLength r
  have hlo (l : Fin q) : Continuous (fun D => lo D l) := by
    dsimp [lo, offset, FiniteCuts.rootGromovProduct]
    fun_prop
  have hhi (l : Fin q) : Continuous (fun D => hi D l) := by
    dsimp [hi, offset, FiniteCuts.rootGromovProduct]
    fun_prop
  fun_prop

/-- The raw joint exposure varies continuously with the rooted distance matrix. -/
theorem BrownianCutDistanceLaw.continuous_jointCutExposure {m q : ℕ}
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    Continuous (fun D => cutArcExposure D tests) :=
  continuous_cutArcExposure tests

/-- Raw joint exposure is nonnegative, even on matrices outside the distance-matrix law. -/
theorem BrownianCutDistanceLaw.jointCutExposure_nonneg {m q : ℕ} (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    0 ≤ cutArcExposure D tests :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

private theorem clippedArcBounds {A B C t : ℝ} (hC : min A B ≤ C)
    (hA : min B C ≤ A) (hB : min A C ≤ B) :
    (min A B < t ∧ t < max A B → t + C ≤ min t A + min t B) ∧
    (t + C ≤ min t A + min t B → min A B ≤ t ∧ t ≤ max A B) := by
  constructor
  · intro ht
    rcases le_total A B with h | h
    · rw [min_eq_left h, max_eq_right h] at ht
      have hca : C ≤ A := by
        by_contra! h'
        exact (lt_min (ht.1.trans ht.2) h').not_ge hA
      rw [min_eq_right ht.1.le, min_eq_left ht.2.le]
      linarith
    · rw [min_eq_right h, max_eq_left h] at ht
      have hcb : C ≤ B := by
        by_contra! h'
        exact (lt_min (ht.1.trans ht.2) h').not_ge hB
      rw [min_eq_left ht.2.le, min_eq_right ht.1.le]
      linarith
  · intro ht
    constructor
    · by_contra! h
      rw [min_eq_left (h.le.trans (min_le_left _ _)),
        min_eq_left (h.le.trans (min_le_right _ _))] at ht
      linarith
    · by_contra! h
      rw [min_eq_right ((le_max_left _ _).trans h.le),
        min_eq_right ((le_max_right _ _).trans h.le)] at ht
      linarith [min_add_max A B]

private theorem rawAvoidsCut_strip_ae {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    {m : ℕ} (x : Fin (m + 1) → X) (r : Fin m) (i j : Fin (m + 1)) :
    let D := distanceMatrix (m + 1) x
    let a := D 0 r.succ - FiniteCuts.rootGromovProduct D r i
    let b := D 0 r.succ - FiniteCuts.rootGromovProduct D r j
    {u | 0 < u ∧ u < stickLength D r ∧ ¬ FiniteCuts.RawAvoidsCut D r u i j}
      =ᵐ[(volume : Measure ℝ)] Ioo 0 (stickLength D r) ∩ Icc (min a b) (max a b) := by
  let D := distanceMatrix (m + 1) x
  let A := Metric.gromovProduct (x 0) (x r.succ) (x i)
  let B := Metric.gromovProduct (x 0) (x r.succ) (x j)
  let C := Metric.gromovProduct (x 0) (x i) (x j)
  let H := dist (x 0) (x r.succ)
  dsimp only
  simp only [FiniteCuts.rootGromovProduct_distanceMatrix]
  change _ =ᵐ[(volume : Measure ℝ)] Ioo 0 (stickLength D r)
    ∩ Icc (min (H - A) (H - B)) (max (H - A) (H - B))
  have hC : min A B ≤ C := by
    simpa only [Metric.gromovProduct_comm (x 0) (x i) (x r.succ)] using
      gromovProduct_ge_min h4 (x 0) (x i) (x j) (x r.succ)
  have hA : min B C ≤ A := by
    simpa only [Metric.gromovProduct_comm (x 0) (x j) (x i)] using
      gromovProduct_ge_min h4 (x 0) (x r.succ) (x i) (x j)
  have hB : min A C ≤ B := gromovProduct_ge_min h4 (x 0) (x r.succ) (x j) (x i)
  have hleft : ∀ᵐ u : ℝ, u ≠ min (H - A) (H - B) := by
    rw [ae_iff]
    simp
  have hright : ∀ᵐ u : ℝ, u ≠ max (H - A) (H - B) := by
    rw [ae_iff]
    simp
  filter_upwards [hleft, hright] with u hu hv
  have hc : ¬FiniteCuts.RawAvoidsCut D r u i j ↔
      (H - u) + C ≤ min (H - u) A + min (H - u) B := by
    rw [FiniteCuts.RawAvoidsCut, not_lt]
    unfold FiniteCuts.rawCutDistanceToSample FiniteCuts.rawCutHeight
    rw [FiniteCuts.rootGromovProduct_distanceMatrix, FiniteCuts.rootGromovProduct_distanceMatrix]
    change H - u + dist (x 0) (x i) - 2 * min (H - u) A +
      (H - u + dist (x 0) (x j) - 2 * min (H - u) B) ≤ dist (x i) (x j) ↔ _
    dsimp [C]
    rw [Metric.gromovProduct_eq]
    constructor <;> intro hh <;> linarith
  obtain ⟨hl, hh⟩ := clippedArcBounds (t := H - u) hC hA hB
  have heq : min (H - A) (H - B) ≤ u ∧ u ≤ max (H - A) (H - B) ↔
      ¬FiniteCuts.RawAvoidsCut D r u i j := by
    rw [hc]
    rcases le_total A B with h | h
    · have h' : H - B ≤ H - A := sub_le_sub_left h _
      simp only [min_eq_left h, max_eq_right h] at hl hh
      simp only [min_eq_right h', max_eq_left h'] at hu hv ⊢
      exact ⟨fun hmem => hl ⟨by linarith [lt_of_le_of_ne hmem.2 hv],
          by linarith [lt_of_le_of_ne hmem.1 (Ne.symm hu)]⟩,
        fun hcut => ⟨by linarith [(hh hcut).2], by linarith [(hh hcut).1]⟩⟩
    · have h' : H - A ≤ H - B := sub_le_sub_left h _
      simp only [min_eq_right h, max_eq_left h] at hl hh
      simp only [min_eq_left h', max_eq_right h'] at hu hv ⊢
      exact ⟨fun hmem => hl ⟨by linarith [lt_of_le_of_ne hmem.2 hv],
          by linarith [lt_of_le_of_ne hmem.1 (Ne.symm hu)]⟩,
        fun hcut => ⟨by linarith [(hh hcut).2], by linarith [(hh hcut).1]⟩⟩
  apply propext
  change (0 < u ∧ u < stickLength D r ∧ ¬FiniteCuts.RawAvoidsCut D r u i j) ↔ _
  simp only [mem_inter_iff, mem_Ioo, mem_Icc, heq, and_assoc]

/-- The clipped offset strips give the raw finite-cut exposure in a four-point space. -/
theorem BrownianCutDistanceLaw.jointCutExposure_eq_raw {X : Type*} [MetricSpace X]
    (h4 : FourPoint X)
    {m q : ℕ} (x : Fin (m + 1) → X)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    let D := distanceMatrix (m + 1) x
    cutArcExposure D tests =
      ∑ r : Fin m, volume.real (⋃ l : Fin q,
        Ioc (0 : ℝ) (tests l).2.2 ×ˢ
          {u | 0 < u ∧ u < stickLength D r ∧
            ¬ FiniteCuts.RawAvoidsCut D r u (tests l).1 (tests l).2.1}) := by
  dsimp only
  unfold cutArcExposure
  apply Finset.sum_congr rfl
  intro r _
  apply measureReal_congr
  rw [Measure.volume_eq_prod]
  have h (l : Fin q) := Measure.set_prod_ae_eq
    (Filter.EventuallyEq.rfl (l := ae (volume : Measure ℝ))
      (f := Ioc (0 : ℝ) (tests l).2.2))
    (rawAvoidsCut_strip_ae h4 x r (tests l).1 (tests l).2.1).symm
  filter_upwards [ae_all_iff.mpr h] with z hz
  simp only [mem_iUnion]
  exact propext (exists_congr fun l => Iff.of_eq (hz l))

set_option linter.unusedVariables false in
/-- The clipped projection intervals compute the same exposure as the raw finite-cut arc
test on each strict stick interior. Endpoint differences have zero volume.
The segment-existence premise is retained for the real-tree interface.
The strip calculation uses only the four-point condition. -/
@[nolint unusedArguments]
private theorem cutArcExposure_eq_raw {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    {m q : ℕ} (x : Fin (m + 1) → X)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    let D := distanceMatrix (m + 1) x
    cutArcExposure D tests =
      ∑ r : Fin m, volume.real (⋃ l : Fin q,
        Ioc (0 : ℝ) (tests l).2.2 ×ˢ
          {u | 0 < u ∧ u < stickLength D r ∧
            ¬ FiniteCuts.RawAvoidsCut D r u (tests l).1 (tests l).2.1}) :=
  BrownianCutDistanceLaw.jointCutExposure_eq_raw h4 x tests


end

end BGW.Fragmentation
