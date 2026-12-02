/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxBrownianSource

/-!
# Measurable arc counts on the varying coded tree
-/

@[expose] public section

namespace BGW.Fragmentation.BrownianCutDistanceLaw

open Set Filter MeasureTheory ProbabilityTheory
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Probability
open scoped ENNReal NNReal

noncomputable section

open scoped Classical

/-- The coding-time representative of a retained mark. -/
def markTime (v : ℕ → unitInterval) : ℕ → unitInterval
  | 0 => 0
  | i + 1 => v i

/-- The time of a retained mark is a fixed coordinate or the constant root time. -/
theorem measurable_markTime (i : ℕ) : Measurable (fun v => markTime v i) := by
  cases i with
  | zero => exact measurable_const
  | succ i => exact measurable_pi_apply i

/-- The coded-time representative projects to the corresponding retained mark. -/
theorem projection_markTime (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) (i : ℕ) :
    Coding.projection (codedExcursion e) (markTime v i) = codedMarks e v i := by
  cases i <;> rfl

private abbrev X (e : C(unitInterval, ℝ)) := Coding.Space (codedExcursion e)

private theorem realized_mem_rootSegment (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (k : ℕ) {u : ℝ} (hu : 0 < u ∧ u < codedStickLengths e v k) :
    let x := codedMarks e v
    realizedCutPoint (Coding.fourPoint (codedExcursion e))
      (fun a b => (Coding.isRealTree (codedExcursion e) a b).1) x k u ∈
      segment (x (k + 1)) (x 0) := by
  let x := codedMarks e v
  let h4 := Coding.fourPoint (codedExcursion e)
  let hseg := fun a b => (Coding.isRealTree (codedExcursion e) a b).1
  let w : Fin (k + 2) → X e := fun i => x i
  let p := spanProjection h4 hseg (prefixSample w (Fin.last k)) (x (k + 1))
  let c := realizedCutPoint h4 hseg x k u
  have hroot : x 0 ∈ span (prefixSample w (Fin.last k)) :=
    sample_mem_span (prefixSample w (Fin.last k)) 0
  have hgate := dist_eq_dist_spanProjection_add_dist h4 hseg
    (prefixSample w (Fin.last k)) (x (k + 1)) hroot
  have hc : c ∈ segment p (x (k + 1)) :=
    (realizedCutPoint_mem_segment h4 hseg x k hu).1
  rw [mem_segment_iff] at hc ⊢
  change dist (x (k + 1)) (x 0) = dist (x (k + 1)) p + dist p (x 0) at hgate
  change dist (x (k + 1)) c + dist c (x 0) = dist (x (k + 1)) (x 0)
  rw [dist_comm p (x (k + 1))] at hc
  rw [dist_comm c (x (k + 1))] at hc
  have h := dist_triangle c p (x 0)
  rw [dist_comm c p] at h
  exact le_antisymm (by linarith) (dist_triangle _ _ _)

/-- The closed spatial test arc through a given real time horizon. -/
def arcStrip {Y : Type*} [MetricSpace Y] (a b : Y) (s : ℝ) : Set (ℝ≥0 × Y) :=
  {p | (p.1 : ℝ) ≤ s ∧ p.2 ∈ segment a b}

theorem measurableSet_arcStrip {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (a b : Y) (s : ℝ) : MeasurableSet (arcStrip a b s) :=
  (measurableSet_le (show Measurable (fun p : ℝ≥0 × Y => (p.1 : ℝ)) by fun_prop)
    (measurable_const (a := s))).inter
    (measurable_snd (measurableSet_segment a b))

/-- The coherent geometric mark measure on a prescribed arc and time horizon. -/
def arcCount (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (a b : unitInterval) (s : ℝ) : ℝ≥0∞ :=
  geometricRainMeasure (Coding.fourPoint (codedExcursion e))
    (fun c d => (Coding.isRealTree (codedExcursion e) c d).1) (codedMarks e v) points
      (arcStrip (Coding.projection (codedExcursion e) a)
        (Coding.projection (codedExcursion e) b) s)

private def radialDist (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (k : ℕ) (u : ℝ) (b : unitInterval) : ℝ :=
  let d := Coding.codingDist (codedExcursion e)
  let a := markTime v (k + 1)
  u + d a b - 2 * min u ((d a (markTime v 0) + d a b - d (markTime v 0) b) / 2)

private theorem dist_of_mem_segment {X : Type*} [MetricSpace X] (h4 : FourPoint X) {a b c y : X}
    (hc : c ∈ segment a b) :
    dist c y = dist a c + dist a y -
      2 * min (dist a c) (Metric.gromovProduct a b y) := by
  rw [mem_segment_iff] at hc
  have h := h4 c y a b
  rw [dist_comm c a, dist_comm y b, dist_comm y a] at h
  by_cases hg : dist a c ≤ Metric.gromovProduct a b y
  · rw [min_eq_left hg]
    have hmax : max (dist a c + dist b y) (dist c b + dist a y) = dist c b + dist a y := by
      apply max_eq_right
      simp only [Metric.gromovProduct_eq] at hg
      linarith [hc]
    rw [hmax] at h
    have ht := dist_triangle a c y
    linarith
  · have hg' : Metric.gromovProduct a b y ≤ dist a c := le_of_not_ge hg
    rw [min_eq_right hg']
    simp only [Metric.gromovProduct_eq]
    have hmax : max (dist a c + dist b y) (dist c b + dist a y) = dist a c + dist b y := by
      apply max_eq_left
      simp only [Metric.gromovProduct_eq] at hg'
      linarith [hc]
    rw [hmax] at h
    have ht := dist_triangle b c y
    rw [dist_comm b c] at ht
    linarith

private theorem radialDist_eq (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (k : ℕ) (u : ℝ) (b : unitInterval) (hu : 0 < u ∧ u < codedStickLengths e v k) :
    radialDist e v k u b =
      dist (realizedCutPoint (Coding.fourPoint (codedExcursion e))
        (fun a b => (Coding.isRealTree (codedExcursion e) a b).1) (codedMarks e v) k u)
        (Coding.projection (codedExcursion e) b) := by
  let h4 := Coding.fourPoint (codedExcursion e)
  let hseg := fun a b => (Coding.isRealTree (codedExcursion e) a b).1
  let x := codedMarks e v
  rw [dist_of_mem_segment h4 (realized_mem_rootSegment e v k hu),
    (realizedCutPoint_mem_segment h4 hseg x k hu).2, Metric.gromovProduct_eq]
  simp only [radialDist, ← Coding.dist_projection, projection_markTime]

private theorem measurable_codingDistance {A : Type*} [MeasurableSpace A]
    {e : A → C(unitInterval, ℝ)} {a b : A → unitInterval}
    (he : Measurable e) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => Coding.codingDist (codedExcursion (e z)) (a z) (b z)) :=
  BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
    (((continuous_const_smul (2 : ℝ)).measurable.comp he).prodMk (ha.prodMk hb))

private theorem measurable_radialDist {A : Type*} [MeasurableSpace A]
    {e : A → C(unitInterval, ℝ)} {v : A → ℕ → unitInterval} {u : A → ℝ}
    {b : A → unitInterval} (he : Measurable e) (hv : Measurable v) (hu : Measurable u)
    (hb : Measurable b) (k : ℕ) : Measurable (fun z => radialDist (e z) (v z) k (u z) (b z)) := by
  have ha := (measurable_markTime (k + 1)).comp hv
  have hr := (measurable_markTime 0).comp hv
  have hab := measurable_codingDistance he ha hb
  have har := measurable_codingDistance he ha hr
  have hrb := measurable_codingDistance he hr hb
  exact (hu.add hab).sub (measurable_const.mul (hu.min
    (((har.add hab).sub hrb).div_const 2)))

private def localTest (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (a b : unitInterval) (s : ℝ) (q : RainSlab) (p : ℝ≥0 × ℝ) : Prop :=
  let u := (q.2.2 : ℝ) + p.2
  (0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ 0 < u ∧ u < codedStickLengths e v q.1) ∧
  ((q.2.1 : ℝ) + p.1 ≤ s ∧
    radialDist e v q.1 u a + radialDist e v q.1 u b =
      Coding.codingDist (codedExcursion e) a b)

private theorem measurableSet_localTest {A : Type*} [MeasurableSpace A]
    {e : A → C(unitInterval, ℝ)} {v : A → ℕ → unitInterval} {a b : A → unitInterval}
    {s : A → ℝ} {p : A → ℝ≥0 × ℝ} (he : Measurable e) (hv : Measurable v)
    (ha : Measurable a) (hb : Measurable b) (hs : Measurable s) (hp : Measurable p)
    (q : RainSlab) : MeasurableSet {z | localTest (e z) (v z) (a z) (b z) (s z) q (p z)} := by
  have hℓ := (measurable_pi_apply q.1).comp (measurable_codedStickLengths.comp (he.prodMk hv))
  have hu : Measurable (fun z => (q.2.2 : ℝ) + (p z).2) := measurable_const.add hp.snd
  have ht : Measurable (fun z => (q.2.1 : ℝ) + ((p z).1 : ℝ)) :=
    measurable_const.add ((show Measurable ((↑) : ℝ≥0 → ℝ) by fun_prop).comp hp.fst)
  have hvalid : MeasurableSet {z | 0 < (p z).1 ∧ (p z).1 ≤ 1 ∧ 0 < (p z).2 ∧
      (p z).2 < 1 ∧ 0 < (q.2.2 : ℝ) + (p z).2 ∧
      (q.2.2 : ℝ) + (p z).2 < codedStickLengths (e z) (v z) q.1} :=
    (measurableSet_lt measurable_const hp.fst).inter <|
      (measurableSet_le hp.fst measurable_const).inter <|
      (measurableSet_lt measurable_const hp.snd).inter <|
      (measurableSet_lt hp.snd measurable_const).inter <|
      (measurableSet_lt measurable_const hu).inter (measurableSet_lt hu hℓ)
  exact hvalid.inter
    ((measurableSet_le ht hs).inter (measurableSet_eq_fun
      ((measurable_radialDist he hv hu ha q.1).add (measurable_radialDist he hv hu hb q.1))
      (measurable_codingDistance he ha hb)))

private theorem arcCount_eq_sum (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (a b : unitInterval) (s : ℝ) :
    arcCount e v points a b s =
      ∑' q, ∑ j : Fin (points q).1,
        if localTest e v a b s q ((points q).2 j) then (1 : ℝ≥0∞) else 0 := by
  unfold arcCount
  rw [geometricRainMeasure_apply _ _ _ _ _ (measurableSet_arcStrip _ _ _)]
  refine tsum_congr fun q => Finset.sum_congr rfl fun j _ => ?_
  generalize (points q).2 j = p
  by_cases hp : 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
      0 < (q.2.2 : ℝ) + p.2 ∧ (q.2.2 : ℝ) + p.2 < codedStickLengths e v q.1
  · have hu := hp.2.2.2.2
    have hp' : 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
        0 < (q.2.2 : ℝ) + p.2 ∧
        (q.2.2 : ℝ) + p.2 < sampledStickSequence (codedMarks e v) q.1 := hp
    rw [ite_eq_left hp']
    simp only [localTest, hp, true_and, Set.indicator, arcStrip, mem_ofPred_eq,
      mem_segment_iff, radialDist_eq e v q.1 ((q.2.2 : ℝ) + p.2) _ hu, ← Coding.dist_projection]
    rw [dist_comm (Coding.projection (codedExcursion e) a)
      (realizedCutPoint _ _ _ _ _)]
    rfl
  · have hp' : ¬ (0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
        0 < (q.2.2 : ℝ) + p.2 ∧
        (q.2.2 : ℝ) + p.2 < sampledStickSequence (codedMarks e v) q.1) := hp
    rw [ite_eq_right hp', ite_eq_right (fun h => hp h.1)]

private theorem measurable_onSlab {Y : Type*} [MeasurableSpace Y]
    {f : FiniteSlab → Y}
    (hf : ∀ n, Measurable (fun x : Fin n → (ℝ≥0 × ℝ) => f ⟨n, x⟩)) :
    Measurable f := by
  intro B hB
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => hf n hB

private def paddedPoint (c : FiniteSlab) (i : ℕ) : ℝ≥0 × ℝ :=
  if hi : i < c.1 then c.2 ⟨i, hi⟩ else 0

private theorem measurable_paddedPoint (i : ℕ) : Measurable (fun c => paddedPoint c i) := by
  apply measurable_onSlab
  intro n
  by_cases hi : i < n
  · simpa only [paddedPoint, hi, dite_true] using
      (measurable_pi_apply (⟨i, hi⟩ : Fin n) :
        Measurable (fun x : Fin n → ℝ≥0 × ℝ => x ⟨i, hi⟩))
  · simpa only [paddedPoint, hi, dite_false] using
      (measurable_const : Measurable (fun _ : Fin n → ℝ≥0 × ℝ => (0 : ℝ≥0 × ℝ)))

private theorem tsum_paddedPoint (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (a b : unitInterval) (s : ℝ) (q : RainSlab) (c : FiniteSlab) :
    (∑' i : ℕ, if localTest e v a b s q (paddedPoint c i) then (1 : ℝ≥0∞) else 0) =
      ∑ i : Fin c.1, if localTest e v a b s q (c.2 i) then (1 : ℝ≥0∞) else 0 := by
  rw [tsum_eq_sum (s := Finset.range c.1), Finset.sum_range]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [paddedPoint, i.isLt, dite_true]
  · intro i hi
    have hn : ¬ i < c.1 := fun h => hi (Finset.mem_range.mpr h)
    simp [localTest, paddedPoint, hn]

/-- Joint measurability holds for both coding times, even for probes outside the retained list. -/
theorem measurable_arcCount {A : Type*} [MeasurableSpace A]
    {e : A → C(unitInterval, ℝ)} {v : A → ℕ → unitInterval} {a b : A → unitInterval}
    {s : A → ℝ} {points : A → RainSlab → FiniteSlab} (he : Measurable e) (hv : Measurable v)
    (hp : ∀ q, Measurable (fun z => points z q)) (ha : Measurable a) (hb : Measurable b)
    (hs : Measurable s) :
    Measurable (fun z => arcCount (e z) (v z) (points z) (a z) (b z) (s z)) := by
  simp_rw [arcCount_eq_sum, ← tsum_paddedPoint]
  exact Measurable.tsum fun q => Measurable.tsum fun i =>
    Measurable.ite (measurableSet_localTest he hv ha hb hs
      ((measurable_paddedPoint i).comp (hp q)) q) measurable_const measurable_const

section Geometry

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]

private def slabValid (x : ℕ → Y) (q : RainSlab) (p : ℝ≥0 × ℝ) : Prop :=
  0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ 0 < (q.2.2 : ℝ) + p.2 ∧
    (q.2.2 : ℝ) + p.2 < sampledStickSequence x q.1

private def slabMark (h4 : FourPoint Y) (hseg : ∀ a b : Y, ∃ γ, IsSegment a b γ)
    (x : ℕ → Y) (q : RainSlab) (p : ℝ≥0 × ℝ) : ℝ≥0 × Y :=
  (⟨(q.2.1 : ℝ) + p.1, add_nonneg (Nat.cast_nonneg _) p.1.2⟩,
    realizedCutPoint h4 hseg x q.1 ((q.2.2 : ℝ) + p.2))

private theorem geomMeasure_eq_sum
    (h4 : FourPoint Y) (hseg : ∀ a b : Y, ∃ γ, IsSegment a b γ)
    (x : ℕ → Y) (points : RainSlab → FiniteSlab)
    {A : Set (ℝ≥0 × Y)} (hA : MeasurableSet A) :
    geometricRainMeasure h4 hseg x points A =
      ∑' q, ∑ j : Fin (points q).1, if slabValid x q ((points q).2 j) ∧
        slabMark h4 hseg x q ((points q).2 j) ∈ A then (1 : ℝ≥0∞) else 0 := by
  rw [geometricRainMeasure_apply _ _ _ _ _ hA]
  refine tsum_congr fun q => Finset.sum_congr rfl fun j _ => ?_
  by_cases hv : slabValid x q ((points q).2 j)
  · have hv' := hv
    unfold slabValid at hv'
    simp only [hv, hv', ite_true, true_and, Set.indicator, slabMark]
  · have hv' := hv
    unfold slabValid at hv'
    simp only [hv, hv', ite_false, false_and]

private theorem geomMeasure_atom_iff (h4 : FourPoint Y)
    (hseg : ∀ a b : Y, ∃ γ, IsSegment a b γ) (x : ℕ → Y)
    (points : RainSlab → FiniteSlab)
    {A : Set (ℝ≥0 × Y)} (hA : MeasurableSet A) :
    geometricRainMeasure h4 hseg x points A ≠ 0 ↔
      ∃ q, ∃ j : Fin (points q).1, slabValid x q ((points q).2 j) ∧
        slabMark h4 hseg x q ((points q).2 j) ∈ A := by
  rw [geomMeasure_eq_sum h4 hseg x points hA]
  simp [ENNReal.tsum_eq_zero]

/-- Every nonzero mark count on a measurable set is at least one. -/
theorem one_le_geomMeasure (h4 : FourPoint Y)
    (hseg : ∀ a b : Y, ∃ γ, IsSegment a b γ) (x : ℕ → Y)
    (points : RainSlab → FiniteSlab)
    {A : Set (ℝ≥0 × Y)} (hA : MeasurableSet A)
    (hne : geometricRainMeasure h4 hseg x points A ≠ 0) :
    1 ≤ geometricRainMeasure h4 hseg x points A := by
  obtain ⟨q, j, hj⟩ := (geomMeasure_atom_iff h4 hseg x points hA).mp hne
  rw [geomMeasure_eq_sum h4 hseg x points hA]
  refine le_trans ?_ (ENNReal.le_tsum q)
  have h := Finset.single_le_sum
    (f := fun l : Fin (points q).1 => if slabValid x q ((points q).2 l) ∧
      slabMark h4 hseg x q ((points q).2 l) ∈ A then (1 : ℝ≥0∞) else 0)
    (fun _ _ => bot_le) (Finset.mem_univ j)
  simpa only [ite_eq_left hj] using h

/-- An arc survives exactly when its closed time strip contains zero marks. -/
theorem geomMeasure_arcStrip_eq_zero_iff (h4 : FourPoint Y)
    (hseg : ∀ a b : Y, ∃ γ, IsSegment a b γ) (x : ℕ → Y)
    (points : RainSlab → FiniteSlab)
    (a b : Y) (s : ℝ) :
    geometricRainMeasure h4 hseg x points (arcStrip a b s) = 0 ↔
      Disjoint (segment a b) (geometricRain h4 hseg x points s) := by
  rw [disjoint_left]
  constructor
  · intro hzero z hz hcut
    have hne := (mem_geometricRain_iff h4 hseg x points s z).mp hcut
    apply hne
    refine le_antisymm ?_ bot_le
    exact (measure_mono (show {p : ℝ≥0 × Y | (p.1 : ℝ) ≤ s ∧ p.2 = z} ⊆
      arcStrip a b s from fun p hp => ⟨hp.1, hp.2 ▸ hz⟩)).trans_eq hzero
  · intro h
    by_contra hne
    obtain ⟨q, j, hv, hq⟩ := (geomMeasure_atom_iff h4 hseg x points
      (measurableSet_arcStrip a b s)).mp hne
    let p := slabMark h4 hseg x q ((points q).2 j)
    apply h hq.2
    apply (mem_geometricRain_iff h4 hseg x points s p.2).mpr
    have hB : MeasurableSet {r : ℝ≥0 × Y | (r.1 : ℝ) ≤ s ∧ r.2 = p.2} :=
      (measurableSet_le (show Measurable (fun r : ℝ≥0 × Y => (r.1 : ℝ)) by fun_prop)
        (measurable_const (a := s))).inter (measurableSet_eq_fun measurable_snd measurable_const)
    exact (geomMeasure_atom_iff h4 hseg x points hB).mpr ⟨q, j, hv, hq.1, rfl⟩

/-- For a fixed geometric rain the set of endpoints surviving from a fixed base is measurable. -/
theorem measurableSet_geomArcSurvivors (h4 : FourPoint Y)
    (hseg : ∀ a b : Y, ∃ γ, IsSegment a b γ) (x : ℕ → Y)
    (points : RainSlab → FiniteSlab)
    (a : Y) (s : ℝ) :
    MeasurableSet {b | Disjoint (segment a b) (geometricRain h4 hseg x points s)} := by
  let A (q : RainSlab) (j : Fin (points q).1) := {b |
    slabValid x q ((points q).2 j) ∧
      slabMark h4 hseg x q ((points q).2 j) ∈ arcStrip a b s}
  have hA (q : RainSlab) (j : Fin (points q).1) : MeasurableSet (A q j) := by
    let p := slabMark h4 hseg x q ((points q).2 j)
    change MeasurableSet {b : Y | slabValid x q ((points q).2 j) ∧
      (p.1 : ℝ) ≤ s ∧ p.2 ∈ segment a b}
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun
        (measurable_const.add (measurable_const.dist measurable_id))
        (measurable_const.dist measurable_id)))
  rw [show {b | Disjoint (segment a b) (geometricRain h4 hseg x points s)} =
      (⋃ q, ⋃ j, A q j)ᶜ by
    ext b
    change Disjoint (segment a b) (geometricRain h4 hseg x points s) ↔ _
    rw [mem_compl_iff, ← geomMeasure_arcStrip_eq_zero_iff, ← not_ne_iff,
      geomMeasure_atom_iff h4 hseg x points (measurableSet_arcStrip _ _ _)]
    simp only [mem_iUnion, A, mem_ofPred_eq]]
  exact (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun j => hA q j).compl

end Geometry

end

end BGW.Fragmentation.BrownianCutDistanceLaw
