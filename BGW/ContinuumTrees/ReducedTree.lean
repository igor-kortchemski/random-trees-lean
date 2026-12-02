/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Skeleton
public import BGW.MetricMeasure.SampledDistanceLaw
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Topology.Connected.PathConnected

/-!
# Deterministic finite reductions of real trees

Finite samples span unions of metric intervals. Nonempty finite spans have unique nearest-point
projections, their sampled-distance matrices determine stick coordinates, and finite nets bound
Hausdorff distance to the corresponding spans.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory

namespace BGW.ContinuumTrees.RealTree

open BGW.MetricMeasure

variable {X : Type*} [MetricSpace X]

/-- The finite span of all sampled points, defined as a union of metric intervals. For `Fin 0`,
this union is empty; nonempty projection interfaces use samples indexed by `Fin (n + 1)`. -/
def span {n : ℕ} (x : Fin n → X) : Set X :=
  ⋃ i, ⋃ j, segment (x i) (x j)

/-- The prefix through `i : Fin n`, expressed with `Fin.take`. -/
def prefixSample {n : ℕ} (x : Fin (n + 1) → X) (i : Fin n) : Fin (i.val + 1) → X :=
  Fin.take (i.val + 1) (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) x

/-- Every sampled point belongs to the finite span. -/
@[simp] theorem sample_mem_span {n : ℕ} (x : Fin n → X) (i : Fin n) : x i ∈ span x := by
  exact mem_iUnion_of_mem i (mem_iUnion_of_mem i (left_mem_segment _ _))

/-- The span of an empty family is empty. -/
theorem span_fin_zero (x : Fin 0 → X) : span x = ∅ := by
  ext z
  simp [span]

/-- A nonempty finite sample has nonempty span. -/
theorem span_nonempty {n : ℕ} (x : Fin (n + 1) → X) : (span x).Nonempty := by
  exact ⟨x 0, sample_mem_span x 0⟩

/-- The span of a prefix is contained in the span of the full sample. -/
theorem span_prefix_subset_span {n : ℕ} (x : Fin (n + 1) → X) (i : Fin n) :
    span (prefixSample x i) ⊆ span x := by
  intro z hz
  simp only [span, mem_iUnion] at hz ⊢
  obtain ⟨j, k, hz⟩ := hz
  let e : Fin (i.val + 1) → Fin (n + 1) :=
    Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt))
  refine ⟨e j, e k, ?_⟩
  simpa only [prefixSample, e, Fin.take_apply] using hz

/-- Finite spans are compact, including the empty zero-sample span. -/
theorem isCompact_span {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin n → X) : IsCompact (span x) := by
  apply isCompact_iUnion
  intro i
  apply isCompact_iUnion
  intro j
  obtain ⟨γ, hγ⟩ := hseg (x i) (x j)
  rw [segment_eq_image h4 hγ]
  exact isCompact_Icc.image_of_continuousOn (hγ.continuousOn)

private theorem joinedIn_segment_of_mem {a b c d : X} (h4 : FourPoint X) {γ : ℝ → X}
    (hγ : IsSegment a b γ) (hc : c ∈ segment a b) (hd : d ∈ segment a b) :
    JoinedIn (segment a b) c d := by
  let f : ℝ → X := fun t ↦ γ (dist a c + t * (dist a d - dist a c))
  have hf : ∀ t ∈ Icc (0 : ℝ) 1,
      dist a c + t * (dist a d - dist a c) ∈ Icc 0 (dist a b) := by
    intro t ht
    rw [mem_segment_iff] at hc hd
    have hac : dist a c ≤ dist a b := by linarith [dist_nonneg (x := c) (y := b)]
    have had : dist a d ≤ dist a b := by linarith [dist_nonneg (x := d) (y := b)]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (dist_nonneg (x := a) (y := c)),
        mul_nonneg ht.1 (dist_nonneg (x := a) (y := d))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hac),
        mul_nonneg ht.1 (sub_nonneg.mpr had)]
  apply JoinedIn.ofLine (f := f)
  · exact (hγ.continuousOn).comp
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hf
  · simpa only [f, zero_mul, add_zero] using eq_of_dist_add_dist h4 hγ hc
  · simp only [f, one_mul]
    rw [show dist a c + (dist a d - dist a c) = dist a d by ring]
    exact eq_of_dist_add_dist h4 hγ hd
  · rw [segment_eq_image h4 hγ]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, hf t ht, rfl⟩

private theorem joinedIn_span {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin n → X)
    {c d : X} (hc : c ∈ span x) (hd : d ∈ span x) : JoinedIn (span x) c d := by
  simp only [span, mem_iUnion] at hc hd
  obtain ⟨i, j, hc⟩ := hc
  obtain ⟨k, l, hd⟩ := hd
  obtain ⟨γij, hij⟩ := hseg (x i) (x j)
  obtain ⟨γik, hik⟩ := hseg (x i) (x k)
  obtain ⟨γkl, hkl⟩ := hseg (x k) (x l)
  have hs₁ : JoinedIn (span x) c (x i) :=
    (joinedIn_segment_of_mem h4 hij hc (left_mem_segment _ _)).mono (by
      intro z hz
      exact mem_iUnion_of_mem i (mem_iUnion_of_mem j hz))
  have hs₂ : JoinedIn (span x) (x i) (x k) := by
    apply JoinedIn.ofLine (f := fun t ↦ γik (dist (x i) (x k) * t))
    · exact (hik.continuousOn).comp
        (continuous_const.mul continuous_id).continuousOn (by
          intro t ht
          refine ⟨mul_nonneg dist_nonneg ht.1, ?_⟩
          have hmul := mul_le_mul_of_nonneg_left ht.2 (dist_nonneg (x := x i) (y := x k))
          simpa using hmul)
    · simpa using hik.1
    · simpa using hik.2.1
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : dist (x i) (x k) * t ∈ Icc 0 (dist (x i) (x k)) := by
        refine ⟨mul_nonneg dist_nonneg ht.1, ?_⟩
        have hmul := mul_le_mul_of_nonneg_left ht.2 (dist_nonneg (x := x i) (y := x k))
        simpa using hmul
      have hz : γik (dist (x i) (x k) * t) ∈ segment (x i) (x k) := by
        rw [segment_eq_image h4 hik]
        exact ⟨_, ht', rfl⟩
      exact mem_iUnion_of_mem i (mem_iUnion_of_mem k hz)
  have hs₃ : JoinedIn (span x) (x k) d :=
    (joinedIn_segment_of_mem h4 hkl (left_mem_segment _ _) hd).mono (by
      intro z hz
      exact mem_iUnion_of_mem k (mem_iUnion_of_mem l hz))
  exact hs₁.trans (hs₂.trans hs₃)

/-- A finite span contains every metric interval between two of its points. -/
theorem segment_subset_span {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin n → X)
    {c d : X} (hc : c ∈ span x) (hd : d ∈ span x) : segment c d ⊆ span x := by
  obtain ⟨γ, hγ⟩ := hseg c d
  rw [segment_eq_image h4 hγ]
  rintro _ ⟨t, ht, rfl⟩
  let p := (joinedIn_span h4 hseg x hc hd).somePath
  have hmem := mem_image_of_isSegment h4 hγ p.continuous_extend.continuousOn
    p.extend_zero p.extend_one ht
  obtain ⟨u, hu, heq⟩ := hmem
  rw [← heq, p.extend_extends' ⟨u, hu⟩]
  exact (joinedIn_span h4 hseg x hc hd).somePath_mem ⟨u, hu⟩

/-- A nonempty finite span in a geodesic four-point space is itself a real tree. -/
theorem isRealTree_span {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ) (x : Fin (n + 1) → X) :
    IsRealTree ↥(span x) := by
  intro s t
  have hst : segment s.val t.val ⊆ span x := segment_subset_span h4 hseg x s.property t.property
  obtain ⟨γ, hγ⟩ := hseg s.val t.val
  let γs : ℝ → ↥(span x) := fun a ↦
    if ha : a ∈ Icc 0 (dist s.val t.val) then
      ⟨γ a, hst ((segment_eq_image h4 hγ).symm ▸ ⟨a, ha, rfl⟩)⟩ else s
  have hγs : IsSegment s t γs := by
    refine ⟨?_, ?_, ?_⟩
    · simp [γs, hγ.1]
    · change γs (dist s.val t.val) = t
      simp [γs, hγ.2.1]
    · intro a ha b hb
      have ha' : a ∈ Icc 0 (dist s.val t.val) := ha
      have hb' : b ∈ Icc 0 (dist s.val t.val) := hb
      simp only [γs, dite_eq_left ha', dite_eq_left hb', Subtype.dist_eq]
      exact hγ.2.2 a ha' b hb'
  refine ⟨⟨γs, hγs⟩, ?_, ?_⟩
  · intro η θ hη hθ a ha
    apply Subtype.ext
    let η' : ℝ → X := fun u ↦ η u
    let θ' : ℝ → X := fun u ↦ θ u
    have hη' : IsSegment s.val t.val η' :=
      ⟨congrArg Subtype.val hη.1, congrArg Subtype.val hη.2.1, hη.2.2⟩
    have hθ' : IsSegment s.val t.val θ' :=
      ⟨congrArg Subtype.val hθ.1, congrArg Subtype.val hθ.2.1, hθ.2.2⟩
    exact segment_unique h4 hη' hθ' ha
  · intro η q hη hq hqinj hq0 hq1
    let η' : ℝ → X := fun u ↦ η u
    let q' : ℝ → X := fun u ↦ q u
    have hη' : IsSegment s.val t.val η' :=
      ⟨congrArg Subtype.val hη.1, congrArg Subtype.val hη.2.1, hη.2.2⟩
    have heq := image_eq_of_injOn h4 hseg hη'
      (continuous_subtype_val.comp_continuousOn hq) (fun a ha b hb hab ↦
        hqinj ha hb (Subtype.ext hab)) (congrArg Subtype.val hq0) (congrArg Subtype.val hq1)
    change q' '' Icc 0 1 = η' '' Icc 0 (dist s.val t.val) at heq
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hz : q' a ∈ q' '' Icc 0 1 := ⟨a, ha, rfl⟩
      rw [heq] at hz
      obtain ⟨b, hb, hab⟩ := hz
      exact ⟨b, hb, Subtype.ext hab⟩
    · rintro ⟨a, ha, rfl⟩
      have hz : η' a ∈ η' '' Icc 0 (dist s.val t.val) := ⟨a, ha, rfl⟩
      rw [← heq] at hz
      obtain ⟨b, hb, hab⟩ := hz
      exact ⟨b, hb, Subtype.ext hab⟩

private theorem dist_minimizer_unique (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) {S : Set X}
    (hclosed : ∀ c ∈ S, ∀ d ∈ S, segment c d ⊆ S) {p q z : X}
    (hp : p ∈ S) (hpmin : ∀ r ∈ S, dist z p ≤ dist z r)
    (hq : q ∈ S) (hqmin : ∀ r ∈ S, dist z q ≤ dist z r) : p = q := by
  by_contra hpq
  obtain ⟨γ, hγ⟩ := hseg p q
  let c := γ (dist p q / 2)
  have hhalf : dist p q / 2 ∈ Icc 0 (dist p q) := by
    exact ⟨by positivity, by linarith [dist_nonneg (x := p) (y := q)]⟩
  have hcseg : c ∈ segment p q := by
    rw [segment_eq_image h4 hγ]
    exact ⟨dist p q / 2, hhalf, rfl⟩
  have hc : c ∈ S := hclosed p hp q hq hcseg
  have hpc : dist p c = dist p q / 2 := hγ.dist_left hhalf
  have hcq : dist c q = dist p q / 2 := by
    rw [hγ.dist_right hhalf]
    ring
  have heq : dist z p = dist z q := le_antisymm (hpmin q hq) (hqmin p hp)
  have h := h4 z c p q
  rw [dist_comm c p, hpc, hcq, heq, max_self] at h
  have hmin := hpmin c hc
  have hpos : 0 < dist p q := dist_pos.mpr hpq
  linarith

/-- Every point has exactly one nearest point in a nonempty finite real-tree span. -/
theorem exists_unique_spanProjection {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) (z : X) :
    ∃! p : X, p ∈ span x ∧ ∀ q ∈ span x, dist z p ≤ dist z q := by
  obtain ⟨p, hp, hpmin⟩ :=
    (isCompact_span h4 hseg x).exists_infDist_eq_dist (span_nonempty x) z
  have hmin : ∀ q ∈ span x, dist z p ≤ dist z q := by
    intro q hq
    rw [← hpmin]
    exact infDist_le_dist_of_mem hq
  refine ⟨p, ⟨hp, hmin⟩, ?_⟩
  intro q hq
  exact dist_minimizer_unique h4 hseg (fun c hc d hd ↦ segment_subset_span h4 hseg x hc hd)
    hq.1 hq.2 hp hmin

/-- The unique nearest-point projection onto a nonempty finite span. -/
noncomputable def spanProjection {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (z : X) : X :=
  Classical.choose (exists_unique_spanProjection h4 hseg x z).exists

/-- The span projection belongs to its target span. -/
theorem spanProjection_mem {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) (z : X) :
    spanProjection h4 hseg x z ∈ span x := by
  exact (Classical.choose_spec (exists_unique_spanProjection h4 hseg x z).exists).1

/-- The span projection minimizes distance to every point of the span. -/
theorem dist_spanProjection_le {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) (z : X)
    {q : X} (hq : q ∈ span x) :
    dist z (spanProjection h4 hseg x z) ≤ dist z q := by
  exact (Classical.choose_spec (exists_unique_spanProjection h4 hseg x z).exists).2 q hq

/-- The distance to the span projection realizes the metric infimum distance to the span. -/
theorem dist_spanProjection {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) (z : X) :
    dist z (spanProjection h4 hseg x z) = infDist z (span x) := by
  apply le_antisymm
  · obtain ⟨q, hq, hqeq⟩ :=
      (isCompact_span h4 hseg x).exists_infDist_eq_dist (span_nonempty x) z
    rw [hqeq]
    exact dist_spanProjection_le h4 hseg x z hq
  · exact infDist_le_dist_of_mem (spanProjection_mem h4 hseg x z)

/-- Any nearest point in the span equals the chosen span projection. -/
theorem eq_spanProjection {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) (z p : X)
    (hp : p ∈ span x) (hmin : ∀ q ∈ span x, dist z p ≤ dist z q) :
    p = spanProjection h4 hseg x z := by
  exact (exists_unique_spanProjection h4 hseg x z).unique ⟨hp, hmin⟩
    ⟨spanProjection_mem h4 hseg x z, fun q hq ↦ dist_spanProjection_le h4 hseg x z hq⟩

/-- Projection of a point already in the span fixes that point. -/
theorem spanProjection_of_mem {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) (z : X)
    (hz : z ∈ span x) : spanProjection h4 hseg x z = z := by
  symm
  apply eq_spanProjection h4 hseg x z z hz
  intro q _
  simp only [dist_self]
  exact dist_nonneg

/-- The projection of `z` lies between `z` and every point `q` of the span. -/
theorem dist_eq_dist_spanProjection_add_dist {m : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (y : Fin (m + 1) → X) (z : X) {q : X}
    (hq : q ∈ span y) :
    dist z q = dist z (spanProjection h4 hseg y z) + dist (spanProjection h4 hseg y z) q := by
  let p := spanProjection h4 hseg y z
  let g := Metric.gromovProduct p z q
  obtain ⟨γ, hγ⟩ := hseg p q
  have hg : g ∈ Icc 0 (dist p q) :=
    ⟨Metric.gromovProduct_nonneg p z q, Metric.gromovProduct_le_dist_right p z q⟩
  let c := γ g
  have hcseg : c ∈ segment p q := by
    rw [segment_eq_image h4 hγ]
    exact ⟨g, hg, rfl⟩
  have hc : c ∈ span y := segment_subset_span h4 hseg y (spanProjection_mem h4 hseg y z) hq hcseg
  have hmin := dist_spanProjection_le h4 hseg y z hc
  have h := h4 z c p q
  rw [hγ.dist_right hg, dist_comm c p, hγ.dist_left hg] at h
  have hm := (add_le_add hmin le_rfl).trans h
  have hgdef : g = (dist z p + dist p q - dist z q) / 2 := by
    simp only [g, Metric.gromovProduct_eq, dist_comm p z]
  rcases le_max_iff.mp hm with hm | hm <;> linarith [dist_triangle z p q]
/-- The `i`-th stick length minimizes `(D (i+1) j + D (i+1) k - D j k) / 2` over all
ordered pairs `(j,k)` of prefix indices `0 ≤ j,k ≤ i`, diagonal pairs included. On arbitrary raw
`D` this is only a total algebraic expression; its geometric meaning requires the literal
`distanceMatrix` equation. -/
noncomputable def stickLength {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i : Fin n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : Fin (i.val + 1) × Fin (i.val + 1) =>
    (D i.succ (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.1) +
      D i.succ (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.2) -
      D (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.1)
        (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.2)) / 2

/-- All stick coordinates of a finite sampled-distance matrix. For a one-point sample this
vector is empty. Raw values acquire their geometric interpretation through `distanceMatrix`. -/
noncomputable abbrev stickCoordinates {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Fin n → ℝ :=
  stickLength D

/-- Each stick coordinate is continuous in the raw distance-matrix entries. -/
theorem continuous_stickLength {n : ℕ} (i : Fin n) :
    Continuous (fun D : Fin (n + 1) → Fin (n + 1) → ℝ => stickLength D i) := by
  unfold stickLength
  fun_prop

/-- The full stick-coordinate vector is continuous in the raw distance-matrix entries. -/
theorem continuous_stickCoordinates (n : ℕ) :
    Continuous (fun D : Fin (n + 1) → Fin (n + 1) → ℝ => stickCoordinates D) := by
  exact continuous_pi fun i ↦ continuous_stickLength i

private theorem gromovProduct_le_dist_of_mem_segment {w a b p : X}
    (hp : p ∈ segment a b) : Metric.gromovProduct w a b ≤ dist w p := by
  rw [mem_segment_iff] at hp
  simp only [Metric.gromovProduct_eq]
  have hpa := dist_comm p a
  linarith [dist_triangle w p a, dist_triangle w p b]

private theorem exists_segmentProjection (h4 : FourPoint X) {w a b : X} {γ : ℝ → X}
    (hγ : IsSegment a b γ) :
    ∃ c ∈ segment a b, dist w c = Metric.gromovProduct w a b ∧
      ∀ p ∈ segment a b, dist w c ≤ dist w p := by
  let t := Metric.gromovProduct a w b
  have ht : t ∈ Icc 0 (dist a b) :=
    ⟨Metric.gromovProduct_nonneg a w b, Metric.gromovProduct_le_dist_right a w b⟩
  let c := γ t
  have hc : c ∈ segment a b := by
    rw [segment_eq_image h4 hγ]
    exact ⟨t, ht, rfl⟩
  have hac : dist a c = t := hγ.dist_left ht
  have hcb : dist c b = dist a b - t := hγ.dist_right ht
  have hle := h4 w c a b
  rw [dist_comm c a, hac, hcb] at hle
  have hupper : dist w c ≤ Metric.gromovProduct w a b := by
    simp only [Metric.gromovProduct_eq] at hle ⊢
    simp only [t, Metric.gromovProduct_eq] at hle hac hcb
    have hwa := dist_comm w a
    have hwb := dist_comm w b
    rcases le_max_iff.mp hle with h | h <;> linarith
  refine ⟨c, hc, le_antisymm hupper (gromovProduct_le_dist_of_mem_segment hc), ?_⟩
  intro p hp
  rw [le_antisymm hupper (gromovProduct_le_dist_of_mem_segment hc)]
  exact gromovProduct_le_dist_of_mem_segment hp

/-- The matrix stick length is exactly the distance from the new point to its prefix span. -/
theorem stickLength_distanceMatrix {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X) (i : Fin n) :
    stickLength (distanceMatrix (n + 1) x) i =
      infDist (x i.succ) (span (prefixSample x i)) := by
  obtain ⟨q, hq, hqeq⟩ := (isCompact_span h4 hseg (prefixSample x i)).exists_infDist_eq_dist
    ⟨prefixSample x i 0, sample_mem_span _ 0⟩ (x i.succ)
  simp only [span, mem_iUnion] at hq
  obtain ⟨j, k, hq⟩ := hq
  apply le_antisymm
  · rw [hqeq]
    calc
      stickLength (distanceMatrix (n + 1) x) i ≤
          (dist (x i.succ) (prefixSample x i j) + dist (x i.succ) (prefixSample x i k) -
            dist (prefixSample x i j) (prefixSample x i k)) / 2 := by
        exact Finset.inf'_le _ (Finset.mem_univ (j, k))
      _ ≤ dist (x i.succ) q := by
        rw [← Metric.gromovProduct_eq]
        exact gromovProduct_le_dist_of_mem_segment hq
  · apply Finset.le_inf'
    intro p hp
    let j : Fin (i.val + 1) := p.1
    let k : Fin (i.val + 1) := p.2
    obtain ⟨θ, hθ⟩ := hseg (prefixSample x i j) (prefixSample x i k)
    obtain ⟨c, hcseg, hcdist, -⟩ := exists_segmentProjection h4 hθ (w := x i.succ)
    have hc : c ∈ span (prefixSample x i) := mem_iUnion_of_mem j (mem_iUnion_of_mem k hcseg)
    calc
      infDist (x i.succ) (span (prefixSample x i)) ≤ dist (x i.succ) c :=
        infDist_le_dist_of_mem hc
      _ = (distanceMatrix (n + 1) x i.succ
          (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.1) +
        distanceMatrix (n + 1) x i.succ
          (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.2) -
        distanceMatrix (n + 1) x
          (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.1)
          (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.2)) / 2 := by
        rw [hcdist]
        simp only [distanceMatrix, prefixSample, Fin.take_apply, j, k, Metric.gromovProduct_eq]

/-- Genuine distance-matrix sticks are nonnegative. -/
theorem stickLength_distanceMatrix_nonneg {n : ℕ} (x : Fin (n + 1) → X) (i : Fin n) :
    0 ≤ stickLength (distanceMatrix (n + 1) x) i := by
  rw [stickLength]
  apply Finset.le_inf'
  intro p hp
  simp only [distanceMatrix]
  rw [← Metric.gromovProduct_eq]
  exact Metric.gromovProduct_nonneg _ _ _

/-- If the new sample repeats any point of its prefix, the corresponding stick vanishes. -/
theorem stickLength_distanceMatrix_eq_zero_of_eq {n : ℕ} (x : Fin (n + 1) → X) (i : Fin n)
    (j : Fin (i.val + 1)) (h : x i.succ = prefixSample x i j) :
    stickLength (distanceMatrix (n + 1) x) i = 0 := by
  apply le_antisymm ?_ (stickLength_distanceMatrix_nonneg x i)
  rw [stickLength]
  have hle := Finset.inf'_le (s := (Finset.univ : Finset (Fin (i.val + 1) × Fin (i.val + 1))))
    (f := fun p : Fin (i.val + 1) × Fin (i.val + 1) =>
      (distanceMatrix (n + 1) x i.succ
        (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.1) +
      distanceMatrix (n + 1) x i.succ
        (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.2) -
      distanceMatrix (n + 1) x
        (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.1)
        (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) p.2)) / 2)
    (Finset.mem_univ (j, j))
  simpa only [distanceMatrix, prefixSample, Fin.take_apply, h, dist_self, sub_self, zero_add,
    zero_div] using hle

/-- The finite family `x` is an `ε`-net when every point is strictly within `ε` of a sample.
For `Fin 0`, this requires an empty ambient space and then holds for every radius. -/
def IsNet {n : ℕ} (x : Fin n → X) (ε : ℝ) : Prop :=
  ∀ y : X, ∃ i, dist y (x i) < ε

/-- The infimum of all positive radii for which the finite sample is an open net. It returns
`0` when no positive radius works. -/
noncomputable def netRadius {n : ℕ} (x : Fin (n + 1) → X) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ IsNet x ε}

/-- Net radii are nonnegative; the empty set of radii has real infimum zero. -/
theorem netRadius_nonneg {n : ℕ} (x : Fin (n + 1) → X) : 0 ≤ netRadius x := by
  exact Real.sInf_nonneg fun _ hε ↦ hε.1.le

/-- If the samples form an open `ε`-net, their span has Hausdorff distance at most `ε`. -/
theorem hausdorffDist_univ_span_le_of_isNet {n : ℕ} (x : Fin (n + 1) → X)
    {ε : ℝ} (hnet : IsNet x ε) : hausdorffDist (univ : Set X) (span x) ≤ ε := by
  obtain ⟨i, hi⟩ := hnet (x 0)
  have hε : 0 ≤ ε := dist_nonneg.trans hi.le
  apply hausdorffDist_le_of_mem_dist hε
  · intro y hy
    obtain ⟨j, hj⟩ := hnet y
    exact ⟨x j, sample_mem_span x j, hj.le⟩
  · intro y hy
    exact ⟨y, mem_univ y, by simpa using hε⟩

/-- On a bounded ambient space, Hausdorff distance to a finite span is at most its net radius. -/
theorem hausdorffDist_univ_span_le_netRadius {n : ℕ} (x : Fin (n + 1) → X)
    (hbounded : Bornology.IsBounded (Set.univ : Set X)) :
    hausdorffDist (univ : Set X) (span x) ≤ netRadius x := by
  obtain ⟨C, hC⟩ := hbounded.subset_closedBall (x 0)
  have hnet : IsNet x (max 1 (C + 1)) := by
    intro y
    refine ⟨0, (hC (mem_univ y)).trans_lt ?_⟩
    exact lt_of_lt_of_le (by linarith) (le_max_right 1 (C + 1))
  have hnonempty : {ε : ℝ | 0 < ε ∧ IsNet x ε}.Nonempty :=
    ⟨max 1 (C + 1), ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _), hnet⟩⟩
  exact le_csInf hnonempty fun ε hε ↦ hausdorffDist_univ_span_le_of_isNet x hε.2

end BGW.ContinuumTrees.RealTree
