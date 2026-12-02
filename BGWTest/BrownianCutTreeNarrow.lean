/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Fragmentation.BrownianCutTree

/-!
# Narrow checks for the Brownian cut tree
-/

@[expose] public section

namespace BGWTest.BrownianCutTree

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Fragmentation BGW.MetricMeasure
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RootedArcCompletion unitInterval

noncomputable section

private def threeEntries (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ × ℝ × ℝ :=
  (M 0 1, M 0 2, M 1 2)

private theorem continuous_threeEntries : Continuous threeEntries := by
  unfold threeEntries
  exact (continuous_apply_apply 0 1).prodMk
    ((continuous_apply_apply 0 2).prodMk (continuous_apply_apply 1 2))

private def threeDistances (A : RootedFourPointArray) : ℝ × ℝ × ℝ :=
  (dist (rootedLabelPoint A none) (rootedLabelPoint A (some 0)),
    dist (rootedLabelPoint A none) (rootedLabelPoint A (some 1)),
    dist (rootedLabelPoint A (some 0)) (rootedLabelPoint A (some 1)))

-- Use one source for the laws and one outcome for the geometry, distances and horizon limits.
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : ProbabilityMeasure Ω) (e : Ω → C(unitInterval, ℝ))
      (v : Ω → ℕ → unitInterval)
      (points : Ω → RainSlab → FiniteSlab)
      (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
      IsBrownianCutRainSource P e v points ξ ∧
      (P : Measure Ω).map (fun ω => brownianCutTree (e ω) (v ω) (points ω)) =
        (VervaatBridge.treeLaw : Measure RootedMeasuredGHSpace.{0}) ∧
      HasLaw (fun ω => threeEntries (brownianCutDistanceMatrix 1 (e ω) (v ω) (points ω)))
        (brownianMarkCoordinatesLaw.toMeasure.map (fun z =>
          threeEntries (brownianRootedInputMatrix 2 z.1 z.2))) (P : Measure Ω) ∧
        ∃ (ω : Ω) (hD : IsRootedFourPointArray
            (brownianCutDistanceArray (e ω) (v ω) (points ω))),
          let D := brownianCutDistanceArray (e ω) (v ω) (points ω)
          let A : RootedFourPointArray := ⟨D, hD⟩
          let M := brownianCutDistanceMatrix 1 (e ω) (v ω) (points ω)
          let H := fun T => brownianTruncatedCutMatrix 1 T (e ω) (v ω) (points ω)
          let ℓ := codedStickLengths (e ω) (v ω)
          (∀ i, dist (rootedLabelPoint A none) (rootedLabelPoint A (some i)) =
            D none (some i)) ∧
          dist (rootedLabelPoint A (some 0)) (rootedLabelPoint A (some 1)) = D (some 0) (some 1) ∧
          threeEntries M = threeDistances A ∧
          rootedEmpiricalPrefix A 0 = diracProba (rootedLabelPoint A (some 1)) ∧
          RootedReconstructionGood D ∧
          CompactSpace (RootedArcCompletion A) ∧
          DenseRange (rootedPositiveLabels A) ∧
          IsRealTree (RootedArcCompletion A) ∧
          (∃ ν : ProbabilityMeasure (RootedArcCompletion A),
            Tendsto (rootedEmpiricalPrefix A) atTop (𝓝 ν)) ∧
          (∀ i, IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) i) (Ici 0) ∧
            dist (rootedArcRoot A) (rootedLabelPoint A (some i)) =
              ∫ s in Ici 0, brownianCutMass (e ω) (v ω) (points ω) i s) ∧
          horizonRainMeasure ℓ (points ω) 0 = 0 ∧
          (∀ i j, H 0 i j = 0) ∧
          (∀ {T₁ T₂}, 0 < T₁ → T₁ ≤ T₂ →
            horizonRainMeasure ℓ (points ω) T₁ =
              (horizonRainMeasure ℓ (points ω) T₂).restrict {p | p.1 ∈ Ioc 0 T₁} ∧
            ∀ i j, H T₁ i j ≤ H T₂ i j) ∧
          Tendsto (fun T => threeEntries (H T)) atTop (𝓝 (threeEntries M)) := by
  obtain ⟨Ω, mΩ, hΩ, P, e, v, points, ξ, hP⟩ := exists_brownianCutRainSource
  let : MeasurableSpace Ω := mΩ
  let : StandardBorelSpace Ω := hΩ
  have hlaw := (brownianCutTree_hasLaw hP).map_eq
  have hprojection := (hasLaw_map continuous_threeEntries.measurable.aemeasurable).fun_comp
    (brownianCutDistanceMatrix_hasLaw_rooted hP 1)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map continuous_threeEntries.measurable
    (measurable_brownianRootedInputMatrix 2)] at hprojection
  have hevents := (ae_brownianCutTree_reconstructionGood hP).and
    ((ae_brownianCutTree_geometry hP).and
      ((ae_brownianCutTree_empiricalConverges hP).and
        ((ae_brownianCutTree_dist_root_label hP).and
          (ae_tendsto_brownianTruncatedCutMatrix hP))))
  obtain ⟨ω, hgood, hgeometry, hconverges, hmass, hlim⟩ := hevents.exists
  obtain ⟨hD, hmass⟩ := hmass
  let A : RootedFourPointArray := ⟨brownianCutDistanceArray (e ω) (v ω) (points ω), hD⟩
  obtain ⟨_, ⟨⟨_, hcompact⟩, ⟨_, hdense⟩⟩, _⟩ := hgeometry
  obtain ⟨_, hconverges⟩ := hconverges
  have hentries :
      threeEntries (brownianCutDistanceMatrix 1 (e ω) (v ω) (points ω)) =
        threeDistances A := by
    unfold threeDistances
    rw [dist_rootedLabelPoint, dist_rootedLabelPoint, dist_rootedLabelPoint]
    rfl
  refine ⟨Ω, mΩ, hΩ, P, e, v, points, ξ, hP, hlaw, hprojection, ω, hD, ?_⟩
  refine ⟨fun i => dist_rootedLabelPoint A none (some i),
    dist_rootedLabelPoint A (some 0) (some 1), hentries, rootedEmpiricalPrefix_zero A,
    hgood, hcompact, hdense, isRealTree_rootedArcCompletion A, hconverges, hmass,
    horizonRainMeasure_zero _ _,
    brownianTruncatedCutMatrix_zero 1 (e ω) (v ω) (points ω), ?_, ?_⟩
  · intro T₁ T₂ _ hT
    exact ⟨horizonRainMeasure_mono _ _ hT,
      fun i j => brownianTruncatedCutMatrix_mono 1 (e ω) (v ω) (points ω) i j hT⟩
  · exact (continuous_threeEntries.tendsto _).comp (hlim 1)

-- The deterministic one-cut tent from the one-cut tent fixture.
private def tentExcursion : C(unitInterval, ℝ) :=
  ⟨fun t => min t.val (1 - t.val), by fun_prop⟩

private abbrev tentCode := codedExcursion tentExcursion
private abbrev midTime : unitInterval := ⟨1 / 2, by norm_num⟩
private abbrev quarterTime : unitInterval := ⟨1 / 4, by norm_num⟩
private abbrev thirdQuarterTime : unitInterval := ⟨3 / 4, by norm_num⟩

private def tentTimes : ℕ → unitInterval := fun _ => midTime
private abbrev tentMarks := codedMarks tentExcursion tentTimes
private abbrev tentRoot := tentMarks 0
private abbrev tentPeak := tentMarks 1

private theorem tentCode_apply (s : unitInterval) :
    tentCode s = 2 * min s.val (1 - s.val) := rfl

private theorem tentCode_bounds (s : unitInterval) : 0 ≤ tentCode s ∧ tentCode s ≤ 1 := by
  rw [tentCode_apply]
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  rcases le_total s.val (1 - s.val) with ht | ht
  · rw [min_eq_left ht]
    constructor <;> linarith
  · rw [min_eq_right ht]
    constructor <;> linarith

private theorem tentCodingDist (s t : unitInterval) :
    Coding.codingDist tentCode s t = |tentCode s - tentCode t| := by
  have h : Coding.intervalMin tentCode s t = min (tentCode s) (tentCode t) := by
    refine le_antisymm (le_min (Coding.intervalMin_le_left _ _ _)
      (Coding.intervalMin_le_right _ _ _)) (Coding.le_intervalMin _ _ _ ?_)
    intro r hr
    rw [tentCode_apply, tentCode_apply, tentCode_apply]
    have hm : 2 * min r.val (1 - r.val) = min (2 * r.val) (2 * (1 - r.val)) :=
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [hm]
    have h₁ : min s.val t.val ≤ r.val := hr.1
    have h₂ : r.val ≤ max s.val t.val := hr.2
    rcases le_total s.val t.val with hst | hts
    · rw [min_eq_left hst] at h₁
      rw [max_eq_right hst] at h₂
      exact le_min ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans h₁) (by norm_num : (0 : ℝ) ≤ 2)))
        ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (sub_le_sub_left h₂ _)) (by norm_num : (0 : ℝ) ≤ 2)))
    · rw [min_eq_right hts] at h₁
      rw [max_eq_left hts] at h₂
      exact le_min ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans h₁) (by norm_num : (0 : ℝ) ≤ 2)))
        ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (sub_le_sub_left h₂ _)) (by norm_num : (0 : ℝ) ≤ 2)))
  rw [Coding.codingDist, h]
  rcases le_total (tentCode s) (tentCode t) with hst | hts
  · rw [min_eq_left hst, abs_of_nonpos (sub_nonpos.mpr hst)]
    ring
  · rw [min_eq_right hts, abs_of_nonneg (sub_nonneg.mpr hts)]
    ring

private theorem tentRoot_eq : tentRoot = Coding.projection tentCode 0 := codedMarks_zero _ _
private theorem tentPeak_eq : tentPeak = Coding.projection tentCode midTime := codedMarks_succ _ _ _

private theorem tentRoot_dist_proj (t : unitInterval) :
    dist tentRoot (Coding.projection tentCode t) = tentCode t := by
  rw [tentRoot_eq, Coding.dist_projection, tentCodingDist]
  have h0 : tentCode 0 = 0 := by
    rw [tentCode_apply]
    norm_num
  rw [h0, zero_sub, abs_neg, abs_of_nonneg (tentCode_bounds t).1]

private theorem tentRoot_dist_peak : dist tentRoot tentPeak = 1 := by
  rw [tentPeak_eq, tentRoot_dist_proj, tentCode_apply]
  norm_num

private abbrev tentRealize (k : ℕ) (u : ℝ) : Coding.Space tentCode :=
  realizedCutPoint (Coding.fourPoint tentCode)
    (fun a b => (Coding.isRealTree tentCode a b).1) tentMarks k u

private theorem tent_firstStick : sampledStickSequence tentMarks 0 = 1 := by
  let F := Coding.fourPoint tentCode
  let G a b := (Coding.isRealTree tentCode a b).1
  rw [sampledStickSequence_eq_dist_spanProjection F G]
  have hp := spanProjection_mem F G (fun i : Fin 1 => tentMarks i.val) tentPeak
  have he : (fun i : Fin 1 => tentMarks i.val) = fun _ => tentRoot := by
    funext i
    fin_cases i
    rfl
  rw [he] at hp
  have hm : span (fun _ : Fin 1 => tentRoot) = {tentRoot} := by
    ext x
    simp [span, mem_segment_iff]
    change dist tentRoot x + dist x tentRoot = 0 ↔ x = tentRoot
    rw [_root_.dist_comm tentRoot x, ← two_mul]
    simp
  rw [hm] at hp
  rw [he, Set.mem_singleton_iff.mp hp]
  exact (_root_.dist_comm tentPeak tentRoot).trans tentRoot_dist_peak

private abbrev tentCut := Coding.projection tentCode quarterTime

private theorem tentRealize_cut : tentRealize 0 (1 / 2) = tentCut := by
  have hu : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < sampledStickSequence tentMarks 0 := by
    rw [tent_firstStick]
    norm_num
  have hd := (realizedCutPoint_mem_segment (Coding.fourPoint tentCode)
    (fun a b => (Coding.isRealTree tentCode a b).1) tentMarks 0 hu).2
  obtain ⟨t, ht⟩ := Coding.projection_surjective tentCode (tentRealize 0 (1 / 2))
  change dist tentPeak (tentRealize 0 (1 / 2)) = (1 / 2 : ℝ) at hd
  rw [← ht, tentPeak_eq, Coding.dist_projection, tentCodingDist,
    show tentCode midTime = 1 by rw [tentCode_apply]; norm_num,
    abs_of_nonneg (sub_nonneg.mpr (tentCode_bounds t).2)] at hd
  have hq : tentCode quarterTime = 1 / 2 := by rw [tentCode_apply]; norm_num
  apply dist_eq_zero.mp
  rw [← ht, Coding.dist_projection, tentCodingDist, hq]
  rw [show tentCode t = 1 / 2 by linarith, sub_self, abs_zero]

private def tentPoints (q : RainSlab) : FiniteSlab :=
  if q = (0, 0, 0) then ⟨1, fun _ => (1 / 2, 1 / 2)⟩ else ⟨0, Fin.elim0⟩

private abbrev tentLocations := brownianCutLocations tentExcursion tentTimes tentPoints

private theorem tent_cutLocations (s : ℝ) :
    tentLocations s =
      if (1 / 2 : ℝ) ≤ s then {tentCut} else ∅ := by
  ext z
  change z ∈ geometricRain (Coding.fourPoint tentCode)
    (fun a b => (Coding.isRealTree tentCode a b).1) tentMarks tentPoints s ↔ _
  rw [mem_geometricRain_iff, geometricRainMeasure_apply]
  · rw [tsum_eq_single (0, 0, 0)]
    · have hSlab : tentPoints (0, 0, 0) = ⟨1, fun _ => (1 / 2, 1 / 2)⟩ := by
        simp [tentPoints]
      have hlen : sampledStickSequence tentMarks 0 = 1 := tent_firstStick
      have ht₀ : 0 < (1 / 2 : ℝ≥0) := by positivity
      have ht₁ : (1 / 2 : ℝ≥0) ≤ 1 := by
        exact_mod_cast (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      have hu₀ : 0 < (1 / 2 : ℝ) := by norm_num
      have hu₁ : (1 / 2 : ℝ) < 1 := by norm_num
      simp only [Nat.cast_zero, zero_add, hlen]
      generalize hc : tentPoints (0, 0, 0) = c
      rw [hSlab] at hc
      subst c
      simp only [Fin.sum_univ_one, ht₀, ht₁, hu₀, hu₁, and_self, ite_true]
      change ({p : ℝ≥0 × Coding.Space tentCode | (p.1 : ℝ) ≤ s ∧ p.2 = z}.indicator
        (fun _ => (1 : ℝ≥0∞)) ((1 / 2 : ℝ≥0), tentRealize 0 (1 / 2))) ≠ 0 ↔ _
      rw [tentRealize_cut]
      let B : Set (ℝ≥0 × Coding.Space tentCode) := {p | (p.1 : ℝ) ≤ s ∧ p.2 = z}
      let p : ℝ≥0 × Coding.Space tentCode := (1 / 2, tentCut)
      change B.indicator (fun _ => (1 : ℝ≥0∞)) p ≠ 0 ↔ _
      have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      have hm : p ∈ B ↔ (1 / 2 : ℝ) ≤ s ∧ tentCut = z := by
        change (((1 / 2 : ℝ≥0) : ℝ) ≤ s ∧ tentCut = z) ↔ _
        rw [hcoe]
      by_cases h : (1 / 2 : ℝ) ≤ s
      · rw [ite_eq_left h]
        by_cases hz : tentCut = z
        · rw [Set.indicator_of_mem (hm.mpr ⟨h, hz⟩)]
          simp [hz.symm]
        · rw [Set.indicator_of_notMem (fun hh => hz (hm.mp hh).2)]
          simp [Ne.symm hz]
      · rw [ite_eq_right h, Set.indicator_of_notMem (fun hh => h (hm.mp hh).1)]
        simp
    · intro q hq
      simp [tentPoints, hq]
  · exact (measurableSet_le measurable_fst.coe_nnreal_real measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)

private theorem tent_cut_mem_segment_root (z : Coding.Space tentCode) :
    tentCut ∈ RealTree.segment tentRoot z ↔ (1 / 2 : ℝ) ≤ dist tentRoot z := by
  obtain ⟨t, rfl⟩ := Coding.projection_surjective tentCode z
  have hq : tentCode quarterTime = 1 / 2 := by rw [tentCode_apply]; norm_num
  rw [mem_segment_iff, tentRoot_dist_proj, tentRoot_dist_proj,
    Coding.dist_projection, tentCodingDist, hq]
  rcases le_total (tentCode t) (1 / 2 : ℝ) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> intro hh <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> intro hh <;> linarith

private theorem tent_cut_mem_segment_peak (z : Coding.Space tentCode) :
    tentCut ∈ RealTree.segment tentPeak z ↔ dist tentRoot z ≤ (1 / 2 : ℝ) := by
  obtain ⟨t, rfl⟩ := Coding.projection_surjective tentCode z
  have hq : tentCode quarterTime = 1 / 2 := by rw [tentCode_apply]; norm_num
  have hm : tentCode midTime = 1 := by rw [tentCode_apply]; norm_num
  rw [mem_segment_iff, tentRoot_dist_proj, tentPeak_eq,
    Coding.dist_projection, Coding.dist_projection, Coding.dist_projection,
    tentCodingDist, tentCodingDist, tentCodingDist, hq, hm, abs_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 1 - 1 / 2), abs_of_nonneg (sub_nonneg.mpr (tentCode_bounds t).2)]
  rcases le_total (tentCode t) (1 / 2 : ℝ) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> intro hh <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> intro hh <;> linarith

private abbrev tentMass := (Coding.mass tentCode : Measure (Coding.Space tentCode))

private theorem tentComponent_root (s : ℝ) (hs : 1 / 2 ≤ s) :
    fullComponent tentLocations s tentRoot = {z | dist tentRoot z < 1 / 2} := by
  ext z
  rw [mem_fullComponent_iff_disjoint_segment (Coding.fourPoint tentCode)
    (fun a b => (Coding.isRealTree tentCode a b).1), tent_cutLocations, ite_eq_left hs,
    Set.disjoint_singleton_right, tent_cut_mem_segment_root]
  exact not_le

private theorem tentComponent_peak (s : ℝ) (hs : 1 / 2 ≤ s) :
    fullComponent tentLocations s tentPeak = {z | (1 / 2 : ℝ) < dist tentRoot z} := by
  ext z
  rw [mem_fullComponent_iff_disjoint_segment (Coding.fourPoint tentCode)
    (fun a b => (Coding.isRealTree tentCode a b).1), tent_cutLocations, ite_eq_left hs,
    Set.disjoint_singleton_right, tent_cut_mem_segment_peak]
  exact not_le

private theorem tentSeparation :
    firstSeparation tentLocations tentRoot tentPeak = ENNReal.ofReal (1 / 2) := by
  have heq : separationTimes tentLocations tentRoot tentPeak = Ici (1 / 2 : ℝ) := by
    ext s
    change (0 ≤ s ∧ fullComponent tentLocations s tentRoot ≠ fullComponent tentLocations s
      tentPeak) ↔ (1 / 2 : ℝ) ≤ s
    by_cases h : (1 / 2 : ℝ) ≤ s
    · refine ⟨fun _ => h, fun _ => ⟨by linarith, ?_⟩⟩
      rw [tentComponent_root s h, tentComponent_peak s h]
      intro he
      have hr : tentRoot ∈ {z : Coding.Space tentCode | dist tentRoot z < 1 / 2} := by
        simp
      rw [he] at hr
      change (1 / 2 : ℝ) < dist tentRoot tentRoot at hr
      rw [dist_self] at hr
      linarith
    · have hf (x : Coding.Space tentCode) : fullComponent tentLocations s x = univ := by
        ext z
        rw [mem_fullComponent_iff_disjoint_segment (Coding.fourPoint tentCode)
          (fun a b => (Coding.isRealTree tentCode a b).1), tent_cutLocations, ite_eq_right h]
        simp
      rw [hf, hf]
      exact ⟨fun h' => (h'.2 rfl).elim, fun h' => (h h').elim⟩
  rw [firstSeparation, heq]
  refine le_antisymm (sInf_le ⟨1 / 2, le_rfl, rfl⟩) (le_sInf ?_)
  intro x hx
  obtain ⟨u, hu, hEq⟩ := hx
  rw [← hEq]
  exact ENNReal.ofReal_le_ofReal hu

private theorem tentCut_null : tentMass {tentCut} = 0 := by
  rw [Coding.mass_apply tentCode (measurableSet_singleton _)]
  have hq : tentCode quarterTime = 1 / 2 := by rw [tentCode_apply]; norm_num
  have hsub : Coding.projection tentCode ⁻¹' {tentCut} ⊆ {quarterTime, thirdQuarterTime} := by
    intro t ht
    have hd := congrArg (dist tentRoot) (Set.mem_singleton_iff.mp ht)
    rw [tentRoot_dist_proj, tentRoot_dist_proj, hq, tentCode_apply] at hd
    rcases le_total t.val (1 - t.val) with h | h
    · rw [min_eq_left h] at hd
      exact Or.inl (Subtype.ext (show t.val = 1 / 4 by linarith))
    · rw [min_eq_right h] at hd
      exact Or.inr (Set.mem_singleton_iff.mpr
        (Subtype.ext (show t.val = 3 / 4 by linarith)))
  apply measure_mono_null hsub
  change volume ({quarterTime} ∪ {thirdQuarterTime}) = 0
  exact measure_union_null (measure_singleton _) (measure_singleton _)

private theorem tentMass_sum (s : ℝ) (hs : 1 / 2 ≤ s) :
    brownianCutMass tentExcursion tentTimes tentPoints 0 s +
      brownianCutMass tentExcursion tentTimes tentPoints 1 s = 1 := by
  let A : Set (Coding.Space tentCode) := {z | dist tentRoot z < 1 / 2}
  let B : Set (Coding.Space tentCode) := {z | (1 / 2 : ℝ) < dist tentRoot z}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (measurable_const.dist measurable_id)
  have hd : Disjoint A B := Set.disjoint_left.mpr fun z ha hb => by
    change dist tentRoot z < 1 / 2 at ha
    change (1 / 2 : ℝ) < dist tentRoot z at hb
    exact hb.not_gt ha
  have hUnion : A ∪ B = {tentCut}ᶜ := by
    ext z
    obtain ⟨t, rfl⟩ := Coding.projection_surjective tentCode z
    have hq : tentCode quarterTime = 1 / 2 := by rw [tentCode_apply]; norm_num
    have hd' : Coding.projection tentCode t = tentCut ↔ tentCode t = 1 / 2 := by
      rw [← dist_eq_zero, Coding.dist_projection, tentCodingDist, hq, abs_eq_zero, sub_eq_zero]
    simp only [A, B, Set.mem_union, mem_ofPred_eq, tentRoot_dist_proj, mem_compl_iff,
      mem_singleton_iff, hd', ← ne_iff_lt_or_gt]
  change tentMass.real (fullComponent tentLocations s tentRoot) +
    tentMass.real (fullComponent tentLocations s tentPeak) = 1
  rw [tentComponent_root s hs, tentComponent_peak s hs]
  change tentMass.real A + tentMass.real B = _
  rw [← measureReal_union hd hB, hUnion, measureReal_def, measure_compl
    (measurableSet_singleton _) (by rw [tentCut_null]; exact ENNReal.zero_ne_top),
    tentCut_null, tsub_zero, measure_univ, ENNReal.toReal_one]

example : brownianTruncatedCutMatrix 1 (1 / 4) tentExcursion tentTimes tentPoints 1 2 = 0 ∧
    brownianTruncatedCutMatrix 1 1 tentExcursion tentTimes tentPoints 1 2 = 1 / 2 := by
  have hDom (T : ℝ≥0) :
      {s ∈ Ioc (0 : ℝ) (T : ℝ) | firstSeparation tentLocations tentRoot tentPeak ≤
          ENNReal.ofReal s} = Icc (1 / 2) (T : ℝ) := by
    ext s
    simp only [tentSeparation, mem_ofPred_eq, mem_Ioc, mem_Icc]
    constructor
    · exact fun h => ⟨(ENNReal.ofReal_le_ofReal_iff h.1.1.le).mp h.2, h.1.2⟩
    · exact fun h => ⟨⟨by linarith [h.1], h.2⟩, ENNReal.ofReal_le_ofReal h.1⟩
  change (∫ s in {s ∈ Ioc 0 ((1 / 4 : ℝ≥0) : ℝ) |
    firstSeparation tentLocations tentRoot tentPeak ≤ ENNReal.ofReal s},
    brownianCutMass tentExcursion tentTimes tentPoints 0 s +
      brownianCutMass tentExcursion tentTimes tentPoints 1 s) = 0 ∧
    (∫ s in {s ∈ Ioc 0 ((1 : ℝ≥0) : ℝ) |
    firstSeparation tentLocations tentRoot tentPeak ≤ ENNReal.ofReal s},
    brownianCutMass tentExcursion tentTimes tentPoints 0 s +
      brownianCutMass tentExcursion tentTimes tentPoints 1 s) = 1 / 2
  rw [hDom, hDom]
  constructor
  · rw [Icc_eq_empty (by norm_num), setIntegral_empty]
  · rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1 : ℝ))]
    · norm_num [measureReal_def, Real.volume_Icc]
    · exact fun s hs => tentMass_sum s hs.1

example : brownianTruncatedCutMatrix 1 0 tentExcursion tentTimes tentPoints 1 2 = 0 :=
  brownianTruncatedCutMatrix_zero _ _ _ _ _ _

-- On the constructed Brownian cut-rain source, the excursion marginal is the literal radial
-- law, and the cut tree has the literal standard Brownian CRT law.
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω)
    (e : Ω → C(unitInterval, ℝ)),
    (P : Measure Ω).map e =
      (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))).map
        StandardBrownianExcursion.radialPath := by
  obtain ⟨Ω, _, _, P, e, v, points, ξ, hP⟩ := exists_brownianCutRainSource
  exact ⟨Ω, _, P, e, by
    rw [hP.map_excursion_standard, StandardBrownianExcursion.coe_law]⟩

example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω)
    (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
    (points : Ω → RainSlab → FiniteSlab),
    (P : Measure Ω).map (fun ω => brownianCutTree (e ω) (v ω) (points ω)) =
      (StandardBrownianExcursion.treeLaw : Measure RootedMeasuredGHSpace.{0}) := by
  obtain ⟨Ω, _, _, P, e, v, points, ξ, hP⟩ := exists_brownianCutRainSource
  exact ⟨Ω, _, P, e, v, points, (brownianCutTree_hasLaw_standard hP).map_eq⟩

end

end BGWTest.BrownianCutTree
