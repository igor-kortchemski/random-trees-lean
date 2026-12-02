/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Fragmentation.BrownianMarkedCuts

/-!
# Narrow checks for the coherent Brownian marked rain

The source checks use one excursion, mark and slab witness. The deterministic checks use the
reduced span with labels `0, 2, 2, …` in the real interval `[0, 2]`.
-/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators unitInterval

namespace BGW.Fragmentation.MarkedPoissonCutsTest

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Probability

private theorem noRain (ℓ : ℕ → ℝ) (hℓ : ∀ k, ℓ k ≤ 0)
    (points : RainSlab → FiniteSlab) (T : ℝ≥0) : horizonRainMeasure ℓ points T = 0 := by
  apply Measure.ext
  intro A hA
  have ht : MeasurableSet {p : ℝ≥0 × (ℕ × ℝ) | p.1 ∈ Ioc 0 T} :=
    measurableSet_Ioc.preimage measurable_fst
  rw [horizonRainMeasure, Measure.restrict_apply hA, rainMeasure_apply _ _ _ (hA.inter ht)]
  apply ENNReal.tsum_eq_zero.mpr
  intro q
  apply Finset.sum_eq_zero
  intro i _
  dsimp only
  split_ifs with hp
  · linarith [hp.2.2.2.2.1, hp.2.2.2.2.2, hℓ q.1]
  · rfl

/-- All three conditional conclusions can be applied on one common source. -/
example : stickExhaustionCutLaw (1 / 2) (fun _ => 0) = Measure.dirac 0 ∧
    stickExhaustionCutLaw (1 / 2) (fun _ => -1) = Measure.dirac 0 := by
  obtain ⟨Ω, mΩ, hBorel, P, hP, e, v, points, ξ, he, heLaw, hv, hvLaw,
    hslabs, hi, hev, hindep⟩ :=
    exists_brownianRainSource
  let _ : MeasurableSpace Ω := mΩ
  let _ : StandardBorelSpace Ω := hBorel
  let _ : IsProbabilityMeasure P := hP
  have hp q := (hslabs q).1
  have hξ q := (hslabs q).2.1
  have hrep q := (hslabs q).2.2
  have hgeometry := conditional_brownianGeometricRain_isPoissonRandomMeasure P e v he hv
    heLaw hvLaw hev points ξ hp hξ hrep hi hindep
  have hPRM := conditional_codedRain_isPoissonRandomMeasure P e v he hv
    points ξ hp hξ hrep hi hindep
  have hlaw := conditional_codedRain_law P e v he hv points ξ hp hξ hrep hi hindep
  have hdegenerate (ℓ : ℕ → ℝ) (hℓ : ∀ k, ℓ k ≤ 0) :
      stickExhaustionCutLaw (1 / 2) ℓ = Measure.dirac 0 := by
    rw [← horizonRain_law P ℓ points ξ hξ hrep hi,
      show (fun ω => horizonRainMeasure ℓ (points ω) (1 / 2)) = (fun _ => 0) from
        funext fun ω => noRain ℓ hℓ (points ω) (1 / 2)]
    simp [Measure.map_const]
  have hcheck : ∀ᵐ ω ∂P, True := by
    filter_upwards [hgeometry, hPRM, hlaw] with ω _ hω hωLaw
    let ℓ := codedStickLengths (e ω) (v ω)
    have hQuarter := hω (1 / 4)
    have hHalf := hω (1 / 2)
    have hHalfLaw := hωLaw (1 / 2)
    have hnest := horizonRainMeasure_mono ℓ (points ω)
      (T₁ := 1 / 4) (T₂ := 1 / 2)
        (by exact_mod_cast (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num))
    have hEmpty : (horizonRainMeasure ℓ (points ω) (1 / 4)).restrict
        {p | p.1 ∈ Ioc 0 0} = 0 :=
      (horizonRainMeasure_mono ℓ (points ω) (T₂ := 1 / 4) (T₁ := 0) zero_le).symm.trans
        (horizonRainMeasure_zero ℓ (points ω))
    have hMass := fullComponentMass_geometricRain_zero (Coding.mass (codedExcursion (e ω)))
      (Coding.fourPoint _) (fun a b => (Coding.isRealTree _ a b).1)
      (codedMarks (e ω) (v ω)) (points ω) (codedMarks (e ω) (v ω) 0)
    let hFour := Coding.fourPoint (codedExcursion (e ω))
    let hSegments a b := (Coding.isRealTree (codedExcursion (e ω)) a b).1
    let x := codedMarks (e ω) (v ω)
    let locate (p : Ω × (ℕ × ℝ)) := realizedCutPoint hFour hSegments x p.2.1 p.2.2
    have hLocate : Measurable locate :=
      (measurable_realizedCutPoint hFour hSegments x).comp measurable_snd
    obtain ⟨ζ, _, _, _, hDecoded, _⟩ := exists_measurableSet_fullComponent_codedRain
      hFour hSegments (1 / 2) ℓ _ _ hHalf locate hLocate
    have : Measurable (codedRainMarks ζ locate) := hDecoded
    trivial
  exact ⟨hdegenerate _ (fun _ => le_rfl), hdegenerate _ (fun _ => by norm_num)⟩

private abbrev Carrier := Icc (0 : ℝ) 2

private def zeroPoint : Carrier := ⟨0, by norm_num⟩
private def twoPoint : Carrier := ⟨2, by norm_num⟩
private def threeHalfPoint : Carrier := ⟨3 / 2, by norm_num⟩

private lemma h4_real : FourPoint ℝ := by
  intro a b c d
  simp only [Real.dist_eq]
  rcases abs_cases (a - b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    rcases abs_cases (c - d) with ⟨hcd, _⟩ | ⟨hcd, _⟩ <;> rw [hab, hcd]
  · apply (le_max_right _ _).trans'
    linarith only [le_abs_self (a - d), neg_le_abs (b - c)]
  · apply (le_max_left _ _).trans'
    linarith only [le_abs_self (a - c), neg_le_abs (b - d)]
  · apply (le_max_left _ _).trans'
    linarith only [neg_le_abs (a - c), le_abs_self (b - d)]
  · apply (le_max_right _ _).trans'
    linarith only [neg_le_abs (a - d), le_abs_self (b - c)]

private lemma hseg_real : ∀ x y : ℝ, ∃ γ, IsSegment x y γ := by
  intro x y
  rcases le_total x y with hxy | hyx
  · have hd : dist x y = y - x := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    refine ⟨fun t => x + t, add_zero _, ?_, ?_⟩
    · rw [hd]
      ring
    · intro a _ b _
      rw [Real.dist_eq, show x + a - (x + b) = a - b by ring]
  · have hd : dist x y = x - y := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    refine ⟨fun t => x - t, sub_zero _, ?_, ?_⟩
    · rw [hd]
      ring
    · intro a _ b _
      rw [Real.dist_eq, show x - a - (x - b) = b - a by ring, abs_sub_comm]

private lemma h4 : FourPoint Carrier := by
  intro a b c d
  exact h4_real (a : ℝ) b c d

private lemma segment_uIcc_real (x y : ℝ) : segment x y = Set.uIcc x y := by
  ext z
  simp only [mem_segment_iff]
  rcases le_total x y with hxy | hxy
  · rw [Set.uIcc_of_le hxy]
    simp only [Set.mem_Icc, Real.dist_eq]
    constructor
    · intro h
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
      have ha := neg_le_abs (x - z)
      have hb := neg_le_abs (z - y)
      exact ⟨by linarith [abs_nonneg (x - z)], by linarith [abs_nonneg (z - y)]⟩
    · rintro ⟨hxz, hzy⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hxz), abs_of_nonpos (sub_nonpos.mpr hzy),
        abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
  · rw [Set.uIcc_of_ge hxy]
    simp only [Set.mem_Icc, Real.dist_eq]
    constructor
    · intro h
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
      have ha := le_abs_self (x - z)
      have hb := le_abs_self (z - y)
      exact ⟨by linarith [abs_nonneg (z - y)], by linarith [abs_nonneg (x - z)]⟩
    · rintro ⟨hyz, hzx⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hzx), abs_of_nonneg (sub_nonneg.mpr hyz),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      ring

private lemma hseg : ∀ x y : Carrier, ∃ γ, IsSegment x y γ := by
  intro x y
  obtain ⟨γ, hγ⟩ := hseg_real (x : ℝ) (y : ℝ)
  have hmem (t : ℝ) (ht : t ∈ Set.Icc 0 (dist x y)) : γ t ∈ Set.Icc 0 2 := by
    have ht' : γ t ∈ segment (x : ℝ) (y : ℝ) := by
      rw [segment_eq_image h4_real hγ]
      exact ⟨t, ht, rfl⟩
    rw [segment_uIcc_real] at ht'
    rcases le_total (x : ℝ) (y : ℝ) with hxy | hxy
    · rw [Set.uIcc_of_le hxy] at ht'
      exact ⟨x.property.1.trans ht'.1, ht'.2.trans y.property.2⟩
    · rw [Set.uIcc_of_ge hxy] at ht'
      exact ⟨y.property.1.trans ht'.1, ht'.2.trans x.property.2⟩
  let δ : ℝ → Carrier := fun t =>
    if ht : t ∈ Set.Icc 0 (dist x y) then ⟨γ t, hmem t ht⟩ else x
  refine ⟨δ, ?_, ?_, ?_⟩
  · apply Subtype.ext
    simp [δ, hγ.1]
  · apply Subtype.ext
    simpa [δ, Subtype.dist_eq] using hγ.2.1
  · intro a ha b hb
    change dist (δ a) (δ b) = |a - b|
    rw [show δ a = ⟨γ a, hmem a ha⟩ from dite_eq_left ha,
      show δ b = ⟨γ b, hmem b hb⟩ from dite_eq_left hb]
    exact hγ.2.2 a ha b hb

private def labels : ℕ → Carrier
  | 0 => zeroPoint
  | _ + 1 => twoPoint

private theorem stickZero : sampledStickSequence labels 0 = 2 := by
  rw [sampledStickSequence_eq_dist_spanProjection h4 hseg]
  have hs : span (fun i : Fin 1 => labels i) = {zeroPoint} := by
    ext z
    simp [span, Fin.eq_zero, labels, mem_segment_iff, dist_comm z,
      add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, eq_comm]
  have hmem := spanProjection_mem h4 hseg (fun i : Fin 1 => labels i) (labels 1)
  rw [hs, mem_singleton_iff] at hmem
  rw [hmem]
  norm_num [labels, twoPoint, zeroPoint, Subtype.dist_eq, Real.dist_eq]

private theorem collapsedStick (n : ℕ) : sampledStickSequence labels (n + 1) = 0 :=
  sampledStickSequence_eq_zero_of_eq labels (n + 1) ⟨1, by omega⟩ rfl

private theorem halfOffset_locates :
    realizedCutPoint h4 hseg labels 0 (1 / 2) = threeHalfPoint := by
  have hvalid : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < sampledStickSequence labels 0 := by
    rw [stickZero]
    norm_num
  have hd := (realizedCutPoint_mem_segment h4 hseg labels 0 hvalid).2
  let z : Carrier := realizedCutPoint h4 hseg labels 0 (1 / 2)
  have hz := z.property.2
  change dist (2 : ℝ) (z : ℝ) = 1 / 2 at hd
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz)] at hd
  apply Subtype.ext
  change (z : ℝ) = 3 / 2
  linarith

private def configurations (q₀ : RainSlab) (n : ℕ) (q : RainSlab) : FiniteSlab :=
  if q = q₀ then ⟨n, fun _ => (1 / 2, 1 / 2)⟩ else ⟨0, Fin.elim0⟩

private abbrev activeSlab : RainSlab := (0, 0, 0)
private abbrev collapsedSlab : RainSlab := (1, 0, 0)
private abbrev nextTimeSlab : RainSlab := (0, 1, 0)

private def boundaryConfigurations (q : RainSlab) : FiniteSlab :=
  if q = activeSlab then ⟨1, fun _ => (1, 1 / 2)⟩
  else if q = nextTimeSlab then ⟨1, fun _ => (0, 1 / 2)⟩
  else ⟨0, Fin.elim0⟩

private def oneAt (p : ℝ≥0 × ℝ) (q : RainSlab) : FiniteSlab :=
  if q = activeSlab then ⟨1, fun _ => p⟩ else ⟨0, Fin.elim0⟩

private theorem firstSlab_count (L : ℝ) (T : ℝ≥0) (p : ℝ≥0 × ℝ) :
    horizonRainMeasure (fun _ => L) (oneAt p) T univ =
      if 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ p.2 < L ∧ p.1 ≤ T then 1 else 0 := by
  classical
  have ht : MeasurableSet {q : ℝ≥0 × (ℕ × ℝ) | q.1 ∈ Ioc 0 T} :=
    measurableSet_Ioc.preimage measurable_fst
  rw [horizonRainMeasure, Measure.restrict_apply_univ, rainMeasure_apply _ _ _ ht,
    tsum_eq_single activeSlab]
  · have hc : oneAt p activeSlab = ⟨1, fun _ => p⟩ := by simp [oneAt]
    rw [hc]
    simp only [Fin.sum_univ_one, Nat.cast_zero, zero_add,
      Set.indicator, mem_ofPred_eq, mem_Ioc]
    by_cases h : 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ p.2 < L
    · simp [h]
      change (if 0 < p.1 ∧ p.1 ≤ T then (1 : ℝ≥0∞) else 0) = _
      simp [h.1]
    · have hnot : ¬ (0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ 0 < p.2 ∧ p.2 < L) :=
        fun hp => h ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩
      have hnot' : ¬ (0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ p.2 < L ∧ p.1 ≤ T) :=
        fun hp => h ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
      rw [ite_eq_right hnot, ite_eq_right hnot']
  · intro q hq
    simp [oneAt, hq]

example : horizonRainMeasure (fun _ => 2) (oneAt (1, 1 / 2)) 1 univ = 1 := by
  rw [firstSlab_count]
  norm_num

example : horizonRainMeasure (fun _ => 2) (oneAt (1, 1)) 1 univ = 0 := by
  rw [firstSlab_count]
  norm_num

example : horizonRainMeasure (fun _ => 1 / 2) (oneAt (1, 1 / 2)) 1 univ = 0 := by
  rw [firstSlab_count]
  norm_num

private def strip (T : ℝ) : Set (ℝ≥0 × Carrier) :=
  {p | (p.1 : ℝ) ≤ T ∧ p.2 = threeHalfPoint}

private theorem measurableSet_strip (T : ℝ) : MeasurableSet (strip T) := by
  have ht : Measurable (fun p : ℝ≥0 × Carrier => (p.1 : ℝ)) := by fun_prop
  exact (measurableSet_le ht measurable_const).inter
    (measurableSet_eq_fun measurable_snd measurable_const)

private theorem active_counts (n : ℕ) (T : ℝ) :
    geometricRainMeasure h4 hseg labels (configurations activeSlab n) (strip T) =
      if (1 / 2 : ℝ) ≤ T then (n : ℝ≥0∞) else 0 := by
  classical
  rw [geometricRainMeasure_apply _ _ _ _ _ (measurableSet_strip T), tsum_eq_single activeSlab]
  · have hc : configurations activeSlab n activeSlab = ⟨n, fun _ => (1 / 2, 1 / 2)⟩ := by
      simp [configurations]
    rw [hc]
    simp [stickZero, strip, Set.indicator]
    have hvalid : (2 : ℝ)⁻¹ < 1 ∧ (2 : ℝ)⁻¹ < 2 := by norm_num
    have hloc : realizedCutPoint h4 hseg labels 0 (2⁻¹) = threeHalfPoint := by
      simpa only [one_div] using halfOffset_locates
    rw [ite_eq_left hvalid]
    simp only [hloc, eq_self, and_true]
    change (↑(Finset.univ.filter (fun _ : Fin n => (2 : ℝ)⁻¹ ≤ T)).card : ℝ≥0∞) =
      if (2 : ℝ)⁻¹ ≤ T then (n : ℝ≥0∞) else 0
    by_cases ht : (2 : ℝ)⁻¹ ≤ T <;> simp [ht]
  · intro q hq
    simp [configurations, hq]

example : geometricRainMeasure h4 hseg labels (configurations activeSlab 1) (strip 0) = 0 := by
  norm_num [active_counts]

example :
    geometricRainMeasure h4 hseg labels (configurations activeSlab 1) (strip (1 / 4)) = 0 := by
  norm_num [active_counts]

example :
    geometricRainMeasure h4 hseg labels (configurations activeSlab 1) (strip (1 / 2)) = 1 := by
  norm_num [active_counts]

example :
    geometricRainMeasure h4 hseg labels (configurations activeSlab 2) (strip (1 / 2)) = 2 := by
  norm_num [active_counts]

example :
    geometricRainMeasure h4 hseg labels boundaryConfigurations (strip 1) = 1 := by
  classical
  rw [geometricRainMeasure_apply _ _ _ _ _ (measurableSet_strip 1), tsum_eq_single activeSlab]
  · have hc : boundaryConfigurations activeSlab = ⟨1, fun _ => (1, 1 / 2)⟩ := by
      simp [boundaryConfigurations]
    rw [hc]
    simp only [Fin.sum_univ_one, Nat.cast_zero, zero_add]
    have hloc : realizedCutPoint h4 hseg labels 0 (2⁻¹) = threeHalfPoint := by
      simpa only [one_div] using halfOffset_locates
    norm_num [stickZero, strip, Set.indicator]
    exact ⟨le_rfl, by simpa only [one_div] using hloc⟩
  · intro q hq
    by_cases hq' : q = nextTimeSlab
    · subst q
      have hc : boundaryConfigurations nextTimeSlab = ⟨1, fun _ => (0, 1 / 2)⟩ := by
        simp [boundaryConfigurations, nextTimeSlab, activeSlab]
      rw [hc]
      norm_num
    · simp [boundaryConfigurations, hq, hq']

example :
    geometricRainMeasure h4 hseg labels (configurations collapsedSlab 1) (strip (1 / 2)) = 0 := by
  classical
  rw [geometricRainMeasure_apply _ _ _ _ _ (measurableSet_strip _), tsum_eq_single collapsedSlab]
  · have hc : configurations collapsedSlab 1 collapsedSlab = ⟨1, fun _ => (1 / 2, 1 / 2)⟩ := by
      simp [configurations]
    rw [hc]
    norm_num [collapsedStick 0]
  · intro q hq
    simp [configurations, hq]

private theorem deletedAtHalf :
    threeHalfPoint ∈ geometricRain h4 hseg labels (configurations activeSlab 1) (1 / 2) := by
  apply (mem_geometricRain_iff h4 hseg labels _ _ _).mpr
  change geometricRainMeasure h4 hseg labels (configurations activeSlab 1) (strip (1 / 2)) ≠ 0
  norm_num [active_counts]

example : threeHalfPoint ∈ rainCuts
    (geometricRainMeasure h4 hseg labels (configurations activeSlab 1)) (1 / 2) := by
  rw [← geometricRain_eq_rainCuts]
  exact deletedAtHalf

example (μ : FiniteMeasure Carrier) :
    fullComponentMass μ (geometricRain h4 hseg labels (configurations activeSlab 1))
      (1 / 2) threeHalfPoint = 0 :=
  fullComponentMass_eq_zero_of_mem μ _ deletedAtHalf

private abbrev Configurations := RainSlab → FiniteSlab

example : MeasurableSet {q : (Configurations × ℝ × Carrier) × Carrier |
    q.2 ∈ fullComponent (rainCuts (geometricRainMeasure h4 hseg labels q.1.1))
      q.1.2.1 q.1.2.2} := by
  have hm : Measurable (geometricRainMeasure h4 hseg labels) :=
    measurable_geometricRainMeasure h4 hseg labels id (fun q => measurable_pi_apply q)
  obtain ⟨A, hA, hcover, hcount⟩ :=
    exists_measurableCover_finite_geometricRainMeasure h4 hseg labels
  exact measurableSet_fullComponent_rainCuts h4 hseg _ hm A hA hcover hcount

end BGW.Fragmentation.MarkedPoissonCutsTest
