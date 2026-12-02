/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Brownian

import BGW.Laminations.ContinuousCodingClosed
import BGW.Laminations.ChordCrossing
import BGW.Laminations.RotationRegularity

/-!
# Narrow consumer for Brownian regularity and coding

Piecewise-linear controls and downstream uses of the deterministic and law-level interfaces.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open TopologicalSpace
open scoped NNReal

namespace BGW.Laminations

/-- The first test time, an interior local minimizer of height zero. -/
private noncomputable def firstMinimumTime : unitInterval := ⟨1 / 4, by norm_num⟩

/-- The midpoint, the left endpoint of the explicit nondegenerate coded chord. -/
private noncomputable def chordMidpoint : unitInterval := ⟨1 / 2, by norm_num⟩

/-- The second test time, an interior local minimizer of height one. -/
private noncomputable def secondMinimumTime : unitInterval := ⟨3 / 4, by norm_num⟩

/-- A piecewise-linear minimum of two distance tents, with different interior local-minimum
heights and an explicit coded chord from `1/2` to `3/4`. -/
private noncomputable def twoMinimumPath : C(unitInterval, ℝ) :=
  ⟨fun t => min (4 * |(t : ℝ) - 1 / 4|) (1 + 4 * |(t : ℝ) - 3 / 4|), by fun_prop⟩

private theorem firstMinimumTime_mem : firstMinimumTime ∈ Ioo 0 1 :=
  ⟨show (0 : ℝ) < 1 / 4 by norm_num, show (1 / 4 : ℝ) < 1 by norm_num⟩

private theorem secondMinimumTime_mem : secondMinimumTime ∈ Ioo 0 1 :=
  ⟨show (0 : ℝ) < 3 / 4 by norm_num, show (3 / 4 : ℝ) < 1 by norm_num⟩

/-- Test: both advertised minimizers are interior and local, with unequal values. -/
private theorem twoMinimumPath_interior_localMinima :
    firstMinimumTime ∈ Ioo 0 1 ∧ secondMinimumTime ∈ Ioo 0 1 ∧
      IsLocalMin twoMinimumPath firstMinimumTime ∧
      IsLocalMin twoMinimumPath secondMinimumTime ∧
      twoMinimumPath firstMinimumTime ≠ twoMinimumPath secondMinimumTime := by
  have hfirst : firstMinimumTime ∈ Ioo 0 1 := firstMinimumTime_mem
  have hsecond : secondMinimumTime ∈ Ioo 0 1 := secondMinimumTime_mem
  have hminFirst : IsLocalMin twoMinimumPath firstMinimumTime := by
    filter_upwards [] with t
    have hvalue : twoMinimumPath firstMinimumTime = 0 := by
      norm_num [twoMinimumPath, firstMinimumTime]
    rw [hvalue]
    change 0 ≤ min (4 * |(t : ℝ) - 1 / 4|) (1 + 4 * |(t : ℝ) - 3 / 4|)
    exact le_min (mul_nonneg (by norm_num) (abs_nonneg _)) (by positivity)
  have hminSecond : IsLocalMin twoMinimumPath secondMinimumTime := by
    filter_upwards [Ioo_mem_nhds
      (show chordMidpoint < secondMinimumTime from show (1 / 2 : ℝ) < 3 / 4 by norm_num)
      (show secondMinimumTime < (1 : unitInterval) from show (3 / 4 : ℝ) < 1 by norm_num)]
      with t ht
    have hvalue : twoMinimumPath secondMinimumTime = 1 := by
      norm_num [twoMinimumPath, secondMinimumTime]
    rw [hvalue]
    apply le_min
    · change 1 ≤ 4 * |(t : ℝ) - 1 / 4|
      rw [abs_of_pos (by
        have htR : (1 / 2 : ℝ) < (t : ℝ) := ht.1
        linarith)]
      have htR : (1 / 2 : ℝ) < (t : ℝ) := ht.1
      linarith
    · change 1 ≤ 1 + 4 * |(t : ℝ) - 3 / 4|
      linarith [abs_nonneg ((t : ℝ) - 3 / 4)]
  refine ⟨hfirst, hsecond, hminFirst, hminSecond, ?_⟩
  norm_num [twoMinimumPath, firstMinimumTime, secondMinimumTime]

/-- Test: the explicit coded chord is nondegenerate. -/
private theorem twoMinimumPath_explicit_chord :
    chordMidpoint ≠ secondMinimumTime ∧
      (chordMidpoint, secondMinimumTime) ∈ continuousChordRelation twoMinimumPath := by
  have hcs : chordMidpoint ≤ secondMinimumTime := by
    norm_num [chordMidpoint, secondMinimumTime]
  have hmid : twoMinimumPath chordMidpoint = 1 := by
    norm_num [twoMinimumPath, chordMidpoint]
  have hsecond : twoMinimumPath secondMinimumTime = 1 := by
    norm_num [twoMinimumPath, secondMinimumTime]
  have hinterval :
      BGW.ContinuumTrees.Coding.intervalMin twoMinimumPath chordMidpoint secondMinimumTime = 1 := by
    apply le_antisymm
    · calc
        BGW.ContinuumTrees.Coding.intervalMin twoMinimumPath chordMidpoint secondMinimumTime ≤
            twoMinimumPath chordMidpoint := by
          apply BGW.ContinuumTrees.Coding.intervalMin_le
          rw [Set.uIcc_of_le hcs]
          exact ⟨le_rfl, hcs⟩
        _ = 1 := hmid
    · apply BGW.ContinuumTrees.Coding.le_intervalMin
      intro t ht
      rw [Set.uIcc_of_le hcs] at ht
      apply le_min
      · change 1 ≤ 4 * |(t : ℝ) - 1 / 4|
        have htR : (1 / 2 : ℝ) ≤ (t : ℝ) := ht.1
        rw [abs_of_pos (by linarith)]
        linarith
      · change 1 ≤ 1 + 4 * |(t : ℝ) - 3 / 4|
        linarith [abs_nonneg ((t : ℝ) - 3 / 4)]
  constructor
  · norm_num [chordMidpoint, secondMinimumTime]
  · change twoMinimumPath (min chordMidpoint secondMinimumTime) =
        twoMinimumPath (max chordMidpoint secondMinimumTime) ∧
      twoMinimumPath (min chordMidpoint secondMinimumTime) =
        BGW.ContinuumTrees.Coding.intervalMin twoMinimumPath chordMidpoint secondMinimumTime
    rw [min_eq_left hcs, max_eq_right hcs, hmid, hsecond, hinterval]
    exact ⟨rfl, rfl⟩

/-! ## Narrow consumer: equal-height and tent-path local-minimum controls -/

/-- A W-shaped path with two interior local minima of equal height zero. -/
private noncomputable def wPath : C(unitInterval, ℝ) :=
  ⟨fun t => min (4 * |(t : ℝ) - 1 / 4|) (4 * |(t : ℝ) - 3 / 4|), by fun_prop⟩

/-- Test: equal heights at distinct interior local minimizers refute distinctness. -/
private theorem not_distinctLocalMinima_wPath : ¬ DistinctLocalMinima wPath := by
  intro hd
  have hfirst : firstMinimumTime ∈ Ioo 0 1 := firstMinimumTime_mem
  have hsecond : secondMinimumTime ∈ Ioo 0 1 := secondMinimumTime_mem
  have hnonneg (t : unitInterval) : 0 ≤ wPath t := by
    change 0 ≤ min (4 * |(t : ℝ) - 1 / 4|) (4 * |(t : ℝ) - 3 / 4|)
    exact le_min (mul_nonneg (by norm_num) (abs_nonneg _))
      (mul_nonneg (by norm_num) (abs_nonneg _))
  have hminFirst : IsLocalMin wPath firstMinimumTime := by
    filter_upwards [] with t
    have hvalue : wPath firstMinimumTime = 0 := by norm_num [wPath, firstMinimumTime]
    rw [hvalue]
    exact hnonneg t
  have hminSecond : IsLocalMin wPath secondMinimumTime := by
    filter_upwards [] with t
    have hvalue : wPath secondMinimumTime = 0 := by norm_num [wPath, secondMinimumTime]
    rw [hvalue]
    exact hnonneg t
  have heq : wPath firstMinimumTime = wPath secondMinimumTime := by
    norm_num [wPath, firstMinimumTime, secondMinimumTime]
  have htimes := hd hfirst hsecond hminFirst hminSecond heq
  norm_num [firstMinimumTime, secondMinimumTime] at htimes

/-- The tent path has a unique interior local maximum and no interior local minimum. -/
private noncomputable def tentPath : C(unitInterval, ℝ) :=
  ⟨fun t => min (t : ℝ) (1 - (t : ℝ)), by fun_prop⟩

/-- The tent path is a loop. -/
private theorem tentPath_loop : tentPath 0 = tentPath 1 := by
  change min ((0 : unitInterval) : ℝ) (1 - ((0 : unitInterval) : ℝ)) =
    min ((1 : unitInterval) : ℝ) (1 - ((1 : unitInterval) : ℝ))
  have hz : ((0 : unitInterval) : ℝ) = 0 := rfl
  have ho : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [hz, ho]
  norm_num

/-- The common endpoint value of the tent path is its global minimum. -/
private theorem tentPath_zero_le (t : unitInterval) : tentPath 0 ≤ tentPath t := by
  change min ((0 : unitInterval) : ℝ) (1 - ((0 : unitInterval) : ℝ)) ≤
    min (t : ℝ) (1 - (t : ℝ))
  have h₀ := unitInterval.nonneg t
  have h₁ := unitInterval.le_one t
  have hz : ((0 : unitInterval) : ℝ) = 0 := rfl
  rw [hz]
  exact le_min ((min_le_left _ _).trans h₀) ((min_le_left _ _).trans (by linarith))

private theorem not_isLocalMin_tentPath {s : unitInterval} (hs : s ∈ Ioo 0 1) :
    ¬ IsLocalMin tentPath s := by
  intro hmin
  obtain ⟨l, u, hsl, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, hs.1⟩ ⟨1, hs.2⟩).mp hmin
  by_cases hsleft : (s : ℝ) ≤ 1 / 2
  · obtain ⟨t, hlt, hts⟩ := exists_between hsl.1
    have hle : tentPath s ≤ tentPath t := hsub ⟨hlt, hts.trans hsl.2⟩
    have hltval : tentPath t < tentPath s := by
      change min (t : ℝ) (1 - (t : ℝ)) < min (s : ℝ) (1 - (s : ℝ))
      have htsR : (t : ℝ) < (s : ℝ) := hts
      rw [min_eq_left (by linarith), min_eq_left (by linarith)]
      exact htsR
    exact (not_le_of_gt hltval) hle
  · obtain ⟨t, hst, htu⟩ := exists_between hsl.2
    have hle : tentPath s ≤ tentPath t := hsub ⟨hsl.1.trans hst, htu⟩
    have hltval : tentPath t < tentPath s := by
      change min (t : ℝ) (1 - (t : ℝ)) < min (s : ℝ) (1 - (s : ℝ))
      have hstR : (s : ℝ) < (t : ℝ) := hst
      rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      linarith
    exact (not_le_of_gt hltval) hle

/-- Test: endpoint minima do not obstruct the interior-only distinctness predicate. -/
private theorem distinctLocalMinima_tentPath : DistinctLocalMinima tentPath := by
  intro s t hs ht hms hmt heq
  exact (not_isLocalMin_tentPath hs hms).elim

/-- Test: distinctness alone is insufficient; the tent has no dense local minima. -/
private theorem not_denseLocalMinima_tentPath : ¬ DenseLocalMinima tentPath := by
  intro hd
  obtain ⟨s, hs, hmin⟩ := hd (show (0 : unitInterval) < 1 by norm_num)
  exact not_isLocalMin_tentPath hs hmin

/-- Symmetric times around `1/2` give a tent minimality chord. -/
private theorem tentPath_symm_mem {s : unitInterval} (hs : (s : ℝ) ≤ 1 / 2) :
    (s, unitInterval.symm s) ∈ continuousChordRelation tentPath := by
  have hst : s ≤ unitInterval.symm s := by
    change (s : ℝ) ≤ 1 - s
    linarith
  change tentPath (min s (unitInterval.symm s)) = tentPath (max s (unitInterval.symm s)) ∧
    tentPath (min s (unitInterval.symm s)) =
      BGW.ContinuumTrees.Coding.intervalMin tentPath s (unitInterval.symm s)
  rw [min_eq_left hst, max_eq_right hst]
  have hval : tentPath s = s := by
    change min (s : ℝ) (1 - s) = s
    exact min_eq_left (by linarith)
  have hval' : tentPath (unitInterval.symm s) = s := by
    change min (1 - (s : ℝ)) (1 - (1 - s)) = s
    rw [sub_sub_cancel]
    exact min_eq_right (by linarith)
  refine ⟨hval.trans hval'.symm,
    le_antisymm ?_ (BGW.ContinuumTrees.Coding.intervalMin_le_left _ _ _)⟩
  apply BGW.ContinuumTrees.Coding.le_intervalMin
  intro u hu
  rw [Set.uIcc_of_le hst] at hu
  rw [hval]
  have h₁ : (s : ℝ) ≤ u := hu.1
  have h₂ : (u : ℝ) ≤ 1 - s := hu.2
  change (s : ℝ) ≤ min (u : ℝ) (1 - u)
  exact le_min h₁ (by linarith)

/-- Test: the tent is a positive coding control whose minimality chords fill the disk. -/
private theorem continuousCompacts_tentPath : continuousCompacts tentPath = ⊤ := by
  apply NonemptyCompacts.ext
  rw [coe_continuousCompacts, NonemptyCompacts.coe_top]
  refine Set.eq_univ_of_forall fun z => Or.inr ?_
  have hnorm : ‖(z : ℂ)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.2
  have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
    have h2 : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z : ℂ)]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    nlinarith
  have hx : |(z : ℂ).re| ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (z : ℂ).im])
  have hx₁ : -1 ≤ (z : ℂ).re := (abs_le.mp hx).1
  have hx₂ : (z : ℂ).re ≤ 1 := (abs_le.mp hx).2
  have hyw : |(z : ℂ).im| ≤ Real.sqrt (1 - (z : ℂ).re ^ 2) := Real.abs_le_sqrt (by linarith)
  have hθ₀ : 0 ≤ Real.arccos (z : ℂ).re := Real.arccos_nonneg _
  have hθπ : Real.arccos (z : ℂ).re ≤ Real.pi := Real.arccos_le_pi _
  have hs : Real.arccos (z : ℂ).re / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  let s : unitInterval :=
    ⟨Real.arccos (z : ℂ).re / (2 * Real.pi), div_nonneg hθ₀ (by positivity), by linarith⟩
  have hangle : -2 * Real.pi * (s : ℝ) = -Real.arccos (z : ℂ).re := by
    change -2 * Real.pi * (Real.arccos (z : ℂ).re / (2 * Real.pi)) = _
    rw [show -2 * Real.pi * (Real.arccos (z : ℂ).re / (2 * Real.pi)) =
      -(Real.arccos (z : ℂ).re / (2 * Real.pi) * (2 * Real.pi)) by ring,
      div_mul_cancel₀ _ h2π]
  have hangle' : -2 * Real.pi * ((unitInterval.symm s : unitInterval) : ℝ) =
      Real.arccos (z : ℂ).re - 2 * Real.pi := by
    change -2 * Real.pi * (1 - Real.arccos (z : ℂ).re / (2 * Real.pi)) = _
    rw [show -2 * Real.pi * (1 - Real.arccos (z : ℂ).re / (2 * Real.pi)) =
      Real.arccos (z : ℂ).re / (2 * Real.pi) * (2 * Real.pi) - 2 * Real.pi by ring,
      div_mul_cancel₀ _ h2π]
  have hbs : (boundaryPoint s : ℂ) =
      ⟨(z : ℂ).re, -Real.sqrt (1 - (z : ℂ).re ^ 2)⟩ := by
    obtain ⟨hre, him⟩ := BrownianAux.boundaryPoint_re_im s
    apply Complex.ext
    · rw [hre, hangle, Real.cos_neg, Real.cos_arccos hx₁ hx₂]
    · rw [him, hangle, Real.sin_neg, Real.sin_arccos]
  have hbt : (boundaryPoint (unitInterval.symm s) : ℂ) =
      ⟨(z : ℂ).re, Real.sqrt (1 - (z : ℂ).re ^ 2)⟩ := by
    obtain ⟨hre, him⟩ := BrownianAux.boundaryPoint_re_im (unitInterval.symm s)
    apply Complex.ext
    · rw [hre, hangle', Real.cos_sub_two_pi, Real.cos_arccos hx₁ hx₂]
    · rw [him, hangle', Real.sin_sub_two_pi, Real.sin_arccos]
  refine Set.mem_iUnion₂.mpr ⟨(s, unitInterval.symm s), tentPath_symm_mem hs, ?_⟩
  change (z : ℂ) ∈ segment ℝ (boundaryPoint s : ℂ) (boundaryPoint (unitInterval.symm s) : ℂ)
  rw [hbs, hbt]
  rcases (Real.sqrt_nonneg (1 - (z : ℂ).re ^ 2)).eq_or_lt with hw | hw
  · have hy : (z : ℂ).im = 0 := abs_nonpos_iff.mp (hyw.trans hw.ge)
    have hz : (z : ℂ) = ⟨(z : ℂ).re, -Real.sqrt (1 - (z : ℂ).re ^ 2)⟩ := by
      apply Complex.ext
      · rfl
      · change (z : ℂ).im = -Real.sqrt (1 - (z : ℂ).re ^ 2)
        rw [hy, ← hw, neg_zero]
    rw [hz]
    exact left_mem_segment ℝ _ _
  · set w := Real.sqrt (1 - (z : ℂ).re ^ 2)
    have hy := abs_le.mp hyw
    have hu : ((z : ℂ).im + w) / (2 * w) * (2 * w) = (z : ℂ).im + w :=
      div_mul_cancel₀ _ (by linarith)
    refine ⟨1 - ((z : ℂ).im + w) / (2 * w), ((z : ℂ).im + w) / (2 * w), ?_, ?_, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    · exact div_nonneg (by linarith) (by linarith)
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
        ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
        linear_combination hu

/-! ## Narrow consumer: non-excursion maximality regressions -/

/-- The V-path has a unique interior global minimum and equal positive endpoint values. -/
private noncomputable def vPath : C(unitInterval, ℝ) :=
  ⟨fun t => |(t : ℝ) - 1 / 2|, by fun_prop⟩

/-- The V-path has only diagonal minimality chords. -/
private theorem vPath_relation_diag {p : unitInterval × unitInterval}
    (hp : p ∈ continuousChordRelation vPath) : p.1 = p.2 := by
  obtain ⟨h₁, h₂⟩ := hp
  suffices h : min p.1 p.2 = max p.1 p.2 by
    rcases le_total p.1 p.2 with h' | h'
    · rwa [min_eq_left h', max_eq_right h'] at h
    · rw [min_eq_right h', max_eq_left h'] at h
      exact h.symm
  by_contra hne
  have hlt : ((min p.1 p.2 : unitInterval) : ℝ) < (max p.1 p.2 : unitInterval) :=
    lt_of_le_of_ne min_le_max fun h => hne (Subtype.ext h)
  have hv : |((min p.1 p.2 : unitInterval) : ℝ) - 1 / 2| =
      |((max p.1 p.2 : unitInterval) : ℝ) - 1 / 2| := h₁
  have hsum : ((min p.1 p.2 : unitInterval) : ℝ) + (max p.1 p.2 : unitInterval) = 1 := by
    rcases abs_eq_abs.mp hv with h | h <;> linarith
  have hmid : chordMidpoint ∈ Set.uIcc p.1 p.2 := by
    constructor
    · change ((min p.1 p.2 : unitInterval) : ℝ) ≤ 1 / 2
      linarith
    · change (1 / 2 : ℝ) ≤ ((max p.1 p.2 : unitInterval) : ℝ)
      linarith
  have hle := BGW.ContinuumTrees.Coding.intervalMin_le vPath p.1 p.2 hmid
  rw [← h₂] at hle
  have hzero : vPath chordMidpoint = 0 := by norm_num [vPath, chordMidpoint]
  rw [hzero] at hle
  have habs : |((min p.1 p.2 : unitInterval) : ℝ) - 1 / 2| ≤ 0 := hle
  have := abs_nonpos_iff.mp habs
  linarith

/-- Test: the V-path's chord relation is diagonal, so the compatible chord from `0` to
`1/4` is absent from its unit-circle coding. -/
private theorem not_vPath_maximal :
    ¬ (∀ p : unitInterval × unitInterval,
      (∀ q ∈ continuousChordRelation vPath, NonCrossingPair p q) →
      chord p.1 p.2 ⊆ (continuousCompacts vPath : Set ClosedDisk)) := by
  intro hmax
  let b : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hp : ∀ q ∈ continuousChordRelation vPath, NonCrossingPair (0, b) q := by
    rintro ⟨c, d⟩ hq
    have hcd : c = d := vPath_relation_diag hq
    subst hcd
    exact BrownianAux.nonCrossingPair_comm
      (BrownianAux.nonCrossingPair_of_boundaryPoint_eq rfl _)
  have hz : BrownianAux.chordPoint ((0, b), chordMidpoint) ∈ chord 0 b :=
    ⟨1 - (1 / 2 : ℝ), 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmem := hmax (0, b) hp hz
  rw [coe_continuousCompacts, BrownianAux.mem_codedSet_iff] at hmem
  obtain ⟨q, hq, u, hqu⟩ := hmem
  have hdiag : q.1 = q.2 := by
    rcases hq with rfl | hq
    · rfl
    · exact vPath_relation_diag hq
  have hnorm : ‖((BrownianAux.chordPoint ((0, b), chordMidpoint) : ClosedDisk) : ℂ)‖ = 1 := by
    rw [hqu]
    change ‖(1 - (u : ℝ)) • (boundaryPoint q.1 : ℂ) + (u : ℝ) • (boundaryPoint q.2 : ℂ)‖ = 1
    rw [← hdiag, ← add_smul, sub_add_cancel, one_smul]
    exact BrownianAux.norm_boundaryPoint q.1
  have hval : ((BrownianAux.chordPoint ((0, b), chordMidpoint) : ClosedDisk) : ℂ) =
      ⟨1 / 2, -1 / 2⟩ := by
    change (1 - (1 / 2 : ℝ)) • (boundaryPoint 0 : ℂ) + (1 / 2 : ℝ) • (boundaryPoint b : ℂ) = _
    obtain ⟨h0r, h0i⟩ := BrownianAux.boundaryPoint_re_im 0
    obtain ⟨hbr, hbi⟩ := BrownianAux.boundaryPoint_re_im b
    have hb : -2 * Real.pi * (b : ℝ) = -(Real.pi / 2) := by
      change -2 * Real.pi * (1 / 4) = _
      ring
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, h0r, hbr, hb,
        Set.Icc.coe_zero, mul_zero, Real.cos_zero, Real.cos_neg, Real.cos_pi_div_two]
      norm_num
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, h0i, hbi, hb,
        Set.Icc.coe_zero, mul_zero, Real.sin_zero, Real.sin_neg, Real.sin_pi_div_two]
      norm_num
  rw [hval] at hnorm
  have hsq := congrArg (· ^ 2) hnorm
  simp only [Complex.sq_norm, Complex.normSq_mk, one_pow] at hsq
  norm_num at hsq

/-- Half-turn circular rotation of a continuous loop, using the established Vervaat rotation. -/
private noncomputable def rotatedPath
    (e : C(unitInterval, ℝ)) (he : e 0 = e 1) : C(unitInterval, ℝ) :=
  BGW.ContinuumTrees.Vervaat.rotate e he chordMidpoint

private theorem rotatedPath_apply (e : C(unitInterval, ℝ)) (he : e 0 = e 1)
    (t : unitInterval) :
    rotatedPath e he t = e (BGW.ContinuumTrees.Coding.circularShift chordMidpoint t) := rfl

private theorem circularShift_half_half :
    BGW.ContinuumTrees.Coding.circularShift chordMidpoint chordMidpoint = 0 := by
  apply Subtype.ext
  change Int.fract ((1 / 2 : ℝ) + 1 / 2) = 0
  norm_num

private theorem excursion_nonneg {e : C(unitInterval, ℝ)} (he : e 0 = e 1) (he0 : e 0 = 0)
    (hepos : ∀ t ∈ Ioo 0 1, 0 < e t) (t : unitInterval) : 0 ≤ e t := by
  by_cases h0 : t = 0
  · rw [h0, he0]
  by_cases h1 : t = 1
  · rw [h1, ← he, he0]
  exact (hepos t ⟨lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0),
    lt_of_le_of_ne unitInterval.le_one' h1⟩).le

/-- The half-turn rotation vanishes only at time `1/2`. -/
private theorem rotatedPath_eq_zero {e : C(unitInterval, ℝ)} (he : e 0 = e 1)
    (hepos : ∀ t ∈ Ioo 0 1, 0 < e t) {u : unitInterval} (hu : rotatedPath e he u = 0) :
    u = chordMidpoint := by
  have hcs : BGW.ContinuumTrees.Coding.circularShift chordMidpoint u = 0 := by
    by_contra hne
    have hpos := hepos _ ⟨lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hne), Int.fract_lt_one _⟩
    rw [rotatedPath_apply] at hu
    linarith
  have h := congrArg Subtype.val hcs
  change Int.fract ((1 / 2 : ℝ) + u) = 0 at h
  rw [Int.fract_eq_iff] at h
  obtain ⟨-, -, z, hz⟩ := h
  have hu₀ := unitInterval.nonneg u
  have hu₁ := unitInterval.le_one u
  have hz₀ : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℝ) < z by linarith)
  have hz₂ : z < 2 := by exact_mod_cast (show (z : ℝ) < 2 by linarith)
  obtain rfl : z = 1 := by omega
  apply Subtype.ext
  change (u : ℝ) = 1 / 2
  push_cast at hz
  linarith

/-- Minimality chords of the half-turn rotation do not straddle the time `1/2`. -/
private theorem rotatedPath_sameSide {e : C(unitInterval, ℝ)} (he : e 0 = e 1)
    (he0 : e 0 = 0) (hepos : ∀ t ∈ Ioo 0 1, 0 < e t) {c d : unitInterval}
    (hq : (c, d) ∈ continuousChordRelation (rotatedPath e he)) :
    max c d ≤ chordMidpoint ∨ chordMidpoint ≤ min c d := by
  by_contra h
  push Not at h
  obtain ⟨h₁, h₂⟩ := hq
  have hmem : chordMidpoint ∈ Set.uIcc c d := ⟨h.2.le, h.1.le⟩
  have hle := BGW.ContinuumTrees.Coding.intervalMin_le (rotatedPath e he) c d hmem
  change rotatedPath e he (min c d) = BGW.ContinuumTrees.Coding.intervalMin _ c d at h₂
  rw [← h₂, rotatedPath_apply e he chordMidpoint, circularShift_half_half, he0] at hle
  have hz : rotatedPath e he (min c d) = 0 :=
    le_antisymm hle (excursion_nonneg he he0 hepos _)
  have hmin := rotatedPath_eq_zero he hepos hz
  rw [hmin] at h
  exact lt_irrefl _ h.2

/-- The diameter from time `0` to time `1/2` is compatible with every minimality chord of the
half-turn rotation. -/
private theorem rotatedPath_compatible {e : C(unitInterval, ℝ)} (he : e 0 = e 1)
    (he0 : e 0 = 0) (hepos : ∀ t ∈ Ioo 0 1, 0 < e t) (q : unitInterval × unitInterval)
    (hq : q ∈ continuousChordRelation (rotatedPath e he)) :
    NonCrossingPair (0, chordMidpoint) q := by
  have h0h : (0 : unitInterval) < chordMidpoint := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have hh0 : ((chordMidpoint : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ) < 1 := by
    change (1 / 2 : ℝ) - 0 < 1
    norm_num
  have key : ∀ c d : unitInterval, c < d →
      (c, d) ∈ continuousChordRelation (rotatedPath e he) →
      NonCrossingPair (0, chordMidpoint) (c, d) := by
    intro c d hcd hq
    by_cases hdc : (d : ℝ) - c = 1
    · exact BrownianAux.nonCrossingPair_comm (BrownianAux.nonCrossingPair_of_boundaryPoint_eq
        (BrownianAux.boundaryPoint_eq_of_sub_eq_one hdc) _)
    have hdc' : (d : ℝ) - c < 1 :=
      lt_of_le_of_ne (by linarith [unitInterval.le_one d, unitInterval.nonneg c]) hdc
    by_cases heq : chord 0 chordMidpoint = chord c d
    · exact Or.inl heq
    refine Or.inr (Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_)
    have hside := rotatedPath_sameSide he he0 hepos hq
    rw [min_eq_left hcd.le, max_eq_right hcd.le] at hside
    rcases BrownianAux.chord_eq_or_alternating_of_mem_openChord h0h hh0 hcd hdc' hz₁ hz₂ with
      h | h | h
    · exact heq h
    · rcases hside with h' | h'
      · exact lt_irrefl _ (h.2.2.trans_le h')
      · exact lt_irrefl _ (h.2.1.trans_le h')
    · exact not_lt_of_ge unitInterval.nonneg' h.1
  obtain ⟨c, d⟩ := q
  rcases lt_trichotomy c d with hcd | rfl | hdc
  · exact key c d hcd hq
  · exact BrownianAux.nonCrossingPair_comm
      (BrownianAux.nonCrossingPair_of_boundaryPoint_eq rfl _)
  · exact BrownianAux.nonCrossingPair_swap_right
      (key d c hdc ((continuousChordRelation_symm _).mp hq))

private theorem boundaryPoint_eq_one {t : unitInterval} (h : (boundaryPoint t : ℂ) = 1) :
    t = 0 ∨ t = 1 := by
  have hre := (BrownianAux.boundaryPoint_re_im t).1
  rw [h, Complex.one_re] at hre
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hre.symm
  have hsum : ((n : ℝ) + t) * (2 * Real.pi) = 0 := by linear_combination hn
  have ht : (t : ℝ) = -n := by
    have := (mul_eq_zero.mp hsum).resolve_right (by positivity : (2 * Real.pi) ≠ 0)
    linarith
  have ht₀ := unitInterval.nonneg t
  have ht₁ := unitInterval.le_one t
  have hn₀ : n ≤ 0 := by exact_mod_cast (show (n : ℝ) ≤ 0 by linarith)
  have hn₁ : -1 ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
  rcases (show n = 0 ∨ n = -1 by omega) with rfl | rfl
  · left
    apply Subtype.ext
    simpa using ht
  · right
    apply Subtype.ext
    simpa using ht

private theorem boundaryPoint_eq_neg_one {t : unitInterval}
    (h : (boundaryPoint t : ℂ) = -1) : t = chordMidpoint := by
  have hre := (BrownianAux.boundaryPoint_re_im t).1
  rw [h, Complex.neg_re, Complex.one_re] at hre
  have hcos : Real.cos (-2 * Real.pi * (t : ℝ) + Real.pi) = 1 := by
    rw [Real.cos_add_pi, ← hre, neg_neg]
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos
  have hsum : ((n : ℝ) + t - 1 / 2) * (2 * Real.pi) = 0 := by linear_combination hn
  have ht : (t : ℝ) = 1 / 2 - n := by
    have := (mul_eq_zero.mp hsum).resolve_right (by positivity : (2 * Real.pi) ≠ 0)
    linarith
  have ht₀ := unitInterval.nonneg t
  have ht₁ := unitInterval.le_one t
  have hn₁ : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have hn₂ : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  obtain rfl : n = 0 := by omega
  apply Subtype.ext
  change (t : ℝ) = 1 / 2
  simpa using ht

/-- Test: half-turn rotation of a strictly positive regular excursion preserves regularity
and the loop condition, but loses the endpoint-minimum condition and chord-adjoining maximality.
The premises are not vacuous: the constructed Vervaat bridge almost surely satisfies all of them,
regularity by `ae_regularLocalMinima_vervaatBridge`, and `e 0 = e 1 = 0` with `0 < e t` on
`(0, 1)` by the almost-sure uniqueness of the bridge minimum. This conjunction is not formalized
here. -/
private theorem rotatedPath_regression
    (e : C(unitInterval, ℝ)) (he : e 0 = e 1) (he0 : e 0 = 0)
    (hepos : ∀ t ∈ Ioo 0 1, 0 < e t) (hreg : RegularLocalMinima e) :
    RegularLocalMinima (rotatedPath e he) ∧
      rotatedPath e he 0 = rotatedPath e he 1 ∧
      ¬ (∀ t : unitInterval, rotatedPath e he 0 ≤ rotatedPath e he t) ∧
      ¬ (∀ p : unitInterval × unitInterval,
        (∀ q ∈ continuousChordRelation (rotatedPath e he), NonCrossingPair p q) →
        chord p.1 p.2 ⊆ (continuousCompacts (rotatedPath e he) : Set ClosedDisk)) := by
  have hhalf : chordMidpoint ∈ Ioo (0 : unitInterval) 1 := by
    constructor
    · change (0 : ℝ) < 1 / 2
      norm_num
    · change (1 / 2 : ℝ) < 1
      norm_num
  have hrot₀ : rotatedPath e he 0 = e chordMidpoint :=
    BGW.ContinuumTrees.Vervaat.rotate_zero e he chordMidpoint
  have hrot₁ : rotatedPath e he 1 = e chordMidpoint :=
    BGW.ContinuumTrees.Vervaat.rotate_one e he chordMidpoint
  have hroth : rotatedPath e he chordMidpoint = 0 := by
    rw [rotatedPath_apply, circularShift_half_half, he0]
  have hpos : 0 < e chordMidpoint := hepos _ hhalf
  refine ⟨?_, hrot₀.trans hrot₁.symm, ?_, ?_⟩
  · exact BrownianAux.regularLocalMinima_rotate e he hreg.1 hreg.2
      (fun t ht _ _ => by rw [he0]; exact (hepos t ht).ne') chordMidpoint (rotatedPath e he) 0
      (fun t => (sub_zero _).symm)
  · intro hmin
    have h := hmin chordMidpoint
    rw [hrot₀, hroth] at h
    linarith
  · intro hmax
    have hz : BrownianAux.chordPoint (((0 : unitInterval), chordMidpoint), chordMidpoint) ∈
        chord 0 chordMidpoint :=
      ⟨1 - (1 / 2 : ℝ), 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hmem := hmax (0, chordMidpoint) (rotatedPath_compatible he he0 hepos) hz
    rw [coe_continuousCompacts, BrownianAux.mem_codedSet_iff] at hmem
    obtain ⟨q, hq, u, hqu⟩ := hmem
    have hqR : q ∈ continuousChordRelation (rotatedPath e he) := by
      rcases hq with rfl | hq
      · exact continuousChordRelation_refl _ 0
      · exact hq
    have hb₀ : (boundaryPoint 0 : ℂ) = 1 := by
      obtain ⟨hre, him⟩ := BrownianAux.boundaryPoint_re_im 0
      apply Complex.ext
      · rw [hre]
        simp
      · rw [him]
        simp
    have hbh : (boundaryPoint chordMidpoint : ℂ) = -1 := by
      obtain ⟨hre, him⟩ := BrownianAux.boundaryPoint_re_im chordMidpoint
      have hh : -2 * Real.pi * ((chordMidpoint : unitInterval) : ℝ) = -Real.pi := by
        change -2 * Real.pi * (1 / 2) = _
        ring
      apply Complex.ext
      · rw [hre, hh, Real.cos_neg, Real.cos_pi]
        simp
      · rw [him, hh, Real.sin_neg, Real.sin_pi]
        simp
    have hcenter : ((BrownianAux.chordPoint (((0 : unitInterval), chordMidpoint),
        chordMidpoint) : ClosedDisk) : ℂ) = 0 := by
      change (1 - (1 / 2 : ℝ)) • (boundaryPoint 0 : ℂ) +
        (1 / 2 : ℝ) • (boundaryPoint chordMidpoint : ℂ) = 0
      rw [hb₀, hbh]
      apply Complex.ext <;> norm_num
    have hA := BrownianAux.norm_boundaryPoint q.1
    have hB := BrownianAux.norm_boundaryPoint q.2
    have h0seg : (1 - (u : ℝ)) • (boundaryPoint q.1 : ℂ) +
        (u : ℝ) • (boundaryPoint q.2 : ℂ) = 0 := by
      rw [← hcenter, hqu]
      rfl
    have hAB : (boundaryPoint q.1 : ℂ) ≠ boundaryPoint q.2 := by
      intro hAB
      rw [← hAB, ← add_smul, sub_add_cancel, one_smul] at h0seg
      rw [h0seg, norm_zero] at hA
      norm_num at hA
    have hopen₁ : BrownianAux.chordPoint (((0 : unitInterval), chordMidpoint), chordMidpoint) ∈
        openChord 0 chordMidpoint :=
      ⟨1 - (1 / 2 : ℝ), 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hopen₂ : BrownianAux.chordPoint (((0 : unitInterval), chordMidpoint), chordMidpoint) ∈
        openChord q.1 q.2 := by
      change ((BrownianAux.chordPoint (((0 : unitInterval), chordMidpoint), chordMidpoint) :
        ClosedDisk) : ℂ) ∈ openSegment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ)
      rw [hcenter]
      apply mem_openSegment_of_ne_left_right
      · intro h
        rw [h, norm_zero] at hA
        norm_num at hA
      · intro h
        rw [h, norm_zero] at hB
        norm_num at hB
      · exact ⟨1 - (u : ℝ), u, sub_nonneg.mpr u.2.2, u.2.1, sub_add_cancel _ _, h0seg⟩
    have hchord : chord 0 chordMidpoint = chord q.1 q.2 := by
      rcases rotatedPath_compatible he he0 hepos q hqR with h | h
      · exact h
      · exact (Set.disjoint_left.mp h hopen₁ hopen₂).elim
    have hend (t : unitInterval) (ht : boundaryPoint t ∈ chord q.1 q.2) :
        (boundaryPoint t : ℂ) = 1 ∨ (boundaryPoint t : ℂ) = -1 := by
      rw [← hchord] at ht
      change (boundaryPoint t : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ)
        (boundaryPoint chordMidpoint : ℂ) at ht
      rw [hb₀, hbh] at ht
      exact BrownianAux.endpoint_mem_segment_of_norm_one (by simp) (by simp)
        (BrownianAux.norm_boundaryPoint t) ht
    have hq12 : rotatedPath e he q.1 = rotatedPath e he q.2 := by
      have h₁ := hqR.1
      rcases le_total q.1 q.2 with h | h
      · rwa [min_eq_left h, max_eq_right h] at h₁
      · rw [min_eq_right h, max_eq_left h] at h₁
        exact h₁.symm
    have hval_one {t : unitInterval} (ht : (boundaryPoint t : ℂ) = 1) :
        rotatedPath e he t = e chordMidpoint := by
      rcases boundaryPoint_eq_one ht with rfl | rfl
      · exact hrot₀
      · exact hrot₁
    have hval_neg {t : unitInterval} (ht : (boundaryPoint t : ℂ) = -1) :
        rotatedPath e he t = 0 := by
      rw [boundaryPoint_eq_neg_one ht, hroth]
    rcases hend q.1 (left_mem_segment ℝ _ _) with h₁ | h₁ <;>
      rcases hend q.2 (right_mem_segment ℝ _ _) with h₂ | h₂
    · exact hAB (h₁.trans h₂.symm)
    · rw [hval_one h₁, hval_neg h₂] at hq12
      linarith
    · rw [hval_neg h₁, hval_one h₂] at hq12
      linarith
    · exact hAB (h₁.trans h₂.symm)

/-! ## Narrow consumer: existing deterministic and law-level interfaces -/

/-- The concrete tent control consumes the noncrossing-family interface. -/
example : NonCrossingFamily (continuousChordRelation tentPath) :=
  nonCrossingFamily_continuousChordRelation tentPath distinctLocalMinima_tentPath

/-- The maximality client supplies both excursion hypotheses explicitly. -/
example (f : C(unitInterval, ℝ))
    (hloop : f 0 = f 1) (hmin : ∀ t : unitInterval, f 0 ≤ f t) :
    ∀ p : unitInterval × unitInterval,
      (∀ q ∈ continuousChordRelation f, NonCrossingPair p q) →
      chord p.1 p.2 ⊆ (continuousCompacts f : Set ClosedDisk) :=
  continuousCompacts_maximal f hloop hmin

/-- The tent path is a concrete excursion to which chord-adjoining maximality applies, although
it fails `DenseLocalMinima`: no local-minimum regularity is needed. -/
example :
    ∀ p : unitInterval × unitInterval,
      (∀ q ∈ continuousChordRelation tentPath, NonCrossingPair p q) →
      chord p.1 p.2 ⊆ (continuousCompacts tentPath : Set ClosedDisk) :=
  continuousCompacts_maximal tentPath tentPath_loop tentPath_zero_le

/-- Raw-set equality is consumed without closure or an extra zero chord. -/
example (f : C(unitInterval, ℝ)) :
    (continuousCompacts f : Set ClosedDisk) = codedSet (continuousChordRelation f) :=
  coe_continuousCompacts f

/-- Every parametrized boundary point belongs to the coded compact set. -/
example (f : C(unitInterval, ℝ)) (t : unitInterval) :
    boundaryPoint t ∈ continuousCompacts f :=
  boundaryPoint_mem_continuousCompacts f t

/-- Positive scaling is geometry-preserving, including normalization by `√2`. -/
example (f : C(unitInterval, ℝ)) {c : ℝ} (hc : 0 < c) :
    continuousCompacts (c • f) = continuousCompacts f :=
  continuousCompacts_smul f hc

/-- The narrow law client uses the exact source preimage, with no approximation formula. -/
example {A : Set (NonemptyCompacts ClosedDisk)} (hA : MeasurableSet A) :
    (brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)) A =
      gaussianLimit (brownianTriangulation ⁻¹' A) :=
  brownianTriangulationLaw_apply hA

/-- The almost-sure good-path conclusion is directly available at the Brownian law. -/
example :
    ∀ᵐ K ∂(brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)),
      ∃ f : C(unitInterval, ℝ), RegularLocalMinima f ∧
        f 0 = f 1 ∧ (∀ t : unitInterval, f 0 ≤ f t) ∧
        K = continuousCompacts f ∧ IsGeodesicLamination K ∧
        ∀ p : unitInterval × unitInterval,
          (∀ q ∈ continuousChordRelation f, NonCrossingPair p q) →
          chord p.1 p.2 ⊆ (K : Set ClosedDisk) :=
  ae_brownianTriangulationLaw_good

end BGW.Laminations

/-! ## Narrow consumer: the scoped hyperspace instances outside the namespace -/

section ScopedInstances

open scoped BGW.Laminations

/-- A client outside `BGW.Laminations` reaches the law after `open scoped BGW.Laminations`. -/
example : Measurable BGW.Laminations.brownianTriangulation :=
  BGW.Laminations.measurable_brownianTriangulation

end ScopedInstances

/-! ## Narrow consumer: without the scope, the hyperspace has no measurable structure -/

/-- Negative control: outside `BGW.Laminations` and without `open scoped BGW.Laminations`,
instance search finds no measurable space on the compact-set hyperspace, so the instances are
not global; the Borel σ-algebra must then be supplied explicitly. -/
example : Nonempty (MeasurableSpace (NonemptyCompacts BGW.Laminations.ClosedDisk)) := by
  fail_if_success exact ⟨inferInstance⟩
  exact ⟨borel _⟩
