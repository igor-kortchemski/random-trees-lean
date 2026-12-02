/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitCoordinates
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxLastMinimum
import all BGW.BranchingRandomWalk.CriticalRenewalAux
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Renewal input for the critical binary reverse-path limit

Sign reversal identifies ascending strict records with the descending records whose renewal sum
is already known. The corresponding occupation measure is Lebesgue measure with intensity
`(1 + sharedShiftCriticalRate 2) / 2` on the positive half-line, together with the initial atom at
zero. This module also contains the pathwise ladder-epoch enumeration and analytic restart and
renewal-convolution lemmas used for fixed reverse windows.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private abbrev criticalBinaryPathLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)

/-- Time `j` is a strict ascending record below the upper barrier `x`. -/
private def criticalAscendingRecord (j : ℕ) (x : ℝ) : Set (ℕ → ℝ) :=
  {ξ | walkPositions 0 ξ j ≤ x ∧ ∀ i < j, walkPositions 0 ξ i < walkPositions 0 ξ j}

/-- The ascending-record renewal sum, including its time-zero term. -/
private def criticalAscendingRenewal (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, criticalBinaryPathLaw (criticalAscendingRecord j x)

private theorem measurableSet_criticalAscendingRecord (j : ℕ) (x : ℝ) :
    MeasurableSet (criticalAscendingRecord j x) := by
  have hrec : MeasurableSet {ξ : ℕ → ℝ |
      ∀ i < j, walkPositions 0 ξ i < walkPositions 0 ξ j} := by
    have hm : MeasurableSet (⋂ (i : ℕ), ⋂ (_ : i < j),
        {ξ : ℕ → ℝ | walkPositions 0 ξ i < walkPositions 0 ξ j}) :=
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_walkPositions 0 i) (measurable_walkPositions 0 j)
    convert hm using 1
    ext ξ
    simp
  exact (measurableSet_le (measurable_walkPositions 0 j) measurable_const).inter hrec

private theorem neg_mem_descendingRecord_iff (j : ℕ) (x : ℝ) (ξ : ℕ → ℝ) :
    (fun n => -ξ n) ∈ {η : ℕ → ℝ | -x ≤ walkPositions 0 η j ∧
      ∀ i < j, walkPositions 0 η j < walkPositions 0 η i} ↔
      ξ ∈ criticalAscendingRecord j x := by
  simp only [Set.mem_ofPred_eq, binaryReverseExit_walkPositions_neg]
  constructor
  · rintro ⟨hx, hrec⟩
    exact ⟨by linarith, fun i hi => by linarith [hrec i hi]⟩
  · rintro ⟨hx, hrec⟩
    exact ⟨by linarith, fun i hi => by linarith [hrec i hi]⟩

private theorem measure_criticalAscendingRecord (j : ℕ) (x : ℝ) :
    criticalBinaryPathLaw (criticalAscendingRecord j x) =
      criticalBinaryPathLaw {ξ : ℕ → ℝ | -x ≤ walkPositions 0 ξ j ∧
        ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i} := by
  let N : (ℕ → ℝ) → (ℕ → ℝ) := fun ξ n => -ξ n
  have hN : Measurable N := Measurable.of_eval fun n => (measurable_pi_apply n).neg
  calc
    criticalBinaryPathLaw (criticalAscendingRecord j x) =
        (criticalBinaryPathLaw.map N) (criticalAscendingRecord j x) := by
      rw [binaryReverseExit_infinitePi_map_neg]
    _ = criticalBinaryPathLaw (N ⁻¹' criticalAscendingRecord j x) :=
      Measure.map_apply hN (measurableSet_criticalAscendingRecord j x)
    _ = _ := by
      congr 1
      ext ξ
      change N ξ ∈ criticalAscendingRecord j x ↔ _
      simpa only [N, neg_neg] using
        (neg_mem_descendingRecord_iff j x (fun n => -ξ n)).symm

private theorem criticalBinary_firstNegative_ne_top :
    ∀ᵐ ξ ∂criticalBinaryPathLaw, firstNegative (walkPositions 0 ξ) ≠ ⊤ := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    rw [hmean]
    norm_num
  have h := critical_firstNegative_ne_top_ae (Measure.dirac (2 : ℕ)) hm (le_refl 0)
  dsimp only at h
  simp only [hmean] at h
  exact h

/-- Reflection of the descending strict-record sum gives `U([0,x]) = 1 + a*x`. -/
private theorem criticalAscendingRenewal_eq_affine {x : ℝ} (hx : 0 ≤ x) :
    criticalAscendingRenewal x =
      ENNReal.ofReal (1 + (1 + sharedShiftCriticalRate 2) / 2 * x) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let ν : ProbabilityMeasure ℝ := ⟨criticalBinaryStepLaw, inferInstance⟩
  let a : ℝ := (1 + sharedShiftCriticalRate 2) / 2
  let c : ℝ := sharedShiftCriticalRate 2 * (2 : ℝ≥0∞).toReal /
    (1 + sharedShiftCriticalRate 2)
  have hrate : 0 < sharedShiftCriticalRate (2 : ℝ≥0∞) :=
    sharedShiftCriticalRate_pos (by norm_num)
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))) := by
    change criticalBinaryStepLaw = _
    rw [binary_density]
    congr 1
    funext u
    dsimp only [a, c]
    congr 2
    ring_nf
  have hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions 0 ξ) ≠ ⊤ := criticalBinary_firstNegative_ne_top
  have h := ladderRenewal_eq_affine ν c a x hc ha hν hx hfin
  change (∑' j : ℕ, criticalBinaryPathLaw {ξ : ℕ → ℝ |
    -x ≤ walkPositions 0 ξ j ∧ ∀ i < j,
      walkPositions 0 ξ j < walkPositions 0 ξ i}) = _ at h
  unfold criticalAscendingRenewal
  simp_rw [measure_criticalAscendingRecord]
  exact h

/-- The event that time `j` is a strict ascending record, without a height barrier. -/
private def criticalAscendingRecordTime (j : ℕ) : Set (ℕ → ℝ) :=
  {ξ | ∀ i < j, walkPositions 0 ξ i < walkPositions 0 ξ j}

private theorem measurableSet_criticalAscendingRecordTime (j : ℕ) :
    MeasurableSet (criticalAscendingRecordTime j) := by
  have hm : MeasurableSet (⋂ (i : ℕ), ⋂ (_ : i < j),
      {ξ : ℕ → ℝ | walkPositions 0 ξ i < walkPositions 0 ξ j}) :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_walkPositions 0 i) (measurable_walkPositions 0 j)
  convert hm using 1
  ext ξ
  simp [criticalAscendingRecordTime]

/-- Occupation measure of all strict ascending record heights, including the origin. -/
private def criticalLadderRenewalMeasure : Measure ℝ :=
  Measure.sum fun j : ℕ =>
    (criticalBinaryPathLaw.restrict (criticalAscendingRecordTime j)).map (walkPositions 0 · j)
private theorem criticalLadderRenewalMeasure_apply {A : Set ℝ} (hA : MeasurableSet A) :
    criticalLadderRenewalMeasure A = ∑' j : ℕ,
      criticalBinaryPathLaw (criticalAscendingRecordTime j ∩
        (fun ξ => walkPositions 0 ξ j) ⁻¹' A) := by
  unfold criticalLadderRenewalMeasure
  rw [Measure.sum_apply _ hA]
  apply tsum_congr
  intro j
  rw [Measure.map_apply (measurable_walkPositions 0 j) hA,
    Measure.restrict_apply (measurable_walkPositions 0 j hA), Set.inter_comm]
private theorem criticalLadderRenewalMeasure_Icc_zero (x : ℝ) :
    criticalLadderRenewalMeasure (Set.Icc 0 x) = criticalAscendingRenewal x := by
  rw [criticalLadderRenewalMeasure_apply measurableSet_Icc]
  unfold criticalAscendingRenewal
  apply tsum_congr
  intro j
  congr 1
  ext ξ
  simp only [criticalAscendingRecordTime, criticalAscendingRecord, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hrec, h0, hx⟩
    exact ⟨hx, hrec⟩
  · rintro ⟨hx, hrec⟩
    refine ⟨hrec, ?_, hx⟩
    cases j with
    | zero => simp
    | succ j =>
      have hpos := hrec 0 (Nat.zero_lt_succ j)
      rw [walkPositions_zero] at hpos
      exact hpos.le
/-- Record heights are nonnegative, so the renewal measure has no mass below zero. -/
private theorem criticalLadderRenewalMeasure_null_of_negative {A : Set ℝ}
    (hA : MeasurableSet A) (hneg : A ⊆ Set.Iio 0) : criticalLadderRenewalMeasure A = 0 := by
  rw [criticalLadderRenewalMeasure_apply hA]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  have he : criticalAscendingRecordTime j ∩ (fun ξ => walkPositions 0 ξ j) ⁻¹' A = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ξ ⟨hrec, hξA⟩
    have hlt := hneg hξA
    change walkPositions 0 ξ j < 0 at hlt
    cases j with
    | zero =>
      rw [walkPositions_zero] at hlt
      exact lt_irrefl 0 hlt
    | succ j =>
      have hpos := hrec 0 (Nat.zero_lt_succ j)
      rw [walkPositions_zero] at hpos
      exact (not_lt_of_ge hpos.le) hlt
  rw [he, measure_empty]
private theorem criticalLadderRenewalMeasure_singleton_zero :
    criticalLadderRenewalMeasure {0} = 1 := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  rw [criticalLadderRenewalMeasure_apply (measurableSet_singleton (0 : ℝ))]
  rw [tsum_eq_single 0]
  · have he : criticalAscendingRecordTime 0 ∩ (fun ξ => walkPositions 0 ξ 0) ⁻¹' ({0} : Set ℝ) =
        Set.univ := by
      ext ξ
      simp [criticalAscendingRecordTime]
    rw [he, measure_univ]
  · intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have he : criticalAscendingRecordTime (j + 1) ∩
        (fun ξ => walkPositions 0 ξ (j + 1)) ⁻¹' ({0} : Set ℝ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ξ ⟨hrec, hξ⟩
      have hpos := hrec 0 (Nat.zero_lt_succ j)
      rw [walkPositions_zero] at hpos
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hξ
      linarith
    rw [he, measure_empty]
private theorem criticalLadderRenewalMeasure_Ioc {a l u : ℝ}
    (ha : 0 < a) :
    ((Measure.dirac (0 : ℝ) + ENNReal.ofReal a • volume.restrict (Set.Ioi 0) :
      Measure ℝ) (Set.Ioc l u)) = if u < 0 then 0
      else if 0 ≤ l then ENNReal.ofReal (a * (u - l)) else ENNReal.ofReal (1 + a * u) := by
  by_cases hu : u < 0
  · have hset : Set.Ioc l u ∩ Set.Ioi (0 : ℝ) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hyu, hy0⟩
      exact (not_lt_of_ge hu.le) (hy0.trans_le hyu.2)
    have hzero : (0 : ℝ) ∉ Set.Ioc l u := fun h => (not_le_of_gt hu) h.2
    simp [Measure.restrict_apply measurableSet_Ioc, hset, hu, hzero]
  · have hu0 : 0 ≤ u := le_of_not_gt hu
    by_cases hl : 0 ≤ l
    · have hset : Set.Ioc l u ∩ Set.Ioi (0 : ℝ) = Set.Ioc l u := by
        apply Set.inter_eq_left.mpr
        exact fun y hy => hl.trans_lt hy.1
      have hzero : (0 : ℝ) ∉ Set.Ioc l u := fun h => (not_lt_of_ge hl) h.1
      rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Ioc, hset, Measure.dirac_apply' _ measurableSet_Ioc,
        Set.indicator_of_notMem hzero, zero_add, Real.volume_Ioc,
        ← ENNReal.ofReal_mul ha.le, ite_eq_right hu, ite_eq_left hl]
    · have hset : Set.Ioc l u ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 u := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · exact fun h => ⟨h.2, h.1.2⟩
        · exact fun h => ⟨⟨(lt_of_not_ge hl).trans h.1, h.2⟩, h.1⟩
      have hzero : (0 : ℝ) ∈ Set.Ioc l u := ⟨lt_of_not_ge hl, hu0⟩
      rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Ioc, hset, Measure.dirac_apply' _ measurableSet_Ioc,
        Set.indicator_of_mem hzero, Pi.one_apply, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (mul_nonneg ha.le hu0),
        ite_eq_right hu, ite_eq_right hl]
private theorem criticalLadderRenewalMeasure_Ioc_of_rate {a l u : ℝ}
    (ha : 0 < a) (haff : ∀ {x : ℝ}, 0 ≤ x → criticalAscendingRenewal x =
      ENNReal.ofReal (1 + a * x)) (hlu : l < u) :
    criticalLadderRenewalMeasure (Set.Ioc l u) = if u < 0 then 0
      else if 0 ≤ l then ENNReal.ofReal (a * (u - l)) else ENNReal.ofReal (1 + a * u) := by
  by_cases hu : u < 0
  · rw [criticalLadderRenewalMeasure_null_of_negative measurableSet_Ioc
      (fun _ h => h.2.trans_lt hu), ite_eq_left hu]
  · have hu0 : 0 ≤ u := le_of_not_gt hu
    by_cases hl : 0 ≤ l
    · have hset : Set.Icc (0 : ℝ) u \ Set.Icc 0 l = Set.Ioc l u := by
        ext y
        simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioc]
        constructor
        · rintro ⟨⟨h0, hyu⟩, hnot⟩
          exact ⟨lt_of_not_ge fun hyl => hnot ⟨h0, hyl⟩, hyu⟩
        · rintro ⟨hly, hyu⟩
          exact ⟨⟨hl.trans hly.le, hyu⟩, fun h => (not_le_of_gt hly) h.2⟩
      have hfin : criticalLadderRenewalMeasure (Set.Icc 0 l) ≠ ⊤ := by
        rw [criticalLadderRenewalMeasure_Icc_zero, haff hl]
        exact ENNReal.ofReal_ne_top
      rw [← hset, measure_sdiff (Set.Icc_subset_Icc le_rfl hlu.le)
        measurableSet_Icc.nullMeasurableSet hfin, criticalLadderRenewalMeasure_Icc_zero,
        criticalLadderRenewalMeasure_Icc_zero, haff hu0, haff hl,
        ← ENNReal.ofReal_sub _ (by positivity : 0 ≤ 1 + a * l), ite_eq_right hu, ite_eq_left hl]
      congr 1
      ring
    · have hnull : criticalLadderRenewalMeasure (Set.Iio 0) = 0 :=
        criticalLadderRenewalMeasure_null_of_negative measurableSet_Iio (fun _ h => h)
      have hset : Set.Ioc l u \ Set.Iio (0 : ℝ) = Set.Icc 0 u := by
        ext y
        simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Icc]
        constructor
        · rintro ⟨⟨_, hyu⟩, h0⟩
          exact ⟨le_of_not_gt h0, hyu⟩
        · rintro ⟨h0, hyu⟩
          exact ⟨⟨(lt_of_not_ge hl).trans_le h0, hyu⟩, not_lt_of_ge h0⟩
      calc
        criticalLadderRenewalMeasure (Set.Ioc l u) =
            criticalLadderRenewalMeasure (Set.Ioc l u \ Set.Iio 0) :=
          (measure_sdiff_null hnull).symm
        _ = criticalLadderRenewalMeasure (Set.Icc 0 u) := by rw [hset]
        _ = _ := by rw [criticalLadderRenewalMeasure_Icc_zero, haff hu0,
          ite_eq_right hu, ite_eq_right hl]
/-- The ascending-record occupation measure is the initial atom plus positive Lebesgue mass. -/
private theorem criticalLadderRenewalMeasure_eq_dirac_add :
    criticalLadderRenewalMeasure =
      Measure.dirac 0 + ENNReal.ofReal ((1 + sharedShiftCriticalRate 2) / 2) •
        volume.restrict (Set.Ioi 0) := by
  have ha : 0 < (1 + sharedShiftCriticalRate 2) / 2 := by
    have hrate := sharedShiftCriticalRate_pos (d := (2 : ℝ≥0∞)) (by norm_num)
    positivity
  apply Measure.ext_of_Ioc' _ _
  · intro l u hlu
    rw [criticalLadderRenewalMeasure_Ioc_of_rate ha
      (fun hx => criticalAscendingRenewal_eq_affine hx) hlu]
    split_ifs <;> simp
  · intro l u hlu
    rw [criticalLadderRenewalMeasure_Ioc_of_rate ha
      (fun hx => criticalAscendingRenewal_eq_affine hx) hlu,
      criticalLadderRenewalMeasure_Ioc ha]
/-- Being a strict ascending record time of a path. -/
private def IsStrictAscendingRecord (S : ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ i < j, S i < S j
/-- The first later time exceeding the value at time `j`. -/
private def nextStrictAscendingRecord (S : ℕ → ℝ) (j : ℕ) : ℕ :=
  sInf {k | S j < S k}
/-- Strict ascending ladder epochs, with time zero included. -/
private def strictAscendingLadderEpoch (S : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => nextStrictAscendingRecord S (strictAscendingLadderEpoch S n)
private theorem nextStrictAscendingRecord_mem {S : ℕ → ℝ} (j : ℕ)
    (h : ∃ k, S j < S k) : S j < S (nextStrictAscendingRecord S j) :=
  Nat.sInf_mem h
private theorem nextStrictAscendingRecord_le {S : ℕ → ℝ} {j k : ℕ}
    (h : S j < S k) : nextStrictAscendingRecord S j ≤ k :=
  Nat.sInf_le h
private theorem nextStrictAscendingRecord_gt {S : ℕ → ℝ} {j : ℕ}
    (hrecord : IsStrictAscendingRecord S j) (h : ∃ k, S j < S k) :
    j < nextStrictAscendingRecord S j := by
  have hmem := nextStrictAscendingRecord_mem j h
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hmem
    exact lt_irrefl _ hmem
  · exact (not_lt_of_ge (hrecord _ hlt).le) hmem
private theorem nextStrictAscendingRecord_record {S : ℕ → ℝ} {j : ℕ}
    (hrecord : IsStrictAscendingRecord S j) (h : ∃ k, S j < S k) :
    IsStrictAscendingRecord S (nextStrictAscendingRecord S j) := by
  intro i hi
  have hmem := nextStrictAscendingRecord_mem j h
  by_cases hij : i ≤ j
  · rcases eq_or_lt_of_le hij with heq | hlt
    · rw [heq]
      exact hmem
    · exact (hrecord i hlt).trans hmem
  · have hji : j < i := lt_of_not_ge hij
    have hle : S i ≤ S j := by
      by_contra! hlt
      have hnext := nextStrictAscendingRecord_le hlt
      omega
    exact hle.trans_lt hmem
private theorem strictAscendingLadderEpoch_record {S : ℕ → ℝ}
    (h : ∀ j, ∃ k, S j < S k) (n : ℕ) :
    IsStrictAscendingRecord S (strictAscendingLadderEpoch S n) := by
  induction n with
  | zero =>
    intro i hi
    simp only [strictAscendingLadderEpoch] at hi
    omega
  | succ n ih => exact nextStrictAscendingRecord_record ih (h _)
private theorem strictAscendingLadderEpoch_strictMono {S : ℕ → ℝ}
    (h : ∀ j, ∃ k, S j < S k) : StrictMono (strictAscendingLadderEpoch S) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact nextStrictAscendingRecord_gt (strictAscendingLadderEpoch_record h n) (h _)
/-- Every strict ascending record is enumerated by exactly one ladder epoch. -/
private theorem strictAscendingLadderEpoch_surjective_on_records {S : ℕ → ℝ}
    (h : ∀ j, ∃ k, S j < S k) {j : ℕ} (hj : IsStrictAscendingRecord S j) :
    ∃ n, strictAscendingLadderEpoch S n = j := by
  let e := strictAscendingLadderEpoch S
  have hmono : StrictMono e := strictAscendingLadderEpoch_strictMono h
  have hex : ∃ n, j ≤ e n := ⟨j, hmono.le_apply⟩
  let n := Nat.find hex
  have hn : j ≤ e n := Nat.find_spec hex
  by_cases hj0 : j = 0
  · refine ⟨0, ?_⟩
    simp [strictAscendingLadderEpoch, hj0]
  have hn0 : n ≠ 0 := by
    intro hn0
    rw [hn0] at hn
    have : j ≤ 0 := by simpa only [e, strictAscendingLadderEpoch] using hn
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hprev : ¬j ≤ e m := by
    apply Nat.find_min hex
    omega
  have hmj : e m < j := lt_of_not_ge hprev
  have hheight : S (e m) < S j := hj _ hmj
  have hnext : e (m + 1) ≤ j := by
    exact nextStrictAscendingRecord_le hheight
  refine ⟨m + 1, le_antisymm ?_ ?_⟩
  · exact hnext
  · simpa only [hm] using hn
/-- Ladder epochs are strictly increasing records and enumerate every record, including zero. -/
private theorem strictAscendingLadderEpoch_spec {S : ℕ → ℝ}
    (h : ∀ j, ∃ k, S j < S k) :
    (∀ n, IsStrictAscendingRecord S (strictAscendingLadderEpoch S n)) ∧
      StrictMono (strictAscendingLadderEpoch S) ∧
      ∀ j, IsStrictAscendingRecord S j → ∃ n, strictAscendingLadderEpoch S n = j :=
  ⟨strictAscendingLadderEpoch_record h, strictAscendingLadderEpoch_strictMono h,
    fun _ => strictAscendingLadderEpoch_surjective_on_records h⟩
/-- Almost surely, every position of the critical walk is exceeded at some later time. -/
private theorem ae_criticalBinary_unbounded_records :
    ∀ᵐ ξ ∂criticalBinaryPathLaw, ∀ j, ∃ k, walkPositions 0 ξ j < walkPositions 0 ξ k := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [hmean]
  obtain ⟨hmem, hcenter, hnondeg⟩ := critical_memLp_mean_nondeg (Measure.dirac 2) hm
  simp only [hmean] at hmem hcenter hnondeg
  let ν : ProbabilityMeasure ℝ := ⟨criticalBinaryStepLaw, criticalBinaryStepLaw_probability⟩
  have hrec := BGW.Probability.RealWalk.ae_partialSum_unbounded ν hmem hcenter hnondeg
  rw [BGW.Probability.RealWalk.coe_iidLaw] at hrec
  filter_upwards [hrec] with ξ hξ j
  obtain ⟨k, hk⟩ := hξ.2 (walkPositions 0 ξ j)
  exact ⟨k, by simpa only [walkPositions, zero_add] using hk⟩
/-- Two paths agree through time `k`. -/
private def AgreeThrough (S T : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ j, j ≤ k → S j = T j
private theorem nextStrictAscendingRecord_eq_of_agree {S T : ℕ → ℝ}
    (hS : ∀ j, ∃ k, S j < S k) {j k : ℕ} (hST : AgreeThrough S T k)
    (hj : j ≤ k) (hn : nextStrictAscendingRecord S j ≤ k) :
    nextStrictAscendingRecord T j = nextStrictAscendingRecord S j := by
  let n := nextStrictAscendingRecord S j
  have hmem : S j < S n := nextStrictAscendingRecord_mem j (hS j)
  have hTn : T j < T n := by
    rw [← hST j hj, ← hST n hn]
    exact hmem
  apply le_antisymm
  · exact nextStrictAscendingRecord_le hTn
  · change n ≤ sInf {b | T j < T b}
    apply le_csInf ⟨n, hTn⟩
    intro b hb
    by_cases hbk : b ≤ k
    · apply Nat.sInf_le
      change S j < S b
      change T j < T b at hb
      rw [hST j hj, hST b hbk]
      exact hb
    · exact hn.trans (Nat.le_of_not_ge hbk)
/-- A finite ladder epoch depends only on the path through that time. -/
private theorem strictAscendingLadderEpoch_eq_of_agree {S T : ℕ → ℝ}
    (hS : ∀ j, ∃ k, S j < S k) (r k : ℕ) (hST : AgreeThrough S T k)
    (hk : strictAscendingLadderEpoch S r ≤ k) :
    strictAscendingLadderEpoch T r = strictAscendingLadderEpoch S r := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    have hlt := strictAscendingLadderEpoch_strictMono hS (Nat.lt_succ_self r)
    have hjk : strictAscendingLadderEpoch S r ≤ k := hlt.le.trans hk
    have heq := ih k hST hjk
    change nextStrictAscendingRecord T (strictAscendingLadderEpoch T r) =
      nextStrictAscendingRecord S (strictAscendingLadderEpoch S r)
    rw [heq]
    exact nextStrictAscendingRecord_eq_of_agree hS hST hjk hk
/-- Prefix-independent future events factor over each finite restart time. -/
private theorem measure_finiteTimeRestart (ν : ProbabilityMeasure ℝ)
    (E : ℕ → Set (ℕ → ℝ)) {C : Set (ℕ → ℝ)} (hC : MeasurableSet C)
    (hE : ∀ k, MeasurableSet (E k))
    (hprefix : ∀ k, ∃ A : Set (Fin k → ℝ), MeasurableSet A ∧
      E k =ᵐ[(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ))]
        BGW.Probability.RealWalk.prefixVec k ⁻¹' A)
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ))
        (⋃ k, E k ∩ BGW.Probability.RealWalk.shift k ⁻¹' C) =
      (∑' k, (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) (E k)) *
        (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) C := by
  have hcell (k : ℕ) : MeasurableSet
      (E k ∩ BGW.Probability.RealWalk.shift k ⁻¹' C) :=
    (hE k).inter (BGW.Probability.RealWalk.measurable_shift k hC)
  rw [measure_iUnion (hdisj.mono fun _ _ h => h.mono Set.inter_subset_left
    Set.inter_subset_left) hcell]
  calc
    _ = ∑' k, (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) (E k) *
        (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) C := by
      apply tsum_congr
      intro k
      obtain ⟨A, hA, hEk⟩ := hprefix k
      calc
        _ = (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ))
            (BGW.Probability.RealWalk.prefixVec k ⁻¹' A ∩
              BGW.Probability.RealWalk.shift k ⁻¹' C) :=
          measure_congr (hEk.inter (Filter.EventuallyEqSet.refl
            (ae (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)))
            (BGW.Probability.RealWalk.shift k ⁻¹' C)))
        _ = _ := by
          rw [BGW.Probability.RealWalk.measure_prefix_inter_shift ν k hA hC,
            measure_congr hEk]
    _ = _ := ENNReal.tsum_mul_right
/-- Restarting increments at time `k` translates positions by the position at time `k`. -/
private theorem criticalRestart_walkPositions (k m : ℕ) (ξ : ℕ → ℝ) :
    walkPositions 0 (BGW.Probability.RealWalk.shift k ξ) m =
      walkPositions 0 ξ (k + m) - walkPositions 0 ξ k :=
  walkPositions_shift_sub k m ξ
private theorem measurableSet_nextStrictAscendingRecord_eq (j n : ℕ) :
    MeasurableSet {S : ℕ → ℝ | nextStrictAscendingRecord S j = n} := by
  cases n with
  | zero =>
    have hlt (i : ℕ) : MeasurableSet {S : ℕ → ℝ | S j < S i} :=
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    have hnone : MeasurableSet {S : ℕ → ℝ | ∀ k, ¬S j < S k} := by
      convert MeasurableSet.iInter fun k => (hlt k).compl using 1
      ext S
      simp
    have hm : MeasurableSet ({S : ℕ → ℝ | S j < S 0} ∪
        {S : ℕ → ℝ | ∀ k, ¬S j < S k}) := (hlt 0).union hnone
    convert hm using 1
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_union, nextStrictAscendingRecord,
      Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq]
  | succ n =>
    have hlt (i : ℕ) : MeasurableSet {S : ℕ → ℝ | S j < S i} :=
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    have hm : MeasurableSet ({S : ℕ → ℝ | S j < S (n + 1)} ∩
        ⋂ (i : ℕ), ⋂ (_ : i < n + 1), {S : ℕ → ℝ | ¬S j < S i}) :=
      (hlt (n + 1)).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hlt i).compl)
    convert hm using 1
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      nextStrictAscendingRecord]
    constructor
    · intro heq
      have hne : {k : ℕ | S j < S k}.Nonempty := Nat.nonempty_of_sInf_eq_succ heq
      have hmem : S j < S (n + 1) := by
        have hleast : IsLeast {k : ℕ | S j < S k} (sInf {k : ℕ | S j < S k}) :=
          ⟨Nat.sInf_mem hne, fun _ => Nat.sInf_le⟩
        have hmem' := hleast.1
        rw [heq] at hmem'
        exact hmem'
      refine ⟨hmem, fun i hi hlt => ?_⟩
      have hle : sInf {k : ℕ | S j < S k} ≤ i := Nat.sInf_le hlt
      rw [heq] at hle
      omega
    · rintro ⟨hmem, hbefore⟩
      have hleast : IsLeast {k : ℕ | S j < S k} (n + 1) := by
        refine ⟨hmem, fun b hb => ?_⟩
        by_contra! hblt
        exact hbefore b hblt hb
      exact hleast.csInf_eq
private theorem measurable_nextStrictAscendingRecord (j : ℕ) :
    Measurable (fun S : ℕ → ℝ => nextStrictAscendingRecord S j) := by
  apply measurable_to_countable'
  intro n
  convert measurableSet_nextStrictAscendingRecord_eq j n using 1
  ext S
  simp
private theorem measurable_strictAscendingLadderEpoch (r : ℕ) :
    Measurable (fun S : ℕ → ℝ => strictAscendingLadderEpoch S r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
    have hjoint : Measurable (fun p : ℕ × (ℕ → ℝ) => nextStrictAscendingRecord p.2 p.1) :=
      measurable_from_prod_countable_right measurable_nextStrictAscendingRecord
    exact hjoint.comp (ih.prodMk measurable_id)
/-! Extend a finite increment prefix by `1`; the tail has unbounded future records. -/
private def extendPrefix (k : ℕ) (v : Fin k → ℝ) : ℕ → ℝ :=
  fun n => if h : n < k then v ⟨n, h⟩ else 1
private theorem measurable_extendPrefix (k : ℕ) : Measurable (extendPrefix k) := by
  apply Measurable.of_eval
  intro n
  by_cases hn : n < k
  · simpa only [extendPrefix, dite_eq_left hn] using measurable_pi_apply (⟨n, hn⟩ : Fin k)
  · simp only [extendPrefix, dite_eq_right hn]
    exact measurable_const
private theorem prefixVec_extendPrefix (k : ℕ) (v : Fin k → ℝ) :
    BGW.Probability.RealWalk.prefixVec k (extendPrefix k v) = v := by
  funext j
  simp [BGW.Probability.RealWalk.prefixVec, extendPrefix, j.isLt]
private theorem walkPositions_extendPrefix_add (k N : ℕ) (v : Fin k → ℝ) :
    walkPositions 0 (extendPrefix k v) (k + N) =
      walkPositions 0 (extendPrefix k v) k + N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show k + (N + 1) = (k + N) + 1 by omega, walkPositions_succ, ih]
    have hn : ¬k + N < k := by omega
    simp only [extendPrefix, dite_eq_right hn]
    push_cast
    ring
private theorem unbounded_extendPrefix (k : ℕ) (v : Fin k → ℝ) (j : ℕ) :
    ∃ n, walkPositions 0 (extendPrefix k v) j < walkPositions 0 (extendPrefix k v) n := by
  obtain ⟨N, hN⟩ := exists_nat_gt
    (walkPositions 0 (extendPrefix k v) j - walkPositions 0 (extendPrefix k v) k)
  refine ⟨k + N, ?_⟩
  rw [walkPositions_extendPrefix_add]
  linarith [hN]
private theorem walkPositions_eq_of_prefix {k : ℕ} {ξ η : ℕ → ℝ}
    (h : BGW.Probability.RealWalk.prefixVec k ξ = BGW.Probability.RealWalk.prefixVec k η)
    (n : ℕ) (hn : n ≤ k) : walkPositions 0 ξ n = walkPositions 0 η n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walkPositions_succ, walkPositions_succ, ih (by omega)]
    have hstep : ξ n = η n := congrFun h ⟨n, by omega⟩
    rw [hstep]
/-- Finite ladder cells have measurable prefix representatives almost surely. -/
private theorem ae_prefix_ladderEpoch (r k : ℕ) :
    ∃ A : Set (Fin k → ℝ), MeasurableSet A ∧
      {ξ : ℕ → ℝ | strictAscendingLadderEpoch (walkPositions 0 ξ) r = k} =ᵐ[
        criticalBinaryPathLaw] BGW.Probability.RealWalk.prefixVec k ⁻¹' A := by
  let A : Set (Fin k → ℝ) :=
    {v | strictAscendingLadderEpoch (walkPositions 0 (extendPrefix k v)) r = k}
  have hpath : Measurable (fun v => walkPositions 0 (extendPrefix k v)) :=
    (Measurable.of_eval (measurable_walkPositions 0)).comp (measurable_extendPrefix k)
  have hA : MeasurableSet A :=
    (measurable_strictAscendingLadderEpoch r).comp hpath (measurableSet_singleton k)
  refine ⟨A, hA, ?_⟩
  filter_upwards [ae_criticalBinary_unbounded_records] with ξ hξ
  let S : ℕ → ℝ := walkPositions 0 ξ
  let T : ℕ → ℝ := walkPositions 0 (extendPrefix k (BGW.Probability.RealWalk.prefixVec k ξ))
  have hpre : BGW.Probability.RealWalk.prefixVec k ξ =
      BGW.Probability.RealWalk.prefixVec k
        (extendPrefix k (BGW.Probability.RealWalk.prefixVec k ξ)) :=
    (prefixVec_extendPrefix k _).symm
  have hST : AgreeThrough S T k := by
    intro n hn
    exact walkPositions_eq_of_prefix hpre n hn
  apply propext
  change strictAscendingLadderEpoch S r = k ↔ strictAscendingLadderEpoch T r = k
  have hT : ∀ n, ∃ m, T n < T m := by
    intro n
    exact unbounded_extendPrefix k _ n
  constructor
  · intro hk
    rw [strictAscendingLadderEpoch_eq_of_agree hξ r k hST hk.le]
    exact hk
  · intro hk
    rw [strictAscendingLadderEpoch_eq_of_agree hT r k (fun j hj => (hST j hj).symm) hk.le]
    exact hk
/-- The fresh tail factors across every finite-time partition of a ladder epoch. -/
private theorem measure_criticalLadderRestart (r : ℕ) {C : Set (ℕ → ℝ)}
    (hC : MeasurableSet C) :
    criticalBinaryPathLaw (⋃ k,
      {ξ | strictAscendingLadderEpoch (walkPositions 0 ξ) r = k} ∩
        BGW.Probability.RealWalk.shift k ⁻¹' C) =
      (∑' k, criticalBinaryPathLaw
        {ξ | strictAscendingLadderEpoch (walkPositions 0 ξ) r = k}) *
        criticalBinaryPathLaw C := by
  let ν : ProbabilityMeasure ℝ := ⟨criticalBinaryStepLaw, criticalBinaryStepLaw_probability⟩
  let E : ℕ → Set (ℕ → ℝ) := fun k =>
    {ξ | strictAscendingLadderEpoch (walkPositions 0 ξ) r = k}
  have hE (k : ℕ) : MeasurableSet (E k) := by
    exact (measurable_strictAscendingLadderEpoch r).comp
      (Measurable.of_eval (measurable_walkPositions 0)) (measurableSet_singleton k)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro ξ hk hl
    exact hkl (hk.symm.trans hl)
  exact measure_finiteTimeRestart ν E hC hE (fun k => ae_prefix_ladderEpoch r k) hdisj
/-- Convolution of a residual window function with the explicit ascending renewal measure. -/
private def criticalAscendingConvolution (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in Set.Icc 0 t, g (t - y) ∂criticalLadderRenewalMeasure
/-- AHZ's renewal identity for the explicit critical binary renewal measure. -/
private theorem criticalAscendingConvolution_eq {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : IntegrableOn (fun y => g (t - y)) (Set.Icc 0 t)) :
    criticalAscendingConvolution g t = g t + (1 + sharedShiftCriticalRate 2) / 2 *
      ∫ s in Set.Ioc 0 t, g s := by
  have ha : 0 ≤ (1 + sharedShiftCriticalRate 2) / 2 := by
    have hrate := sharedShiftCriticalRate_pos (d := (2 : ℝ≥0∞)) (by norm_num)
    positivity
  have hvol : Integrable (fun y => g (t - y))
      ((volume.restrict (Set.Ioi 0)).restrict (Set.Icc 0 t)) := by
    rw [Measure.restrict_restrict measurableSet_Icc]
    exact hg.mono_set Set.inter_subset_left
  have hdirac : Integrable (fun y => g (t - y))
      ((Measure.dirac 0).restrict (Set.Icc 0 t)) :=
    (integrable_dirac (f := fun y => g (t - y)) (by finiteness)).restrict
  have hscaled := hvol.smul_measure
    (c := ENNReal.ofReal ((1 + sharedShiftCriticalRate 2) / 2)) ENNReal.ofReal_ne_top
  have hset : Set.Icc (0 : ℝ) t ∩ Set.Ioi 0 = Set.Ioc 0 t := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩
  have hreflect : (∫ y in Set.Ioc 0 t, g (t - y)) = ∫ s in Set.Ioc 0 t, g s := by
    rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht]
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left g t (a := 0) (b := t)
  have hzero : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  unfold criticalAscendingConvolution
  rw [criticalLadderRenewalMeasure_eq_dirac_add, Measure.restrict_add,
    Measure.restrict_smul]
  trans (∫ y, g (t - y) ∂(Measure.dirac 0).restrict (Set.Icc 0 t)) +
    ∫ y, g (t - y) ∂(ENNReal.ofReal ((1 + sharedShiftCriticalRate 2) / 2) •
      (volume.restrict (Set.Ioi 0)).restrict (Set.Icc 0 t))
  · exact integral_add_measure hdirac hscaled
  · rw [setIntegral_dirac, ite_eq_left hzero, integral_smul_measure,
      Measure.restrict_restrict measurableSet_Icc, hset,
      ENNReal.toReal_ofReal ha, hreflect, sub_zero, smul_eq_mul]
/-- A residual bounded by a constant times an event indicator has the AHZ expectation bound. -/
private theorem abs_integral_le_const_mul_real {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {Z : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {E : Set α} (hE : MeasurableSet E) (hZ : AEStronglyMeasurable Z μ)
    (hbound : ∀ ξ, |Z ξ| ≤ C * E.indicator (fun _ => (1 : ℝ)) ξ) :
    |∫ ξ, Z ξ ∂μ| ≤ C * μ.real E := by
  let I : α → ℝ := E.indicator fun _ => 1
  have hI : Measurable I := measurable_const.indicator hE
  have hleI (ξ : α) : I ξ ≤ 1 := by
    by_cases hξ : ξ ∈ E <;> simp [I, hξ]
  have hZI : Integrable Z μ := Integrable.of_bound hZ C (ae_of_all _ fun ξ => by
    rw [Real.norm_eq_abs]
    exact (hbound ξ).trans (mul_le_of_le_one_right hC (hleI ξ)))
  have habs : Integrable (fun ξ => |Z ξ|) μ := hZI.abs
  have hmajor : Integrable (fun ξ => C * I ξ) μ :=
    Integrable.of_bound (hI.const_mul C).aestronglyMeasurable C (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (by by_cases hξ : ξ ∈ E <;> simp [I, hξ]))]
      exact mul_le_of_le_one_right hC (hleI ξ))
  calc
    |∫ ξ, Z ξ ∂μ| ≤ ∫ ξ, |Z ξ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ξ, C * I ξ ∂μ := integral_mono habs hmajor hbound
    _ = C * μ.real E := by
      rw [integral_const_mul]
      congr 1
      exact integral_indicator_one hE
/-- The AHZ tail bound forces the residual window function to vanish at infinity. -/
private theorem tendsto_ahzResidual_of_tail_bound {g B : ℝ → ℝ} {C : ℝ}
    (hbound : ∀ s, 0 ≤ s → |g s| ≤ C * B s) (hzero : Tendsto B atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun s => abs_nonneg (g s))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact hbound s hs
  · simpa only [mul_zero] using hzero.const_mul C
/-- The AHZ tail bound also makes the residual window function integrable on the positive line. -/
private theorem integrableOn_ahzResidual_of_tail_bound {g B : ℝ → ℝ} {C : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ s, 0 ≤ s → |g s| ≤ C * B s)
    (hB : IntegrableOn B (Set.Ioi 0)) : IntegrableOn g (Set.Ioi 0) := by
  have hmajor : IntegrableOn (fun s => |C * B s|) (Set.Ioi 0) := (hB.const_mul C).abs
  apply Integrable.mono' hmajor hg
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (hbound s hs.le).trans (le_abs_self (C * B s))
/-- The first strict ascending ladder height has exponential law with rate `a`. -/
private theorem criticalFirstAscendingHeight_law :
    criticalBinaryPathLaw.map H = expMeasure ((1 + sharedShiftCriticalRate 2) / 2) := by
  exact binaryReverseExit_ascendingHeight_law
/-- A barrier between consecutive ladder heights is crossed at the upper epoch. -/
private theorem hittingAfter_eq_ladder_succ {S : ℕ → ℝ} {t : ℝ} {r : ℕ}
    (hlo : S (strictAscendingLadderEpoch S r) ≤ t)
    (hhi : t < S (strictAscendingLadderEpoch S (r + 1))) :
    hittingAfter (fun j (_ : Unit) => S j) (Set.Ioi t) 0 () =
      (strictAscendingLadderEpoch S (r + 1) : ℕ∞) := by
  let k := strictAscendingLadderEpoch S (r + 1)
  apply le_antisymm (hittingAfter_le_of_mem (Nat.zero_le k) hhi)
  apply le_of_not_gt
  intro hlt
  obtain ⟨j, hj, hgt⟩ := hittingAfter_lt_iff.mp hlt
  have hjk : k ≤ j := nextStrictAscendingRecord_le (lt_of_le_of_lt hlo hgt)
  exact (not_lt_of_ge hjk) hj.2
/-- The ladder height at a fixed ascending epoch. -/
private def criticalAscendingHeight (r : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  walkPositions 0 ξ (strictAscendingLadderEpoch (walkPositions 0 ξ) r)
private theorem measurable_criticalAscendingHeight (r : ℕ) :
    Measurable (criticalAscendingHeight r) := by
  have h := (measurable_strictAscendingLadderEpoch r).comp
    (Measurable.of_eval (measurable_walkPositions 0))
  have heval : Measurable (fun p : ℕ × (ℕ → ℝ) => p.2 p.1) :=
    measurable_from_prod_countable_right fun n => measurable_pi_apply n
  exact heval.comp (h.prodMk (Measurable.of_eval (measurable_walkPositions 0)))
/-- The actual reverse window at the fixed ascending epoch. -/
private def criticalAscendingWindow (m K : ℕ) (ξ : ℕ → ℝ) (j : Fin K) : ℝ :=
  let k := strictAscendingLadderEpoch (walkPositions 0 ξ) m
  walkPositions 0 ξ k - walkPositions 0 ξ (k - (j.val + 1))
private theorem measurable_criticalAscendingWindow (m K : ℕ) :
    Measurable (criticalAscendingWindow m K) := by
  apply Measurable.of_eval
  intro j
  have h := (measurable_strictAscendingLadderEpoch m).comp
    (Measurable.of_eval (measurable_walkPositions 0))
  have heval : Measurable (fun p : ℕ × (ℕ → ℝ) => p.2 p.1) :=
    measurable_from_prod_countable_right fun n => measurable_pi_apply n
  have hidx := (measurable_of_countable (fun k : ℕ => k - (j.val + 1))).comp h
  exact (measurable_criticalAscendingHeight m).sub
    (heval.comp (hidx.prodMk (Measurable.of_eval (measurable_walkPositions 0))))
/-- AHZ's fixed-window residual for the crossing at ladder index `r + 1`. -/
private def criticalAscendingResidual (r K : ℕ) (F : ℝ × (Fin K → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ ξ in {ξ | criticalAscendingHeight r ξ ≤ s ∧ s < criticalAscendingHeight (r + 1) ξ},
    F (criticalAscendingHeight (r + 1) ξ - s, criticalAscendingWindow (r + 1) K ξ)
    ∂criticalBinaryPathLaw
private theorem measurable_criticalAscendingResidual {r K : ℕ}
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) :
    Measurable (criticalAscendingResidual r K F) := by
  let Z : ℝ × (ℕ → ℝ) → ℝ := {p | criticalAscendingHeight r p.2 ≤ p.1 ∧
    p.1 < criticalAscendingHeight (r + 1) p.2}.indicator fun p =>
    F (criticalAscendingHeight (r + 1) p.2 - p.1, criticalAscendingWindow (r + 1) K p.2)
  have hH (n : ℕ) := (measurable_criticalAscendingHeight n).comp
    (measurable_snd : Measurable (Prod.snd : ℝ × (ℕ → ℝ) → (ℕ → ℝ)))
  have hE := (measurableSet_le (hH r) measurable_fst).inter
    (measurableSet_lt measurable_fst (hH (r + 1)))
  have hZ : Measurable Z :=
    (hF.comp (((hH (r + 1)).sub measurable_fst).prodMk
      ((measurable_criticalAscendingWindow (r + 1) K).comp measurable_snd))).indicator hE
  let : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have h := (hZ.stronglyMeasurable.integral_prod_right'
    (ν := criticalBinaryPathLaw)).measurable
  convert h using 1
  funext s
  have hEs : MeasurableSet
      {ξ | criticalAscendingHeight r ξ ≤ s ∧ s < criticalAscendingHeight (r + 1) ξ} :=
    (measurableSet_le (measurable_criticalAscendingHeight r) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_criticalAscendingHeight (r + 1)))
  rw [criticalAscendingResidual, ← integral_indicator hEs]
  rfl
private theorem abs_criticalAscendingResidual_le {r K : ℕ}
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ z, |F z| ≤ C) (s : ℝ) :
    |criticalAscendingResidual r K F s| ≤
      C * criticalBinaryPathLaw.real {ξ | s < criticalAscendingHeight (r + 1) ξ} := by
  let : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hC0 := (abs_nonneg (F (0, fun _ => 0))).trans (hC _)
  have hE : MeasurableSet
      {ξ | criticalAscendingHeight r ξ ≤ s ∧ s < criticalAscendingHeight (r + 1) ξ} :=
    (measurableSet_le (measurable_criticalAscendingHeight r) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_criticalAscendingHeight (r + 1)))
  unfold criticalAscendingResidual
  rw [← integral_indicator hE]
  apply abs_integral_le_const_mul_real hC0
    (measurableSet_lt measurable_const (measurable_criticalAscendingHeight (r + 1)))
  · exact ((hF.comp (((measurable_criticalAscendingHeight (r + 1)).sub_const s).prodMk
      (measurable_criticalAscendingWindow (r + 1) K))).indicator hE).aestronglyMeasurable
  · intro ξ
    by_cases hξ : ξ ∈ {ξ | criticalAscendingHeight r ξ ≤ s ∧
      s < criticalAscendingHeight (r + 1) ξ}
    · have hh := hξ.2
      simpa [Set.indicator_of_mem hξ, hh] using
        hC (criticalAscendingHeight (r + 1) ξ - s, criticalAscendingWindow (r + 1) K ξ)
    · rw [Set.indicator_of_notMem hξ, abs_zero]
      by_cases hh : s < criticalAscendingHeight (r + 1) ξ <;> simp [hh, hC0]
/-- At the zero barrier the fixed-ladder kernel for `r + 1 ≥ 2` vanishes. -/
private theorem criticalAscendingResidual_zero_of_pos {r K : ℕ} (hr : 0 < r)
    (F : ℝ × (Fin K → ℝ) → ℝ) :
    criticalAscendingResidual r K F 0 = 0 := by
  have h : ∀ᵐ ξ ∂criticalBinaryPathLaw, 0 < criticalAscendingHeight r ξ := by
    filter_upwards [ae_criticalBinary_unbounded_records] with ξ hξ
    have hmono := strictAscendingLadderEpoch_strictMono hξ
    have hrecord := strictAscendingLadderEpoch_record hξ r 0 (hmono hr)
    simpa only [criticalAscendingHeight, walkPositions_zero] using hrecord
  have hE : MeasurableSet
      {ξ | criticalAscendingHeight r ξ ≤ 0 ∧ 0 < criticalAscendingHeight (r + 1) ξ} :=
    (measurableSet_le (measurable_criticalAscendingHeight r) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_criticalAscendingHeight (r + 1)))
  unfold criticalAscendingResidual
  rw [← integral_indicator hE]
  apply integral_eq_zero_of_ae
  filter_upwards [h] with ξ hξ
  exact Set.indicator_of_notMem (fun hmem => (not_le_of_gt hξ) hmem.1) _
/-- The tail of any fixed ladder height tends to zero. -/
private theorem tendsto_criticalAscendingHeight_tail (m : ℕ) :
    Tendsto (fun s : ℝ => criticalBinaryPathLaw.real {ξ | s < criticalAscendingHeight m ξ})
      atTop (𝓝 0) := by
  let : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let E (s : ℝ) : Set (ℕ → ℝ) := {ξ | s < criticalAscendingHeight m ξ}
  have hE (s : ℝ) : MeasurableSet (E s) :=
    measurableSet_lt measurable_const (measurable_criticalAscendingHeight m)
  have hinter : (⋂ s, E s) = ∅ := by
    ext ξ
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro h
    have hself := h (criticalAscendingHeight m ξ)
    exact (lt_irrefl (criticalAscendingHeight m ξ)) hself
  have ht := tendsto_measure_iInter_atTop
    (μ := criticalBinaryPathLaw) (s := E) (fun s => (hE s).nullMeasurableSet)
    (fun _ _ hst _ hξ => hst.trans_lt hξ) ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
private theorem tendsto_criticalAscendingResidual {r K : ℕ}
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    Tendsto (criticalAscendingResidual r K F) atTop (𝓝 0) := by
  exact tendsto_ahzResidual_of_tail_bound
    (fun s _ => abs_criticalAscendingResidual_le hF hC s)
    (tendsto_criticalAscendingHeight_tail (r + 1))
private theorem criticalAscendingConvolution_residual_zero {r K : ℕ} (hr : 0 < r)
    (F : ℝ × (Fin K → ℝ) → ℝ) :
    criticalAscendingConvolution (criticalAscendingResidual r K F) 0 = 0 := by
  unfold criticalAscendingConvolution
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := criticalLadderRenewalMeasure)
    (measurableSet_Icc (a := (0 : ℝ)) (b := 0))] with y hy
  have hy0 : y = 0 := le_antisymm hy.2 hy.1
  change criticalAscendingResidual r K F (0 - y) = 0
  simpa only [hy0, sub_zero] using criticalAscendingResidual_zero_of_pos hr F
private abbrev reverseRate : ℝ := (1 + sharedShiftCriticalRate 2) / 2
private theorem reverseRate_pos : 0 < reverseRate := by
  have h := sharedShiftCriticalRate_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  change 0 < (1 + sharedShiftCriticalRate 2) / 2
  linarith
private theorem reverseWalk_translate (x : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    walkPositions x ξ n = x + walkPositions 0 ξ n := by
  simp [walkPositions]
private def reverseOvershoot (L x : ℝ) (ξ : ℕ → ℝ) : ℝ :=
  firstNegativeUndershoot (walkPositions (L - x) (fun n => -ξ n))
private theorem reflectedFirstNegative (L x : ℝ) (ξ : ℕ → ℝ) :
    firstNegative (walkPositions (L - x) (fun n => -ξ n)) =
      firstStrictAbove L (walkPositions x ξ) := by
  classical
  have hpos (n : ℕ) :
      walkPositions (L - x) (fun n => -ξ n) n = L - walkPositions x ξ n := by
    rw [reverseWalk_translate (L - x), reverseWalk_translate x, binaryReverseExit_walkPositions_neg]
    ring
  rw [firstStrictAbove_eq_hittingAfter]
  simp only [firstNegative, MeasureTheory.hittingAfter_def, hpos]
  have hset : {j : ℕ | 0 ≤ j ∧ L - walkPositions x ξ j ∈ Set.Iio (0 : ℝ)} =
      {j : ℕ | 0 ≤ j ∧ walkPositions x ξ j ∈ Set.Ioi L} := by
    ext j
    simp
  have hex : (∃ j, 0 ≤ j ∧ L - walkPositions x ξ j ∈ Set.Iio (0 : ℝ)) ↔
      ∃ j, 0 ≤ j ∧ walkPositions x ξ j ∈ Set.Ioi L := by simp
  rw [propext hex, hset]
private theorem firstStrictAbove_eq_coe_iff (S : ℕ → ℝ) (L : ℝ) (n : ℕ) :
    firstStrictAbove L S = (n : ℕ∞) ↔ L < S n ∧ ∀ j < n, S j ≤ L := by
  rw [firstStrictAbove_eq_hittingAfter]
  constructor
  · intro h
    have hne : MeasureTheory.hittingAfter (fun j (_ : Unit) => S j) (Set.Ioi L) 0 () ≠
        ⊤ := h.trans_ne WithTop.coe_ne_top
    have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
    rw [h] at hmem
    refine ⟨by simpa using hmem, fun j hj => le_of_not_gt fun hj' => ?_⟩
    have hle := MeasureTheory.hittingAfter_le_of_mem
      (u := fun k (_ : Unit) => S k) (s := Set.Ioi L) (n := 0) (ω := ())
      (Nat.zero_le j) hj'
    rw [h] at hle
    have hjn : n ≤ j := WithTop.coe_le_coe.mp hle
    omega
  · rintro ⟨hn, hbefore⟩
    refine le_antisymm (MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le n) hn) ?_
    apply le_of_not_gt
    intro h
    obtain ⟨j, ⟨_, hj⟩, hmem⟩ := MeasureTheory.hittingAfter_lt_iff.mp h
    exact (not_lt_of_ge (hbefore j (by exact_mod_cast hj))) hmem
private theorem biasedPath_measureReal (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) :
    criticalRenewalBiasedPathLaw.real A =
      (∫ S in A, criticalLastNewMinimumHeight S ∂criticalZeroStartPositivePathLaw) /
        criticalFirstLadderHeightMean := by
  let f : (ℕ → ℝ) → ℝ := A.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hA
  have hb (S : ℕ → ℝ) : |f S| ≤ 1 := by
    by_cases hS : S ∈ A <;> simp [f, hS]
  have h := integral_criticalRenewalBiasedPathLaw hf ⟨1, hb⟩
  have heq (S : ℕ → ℝ) :
      criticalLastNewMinimumHeight S * f S = A.indicator criticalLastNewMinimumHeight S := by
    by_cases hS : S ∈ A <;> simp [f, hS]
  simpa only [heq, f, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] using h
private theorem markedReverseExit_eq_walk {x : ℝ} (hx : 0 ≤ x) (K : ℕ)
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : ReverseExitTest K F)
    (hobs : ∀ L m, markedStrictAboveReverseExit L x K m =
      strictAboveReverseExit L x K (criticalMarkedIncrements x m)) :
    (fun L => criticalMarkedReverseExitConditionalExpectation L x K F) =ᶠ[atTop]
      (fun L => strictAboveReverseExitConditionalExpectation
        ((criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x)) L x K F) := by
  let μ := criticalPositiveMarkedFieldLaw x
  let Q := μ.map (criticalMarkedIncrements x)
  let _ : IsProbabilityMeasure μ := criticalPositiveMarkedFieldLaw_probability hx
  have hinc : Measurable (criticalMarkedIncrements x) := Measurable.of_eval fun n =>
    (binaryReverseExit_measurable_markedPosition x (n + 1)).sub (binaryReverseExit_measurable_markedPosition x n)
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hinc.aemeasurable).2
    inferInstance
  obtain ⟨hm, ⟨C, hC⟩, _⟩ := (reverseExitTest_iff K F).mp hF
  filter_upwards [eventually_markedStrictAboveHistoryMass_pos hx K] with L hpos
  have hpre : criticalMarkedIncrements x ⁻¹' strictAboveHistoryEvent L x K =
      markedStrictAboveHistoryEvent L x K := by
    ext m
    rw [Set.mem_preimage, strictAboveHistoryEvent_eq]
    change (K : ℕ∞) < firstStrictAbove L (walkPositions x (criticalMarkedIncrements x m)) ↔ _
    rw [walkPositions_criticalMarkedIncrements]
    exact (mem_markedStrictAboveHistoryEvent L x K m).symm
  have hE := measurableSet_strictAboveHistoryEvent L x K
  have hmass : (Q (strictAboveHistoryEvent L x K)).toReal =
      (μ (markedStrictAboveHistoryEvent L x K)).toReal := by
    change (Measure.map _ μ (strictAboveHistoryEvent L x K)).toReal = _
    rw [Measure.map_apply hinc hE, hpre]
  have htest : Measurable (fun ξ => F (strictAboveReverseExit L x K ξ)) :=
    hm.comp (measurable_strictAboveReverseExit L x K)
  have hi : Integrable (fun ξ => F (strictAboveReverseExit L x K ξ)) Q :=
    Integrable.of_bound htest.aestronglyMeasurable C (ae_of_all _ fun ξ => hC _)
  have hj : Integrable (fun m => F (markedStrictAboveReverseExit L x K m)) μ :=
    Integrable.of_bound
      (hm.comp (measurable_markedStrictAboveReverseExit L x K)).aestronglyMeasurable
      C (ae_of_all _ fun m => hC _)
  apply mul_right_cancel₀ hpos.ne'
  rw [← integral_eq_markedStrictAboveConditionalExpectation_mul hpos (measure_ne_top _ _)
    hj.integrableOn, ← hmass, ← integral_eq_strictAboveConditionalExpectation_mul
    (hmass.symm ▸ hpos) (measure_ne_top _ _) hi.integrableOn]
  rw [Measure.restrict_map hinc hE, hpre]
  rw [integral_map (μ := μ.restrict (markedStrictAboveHistoryEvent L x K))
    hinc.aemeasurable htest.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with m
  exact congrArg F (hobs L m)
end BGW.BranchingRandomWalk
