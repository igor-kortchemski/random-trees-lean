/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalUndershootMapAux
public import BGW.BranchingRandomWalk.KilledRenewal
import BGW.Probability.ExponentialResidual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Exponential

/-!
# Descending-record renewal equation

The first strict descent splits descending records into the initial record and the records of the
restarted walk. The strong-Markov factorization then gives a renewal equation, whose solution for
an exponential descending ladder height is affine.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The event that time `j` is a strict descending record above the barrier `-x`. -/
private def criticalAuxRecord (j : ℕ) (x : ℝ) : Set (ℕ → ℝ) :=
  {ξ | -x ≤ walkPositions 0 ξ j ∧ ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i}

/-- The original descending-record renewal sum, including its time-zero term. -/
private def criticalAuxLadderRenewal (ν : ProbabilityMeasure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) (criticalAuxRecord j x)

/-- A restarted record, packaged using the original record time after entrance at `n + 1`. -/
private def criticalAuxRestartRecord (n m : ℕ) (x : ℝ) : Set (ℕ → ℝ) :=
  criticalAuxEntrance 0 n ∩ criticalAuxRecord (n + 1 + m) x

/-- The section, at undershoot `y`, of the restarted-record event. -/
private def criticalAuxRecordSection (m : ℕ) (x : ℝ) : Set (ℝ × (ℕ → ℝ)) :=
  {p | p.2 ∈ criticalAuxRecord m (x - p.1)}

/-- Descending-record events are measurable. -/
private theorem measurableSet_criticalAuxRecord (j : ℕ) (x : ℝ) :
    MeasurableSet (criticalAuxRecord j x) := by
  have hm : MeasurableSet (⋂ (i : ℕ), ⋂ (_ : i < j),
      {ξ : ℕ → ℝ | walkPositions 0 ξ j < walkPositions 0 ξ i}) :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_walkPositions 0 j) (measurable_walkPositions 0 i)
  refine MeasurableSet.inter
    (measurableSet_le measurable_const (measurable_walkPositions 0 j)) ?_
  have heq : {ξ : ℕ → ℝ | ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i} =
      ⋂ (i : ℕ), ⋂ (_ : i < j),
        {ξ : ℕ → ℝ | walkPositions 0 ξ j < walkPositions 0 ξ i} := by
    ext ξ
    simp
  change MeasurableSet ({ξ : ℕ → ℝ |
    ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i} : Set (ℕ → ℝ))
  rw [heq]
  exact hm

/-- Restarted records are measurable. -/
private theorem measurableSet_criticalAuxRestartRecord (n m : ℕ) (x : ℝ) :
    MeasurableSet (criticalAuxRestartRecord n m x) :=
  (measurableSet_criticalAuxEntrance 0 n).inter
    (measurableSet_criticalAuxRecord (n + 1 + m) x)

/-- Record sections in the undershoot and future increments are measurable. -/
private theorem measurableSet_criticalAuxRecordSection (m : ℕ) (x : ℝ) :
    MeasurableSet (criticalAuxRecordSection m x) := by
  have hbar : MeasurableSet {p : ℝ × (ℕ → ℝ) |
      p.1 - x ≤ walkPositions 0 p.2 m} :=
    measurableSet_le (measurable_fst.sub measurable_const)
      (measurable_walkPositions 0 m |>.comp measurable_snd)
  have hrec : MeasurableSet {p : ℝ × (ℕ → ℝ) |
      ∀ i < m, walkPositions 0 p.2 m < walkPositions 0 p.2 i} := by
    have hm : MeasurableSet (⋂ (i : ℕ), ⋂ (_ : i < m),
        {p : ℝ × (ℕ → ℝ) | walkPositions 0 p.2 m < walkPositions 0 p.2 i}) :=
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_lt ((measurable_walkPositions 0 m).comp measurable_snd)
          ((measurable_walkPositions 0 i).comp measurable_snd)
    convert hm using 1
    ext p
    simp
  have heq : criticalAuxRecordSection m x =
      {p : ℝ × (ℕ → ℝ) | p.1 - x ≤ walkPositions 0 p.2 m} ∩
        {p : ℝ × (ℕ → ℝ) |
          ∀ i < m, walkPositions 0 p.2 m < walkPositions 0 p.2 i} := by
    ext p
    simp only [criticalAuxRecordSection, criticalAuxRecord, Set.mem_ofPred_eq,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨hbarrier, hrecord⟩
      exact ⟨by linarith, hrecord⟩
    · rintro ⟨hbarrier, hrecord⟩
      exact ⟨by linarith, hrecord⟩
  rw [heq]
  exact hbar.inter hrec

private theorem walkPositions_shift_sub (k m : ℕ) (ξ : ℕ → ℝ) :
    walkPositions 0 (BGW.Probability.RealWalk.shift k ξ) m =
      walkPositions 0 ξ (k + m) - walkPositions 0 ξ k := by
  simp only [walkPositions, zero_add]
  rw [← BGW.Probability.RealWalk.blockSum_eq_partialSum_shift,
    BGW.Probability.RealWalk.partialSum_add]
  ring

private theorem restart_record_iff (n m : ℕ) (x : ℝ) (ξ : ℕ → ℝ)
    (hE : ξ ∈ criticalAuxEntrance 0 n) :
    BGW.Probability.RealWalk.shift (n + 1) ξ ∈ criticalAuxRecord m
        (x - -walkPositions 0 ξ (n + 1)) ↔
      ξ ∈ criticalAuxRecord (n + 1 + m) x := by
  have hprior : ∀ k ≤ n, 0 ≤ walkPositions 0 ξ k :=
    ((mem_criticalAuxEntrance_iff 0 n ξ).mp hE).1
  have hneg : walkPositions 0 ξ (n + 1) < 0 :=
    ((mem_criticalAuxEntrance_iff 0 n ξ).mp hE).2
  change -(x - -walkPositions 0 ξ (n + 1)) ≤
      walkPositions 0 (BGW.Probability.RealWalk.shift (n + 1) ξ) m ∧
      (∀ i < m, walkPositions 0 (BGW.Probability.RealWalk.shift (n + 1) ξ) m <
        walkPositions 0 (BGW.Probability.RealWalk.shift (n + 1) ξ) i) ↔ _
  simp_rw [walkPositions_shift_sub]
  change _ ↔ -x ≤ walkPositions 0 ξ (n + 1 + m) ∧
    ∀ i < n + 1 + m, walkPositions 0 ξ (n + 1 + m) < walkPositions 0 ξ i
  constructor
  · rintro ⟨hbar, hrec⟩
    refine ⟨by linarith, ?_⟩
    intro r hr
    by_cases hrk : r < n + 1
    · have hrnonneg := hprior r (by omega)
      by_cases hm : m = 0
      · subst m
        simp only [Nat.add_zero]
        exact lt_of_lt_of_le hneg hrnonneg
      · have hmpos : 0 < m := Nat.zero_lt_of_ne_zero hm
        have hr0 := hrec 0 hmpos
        simp only [Nat.add_zero, sub_self] at hr0
        linarith
    · have hr' := hrec (r - (n + 1)) (by omega)
      have hri : n + 1 + (r - (n + 1)) = r := by omega
      rw [hri] at hr'
      linarith
  · rintro ⟨hbar, hrec⟩
    refine ⟨by linarith, ?_⟩
    intro i hi
    have hr := hrec (n + 1 + i) (by omega)
    linarith

/-- The mass of a restarted record is the entrance weight times its exponential mixture. -/
private theorem measure_restartRecord (ν : ProbabilityMeasure ℝ) (c a : ℝ)
    (hc : 0 ≤ c) (ha : 0 < a)
    (hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)))) (n m : ℕ) (x : ℝ) :
    (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) (criticalAuxRestartRecord n m x) =
      criticalAuxMass ν c a 0 n *
        ∫⁻ y, (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ))
          (criticalAuxRecord m (x - y)) ∂expMeasure a := by
  let P : Measure (ℕ → ℝ) := BGW.Probability.RealWalk.iidLaw ν
  let E : Set (ℕ → ℝ) := criticalAuxEntrance 0 n
  let F : (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun ξ =>
    (-walkPositions 0 ξ (n + 1), BGW.Probability.RealWalk.shift (n + 1) ξ)
  let C : Set (ℝ × (ℕ → ℝ)) := criticalAuxRecordSection m x
  let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have hE : MeasurableSet E := measurableSet_criticalAuxEntrance 0 n
  have hF : Measurable F :=
    (measurable_walkPositions 0 (n + 1)).neg.prodMk
      (BGW.Probability.RealWalk.measurable_shift (n + 1))
  have hC : MeasurableSet C := measurableSet_criticalAuxRecordSection m x
  have hpre : F ⁻¹' C ∩ E = criticalAuxRestartRecord n m x := by
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hout, hξE⟩
      refine ⟨hξE, ?_⟩
      apply (restart_record_iff n m x ξ hξE).mp
      exact hout
    · rintro ⟨hξE, hrec⟩
      refine ⟨?_, hξE⟩
      have hr := (restart_record_iff n m x ξ hξE).mpr hrec
      exact hr
  change P (criticalAuxRestartRecord n m x) = _
  calc
    _ = (P.restrict E) (F ⁻¹' C) := by
      rw [Measure.restrict_apply (hF hC), hpre]
    _ = ((P.restrict E).map F) C := (Measure.map_apply hF hC).symm
    _ = (criticalAuxMass ν c a 0 n • (expMeasure a).prod P) C := by
      rw [map_restrict_entrance_shift ν c a 0 hc ha hν]
    _ = criticalAuxMass ν c a 0 n * ((expMeasure a).prod P) C := by
      rw [Measure.smul_apply, smul_eq_mul]
    _ = _ := by
      rw [Measure.prod_apply hC]
      congr 1

private theorem tsum_record_indicator
    (ν : ProbabilityMeasure ℝ) (x : ℝ) (w : ℕ → ℝ≥0∞)
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions 0 ξ) ≠ ⊤) :
    ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      (∑' j, Set.indicator (criticalAuxRecord j x) (fun _ => w j) ξ) =
        Set.indicator (criticalAuxRecord 0 x) (fun _ => w 0) ξ +
          ∑' p : ℕ × ℕ,
            Set.indicator (criticalAuxRestartRecord p.1 p.2 x)
              (fun _ => w (p.1 + 1 + p.2)) ξ := by
  filter_upwards [hfin] with ξ hξ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ξ ∈ criticalAuxEntrance 0 n := by
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hξ
    have hm0 : m ≠ 0 := by
      intro hm0
      subst m
      have heq : firstNegative (walkPositions 0 ξ) = ((0 : ℕ) : ℕ∞) := by
        simpa using hm.symm
      have hle := (MeasureTheory.hittingAfter_le_iff
        (u := fun k (_ : Unit) => walkPositions 0 ξ k)
        (s := Set.Iio (0 : ℝ)) (n := 0) (i := 0) (ω := ())).mp heq.le
      obtain ⟨j, ⟨_, hj0⟩, hj⟩ := hle
      have hjzero : j = 0 := by omega
      subst j
      change walkPositions 0 ξ 0 < 0 at hj
      simp only [walkPositions_zero] at hj
      exact (lt_irrefl 0 hj)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    exact ⟨n, (mem_criticalAuxEntrance_iff_firstNegative 0 n ξ).mpr hm.symm⟩
  have hother (k : ℕ) (hk : k ≠ n) (m : ℕ) :
      Set.indicator (criticalAuxRestartRecord k m x) (fun _ => w (k + 1 + m)) ξ = 0 := by
    have hnot : ξ ∉ criticalAuxEntrance 0 k := by
      intro hkE
      apply hk
      have hn' := (mem_criticalAuxEntrance_iff_firstNegative 0 n ξ).mp hn
      have hkE' := (mem_criticalAuxEntrance_iff_firstNegative 0 k ξ).mp hkE
      rw [hn'] at hkE'
      have heq : n + 1 = k + 1 := by exact_mod_cast hkE'
      omega
    simp [criticalAuxRestartRecord, hnot]
  have hbefore (j : ℕ) (hj : j ∈ Finset.range (n + 1)) (hj0 : j ≠ 0) :
      Set.indicator (criticalAuxRecord j x) (fun _ => w j) ξ = 0 := by
    have hnot : ξ ∉ criticalAuxRecord j x := by
      intro hrec
      have hlt := hrec.2 0 (Nat.one_le_iff_ne_zero.mpr hj0)
      have hprior := ((mem_criticalAuxEntrance_iff 0 n ξ).mp hn).1 j
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      simp only [walkPositions_zero] at hlt
      linarith
    simp [hnot]
  have htail (m : ℕ) :
      Set.indicator (criticalAuxRecord (m + (n + 1)) x)
        (fun _ => w (m + (n + 1))) ξ =
        Set.indicator (criticalAuxRestartRecord n m x) (fun _ => w (n + 1 + m)) ξ := by
    have heq : m + (n + 1) = n + 1 + m := by omega
    rw [heq]
    by_cases hrec : ξ ∈ criticalAuxRecord (n + 1 + m) x
    · simp [criticalAuxRestartRecord, hn, hrec]
    · simp [criticalAuxRestartRecord, hrec]
  calc
    _ = (∑ j ∈ Finset.range (n + 1),
        Set.indicator (criticalAuxRecord j x) (fun _ => w j) ξ) +
        ∑' m, Set.indicator (criticalAuxRecord (m + (n + 1)) x)
          (fun _ => w (m + (n + 1))) ξ :=
      (ENNReal.summable.sum_add_tsum_nat_add').symm
    _ = Set.indicator (criticalAuxRecord 0 x) (fun _ => w 0) ξ +
        ∑' m, Set.indicator (criticalAuxRestartRecord n m x) (fun _ => w (n + 1 + m)) ξ := by
      congr 1
      · apply Finset.sum_eq_single 0
        · exact hbefore
        · simp
      · exact tsum_congr htail
    _ = _ := by
      congr 1
      rw [ENNReal.tsum_prod']
      symm
      apply tsum_eq_single n
      intro k hk
      exact ENNReal.tsum_eq_zero.mpr (hother k hk)

private def weightedRecords
    (ν : ProbabilityMeasure ℝ) (w : ℕ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∑' j, w j * (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) (criticalAuxRecord j x)

private theorem weightedRecords_eq
    (ν : ProbabilityMeasure ℝ) (c a x : ℝ) (w : ℕ → ℝ≥0∞)
    (hc : 0 ≤ c) (ha : 0 < a)
    (hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)))) (hx : 0 ≤ x)
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions 0 ξ) ≠ ⊤) :
    weightedRecords ν w x = w 0 + ∑' n, criticalAuxMass ν c a 0 n *
      (∫⁻ y, weightedRecords ν (fun m => w (n + 1 + m)) (x - y) ∂expMeasure a) := by
  let P : Measure (ℕ → ℝ) := BGW.Probability.RealWalk.iidLaw ν
  let I (s : Set (ℕ → ℝ)) (r : ℝ≥0∞) := s.indicator (fun _ => r)
  have hzero : P (criticalAuxRecord 0 x) = 1 := by
    have hset : criticalAuxRecord 0 x = Set.univ := by
      ext ξ
      simp [criticalAuxRecord, hx]
    rw [hset, measure_univ]
  have hsection (m : ℕ) (z : ℝ) : Measurable (fun y => P (criticalAuxRecord m (z - y))) :=
    measurable_measure_prodMk_left (measurableSet_criticalAuxRecordSection m z)
  have hrecord (j : ℕ) : AEMeasurable (I (criticalAuxRecord j x) (w j)) P :=
    (measurable_const.indicator (measurableSet_criticalAuxRecord j x)).aemeasurable
  have hrestart (p : ℕ × ℕ) : AEMeasurable
      (I (criticalAuxRestartRecord p.1 p.2 x) (w (p.1 + 1 + p.2))) P :=
    (measurable_const.indicator (measurableSet_criticalAuxRestartRecord p.1 p.2 x)).aemeasurable
  calc
    weightedRecords ν w x = ∑' j, ∫⁻ ξ, I (criticalAuxRecord j x) (w j) ξ ∂P := by
      apply tsum_congr
      intro j
      exact (lintegral_indicator_const (measurableSet_criticalAuxRecord j x) _).symm
    _ = ∫⁻ ξ, ∑' j, I (criticalAuxRecord j x) (w j) ξ ∂P :=
      (lintegral_tsum hrecord).symm
    _ = ∫⁻ ξ, I (criticalAuxRecord 0 x) (w 0) ξ + ∑' p : ℕ × ℕ,
        I (criticalAuxRestartRecord p.1 p.2 x) (w (p.1 + 1 + p.2)) ξ ∂P :=
      lintegral_congr_ae (tsum_record_indicator ν x w hfin)
    _ = w 0 + ∑' p : ℕ × ℕ, w (p.1 + 1 + p.2) *
        P (criticalAuxRestartRecord p.1 p.2 x) := by
      rw [lintegral_add_left (measurable_const.indicator (measurableSet_criticalAuxRecord 0 x)),
        lintegral_indicator_const (measurableSet_criticalAuxRecord 0 x), hzero, mul_one,
        lintegral_tsum hrestart]
      congr 1
      apply tsum_congr
      intro p
      exact lintegral_indicator_const (measurableSet_criticalAuxRestartRecord p.1 p.2 x) _
    _ = w 0 + ∑' n, ∑' m, criticalAuxMass ν c a 0 n *
        (∫⁻ y, w (n + 1 + m) * P (criticalAuxRecord m (x - y)) ∂expMeasure a) := by
      rw [ENNReal.tsum_prod']
      congr 1
      apply tsum_congr
      intro n
      apply tsum_congr
      intro m
      rw [measure_restartRecord ν c a hc ha hν n m x, lintegral_const_mul _ (hsection m x)]
      change w (n + 1 + m) * _ = _
      ac_rfl
    _ = _ := by
      congr 1
      apply tsum_congr
      intro n
      simp only [ENNReal.tsum_mul_left, weightedRecords]
      rw [lintegral_tsum]
      exact fun m => (measurable_const.mul (hsection m x)).aemeasurable

private theorem weightedRecords_one (ν : ProbabilityMeasure ℝ) (x : ℝ) :
    weightedRecords ν (fun _ => 1) x = criticalAuxLadderRenewal ν x := by
  simp only [weightedRecords, one_mul, criticalAuxLadderRenewal]

/-- The descending-record sum satisfies the exponential ladder-height renewal equation. -/
private theorem criticalAuxLadderRenewal_eq (ν : ProbabilityMeasure ℝ) (c a x : ℝ)
    (hc : 0 ≤ c) (ha : 0 < a)
    (hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)))) (hx : 0 ≤ x)
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions 0 ξ) ≠ ⊤) :
    criticalAuxLadderRenewal ν x = 1 +
      ∫⁻ y, criticalAuxLadderRenewal ν (x - y) ∂expMeasure a := by
  have h := weightedRecords_eq ν c a x (fun _ => 1) hc ha hν hx hfin
  simp only [weightedRecords_one] at h
  rw [ENNReal.tsum_mul_right, tsum_criticalAuxMass ν c a 0 hc ha hν (le_refl 0) hfin,
    one_mul] at h
  exact h

private theorem weightedRecords_of_neg (ν : ProbabilityMeasure ℝ) (w : ℕ → ℝ≥0∞)
    {x : ℝ} (hx : x < 0) : weightedRecords ν w x = 0 := by
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  have h : criticalAuxRecord j x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ξ hξ
    have hbar := hξ.1
    rcases j with _ | j
    · rw [walkPositions_zero] at hbar
      linarith
    · have hrec := hξ.2 0 (Nat.zero_lt_succ j)
      rw [walkPositions_zero] at hrec
      linarith
  rw [h, measure_empty, mul_zero]

private theorem lintegral_exp_restrict_Icc {a x : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞}
    (hf : ∀ y, x < y → f y = 0) :
    (∫⁻ y in Set.Icc 0 x, f y ∂expMeasure a) = ∫⁻ y, f y ∂expMeasure a := by
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr_ae
  filter_upwards [BGW.Probability.expMeasure_ae_nonneg ha] with y hy
  by_cases hyx : y ≤ x
  · exact Set.indicator_of_mem (show y ∈ Set.Icc 0 x from ⟨hy, hyx⟩) _
  · rw [Set.indicator_of_notMem (fun h : y ∈ Set.Icc 0 x => hyx h.2),
      hf y (lt_of_not_ge hyx)]

private def affineRenewal (a x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal (1 + a * x) else 0

private theorem affineRenewal_eq {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    affineRenewal a x = 1 + ∫⁻ y, affineRenewal a (x - y) ∂expMeasure a := by
  have hne (y : ℝ) (hy : x < y) : affineRenewal a (x - y) = 0 := by
    simp [affineRenewal, not_le_of_gt (sub_neg.mpr hy)]
  rw [← lintegral_exp_restrict_Icc ha hne]
  have hlin : (∫⁻ y in Set.Icc 0 x, affineRenewal a (x - y) ∂expMeasure a) =
      ∫⁻ y in Set.Icc 0 x, ENNReal.ofReal (1 + a * (x - y)) ∂expMeasure a := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro y hy
    simp [affineRenewal, sub_nonneg.mpr hy.2]
  rw [hlin]
  change affineRenewal a x = 1 + ∫⁻ y in Set.Icc 0 x,
    ENNReal.ofReal (1 + a * (x - y)) ∂volume.withDensity (exponentialPDF a)
  have hpdf : Measurable (exponentialPDF a) :=
    (measurable_exponentialPDFReal a).ennreal_ofReal
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hpdf
    (by fun_prop) measurableSet_Icc]
  let g (y : ℝ) := a * Real.exp (-(a * y)) * (1 + a * (x - y))
  have hg : Continuous g := by fun_prop
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun y => ENNReal.ofReal (g y))]
  · rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc)
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy =>
          mul_nonneg (mul_nonneg ha.le (Real.exp_pos _).le)
            (by have := mul_nonneg ha.le (sub_nonneg.mpr hy.2); linarith)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
    have hd (y : ℝ) : HasDerivAt
        (fun t => (a * (t - x)) * Real.exp (-(a * t))) (g y) y := by
      have h₁ := ((hasDerivAt_id y).sub_const x).const_mul a
      have h₂ := (((hasDerivAt_id y).const_mul a).neg).exp
      have h := h₁.mul h₂
      change HasDerivAt (fun t => a * (t - x) * Real.exp (-(a * t)))
        ((a * 1) * Real.exp (-(a * y)) +
          a * (y - x) * (Real.exp (-(a * y)) * -(a * 1))) y at h
      convert h using 1
      dsimp [g]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (hg.intervalIntegrable _ _)]
    have hval : a * (x - x) * Real.exp (-(a * x)) -
        a * (0 - x) * Real.exp (-(a * 0)) = a * x := by simp
    rw [hval, affineRenewal, ite_eq_left hx]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg ha.le hx)]
  · intro y hy
    rw [Pi.mul_apply, exponentialPDF_of_nonneg hy.1, ← ENNReal.ofReal_mul
      (mul_nonneg ha.le (Real.exp_pos _).le)]

private def beforeTime (N j : ℕ) : ℝ≥0∞ :=
  if j < N then 1 else 0

private theorem weightedRecords_beforeTime (ν : ProbabilityMeasure ℝ) (N : ℕ) (x : ℝ) :
    weightedRecords ν (beforeTime N) x =
      ∑ j ∈ Finset.range N,
        (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) (criticalAuxRecord j x) := by
  unfold weightedRecords
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [beforeTime, Finset.mem_range.mp hj]
  · intro j hj
    simp [beforeTime, show ¬ j < N from fun h => hj (Finset.mem_range.mpr h)]

-- Truncating at a calendar time lets the restart shrink the horizon by at least one.
private theorem ladderRenewal_le_affine (ν : ProbabilityMeasure ℝ) (c a : ℝ)
    (hc : 0 ≤ c) (ha : 0 < a)
    (hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))))
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions 0 ξ) ≠ ⊤) (x : ℝ) :
    criticalAuxLadderRenewal ν x ≤ affineRenewal a x := by
  have hmass := tsum_criticalAuxMass ν c a 0 hc ha hν (le_refl 0) hfin
  have hbound (N : ℕ) (z : ℝ) :
      weightedRecords ν (beforeTime N) z ≤ affineRenewal a z := by
    induction N generalizing z with
    | zero => simp [weightedRecords_beforeTime]
    | succ N ih =>
      by_cases hz : 0 ≤ z
      · rw [weightedRecords_eq ν c a z _ hc ha hν hz hfin, affineRenewal_eq ha hz]
        simp only [beforeTime, Nat.zero_lt_succ, ite_true]
        apply add_le_add_right
        calc
          _ ≤ ∑' n, criticalAuxMass ν c a 0 n *
              (∫⁻ y, affineRenewal a (z - y) ∂expMeasure a) := by
            apply ENNReal.tsum_le_tsum
            intro n
            apply mul_le_mul_right
            apply lintegral_mono
            intro y
            refine le_trans (ENNReal.tsum_le_tsum fun m => ?_) (ih (z - y))
            apply mul_le_mul_left
            by_cases hm : n + 1 + m < N + 1
            · simp [beforeTime, hm, show m < N by omega]
            · simp [beforeTime, hm]
          _ = _ := by rw [ENNReal.tsum_mul_right, hmass, one_mul]
      · rw [weightedRecords_of_neg _ _ (lt_of_not_ge hz)]
        exact zero_le
  unfold criticalAuxLadderRenewal
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N => by simpa only [weightedRecords_beforeTime] using hbound N x

private theorem affine_le_ladderRenewal (ν : ProbabilityMeasure ℝ) (c a : ℝ)
    (hc : 0 ≤ c) (ha : 0 < a)
    (hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))))
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions 0 ξ) ≠ ⊤) {x : ℝ} (hx : 0 ≤ x) :
    affineRenewal a x ≤ criticalAuxLadderRenewal ν x := by
  let q := expMeasure a (Set.Iic x)
  let R := criticalAuxLadderRenewal ν
  let F := affineRenewal a
  let _ := isProbabilityMeasure_expMeasure ha
  have hq : q < 1 := by
    dsimp [q]
    rw [← ofReal_cdf, cdf_expMeasure_eq ha, ite_eq_left hx, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith [Real.exp_pos (-(a * x))])
  have hR (z : ℝ) (hz : 0 ≤ z) :
      R z = 1 + ∫⁻ y in Set.Icc 0 z, R (z - y) ∂expMeasure a := by
    have hneg (y : ℝ) (hy : z < y) : R (z - y) = 0 := by
      dsimp [R]
      rw [← weightedRecords_one, weightedRecords_of_neg _ _ (sub_neg.mpr hy)]
    rw [lintegral_exp_restrict_Icc ha hneg]
    exact criticalAuxLadderRenewal_eq ν c a z hc ha hν hz hfin
  have hF (z : ℝ) (hz : 0 ≤ z) :
      F z = 1 + ∫⁻ y in Set.Icc 0 z, F (z - y) ∂expMeasure a := by
    have hneg (y : ℝ) (hy : z < y) : F (z - y) = 0 := by
      simp [F, affineRenewal, not_le_of_gt (sub_neg.mpr hy)]
    rw [lintegral_exp_restrict_Icc ha hneg]
    exact affineRenewal_eq ha hz
  -- The kernel on barriers up to `x` has mass at most `q`, which is strictly below one.
  have hiter (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (hzx : z ≤ x) : F z ≤ R z + F x * q ^ n := by
    induction n generalizing z with
    | zero =>
      rw [pow_zero, mul_one]
      refine le_trans ?_ (le_add_self)
      simp only [F, affineRenewal, ite_eq_left hz, ite_eq_left hx]
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    | succ n ih =>
      let E := F x * q ^ n
      calc
        F z = 1 + ∫⁻ y in Set.Icc 0 z, F (z - y) ∂expMeasure a := hF z hz
        _ ≤ 1 + ∫⁻ y in Set.Icc 0 z, R (z - y) + E ∂expMeasure a := by
          apply add_le_add_right
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := expMeasure a) (measurableSet_Icc (a := 0)
            (b := z))] with y hy
          exact ih (z - y) (sub_nonneg.mpr hy.2) (by linarith [hy.1])
        _ = R z + E * expMeasure a (Set.Icc 0 z) := by
          rw [hR z hz, lintegral_add_right _ measurable_const, lintegral_const,
            Measure.restrict_apply_univ, add_assoc]
        _ ≤ R z + F x * q ^ (n + 1) := by
          rw [pow_succ, ← mul_assoc]
          exact add_le_add_right (mul_le_mul_right (measure_mono fun y hy =>
            hy.2.trans hzx) E) _
  have hFfin : F x ≠ ⊤ := by simp [F, affineRenewal, hx]
  have ht := (ENNReal.continuous_const_mul hFfin).continuousAt.tendsto.comp
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  have hlim : Filter.Tendsto (fun n : ℕ => R x + F x * q ^ n) Filter.atTop (𝓝 (R x)) := by
    simpa only [mul_zero, add_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := R x)).add ht
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun n => hiter n x hx le_rfl)


/-- The descending-record renewal sum for a double-exponential step law is affine above zero. -/
public theorem ladderRenewal_eq_affine (ν : ProbabilityMeasure ℝ) (c a x : ℝ)
    (hc : 0 ≤ c) (ha : 0 < a)
    (hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)))) (hx : 0 ≤ x)
    (hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions 0 ξ) ≠ ⊤) :
    (∑' j : ℕ, (Measure.infinitePi fun _ : ℕ => (ν : Measure ℝ))
      {ξ | -x ≤ walkPositions 0 ξ j ∧
        ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i}) =
      ENNReal.ofReal (1 + a * x) := by
  change criticalAuxLadderRenewal ν x = _
  simpa only [affineRenewal, ite_eq_left hx] using
    le_antisymm (ladderRenewal_le_affine ν c a hc ha hν hfin x)
      (affine_le_ladderRenewal ν c a hc ha hν hfin hx)


end BGW.BranchingRandomWalk
