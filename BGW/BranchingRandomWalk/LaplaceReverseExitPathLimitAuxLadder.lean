/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.LaplaceReverseExitPathLimitAuxBase
import all BGW.BranchingRandomWalk.LaplaceReverseExitPathLimitAuxLastMinimum
import all BGW.BranchingRandomWalk.LaplaceReverseExitPathLimitAuxSign
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-! # Regeneration at strict ascending ladder epochs -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

variable {rate : ℝ} [IsProbabilityMeasure (laplaceLaw rate)]

private def criticalLadderEpoch (r : ℕ) (ξ : ℕ → ℝ) : ℕ :=
  strictAscendingLadderEpoch (walkPositions 0 ξ) r

private theorem measurable_criticalLadderEpoch (r : ℕ) : Measurable (criticalLadderEpoch r) :=
  (measurable_strictAscendingLadderEpoch r).comp (Measurable.of_eval (measurable_walkPositions 0))

private def criticalLadderTail (r : ℕ) (ξ : ℕ → ℝ) : ℕ → ℝ :=
  BGW.Probability.RealWalk.shift (criticalLadderEpoch r ξ) ξ

private theorem measurable_criticalLadderTail (r : ℕ) : Measurable (criticalLadderTail r) := by
  have hm : Measurable (fun p : ℕ × (ℕ → ℝ) => BGW.Probability.RealWalk.shift p.1 p.2) :=
    measurable_from_prod_countable_right fun k => BGW.Probability.RealWalk.measurable_shift k
  exact hm.comp ((measurable_criticalLadderEpoch r).prodMk measurable_id)

/-- A ladder epoch and its height are prefix-determined at the epoch. -/
private theorem ae_prefix_ladderHeight (r k : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    ∃ A : Set (Fin k → ℝ), MeasurableSet A ∧
      {ξ | criticalLadderEpoch r ξ = k ∧ criticalAscendingHeight r ξ ∈ B} =ᵐ[
        (laplacePathLaw rate)] BGW.Probability.RealWalk.prefixVec k ⁻¹' A := by
  obtain ⟨A, hA, hcell⟩ := ae_prefix_ladderEpoch (rate := rate) r k
  let C := (fun v => walkPositions 0 (extendPrefix k v) k) ⁻¹' B
  refine ⟨A ∩ C, hA.inter
    ((measurable_walkPositions 0 k).comp (measurable_extendPrefix k) hB), ?_⟩
  filter_upwards [hcell] with ξ hξ
  have hpre := (prefixVec_extendPrefix k (BGW.Probability.RealWalk.prefixVec k ξ)).symm
  have hpos := walkPositions_eq_of_prefix hpre k le_rfl
  have hc : criticalLadderEpoch r ξ = k ↔ BGW.Probability.RealWalk.prefixVec k ξ ∈ A := by
    exact Iff.of_eq hξ
  change (criticalLadderEpoch r ξ = k ∧ criticalAscendingHeight r ξ ∈ B) =
    (BGW.Probability.RealWalk.prefixVec k ξ ∈ A ∧
      walkPositions 0 (extendPrefix k (BGW.Probability.RealWalk.prefixVec k ξ)) k ∈ B)
  apply propext
  constructor
  · rintro ⟨hk, hBξ⟩
    refine ⟨hc.mp hk, ?_⟩
    rwa [← hpos, ← hk]
  · rintro ⟨hAξ, hBξ⟩
    have hk := hc.mpr hAξ
    refine ⟨hk, ?_⟩
    rwa [← hpos, ← hk] at hBξ

/-- The height at a ladder epoch is independent of the fresh iid increments. -/
private theorem criticalLadderRestart_jointLaw (r : ℕ) :
    (laplacePathLaw rate).map
        (fun ξ => (criticalAscendingHeight r ξ, criticalLadderTail r ξ)) =
      ((laplacePathLaw rate).map (criticalAscendingHeight r)).prod (laplacePathLaw rate) := by
  let ν : ProbabilityMeasure ℝ := ⟨(laplaceLaw rate), inferInstance⟩
  have hm := (measurable_criticalAscendingHeight r).prodMk (measurable_criticalLadderTail r)
  apply Measure.ext_prod
  intro B C hB hC
  rw [Measure.map_apply hm (hB.prod hC), Measure.prod_prod,
    Measure.map_apply (measurable_criticalAscendingHeight r) hB]
  let E (k : ℕ) : Set (ℕ → ℝ) :=
    {ξ | criticalLadderEpoch r ξ = k ∧ criticalAscendingHeight r ξ ∈ B}
  have hE (k : ℕ) : MeasurableSet (E k) :=
    (measurable_criticalLadderEpoch r (measurableSet_singleton k)).inter
      (measurable_criticalAscendingHeight r hB)
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ξ hi hj => hij (hi.1.symm.trans hj.1)
  have hunion : ⋃ k, E k = (criticalAscendingHeight r) ⁻¹' B := by
    ext ξ
    simp only [Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.2
    · exact fun h => ⟨criticalLadderEpoch r ξ, rfl, h⟩
  have hpre : (fun ξ => (criticalAscendingHeight r ξ, criticalLadderTail r ξ)) ⁻¹'
      (B ×ˢ C) = ⋃ k, E k ∩ BGW.Probability.RealWalk.shift k ⁻¹' C := by
    ext ξ
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    constructor
    · exact fun h => ⟨criticalLadderEpoch r ξ, ⟨rfl, h.1⟩, h.2⟩
    · rintro ⟨k, hk, hCξ⟩
      exact ⟨hk.2, by simpa only [criticalLadderTail, hk.1] using hCξ⟩
  rw [hpre, ← hunion, measure_iUnion hd hE]
  exact measure_finiteTimeRestart ν E hC hE (fun k => ae_prefix_ladderHeight r k hB) hd

private theorem criticalLadderTail_law (r : ℕ) :
    (laplacePathLaw rate).map (criticalLadderTail r) = (laplacePathLaw rate) := by
  have h := congrArg (Measure.map Prod.snd) (criticalLadderRestart_jointLaw (rate := rate) r)
  rw [Measure.map_map measurable_snd
    ((measurable_criticalAscendingHeight r).prodMk (measurable_criticalLadderTail r)),
    Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

private theorem criticalLadderTail_unbounded {r : ℕ} {ξ : ℕ → ℝ}
    (hξ : ∀ j, ∃ k, walkPositions 0 ξ j < walkPositions 0 ξ k) :
    ∀ j, ∃ k, walkPositions 0 (criticalLadderTail r ξ) j <
      walkPositions 0 (criticalLadderTail r ξ) k := by
  intro j
  let n := criticalLadderEpoch r ξ
  obtain ⟨k, hk⟩ : ∃ k, n ≤ k ∧ walkPositions 0 ξ (n + j) < walkPositions 0 ξ k := by
    rcases le_or_gt (walkPositions 0 ξ n) (walkPositions 0 ξ (n + j)) with hj | hj
    · obtain ⟨k, hk⟩ := hξ (n + j)
      refine ⟨k, le_of_not_gt fun hkn => ?_, hk⟩
      exact (not_lt_of_ge hj) (hk.trans (strictAscendingLadderEpoch_record hξ r k hkn))
    · obtain ⟨k, hk⟩ := hξ n
      refine ⟨k, le_of_not_gt fun hkn => ?_, hj.trans hk⟩
      exact (not_lt_of_ge (strictAscendingLadderEpoch_record hξ r k hkn).le) hk
  refine ⟨k - n, ?_⟩
  change walkPositions 0 (BGW.Probability.RealWalk.shift n ξ) j <
    walkPositions 0 (BGW.Probability.RealWalk.shift n ξ) (k - n)
  rw [criticalRestart_walkPositions, criticalRestart_walkPositions, Nat.add_sub_of_le hk.1,
    sub_lt_sub_iff_right]
  exact hk.2

/-- Advancing a fixed number of ladder epochs commutes with restart. -/
private theorem criticalLadderEpoch_add {ξ : ℕ → ℝ}
    (hξ : ∀ j, ∃ k, walkPositions 0 ξ j < walkPositions 0 ξ k) (r q : ℕ) :
    criticalLadderEpoch (r + q) ξ =
      criticalLadderEpoch r ξ + criticalLadderEpoch q (criticalLadderTail r ξ) := by
  let n := criticalLadderEpoch r ξ
  have htail := criticalLadderTail_unbounded (r := r) hξ
  induction q with
  | zero => simp [criticalLadderEpoch, strictAscendingLadderEpoch]
  | succ q ih =>
    let j := criticalLadderEpoch q (criticalLadderTail r ξ)
    let k := criticalLadderEpoch (r + (q + 1)) ξ
    have hnk : n ≤ k := (strictAscendingLadderEpoch_strictMono hξ).monotone (by omega)
    have hnext : walkPositions 0 ξ (n + j) < walkPositions 0 ξ k := by
      change walkPositions 0 ξ (criticalLadderEpoch r ξ +
        criticalLadderEpoch q (criticalLadderTail r ξ)) <
        walkPositions 0 ξ (nextStrictAscendingRecord (walkPositions 0 ξ)
          (criticalLadderEpoch (r + q) ξ))
      rw [← ih]
      exact nextStrictAscendingRecord_mem _ (hξ _)
    change k = n + nextStrictAscendingRecord (walkPositions 0 (criticalLadderTail r ξ)) j
    apply le_antisymm
    · have hstep := nextStrictAscendingRecord_mem j (htail j)
      change walkPositions 0 (BGW.Probability.RealWalk.shift n ξ) j <
        walkPositions 0 (BGW.Probability.RealWalk.shift n ξ)
          (nextStrictAscendingRecord (walkPositions 0 (criticalLadderTail r ξ)) j) at hstep
      rw [criticalRestart_walkPositions, criticalRestart_walkPositions, sub_lt_sub_iff_right,
        ← ih] at hstep
      exact nextStrictAscendingRecord_le hstep
    · have ht : walkPositions 0 (criticalLadderTail r ξ) j <
          walkPositions 0 (criticalLadderTail r ξ) (k - n) := by
        change walkPositions 0 (BGW.Probability.RealWalk.shift n ξ) j <
          walkPositions 0 (BGW.Probability.RealWalk.shift n ξ) (k - n)
        rwa [criticalRestart_walkPositions, criticalRestart_walkPositions,
          Nat.add_sub_of_le hnk, sub_lt_sub_iff_right]
      exact (Nat.add_le_add_left (nextStrictAscendingRecord_le ht) n).trans_eq
        (Nat.add_sub_of_le hnk)

/-- The next height increment is the corresponding height of the translated fresh walk. -/
private theorem criticalAscendingHeight_add {ξ : ℕ → ℝ}
    (hξ : ∀ j, ∃ k, walkPositions 0 ξ j < walkPositions 0 ξ k) (r q : ℕ) :
    criticalAscendingHeight (r + q) ξ =
      criticalAscendingHeight r ξ + criticalAscendingHeight q (criticalLadderTail r ξ) := by
  change walkPositions 0 ξ (criticalLadderEpoch (r + q) ξ) = _
  rw [criticalLadderEpoch_add hξ r q]
  change _ = walkPositions 0 ξ (criticalLadderEpoch r ξ) +
    walkPositions 0 (BGW.Probability.RealWalk.shift (criticalLadderEpoch r ξ) ξ)
      (criticalLadderEpoch q (criticalLadderTail r ξ))
  rw [criticalRestart_walkPositions]
  ring

private theorem criticalAscendingHeight_ae_nonneg (r : ℕ) :
    ∀ᵐ ξ ∂(laplacePathLaw rate), 0 ≤ criticalAscendingHeight r ξ := by
  filter_upwards [ae_laplace_unbounded_records (rate := rate)] with ξ hξ
  cases r with
  | zero => simp [criticalAscendingHeight, strictAscendingLadderEpoch]
  | succ r =>
    have ht := (strictAscendingLadderEpoch_strictMono hξ).lt_iff_lt.mpr (Nat.zero_lt_succ r)
    simpa only [walkPositions_zero, criticalAscendingHeight] using
      (strictAscendingLadderEpoch_record hξ (r + 1) 0 ht).le

private theorem criticalAscendingHeight_one_ae :
    criticalAscendingHeight 1 =ᵐ[(laplacePathLaw rate)] p3_H := by
  filter_upwards [ae_laplace_unbounded_records (rate := rate)] with ξ hξ
  have hgt := nextStrictAscendingRecord_mem 0 (hξ 0)
  have hh := hittingAfter_eq_ladder_succ (S := walkPositions 0 ξ) (r := 0) (t := 0)
    (by simp [strictAscendingLadderEpoch])
    (by simpa only [strictAscendingLadderEpoch, walkPositions_zero] using hgt)
  let T : ℕ∞ := hittingAfter (fun j (_ : Unit) => walkPositions 0 ξ j) (Set.Ioi 0) 0 ()
  change criticalAscendingHeight 1 ξ =
    (if T = (⊤ : ℕ∞) then 0 else walkPositions 0 ξ T.toNat - 0)
  change T = _ at hh
  rw [hh, ite_eq_right (ENat.natCast_ne_top _), sub_zero, ENat.toNat_natCast]
  rfl

/-- Each strict ladder increment has the first ladder height's exponential law. -/
private theorem criticalAscendingHeight_increment_law (r : ℕ) :
    (laplacePathLaw rate).map
        (fun ξ => criticalAscendingHeight (r + 1) ξ - criticalAscendingHeight r ξ) =
      expMeasure rate := by
  calc
    _ = (laplacePathLaw rate).map (criticalAscendingHeight 1 ∘ criticalLadderTail r) := by
      apply Measure.map_congr
      filter_upwards [ae_laplace_unbounded_records (rate := rate)] with ξ hξ
      change _ = criticalAscendingHeight 1 (criticalLadderTail r ξ)
      rw [criticalAscendingHeight_add hξ r 1, add_sub_cancel_left]
    _ = (laplacePathLaw rate).map (criticalAscendingHeight 1) := by
      rw [← Measure.map_map (measurable_criticalAscendingHeight 1)
        (measurable_criticalLadderTail r), criticalLadderTail_law (rate := rate)]
    _ = _ := (Measure.map_congr (criticalAscendingHeight_one_ae (rate := rate))).trans
      (criticalFirstAscendingHeight_law (rate := rate))

private theorem integrable_criticalAscendingHeight (r : ℕ) :
    Integrable (criticalAscendingHeight r) (laplacePathLaw rate) := by
  have hone := (laplaceReverseExit_integrable_pathStrictAboveOvershoot (ratePos rate)
    (laplaceLaw_map_neg rate) (laplaceLaw_map_undershoot (ratePos rate))).congr
    (criticalAscendingHeight_one_ae (rate := rate)).symm
  induction r with
  | zero =>
    apply (integrable_const (μ := (laplacePathLaw rate)) (0 : ℝ)).congr
    exact ae_of_all _ fun ξ => by simp [criticalAscendingHeight, strictAscendingLadderEpoch]
  | succ r ih =>
    have htail : Integrable (criticalAscendingHeight 1 ∘ criticalLadderTail r)
        (laplacePathLaw rate) := by
      apply (integrable_map_measure (measurable_criticalAscendingHeight 1).aestronglyMeasurable
        (measurable_criticalLadderTail r).aemeasurable).mp
      rwa [criticalLadderTail_law]
    apply (ih.add htail).congr
    filter_upwards [ae_laplace_unbounded_records (rate := rate)] with ξ hξ
    exact (criticalAscendingHeight_add hξ r 1).symm

private theorem integrableOn_criticalAscendingHeight_tail (r : ℕ) :
    IntegrableOn (fun s : ℝ => (laplacePathLaw rate).real {ξ | s < criticalAscendingHeight r ξ})
      (Set.Ioi 0) := by
  let B (s : ℝ) := (laplacePathLaw rate) {ξ | s < criticalAscendingHeight r ξ}
  have hB : Antitone B := fun _ _ hst => measure_mono fun _ h => hst.trans_lt h
  refine ⟨hB.measurable.ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  change (∫⁻ s in Set.Ioi 0, ENNReal.ofReal ‖(B s).toReal‖) < ⊤
  have hef (s : ℝ) : ENNReal.ofReal ‖(B s).toReal‖ = B s := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal (measure_ne_top (laplacePathLaw rate) _)
  simp_rw [hef]
  change (∫⁻ s in Set.Ioi 0,
    (laplacePathLaw rate) {ξ | s < criticalAscendingHeight r ξ}) < ⊤
  rw [← lintegral_eq_lintegral_meas_lt (laplacePathLaw rate) (criticalAscendingHeight_ae_nonneg r)
    (measurable_criticalAscendingHeight r).aemeasurable]
  exact (integrable_criticalAscendingHeight (rate := rate) r).lintegral_lt_top

private theorem integrableOn_criticalAscendingResidual {r K : ℕ}
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    IntegrableOn (criticalAscendingResidual rate r K F) (Set.Ioi 0) :=
  integrableOn_ahzResidual_of_tail_bound
    (measurable_criticalAscendingResidual (rate := rate) hF).aestronglyMeasurable
    (fun s _ => abs_criticalAscendingResidual_le (rate := rate) hF hC s)
    (integrableOn_criticalAscendingHeight_tail (rate := rate) (r + 1))

/-- The early-ladder contribution is bounded by the tail of a fixed ladder height. -/
private theorem abs_criticalEarlyCrossing_le {r K : ℕ}
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C)
    (t : ℝ) :
    |∫ ξ in strictAboveHistoryEvent t 0 K ∩ {ξ | t < criticalAscendingHeight r ξ},
      F (strictAboveReverseExit t 0 K ξ) ∂(laplacePathLaw rate)| ≤
      C * (laplacePathLaw rate).real {ξ | t < criticalAscendingHeight r ξ} := by
  let E : Set (ℕ → ℝ) := {ξ | t < criticalAscendingHeight r ξ}
  let A := strictAboveHistoryEvent t 0 K ∩ E
  let f := fun ξ => F (strictAboveReverseExit t 0 K ξ)
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_criticalAscendingHeight r)
  have hA : MeasurableSet A := (measurableSet_strictAboveHistoryEvent t 0 K).inter hE
  have hf : Measurable f := hF.comp (measurable_strictAboveReverseExit t 0 K)
  have hC0 := (abs_nonneg (F (0, fun _ => 0))).trans (hC _)
  change |∫ ξ in A, f ξ ∂(laplacePathLaw rate)| ≤
    C * (laplacePathLaw rate).real E
  rw [← integral_indicator hA]
  apply abs_integral_le_const_mul_real hC0 hE (hf.indicator hA).aestronglyMeasurable
  intro ξ
  by_cases ha : ξ ∈ A
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha.2, mul_one]
    exact hC _
  · rw [Set.indicator_of_notMem ha, abs_zero]
    by_cases he : ξ ∈ E <;> simp [he, hC0]

/-- Early crossings make a vanishing contribution to the ordinary reverse expectation. -/
private theorem tendsto_criticalEarlyCrossing {r K : ℕ}
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    Tendsto (fun t : ℝ =>
      ∫ ξ in strictAboveHistoryEvent t 0 K ∩ {ξ | t < criticalAscendingHeight r ξ},
        F (strictAboveReverseExit t 0 K ξ) ∂(laplacePathLaw rate)) atTop (𝓝 0) :=
  tendsto_ahzResidual_of_tail_bound (fun t _ => abs_criticalEarlyCrossing_le (rate := rate) hF hC t)
    (tendsto_criticalAscendingHeight_tail (rate := rate) r)
private theorem criticalAscendingHeight_strictMono {ξ : ℕ → ℝ}
    (hξ : ∀ j, ∃ k, walkPositions 0 ξ j < walkPositions 0 ξ k) :
    StrictMono (fun r => criticalAscendingHeight r ξ) := by
  intro i j hij
  exact strictAscendingLadderEpoch_record hξ j _
    (strictAscendingLadderEpoch_strictMono hξ hij)

private theorem exists_criticalAscendingCrossing {t : ℝ} (ht : 0 ≤ t) {ξ : ℕ → ℝ}
    (hξ : ∀ j, ∃ k, walkPositions 0 ξ j < walkPositions 0 ξ k)
    (hunbounded : ∃ k, t < walkPositions 0 ξ k) :
    ∃ n, criticalAscendingHeight n ξ ≤ t ∧ t < criticalAscendingHeight (n + 1) ξ := by
  let k := Nat.find hunbounded
  have hk := Nat.find_spec hunbounded
  have hrecord : IsStrictAscendingRecord (walkPositions 0 ξ) k := by
    intro i hi
    exact (not_lt.mp (Nat.find_min hunbounded hi)).trans_lt hk
  obtain ⟨n, hn⟩ := strictAscendingLadderEpoch_surjective_on_records hξ hrecord
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hk0 : k = 0 := hn.symm
    rw [show Nat.find hunbounded = 0 from hk0, walkPositions_zero] at hk
    exact ht.not_gt hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨n, ?_, ?_⟩
  · exact not_lt.mp (Nat.find_min hunbounded
      ((strictAscendingLadderEpoch_strictMono hξ (Nat.lt_succ_self n)).trans_le hn.le))
  · simpa only [criticalAscendingHeight, hn] using hk

private theorem criticalAscendingWindow_restart {ξ : ℕ → ℝ}
    (hξ : ∀ j, ∃ k, walkPositions 0 ξ j < walkPositions 0 ξ k)
    (q m K : ℕ) (hK : K ≤ m) :
    criticalAscendingWindow (q + m) K ξ =
      criticalAscendingWindow m K (criticalLadderTail q ξ) := by
  let η := criticalLadderTail q ξ
  have hmono := strictAscendingLadderEpoch_strictMono (criticalLadderTail_unbounded hξ (r := q))
  funext j
  have hj : j.val + 1 ≤ criticalLadderEpoch m η :=
    (Nat.succ_le_of_lt j.isLt).trans (hK.trans ((hmono.le_apply : m ≤ _)))
  have hidx : criticalLadderEpoch q ξ + criticalLadderEpoch m η - (j.val + 1) =
      criticalLadderEpoch q ξ + (criticalLadderEpoch m η - (j.val + 1)) := by omega
  change walkPositions 0 ξ (criticalLadderEpoch (q + m) ξ) -
      walkPositions 0 ξ (criticalLadderEpoch (q + m) ξ - (j.val + 1)) =
    walkPositions 0 η (criticalLadderEpoch m η) -
      walkPositions 0 η (criticalLadderEpoch m η - (j.val + 1))
  rw [criticalLadderEpoch_add hξ, hidx]
  change _ = walkPositions 0 (BGW.Probability.RealWalk.shift (criticalLadderEpoch q ξ) ξ) _ -
    walkPositions 0 (BGW.Probability.RealWalk.shift (criticalLadderEpoch q ξ) ξ) _
  rw [criticalRestart_walkPositions, criticalRestart_walkPositions]
  ring

private theorem criticalLadderRenewalMeasure_eq_sum :
    criticalLadderRenewalMeasure rate =
      Measure.sum (fun r : ℕ => (laplacePathLaw rate).map (criticalAscendingHeight r)) := by
  ext A hA
  rw [criticalLadderRenewalMeasure_apply hA, Measure.sum_apply _ hA]
  let E (r k : ℕ) := {ξ | criticalLadderEpoch r ξ = k ∧ walkPositions 0 ξ k ∈ A}
  have hE (r k : ℕ) : MeasurableSet (E r k) :=
    (measurable_criticalLadderEpoch r (measurableSet_singleton k)).inter
      (measurable_walkPositions 0 k hA)
  have hrows (k : ℕ) : (⋃ r, E r k) =ᵐ[(laplacePathLaw rate)]
      criticalAscendingRecordTime k ∩ (fun ξ => walkPositions 0 ξ k) ⁻¹' A := by
    filter_upwards [ae_laplace_unbounded_records (rate := rate)] with ξ hξ
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    apply propext
    constructor
    · rintro ⟨r, hr, hmem⟩
      exact ⟨hr ▸ strictAscendingLadderEpoch_record hξ r, hmem⟩
    · rintro ⟨hk, hmem⟩
      obtain ⟨r, hr⟩ := strictAscendingLadderEpoch_surjective_on_records hξ hk
      exact ⟨r, hr, hmem⟩
  have hcols (r : ℕ) : (⋃ k, E r k) = criticalAscendingHeight r ⁻¹' A := by
    ext ξ
    simp only [Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨k, hk, ha⟩
      change walkPositions 0 ξ (criticalLadderEpoch r ξ) ∈ A
      rwa [hk]
    · intro ha
      exact ⟨criticalLadderEpoch r ξ, rfl, ha⟩
  calc
    _ = ∑' k : ℕ, ∑' r : ℕ, (laplacePathLaw rate) (E r k) := by
      apply tsum_congr
      intro k
      rw [← measure_congr (hrows k)]
      apply measure_iUnion₀ _ (fun r => (hE r k).nullMeasurableSet)
      intro i j hij
      change (laplacePathLaw rate) (E i k ∩ E j k) = 0
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ae_laplace_unbounded_records (rate := rate)] with ξ hξ
      rintro ⟨⟨hi, _⟩, ⟨hj, _⟩⟩
      exact hij ((strictAscendingLadderEpoch_strictMono hξ).injective (hi.trans hj.symm))
    _ = ∑' r : ℕ, ∑' k : ℕ, (laplacePathLaw rate) (E r k) := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro r
      rw [Measure.map_apply (measurable_criticalAscendingHeight r) hA, ← hcols r]
      symm
      apply measure_iUnion _ (hE r)
      intro i j hij
      exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.1.symm.trans hj.1)

private def criticalCrossingCell (n : ℕ) (t : ℝ) : Set (ℕ → ℝ) :=
  {ξ | criticalAscendingHeight n ξ ≤ t ∧ t < criticalAscendingHeight (n + 1) ξ}

private theorem measurableSet_criticalCrossingCell (n : ℕ) (t : ℝ) :
    MeasurableSet (criticalCrossingCell n t) :=
  (measurableSet_le (measurable_criticalAscendingHeight n) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_criticalAscendingHeight (n + 1)))

private theorem ae_criticalLateCrossing (r K : ℕ) (hK : K ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    (strictAboveHistoryEvent t 0 K \ {ξ | t < criticalAscendingHeight r ξ}) =ᵐ[
      (laplacePathLaw rate)] ⋃ q, criticalCrossingCell (q + r) t := by
  filter_upwards [ae_laplace_unbounded_records (rate := rate),
    ae_firstStrictAbove_ne_top_laplace_ordinary (ratePos rate) (x := 0) le_rfl t] with ξ hξ hτ
  rw [firstStrictAbove_eq_hittingAfter] at hτ
  change hittingAfter (fun j (_ : Unit) => walkPositions 0 ξ j) (Set.Ioi t) 0 () ≠
    (⊤ : WithTop ℕ) at hτ
  simp only [ne_eq, hittingAfter_eq_top_iff, not_forall, not_not] at hτ
  obtain ⟨k, _, hk⟩ := hτ
  obtain ⟨n, hlo, hhi⟩ := exists_criticalAscendingCrossing ht hξ ⟨k, hk⟩
  have hmono := criticalAscendingHeight_strictMono hξ
  have hepoch := strictAscendingLadderEpoch_strictMono hξ
  change (ξ ∈ strictAboveHistoryEvent t 0 K \ {ξ | t < criticalAscendingHeight r ξ}) =
    (ξ ∈ ⋃ q, criticalCrossingCell (q + r) t)
  rw [strictAboveHistoryEvent_zero_eq, Set.mem_sdiff, Set.mem_iUnion]
  apply propext
  constructor
  · rintro ⟨_, hr⟩
    have hrn : r ≤ n := le_of_not_gt fun h =>
      hr (hhi.trans_le (hmono.monotone (Nat.succ_le_of_lt h)))
    refine ⟨n - r, ?_⟩
    rw [Nat.sub_add_cancel hrn]
    exact ⟨hlo, hhi⟩
  · rintro ⟨q, hqlo, hqhi⟩
    have hτq := (firstStrictAbove_eq_hittingAfter t (walkPositions 0 ξ)).trans
      (hittingAfter_eq_ladder_succ hqlo hqhi)
    have hk : K < criticalLadderEpoch (q + r + 1) ξ := by
      have hle : q + r + 1 ≤ criticalLadderEpoch (q + r + 1) ξ := hepoch.le_apply
      omega
    refine ⟨?_, not_lt.mpr ((hmono.monotone (Nat.le_add_left r q)).trans hqlo)⟩
    change (K : ℕ∞) < firstStrictAbove t (walkPositions 0 ξ)
    rw [hτq]
    exact_mod_cast hk

private theorem criticalLateCrossing_integral_cell {q r K : ℕ} (hK : K ≤ r)
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C)
    (t : ℝ) :
    (∫ ξ in criticalCrossingCell (q + r) t, F (strictAboveReverseExit t 0 K ξ)
      ∂(laplacePathLaw rate)) =
    ∫ y in Set.Icc 0 t, criticalAscendingResidual rate r K F (t - y)
      ∂((laplacePathLaw rate).map (criticalAscendingHeight q)) := by
  let B := Set.Icc (0 : ℝ) t
  let E : Set (ℝ × (ℕ → ℝ)) :=
    {p | criticalAscendingHeight r p.2 ≤ t - p.1 ∧
      t - p.1 < criticalAscendingHeight (r + 1) p.2}
  let Z (p : ℝ × (ℕ → ℝ)) :=
    F (criticalAscendingHeight (r + 1) p.2 - (t - p.1),
      criticalAscendingWindow (r + 1) K p.2)
  let G : ℝ × (ℕ → ℝ) → ℝ := (Prod.fst ⁻¹' B ∩ E).indicator Z
  let J (ξ : ℕ → ℝ) := (criticalAscendingHeight q ξ, criticalLadderTail q ξ)
  have hB : MeasurableSet B := measurableSet_Icc
  have hmH (i : ℕ) : Measurable (fun p : ℝ × (ℕ → ℝ) => criticalAscendingHeight i p.2) :=
    (measurable_criticalAscendingHeight i).comp measurable_snd
  have hs : Measurable (fun p : ℝ × (ℕ → ℝ) => t - p.1) :=
    measurable_const.sub measurable_fst
  have hE : MeasurableSet E :=
    (measurableSet_le (hmH r) hs).inter (measurableSet_lt hs (hmH (r + 1)))
  have hZ : Measurable Z := hF.comp (((hmH (r + 1)).sub hs).prodMk
    ((measurable_criticalAscendingWindow (r + 1) K).comp measurable_snd))
  have hG : Measurable G := hZ.indicator ((measurable_fst hB).inter hE)
  have hJ : Measurable J :=
    (measurable_criticalAscendingHeight q).prodMk (measurable_criticalLadderTail q)
  have hC0 := (abs_nonneg (F (0, fun _ => 0))).trans (hC _)
  have hint : Integrable G
      (((laplacePathLaw rate).map (criticalAscendingHeight q)).prod (laplacePathLaw rate)) :=
    Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ fun p => by
      by_cases hp : p ∈ Prod.fst ⁻¹' B ∩ E
      · simpa only [G, Set.indicator_of_mem hp, Real.norm_eq_abs] using hC _
      · simp [G, Set.indicator_of_notMem hp, hC0])
  rw [← integral_indicator (measurableSet_criticalCrossingCell _ _)]
  calc
    _ = ∫ ξ, G (J ξ) ∂(laplacePathLaw rate) := by
      apply integral_congr_ae
      filter_upwards [ae_laplace_unbounded_records (rate := rate),
        (criticalAscendingHeight_ae_nonneg (rate := rate)) q] with ξ hξ hq
      have hleft := criticalAscendingHeight_add hξ q r
      have hright := criticalAscendingHeight_add hξ q (r + 1)
      have hmem : ξ ∈ criticalCrossingCell (q + r) t ↔ J ξ ∈ Prod.fst ⁻¹' B ∩ E := by
        change (_ ≤ t ∧ t < criticalAscendingHeight (q + r + 1) ξ) ↔
          (0 ≤ criticalAscendingHeight q ξ ∧ criticalAscendingHeight q ξ ≤ t) ∧
          (criticalAscendingHeight r (criticalLadderTail q ξ) ≤
              t - criticalAscendingHeight q ξ ∧
            t - criticalAscendingHeight q ξ <
              criticalAscendingHeight (r + 1) (criticalLadderTail q ξ))
        rw [hleft, Nat.add_assoc, hright]
        constructor
        · rintro ⟨hl, hh⟩
          have hnr := (criticalAscendingHeight_strictMono
            (criticalLadderTail_unbounded (r := q) hξ)).monotone (Nat.zero_le r)
          have hz : criticalAscendingHeight 0 (criticalLadderTail q ξ) = 0 := by
            simp [criticalAscendingHeight, strictAscendingLadderEpoch]
          rw [hz] at hnr
          exact ⟨⟨hq, by linarith⟩, by linarith, by linarith⟩
        · rintro ⟨_, hl, hh⟩
          exact ⟨by linarith, by linarith⟩
      by_cases hcell : ξ ∈ criticalCrossingCell (q + r) t
      · dsimp only [G]
        rw [Set.indicator_of_mem hcell, Set.indicator_of_mem (hmem.mp hcell)]
        obtain ⟨hl, hh⟩ := hcell
        have hτ := (firstStrictAbove_eq_hittingAfter t (walkPositions 0 ξ)).trans
          (hittingAfter_eq_ladder_succ hl hh)
        have hepoch : q + r + 1 ≤ criticalLadderEpoch (q + r + 1) ξ :=
          (strictAscendingLadderEpoch_strictMono hξ).le_apply
        have htime : K ≤ criticalLadderEpoch (q + r + 1) ξ := by omega
        rw [strictAboveReverseExit_zero_eq_of_hit _ _ _ _ hτ htime]
        change F (criticalAscendingHeight (q + r + 1) ξ - t,
          criticalAscendingWindow (q + r + 1) K ξ) = Z (J ξ)
        rw [Nat.add_assoc, hright,
          criticalAscendingWindow_restart hξ q (r + 1) K (by omega)]
        unfold Z J
        congr 1
        congr 1
        ring
      · dsimp only [G]
        rw [Set.indicator_of_notMem hcell, Set.indicator_of_notMem (mt hmem.mpr hcell)]
    _ = ∫ p, G p ∂((laplacePathLaw rate).map (criticalAscendingHeight q)).prod
        (laplacePathLaw rate) := by
      rw [← integral_map hJ.aemeasurable hG.aestronglyMeasurable,
        (criticalLadderRestart_jointLaw (rate := rate))]
    _ = _ := by
      rw [integral_prod G hint, ← integral_indicator hB]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        change (∫ η, G (y, η) ∂(laplacePathLaw rate)) =
          ∫ η in criticalCrossingCell r (t - y), Z (y, η) ∂(laplacePathLaw rate)
        rw [← integral_indicator (measurableSet_criticalCrossingCell r (t - y))]
        congr 1
        funext η
        by_cases hη : η ∈ criticalCrossingCell r (t - y)
        · have hp : (y, η) ∈ Prod.fst ⁻¹' B ∩ E := ⟨hy, hη⟩
          dsimp only [G]
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hη]
        · have hp : (y, η) ∉ Prod.fst ⁻¹' B ∩ E := fun h => hη h.2
          dsimp only [G]
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hη]
      · rw [Set.indicator_of_notMem hy]
        apply integral_eq_zero_of_ae
        exact ae_of_all _ fun η => Set.indicator_of_notMem (fun h => hy h.1) Z

private theorem criticalAscendingResidual_convolution {r K : ℕ} (hK : K ≤ r)
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ in strictAboveHistoryEvent t 0 K, F (strictAboveReverseExit t 0 K ξ)
        ∂(laplacePathLaw rate) =
      criticalAscendingResidual rate r K F t + rate *
        (∫ s in Set.Ioc 0 t, criticalAscendingResidual rate r K F s) +
      ∫ ξ in strictAboveHistoryEvent t 0 K ∩ {ξ | t < criticalAscendingHeight r ξ},
        F (strictAboveReverseExit t 0 K ξ) ∂(laplacePathLaw rate) := by
  let A := strictAboveHistoryEvent t 0 K
  let B := {ξ | t < criticalAscendingHeight r ξ}
  let f := fun ξ => F (strictAboveReverseExit t 0 K ξ)
  let g := criticalAscendingResidual rate r K F
  let D (q : ℕ) := criticalCrossingCell (q + r) t
  have hA := measurableSet_strictAboveHistoryEvent t 0 K
  have hB := measurableSet_lt (f := fun _ : ℕ → ℝ => t) measurable_const
    (measurable_criticalAscendingHeight r)
  have hf : Integrable f (laplacePathLaw rate) :=
    Integrable.of_bound (hF.comp (measurable_strictAboveReverseExit t 0 K)).aestronglyMeasurable
      C (ae_of_all _ fun ξ => by simpa only [Real.norm_eq_abs] using hC _)
  have hfinite : criticalLadderRenewalMeasure rate (Set.Icc 0 t) < ⊤ := by
    rw [criticalLadderRenewalMeasure_Icc_zero, criticalAscendingRenewal_eq_affine ht]
    exact ENNReal.ofReal_lt_top
  have hgC (s : ℝ) : ‖g s‖ ≤ C := by
    rw [Real.norm_eq_abs]
    apply (abs_criticalAscendingResidual_le (rate := rate) hF hC s).trans
    have hC0 := (abs_nonneg (F (0, fun _ => 0))).trans (hC _)
    exact mul_le_of_le_one_right hC0
      (ENNReal.toReal_le_of_le_ofReal (by norm_num)
        (by simpa using (prob_le_one (μ := (laplacePathLaw rate))
          (s := {ξ | s < criticalAscendingHeight (r + 1) ξ}))))
  have hg (μ : Measure ℝ) : AEStronglyMeasurable (fun y => g (t - y)) μ :=
    ((measurable_criticalAscendingResidual (rate := rate) hF).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hbound (μ : Measure ℝ) :
      ∀ᵐ y ∂μ, ‖g (t - y)‖ ≤ C := ae_of_all _ fun y => hgC (t - y)
  have hi : IntegrableOn (fun y => g (t - y)) (Set.Icc 0 t) (criticalLadderRenewalMeasure rate) :=
    IntegrableOn.of_bound hfinite (hg _) C (hbound _)
  have hiv : IntegrableOn (fun y => g (t - y)) (Set.Icc 0 t) :=
    IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (hg _) C (hbound _)
  have hD : Pairwise (Function.onFun (AEDisjoint (laplacePathLaw rate)) D) := by
    intro i j hij
    change (laplacePathLaw rate) (D i ∩ D j) = 0
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_laplace_unbounded_records (rate := rate)] with ξ hξ
    rintro ⟨⟨hil, hih⟩, ⟨hjl, hjh⟩⟩
    have hmono := (criticalAscendingHeight_strictMono hξ).monotone
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact (not_lt_of_ge hjl) (hih.trans_le (hmono (by omega)))
    · exact (not_lt_of_ge hil) (hjh.trans_le (hmono (by omega)))
  have hsplit : (∫ ξ in A, f ξ ∂(laplacePathLaw rate)) =
      (∫ ξ in A \ B, f ξ ∂(laplacePathLaw rate)) +
        ∫ ξ in A ∩ B, f ξ ∂(laplacePathLaw rate) := by
    have hunion : A \ B ∪ A ∩ B = A := by
      ext ξ
      simp
    rw [← setIntegral_union (t := A ∩ B) _ (hA.inter hB) hf.integrableOn hf.integrableOn,
      hunion]
    exact Set.disjoint_left.mpr fun _ hs ht => hs.2 ht.2
  rw [hsplit, setIntegral_congr_set (ae_criticalLateCrossing r K hK ht),
    integral_iUnion_ae (fun q => (measurableSet_criticalCrossingCell (q + r) t).nullMeasurableSet)
      hD hf.integrableOn]
  apply congrArg (fun u : ℝ => u + ∫ ξ in A ∩ B, f ξ ∂(laplacePathLaw rate))
  change (∑' q, ∫ ξ in criticalCrossingCell (q + r) t,
      F (strictAboveReverseExit t 0 K ξ) ∂(laplacePathLaw rate)) =
    g t + rate * ∫ s in Set.Ioc 0 t, g s
  simp_rw [criticalLateCrossing_integral_cell hK hF hC]
  have hconv : criticalAscendingConvolution rate g t =
      ∑' q, ∫ y in Set.Icc 0 t, g (t - y)
        ∂((laplacePathLaw rate).map (criticalAscendingHeight q)) := by
    unfold criticalAscendingConvolution
    rw [criticalLadderRenewalMeasure_eq_sum, Measure.restrict_sum _ measurableSet_Icc]
    apply integral_sum_measure
    rw [← Measure.restrict_sum _ measurableSet_Icc, ← criticalLadderRenewalMeasure_eq_sum]
    exact hi
  rw [← hconv, criticalAscendingConvolution_eq ht hiv]

/-- The finite-barrier renewal identity, including the crossings before ladder index `r + 1`. -/
private theorem criticalOrdinary_corrected_finite_barrier {r K : ℕ} (hK : K ≤ r)
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    (((laplacePathLaw rate) (strictAboveHistoryEvent t 0 K)).toReal) *
        strictAboveReverseExitConditionalExpectation (laplacePathLaw rate) t 0 K F =
      criticalAscendingResidual rate r K F t + rate *
        (∫ s in Set.Ioc 0 t, criticalAscendingResidual rate r K F s) +
      ∫ ξ in strictAboveHistoryEvent t 0 K ∩ {ξ | t < criticalAscendingHeight r ξ},
        F (strictAboveReverseExit t 0 K ξ) ∂(laplacePathLaw rate) := by
  rw [← criticalAscendingResidual_convolution hK hF hC ht]
  let A := strictAboveHistoryEvent t 0 K
  have hf : IntegrableOn (fun ξ => F (strictAboveReverseExit t 0 K ξ))
      A (laplacePathLaw rate) :=
    (Integrable.of_bound
      (hF.comp (measurable_strictAboveReverseExit t 0 K)).aestronglyMeasurable
      C (ae_of_all _ fun ξ => by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hC _)).integrableOn
  by_cases hA : (laplacePathLaw rate) A = 0
  · have hdr : (laplacePathLaw rate).restrict A = 0 := Measure.restrict_eq_zero.mpr hA
    change ((laplacePathLaw rate) A).toReal * _ = ∫ ξ, _ ∂(laplacePathLaw rate).restrict A
    rw [hdr, hA, integral_zero_measure, ENNReal.toReal_zero, zero_mul]
  · rw [mul_comm]
    exact (integral_eq_strictAboveConditionalExpectation_mul
      (ENNReal.toReal_pos hA (measure_ne_top _ _)) (measure_ne_top _ _) hf).symm

private theorem laplace_integrable_walkPosition (n : ℕ) :
    Integrable (fun ξ => walkPositions 0 ξ n) (laplacePathLaw rate) := by
  have hstep : Integrable id (laplaceLaw rate) :=
    (memLp_id_laplaceLaw (ratePos rate) 1).integrable le_rfl
  have heval (i : ℕ) : Integrable (fun ξ : ℕ → ℝ => ξ i) (laplacePathLaw rate) := by
    apply (integrable_map_measure (g := id) (μ := (laplacePathLaw rate))
      measurable_id.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp
    rw [Measure.infinitePi_map_eval]
    exact hstep
  simp only [walkPositions, BGW.Probability.RealWalk.partialSum, zero_add]
  exact integrable_finsetSum _ fun i _ => heval i

omit [IsProbabilityMeasure (laplaceLaw rate)] in
private theorem criticalPositiveWeight_affine {x : ℝ} (hx : 0 ≤ x) :
    (laplacePositiveWalkWeight rate) x = 1 + rate * x := by
  exact laplacePositiveWalkWeight_eq hx

/-- The Doob weight cancels on a prefix whose endpoint is never crossed downwards. -/
private theorem criticalPositive_prefix_mass_with_floor {Q : Measure (ℕ → ℝ)}
    (hQ : IsPositiveWalkTransform (laplaceLaw rate) (laplacePositiveWalkWeight rate) Q 0) (n : ℕ)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    (hprefix : ∀ S T : ℕ → ℝ, (∀ j ≤ n, S j = T j) → (S ∈ A ↔ T ∈ A))
    (hpositive : A ⊆ p3_minimumSurvival n 0) :
    (Q.map (walkPositions 0)) (A ∩ {S | ∀ j, n ≤ j → S n ≤ S j}) =
      (laplacePathLaw rate) (walkPositions 0 ⁻¹' A) := by
  let M := Q.map (walkPositions 0)
  let P := (laplacePathLaw rate)
  let a : ℝ := rate
  let A₀ := walkPositions 0 ⁻¹' A
  let B (l : ℕ) := {S : ℕ → ℝ | ∀ k ≤ l, S n ≤ S (n + k)}
  let D (l : ℕ) := walkPositions 0 ⁻¹' p3_minimumSurvival l 0
  let sh := BGW.Probability.RealWalk.shift n
  let px := BGW.Probability.RealWalk.prefixVec n
  let ν : ProbabilityMeasure ℝ := ⟨(laplaceLaw rate), inferInstance⟩
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval (measurable_walkPositions 0)
  let _ : IsProbabilityMeasure Q := hQ.1
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hwalk.aemeasurable).2 hQ.1
  have hA₀ : MeasurableSet A₀ := hwalk hA
  have hB (l : ℕ) : MeasurableSet (B l) := by
    have heq : B l = ⋂ k : ℕ, ⋂ (_ : k ≤ l), {S | S n ≤ S (n + k)} := by
      ext S
      simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply n) (measurable_pi_apply (n + k))
  have hD (l : ℕ) : MeasurableSet (D l) := hwalk (p3_measurableSet_minimumSurvival l 0)
  have ha (x : ℝ) (hx : 0 ≤ x) : (laplacePositiveWalkWeight rate) x = 1 + a * x :=
    (criticalPositiveWeight_affine (rate := rate)) hx
  have hw₀ : (laplacePositiveWalkWeight rate) 0 = 1 := by simp [ha 0 le_rfl]
  let V : Set (Fin n → ℝ) := (fun v => walkPositions 0 (extendPrefix n v)) ⁻¹' A
  have hV : MeasurableSet V := (hwalk.comp (measurable_extendPrefix n)) hA
  have hpre : px ⁻¹' V = A₀ := by
    ext ξ
    exact (hprefix _ _ fun j hj =>
      walkPositions_eq_of_prefix (prefixVec_extendPrefix n (px ξ)) j hj)
  have hposition (ξ : ℕ → ℝ) :
      walkPositions 0 (extendPrefix n (px ξ)) n = walkPositions 0 ξ n :=
    walkPositions_eq_of_prefix (prefixVec_extendPrefix n (px ξ)) n le_rfl
  have hindep : IndepFun px sh P := BGW.Probability.RealWalk.indepFun_prefix_shift ν n
  have hshift : P.map sh = P := BGW.Probability.RealWalk.iidLaw_map_shift ν n
  have hfinite (l : ℕ) :
      M.real (A ∩ B l) = P.real A₀ +
        (∫ ξ in A₀, a * walkPositions 0 ξ n ∂P) * P.real (D l) := by
    have hagree (S T : ℕ → ℝ) (hST : ∀ j ≤ n + l, S j = T j) :
        S ∈ A ∩ B l ↔ T ∈ A ∩ B l := by
      have hA' := hprefix S T fun j hj => hST j (by omega)
      have hn := hST n (by omega)
      constructor <;> intro h <;> refine ⟨?_, ?_⟩
      · exact hA'.mp h.1
      · intro k hk
        rw [← hn, ← hST (n + k) (by omega)]
        exact h.2 k hk
      · exact hA'.mpr h.1
      · intro k hk
        rw [hn, hST (n + k) (by omega)]
        exact h.2 k hk
    have hset : walkPositions 0 ⁻¹' ((A ∩ B l) ∩ p3_minimumSurvival (n + l) 0) =
        A₀ ∩ sh ⁻¹' D l := by
      ext ξ
      have hn (hξ : ξ ∈ A₀) : 0 ≤ walkPositions 0 ξ n := by
        by_cases hn : n = 0
        · simp [hn, walkPositions_zero]
        · exact hpositive hξ n le_rfl (by omega)
      have hb : walkPositions 0 ξ ∈ B l ↔ sh ξ ∈ D l := by
        change (∀ k ≤ l, walkPositions 0 ξ n ≤ walkPositions 0 ξ (n + k)) ↔
          ∀ k ≤ l, 1 ≤ k → 0 ≤ walkPositions 0 (sh ξ) k
        simp only [sh, criticalRestart_walkPositions, sub_nonneg]
        exact ⟨fun h k hk _ => h k hk, fun h k hk => by
          by_cases hk0 : k = 0
          · simp [hk0]
          · exact h k hk (by omega)⟩
      constructor
      · intro h
        exact ⟨h.1.1, hb.mp h.1.2⟩
      · intro h
        have hB' := hb.mpr h.2
        refine ⟨⟨h.1, hB'⟩, ?_⟩
        intro j hj hj₀
        by_cases hjn : j ≤ n
        · exact hpositive h.1 j hjn hj₀
        · have hnj : n ≤ j := by omega
          have htail := hB' (j - n) (by omega)
          rw [Nat.add_sub_of_le hnj] at htail
          exact (hn h.1).trans htail
    have hs : Measurable sh := BGW.Probability.RealWalk.measurable_shift n
    have hp : Measurable px := BGW.Probability.RealWalk.measurable_prefixVec n
    let f : (Fin n → ℝ) → ℝ := V.indicator fun _ => 1
    let f' : (Fin n → ℝ) → ℝ :=
      V.indicator fun v => a * walkPositions 0 (extendPrefix n v) n
    let g : (ℕ → ℝ) → ℝ := (D l).indicator fun ξ => 1 + a * walkPositions 0 ξ l
    let g' : (ℕ → ℝ) → ℝ := (D l).indicator fun _ => 1
    have hmf : Measurable f := measurable_const.indicator hV
    have hmf' : Measurable f' := (measurable_const.mul
      ((measurable_walkPositions 0 n).comp (measurable_extendPrefix n))).indicator hV
    have hmg : Measurable g :=
      (measurable_const.add (measurable_const.mul (measurable_walkPositions 0 l))).indicator (hD l)
    have hmg' : Measurable g' := measurable_const.indicator (hD l)
    have hf : (fun ξ => f (px ξ)) = A₀.indicator (fun _ => 1) := by
      rw [← hpre]
      rfl
    have hf' : (fun ξ => f' (px ξ)) = A₀.indicator (fun ξ => a * walkPositions 0 ξ n) := by
      funext ξ
      have hm : px ξ ∈ V ↔ ξ ∈ A₀ := by rw [← hpre]; rfl
      by_cases hξ : ξ ∈ A₀
      · dsimp only [f']
        rw [Set.indicator_of_mem (hm.mpr hξ), Set.indicator_of_mem hξ, hposition]
      · dsimp only [f']
        rw [Set.indicator_of_notMem (mt hm.mp hξ), Set.indicator_of_notMem hξ]
    have hi : Integrable (fun ξ => f (px ξ) * g (sh ξ)) P := by
      have hg : Integrable g P :=
        ((integrable_const (1 : ℝ)).add
          ((laplace_integrable_walkPosition (rate := rate) l).const_mul a)).indicator (hD l)
      have hgs : Integrable (fun ξ => g (sh ξ)) P :=
        (integrable_map_measure hmg.aestronglyMeasurable hs.aemeasurable).mp (by rwa [hshift])
      simp_rw [congrFun hf]
      have heq : (fun ξ => A₀.indicator (fun _ => (1 : ℝ)) ξ * g (sh ξ)) =
          A₀.indicator (fun ξ => g (sh ξ)) := by
        funext ξ
        by_cases hξ : ξ ∈ A₀ <;> simp [hξ]
      rw [heq]
      exact hgs.indicator hA₀
    have hi' : Integrable (fun ξ => f' (px ξ) * g' (sh ξ)) P := by
      simp_rw [congrFun hf']
      have heq : (fun ξ => A₀.indicator (fun ξ => a * walkPositions 0 ξ n) ξ * g' (sh ξ)) =
          (A₀ ∩ sh ⁻¹' D l).indicator (fun ξ => a * walkPositions 0 ξ n) := by
        funext ξ
        by_cases hξ : ξ ∈ A₀ <;> by_cases hη : sh ξ ∈ D l <;> simp [g', hξ, hη]
      rw [heq]
      exact ((laplace_integrable_walkPosition (rate := rate) n).const_mul a).indicator
        (hA₀.inter (hs (hD l)))
    rw [p3_minimum_prefix_mass_of_agreement hQ hw₀ (n + l) (hA.inter (hB l)) hagree, hset,
      ← integral_indicator (hA₀.inter (hs (hD l)))]
    calc
      _ = ∫ ξ, f (px ξ) * g (sh ξ) + f' (px ξ) * g' (sh ξ) ∂P := by
        apply integral_congr_ae
        refine ae_of_all _ fun ξ => ?_
        have hrestart := criticalRestart_walkPositions n l ξ
        have hm : px ξ ∈ V ↔ ξ ∈ A₀ := by rw [← hpre]; rfl
        by_cases hξ : ξ ∈ A₀ <;> by_cases hη : sh ξ ∈ D l
        · have hzero : 0 ≤ walkPositions 0 ξ n := by
            by_cases hn : n = 0
            · simp [hn, walkPositions_zero]
            · exact hpositive hξ n le_rfl (by omega)
          have htail : 0 ≤ walkPositions 0 (sh ξ) l := by
            by_cases hl : l = 0
            · simp [hl, walkPositions_zero]
            · exact hη l le_rfl (by omega)
          have htotal : 0 ≤ walkPositions 0 ξ (n + l) := by
            change walkPositions 0 (sh ξ) l = _ at hrestart
            linarith
          have hmem : ξ ∈ A₀ ∩ sh ⁻¹' D l := ⟨hξ, hη⟩
          simp only [Set.indicator_of_mem hmem, ite_eq_left htotal, f, f', g, g', a,
            Set.indicator_of_mem (hm.mpr hξ), Set.indicator_of_mem hη, hposition]
          change walkPositions 0 (sh ξ) l = _ at hrestart
          rw [hrestart]
          ring
        · simp [f, f', g, g', hξ, hη]
        · simp [f, f', g, g', hξ, hη, mt hm.mp hξ]
        · simp [f, f', g, g', hξ, hη, mt hm.mp hξ]
      _ = _ := by
        rw [integral_add hi hi',
          hindep.integral_fun_comp_mul_comp hp.aemeasurable hs.aemeasurable
            hmf.aestronglyMeasurable hmg.aestronglyMeasurable,
          hindep.integral_fun_comp_mul_comp hp.aemeasurable hs.aemeasurable
            hmf'.aestronglyMeasurable hmg'.aestronglyMeasurable,
          hf, hf', integral_indicator hA₀, integral_indicator hA₀, setIntegral_const,
          smul_eq_mul, mul_one,
          ← integral_map hs.aemeasurable hmg.aestronglyMeasurable,
          ← integral_map hs.aemeasurable hmg'.aestronglyMeasurable, hshift]
        dsimp only [g, g']
        rw [integral_indicator (hD l), integral_indicator (hD l), setIntegral_const,
          smul_eq_mul, mul_one, p3_minimumSurvival_mass_zero hQ (@ha) l, mul_one]
  have hBanti : Antitone B := fun _ _ h _ hS k hk => hS k (hk.trans h)
  have heq : (⋂ l, A ∩ B l) = A ∩ {S | ∀ j, n ≤ j → S n ≤ S j} := by
    ext S
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨(h 0).1, fun j hj => ?_⟩
      exact (Nat.add_sub_of_le hj) ▸ (h (j - n)).2 (j - n) le_rfl
    · intro h l
      exact ⟨h.1, fun k _ => h.2 _ (by omega)⟩
  have hlim := tendsto_measure_iInter_atTop (μ := M)
    (s := fun l => A ∩ B l) (fun l => (hA.inter (hB l)).nullMeasurableSet)
    (fun _ _ h _ hS => ⟨hS.1, hBanti h hS.2⟩) ⟨0, measure_ne_top _ _⟩
  rw [heq] at hlim
  have hnegative : ∀ᵐ ξ ∂P, ∃ n, walkPositions 0 ξ n < 0 := by
    filter_upwards [laplace_firstNegative_ne_top (rate := rate)] with ξ hξ
    exact ⟨_, MeasureTheory.hittingAfter_mem_set_of_ne_top hξ⟩
  have htail := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (p3_tendsto_minimumSurvival_ordinary hnegative)
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top M _)).comp hlim
  have hlim'' : Tendsto (fun l => M.real (A ∩ B l)) atTop (𝓝 (P.real A₀)) := by
    simpa only [Measure.real, Function.comp_apply, ENNReal.toReal_zero, mul_zero, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul htail)).congr (fun l => (hfinite l).symm)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top M _) (measure_ne_top P _)).mp
    (tendsto_nhds_unique hlim' hlim'')

/-- The ordinary reverse expectations converge to the mass of the finite-ladder residual. -/
private theorem tendsto_criticalOrdinary_residual_integral {r K : ℕ} (hK : K ≤ r)
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) :
    Tendsto (fun t => strictAboveReverseExitConditionalExpectation (laplacePathLaw rate) t 0 K F)
      atTop (𝓝 (rate *
        ∫ s in Set.Ioi 0, criticalAscendingResidual rate r K F s)) := by
  let g := criticalAscendingResidual rate r K F
  let a : ℝ := rate
  have hsets : (⋃ t : ℝ, Set.Ioc (0 : ℝ) t) = Set.Ioi 0 := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun ⟨_, hs, _⟩ => hs, fun hs => ⟨s, hs, le_rfl⟩⟩
  have hint : Tendsto (fun t => ∫ s in Set.Ioc 0 t, g s) atTop
      (𝓝 (∫ s in Set.Ioi 0, g s)) := by
    rw [← hsets]
    apply tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc)
      (fun _ _ h => Set.Ioc_subset_Ioc_right h)
    rw [hsets]
    exact integrableOn_criticalAscendingResidual hF hC
  have hkernel : Tendsto g atTop (𝓝 0) := tendsto_criticalAscendingResidual hF hC
  have hearly := tendsto_criticalEarlyCrossing (rate := rate) (r := r) hF hC
  have hmass := tendsto_laplaceStrictAboveHistoryMass_ordinary (ratePos rate) (x := 0) le_rfl K
  have hsum := (hkernel.add (hint.const_mul a)).add hearly
  rw [zero_add, add_zero] at hsum
  have hprod : Tendsto (fun t => ((laplacePathLaw rate) (strictAboveHistoryEvent t 0 K)).toReal *
      strictAboveReverseExitConditionalExpectation (laplacePathLaw rate) t 0 K F)
      atTop (𝓝 (a * ∫ s in Set.Ioi 0, g s)) := by
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (criticalOrdinary_corrected_finite_barrier (rate := rate) hK hF hC ht).symm
  have hquot := hprod.div hmass one_ne_zero
  rw [div_one] at hquot
  apply hquot.congr'
  filter_upwards [eventually_laplaceStrictAboveHistoryMass_pos_ordinary (ratePos rate)
    (x := 0) le_rfl K] with t ht
  exact mul_div_cancel_left₀ _ (ne_of_gt ht)

private def criticalReversePrefixIndex (n j : ℕ) : ℕ :=
  if j < n then n - 1 - j else j

private theorem criticalReversePrefixIndex_involutive (n : ℕ) :
    Function.Involutive (criticalReversePrefixIndex n) := by
  intro j
  by_cases hj : j < n
  · have hj' : n - 1 - j < n := by omega
    simp only [criticalReversePrefixIndex, ite_eq_left hj, ite_eq_left hj']
    omega
  · simp only [criticalReversePrefixIndex, ite_eq_right hj]

private def criticalReversePrefix (n : ℕ) (ξ : ℕ → ℝ) : ℕ → ℝ :=
  fun j => ξ (criticalReversePrefixIndex n j)
private theorem measurable_criticalReversePrefix (n : ℕ) :
    Measurable (criticalReversePrefix n) :=
  Measurable.of_eval fun j => measurable_pi_apply (criticalReversePrefixIndex n j)
/-- Reversing a deterministic prefix preserves the ordinary iid increment law. -/
private theorem criticalReversePrefix_law (n : ℕ) :
    (laplacePathLaw rate).map (criticalReversePrefix n) = (laplacePathLaw rate) :=
  Measure.map_infinitePi_infinitePi_of_inj (criticalReversePrefixIndex_involutive n).injective
/-- The positions of the reversed prefix are the differences from its endpoint. -/
private theorem walkPositions_criticalReversePrefix (n : ℕ) (ξ : ℕ → ℝ) {j : ℕ}
    (hj : j ≤ n) :
    walkPositions 0 (criticalReversePrefix n ξ) j =
      walkPositions 0 ξ n - walkPositions 0 ξ (n - j) := by
  induction j with
  | zero => simp [walkPositions_zero]
  | succ j ih =>
    have hlt : j < n := by omega
    have hi : n - 1 - j = n - (j + 1) := by omega
    have hi' : n - (j + 1) + 1 = n - j := by omega
    have hstep := walkPositions_succ 0 ξ (n - (j + 1))
    rw [hi'] at hstep
    rw [walkPositions_succ, ih hlt.le]
    simp only [criticalReversePrefix, criticalReversePrefixIndex, ite_eq_left hlt, hi]
    linarith
/-- In a reversed ladder prefix, the last minimum has the value of the final height increment. -/
private theorem criticalReversePrefix_last_minimum {ξ : ℕ → ℝ}
    (hξ : ∀ j, ∃ k, walkPositions 0 ξ j < walkPositions 0 ξ k) (r : ℕ) :
    let n := criticalLadderEpoch (r + 1) ξ
    let k := n - criticalLadderEpoch r ξ
    let S := walkPositions 0 (criticalReversePrefix n ξ)
    1 ≤ k ∧ k ≤ n ∧
      S k = criticalAscendingHeight (r + 1) ξ - criticalAscendingHeight r ξ ∧
      (∀ i, 1 ≤ i → i ≤ n → S k ≤ S i) ∧ (∀ i, k < i → i ≤ n → S k < S i) := by
  let n := criticalLadderEpoch (r + 1) ξ
  let j := criticalLadderEpoch r ξ
  let k := n - j
  let S := walkPositions 0 (criticalReversePrefix n ξ)
  have hjn : j < n := strictAscendingLadderEpoch_strictMono hξ (Nat.lt_succ_self r)
  have hk : k ≤ n := Nat.sub_le _ _
  have hnk : n - k = j := Nat.sub_sub_self hjn.le
  have heq : S k = criticalAscendingHeight (r + 1) ξ - criticalAscendingHeight r ξ := by
    change walkPositions 0 (criticalReversePrefix n ξ) k =
      walkPositions 0 ξ n - walkPositions 0 ξ j
    rw [walkPositions_criticalReversePrefix n ξ hk, hnk]
  have hkpos : 1 ≤ k := by dsimp [k]; omega
  refine ⟨hkpos, hk, heq, ?_, ?_⟩
  · intro i hi hin
    have hle : walkPositions 0 ξ (n - i) ≤ walkPositions 0 ξ j := by
      apply le_of_not_gt
      intro hgt
      have hnext : n ≤ n - i := nextStrictAscendingRecord_le hgt
      omega
    change S k ≤ walkPositions 0 (criticalReversePrefix n ξ) i
    rw [heq, walkPositions_criticalReversePrefix n ξ hin]
    exact sub_le_sub_left hle _
  · intro i hi hin
    have ht : n - i < j := by omega
    have hlt := strictAscendingLadderEpoch_record hξ r (n - i) ht
    change S k < walkPositions 0 (criticalReversePrefix n ξ) i
    rw [heq, walkPositions_criticalReversePrefix n ξ hin]
    exact sub_lt_sub_left hlt _

end BGW.BranchingRandomWalk
