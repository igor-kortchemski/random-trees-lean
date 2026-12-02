/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialResidual

/-!
# Private probability helpers for competing clocks

This module sums strict-winner branches of an independent exponential race to identify the joint
law of the minimum and a measurable deterministic target map. The caller supplies the winner and
its strict-event specification, so no tie-breaking convention enters the auxiliary statement.
-/

@[expose] public section

noncomputable section

namespace BGW.Probability.CompetingClocksAux

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/--
The joint law of the minimum and a target depending on the winning label. The target function is
the pushforward of the normalized rate-weighted sum of atoms. The caller supplies measurability
of the joint map and the fact that `winner` selects the unique strict winner.
-/
private theorem independent_exponential_race_target_law {L C : Type*} [MeasurableSpace C]
    {A : Finset L} [Nonempty ↥A] (hA : A.Nonempty) (rate : ↥A → ℝ) (hr : ∀ j, 0 < rate j)
    (winner : (↥A → ℝ) → ↥A) (next : ↥A → C)
    (hw : ∀ w t, t ∈ clockWins w → winner t = w)
    (hF : Measurable (fun t : ↥A → ℝ => (earliestClock t, next (winner t)))) :
    (Measure.pi fun j => expMeasure (rate j)).map
        (fun t : ↥A → ℝ => (earliestClock t, next (winner t))) =
      let R := ∑ j, rate j
      (expMeasure R).prod ((ENNReal.ofReal R)⁻¹ •
        ∑ w, ENNReal.ofReal (rate w) • Measure.dirac (next w)) := by
  classical
  let _ : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  let _ : ∀ j, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  let R : ℝ := ∑ j, rate j
  have hR : 0 < R := Finset.sum_pos (fun j _ => hr j) Finset.univ_nonempty
  let _ : IsProbabilityMeasure (expMeasure R) := isProbabilityMeasure_expMeasure hR
  have hSd : Pairwise (fun i j : ↥A => Disjoint (clockWins i) (clockWins j)) :=
    fun _ _ h => clockWins_disjoint h
  have hre : (Measure.pi fun j => expMeasure (rate j)).restrict (⋃ w, clockWins w) =
      Measure.sum (fun w : ↥A => (Measure.pi fun j => expMeasure (rate j)).restrict
        (clockWins w)) := Measure.restrict_iUnion hSd measurableSet_clockWins
  have hfull : (Measure.pi fun j => expMeasure (rate j)).restrict (⋃ w, clockWins w) =
      Measure.pi fun j => expMeasure (rate j) := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [independent_exponential_has_winner rate hr] with t ht
    obtain ⟨w, hw⟩ := ht
    exact Set.mem_iUnion_of_mem w hw
  have hbranch : ∀ w : ↥A,
      (((Measure.pi fun j => expMeasure (rate j)).restrict (clockWins w)).map
        (fun t : ↥A → ℝ => (earliestClock t, next (winner t)))) =
        ENNReal.ofReal (rate w / R) •
          ((expMeasure R).prod (Measure.dirac (next w))) := by
    intro w
    let _ : ∀ j : {j : ↥A // j ≠ w}, IsProbabilityMeasure (expMeasure (rate j)) :=
      fun j => isProbabilityMeasure_expMeasure (hr j)
    let G : (↥A → ℝ) → ℝ × ({j : ↥A // j ≠ w} → ℝ) := fun t =>
      (earliestClock t, fun j : {j : ↥A // j ≠ w} => t j - earliestClock t)
    let Q : (ℝ × ({j : ↥A // j ≠ w} → ℝ)) → ℝ × C := fun z => (z.1, next w)
    have hG : Measurable G := measurable_earliestClock.prodMk <|
      Measurable.of_eval fun j => (measurable_pi_apply (j : ↥A)).sub
        (measurable_earliestClock (ι := ↥A))
    have hQ : Measurable Q := measurable_fst.prodMk measurable_const
    calc
      (((Measure.pi fun j => expMeasure (rate j)).restrict (clockWins w)).map
          (fun t : ↥A → ℝ => (earliestClock t, next (winner t)))) =
          ((((Measure.pi fun j => expMeasure (rate j)).restrict (clockWins w)).map G)).map Q := by
        rw [Measure.map_map hQ hG]
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (measurableSet_clockWins w)] with t ht
        change (earliestClock t, next (winner t)) = (earliestClock t, next w)
        rw [hw w t ht]
      _ = (ENNReal.ofReal (rate w / R) •
          ((expMeasure R).prod
            (Measure.pi fun j : {j : ↥A // j ≠ w} => expMeasure (rate j)))).map Q := by
        convert congrArg (Measure.map Q)
          (independent_exponential_winner_minimum_residual_law rate hr w) using 1
        congr
        funext j
        exact Subsingleton.elim _ _
      _ = ENNReal.ofReal (rate w / R) •
          (((expMeasure R).prod
            (Measure.pi fun j : {j : ↥A // j ≠ w} => expMeasure (rate j))).map Q) := by
        exact Measure.map_smul _ hQ.aemeasurable
      _ = ENNReal.ofReal (rate w / R) • ((expMeasure R).prod (Measure.dirac (next w))) := by
        congr 1
        change ((expMeasure R).prod
          (Measure.pi fun j : {j : ↥A // j ≠ w} => expMeasure (rate j))).map
            (Prod.map id (fun _ => next w)) = _
        rw [← Measure.map_prod_map, Measure.map_id, Measure.map_const, measure_univ, one_smul]
        all_goals fun_prop
  change (Measure.pi fun j => expMeasure (rate j)).map
    (fun t : ↥A → ℝ => (earliestClock t, next (winner t))) = _
  calc
    _ = (((Measure.pi fun j => expMeasure (rate j)).restrict (⋃ w, clockWins w)).map
        (fun t : ↥A → ℝ => (earliestClock t, next (winner t)))) := by rw [hfull]
    _ = (Measure.sum (fun w : ↥A => (Measure.pi fun j => expMeasure (rate j)).restrict
        (clockWins w))).map (fun t : ↥A → ℝ => (earliestClock t, next (winner t))) := by
      rw [hre]
    _ = Measure.sum (fun w : ↥A => ((Measure.pi fun j => expMeasure (rate j)).restrict
        (clockWins w)).map (fun t : ↥A → ℝ => (earliestClock t, next (winner t)))) :=
      Measure.map_sum hF.aemeasurable
    _ = ∑ w : ↥A, ((Measure.pi fun j => expMeasure (rate j)).restrict
        (clockWins w)).map (fun t : ↥A → ℝ => (earliestClock t, next (winner t))) :=
      Measure.sum_fintype _
    _ = ∑ w : ↥A, ENNReal.ofReal (rate w / R) •
        ((expMeasure R).prod (Measure.dirac (next w))) := by
      exact Finset.sum_congr rfl fun w _ => hbranch w
    _ = (expMeasure R).prod ((ENNReal.ofReal R)⁻¹ •
        ∑ w, ENNReal.ofReal (rate w) • Measure.dirac (next w)) := by
      let _ : ∀ w : ↥A, IsFiniteMeasure (ENNReal.ofReal (rate w) •
        Measure.dirac (next w)) := fun w => Measure.smul_finite _ ENNReal.ofReal_ne_top
      simp_rw [← Measure.sum_fintype]
      rw [Measure.prod_smul_right, Measure.prod_sum_right]
      simp_rw [Measure.sum_fintype]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro w _
      have hw : ENNReal.ofReal (rate w / R) = (ENNReal.ofReal R)⁻¹ *
          ENNReal.ofReal (rate w) := by
        rw [ENNReal.ofReal_div_of_pos hR, div_eq_mul_inv, mul_comm]
      rw [hw, ← smul_smul, ← Measure.prod_smul_right]

/-- The same race law for coordinates restricted from a full independent exponential product. -/
private theorem independent_exponential_restricted_race_target_law {L C : Type*} [MeasurableSpace C]
    [Fintype L] {A : Finset L} [Nonempty ↥A] (hA : A.Nonempty) (rate : L → ℝ)
    (hr : ∀ j, 0 < rate j)
    (winner : (↥A → ℝ) → ↥A) (next : ↥A → C)
    (hw : ∀ w t, t ∈ clockWins w → winner t = w)
    (hF : Measurable (fun t : ↥A → ℝ => (earliestClock t, next (winner t)))) :
    (Measure.pi fun l => expMeasure (rate l)).map (fun ξ : L → ℝ =>
      (earliestClock (fun w : ↥A => ξ w), next (winner (fun w : ↥A => ξ w)))) =
      let R := ∑ w : ↥A, rate w
      (expMeasure R).prod ((ENNReal.ofReal R)⁻¹ •
        ∑ w : ↥A, ENNReal.ofReal (rate w) • Measure.dirac (next w)) := by
  classical
  let _ : ∀ l, IsProbabilityMeasure (expMeasure (rate l)) :=
    fun l => isProbabilityMeasure_expMeasure (hr l)
  let _ : ∀ w : ↥A, IsProbabilityMeasure (expMeasure (rate w)) :=
    fun w => isProbabilityMeasure_expMeasure (hr w)
  have hrestrict : (Measure.pi fun l => expMeasure (rate l)).map
      (fun ξ (w : ↥A) => ξ w) = Measure.pi fun w : ↥A => expMeasure (rate w) := by
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ) (fun l => l ∈ A)
    have hm := measurePreserving_piEquivPiSubtypeProd
      (fun l => expMeasure (rate l)) (fun l => l ∈ A)
    calc
      _ = ((Measure.pi fun l => expMeasure (rate l)).map e).map Prod.fst := by
        rw [Measure.map_map measurable_fst e.measurable]
        congr 1
      _ = _ := by
        have hmap := congrArg (Measure.map Prod.fst) hm.map_eq
        rw [Measure.map_fst_prod, measure_univ, one_smul] at hmap
        convert hmap using 1
        congr 1
        exact Subsingleton.elim _ _
  calc
    _ = ((Measure.pi fun l => expMeasure (rate l)).map
        (fun ξ (w : ↥A) => ξ w)).map
        (fun t : ↥A → ℝ => (earliestClock t, next (winner t))) := by
      have hactive : Measurable (fun ξ : L → ℝ => fun w : ↥A => ξ w) :=
        Measurable.of_eval fun w => measurable_pi_apply (w : L)
      rw [Measure.map_map hF hactive]
      rfl
    _ = (Measure.pi fun w : ↥A => expMeasure (rate w)).map
        (fun t : ↥A → ℝ => (earliestClock t, next (winner t))) := by rw [hrestrict]
    _ = _ := independent_exponential_race_target_law hA (fun w => rate w)
      (fun w => hr w) winner next hw hF

end BGW.Probability.CompetingClocksAux
