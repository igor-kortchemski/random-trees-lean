/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialSums
public import BGW.Probability.RealWalk
import Mathlib.Analysis.PSeries

/-!
# Yule holding times and population

This module constructs independent exponential holding times for a Yule process, proves
nonexplosion, and identifies the population at the first birth-time crossing. The population is
zero at negative times and uses zero as its junk value when there is no crossing.
-/

@[expose] public section

namespace BGW.RandomGrowth

open MeasureTheory ProbabilityTheory Filter
open BGW.Probability
open scoped BigOperators ENNReal

/-- The canonical sequence of independent Yule holding times: coordinate `i` has exponential law
of rate `lam * (i + 1)`. If `lam ≤ 0`, not every factor is a probability measure and the body of
`Measure.infinitePi` makes this the zero measure. -/
noncomputable def yuleHoldingLaw (lam : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun i : ℕ => expMeasure (lam * ((i : ℝ) + 1)))

/-- At nonpositive rate, the zero-rate coordinate makes the Yule holding law the zero measure. -/
theorem yuleHoldingLaw_eq_zero_of_nonpos (lam : ℝ) (hlam : lam ≤ 0) :
    yuleHoldingLaw lam = 0 := by
  unfold yuleHoldingLaw Measure.infinitePi
  rw [dite_eq_right]
  intro h
  let _ : IsProbabilityMeasure (expMeasure lam) := by simpa using h 0
  have hu : expMeasure lam Set.univ = 1 := measure_univ
  rw [expMeasure_eq_zero_of_nonpos hlam] at hu
  simp at hu

/-- The Yule holding law is a probability measure for positive rate. This ordinary theorem is
intended to be installed by `letI := isProbabilityMeasure_yuleHoldingLaw lam hlam`; the hypothesis
fences the zero junk value. -/
theorem isProbabilityMeasure_yuleHoldingLaw (lam : ℝ) (hlam : 0 < lam) :
    IsProbabilityMeasure (yuleHoldingLaw lam) := by
  let _ : ∀ i : ℕ, IsProbabilityMeasure (expMeasure (lam * ((i : ℝ) + 1))) := fun i =>
    isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  change IsProbabilityMeasure (Measure.infinitePi _)
  exact inferInstance

/-- Coordinate `i` of the positive-rate Yule holding law has the prescribed exponential marginal.
The explicit rate hypothesis fixes the probability-law domain even though it is absent from the
equality's RHS. At `lam ≤ 0`, both sides of the equality are zero. -/
theorem yuleHoldingLaw_map_eval (lam : ℝ) (hlam : 0 < lam) (i : ℕ) :
    (yuleHoldingLaw lam).map (fun ω : ℕ → ℝ => ω i) =
      expMeasure (lam * ((i : ℝ) + 1)) := by
  let _ : ∀ j : ℕ, IsProbabilityMeasure (expMeasure (lam * ((j : ℝ) + 1))) := fun j =>
    isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  exact Measure.infinitePi_map_eval _ i

/-- All coordinates of the positive-rate Yule holding law are jointly independent. Together with
`yuleHoldingLaw_map_eval`, this is the holding-time construction in [Kortchemski2015],
Proposition `prop:Yule`(i).
The explicit rate hypothesis is required by independence itself: `iIndepFun.isProbabilityMeasure`
forces mass one. At `lam ≤ 0` the holding law is the zero measure, so the conclusion is false;
unlike the almost-everywhere conclusions below, it is not vacuous there. -/
theorem iIndepFun_yuleHoldingLaw (lam : ℝ) (hlam : 0 < lam) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) (yuleHoldingLaw lam) := by
  let _ : ∀ i : ℕ, IsProbabilityMeasure (expMeasure (lam * ((i : ℝ) + 1))) := fun i =>
    isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (by fun_prop)

/-- The inverses of the positive Yule rates `lam * (i + 1)` are not summable, by comparison with
the harmonic series. This implementation helper is kept private to the Yule module. -/
private theorem not_summable_inv_yuleRate (lam : ℝ) (hlam : 0 < lam) :
    ¬Summable (fun i : ℕ => (lam * ((i : ℝ) + 1))⁻¹) := by
  intro hs
  have hmul := hs.mul_left lam
  have hharm : Summable (fun i : ℕ => (1 / (i + 1) : ℝ)) := by
    apply hmul.congr
    intro i
    have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ne_of_gt hlam, hi]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => by positivity)).mpr
    Real.tendsto_sum_range_one_div_nat_succ_atTop hharm

/-- The Yule birth times `J_n = RealWalk.partialSum ω n` tend to infinity almost surely: the
holding-time construction does not explode. Here `J_n = ∑ i ∈ Finset.range n, ω i`,
so `J_0 = 0`.
The explicit rate hypothesis fixes the usual probabilistic domain; at `lam ≤ 0`, the zero measure
makes the conclusion trivial. -/
theorem yule_nonexplosion (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ω ∂yuleHoldingLaw lam, Tendsto (RealWalk.partialSum ω) atTop atTop := by
  unfold RealWalk.partialSum
  apply ae_tendsto_sum_atTop_of_iIndepFun_exponential (P := yuleHoldingLaw lam)
    (E := fun (i : ℕ) (ω : ℕ → ℝ) => ω i) (q := fun i : ℕ => lam * ((i : ℝ) + 1))
  · exact fun _ => measurable_pi_apply _
  · exact iIndepFun_yuleHoldingLaw lam hlam
  · exact yuleHoldingLaw_map_eval lam hlam
  · exact fun i => mul_pos hlam (by positivity)
  · exact not_summable_inv_yuleRate lam hlam

/-- The Yule birth times `J_n = RealWalk.partialSum ω n` are almost surely strictly increasing,
because every holding time is almost surely strictly positive. Here
`J_n = ∑ i ∈ Finset.range n, ω i`, so `J_0 = 0`. The explicit rate hypothesis fixes the usual
probabilistic domain; at `lam ≤ 0`, the zero measure makes the conclusion trivial. -/
theorem yule_strictMono_birthTimes (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ω ∂yuleHoldingLaw lam, StrictMono (RealWalk.partialSum ω) := by
  filter_upwards [ae_forall_pos_of_exponential (yuleHoldingLaw lam)
    (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) (fun i : ℕ => lam * ((i : ℝ) + 1))
    (fun _ => measurable_pi_apply _) (yuleHoldingLaw_map_eval lam hlam)] with ω hω
  apply strictMono_nat_of_lt_succ
  intro n
  rw [RealWalk.partialSum, RealWalk.partialSum, Finset.sum_range_succ]
  linarith [hω n]

/-- The population at time `t` is the least `n` whose birth time `J_n` exceeds `t`, encoded by
`sInf {n : ℕ | t < RealWalk.partialSum ω n}`. Its junk value is zero when no such birth time
exists;
for every path it is also zero for `t < 0` because `J_0 = 0`. -/
noncomputable def yulePopulation (ω : ℕ → ℝ) (t : ℝ) : ℕ :=
  sInf {n : ℕ | t < RealWalk.partialSum ω n}

/-- The population is measurable: positive fibers select the least crossing, while the zero fiber
also contains paths with no crossing. -/
theorem measurable_yulePopulation (t : ℝ) : Measurable (fun ω => yulePopulation ω t) := by
  refine measurable_to_countable' fun k => ?_
  change MeasurableSet {ω : ℕ → ℝ | yulePopulation ω t = k}
  have hcross (n : ℕ) :
      MeasurableSet {ω : ℕ → ℝ | t < RealWalk.partialSum ω n} :=
    measurableSet_lt measurable_const (RealWalk.measurable_partialSum n)
  cases k with
  | zero =>
      have heq : {ω : ℕ → ℝ | yulePopulation ω t = 0} =
          {ω | t < RealWalk.partialSum ω 0} ∪
            ⋂ n, {ω | RealWalk.partialSum ω n ≤ t} := by
        ext ω
        simp [yulePopulation, Set.eq_empty_iff_forall_notMem, not_lt]
      rw [heq]
      exact (hcross 0).union (MeasurableSet.iInter fun n =>
        measurableSet_le (RealWalk.measurable_partialSum n) measurable_const)
  | succ k =>
      have heq : {ω : ℕ → ℝ | yulePopulation ω t = k + 1} =
          {ω | t < RealWalk.partialSum ω (k + 1)} ∩
            ⋂ j : Fin (k + 1), {ω | RealWalk.partialSum ω j ≤ t} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        change sInf {n : ℕ | t < RealWalk.partialSum ω n} = k + 1 ↔ _
        constructor
        · intro h
          have hne : {n : ℕ | t < RealWalk.partialSum ω n}.Nonempty :=
            Nat.nonempty_of_sInf_eq_succ h
          refine ⟨?_, ?_⟩
          · rw [← h]
            exact Nat.sInf_mem hne
          · intro j
            apply not_lt.mp
            change (j : ℕ) ∉ {n : ℕ | t < RealWalk.partialSum ω n}
            apply Nat.notMem_of_lt_sInf
            simpa [h] using j.isLt
        · rintro ⟨hk, hbefore⟩
          apply le_antisymm (Nat.sInf_le hk)
          by_contra hnot
          have hlt : sInf {n : ℕ | t < RealWalk.partialSum ω n} < k + 1 :=
            Nat.lt_of_not_ge hnot
          have hmem := Nat.sInf_mem
            (show {n : ℕ | t < RealWalk.partialSum ω n}.Nonempty from ⟨k + 1, hk⟩)
          exact (not_lt_of_ge (hbefore ⟨sInf {n | t < RealWalk.partialSum ω n}, hlt⟩)) hmem
      rw [heq]
      exact (hcross (k + 1)).inter (MeasurableSet.iInter fun j =>
        measurableSet_le (RealWalk.measurable_partialSum j) measurable_const)

/-- On a monotone birth-time path and for `1 ≤ k`, population `k` is exactly the interval
`J_{k-1} ≤ t < J_k`. The right side supplies a crossing and excludes the no-crossing fallback.
Here `J_n = ∑ i ∈ Finset.range n, ω i`, so `J_0 = 0`. -/
theorem yulePopulation_eq_iff {ω : ℕ → ℝ} {t : ℝ} {k : ℕ}
    (hmono : Monotone (RealWalk.partialSum ω))
    (hk : 1 ≤ k) :
    yulePopulation ω t = k ↔
      RealWalk.partialSum ω (k - 1) ≤ t ∧ t < RealWalk.partialSum ω k := by
  have hup : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      k₁ ∈ {n : ℕ | t < RealWalk.partialSum ω n} →
      k₂ ∈ {n : ℕ | t < RealWalk.partialSum ω n} := by
    intro k₁ k₂ hk₁₂ hk₁
    exact hk₁.trans_le (hmono hk₁₂)
  rw [show k = (k - 1) + 1 by omega]
  simpa [yulePopulation, not_lt, and_comm] using Nat.sInf_upward_closed_eq_succ_iff hup (k - 1)

/-- At nonnegative time `t`, the Yule population is one with mass `exp (-(lam * t))`, the `k = 1`
case of [Kortchemski2015], Proposition `prop:Yule`(ii). -/
theorem yuleHoldingLaw_yulePopulation_eq_one
    (lam : ℝ) (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) :
    (yuleHoldingLaw lam) {ω | yulePopulation ω t = 1} =
      ENNReal.ofReal (Real.exp (-(lam * t))) := by
  have heq : {ω | yulePopulation ω t = 1} =ᵐ[yuleHoldingLaw lam]
      {ω | t < RealWalk.partialSum ω 1} := by
    filter_upwards [yule_strictMono_birthTimes lam hlam] with ω hω
    apply propext
    rw [yulePopulation_eq_iff hω.monotone (by omega)]
    simp [RealWalk.partialSum, ht]
  have hfun : (fun ω : ℕ → ℝ => RealWalk.partialSum ω 1) = fun ω => ω 0 := by
    funext ω
    simp [RealWalk.partialSum]
  have heval : (yuleHoldingLaw lam).map
      (fun ω : ℕ → ℝ => RealWalk.partialSum ω 1) = expMeasure lam := by
    rw [hfun]
    simpa using yuleHoldingLaw_map_eval lam hlam 0
  rw [measure_congr heq]
  change (yuleHoldingLaw lam)
    ((fun ω : ℕ → ℝ => RealWalk.partialSum ω 1) ⁻¹' Set.Ioi t) = _
  rw [← Measure.map_apply (RealWalk.measurable_partialSum 1) measurableSet_Ioi,
    heval, expMeasure_Ioi_of_nonneg hlam ht]

end BGW.RandomGrowth
