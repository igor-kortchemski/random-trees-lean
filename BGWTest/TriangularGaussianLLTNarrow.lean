/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TriangularGaussianLLT

/-!
# Fair-Bernoulli triangular Gaussian local limit theorem

The finite fair-Bernoulli law supplies a concrete instance of the uniform triangular lattice LLT.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

/-- Fair Bernoulli on `{0,1} ⊂ ℕ`, with mass one-half at each point. -/
private noncomputable def bernoulliHalf : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 1 0)

/-- Evaluation of the fair-Bernoulli point masses. -/
private theorem bernoulliHalf_apply (j : ℕ) :
    bernoulliHalf j = if j = 0 then 1 / 2 else if j = 1 then 1 / 2 else 0 := by
  cases j with
  | zero => simp [bernoulliHalf, PMF.map_apply, PMF.ofFintype_apply]
  | succ j =>
    cases j with
    | zero => simp [bernoulliHalf, PMF.map_apply, PMF.ofFintype_apply]
    | succ j => simp [bernoulliHalf, PMF.map_apply, PMF.ofFintype_apply]

/-- Real-valued evaluation of the fair-Bernoulli point masses. -/
private theorem bernoulliHalf_apply_toReal (j : ℕ) :
    (bernoulliHalf j).toReal = if j = 0 then 1 / 2 else if j = 1 then 1 / 2 else 0 := by
  rw [bernoulliHalf_apply]
  split_ifs <;> norm_num

/-- Both support atoms of the fair-Bernoulli law are positive. -/
private theorem bernoulliHalf_atoms : bernoulliHalf 0 ≠ 0 ∧ bernoulliHalf 1 ≠ 0 := by
  constructor <;> simp [bernoulliHalf_apply]

/-- Every real exponential tilt is summable for the finitely supported Bernoulli law. -/
private theorem bernoulliHalf_exponentialSummable (θ : ℝ) :
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (bernoulliHalf k).toReal) := by
  apply summable_of_hasFiniteSupport
    (((Set.finite_insert (a := 0)).mpr (Set.finite_singleton 1)).subset ?_)
  intro j hj
  simp only [Function.mem_support] at hj
  by_contra hj01
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj01
  simp [bernoulliHalf_apply_toReal, hj01.1, hj01.2] at hj

/-- The finitely supported Bernoulli law has an exponential-moment neighborhood. -/
private theorem bernoulliHalf_exponentialMomentNeighborhood :
    ∃ η : ℝ, HasExponentialMomentNeighborhood bernoulliHalf η := by
  refine ⟨1, by norm_num, ?_⟩
  intro θ _hθ
  exact bernoulliHalf_exponentialSummable θ

/-- The first raw moment of the fair-Bernoulli law is one-half. -/
private theorem bernoulliHalf_mean : stepMean bernoulliHalf = 1 / 2 := by
  unfold stepMean
  rw [tsum_eq_sum (s := {0, 1}) (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    push Not at hj
    simp [bernoulliHalf_apply_toReal, hj.1, hj.2])]
  norm_num [bernoulliHalf_apply_toReal]

/-- The second raw moment of the fair-Bernoulli law is one-half. -/
private theorem bernoulliHalf_secondMoment : stepSecondMoment bernoulliHalf = 1 / 2 := by
  unfold stepSecondMoment
  rw [tsum_eq_sum (s := {0, 1}) (by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    push Not at hj
    simp [bernoulliHalf_apply_toReal, hj.1, hj.2])]
  norm_num [bernoulliHalf_apply_toReal]

/-- Fair Bernoulli has mean `1/2` and variance `(1/2)^2`. -/
private theorem bernoulliHalf_moments :
    stepMean bernoulliHalf = 1 / 2 ∧ stepVariance bernoulliHalf = (1 / 2 : ℝ) ^ 2 := by
  refine ⟨bernoulliHalf_mean, ?_⟩
  rw [stepVariance, bernoulliHalf_secondMoment, bernoulliHalf_mean]
  norm_num

/-- The fair-Bernoulli triangular array with zero tilt satisfies the uniform Gaussian lattice
LLT. -/
example : UniformTriangularGaussianLLT
    (movingStepLaw bernoulliHalf (fun _ => 0)
      (fun _n => bernoulliHalf_exponentialSummable 0)) (1 / 2) := by
  apply triangularGaussianLLT bernoulliHalf (fun _ => 0)
    bernoulliHalf_atoms.1 bernoulliHalf_atoms.2 bernoulliHalf_exponentialMomentNeighborhood
    tendsto_const_nhds (fun _n => bernoulliHalf_exponentialSummable 0)
  · norm_num
  · exact bernoulliHalf_moments.2

end BGW.Probability.BridgeConvergence
