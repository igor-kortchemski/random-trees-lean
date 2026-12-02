/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Two-state Markov-additive deviations

A two-state driver `MarkovDriver` (`D` determined, `U` undetermined) and a Markov kernel valued in
the next driver and a real reward define the canonical path law `markovAdditivePathMeasure`,
started at `(s,0)`; that zero is a dummy initial reward. `markovAdditiveSum x n` sums the `n`
genuine rewards `x 1, …, x n`.

With `p=P(D,U)`, `q=P(U,D)` and the one-step reward means `m_D`, `m_U`, the center is
`(q*m_D+p*m_U)/(p+q)`. Under `p+q>0` and a common positive exponential moment of the absolute
reward, `exists_exp_markovAdditive_deviation` gives eventual two-sided exponential deviation,
uniformly in the initial driver; this covers the absorbing branch `p=0<q`. No rate optimization
or lower bound is claimed.

## Implementation notes

The bounded solution `u` of `(I-P)u=m-c`, with `u(D)-u(U)=(m_D-m_U)/(p+q)`, recentres each reward
as `reward - c + u(next) - u(current)`, which has zero conditional mean from both drivers. The
bound `exp x ≤ 1+x+x²exp|x|` gives a uniform conditional estimate `E[exp(λY)] ≤ exp(Cλ²)`
for small `|λ|`; iterating it with the one-step Markov property of `Kernel.trajMeasure` and a
Chernoff bound gives both tails.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace BGW.Probability.MarkovAdditive

-- Allow the derived `Fintype` instance to reduce the driver constructors in module mode.
set_option backward.isDefEq.respectTransparency false in
/-- The two positions of a Markov-additive driving chain: determined and undetermined. -/
inductive MarkovDriver : Type
  | D
  | U
  deriving DecidableEq, Fintype, Repr

/-- The discrete measurable space on the two-state driver. -/
instance : MeasurableSpace MarkovDriver := ⊤

/-- Every subset of the discrete two-state driver is measurable. -/
instance : DiscreteMeasurableSpace MarkovDriver := ⟨fun _ => trivial⟩

/-- Pull a joint next-driver/reward kernel back to the last driver in a finite history. -/
private def markovAdditiveHistoryKernel
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, MarkovDriver × ℝ) (MarkovDriver × ℝ) :=
  K.comap (fun x => (x ⟨n, by simp⟩).1) (by fun_prop)

/-- Pulling back a Markov kernel through the last driver preserves probability rows. -/
private instance (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K]
    (n : ℕ) : IsMarkovKernel (markovAdditiveHistoryKernel K n) :=
  Kernel.IsMarkovKernel.comap K (by fun_prop)

/-- The canonical path law starting at driver `s` with a deterministic zero dummy reward. -/
noncomputable def markovAdditivePathMeasure
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K] (s : MarkovDriver) :
    Measure (ℕ → MarkovDriver × ℝ) :=
  Kernel.trajMeasure (Measure.dirac (s, 0)) fun n =>
    K.comap (fun x => (x ⟨n, by simp⟩).1) (by fun_prop)

/-- The canonical path law is a probability measure. -/
instance (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K]
    (s : MarkovDriver) : IsProbabilityMeasure (markovAdditivePathMeasure K s) := by
  unfold markovAdditivePathMeasure
  infer_instance

/-- Almost every canonical path starts at the requested driver and dummy zero reward. -/
theorem markovAdditivePathMeasure_ae_zero
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K] (s : MarkovDriver) :
    ∀ᵐ x ∂markovAdditivePathMeasure K s, x 0 = (s, 0) := by
  have hmap : (markovAdditivePathMeasure K s).map (fun x => x 0) = Measure.dirac (s, 0) := by
    rw [markovAdditivePathMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop)]
    rw [show (fun x : ℕ → MarkovDriver × ℝ => x 0) =
      (fun x : (Π _ : Finset.Iic 0, MarkovDriver × ℝ) => x ⟨0, by simp⟩) ∘
        Preorder.frestrictLe 0 by rfl]
    rw [Kernel.map_comp_right _ (Preorder.measurable_frestrictLe _)
      (measurable_pi_apply _), Kernel.traj_map_frestrictLe]
    rw [Kernel.partialTraj_le (by simp)]
    have hinit : Measure.map (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) =>
        MarkovDriver × ℝ).symm (Measure.dirac (s, 0)) =
        Measure.dirac (fun _ => (s, 0)) := by
      rw [Measure.map_dirac' (by fun_prop)]
      congr
    rw [hinit, Measure.dirac_bind (Kernel.measurable _)]
    rw [Kernel.map_apply _ (measurable_pi_apply _), Kernel.deterministic_apply,
      Measure.map_dirac' (measurable_pi_apply _)]
    congr
  refine (ae_map_iff (μ := markovAdditivePathMeasure K s) (f := fun x => x 0)
    (p := fun y => y = (s, 0)) (measurable_pi_apply 0).aemeasurable
    (measurableSet_singleton _)).mp ?_
  rw [hmap]
  simp

/-- The first genuine transition has law `K s`. -/
theorem markovAdditivePathMeasure_map_one
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K] (s : MarkovDriver) :
    (markovAdditivePathMeasure K s).map (fun x => x 1) = K s := by
  rw [markovAdditivePathMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
    Kernel.map_traj_succ_self]
  have hinit : Measure.map (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) =>
      MarkovDriver × ℝ).symm (Measure.dirac (s, 0)) =
      Measure.dirac (fun _ => (s, 0)) := by
    rw [Measure.map_dirac' (by fun_prop)]
    congr
  rw [hinit]
  rw [Measure.dirac_bind (Kernel.measurable _)]
  rfl

/-- Sum the next `n` rewards, at coordinates `1,…,n`; the sum at zero is empty. -/
def markovAdditiveSum (x : ℕ → MarkovDriver × ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (x (i + 1)).2

/-- The empty reward sum is zero. -/
@[simp] theorem markovAdditiveSum_zero (x : ℕ → MarkovDriver × ℝ) :
    markovAdditiveSum x 0 = 0 := by
  simp [markovAdditiveSum]

/-- A successor sum appends the reward at the successor coordinate. -/
theorem markovAdditiveSum_succ (x : ℕ → MarkovDriver × ℝ) (n : ℕ) :
    markovAdditiveSum x (n + 1) = markovAdditiveSum x n + (x (n + 1)).2 := by
  simp [markovAdditiveSum, Finset.sum_range_succ]

/-- The real mass of transitioning between two specified drivers; infinite mass becomes zero
under `ENNReal.toReal`. -/
noncomputable def twoStateTransitionProbability
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) (s t : MarkovDriver) : ℝ :=
  (K s {x | x.1 = t}).toReal

/-- The one-step real reward mean from driver `s`; no next-driver conditioning is made.
Bochner integration gives zero for a nonintegrable reward. -/
noncomputable def twoStateRewardMean
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) (s : MarkovDriver) : ℝ :=
  ∫ x, x.2 ∂K s

/-- The stationary two-state center `(q*m_D+p*m_U)/(p+q)`, with `p=P(D,U)`, `q=P(U,D)`.
A zero `p+q` denominator gives the totalized quotient zero. -/
noncomputable def twoStateCenter (K : Kernel MarkovDriver (MarkovDriver × ℝ)) : ℝ :=
  (twoStateTransitionProbability K .U .D * twoStateRewardMean K .D +
    twoStateTransitionProbability K .D .U * twoStateRewardMean K .U) /
      (twoStateTransitionProbability K .D .U + twoStateTransitionProbability K .U .D)

/-- A common positive exponential moment of the absolute next reward under both drivers. -/
def HasCommonExponentialMoment
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) (t : ℝ) : Prop :=
  0 < t ∧ ∀ s, Integrable (fun x => Real.exp (t * |x.2|)) (K s)

/-! ### Implementation: recentring and a uniform conditional exponential estimate -/

/-- A global second-order bound for the exponential. -/
private theorem exp_le_one_add_add_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have hsq : x ^ 2 ≤ x ^ 2 * Real.exp |x| :=
    le_mul_of_one_le_right (sq_nonneg x) (Real.one_le_exp (abs_nonneg x))
  rcases le_or_gt |x| 1 with hx | hx
  · have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
    linarith
  · rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx hsq
      have h1 : 1 ≤ x ^ 2 := by nlinarith
      have h2 : Real.exp x ≤ x ^ 2 * Real.exp x :=
        le_mul_of_one_le_left (Real.exp_pos x).le h1
      rw [abs_of_nonneg h0]
      linarith
    · rw [abs_of_neg h0] at hx
      have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h0.le
      have h2 : -x ≤ x ^ 2 := by nlinarith
      linarith

/-- A square is dominated by an exponential of the absolute value. -/
private theorem sq_le_mul_exp_mul_abs {a : ℝ} (ha : 0 < a) (y : ℝ) :
    y ^ 2 ≤ 4 / a ^ 2 * Real.exp (a * |y|) := by
  have ha' := ha.ne'
  have hz : 0 ≤ a * |y| / 2 := by positivity
  have h1 : a * |y| / 2 ≤ Real.exp (a * |y| / 2) := by
    linarith [Real.add_one_le_exp (a * |y| / 2)]
  have h2 : (a * |y| / 2) ^ 2 ≤ Real.exp (a * |y|) := by
    calc (a * |y| / 2) ^ 2 ≤ Real.exp (a * |y| / 2) ^ 2 := pow_le_pow_left₀ hz h1 2
      _ = Real.exp (a * |y|) := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : y ^ 2 = 4 / a ^ 2 * (a * |y| / 2) ^ 2 := by
    rw [← sq_abs y]
    field_simp
    ring
  rw [h3]
  gcongr

/-- The gap `u(D)-u(U)=(m_D-m_U)/(p+q)` of the bounded Poisson solution. -/
private noncomputable def recenterGap (K : Kernel MarkovDriver (MarkovDriver × ℝ)) : ℝ :=
  (twoStateRewardMean K .D - twoStateRewardMean K .U) /
    (twoStateTransitionProbability K .D .U + twoStateTransitionProbability K .U .D)

/-- The bounded Poisson solution, normalized by `u(U)=0`. -/
private noncomputable def recenter (K : Kernel MarkovDriver (MarkovDriver × ℝ)) :
    MarkovDriver → ℝ
  | .D => recenterGap K
  | .U => 0

/-- The recentred increment `reward - c + u(next) - u(current)`. -/
private noncomputable def centeredReward (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    (s : MarkovDriver) (y : MarkovDriver × ℝ) : ℝ :=
  y.2 - twoStateCenter K + recenter K y.1 - recenter K s

private theorem abs_recenter_le (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    (s : MarkovDriver) : |recenter K s| ≤ |recenterGap K| := by
  cases s <;> simp [recenter]

private theorem measurable_recenter (K : Kernel MarkovDriver (MarkovDriver × ℝ)) :
    Measurable (recenter K) :=
  measurable_of_countable _

private theorem measurable_centeredReward (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    (s : MarkovDriver) : Measurable (centeredReward K s) :=
  ((measurable_snd.sub_const _).add ((measurable_recenter K).comp measurable_fst)).sub_const _

private theorem abs_centeredReward_le (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    (s : MarkovDriver) (y : MarkovDriver × ℝ) :
    |centeredReward K s y| ≤ |y.2| + (|twoStateCenter K| + 2 * |recenterGap K|) := by
  have h1 := abs_le.mp (abs_recenter_le K y.1)
  have h2 := abs_le.mp (abs_recenter_le K s)
  have h3 := le_abs_self y.2
  have h4 := neg_abs_le y.2
  have h5 := le_abs_self (twoStateCenter K)
  have h6 := neg_abs_le (twoStateCenter K)
  rw [centeredReward, abs_le]
  constructor <;> linarith

private theorem transitionProbability_D_add_U (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    [IsMarkovKernel K] (s : MarkovDriver) :
    twoStateTransitionProbability K s .D + twoStateTransitionProbability K s .U = 1 := by
  have hmeas : MeasurableSet {x : MarkovDriver × ℝ | x.1 = .U} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hrow := probReal_add_probReal_compl (μ := K s) hmeas
  have hcompl : {x : MarkovDriver × ℝ | x.1 = .U}ᶜ = {x | x.1 = .D} := by
    ext x
    rcases x with ⟨d, r⟩
    cases d <;> simp
  rw [hcompl] at hrow
  change (K s {x | x.1 = .U}).toReal + (K s {x | x.1 = .D}).toReal = 1 at hrow
  change (K s {x | x.1 = .D}).toReal + (K s {x | x.1 = .U}).toReal = 1
  linarith

private theorem integral_recenter_fst (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    (s : MarkovDriver) :
    ∫ y, recenter K y.1 ∂K s = recenterGap K * twoStateTransitionProbability K s .D := by
  have hfun : (fun y : MarkovDriver × ℝ => recenter K y.1) =
      {y : MarkovDriver × ℝ | y.1 = .D}.indicator (fun _ => recenterGap K) := by
    funext y
    rcases y with ⟨d, r⟩
    cases d <;> simp [recenter]
  rw [hfun, integral_indicator_const _ (measurableSet_eq_fun measurable_fst measurable_const)]
  simp [twoStateTransitionProbability, measureReal_def, mul_comm]

/-- The recentred increment has zero conditional mean from both drivers. -/
private theorem integral_centeredReward (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    [IsMarkovKernel K]
    (hint : ∀ s, Integrable (fun y : MarkovDriver × ℝ => y.2) (K s))
    (hpq : 0 < twoStateTransitionProbability K .D .U +
      twoStateTransitionProbability K .U .D) (s : MarkovDriver) :
    ∫ y, centeredReward K s y ∂K s = 0 := by
  have hu : Integrable (fun y : MarkovDriver × ℝ => recenter K y.1) (K s) :=
    Integrable.of_bound ((measurable_recenter K).comp measurable_fst).aestronglyMeasurable
      (|recenterGap K|) (ae_of_all _ fun y => by
        simpa [Real.norm_eq_abs] using abs_recenter_le K y.1)
  have hf1 : Integrable (fun y : MarkovDriver × ℝ => y.2 - twoStateCenter K) (K s) :=
    (hint s).sub (integrable_const _)
  have hf2 : Integrable (fun y : MarkovDriver × ℝ => y.2 - twoStateCenter K + recenter K y.1)
      (K s) := hf1.add hu
  have e1 : ∫ y, centeredReward K s y ∂K s =
      ∫ y, (y.2 - twoStateCenter K + recenter K y.1) ∂K s - ∫ _y, recenter K s ∂K s :=
    integral_sub hf2 (integrable_const _)
  have e2 : ∫ y, (y.2 - twoStateCenter K + recenter K y.1) ∂K s =
      ∫ y, (y.2 - twoStateCenter K) ∂K s + ∫ y, recenter K y.1 ∂K s :=
    integral_add hf1 hu
  have e3 : ∫ y, (y.2 - twoStateCenter K) ∂K s =
      ∫ y, y.2 ∂K s - ∫ _y, twoStateCenter K ∂K s :=
    integral_sub (hint s) (integrable_const _)
  rw [e1, e2, e3, integral_recenter_fst]
  simp only [integral_const, probReal_univ, one_smul]
  have hD := transitionProbability_D_add_U K .D
  have hpq' := hpq.ne'
  change twoStateRewardMean K s - twoStateCenter K +
    recenterGap K * twoStateTransitionProbability K s .D - recenter K s = 0
  cases s
  · rw [show twoStateTransitionProbability K .D .D =
        1 - twoStateTransitionProbability K .D .U by linarith]
    simp only [recenter, recenterGap, twoStateCenter]
    field_simp
    ring
  · simp only [recenter, recenterGap, twoStateCenter]
    field_simp
    ring

/-- The uniform conditional exponential estimate for the recentred increment. -/
private theorem exists_centeredReward_lintegral_exp_le
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K]
    (hexp : ∃ t, HasCommonExponentialMoment K t)
    (hpq : 0 < twoStateTransitionProbability K .D .U +
      twoStateTransitionProbability K .U .D) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ∀ l : ℝ, |l| ≤ l₀ →
      ∫⁻ y, ENNReal.ofReal (Real.exp (l * centeredReward K s y)) ∂K s ≤
        ENNReal.ofReal (Real.exp (C * l ^ 2)) := by
  obtain ⟨t, ht, hint⟩ := hexp
  set A := |twoStateCenter K| + 2 * |recenterGap K| with hA
  have hA0 : 0 ≤ A := by positivity
  set E : MarkovDriver → ℝ := fun s => ∫ y, Real.exp (t * |y.2|) ∂K s with hE
  have hE0 (s : MarkovDriver) : 0 ≤ E s := integral_nonneg fun y => (Real.exp_pos _).le
  set C : ℝ := 16 / t ^ 2 * Real.exp (t * A) * (E .D + E .U) with hC
  have hC0 : 0 ≤ C := by
    have := hE0 .D
    have := hE0 .U
    positivity
  have hEC (s : MarkovDriver) : 16 / t ^ 2 * Real.exp (t * A) * E s ≤ C := by
    have h1 := hE0 .D
    have h2 := hE0 .U
    have hk : 0 ≤ 16 / t ^ 2 * Real.exp (t * A) := by positivity
    cases s
    · exact mul_le_mul_of_nonneg_left (by linarith) hk
    · exact mul_le_mul_of_nonneg_left (by linarith) hk
  have hrew (s : MarkovDriver) : Integrable (fun y : MarkovDriver × ℝ => y.2) (K s) := by
    refine ((hint s).const_mul (1 / t)).mono' measurable_snd.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have h := Real.add_one_le_exp (t * |y.2|)
    rw [Real.norm_eq_abs, show 1 / t * Real.exp (t * |y.2|) = Real.exp (t * |y.2|) / t by ring,
      le_div_iff₀ ht]
    nlinarith [abs_nonneg y.2]
  refine ⟨t / 2, by positivity, C, hC0, fun s l hl => ?_⟩
  have hY := abs_centeredReward_le K s
  have hmY := measurable_centeredReward K s
  have hbound (y : MarkovDriver × ℝ) :
      Real.exp (l * centeredReward K s y) ≤ Real.exp (t / 2 * A) * Real.exp (t * |y.2|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : l * centeredReward K s y ≤ |l| * |centeredReward K s y| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 : |l| * |centeredReward K s y| ≤ t / 2 * (|y.2| + A) :=
      mul_le_mul hl (hY y) (abs_nonneg _) (by positivity)
    nlinarith [abs_nonneg y.2]
  have hW (y : MarkovDriver × ℝ) :
      centeredReward K s y ^ 2 * Real.exp (t / 2 * |centeredReward K s y|) ≤
        16 / t ^ 2 * Real.exp (t * A) * Real.exp (t * |y.2|) := by
    have h1 := sq_le_mul_exp_mul_abs (a := t / 2) (by positivity) (centeredReward K s y)
    have h2 : Real.exp (t / 2 * |centeredReward K s y|) *
        Real.exp (t / 2 * |centeredReward K s y|) ≤ Real.exp (t * A) * Real.exp (t * |y.2|) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hY y]
    calc centeredReward K s y ^ 2 * Real.exp (t / 2 * |centeredReward K s y|)
        ≤ 4 / (t / 2) ^ 2 * Real.exp (t / 2 * |centeredReward K s y|) *
            Real.exp (t / 2 * |centeredReward K s y|) := by gcongr
      _ = 16 / t ^ 2 * (Real.exp (t / 2 * |centeredReward K s y|) *
            Real.exp (t / 2 * |centeredReward K s y|)) := by ring
      _ ≤ 16 / t ^ 2 * (Real.exp (t * A) * Real.exp (t * |y.2|)) := by gcongr
      _ = 16 / t ^ 2 * Real.exp (t * A) * Real.exp (t * |y.2|) := by ring
  have hmeasExp : Measurable fun y => Real.exp (l * centeredReward K s y) :=
    Real.measurable_exp.comp (hmY.const_mul l)
  have hmeasW : Measurable fun y => centeredReward K s y ^ 2 *
      Real.exp (t / 2 * |centeredReward K s y|) :=
    by fun_prop
  have hintExp : Integrable (fun y => Real.exp (l * centeredReward K s y)) (K s) :=
    ((hint s).const_mul (Real.exp (t / 2 * A))).mono' hmeasExp.aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hbound y)
  have hintW : Integrable (fun y => centeredReward K s y ^ 2 *
      Real.exp (t / 2 * |centeredReward K s y|)) (K s) :=
    ((hint s).const_mul (16 / t ^ 2 * Real.exp (t * A))).mono' hmeasW.aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hW y)
  have hintY : Integrable (centeredReward K s) (K s) :=
    ((hrew s).sub (integrable_const _)).add (Integrable.of_bound
      ((measurable_recenter K).comp measurable_fst).aestronglyMeasurable (|recenterGap K|)
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using abs_recenter_le K y.1))
      |>.sub (integrable_const _)
  have hpt (y : MarkovDriver × ℝ) : Real.exp (l * centeredReward K s y) ≤
      1 + l * centeredReward K s y + l ^ 2 *
        (centeredReward K s y ^ 2 * Real.exp (t / 2 * |centeredReward K s y|)) := by
    have h1 := exp_le_one_add_add_sq_mul_exp_abs (l * centeredReward K s y)
    have h2 : Real.exp |l * centeredReward K s y| ≤
        Real.exp (t / 2 * |centeredReward K s y|) := by
      apply Real.exp_le_exp.mpr
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    have h3 : (l * centeredReward K s y) ^ 2 * Real.exp |l * centeredReward K s y| ≤
        (l * centeredReward K s y) ^ 2 * Real.exp (t / 2 * |centeredReward K s y|) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    nlinarith
  have hmean := integral_centeredReward K hrew hpq s
  have hintegral : ∫ y, Real.exp (l * centeredReward K s y) ∂K s ≤ 1 + C * l ^ 2 := by
    calc ∫ y, Real.exp (l * centeredReward K s y) ∂K s
        ≤ ∫ y, (1 + l * centeredReward K s y + l ^ 2 *
            (centeredReward K s y ^ 2 * Real.exp (t / 2 * |centeredReward K s y|))) ∂K s :=
          integral_mono hintExp (((integrable_const _).add (hintY.const_mul l)).add
            (hintW.const_mul _)) hpt
      _ = 1 + l * ∫ y, centeredReward K s y ∂K s + l ^ 2 * ∫ y, centeredReward K s y ^ 2 *
            Real.exp (t / 2 * |centeredReward K s y|) ∂K s := by
          have hi1 : Integrable (fun y => 1 + l * centeredReward K s y) (K s) :=
            (integrable_const _).add (hintY.const_mul l)
          have e1 : ∫ y, (1 + l * centeredReward K s y + l ^ 2 *
              (centeredReward K s y ^ 2 * Real.exp (t / 2 * |centeredReward K s y|))) ∂K s =
              ∫ y, (1 + l * centeredReward K s y) ∂K s + ∫ y, l ^ 2 *
                (centeredReward K s y ^ 2 * Real.exp (t / 2 * |centeredReward K s y|)) ∂K s :=
            integral_add hi1 (hintW.const_mul _)
          have e2 : ∫ y, (1 + l * centeredReward K s y) ∂K s =
              ∫ _y, (1 : ℝ) ∂K s + ∫ y, l * centeredReward K s y ∂K s :=
            integral_add (integrable_const _) (hintY.const_mul l)
          rw [e1, e2, integral_const_mul, integral_const_mul]
          simp
      _ ≤ 1 + l * 0 + l ^ 2 * (16 / t ^ 2 * Real.exp (t * A) * E s) := by
          rw [hmean]
          gcongr
          calc ∫ y, centeredReward K s y ^ 2 * Real.exp (t / 2 * |centeredReward K s y|) ∂K s
              ≤ ∫ y, 16 / t ^ 2 * Real.exp (t * A) * Real.exp (t * |y.2|) ∂K s :=
                integral_mono hintW ((hint s).const_mul _) hW
            _ = 16 / t ^ 2 * Real.exp (t * A) * E s := integral_const_mul _ _
      _ ≤ 1 + C * l ^ 2 := by
          have := hEC s
          nlinarith [sq_nonneg l]
  rw [← ofReal_integral_eq_lintegral_ofReal hintExp
    (ae_of_all _ fun y => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  linarith [Real.add_one_le_exp (C * l ^ 2)]

/-! ### Implementation: the one-step Markov property and the path recursion -/

/-- One genuine transition of the canonical path, integrated against the past. -/
private theorem lintegral_markovAdditivePath_succ
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K] (s : MarkovDriver) (n : ℕ)
    (G : (Π _ : Finset.Iic n, MarkovDriver × ℝ) × (MarkovDriver × ℝ) → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ x, G (Preorder.frestrictLe n x, x (n + 1)) ∂markovAdditivePathMeasure K s =
      ∫⁻ x, ∫⁻ y, G (Preorder.frestrictLe n x, y) ∂K (x n).1
        ∂markovAdditivePathMeasure K s := by
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => MarkovDriver × ℝ) (μ₀ := Measure.dirac ((s, 0) : MarkovDriver × ℝ))
    (κ := fun n => K.comap (fun x : Π _ : Finset.Iic n, MarkovDriver × ℝ =>
      (x ⟨n, by simp⟩).1) (by fun_prop)) (a := n)
  have hm : Measurable fun x : ℕ → MarkovDriver × ℝ =>
      (Preorder.frestrictLe n x, x (n + 1)) := by fun_prop
  calc ∫⁻ x, G (Preorder.frestrictLe n x, x (n + 1)) ∂markovAdditivePathMeasure K s
      = ∫⁻ p, G p ∂((markovAdditivePathMeasure K s).map
          fun x => (Preorder.frestrictLe n x, x (n + 1))) := (lintegral_map hG hm).symm
    _ = ∫⁻ p, G p ∂(((markovAdditivePathMeasure K s).map (Preorder.frestrictLe n)) ⊗ₘ
          (K.comap (fun x : Π _ : Finset.Iic n, MarkovDriver × ℝ =>
            (x ⟨n, by simp⟩).1) (by fun_prop))) := by
        rw [markovAdditivePathMeasure, ← hmap]
    _ = ∫⁻ h, ∫⁻ y, G (h, y) ∂K (h ⟨n, by simp⟩).1
          ∂((markovAdditivePathMeasure K s).map (Preorder.frestrictLe n)) := by
        rw [Measure.lintegral_compProd hG]
        rfl
    _ = _ := by
        rw [lintegral_map _ (Preorder.measurable_frestrictLe n)]
        · rfl
        · exact Measurable.lintegral_kernel_prod_right' (κ := K.comap
            (fun x : Π _ : Finset.Iic n, MarkovDriver × ℝ => (x ⟨n, by simp⟩).1)
            (by fun_prop)) hG

/-- Extend a finite history by a fixed dummy value. -/
private def extendIic (n : ℕ) (h : Π _ : Finset.Iic n, MarkovDriver × ℝ) :
    ℕ → MarkovDriver × ℝ :=
  fun k => if hk : k ≤ n then h ⟨k, Finset.mem_Iic.mpr hk⟩ else (.D, 0)

private theorem measurable_extendIic (n : ℕ) : Measurable (extendIic n) := by
  refine measurable_pi_iff.mpr fun k => ?_
  by_cases hk : k ≤ n
  · simp only [extendIic, hk, dite_true]
    exact measurable_pi_apply _
  · simp only [extendIic, hk, dite_false]
    exact measurable_const

private theorem extendIic_frestrictLe (n : ℕ) (x : ℕ → MarkovDriver × ℝ) {k : ℕ}
    (hk : k ≤ n) : extendIic n (Preorder.frestrictLe n x) k = x k := by
  simp [extendIic, hk]

/-- The recentred additive functional of the first `n` genuine transitions. -/
private noncomputable def centeredSum (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    (x : ℕ → MarkovDriver × ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, centeredReward K (x k).1 (x (k + 1))

private theorem centeredSum_extendIic (K : Kernel MarkovDriver (MarkovDriver × ℝ)) (n : ℕ)
    (x : ℕ → MarkovDriver × ℝ) :
    centeredSum K (extendIic n (Preorder.frestrictLe n x)) n = centeredSum K x n := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [extendIic_frestrictLe n x (by omega), extendIic_frestrictLe n x (by omega)]

private theorem measurable_centeredSum (K : Kernel MarkovDriver (MarkovDriver × ℝ)) (n : ℕ) :
    Measurable fun x : ℕ → MarkovDriver × ℝ => centeredSum K x n := by
  have hu := measurable_recenter K
  unfold centeredSum centeredReward
  fun_prop

private theorem centeredSum_eq (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    (x : ℕ → MarkovDriver × ℝ) (n : ℕ) :
    centeredSum K x n = markovAdditiveSum x n - n * twoStateCenter K +
      recenter K (x n).1 - recenter K (x 0).1 := by
  induction n with
  | zero => simp [centeredSum]
  | succ n ih =>
      rw [centeredSum, Finset.sum_range_succ, ← centeredSum, ih, markovAdditiveSum_succ,
        centeredReward]
      push_cast
      ring

/-- Iterating the uniform conditional estimate along the canonical path. -/
private theorem lintegral_exp_centeredSum_le (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    [IsMarkovKernel K] (s : MarkovDriver) {l C : ℝ}
    (hstep : ∀ s', ∫⁻ y, ENNReal.ofReal (Real.exp (l * centeredReward K s' y)) ∂K s' ≤
      ENNReal.ofReal (Real.exp (C * l ^ 2))) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * centeredSum K x n)) ∂markovAdditivePathMeasure K s ≤
      ENNReal.ofReal (Real.exp (C * l ^ 2)) ^ n := by
  induction n with
  | zero => simp [centeredSum]
  | succ n ih =>
      have hu := measurable_recenter K
      have hS := measurable_centeredSum K n
      have he := measurable_extendIic n
      set G : (Π _ : Finset.Iic n, MarkovDriver × ℝ) × (MarkovDriver × ℝ) → ℝ≥0∞ :=
        fun p => ENNReal.ofReal (Real.exp (l * centeredSum K (extendIic n p.1) n)) *
          ENNReal.ofReal (Real.exp (l * centeredReward K (p.1 ⟨n, by simp⟩).1 p.2)) with hGdef
      have hG : Measurable G := by
        have h1 : Measurable fun p : (Π _ : Finset.Iic n, MarkovDriver × ℝ) ×
            (MarkovDriver × ℝ) => centeredSum K (extendIic n p.1) n :=
          hS.comp (he.comp measurable_fst)
        have h2 : Measurable fun p : (Π _ : Finset.Iic n, MarkovDriver × ℝ) ×
            (MarkovDriver × ℝ) => centeredReward K (p.1 ⟨n, by simp⟩).1 p.2 := by
          unfold centeredReward
          fun_prop
        exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (h1.const_mul l))).mul (ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (h2.const_mul l)))
      have hFm : Measurable fun x : ℕ → MarkovDriver × ℝ =>
          ENNReal.ofReal (Real.exp (l * centeredSum K x n)) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hS.const_mul l))
      calc ∫⁻ x, ENNReal.ofReal (Real.exp (l * centeredSum K x (n + 1)))
            ∂markovAdditivePathMeasure K s
          = ∫⁻ x, G (Preorder.frestrictLe n x, x (n + 1)) ∂markovAdditivePathMeasure K s := by
            refine lintegral_congr fun x => ?_
            rw [hGdef]
            simp only
            rw [centeredSum_extendIic, centeredSum, Finset.sum_range_succ, ← centeredSum,
              mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
            rfl
        _ = ∫⁻ x, ∫⁻ y, G (Preorder.frestrictLe n x, y) ∂K (x n).1
              ∂markovAdditivePathMeasure K s :=
            lintegral_markovAdditivePath_succ K s n G hG
        _ = ∫⁻ x, ENNReal.ofReal (Real.exp (l * centeredSum K x n)) *
              ∫⁻ y, ENNReal.ofReal (Real.exp (l * centeredReward K (x n).1 y)) ∂K (x n).1
              ∂markovAdditivePathMeasure K s := by
            refine lintegral_congr fun x => ?_
            rw [hGdef]
            simp only
            rw [centeredSum_extendIic, lintegral_const_mul]
            · rfl
            · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                ((measurable_centeredReward K _).const_mul l))
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (l * centeredSum K x n)) *
              ENNReal.ofReal (Real.exp (C * l ^ 2)) ∂markovAdditivePathMeasure K s :=
            lintegral_mono fun x => by gcongr; exact hstep _
        _ = (∫⁻ x, ENNReal.ofReal (Real.exp (l * centeredSum K x n))
              ∂markovAdditivePathMeasure K s) * ENNReal.ofReal (Real.exp (C * l ^ 2)) :=
            lintegral_mul_const _ hFm
        _ ≤ ENNReal.ofReal (Real.exp (C * l ^ 2)) ^ n * ENNReal.ofReal (Real.exp (C * l ^ 2)) :=
            by gcongr
        _ = ENNReal.ofReal (Real.exp (C * l ^ 2)) ^ (n + 1) := (pow_succ _ _).symm

/-- A Chernoff bound for one tail of the recentred functional. -/
private theorem markovAdditivePath_tail_le (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    [IsMarkovKernel K] (s : MarkovDriver) {l C : ℝ} (a : ℝ) (n : ℕ)
    (hstep : ∀ s', ∫⁻ y, ENNReal.ofReal (Real.exp (l * centeredReward K s' y)) ∂K s' ≤
      ENNReal.ofReal (Real.exp (C * l ^ 2))) :
    markovAdditivePathMeasure K s {x | a ≤ l * centeredSum K x n} ≤
      ENNReal.ofReal (Real.exp (n * (C * l ^ 2) - a)) := by
  have hf : AEMeasurable (fun x : ℕ → MarkovDriver × ℝ =>
      ENNReal.ofReal (Real.exp (l * centeredSum K x n))) (markovAdditivePathMeasure K s) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_centeredSum K n).const_mul l))).aemeasurable
  have hmark := mul_meas_ge_le_lintegral₀ hf (ENNReal.ofReal (Real.exp a))
  have hsub : {x : ℕ → MarkovDriver × ℝ | a ≤ l * centeredSum K x n} ⊆
      {x | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp (l * centeredSum K x n))} :=
    fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
  have hlint := lintegral_exp_centeredSum_le K s hstep n
  have hpow : ENNReal.ofReal (Real.exp (C * l ^ 2)) ^ n =
      ENNReal.ofReal (Real.exp (n * (C * l ^ 2))) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have h1 : ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp a) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  calc markovAdditivePathMeasure K s {x | a ≤ l * centeredSum K x n}
      = ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp a) *
          markovAdditivePathMeasure K s {x | a ≤ l * centeredSum K x n} := by
        rw [h1, one_mul]
    _ = ENNReal.ofReal (Real.exp (-a)) * (ENNReal.ofReal (Real.exp a) *
          markovAdditivePathMeasure K s {x | a ≤ l * centeredSum K x n}) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp (n * (C * l ^ 2))) := by
        gcongr
        refine le_trans ?_ (hmark.trans (hlint.trans hpow.le))
        gcongr
    _ = ENNReal.ofReal (Real.exp (n * (C * l ^ 2) - a)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf

/-- Eventual two-sided exponential deviation for exactly `n` next rewards, uniformly in the
initial driver. The positive denominator premise permits `P(D,U)=0<P(U,D)`. -/
theorem exists_exp_markovAdditive_deviation
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K]
    (hexp : ∃ t, HasCommonExponentialMoment K t)
    (hpq : 0 < twoStateTransitionProbability K .D .U +
      twoStateTransitionProbability K .U .D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B N, 0 < B ∧ 1 ≤ N ∧ ∀ n ≥ N, ∀ s,
      (markovAdditivePathMeasure K s
        {x | |markovAdditiveSum x n / n - twoStateCenter K| ≥ ε}).toReal ≤
          Real.exp (-B * n) := by
  obtain ⟨l₀, hl₀, C, hC, hmgf⟩ := exists_centeredReward_lintegral_exp_le K hexp hpq
  set M := |recenterGap K| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  set l : ℝ := min l₀ (ε / (4 * (C + 1))) with hldef
  have hl : 0 < l := lt_min hl₀ (by positivity)
  have hll₀ : l ≤ l₀ := min_le_left _ _
  have hCl : C * l ≤ ε / 4 := by
    have h1 : l ≤ ε / (4 * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hup : ∀ s', ∫⁻ y, ENNReal.ofReal (Real.exp (l * centeredReward K s' y)) ∂K s' ≤
      ENNReal.ofReal (Real.exp (C * l ^ 2)) := fun s' =>
    hmgf s' l (by rw [abs_of_pos hl]; exact hll₀)
  have hdown : ∀ s', ∫⁻ y, ENNReal.ofReal (Real.exp (-l * centeredReward K s' y)) ∂K s' ≤
      ENNReal.ofReal (Real.exp (C * (-l) ^ 2)) := fun s' =>
    hmgf s' (-l) (by rw [abs_neg, abs_of_pos hl]; exact hll₀)
  set B : ℝ := l * ε / 8 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (4 * M / ε) (Real.log 2 / B))
  refine ⟨B, N₀ + 1, hB0, by omega, fun n hn s => ?_⟩
  have hnR : (N₀ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
  have hnM : 2 * M ≤ n * ε / 2 := by
    have h1 : 4 * M / ε ≤ n := by linarith [le_max_left (4 * M / ε) (Real.log 2 / B)]
    rw [div_le_iff₀ hε] at h1
    linarith
  have hnB : Real.log 2 ≤ B * n := by
    have h1 : Real.log 2 / B ≤ n := by
      linarith [le_max_right (4 * M / ε) (Real.log 2 / B)]
    rw [div_le_iff₀ hB0] at h1
    linarith
  have hsub :
      {x : ℕ → MarkovDriver × ℝ | |markovAdditiveSum x n / n - twoStateCenter K| ≥ ε} ⊆
        {x | l * (n * ε / 2) ≤ l * centeredSum K x n} ∪
          {x | l * (n * ε / 2) ≤ -l * centeredSum K x n} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have hrel := centeredSum_eq K x n
    have hu1 := abs_le.mp (abs_recenter_le K (x n).1)
    have hu2 := abs_le.mp (abs_recenter_le K (x 0).1)
    have hkey : markovAdditiveSum x n / n - twoStateCenter K =
        (markovAdditiveSum x n - n * twoStateCenter K) / n := by
      field_simp
    rw [hkey, abs_div, abs_of_pos hnpos, ge_iff_le, le_div_iff₀ hnpos] at hx
    rcases le_abs'.mp hx with h | h
    · right
      simp only [Set.mem_ofPred_eq]
      have : n * ε / 2 ≤ -centeredSum K x n := by linarith
      nlinarith
    · left
      simp only [Set.mem_ofPred_eq]
      have : n * ε / 2 ≤ centeredSum K x n := by linarith
      nlinarith
  have hexp_le : Real.exp (n * (C * l ^ 2) - l * (n * ε / 2)) ≤ Real.exp (-(2 * B) * n) := by
    apply Real.exp_le_exp.mpr
    have h1 : n * (C * l ^ 2) ≤ n * l * (ε / 4) := by
      have := mul_le_mul_of_nonneg_left hCl (by positivity : (0 : ℝ) ≤ n * l)
      nlinarith
    rw [hB]
    nlinarith
  have h1 := markovAdditivePath_tail_le K s (l * (n * ε / 2)) n hup
  have h2 := markovAdditivePath_tail_le K s (l * (n * ε / 2)) n hdown
  rw [neg_sq] at h2
  have hmeas : markovAdditivePathMeasure K s
      {x | |markovAdditiveSum x n / n - twoStateCenter K| ≥ ε} ≤
        ENNReal.ofReal (Real.exp (-(2 * B) * n)) +
          ENNReal.ofReal (Real.exp (-(2 * B) * n)) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
      (h1.trans (ENNReal.ofReal_le_ofReal hexp_le))
      (h2.trans (ENNReal.ofReal_le_ofReal hexp_le))))
  have hfin : ENNReal.ofReal (Real.exp (-(2 * B) * n)) +
      ENNReal.ofReal (Real.exp (-(2 * B) * n)) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_mono hfin hmeas).trans ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hsplit : Real.exp (-(2 * B) * n) = Real.exp (-B * n) * Real.exp (-B * n) := by
    rw [← Real.exp_add]
    ring_nf
  have hprod : Real.exp (-B * n) * Real.exp (B * n) = 1 := by
    rw [← Real.exp_add]
    simp
  have htwo : 2 ≤ Real.exp (B * n) := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp (B * n) := Real.exp_le_exp.mpr hnB
  have ha := Real.exp_pos (-B * n)
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left htwo ha.le]

end BGW.Probability.MarkovAdditive
