/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Multitype.TwoType.Basic
public import BGW.Probability.BridgeConvergence.TiltedA2
import BGW.LocallyFinite.ForestWalkLaw
import BGW.LocallyFinite.GenerationLaw
import BGW.LocallyFinite.Normalization
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxForest
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxLimits
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxCoefficients
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxTilted
import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxMoments
import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxEstimates
/-!
The [FerayKortchemski2018] offspring rows, their moments, parametrization, and scale-free
Brownian normalizers.
-/
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open BGW BGW.Skorokhod BGW.LocallyFinite
open BGW.Probability.BridgeConvergence
open scoped ENNReal NNReal Topology BigOperators
namespace BGW.Multitype.TwoType.LongCycleFactorization
/-- The tree kernel `(k+1)^k/(k+1)!`, including its value at zero. -/
private noncomputable def kernel (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ k / (k + 1).factorial
/-- The exponential-tilt parameter `p * exp (-p)`. -/
private noncomputable def tilt (p : ℝ≥0) : ℝ := p * Real.exp (-(p : ℝ))
/-- The untruncated [FerayKortchemski2018] weight of total progeny minus one in a Poisson tree.
At the
critical parameter `p = 1`, the raw weights sum to one but have infinite mean; for `p > 1`,
they form a subprobability row. -/
noncomputable def row (p : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  Real.toNNReal (Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ k *
    (((k : ℝ) + 1) ^ k / (k + 1).factorial))
/-- The real coercion of an [FerayKortchemski2018] weight is its explicit nonnegative expression. -/
theorem coe_row (p : ℝ≥0) (k : ℕ) :
    (row p k : ℝ) = Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial) := by
  apply Real.coe_toNNReal
  positivity
/-- Every weight of a positive Poisson-progeny parameter is positive. -/
theorem row_pos {p : ℝ≥0} (hp : 0 < p) (k : ℕ) : 0 < row p k := by
  change (0 : ℝ) < (row p k : ℝ)
  rw [coe_row]
  positivity
private theorem kernel_pos (k : ℕ) : 0 < kernel k := by
  unfold kernel
  positivity
private theorem poisson_mean (p : ℝ≥0) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂poissonMeasure p) = p := by
  have hs : HasSum (fun k : ℕ => (k : ℝ) * (poissonMeasure p {k}).toReal) p := by
    have h : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) *
        (poissonMeasure p {k + 1}).toReal) p := by
      convert (hasSum_one_poissonMeasure p).mul_left (p : ℝ) using 1
      · funext k
        rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
          Nat.factorial_succ, pow_succ]
        push_cast
        field_simp
      · ring
    simpa using (hasSum_nat_add_iff 1
      (f := fun k : ℕ => (k : ℝ) * (poissonMeasure p {k}).toReal)).mp h
  rw [lintegral_countable', ← ENNReal.ofReal_coe_nnreal, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  congr 1
  funext k
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
private theorem poisson_size_atom (p : ℝ≥0) (k : ℕ) :
    bienaymeLaw (poissonMeasure p) (sizeEvent (k + 1)) = (row p k : ℝ≥0∞) := by
  have he : countBridges (k + 1) = {ω : Fin (k + 1) → ℕ | ∑ i, ω i = k} := by
    ext ω
    simp [countBridges]
  have hmap := congrArg (fun μ : Measure ℕ => μ {k}) (map_sum_poisson_aux p (k + 1))
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hmap
  have h := natCast_mul_bienaymeLaw_sizeEvent_eq_pi (poissonMeasure p) (k + 1)
  rw [he] at h
  rw [show {ω : Fin (k + 1) → ℕ | ∑ i, ω i = k} =
    (fun ω : Fin (k + 1) → ℕ => ∑ i, ω i) ⁻¹' {k} from rfl, hmap] at h
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.coe_ne_top |>.mp
  have hr := congrArg ENNReal.toReal h
  rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  rw [ENNReal.coe_toReal, coe_row]
  push_cast at hr
  apply (mul_right_inj' (by positivity : (k : ℝ) + 1 ≠ 0)).mp
  rw [hr, Nat.factorial_succ, mul_pow, mul_pow, ← Real.exp_nat_mul]
  push_cast
  rw [show -(((k : ℝ) + 1) * p) = -(p : ℝ) + k * -(p : ℝ) by ring,
    Real.exp_add]
  field_simp
private theorem sizeEvent_tsum (p : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, g n * bienaymeLaw (poissonMeasure p) (sizeEvent n)) =
      ∑' t : PlaneTree, g t.size * PlaneTree.weight (fun d => poissonMeasure p {d}) t := by
  rw [← ENNReal.tsum_fiberwise _ PlaneTree.size]
  apply tsum_congr
  intro n
  let fiber : Set PlaneTree := {t | t.size = n}
  change g n * bienaymeLaw (poissonMeasure p) (sizeEvent n) =
    ∑' t : fiber, g t.1.size * PlaneTree.weight (fun d => poissonMeasure p {d}) t.1
  have hf (t : fiber) : t.1.size = n := t.2
  have he : (∑' t : fiber, g t.1.size * PlaneTree.weight (fun d => poissonMeasure p {d}) t.1) =
      ∑' t : fiber, g n * PlaneTree.weight (fun d => poissonMeasure p {d}) t.1 :=
    tsum_congr fun t => congrArg (fun j => g j * PlaneTree.weight _ t.1) (hf t)
  rw [he, ENNReal.tsum_mul_left]
  apply congrArg (g n * ·)
  rw [bienaymeLaw_sizeEvent, tsum_subtype fiber]
  simp only [fiber, Set.indicator_apply, Set.mem_ofPred_eq]
private theorem row_tsum_mul (p : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, g (k + 1) * row p k) =
      ∑' t : PlaneTree, g t.size * PlaneTree.weight (fun d => poissonMeasure p {d}) t := by
  rw [← sizeEvent_tsum]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp [sizeEvent_zero, poisson_size_atom]
private theorem tilt_pos {p : ℝ≥0} (hp : 0 < p) : 0 < tilt p := by
  unfold tilt
  positivity
private theorem tilt_exp_lt_one {p : ℝ≥0} (hp : p < 1) :
    tilt p * Real.exp 1 < 1 := by
  have hp' : (p : ℝ) < 1 := by exact_mod_cast hp
  have h := Real.add_one_lt_exp (x := (p : ℝ) - 1) (sub_ne_zero.mpr hp'.ne)
  have he : (p : ℝ) < Real.exp ((p : ℝ) - 1) := by linarith
  rw [tilt, mul_assoc, ← Real.exp_add, show -(p : ℝ) + 1 = -((p : ℝ) - 1) by ring,
    Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos _)).2 he
private theorem kernel_le_exp (k : ℕ) : kernel k ≤ Real.exp ((k : ℝ) + 1) := by
  unfold kernel
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ) + 1) (by positivity) k
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) h
  have hfac : (0 : ℝ) ≤ k.factorial := by positivity
  nlinarith
private theorem row_le_geom (p : ℝ≥0) (k : ℕ) :
    (row p k : ℝ) ≤ Real.exp 1 * (tilt p * Real.exp 1) ^ k := by
  have he : Real.exp (-(p : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg)
  have htilt : 0 ≤ tilt p := by unfold tilt; positivity
  rw [coe_row]
  change Real.exp (-(p : ℝ)) * tilt p ^ k * kernel k ≤ _
  calc
    _ ≤ 1 * tilt p ^ k * kernel k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (pow_nonneg htilt _))
        (kernel_pos k).le
    _ ≤ 1 * tilt p ^ k * Real.exp ((k : ℝ) + 1) := by gcongr; exact kernel_le_exp k
    _ = _ := by
      rw [Real.exp_add, ← mul_one (k : ℝ), Real.exp_nat_mul, mul_pow]
      ring
private theorem continuous_tilt : Continuous tilt := by
  unfold tilt
  fun_prop
private theorem continuous_row (k : ℕ) : Continuous (fun p => row p k) := by
  unfold row
  fun_prop
/-- The subcritical [FerayKortchemski2018] weights have total mass one. -/
theorem row_prob (p : ℝ≥0) (hp : p < 1) :
    (∑' k : ℕ, (row p k : ℝ≥0∞)) = 1 := by
  have h := tsum_weight_eq_one (poissonMeasure p)
    (by rw [poisson_mean]; exact_mod_cast hp.le) (poisson_not_one_aux p)
  simpa using (row_tsum_mul p (fun _ => 1)).trans (by simpa using h)
private theorem row_size_mean (p : ℝ≥0) (hp : p < 1) :
    (∑' k : ℕ, ((k : ℝ≥0∞) + 1) * row p k) = (1 - (p : ℝ≥0∞))⁻¹ := by
  simpa only [Nat.cast_succ] using
    (row_tsum_mul p (fun n => (n : ℝ≥0∞))).trans (poisson_weight_total_size_aux p hp)
/-- The [FerayKortchemski2018] row has mean `p / (1-p)` on its subcritical range. -/
theorem row_mean (p : ℝ≥0) (hp : p < 1) :
    (∑' k : ℕ, (k : ℝ) * (row p k : ℝ)) = (p : ℝ) / (1 - p) := by
  have he := row_size_mean p hp
  simp_rw [add_mul, one_mul, ENNReal.tsum_add, row_prob p hp] at he
  have hfin : (∑' k : ℕ, (k : ℝ≥0∞) * row p k) ≠ ⊤ := by
    intro htop
    simp only [htop, top_add] at he
    exact (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by exact_mod_cast hp)).ne') he.symm
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hfin ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (by exact_mod_cast hp.le) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.coe_toReal, ENNReal.tsum_toReal_eq
      (fun k => ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at hr
  rw [eq_sub_of_add_eq hr]
  have hpR : (p : ℝ) < 1 := by exact_mod_cast hp
  field_simp
  ring
/-- The subcritical atom constructor underlying the totalized [FerayKortchemski2018] PMF. -/
private noncomputable def subcriticalRowPMF (p : ℝ≥0) (hp : p < 1) : PMF ℕ :=
  ⟨fun k => (row p k : ℝ≥0∞), ENNReal.summable.hasSum_iff.mpr (row_prob p hp)⟩
/-- The [FerayKortchemski2018] row as a PMF, totalized by `PMF.pure 0` for `p >= 1`. -/
@[no_expose] noncomputable def rowPMF (p : ℝ≥0) : PMF ℕ :=
  if hp : p < 1 then subcriticalRowPMF p hp else PMF.pure 0
/-- The totalized PMF agrees with the subcritical atom constructor for `p < 1`. -/
private theorem rowPMF_eq_subcritical (p : ℝ≥0) (hp : p < 1) :
    rowPMF p = subcriticalRowPMF p hp := by
  simp only [rowPMF, dite_eq_left hp]
/-- On the subcritical range, the PMF atoms are exactly the [FerayKortchemski2018] weights. -/
theorem rowPMF_apply (p : ℝ≥0) (hp : p < 1) (k : ℕ) :
    rowPMF p k = (row p k : ℝ≥0∞) := by
  rw [rowPMF_eq_subcritical p hp]
  rfl
/-- For a non-subcritical parameter, the totalized [FerayKortchemski2018] PMF is the point mass
at zero. -/
theorem rowPMF_of_one_le {p : ℝ≥0} (hp : 1 ≤ p) :
    rowPMF p = PMF.pure 0 := by
  simp only [rowPMF, dite_eq_right (not_lt_of_ge hp)]
private theorem rowPMF_real (p : ℝ≥0) (hp : p < 1) (k : ℕ) :
    (rowPMF p k).toReal = (row p k : ℝ) := by
  rw [rowPMF_apply p hp]
  exact ENNReal.coe_toReal _
private theorem rowPMF_pos {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    0 < rowPMF p k := by
  rw [rowPMF_apply p hp1]
  exact ENNReal.coe_pos.mpr (row_pos hp0 k)
/-- The PMF has the same mean as the underlying row on its subcritical range. -/
theorem rowPMF_mean (p : ℝ≥0) (hp : p < 1) :
    stepMean (rowPMF p) = (p : ℝ) / (1 - p) := by
  unfold stepMean
  simpa only [rowPMF_real p hp] using row_mean p hp
private theorem row_summable (p : ℝ≥0) (hp : p < 1) :
    Summable (fun k => (row p k : ℝ)) :=
  ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by rw [row_prob p hp]; simp)
private theorem row_exp_summable (p : ℝ≥0) (θ : ℝ)
    (hθ : Real.exp θ * (tilt p * Real.exp 1) < 1) :
    Summable (fun k : ℕ => Real.exp (θ * (k : ℝ)) * (row p k : ℝ)) := by
  have hq : 0 ≤ Real.exp θ * (tilt p * Real.exp 1) := by unfold tilt; positivity
  apply ((summable_geometric_of_lt_one hq hθ).mul_left (Real.exp 1)).of_nonneg_of_le
    (fun _ => by positivity)
  intro k
  calc
    _ ≤ Real.exp (θ * (k : ℝ)) * (Real.exp 1 * (tilt p * Real.exp 1) ^ k) :=
      mul_le_mul_of_nonneg_left (row_le_geom p k) (Real.exp_pos _).le
    _ = _ := by rw [mul_comm θ, Real.exp_nat_mul, mul_pow]; ring
private theorem row_hasExp (p : ℝ≥0) (hp : p < 1) :
    ∃ η : ℝ, HasExponentialMomentNeighborhood (rowPMF p) η := by
  have hc : Continuous (fun x : ℝ => Real.exp x * (tilt p * Real.exp 1)) := by fun_prop
  have hsmall : ∀ᶠ x : ℝ in 𝓝 0, Real.exp x * (tilt p * Real.exp 1) < 1 := by
    exact (hc.tendsto 0).eventually_lt_const (by simpa using tilt_exp_lt_one hp)
  rcases Metric.eventually_nhds_iff.mp hsmall with ⟨r, hr, hsmall⟩
  refine ⟨r / 2, half_pos hr, fun θ hθ => ?_⟩
  have hh := hsmall (show dist θ 0 < r by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  simpa only [rowPMF_real p hp] using row_exp_summable p θ hh
/-- Every fixed natural power is integrable against a subcritical [FerayKortchemski2018] PMF. -/
theorem row_pow_integrable (p : ℝ≥0) (hp : p < 1) (d : ℕ) :
    Integrable (fun k : ℕ => (k : ℝ) ^ d) (rowPMF p).toMeasure := by
  obtain ⟨η, hη, hs⟩ := row_hasExp p hp
  rw [integrable_pmf_iff]
  apply ((hs η ⟨by linarith, le_rfl⟩).mul_left (polynomialExpFactor d η)).of_nonneg_of_le
    (fun _ => by positivity)
  intro k
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (rowPMF p k).toReal * (polynomialExpFactor d η * Real.exp (η * k)) :=
      mul_le_mul_of_nonneg_left (polynomial_mul_exp_le d hη k) ENNReal.toReal_nonneg
    _ = _ := by ring
/-- The totalized second-moment variance of a [FerayKortchemski2018] row. It is zero at `p = 0`
and for
`p ≥ 1`. -/
noncomputable def variance (p : ℝ≥0) : ℝ := stepVariance (rowPMF p)
private theorem row_central_eq (p : ℝ≥0) (hp : p < 1) :
    stepCentralVariance (rowPMF p) = stepVariance (rowPMF p) := by
  rw [stepCentralVariance_eq _ (row_pow_integrable p hp 1) (row_pow_integrable p hp 2),
    stepRawMoment_two, stepVariance]
/-- Positive subcritical [FerayKortchemski2018] rows have positive variance. -/
theorem variance_pos {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < variance p := by
  unfold variance
  rw [← row_central_eq p hp1, stepCentralVariance, stepRealMeasure,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have hiX : Integrable (fun k : ℕ => (k : ℝ)) (rowPMF p).toMeasure := by
    simpa using row_pow_integrable p hp1 1
  have hi : Integrable (fun k : ℕ => ((k : ℝ) - stepMean (rowPMF p)) ^ 2)
      (rowPMF p).toMeasure := by
    convert ((row_pow_integrable p hp1 2).sub
      (hiX.const_mul (2 * stepMean (rowPMF p)))).add
      (integrable_const (stepMean (rowPMF p) ^ 2)) using 1
    ext k
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  apply (integral_pos_iff_support_of_nonneg (fun k => sq_nonneg _) hi).2
  have h0 : {0} ⊆ Function.support
      (fun k : ℕ => ((k : ℝ) - stepMean (rowPMF p)) ^ 2) := by
    rintro k (rfl : k = 0)
    rw [Function.mem_support, Nat.cast_zero, zero_sub, neg_sq, rowPMF_mean p hp1]
    have hp1' : (p : ℝ) < 1 := by exact_mod_cast hp1
    positivity
  apply lt_of_lt_of_le ?_ (measure_mono h0)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact rowPMF_pos hp0 hp1 0
private theorem row_moment_summable (p : ℝ≥0) (hp : p < 1) (d : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ d * (row p k : ℝ)) := by
  have h := row_pow_integrable p hp d
  rw [integrable_pmf_iff] at h
  apply h.congr
  intro k
  rw [rowPMF_real p hp, Real.norm_of_nonneg (by positivity)]
  ring
private theorem row_size_two_summable (p : ℝ≥0) (hp : p < 1) :
    Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ 2 * (row p k : ℝ)) := by
  have h0 : Summable (fun k : ℕ => (row p k : ℝ)) := by
    simpa using row_moment_summable p hp 0
  have h1 := row_moment_summable p hp 1
  have h2 := row_moment_summable p hp 2
  convert (h2.add (h1.mul_left 2)).add h0 using 1
  funext k
  push_cast
  ring
private theorem poisson_tree_second_ne_top (p : ℝ≥0) (hp : p < 1) :
    (∑' t : PlaneTree, (t.size : ℝ≥0∞) ^ 2 *
      PlaneTree.weight (fun d => poissonMeasure p {d}) t) ≠ ⊤ := by
  rw [← row_tsum_mul p (fun n => (n : ℝ≥0∞) ^ 2)]
  have hs := row_size_two_summable p hp
  have heq : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ≥0∞) ^ 2) * (row p k : ℝ≥0∞)) =
      ENNReal.ofReal (∑' k : ℕ, (((k + 1 : ℕ) : ℝ)) ^ 2 * (row p k : ℝ)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    apply tsum_congr
    intro k
    rw [ENNReal.ofReal_mul' (show 0 ≤ (row p k : ℝ) by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
    norm_cast
  rw [heq]
  exact ENNReal.ofReal_ne_top
private theorem poisson_tree_second_recurrence (p : ℝ≥0) (hp : p < 1) :
    (∑' t : PlaneTree, (t.size : ℝ≥0∞) ^ 2 *
      PlaneTree.weight (fun d => poissonMeasure p {d}) t) =
      1 + 2 * (p : ℝ≥0∞) *
        (∑' t : PlaneTree, (t.size : ℝ≥0∞) *
          PlaneTree.weight (fun d => poissonMeasure p {d}) t) +
        ((p : ℝ≥0∞) * (∑' t : PlaneTree, (t.size : ℝ≥0∞) ^ 2 *
          PlaneTree.weight (fun d => poissonMeasure p {d}) t) +
        (p : ℝ≥0∞) ^ 2 *
          (∑' t : PlaneTree, (t.size : ℝ≥0∞) *
            PlaneTree.weight (fun d => poissonMeasure p {d}) t) ^ 2) := by
  have hprob := tsum_weight_eq_one (poissonMeasure p)
    (by rw [poisson_mean]; exact_mod_cast hp.le) (poisson_not_one_aux p)
  exact poisson_tree_second_recurrence_aux p (by simpa using hprob)
/-- The subcritical [FerayKortchemski2018] variance has the explicit Poisson-tree closed form. -/
theorem variance_eq {p : ℝ≥0} (hp : p < 1) :
    variance p = (p : ℝ) / (1 - (p : ℝ)) ^ 3 := by
  have hpE : (p : ℝ≥0∞) < 1 := by exact_mod_cast hp
  have hpR : (p : ℝ) < 1 := by exact_mod_cast hp
  have hM1 := poisson_weight_total_size_aux p hp
  have hM2fin := poisson_tree_second_ne_top p hp
  have hrec := poisson_tree_second_recurrence p hp
  rw [hM1] at hrec
  have hinv : (1 - (p : ℝ≥0∞))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hpE).ne'
  have hreal := congrArg ENNReal.toReal hrec
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_one,
    ENNReal.coe_toReal, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le hpE.le ENNReal.one_ne_top, ENNReal.toReal_one] at hreal
  have hs0 : Summable (fun k : ℕ => (row p k : ℝ)) := by
    simpa using row_moment_summable p hp 0
  have hs1 := row_moment_summable p hp 1
  simp only [pow_one] at hs1
  have hs2 := row_moment_summable p hp 2
  have hmass : (∑' k : ℕ, (row p k : ℝ)) = 1 := by
    have h := congrArg ENNReal.toReal (row_prob p hp)
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top)] at h
    simpa using h
  have hM2 : (∑' t : PlaneTree, (t.size : ℝ≥0∞) ^ 2 *
      PlaneTree.weight (fun d => poissonMeasure p {d}) t) =
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ≥0∞) ^ 2) * row p k :=
    (row_tsum_mul p (fun n => (n : ℝ≥0∞) ^ 2)).symm
  rw [hM2, ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (by simp)
    ENNReal.coe_ne_top)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    Nat.cast_add, Nat.cast_one, ENNReal.coe_toReal] at hreal
  have hexpand : (∑' k : ℕ, (((k : ℝ≥0∞) + 1).toReal) ^ 2 * (row p k : ℝ)) =
      (∑' k : ℕ, (k : ℝ) ^ 2 * (row p k : ℝ)) +
        2 * (∑' k : ℕ, (k : ℝ) * (row p k : ℝ)) + 1 := by
    rw [← hmass]
    calc
      _ = ∑' k : ℕ, (((k : ℝ) ^ 2 * (row p k : ℝ) +
          2 * ((k : ℝ) * (row p k : ℝ))) + (row p k : ℝ)) := by
        apply tsum_congr
        intro k
        rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_one,
          ENNReal.toReal_natCast]
        ring_nf
      _ = _ := by
        rw [(hs2.add (hs1.mul_left 2)).tsum_add hs0, hs2.tsum_add (hs1.mul_left 2),
          tsum_mul_left]
  rw [hexpand] at hreal
  unfold variance stepVariance stepSecondMoment
  rw [rowPMF_mean p hp]
  rw [row_mean p hp] at hreal
  norm_num at hreal
  simp only [rowPMF_real p hp]
  have hden : (1 - (p : ℝ)) ≠ 0 := by linarith
  field_simp [hden] at hreal ⊢
  nlinarith
/-- The opposite-colour fraction parametrizing the two actual [FerayKortchemski2018] rows. At
`(0,0)` both
parameters are zero; if exactly one count is zero, the two parameters are zero and one. -/
noncomputable def parameter (N A : ℕ) : VertexType → ℝ≥0
  | .even => (A : ℝ≥0) / (N + A : ℕ)
  | .odd => (N : ℝ≥0) / (N + A : ℕ)
/-- Both actual [FerayKortchemski2018] parameters are positive when both colour counts are
positive. -/
theorem parameter_pos {N A : ℕ} (hN : 0 < N) (hA : 0 < A) (c : VertexType) :
    0 < parameter N A c := by
  cases c <;> unfold parameter <;> positivity
/-- Both actual [FerayKortchemski2018] parameters are subcritical when both colour counts are
positive. -/
theorem parameter_lt_one {N A : ℕ} (hN : 0 < N) (hA : 0 < A) (c : VertexType) :
    parameter N A c < 1 := by
  cases c <;> unfold parameter <;> apply (div_lt_one (by positivity)).2
  · exact_mod_cast (show A < N + A by omega)
  · exact_mod_cast (show N < N + A by omega)
/-- The actual offspring rows for `N` black and `A` white vertices. -/
noncomputable def rows (N A : ℕ) (c : VertexType) : ℕ → ℝ≥0 :=
  row (parameter N A c)
/-- The prescribed means from [FerayKortchemski2018], `lem:exist`(i). -/
theorem rows_mean {N A : ℕ} (hN : 0 < N) (hA : 0 < A) :
    (∑' k : ℕ, (k : ℝ) * (rows N A .even k : ℝ)) = (A : ℝ) / N ∧
    (∑' k : ℕ, (k : ℝ) * (rows N A .odd k : ℝ)) = (N : ℝ) / A := by
  unfold rows
  rw [row_mean _ (parameter_lt_one hN hA .even),
    row_mean _ (parameter_lt_one hN hA .odd)]
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  simp only [parameter, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add]
  have hd := (add_pos hn ha).ne'
  have h₁ : 1 - (A : ℝ) / (N + A) = N / (N + A) := by field_simp; ring
  have h₂ : 1 - (N : ℝ) / (N + A) = A / (N + A) := by field_simp; ring
  rw [h₁, h₂, div_div_div_cancel_right₀ hd, div_div_div_cancel_right₀ hd]
  exact ⟨rfl, rfl⟩
private theorem row_prob_of_le_one (p : ℝ≥0) (hp : p ≤ 1) :
    (∑' k : ℕ, (row p k : ℝ≥0∞)) = 1 := by
  have h := tsum_weight_eq_one (poissonMeasure p)
    (by rw [poisson_mean]; exact_mod_cast hp) (poisson_not_one_aux p)
  simpa using (row_tsum_mul p (fun _ => 1)).trans (by simpa using h)
private theorem row_summable_of_le_one (p : ℝ≥0) (hp : p ≤ 1) :
    Summable (fun k : ℕ => (row p k : ℝ)) :=
  ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by rw [row_prob_of_le_one p hp]; simp)
private theorem row_hasSum_of_le_one (p : ℝ≥0) (hp : p ≤ 1) :
    HasSum (fun k : ℕ => (row p k : ℝ)) 1 := by
  convert (row_summable_of_le_one p hp).hasSum using 1
  have h := congrArg ENNReal.toReal (row_prob_of_le_one p hp)
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.coe_ne_top)] at h
  simpa using h.symm
private theorem critical_mean_not_summable {a b : ℝ}
    (hs : HasSum (fun k : ℕ => a * b ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial)) 1)
    (hm : Summable (fun k : ℕ => (k : ℝ) * (a * b ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial))))
    (ha1 : a = Real.exp (-1)) (hb1 : b = 1 * Real.exp (-1)) : False := by
  have hrow (k : ℕ) : a * b ^ k * (((k : ℝ) + 1) ^ k / (k + 1).factorial) =
      (row 1 k : ℝ) := by
    rw [ha1, hb1, coe_row]
    norm_num
  have hs1 : Summable (fun k : ℕ => (row 1 k : ℝ)) := by
    apply hs.summable.congr
    intro k
    exact hrow k
  have hm1 : Summable (fun k : ℕ => (k : ℝ) * (row 1 k : ℝ)) := by
    apply hm.congr
    intro k
    rw [hrow k]
  have hsize : Summable (fun k : ℕ => ((k : ℝ) + 1) * (row 1 k : ℝ)) := by
    convert hm1.add hs1 using 1
    funext k
    ring
  have hfin : (∑' t : PlaneTree, (t.size : ℝ≥0∞) *
      PlaneTree.weight (fun d => poissonMeasure 1 {d}) t) ≠ ⊤ := by
    rw [← row_tsum_mul 1 (fun n => (n : ℝ≥0∞))]
    have h : (∑' k : ℕ, ((((k : ℝ≥0) + 1) * row 1 k : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr (by
      simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_one] using hsize)
    simpa only [Nat.cast_add, Nat.cast_one, ENNReal.coe_mul, ENNReal.coe_add,
      ENNReal.coe_natCast, ENNReal.coe_one] using h
  have hprob := row_prob_of_le_one 1 le_rfl
  have htreeprob := tsum_weight_eq_one (poissonMeasure (1 : ℝ≥0))
    (by rw [poisson_mean]; exact_mod_cast (le_refl (1 : ℝ≥0))) (poisson_not_one_aux 1)
  have hrec := weightedTree_first_recurrence
    (fun t => PlaneTree.weight (fun d => poissonMeasure (1 : ℝ≥0) {d}) t)
    (poissonMeasure 1) rfl (by simpa using htreeprob)
  simp_rw [mul_add, mul_one] at hrec
  rw [ENNReal.tsum_add, poisson_tsum_one] at hrec
  have heq : (∑' k : ℕ, poissonMeasure 1 {k} *
      (k * ∑' t : PlaneTree, (t.size : ℝ≥0∞) *
        PlaneTree.weight (fun d => poissonMeasure 1 {d}) t)) =
      ∑' t : PlaneTree, (t.size : ℝ≥0∞) *
        PlaneTree.weight (fun d => poissonMeasure 1 {d}) t := by
    calc
      _ = ∑' k : ℕ, (poissonMeasure 1 {k} * (k : ℝ≥0∞)) *
          ∑' t : PlaneTree, (t.size : ℝ≥0∞) *
            PlaneTree.weight (fun d => poissonMeasure 1 {d}) t :=
        tsum_congr fun k => by ring
      _ = (∑' k : ℕ, poissonMeasure 1 {k} * (k : ℝ≥0∞)) *
          ∑' t : PlaneTree, (t.size : ℝ≥0∞) *
            PlaneTree.weight (fun d => poissonMeasure 1 {d}) t :=
        ENNReal.tsum_mul_right
      _ = _ := by
        rw [show (∑' k : ℕ, poissonMeasure 1 {k} * (k : ℝ≥0∞)) =
          ∑' k : ℕ, (k : ℝ≥0∞) * poissonMeasure 1 {k} from
          tsum_congr fun k => mul_comm _ _, poisson_tsum_mean]
        simp
  rw [heq] at hrec
  have hr := congrArg ENNReal.toReal hrec
  rw [ENNReal.toReal_add (by simp) hfin, ENNReal.toReal_one] at hr
  linarith
/-- A normalized positive row with summable first moment has a unique Poisson tilt. -/
theorem eq_poisson_of_row_prob {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : HasSum (fun k : ℕ => a * b ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial)) 1)
    (hm : Summable (fun k : ℕ => (k : ℝ) * (a * b ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial)))) :
    ∃! p : ℝ≥0, 0 < p ∧ p < 1 ∧
      a = Real.exp (-(p : ℝ)) ∧ b = (p : ℝ) * Real.exp (-(p : ℝ)) := by
  have hble : b ≤ Real.exp (-1) := summable_borel_le_exp_neg_one ha hb hs.summable
  have hcont : Continuous (fun x : ℝ => x * Real.exp (-x)) := by fun_prop
  obtain ⟨x, hx, hbx⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show b ∈ Set.Icc (0 * Real.exp (-0)) (1 * Real.exp (-1)) by
      constructor
      · simpa using hb.le
      · simpa using hble)
  have hx0 : 0 < x := by
    have hxne : x ≠ 0 := by
      intro hzero
      subst x
      simp at hbx
      exact hb.ne' hbx.symm
    exact lt_of_le_of_ne hx.1 (Ne.symm hxne)
  let p : ℝ≥0 := Real.toNNReal x
  have hp (h : 0 ≤ x) : (p : ℝ) = x := Real.coe_toNNReal x h
  have hp0 : 0 < p := Real.toNNReal_pos.mpr hx0
  have hp1le : p ≤ 1 := by
    apply (NNReal.coe_le_coe).mp
    rw [hp hx.1]
    exact_mod_cast hx.2
  have hbtilt : tilt p = b := by
    unfold tilt
    rw [hp hx.1]
    exact hbx
  have hrow := row_hasSum_of_le_one p hp1le
  have hrow' : HasSum (fun k : ℕ => Real.exp (-(p : ℝ)) * b ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial)) 1 := by
    simpa only [coe_row, ← hbtilt, tilt] using hrow
  have hsa : HasSum (fun k : ℕ => b ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial)) (a⁻¹) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul, mul_one] using hs.mul_left a⁻¹
  have hsp : HasSum (fun k : ℕ => b ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial)) ((Real.exp (-(p : ℝ)))⁻¹) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul, mul_one] using
      hrow'.mul_left (Real.exp (-(p : ℝ)))⁻¹
  have haeq : a = Real.exp (-(p : ℝ)) := inv_inj.mp (hsa.unique hsp)
  have hlt : p < 1 := by
    by_contra! hn
    have heq : p = 1 := le_antisymm hp1le hn
    exact critical_mean_not_summable hs hm (by simpa [heq] using haeq)
      (by simpa [heq, tilt] using hbtilt.symm)
  refine ⟨p, ⟨hp0, hlt, haeq, hbtilt.symm⟩, ?_⟩
  intro q hq
  apply NNReal.eq
  have he : Real.exp (-(q : ℝ)) = Real.exp (-(p : ℝ)) := hq.2.2.1.symm.trans haeq
  exact neg_injective (Real.exp_injective he)
/-- Unique positive subcritical parameters with the two prescribed colour means. -/
theorem exists_unique_params {N A : ℕ} (hN : 0 < N) (hA : 0 < A) :
    ∃! p : VertexType → ℝ≥0,
      (∀ c, 0 < p c ∧ p c < 1) ∧
      (∑' k : ℕ, (k : ℝ) * (row (p .even) k : ℝ)) = (A : ℝ) / N ∧
      (∑' k : ℕ, (k : ℝ) * (row (p .odd) k : ℝ)) = (N : ℝ) / A := by
  refine ⟨parameter N A, ⟨fun c => ⟨parameter_pos hN hA c, parameter_lt_one hN hA c⟩,
    rows_mean hN hA⟩, ?_⟩
  rintro p ⟨hp, hpe, hpo⟩
  have solve (q : ℝ≥0) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hq : q < 1)
      (h : (q : ℝ) / (1 - (q : ℝ)) = (y : ℝ) / x) :
      (q : ℝ) = (y : ℝ) / ((x : ℝ) + y) := by
    have hx0 : (x : ℝ) ≠ 0 := by positivity
    have hqx : (q : ℝ) < 1 := by exact_mod_cast hq
    have hd : 1 - (q : ℝ) ≠ 0 := by linarith
    rw [div_eq_div_iff hd hx0] at h
    field_simp
    nlinarith
  funext c
  cases c
  · apply NNReal.eq
    have hm := row_mean (p .even) (hp .even).2
    rw [hpe] at hm
    simpa only [parameter, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add]
      using solve (p .even) N A hN hA (hp .even).2 hm.symm
  · apply NNReal.eq
    have hm := row_mean (p .odd) (hp .odd).2
    rw [hpo] at hm
    simpa only [parameter, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add,
      add_comm]
      using solve (p .odd) A N hA hN (hp .odd).2 hm.symm
/-- The unique source coefficient pairs have Poisson parameters `parameter N A`. -/
theorem row_coefficients_eq_parameter {N A : ℕ} (hN : 0 < N) (hA : 0 < A)
    {ab : VertexType → ℝ × ℝ}
    (hpos : ∀ c, 0 < (ab c).1 ∧ 0 < (ab c).2)
    (hs : ∀ c, HasSum (fun k : ℕ => (ab c).1 * (ab c).2 ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial)) 1)
    (hm : ∀ c, Summable (fun k : ℕ => (k : ℝ) * ((ab c).1 * (ab c).2 ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial))))
    (hmean : (∑' k : ℕ, (k : ℝ) * ((ab .even).1 * (ab .even).2 ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial))) = (A : ℝ) / N ∧
      (∑' k : ℕ, (k : ℝ) * ((ab .odd).1 * (ab .odd).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial))) = (N : ℝ) / A) :
    ∀ c, (ab c).1 = Real.exp (-(parameter N A c : ℝ)) ∧
      (ab c).2 = (parameter N A c : ℝ) * Real.exp (-(parameter N A c : ℝ)) := by
  classical
  choose p hp using fun c => (eq_poisson_of_row_prob (hpos c).1 (hpos c).2 (hs c) (hm c)).exists
  have hterm (c : VertexType) (k : ℕ) : (k : ℝ) * (row (p c) k : ℝ) =
      (k : ℝ) * ((ab c).1 * (ab c).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial)) := by
    rw [coe_row, ← (hp c).2.2.2, ← (hp c).2.2.1]
  have hpe : (∑' k : ℕ, (k : ℝ) * (row (p .even) k : ℝ)) = (A : ℝ) / N :=
    (tsum_congr (hterm .even)).trans hmean.1
  have hpo : (∑' k : ℕ, (k : ℝ) * (row (p .odd) k : ℝ)) = (N : ℝ) / A :=
    (tsum_congr (hterm .odd)).trans hmean.2
  have heq : p = parameter N A := by
    symm
    apply (exists_unique_params hN hA).unique
    · exact ⟨fun c => ⟨parameter_pos hN hA c, parameter_lt_one hN hA c⟩,
        rows_mean hN hA⟩
    · exact ⟨fun c => ⟨(hp c).1, (hp c).2.1⟩, hpe, hpo⟩
  rw [← heq]
  exact fun c => ⟨(hp c).2.2.1, (hp c).2.2.2⟩
/-- The source-facing positive coefficient pairs are unique for the two prescribed means.
This is the coefficient-pair form of [FerayKortchemski2018], `lem:exist`(i). -/
theorem exists_unique_row_coefficients {N A : ℕ} (hN : 0 < N) (hA : 0 < A) :
    ∃! ab : VertexType → ℝ × ℝ,
      (∀ c, 0 < (ab c).1 ∧ 0 < (ab c).2) ∧
      (∀ c, HasSum (fun k : ℕ => (ab c).1 * (ab c).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial)) 1) ∧
      (∀ c, Summable (fun k : ℕ => (k : ℝ) * ((ab c).1 * (ab c).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial)))) ∧
      (∑' k : ℕ, (k : ℝ) * ((ab .even).1 * (ab .even).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial))) = (A : ℝ) / N ∧
      (∑' k : ℕ, (k : ℝ) * ((ab .odd).1 * (ab .odd).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial))) = (N : ℝ) / A := by
  let ab : VertexType → ℝ × ℝ := fun c =>
    (Real.exp (-(parameter N A c : ℝ)),
      (parameter N A c : ℝ) * Real.exp (-(parameter N A c : ℝ)))
  have hpos : ∀ c, 0 < (ab c).1 ∧ 0 < (ab c).2 := by
    intro c
    refine ⟨Real.exp_pos _, mul_pos ?_ (Real.exp_pos _)⟩
    exact_mod_cast parameter_pos hN hA c
  have hs : ∀ c, HasSum (fun k : ℕ => (ab c).1 * (ab c).2 ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial)) 1 := by
    intro c
    simpa only [ab, coe_row] using
      row_hasSum_of_le_one (parameter N A c) (parameter_lt_one hN hA c).le
  have hm : ∀ c, Summable (fun k : ℕ => (k : ℝ) * ((ab c).1 * (ab c).2 ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial))) := by
    intro c
    simpa only [ab, coe_row, pow_one] using
      row_moment_summable (parameter N A c) (parameter_lt_one hN hA c) 1
  have hmean : (∑' k : ℕ, (k : ℝ) * ((ab .even).1 * (ab .even).2 ^ k *
      (((k : ℝ) + 1) ^ k / (k + 1).factorial))) = (A : ℝ) / N ∧
      (∑' k : ℕ, (k : ℝ) * ((ab .odd).1 * (ab .odd).2 ^ k *
        (((k : ℝ) + 1) ^ k / (k + 1).factorial))) = (N : ℝ) / A := by
    simpa only [ab, rows, coe_row] using rows_mean hN hA
  refine ⟨ab, ⟨hpos, hs, hm, hmean⟩, ?_⟩
  rintro z ⟨hzpos, hzs, hzm, hzmean⟩
  funext c
  have he := row_coefficients_eq_parameter hN hA hzpos hzs hzm hzmean c
  exact Prod.ext he.1 he.2
/-- The limiting parameters when `K/m -> gamma` and both colours have positive proportion.
Both branches use `Real.toNNReal`, clipping negative arguments to zero outside `0 < gamma < 1`. -/
noncomputable def limitingParameter (γ : ℝ) : VertexType → ℝ≥0
  | .even => Real.toNNReal γ
  | .odd => Real.toNNReal (1 - γ)
/-- The limiting offspring rows in the positive-proportion Brownian regime. -/
noncomputable def limitingRows (γ : ℝ) (c : VertexType) : ℕ → ℝ≥0 :=
  row (limitingParameter γ c)
/-- The limiting rows have the reciprocal critical means prescribed by `gamma`. -/
theorem limitingRows_mean {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∑' k : ℕ, (k : ℝ) * (limitingRows γ .even k : ℝ)) = γ / (1 - γ) ∧
    (∑' k : ℕ, (k : ℝ) * (limitingRows γ .odd k : ℝ)) = (1 - γ) / γ := by
  have hlt (c : VertexType) : limitingParameter γ c < 1 := by
    change ((limitingParameter γ c : ℝ≥0) : ℝ) < 1
    cases c <;> simp [limitingParameter, hγ0.le, sub_nonneg.mpr hγ1.le] <;> linarith
  unfold limitingRows
  rw [row_mean _ (hlt .even), row_mean _ (hlt .odd)]
  simp only [limitingParameter, Real.coe_toNNReal _ hγ0.le,
    Real.coe_toNNReal _ (sub_nonneg.mpr hγ1.le)]
  constructor <;> simp
private theorem limitingParameter_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (c : VertexType) : 0 < limitingParameter γ c := by
  cases c <;> apply Real.toNNReal_pos.mpr <;> linarith
/-- Fixed-atom convergence of the actual rows under `K/m -> gamma`, `0 < gamma < 1`. -/
theorem tendsto_rows_of_ratio (m K : ℕ → ℕ) {γ : ℝ}
    (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (c : VertexType) (k : ℕ) :
    Tendsto (fun n => rows (m n - K n) (K n + 1) c k) atTop
      (𝓝 (limitingRows γ c k)) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_K_lt m K hm hratio hγ1)
  let m' : ℕ → ℕ := fun n => if n₀ ≤ n then m n else K n + 1
  have hKm' : ∀ n, K n < m' n := by
    intro n
    dsimp [m']
    split_ifs with hn
    · exact hn₀ n hn
    · omega
  have heq : ∀ᶠ n in atTop, m' n = m n := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [m', hn]
  have hm' : Tendsto m' atTop atTop := hm.congr' (by
    filter_upwards [heq] with n hn
    exact hn.symm)
  have hratio' : Tendsto (fun n => (K n : ℝ) / m' n) atTop (𝓝 γ) := by
    apply hratio.congr'
    filter_upwards [heq] with n hn
    rw [hn]
  have hp : Tendsto (fun j => parameter (m' j - K j) (K j + 1) c) atTop
      (𝓝 (limitingParameter γ c)) := by
    cases c
    · simpa only [parameter, limitingParameter] using
        tendsto_parameter_aux m' K hKm' hm' hγ0 hγ1 hratio' .even
    · simpa only [parameter, limitingParameter] using
        tendsto_parameter_aux m' K hKm' hm' hγ0 hγ1 hratio' .odd
  have hrows := (continuous_row k).tendsto (limitingParameter γ c) |>.comp hp
  apply hrows.congr'
  filter_upwards [heq] with n hn
  simp only [Function.comp_apply, rows]
  rw [hn]
/-- The black-walk scale `$D^\bullet_{m,m-K}$`, namely `sqrt(varblack * N)`. Natural
subtraction makes it vanish for `K ≥ m`. -/
noncomputable def Dbullet (m K : ℕ) : ℝ :=
  Real.sqrt (variance (parameter (m - K) (K + 1) .even) * ((m - K : ℕ) : ℝ))
/-- The white-walk scale `sqrt(varwhite * K)`. It vanishes at `K = 0`, and natural
subtraction makes both walk scales vanish for `K ≥ m`. -/
noncomputable def Dcirc (m K : ℕ) : ℝ :=
  Real.sqrt (variance (parameter (m - K) (K + 1) .odd) * (K : ℝ))
/-- The limit of `N * Dbullet / (A * Dcirc)` in the positive-proportion regime, totalized
to zero outside `0 < gamma < 1`. -/
noncomputable def alpha (γ : ℝ) : ℝ :=
  ((1 - γ) / γ) *
    Real.sqrt ((variance (limitingParameter γ .even) * (1 - γ)) /
      (variance (limitingParameter γ .odd) * γ))
/-- In the positive-proportion regime, `alpha` has its explicit square-root form. -/
theorem alpha_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    alpha γ = Real.sqrt (γ / (1 - γ)) := by
  have hlt (c : VertexType) : limitingParameter γ c < 1 := by
    change ((limitingParameter γ c : ℝ≥0) : ℝ) < 1
    cases c <;> simp [limitingParameter, hγ0.le, sub_nonneg.mpr hγ1.le] <;> linarith
  have hγsub : 0 < 1 - γ := sub_pos.mpr hγ1
  have ha : 0 ≤ alpha γ := by unfold alpha; positivity
  rw [← Real.sqrt_sq ha]
  congr 1
  unfold alpha
  rw [variance_eq (hlt .even), variance_eq (hlt .odd)]
  simp only [limitingParameter, Real.coe_toNNReal _ hγ0.le,
    Real.coe_toNNReal _ (sub_nonneg.mpr hγ1.le), sub_sub_cancel]
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤
    ((γ / (1 - γ) ^ 3 * (1 - γ)) / (((1 - γ) / γ ^ 3) * γ)))]
  field_simp [ne_of_gt hγ0, sub_ne_zero.mpr (ne_of_lt hγ1)]
private theorem Dbullet_sq {m K : ℕ} (hKm : K < m) :
    Dbullet m K ^ 2 =
      (((K + 1 : ℕ) : ℝ) * (((m - K : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ)) ^ 2) /
        ((m - K : ℕ) : ℝ) ^ 2 := by
  have hN : 0 < m - K := by omega
  have hA : 0 < K + 1 := by omega
  have hp := parameter_lt_one hN hA .even
  have hv : 0 ≤ variance (parameter (m - K) (K + 1) .even) := by
    rw [variance_eq hp]
    have : ((parameter (m - K) (K + 1) .even : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hp
    positivity
  rw [Dbullet, Real.sq_sqrt (mul_nonneg hv (Nat.cast_nonneg _)), variance_eq hp]
  simp only [parameter, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add]
  have hn : (0 : ℝ) < ((m - K : ℕ) : ℝ) := by exact_mod_cast hN
  have ha : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hA
  field_simp [ne_of_gt hn, ne_of_gt ha]
  ring
private theorem Dcirc_sq {m K : ℕ} (hKm : K < m) :
    Dcirc m K ^ 2 =
      ((((m - K : ℕ) : ℝ) * (((m - K : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ)) ^ 2) *
        (K : ℝ)) / ((K + 1 : ℕ) : ℝ) ^ 3 := by
  have hN : 0 < m - K := by omega
  have hA : 0 < K + 1 := by omega
  have hp := parameter_lt_one hN hA .odd
  have hv : 0 ≤ variance (parameter (m - K) (K + 1) .odd) := by
    rw [variance_eq hp]
    have : ((parameter (m - K) (K + 1) .odd : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hp
    positivity
  rw [Dcirc, Real.sq_sqrt (mul_nonneg hv (Nat.cast_nonneg _)), variance_eq hp]
  simp only [parameter, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add]
  have hn : (0 : ℝ) < ((m - K : ℕ) : ℝ) := by exact_mod_cast hN
  have ha : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hA
  field_simp [ne_of_gt hn, ne_of_gt ha]
  ring
private theorem recombination_sq {m K : ℕ} (hKm : K < m) (hK : 0 < K) :
    (((m - K : ℕ) : ℝ) * Dbullet m K / (((K + 1 : ℕ) : ℝ) * Dcirc m K)) ^ 2 =
      ((K + 1 : ℕ) : ℝ) ^ 2 / ((K : ℝ) * ((m - K : ℕ) : ℝ)) := by
  have hN : 0 < m - K := by omega
  have hA : 0 < K + 1 := by omega
  have hn : (0 : ℝ) < ((m - K : ℕ) : ℝ) := by exact_mod_cast hN
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have ha : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hA
  have hb : 0 < Dbullet m K := by
    unfold Dbullet
    exact Real.sqrt_pos.2 (mul_pos
      (variance_pos (parameter_pos hN hA .even) (parameter_lt_one hN hA .even))
      (by exact_mod_cast hN))
  have hc : 0 < Dcirc m K := by
    unfold Dcirc
    exact Real.sqrt_pos.2 (mul_pos
      (variance_pos (parameter_pos hN hA .odd) (parameter_lt_one hN hA .odd))
      (by exact_mod_cast hK))
  rw [div_pow, mul_pow, mul_pow, Dbullet_sq hKm, Dcirc_sq hKm]
  field_simp [ne_of_gt hn, ne_of_gt hk, ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]
private theorem tendsto_alpha_valid (m K : ℕ → ℕ) {γ : ℝ}
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun n => ((m n - K n : ℕ) : ℝ) * Dbullet (m n) (K n) /
      (((K n + 1 : ℕ) : ℝ) * Dcirc (m n) (K n))) atTop (𝓝 (alpha γ)) := by
  obtain ⟨hN, hA⟩ := tendsto_countRatios m K hKm hm hratio
  have hK : Tendsto K atTop atTop := tendsto_count_of_ratio hγ0 hm hratio
  have hQ : Tendsto (fun n => ((K n + 1 : ℕ) : ℝ) ^ 2 /
      ((K n : ℝ) * ((m n - K n : ℕ) : ℝ))) atTop (𝓝 (γ / (1 - γ))) := by
    have h := (hA.pow 2).div (hratio.mul hN) (by positivity)
    rw [show γ ^ 2 / (γ * (1 - γ)) = γ / (1 - γ) by field_simp] at h
    apply h.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hm).eventually_gt_atTop (0 : ℝ),
      hK.eventually_gt_atTop 0] with n hm0 hK0
    have hk0 : (0 : ℝ) < K n := by exact_mod_cast hK0
    have hm0' : (0 : ℝ) < m n := hm0
    have hn0 : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (hKm n)
    simp only [Pi.div_apply]
    field_simp [ne_of_gt hm0', ne_of_gt hk0, ne_of_gt hn0]
  have hs := (Real.continuous_sqrt.tendsto (γ / (1 - γ))).comp hQ
  rw [← alpha_eq hγ0 hγ1] at hs
  apply hs.congr'
  filter_upwards [hK.eventually_gt_atTop 0] with n hK0
  have hK0R : (0 : ℝ) < K n := by exact_mod_cast hK0
  have hN0R : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hKm n)
  have hnoneg : 0 ≤ ((K n + 1 : ℕ) : ℝ) ^ 2 /
      ((K n : ℝ) * ((m n - K n : ℕ) : ℝ)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hK0R.le hN0R.le)
  symm
  apply (sq_eq_sq₀ (by unfold Dbullet Dcirc; positivity) (Real.sqrt_nonneg _)).mp
  rw [recombination_sq (hKm n) hK0, Real.sq_sqrt hnoneg]
/-- The actual recombination coefficient converges to `alpha gamma`. -/
theorem tendsto_alpha (m K : ℕ → ℕ) {γ : ℝ}
    (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun n => ((m n - K n : ℕ) : ℝ) * Dbullet (m n) (K n) /
      (((K n + 1 : ℕ) : ℝ) * Dcirc (m n) (K n))) atTop (𝓝 (alpha γ)) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_K_lt m K hm hratio hγ1)
  let m' : ℕ → ℕ := fun n => if n₀ ≤ n then m n else K n + 1
  have hKm' : ∀ n, K n < m' n := by
    intro n
    dsimp [m']
    split_ifs with hn
    · exact hn₀ n hn
    · omega
  have heq : ∀ᶠ n in atTop, m' n = m n := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [m', hn]
  have hm' : Tendsto m' atTop atTop := hm.congr' (by
    filter_upwards [heq] with n hn
    exact hn.symm)
  have hratio' : Tendsto (fun n => (K n : ℝ) / m' n) atTop (𝓝 γ) := by
    apply hratio.congr'
    filter_upwards [heq] with n hn
    rw [hn]
  apply (tendsto_alpha_valid m' K hKm' hm' hratio' hγ0 hγ1).congr'
  filter_upwards [heq] with n hn
  rw [hn]
/-- The Brownian path-scale multiplier `sqrt(1 + alpha^2)`, totalized to one
outside `0 < gamma < 1`. -/
noncomputable def BrownianScaleFactor (γ : ℝ) : ℝ :=
  Real.sqrt (1 + alpha γ ^ 2)
/-- In the positive-proportion regime, the correction factor has its explicit closed form. -/
theorem BrownianScaleFactor_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    BrownianScaleFactor γ = 1 / Real.sqrt (1 - γ) := by
  unfold BrownianScaleFactor
  rw [alpha_eq hγ0 hγ1, Real.sq_sqrt (by positivity)]
  have h : 1 + γ / (1 - γ) = 1 / (1 - γ) := by
    field_simp [sub_ne_zero.mpr (ne_of_lt hγ1)]
    ring
  rw [h, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
/-- The scale-free path normalization: `brownianScaleFactor` times `Dcirc`. It is zero
at `K = 0` and for `K ≥ m`; outside `0 < gamma < 1`, it reduces to `Dcirc`. -/
noncomputable def BrownianScale (γ : ℝ) (m K : ℕ) : ℝ :=
  BrownianScaleFactor γ * Dcirc m K
/-- Dividing the Brownian path scale by `Dcirc` gives the multiplier `sqrt(1 + alpha^2)`. -/
theorem brownianScale_div_printed (γ : ℝ) (m K : ℕ) (hD : Dcirc m K ≠ 0) :
    BrownianScale γ m K / Dcirc m K = BrownianScaleFactor γ := by
  unfold BrownianScale
  field_simp
private theorem tendsto_Dcirc_valid (m K : ℕ → ℕ) {γ : ℝ}
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun n => Dcirc (m n) (K n)) atTop atTop := by
  obtain ⟨hN, hA⟩ := tendsto_countRatios m K hKm hm hratio
  have hNt : Tendsto (fun n => m n - K n) atTop atTop :=
    tendsto_count_of_ratio (sub_pos.mpr hγ1) hm hN
  have hKA : Tendsto (fun n => (K n : ℝ) / ((K n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := hratio.div hA hγ0.ne'
    rw [div_self hγ0.ne'] at h
    apply h.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hm).eventually_gt_atTop (0 : ℝ)]
      with n hm0
    have hm0' : (0 : ℝ) < m n := hm0
    simp only [Pi.div_apply]
    field_simp [ne_of_gt hm0']
  have hSA : Tendsto (fun n => ((((m n - K n : ℕ) : ℝ) + ((K n + 1 : ℕ) : ℝ)) /
      ((K n + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 ((1 / γ) ^ 2)) := by
    have hsum := hN.add hA
    rw [sub_add_cancel] at hsum
    have ht := (hsum.div hA hγ0.ne').pow 2
    apply ht.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hm).eventually_gt_atTop (0 : ℝ)]
      with n hm0
    have hm0' : (0 : ℝ) < m n := hm0
    simp only [Pi.div_apply]
    field_simp [ne_of_gt hm0']
  have hNtR : Tendsto (fun n => ((m n - K n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNt
  have hprod : Tendsto (fun n => (K n : ℝ) * ((m n - K n : ℕ) : ℝ) /
      ((K n + 1 : ℕ) : ℝ)) atTop atTop := by
    have hlow : ∀ᶠ n in atTop, 1 / 2 ≤ (K n : ℝ) / ((K n + 1 : ℕ) : ℝ) :=
      hKA.eventually_const_le (by norm_num)
    apply tendsto_atTop.2
    intro b
    filter_upwards [hNtR.eventually_ge_atTop (2 * |b|), hlow] with n hn hk
    calc
      b ≤ |b| := le_abs_self b
      _ = 1 / 2 * (2 * |b|) := by ring
      _ ≤ (K n : ℝ) / ((K n + 1 : ℕ) : ℝ) * ((m n - K n : ℕ) : ℝ) :=
        mul_le_mul hk hn (by positivity : (0 : ℝ) ≤ 2 * |b|)
          (by positivity : (0 : ℝ) ≤ (K n : ℝ) / ((K n + 1 : ℕ) : ℝ))
      _ = (K n : ℝ) * ((m n - K n : ℕ) : ℝ) / ((K n + 1 : ℕ) : ℝ) := by ring
  have hQ : Tendsto (fun n => Dcirc (m n) (K n) ^ 2) atTop atTop := by
    have hsq : Tendsto (fun n => Dcirc (m n) (K n) ^ 2) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      have hpos : 0 < (1 / γ) ^ 2 := by positivity
      filter_upwards [hSA.eventually_const_le (half_lt_self hpos),
        hprod.eventually_ge_atTop (|b| / ((1 / γ) ^ 2 / 2))] with n hs hp
      rw [Dcirc_sq (hKm n)]
      calc
        b ≤ |b| := le_abs_self b
        _ = ((1 / γ) ^ 2 / 2) * (|b| / ((1 / γ) ^ 2 / 2)) := by field_simp
        _ ≤ (((((m n - K n : ℕ) : ℝ) + ((K n + 1 : ℕ) : ℝ)) /
            ((K n + 1 : ℕ) : ℝ)) ^ 2) *
            ((K n : ℝ) * ((m n - K n : ℕ) : ℝ) / ((K n + 1 : ℕ) : ℝ)) := by
          gcongr
        _ = _ := by
          field_simp [show ((K n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    exact hsq
  have hs := Real.tendsto_sqrt_atTop.comp hQ
  simpa only [Dcirc, Function.comp_def, Real.sqrt_sq (Real.sqrt_nonneg _)] using hs
/-- The scale diverges in the positive-proportion regime. -/
theorem tendsto_brownianScale (m K : ℕ → ℕ) {γ : ℝ}
    (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun n => BrownianScale γ (m n) (K n)) atTop atTop := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_K_lt m K hm hratio hγ1)
  let m' : ℕ → ℕ := fun n => if n₀ ≤ n then m n else K n + 1
  have hKm' : ∀ n, K n < m' n := by
    intro n
    dsimp [m']
    split_ifs with hn
    · exact hn₀ n hn
    · omega
  have heq : ∀ᶠ n in atTop, m' n = m n := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [m', hn]
  have hm' : Tendsto m' atTop atTop := hm.congr' (by
    filter_upwards [heq] with n hn
    exact hn.symm)
  have hratio' : Tendsto (fun n => (K n : ℝ) / m' n) atTop (𝓝 γ) := by
    apply hratio.congr'
    filter_upwards [heq] with n hn
    rw [hn]
  have hD := tendsto_Dcirc_valid m' K hKm' hm' hratio' hγ0 hγ1
  have hfac : 0 < BrownianScaleFactor γ := by unfold BrownianScaleFactor; positivity
  apply (hD.const_mul_atTop hfac).congr'
  filter_upwards [heq] with n hn
  simp only [BrownianScale]
  rw [hn]
end BGW.Multitype.TwoType.LongCycleFactorization
