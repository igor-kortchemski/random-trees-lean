/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxExitWeight

/-!
# The marked exit sum

The marked exit sum `F_L = Σ_{u ∈ H(L)} e^{ρ (V(u) - L)} D(desc_u)` weights each first strict upper
exit `u` of the barriers `0` and `L` by its exit configuration and marks it with the
derivative-martingale limit of its descendant field ([AidekonHuZindy2013], (7.20)--(7.23), in the
finite-`L` argument). Almost surely the exit configuration has finitely many
nonzero weights, each at least one, and `F_L` is finite. The stopping-line branching property
gives the Laplace transform of `F_L` as the expectation of the product, over the exits, of the
Laplace transforms of the mark law at the exit weights: conditionally on the exits the marks are
independent copies of `D`. The mark law is a probability law on `(0, ∞)` with the Cauchy tail
`t P(D > t) → 1 / ρ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The marked exit sum `F_L = Σ_u e^{ρ (V(u) - L)} D(desc_u)` over the first strict upper exits
`u`, with the marks clipped at zero. -/
def markedExitSum (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u, ENNReal.ofReal (exitConfig L x ω u) *
    ENNReal.ofReal (criticalDerivativeMartingaleLimit (criticalDescendantField ω u))

/-- The marked exit sum is measurable. -/
theorem measurable_markedExitSum (L x : ℝ) : Measurable (markedExitSum L x) :=
  Measurable.tsum fun u =>
    ((measurable_pi_apply u).comp (measurable_exitConfig L x)).ennreal_ofReal.mul
      ((measurable_criticalDerivativeMartingaleLimit.comp
        (measurable_criticalDescendantField u)).ennreal_ofReal)

/-- Every nonzero weight of the exit configuration is at least one. -/
theorem one_le_exitConfig {L x : ℝ} {ω : ReproductionField} {u : Address}
    (h : exitConfig L x ω u ≠ 0) : 1 ≤ exitConfig L x ω u := by
  unfold exitConfig at h ⊢
  split_ifs with hu
  · exact Real.one_le_exp (mul_nonneg criticalBinaryTilt_pos.le (sub_nonneg.mpr hu.2.2.le))
  · rw [ite_eq_right hu] at h
    exact absurd rfl h

/-- For `0 ≤ x ≤ L`, the exit configuration has finite support almost surely. -/
theorem ae_finite_support_exitConfig {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      (Function.support (exitConfig L x ω)).Finite := by
  have hfin : ∫⁻ ω, exitWeight L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_exitWeight_le hx hxL)
  filter_upwards [ae_lt_top (measurable_exitWeight L x) hfin] with ω hω
  refine (ENNReal.finite_const_le_of_tsum_ne_top hω.ne one_ne_zero).subset fun u hu => ?_
  change 1 ≤ ENNReal.ofReal (exitConfig L x ω u)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_exitConfig hu)

/-- Unit weights: for `0 ≤ x ≤ L`, almost surely the exit configuration has finite support and
every nonzero weight is at least one. -/
theorem ae_unitWeights_exitConfig {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      (Function.support (exitConfig L x ω)).Finite ∧
        ∀ u, exitConfig L x ω u ≠ 0 → 1 ≤ exitConfig L x ω u := by
  filter_upwards [ae_finite_support_exitConfig hx hxL] with ω hω
  exact ⟨hω, fun u hu => one_le_exitConfig hu⟩

/-- On a finitely supported exit configuration, the exit weight is the real sum of the weights. -/
theorem exitWeight_eq_ofReal_tsum {L x : ℝ} {ω : ReproductionField}
    (hω : (Function.support (exitConfig L x ω)).Finite) :
    exitWeight L x ω = ENNReal.ofReal (∑' u, exitConfig L x ω u) :=
  (ENNReal.ofReal_tsum_of_nonneg (exitConfig_nonneg L x ω) (summable_of_hasFiniteSupport hω)).symm

/-- For `0 ≤ x ≤ L`, the marked exit sum is finite almost surely. -/
theorem ae_markedExitSum_ne_top {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, markedExitSum L x ω ≠ ⊤ := by
  filter_upwards [ae_finite_support_exitConfig hx hxL] with ω hω
  unfold markedExitSum
  rw [tsum_eq_sum (s := hω.toFinset) fun u hu => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
    rw [hu, ENNReal.ofReal_zero, zero_mul]]
  exact ENNReal.sum_ne_top.mpr fun u _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top

/-! ## The mark law -/

/-- The law of the derivative-martingale limit is a probability measure. -/
theorem isProbabilityMeasure_map_criticalDerivativeMartingaleLimit :
    IsProbabilityMeasure ((fieldLaw sharedShiftCriticalBinaryLaw).map
      criticalDerivativeMartingaleLimit) :=
  inferInstance

/-- The mark law charges no negative value. -/
theorem map_criticalDerivativeMartingaleLimit_Iio_zero :
    (fieldLaw sharedShiftCriticalBinaryLaw).map criticalDerivativeMartingaleLimit (Iio 0) = 0 := by
  rw [Measure.map_apply measurable_criticalDerivativeMartingaleLimit measurableSet_Iio]
  refine measure_mono_null (fun ω (hω : criticalDerivativeMartingaleLimit ω < 0) => ?_)
    (ae_iff.mp ae_criticalDerivativeMartingaleLimit_pos)
  exact not_lt.mpr hω.le

/-! ## The Laplace transform of the marked exit sum -/

/-- The Laplace transform of the clipped mark at weight `y ≥ 0`, as an integral over the mark
law. -/
private theorem fixedStart_lintegral_exp_mark {r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) :
    ∫⁻ ω', ENNReal.ofReal (Real.exp (-(r * y * max (criticalDerivativeMartingaleLimit ω') 0)))
        ∂fieldLaw sharedShiftCriticalBinaryLaw =
      ENNReal.ofReal (∫ g, Real.exp (-(r * y * g))
        ∂(fieldLaw sharedShiftCriticalBinaryLaw).map criticalDerivativeMartingaleLimit) := by
  have hD := measurable_criticalDerivativeMartingaleLimit
  rw [integral_map hD.aemeasurable
    (by fun_prop : Continuous fun g : ℝ => Real.exp (-(r * y * g))).aestronglyMeasurable]
  have hae : (fun ω' => Real.exp (-(r * y * criticalDerivativeMartingaleLimit ω'))) =ᵐ[
      fieldLaw sharedShiftCriticalBinaryLaw]
      fun ω' => Real.exp (-(r * y * max (criticalDerivativeMartingaleLimit ω') 0)) := by
    filter_upwards [ae_criticalDerivativeMartingaleLimit_pos] with ω' hω'
    rw [max_eq_left hω'.le]
  rw [integral_congr_ae hae, ofReal_integral_eq_lintegral_ofReal]
  · refine (integrable_const (1 : ℝ)).mono
      (by fun_prop : Measurable fun ω' =>
        Real.exp (-(r * y * max (criticalDerivativeMartingaleLimit ω') 0))).aestronglyMeasurable
      (ae_of_all _ fun ω' => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), norm_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_nonneg hr hy) (le_max_right _ _)))
  · exact ae_of_all _ fun _ => Real.exp_nonneg _

open scoped Classical in
/-- The stopping-line branching property in Laplace form: for `0 ≤ x ≤ L` and `r > 0`, the
Laplace transform of the marked exit sum is the expectation of the product, over the exits, of
the Laplace transforms of the mark law at the exit weights (the infimum of the finite partial
products; each factor is one off the exits). -/
theorem lintegral_exp_neg_markedExitSum {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) {r : ℝ}
    (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(r * (markedExitSum L x ω).toReal)))
        ∂fieldLaw sharedShiftCriticalBinaryLaw =
      ∫⁻ ω, ⨅ F : Finset Address, ∏ u ∈ F, ENNReal.ofReal
        (∫ g, Real.exp (-(r * exitConfig L x ω u * g))
          ∂(fieldLaw sharedShiftCriticalBinaryLaw).map criticalDerivativeMartingaleLimit)
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  set D := criticalDerivativeMartingaleLimit
  let φ : ℝ → ReproductionField → ℝ≥0∞ := fun t ω' =>
    ENNReal.ofReal (Real.exp (-(r * Real.exp (criticalBinaryTilt * (t - L)) * max (D ω') 0)))
  have hφ : Measurable (Function.uncurry φ) := by
    have hDm : Measurable D := measurable_criticalDerivativeMartingaleLimit
    change Measurable fun p : ℝ × ReproductionField =>
      ENNReal.ofReal (Real.exp (-(r * Real.exp (criticalBinaryTilt * (p.1 - L)) *
        max (D p.2) 0)))
    fun_prop
  have hφ1 (t : ℝ) (ω' : ReproductionField) : φ t ω' ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    exact mul_nonneg (mul_nonneg hr.le (Real.exp_nonneg _)) (le_max_right _ _)
  -- the factor attached to an address
  have hfac (ω : ReproductionField) (v : Address) :
      (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
        else 1) =
        ENNReal.ofReal (Real.exp (-(r * (ENNReal.ofReal (exitConfig L x ω v) *
          ENNReal.ofReal (D (criticalDescendantField ω v))).toReal))) := by
    by_cases hv : ω ∈ upperExitEvent L x v
    · rw [ite_eq_left hv, exitConfig, ite_eq_left hv, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal']
      simp only [φ, mul_assoc]
    · rw [ite_eq_right hv, exitConfig, ite_eq_right hv]
      simp
  -- step A: pointwise identity on the almost-sure finite-support event
  have hA : (fun ω => ENNReal.ofReal (Real.exp (-(r * (markedExitSum L x ω).toReal)))) =ᵐ[
      fieldLaw sharedShiftCriticalBinaryLaw] fun ω => ⨅ S : Finset Address, ∏ v ∈ S,
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1) := by
    filter_upwards [ae_finite_support_exitConfig hx hxL] with ω hω
    set T := hω.toFinset
    have hzero (v : Address) (hv : v ∉ T) : exitConfig L x ω v = 0 := by
      rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hv
    have hfac1 (v : Address) (hv : v ∉ T) :
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1) = 1 := by
      rw [hfac, hzero v hv]
      simp
    have hle1 (v : Address) :
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1) ≤ 1 := by
      split_ifs
      · exact hφ1 _ _
      · exact le_rfl
    have hinf : (⨅ S : Finset Address, ∏ v ∈ S,
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1)) = ∏ v ∈ T,
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1) := by
      refine le_antisymm (iInf_le _ T) (le_iInf fun S => ?_)
      calc ∏ v ∈ T, (if ω ∈ upperExitEvent L x v then
            φ (position x ω v) (criticalDescendantField ω v) else 1)
          = ∏ v ∈ S ∪ T, (if ω ∈ upperExitEvent L x v then
            φ (position x ω v) (criticalDescendantField ω v) else 1) :=
            Finset.prod_subset Finset.subset_union_right fun v _ hv => hfac1 v hv
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left
            fun v _ _ => hle1 v
    rw [hinf]
    simp_rw [hfac]
    have hsum : markedExitSum L x ω = ∑ v ∈ T, ENNReal.ofReal (exitConfig L x ω v) *
        ENNReal.ofReal (D (criticalDescendantField ω v)) := by
      unfold markedExitSum
      exact tsum_eq_sum fun v hv => by rw [hzero v hv, ENNReal.ofReal_zero, zero_mul]
    rw [hsum, ENNReal.toReal_sum fun v _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun v _ => Real.exp_nonneg _]
  -- step B: the averaged factors are the Laplace transforms of the mark law
  have hB (ω : ReproductionField) (v : Address) :
      (if ω ∈ upperExitEvent L x v then
        ∫⁻ ω', φ (position x ω v) ω' ∂fieldLaw sharedShiftCriticalBinaryLaw else 1) =
        ENNReal.ofReal (∫ g, Real.exp (-(r * exitConfig L x ω v * g))
          ∂(fieldLaw sharedShiftCriticalBinaryLaw).map criticalDerivativeMartingaleLimit) := by
    by_cases hv : ω ∈ upperExitEvent L x v
    · rw [ite_eq_left hv, exitConfig, ite_eq_left hv]
      exact fixedStart_lintegral_exp_mark hr.le (Real.exp_nonneg _)
    · rw [ite_eq_right hv, exitConfig, ite_eq_right hv]
      simp
  rw [lintegral_congr_ae hA, lintegral_iInf_prod_upperExit_descendant L x hφ hφ1]
  refine lintegral_congr fun ω => ?_
  congr 1
  funext S
  exact Finset.prod_congr rfl fun v _ => hB ω v


/-! ## Inputs for the uniform convolution at finite `L`

The configuration law `ν_L = (P|_{H(L) > 0}) ∘ (exitConfig L x)⁻¹` carries unit weights almost
surely; its total mass is `P(H(L) > 0)`, its mean total weight is `E W_L`, and its second
moment of the total weight is at most `E W_L²`. A uniform second moment makes
`w (1 + log (1 + w))` uniformly integrable. -/

/-- Configurations with finite support and every nonzero weight at least one form a measurable
set. -/
theorem measurableSet_setOf_finite_support_one_le {ι : Type*} [Countable ι] :
    MeasurableSet {y : ι → ℝ | (Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i} := by
  have h1 : {y : ι → ℝ | (Function.support y).Finite} =
      ⋃ F : Finset ι, ⋂ i, {y : ι → ℝ | i ∉ F → y i = 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hy
      exact ⟨hy.toFinset, fun i hi => by
        by_contra h
        exact hi (hy.mem_toFinset.mpr h)⟩
    · rintro ⟨F, hF⟩
      exact F.finite_toSet.subset fun i hi => by
        by_contra h
        exact hi (hF i h)
  have h2 : {y : ι → ℝ | ∀ i, y i ≠ 0 → 1 ≤ y i} =
      ⋂ i, ({y : ι → ℝ | y i = 0} ∪ {y | 1 ≤ y i}) := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_iInter, mem_union]
    exact forall_congr' fun i => by tauto
  rw [Set.ofPred_and, h1, h2]
  refine (MeasurableSet.iUnion fun F => MeasurableSet.iInter fun i => ?_).inter
    (MeasurableSet.iInter fun i => ?_)
  · by_cases hi : i ∈ F
    · simp [hi]
    · simp only [hi, not_false_eq_true, forall_const]
      exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  · exact (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).union
      (measurableSet_le measurable_const (measurable_pi_apply i))

/-- Unit weights for the configuration law: for `0 ≤ x ≤ L` and every event `H`, almost every
configuration under `(P|_H) ∘ (exitConfig L x)⁻¹` has finite support and nonzero weights at least
one. -/
theorem ae_map_unitWeights_exitConfig {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L)
    (H : Set ReproductionField) :
    ∀ᵐ y ∂((fieldLaw sharedShiftCriticalBinaryLaw).restrict H).map (exitConfig L x),
      (Function.support y).Finite ∧ ∀ u, y u ≠ 0 → 1 ≤ y u := by
  rw [ae_map_iff (measurable_exitConfig L x).aemeasurable
    measurableSet_setOf_finite_support_one_le]
  exact ae_restrict_of_ae (ae_unitWeights_exitConfig hx hxL)

/-- The total mass of the configuration law is `P(H)`. -/
theorem map_restrict_exitConfig_univ (L x : ℝ) (H : Set ReproductionField) :
    ((fieldLaw sharedShiftCriticalBinaryLaw).restrict H).map (exitConfig L x) univ =
      fieldLaw sharedShiftCriticalBinaryLaw H := by
  rw [Measure.map_apply (measurable_exitConfig L x) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

private theorem fixedStart_measurable_tsum_config :
    Measurable fun y : Address → ℝ => ∑' u, y u :=
  Measurable.tsum fun u => measurable_pi_apply u

/-- The second moment of the total weight under the configuration law is at most `E W_L²`. -/
theorem lintegral_map_exitConfig_sq_le {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L)
    (H : Set ReproductionField) :
    ∫⁻ y, ENNReal.ofReal ((∑' u, y u) ^ 2)
        ∂((fieldLaw sharedShiftCriticalBinaryLaw).restrict H).map (exitConfig L x) ≤
      ∫⁻ ω, exitWeight L x ω ^ 2 ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  rw [lintegral_map (fixedStart_measurable_tsum_config.pow_const 2).ennreal_ofReal
    (measurable_exitConfig L x)]
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_congr_ae ?_))
  filter_upwards [ae_finite_support_exitConfig hx hxL] with ω hω
  rw [exitWeight_eq_ofReal_tsum hω, ← ENNReal.ofReal_pow
    (tsum_nonneg (exitConfig_nonneg L x ω))]

/-- Off the hitting event the exit weight vanishes. -/
theorem exitWeight_eq_zero_of_absorbedAtLevel_eq_zero {L x : ℝ} {ω : ReproductionField}
    (hω : absorbedAtLevel L x ω = 0) : exitWeight L x ω = 0 := by
  rw [absorbedAtLevel_eq_tsum_indicator, ENNReal.tsum_eq_zero] at hω
  unfold exitWeight
  refine ENNReal.tsum_eq_zero.mpr fun u => ?_
  have hu : ω ∉ upperExitEvent L x u := fun h => by
    have := hω u
    rw [Set.indicator_of_mem h, Pi.one_apply] at this
    exact one_ne_zero this
  rw [exitConfig, ite_eq_right hu, ENNReal.ofReal_zero]

/-- The mean total weight under the configuration law restricted to the hitting event is
`E W_L`. -/
theorem integral_map_exitConfig_tsum {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) :
    ∫ y, ∑' u, y u ∂((fieldLaw sharedShiftCriticalBinaryLaw).restrict
        {ω | absorbedAtLevel L x ω ≠ 0}).map (exitConfig L x) =
      (∫⁻ ω, exitWeight L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw).toReal := by
  set P := fieldLaw sharedShiftCriticalBinaryLaw
  set H := {ω | absorbedAtLevel L x ω ≠ 0}
  have hHm : MeasurableSet H := by
    have hm : Measurable (fun ω : ReproductionField => absorbedAtLevel L x ω) := by
      have hp : Measurable (fun ω : ReproductionField => (x, ω)) :=
        measurable_const.prodMk measurable_id
      simpa only [Function.comp_def] using (measurable_absorbedAtLevel L).comp hp
    exact (measurableSet_singleton 0).compl.preimage hm
  rw [integral_map (measurable_exitConfig L x).aemeasurable
    fixedStart_measurable_tsum_config.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => tsum_nonneg (exitConfig_nonneg L x ω))
      ((fixedStart_measurable_tsum_config.comp (measurable_exitConfig L x)).aestronglyMeasurable)]
  congr 1
  have hcongr : (fun ω => ENNReal.ofReal (∑' u, exitConfig L x ω u)) =ᵐ[P.restrict H]
      exitWeight L x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_finite_support_exitConfig hx hxL] with ω hω
    exact (exitWeight_eq_ofReal_tsum hω).symm
  rw [lintegral_congr_ae hcongr, ← lintegral_add_compl (μ := P) _ hHm]
  have hzero : ∫⁻ ω in Hᶜ, exitWeight L x ω ∂P = 0 := by
    refine setLIntegral_eq_zero_iff hHm.compl (measurable_exitWeight L x) |>.mpr ?_
    refine ae_of_all _ fun ω hω => ?_
    have h : absorbedAtLevel L x ω = 0 := by
      simpa [H] using hω
    exact exitWeight_eq_zero_of_absorbedAtLevel_eq_zero h
  rw [hzero, add_zero]

/-- A uniform second moment makes `w (1 + log (1 + w))` uniformly integrable, with
`w = Σ_i y_i`: if `∫ w² dν_j ≤ B ν_j(univ)` for every `j`, then for every `δ > 0` there is `K`
with `∫_{w > K} w (1 + log (1 + w)) dν_j ≤ δ ν_j(univ)` for every `j`. -/
theorem exists_setLIntegral_mul_log_le_of_lintegral_sq_le {ι J : Type*} [Countable ι]
    (ν : J → Measure (ι → ℝ)) {B : ℝ}
    (hB : ∀ j, ∫⁻ y, ENNReal.ofReal ((∑' i, y i) ^ 2) ∂ν j ≤ ENNReal.ofReal B * ν j univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ j, ∫⁻ y in {y | K < ∑' i, y i},
      ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) ∂ν j ≤
        ENNReal.ofReal δ * ν j univ := by
  have hc : Tendsto (fun K : ℝ => (1 + Real.log (1 + K)) / K) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℝ => Real.log (1 + K) / (1 + K)) atTop (𝓝 0) := by
      have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
      simpa only [Function.comp_def, id] using h
    have h2 : Tendsto (fun K : ℝ => (1 + K) / K) atTop (𝓝 1) := by
      have h0 : Tendsto (fun K : ℝ => 1 / K) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h := h0.const_add (1 : ℝ)
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with K hK
      field_simp
      ring
    have h3 : Tendsto (fun K : ℝ => 1 / K) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h := (h1.mul h2).add h3
    rw [zero_mul, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK1 : 1 + K ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨K, hKB, hK1⟩ := ((hc.mul_const (max B 0)).eventually
    (gt_mem_nhds (by rw [zero_mul]; exact hδ))).and (eventually_ge_atTop (1 : ℝ)) |>.exists
  refine ⟨K, fun j => ?_⟩
  set c := (1 + Real.log (1 + K)) / K with hc_def
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ c := by positivity
  have key (w : ℝ) (hw : K < w) : w * (1 + Real.log (1 + w)) ≤ c * w ^ 2 := by
    have hw0 : 0 < w := by linarith
    have hlog : Real.log (1 + w) - Real.log (1 + K) ≤ (w - K) / (1 + K) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      calc Real.log ((1 + w) / (1 + K)) ≤ (1 + w) / (1 + K) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ = (w - K) / (1 + K) := by
          field_simp
          ring
    have hfrac : K * ((w - K) / (1 + K)) ≤ w - K := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have hmain : K * (1 + Real.log (1 + w)) ≤ (1 + Real.log (1 + K)) * w := by nlinarith
    have hcw : c * w ^ 2 = w * ((1 + Real.log (1 + K)) * w / K) := by
      rw [hc_def]
      ring
    rw [hcw]
    refine mul_le_mul_of_nonneg_left ?_ hw0.le
    rw [le_div_iff₀ hK0]
    linarith
  have hS : MeasurableSet {y : ι → ℝ | K < ∑' i, y i} :=
    measurableSet_lt measurable_const (Measurable.tsum fun i => measurable_pi_apply i)
  calc ∫⁻ y in {y | K < ∑' i, y i},
        ENNReal.ofReal ((∑' i, y i) * (1 + Real.log (1 + ∑' i, y i))) ∂ν j
      ≤ ∫⁻ y in {y | K < ∑' i, y i},
          ENNReal.ofReal c * ENNReal.ofReal ((∑' i, y i) ^ 2) ∂ν j := by
        refine setLIntegral_mono' hS fun y hy => ?_
        rw [← ENNReal.ofReal_mul hc0]
        exact ENNReal.ofReal_le_ofReal (key _ hy)
    _ ≤ ∫⁻ y, ENNReal.ofReal c * ENNReal.ofReal ((∑' i, y i) ^ 2) ∂ν j :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal ((∑' i, y i) ^ 2) ∂ν j :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal B * ν j univ) := mul_le_mul' le_rfl (hB j)
    _ ≤ ENNReal.ofReal δ * ν j univ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc0]
        gcongr
        calc c * B ≤ c * max B 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
          _ ≤ δ := hKB.le

end BGW.BranchingRandomWalk
