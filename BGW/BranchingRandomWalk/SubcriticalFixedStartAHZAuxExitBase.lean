/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLiu
public import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxExitIndependence

/-!
# Exit configurations of the subcritical fixed-start AHZ assembly

Implementation helpers for the subcritical fixed-start AHZ asymptotic ([AidekonHuZindy2013], §8,
proof of Theorem 1(ii) in finite-barrier form). For the barriers `0` and
`L`, every first strict upper exit `u` carries the weight `y_u = exp (ρ₋ (V(u) - L)) ≥ 1`; the
exit weight is `G_L = Σ_u y_u` and the marked exit sum `F_L = Σ_u y_u R_u` marks each exit with the
Liu limit `R_u` of its descendant field. The high-start statistic `exp (-ρ₋ t) #𝓛[0]` from `t`
is compared with `c* R`, `c* = (λ + ρ₋) / λ` (AHZ Lemma 21: the undershoot of the `ρ₋`-tilted
two-sided exponential walk is exponential with rate `λ + ρ₋`). Off the bad set, where some exit
has a high-start statistic farther than `θ` from `c*` times its Liu limit, the exit-subtree count
`M_L` is sandwiched between `exp (ρ₋ L) (c* F_L - θ G_L)` and `exp (ρ₋ L) (c* F_L + θ G_L)`.
The function `g(x) = 1 - (a / b) exp (-(b - a) x)`, `a = 1 - ρ₊`, `b = λ + ρ₊`, is the survival
probability of the `ρ₊`-tilted walk killed below zero; it equals `(b - a) / b` times Feller's
renewal function.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite

/-! ## Constants -/

/-- The AHZ Lemma 21 constant `c* = (λ + ρ₋) / λ`, the mean of `exp (ρ₋ U)` for the undershoot
`U` of the `ρ₋`-tilted walk, exponential with rate `λ + ρ₋`. -/
def subcriticalHighStartConstant (d : ℕ) (lam : ℝ) : ℝ :=
  (lam + sharedShiftRhoMinus d lam) / lam

/-- The high-start constant is positive. -/
theorem subcriticalHighStartConstant_pos (d : ℕ) (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) : 0 < subcriticalHighStartConstant d lam := by
  obtain ⟨hr0, -, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  unfold subcriticalHighStartConstant
  positivity

/-- The survival probability `g(x) = 1 - (a / b) exp (-(b - a) x)` of the `ρ₊`-tilted walk killed
below zero, `a = 1 - ρ₊`, `b = λ + ρ₊`, for `x ≥ 0`. -/
def subcriticalExitHarmonic (d : ℕ) (lam x : ℝ) : ℝ :=
  1 - (1 - sharedShiftRhoPlus d lam) / (lam + sharedShiftRhoPlus d lam) *
    Real.exp (-((2 * sharedShiftRhoPlus d lam + lam - 1) * x))

/-- At a nonnegative start, `g(x) = ((b - a) / b) R(x)`, `R` Feller's renewal function. -/
theorem subcriticalExitHarmonic_eq (d : ℕ) (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {x : ℝ} (hx : 0 ≤ x) :
    subcriticalExitHarmonic d lam x =
      (2 * sharedShiftRhoPlus d lam + lam - 1) / (lam + sharedShiftRhoPlus d lam) *
        subcriticalDaryRenewalFunction d lam x := by
  obtain ⟨hr0, hrs, hs1, -, hab⟩ := subcriticalDary_roots d hd hlam hsub
  have hb : 0 < lam + sharedShiftRhoPlus d lam := by linarith
  have hκ : 0 < 2 * sharedShiftRhoPlus d lam + lam - 1 := by linarith
  have hb' : lam + sharedShiftRhoPlus d lam ≠ 0 := hb.ne'
  have hκ' : 2 * sharedShiftRhoPlus d lam + lam - 1 ≠ 0 := hκ.ne'
  have key : ∀ (κ b E : ℝ), κ ≠ 0 → b = lam + sharedShiftRhoPlus d lam →
      1 - (1 - sharedShiftRhoPlus d lam) / b * E =
        κ / b * ((sharedShiftRhoPlus d lam + lam) / κ +
          ((sharedShiftRhoPlus d lam - 1) / κ) * E) := by
    intro κ b E hκ0 hbdef
    have h1 : κ / b * ((sharedShiftRhoPlus d lam + lam) / κ) = 1 := by
      rw [div_mul_div_comm, mul_comm κ, mul_div_mul_right _ _ hκ0, hbdef, add_comm,
        div_self hb']
    have h2 : κ / b * ((sharedShiftRhoPlus d lam - 1) / κ * E) =
        (sharedShiftRhoPlus d lam - 1) / b * E := by
      rw [← mul_assoc, div_mul_div_comm, mul_comm κ, mul_div_mul_right _ _ hκ0]
    rw [mul_add, h1, h2]
    ring
  have hexp : Real.exp (-((2 * sharedShiftRhoPlus d lam + lam - 1) * x)) =
      Real.exp (-(2 * sharedShiftRhoPlus d lam + lam - 1) * x) := by
    congr 1
    ring
  unfold subcriticalExitHarmonic subcriticalDaryRenewalFunction
  rw [ite_eq_left hx, hexp]
  exact key _ _ _ hκ' rfl

/-- The renewal factor `(b - a) / b` is positive. -/
theorem subcriticalExitFactor_pos (d : ℕ) (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    0 < (2 * sharedShiftRhoPlus d lam + lam - 1) / (lam + sharedShiftRhoPlus d lam) := by
  obtain ⟨hr0, hrs, hs1, -, hab⟩ := subcriticalDary_roots d hd hlam hsub
  exact div_pos (by linarith) (by linarith)

/-! ## Exit configurations -/

open scoped Classical in
/-- The exit configuration at tilt `r`: the weight `exp (r (V(u) - L))` of a first strict upper
exit `u` of the barriers `0` and `L` from `x`, and zero at every other address. -/
def subExitConfig (r L x : ℝ) (ω : ReproductionField) (u : Address) : ℝ :=
  if ω ∈ upperExitEvent L x u then Real.exp (r * (position x ω u - L)) else 0

/-- The exit weight `G_L = Σ_u exp (r (V(u) - L))` over the first strict upper exits. -/
def subExitWeight (r L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u, ENNReal.ofReal (subExitConfig r L x ω u)

/-- The marked exit sum `F_L = Σ_u exp (ρ₋ (V(u) - L)) R_u`, `R_u` the Liu limit of the
descendant field of `u`, clipped at zero. -/
def subMarkedExitSum (d : ℕ) (lam L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u, ENNReal.ofReal (subExitConfig (sharedShiftRhoMinus d lam) L x ω u) *
    ENNReal.ofReal (subcriticalLiuLimit d lam (criticalDescendantField ω u))

/-- The exit configuration is nonnegative. -/
theorem subExitConfig_nonneg (r L x : ℝ) (ω : ReproductionField) (u : Address) :
    0 ≤ subExitConfig r L x ω u := by
  unfold subExitConfig
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

/-- At a first strict upper exit, the configuration is the exponential weight. -/
theorem subExitConfig_of_mem {r L x : ℝ} {ω : ReproductionField} {u : Address}
    (hu : ω ∈ upperExitEvent L x u) :
    subExitConfig r L x ω u = Real.exp (r * (position x ω u - L)) := by
  unfold subExitConfig
  rw [ite_eq_left hu]

/-- Off the first strict upper exits, the configuration vanishes. -/
theorem subExitConfig_of_not_mem {r L x : ℝ} {ω : ReproductionField} {u : Address}
    (hu : ω ∉ upperExitEvent L x u) : subExitConfig r L x ω u = 0 := by
  unfold subExitConfig
  rw [ite_eq_right hu]

/-- For `r ≥ 0`, every nonzero weight of the configuration is at least one. -/
theorem one_le_subExitConfig {r L x : ℝ} (hr : 0 ≤ r) {ω : ReproductionField} {u : Address}
    (h : subExitConfig r L x ω u ≠ 0) : 1 ≤ subExitConfig r L x ω u := by
  by_cases hu : ω ∈ upperExitEvent L x u
  · rw [subExitConfig_of_mem hu]
    exact Real.one_le_exp (mul_nonneg hr (sub_nonneg.mpr hu.2.2.le))
  · exact absurd (subExitConfig_of_not_mem hu) h

/-- The exit configuration is measurable as a map into configurations. -/
theorem measurable_subExitConfig (r L x : ℝ) : Measurable (subExitConfig r L x) := by
  classical
  refine Measurable.of_eval fun u => ?_
  exact Measurable.ite (measurableSet_upperExitEvent L x u)
    (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_position x u).sub measurable_const))) measurable_const

/-- The exit weight is measurable. -/
theorem measurable_subExitWeight (r L x : ℝ) : Measurable (subExitWeight r L x) :=
  Measurable.tsum fun u =>
    ((measurable_pi_apply u).comp (measurable_subExitConfig r L x)).ennreal_ofReal

/-- The marked exit sum is measurable. -/
theorem measurable_subMarkedExitSum (d : ℕ) (lam L x : ℝ) :
    Measurable (subMarkedExitSum d lam L x) :=
  Measurable.tsum fun u =>
    ((measurable_pi_apply u).comp (measurable_subExitConfig _ L x)).ennreal_ofReal.mul
      (((measurable_additiveMartingaleLimit _).comp
        (measurable_criticalDescendantField u)).ennreal_ofReal)

/-! ## The high-start statistic and the bad set -/

/-- The high-start statistic `exp (-ρ₋ t) #𝓛[0]` from the start `t` (zero if the count is
infinite). -/
def subHighStartStat (d : ℕ) (lam t : ℝ) (ω : ReproductionField) : ℝ :=
  Real.exp (-(sharedShiftRhoMinus d lam * t)) * (firstNegativeProgeny t ω).toReal

/-- The set of fields on which the high-start statistic is farther than `θ` from `c*` times the
Liu limit, or the count is infinite. -/
def subHighStartFar (d : ℕ) (lam θ t : ℝ) : Set ReproductionField :=
  {ω | firstNegativeProgeny t ω = ⊤ ∨
    θ < |subHighStartStat d lam t ω - subcriticalHighStartConstant d lam *
      subcriticalLiuLimit d lam ω|}

/-- The bad set: some first strict upper exit has a descendant field far from its high-start
limit. -/
def subBadSet (d : ℕ) (lam θ L x : ℝ) : Set ReproductionField :=
  {ω | ∃ u, ω ∈ upperExitEvent L x u ∧
    criticalDescendantField ω u ∈ subHighStartFar d lam θ (position x ω u)}

/-- The far set is jointly measurable in the start and the field. -/
theorem measurableSet_subHighStartFar_joint (d : ℕ) (lam θ : ℝ) :
    MeasurableSet {p : ℝ × ReproductionField | p.2 ∈ subHighStartFar d lam θ p.1} := by
  have hN := measurable_firstNegativeProgeny
  have hW : Measurable (fun p : ℝ × ReproductionField => subcriticalLiuLimit d lam p.2) :=
    (measurable_additiveMartingaleLimit _).comp measurable_snd
  have hS : Measurable (fun p : ℝ × ReproductionField => subHighStartStat d lam p.1 p.2) := by
    unfold subHighStartStat
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
      hN.ennreal_toReal
  refine (measurableSet_eq_fun hN measurable_const).union ?_
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hS.sub (measurable_const.mul hW)))

/-- The far set at a fixed start is measurable. -/
theorem measurableSet_subHighStartFar (d : ℕ) (lam θ t : ℝ) :
    MeasurableSet (subHighStartFar d lam θ t) := by
  have h := measurableSet_subHighStartFar_joint d lam θ
  have hm : Measurable (fun ω : ReproductionField => (t, ω)) :=
    measurable_const.prodMk measurable_id
  exact hm h

/-! ## The pointwise sandwich off the bad set -/

private theorem exit_upper_term {d : ℕ} {lam θ L V : ℝ}
    (hc : 0 ≤ subcriticalHighStartConstant d lam) {ω' : ReproductionField}
    (hω' : ω' ∉ subHighStartFar d lam θ V) :
    firstNegativeProgeny V ω' ≤ ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * L)) *
      (ENNReal.ofReal (subcriticalHighStartConstant d lam) *
          (ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * (V - L))) *
            ENNReal.ofReal (subcriticalLiuLimit d lam ω')) +
        ENNReal.ofReal θ * ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * (V - L)))) := by
  simp only [subHighStartFar, Set.mem_ofPred_eq, not_or, not_lt] at hω'
  obtain ⟨hfin, hdev⟩ := hω'
  set r := sharedShiftRhoMinus d lam
  set c := subcriticalHighStartConstant d lam
  set W := subcriticalLiuLimit d lam ω'
  have hY : (firstNegativeProgeny V ω').toReal ≤ Real.exp (r * V) * (c * W + θ) := by
    have h1 := (abs_le.mp hdev).2
    have h2 : subHighStartStat d lam V ω' ≤ c * W + θ := by linarith
    unfold subHighStartStat at h2
    have hE : 0 < Real.exp (r * V) := Real.exp_pos _
    have h3 : (firstNegativeProgeny V ω').toReal =
        Real.exp (r * V) * (Real.exp (-(r * V)) * (firstNegativeProgeny V ω').toReal) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 hE.le
  have hsplit : Real.exp (r * L) * Real.exp (r * (V - L)) = Real.exp (r * V) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc firstNegativeProgeny V ω' = ENNReal.ofReal (firstNegativeProgeny V ω').toReal :=
        (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal (Real.exp (r * V) * (c * W + θ)) := ENNReal.ofReal_le_ofReal hY
    _ = ENNReal.ofReal (Real.exp (r * V)) * ENNReal.ofReal (c * W + θ) :=
        ENNReal.ofReal_mul (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal (Real.exp (r * V)) * (ENNReal.ofReal (c * W) + ENNReal.ofReal θ) :=
        mul_le_mul_right ENNReal.ofReal_add_le _
    _ = _ := by
        rw [ENNReal.ofReal_mul hc, ← hsplit, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

private theorem exit_lower_term {d : ℕ} {lam θ L V : ℝ} (hθ : 0 ≤ θ)
    {ω' : ReproductionField} (hω' : ω' ∉ subHighStartFar d lam θ V) :
    ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * L)) *
      (ENNReal.ofReal (subcriticalHighStartConstant d lam) *
          (ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * (V - L))) *
            ENNReal.ofReal (subcriticalLiuLimit d lam ω'))) ≤
      firstNegativeProgeny V ω' + ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * L)) *
        (ENNReal.ofReal θ * ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * (V - L)))) := by
  simp only [subHighStartFar, Set.mem_ofPred_eq, not_or, not_lt] at hω'
  obtain ⟨hfin, hdev⟩ := hω'
  set r := sharedShiftRhoMinus d lam
  set c := subcriticalHighStartConstant d lam
  set W := subcriticalLiuLimit d lam ω'
  have hE : 0 < Real.exp (r * V) := Real.exp_pos _
  have hsplit : Real.exp (r * L) * Real.exp (r * (V - L)) = Real.exp (r * V) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hY : Real.exp (r * V) * (c * W) ≤
      (firstNegativeProgeny V ω').toReal + Real.exp (r * V) * θ := by
    have h1 := (abs_le.mp hdev).1
    have h2 : c * W ≤ subHighStartStat d lam V ω' + θ := by linarith
    unfold subHighStartStat at h2
    have h3 : Real.exp (r * V) * (Real.exp (-(r * V)) * (firstNegativeProgeny V ω').toReal) =
        (firstNegativeProgeny V ω').toReal := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    calc Real.exp (r * V) * (c * W) ≤
          Real.exp (r * V) * (Real.exp (-(r * V)) * (firstNegativeProgeny V ω').toReal + θ) :=
          mul_le_mul_of_nonneg_left h2 hE.le
      _ = _ := by rw [mul_add, h3]
  have hLHS : ENNReal.ofReal (Real.exp (r * L)) * (ENNReal.ofReal c *
      (ENNReal.ofReal (Real.exp (r * (V - L))) * ENNReal.ofReal W)) ≤
      ENNReal.ofReal (Real.exp (r * V) * (c * W)) := by
    by_cases hc : 0 ≤ c
    · rw [ENNReal.ofReal_mul hE.le, ← hsplit, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_mul hc]
      exact le_of_eq (by ring)
    · have hc' : ENNReal.ofReal c = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_lt (not_le.mp hc))
      rw [hc', zero_mul, mul_zero]
      exact zero_le
  calc _ ≤ ENNReal.ofReal (Real.exp (r * V) * (c * W)) := hLHS
    _ ≤ ENNReal.ofReal ((firstNegativeProgeny V ω').toReal + Real.exp (r * V) * θ) :=
        ENNReal.ofReal_le_ofReal hY
    _ = ENNReal.ofReal (firstNegativeProgeny V ω').toReal +
        ENNReal.ofReal (Real.exp (r * V) * θ) :=
        ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hE.le hθ)
    _ = _ := by
        rw [ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul hE.le, ← hsplit,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

/-- Off the bad set, `M_L ≤ exp (ρ₋ L) (c* F_L + θ G_L)`. -/
theorem exitSubtreeProgeny_le_of_not_mem_subBadSet {d : ℕ} {lam θ L x : ℝ}
    (hc : 0 ≤ subcriticalHighStartConstant d lam) {ω : ReproductionField}
    (hω : ω ∉ subBadSet d lam θ L x) :
    exitSubtreeProgeny L x ω ≤ ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * L)) *
      (ENNReal.ofReal (subcriticalHighStartConstant d lam) * subMarkedExitSum d lam L x ω +
        ENNReal.ofReal θ * subExitWeight (sharedShiftRhoMinus d lam) L x ω) := by
  rw [exitSubtreeProgeny_eq_tsum_indicator]
  unfold subMarkedExitSum subExitWeight
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases hu : ω ∈ upperExitEvent L x u
  · rw [Set.indicator_of_mem hu, subExitConfig_of_mem hu]
    have hfar : criticalDescendantField ω u ∉ subHighStartFar d lam θ (position x ω u) :=
      fun h => hω ⟨u, hu, h⟩
    exact exit_upper_term hc hfar
  · rw [Set.indicator_of_notMem hu]
    exact zero_le

/-- Off the bad set, `exp (ρ₋ L) c* F_L ≤ M_L + exp (ρ₋ L) θ G_L`. -/
theorem le_exitSubtreeProgeny_of_not_mem_subBadSet {d : ℕ} {lam θ L x : ℝ} (hθ : 0 ≤ θ)
    {ω : ReproductionField} (hω : ω ∉ subBadSet d lam θ L x) :
    ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * L)) *
        (ENNReal.ofReal (subcriticalHighStartConstant d lam) * subMarkedExitSum d lam L x ω) ≤
      exitSubtreeProgeny L x ω + ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * L)) *
        (ENNReal.ofReal θ * subExitWeight (sharedShiftRhoMinus d lam) L x ω) := by
  rw [exitSubtreeProgeny_eq_tsum_indicator]
  unfold subMarkedExitSum subExitWeight
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases hu : ω ∈ upperExitEvent L x u
  · rw [Set.indicator_of_mem hu, subExitConfig_of_mem hu]
    have hfar : criticalDescendantField ω u ∉ subHighStartFar d lam θ (position x ω u) :=
      fun h => hω ⟨u, hu, h⟩
    exact exit_lower_term hθ hfar
  · rw [Set.indicator_of_notMem hu, subExitConfig_of_not_mem hu]
    simp

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
