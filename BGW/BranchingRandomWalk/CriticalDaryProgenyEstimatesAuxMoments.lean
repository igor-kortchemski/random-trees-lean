/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxLaplace
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxTail
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxTree

/-!
# Two-barrier moment bounds for critical laws with deterministic litters

Implementation helpers for the critical deterministic d-ary progeny estimates. For a reproduction
law with litters of size `d`, unit exponential intensity at a tilt `0 < ρ < 1/2` and symmetric
Laplace tilted step of rate `a = 1 - ρ`, this module proves, uniformly in barriers `1 ≤ ρ L` and
starts `0 ≤ x ≤ L`:
* the first-moment bound `E_x H(L) ≤ (1 + ρ x) e^{ρ (x - L)} / (ρ L)` for the upper exits
  ([AidekonHuZindy2013], Proposition 3);
* the second-moment bound `E_x Z[0, L]² ≤ C (1 + ρ x) e^{ρ x + ρ L} / (ρ L)³` for the lower
  exits, given an integrability bound for products of sibling jump weights
  ([AidekonHuZindy2013], Lemma 14);
and combines them into the uniform progeny tail ([Kortchemski2013], Proposition 10 (i)).

The arguments are copied from the private binary helpers of `CriticalProgenyMomentsAuxLower`,
`CriticalProgenyMomentsAuxUpper`, `CriticalProgenyMomentsAuxClock`,
`CriticalProgenyMomentsAuxMoments` and `CriticalProgenyMomentsAuxFinal`, with the one-sibling cross
term `2 ∫ F F` replaced by the sum over the ordered pairs of distinct root children. As in the
binary proof, the second moment is bounded for all lower exits, so the bad lower exits of
[AidekonHuZindy2013], Lemma 13 are not needed for the tail.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

open BGW.LocallyFinite

/-- Hypotheses on a reproduction law for the two-barrier estimates: litters of size `d`, critical
tilt parameters `(ρ, a)`, unit exponential intensity at `ρ` and a symmetric Laplace tilted step
of rate `a`. -/
structure CriticalLaw (R : Measure Reproduction) [IsProbabilityMeasure R] (d : ℕ) (ρ a : ℝ) :
    Prop where
  /-- Every litter has size `d`. -/
  count : R.map Prod.fst = Measure.dirac d
  /-- The tilt and the decay rate are critical parameters. -/
  params : TiltParams ρ a
  /-- The exponential intensity at the tilt is one. -/
  intensity_eq : exponentialIntensity R ρ = 1
  /-- The tilted step is the symmetric Laplace law of rate `a`. -/
  tilted_eq : tiltedStepLaw R ρ = laplaceLaw a

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ} {ρ a : ℝ}

/-- The exponentially weighted one-step intensity is the Laplace step. -/
theorem CriticalLaw.lintegral_step (hc : CriticalLaw R d ρ a) (b : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * (b + u))) * g u ∂intensity R) =
      ENNReal.ofReal (Real.exp (ρ * b)) * ∫⁻ u, g u ∂laplaceLaw a := by
  rw [lintegral_tilted_step hc.intensity_eq b hg, hc.tilted_eq]

/-! ## Exit counts as tested generations -/

/-- The upper exits are the exits from `[0, L]` into `(L, ∞)`. -/
theorem absorbedAtLevel_eq_tsum (L x : ℝ) (ω : ReproductionField) :
    absorbedAtLevel L x ω =
      ∑' n, ((testedGeneration ω (ExitAt (Icc 0 L) (Ioi L) x ω) n).card : ℝ≥0∞) := by
  unfold absorbedAtLevel
  apply tsum_congr
  intro n
  apply congrArg (fun s : Finset Address => (s.card : ℝ≥0∞))
  ext u
  simp [testedGeneration, ExitAt]

/-- The lower exits are the exits from `[0, L]` into `(-∞, 0)`. -/
theorem lowerExitProgeny_eq_tsum (L x : ℝ) (ω : ReproductionField) :
    lowerExitProgeny L x ω =
      ∑' n, ((testedGeneration ω (ExitAt (Icc 0 L) (Iio 0) x ω) n).card : ℝ≥0∞) := by
  unfold lowerExitProgeny
  apply tsum_congr
  intro n
  apply congrArg (fun s : Finset Address => (s.card : ℝ≥0∞))
  ext u
  simp [testedGeneration, ExitAt]

/-! ## Upper exits -/

/-- The exponential upper-exit weight. -/
def upperWeight (ρ a L z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ρ * (z - L))) * upperBoundary a L z

/-- The upper-exit weight is measurable. -/
theorem measurable_upperWeight (ρ a L : ℝ) : Measurable (upperWeight ρ a L) :=
  (by fun_prop : Measurable (fun z =>
    ENNReal.ofReal (Real.exp (ρ * (z - L))))).mul (measurable_upperBoundary a L)

/-- Above the barrier the upper-exit weight is at least one. -/
theorem upperWeight_ge_one {L z : ℝ} (hρ : 0 < ρ) (hz : z ∈ Ioi L) :
    1 ≤ upperWeight ρ a L z := by
  change L < z at hz
  have hz' : z ∉ Icc 0 L := fun h => not_lt_of_ge h.2 hz
  have he : 1 ≤ Real.exp (ρ * (z - L)) :=
    Real.one_le_exp (mul_nonneg hρ.le (sub_nonneg.mpr hz.le))
  unfold upperWeight upperBoundary
  rw [ite_eq_right hz', ite_eq_left hz, mul_one, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal he

/-- The upper-exit weight is harmonic in the box (copied from the binary `upperWeight_step`). -/
theorem upperWeight_step (hc : CriticalLaw R d ρ a) {L z : ℝ} (hz : z ∈ Icc 0 L) :
    (∫⁻ u, upperWeight ρ a L (z + u) ∂intensity R) ≤ upperWeight ρ a L z := by
  have he (u : ℝ) : (z + u) - L = (z - L) + u := by ring
  have hm : Measurable (fun u => upperBoundary a L (z + u)) :=
    (measurable_upperBoundary a L).comp (measurable_const.add measurable_id)
  simp only [upperWeight, he]
  rw [hc.lintegral_step (z - L) hm, lintegral_upperBoundary hc.params.a_pos hz]
  simp only [upperBoundary, ite_eq_left hz, le_refl]

/-- The upper-exit weight in the box (copied from the binary `upperWeight_le`). -/
theorem upperWeight_le {L x : ℝ} (hp : TiltParams ρ a) (hx : x ∈ Icc 0 L) (hLρ : 1 ≤ ρ * L) :
    upperWeight ρ a L x ≤
      ENNReal.ofReal ((1 + ρ * x) * Real.exp (ρ * (x - L)) / (ρ * L)) := by
  have haρ : ρ ≤ a := hp.rho_lt_a.le
  have hρ := hp.rho_pos
  have hL : 0 < L := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos hρ.le hh]
  have hprofile : upperProfile a L x ≤ (1 + ρ * x) / (ρ * L) := by
    unfold upperProfile
    have hρL := mul_pos hρ hL
    have ha := hp.a_pos
    have hx0 := hx.1
    apply (div_le_div_iff₀ (by positivity) hρL).2
    calc
      (1 + a * x) * (ρ * L) = (ρ * (1 + a * x)) * L := by ring
      _ ≤ (a * (1 + ρ * x)) * L :=
        mul_le_mul_of_nonneg_right (by nlinarith only [haρ]) hL.le
      _ ≤ (1 + ρ * x) * (2 + a * L) := by
        have := mul_nonneg hρ.le hx0
        nlinarith
  simp only [upperWeight, upperBoundary, ite_eq_left hx]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (1 + ρ * x), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hprofile (Real.exp_nonneg _)

/-- The first moment of the upper exits ([AidekonHuZindy2013], Proposition 3; copied from the
binary `upper_exit_bound`). -/
theorem upper_exit_bound (hc : CriticalLaw R d ρ a) {L x : ℝ} (hx : x ∈ Icc 0 L)
    (hLρ : 1 ≤ ρ * L) :
    (∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw R) ≤
      ENNReal.ofReal ((1 + ρ * x) * Real.exp (ρ * (x - L)) / (ρ * L)) := by
  have hm := measurable_exitCount (box := Icc 0 L) (exit := Ioi L) measurableSet_Icc
    measurableSet_Ioi
  simp_rw [absorbedAtLevel_eq_tsum]
  refine le_trans ?_ (upperWeight_le hc.params hx hLρ)
  refine lintegral_tsum_exit_le (Icc 0 L) (Ioi L) x ?_ ?_
  · intro n
    have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    change Measurable (fun ω : ReproductionField => exitCount (Icc 0 L) (Ioi L) n x ω)
    simpa only [Function.comp_def] using (hm n).comp hmx
  · intro n
    have hd : Disjoint (Icc 0 L) (Ioi L) :=
      disjoint_left.mpr fun _ hz hz' => not_lt_of_ge hz.2 hz'
    exact lintegral_exitCount_le hc.count hd hm (measurable_upperWeight ρ a L)
      (fun _ hz => upperWeight_ge_one hc.params.rho_pos hz) (fun _ hz => upperWeight_step hc hz)
      n x

/-! ## The first moment of the lower exits -/

/-- The first-moment comparison function for the lower exits. -/
def lowerMeanBound (ρ a L z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ρ * z)) * lowerBoundary ρ a L z

/-- The lower comparison function is measurable. -/
theorem measurable_lowerMeanBound (ρ a L : ℝ) : Measurable (lowerMeanBound ρ a L) :=
  (by fun_prop : Measurable (fun z => ENNReal.ofReal (Real.exp (ρ * z)))).mul
    (measurable_lowerBoundary ρ a L)

/-- Below zero the lower comparison function is one. -/
theorem lowerMeanBound_of_neg {L z : ℝ} (hz : z < 0) : lowerMeanBound ρ a L z = 1 := by
  have hn : z ∉ Icc 0 L := fun h => (not_le_of_gt hz) h.1
  unfold lowerMeanBound lowerBoundary
  simp only [ite_eq_right hn, ite_eq_left hz, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

/-- The lower comparison function in the box. -/
theorem lowerMeanBound_of_mem {L z : ℝ} (hz : z ∈ Icc 0 L) :
    lowerMeanBound ρ a L z = ENNReal.ofReal (Real.exp (ρ * z) * lowerProfile ρ a L z) := by
  simp only [lowerMeanBound, lowerBoundary, ite_eq_left hz,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]

/-- The lower comparison function is harmonic in the box (copied from the binary
`lintegral_lowerMeanBound`). -/
theorem lintegral_lowerMeanBound (hc : CriticalLaw R d ρ a) {L x : ℝ} (hx : x ∈ Icc 0 L) :
    (∫⁻ u, lowerMeanBound ρ a L (x + u) ∂intensity R) = lowerMeanBound ρ a L x := by
  have hm : Measurable (fun u => lowerBoundary ρ a L (x + u)) :=
    (measurable_lowerBoundary ρ a L).comp (measurable_const.add measurable_id)
  unfold lowerMeanBound
  rw [hc.lintegral_step x hm, lintegral_lowerBoundary hc.params hx, lowerBoundary,
    ite_eq_left hx]

/-- The expected truncated lower-exit counts (copied from the binary `lowerMean`). -/
theorem lowerMean (hc : CriticalLaw R d ρ a) (L : ℝ) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, exitCount (Icc 0 L) (Iio 0) n x ω ∂fieldLaw R) ≤ lowerMeanBound ρ a L x :=
  lintegral_exitCount_le hc.count (disjoint_left.mpr fun _ hx hn => not_lt_of_ge hx.1 hn)
    (measurable_exitCount measurableSet_Icc measurableSet_Iio)
    (measurable_lowerMeanBound ρ a L) (fun _ hx => (lowerMeanBound_of_neg hx).symm.le)
    (fun _ hx => (lintegral_lowerMeanBound hc hx).le) n x

/-! ## Sibling jump weights -/

/-- A weight controlling both a jump to a child and that child's lower comparison function. -/
def jumpWeight (ρ a e : ℝ) : ℝ := (1 + a * |e|) * Real.exp (ρ * max e 0)

/-- The jump weight is at least one. -/
theorem one_le_jumpWeight (hp : TiltParams ρ a) (e : ℝ) : 1 ≤ jumpWeight ρ a e := by
  unfold jumpWeight
  have ha := hp.a_pos
  have hr := hp.rho_pos
  calc
    1 = 1 * 1 := (one_mul 1).symm
    _ ≤ _ := mul_le_mul (by linarith [mul_nonneg ha.le (abs_nonneg e)])
      (Real.one_le_exp (mul_nonneg hr.le (le_max_right _ _))) zero_le_one (by positivity)

/-- The jump weight is measurable. -/
theorem measurable_jumpWeight (ρ a : ℝ) : Measurable (jumpWeight ρ a) := by
  unfold jumpWeight
  fun_prop

/-- An affine function is dominated by an exponential (copied from the binary
`affine_le_exp_mul`). -/
theorem affine_le_exp_mul {t s : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : 0 ≤ s) :
    1 + a * s ≤ (1 + a / t) * Real.exp (t * s) := by
  calc
    1 + a * s ≤ (1 + a / t) * (1 + t * s) := by
      rw [show (1 + a / t) * (1 + t * s) = (1 + a * s) + (a / t + t * s) by
        field_simp; ring]
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [add_comm] using Real.add_one_le_exp (t * s)) (by positivity)

/-- The prefactor of the lower comparison function after one jump. -/
def scale (ρ a L x : ℝ) : ℝ :=
  2 * overshootFactor ρ a * Real.exp (ρ * x) * (1 + a * (L - x)) / (2 + a * L)

/-- The prefactor is nonnegative in the box. -/
theorem scale_nonneg {L x : ℝ} (hp : TiltParams ρ a) (hx : x ∈ Icc 0 L) :
    0 ≤ scale ρ a L x := by
  have := hx.1.trans hx.2
  have := sub_nonneg.mpr hx.2
  have := overshootFactor_pos hp
  have := hp.a_pos
  unfold scale
  positivity

/-- The lower comparison function after a jump `e` is controlled by the jump weight (copied from
the binary `mean_le_jumpWeight`). -/
theorem mean_le_jumpWeight {L x : ℝ} (hp : TiltParams ρ a) (hx : x ∈ Icc 0 L) (e : ℝ) :
    lowerMeanBound ρ a L (x + e) ≤ ENNReal.ofReal (scale ρ a L x * jumpWeight ρ a e) := by
  have hL := hx.1.trans hx.2
  have ht := sub_nonneg.mpr hx.2
  have ha := hp.a_pos
  have hρ := hp.rho_pos
  have hc : 1 ≤ overshootFactor ρ a := one_le_overshootFactor hp
  have hD : 0 < 2 + a * L := by positivity
  by_cases hy : x + e ∈ Icc 0 L
  · rw [lowerMeanBound_of_mem hy]
    apply ENNReal.ofReal_le_ofReal
    have hprod : 1 + a * (L - (x + e)) ≤
        (1 + a * (L - x)) * (1 + a * |e|) := by
      have h := neg_abs_le e
      nlinarith [mul_le_mul_of_nonneg_left h ha.le,
        mul_nonneg (mul_nonneg ha.le ht) (mul_nonneg ha.le (abs_nonneg e))]
    have h₁ : Real.exp (ρ * (x + e)) ≤
        Real.exp (ρ * x) * Real.exp (ρ * max e 0) := by
      rw [mul_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hρ.le)) (Real.exp_nonneg _)
    have h₂ : lowerProfile ρ a L (x + e) ≤
        overshootFactor ρ a * ((1 + a * (L - x)) * (1 + a * |e|)) / (2 + a * L) := by
      unfold lowerProfile upperProfile
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod hD.le)
        (zero_le_one.trans hc)
    have h₂nonneg : 0 ≤ lowerProfile ρ a L (x + e) := by
      have hh := sub_nonneg.mpr hy.2
      have hu := overshootFactor_pos hp
      unfold lowerProfile upperProfile
      positivity
    calc
      _ ≤ Real.exp (ρ * x) * Real.exp (ρ * max e 0) *
          (overshootFactor ρ a * ((1 + a * (L - x)) * (1 + a * |e|)) / (2 + a * L)) :=
        mul_le_mul h₁ h₂ h₂nonneg (by positivity)
      _ ≤ _ := by
        unfold scale jumpWeight
        have h : 0 ≤ Real.exp (ρ * x) * Real.exp (ρ * max e 0) *
            (overshootFactor ρ a * ((1 + a * (L - x)) * (1 + a * |e|)) / (2 + a * L)) :=
          by positivity
        ring_nf at h ⊢
        linarith
  · by_cases hz : x + e < 0
    · rw [lowerMeanBound_of_neg hz, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hd : x ≤ |e| := by linarith [neg_abs_le e]
      have hprod : 1 + a * L ≤ (1 + a * (L - x)) * (1 + a * |e|) := by
        nlinarith [mul_le_mul_of_nonneg_left hd ha.le,
          mul_nonneg (mul_nonneg ha.le ht) (mul_nonneg ha.le (abs_nonneg e))]
      have hmul : (2 + a * L) ≤ 2 * ((1 + a * (L - x)) * (1 + a * |e|)) := by
        nlinarith [mul_nonneg ha.le hL]
      unfold scale jumpWeight
      calc
        1 ≤ 2 * ((1 + a * (L - x)) * (1 + a * |e|)) / (2 + a * L) :=
          (le_div_iff₀ hD).2 (by simpa only [one_mul] using hmul)
        _ ≤ _ := by
          have hE := Real.one_le_exp (mul_nonneg hρ.le hx.1)
          have hE' := Real.one_le_exp (mul_nonneg hρ.le (le_max_right e 0))
          rw [show 2 * overshootFactor ρ a * Real.exp (ρ * x) * (1 + a * (L - x)) /
            (2 + a * L) * ((1 + a * |e|) * Real.exp (ρ * max e 0)) =
              (overshootFactor ρ a * Real.exp (ρ * x) * Real.exp (ρ * max e 0)) *
                (2 * ((1 + a * (L - x)) * (1 + a * |e|)) / (2 + a * L)) by ring]
          exact le_mul_of_one_le_left (by positivity)
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hE) hE')
    · simp [lowerMeanBound, lowerBoundary, hy, hz]

omit [IsProbabilityMeasure R] in
/-- The cross term over ordered pairs of distinct root children (a d-ary version of the binary
`cost_sq_bound`). -/
theorem cost_sq_bound {L x : ℝ} (hp : TiltParams ρ a) (hx : x ∈ Icc 0 L) {K : ℝ} (hK : 0 < K)
    (hint : (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      ENNReal.ofReal (jumpWeight ρ a (r.2 i.val) * jumpWeight ρ a (r.2 j.val)) ∂R) ≤
      ENNReal.ofReal K) :
    (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      lowerMeanBound ρ a L (x + r.2 i.val) * lowerMeanBound ρ a L (x + r.2 j.val) ∂R) ≤
      ENNReal.ofReal ((4 * overshootFactor ρ a ^ 2 * K * (1 + a / (ρ / 4)) ^ 2 *
        Real.exp (ρ * L) / (2 + a * L) ^ 2) * Real.exp (ρ * x) * reward ρ L x) := by
  have hs := scale_nonneg hp hx
  have ha := hp.a_pos
  have hρ := hp.rho_pos
  have ho := overshootFactor_pos hp
  have hL := hx.1.trans hx.2
  have ht := sub_nonneg.mpr hx.2
  have hj (k : ℕ) : Measurable (fun r : Reproduction => jumpWeight ρ a (r.2 k)) :=
    (measurable_jumpWeight ρ a).comp ((measurable_pi_apply k).comp measurable_snd)
  have hjj (k l : ℕ) : Measurable (fun r : Reproduction =>
      ENNReal.ofReal (jumpWeight ρ a (r.2 k) * jumpWeight ρ a (r.2 l))) :=
    ((hj k).mul (hj l)).ennreal_ofReal
  let w (r : Reproduction) := ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
    ENNReal.ofReal (jumpWeight ρ a (r.2 i.val) * jumpWeight ρ a (r.2 j.val))
  have hm : Measurable w :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hjj i j
  have hb :
      (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        lowerMeanBound ρ a L (x + r.2 i.val) * lowerMeanBound ρ a L (x + r.2 j.val) ∂R) ≤
        ∫⁻ r, ENNReal.ofReal (scale ρ a L x ^ 2) * w r ∂R := by
    apply lintegral_mono
    intro r
    simp only [w, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine (mul_le_mul' (mean_le_jumpWeight hp hx _) (mean_le_jumpWeight hp hx _)).trans_eq ?_
    have hj0 := zero_le_one.trans (one_le_jumpWeight hp (r.2 i.val))
    rw [← ENNReal.ofReal_mul (mul_nonneg hs hj0), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  have hmom :
      (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        lowerMeanBound ρ a L (x + r.2 i.val) * lowerMeanBound ρ a L (x + r.2 j.val) ∂R) ≤
        ENNReal.ofReal (scale ρ a L x ^ 2) * ENNReal.ofReal K := by
    refine hb.trans ?_
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul_right hint _
  refine hmom.trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hA := affine_le_exp_mul ha (show 0 < ρ / 4 by positivity) ht
  have hE : (1 + a * (L - x)) ^ 2 * Real.exp (-(ρ * (L - x))) ≤
      (1 + a / (ρ / 4)) ^ 2 * reward ρ L x := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA 2)
      (Real.exp_nonneg _)).trans ?_
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
    unfold reward
    gcongr
    nlinarith [mul_nonneg hρ.le ht]
  have hD : 0 < 2 + a * L := by positivity
  have heq : scale ρ a L x ^ 2 * K =
      (4 * overshootFactor ρ a ^ 2 * K * Real.exp (ρ * L) * Real.exp (ρ * x) /
        (2 + a * L) ^ 2) * ((1 + a * (L - x)) ^ 2 * Real.exp (-(ρ * (L - x)))) := by
    unfold scale
    rw [show -(ρ * (L - x)) = ρ * x - ρ * L by ring, Real.exp_sub]
    field_simp [hD.ne', (Real.exp_pos (ρ * L)).ne']
    ring
  rw [heq]
  convert mul_le_mul_of_nonneg_left hE (by positivity :
    0 ≤ 4 * overshootFactor ρ a ^ 2 * K * Real.exp (ρ * L) * Real.exp (ρ * x) /
      (2 + a * L) ^ 2) using 1
  ring

/-! ## The second moment of the lower exits -/

/-- An exponential tilt of a nonnegative profile. -/
def weightedProfile (ρ : ℝ) (F : ℝ → ℝ≥0∞) (A z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ρ * z)) * (ENNReal.ofReal A * F z)

/-- The weighted profile is measurable. -/
theorem measurable_weightedProfile (ρ : ℝ) {F : ℝ → ℝ≥0∞} (hm : Measurable F) (A : ℝ) :
    Measurable (weightedProfile ρ F A) := by
  unfold weightedProfile
  fun_prop

/-- The one-step inequality of the weighted occupation supersolution (copied from the binary
`weightedProfile_step`). -/
theorem weightedProfile_step (hc : CriticalLaw R d ρ a) {F : ℝ → ℝ≥0∞} (hm : Measurable F)
    {A L x : ℝ} (hA : 0 ≤ A)
    (hF : ENNReal.ofReal (reward ρ L x) + (∫⁻ u, F (x + u) ∂laplaceLaw a) ≤ F x) :
    (∫⁻ u, weightedProfile ρ F A (x + u) ∂intensity R) +
        ENNReal.ofReal (A * Real.exp (ρ * x) * reward ρ L x) ≤ weightedProfile ρ F A x := by
  have h₀ : Measurable (fun u => F (x + u)) := hm.comp (measurable_const.add measurable_id)
  change (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * (x + u))) * (ENNReal.ofReal A * F (x + u))
        ∂intensity R) + _ ≤ _
  have hz : Measurable (fun u => ENNReal.ofReal A * F (x + u)) :=
    measurable_const.mul h₀
  have hcost : ENNReal.ofReal (A * Real.exp (ρ * x) * reward ρ L x) =
      ENNReal.ofReal (Real.exp (ρ * x)) *
        (ENNReal.ofReal A * ENNReal.ofReal (reward ρ L x)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_nonneg _)), ENNReal.ofReal_mul hA]
    ac_rfl
  rw [hc.lintegral_step x hz, lintegral_const_mul _ h₀, hcost, ← mul_add, ← mul_add,
    weightedProfile]
  exact mul_le_mul_right (mul_le_mul_right (by rwa [add_comm]) _) _

/-- The weighted profile at the start (copied from the binary `weightedProfile_le`). -/
theorem weightedProfile_le {F : ℝ → ℝ≥0∞} {C L x : ℝ} (hp : TiltParams ρ a) (hC : 0 ≤ C)
    (hx : x ∈ Icc 0 L) (hLρ : 1 ≤ ρ * L) (hF : F x ≤ ENNReal.ofReal (C * upperProfile a L x))
    {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (m : ℕ) :
    weightedProfile ρ F (K * B / (2 + a * L) ^ m) x ≤
      ENNReal.ofReal (K * C * (a / ρ) * (1 + ρ * x) * Real.exp (ρ * x) * B /
        (ρ * L) ^ (m + 1)) := by
  have hL := hx.1.trans hx.2
  have hρ := hp.rho_pos
  have ha := hp.a_pos
  have haρ := hp.rho_lt_a.le
  have hD : 0 < 2 + a * L := by positivity
  have hA : 0 ≤ K * B / (2 + a * L) ^ m := by positivity
  unfold weightedProfile
  refine (mul_le_mul_right (mul_le_mul_right hF _) _).trans ?_
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold upperProfile
  have he : Real.exp (ρ * x) * (K * B / (2 + a * L) ^ m *
      (C * ((1 + a * x) / (2 + a * L)))) =
      K * C * (1 + a * x) * Real.exp (ρ * x) * B / (2 + a * L) ^ (m + 1) := by
    rw [pow_succ, ← div_div]
    ring
  rw [he]
  have hnum : 1 + a * x ≤ a / ρ * (1 + ρ * x) := by
    have hn : 1 ≤ a / ρ := (le_div_iff₀ hρ).2 (by simpa using haρ)
    calc
      _ ≤ a / ρ + a * x := by gcongr
      _ = _ := by field_simp [hρ.ne']
  have hden : ρ * L ≤ 2 + a * L := by
    linarith [mul_le_mul_of_nonneg_right haρ hL]
  rw [show K * C * (a / ρ) * (1 + ρ * x) * Real.exp (ρ * x) * B =
    K * C * (a / ρ * (1 + ρ * x)) * Real.exp (ρ * x) * B by ring]
  have hn : K * C * (1 + a * x) * Real.exp (ρ * x) * B ≤
      K * C * (a / ρ * (1 + ρ * x)) * Real.exp (ρ * x) * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum (mul_nonneg hK hC)) (Real.exp_nonneg _)) hB
  have hx₀ := hx.1
  have hℓ : 0 < ρ * L := lt_of_lt_of_le zero_lt_one hLρ
  exact (div_le_div_of_nonneg_right hn (pow_nonneg hD.le _)).trans
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hℓ _)
      (pow_le_pow_left₀ hℓ.le hden _))

/-- The diagonal part of the second moment (copied from the binary `lowerMeanBound_diag_le`). -/
theorem lowerMeanBound_diag_le {L x : ℝ} (hp : TiltParams ρ a) (hx : x ∈ Icc 0 L)
    (hLρ : 1 ≤ ρ * L) :
    lowerMeanBound ρ a L x ≤ ENNReal.ofReal
      (27 * overshootFactor ρ a * (1 + ρ * x) * Real.exp (ρ * x + ρ * L) / (ρ * L) ^ 3) := by
  have ha := hp.a_pos
  have hρ := hp.rho_pos
  have ho := overshootFactor_pos hp
  have hL := hx.1.trans hx.2
  have hℓ : 0 < ρ * L := lt_of_lt_of_le zero_lt_one hLρ
  rw [lowerMeanBound_of_mem hx, Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  have hpr : upperProfile a L (L - x) ≤ 1 := by
    unfold upperProfile
    rw [div_le_iff₀ (by positivity), one_mul]
    nlinarith [mul_nonneg ha.le hx.1]
  have he := Real.add_one_le_exp (ρ * L / 3)
  have h := pow_le_pow_left₀ (show 0 ≤ ρ * L / 3 by positivity)
    (show ρ * L / 3 ≤ Real.exp (ρ * L / 3) by linarith) 3
  rw [← Real.exp_nat_mul] at h
  have hpoly : (ρ * L) ^ 3 ≤ 27 * Real.exp (ρ * L) := by
    push_cast at h
    rw [show (3 : ℝ) * (ρ * L / 3) = ρ * L by ring] at h
    nlinarith
  calc
    _ ≤ Real.exp (ρ * x) * overshootFactor ρ a := by
      unfold lowerProfile
      simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hpr
        (show 0 ≤ Real.exp (ρ * x) * overshootFactor ρ a by positivity)
    _ = Real.exp (ρ * x) * overshootFactor ρ a * 1 := (mul_one _).symm
    _ ≤ Real.exp (ρ * x) * overshootFactor ρ a *
        (27 * Real.exp (ρ * L) / (ρ * L) ^ 3) := by
      gcongr
      exact (le_div_iff₀ (by positivity)).2 (by simpa only [one_mul] using hpoly)
    _ ≤ _ := by
      have h₁ : 1 ≤ 1 + ρ * x := le_add_of_nonneg_right (mul_nonneg hρ.le hx.1)
      rw [show 27 * overshootFactor ρ a * (1 + ρ * x) *
        (Real.exp (ρ * x) * Real.exp (ρ * L)) / (ρ * L) ^ 3 =
          Real.exp (ρ * x) * overshootFactor ρ a *
            (27 * Real.exp (ρ * L) / (ρ * L) ^ 3) * (1 + ρ * x) by ring]
      exact le_mul_of_one_le_right (by positivity) h₁

/-- The second moment of the lower exits ([AidekonHuZindy2013], Lemma 14; a d-ary version of the
binary `lower_exit_sq_bound`). -/
theorem lower_exit_sq_bound (hc : CriticalLaw R d ρ a) {K : ℝ} (hK : 0 < K)
    (hK' : (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      ENNReal.ofReal (jumpWeight ρ a (r.2 i.val) * jumpWeight ρ a (r.2 j.val)) ∂R) ≤
      ENNReal.ofReal K) :
    ∃ C : ℝ, 0 < C ∧ ∀ L x, 1 ≤ ρ * L → x ∈ Icc 0 L →
      (∫⁻ ω, lowerExitProgeny L x ω ^ 2 ∂fieldLaw R) ≤
        ENNReal.ofReal (C * (1 + ρ * x) * Real.exp (ρ * x + ρ * L) / (ρ * L) ^ 3) := by
  have hp := hc.params
  obtain ⟨C, hC, hC'⟩ := exists_occupation_bound hp
  have ha := hp.a_pos
  have hρ := hp.rho_pos
  have ho := overshootFactor_pos hp
  let κ := 4 * overshootFactor ρ a ^ 2 * K * (1 + a / (ρ / 4)) ^ 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨27 * overshootFactor ρ a + κ * C * (a / ρ), by positivity, fun L x hLρ hx => ?_⟩
  have hL := hx.1.trans hx.2
  obtain ⟨F, hFm, _, hF⟩ := hC' L hL
  let A := κ * Real.exp (ρ * L) / (2 + a * L) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let G (z : ℝ) := lowerMeanBound ρ a L z + weightedProfile ρ F A z
  have hG : Measurable G := (measurable_lowerMeanBound ρ a L).add
    (measurable_weightedProfile ρ hFm A)
  have hterm (z : ℝ) (hz : z ∈ Iio (0 : ℝ)) : 1 ≤ G z := by
    dsimp [G]
    rw [lowerMeanBound_of_neg hz]
    simp
  have hstep (z : ℝ) (hz : z ∈ Icc 0 L) :
      (∫⁻ u, G (z + u) ∂intensity R) +
        (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          lowerMeanBound ρ a L (z + r.2 i.val) * lowerMeanBound ρ a L (z + r.2 j.val) ∂R) ≤
        G z := by
    have h₀ : Measurable (fun u => lowerMeanBound ρ a L (z + u)) :=
      (measurable_lowerMeanBound ρ a L).comp (measurable_const.add measurable_id)
    dsimp [G]
    rw [lintegral_add_left h₀, lintegral_lowerMeanBound hc hz, add_assoc]
    exact add_le_add_right ((add_le_add_right (cost_sq_bound hp hz hK hK') _).trans
      (weightedProfile_step hc hFm hA (hF z hz).1)) _
  have hm := measurable_exitCount (box := Icc 0 L) (exit := Iio 0) measurableSet_Icc
    measurableSet_Iio
  simp_rw [lowerExitProgeny_eq_tsum]
  refine le_trans (lintegral_tsum_exit_sq_le (Icc 0 L) (Iio 0) x (b := G x) ?_ ?_) ?_
  · intro n
    have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    change Measurable (fun ω : ReproductionField => exitCount (Icc 0 L) (Iio 0) n x ω)
    simpa only [Function.comp_def] using (hm n).comp hmx
  · intro n
    have hd : Disjoint (Icc 0 L) (Iio 0) :=
      disjoint_left.mpr fun _ hz hn => not_lt_of_ge hz.1 hn
    exact lintegral_exitCount_sq_le hc.count hd hm hG (lowerMean hc L) hterm hstep n x
  dsimp [G]
  have hdiag := lowerMeanBound_diag_le hp hx hLρ
  have hoff := weightedProfile_le hp hC.le hx hLρ (hF x hx).2 hκ.le
    (Real.exp_nonneg (ρ * L)) 2
  refine (add_le_add hdiag hoff).trans_eq ?_
  have hℓ : 0 < ρ * L := lt_of_lt_of_le zero_lt_one hLρ
  have hx' := hx.1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), Real.exp_add]
  congr 1
  ring

/-! ## The progeny tail -/

/-- The uniform progeny tail for a critical law with deterministic litters, given a bound on the
sibling jump weights and the comparison `Z ≤ #𝓛[0]` of the total surviving progeny with the
first strict lower exits (the d-ary version of the binary `critical_binary_progeny_tail_le`). -/
theorem tail_le_of_criticalLaw (hc : CriticalLaw R d ρ a) {K : ℝ} (hK : 0 < K)
    (hK' : (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      ENNReal.ofReal (jumpWeight ρ a (r.2 i.val) * jumpWeight ρ a (r.2 j.val)) ∂R) ≤
      ENNReal.ofReal K)
    (hZ : ∀ x : ℝ, ∀ᵐ ω ∂fieldLaw R, totalSurvivingProgeny x ω ≤ firstNegativeProgeny x ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      fieldLaw R {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2)) := by
  obtain ⟨C₃, h₃, G⟩ := lower_exit_sq_bound hc hK hK'
  have hH (L x : ℝ) : Measurable (fun ω => absorbedAtLevel L x ω) := by
    have hm : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_absorbedAtLevel L).comp hm
  have hG (L x : ℝ) : Measurable (fun ω => lowerExitProgeny L x ω) := by
    have hm : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_lowerExitProgeny L).comp hm
  refine tail_le_from_moments hc.params.rho_pos hc.params.rho_le_one (fieldLaw R)
    totalSurvivingProgeny absorbedAtLevel lowerExitProgeny hH hG
    (fun L x ω h => ?_) (fun L x => ?_) zero_lt_one h₃
    (fun L x hL hx hxL => ?_) (fun L x hL hx hxL => G L x hL ⟨hx, hxL⟩)
  · unfold absorbedAtLevel at h ⊢
    exact one_le_tsum_natCast_of_ne_zero h
  · filter_upwards [hZ x] with ω hω hupper
    rw [← firstNegativeProgeny_eq_lowerExitProgeny_of_no_upper_exit hupper]
    exact hω
  · simpa only [one_mul] using upper_exit_bound hc ⟨hx, hxL⟩ hL

end BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
