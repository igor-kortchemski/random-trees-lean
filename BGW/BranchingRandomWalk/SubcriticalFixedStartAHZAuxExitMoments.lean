/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxWeightedExit
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLiuLaw

/-!
# First moments of the exits above a barrier

Implementation helpers for the subcritical fixed-start AHZ asymptotic. A weighted sum over the
first strict upper exits of the barriers `0` and `L` is the full weighted exit sum from the box
`[0, L]` into `(L, ∞)`. A supersolution on the box dominating the weight above `L` bounds its mean;
a subharmonic function on the box, bounded by the weight above `L`, vanishing below zero and
dominated on the box by a contracting function, is below its mean. For the subcritical d-ary law,
the `ρ₊`-exponential is harmonic, so the number of exits `H(L)` and the exit weight `G_L` have mean
at most `exp (ρ₊ (x - L))` ([AidekonHuZindy2013], Proposition 3 in the `ρ₊`-tilted form).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite SubcriticalProgenyEstimatesAux

/-! ## Exits above a barrier as weighted exit sums -/

/-- A weighted sum over the first strict upper exits is the full weighted exit sum from `[0, L]`
into `(L, ∞)`. -/
theorem tsum_upperExit_indicator_eq (L x : ℝ) (w : ℝ → ℝ≥0∞) (ω : ReproductionField) :
    (∑' u : Address, (upperExitEvent L x u).indicator (fun ω => w (position x ω u)) ω) =
      ∑' n, ∑ u ∈ testedGeneration ω (ExitAt (Icc 0 L) (Ioi L) x ω) n,
        w (position x ω u) := by
  rw [show (∑' n, ∑ u ∈ testedGeneration ω (ExitAt (Icc 0 L) (Ioi L) x ω) n,
      w (position x ω u)) = ∑' n, ∑ u ∈ (generation (tree ω) n).filter
        (ExitAt (Icc 0 L) (Ioi L) x ω), w (position x ω u) from rfl,
    tsum_sum_filter_generation_eq_tsum_present]
  congr 1
  funext u
  have hiff : ω ∈ upperExitEvent L x u ↔
      Present (tree ω) u ∧ ExitAt (Icc 0 L) (Ioi L) x ω u := Iff.rfl
  by_cases h : ω ∈ upperExitEvent L x u
  · rw [Set.indicator_of_mem h, ite_eq_left (hiff.mp h)]
  · rw [Set.indicator_of_notMem h, ite_eq_right (fun h' => h (hiff.mpr h'))]

private theorem lintegral_iSup_wExitSum {R : Measure Reproduction} [IsProbabilityMeasure R]
    {L x : ℝ} {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator (fun ω => w (position x ω u)) ω
      ∂fieldLaw R) =
      ⨆ n, ∫⁻ ω, wExitSum (Icc 0 L) (Ioi L) w n x ω ∂fieldLaw R := by
  simp_rw [tsum_upperExit_indicator_eq, ← iSup_wExitSum]
  have hm (n : ℕ) : Measurable (fun ω => wExitSum (Icc 0 L) (Ioi L) w n x ω) := by
    have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using
      (measurable_wExitSum measurableSet_Icc measurableSet_Ioi hw n).comp hmx
  exact lintegral_iSup hm (fun n m h ω => wExitSum_mono _ _ w x ω h)

/-- A supersolution on `[0, L]` dominating the weight above `L` bounds the mean of the weighted
sum over the first strict upper exits. -/
theorem lintegral_tsum_upperExit_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {L x : ℝ} {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {F : ℝ → ℝ≥0∞} (hexitF : ∀ y, L < y → w y ≤ F y)
    (hstep : ∀ y ∈ Icc 0 L, (∫⁻ u, F (y + u) ∂intensity R) ≤ F y) :
    (∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator (fun ω => w (position x ω u)) ω
      ∂fieldLaw R) ≤ F x := by
  rw [lintegral_iSup_wExitSum hw]
  refine iSup_le fun n => lintegral_wExitSum_le hR measurableSet_Icc measurableSet_Ioi hw
    (fun y hy => hexitF y hy) hstep (fun y hy hy' => absurd hy.2 (not_le.mpr hy')) n x

/-- A subharmonic function on `[0, L]`, below the weight above `L`, zero below `0` and dominated
on `[0, L]` by a function contracting by `q < 1`, is below the mean of the weighted sum over the
first strict upper exits. -/
theorem le_lintegral_tsum_upperExit {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {L x : ℝ} {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {F B : ℝ → ℝ≥0∞} {q : ℝ≥0∞} (hq : q < 1) (hexitF : ∀ y, L < y → F y ≤ w y)
    (hout : ∀ y, y < 0 → F y = 0)
    (hharm : ∀ y ∈ Icc 0 L, F y ≤ ∫⁻ u, F (y + u) ∂intensity R)
    (hFB : ∀ y ∈ Icc 0 L, F y ≤ B y)
    (hBstep : ∀ y, (∫⁻ u, B (y + u) ∂intensity R) ≤ q * B y) (hBx : B x ≠ ⊤) :
    F x ≤ ∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator (fun ω => w (position x ω u)) ω
      ∂fieldLaw R := by
  rw [lintegral_iSup_wExitSum hw]
  set E := ⨆ n, ∫⁻ ω, wExitSum (Icc 0 L) (Ioi L) w n x ω ∂fieldLaw R
  have hn (n : ℕ) : F x ≤ E + q ^ n * B x := by
    refine (le_lintegral_wExitSum_add hR measurableSet_Icc measurableSet_Ioi hw
      (ne_top_of_lt hq) (fun y hy => hexitF y hy) (fun y hy hy' => ?_) hharm hFB hBstep n
      x).trans ?_
    · refine hout y ?_
      by_contra hy0
      exact hy ⟨not_lt.mp hy0, not_lt.mp hy'⟩
    · exact add_le_add (le_iSup (fun n => ∫⁻ ω, wExitSum (Icc 0 L) (Ioi L) w n x ω
        ∂fieldLaw R) n) le_rfl
  have hlim : Tendsto (fun n : ℕ => E + q ^ n * B x) atTop (𝓝 (E + 0 * B x)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hBx))
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim hn

/-! ## The subcritical d-ary law -/

private theorem lintegral_intensity_exp_shift (R : Measure Reproduction) [IsProbabilityMeasure R]
    (θ L y : ℝ) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (θ * (y + u - L))) ∂intensity R) =
      ENNReal.ofReal (Real.exp (θ * (y - L))) * exponentialIntensity R θ := by
  rw [exponentialIntensity, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- The `ρ₊`-exponential `exp (ρ₊ (y - L))` is harmonic for the subcritical d-ary intensity. -/
private theorem lintegral_intensity_exp_rhoPlus_shift (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (L y : ℝ) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * (y + u - L)))
      ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) =
      ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * (y - L))) := by
  rw [lintegral_intensity_exp_shift, exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub
    (Or.inr rfl), mul_one]

/-- The expected number of first strict upper exits is at most `exp (ρ₊ (x - L))`. -/
theorem lintegral_absorbedAtLevel_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (L x : ℝ) :
    ∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) ≤
      ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * (x - L))) := by
  obtain ⟨hr0, hrs, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  simp_rw [absorbedAtLevel_eq_tsum_indicator]
  exact lintegral_tsum_upperExit_le (sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub)
    (w := fun _ => 1) measurable_const
    (F := fun y => ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * (y - L))))
    (fun y hy => ENNReal.one_le_ofReal.mpr
      (Real.one_le_exp (mul_nonneg (hr0.trans hrs).le (sub_nonneg.mpr hy.le))))
    (fun y _ => (lintegral_intensity_exp_rhoPlus_shift d hd lam hlam hsub L y).le)

/-- The exit weight `G_L = Σ_u exp (ρ₋ (V(u) - L))` has mean at most `exp (ρ₊ (x - L))`. -/
theorem lintegral_subExitWeight_le' (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (L x : ℝ) :
    ∫⁻ ω, subExitWeight (sharedShiftRhoMinus d lam) L x ω
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) ≤
      ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * (x - L))) := by
  obtain ⟨hr0, hrs, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hconf (ω : ReproductionField) : subExitWeight (sharedShiftRhoMinus d lam) L x ω =
      ∑' u : Address, (upperExitEvent L x u).indicator (fun ω =>
        ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * (position x ω u - L)))) ω := by
    unfold subExitWeight
    congr 1
    funext u
    by_cases hu : ω ∈ upperExitEvent L x u
    · rw [subExitConfig_of_mem hu, Set.indicator_of_mem hu]
    · rw [subExitConfig_of_not_mem hu, Set.indicator_of_notMem hu, ENNReal.ofReal_zero]
  simp_rw [hconf]
  exact lintegral_tsum_upperExit_le (sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub)
    (w := fun y => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * (y - L))))
    (by fun_prop)
    (F := fun y => ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * (y - L))))
    (fun y hy => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hrs.le (sub_nonneg.mpr hy.le))))
    (fun y _ => (lintegral_intensity_exp_rhoPlus_shift d hd lam hlam hsub L y).le)

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
