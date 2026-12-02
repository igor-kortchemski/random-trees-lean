/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
import BGW.LocallyFinite.NongenericFluctuations
import BGW.StableTrees.StableJumpCompensationAux
import BGW.StableTrees.StablePositivity
import BGW.Analysis.RegularVariation.Karamata
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
/-!
# Narrow consumer checks for non-generic degree fluctuations
-/
@[expose] public section
namespace BGW.LocallyFinite
open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Analysis.RegularVariation
open BGW.Probability.WordStatistics
open BGW.StableTrees
open BGW.StableTrees.Attraction (IsStableAttracted norming truncSecondMoment gaussQuantile)
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open BGW.Skorokhod (D maxJump)
noncomputable section
/-- Root with two leaves, degree word `[2,0,0]`. -/
private def acceptanceRootMax : PlaneTree := .node [.leaf, .leaf]
/-- Root with one child carrying two leaves, degree word `[1,2,0,0]`. -/
private def acceptanceInteriorMax : PlaneTree := .node [.node [.leaf, .leaf]]
/-- Three-vertex chain, degree word `[1,1,0]`: root and child tie. -/
private def acceptanceTiedChain : PlaneTree := .node [.node [.leaf]]
/-- Second-maximum convention: ties retained, missing second entry is zero. -/
private theorem acceptance_secondMaxDegree_values :
    acceptanceRootMax.secondMaxDegree = 0 ∧
      acceptanceInteriorMax.secondMaxDegree = 1 ∧
      acceptanceTiedChain.secondMaxDegree = 1 ∧
      PlaneTree.leaf.secondMaxDegree = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩
/-- At `B = 1`, `u = 1/2`, the root-max tree and leaf belong to the second-maximum event;
the interior-max tree and tied chain do not. -/
private theorem acceptance_secondMax_events :
    acceptanceRootMax.toLocallyFinite ∈ finiteTreeEvent
        (fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / 1 ≤ 1 / 2) ∧
      acceptanceInteriorMax.toLocallyFinite ∉ finiteTreeEvent
        (fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / 1 ≤ 1 / 2) ∧
      acceptanceTiedChain.toLocallyFinite ∉ finiteTreeEvent
        (fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / 1 ≤ 1 / 2) ∧
      PlaneTree.leaf.toLocallyFinite ∈ finiteTreeEvent
        (fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / 1 ≤ 1 / 2) := by
  have hv := acceptance_secondMaxDegree_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ _ |>.2
      (by rw [hv.1]; norm_num)
  · intro hmem
    have h := BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ _ |>.1 hmem
    rw [hv.2.1] at h
    norm_num at h
  · intro hmem
    have h := BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ _ |>.1 hmem
    rw [hv.2.2.1] at h
    norm_num at h
  · exact BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ _ |>.2
      (by rw [hv.2.2.2]; norm_num)
/-- Fréchet values: zero at `u = 0` and at negative `u`; `exp(-1/(2√π))` at `(3/2, 1)`. -/
private theorem acceptance_stableMaxJumpCDF_values :
    stableMaxJumpCDF (3 / 2) 0 = 0 ∧ stableMaxJumpCDF (3 / 2) (-1) = 0 ∧
      stableMaxJumpCDF (3 / 2) 1 = Real.exp (-(1 / (2 * Real.sqrt Real.pi))) := by
  refine ⟨stableMaxJumpCDF_of_nonpos le_rfl, stableMaxJumpCDF_of_nonpos (by norm_num), ?_⟩
  rw [stableMaxJumpCDF_of_pos zero_lt_one]
  norm_num only [show 1 - (3 / 2 : ℝ) = -(1 / 2) by norm_num, Real.one_rpow]
  have hG := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hG
  have hGval : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by linarith
  rw [hGval]
  field_simp [Real.sqrt_ne_zero']
/-- The stable-process largest-jump law agrees with the second-maximum limit CDF. -/
private theorem acceptance_stableProcessLaw_maxJump_le {θ u : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) :
    (stableProcessLaw θ 1 : Measure (D 1 ℝ)) {f | maxJump f ≤ u} =
      ENNReal.ofReal (stableMaxJumpCDF θ u) := by
  rw [stableProcessLaw_maxJump_le hθ zero_lt_one hu,
    stableMaxJumpCDF_eq_levyTail hθ.1 hθ.2 hu]
  congr 2
  simp only [one_mul, BGW.Probability.Stable.levyConst]
  ring
/-- At index two, `-Y_1` is `N(0,2)`, so the limit CDF of the centred maximum at `0` is `1/2`. -/
private theorem acceptance_negStableLaw_cdf_zero {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    ((stableLaw α : Measure ℝ).map (fun y => -y)).real (Set.Iic 0) = 1 - 1 / α := by
  rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic]
  have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iic 0 = (Set.Iio 0)ᶜ := by ext y; simp
  rw [hpre, measure_compl measurableSet_Iio (measure_ne_top _ _), stableLaw_Iio_zero hα]
  have hfrac : 0 ≤ 1 / α := div_nonneg zero_le_one (by linarith [hα.1])
  have hle : ENNReal.ofReal (1 / α) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact (div_le_one (by linarith [hα.1])).2 (by linarith [hα.1])
  simp only [measure_univ, ENNReal.toReal_sub_of_le hle (by simp), ENNReal.toReal_one,
    ENNReal.toReal_ofReal hfrac]
private theorem acceptance_negStableLaw_two_cdf_zero :
    ((stableLaw (min 2 2) : Measure ℝ).map (fun y => -y)).real (Set.Iic 0) = 1 / 2 := by
  convert acceptance_negStableLaw_cdf_zero (α := 2) (by norm_num) using 1 <;> norm_num
/-- Reflection gives the positive exponential moment `exp (lam ^ α)`. -/
private theorem acceptance_negStableLaw_mgf {α lam : ℝ}
    (hα : 1 < α ∧ α ≤ 2) (hlam : 0 < lam) :
    ∫ x, Real.exp (lam * x) ∂((stableLaw α : Measure ℝ).map (fun y => -y)) =
      Real.exp (lam ^ α) := by
  rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
  convert integral_exp_neg_mul_stableLaw hα hlam.le using 1
  congr 1
  funext y
  ring
private theorem acceptance_shifted_rpow_sum_le (s : ℝ) (hs : 0 < s) :
    ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s - 1) ≤ 1 + 1 / s := by
  apply Real.tsum_le_of_sum_range_le (fun j => Real.rpow_nonneg (by positivity) _)
  intro N
  cases N with
  | zero => simp; positivity
  | succ N =>
      have hshift : ∀ M : ℕ,
          (∑ j ∈ Finset.range M, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-s - 1)) =
            ∑ q ∈ Finset.Ioc 1 (M + 1), (q : ℝ) ^ (-s - 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (by omega : 1 ≤ M + 1)]
      calc
        (∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1) ^ (-s - 1)) =
            ((0 : ℝ) + 1) ^ (-s - 1) +
              ∑ j ∈ Finset.range N, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-s - 1) := by
          rw [Finset.sum_range_succ', add_comm (((0 : ℝ) + 1) ^ (-s - 1))]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro j _
            congr 2
            push_cast
            ring
          · norm_num
        _ = 1 + ∑ q ∈ Finset.Ioc 1 (N + 1), (q : ℝ) ^ (-s - 1) := by
          rw [hshift]
          norm_num
        _ ≤ 1 + (1 : ℝ) ^ (-s) / s := by
          simpa only [Nat.cast_one] using add_le_add (le_refl (1 : ℝ))
            (BGW.Analysis.RegularVariation.sum_Ioc_rpow_neg_le hs le_rfl (N + 1))
        _ = 1 + 1 / s := by norm_num
private def acceptancePowerLaw (p c : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) • Measure.dirac k
private theorem acceptance_shifted_summable {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-p)) := by
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact ((summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ (-p)) 1).2 hs).congr
    (fun j => by simp only [Nat.cast_add, Nat.cast_one])
private theorem acceptancePowerLaw_tsum_tail {p c : ℝ} (hp : 1 < p) :
    ∑' k : ℕ, (k : ℝ) ^ (-p) / c = (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hg : Summable g := Summable.div_const
    (Real.summable_nat_rpow.mpr (by linarith)) c
  have hshift := hg.sum_add_tsum_nat_add 1
  change (∑' k : ℕ, g k) = _
  rw [← hshift]
  have hzero : (0 : ℝ) ^ (-p) / c = 0 := by
    rw [Real.zero_rpow (by linarith : -p ≠ 0), zero_div]
  simp only [g, Finset.sum_range_one, Nat.cast_zero, hzero, zero_add, Nat.cast_add,
    Nat.cast_one, tsum_div_const]
private theorem acceptancePowerLaw_apply (p c : ℝ) (k : ℕ) :
    acceptancePowerLaw p c {k} = ENNReal.ofReal (if k = 0 then
      1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) := by
  classical
  simp only [acceptancePowerLaw, Measure.sum_apply _ (measurableSet_singleton k),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_singleton, Pi.single_apply, Pi.one_apply, smul_eq_mul]
  let f : ℕ → ℝ≥0∞ := fun i => (if i = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((i : ℝ) ^ (-p) / c)) * if i = k then 1 else 0
  change (∑' i, f i) = ENNReal.ofReal (if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c)
  calc
    _ = f k := tsum_eq_single k (fun j hj => by simp [f, hj])
    _ = _ := by dsimp only [f]; simp only [ite_true, mul_one]; split_ifs <;> rfl
private theorem acceptancePowerLaw_probability {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    IsProbabilityMeasure (acceptancePowerLaw p c) := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  let w : ℕ → ℝ := fun k => if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else g k
  have hg : Summable g := Summable.div_const (Real.summable_nat_rpow.mpr (by linarith)) c
  have hw : Summable w := by
    apply (summable_nat_add_iff (f := w) 1).1
    exact ((summable_nat_add_iff (f := g) 1).2 hg).congr (fun k => by simp [w])
  have hwnn (k : ℕ) : 0 ≤ w k := by
    by_cases hk : k = 0
    · simp [w, hk, hbound]
    · simp only [w, hk, ↓reduceIte, g]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _) hc.le
  have hwt : ∑' k, w k = 1 := by
    have hw0 := hw.tsum_eq_add_tsum_ite 0
    have hg0 := hg.tsum_eq_add_tsum_ite 0
    calc
      ∑' k, w k = w 0 + ∑' k, if k = 0 then 0 else w k := hw0
      _ = w 0 + ∑' k, g k := by
        congr 1
        calc
          (∑' k, if k = 0 then 0 else w k) = g 0 + ∑' k, if k = 0 then 0 else g k := by
            rw [show g 0 = 0 by simp [g, Real.zero_rpow (by linarith : -p ≠ 0)], zero_add]
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [w, hk]
          _ = ∑' k, g k := hg0.symm
      _ = 1 := by rw [acceptancePowerLaw_tsum_tail hp]; simp [w]
  refine ⟨?_⟩
  change (Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) • Measure.dirac k) Set.univ = 1
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  calc
    _ = ∑' k, ENNReal.ofReal (w k) := by
      apply tsum_congr
      intro k
      simp only [w, g]
      split_ifs <;> rfl
    _ = ENNReal.ofReal (1) := by rw [← hwt, ENNReal.ofReal_tsum_of_nonneg hwnn hw]
    _ = 1 := ENNReal.ofReal_one
private theorem acceptancePowerLaw_integral {p c : ℝ} (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptancePowerLaw p c = ∑' k : ℕ, (k : ℝ) *
      (if k = 0 then 1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c
        else (k : ℝ) ^ (-p) / c) := by
  classical
  rw [acceptancePowerLaw, integral_sum_dirac (c := fun k : ℕ => if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) (f := fun k : ℕ => (k : ℝ))
    (x := fun k : ℕ => k) (fun _ => by split_ifs <;> exact ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]
  split_ifs with hk
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hbound)]
    ring
  · rw [ENNReal.toReal_ofReal
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le)]
    ring
private theorem acceptancePowerLaw_mean {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptancePowerLaw p c =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1)) / c := by
  rw [acceptancePowerLaw_integral hc hbound]
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hterm : Summable (fun k : ℕ => (k : ℝ) * g k) := by
    have hs' : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-p + 1) / c) :=
      (acceptance_shifted_summable (p := p - 1) (by linarith)).div_const c |>.congr
        (fun k => by rw [show -(p - 1) = -p + 1 by ring])
    apply (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * g k) 1).1
    exact hs'.congr (fun k => by
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring)
  have hshift := hterm.sum_add_tsum_nat_add 1
  calc
    ∑' k : ℕ, (k : ℝ) * (if k = 0 then
        1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) =
        ∑' k : ℕ, (k : ℝ) * g k := by
      apply tsum_congr
      intro k
      by_cases hk : k = 0 <;> simp [hk, g]
    _ = ∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1) / c := by
      rw [← hshift]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add]
      apply tsum_congr
      intro j
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring
    _ = _ := tsum_div_const
private theorem acceptancePowerLaw_real_apply_ne_zero {p c : ℝ} {k : ℕ} (hc : 0 < c)
    (hk : k ≠ 0) : (acceptancePowerLaw p c).real {k} = (k : ℝ) ^ (-p) / c := by
  rw [measureReal_def, acceptancePowerLaw_apply]
  simp only [hk, ↓reduceIte]
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le
/-- Fixture A: `μ_k = k^(-5/2)/4`, `θ = 3/2`. -/
private def acceptanceOffspringA : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4)
    else ENNReal.ofReal ((k : ℝ) ^ (-(5 / 2 : ℝ)) / 4)) • Measure.dirac k
/-- Fixture B: `μ_k = k^(-4)/2`, `θ = 3`. -/
private def acceptanceOffspringB : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(4 : ℝ))) / 2)
    else ENNReal.ofReal ((k : ℝ) ^ (-(4 : ℝ)) / 2)) • Measure.dirac k
/-- Fixture C: `μ_k = k^(-3)/4`, `θ = 2`, `L ≡ 1/4`, infinite variance. -/
private def acceptanceOffspringC : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 4)
    else ENNReal.ofReal ((k : ℝ) ^ (-(3 : ℝ)) / 4)) • Measure.dirac k
/-- The slowly varying function of fixture D: `x ↦ 1 / (4 log(x + 2)^2)`. -/
private def acceptanceSlowD (x : ℝ) : ℝ := 1 / (4 * Real.log (x + 2) ^ 2)
/-- Fixture D: `μ_k = k^(-3) / (4 log(k+2)^2)`, `θ = 2`, finite variance. -/
private def acceptanceOffspringD : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - ∑' j : ℕ,
        ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1))
    else ENNReal.ofReal ((k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k)) • Measure.dirac k
private theorem acceptanceSlowD_nonneg (x : ℝ) : 0 ≤ acceptanceSlowD x := by
  unfold acceptanceSlowD
  positivity
private theorem acceptanceSlowD_pos {x : ℝ} (hx : 0 ≤ x) : 0 < acceptanceSlowD x := by
  have hlog : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  unfold acceptanceSlowD
  positivity
private theorem acceptanceSlowD_le_one_div_four {k : ℕ} (hk : k ≠ 0) :
    acceptanceSlowD k ≤ 1 / 4 := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk3 : (3 : ℝ) ≤ k + 2 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    linarith
  have hlog : 1 < Real.log ((k : ℝ) + 2) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 (Real.exp_one_lt_three.trans_le hk3)
  apply div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 4)
  nlinarith [sq_nonneg (Real.log ((k : ℝ) + 2))]
private theorem acceptanceD_rpow_le {p : ℝ} {k : ℕ} (hk : k ≠ 0) :
    (k : ℝ) ^ (-p) * acceptanceSlowD k ≤ (k : ℝ) ^ (-p) / 4 := by
  calc
    (k : ℝ) ^ (-p) * acceptanceSlowD k ≤ (k : ℝ) ^ (-p) * (1 / 4) :=
      mul_le_mul_of_nonneg_left (acceptanceSlowD_le_one_div_four hk)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (k : ℝ) ^ (-p) / 4 := by ring
private theorem acceptanceD_summable_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => (k : ℝ) ^ (-p) * acceptanceSlowD k) := by
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_rpow.mpr (show -p < -1 by linarith)).div_const 4) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (acceptanceSlowD_nonneg k))]
  exact acceptanceD_rpow_le (p := p) (k := k) (Nat.ne_of_gt hk)
private theorem acceptanceD_tail_sum_le {p : ℝ} (hp : 1 < p) :
    ∑' j : ℕ, ((j : ℝ) + 1) ^ (-p) * acceptanceSlowD ((j : ℝ) + 1) ≤
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / 4 := by
  rw [← tsum_div_const]
  have hsmall : Summable (fun j : ℕ =>
      ((j : ℝ) + 1) ^ (-p) * acceptanceSlowD ((j : ℝ) + 1)) := by
    apply (summable_nat_add_iff (f := fun k : ℕ =>
      (k : ℝ) ^ (-p) * acceptanceSlowD k) 1).2 (acceptanceD_summable_rpow hp) |>.congr
    intro j
    simp only [Nat.cast_add, Nat.cast_one]
  exact hsmall.tsum_le_tsum (fun j => by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (acceptanceD_rpow_le (p := p) (k := j + 1) (by omega)))
    ((acceptance_shifted_summable hp).div_const 4)
private theorem acceptance_log_mul_add_div_log_add_atTop {a : ℝ}
    (ha : 0 < a) (b d : ℝ) :
    Tendsto (fun x : ℝ => Real.log (a * x + b) / Real.log (x + d)) atTop (𝓝 1) := by
  have hax : Tendsto (fun x : ℝ => a * x) atTop atTop := tendsto_id.const_mul_atTop ha
  have hxd : Tendsto (fun x : ℝ => x + d) atTop atTop :=
    tendsto_atTop_add_const_right _ d tendsto_id
  have hlogden : Tendsto (fun x : ℝ => Real.log (x + d)) atTop atTop :=
    Real.tendsto_log_atTop.comp hxd
  have h₁ : Tendsto (fun x : ℝ => Real.log (a * x + b) - Real.log (a * x))
      atTop (𝓝 0) := (Real.tendsto_log_comp_add_sub_log b).comp hax
  have h₂ : Tendsto (fun x : ℝ => Real.log (a * x) - Real.log x)
      atTop (𝓝 (Real.log a)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_mul ha.ne' hx.ne']
    ring
  have h₃ : Tendsto (fun x : ℝ => Real.log x - Real.log (x + d))
      atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using (Real.tendsto_log_comp_add_sub_log d).neg
  have hraw := (h₁.add h₂).add h₃
  have hraw' : Tendsto (fun x : ℝ =>
      (Real.log (a * x + b) - Real.log (a * x)) +
        (Real.log (a * x) - Real.log x) + (Real.log x - Real.log (x + d)))
      atTop (𝓝 (Real.log a)) := by simpa only [zero_add, add_zero] using hraw
  have hsub : Tendsto (fun x : ℝ => Real.log (a * x + b) - Real.log (x + d))
      atTop (𝓝 (Real.log a)) := by
    apply hraw'.congr'
    filter_upwards [] with x
    ring
  have htrend := (tendsto_const_nhds (x := (1 : ℝ))).add (hsub.div_atTop hlogden)
  have hfinal : Tendsto (fun x : ℝ => Real.log (a * x + b) / Real.log (x + d))
      atTop (𝓝 (1 + 0)) := by
    apply htrend.congr'
    filter_upwards [hxd.eventually_gt_atTop 1] with x hx
    have hlog : Real.log (x + d) ≠ 0 := (Real.log_pos hx).ne'
    field_simp [hlog]
    ring
  simpa using hfinal
private theorem acceptanceSlowD_slowlyVarying : SlowlyVarying acceptanceSlowD := by
  intro a ha
  have hlog := (acceptance_log_mul_add_div_log_add_atTop ha 2 2).inv₀ one_ne_zero
  have hpow := hlog.pow 2
  have heq : (fun x : ℝ => acceptanceSlowD (a * x) / acceptanceSlowD x) =ᶠ[atTop]
      (fun x : ℝ => (Real.log (a * x + 2) / Real.log (x + 2))⁻¹ ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h₁ := acceptanceSlowD_pos (mul_pos ha hx).le
    have h₂ := acceptanceSlowD_pos hx.le
    dsimp only [acceptanceSlowD]
    field_simp [h₁.ne', h₂.ne']
  simpa only [inv_one, one_pow] using hpow.congr' heq.symm
private theorem acceptanceOffspringD_apply (k : ℕ) :
    acceptanceOffspringD {k} = ENNReal.ofReal (if k = 0 then
      1 - ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1)
      else (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k) := by
  classical
  simp only [acceptanceOffspringD, Measure.sum_apply _ (measurableSet_singleton k),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_singleton, Pi.single_apply, Pi.one_apply, smul_eq_mul]
  let f : ℕ → ℝ≥0∞ := fun i => (if i = 0 then ENNReal.ofReal (1 - ∑' j : ℕ,
    ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1))
    else ENNReal.ofReal ((i : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD i)) * if i = k then 1 else 0
  change (∑' i, f i) = _
  calc
    _ = f k := tsum_eq_single k (fun j hj => by simp [f, hj])
    _ = _ := by dsimp only [f]; simp only [ite_true, mul_one]; split_ifs <;> rfl
private theorem acceptanceOffspringD_real_apply_ne_zero {k : ℕ} (hk : k ≠ 0) :
    acceptanceOffspringD.real {k} = (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k := by
  rw [measureReal_def, acceptanceOffspringD_apply]
  simp only [hk, ↓reduceIte]
  rw [ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (acceptanceSlowD_nonneg k)
private theorem acceptanceOffspringD_probability
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
      acceptanceSlowD ((j : ℝ) + 1)) ≤ 1) : IsProbabilityMeasure acceptanceOffspringD := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k
  let w : ℕ → ℝ := fun k => if k = 0 then 1 - ∑' j : ℕ,
    ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1) else g k
  have hg : Summable g := acceptanceD_summable_rpow (by norm_num)
  have hw : Summable w := by
    apply (summable_nat_add_iff (f := w) 1).1
    exact ((summable_nat_add_iff (f := g) 1).2 hg).congr (fun k => by simp [w, g])
  have hwnn (k : ℕ) : 0 ≤ w k := by
    by_cases hk : k = 0
    · simp only [w, hk, ↓reduceIte]
      exact sub_nonneg.mpr hbound
    · simp only [w, hk, ↓reduceIte, g]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (acceptanceSlowD_nonneg k)
  have hwt : ∑' k, w k = 1 := by
    have hw0 := hw.tsum_eq_add_tsum_ite 0
    have hg0 := hg.tsum_eq_add_tsum_ite 0
    calc
      ∑' k, w k = w 0 + ∑' k, if k = 0 then 0 else w k := hw0
      _ = w 0 + ∑' k, g k := by
        congr 1
        calc
          (∑' k, if k = 0 then 0 else w k) = g 0 + ∑' k, if k = 0 then 0 else g k := by
            rw [show g 0 = 0 by simp [g], zero_add]
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [w, hk]
          _ = ∑' k, g k := hg0.symm
      _ = 1 := by
        have hshift := hg.sum_add_tsum_nat_add 1
        simp only [g, Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow
          (by norm_num : -(3 : ℝ) ≠ 0), zero_mul, zero_add, Nat.cast_add,
          Nat.cast_one] at hshift
        rw [← hshift]
        simp [w, g]
  refine ⟨?_⟩
  change (Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
        acceptanceSlowD ((j : ℝ) + 1))
    else ENNReal.ofReal ((k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k)) • Measure.dirac k)
      Set.univ = 1
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  calc
    _ = ∑' k, ENNReal.ofReal (w k) := by
      apply tsum_congr
      intro k
      simp only [w, g]
      split_ifs <;> rfl
    _ = ENNReal.ofReal (1) := by rw [← hwt, ENNReal.ofReal_tsum_of_nonneg hwnn hw]
    _ = 1 := ENNReal.ofReal_one
private local instance acceptanceOffspringA_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringA := by
  change IsProbabilityMeasure (acceptancePowerLaw (5 / 2) 4)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith
private local instance acceptanceOffspringB_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringB := by
  change IsProbabilityMeasure (acceptancePowerLaw 4 2)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith
private local instance acceptanceOffspringC_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringC := by
  change IsProbabilityMeasure (acceptancePowerLaw 3 4)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith
private local instance acceptanceOffspringD_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringD := by
  apply acceptanceOffspringD_probability
  have hle := acceptanceD_tail_sum_le (p := 3) (by norm_num)
  have hbound := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  norm_num at hle hbound ⊢
  linarith
/-- Fixture A satisfies `(H_{3/2})` with `L ≡ 1/4`. -/
private theorem acceptanceOffspringA_isNongeneric :
    IsNongenericLaw acceptanceOffspringA (3 / 2) (fun _ => 1 / 4) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) / 4 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw (5 / 2) 4) = _
    simpa only [show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 5 / 2) (c := 4) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (1 / 2 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringA := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw (5 / 2) 4).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (3 / 2 : ℝ) = 5 / 2 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith
/-- Fixture B satisfies `(H_3)` with `L ≡ 1/2`. -/
private theorem acceptanceOffspringB_isNongeneric :
    IsNongenericLaw acceptanceOffspringB 3 (fun _ => 1 / 2) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(4 : ℝ))) / 2 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringB =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 2 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw 4 2) = _
    simpa only [show -(4 : ℝ) + 1 = -(3 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 4) (c := 2) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringB := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw 4 2).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (3 : ℝ) = 4 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith
/-- Fixture C satisfies `(H_2)` with `L ≡ 1/4`. -/
private theorem acceptanceOffspringC_isNongeneric :
    IsNongenericLaw acceptanceOffspringC 2 (fun _ => 1 / 4) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 4 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringC =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ))) / 4 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw 3 4) = _
    simpa only [show -(3 : ℝ) + 1 = -(2 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 3) (c := 4) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (1 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringC := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(2 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw 3 4).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (2 : ℝ) = 3 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith
/-- Fixture D satisfies `(H_2)` with `L = acceptanceSlowD`. -/
private theorem acceptanceOffspringD_integral
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
      acceptanceSlowD ((j : ℝ) + 1)) ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptanceOffspringD = ∑' k : ℕ, (k : ℝ) * (if k = 0 then
      1 - ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1)
      else (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k) := by
  classical
  rw [acceptanceOffspringD, integral_sum_dirac (c := fun k : ℕ => if k = 0 then
      ENNReal.ofReal (1 - ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
        acceptanceSlowD ((j : ℝ) + 1))
    else ENNReal.ofReal ((k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k))
    (f := fun k : ℕ => (k : ℝ)) (x := fun k : ℕ => k)
    (fun _ => by split_ifs <;> exact ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]
  split_ifs with hk
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hbound)]
    ring
  · rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (acceptanceSlowD_nonneg k))]
    ring
private theorem acceptanceOffspringD_mean
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
      acceptanceSlowD ((j : ℝ) + 1)) ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptanceOffspringD = ∑' j : ℕ,
      ((j : ℝ) + 1) ^ (-(2 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1) := by
  rw [acceptanceOffspringD_integral hbound]
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k
  have hterm : Summable (fun k : ℕ => (k : ℝ) * g k) := by
    apply (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * g k) 1).1
    have hs' : Summable (fun j : ℕ =>
        ((j : ℝ) + 1) ^ (-(2 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1)) := by
      apply (summable_nat_add_iff (f := fun k : ℕ =>
        (k : ℝ) ^ (-(2 : ℝ)) * acceptanceSlowD k) 1).2
        (acceptanceD_summable_rpow (by norm_num)) |>.congr
      intro j
      simp only [Nat.cast_add, Nat.cast_one]
    exact hs'.congr (fun k => by
      dsimp only [g]
      push_cast
      rw [show -(2 : ℝ) = 1 + -(3 : ℝ) by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one]
      ring)
  have hshift := hterm.sum_add_tsum_nat_add 1
  calc
    ∑' k : ℕ, (k : ℝ) * (if k = 0 then
        1 - ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1)
        else (k : ℝ) ^ (-(3 : ℝ)) * acceptanceSlowD k) = ∑' k : ℕ, (k : ℝ) * g k := by
      apply tsum_congr
      intro k
      by_cases hk : k = 0 <;> simp [hk, g]
    _ = ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1) := by
      rw [← hshift]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add]
      apply tsum_congr
      intro j
      dsimp only [g]
      push_cast
      rw [show -(2 : ℝ) = 1 + -(3 : ℝ) by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one]
      ring
private theorem acceptanceD_second_summable :
    Summable (fun k : ℕ => (k : ℝ) ^ (-(1 : ℝ)) * acceptanceSlowD k) := by
  let f : ℝ → ℝ := fun x => x⁻¹ / Real.log x ^ 2
  have hanti : AntitoneOn f (Set.Ici 3) := by
    intro x hx y hy hxy
    have hxpos : 0 < x := by linarith [show (3 : ℝ) ≤ x from hx]
    have hypos : 0 < y := by linarith [show (3 : ℝ) ≤ y from hy]
    have hxone : 1 < x := by linarith [show (3 : ℝ) ≤ x from hx]
    have hyone : 1 < y := by linarith [show (3 : ℝ) ≤ y from hy]
    have hxlog : 0 < Real.log x := Real.log_pos hxone
    have hylog : 0 < Real.log y := Real.log_pos hyone
    dsimp only [f]
    rw [← one_div x, ← one_div y, div_div, div_div]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos hxpos (sq_pos_of_pos hxlog))
    apply mul_le_mul hxy
    · exact (sq_le_sq₀ hxlog.le hylog.le).2 (Real.log_le_log hxpos hxy)
    · exact sq_nonneg _
    · exact hypos.le
  have hreal : Summable (fun n : ℕ => f n) :=
    AntitoneOn.summable_of_integrableOn_Ioi (f := f) (N := 3) hanti
      (integrableOn_inv_div_log_sq_Ioi (by norm_num : (1 : ℝ) < 3))
      (fun x hx => by
        have hxpos : 0 < x := by linarith [show (3 : ℝ) < x from hx]
        exact div_nonneg (inv_nonneg.mpr hxpos.le) (sq_nonneg _))
  apply (hreal.div_const 4).of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop 3] with k hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkone : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos hkone
  have hlogshift : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
  have hsquare : Real.log (k : ℝ) ^ 2 ≤ Real.log ((k : ℝ) + 2) ^ 2 :=
    (sq_le_sq₀ hlog.le hlogshift.le).2 (Real.log_le_log hkpos (by linarith))
  have heq1 : (k : ℝ) ^ (-(1 : ℝ)) * acceptanceSlowD k =
      1 / (4 * (k : ℝ) * Real.log ((k : ℝ) + 2) ^ 2) := by
    dsimp only [acceptanceSlowD]
    rw [Real.rpow_neg hkpos.le, Real.rpow_one]
    field_simp [hlogshift.ne']
  have heq2 : f k / 4 = 1 / (4 * (k : ℝ) * Real.log (k : ℝ) ^ 2) := by
    dsimp only [f]
    field_simp [hlog.ne', hkpos.ne']
  rw [heq1, heq2]
  have hnorm : 0 ≤ 1 / (4 * (k : ℝ) * Real.log ((k : ℝ) + 2) ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnorm]
  apply one_div_le_one_div_of_le (by positivity : 0 < 4 * (k : ℝ) * Real.log (k : ℝ) ^ 2)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsquare
    (show 0 ≤ 4 * (k : ℝ) by positivity)
private theorem acceptanceOffspringD_isNongeneric :
    IsNongenericLaw acceptanceOffspringD 2 acceptanceSlowD := by
  have hle3 := acceptanceD_tail_sum_le (p := 3) (by norm_num)
  have hc3 := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) *
      acceptanceSlowD ((j : ℝ) + 1)) ≤ 1 := by
    norm_num at hle3 hc3 ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringD = ∑' j : ℕ,
      ((j : ℝ) + 1) ^ (-(2 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1) :=
    acceptanceOffspringD_mean hprob
  have hs : Summable (fun j : ℕ =>
      ((j : ℝ) + 1) ^ (-(2 : ℝ)) * acceptanceSlowD ((j : ℝ) + 1)) := by
    apply (summable_nat_add_iff (f := fun k : ℕ =>
      (k : ℝ) ^ (-(2 : ℝ)) * acceptanceSlowD k) 1).2
      (acceptanceD_summable_rpow (by norm_num)) |>.congr
    intro j
    simp only [Nat.cast_add, Nat.cast_one]
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringD := by
    rw [hmean]
    exact hs.tsum_pos (fun j => mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (acceptanceSlowD_nonneg _)) 0 (by
        norm_num only [Nat.cast_zero, zero_add, Real.one_rpow, one_mul]
        exact acceptanceSlowD_pos zero_le_one)
  refine ⟨by norm_num, ?_, acceptanceSlowD_slowlyVarying, ?_, ?_, ?_, hmfirst, ?_⟩
  · unfold acceptanceSlowD
    fun_prop
  · intro x hx
    exact acceptanceSlowD_nonneg x
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact acceptanceSlowD_pos hx
  · intro k hk
    rw [acceptanceOffspringD_real_apply_ne_zero (by omega : k ≠ 0),
      show 1 + (2 : ℝ) = 3 by norm_num, Real.rpow_neg (by positivity)]
    dsimp only [acceptanceSlowD]
    ring
  · rw [hmean]
    have hle2 := acceptanceD_tail_sum_le (p := 2) (by norm_num)
    have hc2 := acceptance_shifted_rpow_sum_le (1 : ℝ) (by norm_num)
    norm_num at hle2 hc2 ⊢
    linarith
/-- The two variance cases at `θ = 2`: C has infinite variance, D finite variance. -/
private theorem acceptance_variance_cases_at_two :
    ¬ MemLp (fun k : ℕ => (k : ℝ)) 2 acceptanceOffspringC ∧
      MemLp (fun k : ℕ => (k : ℝ)) 2 acceptanceOffspringD := by
  constructor
  · intro hvar
    have hi := hvar.integrable_sq
    rw [← Measure.sum_smul_dirac acceptanceOffspringC] at hi
    have hs := hi.summable_of_dirac
    have hsreal : Summable (fun k : ℕ => (k : ℝ) ^ 2 * acceptanceOffspringC.real {k}) := by
      simpa only [id_eq, Real.norm_of_nonneg (sq_nonneg _), Measure.real, mul_comm] using hs
    have hs' : Summable (fun k : ℕ => (k : ℝ) ^ (-(1 : ℝ)) / 4) :=
      hsreal.congr (fun k => by
        by_cases hk : k = 0
        · simp [hk]
        · change (k : ℝ) ^ 2 * (acceptancePowerLaw 3 4).real {k} = _
          rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) hk]
          have hkR : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
          have hpow : (k : ℝ) ^ 2 * (k : ℝ) ^ (-(3 : ℝ)) = (k : ℝ) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_two, ← Real.rpow_add hkR]
            norm_num
          calc
            (k : ℝ) ^ 2 * ((k : ℝ) ^ (-(3 : ℝ)) / 4) =
                ((k : ℝ) ^ 2 * (k : ℝ) ^ (-(3 : ℝ))) / 4 := by ring
            _ = (k : ℝ) ^ (-(1 : ℝ)) / 4 := by rw [hpow])
    have hdiv : ¬ Summable (fun k : ℕ => (k : ℝ) ^ (-(1 : ℝ))) := by
      intro hsum
      have h := Real.summable_nat_rpow.mp hsum
      norm_num at h
    apply hdiv
    exact (hs'.mul_left 4).congr (fun k => by ring)
  · have hs : Summable (fun k : ℕ => (k : ℝ) ^ 2 * acceptanceOffspringD.real {k}) :=
      acceptanceD_second_summable.congr (fun k => by
        by_cases hk : k = 0
        · simp [hk]
        · rw [acceptanceOffspringD_real_apply_ne_zero hk]
          have hkR : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
          have hpow : (k : ℝ) ^ 2 * (k : ℝ) ^ (-(3 : ℝ)) = (k : ℝ) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_two, ← Real.rpow_add hkR]
            norm_num
          rw [← hpow]
          ring)
    apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    rw [← Measure.sum_smul_dirac acceptanceOffspringD]
    apply integrable_sum_dirac (fun k => measure_ne_top _ _)
    simpa only [measureReal_def, Real.norm_of_nonneg (sq_nonneg _), mul_comm] using hs
/-- Fixture A: the Fréchet limit at `u = 0` (continuous extension), at `u = 1`, and in the
printed form `exp(u^(-3/2) / Γ(-1/2))` at every `u > 0`. -/
private theorem acceptanceOffspringA_frechet :
    let B := norming (incrementLaw acceptanceOffspringA) (min (3 / 2) 2)
    Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringA)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ 0))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringA)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ 1))
      atTop (𝓝 (Real.exp (-(1 / (2 * Real.sqrt Real.pi))))) ∧
    ∀ u : ℝ, 0 < u → Tendsto (fun n : ℕ =>
      ((bienaymeLaw acceptanceOffspringA)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ u))
      atTop (𝓝 (Real.exp (u ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 - 3 / 2)))) := by
  dsimp only
  let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringA = 1 - γ := by dsimp [γ]; ring
  have hB := acceptanceOffspringA_isNongeneric.isStableAttracted_norming hγ
  have hmain (u : ℝ) := nongeneric_secondMaxDegree_frechet
    acceptanceOffspringA_isNongeneric (by norm_num) hB u
  refine ⟨?_, ?_, ?_⟩
  · simpa only [stableMaxJumpCDF_of_nonpos le_rfl] using hmain 0
  · simpa only [acceptance_stableMaxJumpCDF_values.2.2] using hmain 1
  · intro u hu
    simpa only [stableMaxJumpCDF_of_pos hu] using hmain u
/-- Fixture A: the reflected stable limit gives the centred-maximum CDF value `1/3` at zero. -/
private theorem acceptanceOffspringA_maxDegree_centered :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
    let B := norming (incrementLaw acceptanceOffspringA) (min (3 / 2) 2)
    Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringA)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / B n ≤ 0)) atTop (𝓝 (1 / 3)) := by
  dsimp only
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA) := by ring
  have hB := acceptanceOffspringA_isNongeneric.isStableAttracted_norming hγ
  have hh := nongeneric_maxDegree_centered_tendsto acceptanceOffspringA_isNongeneric hB 0
  have hα : (1 : ℝ) < min (3 / 2) 2 ∧ min (3 / 2 : ℝ) 2 ≤ (2 : ℝ) := by norm_num
  have hval : ((stableLaw (min (3 / 2) 2) : Measure ℝ).map (fun y => -y)).real
      (Set.Iic 0) = 1 / 3 := by
    convert acceptance_negStableLaw_cdf_zero (α := min (3 / 2 : ℝ) 2) hα using 1
    norm_num
  simpa only [hval] using hh
/-- Reflection at index two is the centred Gaussian of variance two. -/
private theorem acceptance_negStableLaw_two_eq_gaussian :
    (stableLaw 2 : Measure ℝ).map (fun y => -y) = gaussianReal 0 2 := by
  rw [stableLaw_two, show (fun y : ℝ => -y) = fun y => (-1 : ℝ) * y by
    funext y; ring, gaussianReal_map_const_mul]
  norm_num
/-- Common replay of both centred-maximum limits on the Gaussian branch. -/
private theorem acceptance_gaussian_maxDegree_pair
    {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} {L : ℝ → ℝ}
    {γ : ℝ} {B : ℕ → ℝ} (h : IsNongenericLaw μ θ L) (hθ : 2 ≤ θ)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / B n ≤ 0)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / B n ≤ 1))
      atTop (𝓝 ((gaussianReal 0 2 : Measure ℝ).real (Set.Iic 1))) := by
  have hmin : min θ 2 = 2 := min_eq_right hθ
  have h0 := nongeneric_maxDegree_centered_tendsto h hB 0
  have h1 := nongeneric_maxDegree_centered_tendsto h hB 1
  have hzero : ((stableLaw 2 : Measure ℝ).map (fun y => -y)).real (Set.Iic 0) = 1 / 2 := by
    simpa only [min_self] using acceptance_negStableLaw_two_cdf_zero
  rw [hmin, hzero] at h0
  rw [hmin, acceptance_negStableLaw_two_eq_gaussian] at h1
  exact ⟨h0, h1⟩
/-- Fixture B (`θ = 3`, finite variance): centred maximum at `x = 0` and `x = 1`, with
`B = σ √(n/2)`. -/
private theorem acceptanceOffspringB_maxDegree_centered :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB
    let σ : ℝ := Real.sqrt (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ))
      acceptanceOffspringB)
    Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringB)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / (σ * Real.sqrt ((n : ℝ) / 2)) ≤ 0))
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringB)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / (σ * Real.sqrt ((n : ℝ) / 2)) ≤ 1))
      atTop (𝓝 ((gaussianReal 0 2 : Measure ℝ).real (Set.Iic 1))) := by
  dsimp only
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringB =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB) := by ring
  have hvar : MemLp (fun k : ℕ => (k : ℝ)) 2 acceptanceOffspringB :=
    acceptanceOffspringB_isNongeneric.memLp_two_of_two_lt (by norm_num)
  have hB := acceptanceOffspringB_isNongeneric.isStableAttracted_finiteVariance hγ hvar
  exact acceptance_gaussian_maxDegree_pair acceptanceOffspringB_isNongeneric (by norm_num) hB
/-- Fixture B: the public bridge theorem applies to every bounded continuous test function. -/
private theorem acceptanceOffspringB_bridgeMaxDegree_centered
    (f : BoundedContinuousFunction ℝ ℝ) :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB
    let σ : ℝ := Real.sqrt (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ))
      acceptanceOffspringB)
    Tendsto (fun n : ℕ => ∫ ω,
      f (((listMaxDegree (List.ofFn ω) : ℝ) - γ * n) /
        (σ * Real.sqrt ((n : ℝ) / 2))) ∂(bridgeCountsLaw acceptanceOffspringB n))
      atTop (𝓝 (∫ y, f (-y) ∂(stableLaw (min 3 2) : Measure ℝ))) := by
  dsimp only
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringB =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB) := by ring
  have hvar : MemLp (fun k : ℕ => (k : ℝ)) 2 acceptanceOffspringB :=
    acceptanceOffspringB_isNongeneric.memLp_two_of_two_lt (by norm_num)
  exact nongeneric_bridgeMaxDegree_centered_tendsto acceptanceOffspringB_isNongeneric
    (acceptanceOffspringB_isNongeneric.isStableAttracted_finiteVariance hγ hvar) f
/-- Fixture C (`θ = 2`, infinite variance): second maximum to zero with the Gaussian-branch
norming, and centred maximum at `x = 0` and `x = 1`, using the variance branch. -/
private theorem acceptanceOffspringC_two_infiniteVariance :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringC
    let B := norming (incrementLaw acceptanceOffspringC) (min 2 2)
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      ((bienaymeLaw acceptanceOffspringC)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => ε < (PlaneTree.secondMaxDegree t : ℝ) / B n))
      atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringC)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / B n ≤ 0)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringC)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / B n ≤ 1))
      atTop (𝓝 ((gaussianReal 0 2 : Measure ℝ).real (Set.Iic 1))) := by
  dsimp only
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringC =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringC) := by ring
  have hvar : ¬ MemLp (fun k : ℕ => (k : ℝ)) 2 acceptanceOffspringC :=
    acceptance_variance_cases_at_two.1
  have hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (incrementLaw acceptanceOffspringC) := by
    intro hi
    apply hvar
    rw [incrementLaw, integrable_map_measure (by fun_prop)
      (measurable_of_countable _).aemeasurable] at hi
    have hm : MemLp (fun k : ℕ => (((k : ℤ) - 1 : ℤ) : ℝ)) 2 acceptanceOffspringC :=
      (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hi
    convert hm.add (memLp_const (1 : ℝ)) using 1
    funext k
    simp only [Pi.add_apply]
    push_cast
    ring
  have hnorm : norming (incrementLaw acceptanceOffspringC) (min 2 2) = fun n =>
      Real.sqrt (n * truncSecondMoment (incrementLaw acceptanceOffspringC)
        (gaussQuantile (incrementLaw acceptanceOffspringC) n) / 2) := by
    funext n
    simp [norming, hsq]
  have hB := acceptanceOffspringC_isNongeneric.isStableAttracted_norming hγ
  rw [hnorm] at hB ⊢
  refine ⟨?_, acceptance_gaussian_maxDegree_pair acceptanceOffspringC_isNongeneric le_rfl hB⟩
  intro ε hε
  exact nongeneric_secondMaxDegree_tendsto_zero acceptanceOffspringC_isNongeneric le_rfl hB hε
/-- Fixture D (`θ = 2`, finite variance): second maximum to zero with `B = σ √(n/2)` through
the finite-variance wrapper, and centred maximum at `x = 0` and `x = 1`. -/
private theorem acceptanceOffspringD_two_finiteVariance :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringD
    let σ : ℝ := Real.sqrt (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ))
      acceptanceOffspringD)
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      ((bienaymeLaw acceptanceOffspringD)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => ε < (PlaneTree.secondMaxDegree t : ℝ) /
          (σ * Real.sqrt ((n : ℝ) / 2))))
      atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringD)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / (σ * Real.sqrt ((n : ℝ) / 2)) ≤ 0))
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringD)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / (σ * Real.sqrt ((n : ℝ) / 2)) ≤ 1))
      atTop (𝓝 ((gaussianReal 0 2 : Measure ℝ).real (Set.Iic 1))) := by
  dsimp only
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringD =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringD) := by ring
  have hvar : MemLp (fun k : ℕ => (k : ℝ)) 2 acceptanceOffspringD :=
    acceptance_variance_cases_at_two.2
  have hB := acceptanceOffspringD_isNongeneric.isStableAttracted_finiteVariance hγ hvar
  have hpair := acceptance_gaussian_maxDegree_pair acceptanceOffspringD_isNongeneric le_rfl hB
  refine ⟨?_, hpair⟩
  intro ε hε
  exact nongeneric_secondMaxDegree_tendsto_zero_finiteVariance
    acceptanceOffspringD_isNongeneric hvar hε
end
end BGW.LocallyFinite
