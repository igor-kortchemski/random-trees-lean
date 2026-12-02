/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Scalar tail estimates and moment interfaces

Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/ForestBounds.lean`.
-/

@[expose] public section
namespace BGW.Probability
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory BoundedContinuousFunction

/-- For `0 ≤ q ≤ 1`, the non-exceedance error is nonnegative and bounded by the union bound,
including the empty collection `k = 0`. -/
theorem one_sub_pow_bounds {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ 1 - (1 - q) ^ k ∧ 1 - (1 - q) ^ k ≤ (k : ℝ) * q := by
  have hbase0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hbase1 : 1 - q ≤ 1 := sub_le_self _ hq0
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ hbase0 hbase1)
  · simpa [sub_eq_add_neg, add_comm] using one_add_mul_le_pow (a := -q) (by linarith) k

/-- The probability of no occurrence is at most the exponential of minus the expected occurrence
count. -/
theorem one_sub_pow_le_exp {q : ℝ} (hq1 : q ≤ 1) (k : ℕ) :
    (1 - q) ^ k ≤ Real.exp (-((k : ℝ) * q)) := by
  have h := Real.add_one_le_exp (-q)
  have hbase : 1 - q ≤ Real.exp (-q) := by linarith
  calc
    (1 - q) ^ k ≤ (Real.exp (-q)) ^ k := pow_le_pow_left₀ (sub_nonneg.mpr hq1) hbase k
    _ = Real.exp (-((k : ℝ) * q)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Vanishing expected exceedance forces the no-exceedance probability to tend to one. -/
theorem tendsto_one_sub_pow_of_mul_tendsto_zero {q : ℕ → ℝ} {k : ℕ → ℕ}
    (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1)
    (hprod : Tendsto (fun n => (k n : ℝ) * q n) atTop (𝓝 0)) :
    Tendsto (fun n => (1 - q n) ^ k n) atTop (𝓝 1) := by
  have herr : Tendsto (fun n => 1 - (1 - q n) ^ k n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => (one_sub_pow_bounds (hq0 n) (hq1 n)
      (k n)).1) (Eventually.of_forall fun n => (one_sub_pow_bounds (hq0 n) (hq1 n)
      (k n)).2) hprod
  have hlim : Tendsto (fun n => (1 : ℝ) - (1 - (1 - q n) ^ k n)) atTop
      (𝓝 ((1 : ℝ) - 0)) := tendsto_const_nhds.sub herr
  simpa using hlim

/-- Diverging expected exceedance forces the no-exceedance probability to tend to zero. -/
theorem tendsto_one_sub_pow_of_mul_tendsto_atTop {q : ℕ → ℝ} {k : ℕ → ℕ}
    (hq1 : ∀ n, q n ≤ 1)
    (hprod : Tendsto (fun n => (k n : ℝ) * q n) atTop atTop) :
    Tendsto (fun n => (1 - q n) ^ k n) atTop (𝓝 0) := by
  have hexp : Tendsto (fun n => Real.exp (-((k n : ℝ) * q n))) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hprod)
  apply squeeze_zero' (Eventually.of_forall fun n => pow_nonneg (sub_nonneg.mpr (hq1 n)) _)
    (Eventually.of_forall fun n => one_sub_pow_le_exp (hq1 n) (k n)) hexp

private theorem lintegral_rpow_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (r : ℝ) (hr : 0 < r) (g : ℝ → ℝ≥0∞)
    (htail : ∀ t, 0 ≤ t → μ {ω | t < f ω} ≤ g t) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ r) ∂μ ≤
      ENNReal.ofReal r * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (r - 1)) * g t := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hf0 hf.aemeasurable hr]
  apply mul_le_mul_right _ (ENNReal.ofReal r)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  calc
    μ {a | t < f a} * ENNReal.ofReal (t ^ (r - 1)) ≤
        g t * ENNReal.ofReal (t ^ (r - 1)) := mul_le_mul_left (htail t ht.le) _
    _ = ENNReal.ofReal (t ^ (r - 1)) * g t := mul_comm _ _

private theorem shifted_tail_le (p : ℝ) (hp : 1 ≤ p) (g : ℝ → ℝ≥0∞)
    {C : ℝ} (hC : 0 ≤ C) :
    (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * g (t + C)) ≤
      ∫⁻ t in Set.Ioi C, ENNReal.ofReal (t ^ (p - 1)) * g t := by
  let W : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((t - C) ^ (p - 1)) * g t
  have hshift := (measurePreserving_add_right volume C).setLIntegral_comp_emb
    (Homeomorph.addRight C).isClosedEmbedding.measurableEmbedding W (Set.Ioi 0)
  rw [Set.image_add_const_Ioi, zero_add] at hshift
  calc
    (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (p - 1)) * g (t + C)) =
        ∫⁻ t in Set.Ioi C, ENNReal.ofReal ((t - C) ^ (p - 1)) * g t := by
      simpa only [W, add_sub_cancel_right] using hshift
    _ ≤ ∫⁻ t in Set.Ioi C, ENNReal.ofReal (t ^ (p - 1)) * g t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (sub_nonneg.mpr ht.le) (sub_le_self t hC)
          (sub_nonneg.mpr hp))) _

private theorem exists_tail_integral_le (p : ℝ) (hp : 1 ≤ p) (g : ℝ → ℝ≥0∞)
    (hgmeas : AEMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * g t < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ≥0, (∫⁻ t in Set.Ioi (C : ℝ),
      ENNReal.ofReal (t ^ (p - 1)) * g t) ≤ ε := by
  let W : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1)) * g t
  have hW : AEMeasurable W (volume.restrict (Set.Ioi 0)) := by
    apply AEMeasurable.mul _ hgmeas
    exact (Real.continuous_rpow_const (q := p - 1) (sub_nonneg.mpr hp)).measurable.ennreal_ofReal
      |>.aemeasurable
  have hlim : Tendsto (fun n : ℕ => ∫⁻ t in Set.Ioi (n : ℝ), W t
      ∂(volume.restrict (Set.Ioi 0))) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence'
      (μ := volume.restrict (Set.Ioi 0)) W
      (F := fun n : ℕ => (Set.Ioi (n : ℝ)).indicator W) (f := 0)
      (fun n => hW.indicator measurableSet_Ioi)
      (fun n => Eventually.of_forall ((Set.Ioi (n : ℝ)).indicator_le_self W))
      hg.ne ?_
    · simpa using h
    · apply Eventually.of_forall
      intro t
      apply tendsto_atTop_of_eventually_const (i₀ := Nat.ceil t + 1)
      intro n hn
      have hnot : t ∉ Set.Ioi (n : ℝ) := by
        apply not_lt_of_ge
        apply le_of_lt
        exact lt_of_le_of_lt (Nat.le_ceil t) (by exact_mod_cast (Nat.lt_of_lt_of_le
          (Nat.lt_succ_self (Nat.ceil t)) hn))
      exact Set.indicator_of_notMem hnot W
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlim) ε hε
  refine ⟨N, ?_⟩
  have hle := hN N le_rfl
  rw [Measure.restrict_restrict measurableSet_Ioi] at hle
  simpa [W, Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (Nat.cast_nonneg N))] using hle

private theorem posPart_rpow_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (_hf0 : ∀ ω, 0 ≤ f ω)
    {p : ℝ} (hp : 1 ≤ p) (g : ℝ → ℝ≥0∞) {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ t, 0 ≤ t → μ {ω | t < f ω} ≤ g t) :
    (∫⁻ ω, ENNReal.ofReal (max (f ω - C) 0 ^ p) ∂μ) ≤
      ENNReal.ofReal p * ∫⁻ t in Set.Ioi C, ENNReal.ofReal (t ^ (p - 1)) * g t := by
  calc
    (∫⁻ ω, ENNReal.ofReal (max (f ω - C) 0 ^ p) ∂μ) ≤
        ENNReal.ofReal p * ∫⁻ t in Set.Ioi 0,
          ENNReal.ofReal (t ^ (p - 1)) * g (t + C) := by
      refine lintegral_rpow_tail_bound μ _ ?_ (Eventually.of_forall fun ω => le_max_right _ _)
        p (lt_of_lt_of_le zero_lt_one hp) (fun t => g (t + C)) ?_
      · exact ((hf.aemeasurable.sub aemeasurable_const).max
          aemeasurable_const).aestronglyMeasurable
      · intro t ht
        have heq : {ω | t < max (f ω - C) (0 : ℝ)} = {ω | t + C < f ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq, lt_max_iff]
          constructor
          · rintro (h | h)
            · linarith
            · linarith
          · intro h
            exact Or.inl (by linarith)
        change μ {ω | t < max (f ω - C) (0 : ℝ)} ≤ g (t + C)
        rw [heq]
        exact htail (t + C) (add_nonneg ht hC)
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Set.Ioi C, ENNReal.ofReal (t ^ (p - 1)) * g t :=
      mul_le_mul_right (shifted_tail_le p hp g hC) _

private theorem high_eLpNorm_pow_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : AEStronglyMeasurable X μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (g : ℝ → ℝ≥0∞) (C : ℝ≥0)
    (htail : ∀ t, 0 ≤ t → μ {ω | t < ‖X ω‖} ≤ g t) :
    eLpNorm ({ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X) p μ ^ p.toReal ≤
      (2 : ℝ≥0∞) ^ p.toReal * (ENNReal.ofReal p.toReal *
        ∫⁻ t in Set.Ioi (C : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) * g t) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  let F : Ω → ℝ := fun ω => 2 * max (‖X ω‖ - (C : ℝ)) 0
  have hmeas :
      AEStronglyMeasurable ({ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X) μ := by
    apply hX.indicator₀
    exact nullMeasurableSet_le aemeasurable_const hX.nnnorm.aemeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0.ne' hp_top hmeas,
    ← ENNReal.rpow_mul]
  have hcan : (1 / p.toReal) * p.toReal = 1 := by
    rw [one_div, inv_mul_cancel₀ hpR.ne']
  rw [hcan, ENNReal.rpow_one]
  calc
    (∫⁻ x, ‖{ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X x‖ₑ ^ p.toReal
      ∂μ) ≤
        ∫⁻ x, ‖F x‖ₑ ^ p.toReal ∂μ := by
      apply lintegral_mono
      intro x
      apply ENNReal.rpow_le_rpow _ hpR.le
      rw [← ofReal_norm, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      by_cases hx : (2 * C : ℝ≥0) ≤ ‖X x‖₊
      · simp [hx]
        have hxR : 2 * (C : ℝ) ≤ |X x| := by exact_mod_cast hx
        have hC2 : (C : ℝ) ≤ 2 * C := by
          calc
            (C : ℝ) = 1 * C := (one_mul _).symm
            _ ≤ 2 * C := mul_le_mul_of_nonneg_right (by norm_num) C.coe_nonneg
        have hle : (C : ℝ) ≤ |X x| := hC2.trans hxR
        calc
          |X x| ≤ F x := by
            dsimp [F]
            rw [max_eq_left (sub_nonneg.mpr hle), mul_sub, le_sub_iff_add_le]
            simpa [two_mul] using add_le_add_left hxR |X x|
          _ ≤ |F x| := le_abs_self _
      · simp [hx]
    _ = (2 : ℝ≥0∞) ^ p.toReal *
        ∫⁻ x, ENNReal.ofReal (max (‖X x‖ - (C : ℝ)) 0 ^ p.toReal) ∂μ := by
      simp_rw [F]
      have hpoint (x : Ω) :
          ‖2 * max (‖X x‖ - (C : ℝ)) 0‖ₑ ^ p.toReal =
            (2 : ℝ≥0∞) ^ p.toReal *
              ENNReal.ofReal (max (‖X x‖ - (C : ℝ)) 0 ^ p.toReal) := by
        have hm : 0 ≤ max (‖X x‖ - (C : ℝ)) 0 := le_max_right _ _
        rw [Real.enorm_of_nonneg (mul_nonneg (by norm_num) hm), ENNReal.ofReal_mul (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ hpR.le,
          ENNReal.ofReal_rpow_of_nonneg hm hpR.le]
        simp
      simp_rw [hpoint]
      have hm : AEMeasurable (fun x => max (‖X x‖ - (C : ℝ)) (0 : ℝ)) μ :=
        (hX.norm.aemeasurable.sub aemeasurable_const).max aemeasurable_const
      rw [lintegral_const_mul'' _ (hm.pow aemeasurable_const).ennreal_ofReal]
    _ ≤ (2 : ℝ≥0∞) ^ p.toReal * (ENNReal.ofReal p.toReal *
        ∫⁻ t in Set.Ioi (C : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) * g t) := by
      gcongr
      exact posPart_rpow_tail_bound μ (fun ω => ‖X ω‖) hX.norm (fun _ => norm_nonneg _)
        (by
          rw [← ENNReal.toReal_one]
          exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).2 hp) g C.coe_nonneg htail

/-- An integrable layer-cake majorant of the strict tails gives uniform integrability and
integrability of every corresponding real power. -/
theorem uniformIntegrable_of_common_tail
    {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : ι → Ω → ℝ) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (g : ℝ → ℝ≥0∞)
    (hgmeas : AEMeasurable g (volume.restrict (Set.Ioi 0)))
    (htail : ∀ i t, 0 ≤ t → μ {ω | t < ‖X i ω‖} ≤ g t)
    (hg : ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (p.toReal - 1)) * g t < ∞) :
    UniformIntegrable X p μ ∧ ∀ i, Integrable (fun ω => ‖X i ω‖ ^ p.toReal) μ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  constructor
  · apply uniformIntegrable_of hp hp_top hX
    intro ε hε
    have htailzero : Tendsto (fun n : ℕ => ∫⁻ t in Set.Ioi (n : ℝ),
        ENNReal.ofReal (t ^ (p.toReal - 1)) * g t) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro δ hδ
      obtain ⟨C, hC⟩ := exists_tail_integral_le p.toReal (by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).2 hp) g hgmeas hg hδ
      let N := Nat.ceil (C : ℝ)
      refine ⟨N, fun n hn => ?_⟩
      have hCn : (C : ℝ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      exact (lintegral_mono_set (Set.Ioi_subset_Ioi hCn)).trans hC
    have hmul1 : Tendsto (fun n : ℕ => ENNReal.ofReal p.toReal *
        ∫⁻ t in Set.Ioi (n : ℝ), ENNReal.ofReal (t ^ (p.toReal - 1)) * g t) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal p.toReal) htailzero
        (Or.inr ENNReal.ofReal_ne_top)
    have hhighzero : Tendsto (fun n : ℕ => (2 : ℝ≥0∞) ^ p.toReal *
        (ENNReal.ofReal p.toReal * ∫⁻ t in Set.Ioi (n : ℝ),
          ENNReal.ofReal (t ^ (p.toReal - 1)) * g t)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hmul1
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg hpR.le (by norm_num)))
    rw [ENNReal.tendsto_atTop_zero] at hhighzero
    obtain ⟨N, hN⟩ := hhighzero (ε ^ p.toReal)
      (ENNReal.rpow_pos_of_nonneg hε hpR.le)
    refine ⟨2 * N, fun i => (ENNReal.rpow_le_rpow_iff hpR).mp ?_⟩
    exact (high_eLpNorm_pow_le μ (X i) (hX i) hp hp_top g N (htail i)).trans (hN N le_rfl)
  · intro i
    have hmeas : AEStronglyMeasurable (fun ω => ‖X i ω‖ ^ p.toReal) μ := by
      exact hX i |>.norm.aemeasurable.pow aemeasurable_const |>.aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => Real.rpow_nonneg
      (norm_nonneg _) _)]
    apply lt_of_le_of_lt (lintegral_rpow_tail_bound μ _ (hX i).norm
      (Eventually.of_forall fun ω => norm_nonneg _) p.toReal hpR g (htail i))
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg

private noncomputable def truncatedPower (k : ℕ) {c : ℝ} (hc : 0 ≤ c) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (|x| ^ k) c)
    (continuous_abs.pow k |>.min continuous_const) c fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (pow_nonneg (abs_nonneg _) _) hc)]
      exact min_le_right _ _

private theorem weak_integral_truncatedPower {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω)
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hlaw : Tendsto (fun n => (μ n).map (X n)) atTop (𝓝 (ν.map Y)))
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n => ∫ ω, truncatedPower k hc (X n ω) ∂(μ n : Measure Ω)) atTop
      (𝓝 (∫ ω, truncatedPower k hc (Y ω) ∂(ν : Measure Ω))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hlaw
    (truncatedPower k hc)
  have hmap (n : ℕ) : ∫ x, truncatedPower k hc x ∂((μ n).map (X n) : Measure ℝ) =
      ∫ ω, truncatedPower k hc (X n ω) ∂(μ n : Measure Ω) :=
    integral_map (hX n).aemeasurable
      (truncatedPower k hc).continuous.measurable.aestronglyMeasurable
  have hmapY : ∫ x, truncatedPower k hc x ∂(ν.map Y : Measure ℝ) =
      ∫ ω, truncatedPower k hc (Y ω) ∂(ν : Measure Ω) :=
    integral_map hY.aemeasurable (truncatedPower k hc).continuous.measurable.aestronglyMeasurable
  simp_rw [hmap, hmapY] at h
  exact h

private theorem high_integral_norm_pow_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : AEStronglyMeasurable X μ) {k : ℕ} (hk : 0 < k)
    (g : ℝ → ℝ≥0∞) (C : ℝ≥0)
    (hg : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t < ∞)
    (htail : ∀ t, 0 ≤ t → μ {ω | t < ‖X ω‖} ≤ g t) :
    ∫ ω, ‖{ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X ω‖ ^ k ∂μ ≤
      ((2 : ℝ≥0∞) ^ (k : ℝ) * (ENNReal.ofReal (k : ℝ) *
        ∫⁻ t in Set.Ioi (C : ℝ), ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t)).toReal := by
  have hmeas :
      AEStronglyMeasurable ({ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X) μ := by
    apply hX.indicator₀
    exact nullMeasurableSet_le aemeasurable_const hX.nnnorm.aemeasurable
  have hp : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast hk
  have hp_top : (k : ℝ≥0∞) ≠ ∞ := by simp
  have hbound := high_eLpNorm_pow_le μ X hX hp hp_top g C htail
  simp only [ENNReal.toReal_natCast] at hbound
  have htailfin : (∫⁻ t in Set.Ioi (C : ℝ),
      ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t) ≠ ∞ :=
    ne_top_of_le_ne_top hg.ne (lintegral_mono_set (Set.Ioi_subset_Ioi C.coe_nonneg))
  have hRfinite : ((2 : ℝ≥0∞) ^ (k : ℝ) * (ENNReal.ofReal (k : ℝ) *
      ∫⁻ t in Set.Ioi (C : ℝ), ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t)) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg k) (by norm_num))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htailfin)
  have hnorm : eLpNorm ({ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X)
      (k : ℝ≥0∞) μ ^ (k : ℝ) =
      ∫⁻ x, ‖{ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X x‖ₑ ^ (k : ℝ)
        ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (k : ℝ≥0∞))
      (by exact_mod_cast (Nat.ne_of_gt hk)) hp_top hmeas]
    simp only [ENNReal.toReal_natCast]
    rw [← ENNReal.rpow_mul]
    have hcan : (1 / (k : ℝ)) * (k : ℝ) = 1 := by field_simp
    rw [hcan, ENNReal.rpow_one]
  have hbound' : (∫⁻ x, ‖{ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X x‖ₑ ^
      (k : ℝ) ∂μ) ≤ (2 : ℝ≥0∞) ^ (k : ℝ) * (ENNReal.ofReal (k : ℝ) *
        ∫⁻ t in Set.Ioi (C : ℝ), ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t) :=
    hnorm ▸ hbound
  have hLfinite : (∫⁻ x, ‖{ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X x‖ₑ ^
      (k : ℝ) ∂μ) ≠ ∞ := ne_top_of_le_ne_top hRfinite hbound'
  have hint :
      Integrable
        (fun ω => ‖{ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X ω‖ ^ k) μ := by
    have hm : AEStronglyMeasurable (fun ω =>
        ‖{ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X ω‖ ^ k) μ := by
      exact hmeas.norm.pow k
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _)]
    apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr hLfinite)
    apply le_of_eq
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ← Real.rpow_natCast,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg k)]
  have hlin : (∫⁻ x, ‖{ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X x‖ₑ ^
      (k : ℝ) ∂μ) = ENNReal.ofReal
        (∫ ω, ‖{ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X ω‖ ^ k ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _)]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ← Real.rpow_natCast,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg k)]
  have hreal := (ENNReal.toReal_le_toReal hLfinite hRfinite).2 hbound'
  have hnonneg :
      0 ≤ ∫ ω, ‖{ω | (2 * C : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X ω‖ ^ k ∂μ :=
    integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  rwa [hlin, ENNReal.toReal_ofReal hnonneg] at hreal


private theorem integrable_truncatedPower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω => truncatedPower k hc (X ω)) μ := by
  apply Integrable.of_bound
    ((truncatedPower k hc).continuous.measurable.comp hX).aestronglyMeasurable c
    (Eventually.of_forall fun ω => ?_)
  change |min (|X ω| ^ k) c| ≤ c
  rw [abs_of_nonneg (le_min (pow_nonneg (abs_nonneg _) _) hc)]
  exact min_le_right _ _

private theorem integrable_norm_pow_of_common_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    {k : ℕ} (hk : 0 < k) (g : ℝ → ℝ≥0∞)
    (hgmeas : AEMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t < ∞)
    (htail : ∀ t, 0 ≤ t → μ {ω | t < ‖X ω‖} ≤ g t) :
    Integrable (fun ω => |X ω| ^ k) μ := by
  have hp : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast hk
  have hp_top : (k : ℝ≥0∞) ≠ ∞ := by simp
  have h := (uniformIntegrable_of_common_tail (fun _ : Fin 1 => X) (k : ℝ≥0∞) hp hp_top
    (fun _ => hX) g hgmeas (fun _ => htail) hg).2 0
  simpa [Real.norm_eq_abs, Real.rpow_natCast] using h

private theorem truncation_error_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {k : ℕ} (hk : 0 < k) (g : ℝ → ℝ≥0∞)
    (hgmeas : AEMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t < ∞)
    (C : ℝ≥0) (htail : ∀ t, 0 ≤ t → μ {ω | t < ‖X ω‖} ≤ g t) :
    0 ≤ ∫ ω, |X ω| ^ k -
      truncatedPower k (pow_nonneg (show 0 ≤ (2 * C : ℝ) by positivity) k)
        (X ω) ∂μ ∧
      (∫ ω, |X ω| ^ k - truncatedPower k (pow_nonneg
        (show 0 ≤ (2 * C : ℝ) by positivity) k) (X ω) ∂μ) ≤
      ((2 : ℝ≥0∞) ^ (k : ℝ) * (ENNReal.ofReal (k : ℝ) *
        ∫⁻ t in Set.Ioi (C : ℝ), ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t)).toReal := by
  let D : ℝ≥0 := 2 * C
  have hD : 0 ≤ (D : ℝ) := D.coe_nonneg
  let R : Ω → ℝ := fun ω => |X ω| ^ k - truncatedPower k (pow_nonneg hD k) (X ω)
  let H : Ω → ℝ := fun ω => ‖{ω | (D : ℝ≥0) ≤ ‖X ω‖₊ }.indicator X ω‖ ^ k
  have hfull : Integrable (fun ω => |X ω| ^ k) μ :=
    integrable_norm_pow_of_common_tail hX.aestronglyMeasurable hk g hgmeas hg htail
  have htr : Integrable (fun ω => truncatedPower k (pow_nonneg hD k) (X ω)) μ :=
    integrable_truncatedPower hX k (pow_nonneg hD k)
  have hR : Integrable R μ := hfull.sub htr
  have hset : MeasurableSet {ω | (D : ℝ≥0) ≤ ‖X ω‖₊ } :=
    measurableSet_le measurable_const hX.nnnorm
  have hH : Integrable H μ := by
    have hi := hfull.indicator hset
    refine hi.congr (Eventually.of_forall fun ω => ?_)
    by_cases hω : (D : ℝ≥0) ≤ ‖X ω‖₊
    · dsimp [H]
      rw [Set.indicator_apply, Set.indicator_apply]
      simp [hω]
    · dsimp [H]
      rw [Set.indicator_apply, Set.indicator_apply]
      simp [hω, Nat.ne_of_gt hk]
  have hpoint (ω : Ω) : 0 ≤ R ω ∧ R ω ≤ H ω := by
    have hnonneg : 0 ≤ R ω := by
      dsimp [R, truncatedPower]
      exact sub_nonneg.mpr (min_le_left _ _)
    refine ⟨hnonneg, ?_⟩
    by_cases hω : (D : ℝ≥0) ≤ ‖X ω‖₊
    · have hωR : (D : ℝ) ≤ |X ω| := by exact_mod_cast hω
      have hpow : (D : ℝ) ^ k ≤ |X ω| ^ k := pow_le_pow_left₀ hD hωR k
      dsimp [H, R, truncatedPower]
      rw [Set.indicator_apply]
      simp [hω, min_eq_right hpow]
    · have hωR : |X ω| < (D : ℝ) := by exact_mod_cast (lt_of_not_ge hω)
      have hpow : |X ω| ^ k ≤ (D : ℝ) ^ k :=
        pow_le_pow_left₀ (abs_nonneg _) hωR.le k
      dsimp [H, R, truncatedPower]
      rw [Set.indicator_apply]
      simp [hω, min_eq_left hpow]
  have hbound : (∫ ω, R ω ∂μ) ≤ ∫ ω, H ω ∂μ :=
    integral_mono hR hH fun ω => (hpoint ω).2
  have hhigh := high_integral_norm_pow_le μ X hX.aestronglyMeasurable hk g C hg htail
  have hnonneg : 0 ≤ ∫ ω, R ω ∂μ := integral_nonneg fun ω => (hpoint ω).1
  change 0 ≤ ∫ ω, R ω ∂μ ∧ (∫ ω, R ω ∂μ) ≤ _
  refine ⟨hnonneg, hbound.trans ?_⟩
  exact hhigh


private theorem weak_limit_truncation_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω)
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hlaw : Tendsto (fun n => (μ n).map (X n)) atTop (𝓝 (ν.map Y)))
    {k : ℕ} {C : ℝ≥0} {E : ℝ}
    (hInt : ∀ n, Integrable (fun ω => |X n ω| ^ k) (μ n : Measure Ω))
    (hbound : ∀ n, 0 ≤ ∫ ω, |X n ω| ^ k - truncatedPower k
        (pow_nonneg (show 0 ≤ (2 * C : ℝ) by positivity) k) (X n ω) ∂(μ n : Measure Ω) ∧
      (∫ ω, |X n ω| ^ k - truncatedPower k (pow_nonneg
        (show 0 ≤ (2 * C : ℝ) by positivity) k) (X n ω) ∂(μ n : Measure Ω)) ≤ E) :
    Integrable (fun ω => |Y ω| ^ k) (ν : Measure Ω) ∧
      0 ≤ ∫ ω, |Y ω| ^ k - truncatedPower k (pow_nonneg
        (show 0 ≤ (2 * C : ℝ) by positivity) k) (Y ω) ∂(ν : Measure Ω) ∧
      (∫ ω, |Y ω| ^ k - truncatedPower k (pow_nonneg
        (show 0 ≤ (2 * C : ℝ) by positivity) k) (Y ω) ∂(ν : Measure Ω)) ≤ E := by
  let D : ℝ≥0 := 2 * C
  have hD : 0 ≤ (D : ℝ) := D.coe_nonneg
  let f : ℕ → (Ω → ℝ) → Ω → ℝ := fun n Z ω =>
    min (|Z ω| ^ k) (((D : ℝ) + n) ^ k) -
    min (|Z ω| ^ k) ((D : ℝ) ^ k)
  let F : Ω → ℝ := fun ω => |Y ω| ^ k - min (|Y ω| ^ k) ((D : ℝ) ^ k)
  have hCn (n : ℕ) : 0 ≤ (((D : ℝ) + n) ^ k) :=
    pow_nonneg (add_nonneg hD (Nat.cast_nonneg n)) k
  have hfY (n : ℕ) : Integrable (f n Y) (ν : Measure Ω) := by
    exact (integrable_truncatedPower hY k (hCn n)).sub
      (integrable_truncatedPower hY k (pow_nonneg hD k))
  have hfn_nonneg (n : ℕ) (Z : Ω → ℝ) (ω : Ω) : 0 ≤ f n Z ω := by
    dsimp [f, truncatedPower]
    apply sub_nonneg.mpr
    apply min_le_min (le_refl _)
    apply pow_le_pow_left₀ hD
    exact le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hfn_le (n : ℕ) (Z : Ω → ℝ) (ω : Ω) :
      f n Z ω ≤ |Z ω| ^ k - min (|Z ω| ^ k) ((D : ℝ) ^ k) := by
    dsimp [f, F]
    exact sub_le_sub_right (min_le_left _ _) _
  have hf_tendsto (ω : Ω) : Tendsto (fun n => f n Y ω) atTop (𝓝 (F ω)) := by
    apply tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |Y ω|)
    intro n hn
    have hc : (Nat.ceil |Y ω| : ℝ) ≤ n := by exact_mod_cast hn
    have hym : |Y ω| ≤ (D : ℝ) + n :=
      (Nat.le_ceil _).trans (hc.trans (le_add_of_nonneg_left hD))
    have hp : |Y ω| ^ k ≤ ((D : ℝ) + n) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) hym k
    dsimp [f, F]
    rw [min_eq_left hp]
  have hmono (Z : Ω → ℝ) (ω : Ω) : Monotone (fun n => f n Z ω) := by
    intro m n hmn
    dsimp [f]
    apply sub_le_sub_right
    apply min_le_min (le_refl _)
    apply pow_le_pow_left₀ (add_nonneg hD (Nat.cast_nonneg _))
    exact add_le_add (le_refl (D : ℝ)) (show (m : ℝ) ≤ n by exact_mod_cast hmn)
  have hweak (n : ℕ) : Tendsto (fun m => ∫ ω, f n (X m) ω ∂(μ m : Measure Ω)) atTop
      (𝓝 (∫ ω, f n Y ω ∂(ν : Measure Ω))) := by
    have hu := weak_integral_truncatedPower μ ν X Y hX hY hlaw k (hCn n)
    have hl := weak_integral_truncatedPower μ ν X Y hX hY hlaw k (pow_nonneg hD k)
    have hlim := hu.sub hl
    have heqY : (∫ ω, f n Y ω ∂(ν : Measure Ω)) =
        (∫ ω, truncatedPower k (hCn n) (Y ω) ∂(ν : Measure Ω)) -
          ∫ ω, truncatedPower k (pow_nonneg hD k) (Y ω) ∂(ν : Measure Ω) := by
      simpa only [f, truncatedPower,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup] using integral_sub
        (integrable_truncatedPower hY k (hCn n))
        (integrable_truncatedPower hY k (pow_nonneg hD k))
    rw [heqY]
    apply hlim.congr'
    apply Eventually.of_forall
    intro m
    simpa only [f, truncatedPower,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup] using (integral_sub
      (integrable_truncatedPower (hX m) k (hCn n))
      (integrable_truncatedPower (hX m) k (pow_nonneg hD k))).symm
  have hfnX (n m : ℕ) : Integrable (fun ω => f n (X m) ω) (μ m : Measure Ω) := by
    exact (integrable_truncatedPower (hX m) k (hCn n)).sub
      (integrable_truncatedPower (hX m) k (pow_nonneg hD k))
  have happrox_nonneg (n m : ℕ) : 0 ≤ ∫ ω, f n (X m) ω ∂(μ m : Measure Ω) :=
    integral_nonneg fun ω => hfn_nonneg n (X m) ω
  have happrox (n m : ℕ) : (∫ ω, f n (X m) ω ∂(μ m : Measure Ω)) ≤ E := by
    have hle : (∫ ω, f n (X m) ω ∂(μ m : Measure Ω)) ≤
        ∫ ω, |X m ω| ^ k - min (|X m ω| ^ k) ((D : ℝ) ^ k) ∂(μ m : Measure Ω) := by
      apply integral_mono (hfnX n m) ((hInt m).sub
        (integrable_truncatedPower (hX m) k (pow_nonneg hD k)))
      exact fun ω => hfn_le n (X m) ω
    exact hle.trans (hbound m).2
  have hY_nonneg (n : ℕ) : 0 ≤ ∫ ω, f n Y ω ∂(ν : Measure Ω) :=
    ge_of_tendsto' (hweak n) (happrox_nonneg n)
  have hY_bound (n : ℕ) : (∫ ω, f n Y ω ∂(ν : Measure Ω)) ≤ E :=
    le_of_tendsto' (hweak n) (happrox n)
  have hlin_bound (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (f n Y ω) ∂(ν : Measure Ω)) ≤
      ENNReal.ofReal E := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hfY n)
      (Eventually.of_forall (hfn_nonneg n Y))]
    exact ENNReal.ofReal_le_ofReal (hY_bound n)
  have hlin_tendsto : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (f n Y ω) ∂(ν : Measure Ω))
      atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (F ω) ∂(ν : Measure Ω))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact (hfY n).aemeasurable.ennreal_ofReal
    · exact Eventually.of_forall fun ω m n hmn => ENNReal.ofReal_le_ofReal (hmono Y ω hmn)
    · exact Eventually.of_forall fun ω => (ENNReal.continuous_ofReal.tendsto _).comp
        (hf_tendsto ω)
  have hlinF : (∫⁻ ω, ENNReal.ofReal (F ω) ∂(ν : Measure Ω)) ≤ ENNReal.ofReal E :=
    le_of_tendsto hlin_tendsto (Eventually.of_forall hlin_bound)
  have hF_nonneg (ω : Ω) : 0 ≤ F ω := sub_nonneg.mpr (min_le_left _ _)
  have hF_int : Integrable F (ν : Measure Ω) := by
    have hm : AEStronglyMeasurable (fun ω => |Y ω| ^ k) (ν : Measure Ω) := by
      simpa [Real.norm_eq_abs] using (hY.norm.pow_const k).aestronglyMeasurable
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hm.sub (integrable_truncatedPower hY k (pow_nonneg hD k)).aestronglyMeasurable)
      (Eventually.of_forall hF_nonneg)).mp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlinF
  have hfull : Integrable (fun ω => |Y ω| ^ k) (ν : Measure Ω) := by
    have hadd := hF_int.add (integrable_truncatedPower hY k (pow_nonneg hD k))
    apply hadd.congr
    apply Eventually.of_forall
    intro ω
    dsimp [F, truncatedPower]
    ring
  have hF_integral_nonneg : 0 ≤ ∫ ω, F ω ∂(ν : Measure Ω) :=
    integral_nonneg hF_nonneg
  have hF_integral_le : (∫ ω, F ω ∂(ν : Measure Ω)) ≤ E := by
    have ho := hlinF
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int
      (Eventually.of_forall hF_nonneg)] at ho
    exact (ENNReal.ofReal_le_ofReal_iff ((hbound 0).1.trans (hbound 0).2)).mp ho
  simpa [F, truncatedPower] using ⟨hfull, hF_integral_nonneg, hF_integral_le⟩


/-- Weak convergence and a common integrable strict-tail majorant give every positive integer
absolute moment, with all approximant moments and the limit moment explicitly integrable. -/
theorem tendsto_integral_abs_pow_of_common_tail
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω)
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hlaw : Tendsto (fun n => (μ n).map (X n)) atTop (𝓝 (ν.map Y)))
    (k : ℕ) (hk : 0 < k)
    (g : ℝ → ℝ≥0∞)
    (hgmeas : AEMeasurable g (volume.restrict (Set.Ioi 0)))
    (htail : ∀ n t, 0 ≤ t →
      (μ n : Measure Ω) {ω | t < |X n ω|} ≤ g t)
    (hg : ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t < ∞) :
    (∀ n, Integrable (fun ω => |X n ω| ^ k) (μ n : Measure Ω)) ∧
      Integrable (fun ω => |Y ω| ^ k) (ν : Measure Ω) ∧
      Tendsto (fun n => ∫ ω, |X n ω| ^ k ∂(μ n : Measure Ω)) atTop
        (𝓝 (∫ ω, |Y ω| ^ k ∂(ν : Measure Ω))) := by
  let E : ℝ≥0 → ℝ≥0∞ := fun C => (2 : ℝ≥0∞) ^ (k : ℝ) *
    (ENNReal.ofReal (k : ℝ) * ∫⁻ t in Set.Ioi (C : ℝ),
      ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t)
  have hIntX (n : ℕ) : Integrable (fun ω => |X n ω| ^ k) (μ n : Measure Ω) :=
    integrable_norm_pow_of_common_tail (hX n).aestronglyMeasurable hk g hgmeas hg
      (by simpa [Real.norm_eq_abs] using htail n)
  have hError (C : ℝ≥0) (n : ℕ) :
      0 ≤ ∫ ω, |X n ω| ^ k - truncatedPower k (pow_nonneg
        (show 0 ≤ (2 * C : ℝ) by positivity) k) (X n ω) ∂(μ n : Measure Ω) ∧
      (∫ ω, |X n ω| ^ k - truncatedPower k (pow_nonneg
        (show 0 ≤ (2 * C : ℝ) by positivity) k) (X n ω) ∂(μ n : Measure Ω)) ≤
      (E C).toReal := by
    exact truncation_error_bound (hX n) hk g hgmeas hg C
      (by simpa [Real.norm_eq_abs] using htail n)
  have hLimit (C : ℝ≥0) := weak_limit_truncation_error μ ν X Y hX hY hlaw
    (C := C) (E := (E C).toReal) hIntX (hError C)
  have htailzero : Tendsto (fun n : ℕ => ∫⁻ t in Set.Ioi (n : ℝ),
      ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    have hp1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨C, hC⟩ := exists_tail_integral_le (k : ℝ) hp1 g hgmeas hg hδ
    let N := Nat.ceil (C : ℝ)
    refine ⟨N, fun n hn => ?_⟩
    have hCn : (C : ℝ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    exact (lintegral_mono_set (Set.Ioi_subset_Ioi hCn)).trans hC
  have hmul1 : Tendsto (fun n : ℕ => ENNReal.ofReal (k : ℝ) *
      ∫⁻ t in Set.Ioi (n : ℝ), ENNReal.ofReal (t ^ ((k : ℝ) - 1)) * g t) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (k : ℝ)) htailzero
      (Or.inr ENNReal.ofReal_ne_top)
  have hEzero : Tendsto (fun n : ℕ => E n) atTop (𝓝 0) := by
    simpa [E] using ENNReal.Tendsto.const_mul hmul1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg k) (by norm_num)))
  have hIntY : Integrable (fun ω => |Y ω| ^ k) (ν : Measure Ω) := (hLimit 0).1
  refine ⟨hIntX, hIntY, ?_⟩
  let a : ℕ → ℝ := fun n => ∫ ω, |X n ω| ^ k ∂(μ n : Measure Ω)
  let a0 : ℝ := ∫ ω, |Y ω| ^ k ∂(ν : Measure Ω)
  change Tendsto a atTop (𝓝 a0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hEzero)
    (ENNReal.ofReal (ε / 3)) (ENNReal.ofReal_pos.mpr (by linarith))
  let b : ℕ → ℝ := fun n => ∫ ω, truncatedPower k (pow_nonneg
    (show 0 ≤ (2 * (N : ℝ≥0) : ℝ) by positivity) k) (X n ω) ∂(μ n : Measure Ω)
  let b0 : ℝ := ∫ ω, truncatedPower k (pow_nonneg
    (show 0 ≤ (2 * (N : ℝ≥0) : ℝ) by positivity) k) (Y ω) ∂(ν : Measure Ω)
  have hb : Tendsto b atTop (𝓝 b0) :=
    weak_integral_truncatedPower μ ν X Y hX hY hlaw k (pow_nonneg
      (show 0 ≤ (2 * (N : ℝ≥0) : ℝ) by positivity) k)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hb) (ε / 3) (by linarith)
  refine ⟨M, fun n hn => ?_⟩
  have hEtop : E N ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN N le_rfl)
  have hEreal : (E N).toReal ≤ ε / 3 := by
    have h := (ENNReal.toReal_le_toReal hEtop ENNReal.ofReal_ne_top).2 (hN N le_rfl)
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  have hx0 := (hError N n).1
  have hx := (hError N n).2
  have hy0 := (hLimit N).2.1
  have hy := (hLimit N).2.2
  have htrX : Integrable (fun ω => truncatedPower k (pow_nonneg
      (show 0 ≤ (2 * (N : ℝ≥0) : ℝ) by positivity) k) (X n ω)) (μ n : Measure Ω) :=
    integrable_truncatedPower (hX n) k (pow_nonneg
      (show 0 ≤ (2 * (N : ℝ≥0) : ℝ) by positivity) k)
  have htrY : Integrable (fun ω => truncatedPower k (pow_nonneg
      (show 0 ≤ (2 * (N : ℝ≥0) : ℝ) by positivity) k) (Y ω)) (ν : Measure Ω) :=
    integrable_truncatedPower hY k (pow_nonneg
      (show 0 ≤ (2 * (N : ℝ≥0) : ℝ) by positivity) k)
  have hsubX : a n - b n = ∫ ω, |X n ω| ^ k - truncatedPower k (pow_nonneg
      (show 0 ≤ (2 * (N : ℝ≥0) : ℝ) by positivity) k) (X n ω) ∂(μ n : Measure Ω) := by
    dsimp [a, b]
    exact (integral_sub (hIntX n) htrX).symm
  have hsubY : a0 - b0 = ∫ ω, |Y ω| ^ k - truncatedPower k (pow_nonneg
      (show 0 ≤ (2 * (N : ℝ≥0) : ℝ) by positivity) k) (Y ω) ∂(ν : Measure Ω) := by
    dsimp [a0, b0]
    exact (integral_sub hIntY htrY).symm
  have hx0' : 0 ≤ a n - b n := hsubX.symm ▸ hx0
  have hx' : a n - b n ≤ (E N).toReal := hsubX.symm ▸ hx
  have hy0' : 0 ≤ a0 - b0 := hsubY.symm ▸ hy0
  have hy' : a0 - b0 ≤ (E N).toReal := hsubY.symm ▸ hy
  have hdist := hM n hn
  rw [Real.dist_eq] at hdist ⊢
  have hxabs : |a n - b n| ≤ ε / 3 := by
    rw [abs_of_nonneg hx0']
    exact hx'.trans hEreal
  have hyabs : |a0 - b0| ≤ ε / 3 := by
    rw [abs_of_nonneg hy0']
    exact hy'.trans hEreal
  have htri : |a n - a0| ≤ |a n - b n| + |b n - b0| + |a0 - b0| := by
    have heq : a n - a0 = (a n - b n) + (b n - b0) + (b0 - a0) := by ring
    rw [heq]
    calc
      |(a n - b n) + (b n - b0) + (b0 - a0)| ≤
          |(a n - b n) + (b n - b0)| + |b0 - a0| := abs_add_le _ _
      _ ≤ |a n - b n| + |b n - b0| + |a0 - b0| := by
        rw [abs_sub_comm b0 a0]
        gcongr
        exact abs_add_le _ _
  linarith


end BGW.Probability
