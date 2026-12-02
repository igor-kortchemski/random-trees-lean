/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExhaustionBasic
public import BGW.StableTrees.SupremumLadderTransformExact
public import BGW.StableTrees.ExhaustionLadderAux
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Driftless ascending ladder heights and exhaustion

The ladder-height Laplace transform rules out continuous Stieltjes mass when the stable
index is strictly less than two. Clock plateau geometry controls inverse-clock gaps.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
open BGW.Skorokhod BGW.StableTrees

namespace BGW.StableTrees.Exhaustion

/-- The smooth truncation has derivative one at zero and is bounded by 1/λ. -/
private noncomputable def loss (lam x : ℝ) : ℝ := (1 - Real.exp (-lam * x)) / lam

private lemma loss_nonneg {lam x : ℝ} (hl : 0 ≤ lam) (hx : 0 ≤ x) : 0 ≤ loss lam x := by
  apply div_nonneg _ hl
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    hl) hx))

private lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have := Real.add_one_le_exp (-x)
  linarith

/-- Evenly spaced deterministic partitions, with n+1 nonempty cells. -/
private noncomputable def grid (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := T * i / (n + 1)

private noncomputable def mesh (g : ℝ≥0 → ℝ) (T : ℝ≥0) (lam : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (n + 1),
    ENNReal.ofReal (loss lam (g (grid T n (i + 1)) - g (grid T n i)))

private noncomputable def meshResidue (g : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ≥0∞ :=
  ⨅ m : ℕ, liminf (fun n => mesh g T (m + 1) n) atTop

/- The mesh estimate detects continuous Stieltjes mass without a measurable jump sum. -/

private lemma grid_mono (T : ℝ≥0) (n : ℕ) : Monotone (grid T n) := by
  intro i j hij
  unfold grid
  gcongr

private lemma grid_succ (T : ℝ≥0) (n i : ℕ) :
    grid T n (i + 1) = grid T n i + T / (n + 1) := by
  simp only [grid, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_div]

private lemma grid_last (T : ℝ≥0) (n : ℕ) : grid T n (n + 1) = T := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_right₀ T (by positivity)

private lemma loss_ge {lam x : ℝ} (hl : 0 < lam) :
    Real.exp (-lam * x) * x ≤ loss lam x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (lam * x))
    (Real.exp_pos (-(lam * x))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  unfold loss
  apply (le_div_iff₀ hl).mpr
  rw [neg_mul]
  nlinarith

private noncomputable def window (F : StieltjesFunction ℝ≥0) (T : ℝ≥0) (n : ℕ) (lam : ℝ)
    (s : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal
  (Real.exp (-lam * (F (s + T / (n + 1)) - F (s - T / (n + 1)))))

private lemma measurable_window (F : StieltjesFunction ℝ≥0) (T : ℝ≥0) (n : ℕ) (lam : ℝ) :
    Measurable (window F T n lam) := by
  unfold window
  have hu : Measurable (fun s : ℝ≥0 => s + T / (n + 1)) := by fun_prop
  have hd : Measurable (fun s : ℝ≥0 => s - T / (n + 1)) := by fun_prop
  exact (measurable_const.mul ((F.mono.measurable.comp hu).sub
    (F.mono.measurable.comp hd))).exp.ennreal_ofReal

private lemma window_le_cell (F : StieltjesFunction ℝ≥0) (T : ℝ≥0) (n i : ℕ)
    {lam : ℝ} (hl : 0 ≤ lam) {s : ℝ≥0}
    (hs : s ∈ Ioc (grid T n i) (grid T n (i + 1))) :
    window F T n lam s ≤ ENNReal.ofReal
      (Real.exp (-lam * (F (grid T n (i + 1)) - F (grid T n i)))) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hleft : s - T / (n + 1) ≤ grid T n i := by
    apply tsub_le_iff_right.mpr
    simpa only [← grid_succ] using hs.2
  have hright : grid T n (i + 1) ≤ s + T / (n + 1) := by
    rw [grid_succ]
    gcongr
    exact hs.1.le
  have h1 := F.mono hleft
  have h2 := F.mono hright
  nlinarith

private lemma integral_window_cell_le (F : StieltjesFunction ℝ≥0) (T : ℝ≥0) (n i : ℕ)
    {lam : ℝ} (hl : 0 < lam) :
    (∫⁻ s in Ioc (grid T n i) (grid T n (i + 1)), window F T n lam s ∂F.measure) ≤
      ENNReal.ofReal (loss lam (F (grid T n (i + 1)) - F (grid T n i))) := by
  calc
    _ ≤ ∫⁻ _ in Ioc (grid T n i) (grid T n (i + 1)),
        ENNReal.ofReal (Real.exp (-lam * (F (grid T n (i + 1)) - F (grid T n i))))
        ∂F.measure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact window_le_cell F T n i hl.le hs
    _ = ENNReal.ofReal (Real.exp (-lam * (F (grid T n (i + 1)) - F (grid T n i))) *
        (F (grid T n (i + 1)) - F (grid T n i))) := by
      rw [lintegral_const, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (loss_ge hl)

/-- A fully deterministic finite-mesh lower detector for continuous Stieltjes mass. -/
private theorem integral_window_le_mesh (F : StieltjesFunction ℝ≥0) (T : ℝ≥0) (n : ℕ)
    {lam : ℝ} (hl : 0 < lam) :
    (∫⁻ s in Ioc 0 T, window F T n lam s ∂F.measure) ≤ mesh F T lam n := by
  have hcover : Ioc 0 T ⊆ ⋃ i ∈ Finset.range (n + 1),
      Ioc (grid T n i) (grid T n (i + 1)) := by
    have hh := Ioc_subset_biUnion_Ioc (n + 1) (grid T n)
    rw [grid_last] at hh
    simpa only [grid, Nat.cast_zero, mul_zero, zero_div] using hh
  have hd : Set.PairwiseDisjoint (↑(Finset.range (n + 1)))
      (fun i => Ioc (grid T n i) (grid T n (i + 1))) := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ioc_disjoint_Ioc_of_le ((grid_mono T n) (Nat.succ_le_of_lt h))
    · exact (Ioc_disjoint_Ioc_of_le ((grid_mono T n) (Nat.succ_le_of_lt h))).symm
  calc
    _ ≤ ∫⁻ s in ⋃ i ∈ Finset.range (n + 1), Ioc (grid T n i) (grid T n (i + 1)),
        window F T n lam s ∂F.measure := lintegral_mono_set hcover
    _ = ∑ i ∈ Finset.range (n + 1),
        ∫⁻ s in Ioc (grid T n i) (grid T n (i + 1)), window F T n lam s ∂F.measure :=
      lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ioc) _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => integral_window_cell_le F T n i hl)

private lemma continuousAt_of_nonatom (F : StieltjesFunction ℝ≥0) {s : ℝ≥0}
    (hs : F.measure {s} = 0) : ContinuousAt F s := by
  rw [F.mono.continuousAt_iff_leftLim_eq_rightLim, F.rightLim_eq]
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hs
  apply le_antisymm (F.mono.leftLim_le le_rfl)
  linarith

private lemma window_tendsto_one (F : StieltjesFunction ℝ≥0) (T : ℝ≥0) (lam : ℝ) {s : ℝ≥0}
    (hs : ContinuousAt F s) : Tendsto (fun n => window F T n lam s) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => T / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul T
  have hu : Tendsto (fun n : ℕ => s + T / ((n : ℝ≥0) + 1)) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.add hd
  have hl : Tendsto (fun n : ℕ => s - T / ((n : ℝ≥0) + 1)) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.sub hd
  have he := ENNReal.tendsto_ofReal
    (Real.continuous_exp.continuousAt.tendsto.comp
      (((hs.tendsto.comp hu).sub (hs.tendsto.comp hl)).const_mul (-lam)))
  simpa only [window, Function.comp_def, sub_self, mul_zero, Real.exp_zero,
    ENNReal.ofReal_one] using he

/-- Quantitative mesh bound, with all endpoints retained. -/
private theorem nonatomic_mass_le_mesh (F : StieltjesFunction ℝ≥0) (T : ℝ≥0)
    {lam : ℝ} (hl : 0 < lam) :
    F.measure (Ioc 0 T ∩ {s | F.measure {s} = 0}) ≤
      liminf (fun n => mesh F T lam n) atTop := by
  let A : Set ℝ≥0 := {s | 0 < F.measure {s}}
  have hA : A.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (fun s : ℝ≥0 => measurableSet_singleton s)
    (fun i j hij => Set.disjoint_singleton.mpr hij)
  have hcompl : Aᶜ = {s | F.measure {s} = 0} := by
    ext s
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero]
  let D := Ioc 0 T ∩ Aᶜ
  let ν := F.measure.restrict D
  have hD : MeasurableSet D := measurableSet_Ioc.inter hA.measurableSet.compl
  have hae : ∀ᵐ s ∂ν, liminf (fun n => window F T n lam s) atTop = 1 := by
    filter_upwards [ae_restrict_mem hD] with s hs
    have hz : F.measure {s} = 0 := by
      have hh := hs.2
      rwa [hcompl] at hh
    exact (window_tendsto_one F T lam (continuousAt_of_nonatom F hz)).liminf_eq
  have he : (∫⁻ s, liminf (fun n => window F T n lam s) atTop ∂ν) =
      F.measure (Ioc 0 T ∩ {s | F.measure {s} = 0}) := by
    rw [lintegral_congr_ae hae, lintegral_const]
    simp only [one_mul, ν, Measure.restrict_apply_univ, D, hcompl]
  rw [← he]
  calc
    _ ≤ liminf (fun n => ∫⁻ s, window F T n lam s ∂ν) atTop :=
      lintegral_liminf_le (fun n => measurable_window F T n lam)
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall (fun n =>
      (lintegral_mono_set (inter_subset_left : D ⊆ Ioc 0 T)).trans
        (integral_window_le_mesh F T n hl)))

/-- Countably concentrated measures equal the sum of their singleton masses. -/
private lemma sum_atoms {μ : Measure ℝ≥0} {A : Set ℝ≥0} (hA : A.Countable)
    (hz : μ Aᶜ = 0) : (∑' s : ℝ≥0, μ {s}) = μ univ := by
  have hoff : ∀ s ∉ A, μ {s} = 0 := by
    intro s hs
    exact measure_mono_null (singleton_subset_iff.mpr hs) hz
  rw [← tsum_subtype_eq_of_support_subset (s := A) (by
    intro s hs
    by_contra hn
    exact hs (hoff s hn))]
  have hsum : (∑' s : A, μ {(s : ℝ≥0)}) = μ A := by
    simpa using (tsum_measure_preimage_singleton (μ := μ) (f := id) hA
      (fun s _ => measurableSet_singleton s))
  rw [hsum]
  simpa only [hz, add_zero] using (measure_add_measure_compl (μ := μ) hA.measurableSet)

/-- Endpoint-sensitive conversion of Stieltjes atomicity to an actual HasSum. -/
private lemma pureJump_of_nonatomic_zero (F : StieltjesFunction ℝ≥0) (T : ℝ≥0)
    (hz : F.measure (Ioc 0 T ∩ {s | F.measure {s} = 0}) = 0) : PureJumpOn F T := by
  let μ := F.measure.restrict (Ioc 0 T)
  let A : Set ℝ≥0 := {s | 0 < F.measure {s}}
  have hA : A.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion
      (fun s : ℝ≥0 => measurableSet_singleton s)
      (fun i j hij => Set.disjoint_singleton.mpr hij)
  have hcompl : Aᶜ = {s | F.measure {s} = 0} := by
    ext s
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero]
  have hμzero : μ Aᶜ = 0 := by
    change F.measure.restrict (Ioc 0 T) Aᶜ = 0
    rw [Measure.restrict_apply hA.measurableSet.compl, hcompl, inter_comm]
    exact hz
  have htotal : μ univ = ENNReal.ofReal (F T - F 0) := by
    change F.measure.restrict (Ioc 0 T) univ = _
    rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
  let j : ℝ≥0 → ℝ := fun s => if 0 < s ∧ s ≤ T then F s - Function.leftLim F s else 0
  have hj (s : ℝ≥0) : 0 ≤ j s := by
    dsimp [j]
    split_ifs
    · exact sub_nonneg.mpr (F.mono.leftLim_le le_rfl)
    · exact le_rfl
  have hatom (s : ℝ≥0) : μ {s} = ENNReal.ofReal (j s) := by
    change F.measure.restrict (Ioc 0 T) {s} = _
    rw [Measure.restrict_apply (measurableSet_singleton s)]
    by_cases hs : 0 < s ∧ s ≤ T
    · rw [inter_eq_left.mpr (show ({s} : Set ℝ≥0) ⊆ Ioc 0 T from singleton_subset_iff.mpr hs),
        StieltjesFunction.measure_singleton]
      simp only [j, ite_eq_left hs]
    · have he : ({s} : Set ℝ≥0) ∩ Ioc 0 T = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, mem_Ioc, mem_empty_iff_false, iff_false,
          not_and]
        rintro rfl
        exact fun h0 hT => hs ⟨h0, hT⟩
      rw [he, measure_empty]
      simp only [j, ite_eq_right hs, ENNReal.ofReal_zero]
  have hsum : (∑' s, ENNReal.ofReal (j s)) = ENNReal.ofReal (F T - F 0) := by
    simpa only [hatom, htotal] using sum_atoms hA hμzero
  have hfin : (∑' s, ENNReal.ofReal (j s)) ≠ ⊤ := by
    rw [hsum]
    exact ENNReal.ofReal_ne_top
  have hh := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun s => ENNReal.ofReal_ne_top), hsum] at hh
  have hnon : 0 ≤ F T - F 0 := sub_nonneg.mpr (F.mono (bot_le : 0 ≤ T))
  rw [ENNReal.toReal_ofReal hnon] at hh
  change HasSum j (F T - F 0)
  simpa only [ENNReal.toReal_ofReal (hj _)] using hh

/-- Reduction from mesh residues on countably many integer horizons. -/
private theorem pureJump_of_meshResidue (g : ℝ≥0 → ℝ) (hg : Monotone g)
    (hr : ∀ z, ContinuousWithinAt g (Ici z) z)
    (hm : ∀ N : ℕ, meshResidue g N = 0) : ∀ T, PureJumpOn g T := by
  let F : StieltjesFunction ℝ≥0 := ⟨g, hg, hr⟩
  have hz (N : ℕ) : F.measure (Ioc 0 N ∩ {s | F.measure {s} = 0}) = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ ≤ meshResidue g N := le_iInf (fun m =>
        nonatomic_mass_le_mesh F N (lam := (m : ℝ) + 1) (by positivity))
      _ = 0 := hm N
  intro T
  obtain ⟨N, hN⟩ := exists_nat_ge T
  apply pureJump_of_nonatomic_zero F T
  exact measure_mono_null (inter_subset_inter_left _ (Ioc_subset_Ioc_right hN)) (hz N)

private lemma grid_le (T : ℝ≥0) (n i : ℕ) : grid T n i ≤ grid T n (i + 1) := by
  unfold grid
  gcongr
  exact_mod_cast Nat.le_succ i

private lemma measurable_height (θ : ℝ) (z : ℝ≥0) :
    Measurable (fun f : DLoc => supLadderHeight θ z f) :=
  (measurable_supLadderPair θ z).snd

/-- Transport the exact marginal transform using the already proved stationary increment law.
Independence of disjoint increments is not needed for the mesh argument. -/
private theorem integral_exp_height_increment {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {a b : ℝ≥0} (hab : a ≤ b) {lam : ℝ} (hl : 0 ≤ lam) :
    (∫ f, Real.exp (-lam * (supLadderHeight θ b f - supLadderHeight θ a f))
      ∂(stableLocalLaw θ : Measure DLoc)) =
      Real.exp (-((b - a : ℝ≥0) : ℝ) * lam ^ (θ - 1)) := by
  have hm : Measurable (fun p : ℝ × ℝ => Real.exp (-lam * p.2)) := by fun_prop
  have he := congrArg (fun μ : Measure (ℝ × ℝ) =>
    ∫ p, Real.exp (-lam * p.2) ∂μ) (map_supLadderIncrement hθ hab)
  rw [integral_map (measurable_supLadderIncrement θ a b).aemeasurable
    hm.aestronglyMeasurable,
    integral_map (measurable_supLadderPair θ (b - a)).aemeasurable
    hm.aestronglyMeasurable] at he
  exact he.trans (integral_exp_neg_supLadder hθ (b - a) (q := 0) (by rfl) hl).2.2

private lemma integrable_exp_height_increment {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {a b : ℝ≥0} (hab : a ≤ b) {lam : ℝ} (hl : 0 ≤ lam) :
    Integrable (fun f => Real.exp (-lam *
      (supLadderHeight θ b f - supLadderHeight θ a f)))
      (stableLocalLaw θ : Measure DLoc) := by
  apply Integrable.of_bound
    ((measurable_const.mul ((measurable_height θ b).sub
      (measurable_height θ a))).exp.aestronglyMeasurable) 1
  filter_upwards [ae_supLadderPair_path hθ] with f hf
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl)
    (sub_nonneg.mpr (hf.2.2.1 hab))

/-- Exact loss expectation for a ladder height increment. -/
private theorem lintegral_loss_increment {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {a b : ℝ≥0} (hab : a ≤ b) {lam : ℝ} (hl : 0 < lam) :
    (∫⁻ f, ENNReal.ofReal (loss lam
      (supLadderHeight θ b f - supLadderHeight θ a f))
      ∂(stableLocalLaw θ : Measure DLoc)) =
      ENNReal.ofReal ((1 - Real.exp (-((b - a : ℝ≥0) : ℝ) * lam ^ (θ - 1))) / lam) := by
  have hi := ((integrable_const (1 : ℝ)).sub
    (integrable_exp_height_increment hθ hab hl.le)).div_const lam
  simp only [Pi.sub_apply] at hi
  unfold loss
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    simp only [integral_div, integral_sub (integrable_const (1 : ℝ))
      (integrable_exp_height_increment hθ hab hl.le), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      integral_exp_height_increment hθ hab hl.le]
  · filter_upwards [ae_supLadderPair_path hθ] with f hf
    exact loss_nonneg hl.le (sub_nonneg.mpr (hf.2.2.1 hab))

private lemma grid_gap (T : ℝ≥0) (n i : ℕ) :
    ((grid T n (i + 1) - grid T n i : ℝ≥0) : ℝ) = (T : ℝ) / (n + 1) := by
  rw [NNReal.coe_sub (grid_le T n i)]
  simp only [grid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add,
    Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  ring

private lemma measurable_mesh (θ : ℝ) (T : ℝ≥0) (lam : ℝ) (n : ℕ) :
    Measurable (fun f : DLoc => mesh (fun z => supLadderHeight θ z f) T lam n) := by
  unfold mesh loss
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_const.sub (measurable_const.mul
      ((measurable_height θ _).sub (measurable_height θ _))).exp).div_const _).ennreal_ofReal

/-- The whole probability estimate, uniform in the mesh size. -/
private theorem lintegral_mesh_le {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (T : ℝ≥0) {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    (∫⁻ f, mesh (fun z => supLadderHeight θ z f) T lam n
      ∂(stableLocalLaw θ : Measure DLoc)) ≤
      ENNReal.ofReal ((T : ℝ) * lam ^ (θ - 1) / lam) := by
  unfold mesh
  rw [lintegral_finsetSum _ (fun i _ => by
    unfold loss
    exact ((measurable_const.sub (measurable_const.mul
      ((measurable_height θ _).sub (measurable_height θ _))).exp).div_const _).ennreal_ofReal)]
  simp_rw [lintegral_loss_increment hθ (grid_le T n _) hl, grid_gap]
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hc : 0 ≤ (T : ℝ) / (n + 1) * lam ^ (θ - 1) := by positivity
  have hstep :
      (1 - Real.exp (-((T : ℝ) / (n + 1)) * lam ^ (θ - 1))) / lam ≤
        (T : ℝ) / (n + 1) * lam ^ (θ - 1) / lam := by
    apply div_le_div_of_nonneg_right _ hl.le
    simpa only [neg_mul] using one_sub_exp_neg_le ((T : ℝ) / (n + 1) * lam ^ (θ - 1))
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        ENNReal.ofReal ((T : ℝ) / (n + 1) * lam ^ (θ - 1) / lam) :=
      Finset.sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal hstep)
    _ = ENNReal.ofReal ((T : ℝ) * lam ^ (θ - 1) / lam) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg hc hl.le)]
      congr 1
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      field_simp

/-- The residue bound tends to zero precisely when θ<2. -/
private lemma tendsto_mesh_bound {θ : ℝ} (hθ : θ < 2) (T : ℝ≥0) :
    Tendsto (fun m : ℕ => ENNReal.ofReal
      ((T : ℝ) * ((m : ℝ) + 1) ^ (θ - 1) / ((m : ℝ) + 1))) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (-(2 - θ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hθ)).comp
      (by simpa only [Nat.cast_add, Nat.cast_one] using
        ((tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)))
  have he : (fun m : ℕ => (T : ℝ) * ((m : ℝ) + 1) ^ (θ - 1) / ((m : ℝ) + 1)) =
      (fun m : ℕ => (T : ℝ) * ((m : ℝ) + 1) ^ (-(2 - θ))) := by
    funext m
    rw [mul_div_assoc, ← Real.rpow_sub_one (by positivity : (m : ℝ) + 1 ≠ 0)]
    congr 2
    ring
  have hr : Tendsto
      (fun m : ℕ => (T : ℝ) * ((m : ℝ) + 1) ^ (θ - 1) / ((m : ℝ) + 1))
      atTop (𝓝 0) := by
    rw [he]
    simpa using ht.const_mul (T : ℝ)
  simpa using ENNReal.tendsto_ofReal hr

/-- Fatou and the exact increment transform kill the measurable mesh residue.
No measurability of an uncountable jump sum is assumed. -/
private theorem ae_meshResidue_zero {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (T : ℝ≥0) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      meshResidue (fun z => supLadderHeight θ z f) T = 0 := by
  let P : Measure DLoc := stableLocalLaw θ
  have hm : Measurable (fun f : DLoc => meshResidue
      (fun z => supLadderHeight θ z f) T) := by
    exact Measurable.iInf (fun m => Measurable.liminf (fun n => measurable_mesh θ T (m + 1) n))
  apply (lintegral_eq_zero_iff hm).mp
  apply le_antisymm _ bot_le
  have hb (m : ℕ) : (∫⁻ f, meshResidue (fun z => supLadderHeight θ z f) T ∂P) ≤
      ENNReal.ofReal ((T : ℝ) * ((m : ℝ) + 1) ^ (θ - 1) / ((m : ℝ) + 1)) := by
    calc
      _ ≤ ∫⁻ f, liminf (fun n => mesh (fun z => supLadderHeight θ z f) T (m + 1) n)
          atTop ∂P := lintegral_mono (fun f => iInf_le _ m)
      _ ≤ liminf (fun n => ∫⁻ f, mesh (fun z => supLadderHeight θ z f) T (m + 1) n ∂P)
          atTop := lintegral_liminf_le (fun n => measurable_mesh θ T (m + 1) n)
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall
        (fun n => lintegral_mesh_le ⟨hθ.1, hθ.2.le⟩ T (by positivity) n))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_mesh_bound hθ.2 T)
    (Eventually.of_forall hb)

/-- The ladder height is driftless in the sense of `PureJumpOn`, by a mesh argument
([CurienKortchemski2014], l. 569–570). -/
theorem ae_ladder_pureJump {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      ∀ z, PureJumpOn (fun u => supLadderHeight θ u f) z := by
  have hall : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ k : ℕ,
      meshResidue (fun z => supLadderHeight θ z f) (k : ℝ≥0) = 0 :=
    ae_all_iff.mpr (fun k => ae_meshResidue_zero hθ k)
  filter_upwards [hall, ae_supLadderPair_path ⟨hθ.1, hθ.2.le⟩] with f hf hp
  exact pureJump_of_meshResidue (fun z => supLadderHeight θ z f) hp.2.2.1 (fun z => (hp.2.2.2
    z).snd) hf


private theorem nonatomic_zero_of_atomSum (F : StieltjesFunction ℝ≥0) (T : ℝ≥0)
    (hs : (∑' s : ℝ≥0, (F.measure.restrict (Ioc 0 T)) {s}) =
      (F.measure.restrict (Ioc 0 T)) univ) :
    F.measure (Ioc 0 T ∩ {s | F.measure {s} = 0}) = 0 := by
  let μ := F.measure.restrict (Ioc 0 T)
  let C : Set ℝ≥0 := {s | 0 < F.measure {s}}
  have hC : C.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (fun s : ℝ≥0 => measurableSet_singleton s)
    (fun i j hij => Set.disjoint_singleton.mpr hij)
  have hoff : ∀ s ∉ C, μ {s} = 0 := by
    intro s hs
    apply le_antisymm _ bot_le
    exact (Measure.restrict_le_self {s}).trans (le_of_not_gt hs)
  have hsub : (∑' s : C, μ {(s : ℝ≥0)}) = ∑' s : ℝ≥0, μ {s} := by
    apply tsum_subtype_eq_of_support_subset (f := fun s : ℝ≥0 => μ {s}) (s := C)
    intro s hs
    by_contra hn
    exact hs (hoff s hn)
  have hmeas : (∑' s : C, μ {(s : ℝ≥0)}) = μ C := by
    simpa using (tsum_measure_preimage_singleton (μ := μ) (f := id) hC
      (fun s _ => measurableSet_singleton s))
  have htotal : μ C = μ univ := hmeas.symm.trans (hsub.trans hs)
  have hfin : μ univ ≠ ⊤ := by
    change F.measure.restrict (Ioc 0 T) univ ≠ ⊤
    rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  have hz : μ Cᶜ = 0 := by
    rw [measure_compl hC.measurableSet (htotal.symm ▸ hfin), htotal, tsub_self]
  have he : Cᶜ = {s | F.measure {s} = 0} := by
    ext s
    simp only [C, mem_compl_iff, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero]
  change F.measure.restrict (Ioc 0 T) Cᶜ = 0 at hz
  rw [Measure.restrict_apply hC.measurableSet.compl, he, inter_comm] at hz
  exact hz

/-- An injective ladder jump comparison exhausts the physical Stieltjes mass. -/
private theorem pureJump_of_inverse (F : StieltjesFunction ℝ≥0) (A : ℝ≥0 → ℝ≥0)
    (hA : StrictMono A) (h0 : A 0 = 0) (hAtop : Tendsto A atTop atTop)
    (hjump : ∀ z : ℝ≥0, 0 < z →
      Function.leftLim (fun u => F (A u)) z = Function.leftLim F (A z))
    (hp : ∀ z, PureJumpOn (fun u => F (A u)) z) : ∀ t, PureJumpOn F t := by
  intro t
  obtain ⟨z, hz⟩ := (hAtop.eventually (eventually_ge_atTop t)).exists
  let μ := F.measure.restrict (Ioc 0 (A z))
  let j : ℝ≥0 → ℝ := fun u => if 0 < u ∧ u ≤ z then
    F (A u) - Function.leftLim (fun v => F (A v)) u else 0
  have hj : ∀ u, 0 ≤ j u := by
    intro u
    dsimp [j]
    split_ifs
    · exact sub_nonneg.mpr ((F.mono.comp hA.monotone).leftLim_le le_rfl)
    · exact le_rfl
  have hsum : (∑' u, ENNReal.ofReal (j u)) = ENNReal.ofReal (F (A z) - F 0) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hj (hp z).summable]
    rw [(hp z).tsum_eq]
    change ENNReal.ofReal (F (A z) - F (A 0)) = _
    rw [h0]
  have hterm : ∀ u, ENNReal.ofReal (j u) ≤ μ {A u} := by
    intro u
    by_cases hu : 0 < u ∧ u ≤ z
    · have hAu : 0 < A u := by simpa only [h0] using hA hu.1
      have hwin : A u ∈ Ioc 0 (A z) := ⟨hAu, hA.monotone hu.2⟩
      change ENNReal.ofReal (j u) ≤ F.measure.restrict (Ioc 0 (A z)) {A u}
      rw [Measure.restrict_apply (measurableSet_singleton _),
        inter_eq_left.mpr (singleton_subset_iff.mpr hwin),
        StieltjesFunction.measure_singleton]
      simp only [j, ite_eq_left hu, hjump u hu.1, le_refl]
    · simp only [j, ite_eq_right hu, ENNReal.ofReal_zero, zero_le]
  have hlower : μ univ ≤ ∑' s : ℝ≥0, μ {s} := by
    calc
      μ univ = ENNReal.ofReal (F (A z) - F 0) := by
        change F.measure.restrict (Ioc 0 (A z)) univ = _
        rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
      _ = ∑' u, ENNReal.ofReal (j u) := hsum.symm
      _ ≤ ∑' u, μ {A u} := ENNReal.tsum_le_tsum hterm
      _ ≤ ∑' s, μ {s} := ENNReal.tsum_comp_le_tsum_of_injective hA.injective (fun s : ℝ≥0 => μ {s})
  have hupper : (∑' s : ℝ≥0, μ {s}) ≤ μ univ := by
    apply (tsum_meas_le_meas_iUnion_of_disjoint μ
      (fun s : ℝ≥0 => measurableSet_singleton s)
      (fun i j hij => Set.disjoint_singleton.mpr hij)).trans
    exact measure_mono (subset_univ _)
  have hnull := nonatomic_zero_of_atomSum F (A z) (le_antisymm hupper hlower)
  apply pureJump_of_nonatomic_zero F t
  exact measure_mono_null (inter_subset_inter_left _ (Ioc_subset_Ioc_right hz)) hnull

/-- The ladder-height result transfers to the running supremum through the inverse local time;
this does not cover arbitrary discontinuous clocks ([CurienKortchemski2014], l. 569–570). -/
theorem ladder_to_supremum {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      (∀ z, PureJumpOn (fun u => supLadderHeight θ u f) z) →
        ∀ t, PureJumpOn (supRunning f) t := by
  filter_upwards [ae_ladder_jump_geometry ⟨hθ.1, hθ.2.le⟩,
    ae_supLadder_spec ⟨hθ.1, hθ.2.le⟩, ae_supLadder_geometry ⟨hθ.1, hθ.2.le⟩]
    with f hj hs hg
  intro hp
  let F : StieltjesFunction ℝ≥0 := ⟨supRunning f, monotone_supRunning f, fun t =>
    continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag_supRunning f).isRightContinuous t)⟩
  exact pureJump_of_inverse F (fun z => supLadderTime θ z f) hj.1 hs.2.1 hg.1 hj.2 hp

/-- Fixed-time absence of creeping for the running supremum, excluding the Brownian endpoint
([CurienKortchemski2014], l. 569–570). -/
theorem ae_supRunning_pureJump {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) (t : ℝ≥0) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), PureJumpOn (supRunning f) t := by
  filter_upwards [ae_ladder_pureJump hθ, ladder_to_supremum hθ] with f hp ht
  exact ht hp t

end BGW.StableTrees.Exhaustion
