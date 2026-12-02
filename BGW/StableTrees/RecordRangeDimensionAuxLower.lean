/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension.LocalMassDistribution
public import BGW.Skorokhod.DLocBasic
import BGW.StableTrees.RecordRangeDimensionAuxPotential
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Lower Hausdorff dimension of stable-subordinator ranges

Apply Borel–Cantelli to occupation balls centered at a typical sampled time, and then apply
the local mass distribution principle to the pushforward of Lebesgue measure.
-/

@[expose] public section

open Set Filter MeasureTheory BGW.Skorokhod
open scoped NNReal ENNReal Topology

namespace BGW.StableTrees.RecordRangeDimensionAux

private noncomputable def dyadic (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

private theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by
  unfold dyadic
  positivity

private theorem dyadic_succ (n : ℕ) : dyadic (n + 1) = dyadic n / 2 := by
  simp [dyadic, pow_succ, div_eq_mul_inv]

private theorem dyadic_tendsto : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem smallBall_bound_of_dyadic (μ : Measure ℝ) (x : ℝ) {d : ℝ≥0} {b : ℝ}
    (hdb : (d : ℝ) < b)
    (hdy : ∀ᶠ n : ℕ in atTop,
      μ (Metric.closedBall x (dyadic n)) ≤ ENNReal.ofReal (dyadic n ^ b)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ (d : ℝ) := by
  have hpow : Tendsto (fun n => dyadic n ^ (b - (d : ℝ))) atTop (𝓝 0) := by
    have hpos : 0 < b - (d : ℝ) := sub_pos.mpr hdb
    simpa only [Function.comp_def, Real.zero_rpow hpos.ne'] using
      (Real.continuousAt_rpow_const 0 (b - (d : ℝ)) (Or.inr hpos.le)).tendsto.comp dyadic_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hdy.and (hpow.eventually (gt_mem_nhds
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (d : ℝ)))))
  refine ⟨dyadic N, dyadic_pos _, fun r hr hrN => ?_⟩
  have hex : ∃ n : ℕ, dyadic (N + n + 1) < r :=
    ((dyadic_tendsto.comp (tendsto_add_atTop_nat (N + 1))).eventually
      (gt_mem_nhds hr)).exists.imp (by intro n hn; simpa [Function.comp_def, add_comm,
        add_left_comm, add_assoc] using hn)
  set k := Nat.find hex with hkdef
  have hk : dyadic (N + k + 1) < r := Nat.find_spec hex
  have hkr : r ≤ dyadic (N + k) := by
    cases h : k with
    | zero => simpa only [h, add_zero] using hrN
    | succ j =>
      have hj : j < Nat.find hex := by rw [← hkdef, h]; omega
      have hj' := le_of_not_gt (Nat.find_min hex hj)
      simpa only [h, Nat.succ_eq_add_one, add_assoc] using hj'
  obtain ⟨hm, hp⟩ := hN (N + k) (by omega)
  have hpow_le : dyadic (N + k) ^ b ≤ r ^ (d : ℝ) := calc
    _ = dyadic (N + k) ^ (b - (d : ℝ)) * dyadic (N + k) ^ (d : ℝ) := by
      rw [← Real.rpow_add (dyadic_pos _), sub_add_cancel]
    _ ≤ (2 : ℝ)⁻¹ ^ (d : ℝ) * dyadic (N + k) ^ (d : ℝ) :=
      mul_le_mul_of_nonneg_right hp.le (Real.rpow_nonneg (dyadic_pos _).le _)
    _ = dyadic (N + k + 1) ^ (d : ℝ) := by
      rw [dyadic_succ, div_eq_mul_inv, Real.mul_rpow (dyadic_pos _).le (by norm_num), mul_comm]
    _ ≤ _ := Real.rpow_le_rpow (dyadic_pos _).le hk.le d.2
  have hrpow : ENNReal.ofReal r ^ (d : ℝ) = ENNReal.ofReal (r ^ (d : ℝ)) := by
    exact ENNReal.ofReal_rpow_of_nonneg hr.le d.2
  rw [hrpow]
  exact (measure_mono (Metric.closedBall_subset_closedBall hkr)).trans
    (hm.trans (ENNReal.ofReal_le_ofReal hpow_le))

private theorem measurableSet_dyadic_bound (μ : Measure ℝ) [SFinite μ] (b : ℝ) :
    MeasurableSet {x : ℝ | ∀ᶠ n : ℕ in atTop,
      μ (Metric.closedBall x (dyadic n)) ≤ ENNReal.ofReal (dyadic n ^ b)} := by
  convert MeasurableSet.iUnion (fun N : ℕ =>
    MeasurableSet.iInter (fun n : {n : ℕ // N ≤ n} =>
      measurableSet_le (measurable_measure_prodMk_left (ν := μ)
        (measurableSet_le (measurable_snd.dist measurable_fst)
          (measurable_const (a := dyadic n)))) (measurable_const (a := ENNReal.ofReal
          (dyadic n ^ b))))) using 1
  ext x
  simp [eventually_atTop, Subtype.forall, Metric.closedBall]

/-- Each exponent strictly below the index is a lower bound on the range dimension at a fixed
positive time, by occupation and the local mass distribution principle. -/
theorem ae_le_dimH_range_of_lt {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hρ : 0 < ρ ∧ ρ ≤ 1) (hκ : 0 < κ)
    (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ))
    {t : ℝ≥0} (ht : 0 < t) {d : ℝ≥0} (hd : (d : ℝ) < ρ) :
    ∀ᵐ f : DLoc ∂P, (d : ℝ≥0∞) ≤ dimH (closure (f.1 '' Icc 0 t)) := by
  have hU := potential_eq_withDensity hρ.1 hκ hzero hmono (by
    intro u q hq
    simpa only [tsub_zero] using hL 0 u zero_le q hq)
  let b := ((d : ℝ) + ρ) / 2
  have hdb : (d : ℝ) < b := by dsimp [b]; linarith
  have hbρ : b < ρ := by dsimp [b]; linarith
  let T : Measure ℝ := volume.restrict (Icc 0 (t : ℝ))
  let F (n : ℕ) (p : DLoc × ℝ) :=
    occupation p.1 t (Metric.closedBall (p.1.1 p.2.toNNReal) (dyadic n))
  let E (n : ℕ) := {p : DLoc × ℝ | ENNReal.ofReal (dyadic n ^ b) ≤ F n p}
  let C : ℝ := 2 * (2 : ℝ) ^ ρ / (κ * Real.Gamma (1 + ρ))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (by positivity) (mul_pos hκ (Real.Gamma_pos_of_pos (by linarith [hρ.1]))).le
  have hmean (n : ℕ) :
      ∫⁻ p, F n p ∂P.prod T ≤ ENNReal.ofReal ((t : ℝ) * C * dyadic n ^ ρ) := by
    rw [lintegral_prod_symm' _ (measurable_occupation_at_eval _ _)]
    have h1 := potential_closedBall_le hρ hκ hU 0 (dyadic_pos n)
    calc
      _ ≤ ∫⁻ _ : ℝ, 2 * ENNReal.ofReal
          ((2 * dyadic n) ^ ρ / (κ * Real.Gamma (1 + ρ))) ∂T :=
        lintegral_mono fun u =>
          (lintegral_occupation_at_eval_le hzero hmono hL t u.toNNReal _).trans
            (mul_le_mul' le_rfl h1)
      _ = _ := by
        rw [lintegral_const, show T univ = ENNReal.ofReal (t : ℝ) by
          simp [T, Real.volume_Icc]]
        rw [mul_comm, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (t : ℝ))]
        congr 1
        rw [Real.mul_rpow (by norm_num) (dyadic_pos _).le]
        ring
  have htail (n : ℕ) :
      (P.prod T) (E n) ≤ ENNReal.ofReal ((t : ℝ) * C * dyadic n ^ (ρ - b)) := by
    have hpos := Real.rpow_pos_of_pos (dyadic_pos n) b
    have hdiv : (P.prod T) (E n) ≤
        ENNReal.ofReal ((t : ℝ) * C * dyadic n ^ ρ) / ENNReal.ofReal (dyadic n ^ b) := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hpos))
        (Or.inl ENNReal.ofReal_ne_top)).mpr
      rw [mul_comm]
      exact (mul_meas_ge_le_lintegral (measurable_occupation_at_eval _ _)
        (ENNReal.ofReal (dyadic n ^ b))).trans (hmean n)
    calc
      _ ≤ ENNReal.ofReal ((t : ℝ) * C * dyadic n ^ ρ) /
          ENNReal.ofReal (dyadic n ^ b) := hdiv
      _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos hpos, Real.rpow_sub (dyadic_pos n)]
        congr 1
        ring
  have hpower (n : ℕ) : dyadic n ^ (ρ - b) = ((2 : ℝ)⁻¹ ^ (ρ - b)) ^ n := by
    have h : (0 : ℝ) ≤ 2⁻¹ := by norm_num
    unfold dyadic
    rw [← Real.rpow_natCast_mul h]
    rw [mul_comm (n : ℝ), Real.rpow_mul h, Real.rpow_natCast]
  have hs : Summable (fun n : ℕ => (t : ℝ) * C * dyadic n ^ (ρ - b)) := by
    simp_rw [hpower]
    exact (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hbρ))).mul_left _
  have hsum : (∑' n, (P.prod T) (E n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum htail)
    have hnn (n : ℕ) : 0 ≤ (t : ℝ) * C * dyadic n ^ (ρ - b) :=
      mul_nonneg (mul_nonneg t.2 hC) (Real.rpow_nonneg (dyadic_pos n).le _)
    exact (ENNReal.ofReal_tsum_of_nonneg hnn hs).symm.trans_ne ENNReal.ofReal_ne_top
  have hae := Measure.ae_ae_of_ae_prod (ae_eventually_notMem hsum)
  filter_upwards [hae] with f hf
  have hm : Measurable (fun u : ℝ => f.1 u.toNNReal) :=
    measurable_realTimeEval.comp (measurable_id.prodMk measurable_const)
  have hfin : IsFiniteMeasure (occupation f t) := by
    let : IsFiniteMeasure T := by
      constructor
      simp [T, Real.volume_Icc]
    exact Measure.isFiniteMeasure_map T _
  have hcent : ∀ᵐ x ∂occupation f t, ∀ᶠ n : ℕ in atTop,
      occupation f t (Metric.closedBall x (dyadic n)) ≤ ENNReal.ofReal (dyadic n ^ b) := by
    apply (ae_map_iff hm.aemeasurable (measurableSet_dyadic_bound _ _)).mpr
    filter_upwards [hf] with u hu
    filter_upwards [hu] with n hn
    exact (lt_of_not_ge hn).le
  apply BGW.Geometry.Dimension.le_dimH_of_ae_small_closedBall_mass_bound (d := d)
  · exact ae_mono Measure.restrict_le_self (hcent.mono fun x hx =>
      smallBall_bound_of_dyadic (occupation f t) x hdb hx)
  · rw [occupation_closedRange]
    exact_mod_cast ht

/-- The dimension lower bound holds on one event for all positive horizons. -/
theorem ae_index_le_dimH_range {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hρ : 0 < ρ ∧ ρ ≤ 1) (hκ : 0 < κ)
    (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ)) :
    ∀ᵐ f : DLoc ∂P, ∀ t : ℝ≥0, 0 < t →
      ENNReal.ofReal ρ ≤ dimH (closure (f.1 '' Icc 0 t)) := by
  have hrat : ∀ᵐ f : DLoc ∂P, ∀ a b : ℚ, 0 < (a : ℝ) → (b : ℝ) < ρ →
      ENNReal.ofReal (b : ℝ) ≤ dimH (closure (f.1 '' Icc 0 (a : ℝ).toNNReal)) := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    by_cases ha : 0 < (a : ℝ)
    · by_cases hb : (b : ℝ) < ρ
      · have ht : 0 < (a : ℝ).toNNReal := Real.toNNReal_pos.mpr ha
        have hd : (((b : ℝ).toNNReal : ℝ≥0) : ℝ) < ρ := by
          rw [Real.coe_toNNReal']
          exact max_lt hb hρ.1
        filter_upwards [ae_le_dimH_range_of_lt hρ hκ hzero hmono hL ht hd] with f hf _ _
        exact hf
      · exact ae_of_all _ fun _ _ h => (hb h).elim
    · exact ae_of_all _ fun _ h _ => (ha h).elim
  filter_upwards [hrat] with f hf t ht
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (show (0 : ℝ) < (t : ℝ) from ht)
  have hat' : (a : ℝ).toNNReal ≤ t := by
    exact_mod_cast (Real.coe_toNNReal _ ha.le).trans_le hat.le
  have hsub : closure (f.1 '' Icc 0 (a : ℝ).toNNReal) ⊆ closure (f.1 '' Icc 0 t) :=
    closure_mono (image_mono (Icc_subset_Icc_right hat'))
  apply le_trans _ (dimH_mono hsub)
  by_contra! hlt
  have hfin := hlt.trans_le (show ENNReal.ofReal ρ ≤ ∞ from le_top)
  have hlt' := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).mpr hlt
  rw [ENNReal.toReal_ofReal hρ.1.le] at hlt'
  obtain ⟨b, hb, hbρ⟩ := exists_rat_btwn hlt'
  have hbpos := ENNReal.toReal_nonneg.trans_lt hb
  have hbad := hf a b ha hbρ
  have hgood := ENNReal.ofReal_lt_ofReal_iff hbpos |>.mpr hb
  rw [ENNReal.ofReal_toReal hfin.ne] at hgood
  exact (not_lt_of_ge hbad) hgood

end BGW.StableTrees.RecordRangeDimensionAux
