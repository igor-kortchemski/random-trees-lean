/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.DLocBasic
public import BGW.Geometry.Dimension.CoveringExponent
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import BGW.StableTrees.RecordRangeDimensionAuxCrossing
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Dyadic counts for stable-subordinator ranges

Overlapping spatial grid intervals cover the positive ray. Within each of four congruence
classes, the intervals enlarged for the occupation estimate are disjoint.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal Function

namespace BGW.StableTrees.RecordRangeDimensionAux

/-- Left endpoint of a grid interval, indexed by congruence class and position. -/
private noncomputable def gridLeft (ε : ℝ) (i : Fin 4 × ℕ) : ℝ :=
  (4 * (i.2 : ℝ) + (i.1.val : ℝ) + 1) * ε

/-- An open grid interval of length twice the spacing. -/
private noncomputable def gridInterval (ε : ℝ) (i : Fin 4 × ℕ) : Set ℝ :=
  Ioo (gridLeft ε i) (gridLeft ε i + 2 * ε)

/-- The set of indices of open grid intervals visited by the closed range. -/
private noncomputable def visitedGrid (f : DLoc) (T : ℝ≥0) (ε : ℝ) : Set (Fin 4 × ℕ) :=
  {i | (closure (f.1 '' Icc 0 T) ∩ gridInterval ε i).Nonempty}

/-- The number of open grid intervals visited by the closed range. -/
private noncomputable def visitedGridCount (f : DLoc) (T : ℝ≥0) (ε : ℝ) : ℝ≥0∞ :=
  ∑' i, ({f : DLoc | i ∈ visitedGrid f T ε}).indicator (fun _ => (1 : ℝ≥0∞)) f

private theorem measurable_visitedGridCount (T : ℝ≥0) (ε : ℝ) :
    Measurable (fun f => visitedGridCount f T ε) := by
  apply Measurable.tsum
  intro i
  exact measurable_const.indicator (measurableSet_range_hit_Ioo _ _ _)

private theorem lintegral_visitedGridCount_mul_le {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ}
    (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hind : HasIndepIncrements (fun t (f : DLoc) => f.1 t) P)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ))
    (T h : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ f, visitedGridCount f T ε ∂P) *
      (∫⁻ v in Ioc (0 : ℝ) (h : ℝ), P {f : DLoc | f.1 v.toNNReal ≤ ε}) ≤
        4 * ((T + h : ℝ≥0) : ℝ≥0∞) := by
  let E (i : Fin 4 × ℕ) := {f : DLoc | i ∈ visitedGrid f T ε}
  have hm (i : Fin 4 × ℕ) : MeasurableSet (E i) := measurableSet_range_hit_Ioo _ _ _
  have he (i : Fin 4 × ℕ) :
      ∫⁻ f, (E i).indicator (fun _ => (1 : ℝ≥0∞)) f ∂P = P (E i) :=
    lintegral_indicator_one (hm i)
  change (∫⁻ f, ∑' i, (E i).indicator (fun _ => (1 : ℝ≥0∞)) f ∂P) * _ ≤ _
  rw [lintegral_tsum (fun i => (measurable_const.indicator (hm i)).aemeasurable)]
  simp_rw [he]
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right, tsum_fintype]
  calc
    _ ≤ ∑ _j : Fin 4, ((T + h : ℝ≥0) : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro j _
      apply sum_measure_range_hit_mul_le hzero hmono hind hL T h
        (fun n => gridLeft ε (j, n)) (fun n => gridLeft ε (j, n) + 2 * ε)
      · intro n
        dsimp [gridLeft]
        positivity
      · suffices horder : ∀ m n : ℕ, m < n →
            Disjoint (Icc (gridLeft ε (j, m)) (gridLeft ε (j, m) + 2 * ε + ε))
              (Icc (gridLeft ε (j, n)) (gridLeft ε (j, n) + 2 * ε + ε)) by
          intro m n hmn
          exact (lt_or_gt_of_ne hmn).elim (horder m n) (fun h => (horder n m h).symm)
        intro m n hmn
        apply disjoint_left.mpr
        intro x hx hy
        have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
        have hsep : gridLeft ε (j, m) + 2 * ε + ε < gridLeft ε (j, n) := by
          dsimp [gridLeft]
          nlinarith [mul_le_mul_of_nonneg_right hmn' hε.le]
        exact hsep.not_ge (hy.1.trans hx.2)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_add]

private noncomputable def dyadic (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

/-- The grid counts eventually lie below every fixed dyadic power with exponent above the
subordinator index, almost surely. -/
private theorem ae_eventually_visitedGridCount_le {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hind : HasIndepIncrements (fun t (f : DLoc) => f.1 t) P)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ))
    (T : ℝ≥0) {d : ℝ} (hd : ρ < d) :
    ∀ᵐ f : DLoc ∂P, ∀ᶠ n : ℕ in atTop,
      visitedGridCount f T ((2 : ℝ)⁻¹ ^ n) ≤
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ (-d)) := by
  let c := Real.exp (-(1 / 2 : ℝ)) - Real.exp (-1)
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
  let C := (4 * ((T : ℝ) + (2 * κ)⁻¹)) / (c / (2 * κ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let E (n : ℕ) :=
    {f : DLoc | ENNReal.ofReal (dyadic n ^ (-d)) ≤ visitedGridCount f T (dyadic n)}
  have htail (n : ℕ) : P (E n) ≤ ENNReal.ofReal (C * dyadic n ^ (d - ρ)) := by
    let ε := dyadic n
    have hε : 0 < ε := by dsimp [ε, dyadic]; positivity
    have hε₁ : ε ≤ 1 := by
      exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    have hp : 0 < ε ^ ρ := Real.rpow_pos_of_pos hε _
    let h : ℝ≥0 := (ε ^ ρ / (2 * κ)).toNNReal
    have hh : (h : ℝ) = ε ^ ρ / (2 * κ) :=
      Real.coe_toNNReal _ (div_nonneg hp.le (by positivity))
    have hden := truncated_smallIncrementMass_lower hκ hzero hmono
      (fun t q hq => by simpa only [tsub_zero] using hL 0 t zero_le q hq)
      hε (h := h) hh.le
    have he := (mul_meas_ge_le_lintegral (measurable_visitedGridCount T ε)
      (ENNReal.ofReal (ε ^ (-d)))).trans
      (le_refl (∫⁻ f, visitedGridCount f T ε ∂P))
    have hhit := lintegral_visitedGridCount_mul_le hzero hmono hind hL T h hε
    have hmul : P (E n) * ENNReal.ofReal ((c / (2 * κ)) * ε ^ (ρ - d)) ≤
        ENNReal.ofReal (4 * ((T : ℝ) + (2 * κ)⁻¹)) := by
      have hprod : ENNReal.ofReal (ε ^ (-d)) * (ENNReal.ofReal c * (h : ℝ≥0∞)) =
          ENNReal.ofReal ((c / (2 * κ)) * ε ^ (ρ - d)) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := h), ← ENNReal.ofReal_mul hc.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _), hh]
        congr 1
        rw [sub_eq_add_neg, Real.rpow_add hε]
        ring
      rw [← hprod, ← mul_assoc, mul_comm (P (E n))]
      refine ((mul_le_mul' he hden).trans hhit).trans ?_
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_coe_nnreal (p := T + h),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      apply ENNReal.ofReal_le_ofReal
      rw [NNReal.coe_add, hh]
      gcongr
      rw [← one_div]
      exact div_le_div_of_nonneg_right (Real.rpow_le_one hε.le hε₁ hρ.le) (by positivity)
    have hpos : 0 < (c / (2 * κ)) * ε ^ (ρ - d) := by positivity
    calc
      _ ≤ ENNReal.ofReal (4 * ((T : ℝ) + (2 * κ)⁻¹)) /
          ENNReal.ofReal ((c / (2 * κ)) * ε ^ (ρ - d)) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hpos))
          (Or.inl ENNReal.ofReal_ne_top)).mpr hmul
      _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos hpos]
        change ENNReal.ofReal (_ / _) = ENNReal.ofReal (C * ε ^ (d - ρ))
        congr 1
        rw [show ρ - d = -(d - ρ) by ring, Real.rpow_neg hε.le]
        dsimp [C]
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ring
  have hpow (n : ℕ) : dyadic n ^ (d - ρ) = (((2 : ℝ)⁻¹) ^ (d - ρ)) ^ n := by
    unfold dyadic
    have h : (0 : ℝ) ≤ 2⁻¹ := by norm_num
    rw [← Real.rpow_natCast_mul h, mul_comm (n : ℝ), Real.rpow_mul_natCast h]
  have hs : Summable (fun n : ℕ => C * dyadic n ^ (d - ρ)) := by
    simp_rw [hpow]
    exact (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hd))).mul_left _
  have hsum : (∑' n, P (E n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum htail)
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg hC (Real.rpow_nonneg (by dsimp [dyadic]; positivity) _))
      hs).symm.trans_ne ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with f hf
  filter_upwards [hf] with n hn
  exact (lt_of_not_ge hn).le

private theorem exists_mem_gridInterval {ε x : ℝ} (hε : 0 < ε) (hx : 2 * ε < x) :
    ∃ i : Fin 4 × ℕ, x ∈ gridInterval ε i := by
  let y := x / ε
  have hy : 2 < y := (lt_div_iff₀ hε).mpr hx
  let m := ⌈y⌉₊ - 2
  have hceil : 2 ≤ ⌈y⌉₊ := by
    exact le_trans (by decide : 2 ≤ 1 + 1) (Nat.add_one_le_ceil_iff.mpr (by norm_num; linarith))
  have hm : m + 2 = ⌈y⌉₊ := Nat.sub_add_cancel hceil
  let j : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by decide)⟩
  have hnat : 4 * (m / 4) + j.val + 2 = ⌈y⌉₊ := by
    simpa [j, add_comm, add_left_comm, add_assoc] using
      congrArg (· + 2) (Nat.mod_add_div m 4) |>.trans hm
  have hreal : (4 * ((m / 4 : ℕ) : ℝ) + (j.val : ℝ) + 1) = (⌈y⌉₊ : ℝ) - 1 := by
    have hh : (4 : ℝ) * ((m / 4 : ℕ) : ℝ) + (j.val : ℝ) + 2 = (⌈y⌉₊ : ℝ) := by
      exact_mod_cast hnat
    linarith
  refine ⟨(j, m / 4), ?_⟩
  simp only [gridInterval, gridLeft, hreal, mem_Ioo]
  have hlt := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
  have hle := Nat.le_ceil y
  have hxe : y * ε = x := div_mul_cancel₀ _ hε.ne'
  constructor <;> nlinarith [mul_lt_mul_of_pos_right hlt hε, mul_le_mul_of_nonneg_right hle hε.le]

private theorem visitedGridCount_eq_encard (f : DLoc) (T : ℝ≥0) (ε : ℝ) :
    visitedGridCount f T ε = (visitedGrid f T ε).encard := by
  classical
  let S := visitedGrid f T ε
  have he (i : Fin 4 × ℕ) :
      ({f : DLoc | i ∈ visitedGrid f T ε}).indicator (fun _ => (1 : ℝ≥0∞)) f =
        S.indicator (fun _ => (1 : ℝ≥0∞)) i := by
    by_cases hi : i ∈ S <;> simp [S, hi]
  unfold visitedGridCount
  simp_rw [he]
  exact (tsum_subtype S (fun _ => (1 : ℝ≥0∞))).symm.trans (ENNReal.tsum_set_one S)

private theorem coveringNumber_le_visitedGridCount (f : DLoc) (T : ℝ≥0)
    (hf : Monotone f.1) (hzero : f.1 0 = 0) {ε : ℝ≥0} (hε : 0 < ε) :
    (Metric.coveringNumber (4 * ε) (closure (f.1 '' Icc 0 T)) : ℝ≥0∞) ≤
      visitedGridCount f T (ε : ℝ) + 1 := by
  let A := closure (f.1 '' Icc 0 T)
  let S := visitedGrid f T (ε : ℝ)
  let C := insert 0 (gridLeft (ε : ℝ) '' S)
  have hA : A ⊆ Icc 0 (f.1 T) := closure_minimal (by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hzero ▸ hf hu.1, hf hu.2⟩) isClosed_Icc
  have hcover : Metric.IsCover (2 * ε) A C := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    simp only [mem_iUnion]
    by_cases hsmall : x ≤ 2 * (ε : ℝ)
    · refine ⟨0, mem_insert 0 _, ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (hA hx).1]
      exact hsmall
    · have hxl : 2 * (ε : ℝ) < x := lt_of_not_ge hsmall
      obtain ⟨i, hi⟩ := exists_mem_gridInterval (show 0 < (ε : ℝ) from hε) hxl
      have his : i ∈ S := ⟨x, hx, hi⟩
      refine ⟨gridLeft ε i, mem_insert_of_mem _ ⟨i, his, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq]
      have hi' : gridLeft ε i < x ∧ x < gridLeft ε i + 2 * (ε : ℝ) := hi
      rw [abs_of_nonneg (sub_nonneg.mpr hi'.1.le), NNReal.coe_mul, NNReal.coe_ofNat]
      linarith
  have hcov : Metric.coveringNumber (4 * ε) A ≤ C.encard := by
    have he : (4 : ℝ≥0) * ε = 2 * (2 * ε) := by ring
    rw [he]
    exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _).trans
      hcover.externalCoveringNumber_le_encard
  have hcard : C.encard ≤ S.encard + 1 :=
    (encard_insert_le _ _).trans (add_le_add_left (encard_image_le _ _) _)
  have hcast : (Metric.coveringNumber (4 * ε) A : ℝ≥0∞) ≤ (S.encard + 1 : ℕ∞) := by
    exact_mod_cast hcov.trans hcard
  rw [ENat.toENNReal_add, ENat.toENNReal_one] at hcast
  rwa [visitedGridCount_eq_encard]

private noncomputable def dyadicNN (n : ℕ) : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ n

private theorem coe_dyadicNN (n : ℕ) : (dyadicNN n : ℝ) = dyadic n := by
  simp [dyadicNN, dyadic, NNReal.coe_inv]

private theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by
  unfold dyadic
  positivity

private theorem inv_rpow_coe {r : ℝ≥0} (hr : 0 < r) {d : ℝ} (hd : 0 ≤ d) :
    (r : ℝ≥0∞)⁻¹ ^ d = ENNReal.ofReal ((r : ℝ) ^ (-d)) := by
  rw [Real.rpow_neg_eq_inv_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hd,
    ENNReal.ofReal_inv_of_pos (show 0 < (r : ℝ) from hr), ENNReal.ofReal_coe_nnreal]

private theorem coveringExponent_of_dyadic {A : Set ℝ} (hA : Metric.ediam A < ∞)
    {d C : ℝ} (hd : 0 < d) (hC : 0 < C)
    (hcov : ∀ᶠ n : ℕ in atTop,
      (Metric.coveringNumber (dyadicNN n) A : ℝ≥0∞) ≤
        ENNReal.ofReal (C * dyadic n ^ (-d))) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent A c d := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcov
  let R := max 1 (Metric.ediam A).toReal
  let K := max 2 (R / dyadic N)
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hc : 0 < C * K ^ d := mul_pos hC (Real.rpow_pos_of_pos hK _)
  refine ⟨ENNReal.ofReal (C * K ^ d), ENNReal.ofReal_ne_top, hA, ?_⟩
  intro r hrA
  by_cases hr : r = 0
  · rw [hr, ENNReal.coe_zero, ENNReal.inv_zero, ENNReal.top_rpow_of_pos hd,
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)]
    exact le_top
  have hrpos : 0 < r := pos_iff_ne_zero.mpr hr
  have hrR : (r : ℝ) ≤ R :=
    (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hA.ne).mpr hrA |>.trans
      (le_max_right _ _)
  have htend : Tendsto dyadic atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ k : ℕ, dyadic (N + k) ≤ (r : ℝ) := by
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (show (0 : ℝ) < r from hrpos))).exists
    exact ⟨k, hk.le.trans' (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))⟩
  set k := Nat.find hex with hkdef
  have hk : dyadic (N + k) ≤ (r : ℝ) := Nat.find_spec hex
  have hrsmall : (r : ℝ) ≤ K * dyadic (N + k) := by
    cases he : k with
    | zero =>
      have hprod := mul_le_mul_of_nonneg_right (le_max_right 2 (R / dyadic N)) (dyadic_pos N).le
      rw [div_mul_cancel₀ _ (dyadic_pos N).ne'] at hprod
      simpa only [he, add_zero] using hrR.trans hprod
    | succ j =>
      have hj : j < Nat.find hex := by rw [← hkdef, he]; omega
      have hmin := lt_of_not_ge (Nat.find_min hex hj)
      have heq : dyadic (N + j) = 2 * dyadic (N + k) := by
        rw [he, ← add_assoc]
        simp only [dyadic, pow_succ]
        ring
      rw [heq] at hmin
      have hmul : 2 * dyadic (N + k) ≤ K * dyadic (N + k) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (dyadic_pos _).le
      simpa only [he] using hmin.le.trans hmul
  have hrat : (dyadic (N + k))⁻¹ ≤ K / (r : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (dyadic_pos _) (show 0 < (r : ℝ) from hrpos)).mpr
    simpa using hrsmall
  have hcast : dyadicNN (N + k) ≤ r := NNReal.coe_le_coe.mp (by rwa [coe_dyadicNN])
  rw [inv_rpow_coe hrpos hd.le, ← ENNReal.ofReal_mul hc.le]
  calc
    _ ≤ (Metric.coveringNumber (dyadicNN (N + k)) A : ℝ≥0∞) := by
      exact_mod_cast Metric.coveringNumber_anti hcast (A := A)
    _ ≤ ENNReal.ofReal (C * dyadic (N + k) ^ (-d)) := hN _ (by omega)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow]
      have hrp := Real.rpow_le_rpow (inv_nonneg.mpr (dyadic_pos (N + k)).le) hrat hd.le
      rw [div_eq_mul_inv, Real.mul_rpow hK.le (by positivity)] at hrp
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hrp hC.le

private theorem range_coveringExponent_of_grid {f : DLoc} {T : ℝ≥0}
    (hzero : f.1 0 = 0) (hmono : Monotone f.1) {b d : ℝ} (hd : 0 < d) (hbd : b ≤ d)
    (hgrid : ∀ᶠ n : ℕ in atTop,
      visitedGridCount f T (dyadic n) ≤ ENNReal.ofReal (dyadic n ^ (-b))) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      Metric.HasCoveringExponent (closure (f.1 '' Icc 0 T)) c d := by
  let A := closure (f.1 '' Icc 0 T)
  have hA : A ⊆ Icc 0 (f.1 T) := closure_minimal (by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hzero ▸ hmono hu.1, hmono hu.2⟩) isClosed_Icc
  have hdiam : Metric.ediam A < ∞ := by
    apply (Metric.ediam_mono hA).trans_lt
    rw [Real.ediam_Icc]
    exact ENNReal.ofReal_lt_top
  apply coveringExponent_of_dyadic hdiam hd (C := 2 * (4 : ℝ) ^ d) (by positivity)
  filter_upwards [(tendsto_add_atTop_nat 2).eventually hgrid] with n hn
  have hp : 0 < dyadicNN (n + 2) := by dsimp [dyadicNN]; positivity
  have he : 4 * dyadicNN (n + 2) = dyadicNN n := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_dyadicNN, dyadic, pow_add]
    ring
  have hd₁ : dyadic (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbase : 0 < dyadic (n + 2) := dyadic_pos _
  have hpow : dyadic (n + 2) ^ (-b) ≤ dyadic (n + 2) ^ (-d) :=
    Real.rpow_le_rpow_of_exponent_ge hbase hd₁ (neg_le_neg hbd)
  have hpow₁ : 1 ≤ dyadic (n + 2) ^ (-d) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hbase hd₁ (neg_nonpos.mpr hd.le)
  have hcov := coveringNumber_le_visitedGridCount f T hmono hzero hp
  rw [he, coe_dyadicNN] at hcov
  calc
    _ ≤ visitedGridCount f T (dyadic (n + 2)) + 1 := hcov
    _ ≤ ENNReal.ofReal (dyadic (n + 2) ^ (-d)) + ENNReal.ofReal 1 :=
      add_le_add (hn.trans (ENNReal.ofReal_le_ofReal hpow)) (by simp)
    _ ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ d * dyadic n ^ (-d)) := by
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg hbase.le _) zero_le_one]
      apply ENNReal.ofReal_le_ofReal
      have he' : dyadic (n + 2) ^ (-d) = (4 : ℝ) ^ d * dyadic n ^ (-d) := by
        have hf : dyadic (n + 2) = dyadic n * (4 : ℝ)⁻¹ := by
          dsimp [dyadic]
          rw [pow_add]
          norm_num
        rw [hf, Real.mul_rpow (dyadic_pos _).le (by norm_num), Real.inv_rpow (by norm_num),
          Real.rpow_neg (show (0 : ℝ) ≤ 4 by norm_num) d, inv_inv, mul_comm]
      linarith

/-- Almost surely, all finite horizons admit every covering exponent above the index. -/
theorem ae_range_coveringExponent {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hind : HasIndepIncrements (fun t (f : DLoc) => f.1 t) P)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ)) :
    ∀ᵐ f : DLoc ∂P, ∀ t : ℝ≥0, ∀ d : ℝ, ρ < d →
      ∃ c : ℝ≥0∞, c ≠ ∞ ∧
        Metric.HasCoveringExponent (closure (f.1 '' Icc 0 t)) c d := by
  have hall : ∀ᵐ f : DLoc ∂P, ∀ (T : ℕ) (b : ℚ), ρ < (b : ℝ) →
      ∀ᶠ n : ℕ in atTop,
        visitedGridCount f (T : ℝ≥0) (dyadic n) ≤
          ENNReal.ofReal (dyadic n ^ (-(b : ℝ))) := by
    rw [ae_all_iff]
    intro T
    rw [ae_all_iff]
    intro b
    by_cases hb : ρ < (b : ℝ)
    · filter_upwards [ae_eventually_visitedGridCount_le hρ hκ hzero hmono hind hL
        (T : ℝ≥0) hb] with f hf _
      exact hf
    · exact ae_of_all _ fun _ h => (hb h).elim
  filter_upwards [hzero, hmono, hall] with f hf0 hfm hg t d hd
  obtain ⟨b, hb, hbd⟩ := exists_rat_btwn hd
  let T := ⌈(t : ℝ)⌉₊
  have htT : t ≤ (T : ℝ≥0) := by exact_mod_cast Nat.le_ceil (t : ℝ)
  obtain ⟨c, hc, hcov⟩ := range_coveringExponent_of_grid hf0 hfm (hρ.trans hd) hbd.le
    (hg T b hb)
  have hsub : closure (f.1 '' Icc 0 t) ⊆ closure (f.1 '' Icc 0 (T : ℝ≥0)) :=
    closure_mono (image_mono (Icc_subset_Icc_right htT))
  refine ⟨2 ^ d * c, ?_, hcov.subset hsub (hρ.trans hd).le⟩
  finiteness

end BGW.StableTrees.RecordRangeDimensionAux
