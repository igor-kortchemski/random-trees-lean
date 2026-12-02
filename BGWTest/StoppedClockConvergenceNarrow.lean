/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Probability.TimeChange.StoppedClockConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
/-!
# Narrow stopped-clock consumer
This consumer checks packaged evaluation and concrete J1 convergence and failure for moving steps,
exponential decays, and terminal steps. Fixtures use `c n = 1 / (n + 2)`, including independent
clocks, visible caps, positive cap equality, and zero input/output horizons.
-/
@[expose] public section
open Filter Set
open scoped ENNReal NNReal Topology
namespace BGW.Probability.TimeChange
open BGW.Skorokhod
private noncomputable def c (n : ℕ) : ℝ := 1 / (n + 2)
private lemma c_pos (n : ℕ) : 0 < c n := by
  dsimp [c]; positivity
private lemma c_lt_one (n : ℕ) : c n < 1 := by
  have hn : (2 : ℝ) ≤ n + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hden : (0 : ℝ) < n + 2 := by positivity
  dsimp [c]
  rw [div_lt_one hden]; linarith
private lemma tendsto_c : Tendsto c atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heq : c = fun n : ℕ => 1 / ((n : ℝ) + 1 + 1) := by
    funext n
    simp only [c]
    congr 1
    ring
  rw [heq]
  simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
private noncomputable def stepPath (a : ℝ≥0) (lo hi : ℝ) : DLoc :=
  ⟨fun s => if s < a then lo else hi, by
    constructor
    · intro s
      by_cases h : s < a
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with u hus hua
        change u < a at hua; simp [h, hua]
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with u hus; change s < u at hus
        simp [h, not_lt_of_ge ((le_of_not_gt h).trans hus.le)]
    · intro s
      by_cases h : s ≤ a
      · refine ⟨lo, ?_⟩
        apply tendsto_const_nhds.congr'; filter_upwards [self_mem_nhdsWithin] with u hus
        change u < s at hus; simp [hus.trans_le h]
      · refine ⟨hi, ?_⟩
        apply tendsto_const_nhds.congr'; filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h))] with u hus hau
        change a < u at hau; simp [not_lt_of_ge hau.le]⟩
private lemma stepPath_apply_of_lt {a s : ℝ≥0} {lo hi : ℝ} (h : s < a) :
    (stepPath a lo hi).1 s = lo := by
  simp [stepPath, h]
private lemma stepPath_apply_of_le {a s : ℝ≥0} {lo hi : ℝ} (h : a ≤ s) :
    (stepPath a lo hi).1 s = hi := by
  simp [stepPath, not_lt_of_ge h]
private lemma continuousAt_stepPath {a s : ℝ≥0} {lo hi : ℝ} (h : s ≠ a) :
    ContinuousAt (stepPath a lo hi).1 s := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · apply tendsto_const_nhds.congr'
    filter_upwards [Iio_mem_nhds hlt] with u hu; change u < a at hu
    simp [stepPath, hlt, hu]
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioi_mem_nhds hgt] with u hu; change a < u at hu
    simp [stepPath, not_lt_of_ge hgt.le, not_lt_of_ge hu.le]
private noncomputable def shiftedPath (x : DLoc) (d : ℝ) : DLoc :=
  ⟨fun s => x.1 s + d, x.2.add IsCadlag.const⟩
private lemma tendsto_restrict_shiftedPath (x : DLoc) (T : ℝ≥0) :
    Tendsto (fun n => DLoc.restrict T (shiftedPath x (c n))) atTop
      (𝓝 (DLoc.restrict T x)) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.2⟩⟩; apply Metric.tendsto_nhds.mpr
  intro ε hε; have hev := Metric.tendsto_nhds.mp tendsto_c ε hε
  filter_upwards [hev] with n hn; have hn' : c n < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (c_pos n)] using hn
  apply (dist_le_iSup_dist _ _).trans_lt; apply (ciSup_le fun t => ?_).trans_lt hn'
  simp only [DLoc.restrict, shiftedPath]; change dist (x.1 ⟨t, t.2.1⟩ + c n) (x.1 ⟨t, t.2.1⟩) ≤ c n
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (c_pos n)]
private abbrev horizonTwo : ℝ≥0 := 2
private noncomputable def jumpWarp (d : ℝ) (t : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) : ℝ :=
  (1 + d) * min (t : ℝ) 1 + (1 - d) * max ((t : ℝ) - 1) 0
private lemma jumpWarp_zero (d : ℝ) : jumpWarp d ⟨0, by norm_num, by norm_num⟩ = 0 := by
  norm_num [jumpWarp]
private lemma jumpWarp_two (d : ℝ) : jumpWarp d ⟨2, by norm_num, le_rfl⟩ = 2 := by
  norm_num [jumpWarp]
private lemma jumpWarp_one (d : ℝ) : jumpWarp d ⟨1, by norm_num, by norm_num⟩ = 1 + d := by
  norm_num [jumpWarp]
private lemma continuous_jumpWarp (d : ℝ) : Continuous (jumpWarp d) := by
  exact (continuous_const.mul (continuous_subtype_val.min continuous_const)).add
    (continuous_const.mul ((continuous_subtype_val.sub continuous_const).max continuous_const))
private lemma strictMono_jumpWarp {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    StrictMono (jumpWarp d) := by
  intro s t hst; have hstR : (s : ℝ) < t := hst
  have hs0 : (0 : ℝ) ≤ s := s.2.1; have ht2 : (t : ℝ) ≤ 2 := t.2.2
  by_cases ht : (t : ℝ) ≤ 1
  · have hs' : (s : ℝ) ≤ 1 := hstR.le.trans ht
    simp only [jumpWarp, min_eq_left ht, min_eq_left hs', 
      max_eq_right (by linarith : (t : ℝ) - 1 ≤ 0),
      max_eq_right (by linarith : (s : ℝ) - 1 ≤ 0)]
    nlinarith [mul_pos (by linarith : 0 < 1 + d) (sub_pos.mpr hstR)]
  · by_cases hs : (s : ℝ) ≤ 1
    · have ht1 : 1 < (t : ℝ) := lt_of_not_ge ht
      have hleft : jumpWarp d s ≤ 1 + d := by
        dsimp [jumpWarp]; simp only [min_eq_left hs, max_eq_right (by linarith : (s : ℝ) - 1 ≤ 0)]
        nlinarith
      have hright : 1 + d < jumpWarp d t := by
        dsimp [jumpWarp]
        simp only [min_eq_right ht1.le, max_eq_left (by linarith : 0 ≤ (t : ℝ) - 1)]
        nlinarith [mul_pos (by linarith : 0 < 1 - d) (by linarith : 0 < (t : ℝ) - 1)]
      exact hleft.trans_lt hright
    · have hs1 : 1 < (s : ℝ) := lt_of_not_ge hs
      have ht1 : 1 < (t : ℝ) := hs1.trans hstR
      simp only [jumpWarp, min_eq_right hs1.le, min_eq_right ht1.le,
        max_eq_left (by linarith : 0 ≤ (s : ℝ) - 1),
        max_eq_left (by linarith : 0 ≤ (t : ℝ) - 1)]
      nlinarith [mul_pos (by linarith : 0 < 1 - d) (sub_pos.mpr hstR)]
private noncomputable def jumpTimeChange (n : ℕ) : TimeChange (horizonTwo : ℝ) := by
  let d := c n
  let f : Set.Icc (0 : ℝ) (horizonTwo : ℝ) → Set.Icc (0 : ℝ) (horizonTwo : ℝ) := fun t =>
    ⟨jumpWarp d t, by
      constructor
      · have h := (strictMono_jumpWarp (c_pos n) (c_lt_one n)).monotone
          (show (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) ≤ t from t.2.1)
        simpa only [jumpWarp_zero] using h
      · have h := (strictMono_jumpWarp (c_pos n) (c_lt_one n)).monotone
          (show t ≤ (⟨2, by norm_num, le_rfl⟩ : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) from t.2.2)
        change jumpWarp d t ≤ (2 : ℝ)
        simpa only [d, jumpWarp_two] using h⟩
  have hf : StrictMono f := fun _ _ h => strictMono_jumpWarp (c_pos n) (c_lt_one n) h
  let _ : PreconnectedSpace (Set.Icc (0 : ℝ) (horizonTwo : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hsurj : Function.Surjective f := by
    intro y; have hy : (y : ℝ) ∈ Set.Icc
        (jumpWarp d ⟨0, by norm_num, by norm_num⟩)
        (jumpWarp d ⟨2, by norm_num, le_rfl⟩) := by
      rw [jumpWarp_zero, jumpWarp_two]; exact y.2
    obtain ⟨x, hx⟩ := intermediate_value_univ
      (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) (horizonTwo : ℝ))
      ⟨2, by norm_num, le_rfl⟩ (continuous_jumpWarp d) hy
    exact ⟨x, Subtype.ext hx⟩
  exact StrictMono.orderIsoOfSurjective f hf hsurj
private lemma jumpTimeChange_apply (n : ℕ) (t : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) :
    ((jumpTimeChange n t : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) : ℝ) = jumpWarp (c n) t := rfl
private noncomputable def jumpTime (n : ℕ) : ℝ≥0 :=
  ⟨1 + c n, by show 0 ≤ 1 + c n; linarith [c_pos n]⟩
private noncomputable def movingStep (n : ℕ) : DLoc := stepPath (jumpTime n) 0 1
private noncomputable def unitStep : DLoc := stepPath 1 0 1
private lemma jumpTimeChange_displacement (n : ℕ) (t : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) :
    |((jumpTimeChange n t : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) : ℝ) - t| ≤ c n := by
  have ht2 : (t : ℝ) ≤ 2 := by simpa [horizonTwo] using t.2.2
  rw [jumpTimeChange_apply]
  by_cases ht : (t : ℝ) ≤ 1
  · simp only [jumpWarp, min_eq_left ht,
      max_eq_right (by linarith : (t : ℝ) - 1 ≤ 0), mul_zero, add_zero]
    rw [show (1 + c n) * (t : ℝ) - t = c n * t by ring,
      abs_of_nonneg (mul_nonneg (c_pos n).le t.2.1)]
    have ht0 : (0 : ℝ) ≤ t := t.2.1; nlinarith [mul_nonneg (c_pos n).le (sub_nonneg.mpr ht)]
  · have ht1 : 1 < (t : ℝ) := lt_of_not_ge ht
    simp only [jumpWarp, min_eq_right ht1.le,
      max_eq_left (by linarith : 0 ≤ (t : ℝ) - 1)]
    rw [show (1 + c n) * 1 + (1 - c n) * ((t : ℝ) - 1) - t =
      c n * (2 - t) by ring,
      abs_of_nonneg (mul_nonneg (c_pos n).le (by linarith : 0 ≤ 2 - (t : ℝ)))]
    nlinarith [mul_nonneg (c_pos n).le (sub_nonneg.mpr ht1.le)]
private lemma jumpTimeChange_path (n : ℕ) (t : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) :
    DLoc.restrict horizonTwo (movingStep n) (jumpTimeChange n t) =
      DLoc.restrict horizonTwo unitStep t := by
  change (stepPath (jumpTime n) 0 1).1
    ⟨((jumpTimeChange n t : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) : ℝ),
      (jumpTimeChange n t).2.1⟩ = (stepPath 1 0 1).1 ⟨(t : ℝ), t.2.1⟩
  by_cases ht : (t : ℝ) < 1
  · have hlt : ((jumpTimeChange n t : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) : ℝ) < 1 + c n := by
      rw [jumpTimeChange_apply]; have h := strictMono_jumpWarp (c_pos n) (c_lt_one n)
        (show t < (⟨1, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) from ht)
      simpa only [jumpWarp_one] using h
    have hlt' : (⟨((jumpTimeChange n t : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) : ℝ),
        (jumpTimeChange n t).2.1⟩ : ℝ≥0) < jumpTime n := by exact_mod_cast hlt
    have ht' : (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) < 1 := by exact_mod_cast ht
    rw [stepPath_apply_of_lt hlt',
      stepPath_apply_of_lt (a := (1 : ℝ≥0)) (lo := 0) (hi := 1) ht']
  · have hle : 1 + c n ≤ ((jumpTimeChange n t : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) : ℝ) := by
      rw [jumpTimeChange_apply]; have h := (strictMono_jumpWarp (c_pos n) (c_lt_one n)).monotone
        (show (⟨1, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) (horizonTwo : ℝ)) ≤ t from
          le_of_not_gt ht)
      simpa only [jumpWarp_one] using h
    have hle' : jumpTime n ≤ (⟨((jumpTimeChange n t : Set.Icc (0 : ℝ)
        (horizonTwo : ℝ)) : ℝ), (jumpTimeChange n t).2.1⟩ : ℝ≥0) := by exact_mod_cast hle
    have ht' : (1 : ℝ≥0) ≤ ⟨(t : ℝ), t.2.1⟩ := by exact_mod_cast le_of_not_gt ht
    rw [stepPath_apply_of_le hle',
      stepPath_apply_of_le (a := (1 : ℝ≥0)) (lo := 0) (hi := 1) ht']
private lemma tendsto_movingStep :
    Tendsto (fun n => DLoc.restrict horizonTwo (movingStep n)) atTop
      (𝓝 (DLoc.restrict horizonTwo unitStep)) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) (horizonTwo : ℝ)) :=
    ⟨⟨0, le_rfl, horizonTwo.2⟩⟩
  apply tendsto_iff_exists_timeChange.mpr; refine ⟨jumpTimeChange, ?_, ?_⟩
  · apply squeeze_zero (fun n => ?_) (fun n => ?_) tendsto_c
    · exact displacement_nonneg (jumpTimeChange n) (by norm_num)
    · exact ciSup_le (jumpTimeChange_displacement n)
  · have hzero : ∀ n, (⨆ t, dist
        (DLoc.restrict horizonTwo (movingStep n) (jumpTimeChange n t))
        (DLoc.restrict horizonTwo unitStep t)) = 0 := by
      intro n; simp only [jumpTimeChange_path, dist_self]
      exact ciSup_const
    simp only [hzero]; exact tendsto_const_nhds
private lemma exponentialClock_eq_interval (γ : ℝ) (ξ : ℝ≥0 → ℝ) (u : ℝ≥0) :
    exponentialClock γ ξ u = ∫ s in 0..(u : ℝ), Real.exp (γ * ξ s.toNNReal) := by
  rw [exponentialClock]
  erw [← intervalIntegral.integral_of_le (μ := MeasureTheory.volume) u.2]
  rfl
private lemma exponentialClock_const (γ d : ℝ) (u : ℝ≥0) :
    exponentialClock γ (fun _ : ℝ≥0 => d) u = Real.exp (γ * d) * (u : ℝ) := by
  rw [exponentialClock_eq_interval]; simp [intervalIntegral.integral_const, smul_eq_mul]
  ring
private lemma exponentialClock_step_of_le {γ : ℝ} {a u : ℝ≥0} {lo hi : ℝ}
    (hu : u ≤ a) :
    exponentialClock γ (stepPath a lo hi).1 u = Real.exp (γ * lo) * (u : ℝ) := by
  rw [exponentialClock_eq_interval]
  calc
    (∫ s in 0..(u : ℝ), Real.exp (γ * (stepPath a lo hi).1 s.toNNReal)) =
        ∫ _s in 0..(u : ℝ), Real.exp (γ * lo) := by
      apply intervalIntegral.integral_congr_Ioo_of_le u.2; intro s hs
      have hsa : s.toNNReal < a := by
        have hreal : (s.toNNReal : ℝ) < a := by
          rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2.trans_le (by exact_mod_cast hu)
        exact_mod_cast hreal
      simp only [stepPath, hsa, ite_true]
    _ = Real.exp (γ * lo) * (u : ℝ) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
private lemma exponentialClock_step_of_ge {γ : ℝ} {a u : ℝ≥0} {lo hi : ℝ}
    (hu : a ≤ u) :
    exponentialClock γ (stepPath a lo hi).1 u =
      Real.exp (γ * lo) * (a : ℝ) + Real.exp (γ * hi) * ((u : ℝ) - a) := by
  have hloc : exponentialClockLocallyIntegrable γ (stepPath a lo hi).1 :=
    exponentialClockLocallyIntegrable_of_isCadlag (stepPath a lo hi).2
  have hint (v w : ℝ) : IntervalIntegrable
      (fun s : ℝ => Real.exp (γ * (stepPath a lo hi).1 s.toNNReal))
      MeasureTheory.volume v w :=
    (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  rw [exponentialClock_eq_interval]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (a : ℝ))
    (hint (a : ℝ) (u : ℝ))]
  have hfirst : (∫ s in 0..(a : ℝ), Real.exp (γ * (stepPath a lo hi).1 s.toNNReal)) =
      Real.exp (γ * lo) * (a : ℝ) := by
    calc
      (∫ s in 0..(a : ℝ), Real.exp (γ * (stepPath a lo hi).1 s.toNNReal)) =
          ∫ _s in 0..(a : ℝ), Real.exp (γ * lo) := by
        apply intervalIntegral.integral_congr_Ioo_of_le a.2; intro s hs
        have hsa : s.toNNReal < a := by
          have hreal : (s.toNNReal : ℝ) < a := by
            rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2
          exact_mod_cast hreal
        simp only [stepPath, hsa, ite_true]
      _ = Real.exp (γ * lo) * (a : ℝ) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hsecond : (∫ s in (a : ℝ)..(u : ℝ),
      Real.exp (γ * (stepPath a lo hi).1 s.toNNReal)) =
      Real.exp (γ * hi) * ((u : ℝ) - a) := by
    calc
      (∫ s in (a : ℝ)..(u : ℝ), Real.exp (γ * (stepPath a lo hi).1 s.toNNReal)) =
          ∫ _s in (a : ℝ)..(u : ℝ), Real.exp (γ * hi) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by exact_mod_cast hu); intro s hs
        have hsa : a ≤ s.toNNReal := by
          have hreal : (a : ℝ) ≤ s.toNNReal := by
            rw [Real.coe_toNNReal _ (a.2.trans hs.1.le)]; exact hs.1.le
          exact_mod_cast hreal
        simp only [stepPath, not_lt_of_ge hsa, ite_false]
      _ = Real.exp (γ * hi) * ((u : ℝ) - a) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hfirst, hsecond]
private lemma exponentialClock_unitStep_of_ge {γ : ℝ} {u : ℝ≥0} (hu : 1 ≤ u) :
    exponentialClock γ unitStep.1 u = 1 + Real.exp γ * ((u : ℝ) - 1) := by
  rw [unitStep, exponentialClock_step_of_ge hu]
  simp
private lemma unitStepLifetime {γ : ℝ} (hγ : 0 ≤ γ) :
    exponentialClockLifetime γ unitStep.1 = ⊤ := by
  rw [exponentialClockLifetime]; apply ENNReal.eq_top_of_forall_nnreal_le
  intro r; let u : ℝ≥0 := 1 + (r + 1)
  have hu : 1 ≤ u := by exact le_add_right (le_refl 1)
  have hexp : 1 ≤ Real.exp γ := Real.one_le_exp hγ; have hclock : exponentialClock γ unitStep.1 u =
      1 + Real.exp γ * ((r : ℝ) + 1) := by
    rw [exponentialClock_unitStep_of_ge hu]
    congr 2
    simp [u]
  have hbound : (r : ℝ) ≤ exponentialClock γ unitStep.1 u := by
    rw [hclock]; nlinarith [mul_nonneg (sub_nonneg.mpr hexp) (show (0 : ℝ) ≤ r + 1 by positivity)]
  calc
    (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := by simp
    _ ≤ ENNReal.ofReal (exponentialClock γ unitStep.1 u) := ENNReal.ofReal_le_ofReal hbound
    _ ≤ ⨆ v : ℝ≥0, ENNReal.ofReal (exponentialClock γ unitStep.1 v) :=
      le_iSup (fun v : ℝ≥0 => ENNReal.ofReal (exponentialClock γ unitStep.1 v)) u
private lemma boundedInverse_clock {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hξ : exponentialClockLocallyIntegrable γ ξ) {T u : ℝ≥0} (hu : u ≤ T) :
    boundedExponentialClockInverse γ ξ T (exponentialClock γ ξ u) = u := by
  rw [boundedExponentialClockInverse, exponentialClockInverse_clock hξ,
    min_eq_left (ENNReal.coe_le_coe.mpr hu), ENNReal.toNNReal_coe]
private lemma boundedInverse_of_eq {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hξ : exponentialClockLocallyIntegrable γ ξ) {T u : ℝ≥0} {t : ℝ}
    (hu : u ≤ T) (hclock : exponentialClock γ ξ u = t) :
    boundedExponentialClockInverse γ ξ T t = u := by
  calc
    boundedExponentialClockInverse γ ξ T t =
        boundedExponentialClockInverse γ ξ T (exponentialClock γ ξ u) :=
      congrArg (boundedExponentialClockInverse γ ξ T) hclock.symm
    _ = u := boundedInverse_clock hξ hu
private noncomputable def decayPath : DLoc :=
  ⟨fun s => -(s : ℝ), (continuous_neg.comp continuous_subtype_val).isCadlag⟩
private lemma exponentialClock_decayShift (d : ℝ) (u : ℝ≥0) :
    exponentialClock 1 (shiftedPath decayPath d).1 u =
      Real.exp d * (1 - Real.exp (-(u : ℝ))) := by
  rw [exponentialClock_eq_interval]
  calc
    (∫ s in 0..(u : ℝ),
        Real.exp (1 * (shiftedPath decayPath d).1 s.toNNReal)) =
        ∫ s in 0..(u : ℝ), Real.exp d * Real.exp (-s) := by
      apply intervalIntegral.integral_congr; intro s hs
      have hs0 : 0 ≤ s := by
        rcases mem_uIcc.mp hs with h | h
        · exact h.1
        · exact u.2.trans h.1
      simp only [shiftedPath, decayPath, Real.coe_toNNReal _ hs0, one_mul]; rw [← Real.exp_add]
      congr 1
      ring
    _ = Real.exp d * ∫ s in 0..(u : ℝ), Real.exp (-s) := by
      rw [intervalIntegral.integral_const_mul]
    _ = Real.exp d * (1 - Real.exp (-(u : ℝ))) := by
      rw [intervalIntegral.integral_comp_neg, integral_exp]
      simp
private noncomputable def stepHit (a : ℝ≥0) : ℝ≥0 :=
  a + Real.toNNReal ((2 - (a : ℝ)) / Real.exp 2)
private lemma le_stepHit (a : ℝ≥0) : a ≤ stepHit a := by
  exact le_add_right (le_refl a)
private lemma stepHit_coe {a : ℝ≥0} (ha : a ≤ 2) :
    (stepHit a : ℝ) = (a : ℝ) + (2 - a) / Real.exp 2 := by
  simp only [stepHit, NNReal.coe_add]; rw [Real.coe_toNNReal]
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast ha)) (Real.exp_pos 2).le
private lemma stepHit_le {a : ℝ≥0} (ha : a ≤ 2) : stepHit a ≤ 2 := by
  rw [← NNReal.coe_le_coe]; change (stepHit a : ℝ) ≤ (2 : ℝ)
  rw [stepHit_coe ha]; have hexp : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hq : (2 - (a : ℝ)) / Real.exp 2 ≤ 2 - a := by
    apply (div_le_iff₀ (Real.exp_pos 2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hexp) (sub_nonneg.mpr (by exact_mod_cast ha :
      (a : ℝ) ≤ 2))]
  have haR : (a : ℝ) ≤ 2 := by exact_mod_cast ha
  linarith
private lemma exponentialClock_stepHit {a : ℝ≥0} (ha : a ≤ 2) :
    exponentialClock 2 (stepPath a 0 1).1 (stepHit a) = 2 := by
  rw [exponentialClock_step_of_ge (le_stepHit a), stepHit_coe ha]
  simp only [mul_zero, Real.exp_zero, one_mul]; have h := Real.exp_ne_zero 2
  field_simp; ring
private lemma boundedInverse_stepHit {a T : ℝ≥0} (ha : a ≤ 2) (hT : stepHit a ≤ T) :
    boundedExponentialClockInverse 2 (stepPath a 0 1).1 T 2 = stepHit a := by
  have hξ : exponentialClockLocallyIntegrable 2 (stepPath a 0 1).1 :=
    exponentialClockLocallyIntegrable_of_isCadlag (stepPath a 0 1).2
  exact boundedInverse_of_eq hξ hT (exponentialClock_stepHit ha)
private lemma jumpTime_le_two (n : ℕ) : jumpTime n ≤ 2 := by
  rw [← NNReal.coe_le_coe]; change 1 + c n ≤ 2
  linarith [c_lt_one n]
private lemma one_lt_jumpTime (n : ℕ) : 1 < jumpTime n := by
  rw [← NNReal.coe_lt_coe]; change (1 : ℝ) < 1 + c n
  linarith [c_pos n]
private lemma boundedInverse_step_one {a : ℝ≥0} (ha : 1 ≤ a) :
    boundedExponentialClockInverse 2 (stepPath a 0 1).1 horizonTwo 1 = 1 := by
  apply boundedInverse_of_eq
    (exponentialClockLocallyIntegrable_of_isCadlag (stepPath a 0 1).2)
    (by norm_num [horizonTwo])
  rw [exponentialClock_step_of_le ha]
  simp
private lemma stepHit_limit_ne_one : stepHit 1 ≠ 1 := by
  intro h; have heq := congrArg (fun u : ℝ≥0 => (u : ℝ)) h
  rw [stepHit_coe (by norm_num)] at heq; have he : 0 < (2 - (1 : ℝ)) / Real.exp 2 := by
    positivity
  norm_num at heq
private lemma tendsto_movingStopped_two :
    Tendsto (fun n => stoppedExpPath (movingStep n) 2 (movingStep n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (movingStep n).2) horizonTwo 2) atTop
      (𝓝 (stoppedExpPath unitStep 2 unitStep.1
        (exponentialClockLocallyIntegrable_of_isCadlag unitStep.2) horizonTwo 2)) := by
  apply tendsto_stoppedExponentialTimeChange_of_j1 horizonTwo (by norm_num) tendsto_movingStep
  · rw [unitStepLifetime (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  · intro _ _
    change ContinuousAt (stepPath 1 0 1).1
      (boundedExponentialClockInverse 2 (stepPath 1 0 1).1 horizonTwo 2)
    rw [boundedInverse_stepHit (show (1 : ℝ≥0) ≤ 2 by norm_num)
      (stepHit_le (show (1 : ℝ≥0) ≤ 2 by norm_num))]
    exact continuousAt_stepPath stepHit_limit_ne_one
  · intro _ heq
    have hclock : exponentialClock 2 unitStep.1 horizonTwo = 1 + Real.exp 2 := by
      rw [horizonTwo, exponentialClock_unitStep_of_ge (by norm_num)]; norm_num
    rw [hclock] at heq; have he : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
private lemma movingStopped_two_value (n : ℕ) :
    stoppedExpPath (movingStep n) 2 (movingStep n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (movingStep n).2) horizonTwo 2
      ⟨2, by norm_num, le_rfl⟩ = Real.exp 1 := by
  rw [stoppedExpPath_apply]; change Real.exp ((stepPath (jumpTime n) 0 1).1
    (boundedExponentialClockInverse 2 (stepPath (jumpTime n) 0 1).1 horizonTwo 2)) = Real.exp 1
  rw [boundedInverse_stepHit (jumpTime_le_two n) (stepHit_le (jumpTime_le_two n))]
  rw [stepPath_apply_of_le (le_stepHit (jumpTime n))]
private lemma movingStep_clock_slope (n : ℕ) {u : ℝ≥0} (hu : jumpTime n ≤ u) :
    exponentialClock 2 (movingStep n).1 u =
      (jumpTime n : ℝ) + Real.exp 2 * ((u : ℝ) - jumpTime n) := by
  rw [movingStep, exponentialClock_step_of_ge hu]
  simp
private lemma movingStep_cap_clock (n : ℕ) :
    exponentialClock 2 (movingStep n).1 (jumpTime n) = (jumpTime n : ℝ) := by
  rw [movingStep, exponentialClock_step_of_le le_rfl]
  simp
private lemma movingStopped_one_value (n : ℕ) :
    stoppedExpPath (movingStep n) 2 (movingStep n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (movingStep n).2) horizonTwo 1
      ⟨1, by norm_num, le_rfl⟩ = 1 := by
  rw [stoppedExpPath_apply]; change Real.exp ((stepPath (jumpTime n) 0 1).1
    (boundedExponentialClockInverse 2 (stepPath (jumpTime n) 0 1).1 horizonTwo 1)) = 1
  rw [boundedInverse_step_one (one_lt_jumpTime n).le]; rw [stepPath_apply_of_lt (one_lt_jumpTime n)]
  simp
private lemma unitStopped_one_value :
    stoppedExpPath unitStep 2 unitStep.1
      (exponentialClockLocallyIntegrable_of_isCadlag unitStep.2) horizonTwo 1
      ⟨1, by norm_num, le_rfl⟩ = Real.exp 1 := by
  rw [stoppedExpPath_apply]; change Real.exp ((stepPath 1 0 1).1
    (boundedExponentialClockInverse 2 (stepPath 1 0 1).1 horizonTwo 1)) = Real.exp 1
  rw [boundedInverse_step_one (le_refl (1 : ℝ≥0))]; rw [stepPath_apply_of_le (le_refl (1 : ℝ≥0))]
private lemma not_tendsto_of_right_values {H : ℝ} (hH : 0 ≤ H)
    {u : ℕ → D H ℝ} {f : D H ℝ}
    (hvalues : Tendsto (fun n => u n ⟨H, hH, le_rfl⟩) atTop (𝓝 1))
    (hflim : f ⟨H, hH, le_rfl⟩ = Real.exp 1) :
    ¬Tendsto u atTop (𝓝 f) := by
  intro h; have heval := (lipschitzWith_one_eval_right hH).continuous.continuousAt.tendsto.comp h
  rw [hflim] at heval; have heq := tendsto_nhds_unique heval hvalues
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num); linarith
private lemma not_tendsto_movingStopped_one :
    ¬Tendsto (fun n => stoppedExpPath (movingStep n) 2 (movingStep n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (movingStep n).2) horizonTwo 1) atTop
      (𝓝 (stoppedExpPath unitStep 2 unitStep.1
        (exponentialClockLocallyIntegrable_of_isCadlag unitStep.2) horizonTwo 1)) := by
  apply not_tendsto_of_right_values (by norm_num)
  · simp only [movingStopped_one_value]
    exact tendsto_const_nhds
  · exact unitStopped_one_value
private noncomputable def decayFamily (n : ℕ) : DLoc := shiftedPath decayPath (c n)
private noncomputable def decayHit (r : ℝ) : ℝ≥0 := Real.toNNReal (-Real.log (1 - r))
private lemma decayHit_coe {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (decayHit r : ℝ) = -Real.log (1 - r) := by
  apply Real.coe_toNNReal; exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
private lemma exponentialClock_decayPath (u : ℝ≥0) :
    exponentialClock 1 decayPath.1 u = 1 - Real.exp (-(u : ℝ)) := by
  simpa only [shiftedPath, add_zero, Real.exp_zero, one_mul] using
    exponentialClock_decayShift 0 u
private lemma exponentialClock_decayHit {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    exponentialClock 1 decayPath.1 (decayHit r) = r := by
  rw [exponentialClock_decayPath, decayHit_coe hr0 hr1, neg_neg, Real.exp_log (by linarith)]; ring
private lemma decayLifetime : exponentialClockLifetime 1 decayPath.1 = 1 := by
  rw [exponentialClockLifetime]; apply le_antisymm
  · refine iSup_le fun u => ?_
    calc
      ENNReal.ofReal (exponentialClock 1 decayPath.1 u) ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal; rw [exponentialClock_decayPath]
        linarith [Real.exp_pos (-(u : ℝ))]
      _ = 1 := by simp
  · refine le_of_forall_lt fun a ha => ?_
    have hane : a ≠ ⊤ := ne_top_of_lt (ha.trans_le le_top)
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg; have ha1 : a.toReal < 1 := by
      simpa using ((ENNReal.toReal_lt_toReal hane (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr ha)
    obtain ⟨r, har, hr1⟩ := exists_between ha1; have hr0 : 0 ≤ r := ha0.trans har.le
    calc
      a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hane).symm
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff (ha0.trans_lt har)).mpr har
      _ = ENNReal.ofReal (exponentialClock 1 decayPath.1 (decayHit r)) := by
        rw [exponentialClock_decayHit hr0 hr1]
      _ ≤ ⨆ u : ℝ≥0, ENNReal.ofReal (exponentialClock 1 decayPath.1 u) :=
        le_iSup (fun u => ENNReal.ofReal (exponentialClock 1 decayPath.1 u)) (decayHit r)
private lemma decayBelowLifetime {r : ℝ} (hr : r < 1) :
    ENNReal.ofReal r < exponentialClockLifetime 1 decayPath.1 := by
  rw [decayLifetime]
  simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr
private lemma decayShift_clock_two_gt_half (n : ℕ) :
    1 / 2 < exponentialClock 1 (decayFamily n).1 horizonTwo := by
  rw [decayFamily, horizonTwo, exponentialClock_decayShift]
  have hec : 1 ≤ Real.exp (c n) := Real.one_le_exp (c_pos n).le
  have he2 : Real.exp (-2) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div]; apply one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
    linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)]
  have hpos : 0 ≤ 1 - Real.exp (-2) := by linarith
  change 1 / 2 < Real.exp (c n) * (1 - Real.exp (-2))
  nlinarith [mul_nonneg (sub_nonneg.mpr hec) hpos]
private noncomputable def decayShiftHit (d t : ℝ) : ℝ≥0 :=
  Real.toNNReal (-Real.log (1 - Real.exp (-d) * t))
private lemma decayShiftHit_coe {d t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : Real.exp (-d) * t < 1) :
    (decayShiftHit d t : ℝ) = -Real.log (1 - Real.exp (-d) * t) := by
  apply Real.coe_toNNReal; apply neg_nonneg.mpr
  apply Real.log_nonpos (by linarith) (by linarith [mul_nonneg (Real.exp_pos (-d)).le ht0])
private lemma exponentialClock_decayShiftHit {d t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : Real.exp (-d) * t < 1) :
    exponentialClock 1 (shiftedPath decayPath d).1 (decayShiftHit d t) = t := by
  rw [exponentialClock_decayShift, decayShiftHit_coe ht0 ht1, neg_neg,
    Real.exp_log (by linarith)]
  calc
    Real.exp d * (1 - (1 - Real.exp (-d) * t)) =
        (Real.exp d * Real.exp (-d)) * t := by ring
    _ = t := by rw [← Real.exp_add]; simp
private lemma decayShiftHit_le_two (n : ℕ) :
    decayShiftHit (c n) (1 / 2) ≤ horizonTwo := by
  apply le_of_not_gt; intro h
  have hstrict := strictMono_exponentialClock (γ := (1 : ℝ))
    (exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2) h
  have hhit : exponentialClock 1 (decayFamily n).1 (decayShiftHit (c n) (1 / 2)) = 1 / 2 := by
    apply exponentialClock_decayShiftHit (by norm_num)
    have he : Real.exp (-c n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [c_pos n])
    nlinarith [Real.exp_pos (-c n)]
  change exponentialClock 1 (decayFamily n).1 (decayShiftHit (c n) (1 / 2)) = 1 / 2 at hhit
  rw [hhit] at hstrict; exact (not_lt_of_ge (decayShift_clock_two_gt_half n).le) hstrict
private lemma decayLimitHit_le_two : decayShiftHit 0 (1 / 2) ≤ horizonTwo := by
  apply le_of_not_gt; intro h
  have hstrict := strictMono_exponentialClock (γ := (1 : ℝ))
    (exponentialClockLocallyIntegrable_of_isCadlag decayPath.2) h
  have hhit : exponentialClock 1 decayPath.1 (decayShiftHit 0 (1 / 2)) = 1 / 2 := by
    simpa only [shiftedPath, add_zero] using
      exponentialClock_decayShiftHit (d := 0) (t := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have hgt : 1 / 2 < exponentialClock 1 decayPath.1 horizonTwo := by
    rw [horizonTwo, exponentialClock_decayPath]; have he2 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, ← one_div]; apply one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
      linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)]
    norm_num only; change 1 / 2 < 1 - Real.exp (-2)
    linarith
  rw [hhit] at hstrict; linarith
private lemma decay_inverse_half :
    boundedExponentialClockInverse 1 decayPath.1 horizonTwo (1 / 2) =
      Real.toNNReal (-Real.log (1 / 2)) := by
  have hb : boundedExponentialClockInverse 1 decayPath.1 horizonTwo (1 / 2) =
      decayShiftHit 0 (1 / 2) := by
    apply boundedInverse_of_eq
      (exponentialClockLocallyIntegrable_of_isCadlag decayPath.2)
    · exact decayLimitHit_le_two
    · simpa only [decayShiftHit, shiftedPath, add_zero, Real.exp_zero, one_mul] using
        exponentialClock_decayShiftHit (d := 0) (t := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  rw [hb]; norm_num [decayShiftHit]
private lemma decayFamilyStopped_half (n : ℕ) :
    stoppedExpPath (decayFamily n) 1 (decayFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2) horizonTwo (1 / 2)
      ⟨1 / 2, by norm_num, le_rfl⟩ = Real.exp (c n) - 1 / 2 := by
  rw [stoppedExpPath_self_apply, stoppedExponentialTimeChange]
  have hb : boundedExponentialClockInverse 1 (decayFamily n).1 horizonTwo (1 / 2) =
      decayShiftHit (c n) (1 / 2) := by
    apply boundedInverse_of_eq
      (exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2)
      (decayShiftHit_le_two n)
    apply exponentialClock_decayShiftHit (by norm_num)
    have he : Real.exp (-c n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [c_pos n])
    nlinarith [Real.exp_pos (-c n)]
  rw [hb]; change Real.exp (-(decayShiftHit (c n) (1 / 2) : ℝ) + c n) = Real.exp (c n) - 1 / 2
  have ht1 : Real.exp (-c n) * (1 / 2) < 1 := by
    have he : Real.exp (-c n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [c_pos n])
    nlinarith [Real.exp_pos (-c n)]
  rw [decayShiftHit_coe (by norm_num) ht1, neg_neg, Real.exp_add, Real.exp_log (by
    have he : 0 ≤ Real.exp (-c n) * (1 / 2) := by positivity
    linarith)]
  calc
    (1 - Real.exp (-c n) * (1 / 2)) * Real.exp (c n) =
        Real.exp (c n) - (Real.exp (-c n) * Real.exp (c n)) * (1 / 2) := by ring
    _ = Real.exp (c n) - 1 / 2 := by rw [← Real.exp_add]; simp
private lemma decayFamilyStopped_limit :
    Tendsto (fun n => Real.exp (c n) - (1 : ℝ) / 2) atTop (𝓝 (1 - 1 / 2)) := by
  have he : Tendsto (fun n => Real.exp (c n)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp tendsto_c
    change Tendsto (fun n => Real.exp (c n)) atTop (𝓝 (Real.exp 0)) at h
    simpa using h
  exact he.sub_const (1 / 2)
private lemma tendsto_decayFamilyStopped :
    Tendsto (fun n => stoppedExpPath (decayFamily n) 1 (decayFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2) horizonTwo (1 / 2)) atTop
      (𝓝 (stoppedExpPath decayPath 1 decayPath.1
        (exponentialClockLocallyIntegrable_of_isCadlag decayPath.2) horizonTwo (1 / 2))) := by
  apply tendsto_stoppedExponentialTimeChange_of_j1 horizonTwo (by norm_num)
    (tendsto_restrict_shiftedPath decayPath horizonTwo)
  · exact decayBelowLifetime (r := (1 : ℝ) / 2) (by norm_num)
  · intro _ _
    exact (continuous_neg.comp continuous_subtype_val).continuousAt
  · intro _ _
    exact (continuous_neg.comp continuous_subtype_val).continuousWithinAt
private noncomputable def zeroDLoc : DLoc := ⟨fun _ => 0, IsCadlag.const⟩
private lemma exponentialClock_shiftedZero (d : ℝ) (u : ℝ≥0) :
    exponentialClock 1 (shiftedPath zeroDLoc d).1 u = Real.exp d * (u : ℝ) := by
  simpa only [shiftedPath, zeroDLoc, zero_add, one_mul] using exponentialClock_const 1 d u
private noncomputable def constantHit (d t : ℝ) : ℝ≥0 := Real.toNNReal (Real.exp (-d) * t)
private lemma constantHit_coe {d t : ℝ} (ht : 0 ≤ t) :
    (constantHit d t : ℝ) = Real.exp (-d) * t := by
  exact Real.coe_toNNReal _ (mul_nonneg (Real.exp_pos _).le ht)
private lemma exponentialClock_constantHit {d t : ℝ} (ht : 0 ≤ t) :
    exponentialClock 1 (shiftedPath zeroDLoc d).1 (constantHit d t) = t := by
  rw [exponentialClock_shiftedZero, constantHit_coe ht]
  calc
    Real.exp d * (Real.exp (-d) * t) = (Real.exp d * Real.exp (-d)) * t := by ring
    _ = t := by rw [← Real.exp_add]; simp
private lemma decayIndependent_convergence :
    Tendsto (fun n => stoppedExpPath decayPath 1 (decayFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2)
      horizonTwo (1 / 2)) atTop
      (𝓝 (stoppedExpPath decayPath 1 decayPath.1
        (exponentialClockLocallyIntegrable_of_isCadlag decayPath.2) horizonTwo (1 / 2))) := by
  apply tendsto_stoppedExpPath_of_clockConvergence horizonTwo (by norm_num)
    (fun n => exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2)
    (exponentialClockLocallyIntegrable_of_isCadlag decayPath.2) tendsto_const_nhds
    (tendstoUniformlyOn_exponentialClock_of_j1 horizonTwo
      (tendsto_restrict_shiftedPath decayPath horizonTwo))
  · exact decayBelowLifetime (r := (1 : ℝ) / 2) (by norm_num)
  · intro _ _
    exact (continuous_neg.comp continuous_subtype_val).continuousAt
  · intro _ _
    exact (continuous_neg.comp continuous_subtype_val).continuousWithinAt
private lemma decayIndependentStopped_value (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (htH : t ≤ 1 / 2) (ht1 : Real.exp (-c n) * t < 1)
    (hT : decayShiftHit (c n) t ≤ horizonTwo) :
    stoppedExpPath decayPath 1 (decayFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2)
      horizonTwo (1 / 2) ⟨t, ht0, htH⟩ = 1 - Real.exp (-c n) * t := by
  rw [stoppedExpPath_apply]; have hb : boundedExponentialClockInverse 1 (decayFamily n).1
      horizonTwo t = decayShiftHit (c n) t := by
    exact boundedInverse_of_eq
      (exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2)
      hT (exponentialClock_decayShiftHit ht0 ht1)
  rw [hb]; change Real.exp (-(decayShiftHit (c n) t : ℝ)) = _
  rw [decayShiftHit_coe ht0 ht1, neg_neg, Real.exp_log (by
    have hq : 0 ≤ Real.exp (-c n) * t := mul_nonneg (Real.exp_pos _).le ht0; linarith)]
private lemma decayIndependentStopped_limit {t : ℝ} :
    Tendsto (fun n => 1 - Real.exp (-c n) * t) atTop (𝓝 (1 - t)) := by
  have he : Tendsto (fun n => Real.exp (-c n)) atTop (𝓝 1) := by
    have hcneg : Tendsto (fun n => -c n) atTop (𝓝 0) := by simpa using tendsto_c.neg
    have h := (Real.continuous_exp.tendsto 0).comp hcneg
    change Tendsto (fun n => Real.exp (-c n)) atTop (𝓝 (Real.exp 0)) at h
    simpa using h
  simpa only [one_mul] using tendsto_const_nhds.sub (he.mul_const t)
private lemma c_le_half (n : ℕ) : c n ≤ 1 / 2 := by
  have hn : (2 : ℝ) ≤ n + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hden : (0 : ℝ) < n + 2 := by positivity
  dsimp [c]
  apply (div_le_iff₀ hden).mpr; linarith
private lemma exp_c_le_two (n : ℕ) : Real.exp (c n) ≤ 2 := by
  calc
    Real.exp (c n) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (c_le_half n)
    _ = Real.sqrt (Real.exp 1) := Real.exp_half 1
    _ ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith [Real.exp_one_lt_three]
private lemma boundedInverse_of_nonpos {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hξ : exponentialClockLocallyIntegrable γ ξ) (T : ℝ≥0) {t : ℝ} (ht : t ≤ 0) :
    boundedExponentialClockInverse γ ξ T t = 0 := by
  rw [boundedExponentialClockInverse, exponentialClockInverse_of_nonpos hξ ht]
  simp
private lemma boundedInverse_of_clock_le {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hξ : exponentialClockLocallyIntegrable γ ξ) (T : ℝ≥0) {t : ℝ}
    (ht : exponentialClock γ ξ T ≤ t) :
    boundedExponentialClockInverse γ ξ T t = T := by
  have hle : (T : ℝ≥0∞) ≤ exponentialClockInverse γ ξ t := by
    apply le_of_not_gt; intro hlt
    have ht' := (exponentialClockInverse_le_coe_iff hξ T t).mp hlt.le
    have heq : t = exponentialClock γ ξ T := le_antisymm ht' ht
    have heq' : exponentialClockInverse γ ξ t = (T : ℝ≥0∞) := by
      rw [heq, exponentialClockInverse_clock hξ]
    exact (ne_of_lt hlt) heq'
  rw [boundedExponentialClockInverse, min_eq_right hle, ENNReal.toNNReal_coe]
private noncomputable def terminalFamily (n : ℕ) : DLoc :=
  stepPath 1 (c n) (1 + c n)
private lemma terminalFamily_eq_shifted (n : ℕ) :
    terminalFamily n = shiftedPath unitStep (c n) := by
  apply Subtype.ext
  funext s
  by_cases h : s < 1 <;> simp [terminalFamily, shiftedPath, unitStep, stepPath, h]
private lemma tendsto_terminalFamily :
    Tendsto (fun n => DLoc.restrict 1 (terminalFamily n)) atTop
      (𝓝 (DLoc.restrict 1 unitStep)) := by
  simpa only [terminalFamily_eq_shifted] using tendsto_restrict_shiftedPath unitStep 1
private lemma exponentialClock_terminal_of_le (n : ℕ) {u : ℝ≥0} (hu : u ≤ 1) :
    exponentialClock 1 (terminalFamily n).1 u = Real.exp (c n) * (u : ℝ) := by
  rw [terminalFamily, exponentialClock_step_of_le hu]
  simp
private lemma exponentialClock_terminal_one (n : ℕ) :
    exponentialClock 1 (terminalFamily n).1 1 = Real.exp (c n) := by
  rw [exponentialClock_terminal_of_le n le_rfl]
  simp
private lemma exponentialClock_unit_one :
    exponentialClock 1 unitStep.1 1 = 1 := by
  rw [unitStep, exponentialClock_step_of_le le_rfl]
  simp
private lemma constantHit_lt_one (n : ℕ) : constantHit (c n) 1 < 1 := by
  rw [← NNReal.coe_lt_coe, constantHit_coe (by norm_num)]; norm_num
  exact c_pos n
private lemma boundedInverse_terminal_one (n : ℕ) :
    boundedExponentialClockInverse 1 (stepPath 1 (c n) (1 + c n)).1 1 1 =
      constantHit (c n) 1 := by
  apply boundedInverse_of_eq
    (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2)
    (constantHit_lt_one n).le
  rw [exponentialClock_terminal_of_le n (constantHit_lt_one n).le, constantHit_coe (by norm_num)]
  norm_num; rw [← Real.exp_add]
  simp
private lemma terminalStopped_one_value (n : ℕ) :
    stoppedExpPath (terminalFamily n) 1 (terminalFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2) 1 1
      ⟨1, by norm_num, le_rfl⟩ = Real.exp (c n) := by
  rw [stoppedExpPath_apply]; change Real.exp ((stepPath 1 (c n) (1 + c n)).1
    (boundedExponentialClockInverse 1 (stepPath 1 (c n) (1 + c n)).1 1 1)) = Real.exp (c n)
  rw [boundedInverse_terminal_one, stepPath_apply_of_lt (constantHit_lt_one n)]
private lemma unitStopped_one_value_gamma_one :
    stoppedExpPath unitStep 1 unitStep.1
      (exponentialClockLocallyIntegrable_of_isCadlag unitStep.2) 1 1
      ⟨1, by norm_num, le_rfl⟩ = Real.exp 1 := by
  rw [stoppedExpPath_apply]; change Real.exp ((stepPath 1 0 1).1
    (boundedExponentialClockInverse 1 (stepPath 1 0 1).1 1 1)) = Real.exp 1
  have hb : boundedExponentialClockInverse 1 (stepPath 1 0 1).1 1 1 = 1 := by
    apply boundedInverse_of_eq (exponentialClockLocallyIntegrable_of_isCadlag unitStep.2) le_rfl
    simpa [unitStep] using exponentialClock_unit_one
  rw [hb, stepPath_apply_of_le (le_refl (1 : ℝ≥0))]
private lemma tendsto_exp_c : Tendsto (fun n => Real.exp (c n)) atTop (𝓝 1) := by
  have h := (Real.continuous_exp.tendsto 0).comp tendsto_c
  change Tendsto (fun n => Real.exp (c n)) atTop (𝓝 (Real.exp 0)) at h
  simpa using h
private lemma not_tendsto_terminalStopped_one :
    ¬Tendsto (fun n => stoppedExpPath (terminalFamily n) 1 (terminalFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2) 1 1) atTop
      (𝓝 (stoppedExpPath unitStep 1 unitStep.1
        (exponentialClockLocallyIntegrable_of_isCadlag unitStep.2) 1 1)) := by
  apply not_tendsto_of_right_values (by norm_num)
  · simpa only [terminalStopped_one_value] using tendsto_exp_c
  · exact unitStopped_one_value_gamma_one
private lemma terminalStopped_cap_value (n : ℕ) :
    stoppedExpPath (terminalFamily n) 1 (terminalFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2) 1 2
      ⟨Real.exp (c n), by positivity, exp_c_le_two n⟩ = Real.exp (1 + c n) := by
  rw [stoppedExpPath_apply]; change Real.exp ((stepPath 1 (c n) (1 + c n)).1
    (boundedExponentialClockInverse 1 (stepPath 1 (c n) (1 + c n)).1 1 (Real.exp (c n)))) = _
  have hb : boundedExponentialClockInverse 1 (stepPath 1 (c n) (1 + c n)).1 1
      (Real.exp (c n)) = 1 := by
    apply boundedInverse_of_eq (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2)
      le_rfl (exponentialClock_terminal_one n)
  rw [hb, stepPath_apply_of_le (le_refl (1 : ℝ≥0))]
private lemma terminalStopped_two_value (n : ℕ) :
    stoppedExpPath (terminalFamily n) 1 (terminalFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2) 1 2
      ⟨2, by norm_num, le_rfl⟩ = Real.exp (1 + c n) := by
  rw [stoppedExpPath_apply]
  have hb : boundedExponentialClockInverse 1 (terminalFamily n).1 1 2 = 1 := by
    apply boundedInverse_of_clock_le
      (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2)
    rw [show (1 : ℝ≥0) = 1 from rfl, exponentialClock_terminal_one]; exact (exp_c_le_two n)
  rw [hb]; change Real.exp ((stepPath 1 (c n) (1 + c n)).1 1) = _
  rw [stepPath_apply_of_le (le_refl (1 : ℝ≥0))]
private lemma tendsto_terminalStopped_two :
    Tendsto (fun n => stoppedExpPath (terminalFamily n) 1 (terminalFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2) 1 2) atTop
      (𝓝 (stoppedExpPath unitStep 1 unitStep.1
        (exponentialClockLocallyIntegrable_of_isCadlag unitStep.2) 1 2)) := by
  apply tendsto_stoppedExponentialTimeChange_of_j1 1 (by norm_num) tendsto_terminalFamily
  · rw [unitStepLifetime (by norm_num : (0 : ℝ) ≤ 1)]
    simp
  · intro _ h
    rw [exponentialClock_unit_one] at h; linarith
  · intro _ h
    rw [exponentialClock_unit_one] at h; linarith
private lemma terminalStopped_postcap_limit :
    Tendsto (fun n => Real.exp (1 + c n)) atTop (𝓝 (Real.exp 1)) := by
  have hc : Tendsto (fun n => (1 : ℝ) + c n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_c
  have h := (Real.continuous_exp.tendsto 1).comp hc
  change Tendsto (fun n => Real.exp (1 + c n)) atTop (𝓝 (Real.exp 1)) at h; exact h
private lemma terminalStopped_zero_value (n : ℕ) :
    stoppedExpPath (terminalFamily n) 1 (terminalFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2) 1 0
      ⟨0, le_rfl, le_rfl⟩ = Real.exp (c n) := by
  rw [stoppedExpPath_apply, boundedInverse_of_nonpos
    (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2) 1 le_rfl]
  change Real.exp ((stepPath 1 (c n) (1 + c n)).1 0) = Real.exp (c n)
  rw [stepPath_apply_of_lt (by norm_num : (0 : ℝ≥0) < 1)]
private lemma tendsto_terminalStopped_zero :
    Tendsto (fun n => stoppedExpPath (terminalFamily n) 1 (terminalFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (terminalFamily n).2) 1 0) atTop
      (𝓝 (stoppedExpPath unitStep 1 unitStep.1
        (exponentialClockLocallyIntegrable_of_isCadlag unitStep.2) 1 0)) := by
  apply tendsto_stoppedExponentialTimeChange_of_j1 1 le_rfl tendsto_terminalFamily
  · rw [unitStepLifetime (by norm_num : (0 : ℝ) ≤ 1)]
    simp
  · intro h
    linarith
  · intro h
    linarith
private noncomputable def independentClock (n : ℕ) : DLoc := shiftedPath zeroDLoc (c n)
private lemma exponentialClock_independent_one (n : ℕ) :
    exponentialClock 1 (independentClock n).1 1 = Real.exp (c n) := by
  rw [independentClock, exponentialClock_shiftedZero]
  simp
private lemma exponentialClock_zero_one :
    exponentialClock 1 zeroDLoc.1 1 = 1 := by
  simpa [zeroDLoc] using exponentialClock_zero_path 1 1
private lemma boundedInverse_independent_one (n : ℕ) :
    boundedExponentialClockInverse 1 (independentClock n).1 1 1 = constantHit (c n) 1 := by
  apply boundedInverse_of_eq
    (exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2)
    (constantHit_lt_one n).le
  exact exponentialClock_constantHit (by norm_num)
private lemma independentTerminal_one_value (n : ℕ) :
    stoppedExpPath unitStep 1 (independentClock n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2) 1 1
      ⟨1, by norm_num, le_rfl⟩ = 1 := by
  rw [stoppedExpPath_apply]; change Real.exp ((stepPath 1 0 1).1
    (boundedExponentialClockInverse 1 (independentClock n).1 1 1)) = 1
  rw [boundedInverse_independent_one, stepPath_apply_of_lt (constantHit_lt_one n)]
  simp
private lemma independentTerminal_limit_one_value :
    stoppedExpPath unitStep 1 zeroDLoc.1
      (exponentialClockLocallyIntegrable_of_isCadlag zeroDLoc.2) 1 1
      ⟨1, by norm_num, le_rfl⟩ = Real.exp 1 := by
  rw [stoppedExpPath_apply]; have hb : boundedExponentialClockInverse 1 zeroDLoc.1 1 1 = 1 := by
    exact boundedInverse_of_eq (exponentialClockLocallyIntegrable_of_isCadlag zeroDLoc.2)
      le_rfl exponentialClock_zero_one
  rw [hb]; change Real.exp ((stepPath 1 0 1).1 1) = Real.exp 1
  rw [stepPath_apply_of_le (le_refl (1 : ℝ≥0))]
private lemma not_tendsto_independentTerminal_one :
    ¬Tendsto (fun n => stoppedExpPath unitStep 1 (independentClock n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2) 1 1) atTop
      (𝓝 (stoppedExpPath unitStep 1 zeroDLoc.1
        (exponentialClockLocallyIntegrable_of_isCadlag zeroDLoc.2) 1 1)) := by
  apply not_tendsto_of_right_values (by norm_num)
  · simp only [independentTerminal_one_value]
    exact tendsto_const_nhds
  · exact independentTerminal_limit_one_value
private lemma independentTerminal_cap_value (n : ℕ) :
    stoppedExpPath unitStep 1 (independentClock n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2) 1 2
      ⟨Real.exp (c n), by positivity, exp_c_le_two n⟩ = Real.exp 1 := by
  rw [stoppedExpPath_apply]
  have hb : boundedExponentialClockInverse 1 (independentClock n).1 1 (Real.exp (c n)) = 1 := by
    exact boundedInverse_of_eq
      (exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2)
      le_rfl (exponentialClock_independent_one n)
  rw [hb]; change Real.exp ((stepPath 1 0 1).1 1) = Real.exp 1
  rw [stepPath_apply_of_le (le_refl (1 : ℝ≥0))]
private lemma independentTerminal_two_value (n : ℕ) :
    stoppedExpPath unitStep 1 (independentClock n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2) 1 2
      ⟨2, by norm_num, le_rfl⟩ = Real.exp 1 := by
  rw [stoppedExpPath_apply]
  have hb : boundedExponentialClockInverse 1 (independentClock n).1 1 2 = 1 := by
    apply boundedInverse_of_clock_le
      (exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2)
    rw [show (1 : ℝ≥0) = 1 from rfl, exponentialClock_independent_one]; exact exp_c_le_two n
  rw [hb]; change Real.exp ((stepPath 1 0 1).1 1) = Real.exp 1
  rw [stepPath_apply_of_le (le_refl (1 : ℝ≥0))]
private lemma tendsto_independentTerminal_two :
    Tendsto (fun n => stoppedExpPath unitStep 1 (independentClock n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2) 1 2) atTop
      (𝓝 (stoppedExpPath unitStep 1 zeroDLoc.1
        (exponentialClockLocallyIntegrable_of_isCadlag zeroDLoc.2) 1 2)) := by
  apply tendsto_stoppedExpPath_of_clockConvergence 1 (by norm_num)
    (fun n => exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2)
    (exponentialClockLocallyIntegrable_of_isCadlag zeroDLoc.2) tendsto_const_nhds
    (tendstoUniformlyOn_exponentialClock_of_j1 1
      (tendsto_restrict_shiftedPath zeroDLoc 1))
  · rw [show zeroDLoc.1 = (fun _ : ℝ≥0 => 0) from rfl, exponentialClockLifetime_zero_path]
    simp
  · intro _ h
    rw [exponentialClock_zero_one] at h; linarith
  · intro _ h
    rw [exponentialClock_zero_one] at h; linarith
private noncomputable def linearPath : DLoc :=
  ⟨fun s => (s : ℝ), continuous_subtype_val.isCadlag⟩
private lemma clock_cap_inequality (n : ℕ) :
    exponentialClock 1 zeroDLoc.1 1 < exponentialClock 1 (independentClock n).1 1 := by
  rw [exponentialClock_zero_one, exponentialClock_independent_one]
  exact Real.one_lt_exp_iff.mpr (c_pos n)
private lemma tendsto_linear_equal_cap :
    Tendsto (fun n => stoppedExpPath linearPath 1 (independentClock n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2) 1 1) atTop
      (𝓝 (stoppedExpPath linearPath 1 zeroDLoc.1
        (exponentialClockLocallyIntegrable_of_isCadlag zeroDLoc.2) 1 1)) := by
  apply tendsto_stoppedExpPath_of_clockConvergence 1 (by norm_num)
    (fun n => exponentialClockLocallyIntegrable_of_isCadlag (independentClock n).2)
    (exponentialClockLocallyIntegrable_of_isCadlag zeroDLoc.2) tendsto_const_nhds
    (tendstoUniformlyOn_exponentialClock_of_j1 1
      (tendsto_restrict_shiftedPath zeroDLoc 1))
  · rw [show zeroDLoc.1 = (fun _ : ℝ≥0 => 0) from rfl, exponentialClockLifetime_zero_path]
    simp
  · intro _ h
    rw [exponentialClock_zero_one] at h; linarith
  · intro _ _
    exact continuous_subtype_val.continuousWithinAt
private lemma one_sub_exp_neg_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ 1 - Real.exp (-r) := by
  have h : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
private lemma decay_cap_inequality :
    1 - Real.exp (-2) < 1 - Real.exp (-3) ∧ 1 - Real.exp (-3) < 1 := by
  constructor
  · apply sub_lt_sub_left _ 1
    exact Real.exp_lt_exp.mpr (by norm_num)
  · linarith [Real.exp_pos (-3)]
private lemma tendsto_decay_visible_cap :
    Tendsto (fun n => stoppedExpPath (decayFamily n) 1 (decayFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2) horizonTwo
      (1 - Real.exp (-3))) atTop
      (𝓝 (stoppedExpPath decayPath 1 decayPath.1
        (exponentialClockLocallyIntegrable_of_isCadlag decayPath.2) horizonTwo
        (1 - Real.exp (-3)))) := by
  apply tendsto_stoppedExponentialTimeChange_of_j1 horizonTwo
    (one_sub_exp_neg_nonneg (by norm_num)) (tendsto_restrict_shiftedPath decayPath horizonTwo)
  · exact decayBelowLifetime decay_cap_inequality.2
  · intro _ _
    exact (continuous_neg.comp continuous_subtype_val).continuousAt
  · intro _ _
    exact (continuous_neg.comp continuous_subtype_val).continuousWithinAt
private lemma tendsto_decay_equal_cap :
    Tendsto (fun n => stoppedExpPath (decayFamily n) 1 (decayFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2) 1
      (1 - Real.exp (-1))) atTop
      (𝓝 (stoppedExpPath decayPath 1 decayPath.1
        (exponentialClockLocallyIntegrable_of_isCadlag decayPath.2) 1
        (1 - Real.exp (-1)))) := by
  apply tendsto_stoppedExponentialTimeChange_of_j1 1
    (one_sub_exp_neg_nonneg (by norm_num)) (tendsto_restrict_shiftedPath decayPath 1)
  · exact decayBelowLifetime (by linarith [Real.exp_pos (-1)])
  · intro _ _
    exact (continuous_neg.comp continuous_subtype_val).continuousAt
  · intro _ _
    exact (continuous_neg.comp continuous_subtype_val).continuousWithinAt
private lemma decay_equal_cap_endpoint_limit :
    Tendsto (fun n => stoppedExpPath (decayFamily n) 1 (decayFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (decayFamily n).2) 1
      (1 - Real.exp (-1)) ⟨1 - Real.exp (-1), one_sub_exp_neg_nonneg (by norm_num), le_rfl⟩) atTop
      (𝓝 (Real.exp (-1))) := by
  have heval := (lipschitzWith_one_eval_right
    (one_sub_exp_neg_nonneg (by norm_num))).continuous.continuousAt.tendsto.comp
    tendsto_decay_equal_cap
  have hvalue : stoppedExpPath decayPath 1 decayPath.1
      (exponentialClockLocallyIntegrable_of_isCadlag decayPath.2) 1 (1 - Real.exp (-1))
      ⟨1 - Real.exp (-1), one_sub_exp_neg_nonneg (by norm_num), le_rfl⟩ = Real.exp (-1) := by
    rw [stoppedExpPath_apply]
    have hb : boundedExponentialClockInverse 1 decayPath.1 1 (1 - Real.exp (-1)) = 1 := by
      exact boundedInverse_of_eq (exponentialClockLocallyIntegrable_of_isCadlag decayPath.2)
        le_rfl (by simpa using exponentialClock_decayPath 1)
    rw [hb]
    rfl
  rwa [hvalue] at heval
example (x : DLoc) (γ : ℝ) (ξ : ℝ≥0 → ℝ)
    (hξ : exponentialClockLocallyIntegrable γ ξ) (H : ℝ) (t : Set.Icc (0 : ℝ) H) :
    stoppedExpPath x γ ξ hξ 0 H t = Real.exp (x.1 0) := by
  rw [stoppedExpPath_apply, boundedExponentialClockInverse_zero_horizon]
example (x : DLoc) (γ : ℝ) (hx : exponentialClockLocallyIntegrable γ x.1)
    (T : ℝ≥0) (t : Set.Icc (0 : ℝ) (0 : ℝ)) :
    stoppedExpPath x γ x.1 hx T 0 t = Real.exp (x.1 0) := by
  rw [stoppedExpPath_self_apply]; have ht : (t : ℝ) = 0 := le_antisymm t.2.2 t.2.1
  rw [ht, stoppedExponentialTimeChange, boundedExponentialClockInverse,
    exponentialClockInverse_of_nonpos hx le_rfl]
  simp
example (γ : ℝ) (T : ℝ≥0) (H : ℝ) (hH : 0 ≤ H) :
    Tendsto (fun _ : ℕ => stoppedExpPath zeroDLoc γ zeroDLoc.1
      (exponentialClockLocallyIntegrable_of_isCadlag zeroDLoc.2) T H) atTop
      (𝓝 (stoppedExpPath zeroDLoc γ zeroDLoc.1
        (exponentialClockLocallyIntegrable_of_isCadlag zeroDLoc.2) T H)) := by
  apply tendsto_stoppedExponentialTimeChange_of_j1 T hH tendsto_const_nhds
  · simp only [zeroDLoc]
    rw [exponentialClockLifetime_zero_path]; exact ENNReal.coe_lt_top
  · intro _ _
    exact continuous_const.continuousAt
  · intro _ _
    exact continuous_const.continuousWithinAt
example (x : DLoc) (γ : ℝ) (ξ : ℝ≥0 → ℝ)
    (hξ : exponentialClockLocallyIntegrable γ ξ) (t : Set.Icc (0 : ℝ) 1) :
    stoppedExpPath x γ ξ hξ 0 1 t = Real.exp (x.1 0) := by
  rw [stoppedExpPath_apply, boundedExponentialClockInverse_zero_horizon]
end BGW.Probability.TimeChange
