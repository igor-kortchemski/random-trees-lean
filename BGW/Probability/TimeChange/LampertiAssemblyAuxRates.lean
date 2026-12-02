/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.AbsorptionTimeConvergence
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCapped

/-!
# Rates read from a lattice log path

On every compact time interval the floor of the exponentiated path takes values in a finite
set, so any real function of that index is integrable there.
-/

open Filter MeasureTheory Set
open BGW.Skorokhod BGW.Analysis.RegularVariation
open scoped NNReal Topology

namespace BGW.Probability.TimeChange.Lamperti

private theorem measurable_floor_exp_eval {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → DLoc} (hx : Measurable x) (n : ℕ) (b : ℕ → ℝ) :
    Measurable (fun p : Ω × ℝ => b ⌊(n : ℝ) * Real.exp ((x p.1).1 p.2.toNNReal)⌋₊) := by
  have hl : Measurable (fun p : Ω × ℝ => (x p.1).1 p.2.toNNReal) :=
    DLoc.measurable_eval₂.comp ((hx.comp measurable_fst).prodMk (by fun_prop))
  exact (measurable_of_countable b).comp
    (Nat.measurable_floor.comp (measurable_const.mul (Real.measurable_exp.comp hl)))

private theorem locallyIntegrable_floor_exp (x : DLoc) (n : ℕ) (b : ℕ → ℝ) :
    LocallyIntegrable (fun u : ℝ => b ⌊(n : ℝ) * Real.exp (x.1 u.toNNReal)⌋₊) volume := by
  let r (u : ℝ) := b ⌊(n : ℝ) * Real.exp (x.1 u.toNNReal)⌋₊
  have hr : Measurable r :=
    (measurable_floor_exp_eval (Ω := ℝ) (x := fun _ => x)
      measurable_const n b).comp ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨B, hB⟩ := (isBounded_image_of_isCadlag_of_isCompact x.2
    (hK.image continuous_real_toNNReal)).exists_norm_le
  let J := ⌊(n : ℝ) * Real.exp B⌋₊
  let A := ∑ j ∈ Finset.range (J + 1), |b j|
  refine Measure.integrableOn_of_bounded hK.measure_lt_top.ne hr.aestronglyMeasurable
    (M := A) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with u hu
  have hle : x.1 u.toNNReal ≤ B :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hB _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
  have hj : ⌊(n : ℝ) * Real.exp (x.1 u.toNNReal)⌋₊ ≤ J :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity))
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (b j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private noncomputable def positiveRate (r : ℝ) : ℝ := if 0 < r then r else 1

private theorem positiveRate_pos (r : ℝ) : 0 < positiveRate r := by
  unfold positiveRate
  split_ifs
  · assumption
  · exact one_pos

private theorem exponentialClockLocallyIntegrable_rate
    {γ : ℝ} (hγ : γ ≠ 0) (x : DLoc) (n : ℕ) (b : ℕ → ℝ) :
    exponentialClockLocallyIntegrable γ (fun u =>
      Real.log (positiveRate (b ⌊(n : ℝ) * Real.exp (x.1 u)⌋₊)) / γ) := by
  have he (u : ℝ) :
      Real.exp (γ * (Real.log
        (positiveRate (b ⌊(n : ℝ) * Real.exp (x.1 u.toNNReal)⌋₊)) / γ)) =
        positiveRate (b ⌊(n : ℝ) * Real.exp (x.1 u.toNNReal)⌋₊) := by
    rw [mul_div_cancel₀ _ hγ, Real.exp_log (positiveRate_pos _)]
  change LocallyIntegrable _ volume
  simp only [he]
  exact locallyIntegrable_floor_exp x n (positiveRate ∘ b)

private theorem tendstoUniformlyOn_stoppedRate_log_on_Iic
    {a b : ℕ → ℝ} {γ : ℝ} {M : ℕ}
    (hrv : RegularlyVaryingSeq γ a) (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ)
    (hb : Monotone b) (hb₀ : 0 ≤ b 0) (hb_eq : ∀ j, M < j → b j = a j)
    (B : ℝ) :
    TendstoUniformlyOn
      (fun (n : ℕ) (v : ℝ) => if 0 < a n then b ⌊(n : ℝ) * Real.exp v⌋₊ / a n else 0)
      (fun v => Real.exp (γ * v)) atTop (Iic B) := by
  let F (n : ℕ) (v : ℝ) := if 0 < a n then b ⌊(n : ℝ) * Real.exp v⌋₊ / a n else 0
  have hF₀ (n : ℕ) (v : ℝ) : 0 ≤ F n v := by
    unfold F
    split_ifs with h
    · exact div_nonneg (hb₀.trans (hb (Nat.zero_le _))) h.le
    · exact le_rfl
  have hFmono (n : ℕ) : Monotone (F n) := by
    intro u v huv
    unfold F
    split_ifs with han
    · exact div_le_div_of_nonneg_right (hb (Nat.floor_le_floor
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huv) (by positivity)))) han.le
    · exact le_rfl
  have hpos' : ∀ᶠ n in atTop, 0 < a n :=
    (eventually_ge_atTop (1 : ℕ)).mono fun n hn => hpos n hn
  have hpoint (v : ℝ) : Tendsto (fun n => F n v) atTop (𝓝 (Real.exp (γ * v))) := by
    have hfloor : Tendsto (fun n : ℕ => ⌊(n : ℝ) * Real.exp v⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp
        ((tendsto_mul_const_atTop_of_pos (Real.exp_pos v)).mpr tendsto_natCast_atTop_atTop)
    have h : Tendsto (fun n : ℕ => a ⌊Real.exp v * n⌋₊ / a n) atTop
        (𝓝 (Real.exp (γ * v))) := by
      simpa only [Real.exp_mul, mul_comm γ v] using hrv (Real.exp v) (Real.exp_pos v)
    refine h.congr' ?_
    filter_upwards [hpos', hfloor.eventually_gt_atTop M] with n hn hp
    simp only [F, ite_eq_left hn, hb_eq _ hp, mul_comm (Real.exp v)]
  exact tendstoUniformlyOn_monotone_exp_Iic hγ hFmono hF₀ hpoint B

private theorem exists_rate_approximation
    {a b : ℕ → ℝ} {γ : ℝ} {M : ℕ}
    (hrv : RegularlyVaryingSeq γ a) (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ)
    (hb : Monotone b) (hb₀ : 0 ≤ b 0) (hb_eq : ∀ j, M < j → b j = a j)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {L : ℕ → DLoc} {x₀ : DLoc} (T : ℝ≥0)
    (hx : Tendsto (fun m => DLoc.restrict T (L m)) atTop (𝓝 (DLoc.restrict T x₀))) :
    ∃ ξ : ℕ → ℝ≥0 → ℝ,
      (∀ m, exponentialClockLocallyIntegrable γ (ξ m)) ∧
      (∀ ε > 0, ∀ᶠ m in atTop, ∀ u ∈ Icc 0 T,
        |Real.exp (γ * ξ m u) - Real.exp (γ * (L m).1 u)| ≤ ε) ∧
      ∀ᶠ m in atTop, ∀ u ≤ T, exponentialClock γ (ξ m) u =
        ∫ v in Ioc 0 (u : ℝ),
          b ⌊(k m : ℝ) * Real.exp ((L m).1 v.toNNReal)⌋₊ / a (k m) := by
  let rate (m j : ℕ) := b j / a (k m)
  let ξ (m : ℕ) (u : ℝ≥0) :=
    Real.log (positiveRate
      (rate m ⌊(k m : ℝ) * Real.exp ((L m).1 u)⌋₊)) / γ
  have hξ (m : ℕ) : exponentialClockLocallyIntegrable γ (ξ m) :=
    exponentialClockLocallyIntegrable_rate hγ.ne' (L m) (k m) (rate m)
  obtain ⟨B, hB⟩ := eventually_bounded_raw_path_of_restrict_tendsto
    (x := L) (x₀ := x₀) T hx
  have hfloor : Tendsto (fun m => ⌊(k m : ℝ) * Real.exp (-B)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (((tendsto_mul_const_atTop_of_pos (Real.exp_pos (-B))).mpr
        tendsto_natCast_atTop_atTop).comp hk)
  have hgood : ∀ᶠ m in atTop, ∀ u ∈ Icc 0 T,
      0 < rate m ⌊(k m : ℝ) * Real.exp ((L m).1 u)⌋₊ :=
    (hB.and ((hk.eventually_ge_atTop 1).and (hfloor.eventually_gt_atTop M))).mono
      fun m hm u hu => by
      have hul : -B ≤ (L m).1 u := by linarith [(abs_le.mp (hm.1 u hu)).1]
      have hlive : M < ⌊(k m : ℝ) * Real.exp ((L m).1 u)⌋₊ :=
        hm.2.2.trans_le (Nat.floor_le_floor (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hul) (Nat.cast_nonneg _)))
      unfold rate
      rw [hb_eq _ hlive]
      exact div_pos (hpos _ (by omega)) (hpos _ hm.2.1)
  have hrw (m : ℕ) (u : ℝ≥0) (hu : 0 < rate m ⌊(k m : ℝ) * Real.exp ((L m).1 u)⌋₊) :
      Real.exp (γ * ξ m u) = rate m ⌊(k m : ℝ) * Real.exp ((L m).1 u)⌋₊ := by
    simp only [ξ, mul_div_cancel₀ _ hγ.ne', positiveRate,
      ite_eq_left hu, Real.exp_log hu]
  have hunif := tendstoUniformlyOn_stoppedRate_log_on_Iic
    (M := M) hrv hpos hγ hb hb₀ hb_eq B
  have hrate (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m in atTop, ∀ u ∈ Icc 0 T,
      |Real.exp (γ * ξ m u) - Real.exp (γ * (L m).1 u)| ≤ ε := by
    filter_upwards [hk.eventually (Metric.tendstoUniformlyOn_iff.mp hunif ε hε),
      hB, hgood, hk.eventually_ge_atTop 1] with m hm hBm hgm hkm
    intro u hu
    rw [hrw m u (hgm u hu)]
    have he := hm ((L m).1 u) ((le_abs_self _).trans (hBm u hu))
    rw [ite_eq_left (hpos _ hkm), Real.dist_eq, abs_sub_comm] at he
    exact he.le
  have hcapEq : ∀ᶠ m in atTop, ∀ u ≤ T,
      exponentialClock γ (ξ m) u =
        ∫ v in Ioc 0 (u : ℝ),
          b ⌊(k m : ℝ) * Real.exp ((L m).1 v.toNNReal)⌋₊ / a (k m) := by
    filter_upwards [hgood] with m hm
    intro u hu
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht' : t.toNNReal ≤ T :=
      (Real.toNNReal_le_toNNReal (ht.2.trans (by exact_mod_cast hu))).trans_eq (by simp)
    exact hrw m t.toNNReal (hm _ ⟨bot_le, ht'⟩)
  exact ⟨ξ, hξ, hrate, hcapEq⟩

private theorem tendstoUniformlyOn_scaled_rate
    {a b : ℕ → ℝ} {γ : ℝ} {M : ℕ}
    (hrv : RegularlyVaryingSeq γ a) (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ)
    (hb : Monotone b) (hb₀ : 0 ≤ b 0) (hb_eq : ∀ j, M < j → b j = a j)
    {x : ℕ → ℝ≥0 → ℝ} {x₀ : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hbdd : BddAbove (x₀ '' Icc 0 T))
    (hx : TendstoUniformlyOn x x₀ atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun (n : ℕ) s => b ⌊(n : ℝ) * Real.exp (x n s)⌋₊ / a n)
      (fun s => Real.exp (γ * x₀ s)) atTop (Icc 0 T) := by
  let F (n : ℕ) (v : ℝ) :=
    if 0 < a n then b ⌊(n : ℝ) * Real.exp v⌋₊ / a n else 0
  let f (v : ℝ) := Real.exp (γ * v)
  have hfmono : Monotone f :=
    fun u v huv => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hγ.le)
  have hpos' : ∀ᶠ n in atTop, 0 < a n :=
    (eventually_ge_atTop (1 : ℕ)).mono fun n hn => hpos n hn
  obtain ⟨B, hB⟩ := hbdd
  have hunif : TendstoUniformlyOn F f atTop (Iic (B + 1)) :=
    tendstoUniformlyOn_stoppedRate_log_on_Iic (M := M) hrv hpos hγ
      hb hb₀ hb_eq (B + 1)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let g (v : ℝ) := Real.exp (γ * v)
  have hg : Continuous g := by fun_prop
  have heB := Real.exp_pos (γ * B)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp
    (hg.continuousAt (x := 0)) (ε / (2 * Real.exp (γ * B))) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hx (min 1 δ) (lt_min zero_lt_one hδ),
    Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε), hpos'] with n hn hFn han
  intro v hv
  have hxb : x₀ v ≤ B := hB ⟨v, hv, rfl⟩
  have hvclose := hn v hv
  have harg : x n v ≤ B + 1 := by
    rw [Real.dist_eq, abs_lt] at hvclose
    linarith [hvclose.1, min_le_left 1 δ]
  have hvδ : dist (x n v - x₀ v) 0 < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using
      hvclose.trans_le (min_le_right 1 δ)
  have he := hδg hvδ
  have hgdist : dist (f (x₀ v)) (f (x n v)) < ε / 2 := by
    have hgval : f (x n v) = f (x₀ v) * g (x n v - x₀ v) := by
      dsimp [f, g]
      rw [← Real.exp_add]
      congr 1
      ring
    have h₀ : 0 ≤ f (x₀ v) := (Real.exp_pos _).le
    rw [Real.dist_eq, hgval, ← mul_one_sub, abs_mul, abs_of_nonneg h₀, abs_sub_comm]
    have hbound : f (x₀ v) ≤ Real.exp (γ * B) := hfmono hxb
    have he' : |g (x n v - x₀ v) - 1| < ε / (2 * Real.exp (γ * B)) := by
      simpa only [Real.dist_eq, g, mul_zero, Real.exp_zero] using he
    exact ((mul_le_mul_of_nonneg_right hbound (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left he' heB)).trans_eq (by field_simp)
  calc
    _ = dist (f (x₀ v)) (F n (x n v)) := by simp only [f, F, ite_eq_left han]
    _ ≤ dist (f (x₀ v)) (f (x n v)) + dist (f (x n v)) (F n (x n v)) :=
      dist_triangle _ _ _
    _ < ε := by linarith [hFn (x n v) harg]

private theorem continuous_monotone_integral_floor_exp (L : DLoc) (n : ℕ)
    {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) :
    let c (u : ℝ≥0) :=
      ∫ v in Ioc 0 (u : ℝ), b ⌊(n : ℝ) * Real.exp (L.1 v.toNNReal)⌋₊
    Continuous c ∧ Monotone c := by
  intro c
  let r (v : ℝ) := b ⌊(n : ℝ) * Real.exp (L.1 v.toNNReal)⌋₊
  have hloc : LocallyIntegrable r volume := locallyIntegrable_floor_exp L n b
  have hi (u v : ℝ) : IntervalIntegrable r volume u v :=
    (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hc (u : ℝ≥0) : c u = ∫ v in 0..(u : ℝ), r v :=
    (intervalIntegral.integral_of_le u.2).symm
  constructor
  · rw [show c = fun u : ℝ≥0 => ∫ v in 0..(u : ℝ), r v from funext hc]
    exact (intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe
  · intro u v huv
    rw [hc, hc, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u v)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall huv fun _ => hb _)

end BGW.Probability.TimeChange.Lamperti
