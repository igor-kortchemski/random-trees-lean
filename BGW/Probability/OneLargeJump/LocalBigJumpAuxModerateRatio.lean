/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.OneLargeJump.LocalBigJumpAuxModerate
import BGW.Analysis.RegularVariation.SlowVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Tail and concentration estimates at a moderate threshold

Tightness calibrates the expected number of large coordinates, and a Potter bound transports
that calibration from the fluctuation scale to larger endpoints. Combined with the two-block
Fuk–Nagaev estimate, this bounds the small-maximum contribution on the local window scale.
-/

namespace BGW.Probability.OneLargeJump

open MeasureTheory Filter
open scoped Topology BigOperators ENNReal
open BGW.Analysis.RegularVariation

noncomputable section

private theorem tail_potter_upper {T : ℝ → ℝ} {θ : ℝ}
    (hT : IsRegVaryAtTop T (-θ)) (hn : ∀ x, 0 ≤ T x) (hmeas : Measurable T) :
    ∃ M > 0, ∀ᶠ s : ℝ in atTop, ∀ x ≥ s,
      T x ≤ M * (x / s) ^ (-(θ - 1 / 2)) * T s := by
  let L : ℝ → ℝ := fun x => x ^ θ * T x
  have hLn : ∀ x : ℝ, 0 < x → 0 ≤ L x :=
    fun x hx => mul_nonneg (Real.rpow_nonneg hx.le _) (hn x)
  have hLm : Measurable L := (measurable_id.pow_const θ).mul hmeas
  have hL : SlowlyVarying L := tail_times_power_slow hn hT
  obtain ⟨B, -, hpos, hlog⟩ :=
    SlowVariation.slow_log_potter hLm hLn hL (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨Real.exp (1 / 2), Real.exp_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp B)] with s hs x hx
  have hs0 : 0 < s := (Real.exp_pos B).trans_le hs
  have hx0 : 0 < x := hs0.trans_le hx
  let u := x / s
  have hu : 1 ≤ u := (le_div_iff₀ hs0).mpr (by simpa only [one_mul] using hx)
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hBs : B ≤ Real.log s := (Real.le_log_iff_exp_le hs0).mpr hs
  have hux : s * u = x := by dsimp [u]; field_simp
  have hl := hlog (Real.log s) hBs (Real.log u) (Real.log_nonneg hu)
  have hLs : 0 < L s := by simpa only [Real.exp_log hs0] using hpos _ hBs
  have hLx : 0 < L x := by
    have he := hpos (Real.log s + Real.log u) (by linarith [Real.log_nonneg hu])
    simpa only [Real.exp_add, Real.exp_log hs0, Real.exp_log hu0, hux] using he
  simp only [Real.exp_add, Real.exp_log hs0, Real.exp_log hu0, hux] at hl
  have he := Real.exp_le_exp.mpr (abs_le.mp hl).2
  rw [Real.exp_sub, Real.exp_log hLx, Real.exp_log hLs,
    show (1 / 2 : ℝ) * (Real.log u + 1) = Real.log u * (1 / 2) + 1 / 2 by ring,
    Real.exp_add, ← Real.rpow_def_of_pos hu0] at he
  have hLle := (div_le_iff₀ hLs).mp he
  have hxp : x ^ θ = s ^ θ * u ^ θ := by
    rw [← Real.mul_rpow hs0.le hu0.le, hux]
  apply (le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hx0 θ))
  have hse : x ^ θ * (Real.exp (1 / 2) * u ^ (-(θ - 1 / 2)) * T s) =
      (u ^ (1 / 2 : ℝ) * Real.exp (1 / 2)) * L s := by
    have hmul : u ^ θ * u ^ (-(θ - 1 / 2)) = u ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hu0]
      congr 1
      ring
    rw [hxp]
    calc
      _ = (u ^ θ * u ^ (-(θ - 1 / 2))) * (Real.exp (1 / 2) * L s) := by
        dsimp only [L]
        ring
      _ = _ := by rw [hmul]; ring
  rwa [hse]

private theorem scale_tail_uniform (ν : Measure ℤ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {θ γ : ℝ} {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (htailmap : ∀ x : ℝ, ρ.real (Set.Ioi x) = ν.real {z : ℤ | x - γ < (z : ℝ)})
    (habs : ∀ τ > 0, ∀ᶠ r : ℝ in atTop, ρ.real {z | r < |z|} ≤ τ)
    (hreg : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ))
    [IsFiniteMeasure ν]
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => ρ).real {z | A * a n < |∑ i, z i|} ≤ τ)
    (hpred : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n - 1) => ρ).real {z | A * a n < |∑ i, z i|} ≤ τ) :
    ∃ M > 0, ∀ᶠ n : ℕ in atTop, ∀ x ≥ a n,
      (n : ℝ) * ν.real {z : ℤ | x < (z : ℝ)} ≤ M * (x / a n) ^ (-(θ - 1 / 2)) := by
  let T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)}
  have hTn : ∀ x, 0 ≤ T x := fun _ => measureReal_nonneg
  have hTa : Antitone T := fun _ _ h => measureReal_mono fun _ hz => lt_of_le_of_lt h hz
  have hTpos := tail_eventually_pos hTn hreg
  have hv : Tendsto (fun r : ℝ => ρ.real (Set.Ioi r)) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · exact fun _ hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg
    · intro b hb
      filter_upwards [habs (b / 2) (half_pos hb)] with r hr
      exact lt_of_le_of_lt ((measureReal_mono fun z hz => hz.trans_le (le_abs_self z)).trans hr)
        (by linarith)
  have hdouble : ∃ c > 0, ∀ᶠ r : ℝ in atTop,
      c * ρ.real (Set.Ioi r) ≤ ρ.real (Set.Ioi (2 * r)) := by
    let c : ℝ := (6 : ℝ) ^ (-θ) / 2
    have hc : 0 < c := by dsimp [c]; positivity
    have ht := tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have hr := (hreg 6 (by norm_num)).eventually
      (Ioi_mem_nhds (show c < (6 : ℝ) ^ (-θ) by
        dsimp [c]
        linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (-θ)]))
    refine ⟨c, hc, ?_⟩
    filter_upwards [ht.eventually hr, ht.eventually hTpos,
      eventually_ge_atTop (2 * |γ| + 1)] with r hr htr hr0
    have hr' := (le_div_iff₀ htr).mp hr.le
    change c * T (r / 2) ≤ T (6 * (r / 2)) at hr'
    rw [htailmap, htailmap]
    calc
      c * T (r - γ) ≤ c * T (r / 2) :=
        mul_le_mul_of_nonneg_left (hTa (by linarith [le_abs_self γ])) hc.le
      _ ≤ T (6 * (r / 2)) := hr'
      _ ≤ T (2 * r - γ) := hTa (by linarith [neg_abs_le γ, abs_nonneg γ])
  obtain ⟨D, hD, hDtail⟩ := tail_intensity_bounded_of_tight ρ ha htight hpred hdouble hv
  let K : ℝ := (D + 1) ^ (-θ) / 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hK' : K < (D + 1) ^ (-θ) := by
    exact half_lt_self (Real.rpow_pos_of_pos (by positivity) _)
  have hk := (hreg (D + 1) (by positivity)).eventually
    (Ioi_mem_nhds hK')
  have hbase : ∀ᶠ n : ℕ in atTop, (n : ℝ) * T (a n) ≤ 1 / (4 * K) := by
    filter_upwards [hDtail, ha.eventually hk, ha.eventually hTpos,
      ha.eventually_ge_atTop (|γ| + 1)] with n hn hnK hpos hnγ
    have he : K * T (a n) ≤ T ((D + 1) * a n) := (le_div_iff₀ hpos).mp hnK.le
    have h : K * T (a n) ≤ ρ.real (Set.Ioi (D * a n)) := by
      rw [htailmap]
      exact he.trans (hTa (by linarith [neg_abs_le γ]))
    have hn' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
    apply (le_div_iff₀ (by positivity : 0 < 4 * K)).mpr
    nlinarith
  obtain ⟨M, hM, hM'⟩ := tail_potter_upper hreg hTn hTa.measurable
  refine ⟨M / (4 * K), by positivity, ?_⟩
  filter_upwards [ha.eventually hM', hbase, ha.eventually_gt_atTop 0]
    with n hp hb ha' x hx
  have hm := mul_le_mul_of_nonneg_left (hp x hx) (Nat.cast_nonneg n)
  refine hm.trans ?_
  calc
    _ = (M * (x / a n) ^ (-(θ - 1 / 2))) * ((n : ℝ) * T (a n)) := by ring
    _ ≤ (M * (x / a n) ^ (-(θ - 1 / 2))) * (1 / (4 * K)) := by
      exact mul_le_mul_of_nonneg_left hb
        (mul_nonneg hM.le (Real.rpow_nonneg (div_nonneg (ha'.le.trans hx) ha'.le) _))
    _ = _ := by ring

private theorem moderate_threshold_divergent {a d : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hd : Tendsto (fun n => d n / a n) atTop atTop) : Tendsto d atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [ha.eventually_ge_atTop (max 1 b), hd.eventually_ge_atTop 1] with n hn hr
  have ha1 : 1 ≤ a n := (le_max_left _ _).trans hn
  exact ((le_max_right _ _).trans hn).trans (by
    have he := (le_div_iff₀ (zero_lt_one.trans_le ha1)).mp hr
    simpa only [one_mul] using he)

private theorem moderate_tail_decay (ν : Measure ℤ) (ρ : Measure ℝ)
    {a d : ℕ → ℝ} {β γ : ℝ}
    (hβ : 0 < β) (ha : Tendsto a atTop atTop)
    (hd : Tendsto (fun n => d n / a n) atTop atTop)
    (htailmap : ∀ x : ℝ, ρ.real (Set.Ioi x) = ν.real {z : ℤ | x - γ < (z : ℝ)})
    [IsFiniteMeasure ν]
    (hB : ∃ M > 0, ∀ᶠ n : ℕ in atTop, ∀ x ≥ a n,
      (n : ℝ) * ν.real {z : ℤ | x < (z : ℝ)} ≤ M * (x / a n) ^ (-β))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ρ.real (Set.Ioi (δ * d n))) atTop (𝓝 0) := by
  obtain ⟨M, hM, hB⟩ := hB
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hlim : Tendsto (fun n : ℕ => δ / 2 * (d n / a n)) atTop atTop :=
    hd.const_mul_atTop hδ2
  have hzero : Tendsto (fun n : ℕ => M * (δ / 2 * (d n / a n)) ^ (-β)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hβ).comp hlim).const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hzero
  have htop := (moderate_threshold_divergent ha hd).const_mul_atTop hδ2
  have hlarge := htop.eventually_ge_atTop |γ|
  filter_upwards [hB, ha.eventually_gt_atTop 0, hlim.eventually_ge_atTop 1, hlarge]
    with n hn ha' hr hγ
  have he : a n ≤ δ / 2 * d n := by
    have hratio : 1 ≤ (δ / 2 * d n) / a n := by simpa only [mul_div_assoc] using hr
    simpa only [one_mul] using (le_div_iff₀ ha').mp hratio
  have hf : δ / 2 * d n ≤ δ * d n - γ := by linarith [le_abs_self γ]
  rw [htailmap]
  have hmono : ν.real {z : ℤ | δ * d n - γ < (z : ℝ)} ≤
      ν.real {z : ℤ | δ / 2 * d n < (z : ℝ)} :=
    measureReal_mono fun _ hz => lt_of_le_of_lt hf hz
  refine (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n)).trans ?_
  simpa only [mul_div_assoc] using hn (δ / 2 * d n) he

private theorem moderate_small_max_relative (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {θ γ : ℝ} {a d : ℕ → ℝ} (hθ1 : 1 < θ) (hθ2 : θ < 2)
    (hskip : ν {z : ℤ | z < -1} = 0) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : ∫ z, (z : ℝ) ∂ν = -γ)
    (hreg : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ))
    (ha : Tendsto a atTop atTop) (hd : Tendsto (fun n => d n / a n) atTop atTop)
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {z | A * a n < |∑ i, z i|} ≤ τ)
    (hpred : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n - 1) => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {z | A * a n < |∑ i, z i|} ≤ τ)
    (hstep : ∀ᶠ t : ℝ in atTop,
      (ν.map (fun z : ℤ => (z : ℝ) + γ)).real {z | t < |z|} ≤ 1 / 8)
    (hconc : ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {r | (∑ i, r i) ∈ Set.Ioc x (x + 1)} ≤ D / a n)
    (hbound : ∃ M > 0, ∀ᶠ n : ℕ in atTop, ∀ x ≥ a n,
      (n : ℝ) * ν.real {z : ℤ | x < (z : ℝ)} ≤ M * (x / a n) ^ (-(θ - 1 / 2)))
    (hcomp : ∃ K > 0, ∀ᶠ x : ℝ in atTop,
      ν.real {z : ℤ | x < (z : ℝ)} ≤ K * (x *
        (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)))) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {r | (∑ i, r i) ∈ Set.Ioc x (x + 1) ∧ ∀ i, r i ≤ x / 16} ≤
          τ * ((n : ℝ) * (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1))) := by
  intro τ hτ
  have hconc' := block_concentration_from_tight (ν.map (fun z : ℤ => (z : ℝ) + γ))
    ha htight hpred hstep hconc
  obtain ⟨C, hC, X, hcut⟩ := small_max_window_le_of_block_concentration ν hθ1 hθ2 hskip hint
    hmean hreg hconc'
  obtain ⟨M, hM, hbound⟩ := hbound
  obtain ⟨K, hK, hcomp⟩ := hcomp
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hcomp
  let β := θ - 1 / 2
  have hpow : 0 < 3 * β - 1 := by dsimp [β]; linarith
  let J := C * K * M ^ (3 : ℕ)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hlim : Tendsto (fun n => J * (d n / a n) ^ (-(3 * β - 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hpow).comp hd).const_mul J
  filter_upwards [hlim.eventually_le_const hτ, hbound, hcut,
    (moderate_threshold_divergent ha hd).eventually_ge_atTop (max X Y),
    ha.eventually_gt_atTop 0, hd.eventually_ge_atTop 1] with n hj hb hc hXY ha' hn'
  intro x hx
  let w := (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1))
  let T := ν.real {z : ℤ | x < (z : ℝ)}
  let r := x / a n
  have hr : d n / a n ≤ r := div_le_div_of_nonneg_right hx ha'.le
  have hr0 : 0 < r := zero_lt_one.trans_le (hn'.trans hr)
  have hx' : 0 < x := (div_pos_iff_of_pos_right ha').mp hr0
  have hax : a n ≤ x := by
    have he : 1 ≤ x / a n := hn'.trans hr
    simpa only [one_mul] using (le_div_iff₀ ha').mp he
  have hT : (n : ℝ) * T ≤ M * r ^ (-β) := hb x hax
  have hTw : (n : ℝ) * T ≤ K * x * ((n : ℝ) * w) := by
    have he := mul_le_mul_of_nonneg_left (hY x (((le_max_right _ _).trans hXY).trans hx))
      (Nat.cast_nonneg n)
    convert he using 1
    ring
  have hcoef : J * r ^ (-(3 * β - 1)) ≤ τ :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hn') hr (by linarith)) hJ.le).trans hj
  have hR : r * (r ^ (-β)) ^ (3 : ℕ) = r ^ (-(3 * β - 1)) := by
    calc
      _ = r ^ (1 : ℝ) * (r ^ (-β)) ^ (3 : ℕ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
        congr 1
        ring
  refine (hc x (((le_max_left _ _).trans hXY).trans hx)).trans ?_
  calc
    C / a n * ((n : ℝ) * T) ^ (4 : ℕ) =
        C / a n * (((n : ℝ) * T) * ((n : ℝ) * T) ^ (3 : ℕ)) := by ring
    _ ≤ C / a n * ((K * x * ((n : ℝ) * w)) * (M * r ^ (-β)) ^ (3 : ℕ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hTw (pow_le_pow_left₀ (by dsimp [T]; positivity) hT _)
        (by dsimp [T]; positivity) (by dsimp [w]; positivity)
    _ = (J * (r * (r ^ (-β)) ^ (3 : ℕ))) * ((n : ℝ) * w) := by
      dsimp [r, J]
      rw [mul_pow]
      ring
    _ = (J * r ^ (-(3 * β - 1))) * ((n : ℝ) * w) := by rw [hR]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by dsimp [w]; positivity)

end

end BGW.Probability.OneLargeJump
