/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.KaramataTransforms
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Cauchy tails from a second-order Laplace remainder

The proof applies the index-one Tauberian theorem to the measure with density
`y * μ.real (Ioi y)` on the nonnegative half-line.  A strict layer-cake formula
identifies its Laplace transform with the second-order Laplace remainder.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace BGW.Analysis.RegularVariation

private theorem integral_primitive_tail_lt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} {g : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hg : Integrable g)
    (hg0 : ∀ u, 0 ≤ g u) :
    (∫ x, (∫ t in 0..f x, g t) ∂μ) =
      ∫ t in Ioi 0, g t * μ.real {x | t < f x} := by
  have hgIoi : IntegrableOn g (Ioi 0) := hg.integrableOn
  have htail : Antitone (fun t : ℝ => μ.real {x | t < f x}) := by
    intro a b hab
    exact measureReal_mono (fun x hx => hab.trans_lt hx)
  have hprod : IntegrableOn (fun t => g t * μ.real {x | t < f x}) (Ioi 0) := by
    apply Integrable.mono' hgIoi
      (hgIoi.aestronglyMeasurable.mul htail.measurable.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
    change |g t * μ.real {x | t < f x}| ≤ g t
    rw [abs_of_nonneg (mul_nonneg (hg0 t) measureReal_nonneg)]
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ)
        (s := {x | t < f x})) (hg0 t))
  have hprim_cont : Continuous (fun x : ℝ => ∫ t in 0..x, g t) :=
    hg.continuous_primitive 0
  have hprim_nonneg : ∀ x, 0 ≤ ∫ t in 0..f x, g t := by
    intro x
    rw [intervalIntegral.integral_of_le (hf0 x)]
    exact integral_nonneg_of_ae (Eventually.of_forall fun t => hg0 t)
  have hbound : ∀ x, |∫ t in 0..f x, g t| ≤ ∫ t, g t := by
    intro x
    rw [abs_of_nonneg (hprim_nonneg x), intervalIntegral.integral_of_le (hf0 x)]
    exact setIntegral_le_integral hg (Eventually.of_forall hg0)
  have hprim_comp : Integrable (fun x => ∫ t in 0..f x, g t) μ := by
    apply Integrable.of_bound (hprim_cont.measurable.comp hf).aestronglyMeasurable
      (∫ t, g t)
    exact Eventually.of_forall hbound
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (f := f) (g := g) (Eventually.of_forall hf0) hf.aemeasurable
    (fun _ _ => hg.intervalIntegrable) (Eventually.of_forall hg0)
  have hleft : ENNReal.ofReal (∫ x, (∫ t in 0..f x, g t) ∂μ) =
      ∫⁻ t in Ioi 0, μ {a : α | t < f a} * ENNReal.ofReal (g t) :=
    (ofReal_integral_eq_lintegral_ofReal hprim_comp
      (Eventually.of_forall hprim_nonneg)).trans hlayer
  have hright : ENNReal.ofReal (∫ t in Ioi 0, g t * μ.real {x | t < f x}) =
      ∫⁻ t in Ioi 0, μ {a : α | t < f a} * ENNReal.ofReal (g t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod
      (Eventually.of_forall fun t => mul_nonneg (hg0 t) measureReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [] with t
    rw [Measure.real, ENNReal.ofReal_mul (hg0 t),
      ENNReal.ofReal_toReal (measure_ne_top μ _), mul_comm]
  have hfin := congrArg ENNReal.toReal (hleft.trans hright.symm)
  have hL0 : 0 ≤ ∫ x, (∫ t in 0..f x, g t) ∂μ :=
    integral_nonneg_of_ae (Eventually.of_forall hprim_nonneg)
  have hR0 : 0 ≤ ∫ t in Ioi 0, g t * μ.real {x | t < f x} :=
    integral_nonneg_of_ae (Eventually.of_forall fun t =>
      mul_nonneg (hg0 t) measureReal_nonneg)
  rw [ENNReal.toReal_ofReal hL0, ENNReal.toReal_ofReal hR0] at hfin
  exact hfin

private def laplaceDensity (s t : ℝ) : ℝ :=
  (Ici 0).indicator (fun t => s ^ 2 * t * Real.exp (-s * t)) t

private theorem integrable_laplaceDensity {s : ℝ} (hs : 0 < s) :
    Integrable (laplaceDensity s) := by
  have hi : IntegrableOn (fun t : ℝ => t * Real.exp (-s * t)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := s)
        (by norm_num) zero_lt_one hs)
  have hi' : IntegrableOn (fun t : ℝ => s ^ 2 * t * Real.exp (-s * t)) (Ici 0) := by
    refine (hi.const_mul (s ^ 2)).congr ?_
    filter_upwards [] with t
    rw [neg_mul]
    ring
  exact (integrable_indicator_iff measurableSet_Ici).2 hi'

private theorem laplaceDensity_nonneg (s t : ℝ) : 0 ≤ laplaceDensity s t := by
  by_cases ht : 0 ≤ t
  · simp only [laplaceDensity, indicator_of_mem (mem_Ici.2 ht)]
    positivity
  · simp [laplaceDensity, indicator_of_notMem (mt mem_Ici.1 ht)]

private theorem integral_laplaceDensity {s y : ℝ} (hy : 0 ≤ y) :
    (∫ t in 0..y, laplaceDensity s t) =
      1 - Real.exp (-(s * y)) * (1 + s * y) := by
  have heq : (∫ t in 0..y, laplaceDensity s t) =
      ∫ t in 0..y, s ^ 2 * t * Real.exp (-s * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hy] at ht
    exact indicator_of_mem (mem_Ici.2 ht.1) _
  rw [heq]
  have hderiv : ∀ t, HasDerivAt
      (fun t : ℝ => 1 - Real.exp (-(s * t)) * (1 + s * t))
      (s ^ 2 * t * Real.exp (-(s * t))) t := by
    intro t
    have hst : HasDerivAt (fun t : ℝ => s * t) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    have he : HasDerivAt (fun t : ℝ => Real.exp (-(s * t)))
        (-s * Real.exp (-(s * t))) t := by
      have he0 := hst.neg.exp
      convert he0 using 1; simp only [Pi.neg_apply]; ring
    have hp : HasDerivAt (fun t : ℝ => 1 + s * t) s t := by
      simpa using hst.const_add 1
    convert (hasDerivAt_const t (1 : ℝ)).sub (he.mul hp) using 1; ring
  have hint : IntervalIntegrable (fun t : ℝ => s ^ 2 * t * Real.exp (-(s * t)))
      volume 0 y := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ht => hderiv t) hint
  simpa using hftc

private theorem remainder_eq_sq_mul_laplace {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, 0 ≤ y) {s : ℝ} (hs : 0 < s) :
    (∫ y, (1 - Real.exp (-(s * y)) * (1 + s * y)) ∂μ) = s ^ 2 *
      KaramataTransforms.laplace
        ((volume.restrict (Ici 0)).withDensity
          (fun y => ENNReal.ofReal (y * μ.real (Ioi y)))) s := by
  let G : ℝ → ℝ := fun y => μ.real (Ioi y)
  have hG0 : ∀ y, 0 ≤ G y := fun _ => measureReal_nonneg
  have hGanti : Antitone G := by
    intro a b hab
    exact measureReal_mono (Ioi_subset_Ioi hab)
  have hGmeas : Measurable (fun y => y * G y) := measurable_id.mul hGanti.measurable
  have hprim := integral_primitive_tail_lt μ (f := fun y => max y 0)
    (g := laplaceDensity s) (measurable_id.max measurable_const)
    (fun _ => le_max_right _ _) (integrable_laplaceDensity hs)
    (laplaceDensity_nonneg s)
  have hleft : (∫ y, (∫ t in 0..max y 0, laplaceDensity s t) ∂μ) =
      ∫ y, (1 - Real.exp (-(s * y)) * (1 + s * y)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with y hy
    rw [max_eq_left hy, integral_laplaceDensity hy]
  have hright : (∫ t in Ioi 0, laplaceDensity s t *
      μ.real {y | t < max y 0}) = s ^ 2 *
        ∫ t in Ici 0, Real.exp (-s * t) * (t * G t) := by
    rw [← integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := mem_Ici.1 ht
    have hset : {y | t < max y 0} = Ioi t := by
      ext y
      change (t < max y 0) ↔ t < y
      constructor
      · intro hy
        exact (lt_max_iff.1 hy).resolve_right (not_lt_of_ge ht0)
      · intro hy
        exact lt_max_iff.2 (Or.inl hy)
    rw [hset]
    change laplaceDensity s t * G t = _
    rw [show laplaceDensity s t = s ^ 2 * t * Real.exp (-s * t) from
      indicator_of_mem ht _]
    ring
  have hdensity : KaramataTransforms.laplace
      ((volume.restrict (Ici 0)).withDensity
        (fun y => ENNReal.ofReal (y * G y))) s =
      ∫ t in Ici 0, Real.exp (-s * t) * (t * G t) := by
    rw [KaramataTransforms.laplace, restrict_withDensity measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, inter_self,
      integral_withDensity_eq_integral_toReal_smul hGmeas.ennreal_ofReal]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      rw [ENNReal.toReal_ofReal (mul_nonneg (mem_Ici.1 hy) (hG0 y))]
      simp [smul_eq_mul, mul_comm]
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [← hleft, hprim, hright, ← hdensity]



private def tailMeasure (μ : Measure ℝ) : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity
    (fun y => ENNReal.ofReal (y * μ.real (Ioi y)))

private def weightedMeasure : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity (fun y => ENNReal.ofReal y)

private theorem isFiniteMeasureOnCompacts_weightedMeasure :
    IsFiniteMeasureOnCompacts weightedMeasure := by
  constructor
  intro K hK
  obtain ⟨B, hB⟩ := hK.bddAbove
  rw [weightedMeasure, withDensity_apply _ hK.measurableSet]
  calc
    (∫⁻ y in K, ENNReal.ofReal y ∂volume.restrict (Ici 0)) ≤
        ∫⁻ _y in K, ENNReal.ofReal (max B 0) ∂volume.restrict (Ici 0) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      exact ENNReal.ofReal_le_ofReal ((hB hy).trans (le_max_left _ _))
    _ = ENNReal.ofReal (max B 0) * (volume.restrict (Ici 0)) K := by
      rw [setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top)

private theorem tailMeasure_le_weightedMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : tailMeasure μ ≤ weightedMeasure := by
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  apply ENNReal.ofReal_le_ofReal
  calc
    y * μ.real (Ioi y) ≤ y * 1 :=
      mul_le_mul_of_nonneg_left measureReal_le_one (mem_Ici.1 hy)
    _ = y := mul_one _

private theorem locallyFinite_tailMeasure (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsLocallyFiniteMeasure (tailMeasure μ) := by
  let _ := isFiniteMeasureOnCompacts_weightedMeasure
  let _ : IsLocallyFiniteMeasure weightedMeasure := inferInstance
  exact Measure.isLocallyFiniteMeasure_of_le (tailMeasure_le_weightedMeasure μ)

private theorem integrable_exp_weightedMeasure {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y => Real.exp (-s * y)) (Ici 0) weightedMeasure := by
  change Integrable (fun y => Real.exp (-s * y)) (weightedMeasure.restrict (Ici 0))
  rw [weightedMeasure, restrict_withDensity measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, inter_self]
  apply (integrable_withDensity_iff (μ := volume.restrict (Ici 0))
    (f := fun y => ENNReal.ofReal y) measurable_id.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
  have hi : IntegrableOn (fun t : ℝ => t * Real.exp (-s * t)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := s)
        (by norm_num) zero_lt_one hs)
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  rw [ENNReal.toReal_ofReal (mem_Ici.1 hy)]
  ring

private theorem integrable_exp_tailMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y => Real.exp (-s * y)) (Ici 0) (tailMeasure μ) := by
  exact (integrable_exp_weightedMeasure hs).mono_measure
    (tailMeasure_le_weightedMeasure μ)

private theorem cumulative_tailMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x : ℝ} (hx : 0 ≤ x) :
    KaramataTransforms.cumulative (tailMeasure μ) x =
      ∫ y in 0..x, y * μ.real (Ioi y) := by
  have hanti : Antitone (fun y : ℝ => μ.real (Ioi y)) := by
    intro a b hab
    exact measureReal_mono (Ioi_subset_Ioi hab)
  have hmeas : Measurable (fun y : ℝ => y * μ.real (Ioi y)) :=
    measurable_id.mul hanti.measurable
  calc
    KaramataTransforms.cumulative (tailMeasure μ) x =
        ∫ y in Icc 0 x, (1 : ℝ) ∂tailMeasure μ := by
      simp [KaramataTransforms.cumulative]
    _ = ∫ y in Icc 0 x, y * μ.real (Ioi y) ∂volume.restrict (Ici 0) := by
      rw [tailMeasure, restrict_withDensity measurableSet_Icc,
        integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ici)] with y hy
      rw [ENNReal.toReal_ofReal (mul_nonneg (mem_Ici.1 hy) measureReal_nonneg)]
      simp
    _ = ∫ y in Icc 0 x, y * μ.real (Ioi y) := by
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.2 (Icc_subset_Ici_self : Icc (0 : ℝ) x ⊆ Ici 0)]
    _ = ∫ y in 0..x, y * μ.real (Ioi y) := by
      rw [intervalIntegral.integral_of_le hx, integral_Icc_eq_integral_Ioc]

private theorem intervalIntegrable_tailDensity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => y * μ.real (Ioi y)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hanti : Antitone (fun y : ℝ => μ.real (Ioi y)) := by
    intro u v huv
    exact measureReal_mono (Ioi_subset_Ioi huv)
  apply Integrable.mono' (integrableOn_const (C := b) (by simp))
    ((measurable_id.mul hanti.measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  change |y * μ.real (Ioi y)| ≤ b
  rw [abs_of_nonneg (mul_nonneg (ha.trans hy.1.le) measureReal_nonneg)]
  calc
    y * μ.real (Ioi y) ≤ y * 1 :=
      mul_le_mul_of_nonneg_left measureReal_le_one (ha.trans hy.1.le)
    _ = y := mul_one _
    _ ≤ b := hy.2

private theorem tail_interval_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q x : ℝ} (hx : 0 < x) (hq : 1 < q) :
    x * μ.real (Ioi (q * x)) ≤
        (KaramataTransforms.cumulative (tailMeasure μ) (q * x) -
          KaramataTransforms.cumulative (tailMeasure μ) x) / ((q - 1) * x) ∧
      (KaramataTransforms.cumulative (tailMeasure μ) (q * x) -
          KaramataTransforms.cumulative (tailMeasure μ) x) / ((q - 1) * x) ≤
        q * (x * μ.real (Ioi x)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hxq : x ≤ q * x := by nlinarith
  have hanti : Antitone (fun y : ℝ => μ.real (Ioi y)) := by
    intro a b hab
    exact measureReal_mono (Ioi_subset_Ioi hab)
  have hfi : IntervalIntegrable (fun y : ℝ => y * μ.real (Ioi y)) volume x (q * x) :=
    intervalIntegrable_tailDensity μ hx.le hxq
  have hsplit : KaramataTransforms.cumulative (tailMeasure μ) (q * x) -
      KaramataTransforms.cumulative (tailMeasure μ) x =
      ∫ y in x..q * x, y * μ.real (Ioi y) := by
    rw [cumulative_tailMeasure μ (mul_nonneg hq0.le hx.le), cumulative_tailMeasure μ hx.le]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_tailDensity μ (a := 0) (b := x) (le_refl 0) hx.le) hfi]
    ring
  have hlo : (∫ _y in x..q * x, x * μ.real (Ioi (q * x))) ≤
      ∫ y in x..q * x, y * μ.real (Ioi y) := by
    apply intervalIntegral.integral_mono_on hxq intervalIntegrable_const hfi
    intro y hy
    exact mul_le_mul hy.1 (hanti hy.2) measureReal_nonneg (hx.le.trans hy.1)
  have hhi : (∫ y in x..q * x, y * μ.real (Ioi y)) ≤
      ∫ _y in x..q * x, q * x * μ.real (Ioi x) := by
    apply intervalIntegral.integral_mono_on hxq hfi intervalIntegrable_const
    intro y hy
    exact mul_le_mul hy.2 (hanti hy.1) measureReal_nonneg (mul_nonneg hq0.le hx.le)
  have hd : 0 < (q - 1) * x := mul_pos (sub_pos.2 hq) hx
  constructor
  · apply (le_div_iff₀ hd).2
    rw [hsplit]
    convert hlo using 1 ; simp only [intervalIntegral.integral_const, smul_eq_mul] ; ring
  · apply (div_le_iff₀ hd).2
    rw [hsplit]
    convert hhi using 1 ; simp only [intervalIntegral.integral_const, smul_eq_mul] ; ring

private theorem tendsto_of_sandwich_limits {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} {v w : ℕ → ι → ℝ} {a b : ℕ → ℝ} {d : ℝ}
    (hv : ∀ n, Tendsto (v n) l (𝓝 (a n))) (hw : ∀ n, Tendsto (w n) l (𝓝 (b n)))
    (ha : Tendsto a atTop (𝓝 d)) (hb : Tendsto b atTop (𝓝 d))
    (hbound : ∀ n, ∀ᶠ x in l, v n x ≤ u x ∧ u x ≤ w n x) :
    Tendsto u l (𝓝 d) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    obtain ⟨n, hn⟩ := (ha.eventually (lt_mem_nhds hr)).exists
    filter_upwards [(hv n).eventually (lt_mem_nhds hn), hbound n] with x hx hb
    exact hx.trans_le hb.1
  · intro r hr
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hr)).exists
    filter_upwards [(hw n).eventually (gt_mem_nhds hn), hbound n] with x hx hb
    exact hb.2.trans_lt hx

/-- A probability measure supported on the nonnegative half line has strict Cauchy tail with
constant `c` whenever its normalized second-order Laplace remainder tends to the positive constant
`c` at zero from the right. No finite-first-moment hypothesis is required; since the Laplace
premise is equivalent to `s * ℒ[y * μ(Ioi y)](s) → c`, a finite-mean law gives `c = 0`, which `hc`
excludes. -/
theorem tendsto_mul_measureReal_Ioi_of_laplace_remainder {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, 0 ≤ y) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun s : ℝ =>
      (∫ y, (1 - Real.exp (-(s * y)) * (1 + s * y)) ∂μ) / s)
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun x : ℝ => x * μ.real (Set.Ioi x)) atTop (𝓝 c) :=
by
  let M := tailMeasure μ
  let L := KaramataTransforms.laplace M
  let A := KaramataTransforms.cumulative M
  let _ : IsLocallyFiniteMeasure M := locallyFinite_tailMeasure μ
  have hrem {s : ℝ} (hs : 0 < s) :
      (∫ y, (1 - Real.exp (-(s * y)) * (1 + s * y)) ∂μ) = s ^ 2 * L s := by
    exact remainder_eq_sq_mul_laplace hμ hs
  have hscaled : Tendsto (fun s : ℝ => s * L s) (𝓝[>] 0) (𝓝 c) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := mem_Ioi.1 hs
    change (∫ y, (1 - Real.exp (-(s * y)) * (1 + s * y)) ∂μ) / s = s * L s
    rw [hrem hs0]
    calc
      s ^ 2 * L s / s = s * (s * L s) / s := by ring
      _ = s * L s := mul_div_cancel_left₀ _ hs0.ne'
  have hInv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mem_Ioi.2 (one_div_pos.2 hx)
  have hscaledx : Tendsto (fun x : ℝ => (1 / x) * L (1 / x)) atTop (𝓝 c) := by
    simpa only [Function.comp_def] using hscaled.comp hInv
  have hLpos : ∀ᶠ x in atTop, 0 < L (1 / x) := by
    filter_upwards [hscaledx.eventually (lt_mem_nhds hc),
      eventually_gt_atTop (0 : ℝ)] with x hxp hx
    by_contra hn
    have hnon : L (1 / x) ≤ 0 := le_of_not_gt hn
    have hle := mul_nonpos_of_nonneg_of_nonpos (one_div_pos.2 hx).le hnon
    linarith
  have hF : KaramataTransforms.RegularlyVaryingAtZero L (-1) := by
    rw [KaramataTransforms.RegularlyVaryingAtZero]
    simp only [neg_neg]
    refine ⟨hLpos, fun a ha => ?_⟩
    have hscale : Tendsto (fun x : ℝ => a * x) atTop atTop :=
      tendsto_id.const_mul_atTop ha
    have hlim := ((hscaledx.comp hscale).div hscaledx hc.ne').const_mul a
    have hlim' : Tendsto (fun x : ℝ =>
        a * (((1 / (a * x)) * L (1 / (a * x))) / ((1 / x) * L (1 / x))))
        atTop (𝓝 a) := by
      simpa only [Function.comp_def, Pi.div_apply, div_self hc.ne', mul_one] using hlim
    simpa only [Real.rpow_one] using hlim'.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hLpos,
        hscale.eventually hLpos] with x hx h0 ha0
      have hax : 0 < a * x := mul_pos ha hx
      field_simp [hx.ne', ha.ne', hax.ne', h0.ne', ha0.ne']
      )
  have hkr : Tendsto (fun x : ℝ => A x / L (1 / x)) atTop (𝓝 1) := by
    have hk := KaramataTransforms.laplace_tauberian_ratio M zero_le_one
      (fun _s hs => integrable_exp_tailMeasure μ hs) hF
    have hg : Real.Gamma (1 + 1) = 1 := by
      norm_num [Real.Gamma_nat_eq_factorial]
    simpa only [hg, div_one, A, L, M] using hk
  have hA : Tendsto (fun x : ℝ => A x / x) atTop (𝓝 c) := by
    have hp := hkr.mul hscaledx
    apply Tendsto.congr' ?_ (by simpa only [one_mul] using hp)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hLpos] with x hx hL
    field_simp [hL.ne', hx.ne']
  have hdiff (q : ℝ) (hq : 1 < q) : Tendsto
      (fun x : ℝ => (A (q * x) - A x) / ((q - 1) * x)) atTop (𝓝 c) := by
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hqc : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
    have hscale : Tendsto (fun x : ℝ => q * x) atTop atTop :=
      tendsto_id.const_mul_atTop hq0
    have hl := ((hA.comp hscale).const_mul (q / (q - 1))).sub
      (hA.const_mul (1 / (q - 1)))
    have hn : q / (q - 1) * c - 1 / (q - 1) * c = c := by
      field_simp [hqc]
    rw [hn] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply]
    field_simp [hqc, hq0.ne', hx.ne']

  let q : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have hq0 (n : ℕ) : 0 < q n := by
    dsimp [q]
    positivity
  have hq1 (n : ℕ) : 1 < q n := by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    dsimp [q]
    linarith
  have hq : Tendsto q atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hi := hn.const_div_atTop (1 : ℝ)
    simpa only [q, add_zero] using tendsto_const_nhds.add hi
  have ha : Tendsto (fun n => c / q n) atTop (𝓝 c) := by
    change Tendsto ((fun _ : ℕ => c) / q) atTop (𝓝 c)
    simpa only [div_one] using tendsto_const_nhds.div hq one_ne_zero
  have hb : Tendsto (fun n => q n * c) atTop (𝓝 c) := by
    simpa only [one_mul] using hq.mul_const c
  apply tendsto_of_sandwich_limits
    (v := fun n x => (A (q n * x) - A x) / ((q n - 1) * x) / q n)
    (w := fun n x => q n *
      ((A (q n * (x / q n)) - A (x / q n)) / ((q n - 1) * (x / q n))))
    (a := fun n => c / q n) (b := fun n => q n * c)
  · intro n
    exact (hdiff (q n) (hq1 n)).div_const (q n)
  · intro n
    have hs : Tendsto (fun x : ℝ => x / q n) atTop atTop :=
      (tendsto_div_const_atTop_of_pos (hq0 n)).2 tendsto_id
    exact ((hdiff (q n) (hq1 n)).comp hs).const_mul (q n)
  · exact ha
  · exact hb
  · intro n
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hb0 := tail_interval_bounds μ hx (hq1 n)
    have hb1 := tail_interval_bounds μ (div_pos hx (hq0 n)) (hq1 n)
    constructor
    · apply (div_le_iff₀ (hq0 n)).2
      simpa only [mul_comm] using hb0.2
    · have hqx : q n * (x / q n) = x := by
        field_simp [(hq0 n).ne']
      have hu := mul_le_mul_of_nonneg_left hb1.1 (hq0 n).le
      rw [hqx] at hu
      calc
        x * μ.real (Ioi x) = q n * (x / q n * μ.real (Ioi x)) := by
          field_simp [(hq0 n).ne']
        _ ≤ q n * ((A (q n * (x / q n)) - A (x / q n)) /
            ((q n - 1) * (x / q n))) := by
          simpa only [A, M, hqx] using hu


end BGW.Analysis.RegularVariation
