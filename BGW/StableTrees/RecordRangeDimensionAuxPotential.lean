/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.DLocBasic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import BGW.StableTrees.SupremumPotentialUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Potential of a stable subordinator

The occupation measure averaged over paths has a power density. Tonelli gives its Laplace
transform, and exponential tilting allows the use of finite-measure Laplace uniqueness.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.RecordRangeDimensionAux

/-- Canonical evaluation with time in the nonnegative half of the real line. -/
theorem measurable_realTimeEval :
    Measurable (fun p : ℝ × DLoc => p.2.1 p.1.toNNReal) :=
  DLoc.measurable_eval₂.comp
    (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))

/-- The potential measure, obtained by averaging occupation over positive times. -/
noncomputable def potential (P : Measure DLoc) : Measure ℝ :=
  (((volume : Measure ℝ).restrict (Ioi 0)).prod P).map
    (fun p => p.2.1 p.1.toNNReal)

/-- The stable potential density on positive real values. -/
noncomputable def potentialDensity (ρ κ : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (s ^ (ρ - 1) / (κ * Real.Gamma ρ)))

private theorem measurable_potentialDensity (ρ κ : ℝ) :
    Measurable (potentialDensity ρ κ) := by
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

private theorem measure_eq_of_laplace {μ ν : Measure ℝ} {L : ℝ → ℝ≥0∞}
    (hL : L 1 ≠ ∞)
    (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0)
    (hμ : ∀ q : ℝ, 0 < q → ∫⁻ s, ENNReal.ofReal (Real.exp (-q * s)) ∂μ =
      L q)
    (hν : ∀ q : ℝ, 0 < q → ∫⁻ s, ENNReal.ofReal (Real.exp (-q * s)) ∂ν =
      L q) : μ = ν := by
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-s))
  have hw : Measurable w := by fun_prop
  have hfin (m : Measure ℝ) (hm : ∫⁻ s, ENNReal.ofReal (Real.exp (-1 * s)) ∂m = L 1) :
      IsFiniteMeasure (m.withDensity w) := by
    apply isFiniteMeasure_withDensity
    have he : ∫⁻ s, w s ∂m = L 1 := by simpa [w] using hm
    exact he.trans_ne hL
  let := hfin μ (hμ 1 zero_lt_one)
  let := hfin ν (hν 1 zero_lt_one)
  have hzero (ρ : Measure ℝ) (hρ : ρ (Iio 0) = 0) :
      ρ.withDensity w (Iio 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_eq_zero.mpr hρ]
    simp
  have htilt : μ.withDensity w = ν.withDensity w := by
    apply finiteMeasure_eq_of_laplace_on_nonneg (hzero μ hμ0) (hzero ν hν0)
    intro q hq
    have hprod : ∀ s : ℝ, w s * ENNReal.ofReal (Real.exp (-q * s)) =
        ENNReal.ofReal (Real.exp (-(q + 1) * s)) := by
      intro s
      dsimp only [w]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (by fun_prop : AEStronglyMeasurable (fun s : ℝ => Real.exp (-q * s))
          (μ.withDensity w)),
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (by fun_prop : AEStronglyMeasurable (fun s : ℝ => Real.exp (-q * s))
          (ν.withDensity w))]
    rw [lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
    simp only [Pi.mul_apply]
    simp_rw [hprod]
    rw [hμ (q + 1) (by linarith), hν (q + 1) (by linarith)]
  have hnz : ∀ s, w s ≠ 0 := fun s => ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hnt : ∀ s, w s ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hback := congrArg (fun ρ : Measure ℝ => ρ.withDensity (fun s => (w s)⁻¹)) htilt
  rwa [withDensity_inv_same hw (Eventually.of_forall hnz) (Eventually.of_forall hnt),
    withDensity_inv_same hw (Eventually.of_forall hnz) (Eventually.of_forall hnt)] at hback

private theorem age_laplace {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-q * s))
      ∂volume.withDensity (potentialDensity ρ κ) = ENNReal.ofReal ((κ * q ^ ρ)⁻¹) := by
  have hg : 0 < κ * Real.Gamma ρ := mul_pos hκ (Real.Gamma_pos_of_pos hρ)
  have hi : IntegrableOn (fun s : ℝ => s ^ (ρ - 1) * Real.exp (-q * s)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := ρ - 1) (p := 1)
      (b := q) (by linarith) zero_lt_one hq
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_potentialDensity ρ κ) (by fun_prop)]
  have hfun : (fun s => potentialDensity ρ κ s * ENNReal.ofReal (Real.exp (-q * s))) =
      (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (s ^ (ρ - 1) /
        (κ * Real.Gamma ρ)) * ENNReal.ofReal (Real.exp (-q * s))) := by
    funext s
    by_cases hs : 0 < s <;> simp [potentialDensity, hs]
  change (∫⁻ s, potentialDensity ρ κ s * ENNReal.ofReal (Real.exp (-q * s))) = _
  rw [hfun, lintegral_indicator measurableSet_Ioi]
  have hc : (fun s => ENNReal.ofReal (s ^ (ρ - 1) / (κ * Real.Gamma ρ)) *
      ENNReal.ofReal (Real.exp (-q * s))) =ᵐ[volume.restrict (Ioi 0)]
      (fun s => ENNReal.ofReal ((s ^ (ρ - 1) * Real.exp (-q * s)) /
        (κ * Real.Gamma ρ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hs.le _) hg.le)]
    congr 1
    ring
  calc
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
        ((s ^ (ρ - 1) * Real.exp (-q * s)) / (κ * Real.Gamma ρ)) :=
      lintegral_congr_ae hc
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le) hg.le)]
      congr 1
      rw [integral_div]
      rw [show (∫ s : ℝ in Ioi 0, s ^ (ρ - 1) * Real.exp (-q * s)) =
        (1 / q) ^ ρ * Real.Gamma ρ by
          simpa only [neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi hρ hq]
      rw [one_div, Real.inv_rpow hq.le]
      field_simp [ne_of_gt hκ, (Real.Gamma_pos_of_pos hρ).ne',
        (Real.rpow_pos_of_pos hq ρ).ne']

/-- The increment Laplace identity in extended-integral form. -/
theorem lintegral_exp_neg_increment {P : Measure DLoc} [IsProbabilityMeasure P]
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1) {s t : ℝ≥0} (hst : s ≤ t)
    {q : ℝ} (hq : 0 ≤ q) {a : ℝ}
    (hL : ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P = a) :
    ∫⁻ f, ENNReal.ofReal (Real.exp (-q * (f.1 t - f.1 s))) ∂P = ENNReal.ofReal a := by
  have hm := ((DLoc.measurable_eval t).sub (DLoc.measurable_eval s)).const_mul (-q) |>.exp
  have hi : Integrable (fun f : DLoc => Real.exp (-q * (f.1 t - f.1 s))) P := by
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [hmono] with f hf
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq)
      (sub_nonneg.mpr (hf hst)))
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), hL]

private theorem potential_laplace {P : Measure DLoc} [IsProbabilityMeasure P] {ρ κ : ℝ}
    (hκ : 0 < κ) (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hL : ∀ t : ℝ≥0, ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 0)) ∂P = Real.exp (-κ * (t : ℝ) * q ^ ρ))
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-q * y)) ∂potential P =
      ENNReal.ofReal ((κ * q ^ ρ)⁻¹) := by
  have hEval := measurable_realTimeEval
  rw [potential, lintegral_map (by fun_prop) hEval,
    lintegral_prod _ ((hEval.const_mul (-q)).exp.ennreal_ofReal).aemeasurable]
  have hA : 0 < κ * q ^ ρ := mul_pos hκ (Real.rpow_pos_of_pos hq _)
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(κ * q ^ ρ) * x)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      calc
        _ = ∫⁻ f, ENNReal.ofReal (Real.exp (-q * (f.1 x.toNNReal - f.1 0))) ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hzero] with f hf
          simp [hf]
        _ = _ := by
          rw [lintegral_exp_neg_increment hmono zero_le hq.le (hL _ _ hq.le)]
          rw [Real.coe_toNNReal _ (le_of_lt hx)]
          congr 2
          ring
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hA) 0)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      congr 1
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hA) 0]
      simp [div_eq_mul_inv]

/-- The stable potential has power density, with the scale of the given Laplace exponent. -/
theorem potential_eq_withDensity {P : Measure DLoc} [IsProbabilityMeasure P] {ρ κ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hL : ∀ t : ℝ≥0, ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 0)) ∂P = Real.exp (-κ * (t : ℝ) * q ^ ρ)) :
    potential P = volume.withDensity (potentialDensity ρ κ) := by
  have hU0 : potential P (Iio 0) = 0 := by
    rw [potential, Measure.map_apply measurable_realTimeEval measurableSet_Iio,
      Measure.prod_apply (measurable_realTimeEval measurableSet_Iio)]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with x
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hzero, hmono] with f hf hm
    exact not_lt_of_ge (hf ▸ hm (zero_le (a := x.toNNReal)))
  have hD0 : volume.withDensity (potentialDensity ρ κ) (Iio 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
    have hn : ¬ 0 < s := not_lt_of_ge (show s < 0 from hs).le
    simp [potentialDensity, hn]
  exact measure_eq_of_laplace (L := fun q => ENNReal.ofReal ((κ * q ^ ρ)⁻¹))
    ENNReal.ofReal_ne_top hU0 hD0
    (fun _ hq => potential_laplace hκ hzero hmono hL hq)
    (fun _ hq => age_laplace hρ hκ hq)

private theorem density_Ioc_zero {ρ κ b : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hb : 0 < b) :
    ∫⁻ y in Ioc 0 b, potentialDensity ρ κ y =
      ENNReal.ofReal (b ^ ρ / (κ * Real.Gamma (1 + ρ))) := by
  have hden : 0 < κ * Real.Gamma ρ := mul_pos hκ (Real.Gamma_pos_of_pos hρ)
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
    (r := ρ - 1) (by linarith)).1.div_const (κ * Real.Gamma ρ)
  have he : potentialDensity ρ κ =ᵐ[volume.restrict (Ioc 0 b)]
      (fun y => ENNReal.ofReal (y ^ (ρ - 1) / (κ * Real.Gamma ρ))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    have hy' : 0 < y := hy.1
    simp [potentialDensity, hy']
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    exact div_nonneg (Real.rpow_nonneg (show 0 < y from hy.1).le _) hden.le)]
  congr 1
  rw [integral_div, ← intervalIntegral.integral_of_le hb.le,
    integral_rpow (Or.inl (by linarith : -1 < ρ - 1))]
  rw [sub_add_cancel, Real.zero_rpow hρ.ne', sub_zero, add_comm 1 ρ, Real.Gamma_add_one hρ.ne']
  ring

private theorem potentialDensity_antitone_pos {ρ κ x y : ℝ}
    (hρ : 0 < ρ ∧ ρ ≤ 1) (hκ : 0 < κ) (hx : 0 < x) (hxy : x ≤ y) :
    potentialDensity ρ κ y ≤ potentialDensity ρ κ x := by
  have hy := hx.trans_le hxy
  simp only [potentialDensity, indicator_of_mem (mem_Ioi.mpr hx),
    indicator_of_mem (mem_Ioi.mpr hy)]
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx hxy (sub_nonpos.mpr hρ.2))
    (mul_pos hκ (Real.Gamma_pos_of_pos hρ.1)).le

/-- The potential mass of a closed ball is bounded by the mass of an interval of the same
length starting at zero. -/
theorem potential_closedBall_le {P : Measure DLoc} {ρ κ : ℝ}
    (hρ : 0 < ρ ∧ ρ ≤ 1) (hκ : 0 < κ)
    (hU : potential P = volume.withDensity (potentialDensity ρ κ)) (x : ℝ)
    {r : ℝ} (hr : 0 < r) :
    potential P (Metric.closedBall x r) ≤
      ENNReal.ofReal ((2 * r) ^ ρ / (κ * Real.Gamma (1 + ρ))) := by
  rw [hU, Real.closedBall_eq_Icc, withDensity_apply _ measurableSet_Icc,
    ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))]
  rw [← density_Ioc_zero hρ.1 hκ (by positivity : 0 < 2 * r)]
  by_cases ha : 0 ≤ x - r
  · let a := x - r
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft a
    have hmp : MeasurePreserving e (volume : Measure ℝ) volume :=
      measurePreserving_add_left volume a
    have himage : e '' Ioc 0 (2 * r) = Ioc (x - r) (x + r) := by
      change (fun y : ℝ => a + y) '' Ioc 0 (2 * r) = _
      rw [image_const_add_Ioc, add_zero, show a + 2 * r = x + r by dsimp [a]; ring]
    rw [← himage, ← hmp.setLIntegral_comp_emb e.measurableEmbedding]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    exact potentialDensity_antitone_pos hρ hκ hy.1 (by change y ≤ a + y; linarith)
  · calc
      _ ≤ ∫⁻ y in Ioc 0 (2 * r), potentialDensity ρ κ y := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ Ioc 0 (2 * r)
        · rw [indicator_of_mem hy]
          exact indicator_le_self _ _ _
        · rw [indicator_of_notMem hy]
          by_cases hz : y ∈ Ioc (x - r) (x + r)
          · rw [indicator_of_mem hz]
            have hy0 : ¬ 0 < y := by
              intro hy'
              apply hy
              exact ⟨hy', hz.2.trans (by linarith)⟩
            simp [potentialDensity, hy0]
          · rw [indicator_of_notMem hz]

/-- Occupation measure of a canonical path up to a finite horizon. -/
noncomputable def occupation (f : DLoc) (t : ℝ≥0) : Measure ℝ :=
  (volume.restrict (Icc 0 (t : ℝ))).map (fun u => f.1 u.toNNReal)

private theorem measurable_pathRealTime (f : DLoc) :
    Measurable (fun u : ℝ => f.1 u.toNNReal) :=
  measurable_realTimeEval.comp (measurable_id.prodMk measurable_const)

/-- The occupation measure assigns the closed range the full length of the time interval. -/
theorem occupation_closedRange (f : DLoc) (t : ℝ≥0) :
    occupation f t (closure (f.1 '' Icc 0 t)) = (t : ℝ≥0∞) := by
  rw [occupation, Measure.map_apply (measurable_pathRealTime f) isClosed_closure.measurableSet,
    Measure.restrict_apply (measurable_pathRealTime f isClosed_closure.measurableSet)]
  have hset : (fun u : ℝ => f.1 u.toNNReal) ⁻¹' closure (f.1 '' Icc 0 t) ∩ Icc 0 (t : ℝ) =
      Icc 0 (t : ℝ) := by
    apply inter_eq_right.mpr
    intro u hu
    apply subset_closure
    exact ⟨u.toNNReal, ⟨zero_le, by exact_mod_cast (Real.coe_toNNReal _ hu.1).trans_le hu.2⟩,
      rfl⟩
  rw [hset, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- The expected finite-horizon occupation mass is bounded by the potential measure. -/
theorem lintegral_occupation_le_potential {P : Measure DLoc} [IsProbabilityMeasure P]
    (t : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ f, occupation f t A ∂P ≤ potential P A := by
  let E := (fun p : ℝ × DLoc => p.2.1 p.1.toNNReal) ⁻¹' A
  have hE : MeasurableSet E := measurable_realTimeEval hA
  have hprod :
      ∫⁻ f, occupation f t A ∂P = ((volume.restrict (Icc 0 (t : ℝ))).prod P) E := by
    rw [Measure.prod_apply_symm hE]
    simp only [occupation, Measure.map_apply (measurable_pathRealTime _) hA]
    rfl
  rw [hprod, potential, Measure.map_apply measurable_realTimeEval hA,
    Measure.prod_apply hE, Measure.prod_apply hE, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact lintegral_mono_set (fun _ hx => hx.1)

/-- An increment and the position at its duration have the same law. -/
theorem map_increment_eq {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ))
    {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun f : DLoc => f.1 t - f.1 s) = P.map (fun f : DLoc => f.1 (t - s)) := by
  let X : DLoc → ℝ := fun f => f.1 t - f.1 s
  let Y : DLoc → ℝ := fun f => f.1 (t - s)
  have hX : Measurable X := (DLoc.measurable_eval t).sub (DLoc.measurable_eval s)
  have hY : Measurable Y := DLoc.measurable_eval _
  let : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure (P.map Y) := Measure.isFiniteMeasure_map _ _
  have hX0 : P.map X (Iio 0) = 0 := by
    rw [Measure.map_apply hX measurableSet_Iio]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hmono] with f hf
    exact not_lt_of_ge (sub_nonneg.mpr (hf hst))
  have hY0 : P.map Y (Iio 0) = 0 := by
    rw [Measure.map_apply hY measurableSet_Iio]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hzero, hmono] with f hz hf
    exact not_lt_of_ge (hz ▸ hf (zero_le (a := t - s)))
  change P.map X = P.map Y
  apply finiteMeasure_eq_of_laplace_on_nonneg hX0 hY0
  intro q hq
  have hm : Measurable (fun y : ℝ => Real.exp (-q * y)) := by fun_prop
  rw [integral_map hX.aemeasurable hm.aestronglyMeasurable,
    integral_map hY.aemeasurable hm.aestronglyMeasurable]
  change (∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P) =
    ∫ f, Real.exp (-q * f.1 (t - s)) ∂P
  rw [hL s t hst q hq.le]
  have h := hL 0 (t - s) zero_le q hq.le
  rw [tsub_zero] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [hzero] with f hf
  simp [hf]

private theorem probability_increment_closedBall {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ))
    {s t : ℝ≥0} (hst : s ≤ t) (r : ℝ) :
    P {f : DLoc | f.1 t ∈ Metric.closedBall (f.1 s) r} =
      P {f : DLoc | f.1 (t - s) ∈ Metric.closedBall (0 : ℝ) r} := by
  let X : DLoc → ℝ := fun f => f.1 t - f.1 s
  let Y : DLoc → ℝ := fun f => f.1 (t - s)
  have hX : Measurable X := (DLoc.measurable_eval t).sub (DLoc.measurable_eval s)
  have hY : Measurable Y := DLoc.measurable_eval _
  have hmap : P.map X = P.map Y := map_increment_eq hzero hmono hL hst
  have h := congrArg (fun m : Measure ℝ => m (Metric.closedBall (0 : ℝ) r)) hmap
  rw [Measure.map_apply hX Metric.isClosed_closedBall.measurableSet,
    Measure.map_apply hY Metric.isClosed_closedBall.measurableSet] at h
  change P {f : DLoc | dist (f.1 t) (f.1 s) ≤ r} = P {f : DLoc | dist (Y f) 0 ≤ r}
  simpa only [X, Y, Metric.closedBall, preimage_ofPred_eq, Real.dist_eq, sub_zero] using h

/-- Occupation at an evaluated centre is a measurable function of the path and centre time. -/
theorem measurable_occupation_at_eval (t : ℝ≥0) (r : ℝ) :
    Measurable (fun p : DLoc × ℝ =>
      occupation p.1 t (Metric.closedBall (p.1.1 p.2.toNNReal) r)) := by
  let E : Set ((DLoc × ℝ) × ℝ) :=
    {p | dist (p.1.1.1 p.2.toNNReal) (p.1.1.1 p.1.2.toNNReal) ≤ r}
  have h₁ : Measurable (fun p : (DLoc × ℝ) × ℝ => p.1.1.1 p.2.toNNReal) :=
    measurable_realTimeEval.comp (measurable_snd.prodMk (measurable_fst.fst))
  have h₂ : Measurable (fun p : (DLoc × ℝ) × ℝ => p.1.1.1 p.1.2.toNNReal) :=
    measurable_realTimeEval.comp (measurable_fst.snd.prodMk measurable_fst.fst)
  have hE : MeasurableSet E := measurableSet_le (h₁.dist h₂) measurable_const
  have he (p : DLoc × ℝ) :
      occupation p.1 t (Metric.closedBall (p.1.1 p.2.toNNReal) r) =
        (volume.restrict (Icc 0 (t : ℝ))) (Prod.mk p ⁻¹' E) := by
    rw [occupation, Measure.map_apply (measurable_pathRealTime _)
      Metric.isClosed_closedBall.measurableSet]
    rfl
  simp_rw [he]
  exact measurable_measure_prodMk_left hE

/-- The mean occupation near an evaluated centre is bounded by twice the potential at zero.
The two factors come from times after and before the centre time. -/
theorem lintegral_occupation_at_eval_le {P : Measure DLoc} [IsProbabilityMeasure P]
    {ρ κ : ℝ} (hzero : ∀ᵐ f : DLoc ∂P, f.1 0 = 0)
    (hmono : ∀ᵐ f : DLoc ∂P, Monotone f.1)
    (hL : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
      ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂P =
        Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ))
    (t s : ℝ≥0) (r : ℝ) :
    ∫⁻ f, occupation f t (Metric.closedBall (f.1 s) r) ∂P ≤
      2 * potential P (Metric.closedBall 0 r) := by
  let A := Metric.closedBall (0 : ℝ) r
  let T := (volume : Measure ℝ).restrict (Icc 0 (t : ℝ))
  let E : Set (ℝ × DLoc) := {p | p.2.1 p.1.toNNReal ∈ Metric.closedBall (p.2.1 s) r}
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_realTimeEval.dist ((DLoc.measurable_eval s).comp measurable_snd))
      measurable_const
  let g : ℝ → ℝ≥0∞ := fun u => P {f : DLoc | f.1 u.toNNReal ∈ A}
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hU : potential P A = ∫⁻ u in Ioi (0 : ℝ), g u := by
    rw [potential, Measure.map_apply measurable_realTimeEval hA,
      Measure.prod_apply (measurable_realTimeEval hA)]
    rfl
  have hprod :
      ∫⁻ f, occupation f t (Metric.closedBall (f.1 s) r) ∂P = (T.prod P) E := by
    rw [Measure.prod_apply_symm hE]
    simp only [occupation, Measure.map_apply (measurable_pathRealTime _)
      Metric.isClosed_closedBall.measurableSet]
    rfl
  rw [hprod, Measure.prod_apply hE, hU]
  have htim : (∫⁻ u, P (Prod.mk u ⁻¹' E) ∂T) =
      ∫⁻ u, g (|u - (s : ℝ)|) ∂T := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with u hu
    have hu0 : 0 ≤ u := hu.1
    by_cases hus : (s : ℝ) ≤ u
    · have hst : s ≤ u.toNNReal := by exact_mod_cast (Real.coe_toNNReal u hu0).symm ▸ hus
      have ht : (u - (s : ℝ)).toNNReal = u.toNNReal - s := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr hus), NNReal.coe_sub hst,
          Real.coe_toNNReal _ hu0]
      rw [abs_of_nonneg (sub_nonneg.mpr hus)]
      change P {f : DLoc | f.1 u.toNNReal ∈ Metric.closedBall (f.1 s) r} = _
      simpa only [g, A, ht] using probability_increment_closedBall hzero hmono hL hst r
    · have hus' : u ≤ (s : ℝ) := le_of_not_ge hus
      have hst : u.toNNReal ≤ s := by exact_mod_cast (Real.coe_toNNReal u hu0).symm ▸ hus'
      have ht : ((s : ℝ) - u).toNNReal = s - u.toNNReal := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr hus'), NNReal.coe_sub hst,
          Real.coe_toNNReal _ hu0]
      rw [abs_of_nonpos (sub_nonpos.mpr hus'), neg_sub]
      have hsym : Prod.mk u ⁻¹' E =
          {f : DLoc | f.1 s ∈ Metric.closedBall (f.1 u.toNNReal) r} := by
        ext f
        change dist (f.1 u.toNNReal) (f.1 s) ≤ r ↔ dist (f.1 s) (f.1 u.toNNReal) ≤ r
        rw [dist_comm]
      rw [hsym]
      simpa only [g, A, ht] using probability_increment_closedBall hzero hmono hL hst r
  rw [htim]
  have hsplit : (∫⁻ u : ℝ, g (|u - (s : ℝ)|)) =
      (∫⁻ u in Iio (s : ℝ), g (|u - (s : ℝ)|)) +
        ∫⁻ u in Ioi (s : ℝ), g (|u - (s : ℝ)|) := by
    have hdisj : Disjoint (Iio (s : ℝ)) (Ioi (s : ℝ)) :=
      disjoint_left.mpr fun _ h₁ h₂ => lt_asymm h₁ h₂
    rw [← lintegral_union measurableSet_Ioi hdisj,
      Iio_union_Ioi, Measure.restrict_congr_set
        (ae_eq_univ.mpr (by simp : volume ({(s : ℝ)}ᶜ)ᶜ = 0)),
      Measure.restrict_univ]
  have hpos :
      (∫⁻ u in Ioi (s : ℝ), g (|u - (s : ℝ)|)) = ∫⁻ u in Ioi (0 : ℝ), g u := by
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft (s : ℝ)
    have he : MeasurePreserving e (volume : Measure ℝ) volume :=
      measurePreserving_add_left volume _
    have him : e '' Ioi (0 : ℝ) = Ioi (s : ℝ) := by
      change (fun x : ℝ => (s : ℝ) + x) '' Ioi 0 = _
      rw [image_const_add_Ioi, add_zero]
    rw [← him, ← he.setLIntegral_comp_emb e.measurableEmbedding]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    change g (|(s : ℝ) + u - (s : ℝ)|) = g u
    rw [add_sub_cancel_left, abs_of_pos hu]
  have hneg :
      (∫⁻ u in Iio (s : ℝ), g (|u - (s : ℝ)|)) = ∫⁻ u in Ioi (0 : ℝ), g u := by
    let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft (s : ℝ))
    have he : MeasurePreserving e (volume : Measure ℝ) volume :=
      (measurePreserving_add_left volume _).comp (Measure.measurePreserving_neg _)
    have him : e '' Ioi (0 : ℝ) = Iio (s : ℝ) := by
      ext u
      change (∃ x ∈ Ioi (0 : ℝ), (s : ℝ) + -x = u) ↔ u < (s : ℝ)
      constructor
      · rintro ⟨x, hx, rfl⟩
        linarith [show 0 < x from hx]
      · intro hu
        exact ⟨(s : ℝ) - u, sub_pos.mpr hu, by ring⟩
    rw [← him, ← he.setLIntegral_comp_emb e.measurableEmbedding]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    change g (|(s : ℝ) + -u - (s : ℝ)|) = g u
    rw [add_sub_cancel_left, abs_neg, abs_of_pos hu]
  calc
    _ ≤ ∫⁻ u : ℝ, g (|u - (s : ℝ)|) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by rw [hsplit, hpos, hneg, two_mul]

end BGW.StableTrees.RecordRangeDimensionAux
