/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Kernel
public import BGW.Probability.LayerCakePrimitive

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slope decomposition of the index-one stable kernel

Decomposes the compensated exponential kernel into positive and negative primitive parts and
rewrites its Lévy integral by two layer-cake formulas and the jump at one.

Ported from the formalization of arXiv:2503.07530 (Kortchemski–Vetter), module
`SubcriticalCauchy/StableOneStepAux.lean` (the kernel-slope declarations and lines 460–537).
The generic layer-cake prerequisites are imported from `BGW.Probability.LayerCakePrimitive`.
The existing BGW `stableKernel` and `stableKernelIntegral` replace their source counterparts,
whose bodies are identical; the slope definitions, proofs, and mathematical statements are
otherwise unchanged. Explicit public docstrings are added. Source declarations unrelated to
this chain, including the infinite-measure layer-cake variant, are omitted.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace BGW.StableTrees.IndexOne

open BGW.Probability

noncomputable section

/-- The density in the positive-tail formula for `stableKernel`. -/
def stableKernelSlope (s u : ℝ) : ℝ :=
  if 0 < u then (if u < 1 then s * (1 - Real.exp (-s * u)) else -s * Real.exp (-s * u)) else 0

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernelSlope_eq_deriv {s u : ℝ} (hu0 : 0 < u) (hu : u ≠ 1) :
    HasDerivAt (stableKernel s) (stableKernelSlope s u) u := by
  unfold stableKernel stableKernelSlope
  simp only [hu0, ite_true]
  by_cases h : u < 1
  · have he : HasDerivAt (fun x : ℝ => Real.exp (-s * x))
        (-s * Real.exp (-s * u)) u := by
      convert ((hasDerivAt_id u).const_mul (-s)).exp using 1 <;> simp [id]; ring
    have hi : HasDerivAt (fun x : ℝ => if x ≤ 1 then s * x else 0) s u := by
      have hh : HasDerivAt (fun x : ℝ => s * x) s u := by
        simpa using (hasDerivAt_id u).const_mul s
      apply hh.congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds h] with x hx
      simp [hx.le]
    convert (he.sub_const 1).add hi using 1; simp [h]; ring
  · have hu1 : 1 < u := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hu)
    have he : HasDerivAt (fun x : ℝ => Real.exp (-s * x))
        (-s * Real.exp (-s * u)) u := by
      convert ((hasDerivAt_id u).const_mul (-s)).exp using 1 <;> simp [id]; ring
    have hi : HasDerivAt (fun x : ℝ => if x ≤ 1 then s * x else 0) 0 u := by
      apply HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const u (0 : ℝ))
      filter_upwards [eventually_gt_nhds hu1] with x hx
      simp [not_le.mpr hx]
    convert (he.sub_const 1).add hi using 1; simp [h]

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernelSlope_nonpos_of_one_le {s u : ℝ} (_hs : 0 < s) (hu : 1 ≤ u) :
    stableKernelSlope s u = -s * Real.exp (-s * u) := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  simp [stableKernelSlope, hu0, not_lt.mpr hu]

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernelSlope_nonneg_of_lt_one {s u : ℝ} (hs : 0 < s) (hu0 : 0 ≤ u)
    (hu : u < 1) : 0 ≤ stableKernelSlope s u := by
  by_cases hupos : 0 < u
  · simp only [stableKernelSlope, hupos, hu, ↓reduceIte]
    exact mul_nonneg hs.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg hs.le hu0])))
  · have hu00 : u = 0 := le_antisymm (le_of_not_gt hupos) hu0
    subst u
    simp [stableKernelSlope]

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernelSlope_abs_le {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    |stableKernelSlope s u| ≤
      if u < 1 then s ^ 2 * u else s * Real.exp (-s * u) := by
  by_cases h : u < 1
  · simp only [h, hu, ↓reduceIte, stableKernelSlope]
    rw [abs_of_nonneg (mul_nonneg hs.le (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hs.le hu.le]))))]
    have he : 1 - Real.exp (-s * u) ≤ s * u := by
      have hh := Real.add_one_le_exp (-s * u)
      nlinarith
    have hh := mul_le_mul_of_nonneg_left he hs.le
    nlinarith [sq_nonneg s]
  · simp only [h, hu, ↓reduceIte, stableKernelSlope]
    rw [abs_mul, abs_neg, abs_of_pos hs, abs_of_pos (Real.exp_pos _)]



/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma measurable_stableKernelSlope (s : ℝ) : Measurable (stableKernelSlope s) := by
  unfold stableKernelSlope
  exact Measurable.ite measurableSet_Ioi
    (Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)) measurable_const

/-- The positive and negative parts of the stable-kernel slope. -/
def stableKernelSlopePos (s u : ℝ) : ℝ :=
  (Set.Ioo 0 1).indicator (fun x => s * (1 - Real.exp (-s * x))) u

/-- The negative part of the stable-kernel slope. -/
def stableKernelSlopeNeg (s u : ℝ) : ℝ :=
  (Set.Ici 1).indicator (fun x => s * Real.exp (-s * x)) u

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernelSlope_eq_pos_sub_neg (s u : ℝ) :
    stableKernelSlope s u = stableKernelSlopePos s u - stableKernelSlopeNeg s u := by
  by_cases hu1 : u < 1
  · by_cases hu0 : 0 < u
    · have hn : ¬ 1 ≤ u := not_le.mpr hu1
      simp [stableKernelSlope, stableKernelSlopePos, stableKernelSlopeNeg, Set.indicator,
        hu1, hu0, hn]
    · have hn : ¬ 1 ≤ u := not_le.mpr hu1
      simp [stableKernelSlope, stableKernelSlopePos, stableKernelSlopeNeg, Set.indicator,
        hu1, hu0, hn]
  · have hu1' : 1 ≤ u := le_of_not_gt hu1
    have hu0 : 0 < u := zero_lt_one.trans_le hu1'
    simp [stableKernelSlope, stableKernelSlopePos, stableKernelSlopeNeg, Set.indicator,
      hu1, hu1', hu0]

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernelSlopePos_nonneg {s u : ℝ} (hs : 0 < s) :
    0 ≤ stableKernelSlopePos s u := by
  simp only [stableKernelSlopePos, Set.indicator]
  split_ifs with h
  · exact mul_nonneg hs.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hs.le h.1.le
      nlinarith)))
  · exact le_rfl

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernelSlopeNeg_nonneg {s u : ℝ} (hs : 0 < s) :
    0 ≤ stableKernelSlopeNeg s u := by
  simp only [stableKernelSlopeNeg, Set.indicator]
  split_ifs <;> positivity

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma integrable_stableKernelSlopePos (s : ℝ) : Integrable (stableKernelSlopePos s) := by
  apply IntegrableOn.integrable_indicator (s := Set.Ioo (0 : ℝ) 1) _ measurableSet_Ioo
  exact (Continuous.continuousOn (by fun_prop :
    Continuous fun x : ℝ => s * (1 - Real.exp (-s * x)))).integrableOn_Icc.mono_set
      (Set.Ioo_subset_Icc_self)

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma integrable_stableKernelSlopeNeg {s : ℝ} (hs : 0 < s) :
    Integrable (stableKernelSlopeNeg s) := by
  apply IntegrableOn.integrable_indicator (s := Set.Ici (1 : ℝ)) _ measurableSet_Ici
  have h := integrableOn_exp_mul_Ioi (a := -s) (by linarith) 1
  have hm : IntegrableOn (fun u : ℝ => s * Real.exp (-s * u)) (Set.Ioi 1) := h.const_mul s
  exact hm.congr_set_ae (MeasureTheory.Ioi_ae_eq_Ici (a := (1 : ℝ))).symm

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma continuousOn_stableKernel_Iic_one (s : ℝ) :
    ContinuousOn (stableKernel s) (Set.Iic 1) := by
  apply ContinuousOn.congr (by fun_prop : ContinuousOn
    (fun x : ℝ => Real.exp (-s * x) - 1 + s * x) (Set.Iic 1))
  intro x hx
  change x ≤ 1 at hx
  simp [stableKernel, hx]

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma integral_stableKernelSlope_zero_to_le_one {s x : ℝ} (hs : 0 < s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ t in 0..x, stableKernelSlope s t) = stableKernel s x := by
  have hderiv : ∀ y ∈ Set.Ioo 0 x, HasDerivAt (stableKernel s) (stableKernelSlope s y) y := by
    intro y hy
    exact stableKernelSlope_eq_deriv hy.1 (by linarith [hy.2])
  have hint : IntervalIntegrable (stableKernelSlope s) volume 0 x :=
    ((integrable_stableKernelSlopePos s).sub
      (integrable_stableKernelSlopeNeg hs)).intervalIntegrable.congr (fun y hy =>
        (stableKernelSlope_eq_pos_sub_neg s y).symm)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0
    ((continuousOn_stableKernel_Iic_one s).mono (Set.Icc_subset_Iic_self.trans
      (Set.Iic_subset_Iic.mpr hx1))) hderiv hint
  simpa [stableKernel] using h

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma integral_stableKernelSlope_one_to {s x : ℝ} (hs : 0 < s) (hx : 1 ≤ x) :
    (∫ t in 1..x, stableKernelSlope s t) = Real.exp (-s * x) - Real.exp (-s) := by
  let G : ℝ → ℝ := fun y => Real.exp (-s * y) - 1
  have hderiv : ∀ y ∈ Set.Ioo 1 x, HasDerivAt G (stableKernelSlope s y) y := by
    intro y hy
    have hd := stableKernelSlope_eq_deriv (s := s) (lt_trans zero_lt_one hy.1) (by linarith [hy.1])
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hy.1] with z hz
    simp [G, stableKernel, not_le.mpr hz]
  have hint : IntervalIntegrable (stableKernelSlope s) volume 1 x :=
    ((integrable_stableKernelSlopePos s).sub
      (integrable_stableKernelSlopeNeg hs)).intervalIntegrable.congr (fun y hy =>
        (stableKernelSlope_eq_pos_sub_neg s y).symm)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (by fun_prop : ContinuousOn G (Set.Icc 1 x)) hderiv hint
  simpa [G] using h

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma integral_stableKernelSlope_zero_to {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    (∫ t in 0..x, stableKernelSlope s t) = stableKernel s x + if 1 < x then s else 0 := by
  by_cases hx1 : x ≤ 1
  · simp [hx1, integral_stableKernelSlope_zero_to_le_one hs hx hx1]
  · have hx1' : 1 < x := lt_of_not_ge hx1
    have h01 : IntervalIntegrable (stableKernelSlope s) volume 0 1 :=
      ((integrable_stableKernelSlopePos s).sub
        (integrable_stableKernelSlopeNeg hs)).intervalIntegrable.congr (fun y hy =>
          (stableKernelSlope_eq_pos_sub_neg s y).symm)
    have h1x : IntervalIntegrable (stableKernelSlope s) volume 1 x :=
      ((integrable_stableKernelSlopePos s).sub
        (integrable_stableKernelSlopeNeg hs)).intervalIntegrable.congr (fun y hy =>
          (stableKernelSlope_eq_pos_sub_neg s y).symm)
    rw [← intervalIntegral.integral_add_adjacent_intervals h01 h1x,
      integral_stableKernelSlope_zero_to_le_one hs zero_le_one le_rfl,
      integral_stableKernelSlope_one_to hs hx1'.le]
    simp [stableKernel, hx1', not_le.mpr hx1']
    ring

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernel_eq_primitive_pos_sub_neg (s x : ℝ) (hs : 0 < s) (hx : 0 ≤ x) :
    stableKernel s x = (∫ t in 0..x, stableKernelSlopePos s t) -
      (∫ t in 0..x, stableKernelSlopeNeg s t) - if 1 < x then s else 0 := by
  rw [← intervalIntegral.integral_sub
    ((integrable_stableKernelSlopePos s).intervalIntegrable)
    ((integrable_stableKernelSlopeNeg hs).intervalIntegrable)]
  have heq : (fun t => stableKernelSlopePos s t - stableKernelSlopeNeg s t) =
      stableKernelSlope s := by
    funext t
    exact (stableKernelSlope_eq_pos_sub_neg s t).symm
  rw [heq, integral_stableKernelSlope_zero_to hs hx]
  ring

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernelSlopePos_le_sq {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    stableKernelSlopePos s u ≤ s ^ 2 * u := by
  by_cases hu1 : u < 1
  · rw [show stableKernelSlopePos s u = stableKernelSlope s u by
      simp [stableKernelSlopePos, stableKernelSlope, hu, hu1, Set.indicator]]
    exact (le_abs_self _).trans
      (stableKernelSlope_abs_le hs hu |>.trans_eq (by simp only [hu1, ↓reduceIte]))
  · simp [stableKernelSlopePos, Set.indicator, hu1]
    positivity

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernelSlopePos_primitive_le_sq {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    |∫ t in 0..x, stableKernelSlopePos s t| ≤ s ^ 2 * x ^ 2 := by
  have hnonneg : 0 ≤ ∫ t in 0..x, stableKernelSlopePos s t := by
    rw [intervalIntegral.integral_of_le hx]
    exact integral_nonneg_of_ae (Eventually.of_forall fun _ => stableKernelSlopePos_nonneg hs)
  rw [abs_of_nonneg hnonneg, intervalIntegral.integral_of_le hx]
  have hg : IntegrableOn (stableKernelSlopePos s) (Set.Ioc 0 x) :=
    (integrable_stableKernelSlopePos s).integrableOn
  have hc : IntegrableOn (fun _ : ℝ => s ^ 2 * x) (Set.Ioc 0 x) :=
    (continuousOn_const).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  calc
    (∫ t in Set.Ioc 0 x, stableKernelSlopePos s t)
        ≤ ∫ _t in Set.Ioc 0 x, s ^ 2 * x := by
      apply setIntegral_mono_on hg hc measurableSet_Ioc
      intro u hu
      exact (stableKernelSlopePos_le_sq hs hu.1).trans
        (mul_le_mul_of_nonneg_left hu.2 (sq_nonneg s))
    _ = s ^ 2 * x ^ 2 := by simp [max_eq_left hx]; ring

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma stableKernelSlopeNeg_primitive_eq_zero {s x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ t in 0..x, stableKernelSlopeNeg s t) = 0 := by
  rw [intervalIntegral.integral_of_le hx0]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with u hu huOne
  have hu1 : u < 1 := lt_of_le_of_ne (hu.2.trans hx1) huOne
  simp [stableKernelSlopeNeg, Set.indicator, not_le.mpr hu1]

/-- Integrability of the positive slope divided by its argument. -/
lemma oneStep_slopePos_div_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u => stableKernelSlopePos s u / u) (Ioi 0) := by
  have hc : Integrable ((Ioo (0 : ℝ) 1).indicator (fun _ => s ^ 2)) :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ => s ^ 2) (Icc 0 1)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  apply hc.integrableOn.mono'
    (((Measurable.indicator (by fun_prop) measurableSet_Ioo).div
      measurable_id).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change |stableKernelSlopePos s u / u| ≤ _
  rw [abs_of_nonneg (div_nonneg (stableKernelSlopePos_nonneg hs) hu.le)]
  by_cases hu1 : u < 1
  · rw [indicator_of_mem (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu, hu1⟩)]
    exact (div_le_iff₀ hu).mpr (by simpa [mul_comm] using stableKernelSlopePos_le_sq hs hu)
  · simp [stableKernelSlopePos, Set.indicator, hu1]

/-- Elementary estimate for the stable-kernel slope decomposition. -/
lemma oneStep_slopeNeg_div_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u => stableKernelSlopeNeg s u / u) (Ioi 0) := by
  apply (integrable_stableKernelSlopeNeg hs).integrableOn.mono'
    (((Measurable.indicator (by fun_prop) measurableSet_Ici).div
      measurable_id).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change |stableKernelSlopeNeg s u / u| ≤ _
  rw [abs_of_nonneg (div_nonneg (stableKernelSlopeNeg_nonneg hs) hu.le)]
  by_cases hu1 : 1 ≤ u
  · exact div_le_self (stableKernelSlopeNeg_nonneg hs) hu1
  · simp [stableKernelSlopeNeg, Set.indicator, hu1]

/-- Direct layer cake against `x⁻² dx`; the explicit term records the jump at one. -/
lemma oneStep_stableKernelIntegral_layercake {s : ℝ} (hs : 0 < s) :
    stableKernelIntegral s =
      (∫ u in Ioi 0, stableKernelSlopePos s u * (1 / u)) -
      (∫ u in Ioi 0, stableKernelSlopeNeg s u * (1 / u)) - s := by
  have hp := oneStep_primitive_div_sq (g := stableKernelSlopePos s)
    (Measurable.indicator (by fun_prop) measurableSet_Ioo)
    (fun _ => stableKernelSlopePos_nonneg hs) (oneStep_slopePos_div_integrable hs)
  have hn := oneStep_primitive_div_sq (g := stableKernelSlopeNeg s)
    (Measurable.indicator (by fun_prop) measurableSet_Ici)
    (fun _ => stableKernelSlopeNeg_nonneg hs) (oneStep_slopeNeg_div_integrable hs)
  have hj : IntegrableOn (fun x : ℝ => (if 1 < x then s else 0) / x ^ 2) (Ioi 0) := by
    have hi := IntegrableOn.integrable_indicator
      ((oneStep_inv_sq_tail zero_lt_one).1.const_mul s) measurableSet_Ici
    apply hi.integrableOn.congr
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with x hx
    by_cases h : 1 < x
    · simp [Set.indicator, h.le, h, div_eq_mul_inv]
    · have h' : ¬ 1 ≤ x := by grind
      simp [Set.indicator, h', h]
  have hjval : (∫ x in Ioi 0, (if 1 < x then s else 0) / x ^ 2) = s := by
    calc
      _ = ∫ x in Ioi 0, (Ioi (1 : ℝ)).indicator (fun x => s * (1 / x ^ 2)) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          by_cases h : 1 < x <;> simp [Set.indicator, h, div_eq_mul_inv]
      _ = ∫ x in Ioi 1, s * (1 / x ^ 2) := by
        rw [setIntegral_indicator measurableSet_Ioi]
        have hset : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := by
          ext x
          simp only [mem_inter_iff, mem_Ioi]
          constructor
          · exact And.right
          · intro hx; exact ⟨zero_lt_one.trans hx, hx⟩
        rw [hset]
      _ = s := by
        rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi, (oneStep_inv_sq_tail zero_lt_one).2]
        simp
  unfold stableKernelIntegral
  calc
    _ = ∫ x in Ioi 0,
        ((∫ t in 0..x, stableKernelSlopePos s t) / x ^ 2 -
        (∫ t in 0..x, stableKernelSlopeNeg s t) / x ^ 2) -
        (if 1 < x then s else 0) / x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [stableKernel_eq_primitive_pos_sub_neg s x hs hx.le]
      ring
    _ = _ := by
      have hsub := integral_sub (Integrable.sub hp.1 hn.1) hj
      simp only [Pi.sub_apply] at hsub
      rw [hsub, integral_sub hp.1 hn.1, hp.2, hn.2, hjval]
      simp only [div_eq_mul_inv, one_mul]


end
end BGW.StableTrees.IndexOne
