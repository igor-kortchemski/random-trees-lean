/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Inv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive layer-cake formulas

Real-valued layer-cake formulas for primitives of nonnegative densities, together with the
Fubini calculation for the primitive divided by the square.

Ported from the formalization of arXiv:2503.07530 (Kortchemski–Vetter), module
`SubcriticalCauchy/StableOneStepAux.lean` (lines 144–236 and 383–457). These declarations are
measure-generic and are unchanged mathematically; their namespace changes from
`SubcriticalCauchy.Bienayme` to `BGW.Probability`, and explicit public docstrings are added.
No offspring or step-law encoding appears in this module.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace BGW.Probability

noncomputable section

/-- Auxiliary real layer-cake and primitive integrability formula. -/
lemma integral_primitive_tail_of_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} {g : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hg : Integrable g)
    (hg0 : ∀ u, 0 ≤ g u) {B : ℝ}
    (hbound : ∀ x : ℝ, 0 ≤ x → |∫ t in 0..x, g t| ≤ B) :
    (∫ x, (∫ t in 0..f x, g t) ∂μ) =
      ∫ t in Set.Ioi 0, g t * μ.real {x | t ≤ f x} := by
  have hgIoi : IntegrableOn g (Set.Ioi 0) := hg.integrableOn
  have htail : Antitone (fun t : ℝ => μ.real {x | t ≤ f x}) := by
    intro a b hab
    exact measureReal_mono (fun x hx => hab.trans hx)
  have htail_meas : Measurable (fun t : ℝ => μ.real {x | t ≤ f x}) := htail.measurable
  have hprod : IntegrableOn (fun t => g t * μ.real {x | t ≤ f x}) (Set.Ioi 0) := by
    apply Integrable.mono' hgIoi
      ((hgIoi.aestronglyMeasurable.mul htail_meas.aestronglyMeasurable))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change |g t * μ.real {x | t ≤ f x}| ≤ g t
    rw [abs_of_nonneg (mul_nonneg (hg0 t) measureReal_nonneg)]
    calc
      g t * μ.real {x | t ≤ f x} ≤ g t * 1 :=
        mul_le_mul_of_nonneg_left measureReal_le_one (hg0 t)
      _ = g t := mul_one _
  have hprim_cont : Continuous (fun x : ℝ => ∫ t in 0..x, g t) := hg.continuous_primitive 0
  have hprim_comp : Integrable (fun x => ∫ t in 0..f x, g t) μ := by
    apply Integrable.of_bound (hprim_cont.measurable.comp hf).aestronglyMeasurable B
    exact Eventually.of_forall (fun x => hbound _ (hf0 x))
  have hprim_nonneg : ∀ x, 0 ≤ ∫ t in 0..f x, g t := by
    intro x
    rw [intervalIntegral.integral_of_le (hf0 x)]
    exact integral_nonneg_of_ae (Eventually.of_forall fun t => hg0 t)
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul μ
    (f := f) (g := g) (Eventually.of_forall hf0) hf.aemeasurable
    (fun _ _ => hg.intervalIntegrable) (Eventually.of_forall (fun _ => hg0 _))
  have hleft : ENNReal.ofReal (∫ x, (∫ t in 0..f x, g t) ∂μ) =
      ∫⁻ t in Set.Ioi 0, μ {x | t ≤ f x} * ENNReal.ofReal (g t) :=
    (ofReal_integral_eq_lintegral_ofReal hprim_comp
      (Eventually.of_forall hprim_nonneg)).trans hlayer
  have hright : ENNReal.ofReal (∫ t in Set.Ioi 0, g t * μ.real {x | t ≤ f x}) =
      ∫⁻ t in Set.Ioi 0, μ {x | t ≤ f x} * ENNReal.ofReal (g t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod
      (Eventually.of_forall fun t => mul_nonneg (hg0 t) measureReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [] with t
    rw [Measure.real, ENNReal.ofReal_mul (hg0 t), ENNReal.ofReal_toReal (measure_ne_top μ _),
      mul_comm]
  have hfin := congrArg ENNReal.toReal (hleft.trans hright.symm)
  have hL0 : 0 ≤ ∫ x, (∫ t in 0..f x, g t) ∂μ :=
    integral_nonneg_of_ae (Eventually.of_forall hprim_nonneg)
  have hR0 : 0 ≤ ∫ t in Set.Ioi 0, g t * μ.real {x | t ≤ f x} :=
    integral_nonneg_of_ae (Eventually.of_forall fun t => mul_nonneg (hg0 t) measureReal_nonneg)
  rw [ENNReal.toReal_ofReal hL0, ENNReal.toReal_ofReal hR0] at hfin
  exact hfin





/-- Auxiliary real layer-cake and primitive integrability formula. -/
lemma integrable_primitive_comp_of_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} {g : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hg : Integrable g) {B : ℝ}
    (hbound : ∀ x : ℝ, 0 ≤ x → |∫ t in 0..x, g t| ≤ B) :
    Integrable (fun x => ∫ t in 0..f x, g t) μ := by
  have hcont : Continuous (fun x : ℝ => ∫ t in 0..x, g t) := hg.continuous_primitive 0
  exact Integrable.of_bound (hcont.measurable.comp hf).aestronglyMeasurable B
    (Eventually.of_forall (fun x => hbound _ (hf0 x)))

/-- Auxiliary real layer-cake and primitive integrability formula. -/
lemma integrableOn_mul_measureReal_tail_of_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} {g : ℝ → ℝ}
    (_hf : Measurable f) (hg : IntegrableOn g (Set.Ioi 0)) (hg0 : ∀ u, 0 ≤ g u) :
    IntegrableOn (fun t => g t * μ.real {x | t ≤ f x}) (Set.Ioi 0) := by
  have htail : Antitone (fun t : ℝ => μ.real {x | t ≤ f x}) := by
    intro a b hab
    exact measureReal_mono (fun x hx => hab.trans hx)
  apply Integrable.mono' hg
    (hg.aestronglyMeasurable.mul htail.measurable.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change |g t * μ.real {x | t ≤ f x}| ≤ g t
  rw [abs_of_nonneg (mul_nonneg (hg0 t) measureReal_nonneg)]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ)
      (s := {x | t ≤ f x})) (hg0 t))



/-- Auxiliary real layer-cake and primitive integrability formula. -/
lemma abs_intervalIntegral_le_integral_of_nonneg {g : ℝ → ℝ}
    (hg : Integrable g) (hg0 : ∀ u, 0 ≤ g u) {x : ℝ} (hx : 0 ≤ x) :
    |∫ t in 0..x, g t| ≤ ∫ t, g t := by
  have hn : 0 ≤ ∫ t in 0..x, g t := by
    rw [intervalIntegral.integral_of_le hx]
    exact integral_nonneg_of_ae (Eventually.of_forall hg0)
  rw [abs_of_nonneg hn, intervalIntegral.integral_of_le hx]
  exact setIntegral_le_integral hg (Eventually.of_forall hg0)


/-- Auxiliary real layer-cake and primitive integrability formula. -/
lemma oneStep_inv_sq_tail {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Ici t) ∧
    (∫ x in Ici t, 1 / x ^ 2) = 1 / t := by
  have heq : (fun x : ℝ => x ^ (-2 : ℝ)) = (fun x : ℝ => 1 / x ^ 2) := by
    funext x
    simp
  constructor
  · rw [← heq]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht).congr_set_ae
      Ioi_ae_eq_Ici.symm
  · rw [integral_Ici_eq_integral_Ioi, ← heq,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht]
    norm_num [Real.rpow_neg_one]

/-- Auxiliary real layer-cake and primitive integrability formula. -/
lemma oneStep_primitive_div_sq {g : ℝ → ℝ}
    (hgm : Measurable g) (hg0 : ∀ t, 0 ≤ g t)
    (hgd : IntegrableOn (fun t => g t / t) (Ioi 0)) :
    IntegrableOn (fun x => (∫ t in 0..x, g t) / x ^ 2) (Ioi 0) ∧
    (∫ x in Ioi 0, (∫ t in 0..x, g t) / x ^ 2) =
      ∫ t in Ioi 0, g t / t := by
  let Q : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then g p.2 / p.1 ^ 2 else 0
  let v := volume.restrict (Ioi (0 : ℝ))
  have hQm : Measurable Q := by
    exact ((hgm.comp measurable_snd).div (measurable_fst.pow_const 2)).ite
      (measurableSet_le measurable_snd measurable_fst) measurable_const
  have hQ0 : ∀ p, 0 ≤ Q p := fun p => by
    dsimp [Q]
    split_ifs
    · exact div_nonneg (hg0 _) (sq_nonneg _)
    · exact le_rfl
  have hinner : ∀ t, 0 < t → Integrable (fun x => Q (x,t)) v ∧
      (∫ x, Q (x,t) ∂v) = g t / t := by
    intro t ht
    have hi := (oneStep_inv_sq_tail ht).1.const_mul (g t)
    have hfun : (fun x => Q (x,t)) = (Ici t).indicator (fun x => g t * (1 / x ^ 2)) := by
      funext x; simp [Q, Set.indicator, div_eq_mul_inv]
    have hs : Ioi (0 : ℝ) ∩ Ici t = Ici t := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      constructor
      · exact And.right
      · intro h; exact ⟨ht.trans_le h, h⟩
    rw [hfun]
    constructor
    · exact (IntegrableOn.integrable_indicator hi measurableSet_Ici).integrableOn
    · rw [setIntegral_indicator measurableSet_Ici, hs, integral_const_mul,
        (oneStep_inv_sq_tail ht).2]
      ring
  have hQi : Integrable Q (v.prod v) := by
    apply (integrable_prod_iff' hQm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hinner t ht).1
    · apply hgd.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp
      rw [show (fun x => |Q (x,t)|) = (fun x => Q (x,t)) by
        funext x; exact abs_of_nonneg (hQ0 _)]
      exact (hinner t ht).2.symm
  have hother : ∀ x, 0 < x → (∫ t, Q (x,t) ∂v) = (∫ t in 0..x, g t) / x ^ 2 := by
    intro x hx
    have hfun : (fun t => Q (x,t)) = (Iic x).indicator (fun t => g t / x ^ 2) := by
      funext t; simp [Q, Set.indicator]
    rw [hfun, setIntegral_indicator measurableSet_Iic]
    have hs : Ioi (0 : ℝ) ∩ Iic x = Ioc 0 x := by ext t; rfl
    rw [hs, integral_div, intervalIntegral.integral_of_le hx.le]
  constructor
  · exact hQi.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hother x hx)
  · calc
      _ = ∫ x, ∫ t, Q (x,t) ∂v ∂v := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact (hother x hx).symm
      _ = ∫ t, ∫ x, Q (x,t) ∂v ∂v := integral_integral_swap hQi
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hinner t ht).2

end
end BGW.Probability
