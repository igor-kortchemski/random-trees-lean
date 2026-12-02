/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingale
import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAuxDensity
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The fixed point of the critical `d`-ary derivative-martingale limit

Implementation helpers for `CriticalDaryDerivativeTail`. Let `D` be the critical `d`-ary
derivative-martingale limit under the critical `d`-ary field law and `φ(s) = E[exp (-s D)]` its
Laplace transform. Almost surely `D` satisfies the root smoothing identity
`D = ∑ i : Fin d, exp (ρ Xᵢ) Dᵢ`, where `Xᵢ = E - Iᵢ` are the root displacements and the
`Dᵢ` are the limits of all `d` child subfields. Since the root is independent of the `d` iid
child fields, `φ` solves the Laplace fixed-point equation
`φ(s) = ∫ (∫ φ(s exp (ρ (e - z))) Exp_λ(dz))^d Exp_1(de)`. By induction through the root
decomposition, the generation products `∏_{|u| = n} φ(s exp (ρ V(u)))` have mean `φ(s)` for
every `n`.
-/



public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

variable (d : ℕ) (hd : 2 ≤ d)

open BGW.LocallyFinite

/-- The Laplace transform `φ(s) = E[exp(-s*D)]` of the critical `d`-ary derivative-martingale
limit under its branching-field law. It satisfies `φ(0) = 1`. For `s < 0`, a nonintegrable
integrand gives Lean's totalized integral value zero. -/
@[expose] def criticalDaryDerivativeLaplace (d : ℕ) (hd : 2 ≤ d) (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (-(s * criticalDaryDerivativeMartingaleLimit d hd ω))
    ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)

local notation "𝐏" => fieldLaw (sharedShiftCriticalDaryLaw d hd)
local notation "𝐃" => criticalDaryDerivativeMartingaleLimit d hd

private instance : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem expRate_probability (d : ℕ) (hd : 2 ≤ d) :
    IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
  isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos
    (CriticalDaryProgenyEstimatesAux.one_lt_toReal_natCast hd))

/-- The law of the shared unit clock and the iid sibling-clock sequence of the root. -/
private abbrev sourceLaw (d : ℕ) (hd : 2 ≤ d) : Measure ((ℕ × ℝ) × (ℕ → ℝ)) :=
  let _ := expRate_probability d hd
  ((Measure.dirac d).prod (expMeasure (1 : ℝ))).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure (sharedShiftCriticalRate d))

/-! ## Almost-sure inputs -/

private theorem ae_criticalDary_count :
    ∀ᵐ ω ∂𝐏, ∀ u, (ω u).1 = d :=
  CriticalDaryDerivativeMartingaleAux.ae_count hd

private theorem ae_dary_reproduction : ∀ᵐ r ∂sharedShiftCriticalDaryLaw d hd, r.1 = d :=
  CriticalDaryDerivativeMartingaleAux.ae_litter hd

private theorem ae_tendsto_criticalDaryAdditiveMartingale_zero_aux :
    ∀ᵐ ω ∂𝐏, Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) atTop (𝓝 0) :=
  (CriticalDaryDerivativeMartingaleAux.tilted_additive_zero_and_upper_bound hd).mono
    fun _ h => h.1

/-- Almost surely the critical additive martingale tends to zero. -/
theorem ae_tendsto_criticalDaryAdditiveMartingale_zero :
    ∀ᵐ ω ∂𝐏, Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) atTop (𝓝 0) :=
  ae_tendsto_criticalDaryAdditiveMartingale_zero_aux d hd

private theorem sum_derivative_cons (ω : ReproductionField) (j n : ℕ) :
    -(∑ u ∈ generation (tree (subfield ω j)) n,
      position 0 ω (j :: u) * Real.exp (sharedShiftCriticalTilt d * position 0 ω (j :: u))) =
    Real.exp (sharedShiftCriticalTilt d * (ω []).2 (j - 1)) *
      (criticalDaryDerivativeMartingale d hd n (subfield ω j) -
        (ω []).2 (j - 1) * ∑ u ∈ generation (tree (subfield ω j)) n,
          Real.exp (sharedShiftCriticalTilt d * position 0 (subfield ω j) u)) := by
  rw [criticalDaryDerivativeMartingale, sub_eq_add_neg, ← neg_add, mul_neg, neg_inj]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hp : position 0 ω (j :: u) =
      (ω []).2 (j - 1) + position 0 (subfield ω j) u := by
    simp [position_eq_add_sum_increments]
  rw [hp, mul_add, Real.exp_add]
  ring

/-- Almost surely the derivative-martingale limit satisfies the root smoothing identity. -/
private theorem ae_criticalDaryDerivativeMartingaleLimit_root :
    ∀ᵐ ω ∂𝐏, criticalDaryDerivativeMartingaleLimit d hd ω =
      ∑ i : Fin d, Real.exp (sharedShiftCriticalTilt d * (ω []).2 i) *
        criticalDaryDerivativeMartingaleLimit d hd (subfield ω (i.val + 1)) := by
  have hsub (j : ℕ) : ∀ᵐ ω ∂𝐏,
      Tendsto (fun n => criticalDaryDerivativeMartingale d hd n (subfield ω j)) atTop
        (𝓝 (criticalDaryDerivativeMartingaleLimit d hd (subfield ω j))) ∧
      Tendsto (fun n => ∑ u ∈ generation (tree (subfield ω j)) n,
        Real.exp (sharedShiftCriticalTilt d * position 0 (subfield ω j) u)) atTop (𝓝 0) := by
    have h : ∀ᵐ ζ ∂𝐏.map (fun ω => subfield ω j),
        Tendsto (fun n => criticalDaryDerivativeMartingale d hd n ζ) atTop
          (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ζ)) ∧
        Tendsto (fun n => ∑ u ∈ generation (tree ζ) n,
          Real.exp (sharedShiftCriticalTilt d * position 0 ζ u)) atTop (𝓝 0) := by
      rw [fieldLaw_map_subfield]
      exact (ae_tendsto_criticalDaryDerivativeMartingale d hd).and
        (ae_tendsto_criticalDaryAdditiveMartingale_zero_aux d hd)
    exact ae_of_ae_map (measurable_subfield j).aemeasurable h
  filter_upwards [ae_tendsto_criticalDaryDerivativeMartingale d hd,
    ae_all_iff.mpr hsub, ae_criticalDary_count d hd] with ω hω hj hb
  apply tendsto_nhds_unique (hω.comp (tendsto_add_atTop_nat 1))
  have hlocal (j : ℕ)
      (hdj : Tendsto (fun n => criticalDaryDerivativeMartingale d hd n (subfield ω j)) atTop
        (𝓝 (criticalDaryDerivativeMartingaleLimit d hd (subfield ω j))))
      (hw : Tendsto (fun n => ∑ u ∈ generation (tree (subfield ω j)) n,
        Real.exp (sharedShiftCriticalTilt d * position 0 (subfield ω j) u)) atTop (𝓝 0)) :
      Tendsto (fun n => -(∑ u ∈ generation (tree (subfield ω j)) n,
        position 0 ω (j :: u) * Real.exp (sharedShiftCriticalTilt d * position 0 ω (j :: u))))
        atTop (𝓝 (Real.exp (sharedShiftCriticalTilt d * (ω []).2 (j - 1)) *
          criticalDaryDerivativeMartingaleLimit d hd (subfield ω j))) := by
    simp_rw [sum_derivative_cons d hd]
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := Real.exp (sharedShiftCriticalTilt d * (ω []).2 (j - 1)))).mul
        (hdj.sub ((tendsto_const_nhds (x := (ω []).2 (j - 1))).mul hw))
  have heq (n : ℕ) : criticalDaryDerivativeMartingale d hd (n + 1) ω =
      ∑ i : Fin d, -(∑ u ∈ generation (tree (subfield ω (i.val + 1))) n,
        position 0 ω ((i.val + 1) :: u) *
          Real.exp (sharedShiftCriticalTilt d * position 0 ω ((i.val + 1) :: u))) := by
    rw [criticalDaryDerivativeMartingale, CriticalDaryDerivativeMartingaleAux.sum_succ (hb []) n,
      ← Finset.sum_neg_distrib]
  have hlim := tendsto_finsetSum Finset.univ fun (i : Fin d) _ =>
    hlocal (i.val + 1) (hj (i.val + 1)).1 (hj (i.val + 1)).2
  simpa only [Function.comp_def, heq, Nat.add_sub_cancel] using hlim

private theorem ae_subfield {p : ReproductionField → Prop}
    (hp : ∀ᵐ ω ∂𝐏, p ω) (j : ℕ) :
    ∀ᵐ ω ∂𝐏, p (subfield ω j) := by
  have h : ∀ᵐ η ∂𝐏.map (fun ω => subfield ω j), p η := by rwa [fieldLaw_map_subfield]
  exact ae_of_ae_map (measurable_subfield j).aemeasurable h

/-! ## Elementary properties of the Laplace transform -/

/-- The nonnegative part of the derivative-martingale limit; it agrees with the limit almost
surely and makes the Laplace integrands bounded everywhere. -/
private def posLimit (ω : ReproductionField) : ℝ := max (𝐃 ω) 0

private theorem measurable_posLimit : Measurable (posLimit d hd) :=
  (measurable_criticalDaryDerivativeMartingaleLimit d hd).max measurable_const

private theorem posLimit_ae_eq : posLimit d hd =ᵐ[𝐏] 𝐃 :=
  (ae_criticalDaryDerivativeMartingaleLimit_pos d hd).mono fun _ h => max_eq_left h.le

private theorem laplace_eq_posLimit (s : ℝ) :
    criticalDaryDerivativeLaplace d hd s = ∫ ω, Real.exp (-(s * posLimit d hd ω)) ∂𝐏 :=
  integral_congr_ae ((posLimit_ae_eq d hd).mono fun _ h => by simp only [h])

private theorem exp_neg_mul_mem {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    0 ≤ Real.exp (-(s * x)) ∧ Real.exp (-(s * x)) ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx))⟩

private theorem integrable_exp_neg_mul_posLimit {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω => Real.exp (-(s * posLimit d hd ω))) 𝐏 := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
  · exact (Real.measurable_exp.comp
      (measurable_const.mul (measurable_posLimit d hd)).neg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_neg_mul_mem hs (le_max_right _ _)).2

/-- The Laplace transform is nonnegative. -/
theorem criticalDaryDerivativeLaplace_nonneg (s : ℝ) :
    0 ≤ criticalDaryDerivativeLaplace d hd s :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- The Laplace transform is at most one on the nonnegative half line. -/
theorem criticalDaryDerivativeLaplace_le_one {s : ℝ} (hs : 0 ≤ s) :
    criticalDaryDerivativeLaplace d hd s ≤ 1 := by
  rw [laplace_eq_posLimit d hd]
  calc (∫ ω, Real.exp (-(s * posLimit d hd ω)) ∂𝐏) ≤ ∫ _ω, (1 : ℝ) ∂𝐏 :=
        integral_mono (integrable_exp_neg_mul_posLimit d hd hs) (integrable_const 1)
          fun _ => (exp_neg_mul_mem hs (le_max_right _ _)).2
    _ = 1 := by simp

/-- The Laplace transform equals one at zero. -/
theorem criticalDaryDerivativeLaplace_zero : criticalDaryDerivativeLaplace d hd 0 = 1 := by
  simp [criticalDaryDerivativeLaplace]

/-- The Laplace transform is measurable. -/
private theorem measurable_criticalDaryDerivativeLaplace :
    Measurable (criticalDaryDerivativeLaplace d hd) := by
  have h : StronglyMeasurable (fun p : ℝ × ReproductionField =>
      Real.exp (-(p.1 * criticalDaryDerivativeMartingaleLimit d hd p.2))) :=
    (Real.measurable_exp.comp (measurable_fst.mul
      ((measurable_criticalDaryDerivativeMartingaleLimit d hd).comp
        measurable_snd)).neg).stronglyMeasurable
  exact (h.integral_prod_right' (ν := 𝐏)).measurable

/-- The Laplace transform is antitone on the nonnegative half line. -/
theorem antitoneOn_criticalDaryDerivativeLaplace :
    AntitoneOn (criticalDaryDerivativeLaplace d hd) (Set.Ici 0) := by
  intro s hs t ht hst
  rw [laplace_eq_posLimit d hd, laplace_eq_posLimit d hd]
  refine integral_mono (integrable_exp_neg_mul_posLimit d hd ht)
    (integrable_exp_neg_mul_posLimit d hd hs) fun ω => ?_
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst (le_max_right _ _)))

/-- The Laplace transform is continuous on the nonnegative half line. -/
theorem continuousOn_criticalDaryDerivativeLaplace :
    ContinuousOn (criticalDaryDerivativeLaplace d hd) (Set.Ici 0) := by
  have h : ContinuousOn (fun s => ∫ ω,
      Real.exp (-(s * posLimit d hd ω)) ∂𝐏) (Set.Ici 0) := by
    refine continuousOn_of_dominated (bound := fun _ => 1) (fun s _ => ?_) (fun s hs => ?_)
      (integrable_const 1) (Eventually.of_forall fun ω => ?_)
    · exact (Real.measurable_exp.comp
        (measurable_const.mul (measurable_posLimit d hd)).neg).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact (exp_neg_mul_mem hs (le_max_right _ _)).2
    · exact (by fun_prop : Continuous fun s : ℝ =>
        Real.exp (-(s * posLimit d hd ω))).continuousOn
  exact h.congr fun s _ => laplace_eq_posLimit d hd s

private theorem mul_le_one_of {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

private theorem prod_laplace_mem (S : Finset Address) {y : Address → ℝ}
    (hy : ∀ u, 0 ≤ y u) :
    0 ≤ ∏ u ∈ S, criticalDaryDerivativeLaplace d hd (y u) ∧
      ∏ u ∈ S, criticalDaryDerivativeLaplace d hd (y u) ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => criticalDaryDerivativeLaplace_nonneg d hd _,
    Finset.prod_le_one₀ (fun _ _ => criticalDaryDerivativeLaplace_nonneg d hd _)
      fun u _ => criticalDaryDerivativeLaplace_le_one d hd (hy u)⟩

/-! ## The root decomposition -/

private theorem map_root_split :
    𝐏.map (fun ω => (ω [], fun i : Fin d => subfield ω (i.val + 1))) =
      (sharedShiftCriticalDaryLaw d hd).prod (Measure.pi fun _ : Fin d => 𝐏) := by
  have hrestrict : 𝐏.restrict {ω | (ω []).1 = d} = 𝐏 :=
    Measure.restrict_eq_self_of_ae_mem ((ae_criticalDary_count d hd).mono fun ω h => h [])
  have hrestrictL : (sharedShiftCriticalDaryLaw d hd).restrict {r | r.1 = d} =
      sharedShiftCriticalDaryLaw d hd :=
    Measure.restrict_eq_self_of_ae_mem (ae_dary_reproduction d hd)
  simpa only [hrestrict, hrestrictL] using
    fieldLaw_restrict_root (sharedShiftCriticalDaryLaw d hd) d

private theorem map_rootClocks :
    (sharedShiftCriticalDaryLaw d hd).map (fun r : Reproduction => fun i : Fin d => r.2 i) =
      (sourceLaw d hd).map (fun p => fun i : Fin d => p.1.2 - p.2 i) := by
  let _ := expRate_probability d hd
  unfold sharedShiftCriticalDaryLaw sharedShiftLaw sourceLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

private theorem map_infinitePi_fin (d : ℕ) (hd : 2 ≤ d) :
    let _ := expRate_probability d hd
    (Measure.infinitePi fun _ : ℕ => expMeasure (sharedShiftCriticalRate d)).map
      (fun y (i : Fin d) => y i) =
        Measure.pi fun _ : Fin d => expMeasure (sharedShiftCriticalRate d) := by
  let _ := expRate_probability d hd
  let I := Finset.range d
  let e : I ≃ Fin d :=
    { toFun := fun j => ⟨j, Finset.mem_range.mp j.property⟩
      invFun := fun i => ⟨i, Finset.mem_range.mpr i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h₁ := Measure.infinitePi_map_restrict
    (μ := fun _ : ℕ => expMeasure (sharedShiftCriticalRate d)) (I := I)
  have h₁' : (Measure.infinitePi fun _ : ℕ => expMeasure (sharedShiftCriticalRate d)).map
      I.restrict = Measure.infinitePi fun _ : I => expMeasure (sharedShiftCriticalRate d) := by
    simpa only [Measure.infinitePi_eq_pi] using h₁
  have h₂ := Measure.infinitePi_map_piCongrLeft (X := fun _ : Fin d => ℝ)
    (μ := fun _ : Fin d => expMeasure (sharedShiftCriticalRate d)) e
  rw [← Measure.infinitePi_eq_pi, ← h₂, ← h₁',
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- Integrating a finite product of bounded functionals of the child subfields. -/
private theorem integral_root_prod {f : ℝ → ReproductionField → ℝ}
    (hf : Measurable (Function.uncurry f)) (hf1 : ∀ x ω, |f x ω| ≤ 1) :
    ∫ ω, ∏ i : Fin d, f ((ω []).2 i) (subfield ω (i.val + 1)) ∂𝐏 =
      ∫ p, ∏ i : Fin d, (∫ ω, f (p.1.2 - p.2 i) ω ∂𝐏) ∂sourceLaw d hd := by
  let _ := expRate_probability d hd
  let G : ReproductionField → Reproduction × (Fin d → ReproductionField) :=
    fun ω => (ω [], fun i : Fin d => subfield ω (i.val + 1))
  have hG : Measurable G := (measurable_pi_apply []).prodMk
    (Measurable.of_eval fun i => measurable_subfield (i.val + 1))
  let F : Reproduction × (Fin d → ReproductionField) → ℝ :=
    fun q => ∏ i : Fin d, f (q.1.2 i) (q.2 i)
  have hFm : Measurable F := by
    apply Finset.measurable_prod
    intro i _
    have hp : Measurable fun q : Reproduction × (Fin d → ReproductionField) =>
        (q.1.2 i, q.2 i) := by fun_prop
    exact hf.comp hp
  have hFint : Integrable F
      ((sharedShiftCriticalDaryLaw d hd).prod (Measure.pi fun _ : Fin d => 𝐏)) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hf1 _ _)
  have hfi : Measurable fun x => ∫ ω, f x ω ∂𝐏 :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := 𝐏)).measurable
  let H : (Fin d → ℝ) → ℝ := fun x => ∏ i : Fin d, ∫ ω, f (x i) ω ∂𝐏
  have hH : Measurable H := Finset.measurable_prod _ fun i _ => hfi.comp (measurable_pi_apply i)
  change ∫ ω, F (G ω) ∂𝐏 = _
  calc ∫ ω, F (G ω) ∂𝐏
      = ∫ q, F q ∂(𝐏.map G) := (integral_map hG.aemeasurable hFm.aestronglyMeasurable).symm
    _ = ∫ q, F q ∂((sharedShiftCriticalDaryLaw d hd).prod
        (Measure.pi fun _ : Fin d => 𝐏)) := by rw [map_root_split]
    _ = ∫ r, ∫ η, F (r, η) ∂(Measure.pi fun _ : Fin d => 𝐏)
        ∂sharedShiftCriticalDaryLaw d hd := integral_prod F hFint
    _ = ∫ r, H (fun i : Fin d => r.2 i) ∂sharedShiftCriticalDaryLaw d hd := by
        congr 1
        funext r
        exact integral_fintype_prod_eq_prod (fun i : Fin d => f (r.2 i))
    _ = ∫ x, H x ∂((sharedShiftCriticalDaryLaw d hd).map
        (fun r : Reproduction => fun i : Fin d => r.2 i)) :=
        (integral_map (by fun_prop) hH.aestronglyMeasurable).symm
    _ = ∫ x, H x ∂((sourceLaw d hd).map (fun p => fun i : Fin d => p.1.2 - p.2 i)) := by
        rw [map_rootClocks]
    _ = ∫ p, H (fun i : Fin d => p.1.2 - p.2 i) ∂sourceLaw d hd :=
        integral_map (by fun_prop) hH.aestronglyMeasurable

/-- The Laplace transform at `s` integrates the product at the rescaled root displacements. -/
private theorem laplace_eq_root {s : ℝ} (hs : 0 ≤ s) :
    criticalDaryDerivativeLaplace d hd s =
      ∫ p, ∏ i : Fin d, criticalDaryDerivativeLaplace d hd
        (s * Real.exp (sharedShiftCriticalTilt d * (p.1.2 - p.2 i))) ∂sourceLaw d hd := by
  let _ := expRate_probability d hd
  let f : ℝ → ReproductionField → ℝ :=
    fun x ω => Real.exp (-(s * Real.exp (sharedShiftCriticalTilt d * x) * posLimit d hd ω))
  have hf : Measurable (Function.uncurry f) :=
    Real.measurable_exp.comp (((measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_fst))).mul
        ((measurable_posLimit d hd).comp measurable_snd)).neg)
  have hf1 : ∀ x ω, |f x ω| ≤ 1 := fun x ω => by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_neg_mul_mem (mul_nonneg hs (Real.exp_pos _).le) (le_max_right _ _)).2
  have hroot := integral_root_prod d hd hf hf1
  have hlap (x : ℝ) : ∫ ω, f x ω ∂𝐏 =
      criticalDaryDerivativeLaplace d hd (s * Real.exp (sharedShiftCriticalTilt d * x)) :=
    (laplace_eq_posLimit d hd _).symm
  simp only [hlap] at hroot
  rw [← hroot, laplace_eq_posLimit d hd]
  apply integral_congr_ae
  have hsub : ∀ᵐ ω ∂𝐏, ∀ i : Fin d,
      0 < criticalDaryDerivativeMartingaleLimit d hd (subfield ω (i.val + 1)) :=
    ae_all_iff.mpr fun i => ae_subfield d hd (ae_criticalDaryDerivativeMartingaleLimit_pos d hd) _
  filter_upwards [ae_criticalDaryDerivativeMartingaleLimit_root d hd,
    ae_criticalDaryDerivativeMartingaleLimit_pos d hd, hsub] with ω hω h₀ h₁
  simp only [f, posLimit, max_eq_left h₀.le, max_eq_left (h₁ _).le]
  rw [hω, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ring

private theorem laplace_comp_mem {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    0 ≤ criticalDaryDerivativeLaplace d hd (s * Real.exp x) ∧
      criticalDaryDerivativeLaplace d hd (s * Real.exp x) ≤ 1 :=
  ⟨criticalDaryDerivativeLaplace_nonneg d hd _,
    criticalDaryDerivativeLaplace_le_one d hd (mul_nonneg hs (Real.exp_pos _).le)⟩

set_option maxHeartbeats 800000 in
-- The finite-product Fubini and map steps exceed the default elaboration budget.
/-- The `d`-factor Laplace fixed-point equation. Each root child contributes one independent
critical-rate sibling clock inside the `d`-th power, with a shared unit clock outside. -/
theorem criticalDaryDerivativeLaplace_fixedPoint (d : ℕ) (hd : 2 ≤ d) {s : ℝ}
    (hs : 0 ≤ s) :
    criticalDaryDerivativeLaplace d hd s = ∫ e, (∫ z,
      criticalDaryDerivativeLaplace d hd
        (s * Real.exp (sharedShiftCriticalTilt d * (e - z)))
      ∂expMeasure (sharedShiftCriticalRate d)) ^ d ∂expMeasure 1 := by
  let _ := expRate_probability d hd
  rw [laplace_eq_root d hd hs]
  let g : ℝ → ℝ → ℝ := fun e z => criticalDaryDerivativeLaplace d hd
    (s * Real.exp (sharedShiftCriticalTilt d * (e - z)))
  let H : (ℕ × ℝ) × (ℕ → ℝ) → ℝ := fun p => ∏ i : Fin d, g p.1.2 (p.2 i)
  have hgm : Measurable fun q : ℝ × ℝ => g q.1 q.2 :=
    (measurable_criticalDaryDerivativeLaplace d hd).comp (measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_fst.sub measurable_snd))))
  have hHm : Measurable H := Finset.measurable_prod _ fun i _ => by
    have hp : Measurable fun p : (ℕ × ℝ) × (ℕ → ℝ) => (p.1.2, p.2 i) := by fun_prop
    exact hgm.comp hp
  have hH1 : ∀ p, |H p| ≤ 1 := fun p => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by
      rw [abs_of_nonneg (laplace_comp_mem d hd hs _).1]
      exact (laplace_comp_mem d hd hs _).2
  have hint : Integrable H (sourceLaw d hd) :=
    Integrable.of_bound hHm.aestronglyMeasurable 1 (Eventually.of_forall hH1)
  change ∫ p, H p ∂sourceLaw d hd = _
  rw [integral_prod H hint]
  have hinner (q : ℕ × ℝ) : ∫ y, H (q, y) ∂(Measure.infinitePi fun _ : ℕ =>
      expMeasure (sharedShiftCriticalRate d)) = (∫ z, g q.2 z ∂expMeasure
        (sharedShiftCriticalRate d)) ^ d := by
    let K : (Fin d → ℝ) → ℝ := fun x => ∏ i : Fin d, g q.2 (x i)
    have hm : Measurable (fun y : (ℕ → ℝ) => fun i : Fin d => y i) :=
      Measurable.of_eval fun i : Fin d => measurable_pi_apply i.val
    have hKm : Measurable K := Finset.measurable_prod _ fun i _ =>
      (hgm.comp (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply i)
    calc ∫ y, H (q, y) ∂(Measure.infinitePi fun _ : ℕ =>
        expMeasure (sharedShiftCriticalRate d))
        = ∫ x, K x ∂((Measure.infinitePi fun _ : ℕ => expMeasure
            (sharedShiftCriticalRate d)).map (fun y (i : Fin d) => y i)) :=
          (integral_map (μ := Measure.infinitePi fun _ : ℕ =>
            expMeasure (sharedShiftCriticalRate d))
            (φ := fun y (i : Fin d) => y i)
            hm.aemeasurable
            hKm.aestronglyMeasurable).symm
      _ = ∫ x, K x ∂(Measure.pi fun _ : Fin d => expMeasure (sharedShiftCriticalRate d)) := by
          rw [map_infinitePi_fin d hd]
      _ = (∫ z, g q.2 z ∂expMeasure (sharedShiftCriticalRate d)) ^ d := by
          simpa only [K, Fintype.card_fin] using
            (integral_fintype_prod_eq_pow (ι := Fin d) (fun z => g q.2 z))
  have hgi : StronglyMeasurable fun x : ℕ × ℝ =>
      ∫ z, g x.2 z ∂expMeasure (sharedShiftCriticalRate d) :=
    hgm.stronglyMeasurable.integral_prod_right'.comp_measurable measurable_snd
  simp_rw [hinner]
  rw [Measure.dirac_prod]
  change (∫ x, (fun y : ℕ × ℝ => (∫ z, g y.2 z ∂expMeasure
    (sharedShiftCriticalRate d)) ^ d) x ∂(expMeasure 1).map (Prod.mk d)) = _
  exact integral_map (μ := expMeasure (1 : ℝ)) (φ := Prod.mk d)
    (f := fun y : ℕ × ℝ => (∫ z, g y.2 z ∂expMeasure (sharedShiftCriticalRate d)) ^ d)
    (by fun_prop) (hgi.pow d).aestronglyMeasurable

/-! ## Generation products -/

private theorem prod_generation_succ {ω : ReproductionField} (hb : (ω []).1 = d)
    (n : ℕ) (F : Address → ℝ) :
    (∏ u ∈ generation (tree ω) (n + 1), F u) =
      ∏ i : Fin d, ∏ u ∈ generation (tree (subfield ω (i.val + 1))) n,
        F ((i.val + 1) :: u) := by
  classical
  rw [generation, degree_tree, hb, Finset.prod_biUnion]
  · rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := i.isLt
    rw [Finset.prod_image (fun _ _ _ _ h => (List.cons.inj h).2),
      child_tree_eq ω ⟨by omega, by rw [hb]; omega⟩]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hi hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hj
    exact hij (Nat.succ.inj (List.cons.inj hw).1).symm

private theorem position_cons_zero (ω : ReproductionField) (j : ℕ) (u : Address) :
    position 0 ω (j :: u) = (ω []).2 (j - 1) + position 0 (subfield ω j) u := by
  simp [position_eq_add_sum_increments]

private theorem measurable_prod_generation_aux {α : Type*} [MeasurableSpace α] (n : ℕ)
    {T : α → ReproductionField} (hT : Measurable T) {F : α → Address → ℝ}
    (hF : ∀ u, Measurable fun a => F a u) :
    Measurable fun a => ∏ u ∈ generation (tree (T a)) n, F a u := by
  have h : Measurable fun q : α × Finset Address => ∏ u ∈ q.2, F q.1 u :=
    measurable_from_prod_countable_left fun S => by
      exact Finset.measurable_prod S fun u _ => hF u
  exact h.comp (measurable_id.prodMk ((measurable_generation n).comp (measurable_tree.comp hT)))

/-- The generation products of the Laplace transform at the rescaled positions are measurable. -/
theorem measurable_prod_generation_criticalDaryDerivativeLaplace (s : ℝ) (n : ℕ) :
    Measurable fun ω : ReproductionField => ∏ u ∈ generation (tree ω) n,
      criticalDaryDerivativeLaplace d hd
        (s * Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) :=
  measurable_prod_generation_aux n measurable_id fun u =>
    (measurable_criticalDaryDerivativeLaplace d hd).comp (measurable_const.mul
      (Real.measurable_exp.comp
      (measurable_const.mul (measurable_position 0 u))))

private theorem integral_prod_generation_aux (n : ℕ) : ∀ {s : ℝ}, 0 ≤ s →
    ∫ ω, ∏ u ∈ generation (tree ω) n, criticalDaryDerivativeLaplace d hd
      (s * Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) ∂𝐏 =
    criticalDaryDerivativeLaplace d hd s := by
  induction n with
  | zero =>
    intro s _
    simp [generation]
  | succ n ih =>
    intro s hs
    let _ := expRate_probability d hd
    let f : ℝ → ReproductionField → ℝ := fun x η => ∏ u ∈ generation (tree η) n,
      criticalDaryDerivativeLaplace d hd (s * Real.exp (sharedShiftCriticalTilt d * x) *
        Real.exp (sharedShiftCriticalTilt d * position 0 η u))
    have hf : Measurable (Function.uncurry f) :=
      measurable_prod_generation_aux n measurable_snd fun u =>
        (measurable_criticalDaryDerivativeLaplace d hd).comp ((measurable_const.mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).mul
          (Real.measurable_exp.comp (measurable_const.mul
            ((measurable_position 0 u).comp measurable_snd))))
    have hf1 : ∀ x η, |f x η| ≤ 1 := fun x η => by
      have h := prod_laplace_mem d hd (generation (tree η) n)
        (y := fun u => s * Real.exp (sharedShiftCriticalTilt d * x) *
          Real.exp (sharedShiftCriticalTilt d * position 0 η u))
        fun u => mul_nonneg (mul_nonneg hs (Real.exp_pos _).le) (Real.exp_pos _).le
      rw [abs_of_nonneg h.1]
      exact h.2
    have hroot := integral_root_prod d hd hf hf1
    have hinner (x : ℝ) : ∫ η, f x η ∂𝐏 =
        criticalDaryDerivativeLaplace d hd (s * Real.exp (sharedShiftCriticalTilt d * x)) :=
      ih (mul_nonneg hs (Real.exp_pos _).le)
    simp only [hinner] at hroot
    rw [laplace_eq_root d hd hs, ← hroot]
    apply integral_congr_ae
    filter_upwards [ae_criticalDary_count d hd] with ω hω
    simp only [f]
    rw [prod_generation_succ d (hω []) n]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro u _
    rw [position_cons_zero]
    congr 1
    rw [mul_add, Real.exp_add]
    simp only [Nat.add_sub_cancel]
    ring

/-- The generation products of the Laplace transform at the rescaled positions have mean `φ(s)`
for every generation `n` and every `0 ≤ s`. -/
theorem integral_prod_generation_criticalDaryDerivativeLaplace {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ∫ ω, ∏ u ∈ generation (tree ω) n, criticalDaryDerivativeLaplace d hd
      (s * Real.exp (sharedShiftCriticalTilt d * position 0 ω u))
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) =
      criticalDaryDerivativeLaplace d hd s :=
  integral_prod_generation_aux d hd n hs

end BGW.BranchingRandomWalk
