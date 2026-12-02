/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingale
import all BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingaleAuxDensity
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxClock
import all BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingale
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The fixed point of the critical binary derivative-martingale limit

Implementation helpers for `CriticalBinaryDerivativeTail`. Let `D` be the critical binary
derivative-martingale limit under the critical binary field law and `φ(s) = E[exp (-s D)]` its
Laplace transform. Almost surely `D` satisfies the root smoothing identity
`D = exp (ρ X₁) D₁ + exp (ρ X₂) D₂`, where `X₁ = E - I₁` and `X₂ = E - I₂` are the root
displacements and `D₁, D₂` the limits of the two child subfields. Since the root is independent
of the two iid child fields, `φ` solves the Laplace fixed-point equation
`φ(s) = ∫ (∫ φ(s exp (ρ (e - z))) Exp_λ(dz))² Exp_1(de)`. By induction through the root
decomposition, the generation products `∏_{|u| = n} φ(s exp (ρ V(u)))` have mean `φ(s)` for
every `n`.
-/

/-
Proof-only `import all` edges: every private name below is used only in private
proofs of this module:
* `CriticalBinaryDerivativeMartingaleAuxDensity`: `CriticalBinaryDerivativeMartingale.tilted_additive_zero_and_upper_bound`
  (`W_n → 0` almost surely);
* `CriticalProgenyMomentsAuxClock`: `CriticalProgenyMoments.lintegral_root_clocks` (the law of the
  two root displacements);
* `CriticalBinaryDerivativeMartingale`: `criticalBinaryDerivative_ae_limit_smoothing` (the almost-sure root fixed
  point).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The Laplace transform `φ(s) = E[exp (-s D)]` of the critical binary derivative-martingale
limit `D` under the critical binary field law. It is meaningful for `0 ≤ s`. -/
@[expose] def criticalDerivativeLaplace (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (-(s * criticalDerivativeMartingaleLimit ω)) ∂fieldLaw sharedShiftCriticalBinaryLaw

local notation "𝐏" => fieldLaw sharedShiftCriticalBinaryLaw
local notation "𝐃" => criticalDerivativeMartingaleLimit

private instance : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private instance : IsProbabilityMeasure (expMeasure criticalBinaryRate) :=
  isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))

/-- The law of the shared unit clock and the two sibling clocks of the root. -/
private abbrev clockLaw : Measure (ℝ × ℝ × ℝ) :=
  (expMeasure (1 : ℝ)).prod ((expMeasure criticalBinaryRate).prod (expMeasure criticalBinaryRate))

/-! ## Almost-sure inputs -/

/-- Almost surely every vertex of the critical binary field has exactly two children. -/
private theorem ae_criticalBinary_count :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u, (ω u).1 = 2 := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω u) =
      sharedShiftCriticalBinaryLaw := Measure.infinitePi_map_eval _ u
  have h : ((fieldLaw sharedShiftCriticalBinaryLaw).map fun ω => (ω u).1) =
      Measure.dirac 2 := by
    rw [show (fun ω : ReproductionField => (ω u).1) =
      Prod.fst ∘ (fun ω => ω u) from rfl, ← Measure.map_map measurable_fst
        (measurable_pi_apply u), hu, sharedShiftCriticalBinaryLaw_map_fst]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, h, ae_dirac_iff hs]

private theorem ae_binary_reproduction : ∀ᵐ r ∂sharedShiftCriticalBinaryLaw, r.1 = 2 := by
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff measurable_fst.aemeasurable hs, sharedShiftCriticalBinaryLaw_map_fst,
    ae_dirac_iff hs]

private theorem ae_tendsto_criticalAdditiveMartingale_zero_aux :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
        Real.exp (criticalBinaryTilt * position 0 ω u)) atTop (𝓝 0) :=
  CriticalBinaryDerivativeMartingale.tilted_additive_zero_and_upper_bound.mono fun _ h => h.1

/-- Almost surely the critical additive martingale `W_n = ∑_{|u| = n} exp (ρ V(u))` tends to
zero ([BigginsKyprianou2004], Lemma 11.1). -/
theorem ae_tendsto_criticalAdditiveMartingale_zero :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
        Real.exp (criticalBinaryTilt * position 0 ω u)) atTop (𝓝 0) :=
  ae_tendsto_criticalAdditiveMartingale_zero_aux

/-- Almost surely the derivative-martingale limit satisfies the root smoothing identity
`D = exp (ρ X₁) D₁ + exp (ρ X₂) D₂`. -/
private theorem ae_criticalDerivativeMartingaleLimit_root :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      criticalDerivativeMartingaleLimit ω =
        Real.exp (criticalBinaryTilt * (ω []).2 0) *
          criticalDerivativeMartingaleLimit (subfield ω 1) +
        Real.exp (criticalBinaryTilt * (ω []).2 1) *
          criticalDerivativeMartingaleLimit (subfield ω 2) :=
  criticalBinaryDerivative_ae_limit_smoothing CriticalBinaryDerivativeMartingale.tilted_additive_zero_and_upper_bound
    ae_tendsto_criticalDerivativeMartingale

private theorem ae_subfield {p : ReproductionField → Prop} (hp : ∀ᵐ ω ∂𝐏, p ω) (j : ℕ) :
    ∀ᵐ ω ∂𝐏, p (subfield ω j) := by
  have h : ∀ᵐ η ∂𝐏.map (fun ω => subfield ω j), p η := by rwa [fieldLaw_map_subfield]
  exact ae_of_ae_map (measurable_subfield j).aemeasurable h

/-! ## Elementary properties of the Laplace transform -/

/-- The nonnegative part of the derivative-martingale limit; it agrees with the limit almost
surely and makes the Laplace integrands bounded everywhere. -/
private def posLimit (ω : ReproductionField) : ℝ := max (𝐃 ω) 0

private theorem measurable_posLimit : Measurable posLimit :=
  measurable_criticalDerivativeMartingaleLimit.max measurable_const

private theorem posLimit_ae_eq : posLimit =ᵐ[𝐏] 𝐃 :=
  ae_criticalDerivativeMartingaleLimit_pos.mono fun _ h => max_eq_left h.le

private theorem laplace_eq_posLimit (s : ℝ) :
    criticalDerivativeLaplace s = ∫ ω, Real.exp (-(s * posLimit ω)) ∂𝐏 :=
  integral_congr_ae (posLimit_ae_eq.mono fun _ h => by simp only [h])

private theorem exp_neg_mul_mem {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    0 ≤ Real.exp (-(s * x)) ∧ Real.exp (-(s * x)) ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx))⟩

private theorem integrable_exp_neg_mul_posLimit {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω => Real.exp (-(s * posLimit ω))) 𝐏 := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
  · exact (Real.measurable_exp.comp
      (measurable_const.mul measurable_posLimit).neg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_neg_mul_mem hs (le_max_right _ _)).2

/-- The Laplace transform is nonnegative. -/
theorem criticalDerivativeLaplace_nonneg (s : ℝ) : 0 ≤ criticalDerivativeLaplace s :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- The Laplace transform is at most one on the nonnegative half line. -/
theorem criticalDerivativeLaplace_le_one {s : ℝ} (hs : 0 ≤ s) :
    criticalDerivativeLaplace s ≤ 1 := by
  rw [laplace_eq_posLimit]
  calc (∫ ω, Real.exp (-(s * posLimit ω)) ∂𝐏) ≤ ∫ _ω, (1 : ℝ) ∂𝐏 :=
        integral_mono (integrable_exp_neg_mul_posLimit hs) (integrable_const 1)
          fun _ => (exp_neg_mul_mem hs (le_max_right _ _)).2
    _ = 1 := by simp

/-- The Laplace transform equals one at zero. -/
theorem criticalDerivativeLaplace_zero : criticalDerivativeLaplace 0 = 1 := by
  simp [criticalDerivativeLaplace]

/-- The Laplace transform is measurable. -/
private theorem measurable_criticalDerivativeLaplace : Measurable criticalDerivativeLaplace := by
  have h : StronglyMeasurable (fun p : ℝ × ReproductionField =>
      Real.exp (-(p.1 * criticalDerivativeMartingaleLimit p.2))) :=
    (Real.measurable_exp.comp (measurable_fst.mul
      (measurable_criticalDerivativeMartingaleLimit.comp measurable_snd)).neg).stronglyMeasurable
  exact (h.integral_prod_right' (ν := 𝐏)).measurable

/-- The Laplace transform is antitone on the nonnegative half line. -/
theorem antitoneOn_criticalDerivativeLaplace :
    AntitoneOn criticalDerivativeLaplace (Set.Ici 0) := by
  intro s hs t ht hst
  rw [laplace_eq_posLimit, laplace_eq_posLimit]
  refine integral_mono (integrable_exp_neg_mul_posLimit ht)
    (integrable_exp_neg_mul_posLimit hs) fun ω => ?_
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst (le_max_right _ _)))

/-- The Laplace transform is continuous on the nonnegative half line. -/
theorem continuousOn_criticalDerivativeLaplace :
    ContinuousOn criticalDerivativeLaplace (Set.Ici 0) := by
  have h : ContinuousOn (fun s => ∫ ω, Real.exp (-(s * posLimit ω)) ∂𝐏) (Set.Ici 0) := by
    refine continuousOn_of_dominated (bound := fun _ => 1) (fun s _ => ?_) (fun s hs => ?_)
      (integrable_const 1) (Eventually.of_forall fun ω => ?_)
    · exact (Real.measurable_exp.comp
        (measurable_const.mul measurable_posLimit).neg).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact (exp_neg_mul_mem hs (le_max_right _ _)).2
    · exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s * posLimit ω))).continuousOn
  exact h.congr fun s _ => laplace_eq_posLimit s

private theorem mul_le_one_of {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

private theorem prod_laplace_mem (S : Finset Address) {y : Address → ℝ} (hy : ∀ u, 0 ≤ y u) :
    0 ≤ ∏ u ∈ S, criticalDerivativeLaplace (y u) ∧
      ∏ u ∈ S, criticalDerivativeLaplace (y u) ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => criticalDerivativeLaplace_nonneg _,
    Finset.prod_le_one₀ (fun _ _ => criticalDerivativeLaplace_nonneg _)
      fun u _ => criticalDerivativeLaplace_le_one (hy u)⟩

/-! ## The root decomposition -/

private theorem map_root_split :
    𝐏.map (fun ω => (ω [], fun i : Fin 2 => subfield ω (i.val + 1))) =
      sharedShiftCriticalBinaryLaw.prod (Measure.pi fun _ : Fin 2 => 𝐏) := by
  have hrestrict : 𝐏.restrict {ω | (ω []).1 = 2} = 𝐏 :=
    Measure.restrict_eq_self_of_ae_mem (ae_criticalBinary_count.mono fun ω h => h [])
  have hrestrictL : sharedShiftCriticalBinaryLaw.restrict {r | r.1 = 2} =
      sharedShiftCriticalBinaryLaw :=
    Measure.restrict_eq_self_of_ae_mem ae_binary_reproduction
  simpa only [hrestrict, hrestrictL] using fieldLaw_restrict_root sharedShiftCriticalBinaryLaw 2

private theorem map_rootClocks :
    sharedShiftCriticalBinaryLaw.map (fun r : Reproduction => (r.2 0, r.2 1)) =
      clockLaw.map (fun p : ℝ × ℝ × ℝ => (p.1 - p.2.1, p.1 - p.2.2)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), lintegral_map hf (by fun_prop)]
  exact CriticalProgenyMoments.lintegral_root_clocks hf

/-- Integrating a product of bounded functionals of the two child subfields, each also depending
on the corresponding root displacement, against the field law. -/
private theorem integral_root_mul {f g : ℝ → ReproductionField → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hf1 : ∀ x ω, |f x ω| ≤ 1) (hg1 : ∀ x ω, |g x ω| ≤ 1) :
    ∫ ω, f ((ω []).2 0) (subfield ω 1) * g ((ω []).2 1) (subfield ω 2) ∂𝐏 =
      ∫ p, (∫ ω, f (p.1 - p.2.1) ω ∂𝐏) * (∫ ω, g (p.1 - p.2.2) ω ∂𝐏) ∂clockLaw := by
  let G : ReproductionField → Reproduction × (Fin 2 → ReproductionField) :=
    fun ω => (ω [], fun i : Fin 2 => subfield ω (i.val + 1))
  have hG : Measurable G := (measurable_pi_apply []).prodMk
    (Measurable.of_eval fun i => measurable_subfield (i.val + 1))
  let F : Reproduction × (Fin 2 → ReproductionField) → ℝ :=
    fun q => f (q.1.2 0) (q.2 0) * g (q.1.2 1) (q.2 1)
  have hFm : Measurable F := by
    have hp₁ : Measurable fun q : Reproduction × (Fin 2 → ReproductionField) =>
        (q.1.2 0, q.2 0) := by fun_prop
    have hp₂ : Measurable fun q : Reproduction × (Fin 2 → ReproductionField) =>
        (q.1.2 1, q.2 1) := by fun_prop
    have h₁ : Measurable fun q : Reproduction × (Fin 2 → ReproductionField) =>
        f (q.1.2 0) (q.2 0) := hf.comp hp₁
    have h₂ : Measurable fun q : Reproduction × (Fin 2 → ReproductionField) =>
        g (q.1.2 1) (q.2 1) := hg.comp hp₂
    exact h₁.mul h₂
  have hFint : Integrable F (sharedShiftCriticalBinaryLaw.prod (Measure.pi fun _ : Fin 2 => 𝐏)) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one_of (hf1 _ _) (abs_nonneg _) (hg1 _ _))
  have hfi : Measurable fun x => ∫ ω, f x ω ∂𝐏 :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := 𝐏)).measurable
  have hgi : Measurable fun x => ∫ ω, g x ω ∂𝐏 :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := 𝐏)).measurable
  let H : ℝ × ℝ → ℝ := fun x => (∫ ω, f x.1 ω ∂𝐏) * ∫ ω, g x.2 ω ∂𝐏
  have hH : Measurable H := (hfi.comp measurable_fst).mul (hgi.comp measurable_snd)
  calc ∫ ω, f ((ω []).2 0) (subfield ω 1) * g ((ω []).2 1) (subfield ω 2) ∂𝐏
      = ∫ ω, F (G ω) ∂𝐏 := rfl
    _ = ∫ q, F q ∂(𝐏.map G) := (integral_map hG.aemeasurable hFm.aestronglyMeasurable).symm
    _ = ∫ q, F q ∂(sharedShiftCriticalBinaryLaw.prod (Measure.pi fun _ : Fin 2 => 𝐏)) := by
        rw [map_root_split]
    _ = ∫ r, ∫ η, F (r, η) ∂(Measure.pi fun _ : Fin 2 => 𝐏) ∂sharedShiftCriticalBinaryLaw :=
        integral_prod F hFint
    _ = ∫ r, H (r.2 0, r.2 1) ∂sharedShiftCriticalBinaryLaw := by
        congr 1
        funext r
        have h := integral_fintype_prod_eq_prod (𝕜 := ℝ)
          (fun i : Fin 2 => ![f (r.2 0), g (r.2 1)] i) (μ := fun _ => 𝐏)
        simpa [Fin.prod_univ_two, F, H] using h
    _ = ∫ x, H x ∂(sharedShiftCriticalBinaryLaw.map fun r : Reproduction => (r.2 0, r.2 1)) :=
        (integral_map (by fun_prop) hH.aestronglyMeasurable).symm
    _ = ∫ x, H x ∂(clockLaw.map fun p : ℝ × ℝ × ℝ => (p.1 - p.2.1, p.1 - p.2.2)) := by
        rw [map_rootClocks]
    _ = ∫ p, H (p.1 - p.2.1, p.1 - p.2.2) ∂clockLaw :=
        integral_map (by fun_prop) hH.aestronglyMeasurable

/-- The Laplace transform at `s` integrates the product of its values at the two rescaled root
displacements. -/
private theorem laplace_eq_root {s : ℝ} (hs : 0 ≤ s) :
    criticalDerivativeLaplace s =
      ∫ p, criticalDerivativeLaplace (s * Real.exp (criticalBinaryTilt * (p.1 - p.2.1))) *
        criticalDerivativeLaplace (s * Real.exp (criticalBinaryTilt * (p.1 - p.2.2)))
        ∂clockLaw := by
  let f : ℝ → ReproductionField → ℝ :=
    fun x ω => Real.exp (-(s * Real.exp (criticalBinaryTilt * x) * posLimit ω))
  have hf : Measurable (Function.uncurry f) :=
    Real.measurable_exp.comp (((measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_fst))).mul (measurable_posLimit.comp measurable_snd)).neg)
  have hf1 : ∀ x ω, |f x ω| ≤ 1 := fun x ω => by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_neg_mul_mem (mul_nonneg hs (Real.exp_pos _).le) (le_max_right _ _)).2
  have hroot := integral_root_mul hf hf hf1 hf1
  have hlap (x : ℝ) : ∫ ω, f x ω ∂𝐏 =
      criticalDerivativeLaplace (s * Real.exp (criticalBinaryTilt * x)) :=
    (laplace_eq_posLimit _).symm
  simp only [hlap] at hroot
  rw [← hroot, laplace_eq_posLimit]
  apply integral_congr_ae
  filter_upwards [ae_criticalDerivativeMartingaleLimit_root,
    ae_criticalDerivativeMartingaleLimit_pos,
    ae_subfield ae_criticalDerivativeMartingaleLimit_pos 1,
    ae_subfield ae_criticalDerivativeMartingaleLimit_pos 2] with ω hω h₀ h₁ h₂
  simp only [f, posLimit, max_eq_left h₀.le, max_eq_left h₁.le, max_eq_left h₂.le]
  rw [hω, ← Real.exp_add]
  congr 1
  ring

private theorem laplace_comp_mem {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    0 ≤ criticalDerivativeLaplace (s * Real.exp x) ∧
      criticalDerivativeLaplace (s * Real.exp x) ≤ 1 :=
  ⟨criticalDerivativeLaplace_nonneg _,
    criticalDerivativeLaplace_le_one (mul_nonneg hs (Real.exp_pos _).le)⟩

/-- The Laplace fixed-point equation of the critical binary derivative-martingale limit:
`φ(s) = ∫ (∫ φ(s exp (ρ (e - z))) Exp_λ(dz))² Exp_1(de)` for `0 ≤ s`. -/
theorem criticalDerivativeLaplace_fixedPoint {s : ℝ} (hs : 0 ≤ s) :
    criticalDerivativeLaplace s = ∫ e, (∫ z, criticalDerivativeLaplace
      (s * Real.exp (criticalBinaryTilt * (e - z))) ∂expMeasure criticalBinaryRate) ^ 2
      ∂expMeasure 1 := by
  rw [laplace_eq_root hs]
  let g : ℝ → ℝ → ℝ :=
    fun e z => criticalDerivativeLaplace (s * Real.exp (criticalBinaryTilt * (e - z)))
  have hgm : Measurable fun q : ℝ × ℝ => g q.1 q.2 :=
    measurable_criticalDerivativeLaplace.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_fst.sub measurable_snd))))
  have hint : Integrable (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 * g p.1 p.2.2) clockLaw := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun p => ?_)
    · exact ((hgm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hgm.comp (measurable_fst.prodMk
          (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
    · have h₁ := laplace_comp_mem hs (criticalBinaryTilt * (p.1 - p.2.1))
      have h₂ := laplace_comp_mem hs (criticalBinaryTilt * (p.1 - p.2.2))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
      exact mul_le_one_of h₁.2 h₂.1 h₂.2
  change ∫ p, g p.1 p.2.1 * g p.1 p.2.2 ∂clockLaw = _
  rw [integral_prod _ hint]
  congr 1
  funext e
  rw [sq, ← integral_prod_mul]

/-! ## Generation products -/

private theorem prod_generation_succ {ω : ReproductionField} (hb : (ω []).1 = 2)
    (n : ℕ) (F : Address → ℝ) :
    (∏ u ∈ generation (tree ω) (n + 1), F u) =
      (∏ u ∈ generation (tree (subfield ω 1)) n, F (1 :: u)) *
        ∏ u ∈ generation (tree (subfield ω 2)) n, F (2 :: u) := by
  classical
  rw [generation, degree_tree, hb, Finset.prod_biUnion]
  · rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    rw [Finset.prod_image, Finset.prod_image, child_tree_eq ω, child_tree_eq ω]
    all_goals first | (rw [hb]; norm_num) | exact fun _ _ _ _ h => (List.cons.inj h).2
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
theorem measurable_prod_generation_criticalDerivativeLaplace (s : ℝ) (n : ℕ) :
    Measurable fun ω : ReproductionField => ∏ u ∈ generation (tree ω) n,
      criticalDerivativeLaplace (s * Real.exp (criticalBinaryTilt * position 0 ω u)) :=
  measurable_prod_generation_aux n measurable_id fun u =>
    measurable_criticalDerivativeLaplace.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_position 0 u))))

private theorem integral_prod_generation_aux (n : ℕ) : ∀ {s : ℝ}, 0 ≤ s →
    ∫ ω, ∏ u ∈ generation (tree ω) n, criticalDerivativeLaplace
      (s * Real.exp (criticalBinaryTilt * position 0 ω u)) ∂𝐏 = criticalDerivativeLaplace s := by
  induction n with
  | zero =>
    intro s _
    simp [generation]
  | succ n ih =>
    intro s hs
    let f : ℝ → ReproductionField → ℝ := fun x η => ∏ u ∈ generation (tree η) n,
      criticalDerivativeLaplace (s * Real.exp (criticalBinaryTilt * x) *
        Real.exp (criticalBinaryTilt * position 0 η u))
    have hf : Measurable (Function.uncurry f) :=
      measurable_prod_generation_aux n measurable_snd fun u =>
        measurable_criticalDerivativeLaplace.comp ((measurable_const.mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).mul
          (Real.measurable_exp.comp (measurable_const.mul
            ((measurable_position 0 u).comp measurable_snd))))
    have hf1 : ∀ x η, |f x η| ≤ 1 := fun x η => by
      have h := prod_laplace_mem (generation (tree η) n)
        (y := fun u => s * Real.exp (criticalBinaryTilt * x) *
          Real.exp (criticalBinaryTilt * position 0 η u))
        fun u => mul_nonneg (mul_nonneg hs (Real.exp_pos _).le) (Real.exp_pos _).le
      rw [abs_of_nonneg h.1]
      exact h.2
    have hroot := integral_root_mul hf hf hf1 hf1
    have hinner (x : ℝ) : ∫ η, f x η ∂𝐏 =
        criticalDerivativeLaplace (s * Real.exp (criticalBinaryTilt * x)) :=
      ih (mul_nonneg hs (Real.exp_pos _).le)
    simp only [hinner] at hroot
    rw [laplace_eq_root hs, ← hroot]
    apply integral_congr_ae
    filter_upwards [ae_criticalBinary_count] with ω hω
    simp only [f]
    rw [prod_generation_succ (hω []) n]
    congr 1 <;> refine Finset.prod_congr rfl fun u _ => ?_ <;>
      rw [position_cons_zero] <;> congr 1 <;> rw [mul_add, Real.exp_add] <;> ring

/-- The generation products of the Laplace transform at the rescaled positions have mean `φ(s)`
for every generation `n` and every `0 ≤ s`. -/
theorem integral_prod_generation_criticalDerivativeLaplace {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ∫ ω, ∏ u ∈ generation (tree ω) n, criticalDerivativeLaplace
      (s * Real.exp (criticalBinaryTilt * position 0 ω u)) ∂fieldLaw sharedShiftCriticalBinaryLaw =
      criticalDerivativeLaplace s :=
  integral_prod_generation_aux n hs

end BGW.BranchingRandomWalk
