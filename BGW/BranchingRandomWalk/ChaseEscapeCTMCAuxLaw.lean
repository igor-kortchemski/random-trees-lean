/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAux
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import BGW.Probability.ExponentialResidual
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Private ancestry helpers for the chase--escape CTMC

This module develops list, trajectory, clock, measurability, and cardinality lemmas for finite
chase--escape constructions.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem chaseEscape_present_take {T : Tree} {u : Address}
    (hu : Present T u) (k : ℕ) : Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j v ih =>
    cases k with
    | zero => trivial
    | succ k => exact ⟨hu.1, hu.2.1, ih (T := child T j) hu.2.2 k⟩
private theorem chaseEscape_present_dropLast {T : Tree} {u : Address}
    (hu : Present T u) : Present T u.dropLast := by
  rw [List.dropLast_eq_take]
  exact chaseEscape_present_take hu _
private theorem chaseEscape_present_dropLast_iterate {T : Tree} {u : Address}
    (hu : Present T u) (n : ℕ) : Present T ((List.dropLast^[n]) u) := by
  induction n with
  | zero => exact hu
  | succ n ih => simpa only [Function.iterate_succ_apply'] using
      chaseEscape_present_dropLast ih
private theorem chaseEscape_dropLast_iterate_eq_nil {u : Address} {n : ℕ}
    (h : u.length ≤ n) : (List.dropLast^[n]) u = [] := by
  induction n generalizing u with
  | zero => simp_all
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    simp only [List.length_dropLast]
    omega
private theorem timeVertices_do_finally_contain (T : Tree) {ι : Type*} [Finite ι]
    (u : ι → Address) (hu : ∀ i, Present T (u i)) :
    ∃ U : Finset Address, ([] ∈ U ∧ (∀ v ∈ U, Present T v) ∧
      ∀ v ∈ U, v.dropLast ∈ U) ∧ ∀ i, u i ∈ U := by
  classical
  let _ := Fintype.ofFinite ι
  let U : Finset Address := insert [] (Finset.univ.biUnion fun i =>
    (Finset.range ((u i).length + 3)).image fun k => (List.dropLast^[k]) (u i))
  refine ⟨U, ⟨by simp [U], ?_, ?_⟩, ?_⟩
  · intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range, Finset.mem_univ, true_and] at hv
    rcases hv with rfl | ⟨i, k, _, rfl⟩
    · trivial
    · exact chaseEscape_present_dropLast_iterate (hu i) k
  · intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range, Finset.mem_univ, true_and] at hv
    rcases hv with rfl | ⟨i, k, hk, rfl⟩
    · simp [U]
    · by_cases hnil : (u i).length ≤ k
      · have hz := chaseEscape_dropLast_iterate_eq_nil (u := u i) hnil
        simp only [U, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_range, Finset.mem_univ, true_and]
        exact Or.inr ⟨i, k, hk, by simp [hz]⟩
      · have hk' : k + 1 < (u i).length + 3 := by omega
        simp only [U, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_range, Finset.mem_univ, true_and]
        exact Or.inr ⟨i, k + 1, hk', by
          rw [Function.iterate_succ_apply']⟩
  · intro i
    simp only [U, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, 0, by omega, by simp⟩

/-- The locally finite tree whose only non-root vertex is `[1]`. -/
private def chaseEscapeOneChildTree : Tree :=
  prune (fun u => if u = [] then 1 else 0)
/-- The full vertex set of `chaseEscapeOneChildTree`. -/
private def chaseEscapeOneChildVertices : Finset Address := {[], [1]}
private theorem finite_pair_sum {β : Type*} [AddCommMonoid β]
    (f : ↥chaseEscapeOneChildVertices → β) : (∑ x, f x) = f ⟨[], by simp
    [chaseEscapeOneChildVertices]⟩ +
      (f ⟨[1], by simp [chaseEscapeOneChildVertices]⟩ + 0) := by
  rfl
end BGW.BranchingRandomWalk

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxLaw

open MeasureTheory ProbabilityTheory Set Function
open BGW.LocallyFinite
open scoped Classical ENNReal NNReal

variable {γ α : Type*} [MeasurableSpace γ]

private theorem ae_nonneg_zero_implies_of_map_fst {δ : Type*} [MeasurableSpace δ]
    (ρ : Measure (ℝ × δ)) (r : ℝ) (hr : 0 < r) (P : δ → Prop)
    (hm : ρ.map Prod.fst = expMeasure r) :
    ∀ᵐ y ∂ρ, 0 ≤ y.1 ∧ (y.1 = 0 → P y.2) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let _ : IsProbabilityMeasure ρ := by
    constructor
    have h := congrArg (fun m : Measure ℝ => m Set.univ) hm
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h
  have hp : ∀ᵐ y ∂ρ, y.1 ∈ Set.Ioi 0 := by
    apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi).1
    rw [ae_iff, show {y : ℝ | ¬0 < y} = (Set.Ioi 0)ᶜ by ext y; simp,
      measure_compl measurableSet_Ioi (measure_ne_top _ _), hm, measure_univ,
      BGW.Probability.expMeasure_Ioi_of_nonneg hr le_rfl]
    simp
  filter_upwards [hp] with y hy
  exact ⟨hy.le, fun hz => (ne_of_gt hy hz).elim⟩

private theorem trajMeasure_step_support {δ : Type*} [MeasurableSpace δ]
    [MeasurableEq δ]
    (ν : Measure (ℝ × δ))
    (κ : (n : ℕ) → Kernel (Π _i : Finset.Iic n, ℝ × δ) (ℝ × δ))
    [IsProbabilityMeasure ν] [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n (h : Π _i : Finset.Iic n, ℝ × δ), ∀ᵐ y ∂κ n h,
      0 ≤ y.1 ∧ (y.1 = 0 → y.2 = (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)) (n : ℕ) :
    ∀ᵐ z ∂Kernel.trajMeasure (X := fun _ => ℝ × δ) ν κ,
      0 ≤ (z (n + 1)).1 ∧ ((z (n + 1)).1 = 0 → (z (n + 1)).2 = (z n).2) := by
  let P : ((Π _i : Finset.Iic n, ℝ × δ) × (ℝ × δ)) → Prop := fun z =>
    0 ≤ z.2.1 ∧ (z.2.1 = 0 → z.2.2 = (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)
  have hP : MeasurableSet {z | P z} := by
    change MeasurableSet ({z : (Π _i : Finset.Iic n, ℝ × δ) × (ℝ × δ) | 0 ≤ z.2.1} ∩
      {z | z.2.1 = 0 → z.2.2 = (z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2})
    apply MeasurableSet.inter (measurableSet_le measurable_const (by fun_prop))
    apply MeasurableSet.imp (measurableSet_eq_fun (by fun_prop) measurable_const)
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hk : ∀ᵐ h ∂(Kernel.trajMeasure (X := fun _ => ℝ × δ) ν κ).map
      (Preorder.frestrictLe n),
      ∀ᵐ y ∂κ n h, P (h, y) := by
    filter_upwards [] with h
    exact hκ n h
  have hp : ∀ᵐ z ∂((Kernel.trajMeasure (X := fun _ => ℝ × δ) ν κ).map
      (Preorder.frestrictLe n) ⊗ₘ κ n), P z :=
    Measure.ae_compProd_of_ae_ae hP hk
  rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at hp
  apply (ae_map_iff (by fun_prop) hP).mp at hp
  simpa only [P, Preorder.frestrictLe_apply] using hp

private theorem trajMeasure_map_zero_dirac (x : γ)
    (κ : (n : ℕ) → Kernel (Π _i : Finset.Iic n, γ) γ)
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ => γ) (Measure.dirac x) κ).map (fun z => z 0) =
      Measure.dirac x := by
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop)]
  rw [show (fun z : ℕ → γ => z 0) =
    (fun z : (Π _ : Finset.Iic (0 : ℕ), γ) => z ⟨0, by simp⟩) ∘
      Preorder.frestrictLe 0 by rfl]
  rw [Kernel.map_comp_right _ (Preorder.measurable_frestrictLe _)
    (measurable_pi_apply _), Kernel.traj_map_frestrictLe]
  rw [Kernel.partialTraj_le (by simp)]
  have hinit : Measure.map (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) => γ).symm
      (Measure.dirac x) = Measure.dirac (fun _ => x) := by
    rw [Measure.map_dirac' (by fun_prop)]
    congr
  rw [hinit, Measure.dirac_bind (Kernel.measurable _)]
  rw [Kernel.map_apply _ (measurable_pi_apply _), Kernel.deterministic_apply,
    Measure.map_dirac' (measurable_pi_apply _)]
  congr


private theorem expMeasure_Iio_zero {r : ℝ} : expMeasure r (Iio 0) = 0 := by
  change (volume.withDensity (exponentialPDF r)) (Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio, lintegral_exponentialPDF_of_nonpos le_rfl]

private theorem expMeasure_Ici_zero {r : ℝ} (hr : 0 < r) : expMeasure r (Ici 0) = 1 := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), expMeasure_Iio_zero,
    measure_univ]
  simp

private theorem expMeasure_Iic_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Iic x) = ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
    BGW.Probability.expMeasure_Ioi_of_nonneg hr hx, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]

private theorem expMeasure_Icc_zero_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Icc 0 x) = ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
  rw [← expMeasure_Iic_of_nonneg hr hx, ← Iio_union_Icc_eq_Iic hx,
    measure_union (by
      rw [Set.disjoint_left]
      intro a ha ha'
      exact (not_le_of_gt ha ha'.1).elim) measurableSet_Icc,
    expMeasure_Iio_zero, zero_add]

private theorem expMeasure_Ioc_of_nonneg {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hxy : x ≤ y) :
    expMeasure r (Ioc x y) = ENNReal.ofReal (Real.exp (-(r * x)) - Real.exp (-(r * y))) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have ht : Ioi y ⊆ Ioi x := Ioi_subset_Ioi hxy
  have hm : expMeasure r (Ioc x y) = expMeasure r (Ioi x) - expMeasure r (Ioi y) := by
    rw [← Ioi_sdiff_Ioi, measure_sdiff ht nullMeasurableSet_Ioi (measure_ne_top _ _)]
  rw [hm, BGW.Probability.expMeasure_Ioi_of_nonneg hr hx,
    BGW.Probability.expMeasure_Ioi_of_nonneg hr (hx.trans hxy),
    ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]

private theorem integral_exp_mul_interval {c t : ℝ} (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..t, Real.exp (c * x)) = (Real.exp (c * t) - 1) / c := by
  have hd (x : ℝ) : deriv (fun x => Real.exp (c * x) / c) x = Real.exp (c * x) := by
    simpa [hc] using (((Real.hasDerivAt_exp (c * x)).comp x
      ((hasDerivAt_id x).const_mul c)).div_const c).deriv
  rw [intervalIntegral.integral_deriv_eq_sub'
    (f := fun x => Real.exp (c * x) / c) (funext hd)
    (fun x _ => (((Real.hasDerivAt_exp (c * x)).comp x
      ((hasDerivAt_id x).const_mul c)).div_const c).differentiableAt) (by fun_prop)]
  simp [mul_zero, Real.exp_zero]
  field_simp

private theorem oneChild_truncated_lintegral (lam s : ℝ) (hlam : 0 < lam) (hs : 0 ≤ s) :
    (∫⁻ r in Icc 0 s, ENNReal.ofReal
      ((1 - Real.exp (-(lam * r))) * Real.exp (-(s - r))) ∂expMeasure (1 : ℝ)) =
    ENNReal.ofReal (Real.exp (-s) * (s - (1 - Real.exp (-(lam * s))) / lam)) := by
  let F : ℝ → ℝ := fun r =>
    (1 - Real.exp (-(lam * r))) * Real.exp (-(s - r))
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsFiniteMeasureOnCompacts (expMeasure (1 : ℝ)) :=
    ⟨fun _K _hK => measure_lt_top _ _⟩
  have hint : IntegrableOn F (Icc 0 s) (expMeasure (1 : ℝ)) := by
    exact hF.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun r hr =>
      mul_nonneg (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hr.1))))
        (Real.exp_pos _).le)]
  congr 1
  change (∫ r in Icc 0 s, F r ∂expMeasure (1 : ℝ)) = _
  have hreal : (∫ r in Icc 0 s, F r ∂expMeasure (1 : ℝ)) =
      ∫ r in Icc 0 s, Real.exp (-r) * F r := by
    change (∫ r in Icc 0 s, F r ∂volume.withDensity (exponentialPDF (1 : ℝ))) = _
    rw [← integral_indicator measurableSet_Icc]
    rw [integral_withDensity_eq_integral_toReal_smul
      (BGW.Probability.measurable_exponentialPDF (1 : ℝ))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Icc (0 : ℝ) s
    · simp only [Set.indicator_of_mem hr, smul_eq_mul]
      rw [exponentialPDF_of_nonneg hr.1,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 : ℝ) * Real.exp (-(1 * r)))]
      simp only [one_mul]
    · simp only [Set.indicator_of_notMem hr]
      by_cases hr0 : 0 ≤ r
      · simp
      · simp [exponentialPDF_of_neg (lt_of_not_ge hr0)]
  rw [hreal, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  have hfun : (fun r => Real.exp (-r) * F r) =
      fun r => Real.exp (-s) * (1 - Real.exp (-(lam * r))) := by
    funext r
    dsimp [F]
    rw [show -s = -r + -(s - r) by ring, Real.exp_add]
    ring
  have hi₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 s := intervalIntegrable_const
  have hi₂ : IntervalIntegrable (fun x : ℝ => Real.exp (-(lam * x))) volume 0 s :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-(lam * x))).intervalIntegrable 0 s
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi₁ hi₂,
    intervalIntegral.integral_const]
  have heq : (∫ x in (0 : ℝ)..s, Real.exp (-(lam * x))) =
      (Real.exp (-(lam * s)) - 1) / (-lam) := by
    simpa only [neg_mul] using
      (integral_exp_mul_interval (c := -lam) (t := s) (neg_ne_zero.mpr hlam.ne'))
  rw [heq]
  simp
  field_simp [hlam.ne']
  ring

private theorem oneChild_clock_cylinder_formula {lam s t : ℝ} (hlam : 0 < lam)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure (1 : ℝ)))
      {p | 0 ≤ p.1 ∧ p.1 ≤ t ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.2.1 ≤ s ∧
        0 ≤ p.2.2 ∧ s < p.1 + p.2.2} =
    ENNReal.ofReal ((1 - Real.exp (-(lam * s))) *
      (Real.exp (-s) - Real.exp (-t)) + Real.exp (-s) *
        (s - (1 - Real.exp (-(lam * s))) / lam)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let E := (expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure (1 : ℝ)))
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {p | 0 ≤ p.1 ∧ p.1 ≤ t ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.2.1 ≤ s ∧
      0 ≤ p.2.2 ∧ s < p.1 + p.2.2}
  let S₁ : Set (ℝ × (ℝ × ℝ)) := Ioc s t ×ˢ (Icc 0 s ×ˢ Ici 0)
  let S₂ : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.1 ∈ Icc 0 s ∧ p.2.1 ∈ Icc 0 p.1 ∧ p.2.2 ∈ Ioi (s - p.1)}
  have hS : S = S₁ ∪ S₂ := by
    ext p
    simp only [S, S₁, S₂, mem_union, mem_prod, mem_Ioc, mem_Icc, mem_Ici, mem_Ioi,
      mem_ofPred_eq]
    constructor
    · rintro ⟨hr0, hrt, hi0, hir, his, hq0, hsq⟩
      by_cases hrs : s < p.1
      · exact Or.inl ⟨⟨hrs, hrt⟩, ⟨⟨hi0, his⟩, hq0⟩⟩
      · exact Or.inr ⟨⟨hr0, le_of_not_gt hrs⟩, ⟨hi0, hir⟩, by linarith⟩
    · rintro (⟨⟨hrs, hrt⟩, ⟨hi0, his⟩, hq0⟩ | ⟨⟨hr0, hrs⟩, ⟨hi0, hir⟩, hq⟩)
      · exact ⟨by linarith, hrt, hi0, his.trans_lt hrs |>.le, his, hq0, by linarith⟩
      · have hq0 : 0 ≤ p.2.2 := by linarith [sub_nonneg.mpr hrs]
        exact ⟨hr0, hrs.trans hst, hi0, hir, hir.trans hrs, hq0, by linarith⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    exact (not_lt_of_ge hp₂.1.2 hp₁.1.1).elim
  have hm₁ : MeasurableSet S₁ :=
    measurableSet_Ioc.prod (measurableSet_Icc.prod measurableSet_Ici)
  have hm₂ : MeasurableSet S₂ := by
    dsimp [S₂]
    measurability
  have hm : MeasurableSet S := hS ▸ hm₁.union hm₂
  have h₁ : E S₁ = ENNReal.ofReal ((1 - Real.exp (-(lam * s))) *
      (Real.exp (-s) - Real.exp (-t))) := by
    dsimp [E, S₁]
    rw [Measure.prod_prod, Measure.prod_prod,
      expMeasure_Ioc_of_nonneg zero_lt_one hs hst,
      expMeasure_Icc_zero_of_nonneg hlam hs, expMeasure_Ici_zero zero_lt_one, mul_one]
    simp only [one_mul]
    rw [← ENNReal.ofReal_mul (by
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hst)))]
    congr 1
    ring
  have h₂ : E S₂ = ENNReal.ofReal (Real.exp (-s) *
      (s - (1 - Real.exp (-(lam * s))) / lam)) := by
    dsimp [E, S₂]
    rw [Measure.prod_apply hm₂]
    have hsec (r : ℝ) : ((expMeasure lam).prod (expMeasure (1 : ℝ)))
        (Prod.mk r ⁻¹' {p | p.1 ∈ Icc 0 s ∧ p.2.1 ∈ Icc 0 p.1 ∧
          p.2.2 ∈ Ioi (s - p.1)}) =
        (Icc 0 s).indicator (fun r => ENNReal.ofReal
          ((1 - Real.exp (-(lam * r))) * Real.exp (-(s - r)))) r := by
      by_cases hr : r ∈ Icc 0 s
      · rw [Set.indicator_of_mem hr]
        have hpre : Prod.mk r ⁻¹' {p : ℝ × (ℝ × ℝ) |
            p.1 ∈ Icc 0 s ∧ p.2.1 ∈ Icc 0 p.1 ∧ p.2.2 ∈ Ioi (s - p.1)} =
            Icc 0 r ×ˢ Ioi (s - r) := by
          ext ⟨i, q⟩
          simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_Icc, mem_Ioi]
          constructor
          · exact fun h => ⟨h.2.1, h.2.2⟩
          · exact fun h => ⟨hr, h.1, h.2⟩
        rw [hpre, Measure.prod_prod,
          expMeasure_Icc_zero_of_nonneg hlam hr.1,
          BGW.Probability.expMeasure_Ioi_of_nonneg zero_lt_one (sub_nonneg.mpr hr.2),
          ← ENNReal.ofReal_mul (by
            exact sub_nonneg.mpr
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hr.1))))]
        simp only [one_mul]
      · rw [Set.indicator_of_notMem hr]
        have hempty : Prod.mk r ⁻¹' {p : ℝ × (ℝ × ℝ) |
            p.1 ∈ Icc 0 s ∧ p.2.1 ∈ Icc 0 p.1 ∧ p.2.2 ∈ Ioi (s - p.1)} = ∅ := by
          ext ⟨i, q⟩
          simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h => hr h.1
        rw [hempty, measure_empty]
    rw [show (fun r : ℝ => ((expMeasure lam).prod (expMeasure (1 : ℝ)))
        (Prod.mk r ⁻¹' {p : ℝ × (ℝ × ℝ) | p.1 ∈ Icc 0 s ∧
          p.2.1 ∈ Icc 0 p.1 ∧ p.2.2 ∈ Ioi (s - p.1)})) =
        (Icc 0 s).indicator (fun r => ENNReal.ofReal
          ((1 - Real.exp (-(lam * r))) * Real.exp (-(s - r)))) from funext hsec]
    rw [lintegral_indicator measurableSet_Icc]
    exact oneChild_truncated_lintegral lam s hlam hs
  have hfirst : 0 ≤ (1 - Real.exp (-(lam * s))) *
      (Real.exp (-s) - Real.exp (-t)) := by
    exact mul_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hs))))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hst)))
  have hsecond : 0 ≤ Real.exp (-s) * (s - (1 - Real.exp (-(lam * s))) / lam) := by
    apply mul_nonneg (Real.exp_pos _).le
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hlam).2
    have hle := Real.add_one_le_exp (-(lam * s))
    nlinarith
  change E S = _
  rw [hS, measure_union hdisj hm₂, h₁, h₂, ← ENNReal.ofReal_add hfirst hsecond]

private theorem encard_survivingSet (x : ℝ) (ω : ReproductionField) :
    ENat.toENNReal {v | ∃ n, v ∈ survivingGeneration x ω n}.encard =
      totalSurvivingProgeny x ω := by
  rw [ChaseEscapeCTMCAux.encard_eq_tsum_length]
  unfold totalSurvivingProgeny
  apply tsum_congr
  intro n
  have hset : {u | (u ∈ {v | ∃ n, v ∈ survivingGeneration x ω n}) ∧
      u.length = n} = (↑(survivingGeneration x ω n) : Set Address) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe,
      mem_survivingGeneration, mem_generation]
    constructor
    · rintro ⟨⟨m, ⟨hp, hm⟩, hs⟩, hn⟩
      have hmn : m = n := hm.symm.trans hn
      subst m
      exact ⟨⟨hp, hn⟩, hs⟩
    · rintro ⟨⟨hp, hn⟩, hs⟩
      exact ⟨⟨n, ⟨hp, hn⟩, hs⟩, hn⟩
  rw [hset]
  simp

private theorem survivingSet_empty_of_neg {x : ℝ} (hx : x < 0) (ω : ReproductionField) :
    {v | ∃ n, v ∈ survivingGeneration x ω n} = ∅ := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨n, hv⟩
  have hs := ((mem_survivingGeneration x ω n v).mp hv).2
  have h0 := hs ⟨0, by simp⟩
  exact (not_le_of_gt hx) (by simpa using h0)

private theorem mem_of_prefix_of_dropLast {A : Finset Address}
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) {a b : Address} (ha : a ∈ A)
    (hb : b <+: a) : b ∈ A := by
  obtain ⟨t, rfl⟩ := hb
  induction t using List.reverseRecOn with
  | nil => simpa using ha
  | append_singleton t j ih =>
    apply ih
    have hd := hclosed (b ++ t ++ [j]) (by simpa only [List.append_assoc] using ha)
    simpa using hd

private theorem encard_union_append_images (A B : Finset Address)
    (S : ↥B → Set Address)
    (hA : ∀ a ∈ A, ∀ (b : ↥B) (v : Address), b.1 ++ v ≠ a)
    (hB : ∀ (b b' : ↥B) (v v' : Address), b.1 ++ v = b'.1 ++ v' → b = b') :
    ENat.toENNReal ((A : Set Address) ∪ ⋃ b : ↥B, (fun v => b.1 ++ v) '' S b).encard =
      (A.card : ℝ≥0∞) + ∑ b : ↥B, ENat.toENNReal (S b).encard := by
  have hbi : Pairwise (Disjoint on fun b : ↥B => (fun v => b.1 ++ v) '' S b) := by
    intro b b' hne
    apply Set.disjoint_left.2
    rintro w ⟨v, hv, rfl⟩ ⟨v', hv', heq⟩
    exact hne (hB b b' v v' heq.symm)
  have hAB : Disjoint (A : Set Address) (⋃ b : ↥B, (fun v => b.1 ++ v) '' S b) := by
    apply Set.disjoint_left.2
    intro a ha
    simp only [Set.mem_iUnion] at *
    rintro ⟨b, v, hv, heq⟩
    exact hA a ha b v heq
  let F : ENat →+ ℝ≥0∞ :=
    { toFun := ENat.toENNReal
      map_zero' := by simp
      map_add' := ENat.toENNReal_add }
  rw [Set.encard_union_eq hAB, Set.encard_iUnion_of_finite hbi,
    finsum_eq_sum_of_fintype, ENat.toENNReal_add, Set.encard_coe_eq_coe_finsetCard]
  congr 1
  change F (∑ i, ((fun v => i.1 ++ v) '' S i).encard) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [(List.append_right_injective b.1).encard_image]
  rfl

private theorem ae_snd_ne_exp_fst {δ : Type*} [MeasurableSpace δ] (μ : Measure δ)
    (f : δ → ℝ) (hf : Measurable f) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ p ∂μ.prod (expMeasure r), p.2 ≠ f p.1 := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  apply (Measure.ae_prod_iff_ae_ae (by measurability : MeasurableSet
    {p : δ × ℝ | p.2 ≠ f p.1})).2
  filter_upwards [] with x
  rw [ae_iff]
  simp
  change (volume.withDensity (exponentialPDF r)) {f x} = 0
  exact measure_singleton _

private theorem binary_surviving_generation (c : Address → ℝ × ℝ) (n : ℕ) :
    {u | u ∈ ({u | chaseEscapeSurvives chaseEscapeBinaryTree {[]} 0 c u} : Set Address) ∧
      u.length = n} = (↑(survivingGeneration 0 (chaseEscapeReproductionField c) n) :
        Set Address) := by
  ext u
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_survivingGeneration, mem_generation,
    chaseEscapeBinary_survives_iff]
  tauto

private theorem oneChild_threeClock_law (lam : ℝ) (hlam : 0 < lam) :
    (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)).map
      (fun c => ((c []).1, ((c [1]).2, (c [1]).1))) =
        (expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure (1 : ℝ))) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : Address, IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod (expMeasure lam)) :=
    fun _ => inferInstance
  have hpair : (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)).map
      (fun c => (c [], c [1])) = ((expMeasure (1 : ℝ)).prod (expMeasure lam)).prod
        ((expMeasure (1 : ℝ)).prod (expMeasure lam)) :=
    Measure.infinitePi_map_eval_prod (by decide)
  have he : (fun c : Address → ℝ × ℝ => ((c []).1, ((c [1]).2, (c [1]).1))) =
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.swap)) ∘
        (fun c : Address → ℝ × ℝ => (c [], c [1])) := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), hpair,
    show (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.swap)) =
      Prod.map Prod.fst Prod.swap by rfl,
    ← Measure.map_prod_map _ _ measurable_fst measurable_swap,
    Measure.map_fst_prod, measure_univ, one_smul, Measure.prod_swap]

private theorem oneChild_threeClock_nonneg (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ c ∂Measure.infinitePi (fun _ : Address => (expMeasure 1).prod (expMeasure lam)),
      0 ≤ (c []).1 ∧ 0 ≤ (c [1]).2 ∧ 0 ≤ (c [1]).1 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : Address, IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod (expMeasure lam)) :=
    fun _ => inferInstance
  have hfirst (u : Address) :
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)).map
        (fun c => (c u).1) = expMeasure (1 : ℝ) := by
    change Measure.map (Prod.fst ∘ fun c : Address → ℝ × ℝ => c u)
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply u),
      Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul]
  have hsecond (u : Address) :
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)).map
        (fun c => (c u).2) = expMeasure lam := by
    change Measure.map (Prod.snd ∘ fun c : Address → ℝ × ℝ => c u)
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)) = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply u),
      Measure.infinitePi_map_eval, Measure.map_snd_prod, measure_univ, one_smul]
  have hnnfst (u : Address) :
      ∀ᵐ c ∂Measure.infinitePi (fun _ : Address => (expMeasure 1).prod (expMeasure lam)),
        0 ≤ (c u).1 := by
    apply (ae_map_iff (measurable_pi_apply u).fst.aemeasurable measurableSet_Ici).1
    rw [hfirst u]
    exact BGW.Probability.expMeasure_ae_nonneg zero_lt_one
  have hnnsnd (u : Address) :
      ∀ᵐ c ∂Measure.infinitePi (fun _ : Address => (expMeasure 1).prod (expMeasure lam)),
        0 ≤ (c u).2 := by
    apply (ae_map_iff (measurable_pi_apply u).snd.aemeasurable measurableSet_Ici).1
    rw [hsecond u]
    exact BGW.Probability.expMeasure_ae_nonneg hlam
  filter_upwards [hnnfst [], hnnfst [1], hnnsnd [1]] with c hr hcR hcI
  exact ⟨hr, hcI, hcR⟩

private theorem measurable_clockPath {σ : Type*} [MeasurableSpace σ]
    (T : Tree) (A : Finset Address) (x : ℝ) (s i r : σ) :
    Measurable (fun c (t : ℝ≥0) (u : Address) => if chaseEscapeSurvives T A x c u then
      if t < chaseEscapeRecoveryTime x c u then
        if chaseEscapeInfectionTime A c u ≤ t then i else s
      else r
    else s) := by
  have hI (u : Address) : Measurable (fun c => chaseEscapeInfectionTime A c u) := by
    induction u using List.reverseRecOn with
    | nil => simp [chaseEscapeInfectionTime]
    | append_singleton v j ih =>
      by_cases hv : v ++ [j] ∈ A
      · simp [chaseEscapeInfectionTime, hv]
      · convert ih.add ((measurable_pi_apply (v ++ [j])).snd) using 1
        funext c
        simp only [chaseEscapeInfectionTime, List.reverseRecOn_concat, hv, ite_false,
          Pi.add_apply]
  have hR (u : Address) : Measurable (fun c => chaseEscapeRecoveryTime x c u) := by
    fun_prop [chaseEscapeRecoveryTime]
  have hG (u : Address) : MeasurableSet {c | chaseEscapeSurvivalGate A x c u} := by
    unfold chaseEscapeSurvivalGate
    apply MeasurableSet.union
    · exact MeasurableSet.const (u ∈ A)
    · exact measurableSet_le (hI u) (by fun_prop)
  have hS (u : Address) : MeasurableSet {c | chaseEscapeSurvives T A x c u} := by
    unfold chaseEscapeSurvives
    by_cases hu : Present T u
    · simp only [hu, true_and]
      have hset : {c | ∀ k ∈ Finset.range (u.length + 1),
          chaseEscapeSurvivalGate A x c (u.take k)} =
          ⋂ k : Fin (u.length + 1),
            {c | chaseEscapeSurvivalGate A x c (u.take k.val)} := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h k => h k.val (Finset.mem_range.mpr k.isLt),
          fun h k hk => h ⟨k, Finset.mem_range.mp hk⟩⟩
      rw [hset]
      exact MeasurableSet.iInter fun k => hG (u.take k.val)
    · simp [hu]
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro u
  exact Measurable.ite (hS u)
    (Measurable.ite (measurableSet_lt measurable_const (hR u))
      (Measurable.ite (measurableSet_le (hI u) measurable_const)
        measurable_const measurable_const) measurable_const) measurable_const

private theorem binary_clockSurviving_generation_encard (c : Address → ℝ × ℝ) (n : ℕ) :
    ENat.toENNReal {u | chaseEscapeSurvives chaseEscapeBinaryTree {[]} 0 c u ∧
      u.length = n}.encard = ((survivingGeneration 0 (chaseEscapeReproductionField c) n).card :
        ℝ≥0∞) := by
  have hset := binary_surviving_generation c n
  change ENat.toENNReal ({u | u ∈ {u | chaseEscapeSurvives chaseEscapeBinaryTree {[]} 0 c u} ∧
    u.length = n}.encard) = _
  rw [hset]
  simp

private theorem binary_clockSurviving_encard (c : Address → ℝ × ℝ) :
    ENat.toENNReal {u | chaseEscapeSurvives chaseEscapeBinaryTree {[]} 0 c u}.encard =
      totalSurvivingProgeny 0 (chaseEscapeReproductionField c) := by
  rw [ChaseEscapeCTMCAux.encard_eq_tsum_length]
  unfold totalSurvivingProgeny
  apply tsum_congr
  intro n
  exact binary_clockSurviving_generation_encard c n

private theorem oneChild_infectionTime_nil (c : Address → ℝ × ℝ) :
    chaseEscapeInfectionTime {[]} c [] = 0 := by
  simp [chaseEscapeInfectionTime]

private theorem oneChild_infectionTime_one (c : Address → ℝ × ℝ) :
    chaseEscapeInfectionTime {[]} c [1] = (c [1]).2 := by
  let F : Address → ℕ → ℝ → ℝ := fun v j ih =>
    if v ++ [j] ∈ ({[]} : Finset Address) then 0 else ih + (c (v ++ [j])).2
  have hrec : List.reverseRecOn (([] : Address) ++ [1]) 0 F =
      F [] 1 (List.reverseRecOn [] 0 F) := List.reverseRecOn_concat 1 [] 0 F
  change List.reverseRecOn [1] 0 F = (c [1]).2
  calc
    _ = F [] 1 (List.reverseRecOn [] 0 F) := hrec
    _ = (c [1]).2 := by simp [F]

private theorem oneChild_recoveryTime_nil (c : Address → ℝ × ℝ) :
    chaseEscapeRecoveryTime 0 c [] = (c []).1 := by
  simp [chaseEscapeRecoveryTime]

private theorem oneChild_recoveryTime_one (c : Address → ℝ × ℝ) :
    chaseEscapeRecoveryTime 0 c [1] = (c []).1 + (c [1]).1 := by
  simp [chaseEscapeRecoveryTime, Fin.sum_univ_two]

private theorem oneChild_survives_nil (c : Address → ℝ × ℝ) :
    chaseEscapeSurvives chaseEscapeOneChildTree {[]} 0 c [] := by
  refine ⟨trivial, fun k hk => ?_⟩
  simp [chaseEscapeSurvivalGate]

private theorem oneChild_gate_one (c : Address → ℝ × ℝ) :
    chaseEscapeSurvivalGate {[]} 0 c [1] ↔ (c [1]).2 ≤ (c []).1 := by
  rw [chaseEscapeSurvivalGate]
  simp only [Finset.mem_singleton, List.cons_ne_nil, oneChild_infectionTime_one,
    List.length_singleton, Fin.sum_univ_one, Fin.val_zero, List.take_zero, zero_add]
  simp

private theorem oneChild_survives_one (c : Address → ℝ × ℝ) :
    chaseEscapeSurvives chaseEscapeOneChildTree {[]} 0 c [1] ↔ (c [1]).2 ≤ (c []).1 := by
  constructor
  · intro h
    exact (oneChild_gate_one c).1 (h.2 1 (by simp))
  · intro hg
    refine ⟨by simp [chaseEscapeOneChildTree, Present, degree_prune], ?_⟩
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by
      simp only [List.length_singleton, Finset.mem_range] at hk
      omega
    rcases hk' with rfl | rfl
    · simp [chaseEscapeSurvivalGate]
    · exact (oneChild_gate_one c).2 hg

/-- Arrival time of trajectory state `z n`: the first `n` post-state holding clocks. -/
private def jumpTime {α : Type*} {U : Finset Address} (z : ℕ → ℝ × (↥U → α))
    (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (z (k + 1)).1
open scoped Classical in
/-- Piecewise-constant path from a finite-subtree holding/transition trajectory.  The first `n`
whose next arrival time exceeds `t` determines `z n`.  If no such `n` exists, the fallback is
the state after `2*|U|` steps; this denotes absorption only on generated trajectories. -/
private def jumpPath {α : Type*} {U : Finset Address}
    (z : ℕ → ℝ × (↥U → α)) : ℝ≥0 → ↥U → α :=
  fun t => if h : ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1) then
      (z (Nat.find h)).2
    else (z (2 * U.card)).2
/-- The finite-subtree holding/transition trajectory is measurably converted into a path. -/
private theorem measurable_jumpPath {α : Type*} [MeasurableSpace α] (U : Finset Address) :
    Measurable (jumpPath (U := U) (α := α)) := by
  have hJ (t : ℝ≥0) (n : ℕ) : MeasurableSet
      {z : ℕ → ℝ × (↥U → α) | (t : ℝ) <
        jumpTime z (n + 1)} := by
    apply measurableSet_lt measurable_const
    fun_prop [jumpTime]
  have hE (t : ℝ≥0) : MeasurableSet {z : ℕ → ℝ × (↥U → α) |
      ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1)} :=
    by
      rw [show {z : ℕ → ℝ × (↥U → α) |
          ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1)} =
        ⋃ n, {z : ℕ → ℝ × (↥U → α) |
          (t : ℝ) < jumpTime z (n + 1)} by ext z; simp]
      exact MeasurableSet.iUnion (hJ t)
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro u
  have hmain : Measurable (fun z : {z : ℕ → ℝ × (↥U → α) |
      ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1)} =>
      (z.1 (Nat.find z.2)).2 u) := by
    apply Measurable.find
      (f := fun n (z : {z : ℕ → ℝ × (↥U → α) |
        ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1)}) => (z.1 n).2 u)
      (p := fun n (z : {z : ℕ → ℝ × (↥U → α) |
        ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1)}) =>
        (t : ℝ) < jumpTime z.1 (n + 1))
    · intro n
      exact (measurable_pi_apply u).comp
        ((measurable_pi_apply n).comp measurable_subtype_coe).snd
    · intro n
      exact (hJ t n).preimage measurable_subtype_coe
  apply measurable_of_restrict_of_restrict_compl (hE t)
  · have heq : ({z : ℕ → ℝ × (↥U → α) |
        ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1)}.domRestrict
          fun c => jumpPath c t u) =
        (fun z : {z : ℕ → ℝ × (↥U → α) |
          ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1)} =>
          (z.1 (Nat.find z.2)).2 u) := by
      funext z
      simp only [Set.domRestrict, jumpPath]
      split_ifs with h
      · rfl
      · exact (h z.2).elim
    rw [heq]
    exact hmain
  · have hf : Measurable (fun z : ↥({z : ℕ → ℝ × (↥U → α) |
        ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1)}ᶜ : Set _) =>
        (z.1 (2 * U.card)).2 u) :=
      (measurable_pi_apply u).comp
        ((measurable_pi_apply (2 * U.card)).comp measurable_subtype_coe).snd
    have heq : ({z : ℕ → ℝ × (↥U → α) |
        ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1)}ᶜ : Set _).domRestrict
          (fun c => jumpPath c t u) =
        (fun z : ↥({z : ℕ → ℝ × (↥U → α) |
          ∃ n : ℕ, (t : ℝ) < jumpTime z (n + 1)}ᶜ : Set _) =>
          (z.1 (2 * U.card)).2 u) := by
      funext z
      simp only [Set.domRestrict, jumpPath]
      split_ifs with h
      · exact (z.2 h).elim
      · rfl
    rw [heq]
    exact hf
private theorem jumpPath_zero_ae [MeasurableSpace α] {U : Finset Address}
    {x : ℝ × (↥U → α)}
    (κ : (n : ℕ) → Kernel (Π _i : Finset.Iic n, ℝ × (↥U → α)) (ℝ × (↥U → α)))
    [∀ n, IsMarkovKernel (κ n)]
    (hs : ∀ n, ∀ᵐ z ∂Kernel.trajMeasure (X := fun _ => ℝ × (↥U → α))
      (Measure.dirac x) κ, 0 ≤ (z (n + 1)).1 ∧
        ((z (n + 1)).1 = 0 → (z (n + 1)).2 = (z n).2)) :
    ∀ᵐ z ∂Kernel.trajMeasure (X := fun _ => ℝ × (↥U → α))
      (Measure.dirac x) κ, jumpPath z 0 = (z 0).2 := by
  filter_upwards [ae_all_iff.mpr hs] with z hz
  have hJ (n : ℕ) : 0 ≤ jumpTime z (n + 1) := by
    exact Finset.sum_nonneg fun k _ => (hz k).1
  have hstable (n : ℕ) (hn : ¬(0 : ℝ) < jumpTime z (n + 1)) :
      (z (n + 1)).2 = (z 0).2 := by
    induction n with
    | zero =>
      have ht : (z 1).1 = 0 := le_antisymm (by simpa [jumpTime] using not_lt.mp hn)
        (hz 0).1
      exact (hz 0).2 ht
    | succ n ih =>
      have hsum : jumpTime z (n + 1 + 1) =
          jumpTime z (n + 1) + (z (n + 1 + 1)).1 := by
        simp [jumpTime, Finset.sum_range_succ]
      rw [hsum] at hn
      have hpast : ¬(0 : ℝ) < jumpTime z (n + 1) := by
        intro hp
        exact hn (by linarith [(hz (n + 1)).1])
      have ht : (z (n + 1 + 1)).1 = 0 := by
        apply le_antisymm _ (hz (n + 1)).1
        have hp0 := not_lt.mp hpast
        have hn0 := not_lt.mp hn
        linarith [hJ n]
      calc
        (z (n + 1 + 1)).2 = (z (n + 1)).2 := (hz (n + 1)).2 ht
        _ = (z 0).2 := ih hpast
  funext u
  simp only [jumpPath]
  split_ifs with h
  · cases hm : Nat.find h with
    | zero => rfl
    | succ n =>
      have hn : ¬(0 : ℝ) < jumpTime z (n + 1) :=
        Nat.find_min h (by omega)
      exact congrFun (hstable n hn) u
  · by_cases hU : 2 * U.card = 0
    · simp [hU]
    · have hn : 2 * U.card - 1 + 1 = 2 * U.card := by omega
      have hlast := hstable (2 * U.card - 1) (fun hh => h ⟨2 * U.card - 1, hh⟩)
      rw [hn] at hlast
      exact congrFun hlast u


private theorem jumpLaw_map_zero_dirac [MeasurableSpace α] {U : Finset Address}
    (x : ℝ × (↥U → α))
    (κ : (n : ℕ) → Kernel (Π _i : Finset.Iic n, ℝ × (↥U → α)) (ℝ × (↥U → α)))
    [∀ n, IsMarkovKernel (κ n)]
    (hzero : ∀ᵐ z ∂Kernel.trajMeasure (X := fun _ => ℝ × (↥U → α))
      (Measure.dirac x) κ, jumpPath z 0 = (z 0).2) :
    ((Kernel.trajMeasure (X := fun _ => ℝ × (↥U → α))
      (Measure.dirac x) κ).map jumpPath).map (fun X => X 0) =
      Measure.dirac x.2 := by
  rw [Measure.map_map (measurable_pi_apply 0) (measurable_jumpPath U)]
  calc
    _ = (Kernel.trajMeasure (X := fun _ => ℝ × (↥U → α))
        (Measure.dirac x) κ).map (fun z => (z 0).2) :=
      Measure.map_congr hzero
    _ = _ := by
      have h0 := congrArg (fun m : Measure (ℝ × (↥U → α)) => m.map Prod.snd)
        (trajMeasure_map_zero_dirac x κ)
      rw [Measure.map_map measurable_snd (measurable_pi_apply 0),
        Measure.map_dirac' measurable_snd] at h0
      simpa only [Function.comp_def] using h0


end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxLaw
