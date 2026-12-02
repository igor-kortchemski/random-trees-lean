/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.PathLawConvergenceAuxPast

/-!
# Squared increments at finitely valued stopping times

On each stopping-time atom the ordered-cylinder identities express the squared increment
through the two semigroup tests for a function and its square.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.PathLawConvergence

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {T : ℝ}

private def squaredIncrement (f : C₀(E, ℝ)) (p : D T E) (s t : Icc (0 : ℝ) T) : ℝ :=
  (f (p t) - f (p s)) ^ 2

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_test_le (f : C₀(E, ℝ)) (y : E) : ‖f y‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm y

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_gridProduct_le (l : List (Icc (0 : ℝ) T × C₀(E, ℝ))) (p : D T E) :
    ‖gridProduct l p‖ ≤ (l.map fun a => ‖a.2‖).prod := by
  induction l with
  | nil => simp [gridProduct]
  | cons a l ih =>
      change ‖a.2 (p a.1) * gridProduct l p‖ ≤ ‖a.2‖ * (l.map fun a => ‖a.2‖).prod
      rw [norm_mul]
      exact mul_le_mul (norm_test_le _ _) ih (norm_nonneg _) (norm_nonneg _)

private def squaredPayoff (S : C0FellerSemigroup E) (f : C₀(E, ℝ)) (d : ℝ≥0)
    (y : E) : ℝ :=
  S.op d (f * f) y - 2 * f y * S.op d f y + (f y) ^ 2

private theorem setIntegral_squaredIncrement [LocallyCompactSpace E]
    [TopologicalSpace.SeparableSpace E]
    (S : C0FellerSemigroup E) (P : HasFellerPathLaw S (T := T)) (x : E) (f : C₀(E, ℝ))
    {s t : Icc (0 : ℝ) T} (hst : s ≤ t) (A : Set (D T E))
    (hA : MeasurableSet[rawPathFiltration (E := E) s] A) :
    (∫ p in A, squaredIncrement f p s t ∂(P.pathLaw x : Measure (D T E))) =
      ∫ p in A, squaredPayoff S f (t.1.toNNReal - s.1.toNNReal) (p s)
        ∂(P.pathLaw x : Measure (D T E)) := by
  let μ : Measure (D T E) := P.pathLaw x
  let d := t.1.toNNReal - s.1.toNNReal
  let u₁ (p : D T E) := (f * f) (p t)
  let u₂ (p : D T E) := f (p s) * f (p t)
  let v₁ (p : D T E) := S.op d (f * f) (p s)
  let v₂ (p : D T E) := f (p s) * S.op d f (p s)
  let w (p : D T E) := (f * f) (p s)
  have hu₁ : Integrable u₁ μ := integrable_eval_test μ t _
  have hv₁ : Integrable v₁ μ := integrable_eval_test μ s _
  have hw : Integrable w μ := integrable_eval_test μ s _
  have mul_eval (r : Icc (0 : ℝ) T) (g : C₀(E, ℝ)) :
      Integrable (fun p : D T E => f (p s) * g (p r)) μ :=
    (integrable_eval_test μ r g).bdd_mul (integrable_eval_test μ s f).aestronglyMeasurable
      (ae_of_all _ fun p => norm_test_le f (p s))
  have hu₂ : Integrable u₂ μ := mul_eval t f
  have hv₂ : Integrable v₂ μ := mul_eval s (S.op d f)
  have hu : (fun p => squaredIncrement f p s t) = fun p => u₁ p - 2 * u₂ p + w p := by
    funext p
    change (f (p t) - f (p s)) ^ 2 = f (p t) * f (p t) -
      2 * (f (p s) * f (p t)) + f (p s) * f (p s)
    ring
  have hv : (fun p : D T E => squaredPayoff S f d (p s)) =
      fun p => v₁ p - 2 * v₂ p + w p := by
    funext p
    change S.op d (f * f) (p s) - 2 * f (p s) * S.op d f (p s) + (f (p s)) ^ 2 =
      S.op d (f * f) (p s) - 2 * (f (p s) * S.op d f (p s)) + f (p s) * f (p s)
    ring
  change (∫ p in A, squaredIncrement f p s t ∂μ) =
    ∫ p in A, squaredPayoff S f d (p s) ∂μ
  rw [hu, hv]
  refine setIntegral_eq_of_gridProduct μ s _ _ ((hu₁.sub (hu₂.const_mul 2)).add hw)
    ((hv₁.sub (hv₂.const_mul 2)).add hw) ?_ A hA
  intro l hl
  have hmul (q : D T E → ℝ) (hq : Integrable q μ) :
      Integrable (fun p => gridProduct l p * q p) μ :=
    hq.bdd_mul (measurable_gridProduct l).aestronglyMeasurable
      (ae_of_all _ (norm_gridProduct_le l))
  have hexpand (a b : D T E → ℝ) (ha : Integrable a μ) (hb : Integrable b μ) :
      (∫ p, gridProduct l p * (a p - 2 * b p + w p) ∂μ) =
        (∫ p, gridProduct l p * a p ∂μ) - 2 * (∫ p, gridProduct l p * b p ∂μ) +
          (∫ p, gridProduct l p * w p ∂μ) := by
    simp_rw [mul_add, mul_sub, mul_left_comm (gridProduct l _) 2]
    have hb' : Integrable (fun p => 2 * (gridProduct l p * b p)) μ :=
      (hmul b hb).const_mul 2
    have hab : Integrable (fun p => gridProduct l p * a p - 2 * (gridProduct l p * b p)) μ :=
      (hmul a ha).sub hb'
    rw [integral_add hab (hmul w hw), integral_sub (hmul a ha) hb', integral_const_mul]
  change (∫ p, gridProduct l p * (u₁ p - 2 * u₂ p + w p) ∂μ) =
    ∫ p, gridProduct l p * (v₁ p - 2 * v₂ p + w p) ∂μ
  rw [hexpand u₁ u₂ hu₁ hu₂, hexpand v₁ v₂ hv₁ hv₂]
  have h₁ : (∫ p, gridProduct l p * u₁ p ∂μ) = ∫ p, gridProduct l p * v₁ p ∂μ :=
    integral_gridProduct_payoff_unsorted S P x (f * f) hst l hl
  have h₂ : (∫ p, gridProduct l p * u₂ p ∂μ) = ∫ p, gridProduct l p * v₂ p ∂μ := by
    have h := integral_gridProduct_payoff_unsorted S P x f hst ((s, f) :: l) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · exact hl a ha)
    simpa only [u₂, v₂, d, gridProduct, List.map_cons, List.prod_cons, mul_assoc,
      mul_left_comm] using h
  rw [h₁, h₂]

private noncomputable def cappedAdd (hT : 0 ≤ T) (h : ℝ) (s : Icc (0 : ℝ) T) :
    Icc (0 : ℝ) T :=
  projIcc 0 T hT ((s : ℝ) + h)

private theorem cappedAdd_mono (hT : 0 ≤ T) (h : ℝ) : Monotone (cappedAdd hT h) := by
  intro s t hst
  change max 0 (min T ((s : ℝ) + h)) ≤ max 0 (min T ((t : ℝ) + h))
  gcongr

private theorem le_cappedAdd (hT : 0 ≤ T) {h : ℝ} (hh : 0 ≤ h) (s : Icc (0 : ℝ) T) :
    s ≤ cappedAdd hT h s := by
  change (s : ℝ) ≤ max 0 (min T ((s : ℝ) + h))
  exact (le_min s.2.2 (le_add_of_nonneg_right hh)).trans (le_max_right _ _)

private theorem cappedAdd_sub_le (hT : 0 ≤ T) {h : ℝ} (hh : 0 ≤ h) (s : Icc (0 : ℝ) T) :
    (cappedAdd hT h s).1.toNNReal - s.1.toNNReal ≤ h.toNNReal := by
  have hs := le_cappedAdd hT hh s
  rw [← NNReal.coe_le_coe, NNReal.coe_sub (Real.toNNReal_mono hs),
    Real.coe_toNNReal _ (cappedAdd hT h s).2.1, Real.coe_toNNReal _ s.2.1,
    Real.coe_toNNReal _ hh]
  apply sub_le_iff_le_add.mpr
  change max 0 (min T ((s : ℝ) + h)) ≤ h + (s : ℝ)
  rw [add_comm h]
  exact max_le (add_nonneg s.2.1 hh) (min_le_right _ _)

private theorem measurable_stopAtom {τ : D T E → Icc (0 : ℝ) T}
    (hτ : IsStopTime (rawPathFiltration (E := E)) τ) (hfin : (range τ).Finite)
    (s : Icc (0 : ℝ) T) :
    MeasurableSet[rawPathFiltration (E := E) s] {p | τ p = s} := by
  have h := (isStopTime_iff_isStoppingTime _ _).mp hτ
  have hc : (range (fun p => (τ p : WithTop (Icc (0 : ℝ) T)))).Countable := by
    rw [range_comp' (fun t : Icc (0 : ℝ) T => (t : WithTop (Icc (0 : ℝ) T))) τ]
    exact (hfin.image _).countable
  simpa only [WithTop.coe_eq_coe] using h.measurableSet_eq_of_countable_range hc s

private theorem continuous_cappedAdd (hT : 0 ≤ T) (h : ℝ) : Continuous (cappedAdd hT h) :=
  continuous_projIcc.comp (continuous_subtype_val.add continuous_const)

private theorem measurable_eval_stop {τ : D T E → Icc (0 : ℝ) T}
    (hτ : IsStopTime (rawPathFiltration (E := E)) τ)
    {v : Icc (0 : ℝ) T → Icc (0 : ℝ) T} (hv : Measurable v) :
    Measurable (fun p : D T E => p (v (τ p))) := by
  have hτm : Measurable τ :=
    measurable_of_Iic fun s => rawPathFiltration.le s _ (hτ s)
  exact measurable_eval₂.comp (measurable_id.prodMk (hv.comp hτm))

private theorem measurable_squaredIncrement_stop (hT : 0 ≤ T) (h : ℝ) (f : C₀(E, ℝ))
    {τ : D T E → Icc (0 : ℝ) T} (hτ : IsStopTime (rawPathFiltration (E := E)) τ) :
    Measurable (fun p => squaredIncrement f p (τ p) (cappedAdd hT h (τ p))) :=
  (Measurable.sub
    (f.continuous.measurable.comp (measurable_eval_stop hτ (continuous_cappedAdd hT h).measurable))
    (f.continuous.measurable.comp (measurable_eval_stop hτ measurable_id))).pow_const 2

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_squaredIncrement_le (f : C₀(E, ℝ)) (p : D T E)
    (s t : Icc (0 : ℝ) T) : ‖squaredIncrement f p s t‖ ≤ (‖f‖ + ‖f‖) ^ 2 := by
  unfold squaredIncrement
  rw [norm_pow]
  gcongr
  exact (norm_sub_le _ _).trans (add_le_add (norm_test_le _ _) (norm_test_le _ _))

private theorem integrable_squaredIncrement_stop (μ : Measure (D T E)) [IsFiniteMeasure μ]
    (hT : 0 ≤ T) (h : ℝ) (f : C₀(E, ℝ))
    {τ : D T E → Icc (0 : ℝ) T} (hτ : IsStopTime (rawPathFiltration (E := E)) τ) :
    Integrable (fun p => squaredIncrement f p (τ p) (cappedAdd hT h (τ p))) μ :=
  integrable_of_bounded (measurable_squaredIncrement_stop hT h f hτ)
    (fun p => norm_squaredIncrement_le f p _ _)

private theorem integral_squaredIncrement_finite_stop [LocallyCompactSpace E]
    [TopologicalSpace.SeparableSpace E] (hT : 0 ≤ T) (S : C0FellerSemigroup E)
    (P : HasFellerPathLaw S (T := T)) (x : E) (f : C₀(E, ℝ)) {h B : ℝ} (hh : 0 ≤ h)
    (hB : ∀ d ≤ h.toNNReal, ∀ y, squaredPayoff S f d y ≤ B)
    {τ : D T E → Icc (0 : ℝ) T} (hτ : IsStopTime (rawPathFiltration (E := E)) τ)
    (hfin : (range τ).Finite) :
    (∫ p, squaredIncrement f p (τ p) (cappedAdd hT h (τ p))
      ∂(P.pathLaw x : Measure (D T E))) ≤ B := by
  classical
  let μ : Measure (D T E) := P.pathLaw x
  let I := hfin.toFinset
  let A (s : Icc (0 : ℝ) T) : Set (D T E) := {p | τ p = s}
  let U (p : D T E) := squaredIncrement f p (τ p) (cappedAdd hT h (τ p))
  have hmeas (s) : MeasurableSet (A s) := rawPathFiltration.le s _ (measurable_stopAtom hτ hfin s)
  have hcover : ⋃ s ∈ I, A s = univ := by
    ext p
    simp [I, A]
  have hdisj : Set.Pairwise (↑I) (Disjoint on A) := by
    intro s _ t _ hst
    exact Set.disjoint_left.mpr fun _ hs ht => hst (hs.symm.trans ht)
  have hint : Integrable U μ := integrable_squaredIncrement_stop μ hT h f hτ
  calc
    (∫ p, U p ∂μ) = ∑ s ∈ I, ∫ p in A s, U p ∂μ := by
      rw [← setIntegral_univ, ← hcover]
      exact integral_biUnion_finset I (fun s _ => hmeas s) hdisj (fun _ _ => hint.integrableOn)
    _ ≤ ∑ s ∈ I, ∫ _ in A s, B ∂μ := by
      apply Finset.sum_le_sum
      intro s _
      calc
        (∫ p in A s, U p ∂μ) =
            ∫ p in A s, squaredIncrement f p s (cappedAdd hT h s) ∂μ := by
          apply setIntegral_congr_fun (hmeas s)
          intro p hp
          change τ p = s at hp
          simp only [U, hp]
        _ = ∫ p in A s, squaredPayoff S f
              ((cappedAdd hT h s).1.toNNReal - s.1.toNNReal) (p s) ∂μ :=
          setIntegral_squaredIncrement S P x f (le_cappedAdd hT hh s) _
            (measurable_stopAtom hτ hfin s)
        _ ≤ ∫ _ in A s, B ∂μ := by
          let d := (cappedAdd hT h s).1.toNNReal - s.1.toNNReal
          let g : C₀(E, ℝ) := S.op d (f * f) - (2 : ℝ) • (f * S.op d f) + f * f
          apply integral_mono
          · apply ((integrable_eval_test μ s g).congr (ae_of_all μ ?_)).integrableOn
            intro p
            change g (p s) = squaredPayoff S f d (p s)
            simp [g, squaredPayoff, smul_eq_mul]
            ring
          · exact integrable_const _
          · intro p
            exact hB _ (cappedAdd_sub_le hT hh s) (p s)
    _ = B := by
      rw [← integral_biUnion_finset I (fun s _ => hmeas s) hdisj
        (fun _ _ => (integrable_const B).integrableOn), hcover, setIntegral_univ]
      simp [μ]

end BGW.Probability.Feller.PathLawConvergence
