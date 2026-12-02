/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.PathLawConvergenceAuxGrid
import BGW.Skorokhod.AldousCriterionBasic
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.UrysohnsLemma

/-!
# Measurable past events of Feller paths

Products of continuous cutoffs approximate the indicators of a generating π-system of
past events. This extends the ordered-cylinder integral identities to the raw past.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped NNReal ZeroAtInfty CompactlySupported

namespace BGW.Probability.Feller.PathLawConvergence

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {T : ℝ}

private noncomputable def rawPathFiltration :
    Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace (D T E)) where
  seq s := ⨆ u : Iic s, ‹MeasurableSpace E›.comap (fun p : D T E => p u.1)
  mono' s t hst := iSup_le fun u => le_iSup_of_le ⟨u.1, u.2.trans hst⟩ le_rfl
  le' s := iSup_le fun u => (measurable_eval u.1).comap_le

private theorem measurable_raw_eval (s : Icc (0 : ℝ) T) :
    Measurable[rawPathFiltration (E := E) s] (fun p : D T E => p s) :=
  Measurable.of_comap_le (le_iSup_of_le ⟨s, le_rfl⟩ le_rfl)

private def positiveSet (f : C₀(E, ℝ)) : Set E := {x | 0 < f x}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem positiveSet_basis [LocallyCompactSpace E] :
    IsTopologicalBasis (Set.range (positiveSet (E := E))) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨f, rfl⟩
    exact isOpen_lt continuous_const f.continuous
  · intro x U hx hU
    obtain ⟨f, hf1, hf0, hfK, _⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_singleton (x := x)) hU.isClosed_compl (by simpa using hx)
    let fc : C_c(E, ℝ) := ⟨f, hfK⟩
    let g : C₀(E, ℝ) := fc
    refine ⟨positiveSet g, mem_range_self _, ?_, ?_⟩
    · change 0 < f x
      rw [hf1 (mem_singleton _)]
      exact zero_lt_one
    · intro y hy
      by_contra hyU
      change 0 < f y at hy
      rw [hf0 hyU] at hy
      exact (lt_irrefl _ hy)

private def pastCylinder (l : List (Icc (0 : ℝ) T × C₀(E, ℝ))) : Set (D T E) :=
  {p | ∀ a ∈ l, 0 < a.2 (p a.1)}

private def pastCylinders (s : Icc (0 : ℝ) T) : Set (Set (D T E)) :=
  {A | ∃ l, (∀ a ∈ l, a.1 ≤ s) ∧ pastCylinder l = A}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem pastCylinders_pi (s : Icc (0 : ℝ) T) : IsPiSystem (pastCylinders (E := E) s) := by
  rintro A ⟨l, hl, rfl⟩ B ⟨k, hk, rfl⟩ _
  refine ⟨l ++ k, ?_, ?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (hl a) (hk a)
  · ext p
    simp only [pastCylinder, mem_ofPred_eq, mem_inter_iff, List.forall_mem_append]

private theorem rawPathFiltration_eq_generateFrom [LocallyCompactSpace E]
    [TopologicalSpace.SeparableSpace E] (s : Icc (0 : ℝ) T) :
    rawPathFiltration (E := E) s = MeasurableSpace.generateFrom (pastCylinders s) := by
  apply le_antisymm
  · change (⨆ u : Iic s, ‹MeasurableSpace E›.comap (fun p : D T E => p u.1)) ≤ _
    refine iSup_le fun u => ?_
    rw [BorelSpace.measurable_eq (α := E), (positiveSet_basis (E := E)).borel_eq_generateFrom,
      MeasurableSpace.comap_generateFrom]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨[(u.1, f)], ?_, ?_⟩
    · intro a ha
      rw [List.mem_singleton.mp ha]
      exact u.2
    · ext p
      simp [pastCylinder, positiveSet]
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨l, hl, rfl⟩
    have hsingle (a : Icc (0 : ℝ) T × C₀(E, ℝ)) (ha : a.1 ≤ s) :
        MeasurableSet[rawPathFiltration (E := E) s] {p | 0 < a.2 (p a.1)} := by
      have hev : Measurable[rawPathFiltration (E := E) s] (fun p : D T E => p a.1) :=
        (measurable_raw_eval a.1).mono (rawPathFiltration.mono ha) le_rfl
      exact measurableSet_lt measurable_const (a.2.continuous.measurable.comp hev)
    induction l with
    | nil => simp [pastCylinder]
    | cons a l ih =>
      rw [show pastCylinder (a :: l) = {p | 0 < a.2 (p a.1)} ∩ pastCylinder l by
        ext p; simp [pastCylinder]]
      exact (hsingle a (hl a (by simp))).inter (ih fun b hb => hl b (by simp [hb]))

omit [MeasurableSpace E] [BorelSpace E] in
private noncomputable def positiveRamp (n : ℕ) (f : C₀(E, ℝ)) : C₀(E, ℝ) := by
  let r (z : ℝ) := min 1 (max 0 ((n + 1 : ℝ) * z))
  have hr : Continuous r := by dsimp [r]; fun_prop
  exact ⟨⟨r ∘ f, hr.comp f.continuous⟩, by
    simpa [r] using (hr.tendsto 0).comp (zero_at_infty f)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem positiveRamp_mem (n : ℕ) (f : C₀(E, ℝ)) (x : E) :
    positiveRamp n f x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem eventually_positiveRamp (f : C₀(E, ℝ)) (x : E) :
    ∀ᶠ n in atTop, positiveRamp n f x = if 0 < f x then 1 else 0 := by
  by_cases h : 0 < f x
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / f x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : 1 ≤ (n + 1 : ℝ) * f x := by
      apply (div_le_iff₀ h).mp
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    change min 1 (max 0 ((n + 1 : ℝ) * f x)) = _
    simp [h, min_eq_left (hle.trans (le_max_right _ _))]
  · apply Eventually.of_forall
    intro n
    change min 1 (max 0 ((n + 1 : ℝ) * f x)) = _
    have hm : (n + 1 : ℝ) * f x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h)
    simp [h, max_eq_left hm]

private noncomputable def rampCylinder (n : ℕ) (l : List (Icc (0 : ℝ) T × C₀(E, ℝ))) :=
  l.map fun a => (a.1, positiveRamp n a.2)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem eventually_gridProduct_ramp
    (l : List (Icc (0 : ℝ) T × C₀(E, ℝ))) (p : D T E) :
    ∀ᶠ n in atTop, gridProduct (rampCylinder n l) p =
      (pastCylinder l).indicator (fun _ => (1 : ℝ)) p := by
  classical
  induction l with
  | nil => exact Eventually.of_forall fun _ => by simp [rampCylinder, gridProduct, pastCylinder]
  | cons a l ih =>
      filter_upwards [eventually_positiveRamp a.2 (p a.1), ih] with n ha hl
      change positiveRamp n a.2 (p a.1) * gridProduct (rampCylinder n l) p = _
      rw [ha, hl]
      have hm : p ∈ pastCylinder (a :: l) ↔ 0 < a.2 (p a.1) ∧ p ∈ pastCylinder l := by
        simp only [pastCylinder, mem_ofPred_eq, List.forall_mem_cons]
      simp only [Set.indicator, hm]
      by_cases h : 0 < a.2 (p a.1) <;> by_cases hp : p ∈ pastCylinder l <;>
        simp only [h, hp, ite_true, ite_false, true_and, false_and, one_mul, zero_mul]

private theorem tendsto_gridProduct_ramp_integral (μ : Measure (D T E))
    (W : D T E → ℝ) (hW : Integrable W μ)
    (l : List (Icc (0 : ℝ) T × C₀(E, ℝ))) (hl : MeasurableSet (pastCylinder l)) :
    Tendsto (fun n => ∫ p, gridProduct (rampCylinder n l) p * W p ∂μ)
      atTop (𝓝 (∫ p in pastCylinder l, W p ∂μ)) := by
  rw [← integral_indicator hl]
  apply tendsto_integral_of_dominated_convergence (fun p => ‖W p‖)
  · intro n
    exact (measurable_gridProduct _).aestronglyMeasurable.mul hW.aestronglyMeasurable
  · exact hW.norm
  · intro n
    apply ae_of_all
    intro p
    have hp := gridProduct_nonneg_le_one (rampCylinder n l) p (by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact positiveRamp_mem n b.2)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.2
  · apply ae_of_all
    intro p
    refine tendsto_const_nhds.congr' ((eventually_gridProduct_ramp l p).mono ?_)
    intro n hn
    change _ = gridProduct (rampCylinder n l) p * W p
    rw [hn]
    by_cases hp : p ∈ pastCylinder l <;> simp [hp]

private theorem setIntegral_eq_of_gridProduct [LocallyCompactSpace E]
    [TopologicalSpace.SeparableSpace E]
    (μ : Measure (D T E)) (s : Icc (0 : ℝ) T)
    (U V : D T E → ℝ) (hU : Integrable U μ) (hV : Integrable V μ)
    (hgrid : ∀ l : List (Icc (0 : ℝ) T × C₀(E, ℝ)), (∀ a ∈ l, a.1 ≤ s) →
      (∫ p, gridProduct l p * U p ∂μ) = ∫ p, gridProduct l p * V p ∂μ)
    (A : Set (D T E)) (hA : MeasurableSet[rawPathFiltration (E := E) s] A) :
    (∫ p in A, U p ∂μ) = ∫ p in A, V p ∂μ := by
  induction A, hA using MeasurableSpace.induction_on_inter
    (rawPathFiltration_eq_generateFrom (E := E) s) (pastCylinders_pi s) with
  | empty => simp
  | basic A hA =>
      obtain ⟨l, hl, rfl⟩ := hA
      have hm := rawPathFiltration.le s _ (rawPathFiltration_eq_generateFrom (E := E) s ▸
        MeasurableSpace.measurableSet_generateFrom (show pastCylinder l ∈ pastCylinders s
          from ⟨l, hl, rfl⟩))
      refine tendsto_nhds_unique (tendsto_gridProduct_ramp_integral μ U hU l hm) ?_
      refine (tendsto_gridProduct_ramp_integral μ V hV l hm).congr fun n => (hgrid _ ?_).symm
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hl b hb
  | compl A hA ih =>
      have hAll : (∫ p, U p ∂μ) = ∫ p, V p ∂μ := by
        simpa [gridProduct] using hgrid [] (by simp)
      rw [setIntegral_compl (rawPathFiltration.le s _ hA) hU,
        setIntegral_compl (rawPathFiltration.le s _ hA) hV, ih, hAll]
  | iUnion A hd hm ih =>
      rw [integral_iUnion (fun i => rawPathFiltration.le s _ (hm i)) hd hU.integrableOn,
        integral_iUnion (fun i => rawPathFiltration.le s _ (hm i)) hd hV.integrableOn]
      exact tsum_congr ih

omit [BorelSpace E] in
private theorem integral_gridProduct_payoff_unsorted
    (S : C0FellerSemigroup E) (P : HasFellerPathLaw S (T := T)) (x : E) (g : C₀(E, ℝ))
    {s t : Icc (0 : ℝ) T} (hst : s ≤ t) (l : List (Icc (0 : ℝ) T × C₀(E, ℝ)))
    (hl : ∀ a ∈ l, a.1 ≤ s) :
    (∫ p, gridProduct l p * g (p t) ∂(P.pathLaw x : Measure (D T E))) =
      ∫ p, gridProduct l p * S.op (t.1.toNNReal - s.1.toNNReal) g (p s)
        ∂(P.pathLaw x : Measure (D T E)) := by
  let k := l.mergeSort (fun a b => decide (a.1 ≤ b.1))
  have hp : k.Perm l := List.mergeSort_perm _ _
  have hsort : k.Pairwise (fun a b => a.1 ≤ b.1) := by
    simpa [k] using l.pairwise_mergeSort
      (le := fun a b => decide (a.1 ≤ b.1))
      (fun a b c => by simpa using (show a.1 ≤ b.1 → b.1 ≤ c.1 → a.1 ≤ c.1 from le_trans))
      (fun a b => by simpa using le_total a.1 b.1)
  have heq : gridProduct k = gridProduct l := by
    funext p
    exact (hp.map fun a => a.2 (p a.1)).prod_eq
  simpa only [heq] using integral_gridProduct_payoff S P x g hst k hsort
    (fun a ha => hl a (hp.mem_iff.mp ha))

end BGW.Probability.Feller.PathLawConvergence
