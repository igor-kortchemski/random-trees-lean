/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutCompensatorAuxClock
public import Mathlib.Probability.Martingale.Basic

/-! Martingale increments for weighted jumps of finite independent clock fields. -/

@[expose] public section

open Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Fragmentation.CayleyCutCompensatorAuxProcess

open CayleyCutCompensatorAuxClock

variable {E : Type*} [Fintype E] {rate : ℝ}

/-- The sum of the weights at clocks in the given time window. -/
noncomputable def jumpSum (w : E → ℝ × (E → ℝ) → ℝ)
    (B : Set ℝ) (τ : E → ℝ) : ℝ :=
  ∑ e, B.indicator (fun u => w e (u, τ)) (τ e)

/-- The rate obtained by summing the weights of clocks still live just before time `u`. -/
noncomputable def jumpRate (rate : ℝ) (w : E → ℝ × (E → ℝ) → ℝ)
    (u : ℝ) (τ : E → ℝ) : ℝ :=
  rate * ∑ e, (Ici u).indicator (fun _ => w e (u, τ)) (τ e)

private theorem measurable_jumpRate {w : E → ℝ × (E → ℝ) → ℝ}
    (hw : ∀ e, Measurable (w e)) :
    Measurable fun z : ℝ × (E → ℝ) => jumpRate rate w z.1 z.2 := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro e _
  exact (hw e).indicator (measurableSet_le measurable_fst
    ((measurable_pi_apply e).comp measurable_snd))

private theorem norm_indicator_le_of_bound {w : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (B : Set ℝ) (h : ∀ u ∈ B, ‖w u‖ ≤ C) (u : ℝ) :
    ‖B.indicator w u‖ ≤ C := by
  by_cases hu : u ∈ B
  · simpa only [indicator_of_mem hu] using h u hu
  · simpa only [indicator_of_notMem hu, norm_zero] using hC

private theorem norm_jumpRate_le {w : E → ℝ × (E → ℝ) → ℝ} {C u : ℝ} (hC : 0 ≤ C)
    (τ : E → ℝ) (hw : ∀ e, ‖w e (u, τ)‖ ≤ C) :
    ‖jumpRate rate w u τ‖ ≤ ‖rate‖ * (Fintype.card E * C) := by
  rw [jumpRate, norm_mul]
  gcongr
  exact (norm_sum_le _ _).trans (by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun e _ =>
      norm_indicator_le_of_bound hC (Ici u) (fun _ _ => hw e) (τ e))

private theorem integrable_jumpRate_prod {w : E → ℝ × (E → ℝ) → ℝ} {C : ℝ}
    (hrate : 0 < rate) {B : Set ℝ} (hB : MeasurableSet B) (hfin : volume B < ∞)
    (hw : ∀ e, Measurable (w e)) (hC : 0 ≤ C)
    (hbound : ∀ e u, u ∈ B → ∀ τ, ‖w e (u, τ)‖ ≤ C) :
    Integrable (fun z : ℝ × (E → ℝ) => jumpRate rate w z.1 z.2)
      ((volume.restrict B).prod (clockLaw rate)) := by
  let _ := isProbabilityMeasure_expMeasure hrate
  let _ : IsFiniteMeasure (volume.restrict B) := ⟨by
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hfin⟩
  apply Integrable.of_bound (measurable_jumpRate hw).aestronglyMeasurable _
  rw [Measure.restrict_prod_eq_prod_univ, ae_restrict_iff' (hB.prod MeasurableSet.univ)]
  filter_upwards [] with z hz
  exact norm_jumpRate_le hC z.2 fun e => hbound e z.1 hz.1 z.2

private theorem integrable_clock_term {w : E → ℝ × (E → ℝ) → ℝ} {C : ℝ}
    (hrate : 0 < rate) {B : Set ℝ} (hB : MeasurableSet B)
    (hw : ∀ e, Measurable (w e)) (hC : 0 ≤ C)
    (hbound : ∀ e u, u ∈ B → ∀ τ, ‖w e (u, τ)‖ ≤ C) (e : E) :
    Integrable (fun τ => B.indicator (fun u => w e (u, τ)) (τ e)) (clockLaw rate) := by
  let _ := isProbabilityMeasure_expMeasure hrate
  apply Integrable.of_bound
    ((((hw e).comp ((measurable_pi_apply e).prodMk measurable_id)).indicator
      ((measurable_pi_apply e) hB)).aestronglyMeasurable) C
  filter_upwards [] with τ
  exact norm_indicator_le_of_bound hC B (fun u hu => hbound e u hu τ) (τ e)

private theorem integral_jumpRate_swap {w : E → ℝ × (E → ℝ) → ℝ} {B : Set ℝ}
    (hrate : 0 < rate) (h : Integrable (fun z : ℝ × (E → ℝ) => jumpRate rate w z.1 z.2)
      ((volume.restrict B).prod (clockLaw rate))) :
    (∫ τ, (∫ u in B, jumpRate rate w u τ) ∂(clockLaw rate)) =
      ∫ u in B, ∫ τ, jumpRate rate w u τ ∂(clockLaw rate) := by
  let _ := isProbabilityMeasure_expMeasure hrate
  rw [← integral_prod_symm _ h, integral_prod _ h]

/-- Integrating the weighted jumps gives the integral of the weighted live rate. -/
theorem integral_jumpSum_eq (hrate : 0 < rate) [DecidableEq E]
    {B : Set ℝ} (hB : MeasurableSet B) (hpos : B ⊆ Ici 0) (hfin : volume B < ∞)
    {w : E → ℝ × (E → ℝ) → ℝ} (hw : ∀ e, Measurable (w e))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ e u, u ∈ B → ∀ τ, ‖w e (u, τ)‖ ≤ C)
    (hleft : ∀ e u, u ∈ B → ∀ τ x, u ≤ x →
      w e (u, update τ e x) = w e (u, update τ e u)) :
    (∫ τ, jumpSum w B τ ∂(clockLaw rate)) =
      ∫ τ, (∫ u in B, jumpRate rate w u τ) ∂(clockLaw rate) := by
  let _ := isProbabilityMeasure_expMeasure hrate
  let _ : IsFiniteMeasure (volume.restrict B) := ⟨by
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hfin⟩
  simp only [jumpSum]
  rw [integral_finsetSum _ (fun e _ => integrable_clock_term hrate hB hw hC hbound e),
    integral_jumpRate_swap hrate (integrable_jumpRate_prod hrate hB hfin hw hC hbound)]
  simp_rw [integral_clock_test hrate _ hB hpos _ (hw _) C hC (hbound _) (hleft _)]
  rw [← Finset.mul_sum]
  have hi (e : E) (u : ℝ) (hu : u ∈ B) :
      Integrable (fun τ => (Ici u).indicator (fun _ => w e (u, τ)) (τ e)) (clockLaw rate) := by
    refine Integrable.of_bound
      (((hw e).comp (measurable_const.prodMk measurable_id)).indicator
        ((measurable_pi_apply e) measurableSet_Ici)).aestronglyMeasurable C ?_
    filter_upwards [] with τ
    exact norm_indicator_le_of_bound hC _ (fun _ _ => hbound e u hu τ) (τ e)
  have he (e : E) : IntegrableOn
      (fun u => ∫ τ, (Ici u).indicator (fun _ => w e (u, τ)) (τ e) ∂(clockLaw rate)) B := by
    have hm : Measurable
        (fun z : ℝ × (E → ℝ) => (Ici z.1).indicator (fun _ => w e z) (z.2 e)) :=
      (hw e).indicator (measurableSet_le measurable_fst
        ((measurable_pi_apply e).comp measurable_snd))
    refine Integrable.of_bound
      (hm.stronglyMeasurable.integral_prod_right' (ν := clockLaw rate)).aestronglyMeasurable C ?_
    rw [ae_restrict_iff' hB]
    filter_upwards [] with u hu
    exact (norm_integral_le_integral_norm _).trans (by
      calc
        _ ≤ ∫ _ : E → ℝ, C ∂(clockLaw rate) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun τ =>
              norm_indicator_le_of_bound hC _ (fun _ _ => hbound e u hu τ) (τ e))
        _ = C := by simp)
  rw [← integral_finsetSum _ (fun e _ => he e), ← integral_const_mul]
  apply setIntegral_congr_fun hB
  intro u hu
  simp only [jumpRate]
  rw [integral_const_mul, integral_finsetSum _ (fun e _ => hi e u hu)]

/-- The integral of the weighted rate from zero to the given time. Empty time windows give zero;
as usual for Bochner integrals, a non-integrable integrand also has integral zero. -/
noncomputable def integratedRate (rate : ℝ) (w : E → ℝ × (E → ℝ) → ℝ)
    (t : ℝ) (τ : E → ℝ) : ℝ :=
  ∫ u in Ioc 0 t, jumpRate rate w u τ

/-- The weighted count with its integrated rate subtracted. Empty time windows give zero, with
the same Bochner zero convention for non-integrable rates as `integratedRate`. -/
noncomputable def centered (rate : ℝ) (w : E → ℝ × (E → ℝ) → ℝ)
    (t : ℝ) (τ : E → ℝ) : ℝ :=
  jumpSum w (Ioc 0 t) τ - integratedRate rate w t τ

/-- The rate is integrable on every bounded interval for uniformly bounded weights. -/
theorem integrableOn_jumpRate {w : E → ℝ × (E → ℝ) → ℝ} {C : ℝ}
    (hw : ∀ e, Measurable (w e)) (hC : 0 ≤ C) (hbound : ∀ e z, ‖w e z‖ ≤ C)
    (τ : E → ℝ) {B : Set ℝ} (hfin : volume B < ∞) :
    IntegrableOn (fun u => jumpRate rate w u τ) B := by
  let _ : IsFiniteMeasure (volume.restrict B) := ⟨by
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hfin⟩
  apply Integrable.of_bound ((measurable_jumpRate hw).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
  filter_upwards [] with u
  exact norm_jumpRate_le hC _ fun e => hbound e (u, τ)

private theorem time_window_finite (s t : ℝ) : volume (Ioc s t) < ∞ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

/-- A centered increment consists of exactly the jumps and rate in its time window. -/
theorem centered_sub {w : E → ℝ × (E → ℝ) → ℝ} {C : ℝ}
    (hw : ∀ e, Measurable (w e)) (hC : 0 ≤ C) (hbound : ∀ e z, ‖w e z‖ ≤ C)
    (τ : E → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    centered rate w t τ - centered rate w s τ =
      jumpSum w (Ioc s t) τ - ∫ u in Ioc s t, jumpRate rate w u τ := by
  have hc : jumpSum w (Ioc 0 t) τ =
      jumpSum w (Ioc 0 s) τ + jumpSum w (Ioc s t) τ := by
    unfold jumpSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Ioc_union_Ioc_eq_Ioc hs hst, indicator_union_of_disjoint
      (Ioc_disjoint_Ioc_of_le le_rfl)]
  have hi : integratedRate rate w t τ =
      integratedRate rate w s τ + ∫ u in Ioc s t, jumpRate rate w u τ := by
    unfold integratedRate
    rw [← Ioc_union_Ioc_eq_Ioc hs hst, setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    · exact integrableOn_jumpRate hw hC hbound _ (time_window_finite _ _)
    · exact integrableOn_jumpRate hw hC hbound _ (time_window_finite _ _)
  unfold centered
  rw [hc, hi]
  ring

/-- All centered increments have zero integral on any earlier event invariant under updating
an unrevealed clock. -/
theorem setIntegral_centered_eq (hrate : 0 < rate) [DecidableEq E]
    {w : E → ℝ × (E → ℝ) → ℝ} (hw : ∀ e, Measurable (w e))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ e z, ‖w e z‖ ≤ C)
    (hleft : ∀ e u τ x, 0 ≤ u → u ≤ x →
      w e (u, update τ e x) = w e (u, update τ e u))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {A : Set (E → ℝ)} (hA : MeasurableSet A)
    (hpre : ∀ e u τ x, s < u → u ≤ x → (update τ e x ∈ A ↔ update τ e u ∈ A))
    (hint : ∀ r ∈ Icc s t, Integrable (centered rate w r) (clockLaw rate)) :
    (∫ τ in A, centered rate w s τ ∂(clockLaw rate)) =
      ∫ τ in A, centered rate w t τ ∂(clockLaw rate) := by
  let _ := isProbabilityMeasure_expMeasure hrate
  let P : Measure (E → ℝ) := clockLaw rate
  let v (e : E) (z : ℝ × (E → ℝ)) := A.indicator (fun τ => w e (z.1, τ)) z.2
  have hv : ∀ e, Measurable (v e) := fun e => (hw e).indicator (measurable_snd hA)
  have he := integral_jumpSum_eq (rate := rate) hrate (B := Ioc s t) measurableSet_Ioc
    (fun _ hu => hs.trans hu.1.le) (time_window_finite s t) hv C hC
    (fun e u _ τ => by
      by_cases h : τ ∈ A
      · simpa only [v, indicator_of_mem h] using hbound e (u, τ)
      · simpa only [v, indicator_of_notMem h, norm_zero] using hC)
    (fun e u hu τ x hx => by
      by_cases h : update τ e u ∈ A
      · simp only [v, indicator_of_mem h, indicator_of_mem ((hpre e u τ x hu.1 hx).mpr h)]
        exact hleft e u τ x (hs.trans hu.1.le) hx
      · simp only [v, indicator_of_notMem h,
          indicator_of_notMem (fun hm => h ((hpre e u τ x hu.1 hx).mp hm))])
  have hj (τ : E → ℝ) : jumpSum v (Ioc s t) τ =
      A.indicator (fun ρ => jumpSum w (Ioc s t) ρ) τ := by
    by_cases h : τ ∈ A
    · simp [v, jumpSum, h]
    · simp [v, jumpSum, h, indicator_apply]
  have hr (τ : E → ℝ) : (∫ u in Ioc s t, jumpRate rate v u τ) =
      A.indicator (fun ρ => ∫ u in Ioc s t, jumpRate rate w u ρ) τ := by
    by_cases h : τ ∈ A
    · simp [v, jumpRate, h]
    · simp [v, jumpRate, h, indicator_apply]
  simp_rw [hj, hr, integral_indicator hA] at he
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← integral_sub (hint t ⟨hst, le_rfl⟩).integrableOn
    (hint s ⟨le_rfl, hst⟩).integrableOn]
  simp_rw [centered_sub hw hC hbound _ hs hst]
  have hi : IntegrableOn (fun τ => ∫ u in Ioc s t, jumpRate rate w u τ) A P :=
    (integrable_jumpRate_prod hrate measurableSet_Ioc (time_window_finite s t)
      hw hC (fun e u _ τ => hbound e (u, τ))).integral_prod_right.integrableOn
  have hj' : IntegrableOn (jumpSum w (Ioc s t)) A P :=
    (integrable_finsetSum _ (fun e _ =>
      integrable_clock_term hrate measurableSet_Ioc hw hC
        (fun e u _ τ => hbound e (u, τ)) e)).integrableOn
  rw [integral_sub hj' hi, he, sub_self]

/-- The weighted count strictly before the time, minus the integrated rate. Empty time windows
give zero, with the same Bochner zero convention for non-integrable rates as `integratedRate`. -/
noncomputable def centeredBefore (rate : ℝ) (w : E → ℝ × (E → ℝ) → ℝ)
    (u : ℝ) (τ : E → ℝ) : ℝ :=
  jumpSum w (Ioo 0 u) τ - integratedRate rate w u τ

private theorem integral_cut_triangle {g : ℝ → ℝ}
    {t : ℝ} (hi : IntegrableOn g (Ioc 0 t)) :
    2 * (∫ u in Ioc (0 : ℝ) t, (∫ v in Ioc (0 : ℝ) u, g v) * g u) =
      (∫ u in Ioc (0 : ℝ) t, g u) ^ 2 := by
  let B := Ioc (0 : ℝ) t
  let μ : Measure ℝ := volume.restrict B
  let k (z : ℝ × ℝ) := g z.1 * g z.2
  let S : Set (ℝ × ℝ) := {z | z.2 ≤ z.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hiK : Integrable k (μ.prod μ) := hi.mul_prod hi
  have hiS := hiK.indicator hS
  have hiSwap : Integrable (fun z : ℝ × ℝ => S.indicator k z.swap) (μ.prod μ) :=
    hiS.swap
  have hs : (∫ z, S.indicator k z.swap ∂(μ.prod μ)) =
      ∫ z, S.indicator k z ∂(μ.prod μ) :=
    integral_prod_swap (S.indicator k)
  have he : (fun z : ℝ × ℝ => S.indicator k z + S.indicator k z.swap) =ᵐ[μ.prod μ] k := by
    have hz : ∀ᵐ z : ℝ × ℝ ∂(μ.prod μ), z.1 ≠ z.2 := by
      rw [ae_iff]
      simp only [not_not]
      rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      simp
    filter_upwards [hz] with z hz
    rcases lt_or_gt_of_ne hz with h | h <;> simp [S, k, h.le, not_le_of_gt h, mul_comm]
  have htri : (∫ z, S.indicator k z ∂(μ.prod μ)) =
      ∫ u in B, (∫ v in Ioc (0 : ℝ) u, g v) * g u := by
    rw [integral_prod _ hiS]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have heq : (fun v => S.indicator k (u, v)) =
        (Iic u).indicator (fun v => g u * g v) := by
      funext v
      rfl
    change (∫ v, S.indicator k (u, v) ∂μ) = _
    rw [heq]
    change (∫ v in B, (Iic u).indicator (fun v => g u * g v) v) = _
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hu.2,
      integral_const_mul, mul_comm]
  calc
    _ = (∫ z, S.indicator k z ∂(μ.prod μ)) +
        (∫ z, S.indicator k z.swap ∂(μ.prod μ)) := by rw [hs, htri]; ring
    _ = ∫ z, k z ∂(μ.prod μ) := by rw [← integral_add hiS hiSwap]; exact integral_congr_ae he
    _ = _ := by rw [integral_prod_mul]; ring

private theorem square_jumpSum (τ : E → ℝ) (hτ : Injective τ)
    (w : E → ℝ × (E → ℝ) → ℝ) (t : ℝ) :
    (jumpSum w (Ioc 0 t) τ) ^ 2 =
      ∑ e, (Ioc (0 : ℝ) t).indicator
        (fun u => w e (u, τ) * (2 * jumpSum w (Ioo 0 u) τ + w e (u, τ))) (τ e) := by
  classical
  let c (e : E) := (Ioc (0 : ℝ) t).indicator (fun u => w e (u, τ)) (τ e)
  let L (e f : E) := if τ f < τ e then c e * c f else 0
  have hpair (e f : E) : c e * c f =
      L e f + L f e + (if f = e then c e ^ 2 else 0) := by
    rcases eq_or_ne f e with rfl | h
    · simp [L, pow_two]
    · rcases lt_or_gt_of_ne (fun he => h (hτ he)) with hlt | hgt
      · simp [L, hlt, not_lt_of_gt hlt, h]
      · simp [L, hgt, not_lt_of_gt hgt, h, mul_comm]
  change (∑ e, c e) ^ 2 = _
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum, hpair, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun e f => L f e)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : τ e ∈ Ioc (0 : ℝ) t
  · rw [indicator_of_mem he]
    have hsum : (∑ f, L e f) = c e * jumpSum w (Ioo 0 (τ e)) τ := by
      rw [jumpSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : τ f ∈ Ioo (0 : ℝ) (τ e)
      · have ht : τ f ∈ Ioc (0 : ℝ) t := ⟨hf.1, hf.2.le.trans he.2⟩
        simp [L, c, indicator_of_mem hf, indicator_of_mem ht, hf.2]
      · by_cases hf' : 0 < τ f
        · have hn : ¬ τ f < τ e := fun h => hf ⟨hf', h⟩
          simp [L, hf, hn]
        · have hn : τ f ∉ Ioc (0 : ℝ) t := fun h => hf' h.1
          simp [L, c, hf, hn]
    rw [hsum, show c e = w e (τ e, τ) from indicator_of_mem he _]
    ring
  · simp [L, c, he]

private theorem integral_jumpSum_mul (τ : E → ℝ)
    (w : E → ℝ × (E → ℝ) → ℝ) (t : ℝ) (g : ℝ → ℝ)
    (hi : ∀ a b, IntegrableOn g (Ioc a b)) :
    (∫ u in Ioc (0 : ℝ) t, jumpSum w (Ioo 0 u) τ * g u) =
      ∑ e, (Ioc (0 : ℝ) t).indicator
        (fun u => w e (u, τ) *
          ((∫ v in Ioc (0 : ℝ) t, g v) - ∫ v in Ioc (0 : ℝ) u, g v)) (τ e) := by
  let B := Ioc (0 : ℝ) t
  let c (e : E) := B.indicator (fun u => w e (u, τ)) (τ e)
  have he (u : ℝ) (hu : u ∈ B) :
      jumpSum w (Ioo 0 u) τ * g u = ∑ e, c e * (Ioi (τ e)).indicator g u := by
    unfold jumpSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : τ e ∈ Ioo (0 : ℝ) u
    · have hB : τ e ∈ B := ⟨h.1, h.2.le.trans hu.2⟩
      have h' : u ∈ Ioi (τ e) := h.2
      simp only [c, indicator_of_mem h, indicator_of_mem hB, indicator_of_mem h']
    · by_cases hB : τ e ∈ B
      · have hh : u ∉ Ioi (τ e) := fun hu' => h ⟨hB.1, hu'⟩
        simp [h, hh]
      · simp [h, c, hB]
  rw [setIntegral_congr_fun measurableSet_Ioc he, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e _
    by_cases h : τ e ∈ B
    · rw [indicator_of_mem h, integral_const_mul, setIntegral_indicator measurableSet_Ioi,
        Ioc_inter_Ioi, sup_eq_right.mpr h.1.le, show c e = w e (τ e, τ)
          from indicator_of_mem h _]
      congr 1
      rw [eq_sub_iff_add_eq, add_comm, ← setIntegral_union
        (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi 0 (τ e)) (hi (τ e) t),
        Ioc_union_Ioc_eq_Ioc h.1.le h.2]
    · have h' : τ e ∉ Ioc (0 : ℝ) t := h
      simp only [c, indicator_of_notMem h, indicator_of_notMem h', integral_zero, zero_mul]
  · intro e _
    exact ((hi 0 t).indicator measurableSet_Ioi).const_mul _

/-- At each jump the square increment is the product of the jump with twice the left value
plus the squared jump. Between jumps the square changes at rate minus twice the left value
times the compensator rate. -/
theorem centered_sq_pathwise (τ : E → ℝ) (hτ : Injective τ)
    (w : E → ℝ × (E → ℝ) → ℝ) (rate t : ℝ)
    (hi : ∀ a b, IntegrableOn (fun u => jumpRate rate w u τ) (Ioc a b))
    (hiJ : IntegrableOn (fun u => jumpSum w (Ioo 0 u) τ * jumpRate rate w u τ) (Ioc 0 t))
    (hiA : IntegrableOn
      (fun u => integratedRate rate w u τ * jumpRate rate w u τ) (Ioc 0 t)) :
    (centered rate w t τ) ^ 2 =
      jumpSum (fun e z => w e z * (2 * centeredBefore rate w z.1 z.2 + w e z)) (Ioc 0 t) τ -
        2 * ∫ u in Ioc (0 : ℝ) t, centeredBefore rate w u τ * jumpRate rate w u τ := by
  classical
  have hJ := square_jumpSum τ hτ w t
  have hX := integral_jumpSum_mul τ w t _ hi
  have hA := integral_cut_triangle (hi 0 t)
  let B := Ioc (0 : ℝ) t
  let g (u : ℝ) := jumpRate rate w u τ
  let A (u : ℝ) := integratedRate rate w u τ
  let J (u : ℝ) := jumpSum w (Ioo 0 u) τ
  let N := jumpSum w B τ
  have he : (∫ u in B, centeredBefore rate w u τ * g u) =
      (∫ u in B, J u * g u) - ∫ u in B, A u * g u := by
    change (∫ u in B, (J u - A u) * g u) = _
    simp only [sub_mul]
    exact integral_sub hiJ hiA
  have hn : jumpSum (fun e z => w e z * (2 * centeredBefore rate w z.1 z.2 + w e z)) B τ =
      N ^ 2 - 2 * (N * A t - ∫ u in B, J u * g u) := by
    rw [hJ, hX, show N * A t = ∑ e,
        B.indicator (fun u => w e (u, τ)) (τ e) * A t from Finset.sum_mul ..,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    unfold jumpSum
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : τ e ∈ B
    · change τ e ∈ Ioc (0 : ℝ) t at h
      simp only [B, indicator_of_mem h, centeredBefore, A, integratedRate, jumpSum]
      ring
    · change τ e ∉ Ioc (0 : ℝ) t at h
      simp only [B, indicator_of_notMem h, zero_mul, mul_zero, sub_zero]
  have hA' : 2 * (∫ u in B, A u * g u) = (A t) ^ 2 := hA
  change (N - A t) ^ 2 = _
  rw [hn, he]
  linarith only [hA', show (N - A t) ^ 2 = N ^ 2 - 2 * (N * A t) + A t ^ 2 by ring]

private theorem measurable_jumpBefore {w : E → ℝ × (E → ℝ) → ℝ}
    (hw : ∀ e, Measurable (w e)) :
    Measurable fun z : ℝ × (E → ℝ) => jumpSum w (Ioo 0 z.1) z.2 := by
  apply Finset.measurable_sum
  intro e _
  have hev : Measurable (fun z : ℝ × (E → ℝ) => z.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  exact ((hw e).comp (hev.prodMk measurable_snd)).indicator
    ((measurableSet_lt measurable_const hev).inter (measurableSet_lt hev measurable_fst))

private theorem measurable_integratedRate {w : E → ℝ × (E → ℝ) → ℝ}
    (hw : ∀ e, Measurable (w e)) (rate : ℝ) :
    Measurable fun z : ℝ × (E → ℝ) => integratedRate rate w z.1 z.2 := by
  let S : Set (ℝ × (ℝ × (E → ℝ))) := {z | 0 < z.1 ∧ z.1 ≤ z.2.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
  have hm : Measurable fun z : ℝ × (ℝ × (E → ℝ)) => jumpRate rate w z.1 z.2.2 :=
    (measurable_jumpRate (rate := rate) hw).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have he (z : ℝ × (E → ℝ)) :
      integratedRate rate w z.1 z.2 =
        ∫ u, S.indicator (fun p => jumpRate rate w p.1 p.2.2) (u, z) := by
    exact (integral_indicator (s := Ioc (0 : ℝ) z.1) measurableSet_Ioc).symm
  simp_rw [he]
  exact ((hm.indicator hS).stronglyMeasurable.integral_prod_left' (μ := volume)).measurable

private theorem centeredBefore_update [DecidableEq E] {w : E → ℝ × (E → ℝ) → ℝ}
    (hleft : ∀ f e u τ x y, 0 ≤ u → u ≤ x → u ≤ y →
      w f (u, update τ e x) = w f (u, update τ e y))
    (rate : ℝ) (e : E) (u : ℝ) (τ : E → ℝ) {x y : ℝ}
    (hx : u ≤ x) (hy : u ≤ y) :
    centeredBefore rate w u (update τ e x) = centeredBefore rate w u (update τ e y) := by
  have hj : jumpSum w (Ioo 0 u) (update τ e x) = jumpSum w (Ioo 0 u) (update τ e y) := by
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : f = e
    · subst f
      simp only [update_self]
      rw [indicator_of_notMem (fun hm => not_lt_of_ge hx hm.2),
        indicator_of_notMem (fun hm => not_lt_of_ge hy hm.2)]
    · simp only [update_of_ne h]
      by_cases hf : τ f ∈ Ioo (0 : ℝ) u
      · rw [indicator_of_mem hf, indicator_of_mem hf]
        exact hleft f e (τ f) τ x y hf.1.le (hf.2.le.trans hx) (hf.2.le.trans hy)
      · rw [indicator_of_notMem hf, indicator_of_notMem hf]
  have hi : integratedRate rate w u (update τ e x) =
      integratedRate rate w u (update τ e y) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    change jumpRate rate w v (update τ e x) = jumpRate rate w v (update τ e y)
    unfold jumpRate
    apply congrArg (rate * ·)
    apply Finset.sum_congr rfl
    intro f _
    have hw := hleft f e v τ x y hv.1.le (hv.2.trans hx) (hv.2.trans hy)
    by_cases h : f = e
    · subst f
      have hxm : x ∈ Ici v := hv.2.trans hx
      have hym : y ∈ Ici v := hv.2.trans hy
      rw [update_self, update_self, indicator_of_mem hxm, indicator_of_mem hym, hw]
    · simp only [update_of_ne h, hw]
  unfold centeredBefore
  rw [hj, hi]

private theorem norm_jumpBefore {w : E → ℝ × (E → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ e z, ‖w e z‖ ≤ C) (u : ℝ) (τ : E → ℝ) :
    ‖jumpSum w (Ioo 0 u) τ‖ ≤ Fintype.card E * C := by
  unfold jumpSum
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun e _ =>
    norm_indicator_le_of_bound hC (Ioo 0 u) (fun v _ => hbound e (v, τ)) (τ e)

private theorem norm_integratedRate {w : E → ℝ × (E → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ e z, ‖w e z‖ ≤ C) (rate : ℝ) {u t : ℝ}
    (hu : 0 ≤ u) (hut : u ≤ t) (τ : E → ℝ) :
    ‖integratedRate rate w u τ‖ ≤ ‖rate‖ * (Fintype.card E * C) * t := by
  calc
    _ ≤ ‖rate‖ * (Fintype.card E * C) * volume.real (Ioc (0 : ℝ) u) :=
      norm_setIntegral_le_of_norm_le_const (time_window_finite _ _)
        (fun v _ => norm_jumpRate_le hC τ (fun e => hbound e (v, τ)))
    _ ≤ _ := by
      rw [Real.volume_real_Ioc_of_le hu, sub_zero]
      exact mul_le_mul_of_nonneg_left hut (by positivity)

/-- For zero-one weights depending only on the past, the mean square equals the expected
integrated rate. The absence of simultaneous jumps is used in the pathwise square identity. -/
theorem integral_centered_sq_eq [DecidableEq E] {rate : ℝ} (hrate : 0 < rate)
    {w : E → ℝ × (E → ℝ) → ℝ} (hw : ∀ e, Measurable (w e))
    (hbits : ∀ e z, w e z = 0 ∨ w e z = 1)
    (hleft : ∀ f e u τ x y, 0 ≤ u → u ≤ x → u ≤ y →
      w f (u, update τ e x) = w f (u, update τ e y))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ, (centered rate w t τ) ^ 2 ∂(clockLaw rate)) =
      ∫ τ, integratedRate rate w t τ ∂(clockLaw rate) := by
  let _ := isProbabilityMeasure_expMeasure hrate
  let P : Measure (E → ℝ) := clockLaw rate
  let B := Ioc (0 : ℝ) t
  let D := fun z : ℝ × (E → ℝ) => centeredBefore rate w z.1 z.2
  let v (e : E) (z : ℝ × (E → ℝ)) := w e z * (2 * D z + 1)
  have hbound : ∀ e z, ‖w e z‖ ≤ 1 := fun e z => by rcases hbits e z with h | h <;> simp [h]
  let J : ℝ := Fintype.card E * 1
  let R : ℝ := ‖rate‖ * J
  let C := 2 * (J + R * t) + 1
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmJ := measurable_jumpBefore hw
  have hmA := measurable_integratedRate hw rate
  have hv : ∀ e, Measurable (v e) := fun e =>
    (hw e).mul (((hmJ.sub hmA).const_mul 2).add_const 1)
  have boundJ (u : ℝ) (τ : E → ℝ) : ‖jumpSum w (Ioo 0 u) τ‖ ≤ J :=
    norm_jumpBefore zero_le_one hbound u τ
  have boundA (u : ℝ) (hu : u ∈ B) (τ : E → ℝ) : ‖integratedRate rate w u τ‖ ≤ R * t :=
    norm_integratedRate zero_le_one hbound rate hu.1.le hu.2 τ
  have boundV (e : E) (u : ℝ) (hu : u ∈ B) (τ : E → ℝ) : ‖v e (u, τ)‖ ≤ C := by
    change ‖w e (u, τ) * (2 * D (u, τ) + 1)‖ ≤ C
    rw [norm_mul]
    refine mul_le_mul (hbound e (u, τ)) ?_ (norm_nonneg _) zero_le_one |>.trans (by rw [one_mul])
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)), norm_one]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (boundJ u τ) (boundA u hu τ))) zero_le_two) le_rfl
  have hbalance := integral_jumpSum_eq hrate (B := B) measurableSet_Ioc
    (fun _ hu => hu.1.le) (time_window_finite _ _) hv C hC boundV (fun e u hu τ x hx => by
      dsimp only [v, D]
      rw [hleft e e u τ x u hu.1.le hx le_rfl,
        centeredBefore_update hleft rate e u τ hx le_rfl])
  have he (u : ℝ) (τ : E → ℝ) :
      jumpRate rate v u τ = (2 * D (u, τ) + 1) * jumpRate rate w u τ := by
    unfold jumpRate
    rw [mul_left_comm (2 * D (u, τ) + 1)]
    apply congrArg (rate * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : τ e ∈ Ici u
    · simp only [indicator_of_mem h, v]
      exact mul_comm _ _
    · simp only [indicator_of_notMem h, mul_zero]
  let L (τ : E → ℝ) := jumpSum v B τ
  let Q (τ : E → ℝ) := ∫ u in B, jumpRate rate v u τ
  let X (τ : E → ℝ) := ∫ u in B, D (u, τ) * jumpRate rate w u τ
  let A (τ : E → ℝ) := integratedRate rate w t τ
  have hiB {g : ℝ → ℝ} (hm : Measurable g) {bound : ℝ} (hb : ∀ u ∈ B, ‖g u‖ ≤ bound) :
      IntegrableOn g B := by
    let _ : IsFiniteMeasure (volume.restrict B) := ⟨by
      simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        using time_window_finite 0 t⟩
    exact Integrable.of_bound hm.aestronglyMeasurable bound
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hb))
  have integrableJ (τ : E → ℝ) :
      IntegrableOn (fun u => jumpSum w (Ioo 0 u) τ * jumpRate rate w u τ) B := by
    apply hiB (((hmJ.mul (measurable_jumpRate hw)).comp
      (measurable_id.prodMk measurable_const)))
    intro u _
    change ‖jumpSum w (Ioo 0 u) τ * jumpRate rate w u τ‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (boundJ u τ) (norm_jumpRate_le zero_le_one τ (fun e => hbound e (u, τ)))
      (norm_nonneg _) hJ
  have integrableA (τ : E → ℝ) :
      IntegrableOn (fun u => integratedRate rate w u τ * jumpRate rate w u τ) B := by
    apply hiB ((hmA.mul (measurable_jumpRate hw)).comp
      (measurable_id.prodMk measurable_const))
    intro u hu
    change ‖integratedRate rate w u τ * jumpRate rate w u τ‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (boundA u hu τ) (norm_jumpRate_le zero_le_one τ (fun e => hbound e (u, τ)))
      (norm_nonneg _) (mul_nonneg hR ht)
  have hiX (τ : E → ℝ) : IntegrableOn (fun u => D (u, τ) * jumpRate rate w u τ) B := by
    convert (integrableJ τ).sub (integrableA τ) using 1
    funext u
    exact sub_mul ..
  have hQ (τ : E → ℝ) : Q τ = 2 * X τ + A τ := by
    simp only [Q, X, A, integratedRate, he, add_mul, mul_assoc, one_mul]
    rw [integral_add ((hiX τ).const_mul _) (integrableOn_jumpRate hw zero_le_one hbound _
      (time_window_finite _ _)), integral_const_mul]
  have hsquare : (fun τ => (centered rate w t τ) ^ 2) =ᵐ[P]
      fun τ => A τ + (L τ - Q τ) := by
    filter_upwards [ae_clock_injective (E := E) hrate] with τ hτ
    rw [centered_sq_pathwise τ hτ w rate t
      (fun a b => integrableOn_jumpRate hw zero_le_one hbound τ (time_window_finite a b))
      (integrableJ τ) (integrableA τ), hQ]
    have hL : jumpSum (fun e z => w e z * (2 * centeredBefore rate w z.1 z.2 + w e z)) B τ =
        L τ := by
      unfold L jumpSum
      apply Finset.sum_congr rfl
      intro e _
      congr 1
      funext u
      rcases hbits e (u, τ) with h | h <;> simp [v, D, h]
    rw [hL]
    change L τ - 2 * X τ = A τ + (L τ - (2 * X τ + A τ))
    ring
  have iL : Integrable L P :=
    integrable_finsetSum _ (fun e _ =>
      integrable_clock_term hrate measurableSet_Ioc hv hC boundV e)
  have iQ : Integrable Q P :=
    (integrable_jumpRate_prod hrate measurableSet_Ioc (time_window_finite _ _)
      hv hC boundV).integral_prod_right
  have iA : Integrable A P :=
    (integrable_jumpRate_prod hrate measurableSet_Ioc (time_window_finite _ _)
      hw zero_le_one (fun e u _ τ => hbound e (u, τ))).integral_prod_right
  rw [integral_congr_ae hsquare]
  change (∫ τ, A τ + (L - Q) τ ∂P) = _
  rw [integral_add iA (iL.sub iQ)]
  simp only [Pi.sub_apply]
  rw [integral_sub iL iQ]
  change _ + ((∫ τ, jumpSum v B τ ∂P) - ∫ τ, (∫ u in B, jumpRate rate v u τ) ∂P) = _
  rw [hbalance, sub_self, add_zero]

end BGW.Fragmentation.CayleyCutCompensatorAuxProcess
