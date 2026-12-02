/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.Trunk
public import BGW.Looptrees.GaussianHeight
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import all BGW.Looptrees.GaussianIdentificationAuxMoments

/-!
# Truncated concentration for finite trunk products

This private module proves the deterministic-in-`n` Chebyshev estimate used for the Gaussian
trunk defect. Truncation is by offspring degree, so the centered degree sums remain available.
-/

@[expose] public section

noncomputable section

open BGW BGW.PlaneTree BGW.StableTrees BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Classical ENNReal NNReal

namespace BGW.Looptrees.GaussianIdentification

open BGW.Spine

/-- Degree truncation of a function on spine steps. -/
private def degreeTruncate (f : SpineStep → ℝ) (A : ℝ) (st : SpineStep) : ℝ :=
  if (st.1.1 : ℝ) ≤ A then f st else 0

/-- A degree-truncated sum has the usual union-plus-Chebyshev large-deviation bound. -/
private theorem trunk_pi_deviation_le (ν : PMF SpineStep) (f : SpineStep → ℝ)
    {A C a : ℝ} (ha : 0 < a)
    (hbound : ∀ st, ‖degreeTruncate f A st‖ ≤ C) (h : ℕ)
    (hdrift : (h : ℝ) * |∫ st, degreeTruncate f A st ∂ν.toMeasure| ≤ a / 2) :
    (Measure.pi (fun _ : Fin h => ν.toMeasure)).real
        {x | a < |∑ i : Fin h, f (x i)|} ≤
      (h : ℝ) * ν.toMeasure.real {st | A < (st.1.1 : ℝ)} +
        4 * (h : ℝ) * (∫ st, (degreeTruncate f A st) ^ 2 ∂ν.toMeasure) / a ^ 2 := by
  let P : Measure (Fin h → SpineStep) := Measure.pi (fun _ : Fin h => ν.toMeasure)
  let T : SpineStep → ℝ := degreeTruncate f A
  let S : (Fin h → SpineStep) → ℝ := fun x => ∑ i : Fin h, T (x i)
  let m : ℝ := ∫ st, T st ∂ν.toMeasure
  let E : Set SpineStep := {st | A < (st.1.1 : ℝ)}
  have hT : MemLp T 2 ν.toMeasure :=
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (ae_of_all _ fun st => hbound st)
  have hcoord (i : Fin h) : MemLp (fun x : Fin h → SpineStep => T (x i)) 2 P :=
    hT.comp_measurePreserving (measurePreserving_eval _ i)
  have hS : MemLp S 2 P := memLp_finsetSum _ (fun i _ => hcoord i)
  have hmean : (∫ x, S x ∂P) = (h : ℝ) * m := by
    dsimp [S]
    rw [integral_finsetSum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    have hi (i : Fin h) : (∫ x : Fin h → SpineStep, T (x i) ∂P) = m := by
      calc
        _ = ∫ st, T st ∂(P.map (fun x : Fin h → SpineStep => x i)) := by
          rw [integral_map (measurable_of_countable _).aemeasurable
            (measurable_of_countable _).aestronglyMeasurable]
        _ = _ := by rw [(measurePreserving_eval (fun _ : Fin h => ν.toMeasure) i).map_eq]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar : variance S P ≤ (h : ℝ) * ∫ st, (T st) ^ 2 ∂ν.toMeasure := by
    have hSeq : S = ∑ i : Fin h, fun x : Fin h → SpineStep => T (x i) := by
      funext x
      simp [S, Finset.sum_apply]
    rw [hSeq, variance_sum_pi (X := fun _ : Fin h => T) (fun _ => hT)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (variance_le_expectation_sq hT.aestronglyMeasurable) (Nat.cast_nonneg _)
  let U : Set (Fin h → SpineStep) := {x | ∃ i, x i ∈ E}
  let V : Set (Fin h → SpineStep) := {x | a / 2 ≤ |S x - ∫ y, S y ∂P|}
  have hsub : {x | a < |∑ i : Fin h, f (x i)|} ⊆ U ∪ V := by
    intro x hx
    by_cases hu : x ∈ U
    · exact Or.inl hu
    · apply Or.inr
      have htrunc : (∑ i : Fin h, f (x i)) = S x := by
        apply Finset.sum_congr rfl
        intro i hi
        have hdeg : ((x i).1.1 : ℝ) ≤ A := by
          apply not_lt.mp
          intro hbig
          exact hu ⟨i, hbig⟩
        simp [T, degreeTruncate, hdeg]
      change a < |∑ i : Fin h, f (x i)| at hx
      change a / 2 ≤ |S x - ∫ y, S y ∂P|
      rw [htrunc] at hx
      rw [hmean]
      have htri : |S x| ≤ |S x - (h : ℝ) * m| + |(h : ℝ) * m| := by
        simpa [sub_add_cancel] using abs_add_le (S x - (h : ℝ) * m) ((h : ℝ) * m)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)] at htri
      change (h : ℝ) * |m| ≤ a / 2 at hdrift
      dsimp [m] at hdrift ⊢
      linarith
  have hU : P.real U ≤ (h : ℝ) * ν.toMeasure.real E := by
    have hUi : U = ⋃ i : Fin h, (fun x : Fin h → SpineStep => x i) ⁻¹' E := by
      ext x
      simp [U]
    rw [hUi]
    calc
      _ ≤ ∑ i : Fin h, P.real ((fun x : Fin h → SpineStep => x i) ⁻¹' E) :=
        measureReal_iUnion_fintype_le _
      _ = (h : ℝ) * ν.toMeasure.real E := by
        have hi (i : Fin h) : P.real ((fun x : Fin h → SpineStep => x i) ⁻¹' E) =
            ν.toMeasure.real E := by
          rw [← (measurePreserving_eval (fun _ : Fin h => ν.toMeasure) i).map_eq]
          exact (map_measureReal_apply (measurable_of_countable _)
            MeasurableSet.of_discrete).symm
        simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hV : P.real V ≤ 4 * (h : ℝ) * (∫ st, (T st) ^ 2 ∂ν.toMeasure) / a ^ 2 := by
    have hcheb := meas_ge_le_variance_div_sq hS (c := a / 2) (half_pos ha)
    change P V ≤ ENNReal.ofReal (variance S P / (a / 2) ^ 2) at hcheb
    have hchebR : P.real V ≤ variance S P / (a / 2) ^ 2 := by
      rw [measureReal_def]
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      simpa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] using hh
    apply hchebR.trans
    have hsecond : 0 ≤ ∫ st, (T st) ^ 2 ∂ν.toMeasure := integral_nonneg fun _ => sq_nonneg _
    calc
      variance S P / (a / 2) ^ 2 ≤
          ((h : ℝ) * ∫ st, (T st) ^ 2 ∂ν.toMeasure) / (a / 2) ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = _ := by field_simp; ring
  exact (measureReal_mono hsub).trans ((measureReal_union_le U V).trans
    (add_le_add hU hV))

/-- The real mass of a set under a probability mass function as an indicator series. -/
private theorem pmf_real_set_eq_tsum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (ν : PMF α) (S : Set α) :
    ν.toMeasure.real S = ∑' x, S.indicator (fun x => (ν x).toReal) x := by
  calc
    _ = ∑' x : S, ν.toMeasure.real {x.1} • (1 : ℝ) := by
      rw [← setIntegral_countable (fun _ : α => (1 : ℝ)) S.to_countable
        (integrable_const (1 : ℝ)).integrableOn]
      simp
    _ = ∑' x : S, (ν x.1).toReal := by
      apply tsum_congr
      intro x
      simp [measureReal_def, PMF.toMeasure_apply_singleton]
    _ = _ := @tsum_subtype ℝ α _ _ S (fun x => (ν x).toReal)

/-- The first offspring moment above a real degree cutoff. -/
private noncomputable def tailFirst (μ : PMF ℕ) (A : ℝ) : ℝ :=
  ∑' k : ℕ, {k : ℕ | A < (k : ℝ)}.indicator
    (fun k : ℕ => (k : ℝ) * (μ k).toReal) k

/-- The third offspring moment below a real degree cutoff. -/
private noncomputable def truncThird (μ : PMF ℕ) (A : ℝ) : ℝ :=
  ∑' k : ℕ, {k : ℕ | (k : ℝ) ≤ A}.indicator
    (fun k : ℕ => (k : ℝ) ^ 3 * (μ k).toReal) k

private theorem weighted_degree_abs_le {μ : PMF ℕ} {D : ℕ → ℝ} {C : ℝ}
    (hDb : ∀ k, |D k| ≤ C * (k : ℝ)) (k : ℕ) :
    ‖(μ k).toReal * D k‖ ≤ C * ((k : ℝ) * (μ k).toReal) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    (μ k).toReal * |D k| ≤ (μ k).toReal * (C * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (hDb k) ENNReal.toReal_nonneg
    _ = _ := by ring

private theorem summable_pmf_real (μ : PMF ℕ) : Summable (fun k => (μ k).toReal) := by
  apply ENNReal.summable_toReal
  rw [PMF.tsum_coe]
  exact ENNReal.one_ne_top

private theorem summable_tailFirst {μ : PMF ℕ}
    (hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal)) (A : ℝ) :
    Summable ({k : ℕ | A < (k : ℝ)}.indicator
      (fun k : ℕ => (k : ℝ) * (μ k).toReal)) := hmean.indicator {k : ℕ | A < (k : ℝ)}

private theorem summable_truncThird {μ : PMF ℕ}
    (hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal)) (A : ℝ) :
    Summable ({k : ℕ | (k : ℝ) ≤ A}.indicator
      (fun k : ℕ => (k : ℝ) ^ 3 * (μ k).toReal)) := by
  apply Summable.of_nonneg_of_le (fun k => by
    by_cases hk : (k : ℝ) ≤ A
    · rw [Set.indicator_of_mem (s := {k : ℕ | (k : ℝ) ≤ A}) hk]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem (s := {k : ℕ | (k : ℝ) ≤ A}) hk]) (fun k => ?_)
    (hmean.mul_left (A ^ 2))
  by_cases hk : (k : ℝ) ≤ A
  · rw [Set.indicator_of_mem (s := {k : ℕ | (k : ℝ) ≤ A}) hk]
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hs : (k : ℝ) ^ 3 ≤ A ^ 2 * (k : ℝ) := by
      by_cases hkzero : k = 0
      · simp [hkzero]
      · have hkpos : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hkzero)
        nlinarith [sq_nonneg (A - (k : ℝ)), sq_nonneg (k : ℝ)]
    calc
      (k : ℝ) ^ 3 * (μ k).toReal ≤ (A ^ 2 * (k : ℝ)) * (μ k).toReal :=
        mul_le_mul_of_nonneg_right hs ENNReal.toReal_nonneg
      _ = A ^ 2 * ((k : ℝ) * (μ k).toReal) := by ring
  · rw [Set.indicator_of_notMem (s := {k : ℕ | (k : ℝ) ≤ A}) hk]
    exact mul_nonneg (sq_nonneg A) (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)

/-- The degree tail of the spine-step law is the offspring first-moment tail. -/
private theorem spine_tail_eq {μ : PMF ℕ} {ν : PMF SpineStep}
    (hν : ∀ st, (ν st).toReal = (μ st.1.1).toReal) (A : ℝ) :
    ν.toMeasure.real {st | A < (st.1.1 : ℝ)} = tailFirst μ A := by
  let S : Set SpineStep := {st | A < (st.1.1 : ℝ)}
  let g : SpineStep → ℝ := S.indicator (fun st => (ν st).toReal)
  have hsum : Summable g := by
    apply Summable.of_nonneg_of_le (fun st => by
      dsimp [g]
      exact Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _)
      (fun st => ?_) (ENNReal.summable_toReal (f := fun st : SpineStep => ν st) (by
        rw [PMF.tsum_coe]
        exact ENNReal.one_ne_top))
    by_cases hst : st ∈ S <;> simp [g, Set.indicator_of_mem, hst]
  change ν.toMeasure.real S = tailFirst μ A
  rw [pmf_real_set_eq_tsum]
  change (∑' st, g st) = tailFirst μ A
  calc
    _ = ∑' x : Σ k : ℕ, Fin k, g (stepEquiv.symm x) := (stepEquiv.symm.tsum_eq g).symm
    _ = ∑' k : ℕ, ∑' j : Fin k, g (stepEquiv.symm ⟨k, j⟩) := by
      have hgs : Summable (g ∘ stepEquiv.symm) := stepEquiv.symm.summable_iff.mpr hsum
      simpa only [Function.comp_def] using hgs.tsum_sigma
    _ = tailFirst μ A := by
      unfold tailFirst
      apply tsum_congr
      intro k
      have hchild (j : Fin k) :
          stepEquiv.symm ⟨k, j⟩ = (⟨(k, j.1 + 1), by omega⟩ : SpineStep) := rfl
      by_cases hk : A < (k : ℝ)
      · simp [tsum_fintype, g, S, Set.indicator, hchild, hν, hk]
      · simp [g, S, Set.indicator, hchild, hk]

/-- Exact truncated mean, written as the negative residual degree sum. -/
private theorem integral_degreeTruncate_eq_neg {μ : PMF ℕ} {ν : PMF SpineStep}
    {f : SpineStep → ℝ} {D : ℕ → ℝ}
    (hν : ∀ st, (ν st).toReal = (μ st.1.1).toReal)
    (hrow : ∀ k, (∑ j : Fin k, f ⟨(k, j.1 + 1), by omega⟩) = D k)
    (hDsum : HasSum (fun k => (μ k).toReal * D k) 0)
    (hDb : ∃ c ≥ 0, ∀ k, |D k| ≤ c * (k : ℝ))
    (hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal))
    {A M : ℝ} (hbound : ∀ st, ‖degreeTruncate f A st‖ ≤ M) :
    (∫ st, degreeTruncate f A st ∂ν.toMeasure) =
      -(∑' k : ℕ, {k : ℕ | A < (k : ℝ)}.indicator
        (fun k => (μ k).toReal * D k) k) := by
  obtain ⟨C, hC, hDb⟩ := hDb
  let a : ℕ → ℝ := fun k => (μ k).toReal * D k
  let hi : ℕ → ℝ := {k : ℕ | A < (k : ℝ)}.indicator a
  have ha : Summable a := by
    apply Summable.of_norm_bounded (g := fun k : ℕ => C * ((k : ℝ) * (μ k).toReal))
      (hmean.mul_left C)
    intro k
    exact weighted_degree_abs_le (D := D) hDb k
  have hhi : Summable hi := ha.indicator _
  have hs := summable_spineStep_of_const_bound hbound hmean
  have hint : Integrable (degreeTruncate f A) ν.toMeasure :=
    integrable_pmf_of_summable ν _ (by
      simpa only [hν] using hs)
  rw [PMF.integral_eq_tsum ν _ hint]
  simp_rw [hν, smul_eq_mul]
  rw [tsum_spineStep_weighted (by
    simpa only [hν] using hs)]
  have hlow : (∑' k : ℕ, (μ k).toReal * ∑ j : Fin k,
      degreeTruncate f A ⟨(k, j.1 + 1), by omega⟩) =
      ∑' k : ℕ, (a k - hi k) := by
    apply tsum_congr
    intro k
    by_cases hk : A < (k : ℝ)
    · have hnk : ¬(k : ℝ) ≤ A := by linarith
      simp [a, hi, degreeTruncate, Set.indicator_of_mem, hk, hnk]
    · have hkle : (k : ℝ) ≤ A := le_of_not_gt hk
      simp [a, hi, degreeTruncate, Set.indicator_of_notMem, hk, hkle, hrow]
  rw [hlow, (ha.hasSum.sub hhi.hasSum).tsum_eq, hDsum.tsum_eq, zero_sub]

/-- The degree-truncated second moment is bounded by the offspring truncated second moment. -/
private theorem integral_degreeTruncate_sq_le {μ : PMF ℕ} {ν : PMF SpineStep}
    {f : SpineStep → ℝ} {C : ℝ}
    (hν : ∀ st, (ν st).toReal = (μ st.1.1).toReal)
    (hrow : ∀ k, (∑ j : Fin k, (f ⟨(k, j.1 + 1), by omega⟩) ^ 2) ≤
      C * (k : ℝ) ^ 3)
    (hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal))
    {A M : ℝ}
    (hbound : ∀ st, ‖degreeTruncate f A st‖ ≤ M) :
    (∫ st, (degreeTruncate f A st) ^ 2 ∂ν.toMeasure) ≤ C * truncThird μ A := by
  have hsquare : Summable (fun st : SpineStep =>
      (μ st.1.1).toReal * ‖(degreeTruncate f A st) ^ 2‖) := by
    apply summable_spineStep_of_const_bound (C := M ^ 2) (fun st => ?_) hmean
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using hbound st) 2
  have hint : Integrable (fun st => (degreeTruncate f A st) ^ 2) ν.toMeasure :=
    integrable_pmf_of_summable ν _ (by
      simpa only [hν] using hsquare)
  rw [PMF.integral_eq_tsum ν _ hint]
  simp_rw [hν, smul_eq_mul]
  rw [tsum_spineStep_weighted (by
    simpa only [hν] using hsquare)]
  have htrunc : Summable ({k : ℕ | (k : ℝ) ≤ A}.indicator
      (fun k : ℕ => (k : ℝ) ^ 3 * (μ k).toReal)) := summable_truncThird hmean A
  have hmajor : Summable (fun k => C * ({k : ℕ | (k : ℝ) ≤ A}.indicator
      (fun k : ℕ => (k : ℝ) ^ 3 * (μ k).toReal) k)) := htrunc.mul_left C
  unfold truncThird
  have hpoint (k : ℕ) : (μ k).toReal * ∑ j : Fin k,
      (degreeTruncate f A ⟨(k, j.1 + 1), by omega⟩) ^ 2 ≤
      C * ({k : ℕ | (k : ℝ) ≤ A}.indicator
        (fun k : ℕ => (k : ℝ) ^ 3 * (μ k).toReal) k) := by
    by_cases hk : (k : ℝ) ≤ A
    · simp only [degreeTruncate, hk, ↓reduceIte]
      calc
        _ ≤ (μ k).toReal * (C * (k : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (hrow k) ENNReal.toReal_nonneg
        _ = _ := by rw [Set.indicator_of_mem (s := {k : ℕ | (k : ℝ) ≤ A}) hk]; ring
    · simp [degreeTruncate, hk, Set.indicator_of_notMem]
  have hminor : Summable (fun k => (μ k).toReal * ∑ j : Fin k,
      (degreeTruncate f A ⟨(k, j.1 + 1), by omega⟩) ^ 2) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hpoint hmajor
  simpa only [tsum_mul_left] using hminor.tsum_le_tsum hpoint hmajor

/-- The complementary degree sum controls the truncated mean in absolute value. -/
private theorem abs_integral_degreeTruncate_le {μ : PMF ℕ} {ν : PMF SpineStep}
    {f : SpineStep → ℝ} {D : ℕ → ℝ} {C : ℝ}
    (hν : ∀ st, (ν st).toReal = (μ st.1.1).toReal)
    (hrow : ∀ k, (∑ j : Fin k, f ⟨(k, j.1 + 1), by omega⟩) = D k)
    (hDsum : HasSum (fun k => (μ k).toReal * D k) 0)
    (hC : 0 ≤ C) (hDb : ∀ k, |D k| ≤ C * (k : ℝ))
    (hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal))
    {A M : ℝ} (hbound : ∀ st, ‖degreeTruncate f A st‖ ≤ M) :
    |∫ st, degreeTruncate f A st ∂ν.toMeasure| ≤ C * tailFirst μ A := by
  let a : ℕ → ℝ := fun k => (μ k).toReal * D k
  let hi : ℕ → ℝ := {k : ℕ | A < (k : ℝ)}.indicator a
  have ha : Summable a := by
    apply Summable.of_norm_bounded (g := fun k : ℕ => C * ((k : ℝ) * (μ k).toReal))
      (hmean.mul_left C)
    intro k
    exact weighted_degree_abs_le (D := D) hDb k
  have hhi : Summable hi := ha.indicator _
  rw [integral_degreeTruncate_eq_neg hν hrow hDsum ⟨C, hC, hDb⟩ hmean hbound]
  rw [abs_neg]
  calc
    |∑' k, hi k| ≤ ∑' k, ‖hi k‖ := norm_tsum_le_tsum_norm hhi.norm
    _ ≤ C * tailFirst μ A := by
      unfold tailFirst
      have htail := (summable_tailFirst hmean A).mul_left C
      have hpoint (k : ℕ) : ‖hi k‖ ≤ C * ({k : ℕ | A < (k : ℝ)}.indicator
          (fun k : ℕ => (k : ℝ) * (μ k).toReal) k) := by
        by_cases hk : A < (k : ℝ)
        · simpa only [hi, Set.indicator_of_mem (s := {k : ℕ | A < (k : ℝ)}) hk, a]
            using weighted_degree_abs_le hDb k
        · simp only [hi, Set.indicator_of_notMem (s := {k : ℕ | A < (k : ℝ)}) hk, norm_zero]
          positivity
      simpa only [tsum_mul_left] using hhi.norm.tsum_le_tsum hpoint htail

/-- Uniform concentration of degree-truncated trunk sums, given the two Gaussian-domain
real-series asymptotics. -/
private theorem trunkStar_tendsto_of_moment_limits {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B) {ν : (h : ℕ) → Measure (Fin h → SpineStep)}
    {f : SpineStep → ℝ} {D : ℕ → ℝ} {C₁ C₂ : ℝ}
    (hνlaw : ∀ h : ℕ, ν h = Measure.pi (fun _ : Fin h =>
      (spineStepLaw μ.toMeasure (by
        have hm : offspringMean μ.toMeasure = 1 :=
          (isCritical_iff_offspringMean_eq_one μ).mp hSD.critical
        rw [hm]
        exact one_ne_zero) (by
        have hm : offspringMean μ.toMeasure = 1 :=
          (isCritical_iff_offspringMean_eq_one μ).mp hSD.critical
        rw [hm]
        exact ENNReal.one_ne_top)).toMeasure))
    (hrow : ∀ k, (∑ j : Fin k, f ⟨(k, j.1 + 1), by omega⟩) = D k)
    (hDsum : HasSum (fun k => (μ k).toReal * D k) 0)
    (hC₁ : 0 ≤ C₁) (hDb : ∀ k, |D k| ≤ C₁ * (k : ℝ))
    (hC₂ : 0 ≤ C₂) (hrowSq : ∀ k, (∑ j : Fin k,
      (f ⟨(k, j.1 + 1), by omega⟩) ^ 2) ≤ C₂ * (k : ℝ) ^ 3)
    {Cf M : ℝ} (hCf : 0 ≤ Cf) (hf : ∀ st, ‖f st‖ ≤ Cf * ((st.1.1 : ℝ) + 1))
    (hM : 0 < M) (htail : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
      (n : ℝ) * tailFirst μ (δ * B n) / B n) atTop (𝓝 0))
    (hsecond : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * truncThird μ (δ * B n) / (B n) ^ 3 ≤ M * δ)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ⨆ h : {h : ℕ // (h : ℝ) ≤ K * (n : ℝ) / B n},
        (ν h.1).real {x | ε * B n < |∑ i : Fin h.1, f (x i)|}) atTop (𝓝 0) := by
  let ν₁ := spineStepLaw μ.toMeasure (by
    have hm : offspringMean μ.toMeasure = 1 :=
      (isCritical_iff_offspringMean_eq_one μ).mp hSD.critical
    rw [hm]
    exact one_ne_zero) (by
    have hm : offspringMean μ.toMeasure = 1 :=
      (isCritical_iff_offspringMean_eq_one μ).mp hSD.critical
    rw [hm]
    exact ENNReal.one_ne_top)
  have hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal) := by
    have hm : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) ≠ ⊤ := by
      rw [hSD.critical]
      exact ENNReal.one_ne_top
    have hs := ENNReal.hasSum_toReal hm
    convert hs.summable using 1
    ext k
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hν : ∀ st, (ν₁ st).toReal = (μ st.1.1).toReal := by
    have hm : offspringMean μ.toMeasure = 1 :=
      (isCritical_iff_offspringMean_eq_one μ).mp hSD.critical
    intro st
    simp [ν₁, spineStepLaw_apply, hm,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [Metric.tendsto_nhds]
  intro e he
  let D := 8 * C₂ * M * K / ε ^ 2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let δ := e / (2 * D)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδD : 4 * C₂ * M * K * δ / ε ^ 2 < e / 2 := by
    dsimp [δ, D]
    have hε0 : 0 < ε ^ 2 := sq_pos_of_pos hε
    field_simp [hε0.ne', hD.ne']
    have hprod : 0 ≤ C₂ * M * K := mul_nonneg (mul_nonneg hC₂ hM.le) hK.le
    nlinarith
  let T₁ : ℕ → ℝ := fun n => K * ((n : ℝ) * tailFirst μ (δ * B n) / B n)
  let T₂ : ℕ → ℝ := fun n => (4 * C₂ * K / ε ^ 2) *
    ((n : ℝ) * truncThird μ (δ * B n) / (B n) ^ 3)
  have hT₁ : Tendsto T₁ atTop (𝓝 0) := by
    simpa only [T₁, mul_zero] using (htail δ hδ).const_mul K
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact hSD.pos n hn
  have hBtop : Tendsto B atTop atTop := Survival.tendsto_B_atTop hSD
  have hdrift : ∀ᶠ n : ℕ in atTop, C₁ * T₁ n ≤ ε * B n / 2 := by
    have hr : Tendsto (fun n => C₁ * T₁ n / B n) atTop (𝓝 0) := by
      have hh := ((htail δ hδ).const_mul (C₁ * K)).div_atTop hBtop
      apply hh.congr'
      filter_upwards [hB] with n hBn
      dsimp [T₁]
      field_simp
    have hev := hr.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
    filter_upwards [hev, hB] with n hn hBn
    simpa only [div_mul_eq_mul_div] using (div_lt_iff₀ hBn).mp hn |>.le
  have hbound (n : ℕ) (hBn : 0 < B n)
      (hdr : C₁ * T₁ n ≤ ε * B n / 2) (h : {h : ℕ // (h : ℝ) ≤ K * n / B n}) :
      (ν h.1).real {x | ε * B n < |∑ i : Fin h.1, f (x i)|} ≤ T₁ n + T₂ n := by
    let A : ℝ := δ * B n
    let M : ℝ := Cf * (A + 1)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have htrunc (st : SpineStep) : ‖degreeTruncate f A st‖ ≤ M := by
      by_cases hk : (st.1.1 : ℝ) ≤ A
      · simp only [degreeTruncate, hk, ↓reduceIte]
        exact (hf st).trans (mul_le_mul_of_nonneg_left (by linarith) hCf)
      · simp [degreeTruncate, hk, M]
        exact mul_nonneg hCf (by linarith)
    have hmeanBound : |∫ st, degreeTruncate f A st ∂ν₁.toMeasure| ≤
        C₁ * tailFirst μ A :=
      abs_integral_degreeTruncate_le hν hrow hDsum hC₁ hDb hmean htrunc
    have hdriftH : (h.1 : ℝ) * |∫ st, degreeTruncate f A st ∂ν₁.toMeasure| ≤
        ε * B n / 2 := by
      calc
        _ ≤ (h.1 : ℝ) * (C₁ * tailFirst μ A) :=
          mul_le_mul_of_nonneg_left hmeanBound (Nat.cast_nonneg _)
        _ ≤ (K * (n : ℝ) / B n) * (C₁ * tailFirst μ A) :=
          mul_le_mul_of_nonneg_right h.2 (mul_nonneg hC₁ (by
            apply tsum_nonneg
            intro k
            exact Set.indicator_nonneg (fun _ _ => by positivity) _))
        _ = C₁ * T₁ n := by dsimp [T₁, A]; field_simp
        _ ≤ _ := hdr
    have hp := trunk_pi_deviation_le ν₁ f (a := ε * B n) (by positivity) htrunc h.1 hdriftH
    rw [hνlaw]
    change (Measure.pi (fun _ : Fin h.1 => ν₁.toMeasure)).real _ ≤ _
    have hsecondBound : (∫ st, (degreeTruncate f A st) ^ 2 ∂ν₁.toMeasure) ≤
        C₂ * truncThird μ A := integral_degreeTruncate_sq_le hν hrowSq hmean htrunc
    have htailEq : ν₁.toMeasure.real {st | A < (st.1.1 : ℝ)} = tailFirst μ A :=
      spine_tail_eq hν A
    rw [htailEq] at hp
    calc
      _ ≤ (h.1 : ℝ) * tailFirst μ A +
          4 * (h.1 : ℝ) * (∫ st, (degreeTruncate f A st) ^ 2 ∂ν₁.toMeasure) /
            (ε * B n) ^ 2 := hp
      _ ≤ (h.1 : ℝ) * tailFirst μ A +
          4 * (h.1 : ℝ) * (C₂ * truncThird μ A) / (ε * B n) ^ 2 := by gcongr
      _ ≤ (K * (n : ℝ) / B n) * tailFirst μ A +
          4 * (K * (n : ℝ) / B n) * (C₂ * truncThird μ A) / (ε * B n) ^ 2 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right h.2 (by
            apply tsum_nonneg
            intro k
            exact Set.indicator_nonneg (fun _ _ => by positivity) _)
        · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          calc
            4 * (h.1 : ℝ) * (C₂ * truncThird μ A) =
                (h.1 : ℝ) * (4 * (C₂ * truncThird μ A)) := by ring
            _ ≤ (K * (n : ℝ) / B n) * (4 * (C₂ * truncThird μ A)) :=
              mul_le_mul_of_nonneg_right h.2 (by
                apply mul_nonneg (by norm_num)
                apply mul_nonneg hC₂
                apply tsum_nonneg
                intro k
                exact Set.indicator_nonneg (fun _ _ => by positivity) _)
            _ = _ := by ring
      _ = T₁ n + T₂ n := by
        dsimp [T₁, T₂, A]
        field_simp
  filter_upwards [hT₁.eventually (gt_mem_nhds (show (0 : ℝ) < e / 2 by
    simpa using half_pos he)), hsecond δ hδ, hB, hdrift] with n hTn hsecondn hBn hdr
  let _ : Nonempty {h : ℕ // (h : ℝ) ≤ K * (n : ℝ) / B n} :=
    ⟨⟨0, by simp only [Nat.cast_zero]; positivity⟩⟩
  have hsup : (⨆ h : {h : ℕ // (h : ℝ) ≤ K * (n : ℝ) / B n},
      (ν h.1).real {x | ε * B n < |∑ i : Fin h.1, f (x i)|}) ≤ T₁ n + T₂ n :=
    ciSup_le fun h => hbound n hBn hdr h
  have hT₂δ : T₂ n ≤ 4 * C₂ * M * K * δ / ε ^ 2 := by
    dsimp [T₂]
    have hh := hsecondn
    have hε0 : 0 < ε ^ 2 := sq_pos_of_pos hε
    field_simp [hε0.ne', hBn.ne'] at hh ⊢
    nlinarith [show 0 ≤ C₂ from hC₂, show 0 ≤ K from hK.le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun h => measureReal_nonneg)]
  have hsum : T₁ n + T₂ n < e := by
    change T₁ n < e / 2 at hTn
    linarith
  exact hsup.trans_lt hsum

end BGW.Looptrees.GaussianIdentification
