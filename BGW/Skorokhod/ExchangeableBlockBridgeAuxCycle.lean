/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Exchangeable subset sums on a cyclic grid

Each subset of a given size has the law of any cyclic arc of that size. Products of phases
over an arc telescope to a quotient of two endpoint phases.
-/

public section

open MeasureTheory
open scoped BigOperators Fin.NatCast

namespace BGW.Skorokhod.ExchangeableBlockBridge

variable {n : ℕ} [NeZero n]

private def arc (j : Fin n) (m : ℕ) : Finset (Fin n) :=
  (Finset.range m).image fun k : ℕ => j + (k : Fin n)

private lemma arc_inj (j : Fin n) {m : ℕ} (hm : m ≤ n) :
    Set.InjOn (fun k : ℕ => j + (k : Fin n)) (Finset.range m : Set ℕ) := by
  intro a ha b hb h
  have ha' : a < n := (Finset.mem_range.mp ha).trans_le hm
  have hb' : b < n := (Finset.mem_range.mp hb).trans_le hm
  have he := congrArg Fin.val (add_left_cancel h)
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using he

private lemma card_arc (j : Fin n) {m : ℕ} (hm : m ≤ n) : (arc j m).card = m := by
  rw [arc, Finset.card_image_of_injOn (arc_inj j hm), Finset.card_range]

private lemma prod_arc (v : Fin n → ℂ) (hv : ∀ i, v i ≠ 0) (j : Fin n)
    (m : ℕ) (hm : m ≤ n) :
    ∏ i ∈ arc j m, (v (i + 1) / v i) = v (j + (m : Fin n)) / v j := by
  rw [arc, Finset.prod_image (arc_inj j hm)]
  clear hm
  induction m with
  | zero => simp [hv j]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_succ, ← add_assoc]
    field_simp [hv]

private def subsetDefect (s : Finset (Fin n)) (z : Fin n → ℂ) : ℝ :=
  1 - (∏ i ∈ s, z i).re

omit [NeZero n] in
private lemma measurable_subsetDefect (s : Finset (Fin n)) : Measurable (subsetDefect s) := by
  exact measurable_const.sub (Complex.measurable_re.comp
    (Finset.measurable_prod s fun i _ => measurable_pi_apply i))

omit [NeZero n] in
private lemma subsetDefect_mem (s : Finset (Fin n)) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) : subsetDefect s z ∈ Set.Icc (0 : ℝ) 2 := by
  have hnorm : ‖∏ i ∈ s, z i‖ = 1 := by simp [hz]
  have hre := Complex.abs_re_le_norm (∏ i ∈ s, z i)
  rw [hnorm, abs_le] at hre
  exact ⟨sub_nonneg.mpr hre.2, by unfold subsetDefect; linarith [hre.1]⟩

omit [NeZero n] in
private lemma integral_subsetDefect_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Fin n → ℂ) (hZ : Measurable Z)
    (hex : ∀ π : Equiv.Perm (Fin n),
      Measure.map (fun ω i => Z ω (π i)) μ = Measure.map Z μ)
    (s t : Finset (Fin n)) (hst : s.card = t.card) :
    ∫ ω, subsetDefect s (Z ω) ∂μ = ∫ ω, subsetDefect t (Z ω) ∂μ := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq s t hst
  have hmeas : Measurable (fun ω i => Z ω (π i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (π i)).comp hZ
  have h := congrArg (fun ν : Measure (Fin n → ℂ) => ∫ z, subsetDefect s z ∂ν) (hex π)
  rw [integral_map hmeas.aemeasurable (measurable_subsetDefect s).aestronglyMeasurable,
    integral_map hZ.aemeasurable (measurable_subsetDefect s).aestronglyMeasurable] at h
  rw [← h]
  congr 1
  funext ω
  simp [subsetDefect, ← hπ, Finset.prod_map]

private lemma quotientDefect_le {z w : ℂ} (hw : ‖w‖ = 1) :
    1 - (z / w).re ≤ ‖z - 1‖ + ‖w - 1‖ := by
  have hw' : w ≠ 0 := by
    intro h
    simp [h] at hw
  calc
    1 - (z / w).re = (1 - z / w).re := by simp only [Complex.sub_re, Complex.one_re]
    _ ≤ ‖1 - z / w‖ := Complex.re_le_norm _
    _ = ‖w - z‖ := by
      rw [show 1 - z / w = (w - z) / w by field_simp, norm_div, hw, div_one]
    _ ≤ ‖w - 1‖ + ‖1 - z‖ := by
      rw [show w - z = (w - 1) + (1 - z) by ring]
      exact norm_add_le _ _
    _ = _ := by rw [norm_sub_rev 1 z, add_comm]

/-- The expected phase defect of any subset is at most twice the expected average distance
of the vertex phases from one, if the edge phases are exchangeable. -/
theorem integral_subsetDefect_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (V : Ω → Fin n → ℂ) (hV : Measurable V)
    (hu : ∀ ω i, ‖V ω i‖ = 1)
    (hex : ∀ π : Equiv.Perm (Fin n),
      Measure.map (fun ω i => V ω (π i + 1) / V ω (π i)) μ =
        Measure.map (fun ω i => V ω (i + 1) / V ω i) μ)
    (s : Finset (Fin n)) :
    (∫ ω, (1 - (∏ i ∈ s, (V ω (i + 1) / V ω i)).re) ∂μ) ≤
      ∫ ω, (2 * ∑ i, ‖V ω i - 1‖) / (n : ℝ) ∂μ := by
  let Z (ω : Ω) (i : Fin n) := V ω (i + 1) / V ω i
  have hZ : Measurable Z := Measurable.of_eval fun i => by
    exact ((measurable_pi_apply (i + 1)).comp hV).div ((measurable_pi_apply i).comp hV)
  have hZu (ω : Ω) (i : Fin n) : ‖Z ω i‖ = 1 := by simp [Z, hu]
  have hVu (ω : Ω) (i : Fin n) : V ω i ≠ 0 := by
    intro he
    simpa [he] using hu ω i
  have hm : s.card ≤ n := by simpa using Finset.card_le_univ s
  let F (j : Fin n) (ω : Ω) := subsetDefect (arc j s.card) (Z ω)
  have hF (j : Fin n) : Integrable (F j) μ := by
    refine Integrable.of_bound ((measurable_subsetDefect _).comp hZ).aestronglyMeasurable 2 ?_
    exact Filter.Eventually.of_forall fun ω => by
      obtain ⟨h₀, h₂⟩ := subsetDefect_mem (arc j s.card) (Z ω) (hZu ω)
      rw [Real.norm_of_nonneg h₀]
      exact h₂
  let G (i : Fin n) (ω : Ω) := ‖V ω i - 1‖
  have hG (i : Fin n) : Integrable (G i) μ := by
    have hmeas : Measurable (G i) :=
      (((measurable_pi_apply i).comp hV).sub measurable_const).norm
    refine Integrable.of_bound hmeas.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun ω => ?_)
    simpa [G, hu, one_add_one_eq_two] using norm_sub_le (V ω i) (1 : ℂ)
  have havg : ∫ ω, (∑ j, F j ω) ∂μ = (n : ℝ) * ∫ ω, subsetDefect s (Z ω) ∂μ := by
    rw [integral_finsetSum _ (fun j _ => hF j)]
    have heq (j : Fin n) : ∫ ω, F j ω ∂μ = ∫ ω, subsetDefect s (Z ω) ∂μ :=
      integral_subsetDefect_eq μ Z hZ hex _ _ (card_arc j hm)
    simp [heq, nsmul_eq_mul]
  have hbound (ω : Ω) : ∑ j, F j ω ≤ 2 * ∑ j, G j ω := by
    have hstep (j : Fin n) : F j ω ≤ G (j + (s.card : Fin n)) ω + G j ω := by
      dsimp only [F, subsetDefect, Z]
      rw [prod_arc (V ω) (hVu ω) j _ hm]
      exact quotientDefect_le (hu _ _)
    calc
      _ ≤ ∑ j, (G (j + (s.card : Fin n)) ω + G j ω) := Finset.sum_le_sum fun j _ => hstep j
      _ = _ := by
        have hs : (∑ j, G (j + (s.card : Fin n)) ω) = ∑ j, G j ω :=
          Equiv.sum_comp (Equiv.addRight (s.card : Fin n)) (fun j => G j ω)
        rw [Finset.sum_add_distrib, two_mul, hs]
  have hInt : (∫ ω, (∑ j, F j ω) ∂μ) ≤ ∫ ω, (2 * ∑ j, G j ω) ∂μ :=
    integral_mono (integrable_finsetSum _ fun j _ => hF j)
      ((integrable_finsetSum _ fun j _ => hG j).const_mul _) hbound
  rw [havg] at hInt
  change (∫ ω, subsetDefect s (Z ω) ∂μ) ≤ ∫ ω, (2 * ∑ i, G i ω) / (n : ℝ) ∂μ
  rw [integral_div, le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)), mul_comm]
  exact hInt

end BGW.Skorokhod.ExchangeableBlockBridge
