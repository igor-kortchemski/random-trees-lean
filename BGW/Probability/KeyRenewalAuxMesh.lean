/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.SuccPred.IntervalSucc

/-! # Mesh comparison for the key renewal theorem -/

open Set Filter MeasureTheory Topology
open scoped ENNReal MeasureTheory

namespace BGW.Probability.KeyRenewalAuxMesh

private def cell (h : ℝ) (k : ℕ) : Set ℝ :=
  Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)

private noncomputable def upper (f : ℝ → ℝ) (h : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ⨆ x ∈ cell h k, ENNReal.ofReal (f x)

private noncomputable def lower (f : ℝ → ℝ) (h : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ⨅ x ∈ cell h k, ENNReal.ofReal (f x)

private theorem cell_measurable (h : ℝ) (k : ℕ) : MeasurableSet (cell h k) :=
  measurableSet_Ico

private theorem cell_nonempty (h : ℝ) (hh : 0 < h) (k : ℕ) : (cell h k).Nonempty :=
  ⟨(k : ℝ) * h, le_rfl, by linarith⟩

private theorem lower_le_upper (f : ℝ → ℝ) (h : ℝ) (hh : 0 < h) (k : ℕ) :
    lower f h k ≤ upper f h k := by
  obtain ⟨x, hx⟩ := cell_nonempty h hh k
  have hl : lower f h k ≤ ENNReal.ofReal (f x) := iInf₂_le x hx
  exact hl.trans (le_iSup₂ (f := fun x _ => ENNReal.ofReal (f x)) x hx)

private theorem iUnion_cell (h : ℝ) (hh : 0 < h) : ⋃ k, cell h k = Ici 0 := by
  ext x
  simp only [mem_iUnion, mem_Ici]
  constructor
  · rintro ⟨k, hk⟩
    exact (mul_nonneg (Nat.cast_nonneg k) hh.le).trans hk.1
  · intro hx
    refine ⟨⌊x / h⌋₊, ?_⟩
    exact ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx hh.le)),
      (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x / h))⟩

private theorem pairwise_cell (h : ℝ) (hh : 0 < h) :
    Pairwise (fun i j => Disjoint (cell h i) (cell h j)) := by
  have hm : Monotone (fun k : ℕ => (k : ℝ) * h) :=
    fun i j hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh.le
  intro i j hij
  have hd := hm.pairwise_disjoint_on_Ico_succ hij
  change Disjoint (Ico ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h))
    (Ico ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) at hd
  simpa only [cell, Nat.cast_add, Nat.cast_one] using hd

private theorem lintegral_mesh_bounds (μ : Measure ℝ) (f : ℝ → ℝ)
    (hfnegative : ∀ x < 0, f x = 0) (h : ℝ) (hh : 0 < h) :
    (∑' k, lower f h k * μ (cell h k)) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ ∧
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ∑' k, upper f h k * μ (cell h k) := by
  have heq : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) =
      ∫⁻ x in ⋃ k, cell h k, ENNReal.ofReal (f x) ∂μ := by
    rw [iUnion_cell h hh, ← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hfnegative x (lt_of_not_ge (fun h => hx h)), ENNReal.ofReal_zero]
  rw [heq, lintegral_iUnion (cell_measurable h) (pairwise_cell h hh)]
  constructor
  · apply ENNReal.tsum_le_tsum
    intro k
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (cell_measurable h k)] with x hx
    exact iInf₂_le x hx
  · apply ENNReal.tsum_le_tsum
    intro k
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (cell_measurable h k)] with x hx
    exact le_iSup₂ (f := fun x _ => ENNReal.ofReal (f x)) x hx

private theorem mesh_bounds (μ : Measure ℝ) (f : ℝ → ℝ) (hfm : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) (hfnegative : ∀ x < 0, f x = 0)
    (h : ℝ) (hh : 0 < h) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hμ : ∀ k, μ (cell h k) ≤ C) (hU : (∑' k, upper f h k) ≠ ⊤) :
    (∑' k, (lower f h k).toReal * μ.real (cell h k)) ≤ (∫ x, f x ∂μ) ∧
      (∫ x, f x ∂μ) ≤ ∑' k, (upper f h k).toReal * μ.real (cell h k) := by
  have ht : (∑' k, upper f h k * μ (cell h k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := (∑' k, upper f h k) * C) (by finiteness) ?_
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun k => by gcongr; exact hμ k
  have hb := lintegral_mesh_bounds μ f hfnegative h hh
  have hI : Integrable f μ := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    have hi := hb.2.trans_lt (lt_top_iff_ne_top.mpr ht)
    simpa only [hasFiniteIntegral_iff_enorm, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hfn _)]
      using hi
  have hI' := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hfn)
  have hhL : ∀ k, lower f h k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top hU ((lower_le_upper f h hh k).trans (ENNReal.le_tsum k))
  have hhU : ∀ k, upper f h k ≠ ⊤ := fun k => ne_top_of_le_ne_top hU (ENNReal.le_tsum k)
  have hμ' : ∀ k, μ (cell h k) ≠ ⊤ := fun k => ne_top_of_le_ne_top hC (hμ k)
  have h₁ := ENNReal.toReal_mono (ne_top_of_le_ne_top ht hb.2) hb.1
  have h₂ := ENNReal.toReal_mono ht hb.2
  rw [← hI', ENNReal.toReal_ofReal (integral_nonneg hfn),
    ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (hhL k) (hμ' k))] at h₁
  rw [← hI', ENNReal.toReal_ofReal (integral_nonneg hfn),
    ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (hhU k) (hμ' k))] at h₂
  simpa only [ENNReal.toReal_mul, measureReal_def] using And.intro h₁ h₂

private theorem tendsto_weighted_mesh {μ : ℝ → Measure ℝ} {h c : ℝ} {C : ℝ≥0∞}
    (hh : 0 < h) (hC : C ≠ ⊤) (hμ : ∀ t k, μ t (cell h k) ≤ C)
    (hlim : ∀ k, Tendsto (fun t => (μ t).real (cell h k)) atTop (𝓝 (c * h)))
    (w : ℕ → ℝ≥0∞) (hw : (∑' k, w k) ≠ ⊤) :
    Tendsto (fun t => ∑' k, (w k).toReal * (μ t).real (cell h k)) atTop
      (𝓝 (c * (ENNReal.ofReal h * ∑' k, w k).toReal)) := by
  have hsum := ENNReal.summable_toReal hw
  have hsumlim := tendsto_tsum_of_dominated_convergence
    (f := fun t k => (w k).toReal * (μ t).real (cell h k)) (hsum.mul_right C.toReal)
    (fun k => tendsto_const_nhds.mul (hlim k))
    (Eventually.of_forall fun t k => by
      rw [measureReal_def, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC (hμ t k))
        ENNReal.toReal_nonneg)
  change Tendsto _ _ (𝓝 (∑' k, (w k).toReal * (c * h))) at hsumlim
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq
    (fun k => ne_top_of_le_ne_top hw (ENNReal.le_tsum k))] at hsumlim
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le]
  convert hsumlim using 2
  ring

private theorem shifted_cell (t h : ℝ) (k : ℕ) :
    (fun u : ℝ => t - u) ⁻¹' cell h k =
      Ioc (t - ((k : ℝ) + 1) * h) (t - ((k : ℝ) + 1) * h + h) := by
  ext x
  simp only [mem_preimage, cell, mem_Ico, mem_Ioc]
  constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]

private theorem upper_sum_ne_top {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hf : ENNReal.ofReal h * (∑' k, upper f h k) ≠ ⊤) :
    (∑' k, upper f h k) ≠ ⊤ := by
  intro ht
  rw [ht, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hh))] at hf
  exact hf rfl

private theorem lower_sum_ne_top {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hf : (∑' k, upper f h k) ≠ ⊤) : (∑' k, lower f h k) ≠ ⊤ :=
  ne_top_of_le_ne_top hf (ENNReal.tsum_le_tsum (lower_le_upper f h hh))

private theorem integral_eq_mesh_limit (f : ℝ → ℝ) (hfm : Measurable f)
    (hfn : ∀ x, 0 ≤ f x) (hfnegative : ∀ x < 0, f x = 0) (l : ℝ)
    (hfin : ∀ h > 0, ENNReal.ofReal h * (∑' k, upper f h k) ≠ ⊤)
    (hupper : Tendsto (fun h => (ENNReal.ofReal h * ∑' k, upper f h k).toReal)
      (𝓝[Ioi 0] 0) (𝓝 l))
    (hlower : Tendsto (fun h => (ENNReal.ofReal h * ∑' k, lower f h k).toReal)
      (𝓝[Ioi 0] 0) (𝓝 l)) : (∫ x in Ioi 0, f x) = l := by
  have hb (h : ℝ) (hh : 0 < h) :
      (ENNReal.ofReal h * ∑' k, lower f h k).toReal ≤ (∫ x, f x) ∧
        (∫ x, f x) ≤ (ENNReal.ofReal h * ∑' k, upper f h k).toReal := by
    have hv (k : ℕ) : volume (cell h k) = ENNReal.ofReal h := by
      rw [cell, Real.volume_Ico, show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring]
    have hU := upper_sum_ne_top hh (hfin h hh)
    have hL := lower_sum_ne_top hh hU
    have hb := mesh_bounds volume f hfm hfn hfnegative h hh (ENNReal.ofReal h)
      ENNReal.ofReal_ne_top (fun k => (hv k).le) hU
    have heq (w : ℕ → ℝ≥0∞) (hw : (∑' k, w k) ≠ ⊤) :
        (∑' k, (w k).toReal * volume.real (cell h k)) =
          (ENNReal.ofReal h * ∑' k, w k).toReal := by
      simp_rw [measureReal_def, hv, tsum_mul_right, ENNReal.toReal_mul,
        ENNReal.tsum_toReal_eq (fun k => ne_top_of_le_ne_top hw (ENNReal.le_tsum k))]
      exact mul_comm _ _
    rwa [heq _ hL, heq _ hU] at hb
  rw [← integral_indicator measurableSet_Ioi]
  have heq : (Ioi (0 : ℝ)).indicator f =ᵐ[volume] f := by
    filter_upwards [volume.ae_ne 0] with x hx
    by_cases hxpos : x ∈ Ioi (0 : ℝ)
    · exact indicator_of_mem hxpos _
    · rw [indicator_of_notMem hxpos, hfnegative _ (lt_of_le_of_ne (le_of_not_gt hxpos) hx)]
  rw [integral_congr_ae heq]
  have hpos : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, h ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact le_antisymm
    (ge_of_tendsto hupper (hpos.mono fun h hh => (hb h hh).2))
    (le_of_tendsto hlower (hpos.mono fun h hh => (hb h hh).1))

private theorem tendsto_integral_shift_of_interval_limits (U : Measure ℝ) (c : ℝ)
    (hbound : ∀ a > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t : ℝ, U (Ioc t (t + a)) ≤ C)
    (hlim : ∀ a > 0, Tendsto (fun t : ℝ => U.real (Ioc t (t + a))) atTop (𝓝 (c * a)))
    (f : ℝ → ℝ) (hfm : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hfnegative : ∀ x < 0, f x = 0) (l : ℝ)
    (hfin : ∀ h > 0, ENNReal.ofReal h * (∑' k, upper f h k) ≠ ⊤)
    (hupper : Tendsto (fun h => (ENNReal.ofReal h * ∑' k, upper f h k).toReal)
      (𝓝[Ioi 0] 0) (𝓝 l))
    (hlower : Tendsto (fun h => (ENNReal.ofReal h * ∑' k, lower f h k).toReal)
      (𝓝[Ioi 0] 0) (𝓝 l)) :
    Tendsto (fun t : ℝ => ∫ u, f (t - u) ∂U) atTop (𝓝 (c * (∫ x in Ioi 0, f x))) := by
  let μ (t : ℝ) := U.map (fun u => t - u)
  have hmap (t h : ℝ) (k : ℕ) :
      μ t (cell h k) = U (Ioc (t - ((k : ℝ) + 1) * h) (t - ((k : ℝ) + 1) * h + h)) := by
    change U.map (fun u => t - u) (cell h k) = _
    rw [Measure.map_apply (by fun_prop) (cell_measurable h k), shifted_cell]
  have hI (t : ℝ) : (∫ x, f x ∂μ t) = ∫ u, f (t - u) ∂U :=
    integral_map (by fun_prop) hfm.aestronglyMeasurable
  have hs (h : ℝ) (hh : 0 < h) :
      ∃ L H : ℝ → ℝ, Tendsto L atTop (𝓝 (c * (ENNReal.ofReal h *
        ∑' k, lower f h k).toReal)) ∧
        Tendsto H atTop (𝓝 (c * (ENNReal.ofReal h * ∑' k, upper f h k).toReal)) ∧
        ∀ t, L t ≤ (∫ u, f (t - u) ∂U) ∧ (∫ u, f (t - u) ∂U) ≤ H t := by
    obtain ⟨C, hC, hC'⟩ := hbound h hh
    have hμ (t : ℝ) (k : ℕ) : μ t (cell h k) ≤ C := by rw [hmap]; exact hC' _
    have hlim' (k : ℕ) :
        Tendsto (fun t => (μ t).real (cell h k)) atTop (𝓝 (c * h)) := by
      simp_rw [measureReal_def, hmap]
      have ht : Tendsto (fun t : ℝ => t - ((k : ℝ) + 1) * h) atTop atTop := by
        refine tendsto_atTop.2 fun b => ?_
        filter_upwards [eventually_ge_atTop (b + ((k : ℝ) + 1) * h)] with t ht
        linarith
      exact (hlim h hh).comp ht
    have hU := upper_sum_ne_top hh (hfin h hh)
    have hL := lower_sum_ne_top hh hU
    refine ⟨_, _, tendsto_weighted_mesh hh hC hμ hlim' _ hL,
      tendsto_weighted_mesh hh hC hμ hlim' _ hU, fun t => ?_⟩
    rw [← hI t]
    exact mesh_bounds (μ t) f hfm hfn hfnegative h hh C hC (hμ t) hU
  rw [integral_eq_mesh_limit f hfm hfn hfnegative l hfin hupper hlower]
  have hpos : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, h ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨h, hh, ha'⟩ := (hpos.and
      ((tendsto_order.1 (tendsto_const_nhds.mul hlower)).1 a ha)).exists
    obtain ⟨L, _, hL, _, hLH⟩ := hs h hh
    exact ((tendsto_order.1 hL).1 a ha').mono fun t ht => ht.trans_le (hLH t).1
  · obtain ⟨h, hh, hb'⟩ := (hpos.and
      ((tendsto_order.1 (tendsto_const_nhds.mul hupper)).2 b hb)).exists
    obtain ⟨_, H, _, hH, hLH⟩ := hs h hh
    exact ((tendsto_order.1 hH).2 b hb').mono fun t ht => (hLH t).2.trans_lt ht

end BGW.Probability.KeyRenewalAuxMesh
