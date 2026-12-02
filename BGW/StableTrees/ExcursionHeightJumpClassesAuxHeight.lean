/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.HeightContinuityKolmogorov
import BGW.StableTrees.ExcursionHeightRestart
import BGW.StableTrees.HeightProcessAncestralSupport
import BGW.StableTrees.StableStrongMarkov

/-!
# Height comparison at a restart time

The small-cutoff occupation before the restart is unchanged while the new path
stays above the pre-jump value. Comparing the two continuous heights on that
window identifies the raw height at the restart time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.ExcursionHeightJumpClasses

/-- Pathwise occupation convergence for Lebesgue-almost every positive time. -/
theorem ae_tendsto_heightApprox_heightLoc {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun k => heightApprox (supEps θ k) f s.toNNReal) atTop
        (𝓝 (heightLoc θ f s.toNNReal)) := by
  have hargs : Measurable (fun p : ℝ × DLoc => (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  apply (Measure.ae_ae_comm (measurableSet_tendsto_fun
    (l := (atTop : Filter ℕ))
    (fun k => measurable_heightApprox_uncurry.comp (measurable_const.prodMk hargs))
    ((measurable_heightLoc_uncurry θ).comp hargs))).mp
  filter_upwards with s
  filter_upwards [ae_tendsto_heightApprox_supEps hθ s.toNNReal,
    ae_heightLoc_eq_height hθ s.toNNReal] with f hf he
  exact he.symm ▸ hf

/-- Above the left limit at restart, the old occupation remains exactly the same. -/
private theorem heightApprox_add_of_leftLim_le (ε : ℝ) (f : DLoc) {t r : ℝ≥0}
    (ht : 0 < t) (hr : Function.leftLim f.1 t ≤ futureInf f (t + r) t) :
    heightApprox ε f (t + r) =
      heightApprox ε f t + heightApprox ε (DLoc.shift t f) r := by
  have hs := heightApprox_sub_shift_eq ε f (t + r) t (le_add_right le_rfl)
  rw [add_tsub_cancel_left] at hs
  have hv : volume {s : ℝ | 0 ≤ s ∧ s < (t : ℝ) ∧
      f.1 s.toNNReal < futureInf f (t + r) s.toNNReal + ε} =
      volume {s : ℝ | 0 ≤ s ∧ s ≤ (t : ℝ) ∧
        f.1 s.toNNReal < futureInf f t s.toNNReal + ε} := by
    apply measure_congr
    filter_upwards [volume.ae_ne (t : ℝ)] with s hs
    apply propext
    have he : s < (t : ℝ) ↔ s ≤ (t : ℝ) := lt_iff_le_and_ne.trans
      (and_iff_left hs)
    by_cases hst : s < (t : ℝ)
    · have hst' := (Real.toNNReal_lt_toNNReal_iff (NNReal.coe_pos.mpr ht)).mpr hst
      rw [Real.toNNReal_coe] at hst'
      simp only [futureInf_eq_before_ancestor f hst'
        (le_add_right le_rfl) hr, he]
    · simp only [hst, (he.not.mp hst), false_and, and_false]
  rw [hv] at hs
  change heightApprox ε f (t + r) - heightApprox ε (DLoc.shift t f) r =
    heightApprox ε f t at hs
  linarith only [hs]

/-- Continuous heights add on any restart window whose infimum stays above the left limit. -/
theorem heightLoc_add_of_leftLim_le (θ : ℝ) (f : DLoc) {t d : ℝ≥0}
    (ht : 0 < t) (hd : 0 < d)
    (ha : Function.leftLim f.1 t ≤ futureInf f (t + d) t)
    (hc : Tendsto (fun k => heightApprox (supEps θ k) f t) atTop (𝓝 (height θ f t)))
    (hf : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun k => heightApprox (supEps θ k) f s.toNNReal) atTop
        (𝓝 (heightLoc θ f s.toNNReal)))
    (hg : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun k => heightApprox (supEps θ k) (DLoc.shift t f) s.toNNReal) atTop
        (𝓝 (heightLoc θ (DLoc.shift t f) s.toNNReal))) :
    ∀ r : ℝ≥0, r ≤ d →
      heightLoc θ f (t + r) = height θ f t + heightLoc θ (DLoc.shift t f) r := by
  have he : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), s < (d : ℝ) →
      heightLoc θ f (t + s.toNNReal) =
        height θ f t + heightLoc θ (DLoc.shift t f) s.toNNReal := by
    filter_upwards [ae_positive_translate hf t, hg, ae_restrict_mem measurableSet_Ioi]
      with s hs hg hs0
    intro hsd
    have hs0' : 0 ≤ s := le_of_lt hs0
    have hadd : ((t : ℝ) + s).toNNReal = t + s.toNNReal := by
      exact (Real.toNNReal_add t.2 hs0').trans
        (congrArg (fun x : ℝ≥0 => x + s.toNNReal) Real.toNNReal_coe)
    change Tendsto (fun k => heightApprox (supEps θ k) f ((t : ℝ) + s).toNNReal)
      atTop (𝓝 (heightLoc θ f ((t : ℝ) + s).toNNReal)) at hs
    rw [hadd] at hs
    have hsd' := Real.toNNReal_le_iff_le_coe.mpr hsd.le
    have hancestor : Function.leftLim f.1 t ≤ futureInf f (t + s.toNNReal) t := by
      have hts : t ≤ t + s.toNNReal := le_add_right le_rfl
      have hsplit := futureInf_split f hts (add_le_add_right hsd' t)
      rw [hsplit] at ha
      exact ha.trans (min_le_left _ _)
    have hlim := (tendsto_congr (fun k =>
      heightApprox_add_of_leftLim_le (supEps θ k) f ht hancestor)).mpr (hc.add hg)
    exact tendsto_nhds_unique hs hlim
  have hleft : Continuous (fun s : ℝ => heightLoc θ f (t + s.toNNReal)) :=
    (continuous_heightLoc θ f).comp (continuous_const.add continuous_real_toNNReal)
  have hright : Continuous (fun s : ℝ => height θ f t +
      heightLoc θ (DLoc.shift t f) s.toNNReal) :=
    continuous_const.add ((continuous_heightLoc θ _).comp continuous_real_toNNReal)
  have hsub : Ioo (0 : ℝ) (d : ℝ) ⊆ Ioi 0 := Ioo_subset_Ioi_self
  have hi : ∀ᵐ s : ℝ ∂volume.restrict (Ioo 0 (d : ℝ)),
      heightLoc θ f (t + s.toNNReal) =
        height θ f t + heightLoc θ (DLoc.shift t f) s.toNNReal := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he,
      ae_restrict_mem measurableSet_Ioo] with s hs hsd using hs hsd.2
  intro r hr
  have hm : (r : ℝ) ∈ Icc 0 (d : ℝ) := ⟨r.2, NNReal.coe_le_coe.mpr hr⟩
  simpa only [Real.toNNReal_coe] using
    eqOn_Icc_of_ae_eq_Ioo (NNReal.coe_pos.mpr hd) hleft hright hi hm

/-- Strong Markov transports an almost-sure path property at a finite stopping time. -/
theorem ae_shiftAt_of_ae {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {τ : DLoc → ℝ≥0∞} (hτ : IsStoppingTime DLoc.filtration τ)
    {P : DLoc → Prop} (hP : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), P f) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), τ f < ⊤ → P (DLoc.shiftAt τ f) := by
  let μ : Measure DLoc := stableLocalLaw θ
  let S : Set DLoc := {f | τ f < ⊤}
  have hs : MeasurableSet S :=
    hτ.measurableSpace_le _ (DLoc.measurableSet_lt_top_stopped hτ)
  apply (ae_restrict_iff' hs).mp
  apply ae_of_ae_map (DLoc.measurable_shiftAt hτ).aemeasurable
  rw [map_shiftAt_restrict_stableLocalLaw hθ hτ]
  exact Measure.ae_smul_measure hP _

end BGW.StableTrees.ExcursionHeightJumpClasses
