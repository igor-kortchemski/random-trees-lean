/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.ExchangeableBlockBridge
public import BGW.StableTrees.BridgeProjectiveClose
public import BGW.StableTrees.UnitExcursionLawBasic
import BGW.StableTrees.ExcursionLocalTransfer

/-! # Window probabilities for parameter-one stable bridges -/

open BGW.Skorokhod BGW.StableTrees MeasureTheory Filter Set Topology
open scoped Topology ENNReal

namespace BGW.Looptrees.ParameterOneAuxWindow

private theorem cyclicShift_mem_bridgeWindowEvent (f : D 1 ℝ) (v : unitInterval)
    {ε a : ℝ} (ha : 0 < a) (hε : 2 * a ≤ ε)
    (hv : a ≤ (v : ℝ)) (hv' : (v : ℝ) ≤ 1 - a) (hpin : f 1 = f 0)
    (hf : ∀ t : unitInterval, a ≤ (t : ℝ) → |f t - (1 - (t : ℝ))| ≤ ε / 2) :
    excursionCyclicShift v f ∈ bridgeWindowEvent ε := by
  let u : unitInterval := ⟨1 - (v : ℝ) - a, by linarith, by linarith [v.2.1]⟩
  have hu : (u : ℝ) = 1 - (v : ℝ) - a := rfl
  have hfv := abs_le.mp (hf v hv)
  refine ⟨u, ?_, ?_⟩
  · intro t ht
    have hbefore : (v : ℝ) + t ≤ 1 := by linarith
    rw [excursionCyclicShift_apply_of_add_le f hbefore]
    let s : unitInterval := ⟨(v : ℝ) + t, add_nonneg v.2.1 t.2.1, hbefore⟩
    have hs : (s : ℝ) = (v : ℝ) + t := rfl
    have hfs := abs_le.mp (hf s (by linarith [t.2.1]))
    change |f s - f v + (t : ℝ)| ≤ ε
    exact abs_le.mpr ⟨by linarith [hfs.1, hfv.2], by linarith [hfs.2, hfv.1]⟩
  · intro t ht
    have hafter : 1 < (v : ℝ) + t := by linarith
    rw [excursionCyclicShift_apply_of_one_lt_add f hafter]
    let s : unitInterval := ⟨(v : ℝ) + t - 1, by linarith, by linarith [v.2.2, t.2.2]⟩
    have hs : (s : ℝ) = (v : ℝ) + t - 1 := rfl
    have hfs := abs_le.mp (hf s (by linarith))
    change |f s + f 1 - f v - f 0 - (1 - (t : ℝ))| ≤ ε
    rw [hpin]
    exact abs_le.mpr ⟨by linarith [hfs.1, hfv.2], by linarith [hfs.2, hfv.1]⟩

private theorem volumeReal_endpointCutoffs_le {a : ℝ} (ha : 0 ≤ a) :
    (volume : Measure unitInterval).real {v | (v : ℝ) < a ∨ 1 - a < (v : ℝ)} ≤ 2 * a := by
  rw [measureReal_def, unitInterval.volume_apply]
  have hsub : Subtype.val '' {v : unitInterval | (v : ℝ) < a ∨ 1 - a < (v : ℝ)} ⊆
      Ico (0 : ℝ) a ∪ Ioc (1 - a) 1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact hv.imp (fun h => ⟨v.2.1, h⟩) (fun h => ⟨h, v.2.2⟩)
  have hfinite : volume (Ico (0 : ℝ) a ∪ Ioc (1 - a) 1) ≠ ∞ :=
    ((measure_union_le _ _).trans_lt (by simp [Real.volume_Ico, Real.volume_Ioc])).ne
  refine (ENNReal.toReal_mono hfinite (measure_mono hsub)).trans ?_
  calc
    (volume (Ico (0 : ℝ) a ∪ Ioc (1 - a) 1)).toReal ≤
        (volume (Ico (0 : ℝ) a)).toReal + (volume (Ioc (1 - a) 1)).toReal :=
      measureReal_union_le _ _
    _ = 2 * a := by
      simp [Real.volume_Ico, Real.volume_Ioc, ENNReal.toReal_ofReal ha, two_mul]

private theorem measureReal_bridgeWindow_lower {θ ε a : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (ha : 0 < a) (hε : 2 * a ≤ ε) :
    1 ≤ (stableBridgeLaw θ : Measure (D 1 ℝ)).real (bridgeWindowEvent ε) +
      (levyExcLaw θ : Measure (D 1 ℝ)).real
        {f | ∃ t : unitInterval, a ≤ (t : ℝ) ∧ ε / 2 < |f t - (1 - (t : ℝ))|} +
      2 * a := by
  let ν : Measure (D 1 ℝ) := levyExcLaw θ
  let μ := ν.prod (volume : Measure unitInterval)
  let S : D 1 ℝ × unitInterval → D 1 ℝ := fun p => excursionCyclicShift p.2 p.1
  let W := S ⁻¹' bridgeWindowEvent ε
  let A : Set (D 1 ℝ) :=
    {f | ∃ t : unitInterval, a ≤ (t : ℝ) ∧ ε / 2 < |f t - (1 - (t : ℝ))|}
  let V : Set unitInterval := {v | (v : ℝ) < a ∨ 1 - a < (v : ℝ)}
  have hpin : ∀ᵐ p ∂μ, p.1 (1 : unitInterval) = p.1 (0 : unitInterval) := by
    apply ae_of_ae_map (p := fun f : D 1 ℝ => f 1 = f 0) measurable_fst.aemeasurable
    rw [show μ.map Prod.fst = ν from measurePreserving_fst.map_eq]
    exact (levyExcLaw_endpoints_pos hθ).mono fun _ hf => hf.2.2.1.trans hf.1.symm
  have hcover : (univ : Set (D 1 ℝ × unitInterval)) =ᵐ[μ]
      W ∪ (A ×ˢ univ) ∪ (univ ×ˢ V) := by
    filter_upwards [hpin] with p hp
    apply propext
    change p ∈ (univ : Set (D 1 ℝ × unitInterval)) ↔
      (p ∈ W ∨ p ∈ (A ×ˢ univ)) ∨ p ∈ (univ ×ˢ V)
    refine ⟨fun _ => ?_, fun _ => mem_univ _⟩
    by_cases hf : p.1 ∈ A
    · exact Or.inl (Or.inr ⟨hf, mem_univ _⟩)
    by_cases hv : p.2 ∈ V
    · exact Or.inr ⟨mem_univ _, hv⟩
    exact Or.inl (Or.inl (cyclicShift_mem_bridgeWindowEvent p.1 p.2 ha hε
      (le_of_not_gt fun h => hv (Or.inl h)) (le_of_not_gt fun h => hv (Or.inr h)) hp
      (fun t ht => le_of_not_gt fun h => hf ⟨t, ht, h⟩)))
  have hW : μ.real W ≤ (stableBridgeLaw θ : Measure (D 1 ℝ)).real (bridgeWindowEvent ε) := by
    rw [← map_excursionCyclicShift_levyExcLaw_prod hθ]
    exact ENNReal.toReal_mono (measure_ne_top
      (μ.map S) _) (Measure.le_map_apply measurable_excursionCyclicShift_uncurry.aemeasurable _)
  calc
    1 = μ.real (W ∪ (A ×ˢ univ) ∪ (univ ×ˢ V)) := by
      rw [measureReal_def, ← measure_congr hcover, measure_univ, ENNReal.toReal_one]
    _ ≤ (μ.real W + μ.real (A ×ˢ univ)) + μ.real (univ ×ˢ V) :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ _ := by
      rw [show μ.real (A ×ˢ univ) = ν.real A by
        simp [μ, measureReal_def],
        show μ.real (univ ×ˢ V) = (volume : Measure unitInterval).real V by
          simp [μ, measureReal_def]]
      exact add_le_add (add_le_add hW le_rfl) (volumeReal_endpointCutoffs_le ha.le)

/-- The cutoff can be arbitrarily small independently of the fixed window width. -/
private theorem tendsto_stableBridgeLaw_window_at_one_of_pointwise_tail
    (htail : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ e > 0,
      Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real
        {f | ∃ t : unitInterval, a ≤ (t : ℝ) ∧ e < |f t - (1 - (t : ℝ))|})
        (𝓝[>] (1 : ℝ)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun θ => (stableBridgeLaw θ : Measure (D 1 ℝ)).real (bridgeWindowEvent ε))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  let a := min (1 / 2) (min (ε / 2) (r / 4))
  have ha : 0 < a := lt_min (by norm_num) (lt_min (half_pos hε) (by positivity))
  have ha1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hab : a ≤ min (ε / 2) (r / 4) := min_le_right _ _
  have haε : 2 * a ≤ ε := by linarith [(le_min_iff.mp hab).1]
  have har : 2 * a ≤ r / 2 := by linarith [(le_min_iff.mp hab).2]
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds,
    (htail a ⟨ha, ha1⟩ (ε / 2) (half_pos hε)).eventually_lt_const (half_pos hr)]
    with θ hθ hθ' hA
  have hb := measureReal_bridgeWindow_lower ⟨hθ, hθ'.le⟩ ha haε
  have hle : (stableBridgeLaw θ : Measure (D 1 ℝ)).real (bridgeWindowEvent ε) ≤ 1 :=
    measureReal_le_one
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

private theorem excursionTail_eq_uniformErrorTail {a e : ℝ} (he : 0 < e) :
    {f : D 1 ℝ | ∃ t : unitInterval, a ≤ (t : ℝ) ∧ e < |f t - (1 - (t : ℝ))|} =
    {f : D 1 ℝ | e < ⨆ t : unitInterval,
      if a ≤ (t : ℝ) then |f t - (1 - (t : ℝ))| else 0} := by
  ext f
  let F (t : unitInterval) := if a ≤ (t : ℝ) then |f t - (1 - (t : ℝ))| else 0
  have hF : BddAbove (range F) := by
    obtain ⟨C, hC⟩ := (isBounded_range f).exists_norm_le
    refine ⟨C + 1, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hw : |f t| ≤ C := by simpa only [Real.norm_eq_abs] using hC (f t) ⟨t, rfl⟩
    have hs : |1 - (t : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.2)]
      linarith [t.2.1]
    by_cases ht : a ≤ (t : ℝ)
    · simpa [F, ht] using (abs_sub (f t) (1 - (t : ℝ))).trans (add_le_add hw hs)
    · have hC0 := (abs_nonneg _).trans hw
      simp [F, ht, show 0 ≤ C + 1 by linarith]
  change (∃ t : unitInterval, a ≤ (t : ℝ) ∧ e < |f t - (1 - (t : ℝ))|) ↔ e < ⨆ t, F t
  rw [lt_ciSup_iff hF]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, by simpa [F, ht] using h⟩
  · rintro ⟨t, ht⟩
    by_cases h : a ≤ (t : ℝ)
    · exact ⟨t, h, by simpa [F, h] using ht⟩
    · have hneg : e < 0 := by simpa [F, h] using ht
      exact (not_lt_of_ge he.le hneg).elim

/-- The bridge meets the inclusive window with asymptotic probability one. -/
public theorem tendsto_stableBridgeLaw_window_at_one
    (htail : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ e > 0,
      Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)).real
        {f | e < ⨆ t : unitInterval, if a ≤ (t : ℝ) then |f t - (1 - (t : ℝ))| else 0})
        (𝓝[>] (1 : ℝ)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun θ => (stableBridgeLaw θ : Measure (D 1 ℝ)).real (bridgeWindowEvent ε))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  apply tendsto_stableBridgeLaw_window_at_one_of_pointwise_tail _ hε
  intro a ha e he
  rw [excursionTail_eq_uniformErrorTail he]
  exact htail a ha e he

end BGW.Looptrees.ParameterOneAuxWindow
