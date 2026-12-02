/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExcursionHeightJumpClassesAuxFresh
import BGW.StableTrees.ExhaustionBasic
import BGW.StableTrees.HeightBridgesErasedClock
public import BGW.StableTrees.HeightContinuityKolmogorov
import BGW.Probability.Stieltjes

/-!
# Extending fresh height translation to arbitrary horizons

On a fixed window, restricted source measures increase as the enclosing horizon
decreases. Right continuity recovers the full source mass in the limit. As
soon as a restricted fresh source has positive mass, its height translation
determines the common offset at all closer horizons.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod
open BGW.Probability (stieltjes_min_restrict_le)

namespace BGW.StableTrees.ExcursionHeightJumpClasses

private noncomputable def sourceOn (f : DLoc) (b Q : ℝ≥0) : Measure ℝ :=
  (explorationStieltjes f Q).measure.restrict (Ioc 0 (b : ℝ))

private theorem sourceOn_antitone (f : DLoc) {b Q R : ℝ≥0} (hb : b ≤ Q) (hQR : Q ≤ R) :
    sourceOn f b R ≤ sourceOn f b Q := by
  apply stieltjes_min_restrict_le b.2 (c := futureInf f R Q)
  intro x hx
  have hxQ := (Real.toNNReal_le_iff_le_coe.mpr hx.2).trans hb
  simpa only [explorationStieltjes, dite_eq_left (explorationStieltjes_spec f _), futureInfFun]
    using futureInf_split f hxQ hQR

private theorem tendsto_futureInf_of_le (f : DLoc) {s b : ℝ≥0} (hs : s ≤ b)
    {Q : ℕ → ℝ≥0} (hb : ∀ n, b ≤ Q n) (hQ : Tendsto Q atTop (𝓝 b)) :
    Tendsto (fun n => futureInf f (Q n) s) atTop (𝓝 (futureInf f b s)) := by
  have hsplit (n : ℕ) :
      futureInf f (Q n) s = min (futureInf f b s) (futureInf f (Q n) b) :=
    futureInf_split f hs (hb n)
  have hfb : Tendsto (fun n => futureInf f (Q n) b) atTop (𝓝 (f.1 b)) := by
    apply tendsto_order.mpr
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨d, hcd, hdb⟩ := exists_between hc
      have hnear := (f.2.isRightContinuous b).eventually (eventually_gt_nhds hdb)
      obtain ⟨v, hbv, hv⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one b)).mp hnear
      filter_upwards [hQ.eventually (eventually_lt_nhds hbv)] with n hn
      apply hcd.trans_le
      let : Nonempty (Icc (min b (Q n)) (Q n)) := ⟨⟨Q n, min_le_right _ _, le_rfl⟩⟩
      apply le_ciInf
      intro u
      have hbu : b ≤ (u : ℝ≥0) := by simpa only [min_eq_left (hb n)] using u.2.1
      rcases hbu.eq_or_lt with h | h
      · rw [← h]
        exact hdb.le
      · exact (hv ⟨h, u.2.2.trans_lt hn⟩).le
    · intro c hc
      exact Eventually.of_forall fun n =>
        (futureInf_le_eval f (Q n) b b ⟨min_le_left _ _, hb n⟩).trans_lt hc
  have hle := futureInf_le_eval f b s b ⟨min_le_right _ _, le_rfl⟩
  have hm := (tendsto_const_nhds (x := futureInf f b s)).min hfb
  rw [min_eq_left hle] at hm
  exact (tendsto_congr hsplit).mpr hm

private theorem tendsto_sourceOn_total (f : DLoc) {b T : ℝ≥0} (hb : b ≤ T)
    {Q : ℕ → ℝ≥0} (hTQ : ∀ n, T ≤ Q n) (hQ : Tendsto Q atTop (𝓝 T)) :
    Tendsto (fun n => sourceOn f b (Q n) univ) atTop (𝓝 (sourceOn f b T univ)) := by
  have he (v : ℝ≥0) :
      sourceOn f b v univ = ENNReal.ofReal (futureInf f v b - futureInf f v 0) := by
    rw [sourceOn, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    simp only [explorationStieltjes, dite_eq_left (explorationStieltjes_spec f _),
      futureInfFun, Real.toNNReal_zero, Real.toNNReal_coe]
  simp only [he]
  exact ENNReal.tendsto_ofReal
    ((tendsto_futureInf_of_le f hb hTQ hQ).sub (tendsto_futureInf_of_le f zero_le hTQ hQ))

private theorem measure_zero_of_eventually_zero {μ : Measure ℝ}
    {ν : ℕ → Measure ℝ} (hμ : μ univ ≠ ⊤) (hle : ∀ n, ν n ≤ μ)
    (hlim : Tendsto (fun n => ν n univ) atTop (𝓝 (μ univ))) {B : Set ℝ}
    (hB : MeasurableSet B) (hz : ∀ᶠ n in atTop, ν n B = 0) : μ B = 0 := by
  have hh : μ univ ≤ μ Bᶜ := by
    apply le_of_tendsto hlim
    filter_upwards [hz] with n hn
    have hp := measure_add_measure_compl (μ := ν n) hB
    rw [hn, zero_add] at hp
    rw [← hp]
    exact hle n _
  have hfin : μ Bᶜ ≠ ⊤ := ne_top_of_le_ne_top hμ (measure_mono (subset_univ _))
  simpa only [compl_compl, tsub_eq_zero_of_le hh] using measure_compl hB.compl hfin

private theorem sourceOn_total_ne_top (f : DLoc) (b Q : ℝ≥0) :
    sourceOn f b Q univ ≠ ⊤ := by
  rw [sourceOn, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
  exact ENNReal.ofReal_ne_top

private theorem topHeight_mono_of_tail_zero {μ ν : Measure ℝ≥0} (h : μ ≤ ν)
    {R : ℝ≥0} (hR : ν (Ioi R) = 0) : topHeight μ ≤ topHeight ν := by
  apply csSup_le'
  intro x hx
  have hν : ∀ ε : ℝ, 0 < ε → 0 < ν (Metric.ball x ε) :=
    fun ε hε => (hx ε hε).trans_le (h _)
  exact le_csSup ⟨R, fun _ hy => support_le_of_mass_above_zero hR hy⟩ hν

private theorem eq_topHeight_of_eventually_const {μ : Measure ℝ} {ν : ℕ → Measure ℝ}
    (hμ : μ univ ≠ ⊤) (hle : ∀ n, ν n ≤ μ)
    (hlim : Tendsto (fun n => ν n univ) atTop (𝓝 (μ univ)))
    {A : ℝ → ℝ≥0} (hA : Measurable A) {R K : ℝ≥0} (hR : (μ.map A) (Ioi R) = 0)
    (hK : ∀ᶠ n in atTop, topHeight ((ν n).map A) = K) :
    topHeight (μ.map A) = K := by
  have hleMap (n : ℕ) : (ν n).map A ≤ μ.map A := Measure.map_mono (hle n) hA
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    have htail : (μ.map A) (Ioi b) = 0 := by
      rw [Measure.map_apply hA measurableSet_Ioi]
      apply measure_zero_of_eventually_zero hμ hle hlim (hA measurableSet_Ioi)
      filter_upwards [hK] with n hn
      rw [← Measure.map_apply hA measurableSet_Ioi]
      exact measure_Ioi_eq_zero_of_topHeight_lt
        (le_antisymm ((hleMap n) _ |>.trans_eq hR) zero_le) (hn ▸ hb)
    exact csSup_le' fun _ hx => support_le_of_mass_above_zero htail hx
  · obtain ⟨n, hn⟩ := hK.exists
    exact hn.ge.trans (topHeight_mono_of_tail_zero (hleMap n) hR)

/-- Rational-horizon fresh height translation extends to every positive age. -/
theorem fresh_source_all_ages (θ : ℝ) (f : DLoc) (t : ℝ≥0)
    (hQ : ∀ q : ℚ, t < (q : ℝ).toNNReal →
      let r := (q : ℝ).toNNReal - t
      let ρ := ((explorationStieltjes f (t + r)).measure.restrict (Ioc 0 (t : ℝ))).map
        (fun x : ℝ => (height θ f x.toNNReal).toNNReal)
      ∀ᵐ x ∂((explorationStieltjes (DLoc.shift t f) r).measure.restrict (Ioc 0 (r : ℝ))),
        (height θ f (((t : ℝ) + x).toNNReal)).toNNReal =
          (height θ (DLoc.shift t f) x.toNNReal).toNNReal + topHeight ρ)
    {R : ℝ≥0} (hR : exploration θ f t (Ioi R) = 0) (r : ℝ≥0) :
    let ρ := ((explorationStieltjes f (t + r)).measure.restrict (Ioc 0 (t : ℝ))).map
        (fun x : ℝ => (height θ f x.toNNReal).toNNReal)
    ((explorationStieltjes f (t + r)).measure.restrict
      (Ioc (t : ℝ) ((t + r : ℝ≥0) : ℝ))).map
        (fun x => (height θ f x.toNNReal).toNNReal) =
      (exploration θ (DLoc.shift t f) r).map (fun h => h + topHeight ρ) := by
  let T := t + r
  let g := DLoc.shift t f
  let A := fun x : ℝ => (height θ f x.toNNReal).toNNReal
  let B := fun x : ℝ => (height θ f (((t : ℝ) + x).toNNReal)).toNNReal
  let C := fun x : ℝ => (height θ g x.toNNReal).toNNReal
  let μ := sourceOn g r r
  let ρ := (sourceOn f t T).map A
  have hA : Measurable A := measurable_exploration_heightMap θ f
  have hB : Measurable B := hA.comp (measurable_const.add measurable_id)
  have hC : Measurable C := measurable_exploration_heightMap θ g
  apply exploration_fresh_source_map
  change ∀ᵐ x ∂μ, B x = C x + topHeight ρ
  by_cases hμ : μ = 0
  · simp only [hμ, ae_zero, eventually_bot]
  have hμpos : 0 < μ univ := by
    exact pos_iff_ne_zero.mpr (fun hz => hμ (Measure.measure_univ_eq_zero.mp hz))
  obtain ⟨Q, hanti, hrat, hlim⟩ := dense_isRationalTime.exists_seq_strictAnti_tendsto T
  choose q hq using fun n => (hrat n).2
  have hTQ (n : ℕ) : T < Q n := (hrat n).1
  have hread (n : ℕ) : (q n : ℝ).toNNReal = Q n := by rw [hq n, Real.toNNReal_coe]
  let a := fun n => Q n - t
  have hsum (n : ℕ) : t + a n = Q n := add_tsub_cancel_of_le
    ((show t ≤ T from le_add_right le_rfl).trans (hTQ n).le)
  have hra (n : ℕ) : r ≤ a n := by
    have hh := tsub_le_tsub_right (hTQ n).le t
    simpa only [T, add_tsub_cancel_left] using hh
  have ha : Tendsto a atTop (𝓝 r) := by
    simpa only [a, T, add_tsub_cancel_left] using hlim.sub (tendsto_const_nhds (x := t))
  let ν := fun n => sourceOn g r (a n)
  let K := fun n => topHeight ((sourceOn f t (Q n)).map A)
  have hle (n : ℕ) : ν n ≤ μ := sourceOn_antitone g le_rfl (hra n)
  have hνlim : Tendsto (fun n => ν n univ) atTop (𝓝 (μ univ)) :=
    tendsto_sourceOn_total g le_rfl hra ha
  have hn (n : ℕ) : ∀ᵐ x ∂ν n, B x = C x + K n := by
    have hh := hQ (q n)
    rw [hread n] at hh
    specialize hh ((show t ≤ T from le_add_right le_rfl).trans_lt (hTQ n))
    change ∀ᵐ x ∂sourceOn g (a n) (a n),
      B x = C x + topHeight ((sourceOn f t (t + a n)).map A) at hh
    rw [hsum n] at hh
    exact hh.filter_mono (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right
      (NNReal.coe_le_coe.mpr (hra n)))))
  obtain ⟨n₀, hn₀⟩ := (hνlim.eventually (eventually_gt_nhds hμpos)).exists
  have hconst : ∀ᶠ n in atTop, K n = K n₀ := by
    filter_upwards [eventually_ge_atTop n₀] with n hn'
    have hnn : ν n₀ ≤ ν n := sourceOn_antitone g (hra n)
      (tsub_le_tsub_right (hanti.antitone hn') t)
    have : (ae (ν n₀)).NeBot := ae_neBot.2 (fun hz => (ne_of_gt hn₀)
      (by rw [hz]; exact rfl))
    obtain ⟨x, hx₀, hx⟩ := ((hn n₀).and ((hn n).filter_mono (ae_mono hnn))).exists
    exact add_left_cancel (hx.symm.trans hx₀)
  have hρR : ρ (Ioi R) = 0 := by
    exact le_antisymm
      ((Measure.map_mono (sourceOn_antitone f le_rfl (show t ≤ T from le_add_right le_rfl))
        hA _).trans_eq hR) zero_le
  have htop : topHeight ρ = K n₀ := eq_topHeight_of_eventually_const
    (sourceOn_total_ne_top f t T)
    (fun n => sourceOn_antitone f (show t ≤ T from le_add_right le_rfl) (hTQ n).le)
    (tendsto_sourceOn_total f (show t ≤ T from le_add_right le_rfl)
      (fun n => (hTQ n).le) hlim) hA hρR hconst
  rw [htop]
  have hz : μ {x | B x ≠ C x + K n₀} = 0 := by
    apply measure_zero_of_eventually_zero (sourceOn_total_ne_top g r r) hle hνlim
      ((measurableSet_eq_fun hB (hC.add_const _)).compl)
    filter_upwards [hconst] with n he
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hn n] with x hx
    change ¬(B x ≠ C x + K n₀)
    rw [← he]
    exact not_not.mpr hx
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
  exact not_not.mp hx

/-- The exploration at every horizon is carried below the continuous height. -/
theorem ae_exploration_above_heightLoc_all {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ T : ℝ≥0,
      exploration θ f T (Ioi (heightLoc θ f T).toNNReal) = 0 := by
  have hrat (q : ℚ) : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      exploration θ f (q : ℝ).toNNReal
        (Ioi (heightLoc θ f (q : ℝ).toNNReal).toNNReal) = 0 := by
    filter_upwards [ae_exploration_above_height hθ (q : ℝ).toNNReal,
      ae_heightLoc_eq_height hθ (q : ℝ).toNNReal] with f hf he
    rw [he]
    exact hf
  filter_upwards [ae_all_iff.mpr hrat] with f hf
  intro T
  let H := (heightLoc θ f T).toNNReal
  let A := fun x : ℝ => (height θ f x.toNNReal).toNNReal
  have hA : Measurable A := measurable_exploration_heightMap θ f
  obtain ⟨Q, _, hQ, hlim⟩ := dense_isRationalTime.exists_seq_strictAnti_tendsto T
  have hTQ (n : ℕ) : T ≤ Q n := (hQ n).1.le
  have hzero (b : ℝ≥0) (hb : H < b) : exploration θ f T (Ioi b) = 0 := by
    rw [exploration, Measure.map_apply hA measurableSet_Ioi]
    apply measure_zero_of_eventually_zero (sourceOn_total_ne_top f T T)
      (fun n => sourceOn_antitone f le_rfl (hTQ n))
      (tendsto_sourceOn_total f le_rfl hTQ hlim) (hA measurableSet_Ioi)
    have hcont : Tendsto (fun s => (heightLoc θ f s).toNNReal) (𝓝 T) (𝓝 H) :=
      (continuous_real_toNNReal.comp (continuous_heightLoc θ f)).continuousAt
    filter_upwards [(hcont.comp hlim).eventually (eventually_lt_nhds hb)] with n hn
    obtain ⟨q, hq⟩ := (hQ n).2
    have hread : (q : ℝ).toNNReal = Q n := by rw [hq, Real.toNNReal_coe]
    have hz := hf q
    rw [hread, exploration, Measure.map_apply hA measurableSet_Ioi] at hz
    have hle : sourceOn f T (Q n) ≤ sourceOn f (Q n) (Q n) :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (hTQ n)))
    exact le_antisymm ((hle _).trans (measure_mono_null (preimage_mono
      (Ioi_subset_Ioi (le_of_lt hn))) hz).le) zero_le
  let d : ℕ → ℝ≥0 := fun n => H + 1 / (n + 1 : ℝ≥0)
  have hd (n : ℕ) : H < d n := lt_add_of_pos_right _ (by positivity)
  have hdt : Tendsto d atTop (𝓝 H) := by
    simpa only [d, add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have he : Ioi H = ⋃ n, Ioi (d n) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    exact ⟨fun hx => (hdt.eventually (eventually_lt_nhds hx)).exists,
      fun ⟨n, hx⟩ => (hd n).trans hx⟩
  change exploration θ f T (Ioi H) = 0
  rw [he]
  exact measure_iUnion_null (fun n => hzero (d n) (hd n))

end BGW.StableTrees.ExcursionHeightJumpClasses
