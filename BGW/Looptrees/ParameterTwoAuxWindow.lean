/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StraddlingExcursionLaw
import BGW.Probability.NNReal
import BGW.StableTrees.StableExcursionSupport
import BGW.StableTrees.StableContinuousMinimum
import BGW.StableTrees.StableProcessBrownian
import BGW.Skorokhod.ContinuousEmbedding
import Mathlib.Data.NNRat.Encodable

/-! # Moving straddling windows at the Brownian endpoint -/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees BGW.ContinuumTrees

namespace BGW.Looptrees.LooptreeBrownianLimit

private noncomputable def windowError (f g : DLoc) (T : ℝ≥0) : ℝ :=
  ⨆ t : Icc (0 : ℝ) (T : ℝ), dist (DLoc.restrict T f t) (DLoc.restrict T g t)

private theorem dist_eval_le_windowError (f g : DLoc) {T t : ℝ≥0} (ht : t ≤ T) :
    dist (f.1 t) (g.1 t) ≤ windowError f g T := by
  apply le_ciSup (bddAbove_range_dist (DLoc.restrict T f) (DLoc.restrict T g) (OrderIso.refl _))
    ⟨(t : ℝ), t.2, ht⟩

private theorem tendsto_eval_moving {X : ℕ → DLoc} {Y : DLoc} {T : ℝ≥0}
    (hXY : Tendsto (fun n => windowError (X n) Y T) atTop (𝓝 0))
    (hY : Continuous (DLoc.restrict T Y)) {t : ℕ → ℝ≥0} {s : ℝ≥0}
    (ht : Tendsto t atTop (𝓝 s)) (htT : ∀ᶠ n in atTop, t n ≤ T) (hsT : s ≤ T) :
    Tendsto (fun n => (X n).1 (t n)) atTop (𝓝 (Y.1 s)) := by
  let v (t : ℝ≥0) : Icc (0 : ℝ) (T : ℝ) :=
    ⟨(min t T : ℝ≥0), (min t T).2, min_le_right _ _⟩
  have hv : Continuous v :=
    (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).subtype_mk _
  have hvY : Tendsto (fun n => Y.1 (t n)) atTop (𝓝 (Y.1 s)) := by
    have hc := (hY.comp hv).continuousAt.tendsto.comp ht
    have he (t : ℝ≥0) (h : t ≤ T) : DLoc.restrict T Y (v t) = Y.1 t := by
      change Y.1 (min t T) = Y.1 t
      rw [min_eq_left h]
    change Tendsto (fun n => DLoc.restrict T Y (v (t n))) atTop
      (𝓝 (DLoc.restrict T Y (v s))) at hc
    rw [he s hsT] at hc
    exact hc.congr' (htT.mono fun n hn => he _ hn)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [htT, Metric.tendsto_nhds.mp hXY (ε / 2) (by positivity),
    Metric.tendsto_nhds.mp hvY (ε / 2) (by positivity)] with n hn herr hYlim
  have he : windowError (X n) Y T < ε / 2 :=
    lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using herr)
  calc
    dist ((X n).1 (t n)) (Y.1 s) ≤
        dist ((X n).1 (t n)) (Y.1 (t n)) + dist (Y.1 (t n)) (Y.1 s) := dist_triangle _ _ _
    _ < ε := by linarith [dist_eval_le_windowError (X n) Y hn]

private theorem ae_window_spec {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      let g := straddleStart 1 f
      let d := straddleEnd 1 f
      g < 1 ∧ 1 < d ∧ f.1 d = f.1 g ∧
        (∀ s ≤ (1 : ℝ≥0), f.1 g ≤ f.1 s) ∧
        ∀ s, 1 ≤ s → s < d → f.1 g < f.1 s := by
  filter_upwards [ae_straddle_spec hθ (show (0 : ℝ≥0) < 1 by simp),
    ae_isExcursionInterval_of_jump hθ, ae_leftLim_le_stableLocalLaw hθ,
    ae_eval_zero_stableLocalLaw hθ] with f hs hi hn hz
  have h : IsExcursionInterval f (straddleStart 1 f) (straddleEnd 1 f) := hi _ hs.1
  have hg : f.1 (straddleStart 1 f) = runningInfLoc f (straddleStart 1 f) :=
    sub_eq_zero.mp (by simpa only [reflectedFrom_zero_apply hz] using h.2.2.2.1)
  have hconst (s : ℝ≥0) (hgs : straddleStart 1 f ≤ s) (hsd : s ≤ straddleEnd 1 f) :=
    runningInfLoc_const_of_isExcursionInterval hn hz h hgs hsd
  refine ⟨hs.2.1, hs.2.2.1, hs.2.2.2.2.1.2.1, ?_, ?_⟩
  · intro s hs'
    rw [hg, ← hconst 1 hs.2.1.le hs.2.2.1.le]
    exact runningInfLoc_le_eval f 1 ⟨s, hs'⟩
  · intro s hs' hsd
    have hp := h.2.1 s (hs.2.1.trans_le hs') hsd
    rw [reflectedFrom_zero_apply hz] at hp
    rw [hconst s (hs.2.1.le.trans hs') hsd.le, ← hg] at hp
    exact sub_pos.mp hp

private theorem ae_restrict_continuous_two {R : ℝ≥0} (hR : 0 < R) :
    ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc), Continuous (DLoc.restrict R f) := by
  have h := ae_mem_range_ofContinuous_stableProcessLaw_two (show (0 : ℝ) < R from hR)
  rw [← map_restrict_stableLocalLaw (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2) hR] at h
  filter_upwards [ae_of_ae_map (DLoc.measurable_restrict R).aemeasurable h] with f hf
  obtain ⟨e, he⟩ := hf
  rw [← he]
  exact e.continuous

private theorem ae_unique_window_minimum_two {R : ℝ≥0} (hR : 0 < R) :
    ∀ᵐ f ∂(stableLocalLaw 2 : Measure DLoc),
      ∀ s t : ℝ≥0, s ≤ R → t ≤ R →
        (∀ u ≤ R, f.1 s ≤ f.1 u) → (∀ u ≤ R, f.1 t ≤ f.1 u) → s = t := by
  have h₂ : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hm := stableProcessLaw_ae_unique_continuous_minimum h₂ (show (0 : ℝ) < R from hR)
  rw [← map_restrict_stableLocalLaw h₂ hR] at hm
  filter_upwards [ae_of_ae_map (DLoc.measurable_restrict R).aemeasurable hm,
    ae_restrict_continuous_two hR] with f hf hc s t hs ht hfs hft
  obtain ⟨g, _, _, _, _, huniq⟩ := hf
  have hmem (a : ℝ≥0) (ha : a ≤ R) (hfa : ∀ u ≤ R, f.1 a ≤ f.1 u) :
      (⟨(a : ℝ), a.2, ha⟩ : Icc (0 : ℝ) (R : ℝ)) = g := by
    let z : Icc (0 : ℝ) (R : ℝ) := ⟨a, a.2, ha⟩
    let : Nonempty (Icc (0 : ℝ) (R : ℝ)) := ⟨z⟩
    apply huniq z
    rw [hc.continuousAt.continuousWithinAt.leftLim_eq, min_self]
    apply le_antisymm
    · exact le_ciInf (fun u => hfa ⟨u, u.2.1⟩ u.2.2)
    · exact ciInf_le (bddBelow_runningInf_range f R |>.mono (by
        rintro _ ⟨u, rfl⟩
        exact ⟨⟨⟨u, u.2.1⟩, u.2.2⟩, rfl⟩)) z
  exact NNReal.coe_injective (congrArg (fun x : Icc (0 : ℝ) (R : ℝ) => (x : ℝ))
    ((hmem s hs hfs).trans (hmem t ht hft).symm))

private theorem ae_endpoint_convergence
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Ioo 1 2)
    {X : ℕ → unitInterval → DLoc} {Y : unitInterval → DLoc}
    (hXm : ∀ n, Measurable (X n)) (hYm : Measurable Y)
    (hXlaw : ∀ n, Measure.map (X n) (volume : Measure unitInterval) =
      (stableLocalLaw (q n) : Measure DLoc))
    (hYlaw : Measure.map Y (volume : Measure unitInterval) = (stableLocalLaw 2 : Measure DLoc))
    (hXY : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ T,
      Tendsto (fun n => windowError (X n ω) (Y ω) T) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => straddleStart 1 (X n ω)) atTop (𝓝 (straddleStart 1 (Y ω))) ∧
      Tendsto (fun n => straddleEnd 1 (X n ω)) atTop (𝓝 (straddleEnd 1 (Y ω))) ∧
      0 < straddleLife 1 (Y ω) := by
  have h₂ : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hXa := ae_all_iff.mpr fun n =>
    ae_of_ae_map (hXm n).aemeasurable (hXlaw n ▸ ae_window_spec ⟨(hq n).1, (hq n).2.le⟩)
  have hYa := ae_of_ae_map hYm.aemeasurable (hYlaw ▸ ae_window_spec h₂)
  have hYc := ae_of_ae_map hYm.aemeasurable (hYlaw ▸ ae_all_iff.mpr
    (fun n : ℕ => ae_restrict_continuous_two (R := (n : ℝ≥0) + 1) (by positivity)))
  have hYuniq := ae_of_ae_map hYm.aemeasurable (hYlaw ▸ ae_all_iff.mpr
    (fun r : {r : ℚ≥0 // 0 < r} =>
      ae_unique_window_minimum_two (R := (r.1 : ℝ≥0)) (by exact_mod_cast r.2)))
  filter_upwards [hXa, hYa, hYc, hYuniq, hXY] with ω hX hY hc hu hconv
  let g := straddleStart 1 (Y ω)
  let d := straddleEnd 1 (Y ω)
  let a (n : ℕ) := straddleStart 1 (X n ω)
  let b (n : ℕ) := straddleEnd 1 (X n ω)
  have hmoving {t : ℕ → ℝ≥0} {s R : ℝ≥0} (ht : Tendsto t atTop (𝓝 s))
      (htR : ∀ᶠ n in atTop, t n ≤ R) (hsR : s ≤ R) :
      Tendsto (fun n => (X n ω).1 (t n)) atTop (𝓝 ((Y ω).1 s)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (R : ℝ)
    have hNR : R ≤ (N : ℝ≥0) + 1 := by
      exact le_trans (by exact_mod_cast hN.le) (le_add_right le_rfl)
    exact tendsto_eval_moving (hconv _) (hc N) ht
      (htR.mono fun _ hn => hn.trans hNR) (hsR.trans hNR)
  have hfixed (s : ℝ≥0) : Tendsto (fun n => (X n ω).1 s) atTop (𝓝 ((Y ω).1 s)) :=
    hmoving (R := s) tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) le_rfl
  have ha : Tendsto a atTop (𝓝 g) := by
    apply tendsto_of_subseq_tendsto
    intro r hr
    obtain ⟨s, hs, p, hp, hsp⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).tendsto_subseq
      (x := a ∘ r) fun n => ⟨zero_le, (hX (r n)).1.le⟩
    have hc1 : Continuous (DLoc.restrict 1 (Y ω)) := by
      have hc0 := hc 0
      have h0 : ((0 : ℕ) : ℝ≥0) + 1 = 1 := by norm_num
      rw [h0] at hc0
      exact hc0
    have hval := tendsto_eval_moving ((hconv 1).comp (hr.comp hp.tendsto_atTop))
      hc1 hsp (Eventually.of_forall fun n => (hX (r (p n))).1.le) hs.2
    have hmin (u : ℝ≥0) (hu' : u ≤ 1) : (Y ω).1 s ≤ (Y ω).1 u :=
      le_of_tendsto_of_tendsto hval ((hfixed u).comp (hr.comp hp.tendsto_atTop))
        (Eventually.of_forall fun n => (hX (r (p n))).2.2.2.1 u hu')
    have hone : ((↑(⟨1, by norm_num⟩ : {r : ℚ≥0 // 0 < r}) : ℚ≥0) : ℝ≥0) = 1 := by
      norm_num
    have huniq := hu ⟨1, by norm_num⟩
    rw [hone] at huniq
    have hsg : s = g := huniq s g hs.2 hY.1.le hmin hY.2.2.2.1
    exact ⟨p, hsg ▸ hsp⟩
  have hdrop (e : ℝ≥0) (he : d < e) : ∃ s ≤ e, (Y ω).1 s < (Y ω).1 g := by
    obtain ⟨r, hdr, hre⟩ := BGW.Probability.exists_nnrat_btwn he
    by_contra! h
    have hr : 0 < r := by exact_mod_cast (zero_lt_one.trans (hY.2.1.trans hdr))
    have hmin (u : ℝ≥0) (hur : u ≤ (r : ℝ≥0)) := h u (hur.trans hre.le)
    have hdmin (u : ℝ≥0) (hur : u ≤ (r : ℝ≥0)) : (Y ω).1 d ≤ (Y ω).1 u :=
      hY.2.2.1.trans_le (hmin u hur)
    have heq := hu ⟨r, hr⟩ g d (hY.1.le.trans (hY.2.1.le.trans hdr.le)) hdr.le hmin hdmin
    exact (hY.1.trans hY.2.1).ne heq
  have hbase := hmoving (R := 1) ha (Eventually.of_forall fun n => (hX n).1.le) hY.1.le
  have hupper (e : ℝ≥0) (he : d < e) : ∀ᶠ n in atTop, b n < e := by
    obtain ⟨s, hse, hdrop⟩ := hdrop e he
    have hs : 1 < s := lt_of_not_ge fun hs => hdrop.not_ge (hY.2.2.2.1 s hs)
    filter_upwards [(hfixed s).eventually_lt hbase hdrop] with n hn
    have hbs : b n < s := by
      rcases lt_trichotomy (b n) s with hlt | heq | hgt
      · exact hlt
      · exact False.elim (hn.ne (congrArg (X n ω).1 heq.symm |>.trans (hX n).2.2.1))
      · exact False.elim (hn.not_gt ((hX n).2.2.2.2 s hs.le hgt))
    exact hbs.trans_le hse
  have hb : Tendsto b atTop (𝓝 d) := by
    apply tendsto_order.mpr
    refine ⟨?_, hupper⟩
    intro e he
    by_contra! hbad
    obtain ⟨r, hr, hrbad⟩ := extraction_of_frequently_atTop hbad
    obtain ⟨s, hs, p, hp, hsp⟩ := isCompact_Icc.tendsto_subseq
      (x := b ∘ r) fun n => ⟨(hX (r n)).2.1.le, hrbad n⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (e : ℝ)
    have hNR : e ≤ (N : ℝ≥0) + 1 :=
      le_trans (by exact_mod_cast hN.le) (le_add_right le_rfl)
    have hval := tendsto_eval_moving
      (hconv _ |>.comp (hr.comp hp).tendsto_atTop) (hc N) hsp
      (Eventually.of_forall fun n => (hrbad (p n)).trans hNR) (hs.2.trans hNR)
    have hsame : (Y ω).1 s = (Y ω).1 g :=
      tendsto_nhds_unique hval (((hbase.comp (hr.comp hp).tendsto_atTop)).congr'
        (Eventually.of_forall fun n => (hX (r (p n))).2.2.1.symm))
    exact ((hY.2.2.2.2 s hs.1 (hs.2.trans_lt he)).ne hsame.symm)
  exact ⟨ha, hb, sub_pos.mpr (show (g : ℝ) < (d : ℝ) from hY.1.trans hY.2.1)⟩

private noncomputable def observedExcursion (θ : ℝ) (f : DLoc) : D 1 ℝ :=
  excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 f))

private theorem ae_normalized_window_convergence
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Ioo 1 2) (hqt : Tendsto q atTop (𝓝 2))
    {X : ℕ → unitInterval → DLoc} {Y : unitInterval → DLoc}
    (hXm : ∀ n, Measurable (X n)) (hYm : Measurable Y)
    (hXlaw : ∀ n, Measure.map (X n) (volume : Measure unitInterval) =
      (stableLocalLaw (q n) : Measure DLoc))
    (hYlaw : Measure.map Y (volume : Measure unitInterval) = (stableLocalLaw 2 : Measure DLoc))
    (hXY : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ T,
      Tendsto (fun n => windowError (X n ω) (Y ω) T) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => straddleStart 1 (X n ω)) atTop (𝓝 (straddleStart 1 (Y ω))) ∧
      Tendsto (fun n => straddleEnd 1 (X n ω)) atTop (𝓝 (straddleEnd 1 (Y ω))) ∧
      0 < straddleLife 1 (Y ω) ∧
      Tendsto (fun n => observedExcursion (q n) (X n ω)) atTop
        (𝓝 (observedExcursion 2 (Y ω))) := by
  have h₂ : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  have h₁ : (0 : ℝ≥0) < 1 := by simp
  have hXa := ae_all_iff.mpr fun n =>
    ae_of_ae_map (hXm n).aemeasurable
      (hXlaw n ▸ ae_normalize_straddling_path ⟨(hq n).1, (hq n).2.le⟩ h₁)
  have hYa := ae_of_ae_map hYm.aemeasurable (hYlaw ▸ ae_normalize_straddling_path h₂ h₁)
  have hYc := ae_of_ae_map hYm.aemeasurable (hYlaw ▸ ae_all_iff.mpr
    (fun n : ℕ => ae_restrict_continuous_two (R := (n : ℝ≥0) + 1) (by positivity)))
  filter_upwards [hXY, ae_endpoint_convergence hq hXm hYm hXlaw hYlaw hXY,
    hXa, hYa, hYc] with ω hconv ⟨ha, hb, hlife⟩ hX hY hc
  refine ⟨ha, hb, hlife, ?_⟩
  let g := straddleStart 1 (Y ω)
  let d := straddleEnd 1 (Y ω)
  let a (n : ℕ) := straddleStart 1 (X n ω)
  let b (n : ℕ) := straddleEnd 1 (X n ω)
  have hgd : g ≤ d := le_of_lt (by exact_mod_cast (sub_pos.mp hlife))
  have hab : ∀ᶠ n in atTop, a n ≤ b n :=
    (ha.eventually_lt hb (by exact_mod_cast (sub_pos.mp hlife))).mono (fun _ hn => hn.le)
  obtain ⟨N, hN⟩ := exists_nat_gt (d : ℝ)
  let T : ℝ≥0 := (N : ℝ≥0) + 1
  have hdT : d < T := lt_of_lt_of_le (by exact_mod_cast hN) (le_add_right le_rfl)
  have hbT : ∀ᶠ n in atTop, b n ≤ T := (hb.eventually_lt_const hdT).mono fun _ hn => hn.le
  have hscale : Tendsto (fun n => (straddleLife 1 (X n ω)) ^ (-(1 / q n))) atTop
      (𝓝 ((straddleLife 1 (Y ω)) ^ (-(1 / (2 : ℝ))))) := by
    have hcoe : Continuous (Subtype.val : ℝ≥0 → ℝ) := continuous_subtype_val
    have hL := (hcoe.continuousAt.tendsto.comp hb).sub (hcoe.continuousAt.tendsto.comp ha)
    have hpow : Tendsto (fun n => -(1 / q n)) atTop (𝓝 (-(1 / (2 : ℝ)))) :=
      (tendsto_const_nhds.div hqt (by norm_num)).neg
    exact hL.rpow hpow (Or.inl hlife.ne')
  let u (a b v : ℝ≥0) := min (a + (b - a) * v) b
  have hU : TendstoUniformly
      (fun (n : ℕ) (t : unitInterval) => observedExcursion (q n) (X n ω) t)
      (fun t : unitInterval => observedExcursion 2 (Y ω) t) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    by_contra! hbad
    obtain ⟨r, hr, hbad⟩ := extraction_of_frequently_atTop hbad
    choose t ht using hbad
    obtain ⟨s, p, hp, hts⟩ := CompactSpace.tendsto_subseq t
    let l := (hr.comp hp).tendsto_atTop
    let v (t : unitInterval) : ℝ≥0 := ⟨t, t.2.1⟩
    have hv : Continuous v := continuous_subtype_val.subtype_mk _
    have hvs := hv.continuousAt.tendsto.comp hts
    have huw : Tendsto (fun n => u (a (r (p n))) (b (r (p n))) (v (t (p n))))
        atTop (𝓝 (u g d (v s))) := by
      have ha' := ha.comp l
      have hb' := hb.comp l
      have hdiff : Tendsto (fun n => b (r (p n)) - a (r (p n))) atTop (𝓝 (d - g)) := by
        have hsub := (NNReal.continuous_coe.continuousAt.tendsto.comp hb').sub
          (NNReal.continuous_coe.continuousAt.tendsto.comp ha')
        have hcast := continuous_real_toNNReal.continuousAt.tendsto.comp hsub
        change Tendsto (fun n => ((b (r (p n)) : ℝ) - a (r (p n))).toNNReal)
          atTop (𝓝 ((d : ℝ) - g).toNNReal) at hcast
        simpa only [NNReal.sub_def] using hcast
      exact (ha'.add (hdiff.mul hvs)).min hb'
    have hUw : Tendsto (fun n => (X (r (p n)) ω).1
        (u (a (r (p n))) (b (r (p n))) (v (t (p n))))) atTop
        (𝓝 ((Y ω).1 (u g d (v s)))) :=
      tendsto_eval_moving ((hconv T).comp l) (hc N) huw
        ((l.eventually hbT).mono fun _ hn => (min_le_right _ _).trans hn)
        ((min_le_right _ _).trans hdT.le)
    have hA := tendsto_eval_moving ((hconv T).comp l) (hc N) (ha.comp l)
      (by
        filter_upwards [l.eventually hab, l.eventually hbT] with n han hbn
        exact han.trans hbn) (hgd.trans hdT.le)
    have hApprox := (hscale.comp l).mul (hUw.sub hA)
    have hLimitEval : Tendsto (fun n => (Y ω).1 (u g d (v (t (p n))))) atTop
        (𝓝 ((Y ω).1 (u g d (v s)))) :=
      tendsto_eval_moving (X := fun _ => Y ω) (by simp [windowError]) (hc N)
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul hvs)).min tendsto_const_nhds)
        (Eventually.of_forall fun _ => (min_le_right _ _).trans hdT.le)
        ((min_le_right _ _).trans hdT.le)
    have hconst : Tendsto (fun _ : ℕ => (Y ω).1 g) atTop (𝓝 ((Y ω).1 g)) :=
      tendsto_const_nhds
    have hLimit := (tendsto_const_nhds (x := straddleLife 1 (Y ω) ^ (-(1 / (2 : ℝ))))).mul
      (hLimitEval.sub hconst)
    have hpath (n : ℕ) (t : unitInterval) :
        observedExcursion (q n) (X n ω) t =
          (straddleLife 1 (X n ω)) ^ (-(1 / q n)) *
            ((X n ω).1 (u (a n) (b n) (v t)) - (X n ω).1 (a n)) := hX n (v t)
    have hpath₂ (t : unitInterval) :
        observedExcursion 2 (Y ω) t =
          (straddleLife 1 (Y ω)) ^ (-(1 / (2 : ℝ))) *
            ((Y ω).1 (u g d (v t)) - (Y ω).1 g) := hY (v t)
    have hdist : Tendsto (fun n => dist (observedExcursion 2 (Y ω) (t (p n)))
        (observedExcursion (q (r (p n))) (X (r (p n)) ω) (t (p n)))) atTop (𝓝 0) := by
      simpa only [hpath, hpath₂, Function.comp_apply, a, g, dist_self] using hLimit.dist hApprox
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hdist).2 ε hε).exists
    exact (ht (p n)).not_gt hn
  have hSup : Tendsto (fun n => ⨆ t, dist (observedExcursion (q n) (X n ω) t)
      (observedExcursion 2 (Y ω) t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hU (ε / 2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => dist_nonneg)]
    have hbound : (⨆ t : unitInterval, dist (observedExcursion (q n) (X n ω) t)
        (observedExcursion 2 (Y ω) t)) ≤ ε / 2 := by
      apply ciSup_le
      intro t
      rw [dist_comm]
      exact (hn t).le
    exact hbound.trans_lt (half_lt_self hε)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hSup ε hε] with n hn
  exact (dist_le_iSup_dist _ _).trans_lt (lt_of_le_of_lt (le_abs_self _) (by
    simpa [Real.dist_eq] using hn))

/-- Transfer both moving endpoints and the normalized excursion on a shared local-path coupling. -/
public theorem ae_straddling_transfer
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Ioo 1 2) (hqt : Tendsto q atTop (𝓝 2))
    {X : ℕ → unitInterval → DLoc} {Y : unitInterval → DLoc}
    (hXm : ∀ n, Measurable (X n)) (hYm : Measurable Y)
    (hXlaw : ∀ n, Measure.map (X n) (volume : Measure unitInterval) =
      (stableLocalLaw (q n) : Measure DLoc))
    (hYlaw : Measure.map Y (volume : Measure unitInterval) = (stableLocalLaw 2 : Measure DLoc))
    (hXY : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ T : ℝ≥0,
      Tendsto (fun n => ⨆ t : Icc (0 : ℝ) (T : ℝ),
        dist (DLoc.restrict T (X n ω) t) (DLoc.restrict T (Y ω) t)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => straddleStart 1 (X n ω)) atTop (𝓝 (straddleStart 1 (Y ω))) ∧
      Tendsto (fun n => straddleEnd 1 (X n ω)) atTop (𝓝 (straddleEnd 1 (Y ω))) ∧
      0 < straddleLife 1 (Y ω) ∧
      Tendsto (fun n => excursionRestrict 1 (normalizeExc (q n) (straddlingExcursion 1 (X n ω))))
        atTop (𝓝 (excursionRestrict 1 (normalizeExc 2 (straddlingExcursion 1 (Y ω))))) :=
  ae_normalized_window_convergence hq hqt hXm hYm hXlaw hYlaw hXY

end BGW.Looptrees.LooptreeBrownianLimit
