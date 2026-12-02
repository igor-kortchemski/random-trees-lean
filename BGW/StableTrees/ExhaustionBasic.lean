/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.HeightProcessBasic
public import BGW.Probability.NNReal
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Deterministic exhaustion by ancestral residuals

The future-infimum Stieltjes source and its ancestral atoms. Countable concentration of that
source is equivalent to vanishing continuous defect, and countable rational horizons suffice.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
open BGW.Skorokhod BGW.StableTrees

namespace BGW.StableTrees.Exhaustion

/-- Future-infimum Stieltjes source, restricted to `(0,t]`, including `t`. -/
def futureInfSource (f : DLoc) (t : ℝ≥0) : Measure ℝ :=
  (explorationStieltjes f t).measure.restrict (Ioc 0 (t : ℝ))

/-- Countable concentration, not topological support or a sum identity. -/
def IsCountablySupported (μ : Measure ℝ) : Prop :=
  ∃ A : Set ℝ, A.Countable ∧ μ Aᶜ = 0

/-- Chronological ancestry, also meaningful for paths with negative jumps. -/
def Ancestral (f : DLoc) (s t : ℝ≥0) : Prop :=
  s ≤ t ∧ Function.leftLim f.1 s ≤ futureInf f t s

/-- Real-indexed zero extension of the raw ancestral residual on `(0,t]`. -/
def ancestralResidual (f : DLoc) (t : ℝ≥0) (s : ℝ) : ℝ :=
  if 0 < s ∧ s ≤ (t : ℝ) ∧ Ancestral f s.toNNReal t then
    futureInf f t s.toNNReal - Function.leftLim f.1 s.toNNReal else 0

/-- Unordered convergence of ancestral residuals at a horizon. -/
def ExhaustsAt (f : DLoc) (t : ℝ≥0) : Prop :=
  HasSum (ancestralResidual f t) (f.1 t - futureInf f t 0)

/-- One path satisfies exhaustion at every horizon. -/
def Exhausts (f : DLoc) : Prop := ∀ t : ℝ≥0, ExhaustsAt f t

/-- Unordered jump sum on `(0,T]`, subtracting the initial value. -/
def PureJumpOn (g : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop :=
  HasSum (fun s : ℝ≥0 => if 0 < s ∧ s ≤ T then g s - Function.leftLim g s else 0)
    (g T - g 0)

/-- Continuous source mass as a real defect. -/
def exhaustionDefect (f : DLoc) (t : ℝ≥0) : ℝ :=
  (f.1 t - futureInf f t 0) - ∑' s : ℝ, ancestralResidual f t s

/-- Residual nonnegativity for every càdlàg path. -/
theorem ancestralResidual_nonneg (f : DLoc) (t : ℝ≥0) (s : ℝ) :
    0 ≤ ancestralResidual f t s := by
  classical
  unfold ancestralResidual
  split_ifs with h
  · exact sub_nonneg.mpr h.2.2.2
  · exact le_rfl

/-- Residuals vanish outside `(0,t]`, including zero. -/
theorem ancestralResidual_off_window (f : DLoc) (t : ℝ≥0) (s : ℝ)
    (hs : ¬ (0 < s ∧ s ≤ (t : ℝ))) : ancestralResidual f t s = 0 := by
  classical
  rw [ancestralResidual, ite_eq_right]
  exact fun h => hs ⟨h.1, h.2.1⟩

/-- A continuous point contributes zero. -/
theorem ancestralResidual_zero_of_no_jump (f : DLoc) (t : ℝ≥0) (s : ℝ)
    (hs : Function.leftLim f.1 s.toNNReal = f.1 s.toNNReal) :
    ancestralResidual f t s = 0 := by
  classical
  unfold ancestralResidual
  split_ifs with h
  · have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr h.2.1
    have hu := futureInf_le_eval f t s.toNNReal s.toNNReal ⟨min_le_left _ _, hst⟩
    have hanc := h.2.2.2
    rw [hs] at hanc ⊢
    exact sub_eq_zero.mpr (le_antisymm hu hanc)
  · rfl

/-- Exact source total mass, including the degenerate horizon zero. -/
theorem futureInfSource_univ (f : DLoc) (t : ℝ≥0) :
    futureInfSource f t univ = ENNReal.ofReal (f.1 t - futureInf f t 0) := by
  rw [futureInfSource, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
  have hF (x : ℝ) : explorationStieltjes f t x = futureInf f t x.toNNReal := by
    simp only [explorationStieltjes, dite_eq_left (explorationStieltjes_spec f t), futureInfFun]
  rw [hF, hF, Real.toNNReal_coe, Real.toNNReal_zero, futureInf_self]

/-- Left limits of the monotone future-infimum path at positive times. -/
theorem futureInfStieltjes_leftLim (f : DLoc) {t s : ℝ≥0}
    (hs : 0 < s) (hst : s ≤ t) :
    Function.leftLim (explorationStieltjes f t) (s : ℝ) =
      min (Function.leftLim f.1 s) (futureInf f t s) := by
  let F := explorationStieltjes f t
  have hF (u : ℝ≥0) : F (u : ℝ) = futureInf f t u := by
    simp only [F, explorationStieltjes, dite_eq_left (explorationStieltjes_spec f t),
      futureInfFun, Real.toNNReal_coe]
  have hmap : Tendsto (fun u : ℝ≥0 => (u : ℝ)) (𝓝[<] s) (𝓝[<] (s : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_subtype_val.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact_mod_cast hu
  have hlim := (F.mono.tendsto_leftLim (s : ℝ)).comp hmap
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  apply le_antisymm
  · apply le_min
    · apply le_of_tendsto_of_tendsto hlim (f.2.tendsto_nhdsLT_leftLim s)
      filter_upwards [self_mem_nhdsWithin] with u hu
      change F (u : ℝ) ≤ f.1 u
      rw [hF]
      exact futureInf_le_eval f t u u ⟨min_le_left _ _, hu.le.trans hst⟩
    · rw [← hF s]
      exact F.mono.leftLim_le le_rfl
  · apply le_of_forall_lt
    intro a ha
    obtain ⟨b, hab, hbm⟩ := exists_between ha
    have hbf : b < Function.leftLim f.1 s := hbm.trans_le (min_le_left _ _)
    have hbI : b < futureInf f t s := hbm.trans_le (min_le_right _ _)
    have hnear := (f.2.tendsto_nhdsLT_leftLim s).eventually (eventually_gt_nhds hbf)
    obtain ⟨l, hls, hl⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs).mp hnear
    obtain ⟨v, hlv, hvs⟩ : ∃ v : ℝ≥0, l < v ∧ v < s := exists_between hls
    have hbv : b ≤ futureInf f t v := by
      let : Nonempty (Icc (min v t) t) := ⟨⟨t, min_le_right _ _, le_rfl⟩⟩
      apply le_ciInf
      intro u
      have hvu : v ≤ (u : ℝ≥0) := by
        simpa only [min_eq_left (hvs.le.trans hst)] using u.2.1
      by_cases hus : (u : ℝ≥0) < s
      · exact (hl ⟨hlv.trans_le hvu, hus⟩).le
      · exact hbI.le.trans (futureInf_le_eval f t s u
          ⟨(min_le_left _ _).trans (le_of_not_gt hus), u.2.2⟩)
    have hvl : F (v : ℝ) ≤ Function.leftLim F (s : ℝ) := F.mono.le_leftLim
      (show (v : ℝ) < s from by exact_mod_cast hvs)
    rw [hF] at hvl
    exact hab.trans_le (hbv.trans hvl)

/-- The source atoms are precisely the real residuals, with zero extension. -/
theorem futureInfSource_singleton (f : DLoc) (t : ℝ≥0) (s : ℝ) :
    futureInfSource f t {s} = ENNReal.ofReal (ancestralResidual f t s) := by
  classical
  by_cases hwin : 0 < s ∧ s ≤ (t : ℝ)
  · have hs : 0 < s.toNNReal := Real.toNNReal_pos.mpr hwin.1
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hwin.2
    have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hwin.1.le
    rw [futureInfSource, Measure.restrict_apply (measurableSet_singleton s),
      inter_eq_left.mpr (show ({s} : Set ℝ) ⊆ Ioc 0 (t : ℝ) from
        singleton_subset_iff.mpr hwin), StieltjesFunction.measure_singleton]
    have hF : explorationStieltjes f t s = futureInf f t s.toNNReal := by
      simp only [explorationStieltjes, dite_eq_left (explorationStieltjes_spec f t), futureInfFun]
    rw [hF, ← hcoe, futureInfStieltjes_leftLim f hs hst, hcoe]
    unfold ancestralResidual
    by_cases ha : Function.leftLim f.1 s.toNNReal ≤ futureInf f t s.toNNReal
    · rw [ite_eq_left ⟨hwin.1, hwin.2, hst, ha⟩, min_eq_left ha]
    · rw [ite_eq_right (by simpa only [hwin.1, hwin.2, Ancestral, hst, true_and] using ha),
        min_eq_right (le_of_not_ge ha), sub_self, ENNReal.ofReal_zero]
  · rw [futureInfSource, Measure.restrict_apply (measurableSet_singleton s),
      Set.disjoint_iff_inter_eq_empty.mp (show Disjoint ({s} : Set ℝ) (Ioc 0 (t : ℝ)) from
        Set.disjoint_singleton_left.mpr hwin), measure_empty]
    unfold ancestralResidual
    rw [ite_eq_right (fun h => hwin ⟨h.1, h.2.1⟩), ENNReal.ofReal_zero]

private theorem ancestralResidual_atomSum_le (f : DLoc) (t : ℝ≥0) :
    (∑' s : ℝ, ENNReal.ofReal (ancestralResidual f t s)) ≤
      ENNReal.ofReal (f.1 t - futureInf f t 0) := by
  have h := tsum_meas_le_meas_iUnion_of_disjoint (futureInfSource f t)
    (fun s : ℝ => measurableSet_singleton s)
    (fun i j hij => Set.disjoint_singleton.mpr hij)
  calc
    _ = ∑' s : ℝ, futureInfSource f t {s} := by
      simp only [futureInfSource_singleton]
    _ ≤ futureInfSource f t (⋃ s : ℝ, {s}) := h
    _ ≤ futureInfSource f t univ := measure_mono (subset_univ _)
    _ = _ := futureInfSource_univ f t

/-- Unconditional real summability, with no spectral or exhaustion premise. -/
theorem ancestralResidual_summable (f : DLoc) (t : ℝ≥0) :
    Summable (ancestralResidual f t) := by
  have hfinite : (∑' s : ℝ, ENNReal.ofReal (ancestralResidual f t s)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ancestralResidual_atomSum_le f t)
  have h := ENNReal.summable_toReal hfinite
  simpa only [ENNReal.toReal_ofReal (ancestralResidual_nonneg f t _)] using h

private theorem futureInf_total_nonneg (f : DLoc) (t : ℝ≥0) :
    0 ≤ f.1 t - futureInf f t 0 :=
  sub_nonneg.mpr (futureInf_le_eval f t 0 t ⟨min_le_right _ _, le_rfl⟩)

/-- The defect is nonnegative on every càdlàg path. -/
theorem exhaustionDefect_nonneg (f : DLoc) (t : ℝ≥0) :
    0 ≤ exhaustionDefect f t := by
  have hnon : 0 ≤ ∑' s : ℝ, ancestralResidual f t s :=
    tsum_nonneg (ancestralResidual_nonneg f t)
  have hle : (∑' s : ℝ, ancestralResidual f t s) ≤ f.1 t - futureInf f t 0 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (futureInf_total_nonneg f t),
      ENNReal.ofReal_tsum_of_nonneg (ancestralResidual_nonneg f t)
        (ancestralResidual_summable f t)]
    exact ancestralResidual_atomSum_le f t
  exact sub_nonneg.mpr hle

private theorem isCountablySupported_iff_tsum_singleton {μ : Measure ℝ}
    (hfin : μ univ ≠ ⊤) :
    IsCountablySupported μ ↔ (∑' s : ℝ, μ {s}) = μ univ := by
  constructor
  · rintro ⟨A, hA, hnull⟩
    have hoff : ∀ s ∉ A, μ {s} = 0 := by
      intro s hs
      exact measure_mono_null (singleton_subset_iff.mpr hs) hnull
    rw [← tsum_subtype_eq_of_support_subset (s := A) (by
      intro s hs
      by_contra hn
      exact hs (hoff s hn))]
    have hsum : (∑' s : A, μ {(s : ℝ)}) = μ A := by
      simpa using (tsum_measure_preimage_singleton (μ := μ) (f := id) hA
        (fun s _ => measurableSet_singleton s))
    rw [hsum]
    simpa only [hnull, add_zero] using (measure_add_measure_compl (μ := μ) hA.measurableSet)
  · intro hsum
    let A := {s : ℝ | 0 < μ {s}}
    have hA : A.Countable := by
      apply Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
        (fun s : ℝ => measurableSet_singleton s)
        (fun i j hij => Set.disjoint_singleton.mpr hij)
      exact ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    refine ⟨A, hA, ?_⟩
    have hoff : ∀ s ∉ A, μ {s} = 0 := by
      intro s hs
      exact nonpos_iff_eq_zero.mp (le_of_not_gt hs)
    have hsub : (∑' s : A, μ {(s : ℝ)}) = ∑' s : ℝ, μ {s} := by
      apply tsum_subtype_eq_of_support_subset (f := fun s : ℝ => μ {s}) (s := A)
      intro s hs
      by_contra hn
      exact hs (hoff s hn)
    have hAmeas : (∑' s : A, μ {(s : ℝ)}) = μ A := by
      simpa using (tsum_measure_preimage_singleton (μ := μ) (f := id) hA
        (fun s _ => measurableSet_singleton s))
    have hμA : μ A = μ univ := by
      rw [← hAmeas, hsub, hsum]
    rw [measure_compl hA.measurableSet (hμA.symm ▸ hfin), hμA, tsub_self]

/-- Zero defect is equivalent to structural countable concentration. -/
theorem exhaustionDefect_eq_zero_iff (f : DLoc) (t : ℝ≥0) :
    exhaustionDefect f t = 0 ↔ IsCountablySupported (futureInfSource f t) := by
  have hfin : futureInfSource f t univ ≠ ⊤ := by
    rw [futureInfSource_univ]
    exact ENNReal.ofReal_ne_top
  have hnon : 0 ≤ ∑' s : ℝ, ancestralResidual f t s :=
    tsum_nonneg (ancestralResidual_nonneg f t)
  rw [isCountablySupported_iff_tsum_singleton hfin]
  simp only [futureInfSource_singleton, futureInfSource_univ]
  constructor
  · intro hzero
    change f.1 t - futureInf f t 0 - ∑' s : ℝ, ancestralResidual f t s = 0 at hzero
    have heq := sub_eq_zero.mp hzero
    rw [← ENNReal.ofReal_tsum_of_nonneg (ancestralResidual_nonneg f t)
      (ancestralResidual_summable f t), ← heq]
  · intro he
    have heq : f.1 t - futureInf f t 0 = ∑' s : ℝ, ancestralResidual f t s := by
      apply (ENNReal.ofReal_eq_ofReal_iff (futureInf_total_nonneg f t) hnon).mp
      rw [ENNReal.ofReal_tsum_of_nonneg (ancestralResidual_nonneg f t)
        (ancestralResidual_summable f t)]
      exact he.symm
    exact sub_eq_zero.mpr heq

/-- The numeric defect detects actual `HasSum`, using summability first. -/
theorem exhaustsAt_iff_defect_eq_zero (f : DLoc) (t : ℝ≥0) :
    ExhaustsAt f t ↔ exhaustionDefect f t = 0 := by
  constructor
  · intro h
    rw [exhaustionDefect, h.tsum_eq, sub_self]
  · intro h
    have heq : f.1 t - futureInf f t 0 = ∑' s : ℝ, ancestralResidual f t s := by
      exact sub_eq_zero.mp h
    rw [ExhaustsAt, heq]
    exact (ancestralResidual_summable f t).hasSum

/-- Structural countable concentration supplies exhaustion. -/
theorem exhaustsAt_of_countablySupported (f : DLoc) (t : ℝ≥0)
    (ha : IsCountablySupported (futureInfSource f t)) : ExhaustsAt f t := by
  exact (exhaustsAt_iff_defect_eq_zero f t).mpr
    ((exhaustionDefect_eq_zero_iff f t).mpr ha)

/-- Zero prefix infimum for a nonnegative path starting at zero. -/
theorem futureInf_zero_of_nonneg (f : DLoc) (t : ℝ≥0) (h0 : f.1 0 = 0)
    (hn : ∀ u : ℝ≥0, u ≤ t → 0 ≤ f.1 u) : futureInf f t 0 = 0 := by
  apply le_antisymm
  · rw [← h0]
    exact futureInf_le_eval f t 0 0 ⟨by simp, bot_le⟩
  · let : Nonempty (Icc (min (0 : ℝ≥0) t) t) := ⟨⟨t, by simp⟩⟩
    exact le_ciInf (fun u => hn u u.2.2)

/-- Later-horizon infima cap earlier ones. -/
theorem futureInf_cap (f : DLoc) {s q t : ℝ≥0} (hsq : s ≤ q) (hqt : q ≤ t) :
    futureInf f t s = min (futureInf f q s) (futureInf f t q) := by
  let : Nonempty (Icc (min s t) t) := ⟨⟨t, min_le_right _ _, le_rfl⟩⟩
  have h₁ : futureInf f t s ≤ futureInf f q s := by
    let : Nonempty (Icc (min s q) q) := ⟨⟨q, min_le_right _ _, le_rfl⟩⟩
    apply le_ciInf
    intro u
    have hu : min s t ≤ (u : ℝ≥0) := by
      simpa only [min_eq_left (hsq.trans hqt), min_eq_left hsq] using u.2.1
    exact futureInf_le_eval f t s u ⟨hu, u.2.2.trans hqt⟩
  apply le_antisymm (le_min h₁ (monotone_futureInf f t hsq))
  apply le_ciInf
  intro u
  have hsu : s ≤ (u : ℝ≥0) := by
    simpa only [min_eq_left (hsq.trans hqt)] using u.2.1
  by_cases huq : (u : ℝ≥0) ≤ q
  · exact (min_le_left _ _).trans (futureInf_le_eval f q s u
      ⟨(min_le_left _ _).trans hsu, huq⟩)
  · exact (min_le_right _ _).trans (futureInf_le_eval f t q u
      ⟨(min_le_left _ _).trans (le_of_not_ge huq), u.2.2⟩)

private def stieltjesCap (F : StieltjesFunction ℝ) (c : ℝ) : StieltjesFunction ℝ where
  toFun := fun x => min (F x) c
  mono' := F.mono.min monotone_const
  right_continuous' := fun x => (F.right_continuous x).min continuousWithinAt_const

private theorem stieltjesMeasure_cap_le (F : StieltjesFunction ℝ) (c : ℝ) :
    (stieltjesCap F c).measure ≤ F.measure := by
  have hlen (s : Set ℝ) : (stieltjesCap F c).length s ≤ F.length s := by
    simp only [StieltjesFunction.length_eq]
    refine le_iInf fun a => le_iInf fun b => le_iInf fun hab => ?_
    refine iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le hab ?_))
    by_cases h : a ≤ b
    · apply ENNReal.ofReal_le_ofReal
      change min (F b) c - min (F a) c ≤ F b - F a
      by_cases hb : F b ≤ c
      · have ha : F a ≤ c := (F.mono h).trans hb
        rw [min_eq_left hb, min_eq_left ha]
      · by_cases ha : F a ≤ c
        · rw [min_eq_right (le_of_not_ge hb), min_eq_left ha]
          linarith only [le_of_not_ge hb]
        · rw [min_eq_right (le_of_not_ge hb), min_eq_right (le_of_not_ge ha)]
          simpa only [sub_self] using sub_nonneg.mpr (F.mono h)
    · have hba : b ≤ a := le_of_not_ge h
      change ENNReal.ofReal (min (F b) c - min (F a) c) ≤ ENNReal.ofReal (F b - F a)
      have hcap : min (F b) c - min (F a) c ≤ 0 :=
        sub_nonpos.mpr ((F.mono.min monotone_const) hba)
      have hraw : F b - F a ≤ 0 := sub_nonpos.mpr (F.mono hba)
      rw [ENNReal.ofReal_eq_zero.mpr hcap, ENNReal.ofReal_eq_zero.mpr hraw]
  rw [Measure.le_iff]
  intro s hs
  rw [StieltjesFunction.measure, StieltjesFunction.measure]
  simp only [StieltjesFunction.outer]
  refine le_iInf fun u => le_iInf fun hu => ?_
  refine iInf_le_of_le u (iInf_le_of_le hu (ENNReal.tsum_le_tsum fun n => hlen (u n)))

private theorem stieltjesMeasure_restrict_Ioc_eq {F G : StieltjesFunction ℝ} {a b : ℝ}
    (hFG : ∀ x, x ≤ b → F x = G x) :
    F.measure.restrict (Ioc a b) = G.measure.restrict (Ioc a b) := by
  apply Measure.ext_of_Ioc
  intro c d hcd
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
  have hinter : Ioc c d ∩ Ioc a b = Ioc (max c a) (min d b) := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, max_lt_iff]
    aesop
  rw [hinter]
  by_cases hne : max c a < min d b
  · rw [F.measure_Ioc, G.measure_Ioc,
      hFG (min d b) (min_le_right _ _),
      hFG (max c a) (hne.le.trans (min_le_right _ _))]
  · have hempty : Ioc (max c a) (min d b) = ∅ := Ioc_eq_empty hne
    rw [hempty, measure_empty, measure_empty]

private theorem futureInf_of_ge (f : DLoc) (t s : ℝ≥0) (hs : t ≤ s) :
    futureInf f t s = f.1 t := by
  have he : futureInf f t s = futureInf f t t := by
    unfold futureInf
    erw [min_eq_right hs, min_self]
  exact he.trans (futureInf_self f t)

private theorem stieltjes_cap_eq_cap (f : DLoc) {q t : ℝ≥0} (hqt : q ≤ t) :
    stieltjesCap (explorationStieltjes f t) (futureInf f t q) =
      stieltjesCap (explorationStieltjes f q) (futureInf f t q) := by
  apply StieltjesFunction.ext
  intro x
  simp only [stieltjesCap, explorationStieltjes,
    dite_eq_left (explorationStieltjes_spec f _), futureInfFun]
  by_cases hxq : x.toNNReal ≤ q
  · rw [futureInf_cap f hxq hqt, min_assoc, min_self]
  · have hqx : q ≤ x.toNNReal := le_of_not_ge hxq
    have htx : futureInf f t q ≤ futureInf f t x.toNNReal := monotone_futureInf f t hqx
    have hq : futureInf f q x.toNNReal = futureInf f q q := by
      rw [futureInf_of_ge f q x.toNNReal hqx, futureInf_self]
    have htq : futureInf f t q ≤ futureInf f q q := by
      rw [futureInf_self]
      exact futureInf_le_eval f t q q ⟨by rw [min_eq_left hqt], hqt⟩
    rw [min_eq_right htx, hq, min_eq_right htq]

/-- Source domination on an earlier window, including its terminal atom. -/
theorem futureInfSource_restrict_le (f : DLoc) {q t : ℝ≥0} (hqt : q ≤ t) :
    (futureInfSource f t).restrict (Ioc 0 (q : ℝ)) ≤ futureInfSource f q := by
  have hsub : Ioc 0 (q : ℝ) ⊆ Ioc 0 (t : ℝ) :=
    Ioc_subset_Ioc_right (by exact_mod_cast hqt)
  calc
    (futureInfSource f t).restrict (Ioc 0 (q : ℝ)) =
        (explorationStieltjes f t).measure.restrict (Ioc 0 (q : ℝ)) := by
      rw [futureInfSource, Measure.restrict_restrict_of_subset hsub]
    _ = (stieltjesCap (explorationStieltjes f t)
        (futureInf f t q)).measure.restrict (Ioc 0 (q : ℝ)) := by
      apply stieltjesMeasure_restrict_Ioc_eq
      intro x hx
      simp only [stieltjesCap, explorationStieltjes,
        dite_eq_left (explorationStieltjes_spec f _), futureInfFun]
      have hxq : x.toNNReal ≤ q := by
        apply Real.toNNReal_le_iff_le_coe.mpr
        exact hx
      exact (min_eq_left (monotone_futureInf f t hxq)).symm
    _ = (stieltjesCap (explorationStieltjes f q)
        (futureInf f t q)).measure.restrict (Ioc 0 (q : ℝ)) := by
      rw [stieltjes_cap_eq_cap f hqt]
    _ ≤ (explorationStieltjes f q).measure.restrict (Ioc 0 (q : ℝ)) :=
      Measure.restrict_mono_measure (stieltjesMeasure_cap_le _ _) _
    _ = futureInfSource f q := rfl

/-- Countably many rational horizons imply all horizons. -/
theorem countablySupported_all_of_rat (f : DLoc)
    (hq : ∀ q : ℚ≥0, IsCountablySupported (futureInfSource f (q : ℝ≥0))) :
    ∀ t : ℝ≥0, IsCountablySupported (futureInfSource f t) := by
  classical
  choose A hAcount hAnull using hq
  intro t
  let B : Set ℝ := insert (t : ℝ) (⋃ q : ℚ≥0, A q)
  have hBcount : B.Countable := by
    apply Set.Countable.insert
    exact countable_iUnion hAcount
  refine ⟨B, hBcount, ?_⟩
  have hnull (q : {q : ℚ≥0 // (q : ℝ≥0) < t}) :
      (explorationStieltjes f t).measure
        ((A q.1)ᶜ ∩ Ioc 0 ((q.1 : ℝ≥0) : ℝ)) = 0 := by
    have hz : futureInfSource f t ((A q.1)ᶜ ∩ Ioc 0 ((q.1 : ℝ≥0) : ℝ)) = 0 := by
      rw [← Measure.restrict_apply (hAcount q.1).measurableSet.compl]
      exact nonpos_iff_eq_zero.mp
        ((Measure.le_iff'.mp (futureInfSource_restrict_le f q.2.le) _).trans
          (le_of_eq (hAnull q.1)))
    have hsub : (A q.1)ᶜ ∩ Ioc 0 ((q.1 : ℝ≥0) : ℝ) ⊆ Ioc 0 (t : ℝ) := by
      apply inter_subset_right.trans
      exact Ioc_subset_Ioc_right (by exact_mod_cast q.2.le)
    rw [futureInfSource, Measure.restrict_apply
      ((hAcount q.1).measurableSet.compl.inter measurableSet_Ioc), inter_eq_left.mpr hsub] at hz
    exact hz
  rw [futureInfSource, Measure.restrict_apply hBcount.measurableSet.compl]
  apply measure_mono_null ?_ (measure_iUnion_null hnull)
  intro s hs
  have hs0 : 0 < s := hs.2.1
  have hst : s < (t : ℝ) := by
    apply lt_of_le_of_ne hs.2.2
    intro heq
    exact hs.1 (mem_insert_iff.mpr (Or.inl heq))
  have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs0.le
  have hstNN : s.toNNReal < t := by
    exact_mod_cast (show (s.toNNReal : ℝ) < (t : ℝ) by rw [hcoe]; exact hst)
  obtain ⟨q, hsq, hqt⟩ := BGW.Probability.exists_nnrat_btwn hstNN
  refine mem_iUnion.mpr ⟨⟨q, hqt⟩, ?_, ⟨hs0, ?_⟩⟩
  · intro hsA
    exact hs.1 (mem_insert_of_mem _ (mem_iUnion.mpr ⟨q, hsA⟩))
  · rw [← hcoe]
    exact_mod_cast hsq.le

/-- Simultaneous zero defect is a countable intersection of rational events. -/
theorem forall_defect_eq_zero_iff_rat (f : DLoc) :
    (∀ t : ℝ≥0, exhaustionDefect f t = 0) ↔
      ∀ q : ℚ≥0, exhaustionDefect f (q : ℝ≥0) = 0 := by
  constructor
  · intro h q
    exact h (q : ℝ≥0)
  · intro h t
    apply (exhaustionDefect_eq_zero_iff f t).mpr
    apply countablySupported_all_of_rat f
    intro q
    exact (exhaustionDefect_eq_zero_iff f (q : ℝ≥0)).mp (h q)

end BGW.StableTrees.Exhaustion
