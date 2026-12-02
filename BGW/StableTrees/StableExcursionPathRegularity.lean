/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StraddlingExcursionLaw
public import BGW.StableTrees.StablePositiveJumps
public import BGW.StableTrees.ExhaustionLadder
public import BGW.Skorokhod.UnitPathRegularity
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Path regularity of normalized stable excursions

Proposition 2.10 of [Kortchemski2014] gives H0–H4 almost surely under the normalized
stable excursion law for `1 < θ < 2`. Finite-prefix reversal and the pure-jump running supremum
give H4. The nonnegative-jump statement also covers `θ = 2`. At `θ = 2` the excursion is
continuous, so its set of nonzero jump times is empty and H0 fails; this is why the regularity
statements exclude the Brownian case. Outside `1 < θ ≤ 2` the excursion law is a totalized
junk value.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees BGW.Probability

namespace BGW.Laminations

noncomputable section

private noncomputable def normalizedStraddling (θ : ℝ) (f : DLoc) : D 1 ℝ :=
  excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 f))

private theorem ae_map_of_ae_preimage {β : Type*} [MeasurableSpace β]
    [MeasurableEq β] {μ : Measure DLoc} [IsFiniteMeasure μ] {g : DLoc → β}
    (hg : AEMeasurable g μ) {P : β → Prop} (h : ∀ᵐ f ∂μ, P (g f)) :
    ∀ᵐ z ∂μ.map g, P z := by
  let : Nonempty DLoc := ⟨DLoc.zero⟩
  let k := hg.mk g
  have hk : Measurable k := hg.measurable_mk
  have he := hg.ae_eq_mk
  have h' : ∀ᵐ f ∂μ, P (k f) := by
    filter_upwards [h, he] with f hf hef
    change g f = k f at hef
    rwa [← hef]
  rw [Measure.map_congr he]
  let K := condDistrib id k μ
  have hj : (μ.map k) ⊗ₘ K = μ.map (fun f => (k f, f)) :=
    compProd_map_condDistrib hk.aemeasurable measurable_id.aemeasurable
  have hgraph : ∀ᵐ z : β × DLoc ∂((μ.map k) ⊗ₘ K), z.1 = k z.2 := by
    rw [hj]
    exact (ae_map_iff (hk.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hk.comp measurable_snd))).mpr
      (Eventually.of_forall fun _ => rfl)
  have hgood : ∀ᵐ z : β × DLoc ∂((μ.map k) ⊗ₘ K), P (k z.2) := by
    apply ae_of_ae_map measurable_snd.aemeasurable (p := fun f => P (k f))
    change ∀ᵐ f ∂((μ.map k) ⊗ₘ K).snd, P (k f)
    rw [hj]
    change ∀ᵐ f ∂(μ.map (fun f => (k f, id f))).snd, P (k f)
    rwa [Measure.snd_map_prodMk hk measurable_id, Measure.map_id]
  filter_upwards [Measure.ae_ae_of_ae_compProd (hgraph.and hgood)] with z hz
  obtain ⟨f, hzf, hf⟩ := hz.exists
  exact hzf.symm ▸ hf

private theorem ae_normalizedStraddling_of_host {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {P : D 1 ℝ → Prop}
    (h : ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), P (normalizedStraddling θ f)) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), P Z := by
  rw [← map_straddling_restrict_eq_levyExcLaw hθ (t := 1) zero_lt_one]
  apply ae_map_of_ae_preimage _ h
  apply (measurable_excursionRestrict 1).comp_aemeasurable
  exact (measurable_normalizeExc θ).comp_aemeasurable
    (aemeasurable_straddlingExcursion hθ 1)

private noncomputable def straddleClock (f : DLoc) (s : ℝ≥0) : ℝ≥0 :=
  min (straddleStart 1 f + (straddleEnd 1 f - straddleStart 1 f) * s)
    (straddleEnd 1 f)

private theorem straddleClock_le_end {f : DLoc}
    (hg : straddleStart 1 f ≤ straddleEnd 1 f) {s : ℝ≥0} (hs : s ≤ 1) :
    straddleStart 1 f + (straddleEnd 1 f - straddleStart 1 f) * s ≤ straddleEnd 1 f := by
  calc
    _ ≤ straddleStart 1 f + (straddleEnd 1 f - straddleStart 1 f) * 1 := by gcongr
    _ = straddleEnd 1 f := by simp [add_tsub_cancel_of_le hg]

private theorem straddleLife_pos_of_spec {f : DLoc}
    (hs : cutValid (straddleStart 1 f) (straddleEnd 1 f) f) : 0 < straddleLife 1 f := by
  exact sub_pos.mpr (by exact_mod_cast hs.1)

private theorem eval_normalizedStraddling {θ : ℝ} {f : DLoc}
    (hp : ∀ s : ℝ≥0, (normalizeExc θ (straddlingExcursion 1 f)).path.1 s =
      (straddleLife 1 f) ^ (-(1 / θ)) *
        (f.1 (min (straddleStart 1 f + (straddleEnd 1 f - straddleStart 1 f) * s)
          (straddleEnd 1 f)) - f.1 (straddleStart 1 f))) (s : unitInterval) :
    normalizedStraddling θ f s = (straddleLife 1 f) ^ (-(1 / θ)) *
      (f.1 (straddleClock f ⟨s, s.2.1⟩) - f.1 (straddleStart 1 f)) := by
  exact hp ⟨s, s.2.1⟩

private theorem leftLim_normalizedStraddling {θ : ℝ} {f : DLoc}
    (hs : cutValid (straddleStart 1 f) (straddleEnd 1 f) f)
    (hp : ∀ s : ℝ≥0, (normalizeExc θ (straddlingExcursion 1 f)).path.1 s =
      (straddleLife 1 f) ^ (-(1 / θ)) *
        (f.1 (min (straddleStart 1 f + (straddleEnd 1 f - straddleStart 1 f) * s)
          (straddleEnd 1 f)) - f.1 (straddleStart 1 f)))
    {s : ℝ≥0} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Function.leftLim (normalizedStraddling θ f) ⟨s, s.2, hs1⟩ =
      (straddleLife 1 f) ^ (-(1 / θ)) *
        (Function.leftLim f.1 (straddleClock f s) - f.1 (straddleStart 1 f)) := by
  let A (u : ℝ≥0) :=
    straddleStart 1 f + (straddleEnd 1 f - straddleStart 1 f) * u
  have hclock : Tendsto (straddleClock f) (𝓝[<] s) (𝓝[<] straddleClock f s) := by
    have hcont : Continuous (straddleClock f) := by unfold straddleClock; fun_prop
    refine tendsto_nhdsWithin_iff.mpr
      ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hA : A u < A s := by
      have hmul := mul_lt_mul_of_pos_left (show u < s from hu) (tsub_pos_of_lt hs.1)
      dsimp only [A]
      gcongr
    have hbound : A s ≤ straddleEnd 1 f := straddleClock_le_end hs.1.le hs1
    change min (A u) (straddleEnd 1 f) < min (A s) (straddleEnd 1 f)
    exact (min_le_left _ _).trans_lt (lt_min hA (hA.trans_le hbound))
  let v : unitInterval := ⟨s, s.2, hs1⟩
  let inc (u : unitInterval) : ℝ≥0 := ⟨u, u.2.1⟩
  let : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  have hi : Tendsto inc (𝓝[<] v) (𝓝[<] s) := by
    have hc : Continuous inc := continuous_subtype_val.subtype_mk fun u => u.2.1
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  apply leftLim_eq_of_tendsto
  have ht := (f.2.tendsto_nhdsLT_leftLim (straddleClock f s)).comp (hclock.comp hi)
  apply ((ht.sub_const (f.1 (straddleStart 1 f))).const_mul
    ((straddleLife 1 f) ^ (-(1 / θ)))).congr'
  exact Eventually.of_forall fun u => (eval_normalizedStraddling hp u).symm

private theorem straddleClock_eq {f : DLoc}
    (hs : straddleStart 1 f < straddleEnd 1 f) (s : unitInterval) :
    (straddleClock f ⟨s, s.2.1⟩ : ℝ) =
      straddleStart 1 f + ((straddleEnd 1 f : ℝ) - straddleStart 1 f) * s := by
  unfold straddleClock
  have hm := straddleClock_le_end (s := (⟨s, s.2.1⟩ : ℝ≥0)) hs.le s.2.2
  rw [min_eq_left hm]
  rw [NNReal.coe_add]
  congr 1
  change ((straddleEnd 1 f - straddleStart 1 f : ℝ≥0) : ℝ) * s = _
  rw [NNReal.coe_sub hs.le]

private theorem straddleClock_strictMono {f : DLoc}
    (hs : straddleStart 1 f < straddleEnd 1 f) :
    StrictMono (fun s : unitInterval => straddleClock f ⟨s, s.2.1⟩) := by
  intro s t hst
  change (straddleClock f ⟨s, s.2.1⟩ : ℝ) < straddleClock f ⟨t, t.2.1⟩
  rw [straddleClock_eq hs, straddleClock_eq hs]
  have hd : (0 : ℝ) < (straddleEnd 1 f : ℝ) - straddleStart 1 f := sub_pos.mpr hs
  linarith only [mul_lt_mul_of_pos_left (show (s : ℝ) < t from hst) hd]

private theorem straddleClock_endpoints {f : DLoc}
    (hs : straddleStart 1 f < straddleEnd 1 f) :
    straddleClock f 0 = straddleStart 1 f ∧ straddleClock f 1 = straddleEnd 1 f := by
  simp [straddleClock, min_eq_left hs.le, add_tsub_cancel_of_le hs.le]

private theorem exists_straddleClock_eq {f : DLoc}
    (hs : straddleStart 1 f < straddleEnd 1 f) {u : ℝ≥0}
    (hu : u ∈ Icc (straddleStart 1 f) (straddleEnd 1 f)) :
    ∃ s : unitInterval, straddleClock f ⟨s, s.2.1⟩ = u := by
  let d : ℝ := (straddleEnd 1 f : ℝ) - straddleStart 1 f
  have hd : 0 < d := sub_pos.mpr hs
  let s : unitInterval := ⟨((u : ℝ) - straddleStart 1 f) / d,
    div_nonneg (sub_nonneg.mpr hu.1) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right (show (u : ℝ) ≤ straddleEnd 1 f from hu.2) _)⟩
  refine ⟨s, NNReal.coe_injective ?_⟩
  rw [straddleClock_eq hs]
  change (straddleStart 1 f : ℝ) + d * (((u : ℝ) - straddleStart 1 f) / d) = u
  field_simp
  ring

/-- Almost surely under the normalized stable excursion law, nonzero jump times are dense in the
unit interval. This is H0 of [Kortchemski2014], Proposition 2.10, using `DenseJumpTimes`. -/
theorem ae_denseJumpTimes_levyExcLaw {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), DenseJumpTimes Z := by
  apply ae_normalizedStraddling_of_host ⟨hθ.1, hθ.2.le⟩
  filter_upwards [ae_straddle_spec ⟨hθ.1, hθ.2.le⟩ (t := 1) zero_lt_one,
    ae_normalize_straddling_path ⟨hθ.1, hθ.2.le⟩ (t := 1) zero_lt_one,
    ae_forall_exists_pos_jump ⟨hθ.1, hθ.2.le⟩ hθ.2] with f hs hp hj
  have hc := hs.2.2.2.2.1
  let C : unitInterval → ℝ≥0 := fun s => straddleClock f ⟨s, s.2.1⟩
  have hC : StrictMono C := straddleClock_strictMono hc.1
  have hzero : C 0 = straddleStart 1 f := (straddleClock_endpoints hc.1).1
  have hone : C 1 = straddleEnd 1 f := (straddleClock_endpoints hc.1).2
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨u, hu, hju⟩ := hj (C a) (C b) (hC hab)
  obtain ⟨s, hsu⟩ := exists_straddleClock_eq hc.1
    ⟨(hzero ▸ hC.monotone (bot_le (a := a))).trans hu.1.le,
      hu.2.le.trans (hone ▸ hC.monotone (le_top (a := b)))⟩
  change C s = u at hsu
  have has : a < s := hC.lt_iff_lt.mp (hsu ▸ hu.1)
  have hsb : s < b := hC.lt_iff_lt.mp (hsu ▸ hu.2)
  refine ⟨s, ?_, has, hsb⟩
  have hs0 : 0 < (⟨s, s.2.1⟩ : ℝ≥0) := (bot_le.trans_lt has : (0 : unitInterval) < s)
  change _ - _ ≠ (0 : ℝ)
  have hl : Function.leftLim (normalizedStraddling θ f) s = _ :=
    leftLim_normalizedStraddling hc hp hs0 s.2.2
  rw [eval_normalizedStraddling hp, hl]
  change _ * (f.1 (C s) - _) - _ * (Function.leftLim f.1 (C s) - _) ≠ _
  rw [hsu]
  exact sub_ne_zero.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hju _)
    (Real.rpow_pos_of_pos (straddleLife_pos_of_spec hc) _)).ne'

/-- Almost surely, two interior minimizers of the same unit-interval window coincide. This is H1
of [Kortchemski2014], Proposition 2.10, with the existing window infimum and endpoint conventions.
-/
theorem ae_distinctIntervalMinima_levyExcLaw {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), DistinctIntervalMinima Z := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  apply ae_normalizedStraddling_of_host hθ'
  filter_upwards [ae_straddle_spec hθ' (t := 1) zero_lt_one,
    ae_normalize_straddling_path hθ' (t := 1) zero_lt_one,
    ae_rationalWindowMinima hθ'] with f hs hp hm
  have hc := hs.2.2.2.2.1
  let C : unitInterval → ℝ≥0 := fun s => straddleClock f ⟨s, s.2.1⟩
  have hC : StrictMono C := straddleClock_strictMono hc.1
  have hzero : C 0 = straddleStart 1 f := (straddleClock_endpoints hc.1).1
  have hone : C 1 = straddleEnd 1 f := (straddleClock_endpoints hc.1).2
  have hscale := Real.rpow_pos_of_pos (straddleLife_pos_of_spec hc) (-(1 / θ))
  intro a b _ u v hu hmu hv hmv
  obtain ⟨r, har, hruv⟩ := exists_nnrat_btwn (lt_min (hC hu.1) (hC hv.1))
  obtain ⟨q, huvq, hqb⟩ := exists_nnrat_btwn (max_lt (hC hu.2) (hC hv.2))
  have hru : (r : ℝ≥0) < C u := hruv.trans_le (min_le_left _ _)
  have hrq : (r : ℝ≥0) < (q : ℝ≥0) := hru.trans ((le_max_left _ _).trans_lt huvq)
  let W := DLoc.restrict ((q : ℝ≥0) - (r : ℝ≥0)) (DLoc.shift r f)
  have hminimum (t : unitInterval) (hmt : normalizedStraddling θ f t =
      cadlagWindowInf (normalizedStraddling θ f) a b)
      (hrt : (r : ℝ≥0) ≤ C t) (htq : C t ≤ (q : ℝ≥0)) :
      IsGenMinimizer W (shiftedWindowTime r (C t) q hrt htq) := by
    let w := shiftedWindowTime r (C t) q hrt htq
    change genVal W w = ⨅ z, W z
    let : Nonempty (Icc (0 : ℝ) (((q : ℝ≥0) - r : ℝ≥0) : ℝ)) :=
      ⟨⟨0, le_rfl, ((q : ℝ≥0) - r).2⟩⟩
    apply le_antisymm _ (iInf_le_genVal W w)
    apply le_ciInf
    intro z
    let zz : ℝ≥0 := ⟨(z : ℝ), z.2.1⟩
    let j : ℝ≥0 := (r : ℝ≥0) + zz
    have hrj : (r : ℝ≥0) ≤ j := le_self_add
    have hjq : j ≤ (q : ℝ≥0) := by
      have hz : zz ≤ (q : ℝ≥0) - r := z.2.2
      exact (add_le_add_right hz (r : ℝ≥0)).trans_eq (add_tsub_cancel_of_le hrq.le)
    obtain ⟨i, hi⟩ := exists_straddleClock_eq hc.1
      ⟨(hzero ▸ hC.monotone (bot_le (a := a))).trans (har.le.trans hrj),
        hjq.trans (hqb.le.trans (hone ▸ hC.monotone (le_top (a := b))))⟩
    change C i = j at hi
    have hai : a ≤ i := hC.le_iff_le.mp (hi ▸ har.le.trans hrj)
    have hib : i ≤ b := hC.le_iff_le.mp (hi ▸ hjq.trans hqb.le)
    have hle := (hmt.trans_le (cadlagWindowInf_le _ ⟨hai, hib⟩))
    rw [eval_normalizedStraddling hp, eval_normalizedStraddling hp] at hle
    have hfi : f.1 (C t) ≤ f.1 j := by
      rw [← hi]
      exact (sub_le_sub_iff_right _).mp (le_of_mul_le_mul_left hle hscale)
    apply (min_le_right _ _).trans
    let ww : ℝ≥0 := ⟨(w : ℝ), w.2.1⟩
    have hw : ww = C t - (r : ℝ≥0) := NNReal.eq (NNReal.coe_sub hrt).symm
    change f.1 ((r : ℝ≥0) + ww) - f.1 r ≤ f.1 j - f.1 r
    rw [hw, add_tsub_cancel_of_le hrt]
    exact sub_le_sub_right hfi _
  have hgu := hminimum u hmu hru.le ((le_max_left _ _).trans huvq.le)
  have hgv := hminimum v hmv (hruv.le.trans (min_le_right _ _))
    ((le_max_right _ _).trans huvq.le)
  have he := (hm r q hrq _ hgu).2 _ hgv
  have he' := congrArg Subtype.val he
  change (C v : ℝ) - (r : ℝ≥0) = (C u : ℝ) - (r : ℝ≥0) at he'
  exact (hC.injective (NNReal.coe_injective (sub_left_inj.mp he'))).symm

/-- Almost surely, after every positive jump at an interior time, every admissible right window
has infimum strictly below the post-jump value. This is H2 of [Kortchemski2014], Proposition 2.10.
-/
theorem ae_dropsAfterPositiveJump_levyExcLaw {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), DropsAfterPositiveJump Z := by
  apply ae_normalizedStraddling_of_host ⟨hθ.1, hθ.2.le⟩
  filter_upwards [ae_straddle_spec ⟨hθ.1, hθ.2.le⟩ (t := 1) zero_lt_one,
    ae_normalize_straddling_path ⟨hθ.1, hθ.2.le⟩ (t := 1) zero_lt_one,
    ae_regular_after_jumps_stableLocalLaw ⟨hθ.1, hθ.2.le⟩] with f hs hp hj
  have hc := hs.2.2.2.2.1
  let C : unitInterval → ℝ≥0 := fun s => straddleClock f ⟨s, s.2.1⟩
  have hC : StrictMono C := straddleClock_strictMono hc.1
  have hzero : C 0 = straddleStart 1 f := (straddleClock_endpoints hc.1).1
  have hone : C 1 = straddleEnd 1 f := (straddleClock_endpoints hc.1).2
  have hscale := Real.rpow_pos_of_pos (straddleLife_pos_of_spec hc) (-(1 / θ))
  intro t ht _ hjt ε hε hεt
  let b : unitInterval := ⟨t + ε, by linarith [t.2.1], by linarith⟩
  have htb : t < b := by change (t : ℝ) < t + ε; linarith
  have htpos : 0 < (⟨t, t.2.1⟩ : ℝ≥0) := ht
  have hct : 0 < C t := zero_le.trans_lt (hC ht)
  have hl : Function.leftLim (normalizedStraddling θ f) t = _ :=
    leftLim_normalizedStraddling hc hp htpos t.2.2
  rw [eval_normalizedStraddling hp, hl, sub_pos] at hjt
  have hjump : f.1 (C t) ≠ Function.leftLim f.1 (C t) :=
    ((sub_lt_sub_iff_right _).mp (lt_of_mul_lt_mul_left hjt hscale.le)).ne'
  obtain ⟨v, hv, hvb, hvt⟩ :=
    (hj (C t) hct hjump (C b - C t) (tsub_pos_of_lt (hC htb))).1
  have htv : C t < C t + v := by exact lt_add_of_pos_right _ hv
  have hvC : C t + v < C b := by
    calc
      C t + v < C t + (C b - C t) := by gcongr
      _ = C b := add_tsub_cancel_of_le (hC htb).le
  obtain ⟨s, hsu⟩ := exists_straddleClock_eq hc.1
    ⟨(hzero ▸ hC.monotone (bot_le (a := t))).trans htv.le,
      hvC.le.trans (hone ▸ hC.monotone (le_top (a := b)))⟩
  change C s = C t + v at hsu
  have hts : t < s := hC.lt_iff_lt.mp (hsu ▸ htv)
  have hsb : s < b := hC.lt_iff_lt.mp (hsu ▸ hvC)
  refine (cadlagWindowInf_le _ ⟨hts.le, hsb.le⟩).trans_lt ?_
  rw [eval_normalizedStraddling hp, eval_normalizedStraddling hp]
  change _ * (f.1 (C s) - _) < _ * (f.1 (C t) - _)
  rw [hsu]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hvt _) hscale

private theorem ae_reversedPrefix_extension {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {P : DLoc → Prop} (hP : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), P f)
    {b : ℝ≥0} (hb : 0 < b) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∃ g : DLoc,
      (∀ u ≤ b, g.1 u = (reversedAt b f).1 u) ∧ P g := by
  let μ : Measure DLoc := stableLocalLaw θ
  have h : ∀ᵐ w ∂μ.map (DLoc.restrict b), ∃ g : DLoc, DLoc.restrict b g = w ∧ P g := by
    apply ae_map_of_ae_preimage (DLoc.measurable_restrict b).aemeasurable
    filter_upwards [hP] with g hg
    exact ⟨g, rfl, hg⟩
  have hmap : μ.map (fun f => DLoc.restrict b (reversedAt b f)) = μ.map (DLoc.restrict b) :=
    map_restrict_reversedAt_stableLocalLaw hθ hb
  rw [← hmap] at h
  have hm : Measurable (fun f => DLoc.restrict b (reversedAt b f)) :=
    (DLoc.measurable_restrict b).comp
      (measurable_reversedAt_uncurry.comp (measurable_const.prodMk measurable_id))
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with f hf
  obtain ⟨g, he, hg⟩ := hf
  refine ⟨g, fun u hu => ?_, hg⟩
  exact congrArg (fun w : D (b : ℝ) ℝ => w ⟨u, u.2, hu⟩) he

private theorem leftLim_of_reversedPrefix {b u : ℝ≥0} {f g : DLoc}
    (h : ∀ v ≤ b, g.1 v = (reversedAt b f).1 v) (hu : 0 < u) (hub : u ≤ b) :
    Function.leftLim g.1 u = f.1 b - f.1 (b - u) := by
  let : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  apply leftLim_eq_of_tendsto
  have hrev : Tendsto (fun v : ℝ≥0 => b - v) (𝓝[<] u) (𝓝[>] (b - u)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.sub continuous_id).continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact tsub_lt_tsub_left_of_le hub hv
  have hlim : Tendsto (Function.leftLim f.1) (𝓝[>] (b - u)) (𝓝 (f.1 (b - u))) := by
    apply (closed_nhds_basis (f.1 (b - u))).tendsto_right_iff.2
    rintro V ⟨hV, hclosed⟩
    obtain ⟨c, hc, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one (b - u))).mp
      ((f.2.isRightContinuous (b - u)).eventually hV)
    filter_upwards [Ioo_mem_nhdsGT hc] with x hx
    apply hclosed.mem_of_mapClusterPt (mapClusterPt_leftLim f.1 x)
    filter_upwards [Ioo_mem_nhdsLE_of_mem hx] with y hy
    exact hsub hy
  apply (tendsto_const_nhds.sub (hlim.comp hrev)).congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hvb : v ≤ b := (show v < u from hv).le.trans hub
  rw [h v hvb, reversedAt_apply, reversedPath, min_eq_left hvb, Function.comp_apply]

/-- Almost surely, before every positive jump at an interior time, every admissible left window
has infimum strictly below the pre-jump left limit. This is H3 of [Kortchemski2014],
Proposition 2.10. -/
theorem ae_dropsBeforePositiveJump_levyExcLaw {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), DropsBeforePositiveJump Z := by
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hrev : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ n : ℕ, 0 < n → ∃ g : DLoc,
      (∀ u ≤ (n : ℝ≥0), g.1 u = (reversedAt n f).1 u) ∧
      ∀ t : ℝ≥0, 0 < t → g.1 t ≠ Function.leftLim g.1 t → ∀ ε : ℝ≥0, 0 < ε →
        ∃ v : ℝ≥0, 0 < v ∧ v < ε ∧ g.1 t < g.1 (t + v) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : 0 < n
    · have hp := (ae_regular_after_jumps_stableLocalLaw hθ').mono fun g hg t ht hj ε hε =>
        (hg t ht hj ε hε).2
      exact (ae_reversedPrefix_extension hθ' hp (by exact_mod_cast hn)).mono fun _ hg _ => hg
    · exact Eventually.of_forall fun _ h => (hn h).elim
  apply ae_normalizedStraddling_of_host hθ'
  filter_upwards [ae_straddle_spec hθ' (t := 1) zero_lt_one,
    ae_normalize_straddling_path hθ' (t := 1) zero_lt_one, hrev] with f hs hp hf
  have hc := hs.2.2.2.2.1
  let C : unitInterval → ℝ≥0 := fun s => straddleClock f ⟨s, s.2.1⟩
  have hC : StrictMono C := straddleClock_strictMono hc.1
  have hzero : C 0 = straddleStart 1 f := (straddleClock_endpoints hc.1).1
  have hone : C 1 = straddleEnd 1 f := (straddleClock_endpoints hc.1).2
  have hscale := Real.rpow_pos_of_pos (straddleLife_pos_of_spec hc) (-(1 / θ))
  intro t ht _ hJ ε hε hεt
  let a : unitInterval := ⟨t - ε, sub_nonneg.mpr hεt, by linarith [t.2.2]⟩
  have hat : a < t := by change (t : ℝ) - ε < t; linarith
  have ht0 : 0 < (⟨t, t.2.1⟩ : ℝ≥0) := ht
  have hleft : Function.leftLim (normalizedStraddling θ f) t =
      (straddleLife 1 f) ^ (-(1 / θ)) *
        (Function.leftLim f.1 (C t) - f.1 (straddleStart 1 f)) :=
    leftLim_normalizedStraddling hc hp ht0 t.2.2
  rw [eval_normalizedStraddling hp, hleft, sub_pos] at hJ
  have hJ' : Function.leftLim f.1 (C t) < f.1 (C t) :=
    (sub_lt_sub_iff_right _).mp (lt_of_mul_lt_mul_left hJ hscale.le)
  obtain ⟨n, hn⟩ := exists_nat_gt (C t)
  have hn0 : 0 < n := by exact_mod_cast zero_le.trans_lt hn
  obtain ⟨g, hg, hreg⟩ := hf n hn0
  let b : ℝ≥0 := n
  let w := b - C t
  have hw : 0 < w := tsub_pos_of_lt hn
  have hwb : w ≤ b := tsub_le_self
  have htime : b - w = C t := tsub_tsub_cancel_of_le hn.le
  have hval (u : ℝ≥0) (hu : u ≤ b) : g.1 u = f.1 b - Function.leftLim f.1 (b - u) := by
    rw [hg u hu, reversedAt_apply, reversedPath, min_eq_left hu]
  have hL : Function.leftLim g.1 w < g.1 w := by
    rw [leftLim_of_reversedPrefix hg hw hwb, hval w hwb, htime]
    exact sub_lt_sub_left hJ' _
  have hd : w < b - C a := tsub_lt_tsub_left_of_le hn.le (hC hat)
  obtain ⟨v, hv, hv', hreg'⟩ := hreg w hw hL.ne' (b - C a - w) (tsub_pos_of_lt hd)
  have hbv : w + v < b - C a := by
    calc
      w + v < w + (b - C a - w) := by gcongr
      _ = b - C a := add_tsub_cancel_of_le hd.le
  let r := b - (w + v)
  have har : C a < r := by
    have hh := tsub_lt_tsub_left_of_le (show b - C a ≤ b from tsub_le_self) hbv
    rwa [tsub_tsub_cancel_of_le ((hC hat).le.trans hn.le)] at hh
  have hrt : r < C t := by
    have hh := tsub_lt_tsub_left_of_le (hbv.le.trans tsub_le_self)
      (lt_add_of_pos_right w hv)
    rwa [htime] at hh
  have hL' : Function.leftLim f.1 r < Function.leftLim f.1 (C t) := by
    rw [hval w hwb, hval (w + v) (hbv.le.trans tsub_le_self), htime] at hreg'
    exact (sub_lt_sub_iff_left _).mp hreg'
  have hnear := (f.2.tendsto_nhdsLT_leftLim r).eventually (isOpen_Iio.mem_nhds hL')
  let : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨C a, har⟩
  have hm : ∀ᶠ u in 𝓝[<] r, u ∈ Ioo (C a) r := Ioo_mem_nhdsLT har
  obtain ⟨u, hu, huv⟩ := (hm.and hnear).exists
  obtain ⟨s, hsu⟩ := exists_straddleClock_eq hc.1
    ⟨(hzero ▸ hC.monotone (bot_le (a := a))).trans hu.1.le,
      (hu.2.trans hrt).le.trans (hone ▸ hC.monotone (le_top (a := t)))⟩
  change C s = u at hsu
  have has : a < s := hC.lt_iff_lt.mp (hsu ▸ hu.1)
  have hst : s < t := hC.lt_iff_lt.mp (hsu ▸ hu.2.trans hrt)
  refine (cadlagWindowInf_le _ ⟨has.le, hst.le⟩).trans_lt ?_
  rw [eval_normalizedStraddling hp, hleft]
  change _ * (f.1 (C s) - _) < _ * (Function.leftLim f.1 (C t) - _)
  rw [hsu]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right huv _) hscale

/-- First passage from `q` to the running supremum, with strict overshoot and the
left-limit bound retained for reversal. The strict window includes `q`. -/
private def IsFirstPassageOvershoot (f : DLoc) (q T : ℝ≥0) : Prop :=
  q < T ∧
    (∀ u : ℝ≥0, q ≤ u → u < T → f.1 u < supRunning f q) ∧
    Function.leftLim f.1 T ≤ supRunning f q ∧
    supRunning f q < f.1 T

/-- The running supremum is a pure-jump function on every natural-number horizon. -/
private theorem ae_natural_supRunning_pureJump {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ n : ℕ,
      Exhaustion.PureJumpOn (supRunning f) n := by
  exact ae_all_iff.mpr (fun n : ℕ => Exhaustion.ae_supRunning_pureJump hθ (n : ℝ≥0))

private def IsStrictPassageGap (a : ℝ) (f : DLoc) : Prop :=
  ∃ t : ℝ≥0, 0 < t ∧ a < f.1 t ∧ ∃ b < a, ∀ u < t, f.1 u ≤ b

private theorem measurableSet_strictPassageGap :
    MeasurableSet {p : ℝ × DLoc | IsStrictPassageGap p.1 p.2} := by
  let τ (b : ℚ) (p : ℝ × DLoc) := DLoc.strictPassageAbove (b : ℝ) p.2
  let time (b : ℚ) (p : ℝ × DLoc) := (τ b p).untopA
  let A (b : ℚ) : Set (ℝ × DLoc) :=
    {p | (b : ℝ) < p.1 ∧ τ b p < ⊤ ∧ 0 < time b p ∧ p.1 < p.2.1 (time b p)}
  -- A rational threshold strictly inside the same jump interval has the same passage time.
  have he : {p : ℝ × DLoc | IsStrictPassageGap p.1 p.2} = ⋃ b, A b := by
    ext p
    simp only [A, mem_ofPred_eq, mem_iUnion]
    have hbefore (t : ℝ≥0) (b : ℚ) :
        (t : WithTop ℝ≥0) ≤ τ b p ↔ ∀ u < t, p.2.1 u ≤ (b : ℝ) := by
      simp only [τ, DLoc.strictPassageAbove, le_iInf_iff, WithTop.coe_le_coe]
      exact forall_congr' fun _ => ⟨fun h hu => le_of_not_gt fun h' =>
        (not_le_of_gt hu) (h h'), fun h h' => le_of_not_gt fun hu => (not_le_of_gt h') (h hu)⟩
    constructor
    · rintro ⟨t, ht, ha, b, hb, hbound⟩
      obtain ⟨c, hbc, hca⟩ := exists_rat_btwn hb
      have hτ : τ c p = (t : WithTop ℝ≥0) := by
        apply le_antisymm
        · exact iInf_le_of_le t (iInf_le_of_le (hca.trans ha) le_rfl)
        · exact (hbefore t c).mpr fun u hu => (hbound u hu).trans hbc.le
      have htime : time c p = t := by unfold time; rw [hτ]; rfl
      exact ⟨c, hca, hτ ▸ WithTop.coe_lt_top t, htime ▸ ht, htime ▸ ha⟩
    · rintro ⟨b, hb, hτ, ht, ha⟩
      obtain ⟨t, hT⟩ := WithTop.ne_top_iff_exists.mp hτ.ne
      have htime : time b p = t := by unfold time; rw [← hT]; rfl
      have hpast : (t : WithTop ℝ≥0) ≤ τ b p := by rw [hT]
      rw [htime] at ht ha
      exact ⟨t, ht, ha, b, hb, (hbefore t b).mp hpast⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro b
  have hm : Measurable (τ b) :=
    (DLoc.isStoppingTime_strictPassageAbove (b : ℝ)).measurable'.comp measurable_snd
  have ht : Measurable (time b) := WithTop.measurable_untopA.comp hm
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt hm measurable_const).inter
      ((measurableSet_lt measurable_const ht).inter (measurableSet_lt measurable_fst
        (DLoc.measurable_eval₂.comp (measurable_snd.prodMk ht)))))

private theorem ae_unbounded_supRunning {θ : ℝ} (hθ' : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      ∀ a : ℝ, ∃ n : ℕ, a < supRunning f n := by
  let μ : Measure DLoc := stableLocalLaw θ
  suffices h : ∀ᵐ f ∂μ, ∀ k : ℕ, ∃ n : ℕ, (k : ℝ) < supRunning f n by
    filter_upwards [h] with f hf a
    obtain ⟨k, hk⟩ := exists_nat_gt a
    obtain ⟨n, hn⟩ := hf k
    exact ⟨n, hk.trans hn⟩
  apply ae_all_iff.mpr
  intro k
  let A (b : ℝ) : Set DLoc := ⋂ n : ℕ, {f | supRunning f n ≤ b}
  have hA (b : ℝ) : MeasurableSet (A b) :=
    MeasurableSet.iInter fun n => measurableSet_le (measurable_supRunning n) measurable_const
  have hpoint (f : DLoc) (b : ℝ) : f ∈ A b ↔ ∀ u, f.1 u ≤ b := by
    simp only [A, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h u => ?_, fun h n => supRunning_le f n fun v => h v⟩
    obtain ⟨n, hn⟩ := exists_nat_gt u
    exact (eval_le_supRunning f hn.le).trans (h n)
  have hscale (c : ℝ) (hc : 0 < c) :
      μ (A k) = μ (A ((k : ℝ) / c ^ (1 / θ))) := by
    let C : Ioi (0 : ℝ) := ⟨c, hc⟩
    have hc' : 0 < c.toNNReal := Real.toNNReal_pos.mpr hc
    have ha := Real.rpow_pos_of_pos hc (1 / θ)
    have hmap : μ.map (scaleLoc θ C) = μ := map_scaleLoc_stableLocalLaw hθ' C
    conv_lhs => rw [← hmap, Measure.map_apply (measurable_scaleLoc θ C) (hA _)]
    congr 1
    ext f
    simp only [mem_preimage, hpoint]
    constructor
    · intro h u
      have hu := h (u * c.toNNReal)
      change c ^ (1 / θ) * f.1 (u * c.toNNReal / c.toNNReal) ≤ k at hu
      rw [mul_div_cancel_right₀ _ hc'.ne'] at hu
      exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hu)
    · intro h u
      change c ^ (1 / θ) * f.1 (u / c.toNNReal) ≤ k
      rw [mul_comm]
      exact (le_div_iff₀ ha).mp (h _)
  have hscale' (n : ℕ) : μ (A k) = μ (A ((k : ℝ) / (n + 1))) := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hw : (((n : ℝ) + 1) ^ θ) ^ (1 / θ) = (n : ℝ) + 1 := by
      rw [← Real.rpow_mul hn.le, mul_one_div_cancel (by linarith [hθ'.1]), Real.rpow_one]
    simpa only [hw] using hscale (((n : ℝ) + 1) ^ θ) (Real.rpow_pos_of_pos hn _)
  have he : (⋂ n : ℕ, A ((k : ℝ) / (n + 1))) = A 0 := by
    ext f
    simp only [mem_iInter, hpoint]
    constructor
    · intro hn u
      have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k : ℝ)
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hlim)
      intro n
      simpa only [div_eq_mul_inv] using hn n u
    · exact fun h n u => (h u).trans (by positivity)
  have ha : Antitone (fun n : ℕ => A ((k : ℝ) / (n + 1))) := by
    intro m n hmn f hf
    rw [hpoint] at hf ⊢
    intro u
    exact (hf u).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn))
  have hz : μ (A 0) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_eval_zero_stableLocalLaw hθ', ae_regularAboveAtZero_stableLocalLaw hθ']
      with f h0 hreg
    intro hf
    obtain ⟨t, _, _, ht⟩ := hreg 1 zero_lt_one
    exact (not_lt_of_ge ((hpoint f 0).mp hf t)) (h0 ▸ ht)
  have hzero : μ (A k) = 0 := by
    rw [← he, ha.measure_iInter (fun n => (hA _).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩] at hz
    simpa only [← hscale', iInf_const] using hz
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with f hf
  simpa only [A, mem_iInter, mem_ofPred_eq, not_forall, not_le] using hf

private theorem ae_volume_strictPassageGap {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      ∀ᵐ a ∂(volume : Measure ℝ), 0 < a → IsStrictPassageGap a f := by
  classical
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  filter_upwards [ae_natural_supRunning_pureJump hθ, ae_unbounded_supRunning hθ',
    ae_eval_zero_stableLocalLaw hθ'] with f hp hu h0
  -- The disjoint open jump intervals use up the whole increase of the supremum.
  have hcover (n : ℕ) :
      volume ({a | 0 < a ∧ a < supRunning f n ∧ ¬ IsStrictPassageGap a f} : Set ℝ) = 0 := by
    let S := supRunning f
    let J (t : ℝ≥0) := Ioo (Function.leftLim S t) (S t)
    let A := {t : ℝ≥0 | (0 < t ∧ t ≤ n) ∧ (J t).Nonempty}
    have hd : A.PairwiseDisjoint J := by
      intro t ht u hu hne
      rcases lt_or_gt_of_ne hne with htu | hut
      · exact disjoint_left.mpr fun a ha hb =>
          (not_lt_of_ge ((monotone_supRunning f).le_leftLim htu)) (hb.1.trans ha.2)
      · exact disjoint_left.mpr fun a ha hb =>
          (not_lt_of_ge ((monotone_supRunning f).le_leftLim hut)) (ha.1.trans hb.2)
    have hcount : Countable A :=
      (hd.countable_of_isOpen (fun _ _ => isOpen_Ioo) fun t ht => ht.2).to_subtype
    let U := ⋃ t : A, J t
    have hmU : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_Ioo
    have hsub : U ⊆ Ioo 0 (S n) := by
      intro a ha
      obtain ⟨t, ht⟩ := mem_iUnion.mp ha
      have hS0 : S 0 = 0 := (supRunning_zero f).trans h0
      have hleft : S 0 ≤ Function.leftLim S t := (monotone_supRunning f).le_leftLim t.2.1.1
      rw [hS0] at hleft
      exact ⟨hleft.trans_lt ht.1, ht.2.trans_le (monotone_supRunning f t.2.1.2)⟩
    let j (t : ℝ≥0) := if 0 < t ∧ t ≤ n then S t - Function.leftLim S t else 0
    have hj : HasSum j (S n - S 0) := hp n
    have hn (t : ℝ≥0) : 0 ≤ j t := by
      dsimp [j]
      split_ifs
      · exact sub_nonneg.mpr ((monotone_supRunning f).leftLim_le le_rfl)
      · rfl
    have hsupport : Function.support j ⊆ A := by
      intro t ht
      change j t ≠ 0 at ht
      by_cases hwin : 0 < t ∧ t ≤ n
      · refine ⟨hwin, nonempty_Ioo.mpr ?_⟩
        exact lt_of_le_of_ne ((monotone_supRunning f).leftLim_le le_rfl)
          (Ne.symm (sub_ne_zero.mp (by simpa only [j, ite_eq_left hwin] using ht)))
      · exact False.elim (ht (ite_eq_right hwin))
    have hsum : volume U = volume (Ioo 0 (S n)) := by
      rw [measure_iUnion (hd.subtype _) (fun _ => measurableSet_Ioo)]
      simp only [J, Real.volume_Ioo]
      have he : (fun t : A => ENNReal.ofReal (S t - Function.leftLim S t)) =
          fun t : A => ENNReal.ofReal (j t) := by
        funext t
        rw [show j t = S t - Function.leftLim S t from ite_eq_left t.2.1]
      rw [he, ← ENNReal.ofReal_tsum_of_nonneg (fun t : A => hn t)
        (hj.summable.subtype (· ∈ A)),
        tsum_subtype_eq_of_support_subset hsupport, hj.tsum_eq,
        show S 0 = 0 from (supRunning_zero f).trans h0]
    have hnull : volume (Ioo 0 (S n) \ U) = 0 := by
      rw [measure_sdiff hsub hmU.nullMeasurableSet
        (ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono hsub)), hsum, tsub_self]
    apply measure_mono_null _ hnull
    rintro a ⟨ha, han, hbad⟩
    refine ⟨⟨ha, han⟩, fun hU => hbad ?_⟩
    obtain ⟨t, ht⟩ := mem_iUnion.mp hU
    have hbound (u : ℝ≥0) (hut : u < t) : f.1 u ≤ Function.leftLim S t :=
      (eval_le_supRunning f le_rfl).trans ((monotone_supRunning f).le_leftLim hut)
    refine ⟨t, t.2.1.1, ?_, Function.leftLim S t, ht.1, hbound⟩
    by_contra! he
    exact (not_lt_of_ge (supRunning_le f t fun u =>
      (lt_or_eq_of_le u.2).elim (fun hut => (hbound u hut).trans ht.1.le)
        (fun hut => by
          have htime : (u : ℝ≥0) = (t : ℝ≥0) := NNReal.eq hut
          change f.1 (u : ℝ≥0) ≤ a
          rw [htime]
          exact he))) ht.2
  have hnull : ∀ n : ℕ, ∀ᵐ a ∂(volume : Measure ℝ),
      ¬ (0 < a ∧ a < supRunning f n ∧ ¬ IsStrictPassageGap a f) :=
    fun n => measure_eq_zero_iff_ae_notMem.mp (hcover n)
  filter_upwards [ae_all_iff.mpr hnull] with a ha hpos
  obtain ⟨n, hn⟩ := hu a
  exact not_not.mp fun hbad => ha n ⟨hpos, hn, hbad⟩

private theorem measurableSet_pos_imp_strictPassageGap :
    MeasurableSet {p : ℝ × DLoc | 0 < p.1 → IsStrictPassageGap p.1 p.2} := by
  simp_rw [imp_iff_not_or]
  exact (measurableSet_lt measurable_const measurable_fst).compl.union
    measurableSet_strictPassageGap

private theorem ae_fixed_strictPassageGap {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ b : ℝ, 0 < b →
      ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), IsStrictPassageGap b f := by
  let μ : Measure DLoc := stableLocalLaw θ
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hgood :
      ∀ᵐ a ∂(volume : Measure ℝ), ∀ᵐ f ∂μ, 0 < a → IsStrictPassageGap a f :=
    (Measure.ae_ae_comm (μ := volume) (ν := μ) measurableSet_pos_imp_strictPassageGap).mpr
      (ae_volume_strictPassageGap hθ)
  obtain ⟨a, ha, hga⟩ : ∃ a : ℝ, 0 < a ∧ ∀ᵐ f ∂μ, IsStrictPassageGap a f := by
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    let : NeBot (ae ν) := ae_neBot.mpr (by simp [ν, Measure.restrict_eq_zero, Real.volume_Ioi])
    have h : ∀ᵐ a ∂ν, 0 < a ∧ ∀ᵐ f ∂μ, IsStrictPassageGap a f := by
      filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem measurableSet_Ioi] with a h ha
      exact ⟨ha, h.mono fun _ hf => hf ha⟩
    exact h.exists
  intro b hb
  let c : ℝ := (b / a) ^ θ
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hb ha) _
  let C : Ioi (0 : ℝ) := ⟨c, hc⟩
  have hd : 0 < c.toNNReal := Real.toNNReal_pos.mpr hc
  have hm : c ^ (1 / θ) = b / a := by
    dsimp [c]
    rw [← Real.rpow_mul (div_nonneg hb.le ha.le),
      mul_one_div_cancel (by linarith [hθ.1]), Real.rpow_one]
  have he : c ^ (1 / θ) * a = b := by
    rw [hm, div_mul_cancel₀ _ ha.ne']
  have hmap : μ.map (scaleLoc θ C) = μ := map_scaleLoc_stableLocalLaw hθ' C
  change ∀ᵐ f ∂μ, IsStrictPassageGap b f
  rw [← hmap]
  apply ae_map_of_ae_preimage (measurable_scaleLoc θ C).aemeasurable
  filter_upwards [hga] with f hf
  obtain ⟨t, ht, hval, d, hd', hpre⟩ := hf
  have hfac := Real.rpow_pos_of_pos hc (1 / θ)
  refine ⟨t * c.toNNReal, mul_pos ht hd, ?_, c ^ (1 / θ) * d, ?_, ?_⟩
  · change b < c ^ (1 / θ) * f.1 (t * c.toNNReal / c.toNNReal)
    rw [mul_div_cancel_right₀ _ hd.ne', ← he]
    exact mul_lt_mul_of_pos_left hval hfac
  · rw [← he]
    exact mul_lt_mul_of_pos_left hd' hfac
  · intro u hu
    change c ^ (1 / θ) * f.1 (u / c.toNNReal) ≤ c ^ (1 / θ) * d
    exact mul_le_mul_of_nonneg_left (hpre _ ((div_lt_iff₀ hd).mpr hu)) hfac.le

/-- Host first-passage overshoot simultaneously at every positive rational horizon. -/
private theorem ae_rational_firstPassageOvershoot {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ q : ℚ≥0, 0 < q →
      ∃ T : ℝ≥0, IsFirstPassageOvershoot f (q : ℝ≥0) T := by
  classical
  let μ : Measure DLoc := stableLocalLaw θ
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  let : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  apply ae_all_iff.mpr
  intro q
  by_cases hq : 0 < q
  · have hq' : 0 < (q : ℝ≥0) := by exact_mod_cast hq
    let r : ℝ≥0 := q
    let L (f : DLoc) := supReflectedFrom 0 f r
    have hLraw : Measurable[DLoc.rawFiltration r] L :=
      measurable_rawFiltration_supReflectedFrom 0 r
    have hL : Measurable L := hLraw.mono (DLoc.rawFiltration.le r) le_rfl
    have hi : IndepFun L (DLoc.shift r) μ :=
      indep_of_indep_of_le_left (indep_rawFiltration_shift_stableLocalLaw hθ' r) hLraw.comap_le
    have hpair : ∀ᵐ f ∂μ, 0 < L f → IsStrictPassageGap (L f) (DLoc.shift r f) := by
      apply ae_of_ae_map (hL.prodMk (DLoc.measurable_shift_fixed r)).aemeasurable
        (p := fun p : ℝ × DLoc => 0 < p.1 → IsStrictPassageGap p.1 p.2)
      rw [hi.map_prod_eq_prod_map_map hL.aemeasurable
        (DLoc.measurable_shift_fixed r).aemeasurable, map_shift_stableLocalLaw hθ' r]
      apply (Measure.ae_prod_iff_ae_ae measurableSet_pos_imp_strictPassageGap).mpr
      filter_upwards with b
      by_cases hb : 0 < b
      · exact (ae_fixed_strictPassageGap hθ b hb).mono fun f h _ => h
      · exact Eventually.of_forall fun _ h => (hb h).elim
    have hnonrecord : ∀ᵐ f ∂μ, 0 < L f := by
      have hr : (0 : ℝ) < r := hq'
      have hreg := (isStableLevyLaw_stableProcessLaw hθ' hr).ae_regular_at_zero hθ' hr
      rw [← map_restrict_stableLocalLaw hθ' hq',
        ← map_restrict_reversedAt_stableLocalLaw hθ' hq'] at hreg
      have hm : Measurable (fun f => DLoc.restrict r (reversedAt r f)) :=
        (DLoc.measurable_restrict r).comp
          (measurable_reversedAt_uncurry.comp (measurable_const.prodMk measurable_id))
      filter_upwards [ae_of_ae_map hm.aemeasurable hreg,
        ae_continuousAt_stableLocalLaw hθ' r, ae_eval_zero_stableLocalLaw hθ'] with f hf hc h0
      obtain ⟨u, _, hur, hval⟩ := (hf r hq').1
      let v : ℝ≥0 := ⟨u, u.2.1⟩
      have hvr : v < r := hur
      change (reversedAt r f).1 v < (reversedAt r f).1 0 at hval
      unfold L
      rw [supReflectedFrom_zero_apply h0, supReflected, sub_pos]
      simp only [reversedAt_apply, reversedPath, min_eq_left hvr.le, min_eq_left zero_le,
        tsub_zero, hc.continuousWithinAt.leftLim_eq, sub_self] at hval
      have hnot : f.1 r < Function.leftLim f.1 (r - v) := sub_neg.mp hval
      apply hnot.trans_le
      let : NeBot (𝓝[<] (r - v)) :=
        nhdsLT_neBot_of_exists_lt ⟨0, tsub_pos_of_lt hvr⟩
      apply le_of_tendsto (f.2.tendsto_nhdsLT_leftLim (r - v))
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact eval_le_supRunning f ((show w < r - v from hw).le.trans tsub_le_self)
    filter_upwards [hpair, hnonrecord, ae_eval_zero_stableLocalLaw hθ'] with f hgap hLpos h0 _
    obtain ⟨t, ht, hval, b, hb, hpast⟩ := hgap hLpos
    have hLeq : L f = supRunning f r - f.1 r := supReflectedFrom_zero_apply h0 r
    rw [hLeq] at hb hval
    refine ⟨r + t, lt_add_of_pos_right _ ht, ?_, ?_, ?_⟩
    · intro u hru hut
      have he : r + (u - r) = u := add_tsub_cancel_of_le hru
      have hu : u - r < t := by
        apply lt_of_add_lt_add_left (a := r)
        rwa [he]
      have hp := hpast (u - r) hu
      change f.1 (r + (u - r)) - f.1 r ≤ b at hp
      rw [he] at hp
      linarith only [hp, hb]
    · let : NeBot (𝓝[<] (r + t)) :=
        nhdsLT_neBot_of_exists_lt ⟨r, lt_add_of_pos_right _ ht⟩
      apply le_of_tendsto (f.2.tendsto_nhdsLT_leftLim (r + t))
      filter_upwards [Ioo_mem_nhdsLT (lt_add_of_pos_right r ht)] with u hu
      have hh := hpast (u - r) (tsub_lt_iff_left hu.1.le |>.mpr (by simpa [add_comm] using hu.2))
      change f.1 (r + (u - r)) - f.1 r ≤ b at hh
      rw [add_tsub_cancel_of_le hu.1.le] at hh
      linarith only [hh, hb]
    · change supRunning f r - f.1 r < f.1 (r + t) - f.1 r at hval
      linarith only [hval]
  · exact Eventually.of_forall fun _ h => (hq h).elim

/-- Almost surely, at an interior local minimum `Z t`, the supremum `s` of earlier times at which
`Z` is strictly below `Z t` is a positive-jump time with `Z (s-) < Z t`. This is H4 of
[Kortchemski2014], Proposition 2.10. -/
theorem ae_jumpsBeforeLocalMinimum_levyExcLaw {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), JumpsBeforeLocalMinimum Z := by
  classical
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  let : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  have hpast := ae_rational_firstPassageOvershoot hθ
  have hrev : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ b : ℚ≥0, 0 < b →
      ∃ g : DLoc, (∀ u ≤ (b : ℝ≥0), g.1 u = (reversedAt b f).1 u) ∧
        ∀ q : ℚ≥0, 0 < q → ∃ T : ℝ≥0, IsFirstPassageOvershoot g (q : ℝ≥0) T := by
    apply ae_all_iff.mpr
    intro b
    by_cases hb : 0 < b
    · exact (ae_reversedPrefix_extension hθ' hpast (by exact_mod_cast hb)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hb h).elim
  have hends := levyExcLaw_endpoints_pos hθ'
  rw [← map_straddling_restrict_eq_levyExcLaw hθ' (t := 1) zero_lt_one] at hends
  have hmeas : AEMeasurable (normalizedStraddling θ) (stableLocalLaw θ : Measure DLoc) :=
    (measurable_excursionRestrict 1).comp_aemeasurable
      ((measurable_normalizeExc θ).comp_aemeasurable (aemeasurable_straddlingExcursion hθ' 1))
  apply ae_normalizedStraddling_of_host hθ'
  filter_upwards [ae_straddle_spec hθ' (t := 1) zero_lt_one,
    ae_normalize_straddling_path hθ' (t := 1) zero_lt_one, hrev,
    ae_of_ae_map hmeas hends, ae_leftLim_le_stableLocalLaw hθ'] with f hs hp hR he hn
  have hc := hs.2.2.2.2.1
  let Z := normalizedStraddling θ f
  let C : unitInterval → ℝ≥0 := fun s => straddleClock f ⟨s, s.2.1⟩
  have hC : StrictMono C := straddleClock_strictMono hc.1
  have hzero : C 0 = straddleStart 1 f := (straddleClock_endpoints hc.1).1
  have hone : C 1 = straddleEnd 1 f := (straddleClock_endpoints hc.1).2
  have hscale := Real.rpow_pos_of_pos (straddleLife_pos_of_spec hc) (-(1 / θ))
  have htrade (u v : unitInterval) : Z u ≤ Z v ↔ f.1 (C u) ≤ f.1 (C v) := by
    change normalizedStraddling θ f u ≤ normalizedStraddling θ f v ↔ _
    rw [eval_normalizedStraddling hp, eval_normalizedStraddling hp]
    exact (mul_le_mul_iff_right₀ hscale).trans (sub_le_sub_iff_right _)
  intro t ht ht1 hmin
  obtain ⟨a, b', ⟨hat, htb'⟩, hmin'⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht⟩ ⟨1, ht1⟩).mp
      (show {v | Z t ≤ Z v} ∈ 𝓝 t from hmin)
  have hlower (u : ℝ≥0) (hu : u ∈ Ioo (C a) (C b')) : f.1 (C t) ≤ f.1 u := by
    obtain ⟨v, hv⟩ := exists_straddleClock_eq hc.1
      ⟨(hzero ▸ hC.monotone (bot_le (a := a))).trans hu.1.le,
        hu.2.le.trans (hone ▸ hC.monotone (le_top (a := b')))⟩
    change C v = u at hv
    rw [← hv]
    exact (htrade t v).mp (hmin' ⟨hC.lt_iff_lt.mp (hv ▸ hu.1), hC.lt_iff_lt.mp (hv ▸ hu.2)⟩)
  have hleft (u : ℝ≥0) (hu : u ∈ Ioo (C a) (C b')) :
      f.1 (C t) ≤ Function.leftLim f.1 u := by
    let : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨C a, hu.1⟩
    apply ge_of_tendsto (f.2.tendsto_nhdsLT_leftLim u)
    filter_upwards [Ioo_mem_nhdsLT hu.1] with v hv
    exact hlower v ⟨hv.1, hv.2.trans hu.2⟩
  have htc : Function.leftLim f.1 (C t) = f.1 (C t) :=
    (hn (C t)).antisymm (hleft _ ⟨hC hat, hC htb'⟩)
  obtain ⟨b, htb, hbb'⟩ := exists_nnrat_btwn (hC htb')
  let B : ℝ≥0 := b
  have hb : 0 < b := by exact_mod_cast zero_le.trans_lt htb
  obtain ⟨g, hg, hgp⟩ := hR b hb
  have hval (u : ℝ≥0) (hu : u ≤ B) : g.1 u = f.1 B - Function.leftLim f.1 (B - u) := by
    rw [hg u hu, reversedAt_apply, reversedPath, min_eq_left hu]
  obtain ⟨q, htq, hqa⟩ := exists_nnrat_btwn
    (tsub_lt_tsub_left_of_le htb.le (hC hat))
  have hq : 0 < q := by exact_mod_cast zero_le.trans_lt htq
  have hS : supRunning g q = f.1 B - f.1 (C t) := by
    apply le_antisymm
    · apply supRunning_le
      intro u
      rw [hval u (u.2.trans (hqa.le.trans tsub_le_self))]
      exact sub_le_sub_left (hleft _ ⟨by
        have hh := tsub_lt_tsub_left_of_le (show B - C a ≤ B from tsub_le_self)
          (u.2.trans_lt hqa)
        rwa [tsub_tsub_cancel_of_le ((hC hat).le.trans htb.le)] at hh,
        tsub_le_self.trans_lt hbb'⟩) _
    · have hh := eval_le_supRunning g htq.le
      rwa [hval _ tsub_le_self, tsub_tsub_cancel_of_le htb.le, htc] at hh
  obtain ⟨T, hTq, hpre, hTL, hTo⟩ := hgp q hq
  have hz0 : Z 0 = 0 := he.1
  have hZ0 : Z 0 < Z t := by rw [hz0]; exact he.2.1 t ht ht1
  have hnear := ((isCadlag Z).isRightContinuous 0).eventually (isOpen_Iio.mem_nhds hZ0)
  have hvwin : ∀ᶠ v in 𝓝[>] (0 : unitInterval), v ∈ Ioo 0 t := Ioo_mem_nhdsGT ht
  let : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨t, ht⟩
  obtain ⟨v, hv, hvt⟩ := (hvwin.and hnear).exists
  have hcv : f.1 (C v) < f.1 (C t) := lt_iff_not_ge.mpr fun h => (not_le_of_gt hvt)
    ((htrade t v).mpr h)
  have hvB := (hC hv.2).le.trans htb.le
  have hvS : supRunning g q < g.1 (B - C v) := by
    rw [hval _ tsub_le_self, tsub_tsub_cancel_of_le hvB, hS]
    exact sub_lt_sub_left ((hn (C v)).trans_lt hcv) _
  have hqv : (q : ℝ≥0) ≤ B - C v :=
    le_of_not_gt fun h => (not_le_of_gt hvS) (eval_le_supRunning g h.le)
  have hTv : T ≤ B - C v := le_of_not_gt fun h => (not_lt_of_gt hvS) (hpre _ hqv h)
  have hTB : T ≤ B := hTv.trans tsub_le_self
  have hsv : C v ≤ B - T := by
    have h := tsub_le_tsub_left hTv B
    rwa [tsub_tsub_cancel_of_le hvB] at h
  have hst : B - T < C t := by
    have h := tsub_lt_tsub_left_of_le hTB (htq.trans hTq)
    rwa [tsub_tsub_cancel_of_le htb.le] at h
  obtain ⟨s, hsu⟩ := exists_straddleClock_eq hc.1
    ⟨(hzero ▸ hC.monotone (bot_le (a := v))).trans hsv,
      hst.le.trans (hone ▸ hC.monotone (le_top (a := t)))⟩
  change C s = B - T at hsu
  have hs0 : 0 < (⟨s, s.2.1⟩ : ℝ≥0) := hv.1.trans_le (hC.le_iff_le.mp (hsu ▸ hsv))
  rw [hval T hTB, hS, ← hsu] at hTo
  rw [leftLim_of_reversedPrefix hg (zero_le.trans_lt hTq) hTB, hS, ← hsu] at hTL
  have hsz : Function.leftLim Z s < Z t := by
    change Function.leftLim (normalizedStraddling θ f) s < _
    have hl : Function.leftLim (normalizedStraddling θ f) s = _ :=
      leftLim_normalizedStraddling hc hp hs0 s.2.2
    rw [hl, eval_normalizedStraddling hp]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right ((sub_lt_sub_iff_left _).mp hTo) _) hscale
  have hsz' : Z t ≤ Z s := (htrade t s).mpr ((sub_le_sub_iff_left _).mp hTL)
  let A := {r : unitInterval | r ≤ t ∧ Z r < Z t}
  have hA : A.Nonempty := ⟨0, bot_le, hZ0⟩
  have hsup : sSup A = s := by
    apply le_antisymm
    · apply csSup_le hA
      rintro r ⟨hrt, hr⟩
      by_contra! hsr
      have hrB := (hC.monotone hrt).trans htb.le
      have hrT : B - C r < T := by
        have h := tsub_lt_tsub_left_of_le hrB (hC hsr)
        rwa [hsu, tsub_tsub_cancel_of_le hTB] at h
      have h := le_total (B - C r) (q : ℝ≥0)
      have hrS := h.elim (eval_le_supRunning g) fun hh => (hpre _ hh hrT).le
      rw [hval _ tsub_le_self, tsub_tsub_cancel_of_le hrB, hS] at hrS
      exact (not_le_of_gt hr) ((htrade t r).mpr (((sub_le_sub_iff_left _).mp hrS).trans (hn _)))
    · by_contra! hss
      let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨sSup A, hss⟩
      have hh := ((isCadlag Z).tendsto_nhdsLT_leftLim s).eventually (isOpen_Iio.mem_nhds hsz)
      have hrwin : ∀ᶠ r in 𝓝[<] s, r ∈ Ioo (sSup A) s := Ioo_mem_nhdsLT hss
      obtain ⟨r, hr, hrZ⟩ := (hrwin.and hh).exists
      have hrA : r ∈ A := ⟨hr.2.le.trans (hC.le_iff_le.mp (hsu ▸ hst.le)), hrZ⟩
      exact (not_lt_of_ge (le_csSup (OrderTop.bddAbove A) hrA)) hr.1
  change 0 < Z (sSup A) - Function.leftLim Z (sSup A) ∧ Function.leftLim Z (sSup A) < Z t
  rw [hsup]
  exact ⟨sub_pos.mpr (hsz.trans_le hsz'), hsz⟩

/-- Proposition 2.10 of [Kortchemski2014]: almost surely the normalized `θ`-stable excursion
satisfies H0--H4, with the five existing predicates in their stated order. No new bundled
regularity structure is introduced. -/
theorem ae_stableLaminationRegularity_levyExcLaw {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      DenseJumpTimes Z ∧ DistinctIntervalMinima Z ∧ DropsAfterPositiveJump Z ∧
        DropsBeforePositiveJump Z ∧ JumpsBeforeLocalMinimum Z := by
  filter_upwards [ae_denseJumpTimes_levyExcLaw hθ,
    ae_distinctIntervalMinima_levyExcLaw hθ, ae_dropsAfterPositiveJump_levyExcLaw hθ,
    ae_dropsBeforePositiveJump_levyExcLaw hθ, ae_jumpsBeforeLocalMinimum_levyExcLaw hθ]
    with Z h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩

/-- Almost surely, all jumps of the normalized stable excursion are nonnegative: the left limit
is at most the value simultaneously at every unit-interval time. The statement includes the
Brownian endpoint `θ = 2`, as do its host law and normalized straddling pushforward. -/
theorem ae_leftLim_le_levyExcLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      ∀ t, Function.leftLim Z t ≤ Z t := by
  apply ae_normalizedStraddling_of_host hθ
  filter_upwards [ae_straddle_spec hθ (t := 1) zero_lt_one,
    ae_normalize_straddling_path hθ (t := 1) zero_lt_one,
    ae_leftLim_le_stableLocalLaw hθ] with f hs hp hn
  intro t
  by_cases ht : t = 0
  · subst t
    exact (leftLim_eq_of_isBot (fun u => u.2.1)).le
  have ht0 : 0 < (⟨t, t.2.1⟩ : ℝ≥0) := (bot_lt_iff_ne_bot.mpr ht : (0 : unitInterval) < t)
  have hc := hs.2.2.2.2.1
  have hl : Function.leftLim (normalizedStraddling θ f) t = _ :=
    leftLim_normalizedStraddling hc hp ht0 t.2.2
  rw [hl, eval_normalizedStraddling hp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hn _) _)
    (Real.rpow_nonneg (straddleLife_pos_of_spec hc).le _)

end

end BGW.Laminations
