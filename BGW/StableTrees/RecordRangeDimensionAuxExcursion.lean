/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StraddlingExcursionLaw
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import BGW.StableTrees.RecordRangeDimensionAuxRecords

/-!
# Infimum records in normalized excursion windows

The affine excursion clock transfers interval records at jumps to records of the centered
Lévy process restarted at the corresponding jump time.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal

namespace BGW.StableTrees.RecordRangeDimensionAux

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

/-- The affine clock sends every positive-jump post-window record set of the normalized
straddling excursion to an infimum record set of the lifted process. -/
theorem ae_excursion_postJump_record_dimH {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (hQ : ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      dimH (NNReal.toReal '' {s | s ≤ t ∧ runningInfLoc f s = f.1 s}) =
        ENNReal.ofReal (1 / θ)) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)), ∀ u v : unitInterval, u < v →
      0 < Z u - Function.leftLim Z u →
      dimH ((fun r : unitInterval => (r : ℝ)) ''
        {r | u ≤ r ∧ r ≤ v ∧ ∀ s : unitInterval, u ≤ s → s ≤ r → Z r ≤ Z s}) =
          ENNReal.ofReal (1 / θ) := by
  rw [← map_straddling_restrict_eq_levyExcLaw hθ (t := 1) zero_lt_one]
  apply ae_map_of_ae_preimage
    ((measurable_excursionRestrict 1).comp_aemeasurable
      ((measurable_normalizeExc θ).comp_aemeasurable (aemeasurable_straddlingExcursion hθ 1)))
  filter_upwards [ae_straddle_spec hθ (t := 1) zero_lt_one,
    ae_normalize_straddling_path hθ (t := 1) zero_lt_one, ae_shift_of_ae_at_jumps hθ hQ]
    with f hf hp hJ u v huv hju
  let Z := normalizedStraddling θ f
  change 0 < Z u - Function.leftLim Z u at hju
  let g := straddleStart 1 f
  let d := straddleEnd 1 f
  let β := d - g
  have hcut : cutValid g d f := hf.2.2.2.2.1
  have hβ : 0 < β := tsub_pos_of_lt hcut.1
  let clock (r : unitInterval) := g + β * (r : ℝ).toNNReal
  have hcoord (r : unitInterval) : (clock r : ℝ) = (g : ℝ) + (β : ℝ) * (r : ℝ) := by
    simp only [clock, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ r.2.1]
  have hstrict : StrictMono clock := by
    intro r s hrs
    rw [← NNReal.coe_lt_coe, hcoord, hcoord]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (show (r : ℝ) < (s : ℝ) from hrs)
      (show (0 : ℝ) < β from hβ)) _
  have heval (r : unitInterval) : Z r = (straddleLife 1 f) ^ (-(1 / θ)) *
      (f.1 (clock r) - f.1 g) := by
    have e := eval_normalizedStraddling hp r
    change Z r = _ at e
    have hbound : clock r ≤ d := by
      apply straddleClock_le_end hcut.1.le
      exact (Real.toNNReal_le_iff_le_coe).mpr r.2.2
    have hi : (⟨(r : ℝ), r.2.1⟩ : ℝ≥0) = (r : ℝ).toNNReal :=
      NNReal.coe_injective (Real.coe_toNNReal _ r.2.1).symm
    rw [hi] at e
    change Z r = _ * (f.1 (min (clock r) d) - f.1 g) at e
    rwa [min_eq_left hbound] at e
  have hu0 : 0 < u := by
    by_contra! hn
    have he : u = 0 := le_antisymm hn bot_le
    have hz : Function.leftLim Z (0 : unitInterval) = Z 0 :=
      leftLim_eq_of_isBot (show IsBot (0 : unitInterval) from isBot_bot)
    rw [he, hz, sub_self] at hju
    exact (lt_irrefl _ hju)
  let s := clock u
  have hs0 : 0 < s := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_zero, hcoord]
    have hu : (0 : ℝ) < (u : ℝ) := hu0
    positivity
  have hleft := leftLim_normalizedStraddling hcut hp (s := (u : ℝ).toNNReal)
    (Real.toNNReal_pos.mpr (show (0 : ℝ) < (u : ℝ) from hu0))
    ((Real.toNNReal_le_iff_le_coe).mpr u.2.2)
  have hleft' : Function.leftLim Z u =
      (straddleLife 1 f) ^ (-(1 / θ)) * (Function.leftLim f.1 s - f.1 g) := by
    have huEq : (⟨((u : ℝ).toNNReal : ℝ), ((u : ℝ).toNNReal).2,
        by rw [Real.coe_toNNReal _ u.2.1]; exact u.2.2⟩ : unitInterval) = u :=
      Subtype.ext (Real.coe_toNNReal _ u.2.1)
    have hbound : s ≤ d := straddleClock_le_end hcut.1.le
      ((Real.toNNReal_le_iff_le_coe).mpr u.2.2)
    have htime : straddleClock f (u : ℝ).toNNReal = s := min_eq_left hbound
    simpa only [Z, huEq, htime] using hleft
  have hsJ : f.1 s ≠ Function.leftLim f.1 s := by
    intro he
    rw [heval u, hleft', show clock u = s from rfl, he, sub_self] at hju
    exact (lt_irrefl _ hju)
  let t := clock v - s
  have ht : 0 < t := tsub_pos_of_lt (hstrict huv)
  let F (r : ℝ) := (β : ℝ) * (r - (u : ℝ))
  let W : Set unitInterval :=
    {r | u ≤ r ∧ r ≤ v ∧ ∀ w : unitInterval, u ≤ w → w ≤ r → Z r ≤ Z w}
  let L := (fun r : unitInterval => (r : ℝ)) '' W
  let M : Set ℝ :=
    NNReal.toReal '' {x | x ≤ t ∧ runningInfLoc (DLoc.shift s f) x = (DLoc.shift s f).1 x}
  have hscale : 0 < straddleLife 1 f ^ (-(1 / θ)) :=
    Real.rpow_pos_of_pos (straddleLife_pos_of_spec hcut) _
  have heval_le (r w : unitInterval) : Z r ≤ Z w ↔ f.1 (clock r) ≤ f.1 (clock w) := by
    rw [heval, heval, mul_le_mul_iff_of_pos_left hscale, sub_le_sub_iff_right]
  have hsurj (z : ℝ≥0) (hz₁ : s ≤ z) (hz₂ : z ≤ clock v) :
      ∃ r : unitInterval, clock r = z ∧ u ≤ r ∧ r ≤ v := by
    let b : ℝ := ((z : ℝ) - g) / (β : ℝ)
    have hb : (β : ℝ) * b = (z : ℝ) - g := by
      rw [mul_comm, div_mul_cancel₀ _ (show (0 : ℝ) < β from hβ).ne']
    have hl := NNReal.coe_mono hz₁
    change (clock u : ℝ) ≤ (z : ℝ) at hl
    rw [hcoord] at hl
    have hr := NNReal.coe_mono hz₂
    rw [hcoord] at hr
    have hlu : (u : ℝ) ≤ b := by nlinarith [(show (0 : ℝ) < β from hβ)]
    have hrv : b ≤ (v : ℝ) := by nlinarith [(show (0 : ℝ) < β from hβ)]
    let r : unitInterval := ⟨b, u.2.1.trans hlu, hrv.trans v.2.2⟩
    refine ⟨r, NNReal.coe_injective ?_, hlu, hrv⟩
    rw [hcoord]
    change (g : ℝ) + (β : ℝ) * b = (z : ℝ)
    linarith
  have hage (r : unitInterval) (hur : u ≤ r) :
      ((clock r - s : ℝ≥0) : ℝ) = F r := by
    rw [NNReal.coe_sub (hstrict.monotone hur)]
    rw [hcoord, hcoord]
    dsimp [F]
    ring
  have hMin (r : unitInterval) (hur : u ≤ r) (hrv : r ≤ v) :
      (∀ w : unitInterval, u ≤ w → w ≤ r → Z r ≤ Z w) ↔
        runningInfLoc (DLoc.shift s f) (clock r - s) =
          (DLoc.shift s f).1 (clock r - s) := by
    have hsr : s ≤ clock r := hstrict.monotone hur
    have hEval (x : ℝ≥0) : (DLoc.shift s f).1 x = f.1 (s + x) - f.1 s := rfl
    constructor
    · intro h
      apply le_antisymm (runningInfLoc_le_eval _ _ ⟨_, le_rfl⟩)
      apply le_runningInfLoc
      intro x
      change (DLoc.shift s f).1 (clock r - s) ≤ (DLoc.shift s f).1 x.1
      have hx' : s + x.1 ≤ clock r := by
        calc
          _ ≤ s + (clock r - s) := add_le_add_right x.2 _
          _ = clock r := add_tsub_cancel_of_le hsr
      obtain ⟨w, he, huw, _⟩ := hsurj (s + x.1) le_self_add
        (hx'.trans (hstrict.monotone hrv))
      have hwr : w ≤ r := hstrict.le_iff_le.mp (he.symm ▸ hx')
      rw [hEval, hEval, add_tsub_cancel_of_le hsr, ← he]
      exact sub_le_sub_right ((heval_le r w).mp (h w huw hwr)) _
    · intro h w huw hwr
      have hsw : s ≤ clock w := hstrict.monotone huw
      have hagele : clock w - s ≤ clock r - s := tsub_le_tsub_right (hstrict.monotone hwr) _
      have hh := runningInfLoc_le_eval (DLoc.shift s f) (clock r - s) ⟨clock w - s, hagele⟩
      change runningInfLoc (DLoc.shift s f) (clock r - s) ≤
        (DLoc.shift s f).1 (clock w - s) at hh
      rw [h, hEval, hEval, add_tsub_cancel_of_le hsr, add_tsub_cancel_of_le hsw] at hh
      exact (heval_le r w).mpr ((sub_le_sub_iff_right _).mp hh)
  have hsets : F '' L = M := by
    ext x
    constructor
    · rintro ⟨_, ⟨r, ⟨hur, hrv, hr⟩, rfl⟩, rfl⟩
      exact ⟨clock r - s, ⟨tsub_le_tsub_right (hstrict.monotone hrv) _,
        (hMin r hur hrv).mp hr⟩, hage r hur⟩
    · rintro ⟨a, ⟨hat, haR⟩, rfl⟩
      have hsa : s + a ≤ clock v := by
        calc
          _ ≤ s + t := add_le_add_right hat _
          _ = clock v := add_tsub_cancel_of_le (hstrict.monotone huv.le)
      obtain ⟨r, hr, hur, hrv⟩ := hsurj (s + a) le_self_add hsa
      have hae : clock r - s = a := by rw [hr, add_tsub_cancel_left]
      refine ⟨(r : ℝ), ⟨r, ⟨hur, hrv, (hMin r hur hrv).mpr (hae ▸ haR)⟩, rfl⟩, ?_⟩
      rw [← hage r hur, hae]
  have hdist (x y : ℝ) : dist (F x) (F y) = (β : ℝ) * dist x y := by
    simp only [Real.dist_eq, F]
    rw [← mul_sub, show x - (u : ℝ) - (y - (u : ℝ)) = x - y by ring,
      abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ β from β.2)]
  have hlip : LipschitzWith β F := LipschitzWith.of_dist_le_mul fun x y => (hdist x y).le
  have hanti : AntilipschitzWith β⁻¹ F := AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [hdist, NNReal.coe_inv, ← mul_assoc, inv_mul_cancel₀
      (show (0 : ℝ) < β from hβ).ne', one_mul]
  have hEq : dimH L = dimH M := by
    rw [← hsets]
    exact le_antisymm (hanti.le_dimH_image L) (hlip.dimH_image_le L)
  change dimH L = _
  rw [hEq]
  exact hJ s hs0 hsJ t ht

end BGW.StableTrees.RecordRangeDimensionAux
