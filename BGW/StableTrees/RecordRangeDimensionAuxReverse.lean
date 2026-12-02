/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.RecordRangeDimensionAuxRecords
public import BGW.StableTrees.StraddlingExcursionLaw
public import BGW.StableTrees.SupremumLocalTime
public import BGW.Geometry.Dimension.CoveringExponent
import BGW.StableTrees.LadderJumpEstimateAux
import BGW.Probability.NNReal
import BGW.StableTrees.StableLocalMarkov
import Mathlib.Topology.MetricSpace.Dilation

/-!
# Supremum records in reversed excursion windows

A deterministic reversal makes the reversed image of an excursion jump a stopping-time jump
of a stable path extension. The record estimates then apply to the process after this jump.
-/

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

private theorem leftLim_eq_of_prefix {f g : DLoc} {b s : ℝ≥0}
    (h : ∀ u ≤ b, g.1 u = f.1 u) (hs : 0 < s) (hsb : s ≤ b) :
    Function.leftLim g.1 s = Function.leftLim f.1 s := by
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  apply leftLim_eq_of_tendsto
  apply (f.2.tendsto_nhdsLT_leftLim s).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (h u ((show u < s from hu).le.trans hsb)).symm

private theorem ae_reverseShift_extension {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {Q : DLoc → Prop} (hQ : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), Q f) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ a : ℝ≥0,
      f.1 a ≠ Function.leftLim f.1 a →
      ∃ g : DLoc, Q g ∧ ∀ t ≤ a,
        g.1 t = Function.leftLim f.1 a - Function.leftLim f.1 (a - t) := by
  have hR : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ n : ℕ,
      ∃ g : DLoc, (∀ u ≤ (n + 1 : ℝ≥0), g.1 u = (reversedAt (n + 1) f).1 u) ∧
        ∀ t : ℝ≥0, 0 < t → g.1 t ≠ Function.leftLim g.1 t → Q (DLoc.shift t g) :=
    ae_all_iff.mpr fun n =>
      ae_reversedPrefix_extension hθ (ae_shift_of_ae_at_jumps hθ hQ) (by positivity)
  filter_upwards [hR] with f hf a ha
  obtain ⟨n, hn⟩ := exists_nat_gt a
  let b : ℝ≥0 := n + 1
  have hab : a < b := hn.trans (lt_add_one _)
  let s := b - a
  have hs : 0 < s := tsub_pos_of_lt hab
  have hsb : s ≤ b := tsub_le_self
  obtain ⟨g, hg, hQ'⟩ := hf n
  have hval (u : ℝ≥0) (hu : u ≤ b) :
      g.1 u = f.1 b - Function.leftLim f.1 (b - u) := by
    rw [hg u hu, reversedAt_apply, reversedPath, min_eq_left hu]
  have hsa : b - s = a := tsub_tsub_cancel_of_le hab.le
  have hj : g.1 s ≠ Function.leftLim g.1 s := by
    rw [hval s hsb, hsa, leftLim_eq_of_prefix hg hs hsb, leftLim_reversedAt_sub f hab]
    exact fun h => ha ((sub_right_inj.mp h).symm)
  refine ⟨DLoc.shift s g, hQ' s hs hj, fun t ht => ?_⟩
  have hsum : s + t ≤ b := by
    calc
      s + t ≤ s + (b - s) := add_le_add_right (hsa.symm ▸ ht) s
      _ = b := add_tsub_cancel_of_le hsb
  change g.1 (s + t) - g.1 s = _
  rw [hval _ hsum, hval s hsb, ← tsub_tsub, hsa]
  ring

private theorem le_leftLim_of_window (f : DLoc) {c : ℝ} {s a : ℝ≥0}
    (h : ∀ r ∈ Icc s a, c ≤ f.1 r) :
    ∀ r ∈ Icc s a, min (Function.leftLim f.1 s) c ≤ Function.leftLim f.1 r := by
  rintro r ⟨hsr, hra⟩
  rcases hsr.eq_or_lt with rfl | hsr
  · exact min_le_left _ _
  let : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hsr⟩
  apply ge_of_tendsto (f.2.tendsto_nhdsLT_leftLim r)
  filter_upwards [Ioo_mem_nhdsLT hsr] with v hv
  exact (min_le_right _ _).trans (h v ⟨hv.1.le, hv.2.le.trans hra⟩)

private theorem reverse_record_iff {f g : DLoc} {a s : ℝ≥0}
    (hs : s ≤ a) (hf : ∀ r, Function.leftLim f.1 r ≤ f.1 r)
    (hg : ∀ t ≤ a, g.1 t = Function.leftLim f.1 a - Function.leftLim f.1 (a - t)) :
    supRunning g (a - s) = g.1 (a - s) ↔
      ∀ r ∈ Icc s a, Function.leftLim f.1 s ≤ f.1 r := by
  have hval : g.1 (a - s) = Function.leftLim f.1 a - Function.leftLim f.1 s := by
    rw [hg _ tsub_le_self, tsub_tsub_cancel_of_le hs]
  constructor
  · intro h r hr
    have hh := eval_le_supRunning g (tsub_le_tsub_left hr.1 a)
    rw [h, hval, hg (a - r) tsub_le_self, tsub_tsub_cancel_of_le hr.2] at hh
    exact ((sub_le_sub_iff_left _).mp hh).trans (hf r)
  · intro h
    apply le_antisymm _ (eval_le_supRunning g le_rfl)
    apply supRunning_le
    intro t
    have ht : (t : ℝ≥0) ≤ a - s := t.2
    have hra : a - (t : ℝ≥0) ≤ a := tsub_le_self
    have hsr : s ≤ a - (t : ℝ≥0) := by
      simpa only [tsub_tsub_cancel_of_le hs] using tsub_le_tsub_left ht a
    rw [hval, hg _ (ht.trans tsub_le_self)]
    apply sub_le_sub_left
    rcases hs.eq_or_lt with rfl | hs
    · rw [le_antisymm hra hsr]
    · simpa only [min_self] using le_leftLim_of_window f h _ ⟨hsr, hra⟩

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

private theorem hasCoveringExponent_dilation (F : ℝ →ᵈ ℝ) {S : Set ℝ}
    {c : ℝ≥0∞} {d : ℝ} (hS : Metric.HasCoveringExponent S c d)
    (hc : c ≠ ∞) (hd : 0 < d) :
    ∃ c' : ℝ≥0∞, c' ≠ ∞ ∧ Metric.HasCoveringExponent (F '' S) c' d := by
  let k := Dilation.ratio F
  have hk : k ≠ 0 := Dilation.ratio_ne_zero F
  have hk' : (k : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hk
  let c' := (k : ℝ≥0∞) ^ d * (c + 1)
  have hc' : c' ≠ ∞ := by dsimp [c']; finiteness
  refine ⟨c', hc', ⟨?_, ?_⟩⟩
  · rw [Dilation.ediam_image]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hS.ediam_lt_top
  intro ε hε
  by_cases hε₀ : ε = 0
  · subst ε
    have hpos : c' ≠ 0 := by
      dsimp [c']
      have hkd := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hk') hd.le
      exact mul_ne_zero hkd.ne' (by positivity)
    simp [hd, hpos]
  let r := ε / k
  have hr : r ≠ 0 := div_ne_zero hε₀ hk
  have hrε : k * r = ε := by dsimp [r]; field_simp
  have hrS : (r : ℝ≥0∞) ≤ Metric.ediam S := by
    rw [← hrε, ENNReal.coe_mul, Dilation.ediam_image] at hε
    exact (ENNReal.mul_le_mul_iff_right hk' ENNReal.coe_ne_top).mp hε
  have hN := hS.coveringNumber_ne_top hr hc hd.le
  have hcover := (Metric.isCover_minimalCover hN).image_lipschitz (Dilation.lipschitzWith F)
  have hsubset : F '' Metric.minimalCover r S ⊆ F '' S :=
    image_mono Metric.minimalCover_subset
  have hbound := (hcover.coveringNumber_le_encard hsubset).trans
    ((encard_image_le F _).trans_eq (Metric.encard_minimalCover hN))
  calc
    (Metric.coveringNumber ε (F '' S) : ℝ≥0∞) ≤ Metric.coveringNumber r S := by
      rw [← hrε]
      exact_mod_cast hbound
    _ ≤ c * (r : ℝ≥0∞)⁻¹ ^ d := hS.coveringNumber_le r hrS
    _ ≤ c' * (ε : ℝ≥0∞)⁻¹ ^ d := by
      rw [← hrε, ENNReal.coe_mul, ENNReal.mul_inv (by simp) (by simp [hr]),
        ENNReal.mul_rpow_of_nonneg _ _ hd.le]
      dsimp [c']
      rw [mul_mul_mul_comm, ← ENNReal.mul_rpow_of_nonneg _ _ hd.le,
        ENNReal.mul_inv_cancel hk' ENNReal.coe_ne_top, ENNReal.one_rpow, one_mul]
      gcongr
      exact le_self_add

private theorem open_record_window {g : DLoc} {t : ℝ≥0} {δ : ℝ≥0∞}
    (h : dimH (NNReal.toReal '' {s | s ≤ t ∧ supRunning g s = g.1 s}) = δ) :
    dimH (NNReal.toReal '' {s | s ∈ Ioo 0 t ∧ supRunning g s = g.1 s}) = δ := by
  let U := NNReal.toReal '' {s | s ≤ t ∧ supRunning g s = g.1 s}
  let V := NNReal.toReal '' {s | s ∈ Ioo 0 t ∧ supRunning g s = g.1 s}
  have hVU : V ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, ⟨hs.1.2.le, hs.2⟩, rfl⟩
  have hUV : U ⊆ V ∪ ({0} ∪ {(t : ℝ)}) := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | hs'
    · exact Or.inr (Or.inr rfl)
    rcases (zero_le (a := s)).eq_or_lt with hs₀ | hs₀
    · subst s
      exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨s, ⟨⟨hs₀, hs'⟩, hs.2⟩, rfl⟩
  apply le_antisymm ((dimH_mono hVU).trans_eq h)
  have hb := dimH_mono hUV
  rwa [h, dimH_union, dimH_union, dimH_singleton, dimH_singleton, max_self, max_eq_left
    (show 0 ≤ dimH V from zero_le)] at hb

private def SupRecordStats (θ : ℝ) (g : DLoc) : Prop :=
  ∀ t : ℝ≥0, 0 < t →
    let S := NNReal.toReal '' {s | s ≤ t ∧ supRunning g s = g.1 s}
    dimH S = ENNReal.ofReal (1 - 1 / θ) ∧
      ∀ d : ℝ, 1 - 1 / θ < d →
        ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent S c d

private def PreRecordStats (θ : ℝ) (Z : D 1 ℝ) (a : unitInterval) : Prop :=
  let R := (fun u : unitInterval => (u : ℝ)) ''
    {u | 0 < u ∧ u < a ∧ ∀ r ∈ Icc u a, Function.leftLim Z u ≤ Z r}
  dimH R = ENNReal.ofReal (1 - 1 / θ) ∧
    ∀ d : ℝ, 1 - 1 / θ < d →
      ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent R c d

private theorem preRecordStats_of_prefix {θ : ℝ} (hθ : 1 < θ) {f g : DLoc}
    (hcut : cutValid (straddleStart 1 f) (straddleEnd 1 f) f)
    (hp : ∀ s : ℝ≥0, (normalizeExc θ (straddlingExcursion 1 f)).path.1 s =
      (straddleLife 1 f) ^ (-(1 / θ)) *
        (f.1 (straddleClock f s) - f.1 (straddleStart 1 f)))
    (hnonneg : ∀ t, Function.leftLim f.1 t ≤ f.1 t)
    (hgQ : SupRecordStats θ g) {a : unitInterval} (ha : 0 < a)
    (hg : ∀ t ≤ straddleClock f ⟨a, a.2.1⟩,
      g.1 t = Function.leftLim f.1 (straddleClock f ⟨a, a.2.1⟩) -
        Function.leftLim f.1 (straddleClock f ⟨a, a.2.1⟩ - t)) :
    PreRecordStats θ (normalizedStraddling θ f) a := by
  let Z := normalizedStraddling θ f
  let C (u : unitInterval) := straddleClock f ⟨u, u.2.1⟩
  have hC : StrictMono C := straddleClock_strictMono hcut.1
  have hC₀ : C 0 = straddleStart 1 f := (straddleClock_endpoints hcut.1).1
  have hC₁ : C 1 = straddleEnd 1 f := (straddleClock_endpoints hcut.1).2
  have hscale : 0 < straddleLife 1 f ^ (-(1 / θ)) :=
    Real.rpow_pos_of_pos (straddleLife_pos_of_spec hcut) _
  have hleft (u : unitInterval) (hu : 0 < u) :
      Function.leftLim Z u = (straddleLife 1 f) ^ (-(1 / θ)) *
        (Function.leftLim f.1 (C u) - f.1 (straddleStart 1 f)) :=
    leftLim_normalizedStraddling hcut hp (s := ⟨u, u.2.1⟩) hu u.2.2
  have htrade {u : unitInterval} (hu : 0 < u) (r : unitInterval) :
      Function.leftLim Z u ≤ Z r ↔ Function.leftLim f.1 (C u) ≤ f.1 (C r) := by
    change Function.leftLim Z u ≤ normalizedStraddling θ f r ↔ _
    rw [hleft u hu, eval_normalizedStraddling hp, mul_le_mul_iff_of_pos_left hscale,
      sub_le_sub_iff_right]
  let t := C a - C 0
  have ht : 0 < t := tsub_pos_of_lt (hC ha)
  let S := NNReal.toReal '' {s | s ≤ t ∧ supRunning g s = g.1 s}
  let U := NNReal.toReal '' {s | s ∈ Ioo 0 t ∧ supRunning g s = g.1 s}
  let R := (fun u : unitInterval => (u : ℝ)) ''
    {u | 0 < u ∧ u < a ∧ ∀ r ∈ Icc u a, Function.leftLim Z u ≤ Z r}
  let β : ℝ := (straddleEnd 1 f : ℝ) - straddleStart 1 f
  have hβ : 0 < β := sub_pos.mpr hcut.1
  let F (x : ℝ) := (a : ℝ) - x / β
  have hF (x y : ℝ) : dist (F x) (F y) = (1 / β) * dist x y := by
    rw [Real.dist_eq, Real.dist_eq]
    change |(a : ℝ) - x / β - ((a : ℝ) - y / β)| = _
    rw [show (a : ℝ) - x / β - ((a : ℝ) - y / β) = (y - x) / β by ring,
      abs_div, abs_of_pos hβ, abs_sub_comm]
    ring
  let G : ℝ →ᵈ ℝ := Dilation.mkOfDistEq F
    ⟨(1 / β).toNNReal, (Real.toNNReal_pos.mpr (one_div_pos.mpr hβ)).ne',
      fun x y => by rw [Real.coe_toNNReal _ (one_div_pos.mpr hβ).le, hF]⟩
  have hrecord {u : unitInterval} (hu : 0 < u) (hua : u ≤ a) :
      supRunning g (C a - C u) = g.1 (C a - C u) ↔
        ∀ r ∈ Icc u a, Function.leftLim Z u ≤ Z r := by
    rw [reverse_record_iff (hC.monotone hua) hnonneg hg]
    constructor
    · intro h r hr
      exact (htrade hu r).mpr (h (C r) ⟨hC.monotone hr.1, hC.monotone hr.2⟩)
    · intro h r hr
      obtain ⟨v, hv⟩ := exists_straddleClock_eq hcut.1
        ⟨(hC₀ ▸ hC.monotone (bot_le (a := u))).trans hr.1,
          hr.2.trans (hC₁ ▸ hC.monotone (le_top (a := a)))⟩
      change C v = r at hv
      rw [← hv] at hr ⊢
      exact (htrade hu v).mp (h v ⟨hC.le_iff_le.mp hr.1, hC.le_iff_le.mp hr.2⟩)
  have htime (u : unitInterval) (hu : u ≤ a) : G ((C a - C u : ℝ≥0) : ℝ) = u := by
    change F _ = _
    unfold F
    rw [NNReal.coe_sub (hC.monotone hu), straddleClock_eq hcut.1, straddleClock_eq hcut.1]
    change (a : ℝ) - (((straddleStart 1 f : ℝ) + β * ↑a) -
      ((straddleStart 1 f : ℝ) + β * ↑u)) / β = ↑u
    field_simp
    ring
  have hsets : G '' U = R := by
    ext x
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hsa : s ≤ C a := hs.1.2.le.trans tsub_le_self
      have hlow : C 0 < C a - s := by
        simpa only [t, tsub_tsub_cancel_of_le (hC.monotone ha.le)] using
          tsub_lt_tsub_left_of_le (show t ≤ C a from tsub_le_self) hs.1.2
      have hhigh : C a - s < C a := tsub_lt_self (hs.1.1.trans_le hsa) hs.1.1
      obtain ⟨u, hu⟩ := exists_straddleClock_eq hcut.1
        ⟨hC₀ ▸ hlow.le, hhigh.le.trans (hC₁ ▸ hC.monotone (le_top (a := a)))⟩
      change C u = C a - s at hu
      have hu0 : 0 < u := hC.lt_iff_lt.mp (hu ▸ hlow)
      have hua : u < a := hC.lt_iff_lt.mp (hu ▸ hhigh)
      have hs' : C a - C u = s := by rw [hu, tsub_tsub_cancel_of_le hsa]
      refine ⟨u, ⟨hu0, hua, (hrecord hu0 hua.le).mp (hs' ▸ hs.2)⟩, ?_⟩
      rw [← hs', htime u hua.le]
    · rintro ⟨u, ⟨hu, hua, hrec⟩, rfl⟩
      refine ⟨_, ⟨C a - C u, ⟨⟨tsub_pos_of_lt (hC hua), ?_⟩,
        (hrecord hu hua.le).mpr hrec⟩, rfl⟩, htime u hua.le⟩
      exact tsub_lt_tsub_left_of_le (hC.monotone hua.le) (hC hu)
  have hUS : U ⊆ S := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, ⟨hs.1.2.le, hs.2⟩, rfl⟩
  obtain ⟨hdim, hcov⟩ := hgQ t ht
  change dimH R = _ ∧ ∀ d : ℝ, 1 - 1 / θ < d →
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent R c d
  rw [← hsets]
  refine ⟨?_, fun d hd => ?_⟩
  · have h : dimH (G '' U) = dimH U :=
      le_antisymm ((Dilation.lipschitzWith G).dimH_image_le U)
        ((Dilation.antilipschitzWith G).le_dimH_image U)
    rw [h]
    exact open_record_window hdim
  · have hθpos : 0 < θ := zero_lt_one.trans hθ
    have hd' : 0 < d := (sub_nonneg.mpr ((div_le_iff₀ hθpos).mpr (by linarith))).trans_lt hd
    obtain ⟨c, hc, hS⟩ := hcov d hd
    apply hasCoveringExponent_dilation G (hS.subset hUS hd'.le) _ hd'
    finiteness

private theorem ae_rational_reverse_extension {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {Q : DLoc → Prop} (hQ : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), Q f) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ q : ℚ≥0, 0 < q →
      ∃ g : DLoc, Q g ∧ ∀ t ≤ (q : ℝ≥0),
        g.1 t = Function.leftLim f.1 (q : ℝ≥0) -
          Function.leftLim f.1 ((q : ℝ≥0) - t) := by
  let : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  apply ae_all_iff.mpr
  intro q
  by_cases hq : 0 < q
  · have hq' : 0 < (q : ℝ≥0) := by exact_mod_cast hq
    filter_upwards [ae_reversedPrefix_extension hθ hQ hq',
      ae_continuousAt_stableLocalLaw hθ (q : ℝ≥0)] with f hf hcont _
    obtain ⟨g, hg, hgood⟩ := hf
    refine ⟨g, hgood, fun t ht => ?_⟩
    rw [hg t ht, reversedAt_apply, reversedPath, min_eq_left ht,
      hcont.continuousWithinAt.leftLim_eq]
  · exact Eventually.of_forall fun _ h => (hq h).elim

/-- Positive jumps and a dense set of interior anchors have reversed record estimates.
The dense set also applies at the Brownian endpoint. -/
private theorem ae_excursion_preRecordStats {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (hQ : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), SupRecordStats θ f) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      (∀ a : unitInterval, 0 < a → a < 1 → 0 < Z a - Function.leftLim Z a →
        PreRecordStats θ Z a) ∧ Dense {a : unitInterval | 0 < a ∧ a < 1 ∧
          PreRecordStats θ Z a} := by
  rw [← map_straddling_restrict_eq_levyExcLaw hθ (t := 1) zero_lt_one]
  apply ae_map_of_ae_preimage
    ((measurable_excursionRestrict 1).comp_aemeasurable
      ((measurable_normalizeExc θ).comp_aemeasurable (aemeasurable_straddlingExcursion hθ 1)))
  filter_upwards [ae_straddle_spec hθ (t := 1) zero_lt_one,
    ae_normalize_straddling_path hθ (t := 1) zero_lt_one, ae_reverseShift_extension hθ hQ,
    ae_rational_reverse_extension hθ hQ, ae_leftLim_le_stableLocalLaw hθ] with f hf hp hJ hRat hn
  let Z := normalizedStraddling θ f
  change (∀ a : unitInterval, 0 < a → a < 1 → 0 < Z a - Function.leftLim Z a →
    PreRecordStats θ Z a) ∧ Dense {a : unitInterval | 0 < a ∧ a < 1 ∧ PreRecordStats θ Z a}
  let C (a : unitInterval) := straddleClock f ⟨a, a.2.1⟩
  have hc := hf.2.2.2.2.1
  have hC : StrictMono C := straddleClock_strictMono hc.1
  have hC₀ : C 0 = straddleStart 1 f := (straddleClock_endpoints hc.1).1
  have hC₁ : C 1 = straddleEnd 1 f := (straddleClock_endpoints hc.1).2
  constructor
  · intro a ha _ hja
    have hJa : f.1 (C a) ≠ Function.leftLim f.1 (C a) := by
      intro he
      change 0 < normalizedStraddling θ f a - Function.leftLim Z a at hja
      have hl : Function.leftLim Z a = (straddleLife 1 f) ^ (-(1 / θ)) *
          (Function.leftLim f.1 (C a) - f.1 (straddleStart 1 f)) :=
        leftLim_normalizedStraddling hc hp (s := ⟨a, a.2.1⟩) ha a.2.2
      rw [eval_normalizedStraddling hp, hl, ← he, sub_self] at hja
      exact (lt_irrefl _ hja)
    obtain ⟨g, hg, he⟩ := hJ (C a) hJa
    exact preRecordStats_of_prefix hθ.1 hc hp hn hg ha he
  · have hbetween (u v : unitInterval) (huv : u < v) :
        ∃ a ∈ Ioo u v, 0 < a ∧ a < 1 ∧ PreRecordStats θ Z a := by
      obtain ⟨q, hq₀, hq₁⟩ := BGW.Probability.exists_nnrat_btwn (hC huv)
      obtain ⟨a, ha⟩ := exists_straddleClock_eq hc.1
        ⟨(hC₀ ▸ hC.monotone (bot_le (a := u))).trans hq₀.le,
          hq₁.le.trans (hC₁ ▸ hC.monotone (le_top (a := v)))⟩
      change C a = (q : ℝ≥0) at ha
      have hua := hC.lt_iff_lt.mp (ha ▸ hq₀)
      have hav := hC.lt_iff_lt.mp (ha ▸ hq₁)
      have ha₀ : 0 < a := bot_le.trans_lt hua
      have hqpos : 0 < q := by exact_mod_cast (zero_le.trans_lt hq₀)
      obtain ⟨g, hg, he⟩ := hRat q hqpos
      refine ⟨a, ⟨hua, hav⟩, ha₀, hav.trans_le le_top, ?_⟩
      apply preRecordStats_of_prefix hθ.1 hc hp hn hg ha₀
      change ∀ t ≤ C a, g.1 t = Function.leftLim f.1 (C a) -
        Function.leftLim f.1 (C a - t)
      rw [ha]
      exact he
    exact dense_of_exists_between fun u v h => by
      obtain ⟨a, ha, hstat⟩ := hbetween u v h
      exact ⟨a, hstat, ha⟩

/-- For `1 < θ ≤ 2`, transfer the two almost-sure running-supremum record estimates at
every positive horizon of a stable process to its normalized excursion. For an anchor `a`,
the transferred set consists of the times `0 < u < a` whose left limit is at most the path
value at every time of `[u, a]`. Its Hausdorff dimension is `1 - 1 / θ`, with a finite covering
coefficient at each strictly larger exponent. Almost surely this holds at every interior
positive jump and at a dense set of interior anchors. At `θ = 2`, the dense-anchor conclusion
gives Hausdorff dimension `1 / 2` and finite covering coefficients for every `d > 1 / 2`. The
record set in the hypotheses is `stableSupRecordSet f t`, so `ae_stableSupRecordRange_dimH` and
`ae_stableSupRecordRange_coveringExponent` supply them.

This is the reversed-record transfer used in the proof of the dimension theorem in
[Kortchemski2014], Lemma 5.4 and Theorem 5.1, with rational reversal horizons supplying dense
anchors. The statement uses the existing totalized path laws. Their fallback values outside
the supported index range are excluded by `hθ`, and the estimates are asserted almost surely.
-/
public theorem ae_excursion_preRecord_dimH_coveringExponent {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (hDim : ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      dimH (NNReal.toReal '' {s | s ≤ t ∧ supRunning f s = f.1 s}) =
        ENNReal.ofReal (1 - 1 / θ))
    (hCover : ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      let S := NNReal.toReal '' {s | s ≤ t ∧ supRunning f s = f.1 s}
      ∀ d : ℝ, 1 - 1 / θ < d →
        ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent S c d) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      let R (a : unitInterval) : Set ℝ := (fun u : unitInterval => (u : ℝ)) ''
        {u | 0 < u ∧ u < a ∧ ∀ r ∈ Icc u a, Function.leftLim Z u ≤ Z r}
      (∀ a : unitInterval, 0 < a → a < 1 → 0 < Z a - Function.leftLim Z a →
        dimH (R a) = ENNReal.ofReal (1 - 1 / θ) ∧
          ∀ d : ℝ, 1 - 1 / θ < d →
            ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent (R a) c d) ∧
      Dense {a : unitInterval | 0 < a ∧ a < 1 ∧
        dimH (R a) = ENNReal.ofReal (1 - 1 / θ) ∧
          ∀ d : ℝ, 1 - 1 / θ < d →
            ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent (R a) c d} := by
  apply ae_excursion_preRecordStats hθ
  filter_upwards [hDim, hCover] with f hfDim hfCover t ht
  exact ⟨hfDim t ht, hfCover t ht⟩

/-- Running-infimum records after dense anchors of the Brownian excursion (`θ = 2`). Given the
a.s. covering estimates of the running-infimum record set of the stable process at every positive
horizon, almost surely under the normalized excursion law, for a dense set of interior anchors
`a`, the set of times `t > a` whose path value is at most the path value at every time of
`[a, t]` has finite covering coefficients at every exponent above `1 / 2`. The record set in the
hypothesis is `stableInfRecordSet f t`, so `ae_stableInfRecordRange_coveringExponent` supplies
it. The anchors are the images of rational times under the straddling clock; the post-anchor
increments are a shifted stable path, by the Markov property at deterministic times. -/
public theorem ae_excursion_postRecord_coveringExponent_two
    (hCover : ∀ᵐ f : DLoc ∂(stableLocalLaw 2 : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      ∀ d : ℝ, 1 / 2 < d → ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent
        (NNReal.toReal '' {s | s ≤ t ∧ runningInfLoc f s = f.1 s}) c d) :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      Dense {a : unitInterval | 0 < a ∧ a < 1 ∧
        let R : Set ℝ := (fun t : unitInterval => (t : ℝ)) ''
          {t | a < t ∧ ∀ r ∈ Icc a t, Z t ≤ Z r}
        ∀ d : ℝ, 1 / 2 < d →
          ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent R c d} := by
  have hθ : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  let μ : Measure DLoc := stableLocalLaw 2
  let Z (f : DLoc) : D 1 ℝ := excursionRestrict 1 (normalizeExc 2 (straddlingExcursion 1 f))
  have hshift : ∀ᵐ f ∂μ, ∀ q : ℚ≥0, ∀ T : ℝ≥0, 0 < T →
      ∀ d : ℝ, 1 / 2 < d → ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent
        (NNReal.toReal '' {s | s ≤ T ∧
          runningInfLoc (DLoc.shift q f) s = (DLoc.shift q f).1 s}) c d := by
    let : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
    apply ae_all_iff.mpr
    intro q
    refine ae_of_ae_map (p := fun f : DLoc => ∀ T : ℝ≥0, 0 < T →
      ∀ d : ℝ, 1 / 2 < d → ∃ c : ℝ≥0∞, c ≠ ∞ ∧ Metric.HasCoveringExponent
        (NNReal.toReal '' {s | s ≤ T ∧ runningInfLoc f s = f.1 s}) c d)
      (DLoc.measurable_shift_fixed q).aemeasurable ?_
    rw [show Measure.map (DLoc.shift q) μ = μ from map_shift_stableLocalLaw hθ q]
    exact hCover
  rw [← map_straddling_restrict_eq_levyExcLaw hθ (t := 1) zero_lt_one]
  have hZmeas : AEMeasurable Z μ := (measurable_excursionRestrict 1).comp_aemeasurable
    ((measurable_normalizeExc 2).comp_aemeasurable (aemeasurable_straddlingExcursion hθ 1))
  apply ae_map_of_ae_preimage hZmeas
  filter_upwards [ae_straddle_spec hθ (t := 1) zero_lt_one,
    ae_normalize_straddling_path hθ (t := 1) zero_lt_one, hshift] with f hf hp hQ
  let g := straddleStart 1 f
  let e := straddleEnd 1 f
  let β := e - g
  have hge : g < e := hf.2.2.2.2.1.1
  have hβ : 0 < β := tsub_pos_of_lt hge
  have hβR : (0 : ℝ) < β := hβ
  let C (u : unitInterval) : ℝ≥0 := g + β * (u : ℝ).toNNReal
  have hcoord (u : unitInterval) : (C u : ℝ) = (g : ℝ) + β * (u : ℝ) := by
    simp only [C, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ u.2.1]
  have hC : StrictMono C := by
    intro u v huv
    change (C u : ℝ) < (C v : ℝ)
    rw [hcoord, hcoord]
    gcongr
  have hC0 : C 0 = g := by simp [C]
  have hC1 : C 1 = e := by simp [C, β, add_tsub_cancel_of_le hge.le]
  have hZ (u : unitInterval) : Z f u =
      (straddleLife 1 f) ^ (-(1 / (2 : ℝ))) * (f.1 (C u) - f.1 g) := by
    have hu : C u ≤ e := (hC.monotone (show u ≤ 1 from le_top)).trans hC1.le
    let u' : ℝ≥0 := ⟨(u : ℝ), u.2.1⟩
    have hu' : u' = (u : ℝ).toNNReal :=
      NNReal.coe_injective (Real.coe_toNNReal _ u.2.1).symm
    have h := hp u'
    change Z f u = (straddleLife 1 f) ^ (-(1 / (2 : ℝ))) *
      (f.1 (min (g + β * u') e) - f.1 g) at h
    rw [hu'] at h
    change Z f u = (straddleLife 1 f) ^ (-(1 / (2 : ℝ))) *
      (f.1 (min (C u) e) - f.1 g) at h
    rwa [min_eq_left hu] at h
  have hcoeff : 0 < (straddleLife 1 f) ^ (-(1 / (2 : ℝ))) := by
    apply Real.rpow_pos_of_pos
    change (0 : ℝ) < (e : ℝ) - g
    exact sub_pos.mpr hge
  have hCsurj (u : ℝ≥0) (hu : u ∈ Icc g e) : ∃ a : unitInterval, C a = u := by
    have h₁ : (g : ℝ) ≤ u := hu.1
    have h₂ : (u : ℝ) ≤ e := hu.2
    have hb : (β : ℝ) = (e : ℝ) - g := NNReal.coe_sub hge.le
    let a : unitInterval := ⟨((u : ℝ) - g) / β, div_nonneg (sub_nonneg.mpr h₁) hβR.le,
      (div_le_iff₀ hβR).mpr (by linarith)⟩
    refine ⟨a, NNReal.coe_injective ?_⟩
    rw [hcoord]
    change (g : ℝ) + β * (((u : ℝ) - g) / β) = u
    field_simp
    ring
  apply dense_of_exists_between
  intro u v huv
  obtain ⟨q, hqu, hqv⟩ := BGW.Probability.exists_nnrat_btwn (hC huv)
  obtain ⟨a, ha⟩ := hCsurj q
    ⟨(hC0 ▸ hC.monotone (bot_le : 0 ≤ u)).trans hqu.le,
      hqv.le.trans (hC1 ▸ hC.monotone (le_top : v ≤ 1))⟩
  have hua := hC.lt_iff_lt.mp (ha ▸ hqu)
  have hav := hC.lt_iff_lt.mp (ha ▸ hqv)
  refine ⟨a, ⟨bot_le.trans_lt hua, hav.trans_le le_top, ?_⟩, hua, hav⟩
  dsimp only
  intro d hd
  let T := e - (q : ℝ≥0)
  have hqE : (q : ℝ≥0) < e := hqv.trans_le (hC1 ▸ hC.monotone (le_top : v ≤ 1))
  obtain ⟨c, hc, hcov⟩ := hQ q T (tsub_pos_of_lt hqE) d hd
  let F (x : ℝ) := (a : ℝ) + x / β
  let G : ℝ →ᵈ ℝ := Dilation.mkOfDistEq F
    ⟨((β : ℝ)⁻¹).toNNReal, (Real.toNNReal_pos.mpr (inv_pos.mpr hβR)).ne', by
      intro x y
      simp only [Real.dist_eq, F, Real.coe_toNNReal _ (inv_pos.mpr hβR).le]
      rw [show (a : ℝ) + x / β - ((a : ℝ) + y / β) = (β : ℝ)⁻¹ * (x - y) by ring,
        abs_mul, abs_of_nonneg (inv_pos.mpr hβR).le]⟩
  obtain ⟨c', hc', hcov'⟩ := hasCoveringExponent_dilation G hcov hc (by linarith)
  refine ⟨2 ^ d * c', by finiteness, hcov'.subset ?_ (by linarith)⟩
  rintro _ ⟨t, ⟨hat, ht⟩, rfl⟩
  have hqt : (q : ℝ≥0) ≤ C t := ha ▸ hC.monotone hat.le
  let s := C t - (q : ℝ≥0)
  have hs : (q : ℝ≥0) + s = C t := add_tsub_cancel_of_le hqt
  refine ⟨(s : ℝ), ⟨s, ⟨tsub_le_tsub_right
    (hC1 ▸ hC.monotone (le_top : t ≤ 1)) _, ?_⟩, rfl⟩, ?_⟩
  · apply le_antisymm (runningInfLoc_le_eval _ _ ⟨s, le_rfl⟩)
    apply le_runningInfLoc
    intro r
    change f.1 ((q : ℝ≥0) + s) - f.1 (q : ℝ≥0) ≤
      f.1 ((q : ℝ≥0) + r.1) - f.1 (q : ℝ≥0)
    rw [hs]
    apply sub_le_sub_right
    have hrq : (q : ℝ≥0) ≤ (q : ℝ≥0) + r.1 := le_self_add
    have hrt : (q : ℝ≥0) + r.1 ≤ C t := by rw [← hs]; gcongr; exact r.2
    have hgq : g ≤ (q : ℝ≥0) := by
      rw [← hC0, ← ha]
      exact hC.monotone (bot_le : 0 ≤ a)
    obtain ⟨w, hw⟩ := hCsurj _ ⟨hgq.trans hrq,
      hrt.trans (hC1 ▸ hC.monotone (le_top : t ≤ 1))⟩
    have hrec := ht w ⟨hC.le_iff_le.mp (ha ▸ hw ▸ hrq), hC.le_iff_le.mp (hw ▸ hrt)⟩
    rw [hZ, hZ] at hrec
    have hlevel := le_of_mul_le_mul_left hrec hcoeff
    rw [hw] at hlevel
    linarith only [hlevel]
  · change (a : ℝ) + (s : ℝ) / β = t
    have hs' : (s : ℝ) = (C t : ℝ) - (C a : ℝ) := by rw [NNReal.coe_sub hqt, ha]
    rw [hs', hcoord t, hcoord a]
    field_simp
    ring

end BGW.StableTrees.RecordRangeDimensionAux
