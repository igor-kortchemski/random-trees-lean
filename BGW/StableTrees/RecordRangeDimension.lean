/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension.CoveringExponent
public import BGW.StableTrees.SupremumLocalTimePublic
public import BGW.StableTrees.RecordRangeDimensionAuxExcursion
public import BGW.StableTrees.StablePassageSubordinator
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import BGW.StableTrees.StablePassageSubordinatorIncrements
import BGW.StableTrees.RecordRangeDimensionAuxIncrements
import BGW.StableTrees.RecordRangeDimensionAuxLower
import BGW.StableTrees.RecordRangeDimensionAuxCover
import BGW.StableTrees.RecordRangeDimensionAuxRecords
public import BGW.StableTrees.RecordRangeDimensionAuxReverse

/-!
# Ranges of stable subordinators and record times

This module constructs the two unit-scale subordinators associated with the running infimum
and supremum of a stable Lévy process and identifies their unit-scale stable laws.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
open BGW.Skorokhod

namespace BGW.StableTrees

/-- The canonical càdlàg-path law of a driftless stable subordinator of index `ρ`, with
independent stationary increments and increment Laplace exponent `κ * t * q ^ ρ` for some
positive scale `κ`. -/
structure IsStableSubordinatorLaw (ρ : ℝ) (P : ProbabilityMeasure DLoc) : Prop where
  start : ∀ᵐ f : DLoc ∂(P : Measure DLoc), f.1 0 = 0
  monotone : ∀ᵐ f : DLoc ∂(P : Measure DLoc), Monotone f.1
  indep : HasIndepIncrements (fun t (f : DLoc) => f.1 t) (P : Measure DLoc)
  laplace : ∃ κ : ℝ, 0 < κ ∧ ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
    ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂(P : Measure DLoc) =
      Real.exp (-κ * ((t - s : ℝ≥0) : ℝ) * q ^ ρ)

open scoped Classical in
/-- The càdlàg realization of the downward-passage clock, with the zero path away from the
almost-sure càdlàg event. -/
noncomputable def passageSubordinatorPath (f : DLoc) : DLoc :=
  if h : IsCadlag (fun x : ℝ≥0 => (passageTime x f : ℝ)) then
    ⟨fun x : ℝ≥0 => (passageTime x f : ℝ), h⟩
  else DLoc.zero

/-- The `DLoc` pushforward of `stableLocalLaw θ` by the càdlàg passage-time process. The
supported range is `1 < θ ≤ 2`. The definition remains total: if a.e. measurability fails,
`Measure.map`
uses Mathlib's arbitrary Dirac fallback, as for `stableLaminationLaw`. -/
noncomputable def passageSubordinatorLaw (θ : ℝ) : ProbabilityMeasure DLoc :=
  (stableLocalLaw θ).map passageSubordinatorPath

open scoped Classical in
/-- The càdlàg realization of the ascending ladder-time clock, with the zero path away from the
almost-sure path-regularity event. -/
noncomputable def supLadderSubordinatorPath (θ : ℝ) (f : DLoc) : DLoc :=
  if h : IsCadlag (fun x : ℝ≥0 => (supLadderTime θ x f : ℝ)) then
    ⟨fun x : ℝ≥0 => (supLadderTime θ x f : ℝ), h⟩
  else DLoc.zero

/-- The `DLoc` pushforward of the ascending local-time inverse. The supported range is
`1 < θ ≤ 2`. The definition remains total: if a.e. measurability fails, `Measure.map` uses
Mathlib's arbitrary Dirac fallback, as for `stableLaminationLaw`. -/
noncomputable def supLadderSubordinatorLaw (θ : ℝ) : ProbabilityMeasure DLoc :=
  (stableLocalLaw θ).map (supLadderSubordinatorPath θ)

private theorem measurable_dLoc_of_eval {α : Type*} [MeasurableSpace α] (F : α → DLoc)
    (h : ∀ t : ℝ≥0, Measurable fun x => (F x).1 t) : Measurable F := by
  rw [measurable_iff_comap_le]
  change (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance).comap F ≤ _
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact (h t).comap_le

open scoped Classical in
private noncomputable def totalCadlagPath {α : Type*}
    (g : α → ℝ≥0 → ℝ) (x : α) : DLoc :=
  if h : IsCadlag (g x) then ⟨g x, h⟩ else DLoc.zero

open scoped Classical in
private theorem aemeasurable_dLoc_path_of_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : α → ℝ≥0 → ℝ) (hg : ∀ t, Measurable fun x => g x t)
    (hc : ∀ᵐ x ∂μ, IsCadlag (g x)) :
    AEMeasurable (totalCadlagPath g) μ := by
  let N := toMeasurable μ {x | ¬IsCadlag (g x)}
  have hN : μ N = 0 := by
    rw [show N = toMeasurable μ {x | ¬IsCadlag (g x)} from rfl, measure_toMeasurable]
    exact measure_eq_zero_iff_ae_notMem.mpr (by simpa using hc)
  have hgood (x : α) (hx : x ∉ N) : IsCadlag (g x) := by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  let F : α → DLoc := fun x => if hx : x ∈ Nᶜ then ⟨g x, hgood x hx⟩ else DLoc.zero
  have hF : Measurable F := by
    apply measurable_dLoc_of_eval
    intro t
    have hset : MeasurableSet Nᶜ := (measurableSet_toMeasurable _ _).compl
    have heq : (fun x => (F x).1 t) = fun x => if x ∈ Nᶜ then g x t else 0 := by
      funext x
      by_cases hx : x ∈ Nᶜ <;> simp [F, hx, DLoc.zero]
    rw [heq]
    exact Measurable.ite hset (hg t) measurable_const
  refine ⟨F, hF, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with x hx
  have hxc : x ∈ Nᶜ := hx
  have hNG : x ∉ N := hx
  simp [totalCadlagPath, F, hxc, hgood x hNG, DLoc.zero]
  apply Subtype.ext
  rfl

private theorem aemeasurable_passageSubordinatorPath {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    AEMeasurable passageSubordinatorPath (stableLocalLaw θ : Measure DLoc) := by
  classical
  change AEMeasurable (totalCadlagPath (fun f x => (passageTime x f : ℝ)))
    (stableLocalLaw θ : Measure DLoc)
  apply aemeasurable_dLoc_path_of_ae
    (fun f x => (passageTime x f : ℝ))
    (fun x => (measurable_passageTime x).coe_nnreal_real)
  filter_upwards [ae_isCadlag_monotone_passage hθ] with f hf
  exact hf.1

private theorem isCadlag_real_of_monotone_rightContinuous {g : ℝ≥0 → ℝ}
    (hm : Monotone g) (hr : ∀ z, ContinuousWithinAt g (Ici z) z) : IsCadlag g := by
  refine ⟨fun z => (hr z).mono Ioi_subset_Ici_self, fun z => ?_⟩
  exact ⟨sSup (g '' Iio z), hm.tendsto_nhdsLT z⟩

private theorem aemeasurable_supLadderSubordinatorPath {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    AEMeasurable (supLadderSubordinatorPath θ) (stableLocalLaw θ : Measure DLoc) := by
  classical
  change AEMeasurable (totalCadlagPath (fun f x => (supLadderTime θ x f : ℝ)))
    (stableLocalLaw θ : Measure DLoc)
  apply aemeasurable_dLoc_path_of_ae
    (fun f x => (supLadderTime θ x f : ℝ))
    (fun x => (Measurable.of_uncurry_left (f := supLadderTime θ)
      (measurable_supLadder_uncurry θ).1).coe_nnreal_real)
  filter_upwards [ae_supLadder_spec hθ] with f hf
  have hm : Monotone (fun x : ℝ≥0 => (supLadderTime θ x f : ℝ)) := by
    intro x y hxy
    exact_mod_cast hf.2.2.1 hxy
  apply isCadlag_real_of_monotone_rightContinuous hm
  intro z
  exact NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hf.2.2.2.1 z)

private theorem ae_map_of_ae_preimage_dLoc {μ : Measure DLoc} [IsFiniteMeasure μ]
    {F : DLoc → DLoc} (hF : AEMeasurable F μ) {P : DLoc → Prop}
    (h : ∀ᵐ f ∂μ, P (F f)) : ∀ᵐ g ∂μ.map F, P g := by
  let : Nonempty DLoc := ⟨DLoc.zero⟩
  let k := hF.mk F
  have hk : Measurable k := hF.measurable_mk
  have he := hF.ae_eq_mk
  have h' : ∀ᵐ f ∂μ, P (k f) := by
    filter_upwards [h, he] with f hf hef
    change F f = k f at hef
    rwa [← hef]
  rw [Measure.map_congr he]
  let K := condDistrib id k μ
  have hj : (μ.map k) ⊗ₘ K = μ.map (fun f => (k f, f)) :=
    compProd_map_condDistrib hk.aemeasurable measurable_id.aemeasurable
  have hgraph : ∀ᵐ z : DLoc × DLoc ∂((μ.map k) ⊗ₘ K), z.1 = k z.2 := by
    rw [hj]
    exact (ae_map_iff (hk.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hk.comp measurable_snd))).mpr
      (Eventually.of_forall fun _ => rfl)
  have hgood : ∀ᵐ z : DLoc × DLoc ∂((μ.map k) ⊗ₘ K), P (k z.2) := by
    apply ae_of_ae_map measurable_snd.aemeasurable (p := fun f => P (k f))
    change ∀ᵐ f ∂((μ.map k) ⊗ₘ K).snd, P (k f)
    rw [hj]
    change ∀ᵐ f ∂(μ.map (fun f => (k f, id f))).snd, P (k f)
    rwa [Measure.snd_map_prodMk hk measurable_id, Measure.map_id]
  filter_upwards [Measure.ae_ae_of_ae_compProd (hgraph.and hgood)] with z hz
  obtain ⟨f, hzf, hf⟩ := hz.exists
  exact hzf.symm ▸ hf

private theorem iIndepFun_map_dLoc {ι : Type*}
    {μ : Measure DLoc} {F : DLoc → DLoc} (hF : AEMeasurable F μ)
    {Y : ι → DLoc → ℝ} (hY : ∀ i, Measurable (Y i))
    (h : iIndepFun (fun i f => Y i (F f)) μ) : iIndepFun Y (μ.map F) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hmS : MeasurableSet (⋂ i ∈ S, Y i ⁻¹' sets i) := by
    apply MeasurableSet.biInter S.countable_toSet
    intro i hi
    exact hY i (hsets i hi)
  calc
    (μ.map F) (⋂ i ∈ S, Y i ⁻¹' sets i) =
        μ (⋂ i ∈ S, (fun f => Y i (F f)) ⁻¹' sets i) := by
      rw [Measure.map_apply_of_aemeasurable hF hmS]
      simp only [preimage_iInter, preimage_preimage]
    _ = ∏ i ∈ S, μ ((fun f => Y i (F f)) ⁻¹' sets i) := h S hsets
    _ = ∏ i ∈ S, (μ.map F) (Y i ⁻¹' sets i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Measure.map_apply_of_aemeasurable hF (hY i (hsets i hi))]
      rfl

private theorem eval_passageSubordinatorPath_ae {θ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (x : ℝ≥0) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      (passageSubordinatorPath f).1 x = (passageTime x f : ℝ) := by
  filter_upwards [ae_isCadlag_monotone_passage hθ] with f hf
  simp [passageSubordinatorPath, hf.1]

private theorem eval_supLadderSubordinatorPath_ae {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (x : ℝ≥0) : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      (supLadderSubordinatorPath θ f).1 x = (supLadderTime θ x f : ℝ) := by
  filter_upwards [ae_supLadderPair_path hθ] with f hf
  have hc : IsCadlag (fun x : ℝ≥0 => (supLadderTime θ x f : ℝ)) :=
    isCadlag_real_of_monotone_rightContinuous hf.2.1
      (fun z => (hf.2.2.2 z).fst)
  simp [supLadderSubordinatorPath, hc]

private theorem integral_exp_neg_supLadder_increment {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (s t : ℝ≥0) (hst : s ≤ t) (q : ℝ) (hq : 0 ≤ q) :
    ∫ f, Real.exp (-q * ((supLadderTime θ t f : ℝ) - supLadderTime θ s f))
        ∂(stableLocalLaw θ : Measure DLoc) =
      Real.exp (-((t - s : ℝ≥0) : ℝ) * q ^ (1 - 1 / θ)) := by
  let E : ℝ × ℝ → ℝ := fun p => Real.exp (-q * p.1)
  have hE : Measurable E := by fun_prop
  calc
    _ = ∫ p, E p ∂((stableLocalLaw θ : Measure DLoc).map (supLadderIncrement θ s t)) := by
      rw [integral_map (measurable_supLadderIncrement θ s t).aemeasurable
        hE.aestronglyMeasurable]
      rfl
    _ = ∫ p, E p ∂((stableLocalLaw θ : Measure DLoc).map (supLadderPair θ (t - s))) := by
      rw [map_supLadderIncrement hθ hst]
    _ = ∫ f, Real.exp (-q * (supLadderTime θ (t - s) f : ℝ))
        ∂(stableLocalLaw θ : Measure DLoc) := by
      rw [integral_map (measurable_supLadderPair θ (t - s)).aemeasurable
        hE.aestronglyMeasurable]
      rfl
    _ = _ := (integral_exp_neg_supLadder hθ (t - s) hq (le_refl 0)).2.1

private theorem integral_exp_neg_passage_path_law {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (s t : ℝ≥0) (hst : s ≤ t) (q : ℝ) (hq : 0 ≤ q) :
    ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂(passageSubordinatorLaw θ : Measure DLoc) =
      Real.exp (-((t - s : ℝ≥0) : ℝ) * q ^ (1 / θ)) := by
  let E : DLoc → ℝ := fun g => Real.exp (-q * (g.1 t - g.1 s))
  have hE : Measurable E :=
    (measurable_const.mul ((DLoc.measurable_eval t).sub (DLoc.measurable_eval s))).exp
  rw [passageSubordinatorLaw]
  change (∫ f, E f ∂((stableLocalLaw θ : Measure DLoc).map passageSubordinatorPath)) = _
  rw [integral_map (aemeasurable_passageSubordinatorPath hθ) hE.aestronglyMeasurable]
  let F : ℝ → ℝ := fun x => Real.exp (-q * x)
  have hF : Measurable F := by fun_prop
  let G : DLoc → ℝ := fun f =>
    (passageTime (s + (t - s)) f : ℝ) - (passageTime s f : ℝ)
  have hG : Measurable G :=
    (measurable_passageTime _).coe_nnreal_real.sub (measurable_passageTime _).coe_nnreal_real
  calc
    _ = ∫ f, Real.exp (-q * ((passageTime t f : ℝ) - passageTime s f))
        ∂(stableLocalLaw θ : Measure DLoc) := by
      apply integral_congr_ae
      filter_upwards [eval_passageSubordinatorPath_ae hθ s,
        eval_passageSubordinatorPath_ae hθ t] with f hs ht
      simp only [E, hs, ht]
    _ = ∫ x, F x ∂((stableLocalLaw θ : Measure DLoc).map G) := by
      symm
      rw [integral_map hG.aemeasurable hF.aestronglyMeasurable]
      simp only [G, F, add_tsub_cancel_of_le hst]
    _ = ∫ x, F x ∂passageLaw θ (t - s) := by
      rw [show G = (fun f : DLoc =>
        (passageTime (s + (t - s)) f : ℝ) - (passageTime s f : ℝ)) from rfl,
        map_passageIncrement hθ]
    _ = _ := by
      simpa only [F] using integral_exp_neg_passageLaw hθ (t - s) hq

private theorem integral_exp_neg_supLadder_path_law {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (s t : ℝ≥0) (hst : s ≤ t) (q : ℝ) (hq : 0 ≤ q) :
    ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂(supLadderSubordinatorLaw θ : Measure DLoc) =
      Real.exp (-((t - s : ℝ≥0) : ℝ) * q ^ (1 - 1 / θ)) := by
  let E : DLoc → ℝ := fun g => Real.exp (-q * (g.1 t - g.1 s))
  have hE : Measurable E :=
    (measurable_const.mul ((DLoc.measurable_eval t).sub (DLoc.measurable_eval s))).exp
  rw [supLadderSubordinatorLaw]
  change (∫ f, E f ∂((stableLocalLaw θ : Measure DLoc).map
    (supLadderSubordinatorPath θ))) = _
  rw [
    integral_map (aemeasurable_supLadderSubordinatorPath hθ) hE.aestronglyMeasurable]
  calc
    _ = ∫ f, Real.exp (-q * ((supLadderTime θ t f : ℝ) - supLadderTime θ s f))
        ∂(stableLocalLaw θ : Measure DLoc) := by
      apply integral_congr_ae
      filter_upwards [eval_supLadderSubordinatorPath_ae hθ s,
        eval_supLadderSubordinatorPath_ae hθ t] with f hs ht
      simp only [E, hs, ht]
    _ = _ := integral_exp_neg_supLadder_increment hθ s t hst q hq

/-- At unit scale and for `1 < θ ≤ 2`, the passage-time pushforward is a stable subordinator of
index `1/θ`. The proof uses `ae_isCadlag_monotone_passage` for the paths,
`iIndepFun_passageTime_increments` for independence, and `integral_exp_neg_passageLaw` for the
independent-increment Laplace transform. The independence result treats strictly increasing
grids; Mathlib's `HasIndepIncrements` tests monotone grids, so repeated levels use the same
monotone-grid induction with level difference zero. -/
theorem isStableSubordinatorLaw_passage {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    IsStableSubordinatorLaw (1 / θ) (passageSubordinatorLaw θ) ∧
      ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
        ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂(passageSubordinatorLaw θ : Measure DLoc) =
          Real.exp (-((t - s : ℝ≥0) : ℝ) * q ^ (1 / θ)) := by
  have hstart : ∀ᵐ f : DLoc ∂(passageSubordinatorLaw θ : Measure DLoc), f.1 0 = 0 := by
    apply ae_map_of_ae_preimage_dLoc (aemeasurable_passageSubordinatorPath hθ)
    filter_upwards [eval_passageSubordinatorPath_ae hθ 0,
      ae_isCadlag_monotone_passage hθ] with f he hf
    rw [he, hf.2.2, NNReal.coe_zero]
  have hmono : ∀ᵐ f : DLoc ∂(passageSubordinatorLaw θ : Measure DLoc), Monotone f.1 := by
    apply ae_map_of_ae_preimage_dLoc (aemeasurable_passageSubordinatorPath hθ)
    filter_upwards [ae_isCadlag_monotone_passage hθ] with f hf
    have hm : Monotone (fun x : ℝ≥0 => (passageTime x f : ℝ)) := fun _ _ hxy => by
      exact_mod_cast hf.2.1 hxy
    simpa [passageSubordinatorPath, hf.1] using hm
  have hindep : HasIndepIncrements (fun t (f : DLoc) => f.1 t)
      (passageSubordinatorLaw θ : Measure DLoc) := by
    intro n z hz
    let Y : Fin n → DLoc → ℝ := fun i f => f.1 (z i.succ) - f.1 (z i.castSucc)
    change iIndepFun Y ((stableLocalLaw θ : Measure DLoc).map passageSubordinatorPath)
    apply iIndepFun_map_dLoc (aemeasurable_passageSubordinatorPath hθ)
      (Y := Y) (fun i => by
        exact (DLoc.measurable_eval (z i.succ)).sub (DLoc.measurable_eval (z i.castSucc)))
    apply (RecordRangeDimension.iIndepFun_passageTime_increments hθ n z hz).congr
    intro i
    filter_upwards [eval_passageSubordinatorPath_ae hθ (z i.succ),
      eval_passageSubordinatorPath_ae hθ (z i.castSucc)] with f hs hsc
    simp [Y, hs, hsc]
  refine ⟨⟨hstart, hmono, hindep, ⟨1, zero_lt_one, ?_⟩⟩,
    integral_exp_neg_passage_path_law hθ⟩
  intro s t hst q hq
  simpa using integral_exp_neg_passage_path_law hθ s t hst q hq

/-- At unit scale and for `1 < θ ≤ 2`, the ascending local-time inverse is a stable subordinator
of index `1 - 1/θ`, using its monotonicity, right continuity, restart and Laplace transform.
-/
theorem isStableSubordinatorLaw_supLadder {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    IsStableSubordinatorLaw (1 - 1 / θ) (supLadderSubordinatorLaw θ) ∧
      ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q →
        ∫ f, Real.exp (-q * (f.1 t - f.1 s)) ∂(supLadderSubordinatorLaw θ : Measure DLoc) =
          Real.exp (-((t - s : ℝ≥0) : ℝ) * q ^ (1 - 1 / θ)) := by
  have hstart : ∀ᵐ f : DLoc ∂(supLadderSubordinatorLaw θ : Measure DLoc), f.1 0 = 0 := by
    apply ae_map_of_ae_preimage_dLoc (aemeasurable_supLadderSubordinatorPath hθ)
    filter_upwards [eval_supLadderSubordinatorPath_ae hθ 0, ae_supLadder_spec hθ] with f he hf
    rw [he, hf.2.1, NNReal.coe_zero]
  have hmono : ∀ᵐ f : DLoc ∂(supLadderSubordinatorLaw θ : Measure DLoc), Monotone f.1 := by
    apply ae_map_of_ae_preimage_dLoc (aemeasurable_supLadderSubordinatorPath hθ)
    filter_upwards [ae_supLadderPair_path hθ] with f hf
    have hc : IsCadlag (fun x : ℝ≥0 => (supLadderTime θ x f : ℝ)) :=
      isCadlag_real_of_monotone_rightContinuous hf.2.1
        (fun z => (hf.2.2.2 z).fst)
    intro x y hxy
    have h := hf.2.1 hxy
    change (supLadderTime θ x f : ℝ) ≤ (supLadderTime θ y f : ℝ) at h
    simpa [supLadderSubordinatorPath, hc] using h
  have hindep : HasIndepIncrements (fun t (f : DLoc) => f.1 t)
      (supLadderSubordinatorLaw θ : Measure DLoc) := by
    intro n z hz
    let Y : Fin n → DLoc → ℝ := fun i f => f.1 (z i.succ) - f.1 (z i.castSucc)
    change iIndepFun Y ((stableLocalLaw θ : Measure DLoc).map (supLadderSubordinatorPath θ))
    apply iIndepFun_map_dLoc (aemeasurable_supLadderSubordinatorPath hθ)
      (Y := Y) (fun i => by
        exact (DLoc.measurable_eval (z i.succ)).sub (DLoc.measurable_eval (z i.castSucc)))
    have hi := (iIndepFun_supLadderIncrement hθ n z hz).comp
      (fun _ => (fun p : ℝ × ℝ => p.1))
      (fun _ => (measurable_fst : Measurable (fun p : ℝ × ℝ => p.1)))
    apply hi.congr
    intro i
    filter_upwards [eval_supLadderSubordinatorPath_ae hθ (z i.succ),
      eval_supLadderSubordinatorPath_ae hθ (z i.castSucc)] with f hs hsc
    simp [Y, supLadderIncrement, hs, hsc]
  refine ⟨⟨hstart, hmono, hindep, ⟨1, zero_lt_one, ?_⟩⟩,
    integral_exp_neg_supLadder_path_law hθ⟩
  intro s t hst q hq
  simpa using integral_exp_neg_supLadder_path_law hθ s t hst q hq


/-- The closed range of a local càdlàg path up to horizon `t`. -/
noncomputable def subordinatorRange (f : DLoc) (t : ℝ≥0) : Set ℝ :=
  closure (f.1 '' Set.Icc 0 t)

private theorem ae_stableSubordinatorRange_dimH_lower {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (P : ProbabilityMeasure DLoc) (hP : IsStableSubordinatorLaw ρ P) :
    ∀ᵐ f : DLoc ∂(P : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      ENNReal.ofReal ρ ≤ dimH (subordinatorRange f t) := by
  obtain ⟨κ, hκ, hL⟩ := hP.laplace
  exact RecordRangeDimensionAux.ae_index_le_dimH_range ⟨hρ.1, hρ.2.le⟩ hκ
    hP.start hP.monotone hL

/-- At every positive finite horizon, the closed range of a stable `ρ`-subordinator has Hausdorff
dimension `ρ` almost surely. -/
theorem ae_stableSubordinatorRange_dimH {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (P : ProbabilityMeasure DLoc) (hP : IsStableSubordinatorLaw ρ P) :
    ∀ᵐ f : DLoc ∂(P : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      dimH (subordinatorRange f t) = ENNReal.ofReal ρ := by
  obtain ⟨κ, hκ, hL⟩ := hP.laplace
  filter_upwards [ae_stableSubordinatorRange_dimH_lower hρ P hP,
    RecordRangeDimensionAux.ae_range_coveringExponent hρ.1 hκ
      hP.start hP.monotone hP.indep hL] with f hf hg t ht
  refine le_antisymm ?_ (hf t ht)
  by_contra! hbad
  obtain ⟨d, hdρ, hdD⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbad
  have hd : ρ < (d : ℝ) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hρ.1.le] at hdρ
    exact_mod_cast hdρ
  obtain ⟨c, hc, hcov⟩ := hg t d hd
  exact (not_lt_of_ge (BGW.Geometry.Dimension.dimH_le_of_hasCoveringExponent_nnreal hcov hc)) hdD

/-- At every positive finite horizon and every real exponent larger than `ρ`, the closed range
has a finite covering-exponent coefficient almost surely. The source assumes `ρ < 1`,
but the proof uses only `0 < ρ`. -/
theorem ae_stableSubordinatorRange_coveringExponent {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (P : ProbabilityMeasure DLoc) (hP : IsStableSubordinatorLaw ρ P) :
    ∀ᵐ f : DLoc ∂(P : Measure DLoc), ∀ t : ℝ≥0, 0 < t → ∀ d : ℝ, ρ < d →
      ∃ c : ℝ≥0∞, c ≠ ∞ ∧
        Metric.HasCoveringExponent (subordinatorRange f t) c d := by
  obtain ⟨κ, hκ, hL⟩ := hP.laplace
  filter_upwards [RecordRangeDimensionAux.ae_range_coveringExponent hρ.1 hκ
    hP.start hP.monotone hP.indep hL] with f hf t _ d hd
  exact hf t d hd

/-- Real times at most `t` at which the spectrally positive path equals its running supremum.
The explicit image keeps the dependence on the horizon `t` visible. -/
def stableSupRecordSet (f : DLoc) (t : ℝ≥0) : Set ℝ :=
  (fun s : ℝ≥0 => (s : ℝ)) '' {s | s ≤ t ∧ supRunning f s = f.1 s}

/-- Real times at most `t` at which the spectrally positive path equals its running infimum.
The explicit image keeps the dependence on the horizon `t` visible. -/
def stableInfRecordSet (f : DLoc) (t : ℝ≥0) : Set ℝ :=
  (fun s : ℝ≥0 => (s : ℝ)) '' {s | s ≤ t ∧ runningInfLoc f s = f.1 s}

private theorem ae_supRecord_ladder_bracket {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      (∃ x : ℝ≥0, 0 < x ∧ subordinatorRange (supLadderSubordinatorPath θ f) x ⊆
        stableSupRecordSet f t) ∧
      (∃ x : ℝ≥0, 0 < x ∧ stableSupRecordSet f t ⊆
        subordinatorRange (supLadderSubordinatorPath θ f) x) := by
  filter_upwards [RecordRangeDimensionAux.ae_supRecord_bracket hθ,
    ae_supLadderPair_path hθ] with f hf hpath t ht
  have hc : IsCadlag (fun x : ℝ≥0 => (supLadderTime θ x f : ℝ)) :=
    isCadlag_real_of_monotone_rightContinuous hpath.2.1 (fun z => (hpath.2.2.2 z).fst)
  simpa [subordinatorRange, stableSupRecordSet, supLadderSubordinatorPath, hc] using hf t ht

private theorem sup_index_mem_Ioo {θ : ℝ} (hθ : 1 < θ) :
    0 < 1 - 1 / θ ∧ 1 - 1 / θ < 1 := by
  have hp : 0 < θ := zero_lt_one.trans hθ
  refine ⟨sub_pos.mpr ((div_lt_iff₀ hp).mpr ?_), sub_lt_self _ (one_div_pos.mpr hp)⟩
  simpa using hθ

/-- Almost surely, at every positive finite horizon the supremum-record range has Hausdorff
dimension `1 - 1/θ`. -/
theorem ae_stableSupRecordRange_dimH {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      dimH (stableSupRecordSet f t) = ENNReal.ofReal (1 - 1 / θ) := by
  have hRange := ae_stableSubordinatorRange_dimH (sup_index_mem_Ioo hθ.1) _
    (isStableSubordinatorLaw_supLadder hθ).1
  have hPull := ae_of_ae_map (aemeasurable_supLadderSubordinatorPath hθ)
    (show ∀ᵐ g : DLoc ∂(stableLocalLaw θ : Measure DLoc).map (supLadderSubordinatorPath θ),
      ∀ t : ℝ≥0, 0 < t →
        dimH (subordinatorRange g t) = ENNReal.ofReal (1 - 1 / θ) from hRange)
  filter_upwards [hPull, ae_supRecord_ladder_bracket hθ] with f hf hb t ht
  obtain ⟨⟨x, hx, hsub⟩, ⟨y, hy, hsup⟩⟩ := hb t ht
  exact le_antisymm ((dimH_mono hsup).trans_eq (hf y hy)) ((hf x hx).symm.trans_le
    (dimH_mono hsub))

/-- Almost surely, at every positive finite horizon and every exponent larger than `1 - 1/θ`,
the supremum-record range has a finite covering-exponent coefficient. -/
theorem ae_stableSupRecordRange_coveringExponent {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      ∀ d : ℝ, 1 - 1 / θ < d →
        ∃ c : ℝ≥0∞, c ≠ ∞ ∧
          Metric.HasCoveringExponent (stableSupRecordSet f t) c d := by
  have hRange := ae_stableSubordinatorRange_coveringExponent (sup_index_mem_Ioo hθ.1) _
    (isStableSubordinatorLaw_supLadder hθ).1
  have hPull := ae_of_ae_map (aemeasurable_supLadderSubordinatorPath hθ)
    (show ∀ᵐ g : DLoc ∂(stableLocalLaw θ : Measure DLoc).map (supLadderSubordinatorPath θ),
      ∀ t : ℝ≥0, 0 < t → ∀ d : ℝ, 1 - 1 / θ < d →
        ∃ c : ℝ≥0∞, c ≠ ∞ ∧
          Metric.HasCoveringExponent (subordinatorRange g t) c d from hRange)
  filter_upwards [hPull, ae_supRecord_ladder_bracket hθ] with f hf hb t ht d hd
  obtain ⟨y, hy, hsup⟩ := (hb t ht).2
  obtain ⟨c, hc, hcov⟩ := hf y hy d hd
  refine ⟨2 ^ d * c, ?_, hcov.subset hsup ((sup_index_mem_Ioo hθ.1).1.trans hd).le⟩
  finiteness

private theorem ae_infRecord_passage_bracket {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      (∃ x : ℝ≥0, 0 < x ∧ subordinatorRange (passageSubordinatorPath f) x ⊆
        stableInfRecordSet f t) ∧
      (∃ x : ℝ≥0, 0 < x ∧ stableInfRecordSet f t ⊆
        subordinatorRange (passageSubordinatorPath f) x) := by
  filter_upwards [RecordRangeDimensionAux.ae_infRecord_bracket hθ,
    ae_isCadlag_monotone_passage hθ] with f hf hc t ht
  simpa [subordinatorRange, stableInfRecordSet, passageSubordinatorPath, hc.1] using hf t ht

private theorem passage_index_mem_Ioo {θ : ℝ} (hθ : 1 < θ) : 0 < 1 / θ ∧ 1 / θ < 1 := by
  have hp : 0 < θ := zero_lt_one.trans hθ
  exact ⟨one_div_pos.mpr hp, (div_lt_iff₀ hp).mpr (by simpa using hθ)⟩

/-- Almost surely, at every positive finite horizon the infimum-record range has Hausdorff
dimension `1/θ`. -/
theorem ae_stableInfRecordRange_dimH {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      dimH (stableInfRecordSet f t) = ENNReal.ofReal (1 / θ) := by
  have hRange := ae_stableSubordinatorRange_dimH (passage_index_mem_Ioo hθ.1) _
    (isStableSubordinatorLaw_passage hθ).1
  have hPull := ae_of_ae_map (aemeasurable_passageSubordinatorPath hθ)
    (show ∀ᵐ g : DLoc ∂(stableLocalLaw θ : Measure DLoc).map passageSubordinatorPath,
      ∀ t : ℝ≥0, 0 < t → dimH (subordinatorRange g t) = ENNReal.ofReal (1 / θ) from hRange)
  filter_upwards [hPull, ae_infRecord_passage_bracket hθ] with f hf hb t ht
  obtain ⟨⟨x, hx, hsub⟩, ⟨y, hy, hsup⟩⟩ := hb t ht
  exact le_antisymm ((dimH_mono hsup).trans_eq (hf y hy)) ((hf x hx).symm.trans_le
    (dimH_mono hsub))

/-- Almost surely, at every positive finite horizon and every exponent larger than `1/θ`, the
infimum-record range has a finite covering-exponent coefficient. -/
theorem ae_stableInfRecordRange_coveringExponent {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f : DLoc ∂(stableLocalLaw θ : Measure DLoc), ∀ t : ℝ≥0, 0 < t →
      ∀ d : ℝ, 1 / θ < d →
        ∃ c : ℝ≥0∞, c ≠ ∞ ∧
          Metric.HasCoveringExponent (stableInfRecordSet f t) c d := by
  have hRange := ae_stableSubordinatorRange_coveringExponent (passage_index_mem_Ioo hθ.1) _
    (isStableSubordinatorLaw_passage hθ).1
  have hPull := ae_of_ae_map (aemeasurable_passageSubordinatorPath hθ)
    (show ∀ᵐ g : DLoc ∂(stableLocalLaw θ : Measure DLoc).map passageSubordinatorPath,
      ∀ t : ℝ≥0, 0 < t → ∀ d : ℝ, 1 / θ < d →
        ∃ c : ℝ≥0∞, c ≠ ∞ ∧
          Metric.HasCoveringExponent (subordinatorRange g t) c d from hRange)
  filter_upwards [hPull, ae_infRecord_passage_bracket hθ] with f hf hb t ht d hd
  obtain ⟨y, hy, hsup⟩ := (hb t ht).2
  obtain ⟨c, hc, hcov⟩ := hf y hy d hd
  refine ⟨2 ^ d * c, ?_, hcov.subset hsup ((passage_index_mem_Ioo hθ.1).1.trans hd).le⟩
  finiteness

end BGW.StableTrees
