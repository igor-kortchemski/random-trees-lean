/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableStrongMarkov
public import BGW.StableTrees.StableJumpCompensation
import BGW.StableTrees.StableJumpCompensationAux
import BGW.StableTrees.LadderJumpEstimateAux
import BGW.StableTrees.ExcursionMarkovKernel

/-! Private probabilistic helpers for large-jump amplitudes. -/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.Probability BGW.Probability.Stable

namespace BGW.StableTrees.LargeJumpAmplitude

private theorem measure_noLargeJump {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u)
    (T : ℝ≥0) :
    (stableLocalLaw θ : Measure DLoc) {f | physicalJumpMeasure f (Ioc 0 T ×ˢ Ioi u) = 0} =
      ENNReal.ofReal (Real.exp (-((T : ℝ) * (levyConst θ * u ^ (-θ) / θ)))) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with hT | hT
  · simp [← hT]
  let F : Set (D (T : ℝ) ℝ) := {f | maxJump f ≤ u}
  have hF : MeasurableSet F :=
    measurableSet_le lipschitzWith_two_maxJump.continuous.measurable measurable_const
  have he : {f | physicalJumpMeasure f (Ioc 0 T ×ˢ Ioi u) = 0} = DLoc.restrict T ⁻¹' F := by
    ext f
    let : Nonempty (Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.2⟩⟩
    change physicalJumpMeasure f (Ioc 0 T ×ˢ Ioi u) = 0 ↔ maxJump (DLoc.restrict T f) ≤ u
    rw [physicalJumpMeasure_eq_encard f (measurable_box measurableSet_Ioi),
      ENat.toENNReal_eq_zero, encard_eq_zero]
    constructor
    · intro h
      apply ciSup_le
      intro s
      rw [leftLim_restrict_ladder, eval_restrict_ladder]
      apply max_le ?_ hu.le
      by_contra! hsu
      have hs₀ : 0 < (⟨s, s.2.1⟩ : ℝ≥0) :=
        pos_iff_ne_zero.mpr fun hs => zero_notMem_physicalJumpSet f (hs ▸ hu.trans hsu)
      have hs : (⟨s, s.2.1⟩ : ℝ≥0) ∈
          {s | s ∈ physicalJumpSet f ∧ (s, physicalJumpSize f s) ∈ Ioc 0 T ×ˢ Ioi u} :=
        ⟨hu.trans hsu, ⟨hs₀, s.2.2⟩, hsu⟩
      rw [h] at hs
      exact hs
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      let t : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.2, hs.2.1.2⟩
      have hsup := le_ciSup (bddAbove_maxJump (DLoc.restrict T f)) t
      have hΔ := (le_max_left _ _).trans (hsup.trans h)
      rw [eval_restrict_ladder, leftLim_restrict_ladder] at hΔ
      exact (not_le_of_gt hs.2.2) hΔ
  rw [he, ← Measure.map_apply (DLoc.measurable_restrict T) hF,
    map_restrict_stableLocalLaw ⟨hθ.1, hθ.2.le⟩ hT]
  exact stableProcessLaw_maxJump_le hθ (by exact_mod_cast hT) hu

/-- The event that some physical jump exceeds a fixed positive cutoff is measurable. -/
theorem measurableSet_exists_physicalJump_gt {u : ℝ} (hu : 0 < u) :
    MeasurableSet {f : DLoc | ∃ s : ℝ≥0, u < physicalJumpSize f s} := by
  apply measurableSet_exists_at_jump (P := fun p : DLoc × ℝ≥0 =>
    u < physicalJumpSize p.1 p.2) (measurableSet_lt measurable_const
      measurable_ladder_increments.1)
  intro f s hs
  exact (sub_pos.mp (hu.trans hs)).ne'

/-- Almost surely some physical jump exceeds a fixed positive cutoff. -/
theorem ae_exists_physicalJump_gt {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∃ s : ℝ≥0, u < physicalJumpSize f s := by
  let P : Measure DLoc := stableLocalLaw θ
  let c : ℝ := levyConst θ * u ^ (-θ) / θ
  let B : Set DLoc := {f | ∀ s : ℝ≥0, physicalJumpSize f s ≤ u}
  have hc : 0 < c := div_pos (mul_pos (levyConst_pos hθ.1 hθ.2)
    (Real.rpow_pos_of_pos hu _)) (by linarith [hθ.1])
  have hbound (n : ℕ) : P B ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * c))) := by
    have hsub : B ⊆ {f | physicalJumpMeasure f (Ioc 0 (n : ℝ≥0) ×ˢ Ioi u) = 0} := by
      intro f hf
      change physicalJumpMeasure f (Ioc 0 (n : ℝ≥0) ×ˢ Ioi u) = 0
      rw [physicalJumpMeasure_eq_encard f (measurable_box measurableSet_Ioi),
        ENat.toENNReal_eq_zero, encard_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact (not_lt_of_ge (hf s)) hs.2.2
    exact (measure_mono hsub).trans_eq (measure_noLargeJump hθ hu n)
  have hcTop : Tendsto (fun n : ℕ => (n : ℝ) * c) atTop atTop :=
    by simpa [mul_comm] using tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-((n : ℝ) * c)))) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp hcTop)
  have hnull : P B = 0 := ge_of_tendsto hlim (Eventually.of_forall hbound) |>.antisymm bot_le
  rw [ae_iff]
  change P {f | ¬ ∃ s : ℝ≥0, u < physicalJumpSize f s} = 0
  simpa only [B, not_exists, not_lt] using hnull

/-- A measurable almost-sure property of the stable law transports to a post-stopping path. -/
theorem ae_shiftAt {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) {τ : DLoc → ℝ≥0∞}
    (hτ : IsStoppingTime DLoc.filtration τ)
    (hfin : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), τ f < ⊤)
    {E : Set DLoc} (hE : MeasurableSet E)
    (hstable : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), f ∈ E) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), DLoc.shiftAt τ f ∈ E := by
  let P : Measure DLoc := stableLocalLaw θ
  have hmass : P {f | τ f < ⊤} = 1 := by
    rw [← measure_univ (μ := P)]
    apply measure_congr
    filter_upwards [hfin] with f hf
    simp [hf]
  have hrestrict : P.restrict {f | τ f < ⊤} = P := Measure.restrict_eq_self_of_ae_mem hfin
  have hmap := map_shiftAt_restrict_stableLocalLaw ⟨hθ.1, hθ.2.le⟩ hτ
  rw [hrestrict, hmass, one_smul] at hmap
  rw [← hmap] at hstable
  exact (ae_map_iff (DLoc.measurable_shiftAt hτ).aemeasurable hE).mp hstable

private lemma leftLim_eq_of_eqOn_Iic {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g)
    {a s : ℝ≥0} (hs : s ≤ a) (h : ∀ t ≤ a, f t = g t) :
    Function.leftLim f s = Function.leftLim g s := by
  by_cases hs0 : s = 0
  · subst s
    rw [leftLim_eq_of_isBot isBot_zero, leftLim_eq_of_isBot isBot_zero]
    exact h 0 bot_le
  let _ : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hs0⟩
  apply tendsto_nhds_unique (hf.tendsto_nhdsLT_leftLim s)
  apply (hg.tendsto_nhdsLT_leftLim s).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h t (ht.le.trans hs)).symm

private lemma physicalJump_restrict_stop (f : DLoc) (a : ℝ≥0) :
    (physicalJumpMeasure f).restrict (Iic a ×ˢ univ) = physicalJumpMeasure (stopLocAt a f) := by
  have heval {s : ℝ≥0} (hs : s ≤ a) : (stopLocAt a f).1 s = f.1 s := by
    simp [stopLocAt, stopLoc, min_eq_left hs]
  have hjump {s : ℝ≥0} (hs : s ≤ a) :
      physicalJumpSize (stopLocAt a f) s = physicalJumpSize f s := by
    unfold physicalJumpSize
    rw [heval hs, ← leftLim_eq_of_eqOn_Iic f.2 (stopLocAt a f).2 hs (fun t ht => (heval ht).symm)]
  have hle_of_stop {s : ℝ≥0} (hs : s ∈ physicalJumpSet (stopLocAt a f)) : s ≤ a := by
    by_contra! has
    have hc : ContinuousAt (stopLocAt a f).1 s := by
      have hc0 : ContinuousAt (fun _ : ℝ≥0 => f.1 a) s := continuousAt_const
      apply hc0.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds has] with u hu
      simp [stopLocAt, stopLoc, min_eq_right hu.le]
    have hlim : Function.leftLim (stopLocAt a f).1 s = (stopLocAt a f).1 s := by
      let _ : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨a, has⟩
      apply leftLim_eq_of_tendsto
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpos := (mem_physicalJumpSet _ _).mp hs
    unfold physicalJumpSize at hpos
    rw [hlim, sub_self] at hpos
    exact (lt_irrefl 0) hpos
  apply Measure.ext
  intro C hC
  rw [Measure.restrict_apply hC,
    physicalJumpMeasure_eq_encard f (hC.inter (measurableSet_Iic.prod MeasurableSet.univ)),
    physicalJumpMeasure_eq_encard _ hC]
  let e : {s : ℝ≥0 | s ∈ physicalJumpSet f ∧
      (s, physicalJumpSize f s) ∈ C ∩ Iic a ×ˢ (univ : Set ℝ)} ≃
    {s : ℝ≥0 | s ∈ physicalJumpSet (stopLocAt a f) ∧
      (s, physicalJumpSize (stopLocAt a f) s) ∈ C} :=
    { toFun := fun s => by
        rcases s with ⟨s, hsP, hsC, hsA, -⟩
        have hsP' := (mem_physicalJumpSet _ _).mpr ((hjump hsA).symm ▸
          (mem_physicalJumpSet _ _).mp hsP)
        exact ⟨s, hsP', (hjump hsA) ▸ hsC⟩
      invFun := fun s => by
        rcases s with ⟨s, hsP, hsC⟩
        have hsA := hle_of_stop hsP
        have hsP' := (mem_physicalJumpSet _ _).mpr ((hjump hsA) ▸
          (mem_physicalJumpSet _ _).mp hsP)
        exact ⟨s, hsP', (hjump hsA).symm ▸ hsC, hsA, Set.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact congrArg (fun n : ENat => (n : ℝ≥0∞)) (Set.encard_congr e)

/-- Translation of the positive-time physical-jump tail. -/
private theorem physicalJump_tail_shift (f : DLoc) (a : ℝ≥0) :
    (physicalJumpMeasure f).restrict (Ioi a ×ˢ univ) =
      (physicalJumpMeasure (DLoc.shift a f)).map (fun p => (a + p.1, p.2)) := by
  apply Measure.ext
  intro C hC
  have hCm : MeasurableSet ((fun p : ℝ≥0 × ℝ => (a + p.1, p.2)) ⁻¹' C) :=
    (by fun_prop : Measurable (fun p : ℝ≥0 × ℝ => (a + p.1, p.2))) hC
  rw [Measure.restrict_apply hC, Measure.map_apply (by fun_prop) hC,
    physicalJumpMeasure_eq_encard f (hC.inter (measurableSet_Ioi.prod MeasurableSet.univ)),
    physicalJumpMeasure_eq_encard _ hCm]
  let S : Set ℝ≥0 := {s | s ∈ physicalJumpSet f ∧
    (s, physicalJumpSize f s) ∈ C ∩ Ioi a ×ˢ (univ : Set ℝ)}
  let R : Set ℝ≥0 := {r | r ∈ physicalJumpSet (DLoc.shift a f) ∧
    (r, physicalJumpSize (DLoc.shift a f) r) ∈ (fun p => (a + p.1, p.2)) ⁻¹' C}
  change (S.encard : ℝ≥0∞) = R.encard
  have himage : (a + ·) '' R = S := by
    ext s
    constructor
    · rintro ⟨r, ⟨hr, hrC⟩, rfl⟩
      have hr₀ : 0 < r := pos_iff_ne_zero.mpr fun h =>
        zero_notMem_physicalJumpSet (DLoc.shift a f) (h ▸ hr)
      have hj := physicalJumpSize_shift f a hr₀
      have hp := (mem_physicalJumpSet _ _).mp hr
      exact ⟨(mem_physicalJumpSet _ _).mpr (hj ▸ hp),
        ⟨hj ▸ hrC, ⟨lt_add_of_pos_right a hr₀, Set.mem_univ _⟩⟩⟩
    · rintro ⟨hs, hsC, ⟨hsa, -⟩⟩
      have hr₀ : 0 < s - a := tsub_pos_of_lt hsa
      have ht : a + (s - a) = s := add_tsub_cancel_of_le hsa.le
      have hj := physicalJumpSize_shift f a hr₀
      rw [ht] at hj
      have hp := (mem_physicalJumpSet _ _).mp hs
      refine ⟨s - a, ⟨(mem_physicalJumpSet _ _).mpr (hj.symm ▸ hp), ?_⟩, ht⟩
      change ((a + (s - a)), physicalJumpSize (DLoc.shift a f) (s - a)) ∈ C
      simpa only [hj, ht] using hsC
  rw [← himage, (add_right_injective a).encard_image]

private noncomputable def futureLargeWindow (a b : ℝ≥0) (f : DLoc) :
    Measure (ℝ≥0 × ℝ) := (windowRestrict 0 (b - a) (physicalJumpMeasure f)).map
      (fun p => (a + p.1, p.2))

private lemma measurable_futureLargeWindow (a b : ℝ≥0) : Measurable (futureLargeWindow a b) :=
  (Measure.measurable_map _ (by fun_prop)).comp
    (measurable_windowRestrict measurable_physicalJumpMeasure _ _)

private lemma windowRestrict_tail {μ ν : Measure (ℝ≥0 × ℝ)} {a b : ℝ≥0} (hab : a ≤ b)
    (h : μ.restrict (Ioi a ×ˢ univ) = ν.map (fun p => (a + p.1, p.2))) :
    windowRestrict a b μ = (windowRestrict 0 (b - a) ν).map (fun p => (a + p.1, p.2)) := by
  have hsub : Ioc a b ×ˢ (univ : Set ℝ) ⊆ Ioi a ×ˢ univ :=
    prod_mono (fun _ hx => hx.1) subset_rfl
  have hm : Measurable (fun p : ℝ≥0 × ℝ => (a + p.1, p.2)) := by fun_prop
  unfold windowRestrict
  rw [← Measure.restrict_restrict_of_subset hsub, h,
    Measure.restrict_map hm (measurableSet_Ioc.prod MeasurableSet.univ)]
  congr 2
  ext p
  simp only [mem_preimage, mem_prod, mem_Ioc, mem_univ, and_true,
    le_tsub_iff_left hab, lt_add_iff_pos_right]

private lemma windowRestrict_past {μ ν : Measure (ℝ≥0 × ℝ)} {a b z : ℝ≥0} (hb : b ≤ z)
    (h : μ.restrict (Iic z ×ˢ univ) = ν) : windowRestrict a b μ = windowRestrict a b ν := by
  have hsub : Ioc a b ×ˢ (univ : Set ℝ) ⊆ Iic z ×ˢ univ :=
    prod_mono (fun _ hx => hx.2.trans hb) subset_rfl
  unfold windowRestrict
  rw [← h, Measure.restrict_restrict_of_subset hsub]

/-- Stationarity and independence of the physical-jump windows. -/
private theorem physicalJump_windows {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    (∀ a h : ℝ≥0,
      (stableLocalLaw θ : Measure DLoc).map
          (fun f => windowShift a (a + h) (physicalJumpMeasure f)) =
      (stableLocalLaw θ : Measure DLoc).map (fun f => windowShift 0 h (physicalJumpMeasure f))) ∧
    ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
      iIndepFun (fun i : Fin n => fun f => windowRestrict (t i.castSucc) (t i.succ)
        (physicalJumpMeasure f)) (stableLocalLaw θ : Measure DLoc) := by
  classical
  let P : Measure DLoc := stableLocalLaw θ
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  constructor
  · intro a h
    have hm : Measurable (fun f => windowShift 0 h (physicalJumpMeasure f)) :=
      measurable_windowShift measurable_physicalJumpMeasure _ _
    have he : (fun f => windowShift a (a + h) (physicalJumpMeasure f)) =
        (fun f => windowShift 0 h (physicalJumpMeasure (DLoc.shift a f))) := by
      funext f
      have hw := windowRestrict_tail (b := a + h) (le_add_of_nonneg_right bot_le)
        (physicalJump_tail_shift f a)
      simp only [add_tsub_cancel_left] at hw
      unfold windowShift
      rw [hw, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext p
      simp
    rw [he]
    change P.map ((fun f => windowShift 0 h (physicalJumpMeasure f)) ∘ DLoc.shift a) = _
    rw [← Measure.map_map hm (DLoc.measurable_shift_fixed a), map_shift_stableLocalLaw hθ']
  · intro n t ht
    let W (k : Fin n) (f : DLoc) := windowRestrict (t k.castSucc) (t k.succ) (physicalJumpMeasure f)
    change iIndepFun W P
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S sets hm
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert k S hlt ih =>
      let a := t k.castSucc
      let b := t k.succ
      let τ : DLoc → ℝ≥0∞ := fun _ => (a : ℝ≥0∞)
      let A : Set DLoc := ⋂ j ∈ S,
        (fun f => windowRestrict (t j.castSucc) (t j.succ)
          (physicalJumpMeasure (stopLocAt (τ f) f))) ⁻¹' sets j
      let B := futureLargeWindow a b ⁻¹' sets k
      have hτ : IsStoppingTime DLoc.filtration τ := isStoppingTime_const _ _
      have hA : MeasurableSet[hτ.measurableSpace] A := by
        apply MeasurableSet.biInter S.countable_toSet
        intro j hj
        exact ((measurable_windowRestrict measurable_physicalJumpMeasure _ _).comp
          (measurable_stopLocAt_stopped hτ)) (hm j (Finset.mem_insert_of_mem hj))
      have hB : MeasurableSet B :=
        measurable_futureLargeWindow a b (hm k (Finset.mem_insert_self _ _))
      have heA : (⋂ j ∈ S, W j ⁻¹' sets j) =ᵐ[P] A := by
        filter_upwards [] with f
        apply propext
        simp only [A, mem_iInter, mem_preimage]
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        have hjk : j.succ ≤ k.castSucc := by exact_mod_cast hlt j hj
        rw [show W j f = _ from windowRestrict_past (ht hjk) (physicalJump_restrict_stop f a)]
        rfl
      have heB : W k ⁻¹' sets k =ᵐ[P] DLoc.shiftAt τ ⁻¹' B := by
        filter_upwards [] with f
        simp only [B, mem_preimage]
        rw [show W k f = _ from windowRestrict_tail (ht (Fin.castSucc_le_succ k))
          (physicalJump_tail_shift f a)]
        rfl
      have hAτ : A ⊆ {f | τ f < ⊤} := fun _ _ => ENNReal.coe_lt_top
      have hfact := measure_inter_preimage_shiftAt hθ' hτ hA hAτ hB
      change P (A ∩ DLoc.shiftAt τ ⁻¹' B) = P A * P B at hfact
      have hshiftB : P (DLoc.shiftAt τ ⁻¹' B) = P B := by
        rw [← Measure.map_apply (DLoc.measurable_shiftAt hτ) hB]
        change (P.map (DLoc.shift a)) B = P B
        rw [map_shift_stableLocalLaw hθ']
      have he : (W k ⁻¹' sets k ∩ ⋂ j ∈ S, W j ⁻¹' sets j) =ᵐ[P]
          A ∩ (DLoc.shiftAt τ ⁻¹' B) := by
        filter_upwards [heA, heB] with f h₁ h₂
        simp only [mem_inter_iff, h₁, h₂, and_comm]
      have hk : k ∉ S := fun hj => (lt_irrefl k) (hlt k hj)
      rw [Finset.prod_insert hk, Finset.set_biInter_insert, measure_congr he, hfact,
        ← measure_congr heA, measure_congr heB,
        ih (fun j hj => hm j (Finset.mem_insert_of_mem hj)), mul_comm, hshiftB]

/-- The physical positive-jump process is time simple and Lévy. -/
theorem isTimeSimpleLevy_physical_aux {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    IsTimeSimpleLevy (stableLocalLaw θ : Measure DLoc) physicalJumpMeasure := by
  refine ⟨measurable_physicalJumpMeasure, ?_, ?_, ?_, (physicalJump_windows hθ).1,
    (physicalJump_windows hθ).2⟩
  · exact ae_of_all _ physicalJumpMeasure_zero_prod
  · filter_upwards [] with f
    let _ := (countable_physicalJumpSet f).to_subtype
    let atom : physicalJumpSet f → ℝ≥0 × ℝ := fun s => (s, physicalJumpSize f s)
    let e : physicalJumpSet f ≃ Set.range atom := Equiv.ofInjective atom fun s t h =>
      Subtype.ext (congrArg Prod.fst h)
    refine ⟨Set.range atom, countable_range atom, ?_⟩
    exact Measure.sum_comp_equiv e (fun p : Set.range atom => Measure.dirac (p : ℝ≥0 × ℝ))
  · filter_upwards [] with f
    intro s
    rw [physicalJumpMeasure_eq_encard f ((measurableSet_singleton s).prod MeasurableSet.univ)]
    have hcard : {r | r ∈ physicalJumpSet f ∧
        (r, physicalJumpSize f r) ∈ ({s} ×ˢ univ : Set (ℝ≥0 × ℝ))}.encard ≤ 1 := by
      apply Set.encard_le_one_iff_subsingleton.mpr
      intro a ha b hb
      exact ha.2.1.trans hb.2.1.symm
    simpa using ENat.toENNReal_mono hcard

end BGW.StableTrees.LargeJumpAmplitude
