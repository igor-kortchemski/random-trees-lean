/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LargeJumpAmplitudeProbAux
public import BGW.StableTrees.LargeJumpAmplitudeAux
import BGW.StableTrees.ExcursionMarkovKernel

/-! Restart and stopping identities for successive large-jump amplitudes. -/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory Function
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.Probability BGW.Probability.Stable

namespace BGW.StableTrees.LargeJumpAmplitude

/-- The next signed jump, used by the restart implementation. -/
noncomputable abbrev restartNextTime (f : DLoc) (u : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ s ∈ {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s}, (s : ℝ≥0∞)

/-- Ordered signed-jump times, used by the restart implementation. -/
noncomputable abbrev restartTime (f : DLoc) (u : ℝ) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => restartNextTime f u (restartTime f u n)

/-- The restart implementation of an inter-large-jump amplitude. -/
noncomputable abbrev restartAmplitude (f : DLoc) (u : ℝ) (n : ℕ) : ℝ :=
  Metric.diam (f.1 '' Set.Ico (restartTime f u n).toNNReal
    (restartTime f u (n + 1)).toNNReal)

private lemma restartNextTime_le_of_mem {f : DLoc} {u : ℝ} {q : ℝ≥0∞} {s : ℝ≥0}
    (hs : q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s) :
    restartNextTime f u q ≤ (s : ℝ≥0∞) :=
  iInf_le_of_le s (iInf_le_of_le hs le_rfl)

private lemma restartNextTime_eq_min {u : ℝ} (hu : 0 < u) (f : DLoc) {q : ℝ≥0∞}
    (hne : {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s}.Nonempty) :
    ∃ r : ℝ≥0, restartNextTime f u q = r ∧
      q < (r : ℝ≥0∞) ∧ u < physicalJumpSize f r ∧
      ∀ s : ℝ≥0, q < (s : ℝ≥0∞) → u < physicalJumpSize f s → r ≤ s := by
  classical
  obtain ⟨t₀, ht₀⟩ := hne
  let A := {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s} ∩ Set.Iic t₀
  have hAfin : A.Finite := (finite_setOf_jump_gt_cadlag f.2 hu t₀).subset (by
    intro s hs
    exact ⟨hs.2, lt_of_lt_of_le hs.1.2 (le_abs_self _)⟩)
  obtain ⟨r, hrA, hrmin⟩ := Set.exists_min_image A id hAfin ⟨t₀, ht₀, le_rfl⟩
  have hr_lower (s : ℝ≥0) (hs : q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s) : r ≤ s := by
    by_cases hst : s ≤ t₀
    · exact hrmin s ⟨hs, hst⟩
    · exact hrA.2.trans (not_le.mp hst).le
  refine ⟨r, ?_, hrA.1.1, hrA.1.2, fun s hqs hs => hr_lower s ⟨hqs, hs⟩⟩
  apply le_antisymm
  · exact restartNextTime_le_of_mem hrA.1
  · apply le_iInf
    intro s
    apply le_iInf
    intro hs
    exact_mod_cast hr_lower s hs

/-- A finite restarted boundary occurs strictly after its starting time. -/
lemma restartNextTime_attained {u : ℝ} (hu : 0 < u) (f : DLoc) (q : ℝ≥0∞)
    (hnext : restartNextTime f u q ≠ ⊤) :
    q < restartNextTime f u q ∧
      u < physicalJumpSize f (restartNextTime f u q).toNNReal := by
  have hq : q ≠ ⊤ := by
    rintro rfl
    apply hnext
    simp [restartNextTime]
  have hne : {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hnext
    simp only [restartNextTime]
    rw [h]
    simp
  obtain ⟨r, hr, hqr, hjr, -⟩ := restartNextTime_eq_min hu f hne
  rw [hr]
  simpa using And.intro hqr hjr

private lemma restartTime_succ (f : DLoc) (u : ℝ) (n : ℕ) :
    restartTime f u (n + 1) = restartNextTime f u (restartTime f u n) := rfl

private lemma monotone_restartTime (f : DLoc) (u : ℝ) : Monotone (restartTime f u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [restartTime_succ, restartNextTime]
  apply le_iInf
  intro s
  apply le_iInf
  intro hs
  exact hs.1.le

private lemma leftLim_eq_of_eqOn_Iic' {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g)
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

private lemma physicalJumpSize_stop_of_le (f : DLoc) {a s : ℝ≥0} (hs : s ≤ a) :
    physicalJumpSize (stopLocAt (a : ℝ≥0∞) f) s = physicalJumpSize f s := by
  have heval {t : ℝ≥0} (ht : t ≤ a) : (stopLocAt (a : ℝ≥0∞) f).1 t = f.1 t := by
    simp [stopLocAt, stopLoc, min_eq_left ht]
  unfold physicalJumpSize
  rw [heval hs, ← leftLim_eq_of_eqOn_Iic' f.2 (stopLocAt (a : ℝ≥0∞) f).2 hs
    (fun t ht => (heval ht).symm)]

private lemma physicalJumpSize_stop_eq_zero_of_gt (f : DLoc) {a s : ℝ≥0} (ha : a < s) :
    physicalJumpSize (stopLocAt (a : ℝ≥0∞) f) s = 0 := by
  have hc : ContinuousAt (stopLocAt (a : ℝ≥0∞) f).1 s := by
    have hc0 : ContinuousAt (fun _ : ℝ≥0 => f.1 a) s := continuousAt_const
    apply hc0.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ha] with t ht
    simp [stopLocAt, stopLoc, min_eq_right ht.le]
  have hlim : Function.leftLim (stopLocAt (a : ℝ≥0∞) f).1 s =
      (stopLocAt (a : ℝ≥0∞) f).1 s := by
    let _ : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨a, ha⟩
    exact leftLim_eq_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
  unfold physicalJumpSize
  rw [hlim, sub_self]

private lemma restartNextTime_stop {u : ℝ} (hu : 0 < u) (f : DLoc) (q : ℝ≥0∞) (a : ℝ≥0)
    (hnext : restartNextTime f u q ≠ ⊤) (hnexta : restartNextTime f u q ≤ (a : ℝ≥0∞)) :
    restartNextTime (stopLocAt (a : ℝ≥0∞) f) u q = restartNextTime f u q := by
  have hne : {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s}.Nonempty := by
    refine ⟨(restartNextTime f u q).toNNReal, ?_⟩
    change q < ((restartNextTime f u q).toNNReal : ℝ≥0∞) ∧
      u < physicalJumpSize f (restartNextTime f u q).toNNReal
    rw [ENNReal.coe_toNNReal hnext]
    exact restartNextTime_attained hu f q hnext
  obtain ⟨r, hr, hqr, hjr, hmin⟩ := restartNextTime_eq_min hu f hne
  have hra : r ≤ a := by
    rw [hr] at hnexta
    exact_mod_cast hnexta
  have hneStop : {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧
      u < physicalJumpSize (stopLocAt (a : ℝ≥0∞) f) s}.Nonempty := by
    refine ⟨r, hqr, ?_⟩
    rwa [physicalJumpSize_stop_of_le f hra]
  obtain ⟨r₀, hr₀, hqr₀, hjr₀, hmin₀⟩ := restartNextTime_eq_min hu _ hneStop
  have hr₀r : r₀ ≤ r := hmin₀ r hqr (by rwa [physicalJumpSize_stop_of_le f hra])
  have hsa : r₀ ≤ a := by
    by_contra! hsa
    rw [physicalJumpSize_stop_eq_zero_of_gt f hsa] at hjr₀
    exact (not_lt_of_ge hu.le) hjr₀
  have hrr₀ : r ≤ r₀ := hmin r₀ hqr₀ (by rwa [physicalJumpSize_stop_of_le f hsa] at hjr₀)
  rw [hr, hr₀, le_antisymm hr₀r hrr₀]

private lemma restartTime_stop {u : ℝ} (hu : 0 < u) (f : DLoc) {k : ℕ} (a : ℝ≥0)
    (ha : restartTime f u k = (a : ℝ≥0∞)) (m : ℕ) (hm : m ≤ k) :
    restartTime (stopLocAt (a : ℝ≥0∞) f) u m = restartTime f u m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmk : m ≤ k := Nat.le_trans (Nat.le_succ m) hm
    have hnextk : restartTime f u (m + 1) ≤ restartTime f u k :=
      monotone_restartTime f u hm
    have hnext : restartNextTime f u (restartTime f u m) ≠ ⊤ := by
      rw [restartTime_succ, ha] at hnextk
      exact ne_of_lt (hnextk.trans_lt ENNReal.coe_lt_top)
    rw [restartTime_succ, ih hmk, restartTime_succ]
    apply restartNextTime_stop hu f _ a hnext
    rw [restartTime_succ, ha] at hnextk
    exact hnextk

/-- Shifting inside a block translates its next finite boundary. -/
lemma restartNextTime_shift {u : ℝ} (hu : 0 < u) (f : DLoc) (a : ℝ≥0)
    (hnext : restartNextTime f u (a : ℝ≥0∞) ≠ ⊤) :
    restartNextTime (DLoc.shift a f) u 0 =
      (((restartNextTime f u (a : ℝ≥0∞)).toNNReal - a : ℝ≥0) : ℝ≥0∞) := by
  have hne : {s : ℝ≥0 | (a : ℝ≥0∞) < (s : ℝ≥0∞) ∧
      u < physicalJumpSize f s}.Nonempty := by
    refine ⟨(restartNextTime f u (a : ℝ≥0∞)).toNNReal, ?_⟩
    change (a : ℝ≥0∞) < ((restartNextTime f u (a : ℝ≥0∞)).toNNReal : ℝ≥0∞) ∧
      u < physicalJumpSize f (restartNextTime f u (a : ℝ≥0∞)).toNNReal
    rw [ENNReal.coe_toNNReal hnext]
    exact restartNextTime_attained hu f _ hnext
  obtain ⟨r, hr, har, hjr, hmin⟩ := restartNextTime_eq_min hu f hne
  have har' : a < r := by exact_mod_cast har
  have hrpos : 0 < r - a := tsub_pos_of_lt har'
  have hcand : u < physicalJumpSize (DLoc.shift a f) (r - a) := by
    rw [physicalJumpSize_shift f a hrpos, add_tsub_cancel_of_le har'.le]
    exact hjr
  have hneShift : {s : ℝ≥0 | (0 : ℝ≥0∞) < (s : ℝ≥0∞) ∧
      u < physicalJumpSize (DLoc.shift a f) s}.Nonempty := by
    exact ⟨r - a, by exact_mod_cast hrpos, hcand⟩
  obtain ⟨r₀, hr₀, h0r₀, hjr₀, hmin₀⟩ := restartNextTime_eq_min hu _ hneShift
  have h0r₀' : 0 < r₀ := by exact_mod_cast h0r₀
  have hr₀le : r₀ ≤ r - a := hmin₀ (r - a) (by exact_mod_cast hrpos) hcand
  have hcand₀ : u < physicalJumpSize f (a + r₀) := by
    rw [← physicalJumpSize_shift f a h0r₀']
    exact hjr₀
  have har₀ : r ≤ a + r₀ := hmin (a + r₀)
    (by
      rw [ENNReal.coe_add]
      exact ENNReal.lt_add_right (by simp) (ENNReal.coe_pos.mpr h0r₀').ne')
    hcand₀
  have hle : r - a ≤ r₀ := tsub_le_iff_right.mpr (by simpa [add_comm] using har₀)
  rw [hr, hr₀]
  congr 1
  exact le_antisymm hr₀le hle

private lemma restartTime_shift_one {u : ℝ} (hu : 0 < u) (f : DLoc) (n : ℕ)
    (hfin : restartTime f u n ≠ ⊤) (hnext : restartTime f u (n + 1) ≠ ⊤) :
    restartTime (DLoc.shiftAt (fun g => restartTime g u n) f) u 1 =
      (((restartTime f u (n + 1)).toNNReal - (restartTime f u n).toNNReal : ℝ≥0) :
        ℝ≥0∞) := by
  let a := (restartTime f u n).toNNReal
  have ha : restartTime f u n = (a : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  have hn : restartNextTime f u (a : ℝ≥0∞) ≠ ⊤ := by
    rw [← ha, ← restartTime_succ]
    exact hnext
  change restartNextTime (DLoc.shift a f) u 0 =
    (((restartTime f u (n + 1)).toNNReal - a : ℝ≥0) : ℝ≥0∞)
  rw [restartNextTime_shift hu f a hn, ← ha, ← restartTime_succ]

private lemma diam_shift_zero (f : DLoc) (a b : ℝ≥0) :
    Metric.diam ((DLoc.shift a f).1 '' Set.Ico 0 b) =
      Metric.diam (f.1 '' Set.Ico a (a + b)) := by
  have hset : (DLoc.shift a f).1 '' Set.Ico 0 b =
      (fun y : ℝ => y - f.1 a) '' (f.1 '' Set.Ico a (a + b)) := by
    ext y
    constructor
    · rintro ⟨r, ⟨hr0, hrb⟩, rfl⟩
      refine ⟨f.1 (a + r), ⟨a + r, ⟨le_add_of_nonneg_right bot_le, ?_⟩, rfl⟩, ?_⟩
      · simpa [add_comm] using add_lt_add_left hrb a
      · rfl
    · rintro ⟨z, ⟨s, ⟨has, hsb⟩, rfl⟩, rfl⟩
      refine ⟨s - a, ⟨bot_le, ?_⟩, ?_⟩
      · exact (tsub_lt_iff_right has).mpr (by simpa [add_comm] using hsb)
      · change f.1 (a + (s - a)) - f.1 a = f.1 s - f.1 a
        rw [add_tsub_cancel_of_le has]
  rw [hset]
  have his : Isometry (fun y : ℝ => y - f.1 a) := by
    intro x y
    simp
  exact his.diam_image _

private lemma restartAmplitude_shift {u : ℝ} (hu : 0 < u) (f : DLoc) (n : ℕ)
    (hfin : restartTime f u n ≠ ⊤) (hnext : restartTime f u (n + 1) ≠ ⊤) :
    restartAmplitude f u n =
      restartAmplitude (DLoc.shiftAt (fun g => restartTime g u n) f) u 0 := by
  let a := (restartTime f u n).toNNReal
  let b := (restartTime f u (n + 1)).toNNReal
  have ha : restartTime f u n = (a : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  have hb : restartTime f u (n + 1) = (b : ℝ≥0∞) := (ENNReal.coe_toNNReal hnext).symm
  have hab : a ≤ b := by
    have h := monotone_restartTime f u (Nat.le_succ n)
    rw [ha, hb] at h
    exact_mod_cast h
  have hshift := restartTime_shift_one hu f n hfin hnext
  unfold restartAmplitude
  simp only [Nat.zero_add]
  change Metric.diam (f.1 '' Set.Ico a b) =
    Metric.diam ((DLoc.shiftAt (fun g => restartTime g u n) f).1 '' Set.Ico 0
      (restartTime (DLoc.shiftAt (fun g => restartTime g u n) f) u 1).toNNReal)
  rw [hshift]
  simp only [ENNReal.toNNReal_coe]
  change Metric.diam (f.1 '' Set.Ico a b) = Metric.diam ((DLoc.shift a f).1 '' Set.Ico 0 (b - a))
  rw [diam_shift_zero, add_tsub_cancel_of_le hab]

private lemma restartAmplitude_stop {u : ℝ} (hu : 0 < u) (f : DLoc) {j k : ℕ}
    (hjk : j < k) (a : ℝ≥0) (ha : restartTime f u k = (a : ℝ≥0∞)) :
    restartAmplitude (stopLocAt (a : ℝ≥0∞) f) u j = restartAmplitude f u j := by
  rw [restartAmplitude, restartAmplitude, restartTime_stop hu f a ha j hjk.le,
    restartTime_stop hu f a ha (j + 1) hjk]
  apply congrArg Metric.diam
  apply Set.image_congr
  intro s hs
  have hright : restartTime f u (j + 1) ≤ (a : ℝ≥0∞) := by
    rw [← ha]
    exact monotone_restartTime f u hjk
  have hsa : s ≤ a := by
    have hsE : (s : ℝ≥0∞) ≤ (a : ℝ≥0∞) := calc
      (s : ℝ≥0∞) ≤ restartTime f u (j + 1) := by
        rw [← ENNReal.coe_toNNReal (ne_of_lt (hright.trans_lt ENNReal.coe_lt_top))]
        exact_mod_cast hs.2.le
      _ ≤ (a : ℝ≥0∞) := hright
    exact_mod_cast hsE
  simp [stopLocAt, stopLoc, min_eq_left hsa]

/-- The positive-cutoff restarted boundaries are stopping times. -/
lemma isStoppingTime_restartTime {u : ℝ} (hu : 0 < u) (n : ℕ) :
    IsStoppingTime DLoc.filtration (fun f => restartTime f u n) := by
  induction n with
  | zero => exact isStoppingTime_const DLoc.filtration 0
  | succ n ih =>
    exact isStoppingTime_signedNextJumpTime (τ := fun f => restartTime f u n) ih hu

/-- Each positive-cutoff restarted amplitude is measurable. -/
lemma measurable_restartAmplitude {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Measurable (fun f => restartAmplitude f u n) := by
  exact measurable_intervalDiam _ _
    (isStoppingTime_restartTime hu n).measurable'.ennreal_toNNReal
    (isStoppingTime_restartTime hu (n + 1)).measurable'.ennreal_toNNReal

/-- Every restarted boundary is finite almost surely. -/
lemma ae_restartTime_lt_top {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u)
    (n : ℕ) : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), restartTime f u n < ⊤ := by
  induction n with
  | zero => simp [restartTime]
  | succ n ih =>
    have hstable := ae_exists_physicalJump_gt hθ hu
    have hE := measurableSet_exists_physicalJump_gt hu
    have hshift := ae_shiftAt hθ (isStoppingTime_restartTime hu n) ih hE hstable
    filter_upwards [ih, hshift] with f hfin ⟨s, hs⟩
    rw [restartTime_succ]
    have hle : restartNextTime f u (restartTime f u n) ≤
        (((restartTime f u n).toNNReal + s : ℝ≥0) : ℝ≥0∞) := by
      apply restartNextTime_le_of_mem
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal (ne_of_lt hfin)]
      have hs0 : 0 < s := by
        apply pos_iff_ne_zero.mpr
        rintro rfl
        exact zero_notMem_physicalJumpSet _
          ((mem_physicalJumpSet _ _).mpr (hu.trans hs))
      have hjump := physicalJumpSize_shift f (restartTime f u n).toNNReal hs0
      change u < physicalJumpSize (DLoc.shiftAt (fun g => restartTime g u n) f) s at hs
      rw [DLoc.shiftAt] at hs
      exact ⟨ENNReal.lt_add_right (ne_of_lt hfin) (ENNReal.coe_pos.mpr hs0).ne',
        hjump ▸ hs⟩
    exact hle.trans_lt ENNReal.coe_lt_top

private lemma map_restartAmplitude {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u)
    (n : ℕ) : (stableLocalLaw θ : Measure DLoc).map (fun f => restartAmplitude f u n) =
      (stableLocalLaw θ : Measure DLoc).map (fun f => restartAmplitude f u 0) := by
  let P : Measure DLoc := stableLocalLaw θ
  let τ : DLoc → ℝ≥0∞ := fun f => restartTime f u n
  let A : DLoc → ℝ := fun f => restartAmplitude f u 0
  let B : Set DLoc := {f | τ f < ⊤}
  have hτ : IsStoppingTime DLoc.filtration τ := isStoppingTime_restartTime hu n
  have hfin : ∀ᵐ f ∂P, τ f < ⊤ := ae_restartTime_lt_top hθ hu n
  have hnext : ∀ᵐ f ∂P, restartTime f u (n + 1) < ⊤ := ae_restartTime_lt_top hθ hu (n + 1)
  have he : (fun f => restartAmplitude f u n) =ᵐ[P]
      (fun f => A (DLoc.shiftAt τ f)) := by
    filter_upwards [hfin, hnext] with f hf hn
    exact restartAmplitude_shift hu f n (ne_of_lt hf) (ne_of_lt hn)
  apply Measure.ext
  intro C hC
  rw [Measure.map_apply (measurable_restartAmplitude hu n) hC,
    Measure.map_apply (measurable_restartAmplitude hu 0) hC]
  have heC : (fun f => restartAmplitude f u n) ⁻¹' C =ᵐ[P]
      DLoc.shiftAt τ ⁻¹' (A ⁻¹' C) := he.preimage C
  rw [measure_congr heC]
  have hfact := measure_inter_preimage_shiftAt (θ := θ) ⟨hθ.1, hθ.2.le⟩ hτ
    (DLoc.measurableSet_lt_top_stopped hτ) (A := B) Subset.rfl
    (measurable_restartAmplitude hu 0 hC)
  have hPB : P B = 1 := by
    have huniv : B =ᵐ[P] (Set.univ : Set DLoc) := by
      filter_upwards [hfin] with f hf
      simp [B, hf]
    rw [measure_congr huniv, measure_univ]
  calc
    P (DLoc.shiftAt τ ⁻¹' (A ⁻¹' C)) = P (B ∩ DLoc.shiftAt τ ⁻¹' (A ⁻¹' C)) := by
      apply measure_congr
      filter_upwards [hfin] with f hf
      simp [B, hf]
    _ = P B * P (A ⁻¹' C) := hfact
    _ = P (A ⁻¹' C) := by rw [hPB, one_mul]

private lemma iIndepFun_restartAmplitude {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) :
    iIndepFun (fun (n : ℕ) (f : DLoc) => restartAmplitude f u n)
      (stableLocalLaw θ : Measure DLoc) := by
  classical
  let P : Measure DLoc := stableLocalLaw θ
  let W (n : ℕ) (f : DLoc) := restartAmplitude f u n
  have hfin : ∀ᵐ f ∂P, ∀ n : ℕ, restartTime f u n < ⊤ :=
    ae_all_iff.mpr (ae_restartTime_lt_top hθ hu)
  change iIndepFun W P
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S sets hm
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert k S hlt ih =>
    let τ : DLoc → WithTop ℝ≥0 := fun f => restartTime f u k
    let A₀ : Set DLoc := ⋂ j ∈ S,
      (fun f => restartAmplitude (stopLocAt (τ f) f) u j) ⁻¹' sets j
    let A : Set DLoc := A₀ ∩ {f | τ f < ⊤}
    let B : Set DLoc := (fun f => restartAmplitude f u 0) ⁻¹' sets k
    have hτ : IsStoppingTime DLoc.filtration τ := isStoppingTime_restartTime hu k
    have hA : MeasurableSet[hτ.measurableSpace] A := by
      apply MeasurableSet.inter _ (DLoc.measurableSet_lt_top_stopped hτ)
      apply MeasurableSet.biInter S.countable_toSet
      intro j hj
      exact ((measurable_restartAmplitude hu j).comp
        (measurable_stopLocAt_stopped hτ)) (hm j (Finset.mem_insert_of_mem hj))
    have hB : MeasurableSet B := measurable_restartAmplitude hu 0
      (hm k (Finset.mem_insert_self _ _))
    have heA : (⋂ j ∈ S, W j ⁻¹' sets j) =ᵐ[P] A := by
      filter_upwards [hfin] with f hf
      apply propext
      simp only [A, A₀, mem_iInter, mem_preimage, mem_inter_iff]
      have hstop : stopLocAt (τ f) f =
          stopLocAt (((restartTime f u k).toNNReal : ℝ≥0) : ℝ≥0∞) f := by
        congr 1
        exact (ENNReal.coe_toNNReal (ne_of_lt (hf k))).symm
      constructor
      · intro h
        refine ⟨fun j hj => ?_, hf k⟩
        have heq := restartAmplitude_stop hu f (hlt j hj) (restartTime f u k).toNNReal
          (ENNReal.coe_toNNReal (ne_of_lt (hf k))).symm
        change restartAmplitude (stopLocAt (τ f) f) u j ∈ sets j
        rw [hstop, heq]
        exact h j hj
      · rintro ⟨h, -⟩
        intro j hj
        have heq := restartAmplitude_stop hu f (hlt j hj) (restartTime f u k).toNNReal
          (ENNReal.coe_toNNReal (ne_of_lt (hf k))).symm
        change restartAmplitude f u j ∈ sets j
        rw [← heq]
        rw [← hstop]
        exact h j hj
    have heB : W k ⁻¹' sets k =ᵐ[P] DLoc.shiftAt τ ⁻¹' B := by
      filter_upwards [hfin] with f hf
      simp only [B, W, mem_preimage]
      rw [restartAmplitude_shift hu f k (ne_of_lt (hf k)) (ne_of_lt (hf (k + 1)))]
    have hfact := measure_inter_preimage_shiftAt (θ := θ) ⟨hθ.1, hθ.2.le⟩ hτ hA
      inter_subset_right hB
    have hmaps := congrArg (fun μ : Measure ℝ => μ (sets k))
      (map_restartAmplitude hθ hu k)
    rw [Measure.map_apply (measurable_restartAmplitude hu k)
      (hm k (Finset.mem_insert_self _ _)),
      Measure.map_apply (measurable_restartAmplitude hu 0)
        (hm k (Finset.mem_insert_self _ _))] at hmaps
    have he : (W k ⁻¹' sets k ∩ ⋂ j ∈ S, W j ⁻¹' sets j) =ᵐ[P]
        A ∩ (DLoc.shiftAt τ ⁻¹' B) := by
      filter_upwards [heA, heB] with f h₁ h₂
      simp only [mem_inter_iff, h₁, h₂, and_comm]
    have hk : k ∉ S := fun hj => (lt_irrefl k) (hlt k hj)
    rw [Finset.set_biInter_insert]
    calc
      P (W k ⁻¹' sets k ∩ ⋂ j ∈ S, W j ⁻¹' sets j) =
          P (A ∩ DLoc.shiftAt τ ⁻¹' B) := measure_congr he
      _ = P A * P B := hfact
      _ = P (⋂ j ∈ S, W j ⁻¹' sets j) * P (W k ⁻¹' sets k) := by
        rw [measure_congr heA]
        congr 1
        change P (W 0 ⁻¹' sets k) = P (W k ⁻¹' sets k)
        exact hmaps.symm
      _ = P (W k ⁻¹' sets k) * ∏ j ∈ S, P (W j ⁻¹' sets j) := by
        rw [ih (fun j hj => hm j (Finset.mem_insert_of_mem hj)), mul_comm]
      _ = _ := by rw [Finset.prod_insert hk]

/-- Strong-Markov restart gives independence and stationarity of all successive amplitudes. -/
theorem largeJumpAmplitude_iid_aux {A : DLoc → ℝ → ℕ → ℝ}
    (hA : A = restartAmplitude) {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) :
    iIndepFun (fun (n : ℕ) (f : DLoc) => A f u n)
        (stableLocalLaw θ : Measure DLoc) ∧
      ∀ n : ℕ, (stableLocalLaw θ : Measure DLoc).map (fun f => A f u n) =
        (stableLocalLaw θ : Measure DLoc).map (fun f => A f u 0) := by
  subst A
  exact ⟨iIndepFun_restartAmplitude hθ hu, map_restartAmplitude hθ hu⟩

end BGW.StableTrees.LargeJumpAmplitude
