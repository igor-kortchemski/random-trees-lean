/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxTransform
import Mathlib.Probability.Independence.Integration

/-! The finite-prefix density comparison at a strict lower crossing. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical Topology

namespace BGW.BranchingRandomWalk.LhutRestart

open BGW.LocallyFinite

local notation "P" => LhutWalk.PathLaw
local notation "R" => criticalPositiveWalkWeight

private def positionsPrefix (n : ℕ) (v : ℕ → ℝ) : Fin (n + 1) → ℝ := fun i => v i

private theorem nonnegativeSet_measurable (x : ℝ) (n : ℕ) :
    MeasurableSet {ξ : ℕ → ℝ | ∀ i ≤ n, 0 ≤ walkPositions x ξ i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_walkPositions x i)

private def density (x : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : ℝ≥0∞ :=
  if ∀ i ≤ n, 0 ≤ walkPositions x ξ i then
    ENNReal.ofReal (R (walkPositions x ξ n) / R x) else 0

private theorem measurable_density (x : ℝ) (n : ℕ) : Measurable (density x n) :=
  Measurable.ite (nonnegativeSet_measurable x n)
    (ENNReal.measurable_ofReal.comp <|
      (LhutOcc.measurable_positiveWalkWeight.comp (measurable_walkPositions x n)).div_const _)
    measurable_const

private theorem weight_mono {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) : R y ≤ R z := by
  rw [LhutOcc.positiveWalkWeight_eq hy, LhutOcc.positiveWalkWeight_eq (hy.trans hyz)]
  have h := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
  gcongr

private theorem positive_measure_prefix {x L : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (A : Set (Fin (n + 1) → ℝ)) (hA : MeasurableSet A)
    (hbound : ∀ V ∈ A, V (Fin.last n) ≤ L) :
    criticalPositiveMarkedFieldLaw x {m | positionsPrefix n (criticalMarkedPosition x m) ∈ A} =
      ∫⁻ ξ in (fun ξ => positionsPrefix n (walkPositions x ξ)) ⁻¹' A,
        density x n ξ ∂P := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ := criticalPositiveMarkedFieldLaw_probability hx
  let g : (Fin (n + 1) → ℝ) → ℝ := A.indicator fun _ => 1
  have hg : Measurable g := measurable_const.indicator hA
  let v := fun ξ : ℕ → ℝ => positionsPrefix n (walkPositions x ξ)
  have hv : Measurable v := Measurable.of_eval fun i => measurable_walkPositions x i
  let d : (ℕ → ℝ) → ℝ := fun ξ =>
    if ∀ i ≤ n, 0 ≤ walkPositions x ξ i then R (walkPositions x ξ n) / R x else 0
  have hd : Measurable d := Measurable.ite (nonnegativeSet_measurable x n)
    ((LhutOcc.measurable_positiveWalkWeight.comp (measurable_walkPositions x n)).div_const _)
    measurable_const
  have hnon (ξ) : 0 ≤ d ξ := by
    unfold d
    split_ifs
    · exact div_nonneg (LhutOcc.positiveWalkWeight_nonneg _) (LhutOcc.positiveWalkWeight_nonneg _)
    · exact le_rfl
  have hI : IntegrableOn d (v ⁻¹' A) P := by
    apply Integrable.of_bound hd.aestronglyMeasurable (R L / R x)
    filter_upwards [ae_restrict_mem (hA.preimage hv)] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (hnon ξ)]
    change (if ∀ i ≤ n, 0 ≤ walkPositions x ξ i then
      R (walkPositions x ξ n) / R x else 0) ≤ R L / R x
    split_ifs with hs
    · exact div_le_div_of_nonneg_right (weight_mono (hs n le_rfl) (hbound _ hξ))
        (LhutOcc.positiveWalkWeight_nonneg _)
    · exact div_nonneg (LhutOcc.positiveWalkWeight_nonneg _) (LhutOcc.positiveWalkWeight_nonneg _)
  have hgB : ∀ V, |g V| ≤ 1 := by
    intro V
    by_cases hV : V ∈ A <;> simp [g, hV]
  have h := (criticalPositiveMarkedFieldLaw_walkTransform hx).2 n g hg ⟨1, hgB⟩
  change (∫ ξ, (g ∘ v) ξ ∂(criticalPositiveMarkedFieldLaw x).map
    (criticalMarkedIncrements x)) = _ at h
  rw [integral_map (LhutTransform.measurable_markedIncrements x).aemeasurable
    (hg.comp hv).aestronglyMeasurable] at h
  have hm : Measurable
      (fun m : CriticalMarkedField => positionsPrefix n (criticalMarkedPosition x m)) :=
    Measurable.of_eval fun i => LhutTransform.measurable_markedPosition x i
  have hleft : (fun m : CriticalMarkedField => g (v (criticalMarkedIncrements x m))) =
      ((fun m : CriticalMarkedField => positionsPrefix n (criticalMarkedPosition x m)) ⁻¹'
        A).indicator (fun _ => (1 : ℝ)) := by
    funext m
    have he : v (criticalMarkedIncrements x m) =
        positionsPrefix n (criticalMarkedPosition x m) := by
      funext i
      exact LhutWalk.walkPositions_criticalMarkedIncrements x m i
    rw [he]
    rfl
  change (∫ m, g (v (criticalMarkedIncrements x m)) ∂criticalPositiveMarkedFieldLaw x) = _ at h
  rw [hleft, integral_indicator (hA.preimage hm), setIntegral_const, smul_eq_mul, mul_one,
    ← integral_div] at h
  have hright : (fun ξ => ((if ∀ i ≤ n, 0 ≤ walkPositions x ξ i then
        R (walkPositions x ξ n) else 0) * g (v ξ)) / R x) =
      (v ⁻¹' A).indicator d := by
    funext ξ
    by_cases hξ : v ξ ∈ A
    · have hpre : ξ ∈ v ⁻¹' A := hξ
      rw [show g (v ξ) = 1 from Set.indicator_of_mem hξ _,
        Set.indicator_of_mem hpre, mul_one, ite_div, zero_div]
    · have hpre : ξ ∉ v ⁻¹' A := hξ
      rw [show g (v ξ) = 0 from Set.indicator_of_notMem hξ _,
        Set.indicator_of_notMem hpre, mul_zero, zero_div]
  change _ = (∫ ξ, ((if ∀ i ≤ n, 0 ≤ walkPositions x ξ i then
    R (walkPositions x ξ n) else 0) * g (v ξ)) / R x ∂P) at h
  rw [hright, integral_indicator (hA.preimage hv)] at h
  have hh := congrArg ENNReal.ofReal h
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnon)] at hh
  refine hh.trans (lintegral_congr fun ξ => ?_)
  unfold d density
  rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]

private def crossing (B L : ℝ) {t n : ℕ} (ht : t ≤ n)
    (V : Fin (n + 1) → ℝ) : Prop :=
  B < V ⟨t, by omega⟩ ∧ V ⟨t, by omega⟩ ≤ L ∧
    ∀ i : Fin (n + 1), (i : ℕ) < t → V i ≤ B

private theorem measurableSet_crossing (B L : ℝ) {t n : ℕ} (ht : t ≤ n) :
    MeasurableSet {V : Fin (n + 1) → ℝ | crossing B L ht V} := by
  rw [show {V : Fin (n + 1) → ℝ | crossing B L ht V} =
    {V | B < V ⟨t, by omega⟩} ∩ ({V | V ⟨t, by omega⟩ ≤ L} ∩
      (⋂ i : Fin (n + 1), ⋂ (_ : (i : ℕ) < t), {V | V i ≤ B})) by
    ext V
    simp [crossing]]
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter <|
    (measurableSet_le (measurable_pi_apply _) measurable_const).inter <|
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply i) measurable_const

private theorem crossing_prefix (B L : ℝ) {t n : ℕ} (ht : t ≤ n) (v : ℕ → ℝ) :
    crossing B L ht (positionsPrefix n v) ↔ B < v t ∧ v t ≤ L ∧ ∀ i < t, v i ≤ B := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun h i hi => h ⟨i, by omega⟩ hi
  · exact fun h i hi => h i hi

private def gapPrefix (B L : ℝ) (t K : ℕ) : Set (Fin (t + K + 1) → ℝ) :=
  {V | crossing B L (Nat.le_add_right t K) V ∧ ∀ i, V i ≤ L}

private theorem measurableSet_gapPrefix (B L : ℝ) (t K : ℕ) :
    MeasurableSet (gapPrefix B L t K) := by
  have hcap : MeasurableSet {V : Fin (t + K + 1) → ℝ | ∀ i, V i ≤ L} := by
    rw [show {V : Fin (t + K + 1) → ℝ | ∀ i, V i ≤ L} =
      ⋂ i : Fin (t + K + 1), {V | V i ≤ L} by ext V; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  exact (measurableSet_crossing B L (Nat.le_add_right t K)).inter hcap

private def survives (r : ℝ) (K : ℕ) : Set (ℕ → ℝ) :=
  {ξ | ∀ n ≤ K, walkPositions 0 ξ n ≤ r}

private theorem measurableSet_survives (r : ℝ) (K : ℕ) : MeasurableSet (survives r K) := by
  unfold survives
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_walkPositions 0 i) measurable_const

private def shift (t : ℕ) (ξ : ℕ → ℝ) : ℕ → ℝ := fun j => ξ (t + j)

private theorem walk_add (x : ℝ) (t j : ℕ) (ξ : ℕ → ℝ) :
    walkPositions x ξ (t + j) = walkPositions x ξ t + walkPositions 0 (shift t ξ) j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ, walkPositions_succ, ih, walkPositions_succ, add_assoc]; rfl

private theorem walk_congr_prefix (x : ℝ) (t : ℕ) {ξ η : ℕ → ℝ}
    (h : ∀ i < t, ξ i = η i) (j : ℕ) (hj : j ≤ t) :
    walkPositions x ξ j = walkPositions x η j := by
  induction j with
  | zero => simp
  | succ j ih => rw [walkPositions_succ, walkPositions_succ, ih (by omega), h j (by omega)]

private def stoppedDensity (x B L : ℝ) (t : ℕ) (ξ : ℕ → ℝ) : ℝ≥0∞ :=
  if crossing B L le_rfl (positionsPrefix t (walkPositions x ξ)) then density x t ξ else 0

private theorem measurable_stoppedDensity (x B L : ℝ) (t : ℕ) :
    Measurable (stoppedDensity x B L t) :=
  Measurable.ite ((measurableSet_crossing B L le_rfl).preimage
    (Measurable.of_eval fun i => measurable_walkPositions x i)) (measurable_density x t)
    measurable_const

private theorem measurable_survivalIndicator (r : ℝ) (K : ℕ) :
    Measurable ((survives r K).indicator (fun _ => (1 : ℝ≥0∞))) :=
  measurable_const.indicator (measurableSet_survives r K)

private theorem factor_stopped (x B L r : ℝ) (t K : ℕ) :
    (∫⁻ ξ, stoppedDensity x B L t ξ *
        (survives r K).indicator (fun _ => 1) (shift t ξ) ∂P) =
      (∫⁻ ξ, stoppedDensity x B L t ξ ∂P) * P (survives r K) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let S : Set ℕ := Iio t
  let T : Set ℕ := Ici t
  let X : (ℕ → ℝ) → S → ℝ := fun ξ i => ξ i
  let Y : (ℕ → ℝ) → T → ℝ := fun ξ i => ξ i
  let extend : (S → ℝ) → ℕ → ℝ := fun a i => if h : i < t then a ⟨i, h⟩ else 0
  let tail : (T → ℝ) → ℕ → ℝ :=
    fun a i => a ⟨t + i, show t ≤ t + i from Nat.le_add_right t i⟩
  have he : Measurable extend := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < t
    · simpa only [extend, hi, dite_true] using
        (measurable_pi_apply (⟨i, hi⟩ : S) : Measurable fun a : S → ℝ => a ⟨i, hi⟩)
    · simp only [extend, hi, dite_false]
      exact measurable_const
  have ht : Measurable tail := Measurable.of_eval fun _ => measurable_pi_apply _
  have hST : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro i hi hj
    exact (Nat.not_lt_of_ge (show t ≤ i from hj)) (show i < t from hi)
  have hX : iIndepFun (fun i (ξ : ℕ → ℝ) => ξ i) P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (z : ℝ) => z) (fun _ => measurable_id)
  have hI : IndepFun X Y P := hX.indepFun_set S T hST (fun i => measurable_pi_apply i)
  have hcongr (ξ : ℕ → ℝ) : stoppedDensity x B L t (extend (X ξ)) =
      stoppedDensity x B L t ξ := by
    have hpos := walk_congr_prefix x t
      (ξ := extend (X ξ)) (η := ξ) (by intro i hi; simp [extend, X, hi])
    have hpre : positionsPrefix t (walkPositions x (extend (X ξ))) =
        positionsPrefix t (walkPositions x ξ) := by
      funext i
      exact hpos i (by omega)
    have hs : (∀ i ≤ t, 0 ≤ walkPositions x (extend (X ξ)) i) ↔
        (∀ i ≤ t, 0 ≤ walkPositions x ξ i) := by
      constructor <;> intro h i hi
      · rw [← hpos i hi]; exact h i hi
      · rw [hpos i hi]; exact h i hi
    simp only [stoppedDensity, density, hpre, hs, hpos t le_rfl]
  have hshift : Measure.map (shift t) P = P :=
    Measure.map_infinitePi_infinitePi_of_inj (f := fun i => t + i)
      (fun _ _ h => Nat.add_left_cancel h)
  have hsm : Measurable (shift t) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hInd := hI.comp ((measurable_stoppedDensity x B L t).comp he)
    ((measurable_survivalIndicator r K).comp ht)
  have hfun : (stoppedDensity x B L t ∘ extend) ∘ X = stoppedDensity x B L t :=
    funext hcongr
  rw [hfun] at hInd
  have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (measurable_stoppedDensity x B L t) ((measurable_survivalIndicator r K).comp hsm) hInd
  change _ = _ * (∫⁻ ξ, (survives r K).indicator (fun _ => 1) (shift t ξ) ∂P)
    at hmul
  rw [← lintegral_map (measurable_survivalIndicator r K) hsm, hshift,
    lintegral_indicator (measurableSet_survives r K), lintegral_const,
    Measure.restrict_apply_univ, one_mul] at hmul
  exact hmul

private theorem measure_gap_piece {x r L : ℝ} (hx : 0 ≤ x) (hr : 0 < r)
    (hL : 2 * r ≤ L) (t K : ℕ) :
    criticalPositiveMarkedFieldLaw x
        {m | positionsPrefix (t + K) (criticalMarkedPosition x m) ∈ gapPrefix (L - r) L t K} ≤
      2 * criticalPositiveMarkedFieldLaw x
        {m | positionsPrefix t (criticalMarkedPosition x m) ∈
          {V | crossing (L - r) L le_rfl V}} * P (survives r K) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hL0 : 0 ≤ L := by linarith
  have hB : 0 ≤ L - r := by linarith
  have hR : R L ≤ 2 * R (L - r) := by
    rw [LhutOcc.positiveWalkWeight_eq hL0, LhutOcc.positiveWalkWeight_eq hB]
    have ha := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
    nlinarith [mul_nonneg (show 0 ≤ 1 + sharedShiftCriticalRate 2 by positivity)
      (sub_nonneg.mpr hL)]
  have hA := measurableSet_gapPrefix (L - r) L t K
  rw [positive_measure_prefix hx _ _ hA (fun V hV => hV.2 (Fin.last _)),
    positive_measure_prefix hx _ _ (measurableSet_crossing (L - r) L le_rfl)
      (fun _ hV => hV.2.1)]
  have hM : MeasurableSet ((fun ξ => positionsPrefix t (walkPositions x ξ)) ⁻¹'
      {V | crossing (L - r) L le_rfl V}) :=
    (measurableSet_crossing (L - r) L le_rfl).preimage
      (Measurable.of_eval fun i => measurable_walkPositions x i)
  rw [← lintegral_indicator hM]
  change _ ≤ 2 * (∫⁻ ξ, stoppedDensity x (L - r) L t ξ ∂P) * P (survives r K)
  rw [mul_assoc, ← factor_stopped, ← lintegral_const_mul _ (by
    exact (measurable_stoppedDensity x (L - r) L t).mul
      ((measurable_survivalIndicator r K).comp
        (Measurable.of_eval fun _ => measurable_pi_apply _)))]
  have hG : MeasurableSet ((fun ξ => positionsPrefix (t + K) (walkPositions x ξ)) ⁻¹'
      gapPrefix (L - r) L t K) :=
    hA.preimage (Measurable.of_eval fun i => measurable_walkPositions x i)
  rw [← lintegral_indicator hG]
  apply lintegral_mono
  intro ξ
  let v := walkPositions x ξ
  by_cases hgap : positionsPrefix (t + K) v ∈ gapPrefix (L - r) L t K
  · have hc := (crossing_prefix (L - r) L (Nat.le_add_right t K) v).mp hgap.1
    have hshort := (crossing_prefix (L - r) L le_rfl v).mpr hc
    have htail : shift t ξ ∈ survives r K := by
      intro j hj
      have h := hgap.2 ⟨t + j, by omega⟩
      change walkPositions x ξ (t + j) ≤ L at h
      rw [walk_add] at h
      change walkPositions 0 (shift t ξ) j ≤ r
      have hb : L - r < walkPositions x ξ t := hc.1
      linarith
    have hg : ξ ∈ (fun ξ => positionsPrefix (t + K) (walkPositions x ξ)) ⁻¹'
        gapPrefix (L - r) L t K := hgap
    change _ ≤ 2 * (stoppedDensity x (L - r) L t ξ *
      (survives r K).indicator (fun _ => 1) (shift t ξ))
    rw [Set.indicator_of_mem hg, Set.indicator_of_mem htail]
    simp only [stoppedDensity, mul_one, density]
    split_ifs with hs hs'
    · have hf := hs (t + K) le_rfl
      have ht := hs' t le_rfl
      have htL := hgap.2 (Fin.last (t + K))
      change walkPositions x ξ (t + K) ≤ L at htL
      have htB : L - r ≤ walkPositions x ξ t := hc.1.le
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (LhutOcc.positiveWalkWeight_nonneg _)
      exact (weight_mono hf htL).trans (hR.trans (by gcongr; exact weight_mono hB htB))
    · exact False.elim (hs' (fun j hj => hs j (by omega)))
    · simp
    · simp
  · have hg : ξ ∉ (fun ξ => positionsPrefix (t + K) (walkPositions x ξ)) ⁻¹'
        gapPrefix (L - r) L t K := hgap
    rw [Set.indicator_of_notMem hg]
    exact zero_le

private theorem crossing_time {B L : ℝ} {t : ℕ} {v : ℕ → ℝ}
    (h : crossing B L le_rfl (positionsPrefix t v)) :
    sInf {n | B < v n} = t := by
  obtain ⟨ht, _, hbefore⟩ := (crossing_prefix B L le_rfl v).mp h
  refine le_antisymm (Nat.sInf_le ht) ?_
  by_contra! hnt
  have hm := Nat.sInf_mem (show {n | B < v n}.Nonempty from ⟨t, ht⟩)
  exact (not_lt_of_ge (hbefore _ hnt)) hm

/-- At each lower crossing, the future killed density is at most twice the stopped density. -/
public theorem gap_bound {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (K : ℕ) :
    letI : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
    ∀ᶠ L : ℝ in atTop,
      criticalPositiveMarkedFieldLaw x
        {m | criticalUpperSpineTime (L - r) x m + K < criticalUpperSpineTime L x m} ≤
      2 * (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
        {ξ | ∀ n ≤ K, walkPositions 0 ξ n ≤ r} := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ := criticalPositiveMarkedFieldLaw_probability hx
  filter_upwards [eventually_ge_atTop (max (x + r + 1) (2 * r))] with L hL
  have hxB : x < L - r := by linarith [le_trans (le_max_left _ _) hL]
  have hLr : 2 * r ≤ L := (le_max_right _ _).trans hL
  let μ := criticalPositiveMarkedFieldLaw x
  let A := fun t : ℕ => {m : CriticalMarkedField |
    positionsPrefix (t + K) (criticalMarkedPosition x m) ∈ gapPrefix (L - r) L t K}
  let C := fun t : ℕ => {m : CriticalMarkedField |
    crossing (L - r) L le_rfl (positionsPrefix t (criticalMarkedPosition x m))}
  have hCmeas (t : ℕ) : MeasurableSet (C t) :=
    (measurableSet_crossing (L - r) L le_rfl).preimage
      (Measurable.of_eval fun i => LhutTransform.measurable_markedPosition x i)
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro m hi hj
    exact hij ((crossing_time hi).symm.trans (crossing_time hj))
  have hcover : ∀ᵐ m ∂μ,
      m ∈ {m | criticalUpperSpineTime (L - r) x m + K < criticalUpperSpineTime L x m} →
        m ∈ ⋃ t, A t := by
    filter_upwards [ae_criticalPositiveMarkedFieldLaw_crossing hx hxB] with m hm hg
    let t := criticalUpperSpineTime (L - r) x m
    have hhit : L - r < criticalMarkedPosition x m t := Nat.sInf_mem hm
    have hbefore : ∀ j < t, criticalMarkedPosition x m j ≤ L - r := by
      intro j hj
      by_contra! hn
      exact Nat.notMem_of_lt_sInf hj hn
    have hcap : ∀ j ≤ t + K, criticalMarkedPosition x m j ≤ L := by
      intro j hj
      by_contra! hn
      exact Nat.notMem_of_lt_sInf (lt_of_le_of_lt hj hg) hn
    refine Set.mem_iUnion.mpr ⟨t, ?_⟩
    exact ⟨(crossing_prefix (L - r) L (Nat.le_add_right t K) _).mpr
      ⟨hhit, hcap t (Nat.le_add_right _ _), hbefore⟩, fun i => hcap i (by omega)⟩
  calc
    _ ≤ μ (⋃ t, A t) := measure_mono_ae hcover
    _ ≤ ∑' t, μ (A t) := measure_iUnion_le _
    _ ≤ ∑' t, 2 * μ (C t) * P (survives r K) :=
      ENNReal.tsum_le_tsum (fun t => measure_gap_piece hx hr hLr t K)
    _ = 2 * μ (⋃ t, C t) * P (survives r K) := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, measure_iUnion hdisj hCmeas]
    _ ≤ 2 * P (survives r K) := by
      have h := measure_mono (μ := μ) (Set.subset_univ (⋃ t, C t))
      rw [measure_univ] at h
      simpa using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (by simp : (0 : ℝ≥0∞) ≤ 2))
        (by simp : 0 ≤ P (survives r K))

end BGW.BranchingRandomWalk.LhutRestart
