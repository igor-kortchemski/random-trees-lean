/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxTrajectory
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChange

/-!
Finite-horizon transfer of the strip occupation estimate to the positive marked law.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk.LhutTransform

open BGW.LocallyFinite

/-- Each marked position is measurable. -/
theorem measurable_markedPosition (x : ℝ) (n : ℕ) :
    Measurable (fun m : CriticalMarkedField => criticalMarkedPosition x m n) := by
  have hs := binarySpinal_addr_eq_criticalSpineAddress criticalSpineAddress (fun _ => rfl) (fun _ _ => rfl)
  simpa only [criticalMarkedPosition, binarySpinal_criticalMarkedPosition, hs] using
    (binarySpinal_measurable_markedPosition x n)

/-- The full marked increment path is measurable. -/
theorem measurable_markedIncrements (x : ℝ) :
    Measurable (criticalMarkedIncrements x) := by
  apply Measurable.of_eval
  intro n
  exact (measurable_markedPosition x (n + 1)).sub (measurable_markedPosition x n)

/-- A reward charged only when the whole finite path lies in the strip. -/
def stripRewardReal (b L : ℝ) {k : ℕ} (V : Fin (k + 1) → ℝ) : ℝ :=
  if LhutWalk.stripPrefix L V then LhutOcc.reward b L (V (Fin.last k)) else 0

private theorem measurableSet_stripPrefix (L : ℝ) {k : ℕ} :
    MeasurableSet {V : Fin (k + 1) → ℝ | LhutWalk.stripPrefix L V} := by
  have heq : {V : Fin (k + 1) → ℝ | LhutWalk.stripPrefix L V} =
      ⋂ j : Fin (k + 1), {V | V j ∈ Icc 0 L} := by
    ext V
    simp only [LhutWalk.stripPrefix, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply j)

private theorem measurable_stripRewardReal (b L : ℝ) {k : ℕ} :
    Measurable (stripRewardReal b L (k := k)) := by
  apply Measurable.ite (measurableSet_stripPrefix L)
  · unfold LhutOcc.reward
    fun_prop
  · exact measurable_const

private theorem stripRewardReal_nonneg (b L : ℝ) {k : ℕ} (V : Fin (k + 1) → ℝ) :
    0 ≤ stripRewardReal b L V := by
  unfold stripRewardReal
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

private theorem stripRewardReal_abs_le {b L : ℝ} (hb : 0 < b) {k : ℕ}
    (V : Fin (k + 1) → ℝ) : |stripRewardReal b L V| ≤ 1 := by
  by_cases hV : LhutWalk.stripPrefix L V
  · have hlast := hV (Fin.last k)
    simp only [stripRewardReal, hV, ite_true, LhutOcc.reward,
      abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hlast.2)
  · simp [stripRewardReal, hV]

private theorem weighted_stripRewardReal_abs_le {x b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L)
    {k : ℕ} (ξ : ℕ → ℝ) :
    |(if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then
        criticalPositiveWalkWeight (walkPositions x ξ k) else 0) *
      stripRewardReal b L (fun i : Fin (k + 1) => walkPositions x ξ i.1)| ≤
        criticalPositiveWalkWeight L := by
  by_cases hV : LhutWalk.stripPrefix L (fun i : Fin (k + 1) => walkPositions x ξ i.1)
  · have hnon : ∀ j ≤ k, 0 ≤ walkPositions x ξ j := by
      intro j hj
      exact (hV ⟨j, by omega⟩).1
    have hk : walkPositions x ξ k ∈ Icc 0 L := hV (Fin.last k)
    rw [show (if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then
      criticalPositiveWalkWeight (walkPositions x ξ k) else 0) =
        criticalPositiveWalkWeight (walkPositions x ξ k) by exact ite_eq_left hnon]
    unfold stripRewardReal
    rw [ite_eq_left hV, LhutOcc.reward,
      abs_of_nonneg (mul_nonneg (LhutOcc.positiveWalkWeight_nonneg _)
        (Real.exp_nonneg _)), LhutOcc.positiveWalkWeight_eq hk.1,
      LhutOcc.positiveWalkWeight_eq hL]
    have ha : 0 ≤ (1 + sharedShiftCriticalRate 2) / 2 := by
      have := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
      positivity
    calc
      (1 + (1 + sharedShiftCriticalRate 2) * walkPositions x ξ k / 2) *
          Real.exp (-b * (L - walkPositions x ξ k)) ≤
          (1 + (1 + sharedShiftCriticalRate 2) * L / 2) * 1 := by
        apply mul_le_mul
        · have := mul_le_mul_of_nonneg_left hk.2 ha
          linarith
        · rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hk.2)
        · positivity
        · have := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
          positivity
      _ = 1 + (1 + sharedShiftCriticalRate 2) * L / 2 := mul_one _
  · simp [stripRewardReal, hV]
    exact LhutOcc.positiveWalkWeight_nonneg L

/-- One strip reward under the positive law, transferred to the ordinary walk. -/
theorem positive_stripRewardReal_eq {x b L : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (k : ℕ) :
    (∫ m, stripRewardReal b L (fun i : Fin (k + 1) =>
      walkPositions x (criticalMarkedIncrements x m) i.1) ∂criticalPositiveMarkedFieldLaw x) =
    (∫ ξ, (if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then
        criticalPositiveWalkWeight (walkPositions x ξ k) else 0) *
      stripRewardReal b L (fun i : Fin (k + 1) => walkPositions x ξ i.1)
      ∂LhutWalk.PathLaw) / criticalPositiveWalkWeight x := by
  let Q := (criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x)
  have hQ := criticalPositiveMarkedFieldLaw_walkTransform hx
  have h := hQ.2 k (stripRewardReal b L) (measurable_stripRewardReal b L)
    ⟨1, stripRewardReal_abs_le hb⟩
  have hmeas : Measurable (fun ξ : ℕ → ℝ => stripRewardReal b L
      (fun i : Fin (k + 1) => walkPositions x ξ i.1)) :=
    (measurable_stripRewardReal b L).comp <|
      Measurable.of_eval fun i => measurable_walkPositions x i.1
  rw [integral_map (measurable_markedIncrements x).aemeasurable
    hmeas.aestronglyMeasurable] at h
  exact h

/-- The lintegral form of the per-term positive-to-ordinary occupation bound. -/
theorem positive_stripReward_lintegral_le {x b L : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (hL : 0 ≤ L) (k : ℕ) :
    (∫⁻ m, ENNReal.ofReal (stripRewardReal b L (fun i : Fin (k + 1) =>
      walkPositions x (criticalMarkedIncrements x m) i.1))
      ∂criticalPositiveMarkedFieldLaw x) ≤
    (ENNReal.ofReal (criticalPositiveWalkWeight L) /
      ENNReal.ofReal (criticalPositiveWalkWeight x)) *
      ∫⁻ ξ, ENNReal.ofReal (stripRewardReal b L (fun i : Fin (k + 1) =>
        walkPositions x ξ i.1)) ∂LhutWalk.PathLaw := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
    criticalPositiveMarkedFieldLaw_probability hx
  let f : CriticalMarkedField → ℝ := fun m => stripRewardReal b L
    (fun i : Fin (k + 1) => walkPositions x (criticalMarkedIncrements x m) i.1)
  let g : (ℕ → ℝ) → ℝ := fun ξ => stripRewardReal b L
    (fun i : Fin (k + 1) => walkPositions x ξ i.1)
  let w : (ℕ → ℝ) → ℝ := fun ξ => (if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then
    criticalPositiveWalkWeight (walkPositions x ξ k) else 0) * g ξ
  have hf : Measurable f := (measurable_stripRewardReal b L).comp <|
    Measurable.of_eval fun i => measurable_walkPositions x i.1 |>.comp
      (measurable_markedIncrements x)
  have hg : Measurable g := (measurable_stripRewardReal b L).comp <|
    Measurable.of_eval fun i => measurable_walkPositions x i.1
  have hfI : Integrable f (criticalPositiveMarkedFieldLaw x) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 <|
      ae_of_all _ fun m => stripRewardReal_abs_le hb _
  have hgI : Integrable g LhutWalk.PathLaw :=
    Integrable.of_bound hg.aestronglyMeasurable 1 <|
      ae_of_all _ fun ξ => stripRewardReal_abs_le hb _
  have hset : MeasurableSet {ξ : ℕ → ℝ | ∀ j ≤ k, 0 ≤ walkPositions x ξ j} := by
    rw [show {ξ : ℕ → ℝ | ∀ j ≤ k, 0 ≤ walkPositions x ξ j} =
      ⋂ j, ⋂ (_ : j ≤ k), {ξ | 0 ≤ walkPositions x ξ j} by ext; simp]
    exact MeasurableSet.iInter fun (j : ℕ) => MeasurableSet.iInter fun (_ : j ≤ k) =>
      measurableSet_le measurable_const (measurable_walkPositions x j)
  have hwmeas : AEMeasurable w LhutWalk.PathLaw := by
    apply Measurable.aemeasurable
    exact Measurable.mul (Measurable.ite hset
      (LhutOcc.measurable_positiveWalkWeight.comp (measurable_walkPositions x k))
      measurable_const) hg
  have hwI : Integrable w LhutWalk.PathLaw :=
    Integrable.of_bound hwmeas.aestronglyMeasurable (criticalPositiveWalkWeight L) <|
      ae_of_all _ fun ξ => weighted_stripRewardReal_abs_le hb hL ξ
  have hreal := positive_stripRewardReal_eq (L := L) hx hb k
  have hpoint (ξ : ℕ → ℝ) : w ξ ≤ criticalPositiveWalkWeight L * g ξ := by
    by_cases hV : LhutWalk.stripPrefix L (fun i : Fin (k + 1) => walkPositions x ξ i.1)
    · have hnon : ∀ j ≤ k, 0 ≤ walkPositions x ξ j := fun j hj => (hV ⟨j, by omega⟩).1
      have hk : walkPositions x ξ k ∈ Icc 0 L := by simpa using hV (Fin.last k)
      rw [show w ξ = criticalPositiveWalkWeight (walkPositions x ξ k) * g ξ by
        dsimp only [w]
        rw [ite_eq_left hnon]]
      rw [LhutOcc.positiveWalkWeight_eq hk.1, LhutOcc.positiveWalkWeight_eq hL]
      exact mul_le_mul_of_nonneg_right (by
        have ha : 0 ≤ (1 + sharedShiftCriticalRate 2) / 2 := by
          have := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
          positivity
        nlinarith [mul_le_mul_of_nonneg_left hk.2 ha]) (stripRewardReal_nonneg b L _)
    · simp [w, g, stripRewardReal, hV]
  have hint : (∫ ξ, w ξ ∂LhutWalk.PathLaw) ≤
      criticalPositiveWalkWeight L * ∫ ξ, g ξ ∂LhutWalk.PathLaw :=
    (integral_mono hwI (hgI.const_mul _) hpoint).trans_eq
      (integral_const_mul (μ := LhutWalk.PathLaw) _ _)
  calc
    (∫⁻ m, ENNReal.ofReal (f m) ∂criticalPositiveMarkedFieldLaw x) =
        ENNReal.ofReal (∫ m, f m ∂criticalPositiveMarkedFieldLaw x) :=
      (ofReal_integral_eq_lintegral_ofReal hfI
        (ae_of_all _ fun m => stripRewardReal_nonneg b L _)).symm
    _ = ENNReal.ofReal ((∫ ξ, w ξ ∂LhutWalk.PathLaw) /
        criticalPositiveWalkWeight x) := by rw [hreal]
    _ = ENNReal.ofReal (∫ ξ, w ξ ∂LhutWalk.PathLaw) /
        ENNReal.ofReal (criticalPositiveWalkWeight x) :=
      ENNReal.ofReal_div_of_pos (LhutOcc.positiveWalkWeight_pos hx)
    _ ≤ ENNReal.ofReal (criticalPositiveWalkWeight L * ∫ ξ, g ξ ∂LhutWalk.PathLaw) /
        ENNReal.ofReal (criticalPositiveWalkWeight x) := by gcongr
    _ = (ENNReal.ofReal (criticalPositiveWalkWeight L) /
        ENNReal.ofReal (criticalPositiveWalkWeight x)) * ENNReal.ofReal
          (∫ ξ, g ξ ∂LhutWalk.PathLaw) := by
      rw [ENNReal.ofReal_mul (LhutOcc.positiveWalkWeight_nonneg L),
        div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl
    _ = (ENNReal.ofReal (criticalPositiveWalkWeight L) /
        ENNReal.ofReal (criticalPositiveWalkWeight x)) *
          ∫⁻ ξ, ENNReal.ofReal (g ξ) ∂LhutWalk.PathLaw := by
      rw [ofReal_integral_eq_lintegral_ofReal hgI
        (ae_of_all _ fun ξ => stripRewardReal_nonneg b L _)]


/-- Uniform eventual occupation bound, in the exact public `Lhut0` shape. -/
theorem occupation_bound {x κ : ℝ} (hx : 0 ≤ x) (hκ : 0 < κ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ L : ℝ in atTop,
      (∫⁻ m, ∑' k : ℕ, if k < criticalUpperSpineTime L x m then
        ENNReal.ofReal (Real.exp (κ * (criticalMarkedPosition x m k - L))) else 0
        ∂criticalPositiveMarkedFieldLaw x) ≤ C := by
  let b := min κ LhutOcc.a
  have ha : 0 < LhutOcc.a := by
    have := sharedShiftCriticalRate_pos (d := 2) (by norm_num)
    dsimp [LhutOcc.a]
    positivity
  have hb : 0 < b := lt_min hκ ha
  have hba : b ≤ LhutOcc.a := min_le_right _ _
  have hbκ : b ≤ κ := min_le_left _ _
  obtain ⟨C, hC, hpot⟩ := LhutOcc.exists_strip_potential hb hba
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [eventually_ge_atTop (max 0 x)] with L hLlarge
  have hL : 0 ≤ L := (le_max_left 0 x).trans hLlarge
  have hxL : x ∈ Icc 0 L := ⟨hx, (le_max_right 0 x).trans hLlarge⟩
  obtain ⟨F, hF, hzero, hFh⟩ := hpot L hL
  let c : ℝ≥0∞ := ENNReal.ofReal (criticalPositiveWalkWeight L) /
    ENNReal.ofReal (criticalPositiveWalkWeight x)
  have hRform (y : ℝ) (hy : 0 ≤ y) : criticalPositiveWalkWeight y = 1 + LhutOcc.a * y := by
    rw [LhutOcc.positiveWalkWeight_eq hy]
    dsimp [LhutOcc.a]
    ring
  have hRx : 0 < 1 + LhutOcc.a * x := by positivity
  have hden : 0 < 2 + LhutOcc.a * L := by positivity
  have hcancel : (criticalPositiveWalkWeight L / criticalPositiveWalkWeight x) *
      (C * LhutOcc.upperProfile L x) ≤ C := by
    rw [hRform L hL, hRform x hx]
    unfold LhutOcc.upperProfile
    have hfrac : (1 + LhutOcc.a * L) / (2 + LhutOcc.a * L) ≤ 1 := by
      rw [div_le_one hden]
      nlinarith [mul_nonneg ha.le hL]
    calc
      ((1 + LhutOcc.a * L) / (1 + LhutOcc.a * x)) *
          (C * ((1 + LhutOcc.a * x) / (2 + LhutOcc.a * L))) =
          C * (((1 + LhutOcc.a * L) / (1 + LhutOcc.a * x)) *
            ((1 + LhutOcc.a * x) / (2 + LhutOcc.a * L))) := by ring
      _ = C * ((1 + LhutOcc.a * L) / (2 + LhutOcc.a * L)) := by
        rw [div_mul_div_cancel₀ hRx.ne']
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hfrac hC.le
      _ = C := mul_one C
  have horig (k : ℕ) : AEMeasurable (fun m : CriticalMarkedField =>
      if k < criticalUpperSpineTime L x m then
        ENNReal.ofReal (Real.exp (κ * (criticalMarkedPosition x m k - L))) else 0)
      (criticalPositiveMarkedFieldLaw x) := by
    apply Measurable.aemeasurable
    exact Measurable.ite (measurableSet_lt measurable_const
      (measurable_criticalUpperSpineTime L x))
      (ENNReal.measurable_ofReal.comp
        (((measurable_markedPosition x k).sub measurable_const).const_mul κ |>.exp))
      measurable_const
  have hordinaryMeas (k : ℕ) : AEMeasurable (fun ξ : ℕ → ℝ =>
      if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0)
      LhutWalk.PathLaw := by
    have hset : MeasurableSet
        {ξ : ℕ → ℝ | ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L} := by
      rw [show {ξ : ℕ → ℝ | ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L} =
        ⋂ j, ⋂ (_ : j ≤ k), {ξ | walkPositions x ξ j ∈ Icc 0 L} by ext; simp]
      exact MeasurableSet.iInter fun (j : ℕ) => MeasurableSet.iInter fun (_ : j ≤ k) =>
        measurableSet_Icc.preimage (measurable_walkPositions x j)
    apply Measurable.aemeasurable
    exact Measurable.ite hset (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (measurable_walkPositions x k)).const_mul (-b) |>.exp))
      measurable_const
  have hiff (k : ℕ) (ξ : ℕ → ℝ) :
      LhutWalk.stripPrefix L (fun i : Fin (k + 1) => walkPositions x ξ i.1) ↔
        ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L := by
    constructor
    · intro h j hj
      exact h ⟨j, by omega⟩
    · intro h j
      exact h j.1 (by omega)
  have hordinaryForm (k : ℕ) (ξ : ℕ → ℝ) :
      ENNReal.ofReal (stripRewardReal b L (fun i : Fin (k + 1) => walkPositions x ξ i.1)) =
        if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
          ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0 := by
    unfold stripRewardReal
    by_cases hs : LhutWalk.stripPrefix L (fun i : Fin (k + 1) => walkPositions x ξ i.1)
    · have hfull := (hiff k ξ).mp hs
      rw [ite_eq_left hs, ite_eq_left hfull]
      rfl
    · have hfull : ¬ ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L :=
        fun h => hs ((hiff k ξ).mpr h)
      rw [ite_eq_right hs, ite_eq_right hfull]
      simp
  have hcompare (k : ℕ) : ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x,
      (if k < criticalUpperSpineTime L x m then
        ENNReal.ofReal (Real.exp (κ * (criticalMarkedPosition x m k - L))) else 0) ≤
      ENNReal.ofReal (stripRewardReal b L (fun i : Fin (k + 1) =>
        walkPositions x (criticalMarkedIncrements x m) i.1)) := by
    filter_upwards [ae_criticalPositiveMarkedRay hx] with m hm
    by_cases hk : k < criticalUpperSpineTime L x m
    · have hs : LhutWalk.stripPrefix L (fun i : Fin (k + 1) =>
          walkPositions x (criticalMarkedIncrements x m) i.1) := by
        intro j
        change walkPositions x (criticalMarkedIncrements x m) j.1 ∈ Icc 0 L
        rw [LhutWalk.walkPositions_criticalMarkedIncrements]
        refine ⟨hm.2 j.1, ?_⟩
        by_contra hj
        have ht : criticalUpperSpineTime L x m ≤ j.1 := by
          apply Nat.sInf_le
          exact lt_of_not_ge hj
        exact (Nat.not_le_of_lt hk) (ht.trans (Nat.le_of_lt_succ j.isLt))
      simp only [hk, ite_true, stripRewardReal, hs]
      simp only [LhutWalk.walkPositions_criticalMarkedIncrements]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have htop : criticalMarkedPosition x m k ≤ L := by
        simpa only [LhutWalk.walkPositions_criticalMarkedIncrements] using
          (show walkPositions x (criticalMarkedIncrements x m) k ≤ L from
            (hs (Fin.last k)).2)
      calc
        κ * (criticalMarkedPosition x m k - L) ≤
            b * (criticalMarkedPosition x m k - L) :=
          mul_le_mul_of_nonpos_right hbκ (sub_nonpos.mpr htop)
        _ = -b * (L - criticalMarkedPosition x m k) := by ring
    · simp [hk]
  have hper (k : ℕ) :
      (∫⁻ m, if k < criticalUpperSpineTime L x m then
        ENNReal.ofReal (Real.exp (κ * (criticalMarkedPosition x m k - L))) else 0
        ∂criticalPositiveMarkedFieldLaw x) ≤
      c * ∫⁻ ξ, (if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0)
        ∂LhutWalk.PathLaw := by
    calc
      _ ≤ ∫⁻ m, ENNReal.ofReal (stripRewardReal b L (fun i : Fin (k + 1) =>
          walkPositions x (criticalMarkedIncrements x m) i.1))
          ∂criticalPositiveMarkedFieldLaw x := lintegral_mono_ae (hcompare k)
      _ ≤ c * ∫⁻ ξ, ENNReal.ofReal (stripRewardReal b L
          (fun i : Fin (k + 1) => walkPositions x ξ i.1)) ∂LhutWalk.PathLaw := by
        simpa only [c] using positive_stripReward_lintegral_le hx hb hL k
      _ = _ := by
        congr 1
        apply lintegral_congr
        exact hordinaryForm k
  rw [lintegral_tsum horig]
  calc
    (∑' k, ∫⁻ m, if k < criticalUpperSpineTime L x m then
      ENNReal.ofReal (Real.exp (κ * (criticalMarkedPosition x m k - L))) else 0
      ∂criticalPositiveMarkedFieldLaw x) ≤
      ∑' k, c * ∫⁻ ξ, (if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0)
        ∂LhutWalk.PathLaw := ENNReal.tsum_le_tsum hper
    _ = c * ∑' k, ∫⁻ ξ, (if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0)
        ∂LhutWalk.PathLaw := ENNReal.tsum_mul_left
    _ = c * ∫⁻ ξ, ∑' k : ℕ, if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0
        ∂LhutWalk.PathLaw := by rw [lintegral_tsum hordinaryMeas]
    _ ≤ c * F x := mul_le_mul_of_nonneg_left
      (LhutWalk.ordinary_strip_occupation_le F hF hzero
        (fun y hy => (hFh y hy).2) (fun y hy => (hFh y hy).1)) zero_le
    _ ≤ c * ENNReal.ofReal (C * LhutOcc.upperProfile L x) :=
      mul_le_mul_of_nonneg_left (hFh x hxL).2 zero_le
    _ = ENNReal.ofReal ((criticalPositiveWalkWeight L / criticalPositiveWalkWeight x) *
        (C * LhutOcc.upperProfile L x)) := by
      dsimp only [c]
      rw [← ENNReal.ofReal_div_of_pos (LhutOcc.positiveWalkWeight_pos hx),
        ← ENNReal.ofReal_mul (div_nonneg (LhutOcc.positiveWalkWeight_nonneg L)
          (LhutOcc.positiveWalkWeight_nonneg x))]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hcancel

end BGW.BranchingRandomWalk.LhutTransform
