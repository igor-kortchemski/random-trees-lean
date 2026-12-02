/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxFiniteSpine
import all BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxFiniteSpine
import all BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxFiniteDistantCell
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowFiniteness
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowComparisons

/-! # The distant-sibling estimate for critical d-ary fields -/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitFinite

open BGW.LocallyFinite
open CriticalDaryProgenyEstimatesAux

variable (d : ℕ) (hd : 2 ≤ d)

/-- A retained distant sibling has a nonvanishing killed exit at the barrier. -/
private def lhutDistantEvent (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | ∃ kj : ℕ × ℕ, kj.1 + K < criticalUpperSpineTime L x m ∧
    criticalOffSpineSibling (criticalStoppedSpineData L x m) kj ∧
    absorbedAtLevel L (position x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]))
      (criticalOffSpineFields L x m kj) ≠ 0}

private def lhutDistantData (L x : ℝ) (m : CriticalMarkedField) : LhutAttachment :=
  (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)

private theorem lhut_distant_cover {L x r : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      m ∈ lhutDistantEvent L x K → m ∈ lhutGap r L x K ∪
        ⋃ k, lhutDistantData L x ⁻¹' lhutExitCell r L x K k := by
  filter_upwards [CriticalDaryReverseExitFinite.ae_positiveMarkedRay d hd hx] with m hm
  rintro ⟨⟨k, j⟩, hk, hact, hexit⟩
  by_cases hgap : m ∈ lhutGap r L x K
  · exact Or.inl hgap
  have ht : k < criticalUpperSpineTime L x m := by
    change k + K < criticalUpperSpineTime L x m at hk
    omega
  have hfar : r ≤ L - criticalMarkedPosition x m k := by
    by_contra! hfar
    have hhit : L - r < criticalMarkedPosition x m k := by linarith
    have hle : criticalUpperSpineTime (L - r) x m ≤ k := Nat.sInf_le hhit
    exact hgap (lt_of_le_of_lt (Nat.add_le_add_right hle K) hk)
  apply Or.inr
  refine Set.mem_iUnion.mpr ⟨k, hk, ?_, j, hact, ?_⟩
  · change r ≤ L - criticalStoppedSpinePosition x (criticalStoppedSpineData L x m) k
    rwa [stopped_spine_position L x m hm.1 k ht.le]
  · change absorbedAtLevel L
      (criticalStoppedSiblingPosition x (criticalStoppedSpineData L x m) (k, j))
      (criticalOffSpineFields L x m (k, j)) ≠ 0
    rwa [stopped_sibling_position L x m hm.1 (k, j) hact]

private abbrev lhutRate : ℝ := sharedShiftCriticalTilt d ^ 2 / 4

private def lhutDecay (a r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a * r))

private def lhutOccupation (a L x : ℝ) : ℝ≥0∞ :=
  ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then lhutCharge a L x m k else 0
    ∂criticalDaryPositiveMarkedFieldLaw d hd x

private theorem lhut_exit_small {L x r c : ℝ} (hr : 0 ≤ r)
    (m : CriticalMarkedField) (k : ℕ) (hfar : r ≤ L - criticalMarkedPosition x m k)
    (hsmall : criticalDaryMarkedSiblingWeight d hd m k ≤ lhutWeightThreshold d L x m k) :
    ENNReal.ofReal c * ENNReal.ofReal
        (Real.exp (sharedShiftCriticalTilt d * (criticalMarkedPosition x m k - L))) *
        criticalDaryMarkedSiblingWeight d hd m k ≤
      (ENNReal.ofReal c * lhutDecay (lhutRate d) r) * lhutCharge (lhutRate d) L x m k := by
  let ρ := sharedShiftCriticalTilt d
  have hρ : 0 < ρ := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hρ1 : ρ < 1 := by
    have h := (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_half
    dsimp [ρ]
    linarith
  have hsq : ρ ^ 2 ≤ ρ := by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)]
  have hsign : criticalMarkedPosition x m k - L ≤ 0 := by linarith
  calc
    _ ≤ ENNReal.ofReal c *
        ENNReal.ofReal (Real.exp (ρ ^ 2 * (criticalMarkedPosition x m k - L))) *
        lhutWeightThreshold d L x m k := by
      refine mul_le_mul' (mul_le_mul_of_nonneg_left ?_ bot_le) hsmall
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hsq hsign))
    _ = ENNReal.ofReal c * ENNReal.ofReal (Real.exp
          (ρ ^ 2 * (criticalMarkedPosition x m k - L) +
            ρ ^ 2 * (L - criticalMarkedPosition x m k) / 2)) := by
      rw [lhutWeightThreshold, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add]
    _ ≤ _ := by
      rw [mul_assoc, lhutDecay, lhutCharge, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp]
      change ρ ^ 2 * _ + ρ ^ 2 * _ / 2 ≤ -(ρ ^ 2 / 4) * r + ρ ^ 2 / 4 * _
      nlinarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr hfar)]

private theorem lhut_exit_large {L x r δ : ℝ} (hδ : 0 < δ)
    (m : CriticalMarkedField) (k : ℕ) (hfar : r ≤ L - criticalMarkedPosition x m k)
    (hlarge : lhutWeightThreshold d L x m k < criticalDaryMarkedSiblingWeight d hd m k) :
    1 ≤ lhutDecay (δ * sharedShiftCriticalTilt d ^ 2 / 4) r *
      (criticalDaryMarkedSiblingWeight d hd m k ^ δ *
        lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k) := by
  refine (one_le_largeWeight d hd m k hδ hlarge).trans ?_
  rw [mul_left_comm, lhutDecay, lhutCharge,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  nlinarith [mul_nonneg (mul_nonneg hδ.le (sq_nonneg (sharedShiftCriticalTilt d)))
    (sub_nonneg.mpr hfar)]

private theorem lhut_exit_cell_measure_le {L x r c δ : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (hr : 0 ≤ r) (hδ : 0 < δ) (K k : ℕ)
    (hfield : ∀ y,
      fieldLaw (sharedShiftCriticalDaryLaw d hd) {ω | absorbedAtLevel L y ω ≠ 0} ≤
      ENNReal.ofReal c * ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * (y - L))))
    (hdom : ∀ m : CriticalMarkedField,
      (∑ i ∈ Finset.univ.filter
        (fun i : Fin (m.1 (criticalSpineAddress m.2 k)).1 => i.val + 1 ≠ m.2 k),
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d *
          active (m.1 (criticalSpineAddress m.2 k)) i))) ≤
          criticalDaryMarkedSiblingWeight d hd m k) :
    criticalDaryPositiveMarkedFieldLaw d hd x
      (lhutDistantData L x ⁻¹' lhutExitCell r L x K k) ≤
      (ENNReal.ofReal c * lhutDecay (lhutRate d) r) *
        (∫⁻ m in {m | k < criticalUpperSpineTime L x m},
          lhutCharge (lhutRate d) L x m k ∂criticalDaryPositiveMarkedFieldLaw d hd x) +
      lhutDecay (δ * sharedShiftCriticalTilt d ^ 2 / 4) r *
        (∫⁻ m in {m | k < criticalUpperSpineTime L x m},
          criticalDaryMarkedSiblingWeight d hd m k ^ δ *
            lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k
          ∂criticalDaryPositiveMarkedFieldLaw d hd x) := by
  let μ := criticalDaryPositiveMarkedFieldLaw d hd x
  let data := criticalStoppedSpineData L x
  let A := lhutExitCell r L x K k
  have hA : MeasurableSet A := measurableSet_lhutExitCell _ _ _ _ _
  have hdata : Measurable data := measurable_criticalStoppedSpineData L x
  have hm : Measurable (lhutDistantData L x) :=
    hdata.prodMk (measurable_criticalOffSpineFields L x)
  have hAttach : Measurable (fun stopped =>
      offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd) stopped A) :=
    (Measure.measurable_coe hA).comp (measurable_offSpineAttachLaw
      (sharedShiftCriticalDaryLaw d hd))
  change μ _ ≤ _
  rw [← Measure.map_apply hm hA]
  change (μ.map (fun m => (criticalStoppedSpineData L x m, criticalOffSpineFields L x m))) A ≤ _
  rw [CriticalDaryReverseExitFinite.positiveLaw_offSpine_independence d hd hx hxL,
    Measure.bind_apply hA (measurable_offSpineAttachLaw
      (sharedShiftCriticalDaryLaw d hd)).aemeasurable]
  change (∫⁻ stopped, offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd) stopped A
    ∂μ.map data) ≤ _
  rw [lintegral_map hAttach hdata]
  let a := (lhutRate d)
  let b := δ * sharedShiftCriticalTilt d ^ 2 / 4
  let S : Set CriticalMarkedField := {m | k < criticalUpperSpineTime L x m}
  let f := fun m : CriticalMarkedField => (ENNReal.ofReal c * lhutDecay a r) *
    lhutCharge a L x m k
  let g := fun m : CriticalMarkedField => lhutDecay b r *
    (criticalDaryMarkedSiblingWeight d hd m k ^ δ * lhutCharge b L x m k)
  have hf : Measurable f := measurable_const.mul (measurable_lhutCharge _ _ _ _)
  have hg0 : Measurable (fun m => criticalDaryMarkedSiblingWeight d hd m k ^ δ *
      lhutCharge b L x m k) :=
    (ENNReal.continuous_rpow_const.measurable.comp (measurable_siblingWeight d hd k)).mul
      (measurable_lhutCharge _ _ _ _)
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_criticalUpperSpineTime L x)
  -- The weight split bounds the conditional probability after pulling the integral back.
  calc
    _ ≤ ∫⁻ m, S.indicator (f + g) m ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [CriticalDaryReverseExitFinite.ae_positiveMarkedRay d hd hx] with m hm
      by_cases hgood : k + K < (data m).1 ∧ r ≤ L - criticalStoppedSpinePosition x (data m) k
      · have hk : k < criticalUpperSpineTime L x m := Nat.lt_of_le_of_lt
          (Nat.le_add_right k K) hgood.1
        have hfar := hgood.2
        rw [stopped_spine_position L x m hm.1 k hk.le] at hfar
        rw [Set.indicator_of_mem (show m ∈ S from hk), Pi.add_apply]
        by_cases hsmall : criticalDaryMarkedSiblingWeight d hd m k ≤ lhutWeightThreshold d L x m k
        · refine le_trans (lhut_attach_exit_le d hd hfield K k m hm.1 hk) ?_
          refine le_trans (mul_le_mul_of_nonneg_left (hdom m) bot_le) ?_
          exact (lhut_exit_small d hd hr m k hfar hsmall).trans le_self_add
        · exact (prob_le_one (s := A)).trans
            ((lhut_exit_large d hd hδ m k hfar (lt_of_not_ge hsmall)).trans le_add_self)
      · have hzero : Prod.mk (data m) ⁻¹' A = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro fields hfields
          exact hgood ⟨hfields.1, hfields.2.1⟩
        have hmk : Measurable
            (Prod.mk (data m) : ((ℕ × ℕ) → ReproductionField) → LhutAttachment) :=
          measurable_const.prodMk measurable_id
        change ((offSpineProductLaw (sharedShiftCriticalDaryLaw d hd) (data m)).map
          (Prod.mk (data m))) A ≤ _
        rw [Measure.map_apply hmk hA, hzero, measure_empty]
        exact bot_le
    _ = _ := by
      rw [lintegral_indicator hS]
      simp only [Pi.add_apply]
      rw [lintegral_add_left hf g]
      dsimp only [f, g]
      rw [lintegral_const_mul _ (measurable_lhutCharge _ _ _ _), lintegral_const_mul _ hg0]

private theorem lhut_distant_measure_le {L x r c δ : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (hr : 0 ≤ r) (hδ : 0 < δ) (K : ℕ) {C : ℝ≥0∞}
    (hfield : ∀ y,
      fieldLaw (sharedShiftCriticalDaryLaw d hd) {ω | absorbedAtLevel L y ω ≠ 0} ≤
      ENNReal.ofReal c * ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * (y - L))))
    (hmoment : ∀ k : ℕ, ∀ A : Set ((Fin k → ℝ) × (Fin k → Reproduction × ℕ)),
      MeasurableSet A → (∫⁻ m in criticalMarkedHistory x k ⁻¹' A,
        criticalDaryMarkedSiblingWeight d hd m k ^ δ
          ∂criticalDaryPositiveMarkedFieldLaw d hd x) ≤
        C * criticalDaryPositiveMarkedFieldLaw d hd x (criticalMarkedHistory x k ⁻¹' A))
    (hdom : ∀ (m : CriticalMarkedField) (k : ℕ),
      (∑ i ∈ Finset.univ.filter
        (fun i : Fin (m.1 (criticalSpineAddress m.2 k)).1 => i.val + 1 ≠ m.2 k),
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d *
          active (m.1 (criticalSpineAddress m.2 k)) i))) ≤
          criticalDaryMarkedSiblingWeight d hd m k) :
    criticalDaryPositiveMarkedFieldLaw d hd x (lhutDistantEvent L x K) ≤
      criticalDaryPositiveMarkedFieldLaw d hd x (lhutGap r L x K) +
        ((ENNReal.ofReal c * lhutDecay (lhutRate d) r) * lhutOccupation d hd (lhutRate d) L x +
          (lhutDecay (δ * sharedShiftCriticalTilt d ^ 2 / 4) r * C) *
            lhutOccupation d hd (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x) := by
  let μ := criticalDaryPositiveMarkedFieldLaw d hd x
  let a := (lhutRate d)
  let b := δ * sharedShiftCriticalTilt d ^ 2 / 4
  let A := fun k => lhutDistantData L x ⁻¹' lhutExitCell r L x K k
  have hsum : (∑' k, μ (A k)) ≤
      (ENNReal.ofReal c * lhutDecay a r) * lhutOccupation d hd a L x +
        (lhutDecay b r * C) * lhutOccupation d hd b L x := by
    calc
      _ ≤ ∑' k, ((ENNReal.ofReal c * lhutDecay a r) *
          (∫⁻ m in {m | k < criticalUpperSpineTime L x m}, lhutCharge a L x m k ∂μ) +
          (lhutDecay b r * C) *
            (∫⁻ m in {m | k < criticalUpperSpineTime L x m}, lhutCharge b L x m k ∂μ)) := by
        apply ENNReal.tsum_le_tsum
        intro k
        refine (lhut_exit_cell_measure_le d hd hx hxL hr hδ K k hfield (hdom · k)).trans ?_
        rw [mul_assoc (lhutDecay b r)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (weighted_moment_early d hd hx hxL k (hmoment k)) bot_le) _
      _ = _ := by
        unfold lhutOccupation
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          tsum_setLIntegral_early d hd L x _ (measurable_lhutCharge _ _ _),
          tsum_setLIntegral_early d hd L x _ (measurable_lhutCharge _ _ _)]
  calc
    μ (lhutDistantEvent L x K) ≤ μ (lhutGap r L x K ∪ ⋃ k, A k) :=
      measure_mono_ae (lhut_distant_cover d hd hx K)
    _ ≤ μ (lhutGap r L x K) + μ (⋃ k, A k) := measure_union_le _ _
    _ ≤ μ (lhutGap r L x K) + _ :=
      add_le_add_right ((measure_iUnion_le A).trans hsum) _

private theorem lhut0Distant {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun K : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw d hd x
        (lhutDistantEvent L x K)).toReal) atTop) atTop (𝓝 0) := by
  obtain ⟨c, hc, hfield⟩ := exists_lhutField_exit_bound d hd
  obtain ⟨δ, C, hδ, hC, hmoment, hpoint⟩ :=
    exists_criticalDaryMarkedSiblingWeight_conditional_moment d hd
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  let a := (lhutRate d)
  let b := δ * sharedShiftCriticalTilt d ^ 2 / 4
  have ha : 0 < a := by dsimp [a, lhutRate]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨Ca, hCa, haBound⟩ := exists_criticalDaryMarkedOccupation_bound d hd hx ha
  obtain ⟨Cb, hCb, hbBound⟩ := exists_criticalDaryMarkedOccupation_bound d hd hx hb
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
  let _ : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) :=
    criticalDaryPositiveMarkedFieldLaw_probability d hd hx
  let E (r : ℕ) := (c * Ca.toReal) * Real.exp (-a * ((r : ℝ) + 1)) +
    (C.toReal * Cb.toReal) * Real.exp (-b * ((r : ℝ) + 1))
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E] using ((tendsto_exp_neg_mul_nat_add_one ha).const_mul (c * Ca.toReal)).add
      ((tendsto_exp_neg_mul_nat_add_one hb).const_mul (C.toReal * Cb.toReal))
  have hLlarge : ∀ᶠ L : ℝ in atTop, 1 ≤ sharedShiftCriticalTilt d * L := by
    filter_upwards [eventually_ge_atTop (1 / sharedShiftCriticalTilt d)] with L hL
    nlinarith [(div_le_iff₀ hρ).mp hL]
  have hevent (r K : ℕ) : ∀ᶠ L : ℝ in atTop,
      (criticalDaryPositiveMarkedFieldLaw d hd x (lhutDistantEvent L x K)).toReal ≤
        2 * ((Measure.infinitePi fun _ : ℕ => criticalDaryStepLaw d hd)
          (lhutSurvival ((r : ℝ) + 1) K)).toReal + E r := by
    let R : ℝ := (r : ℝ) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    filter_upwards [eventually_gt_atTop x,
      eventually_measure_criticalDaryUpperSpineTime_gap_le d hd hx hR K, haBound, hbBound, hLlarge]
      with L hxL hgap hLa hLb hL
    let B := 2 * (Measure.infinitePi fun _ : ℕ => criticalDaryStepLaw d hd) (lhutSurvival R K)
    let U := (ENNReal.ofReal c * lhutDecay a R) * Ca
    let V := (lhutDecay b R * C) * Cb
    have hraw := lhut_distant_measure_le d hd hx hxL hR.le hδ K (fun y => hfield L y hL)
      (hmoment hx) (fun m k => (hpoint L x m k).1)
    have hbound : criticalDaryPositiveMarkedFieldLaw d hd x
        (lhutDistantEvent L x K) ≤ B + (U + V) :=
      hraw.trans (add_le_add hgap (add_le_add
        (mul_le_mul_of_nonneg_left hLa bot_le) (mul_le_mul_of_nonneg_left hLb bot_le)))
    have hB : B ≠ ∞ := by dsimp [B]; finiteness
    have hU : U ≠ ∞ := by dsimp [U, lhutDecay]; finiteness
    have hV : V ≠ ∞ := by dsimp [V, lhutDecay]; finiteness
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hB, ENNReal.add_ne_top.mpr ⟨hU, hV⟩⟩) hbound
    rw [ENNReal.toReal_add hB (ENNReal.add_ne_top.mpr ⟨hU, hV⟩),
      ENNReal.toReal_add hU hV] at hreal
    simpa only [B, U, V, lhutDecay, E, R, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      mul_assoc, mul_comm, mul_left_comm] using hreal
  have hF0 (K : ℕ) : 0 ≤ limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw d hd x (lhutDistantEvent L x K)).toReal) atTop := by
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun L : ℝ =>
        (criticalDaryPositiveMarkedFieldLaw d hd x (lhutDistantEvent L x K)).toReal) := by
      refine ⟨1, ?_⟩
      rw [Filter.eventually_map]
      exact Eventually.of_forall fun _ => measureReal_le_one
    exact le_limsup_of_frequently_le (hu_le := hbdd)
      ((Eventually.of_forall fun _ => ENNReal.toReal_nonneg).frequently)
  apply tendsto_of_uniform_limsup_error hF0
    (fun r => tendsto_darySurvival_toReal d hd ((r : ℝ) + 1)) hE
  intro r K
  refine Filter.limsup_le_of_le (hf := ?_) (hevent r K)
  refine ⟨0, ?_⟩
  intro t ht
  rw [Filter.eventually_map] at ht
  obtain ⟨L, hL⟩ := ht.exists
  exact ENNReal.toReal_nonneg.trans hL

theorem criticalDaryLhut0Distant (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun K : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw d hd x
        (criticalDistantSiblingExitEvent L x K)).toReal) atTop) atTop (𝓝 0) := by
  simpa only [criticalDistantSiblingExitEvent, criticalOffSpineStart, lhutDistantEvent] using
    lhut0Distant d hd hx


end BGW.BranchingRandomWalk.CriticalDaryReverseExitFinite
