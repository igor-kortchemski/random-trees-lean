/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.TiltedSpinalChange
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxLaw
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxSelection
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxAttach
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxObservation
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxStopped
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxStrict
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBridge
import all BGW.BranchingRandomWalk.PositiveSpinalChangeAuxWalk

/-!
# Existence of the positive marked field

The killed Doob trajectory of tilted marked litters is grafted along its selected ray onto an
independent original field. Generation selection has the normalized killed weight, the selected
ray is present and nonnegative, raw off-spine fields are independent original fields, and
selection determines the law on the marked observation σ-field.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance pscExistenceAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance pscExistenceAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {ρ : ℝ}

/-! ### Raw counterparts of the positive weights -/

private def pscStartWeight (ρ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then h x * Real.exp (ρ * x) else 0

private def pscVertexWeight (ρ : ℝ) (h : ℝ → ℝ) (x : ℝ) (ω : ReproductionField)
    (u : Address) : ℝ :=
  if Present (tree ω) u ∧ SurvivesAt x ω u then pscStartWeight ρ h (position x ω u) else 0

private def pscSelectionWeight (ρ : ℝ) (h : ℝ → ℝ) (x : ℝ) (n : ℕ) (ω : ReproductionField)
    (u : Address) : ℝ≥0∞ :=
  (ENNReal.ofReal (pscStartWeight ρ h x))⁻¹ *
    (if u.length = n then ENNReal.ofReal (pscVertexWeight ρ h x ω u) else 0)

private def pscGenerationDensity (ρ : ℝ) (h : ℝ → ℝ) (x : ℝ) (n : ℕ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  (ENNReal.ofReal (pscStartWeight ρ h x))⁻¹ *
    ∑' u : Address, if u.length = n then
      ENNReal.ofReal (pscVertexWeight ρ h x ω u) else 0

private theorem psc_startWeight_pos {h : ℝ → ℝ} (hpos : ∀ y, 0 ≤ y → 0 < h y) {z : ℝ}
    (hz : 0 ≤ z) : 0 < pscStartWeight ρ h z := by
  rw [pscStartWeight, ite_eq_left hz]
  exact mul_pos (hpos z hz) (Real.exp_pos _)

private theorem measurable_pscStartWeight {h : ℝ → ℝ} (hhm : Measurable h) :
    Measurable (pscStartWeight ρ h) := by
  unfold pscStartWeight
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (hhm.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))) measurable_const

private theorem measurable_pscVertexWeight {h : ℝ → ℝ} (hhm : Measurable h) (x : ℝ)
    (u : Address) : Measurable (fun ω => pscVertexWeight ρ h x ω u) := by
  unfold pscVertexWeight
  exact Measurable.ite (((measurableSet_present u).preimage measurable_tree).inter
    (measurableSet_survivesAt x u))
    ((measurable_pscStartWeight hhm).comp (measurable_position x u)) measurable_const

/-- The generation density is measurable on the generation σ-field. -/
private theorem psc_measurable_generationDensity {h : ℝ → ℝ} (hhm : Measurable h) (x : ℝ)
    (n : ℕ) : Measurable[criticalGenerationMeasurableSpace n] (pscGenerationDensity ρ h x n) := by
  apply measurable_const.mul
  refine @measurable_tsc_tsum ReproductionField (criticalGenerationMeasurableSpace n)
    (fun u ω => if u.length = n then ENNReal.ofReal (pscVertexWeight ρ h x ω u) else 0)
    (fun u => ?_)
  by_cases hu : u.length = n
  · have hpres : MeasurableSet[criticalGenerationMeasurableSpace n]
        {ω | tscObservedPresent (criticalGenerationRestriction n ω) u} :=
      measurableSet_tsc_preimage_comap _ _ (measurableSet_tscObservedPresent u)
    have hpos : Measurable[criticalGenerationMeasurableSpace n]
        (fun ω => tscObservedPosition x (criticalGenerationRestriction n ω) u) := by
      have hv : Measurable (fun obs : Address → CriticalObservedReproduction =>
          tscObservedPosition x obs u) :=
        (measurable_tscObservedPosition u).comp (measurable_const.prodMk measurable_id)
      exact measurable_tsc_comp_comap _ _ hv
    have hsurv : MeasurableSet[criticalGenerationMeasurableSpace n] {ω |
        ∀ k : Fin (u.length + 1), 0 ≤ tscObservedPosition x
          (criticalGenerationRestriction n ω) (u.take k.val)} := by
      have heq : {ω : ReproductionField | ∀ k : Fin (u.length + 1),
          0 ≤ tscObservedPosition x (criticalGenerationRestriction n ω) (u.take k.val)} =
          ⋂ k : Fin (u.length + 1), {ω | 0 ≤ tscObservedPosition x
            (criticalGenerationRestriction n ω) (u.take k.val)} := by ext ω; simp
      rw [heq]
      apply MeasurableSet.iInter
      intro k
      have hv : Measurable (fun obs : Address → CriticalObservedReproduction =>
          tscObservedPosition x obs (u.take k.val)) :=
        (measurable_tscObservedPosition (u.take k.val)).comp
          (measurable_const.prodMk measurable_id)
      exact measurableSet_le measurable_const (measurable_tsc_comp_comap _ _ hv)
    have heq : (fun ω => ENNReal.ofReal (pscVertexWeight ρ h x ω u)) = fun ω =>
        if tscObservedPresent (criticalGenerationRestriction n ω) u ∧
          ∀ k : Fin (u.length + 1), 0 ≤ tscObservedPosition x
            (criticalGenerationRestriction n ω) (u.take k.val) then
          ENNReal.ofReal (pscStartWeight ρ h
            (tscObservedPosition x (criticalGenerationRestriction n ω) u)) else 0 := by
      funext ω
      by_cases hp : Present (tree ω) u
      · have hpobs := (tsc_observedPresent_generation n u hu.le ω).mpr hp
        have hposval := tsc_observedPosition_generation n u hu.le x ω hp
        have hlen (k : Fin (u.length + 1)) : (u.take k.val).length ≤ n := by
          simp only [List.length_take]
          omega
        have hs : SurvivesAt x ω u ↔ ∀ k : Fin (u.length + 1),
            0 ≤ tscObservedPosition x (criticalGenerationRestriction n ω) (u.take k.val) := by
          constructor
          · intro hsv k
            rw [tsc_observedPosition_generation n _ (hlen k) x ω (tsc_present_take hp k.val)]
            exact hsv k
          · intro hsv k
            have hk := hsv k
            rw [tsc_observedPosition_generation n _ (hlen k) x ω
              (tsc_present_take hp k.val)] at hk
            exact hk
        by_cases hsv : SurvivesAt x ω u
        · rw [pscVertexWeight, ite_eq_left ⟨hp, hsv⟩, ite_eq_left ⟨hpobs, hs.mp hsv⟩, hposval]
        · rw [pscVertexWeight, ite_eq_right (fun hc => hsv hc.2),
            ite_eq_right (fun hc => hsv (hs.mpr hc.2)), ENNReal.ofReal_zero]
      · have hpobs := (tsc_observedPresent_generation n u hu.le ω).not.mpr hp
        rw [pscVertexWeight, ite_eq_right (fun hc => hp hc.1), ite_eq_right (fun hc => hpobs hc.1),
          ENNReal.ofReal_zero]
    simp only [hu, ↓reduceIte]
    rw [heq]
    exact Measurable.ite (hpres.inter hsurv)
      (ENNReal.measurable_ofReal.comp ((measurable_pscStartWeight hhm).comp hpos))
      measurable_const
  · simp [hu]

/-! ### The marked Doob walk and its assembly -/

/-- The killed Doob walk of tilted marked litters. -/
private def pscMarkedData (R : Measure Reproduction) [IsProbabilityMeasure R] (ρ : ℝ)
    (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) : PscData TscMarkedStep where
  ν := tscMarkedStepLaw R ρ
  prob := tscMarkedStepLaw_probability hI
  inc := tscMarkedIncrement
  measurable_inc := measurable_tscMarkedIncrement
  h := h
  measurable_h := hh.1
  pos := hh.2.2.1
  norm := fun y hy => by rw [tscMarkedStepLaw_map_increment hI]; exact psc_norm hh hy

/-- The assembled positive marked field law. -/
private def pscAssembledLaw (R : Measure Reproduction) [IsProbabilityMeasure R] (ρ : ℝ)
    (hI : exponentialIntensity R ρ = 1) (h : ℝ → ℝ)
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (x : ℝ) : Measure CriticalMarkedField :=
  ((pscSequenceLaw (pscMarkedData R ρ hI h hh) x).prod (fieldLaw R)).map tscAssemble

private theorem pscAssembledLaw_probability (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (x : ℝ) :
    IsProbabilityMeasure (pscAssembledLaw R ρ hI h hh x) := by
  let _ := pscSequenceLaw_probability (pscMarkedData R ρ hI h hh) x
  unfold pscAssembledLaw
  infer_instance

/-! ### Generation selection -/

private def pscFieldRatio (h : ℝ → ℝ) (x : ℝ) (u : Address) (ω : ReproductionField) : ℝ≥0∞ :=
  if SurvivesAt x ω u then ENNReal.ofReal (h (position x ω u) / h x) else 0

private theorem measurable_pscFieldRatio {h : ℝ → ℝ} (hhm : Measurable h) (x : ℝ)
    (u : Address) : Measurable (pscFieldRatio h x u) :=
  Measurable.ite (measurableSet_survivesAt x u) (ENNReal.measurable_ofReal.comp
    ((hhm.comp (measurable_position x u)).div measurable_const)) measurable_const

private theorem pscFieldRatio_extendOutside (h : ℝ → ℝ) (x : ℝ) (u : Address)
    (ω : ReproductionField) :
    pscFieldRatio h x u (tscExtendOutside u (tscOutsideField u ω)) = pscFieldRatio h x u ω := by
  have hu (k : Fin u.length) : ¬ u <+: tscAncestor u k :=
    fun hpre => (not_le_of_gt k.isLt) (by simpa only [tscAncestor_length] using hpre.length_le)
  have hp (k : ℕ) :
      position x (tscExtendOutside u (tscOutsideField u ω)) (u.take k) =
        position x ω (u.take k) := tsc_path_congr_prefix_extendOutside u u ω hu k x
  unfold pscFieldRatio
  rw [(tsc_path_congr_extendOutside u u ω hu).2 x]
  exact if_congr (by simp only [SurvivesAt, hp]) rfl rfl

private theorem pscFieldRatio_assemble (h : ℝ → ℝ) {x : ℝ} {u : Address}
    (z : (ℕ → TscMarkedStep) × ReproductionField)
    (hu : criticalSpineAddress (fun j => (z.1 j).2) u.length = u) :
    pscFieldRatio h x u (tscAssemble z).1 =
      pscPrefixWeight h x u.length (fun j => tscMarkedIncrement (z.1 j)) := by
  have hpre (k : ℕ) (hk : k ≤ u.length) :
      position x (tscAssemble z).1 (u.take k) =
        walkPositions x (fun j => tscMarkedIncrement (z.1 j)) k := by
    rw [← hu, take_criticalSpineAddress _ hk]
    exact tsc_position_spine x z.1 z.2 k
  have hs : SurvivesAt x (tscAssemble z).1 u ↔
      ∀ k ≤ u.length, 0 ≤ walkPositions x (fun j => tscMarkedIncrement (z.1 j)) k := by
    constructor
    · intro hsv k hk
      rw [← hpre k hk]
      exact hsv ⟨k, Nat.lt_succ_of_le hk⟩
    · intro hsv k
      have hk := Nat.le_of_lt_succ k.isLt
      rw [hpre k hk]
      exact hsv k hk
  have hend := hpre u.length le_rfl
  rw [List.take_of_length_le le_rfl] at hend
  unfold pscFieldRatio pscPrefixWeight
  rw [hend]
  exact if_congr hs rfl rfl

private theorem psc_outsideSelection_prefixWeight
    (hI : exponentialIntensity R ρ = 1)
    {h : ℝ → ℝ} (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x)
    (u : Address) (n : ℕ) (hu : u.length = n + 1)
    (B : Set (TscOutside u → Reproduction)) (hB : MeasurableSet B) :
    pscAssembledLaw R ρ hI h hh x (tscStrictOutsideSelectionEvent u B) =
      ∫⁻ z in tscAssemble ⁻¹' tscStrictOutsideSelectionEvent u B,
        pscPrefixWeight h x u.length (fun j => tscMarkedIncrement (z.1 j))
        ∂(Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod (fieldLaw R) := by
  let D := pscMarkedData R ρ hI h hh
  let μ := fieldLaw R
  let T := Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)
  let P := pscSequenceLaw D x
  let _ := pscSequenceLaw_probability D x
  let f := tscStrictHistoryBackground n
  let C := tscStrictHistoryAssemble n ⁻¹' tscStrictOutsideSelectionEvent u B
  have hC : MeasurableSet C := (measurableSet_tscStrictOutsideSelectionEvent u hB).preimage
    (measurable_tscStrictHistoryAssemble n)
  have hf := measurable_tscStrictHistoryBackground n
  have hmap (S : Measure (ℕ → TscMarkedStep)) :
      (S.prod μ).map f = (S.map (frestrictLe n)).prod μ := by
    change (S.prod μ).map (Prod.map (frestrictLe n) id) = _
    simpa only [Measure.map_id] using
      (Measure.map_prod_map S μ (measurable_frestrictLe n) measurable_id).symm
  unfold pscAssembledLaw
  rw [Measure.map_apply measurable_tscAssemble
    (measurableSet_tscStrictOutsideSelectionEvent u hB),
    tscStrictOutsideSelectionEvent_prefix u n hu B]
  change (P.prod μ) (f ⁻¹' C) =
    ∫⁻ z in f ⁻¹' C, pscPrefixWeight h x u.length
      (fun j => tscMarkedIncrement (z.1 j)) ∂T.prod μ
  have hw : Measurable (fun η : TscStrictHistory n × ReproductionField =>
      pscHistoryWeight D x n η.1) :=
    (measurable_pscHistoryWeight D x n).comp measurable_fst
  rw [← Measure.map_apply hf hC, hmap, psc_prefix_density D hx n,
    prod_withDensity_left (measurable_pscHistoryWeight D x n),
    withDensity_apply _ hC, ← hmap, Measure.restrict_map hf hC,
    lintegral_map hw hf]
  apply lintegral_congr
  intro z
  rw [hu]
  exact pscHistoryWeight_prefix D x n z.1

private theorem psc_tiltedLaw_outside_selected_measure (hI : exponentialIntensity R ρ = 1)
    (x : ℝ) (u : Address) :
    let E : Set CriticalMarkedField := {m | criticalSpineAddress m.2 u.length = u}
    ((tscTiltedLaw R ρ hI).restrict E).map (tscOutsideField u ∘ Prod.fst) =
      ((fieldLaw R).withDensity
        (fun ω => tscVertexWeight ρ x u.length ω u)).map (tscOutsideField u) := by
  intro E
  refine Measure.ext fun B hB => ?_
  have hout := measurable_tscOutsideField u
  rw [Measure.map_apply (hout.comp measurable_fst) hB,
    Measure.restrict_apply ((hout.comp measurable_fst) hB),
    Measure.map_apply hout hB, withDensity_apply _ (hout hB)]
  exact tsc_tiltedLaw_selection_outside hI x u B hB

private theorem psc_outside_raw (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) (u : Address) (n : ℕ)
    (hu : u.length = n + 1) (B : Set (TscOutside u → Reproduction)) (hB : MeasurableSet B) :
    pscAssembledLaw R ρ hI h hh x (tscStrictOutsideSelectionEvent u B) =
      ∫⁻ ω in tscOutsideField u ⁻¹' B,
        tscVertexWeight ρ x u.length ω u * pscFieldRatio h x u ω ∂fieldLaw R := by
  let _ := tscMarkedStepLaw_probability hI
  let μ := fieldLaw R
  let T := (Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod μ
  let E : Set CriticalMarkedField := {m | criticalSpineAddress m.2 u.length = u}
  let g : CriticalMarkedField → TscOutside u → Reproduction := tscOutsideField u ∘ Prod.fst
  let w := pscFieldRatio h x u ∘ tscExtendOutside u
  have hg : Measurable g := (measurable_tscOutsideField u).comp measurable_fst
  have hw : Measurable w :=
    (measurable_pscFieldRatio hh.1 x u).comp (measurable_tscExtendOutside u)
  let F := tscStrictOutsideSelectionEvent u B
  have hF : MeasurableSet F := measurableSet_tscStrictOutsideSelectionEvent u hB
  calc
    _ = ∫⁻ z in tscAssemble ⁻¹' F,
        pscPrefixWeight h x u.length (fun j => tscMarkedIncrement (z.1 j)) ∂T :=
      psc_outsideSelection_prefixWeight hI hh hx u n hu B hB
    _ = ∫⁻ z in tscAssemble ⁻¹' F, (w ∘ g) (tscAssemble z) ∂T := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurable_tscAssemble hF)] with z hz
      have he : criticalSpineAddress (fun j => (z.1 j).2) u.length = u := hz.2
      exact (pscFieldRatio_assemble h z he).symm.trans
        (pscFieldRatio_extendOutside h x u (tscAssemble z).1).symm
    _ = ∫⁻ m in F, (w ∘ g) m ∂tscTiltedLaw R ρ hI := by
      rw [tscTiltedLaw, Measure.restrict_map measurable_tscAssemble hF,
        lintegral_map (hw.comp hg) measurable_tscAssemble]
    _ = ∫⁻ b in B, w b ∂((tscTiltedLaw R ρ hI).restrict E).map g := by
      have hF' : F = g ⁻¹' B ∩ E := rfl
      rw [hF', ← Measure.restrict_restrict (hg hB), Measure.restrict_map hg hB,
        lintegral_map hw hg]
      rfl
    _ = ∫⁻ b in B, w b ∂(μ.withDensity
          (fun ω => tscVertexWeight ρ x u.length ω u)).map (tscOutsideField u) := by
      rw [psc_tiltedLaw_outside_selected_measure hI x u]
    _ = _ := by
      rw [Measure.restrict_map (measurable_tscOutsideField u) hB,
        lintegral_map hw (measurable_tscOutsideField u), restrict_withDensity
          (measurable_tscOutsideField u hB)]
      have hTilt : Measurable (fun ω => tscVertexWeight ρ x u.length ω u) := by
        unfold tscVertexWeight
        apply Measurable.ite
        · simpa using (measurableSet_present u).preimage measurable_tree
        · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul ((measurable_position x u).sub_const x)))
        · exact measurable_const
      have hW : Measurable (fun ω => w (tscOutsideField u ω)) :=
        hw.comp (measurable_tscOutsideField u)
      rw [lintegral_withDensity_eq_lintegral_mul _ hTilt hW]
      exact lintegral_congr fun ω => congrArg (_ * ·) (pscFieldRatio_extendOutside h x u ω)

private theorem psc_tilt_mul_fieldRatio {h : ℝ → ℝ} (hpos : ∀ y, 0 ≤ y → 0 < h y) {x : ℝ}
    (hx : 0 ≤ x) (u : Address) (ω : ReproductionField) :
    tscVertexWeight ρ x u.length ω u * pscFieldRatio h x u ω =
      (ENNReal.ofReal (pscStartWeight ρ h x))⁻¹ *
        ENNReal.ofReal (pscVertexWeight ρ h x ω u) := by
  by_cases hp : Present (tree ω) u
  · by_cases hs : SurvivesAt x ω u
    · have hy : 0 ≤ position x ω u := by
        have h0 := hs ⟨u.length, Nat.lt_succ_self _⟩
        simpa only [List.take_of_length_le le_rfl] using h0
      have hRx := hpos x hx
      have hreal : Real.exp (ρ * (position x ω u - x)) * (h (position x ω u) / h x) =
          (h x * Real.exp (ρ * x))⁻¹ *
            (h (position x ω u) * Real.exp (ρ * position x ω u)) := by
        rw [mul_sub, Real.exp_sub]
        ring
      rw [tscVertexWeight, ite_eq_left ⟨rfl, hp⟩, pscFieldRatio, ite_eq_left hs, pscVertexWeight,
        ite_eq_left ⟨hp, hs⟩, pscStartWeight, ite_eq_left hx, pscStartWeight, ite_eq_left hy,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_inv_of_pos (mul_pos hRx (Real.exp_pos _)),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hRx.le (Real.exp_nonneg _))), hreal]
    · rw [pscFieldRatio, ite_eq_right hs, pscVertexWeight, ite_eq_right (fun hc => hs hc.2),
        ENNReal.ofReal_zero, mul_zero, mul_zero]
  · rw [tscVertexWeight, ite_eq_right (fun hc => hp hc.2), pscVertexWeight,
      ite_eq_right (fun hc => hp hc.1), ENNReal.ofReal_zero, mul_zero, zero_mul]

private theorem psc_selection_outside (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) (u : Address)
    (B : Set (TscOutside u → Reproduction)) (hB : MeasurableSet B) :
    pscAssembledLaw R ρ hI h hh x (tscStrictOutsideSelectionEvent u B) =
      ∫⁻ ω in tscOutsideField u ⁻¹' B,
        (ENNReal.ofReal (pscStartWeight ρ h x))⁻¹ *
          ENNReal.ofReal (pscVertexWeight ρ h x ω u) ∂fieldLaw R := by
  cases u with
  | nil =>
    let _ := pscAssembledLaw_probability hI hh x
    let b : TscOutside ([] : Address) → Reproduction := tscOutsideField [] criticalEmptyField
    have hb (ω : ReproductionField) : tscOutsideField [] ω = b := by
      funext v
      exact (v.property List.nil_prefix).elim
    have hW : (fun ω : ReproductionField =>
        (ENNReal.ofReal (pscStartWeight ρ h x))⁻¹ *
          ENNReal.ofReal (pscVertexWeight ρ h x ω [])) = 1 := by
      funext ω
      have hne := (ENNReal.ofReal_pos.2 (psc_startWeight_pos (ρ := ρ) hh.2.2.1 hx)).ne'
      have hv : pscVertexWeight ρ h x ω [] = pscStartWeight ρ h x := by
        rw [pscVertexWeight, ite_eq_left ⟨present_nil _, (survivesAt_nil_iff x ω).mpr hx⟩,
          position_nil]
      rw [hv, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, Pi.one_apply]
    rw [hW]
    by_cases hbB : b ∈ B
    · have hpre : tscOutsideField ([] : Address) ⁻¹' B = Set.univ := by
        ext ω
        change tscOutsideField [] ω ∈ B ↔ True
        simpa only [hb] using iff_true_intro hbB
      rw [hpre]
      simp [tscStrictOutsideSelectionEvent, hb, hbB, criticalSpineAddress, Pi.one_def]
    · have hpre : tscOutsideField ([] : Address) ⁻¹' B = ∅ := by
        ext ω
        change tscOutsideField [] ω ∈ B ↔ False
        simpa only [hb] using iff_false_intro hbB
      rw [hpre]
      simp [tscStrictOutsideSelectionEvent, hb, hbB, criticalSpineAddress]
  | cons j u =>
    rw [psc_outside_raw hI hh hx (j :: u) u.length List.length_cons B hB]
    exact lintegral_congr fun ω => psc_tilt_mul_fieldRatio hh.2.2.1 hx (j :: u) ω

/-- Generation selection of the assembled law has the normalized killed vertex weight. -/
private theorem psc_generation_selection (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    pscAssembledLaw R ρ hI h hh x {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, pscSelectionWeight ρ h x n ω u ∂fieldLaw R := by
  by_cases hu : u.length = n
  · subst n
    obtain ⟨B, hB, rfl⟩ := hA
    let g := criticalGenerationRestriction u.length ∘ tscExtendOutside u
    have hg : Measurable g := (measurable_tscGenerationRestriction u.length).comp
      (measurable_tscExtendOutside u)
    have hpre : tscOutsideField u ⁻¹' (g ⁻¹' B) =
        criticalGenerationRestriction u.length ⁻¹' B := by
      ext ω
      change criticalGenerationRestriction u.length
        (tscExtendOutside u (tscOutsideField u ω)) ∈ B ↔ _
      rw [tsc_generationRestriction_extendOutside]
      rfl
    have hsel := psc_selection_outside hI hh hx u (g ⁻¹' B) (hg hB)
    simp only [tscStrictOutsideSelectionEvent, ← Set.mem_preimage (f := tscOutsideField u),
      hpre] at hsel
    have hW : (fun ω => pscSelectionWeight ρ h x u.length ω u) = fun ω =>
        (ENNReal.ofReal (pscStartWeight ρ h x))⁻¹ *
          ENNReal.ofReal (pscVertexWeight ρ h x ω u) := by
      funext ω
      rw [pscSelectionWeight, ite_eq_left rfl]
    rw [hW]
    exact hsel
  · have hset : {m : CriticalMarkedField |
        m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hm⟩
      exact hu (hm ▸ length_criticalSpineAddress m.2 n)
    simp [hset, hu, pscSelectionWeight]

/-- The field marginal of the assembled law has the generation density. -/
private theorem psc_generation_density (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    criticalMarkedGenerationMeasure (pscAssembledLaw R ρ hI h hh x) n =
      (originalGenerationMeasure R n).withDensity (pscGenerationDensity ρ h x n) := by
  rw [tsc_markedGenerationMeasure_eq]
  have hle := criticalGenerationMeasurableSpace_le n
  refine @Measure.ext ReproductionField (criticalGenerationMeasurableSpace n) _ _
    (fun A hA => ?_)
  have hA' := hle A hA
  let E (u : Address) : Set CriticalMarkedField :=
    {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u}
  have hE (u : Address) : MeasurableSet (E u) :=
    (measurable_fst hA').inter (measurableSet_eq_fun
      ((measurable_tscSpineAddress n).comp measurable_snd) measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun m hi hj => hij ?_
    exact hi.2.symm.trans hj.2
  have hcover : Prod.fst ⁻¹' A = ⋃ u, E u := by
    ext m
    simp [E]
  have hW (u : Address) : Measurable (fun ω => pscSelectionWeight ρ h x n ω u) :=
    measurable_const.mul (Measurable.ite (MeasurableSet.const _)
      (ENNReal.measurable_ofReal.comp (measurable_pscVertexWeight hh.1 x u)) measurable_const)
  change (((pscAssembledLaw R ρ hI h hh x).map Prod.fst).trim hle) A =
    ((fieldLaw R).trim hle).withDensity (pscGenerationDensity ρ h x n) A
  rw [trim_measurableSet_eq hle hA, Measure.map_apply measurable_fst hA',
    hcover, measure_iUnion hdis hE, withDensity_apply _ hA,
    setLIntegral_trim hle (psc_measurable_generationDensity hh.1 x n) hA]
  have hsum (ω : ReproductionField) : pscGenerationDensity ρ h x n ω =
      ∑' u, pscSelectionWeight ρ h x n ω u := by
    unfold pscGenerationDensity pscSelectionWeight
    rw [ENNReal.tsum_mul_left]
  simp_rw [hsum]
  rw [lintegral_tsum (fun u => (hW u).aemeasurable)]
  exact tsum_congr fun u => psc_generation_selection hI hh hx n u A hA

/-! ### The selected ray and crossing -/

private theorem ae_pscAssembledLaw_ray (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂pscAssembledLaw R ρ hI h hh x,
      (∀ n, Present (tree m.1) (criticalSpineAddress m.2 n)) ∧
        ∀ n, 0 ≤ criticalMarkedPosition x m n := by
  let D := pscMarkedData R ρ hI h hh
  let _ := pscSequenceLaw_probability D x
  have hset : MeasurableSet {m : CriticalMarkedField |
      (∀ n, Present (tree m.1) (criticalSpineAddress m.2 n)) ∧
        ∀ n, 0 ≤ criticalMarkedPosition x m n} := by
    have h2 : MeasurableSet {m : CriticalMarkedField | ∀ n, 0 ≤ criticalMarkedPosition x m n} := by
      rw [show {m : CriticalMarkedField | ∀ n, 0 ≤ criticalMarkedPosition x m n} =
        ⋂ n : ℕ, {m | 0 ≤ criticalMarkedPosition x m n} by ext m; simp]
      exact MeasurableSet.iInter fun n =>
        measurableSet_le measurable_const (measurable_tscMarkedPosition x n)
    exact measurableSet_tscRay.inter h2
  rw [pscAssembledLaw, ae_map_iff measurable_tscAssemble.aemeasurable hset]
  let hp := (measurePreserving_fst (μ := pscSequenceLaw D x)
    (ν := fieldLaw R)).quasiMeasurePreserving
  have hvalid := ae_pscSequenceLaw_step D hx measurableSet_tscValidMarkedStep
    (ae_tscMarkedStepLaw_valid (R := R) (ρ := ρ))
  filter_upwards [hp.ae hvalid, hp.ae (ae_pscSequenceLaw_nonnegative D hx)] with z hv hn
  refine ⟨tsc_present_spine z.1 hv z.2, fun n => ?_⟩
  have he := tsc_position_spine x z.1 z.2 n
  change 0 ≤ position x (tscSpinalField z.1 z.2) (criticalSpineAddress (fun k => (z.1 k).2) n)
  rw [he]
  exact hn n

private theorem ae_pscAssembledLaw_crossing (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂pscAssembledLaw R ρ hI h hh x, ∃ n, L < criticalMarkedPosition x m n := by
  let D := pscMarkedData R ρ hI h hh
  let _ := pscSequenceLaw_probability D x
  let _ : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
  have hlaw : D.ν.map D.inc = tiltedStepLaw R ρ := tscMarkedStepLaw_map_increment hI
  have hseq := ae_pscSequence_crossing D hlaw hx (hh.2.2.2.2 L) (hCross hxL.le)
  have hset : MeasurableSet {m : CriticalMarkedField | ∃ n, L < criticalMarkedPosition x m n} := by
    rw [show {m : CriticalMarkedField | ∃ n, L < criticalMarkedPosition x m n} =
      ⋃ n : ℕ, {m | L < criticalMarkedPosition x m n} by ext m; simp]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_tscMarkedPosition x n)
  rw [pscAssembledLaw, ae_map_iff measurable_tscAssemble.aemeasurable hset]
  let hp := (measurePreserving_fst (μ := pscSequenceLaw D x)
    (ν := fieldLaw R)).quasiMeasurePreserving
  filter_upwards [hp.ae hseq] with z hz
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, ?_⟩
  have he := tsc_position_spine x z.1 z.2 n
  change L < position x (tscSpinalField z.1 z.2) (criticalSpineAddress (fun k => (z.1 k).2) n)
  rw [he]
  exact hn

/-! ### Observation determination -/

private theorem psc_isProbabilityMeasure_of_selection {h : ℝ → ℝ}
    (hpos : ∀ y, 0 ≤ y → 0 < h y) {x : ℝ} (hx : 0 ≤ x) (Q : Measure CriticalMarkedField)
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, pscSelectionWeight ρ h x n ω u ∂fieldLaw R) :
    IsProbabilityMeasure Q := by
  refine ⟨?_⟩
  have h0 := hsel 0 [] Set.univ (@MeasurableSet.univ _ (criticalGenerationMeasurableSpace 0))
  have hset : {m : CriticalMarkedField | m.1 ∈ Set.univ ∧ criticalSpineAddress m.2 0 = []} =
      Set.univ := by
    ext m
    simp [criticalSpineAddress]
  rw [hset] at h0
  rw [h0, Measure.restrict_univ]
  have hne := (ENNReal.ofReal_pos.2 (psc_startWeight_pos (ρ := ρ) hpos hx)).ne'
  have hW : (fun ω => pscSelectionWeight ρ h x 0 ω []) = fun _ => 1 := by
    funext ω
    rw [pscSelectionWeight, ite_eq_left List.length_nil, pscVertexWeight,
      ite_eq_left ⟨present_nil _, (survivesAt_nil_iff x ω).mpr hx⟩, position_nil,
      ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top]
  rw [hW, lintegral_const, measure_univ, one_mul]

/-- Generation selection with the positive weight determines the observation law. -/
private theorem psc_observation_eq (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure CriticalMarkedField)
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, pscSelectionWeight ρ h x n ω u ∂fieldLaw R) :
    Q.map criticalMarkedObservation =
      (pscAssembledLaw R ρ hI h hh x).map criticalMarkedObservation := by
  let _ : IsProbabilityMeasure Q := psc_isProbabilityMeasure_of_selection hh.2.2.1 hx Q hsel
  let _ := pscAssembledLaw_probability hI hh x
  exact tscObservationLaw_eq (pscSelectionWeight ρ h x) hsel (psc_generation_selection hI hh hx)

/-- A law with the assembled observation law has the Doob increments. -/
private theorem psc_increments_of_observation (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hobs : Q.map criticalMarkedObservation =
      (pscAssembledLaw R ρ hI h hh x).map criticalMarkedObservation) :
    Q.map (criticalMarkedIncrements x) = pscIncrements (pscMarkedData R ρ hI h hh) x := by
  let D := pscMarkedData R ρ hI h hh
  let f (m : CriticalMarkedField) (n : ℕ) := criticalMarkedPosition x m n
  let d (s : ℕ → ℝ) (n : ℕ) := s (n + 1) - s n
  have hf : Measurable f := measurable_tscMarkedPositions x
  have hd : Measurable d := Measurable.of_eval fun n =>
    (measurable_pi_apply (n + 1)).sub (measurable_pi_apply n)
  change Q.map (d ∘ f) = _
  rw [← Measure.map_map hd hf,
    tsc_map_positions_of_observation x Q _ hQ
      ((ae_pscAssembledLaw_ray hI hh hx).mono fun _ hm => hm.1) hobs,
    Measure.map_map hd hf, pscAssembledLaw,
    Measure.map_map (hd.comp hf) measurable_tscAssemble]
  have hcomp : (d ∘ f) ∘ tscAssemble = pscIncrementSeq D ∘ Prod.fst := by
    funext z n
    change position x (tscSpinalField z.1 z.2)
        (criticalSpineAddress (fun k => (z.1 k).2) (n + 1)) -
        position x (tscSpinalField z.1 z.2)
          (criticalSpineAddress (fun k => (z.1 k).2) n) = tscMarkedIncrement (z.1 n)
    rw [tsc_position_spine, tsc_position_spine, walkPositions_succ, add_sub_cancel_left]
  let _ := pscSequenceLaw_probability D x
  rw [hcomp, ← Measure.map_map (measurable_pscIncrementSeq D) measurable_fst,
    (measurePreserving_fst (μ := pscSequenceLaw D x) (ν := fieldLaw R)).map_eq]
  rfl

/-- A law with the assembled observation law crosses every level above the start. -/
private theorem psc_crossing_of_observation (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) (Q : Measure CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hobs : Q.map criticalMarkedObservation =
      (pscAssembledLaw R ρ hI h hh x).map criticalMarkedObservation) :
    ∀ᵐ m ∂Q, ∃ n, L < criticalMarkedPosition x m n := by
  have hpos := measurable_tscMarkedPositions x
  have hset : MeasurableSet {S : ℕ → ℝ | ∃ n, L < S n} := by
    rw [show {S : ℕ → ℝ | ∃ n, L < S n} = ⋃ n : ℕ, {S | L < S n} by ext S; simp]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_pi_apply n)
  have hmap := tsc_map_positions_of_observation x Q (pscAssembledLaw R ρ hI h hh x) hQ
    ((ae_pscAssembledLaw_ray hI hh hx).mono fun _ hm => hm.1) hobs
  rw [← ae_map_iff hpos.aemeasurable hset, hmap, ae_map_iff hpos.aemeasurable hset]
  exact ae_pscAssembledLaw_crossing hI hh hCross hx hxL

/-- Raw off-spine attachment for the assembled positive law needs no crossing hypothesis. -/
private theorem psc_assembled_offSpine_attach (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (L x : ℝ) :
    (pscAssembledLaw R ρ hI h hh x).map (fun m =>
        (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      ((pscAssembledLaw R ρ hI h hh x).map (criticalStoppedSpineData L x)).bind
        (offSpineAttachLaw R) :=
  tsc_assembled_offSpine_attach (R := R) L x (pscSequenceLaw (pscMarkedData R ρ hI h hh) x)

end BGW.BranchingRandomWalk
