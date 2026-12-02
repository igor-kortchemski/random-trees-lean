/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxCut
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxLocality
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxMarkedMean
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRenewal
import Mathlib.Probability.Independence.Integration

/-!
# Scores of the marked daughters at a finite observation horizon
-/

@[expose] public section

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- Reproduction and the characteristic path at one address. -/
abbrev CharacteristicMark := Reproduction × (ℝ → ℝ)

/-- The complete field of marked litters. -/
abbrev CharacteristicField := Address → CharacteristicMark

/-- The characteristic score in the raw field using a jointly measurable mark evaluation.
The real `tsum` defaults to zero for a nonsummable family. -/
def fieldCharacteristicScore (E : ℝ × (ℝ → ℝ) → ℝ) (a : ℝ)
    (x : CharacteristicField) : ℝ :=
  let r : ReproductionField := fun u => (x u).1
  Real.exp (-a) * ∑' u : Address, (cutPast a r).indicator
    (fun v => E (a - position 0 r v, (x v).2)) u

/-- The score is jointly measurable in the age and the field. -/
theorem measurable_fieldCharacteristicScore {E : ℝ × (ℝ → ℝ) → ℝ}
    (hE : Measurable E) :
    Measurable (fun p : ℝ × CharacteristicField => fieldCharacteristicScore E p.1 p.2) := by
  refine measurable_fst.neg.exp.mul (Measurable.tsum fun u => ?_)
  let r (p : ℝ × CharacteristicField) : ReproductionField := fun v => (p.2 v).1
  have hr : Measurable r := Measurable.of_eval fun v =>
    measurable_fst.comp ((measurable_pi_apply v).comp measurable_snd)
  have hm := hE.comp ((measurable_fst.sub ((measurable_position 0 u).comp hr)).prodMk
    (measurable_snd.comp ((measurable_pi_apply u).comp measurable_snd)))
  exact hm.indicator ((measurableSet_mem_cutPast_joint u).preimage (measurable_fst.prodMk hr))

/-- A score uses only the litters and paths of individuals born through its observation cut. -/
theorem fieldCharacteristicScore_congr (E : ℝ × (ℝ → ℝ) → ℝ) {a : ℝ}
    {x y : CharacteristicField}
    (h : ∀ u ∈ cutPast a (fun v => (x v).1), x u = y u) :
    fieldCharacteristicScore E a x = fieldCharacteristicScore E a y := by
  obtain ⟨hp, _, ht⟩ := cut_congr (fun u hu => congrArg Prod.fst (h u hu))
  dsimp only [fieldCharacteristicScore]
  apply congrArg (Real.exp (-a) * ·)
  apply tsum_congr
  intro u
  rw [← hp]
  by_cases hu : u ∈ cutPast a (fun v => (x v).1)
  · rw [indicator_of_mem hu, indicator_of_mem hu, ht u (Or.inl hu), h u hu]
  · rw [indicator_of_notMem hu, indicator_of_notMem hu]

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

/-- The full marked reproduction data of a realization. -/
def characteristicField (χ : AddressedReproduction.Characteristic Ω) (ω : Ω) :
    CharacteristicField := fun u => (M.reproduction u ω, χ ω u)

/-- Under regularity the field map is measurable. -/
theorem measurable_characteristicField (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) : Measurable (characteristicField M χ) :=
  Measurable.of_eval ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1

/-- The field law is the product of the common marked litter law. -/
theorem map_characteristicField (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) :
    M.law.map (characteristicField M χ) =
      Measure.infinitePi (fun _ : Address =>
        M.law.map (fun ω => characteristicField M χ ω [])) := by
  have h := (regularCharacteristic_iff M χ).mp hχ
  unfold characteristicField
  rw [h.2.2.2.2.1.map_fun_eq_infinitePi_map h.2.2.2.1]
  exact congrArg Measure.infinitePi (funext ((sameJointLaw_iff M χ).mp h.2.2.2.2.2.1))

/-- The discounted population mean as a function of the daughter age. If the characteristic
sum is not Bochner integrable, the integral defaults to zero. -/
def discountedCharacteristicMean (χ : AddressedReproduction.Characteristic Ω) (a : ℝ) : ℝ :=
  Real.exp (-a) * ∫ ω, M.characteristicSum χ a ω ∂M.law

/-- The mean is jointly measurable in time. -/
theorem measurable_discountedCharacteristicMean [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) :
    Measurable (discountedCharacteristicMean M χ) := by
  have h := (regularCharacteristic_iff M χ).mp hχ
  have hr : Measurable (fun (ω : Ω) (v : Address) => M.reproduction v ω) :=
    Measurable.of_eval fun v => measurable_fst.comp (h.2.2.2.1 v)
  have hsum : Measurable (fun p : ℝ × Ω => M.characteristicSum χ p.1 p.2) := by
    simp_rw [M.characteristicSum_eq]
    apply Measurable.tsum
    intro u
    have hu : Measurable (fun p : ℝ × Ω => M.birthTime p.2 u) :=
      (measurable_birthData M (fun v => measurable_fst.comp (h.2.2.2.1 v)) u).snd.comp
        measurable_snd
    have hp : MeasurableSet {p : ℝ × Ω | Present (M.tree p.2) u} := by
      simp_rw [M.tree_eq]
      exact (((measurableSet_present u).preimage measurable_tree).preimage hr).preimage
        measurable_snd
    exact ((h.2.2.1 u).comp (measurable_snd.prodMk (measurable_fst.sub hu))).ite
      hp measurable_const
  exact measurable_id.neg.exp.mul
    (hsum.stronglyMeasurable.integral_prod_right (ν := M.law)).measurable

/-- At a fixed observation time, measurable evaluations agree with the daughter sums at
all addresses. The relative age inside a daughter is the absolute age of the same individual. -/
theorem ae_fieldCharacteristicScore_daughter (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) (hpos : M.PositiveBirths)
    (E : ℝ × (ℝ → ℝ) → ℝ)
    (hEval : ∀ (u : Address) (A : Ω → ℝ), Measurable A →
      IndepFun A (fun ω => χ ω u) M.law →
        ∀ᵐ ω ∂M.law, E (A ω, χ ω u) = χ ω u (A ω)) (s : ℝ) :
    ∀ᵐ ω ∂M.law, ∀ u : Address,
      fieldCharacteristicScore E (s - M.birthTime ω u)
          (fun v => characteristicField M χ ω (u ++ v)) =
        Real.exp (-(s - M.birthTime ω u)) * daughterSum M χ u (s - M.birthTime ω u) ω := by
  have h := (regularCharacteristic_iff M χ).mp hχ
  have hr (v : Address) := measurable_fst.comp (h.2.2.2.1 v)
  have heval (v : Address) := hEval v (fun ω => s - M.birthTime ω v)
    (measurable_const.sub (measurable_birthData M hr v).snd)
    ((indepFun_birthData_characteristic M χ hχ v).comp
      (measurable_const.sub measurable_snd) measurable_id)
  filter_upwards [ae_all_iff.2 heval, (positiveBirths_iff M).mp hpos] with ω hω hp u
  let r : ReproductionField := fun v => M.reproduction (u ++ v) ω
  let a := s - M.birthTime ω u
  have hd (v : Address) : a - position 0 r v = s - M.birthTime ω (u ++ v) := by
    have he : criticalDescendantField (fun w => M.reproduction w ω) u = r :=
      funext fun w => criticalDescendantField_apply _ u w
    rw [M.birthTime_eq, descendant_position, he, ← M.birthTime_eq, ← sub_sub]
  have hc := cutPast_eq_bornBy (daughterReproduction M u) a ω (fun v i => hp (u ++ v) i)
  change cutPast a r = _ at hc
  change Real.exp (-a) * (∑' v, (cutPast a r).indicator
      (fun w => E (a - position 0 r w, χ ω (u ++ w))) v) = _
  congr 1
  unfold daughterSum
  apply tsum_congr
  intro v
  have he : E (a - position 0 r v, χ ω (u ++ v)) =
      χ ω (u ++ v) (a - position 0 r v) := by
    rw [hd, hω]
  have hv' : v ∈ cutPast a r ↔ Present (tree r) v ∧ position 0 r v ≤ a := by
    rw [hc]
    simp only [bornBy, mem_ofPred_eq, AddressedReproduction.tree_eq,
      AddressedReproduction.birthTime_eq]
    rfl
  by_cases hv : Present (tree r) v
  · by_cases ht : position 0 r v ≤ a
    · rw [indicator_of_mem (hv'.2 ⟨hv, ht⟩)]
      simpa only [r, hv, ite_true] using he
    · rw [indicator_of_notMem (fun h => ht (hv'.1 h).2)]
      have hz : χ ω (u ++ v) (a - position 0 r v) = 0 :=
        h.2.1 ω _ _ (sub_neg.mpr (lt_of_not_ge ht))
      simpa only [r, hv, ite_true] using hz.symm
  · rw [indicator_of_notMem (fun h => hv (hv'.1 h).1)]
    simp only [r, hv, ite_false]

/-- The expected measurable score is the discounted characteristic mean. -/
theorem integral_fieldCharacteristicScore (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) (hpos : M.PositiveBirths)
    (E : ℝ × (ℝ → ℝ) → ℝ) (hE : Measurable E)
    (hEval : ∀ (u : Address) (A : Ω → ℝ), Measurable A →
      IndepFun A (fun ω => χ ω u) M.law →
        ∀ᵐ ω ∂M.law, E (A ω, χ ω u) = χ ω u (A ω)) (a : ℝ) :
    (∫ x, fieldCharacteristicScore E a x ∂(M.law.map (characteristicField M χ))) =
      discountedCharacteristicMean M χ a := by
  have hm : Measurable (fieldCharacteristicScore E a) :=
    (measurable_fieldCharacteristicScore hE).comp (measurable_const.prodMk measurable_id)
  rw [integral_map (measurable_characteristicField M χ hχ).aemeasurable
    hm.aestronglyMeasurable, discountedCharacteristicMean, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_fieldCharacteristicScore_daughter M χ hχ hpos E hEval a] with ω hω
  simpa [M.birthTime_eq, daughterSum, M.characteristicSum_eq, M.tree_eq] using hω []

/-- The undiscounted envelope is the sum of the local envelopes through the horizon. -/
def fieldCharacteristicEnvelope (V : (ℝ → ℝ) → ℝ) (L : ℝ) (x : CharacteristicField) : ℝ≥0∞ :=
  ∑' u : Address, (cutPast L (fun v => (x v).1)).indicator
    (fun v => ENNReal.ofReal (V (x v).2)) u

/-- The finite-horizon envelope is measurable. -/
theorem measurable_fieldCharacteristicEnvelope {V : (ℝ → ℝ) → ℝ}
    (hV : Measurable V) (L : ℝ) : Measurable (fieldCharacteristicEnvelope V L) :=
  Measurable.tsum fun u =>
    (hV.comp (measurable_snd.comp (measurable_pi_apply u))).ennreal_ofReal.indicator
      ((measurableSet_mem_cutPast L u).preimage (Measurable.of_eval fun v =>
        measurable_fst.comp (measurable_pi_apply v)))

/-- The envelope has finite expectation by independence of birth data and the
individual mark, and the geometric estimate for the number of births. -/
theorem lintegral_fieldCharacteristicEnvelope_ne_top [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths) (hmalth : M.MalthusianOne)
    {V : (ℝ → ℝ) → ℝ} (hV : Measurable V) (hVn : ∀ f, 0 ≤ V f)
    (hVi : Integrable (fun ω => V (χ ω [])) M.law)
    (L : ℝ) :
    (∫⁻ x, fieldCharacteristicEnvelope V L x ∂(M.law.map (characteristicField M χ))) ≠ ⊤ := by
  have h := (regularCharacteristic_iff M χ).mp hχ
  have hr (u : Address) := measurable_fst.comp (h.2.2.2.1 u)
  let a (u : Address) (ω : Ω) : ℝ≥0∞ := (bornBy M L ω).indicator (fun _ => 1) u
  let b (u : Address) (ω : Ω) := ENNReal.ofReal (V (χ ω u))
  let f (p : Bool × ℝ) : ℝ≥0∞ := if p.1 = true ∧ p.2 ≤ L then 1 else 0
  have hf : Measurable f := measurable_const.ite
    ((measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)) measurable_const
  have hea (u : Address) : a u = f ∘
      (fun ω => (if Present (M.tree ω) u then true else false, M.birthTime ω u)) := by
    funext ω
    by_cases hu : Present (M.tree ω) u <;> simp [a, f, bornBy, indicator, hu]
  have ha (u : Address) : Measurable (a u) := by
    rw [hea]
    exact hf.comp (measurable_birthData M hr u)
  have hb (u : Address) : Measurable (b u) :=
    (hV.comp (measurable_snd.comp (h.2.2.2.1 u))).ennreal_ofReal
  have hi (u : Address) : IndepFun (a u) (b u) M.law := by
    rw [hea]
    exact (indepFun_birthData_characteristic M χ hχ u).comp hf hV.ennreal_ofReal
  have hs (u : Address) : (∫⁻ ω, b u ω ∂M.law) = ∫⁻ ω, b [] ω ∂M.law := by
    let B (x : CharacteristicMark) := ENNReal.ofReal (V x.2)
    have hB : Measurable B := (hV.comp measurable_snd).ennreal_ofReal
    change (∫⁻ ω, B (M.reproduction u ω, χ ω u) ∂M.law) = _
    rw [← lintegral_map hB (h.2.2.2.1 u), (sameJointLaw_iff M χ).mp h.2.2.2.2.2.1 u,
      lintegral_map hB (h.2.2.2.1 [])]
  rw [lintegral_map (measurable_fieldCharacteristicEnvelope hV L)
    (measurable_characteristicField M χ hχ)]
  have he : (fun ω => fieldCharacteristicEnvelope V L (characteristicField M χ ω)) =ᵐ[M.law]
      fun ω => ∑' u : Address, a u ω * b u ω := by
    filter_upwards [(positiveBirths_iff M).mp hpos] with ω hp
    unfold fieldCharacteristicEnvelope
    rw [show (fun v => (characteristicField M χ ω v).1) = (fun v => M.reproduction v ω) from rfl,
      cutPast_eq_bornBy M L ω hp]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ bornBy M L ω <;> simp [a, b, characteristicField, hu]
  rw [lintegral_congr_ae he]
  change (∫⁻ ω, ∑' u : Address, (a u * b u) ω ∂M.law) ≠ ⊤
  rw [lintegral_tsum (fun u => ((ha u).mul (hb u)).aemeasurable)]
  simp_rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (ha _) (hb _) (hi _), hs]
  rw [ENNReal.tsum_mul_right, ← lintegral_tsum (fun u => (ha u).aemeasurable)]
  change (∫⁻ ω, ∑' u : Address, a u ω ∂M.law) * (∫⁻ ω, b [] ω ∂M.law) ≠ ⊤
  simp_rw [show (fun ω => ∑' u : Address, a u ω) = M.totalBirths L from
    funext fun ω => (M.totalBirths_eq L ω).symm]
  exact ENNReal.mul_ne_top (lintegral_totalBirths_ne_top_of_regular M hint hpos hmalth χ hχ L)
    ((lintegral_ofReal_ne_top_iff_integrable hVi.aestronglyMeasurable
      (ae_of_all _ fun _ => hVn _)).mpr hVi)

/-- At ages at most the horizon, the clipped mark evaluations obey the envelope. -/
theorem fieldCharacteristicScore_le_envelope {E : ℝ × (ℝ → ℝ) → ℝ}
    {V : (ℝ → ℝ) → ℝ} (hE : ∀ p, 0 ≤ E p) (hEV : ∀ p, E p ≤ V p.2)
    {a L : ℝ} (ha : a ≤ L) {x : CharacteristicField}
    (hfin : fieldCharacteristicEnvelope V L x ≠ ⊤) :
    0 ≤ fieldCharacteristicScore E a x ∧
      fieldCharacteristicScore E a x ≤ (fieldCharacteristicEnvelope V L x).toReal := by
  let r : ReproductionField := fun v => (x v).1
  let f (u : Address) := (cutPast a r).indicator (fun v => E (a - position 0 r v, (x v).2)) u
  let g (u : Address) := (cutPast L r).indicator (fun v => ENNReal.ofReal (V (x v).2)) u
  have hV (p : ℝ → ℝ) : 0 ≤ V p := (hE (0, p)).trans (hEV (0, p))
  have hf (u : Address) : 0 ≤ f u := indicator_nonneg (fun _ _ => hE _) u
  have hfg (u : Address) : f u ≤ (g u).toReal := by
    by_cases hu : u ∈ cutPast a r
    · have hu' : u ∈ cutPast L r := ⟨hu.1, fun v hv => (hu.2 v hv).trans ha⟩
      simpa [f, g, hu, hu', ENNReal.toReal_ofReal (hV (x u).2)] using
        hEV (a - position 0 r u, (x u).2)
    · simp [f, hu, ENNReal.toReal_nonneg]
  have hg := ENNReal.summable_toReal (f := g) hfin
  have hsf := Summable.of_nonneg_of_le hf hfg hg
  have hsum := hsf.tsum_le_tsum hfg hg
  rw [← ENNReal.tsum_toReal_eq (f := g) (fun u => ENNReal.ne_top_of_tsum_ne_top hfin u)] at hsum
  change 0 ≤ Real.exp (-a) * ∑' u, f u ∧
    Real.exp (-a) * ∑' u, f u ≤ (∑' u, g u).toReal
  refine ⟨mul_nonneg (Real.exp_nonneg _) (tsum_nonneg hf), ?_⟩
  by_cases hz : 0 ≤ a
  · exact (mul_le_of_le_one_left (tsum_nonneg hf)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))).trans hsum
  · have hzero (u : Address) : f u = 0 := by
      apply indicator_of_notMem
      intro hu
      exact hz (by simpa using hu.2 [] List.nil_prefix)
    simp [hzero, ENNReal.toReal_nonneg]

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
