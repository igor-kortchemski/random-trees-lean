/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxTree
import BGW.Probability.KeyRenewal
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Renewal estimates for addressed reproduction

The discount at Malthusian parameter one turns the intensity into a renewal step law.
The beta-zero envelope and one-sided path limits give direct Riemann integrability.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

open BGW.LocallyFinite

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem intensity_positive_ages (M : AddressedReproduction Ω)
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths) :
    ∀ᵐ x ∂M.intensity, 0 < x := by
  show M.intensity (Ioi (0 : ℝ))ᶜ = 0
  rw [(hasReproductionIntensity_iff M).mp hint _ measurableSet_Ioi.compl]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [(positiveBirths_iff M).mp hpos] with ω hω
  rw [AddressedReproduction.litterMeasure_eq, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.dirac_apply' _ measurableSet_Ioi.compl]
  simp [active, hω [] (i : ℕ) i.isLt]

/-- Some finite positive birth horizon has expected litter count strictly greater than one. -/
public theorem exists_supercritical_birth_window (M : AddressedReproduction Ω)
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths) (hmalth : M.MalthusianOne)
    (hfin : M.intensity univ ≠ ⊤) :
    ∃ b : ℝ, 0 < b ∧ 1 < (M.intensity (Iic b)).toReal := by
  have he := (malthusianOne_iff M).mp hmalth
  have hne : M.intensity ≠ 0 := by
    intro hz
    simp [hz] at he
  have hlt := lintegral_strict_mono (g := fun _ => (1 : ℝ≥0∞)) hne
    measurable_const.aemeasurable (he ▸ ENNReal.one_ne_top)
    ((intensity_positive_ages M hint hpos).mono fun x hx =>
      ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)))
  rw [he] at hlt
  have hμ : 1 < M.intensity univ := by simpa using hlt
  obtain ⟨b, hb, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_measure_Iic_atTop M.intensity).eventually (Ioi_mem_nhds hμ))).exists
  have hne' := ne_top_of_le_ne_top hfin (measure_mono (subset_univ (Iic b)))
  exact ⟨b, hb, by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hne').mpr h⟩

private def discount (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-x))

private theorem measurable_discount : Measurable discount :=
  (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal

private theorem discount_pos (x : ℝ) : 0 < discount x :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private def discountedIntensity (M : AddressedReproduction Ω) : Measure ℝ :=
  M.intensity.withDensity discount

private theorem ae_discountedIntensity_iff (M : AddressedReproduction Ω) {P : ℝ → Prop} :
    (∀ᵐ x ∂discountedIntensity M, P x) ↔ ∀ᵐ x ∂M.intensity, P x := by
  rw [discountedIntensity, ae_withDensity_iff measurable_discount]
  apply eventually_congr
  filter_upwards [] with x
  simp [(discount_pos x).ne']

private theorem discountedIntensity_probability (M : AddressedReproduction Ω)
    (hm : M.MalthusianOne) : IsProbabilityMeasure (discountedIntensity M) :=
  ⟨by
    rw [discountedIntensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (malthusianOne_iff M).mp hm⟩

private theorem discountedIntensity_nonLattice (M : AddressedReproduction Ω)
    (hnl : M.NonLattice) : BGW.Probability.IsNonLattice (discountedIntensity M) := by
  intro h hh
  apply pos_iff_ne_zero.mpr
  intro hz
  apply (nonLattice_iff M).mp hnl h hh
  exact (ae_discountedIntensity_iff M (P := fun x => x ∈ BGW.Probability.scaledNats h)).mp hz

private theorem discountedIntensity_mean (M : AddressedReproduction Ω)
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths)
    (hmean : M.PositiveFiniteDiscountedMeanAge) :
    Integrable id (discountedIntensity M) ∧ 0 < ∫ x, x ∂discountedIntensity M := by
  have hnonneg : 0 ≤ᵐ[discountedIntensity M] (id : ℝ → ℝ) :=
    (ae_discountedIntensity_iff M).2 ((intensity_positive_ages M hint hpos).mono
      fun _ hx => hx.le)
  obtain ⟨hfin, hstrict⟩ := (positiveFiniteDiscountedMeanAge_iff M).mp hmean
  have hlin : (∫⁻ x, ENNReal.ofReal x ∂discountedIntensity M) =
      ∫⁻ x, ENNReal.ofReal x * ENNReal.ofReal (Real.exp (-x)) ∂M.intensity := by
    rw [discountedIntensity, lintegral_withDensity_eq_lintegral_mul _ measurable_discount
      ENNReal.measurable_ofReal]
    apply lintegral_congr
    intro x
    exact mul_comm (discount x) (ENNReal.ofReal x)
  have hi : Integrable id (discountedIntensity M) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg]
    change (∫⁻ x, ENNReal.ofReal x ∂discountedIntensity M) < ⊤
    rw [hlin]
    exact hfin.lt_top
  refine ⟨hi, ?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hi hnonneg
  change ENNReal.ofReal (∫ x, x ∂discountedIntensity M) =
    ∫⁻ x, ENNReal.ofReal x ∂discountedIntensity M at he
  rw [hlin] at he
  exact ENNReal.ofReal_pos.mp (he ▸ hstrict)

private theorem integral_discountedIntensity_eq (M : AddressedReproduction Ω) :
    (∫ u, u ∂discountedIntensity M) = ∫ u, Real.exp (-u) * u ∂M.intensity := by
  rw [discountedIntensity, integral_withDensity_eq_integral_toReal_smul measurable_discount
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext u
  simp only [discount, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

/-- Positivity of the mean age after discounting the intensity. -/
public theorem tilted_meanAge_pos (M : AddressedReproduction Ω)
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths)
    (hmean : M.PositiveFiniteDiscountedMeanAge) :
    0 < ∫ u, Real.exp (-u) * u ∂M.intensity := by
  rw [← integral_discountedIntensity_eq]
  exact (discountedIntensity_mean M hint hpos hmean).2

private theorem discount_add (x y : ℝ) : discount (x + y) = discount x * discount y := by
  rw [discount, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rfl

private theorem convPow_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (BGW.Probability.convPow ν n) := by
  induction n with
  | zero => rw [BGW.Probability.convPow_zero]; infer_instance
  | succ n ih => rw [BGW.Probability.convPow_succ]; infer_instance

attribute [local instance] convPow_probability

private theorem lintegral_discounted_pathIntensity (L : Measure Reproduction)
    [IsProbabilityMeasure L] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (BGW.BranchingRandomWalk.intensity L).withDensity discount)
    (n : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, discount (∑ i : Fin n, y i) * g (∑ i : Fin n, y i) ∂pathIntensity L n) =
      ∫⁻ x, g x ∂BGW.Probability.convPow ν n := by
  induction n generalizing g with
  | zero => simp [BGW.Probability.convPow_zero, discount]
  | succ n ih =>
    let sumAges (k : ℕ) (y : Fin k → ℝ) := ∑ i : Fin k, y i
    have hsum (k : ℕ) : Measurable (sumAges k) :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    have hG : Measurable (fun y => discount (sumAges (n + 1) y) * g (sumAges (n + 1) y)) :=
      (measurable_discount.comp (hsum _)).mul (hg.comp (hsum _))
    let prepend (p : ℝ × (Fin n → ℝ)) : Fin (n + 1) → ℝ := Fin.cons p.1 p.2
    have hp : Measurable prepend := by fun_prop
    have hGp : Measurable (fun p =>
        discount (sumAges (n + 1) (prepend p)) * g (sumAges (n + 1) (prepend p))) :=
      hG.comp hp
    rw [pathIntensity_succ, lintegral_map hG hp, lintegral_prod _ hGp.aemeasurable,
      BGW.Probability.convPow_succ, Measure.conv_comm, Measure.lintegral_conv hg]
    let h : ℝ → ℝ≥0∞ := fun x => ∫⁻ y, g (x + y) ∂BGW.Probability.convPow ν n
    have hm : Measurable h :=
      (hg.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
    change _ = ∫⁻ x, h x ∂ν
    have he : (∫⁻ x, h x ∂ν) =
        ∫⁻ x, discount x * h x ∂BGW.BranchingRandomWalk.intensity L := by
      conv_lhs => rw [hν]
      exact lintegral_withDensity_eq_lintegral_mul _ measurable_discount hm
    rw [he]
    apply lintegral_congr
    intro x
    simp only [sumAges, prepend, Fin.sum_cons, discount_add, mul_assoc]
    have hgx : Measurable (fun y : ℝ => g (x + y)) := hg.comp (measurable_const.add measurable_id)
    rw [lintegral_const_mul' _ _ (show discount x ≠ ⊤ from ENNReal.ofReal_ne_top)]
    exact congrArg (discount x * ·) (ih hgx)

open scoped Classical in
private theorem lintegral_discounted_births (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law] (hm : ∀ u, Measurable (M.reproduction u))
    (hind : iIndepFun M.reproduction M.law) (hint : M.HasReproductionIntensity)
    (hsame : ∀ u, M.law.map (M.reproduction u) = M.law.map (M.reproduction []))
    (hmalth : M.MalthusianOne) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, ∑' u : Address, if Present (M.tree ω) u then
        discount (M.birthTime ω u) * g (M.birthTime ω u) else 0 ∂M.law) =
      ∫⁻ x, g x ∂BGW.Probability.renewalMeasure (discountedIntensity M) := by
  classical
  let L := M.law.map (M.reproduction [])
  let _ : IsProbabilityMeasure L := Measure.isProbabilityMeasure_map_iff
    (hm []).aemeasurable |>.2 inferInstance
  let _ : IsProbabilityMeasure (discountedIntensity M) := discountedIntensity_probability M hmalth
  have hL := intensity_eq_of_root_litter M (hm []) hint
  have hfield : M.law.map (fun ω u => M.reproduction u ω) = fieldLaw L := by
    rw [iIndepFun.map_fun_eq_infinitePi_map hm hind]
    change _ = Measure.infinitePi _
    simp_rw [hsame]
    rfl
  let G : ℝ → ℝ≥0∞ := fun x => discount x * g x
  have hG : Measurable G := measurable_discount.mul hg
  let H (r : ReproductionField) : ℝ≥0∞ :=
    ∑' u : Address, {v | Present (tree r) v}.indicator (fun v => G (position 0 r v)) u
  have hH : Measurable H := by
    apply Measurable.tsum
    intro u
    rw [show (fun r : ReproductionField =>
        {v | Present (tree r) v}.indicator (fun v => G (position 0 r v)) u) =
      {r | Present (tree r) u}.indicator (fun r => G (position 0 r u)) by rfl]
    exact (hG.comp (measurable_position 0 u)).indicator
      ((measurableSet_present u).preimage measurable_tree)
  simp_rw [M.tree_eq, M.birthTime_eq]
  change (∫⁻ ω, H (fun u => M.reproduction u ω) ∂M.law) = _
  rw [← lintegral_map hH (Measurable.of_eval hm), hfield, BGW.Probability.renewalMeasure,
    lintegral_sum_measure]
  let F (n : ℕ) (u : Address) (r : ReproductionField) :=
    {v | Present (tree r) v ∧ v.length = n}.indicator (fun v => G (position 0 r v)) u
  have hF (n : ℕ) (u : Address) : Measurable (F n u) :=
    (hG.comp (measurable_position 0 u)).indicator
      (((measurableSet_present u).preimage measurable_tree).inter
        (MeasurableSet.const (u.length = n)))
  have hsplit (r : ReproductionField) : H r = ∑' n : ℕ, ∑' u : Address, F n u r := by
    unfold H
    rw [← ENNReal.tsum_fiberwise _ List.length]
    apply tsum_congr
    intro n
    rw [tsum_subtype, Set.indicator_indicator]
    rw [show List.length ⁻¹' {n} ∩ {v : Address | Present (tree r) v} =
      {v | Present (tree r) v ∧ v.length = n} by ext v; simp [and_comm]]
  have hsum (n : ℕ) (r : ReproductionField) : (∑' u : Address, F n u r) =
      (generation (tree r) n).attach.sum (fun u => G (position 0 r u.val)) := by
    have hs : {v | Present (tree r) v ∧ v.length = n} = ↑(generation (tree r) n) := by
      ext v
      exact (mem_generation _ _ _).symm
    unfold F
    rw [hs, ← sum_eq_tsum_indicator]
    exact (Finset.sum_attach _ (fun u => G (position 0 r u))).symm
  simp_rw [hsplit]
  rw [lintegral_tsum fun n => (Measurable.tsum (hF n)).aemeasurable]
  apply tsum_congr
  intro n
  simp_rw [hsum]
  rw [lintegral_sum_generation_position L n 0 hG]
  simp only [zero_add, G]
  exact lintegral_discounted_pathIntensity L (discountedIntensity M)
    (by rw [discountedIntensity, hL]) n hg

/-- The discounted root expectation in Nerman's renewal equation. -/
private def discountedRootMean (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∫ ω, χ ω [] t ∂M.law

private theorem measurable_rootValue (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (t : ℝ) : Measurable (fun ω => χ ω [] t) :=
  (((regularCharacteristic_iff M χ).mp hχ).2.2.1 []).comp
    (measurable_id.prodMk measurable_const)

/-- The graph separant supplies a measurable envelope on the path coordinate itself.
The envelope is finite almost surely at every address and integrable at the root. -/
public theorem exists_measurable_markEnvelope (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) :
    ∃ V : (ℝ → ℝ) → ℝ, Measurable V ∧ (∀ f, 0 ≤ V f) ∧
      Integrable (fun ω => V (χ ω [])) M.law ∧
      ∀ᵐ ω ∂M.law, ∀ u x, χ ω u x ≤ V (χ ω u) := by
  have h := (regularCharacteristic_iff M χ).mp hχ
  obtain ⟨S, hS, _, hsep⟩ := (separable_iff χ).mp h.2.2.2.2.2.2.2.1
  let _ : Countable S := hS.to_subtype
  let W (f : ℝ → ℝ) : ℝ≥0∞ := ⨆ t : S, ENNReal.ofReal (f t)
  have hW : Measurable W := Measurable.iSup fun t => (measurable_pi_apply t.val).ennreal_ofReal
  have hmark (u : Address) : Measurable (fun ω => χ ω u) :=
    measurable_snd.comp (h.2.2.2.1 u)
  have hsame (u : Address) : M.law.map (fun ω => χ ω u) = M.law.map (fun ω => χ ω []) := by
    have hm := congrArg (fun P : Measure (Reproduction × (ℝ → ℝ)) => P.map Prod.snd)
      ((sameJointLaw_iff M χ).mp h.2.2.2.2.2.1 u)
    rw [Measure.map_map measurable_snd (h.2.2.2.1 u),
      Measure.map_map measurable_snd (h.2.2.2.1 [])] at hm
    exact hm
  have hroot : (∫⁻ ω, W (χ ω []) ∂M.law) ≠ ⊤ := by
    refine ne_top_of_le_ne_top h.2.2.2.2.2.2.2.2 (lintegral_mono fun ω => ?_)
    rw [characteristicEnvelope_eq]
    exact iSup_le fun t : S => le_iSup (fun x : ℝ => ENNReal.ofReal (χ ω [] x)) t.val
  have hfin (u : Address) : ∀ᵐ ω ∂M.law, W (χ ω u) < ⊤ := by
    apply ae_lt_top (hW.comp (hmark u))
    change (∫⁻ ω, W (χ ω u) ∂M.law) ≠ ⊤
    rw [← lintegral_map hW (hmark u), hsame u, lintegral_map hW (hmark [])]
    exact hroot
  refine ⟨fun f => (W f).toReal, hW.ennreal_toReal, fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top (hW.comp (hmark [])).aemeasurable hroot, ?_⟩
  filter_upwards [hsep, ae_all_iff.2 hfin] with ω hs hf u t
  obtain ⟨a, ha, _, hlim⟩ := (separableOn_iff S (χ ω u)).mp (hs u) t
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hle : ENNReal.ofReal (χ ω u (a n)) ≤ W (χ ω u) :=
    le_iSup (fun x : S => ENNReal.ofReal (χ ω u x)) ⟨a n, ha n⟩
  simpa only [ENNReal.toReal_ofReal (h.1 ω u (a n))] using ENNReal.toReal_mono (hf u).ne hle

private theorem rootEnvelope (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    ∃ b : Ω → ℝ, Measurable b ∧ Integrable b M.law ∧
      ∀ᵐ ω ∂M.law, ∀ t, 0 ≤ χ ω [] t ∧ χ ω [] t ≤ b ω := by
  obtain ⟨V, hVm, _, hVi, hV⟩ := exists_measurable_markEnvelope M χ hχ
  refine ⟨fun ω => V (χ ω []), hVm.comp
    (measurable_snd.comp (((regularCharacteristic_iff M χ).mp hχ).2.2.2.1 [])), hVi, ?_⟩
  filter_upwards [hV] with ω hω t
  exact ⟨((regularCharacteristic_iff M χ).mp hχ).1 ω [] t, hω [] t⟩

/-- Every root evaluation is integrable under the beta-zero envelope hypothesis. -/
public theorem integrable_rootValue (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) (t : ℝ) :
    Integrable (fun ω => χ ω [] t) M.law := by
  obtain ⟨b, _, hbi, hb⟩ := rootEnvelope M χ hχ
  exact hbi.mono' (measurable_rootValue M χ hχ t).aestronglyMeasurable
    (hb.mono fun ω h => by simpa [Real.norm_eq_abs, abs_of_nonneg (h t).1] using (h t).2)

/-- Joint measurability passes to the discounted root expectation. -/
private theorem measurable_discountedRootMean (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    Measurable (discountedRootMean M χ) := by
  have h := ((regularCharacteristic_iff M χ).mp hχ).2.2.1 []
  exact (Real.continuous_exp.comp continuous_neg).measurable.mul
    (h.stronglyMeasurable.integral_prod_left' (μ := M.law)).measurable

private theorem discountedRootMean_bound (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ discountedRootMean M χ t ∧
      discountedRootMean M χ t ≤ C * Real.exp (-t) := by
  obtain ⟨b, _, hbi, hb⟩ := rootEnvelope M χ hχ
  refine ⟨∫ ω, b ω ∂M.law, ?_, ?_⟩
  · exact integral_nonneg_of_ae (hb.mono fun _ h => (h 0).1.trans (h 0).2)
  · intro t
    have hχi : Integrable (fun ω => χ ω [] t) M.law :=
      hbi.mono' (measurable_rootValue M χ hχ t).aestronglyMeasurable
        (hb.mono fun ω h => by simpa [Real.norm_eq_abs, abs_of_nonneg (h t).1] using (h t).2)
    have hn : 0 ≤ ∫ ω, χ ω [] t ∂M.law :=
      integral_nonneg fun ω => regularCharacteristic_nonneg M χ hχ ω [] t
    refine ⟨mul_nonneg (Real.exp_nonneg _) hn, ?_⟩
    change Real.exp (-t) * (∫ ω, χ ω [] t ∂M.law) ≤ _
    rw [mul_comm (∫ ω, b ω ∂M.law)]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae hχi hbi (hb.mono fun _ h => (h t).2))
      (Real.exp_nonneg _)

private theorem dPath_discountedRootMean (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    DPath (discountedRootMean M χ) := by
  classical
  obtain ⟨b, _, hbi, hb⟩ := rootEnvelope M χ hχ
  have hlim (l : Filter ℝ) [l.IsCountablyGenerated]
      (h : ∀ᵐ ω ∂M.law, ∃ v : ℝ, Tendsto (χ ω []) l (𝓝 v)) :
      ∃ L : ℝ, Tendsto (fun t => ∫ ω, χ ω [] t ∂M.law) l (𝓝 L) := by
    let v (ω : Ω) : ℝ := if hω : ∃ w : ℝ, Tendsto (χ ω []) l (𝓝 w)
      then hω.choose else 0
    refine ⟨∫ ω, v ω ∂M.law,
      tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hbi ?_⟩
    · exact Eventually.of_forall fun t => (measurable_rootValue M χ hχ t).aestronglyMeasurable
    · exact Eventually.of_forall fun t => hb.mono fun ω hω => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hω t).1] using (hω t).2
    · filter_upwards [h] with ω hω
      simpa only [v, dite_eq_left hω] using hω.choose_spec
  apply (dPath_iff _).2
  intro t
  have hD := ((regularCharacteristic_iff M χ).mp hχ).2.2.2.2.2.2.1
  obtain ⟨L, hL⟩ := hlim (𝓝[<] t) (hD.mono fun ω h => ((dPath_iff _).mp (h []) t).1)
  obtain ⟨R, hR⟩ := hlim (𝓝[>] t) (hD.mono fun ω h => ((dPath_iff _).mp (h []) t).2)
  have hexp : Continuous (fun x : ℝ => Real.exp (-x)) :=
    Real.continuous_exp.comp continuous_neg
  exact ⟨⟨_, (hexp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hL⟩,
    ⟨_, (hexp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hR⟩⟩

private def badOscillation (f : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {x | ¬ ∀ᶠ y in 𝓝 x, dist (f y) (f x) < ε}

private theorem eventually_not_badOscillation {f : ℝ → ℝ} {x ε : ℝ}
    (hε : 0 < ε) {s : Set ℝ} (hs : IsOpen s) {L : ℝ}
    (hL : Tendsto f (𝓝[s] x) (𝓝 L)) :
    ∀ᶠ y in 𝓝[s] x, y ∉ badOscillation f ε := by
  obtain ⟨U, hU, hUopen, hx⟩ := mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      (hL.eventually (Metric.ball_mem_nhds L (half_pos hε))))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hUopen.mem_nhds hx), self_mem_nhdsWithin]
    with y hyU hys
  change ¬ ¬ _
  push Not
  filter_upwards [(hUopen.inter hs).mem_nhds ⟨hyU, hys⟩] with z hz
  have hy := hU hyU hys
  have hz' := hU hz.1 hz.2
  calc
    dist (f z) (f y) ≤ dist (f z) L + dist (f y) L := dist_triangle_right _ _ _
    _ < ε := by
      have hy' : dist (f y) L < ε / 2 := hy
      have hz'' : dist (f z) L < ε / 2 := hz'
      linarith

/-- At nearby distinct points of a path with one-sided limits, local oscillation is small. -/
public theorem dPath_eventually_dist_lt {f : ℝ → ℝ} (hf : DPath f)
    (x ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[≠] x, ∀ᶠ z in 𝓝 y, dist (f z) (f y) < ε := by
  obtain ⟨⟨L, hL⟩, R, hR⟩ := (dPath_iff f).mp hf x
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  exact ⟨(eventually_not_badOscillation hε isOpen_Iio hL).mono fun _ h => not_not.mp h,
    (eventually_not_badOscillation hε isOpen_Ioi hR).mono fun _ h => not_not.mp h⟩

/-- A path with finite limits from both sides has at most countably many discontinuities. -/
public theorem countable_dPath_discontinuities {f : ℝ → ℝ} (hf : DPath f) :
    {x | ¬ ContinuousAt f x}.Countable := by
  have hcount (ε : ℝ) (hε : 0 < ε) : (badOscillation f ε).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    refine isDiscrete_iff_nhdsNE.mpr fun x _ => (disjoint_principal_right.mpr ?_).eq_bot
    change ∀ᶠ y in 𝓝[≠] x, y ∉ badOscillation f ε
    obtain ⟨⟨L, hL⟩, R, hR⟩ := (dPath_iff f).mp hf x
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨eventually_not_badOscillation hε isOpen_Iio hL,
      eventually_not_badOscillation hε isOpen_Ioi hR⟩
  apply (countable_iUnion fun n : ℕ =>
    hcount (1 / ((n : ℝ) + 1)) (by positivity)).mono
  intro x hx
  simp only [mem_ofPred_eq, ContinuousAt, Metric.tendsto_nhds, not_forall] at hx
  obtain ⟨ε, hε, hbad⟩ := hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact mem_iUnion.mpr ⟨n, fun h => hbad
    (h.mono fun _ hy => hy.trans hn)⟩

private def meshCell (h : ℝ) (k : ℕ) : Set ℝ :=
  Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)

private theorem meshCell_nonempty {h : ℝ} (hh : 0 < h) (k : ℕ) :
    (meshCell h k).Nonempty :=
  nonempty_Ico.mpr (mul_lt_mul_of_pos_right (lt_add_one _) hh)

private theorem mem_meshCell_floor {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    x ∈ meshCell h ⌊x / h⌋₊ :=
  ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx hh.le)),
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x / h))⟩

private theorem meshCell_disjoint {h : ℝ} (hh : 0 < h) :
    Pairwise (fun i j => Disjoint (meshCell h i) (meshCell h j)) := by
  intro i j hij
  have hd (i j : ℕ) (hij : i < j) : Disjoint (meshCell h i) (meshCell h j) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hcast hh.le).trans hy.1)) hx.2
  exact (lt_or_gt_of_ne hij).elim (hd i j) (fun h => (hd j i h).symm)

private def meshStep (a : ℕ → ℝ≥0∞) (h x : ℝ) : ℝ≥0∞ :=
  ∑' k, (meshCell h k).indicator (fun _ => a k) x

private theorem measurable_meshStep (a : ℕ → ℝ≥0∞) (h : ℝ) :
    Measurable (meshStep a h) :=
  Measurable.tsum fun _ => measurable_const.indicator measurableSet_Ico

private theorem meshStep_eq {a : ℕ → ℝ≥0∞} {h x : ℝ} (hh : 0 < h) {k : ℕ}
    (hx : x ∈ meshCell h k) : meshStep a h x = a k := by
  rw [meshStep, tsum_eq_single k, indicator_of_mem hx]
  intro i hi
  exact indicator_of_notMem (fun hxi => disjoint_left.mp (meshCell_disjoint hh hi) hxi hx) _

private theorem meshStep_eq_zero {a : ℕ → ℝ≥0∞} {h x : ℝ} (hh : 0 < h) (hx : x < 0) :
    meshStep a h x = 0 := by
  unfold meshStep
  have he (k : ℕ) : x ∉ meshCell h k :=
    fun h => (not_le_of_gt hx) ((mul_nonneg (Nat.cast_nonneg k) hh.le).trans h.1)
  simp only [indicator_of_notMem (he _), tsum_zero]

private theorem lintegral_meshStep (a : ℕ → ℝ≥0∞) (h : ℝ) :
    (∫⁻ x, meshStep a h x) = ENNReal.ofReal h * ∑' k, a k := by
  unfold meshStep
  rw [lintegral_tsum, ← ENNReal.tsum_mul_left]
  · apply tsum_congr
    intro k
    rw [meshCell, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico,
      show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, mul_comm]
  · exact fun _ => (measurable_const.indicator measurableSet_Ico).aemeasurable

private def meshValue (upper : Bool) (f : ℝ → ℝ) (h : ℝ) (k : ℕ) : ℝ≥0∞ :=
  if upper then ⨆ x ∈ meshCell h k, ENNReal.ofReal (f x)
  else ⨅ x ∈ meshCell h k, ENNReal.ofReal (f x)

private theorem meshValue_mem_Icc {upper : Bool} {f : ℝ → ℝ} {h : ℝ} {k : ℕ}
    (hh : 0 < h) {a b : ℝ≥0∞}
    (hb : ∀ x ∈ meshCell h k, ENNReal.ofReal (f x) ∈ Icc a b) :
    meshValue upper f h k ∈ Icc a b := by
  obtain ⟨x, hx⟩ := meshCell_nonempty hh k
  cases upper
  · simp only [meshValue, Bool.false_eq_true, ite_false, mem_Icc]
    exact ⟨le_iInf₂ fun x hx => (hb x hx).1, (iInf₂_le x hx).trans (hb x hx).2⟩
  · simp only [meshValue, ite_true, mem_Icc]
    exact ⟨(hb x hx).1.trans (le_iSup₂ (f := fun x _ => ENNReal.ofReal (f x)) x hx),
      iSup₂_le fun x hx => (hb x hx).2⟩

private theorem meshStep_bound (upper : Bool) {f : ℝ → ℝ} {C h : ℝ}
    (hC : 0 ≤ C) (hf : ∀ t, f t ≤ C * Real.exp (-t))
    (hh : 0 < h) {H : ℝ} (hhH : h ≤ H) (x : ℝ) :
    meshStep (meshValue upper f h) h x ≤
      (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (C * Real.exp (H - t))) x := by
  by_cases hx : 0 ≤ x
  · have hcell := mem_meshCell_floor hx hh
    rw [meshStep_eq hh hcell, indicator_of_mem (s := Ici (0 : ℝ)) hx]
    apply (meshValue_mem_Icc hh (a := 0) ?_).2
    intro y hy
    refine ⟨zero_le, ENNReal.ofReal_le_ofReal ((hf y).trans ?_)⟩
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    have hy' : (↑⌊x / h⌋₊ : ℝ) * h ≤ y := hy.1
    linarith [hcell.2]
  · rw [meshStep_eq_zero hh (lt_of_not_ge hx), indicator_of_notMem (s := Ici (0 : ℝ)) hx]

private theorem lintegral_meshBound_ne_top (C H : ℝ) (hC : 0 ≤ C) :
    (∫⁻ x, (Ici (0 : ℝ)).indicator
      (fun t => ENNReal.ofReal (C * Real.exp (H - t))) x) ≠ ⊤ := by
  rw [lintegral_indicator measurableSet_Ici, ← Measure.restrict_congr_set (Ioi_ae_eq_Ici
    (μ := volume))]
  have hi : Integrable (fun t : ℝ => C * Real.exp (H - t))
      (volume.restrict (Ioi (0 : ℝ))) := by
    simpa only [sub_eq_add_neg, Real.exp_add, ← mul_assoc] using
      (integrableOn_exp_neg_Ioi 0).const_mul (C * Real.exp H)
  exact ((hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => mul_nonneg hC (Real.exp_nonneg _))).mp hi.2).ne

private theorem eventually_pos_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[Ioi 0] (0 : ℝ), 0 < h ∧ h < δ := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with _ ha hb
  exact ⟨ha, hb⟩

private theorem tendsto_meshStep (upper : Bool) {f : ℝ → ℝ} {x : ℝ}
    (hneg : ∀ t < 0, f t = 0) (hc : ContinuousAt f x) :
    Tendsto (fun h : ℝ => meshStep (meshValue upper f h) h x)
      (𝓝[Ioi 0] 0) (𝓝 (ENNReal.ofReal (f x))) := by
  by_cases hx : 0 ≤ x
  · have hc' : ContinuousAt (ENNReal.ofReal ∘ f) x :=
      ENNReal.continuous_ofReal.continuousAt.comp hc
    have near (P : ℝ → Prop) (hP : ∀ᶠ y in 𝓝 x, P y) :
        ∀ᶠ h in 𝓝[Ioi 0] (0 : ℝ), 0 < h ∧ ∀ y ∈ meshCell h ⌊x / h⌋₊, P y := by
      obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp hP
      filter_upwards [eventually_pos_lt hδ] with h hh
      refine ⟨hh.1, fun y hy => hδP ?_⟩
      obtain ⟨hlx, hux⟩ := mem_meshCell_floor hx hh.1
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨a', haa, ha'⟩ := exists_between ha
      filter_upwards [near _ (hc'.tendsto.eventually (Ioi_mem_nhds ha'))] with h hh
      rw [meshStep_eq hh.1 (mem_meshCell_floor hx hh.1)]
      exact haa.trans_le (meshValue_mem_Icc hh.1 fun y hy =>
        ⟨(hh.2 y hy).le, le_top⟩).1
    · obtain ⟨b', hb', hbb⟩ := exists_between hb
      filter_upwards [near _ (hc'.tendsto.eventually (Iio_mem_nhds hb'))] with h hh
      rw [meshStep_eq hh.1 (mem_meshCell_floor hx hh.1)]
      exact (meshValue_mem_Icc hh.1 fun y hy =>
        ⟨zero_le, (hh.2 y hy).le⟩).2.trans_lt hbb
  · have hnegx := lt_of_not_ge hx
    rw [hneg x hnegx, ENNReal.ofReal_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (meshStep_eq_zero hh hnegx).symm

private theorem directlyRiemannIntegrable_of_dPath {f : ℝ → ℝ}
    (hd : DPath f) (hneg : ∀ t < 0, f t = 0)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ t, f t ≤ C * Real.exp (-t)) :
    BGW.Probability.DirectlyRiemannIntegrable f := by
  have hfin : (∫⁻ x, ENNReal.ofReal (f x)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (lintegral_meshBound_ne_top C 0 hC) (lintegral_mono ?_)
    intro x
    change ENNReal.ofReal (f x) ≤
      (Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (C * Real.exp (0 - t))) x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (s := Ici (0 : ℝ)) hx, zero_sub]
      exact ENNReal.ofReal_le_ofReal (hf x)
    · rw [hneg x (lt_of_not_ge hx), ENNReal.ofReal_zero,
        indicator_of_notMem (s := Ici (0 : ℝ)) hx]
  have hcont : ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt f x := by
    exact (countable_dPath_discontinuities hd).measure_zero (μ := volume)
  have hlim (upper : Bool) :
      Tendsto (fun h => (∫⁻ x, meshStep (meshValue upper f h) h x).toReal)
        (𝓝[Ioi 0] 0) (𝓝 ((∫⁻ x, ENNReal.ofReal (f x)).toReal)) := by
    apply (ENNReal.continuousAt_toReal hfin).tendsto.comp
    apply tendsto_lintegral_filter_of_dominated_convergence
      ((Ici (0 : ℝ)).indicator (fun t => ENNReal.ofReal (C * Real.exp (1 - t))))
    · exact Eventually.of_forall fun h => measurable_meshStep _ h
    · filter_upwards [eventually_pos_lt zero_lt_one] with h hh
      exact Eventually.of_forall (meshStep_bound upper hC hf hh.1 hh.2.le)
    · exact lintegral_meshBound_ne_top C 1 hC
    · exact hcont.mono fun _ hx => tendsto_meshStep upper hneg hx
  refine ⟨(∫⁻ x, ENNReal.ofReal (f x)).toReal, fun h hh => ?_, ?_, ?_⟩
  · have he := lintegral_meshStep (meshValue true f h) h
    change _ = BGW.Probability.upperMeshSum f h at he
    rw [← he]
    exact ne_top_of_le_ne_top (lintegral_meshBound_ne_top C h hC)
      (lintegral_mono (meshStep_bound true hC hf hh le_rfl))
  · simpa only [lintegral_meshStep, meshValue, ite_true, meshCell,
      BGW.Probability.upperMeshSum] using hlim true
  · simpa only [lintegral_meshStep, meshValue, Bool.false_eq_true, ite_false, meshCell,
      BGW.Probability.lowerMeshSum] using hlim false

/-- The root expectation vanishes at negative ages. -/
private theorem discountedRootMean_negative (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    {t : ℝ} (ht : t < 0) : discountedRootMean M χ t = 0 := by
  simp [discountedRootMean, ((regularCharacteristic_iff M χ).mp hχ).2.1 _ [] t ht]

/-- The beta-zero bound and the one-sided path limits imply direct Riemann integrability. -/
private theorem directlyRiemannIntegrable_discountedRootMean (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    BGW.Probability.DirectlyRiemannIntegrable (discountedRootMean M χ) := by
  obtain ⟨C, hC, hbound⟩ := discountedRootMean_bound M χ hχ
  exact directlyRiemannIntegrable_of_dPath (dPath_discountedRootMean M χ hχ)
    (fun _ => discountedRootMean_negative M χ hχ) hC (fun t => (hbound t).2)

/-- Regular marked data give measurable iid reproduction coordinates. -/
public theorem reproduction_laws_of_regular (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    (∀ u, Measurable (M.reproduction u)) ∧ iIndepFun M.reproduction M.law ∧
      (∀ u, M.law.map (M.reproduction u) = M.law.map (M.reproduction [])) := by
  have h := (regularCharacteristic_iff M χ).mp hχ
  have hj := h.2.2.2.1
  refine ⟨fun u => measurable_fst.comp (hj u), ?_, fun u => ?_⟩
  · exact h.2.2.2.2.1.comp (fun _ p => p.1) (fun _ => measurable_fst)
  · have hu := congrArg (fun P : Measure (Reproduction × (ℝ → ℝ)) => P.map Prod.fst)
      ((sameJointLaw_iff M χ).mp h.2.2.2.2.2.1 u)
    rw [Measure.map_map measurable_fst (hj u), Measure.map_map measurable_fst (hj [])] at hu
    exact hu

open scoped Classical in
/-- Expected discounted births tested against the root characteristic mean obey key renewal. -/
public theorem tendsto_discounted_rootMean_sum (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law] (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths)
    (hnl : M.NonLattice) (hmalth : M.MalthusianOne) (hmean : M.PositiveFiniteDiscountedMeanAge)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    Tendsto (fun t : ℝ => (∫⁻ ω, ∑' u : Address, if Present (M.tree ω) u then
        ENNReal.ofReal (Real.exp (-t) * ∫ ξ, χ ξ [] (t - M.birthTime ω u) ∂M.law)
      else 0 ∂M.law).toReal) atTop
      (𝓝 ((∫ u, Real.exp (-u) * u ∂M.intensity)⁻¹ * M.discountedExpectation χ)) := by
  let ν := discountedIntensity M
  let _ : IsProbabilityMeasure ν := discountedIntensity_probability M hmalth
  have hνpos : ν (Ioi (0 : ℝ))ᶜ = 0 :=
    (ae_discountedIntensity_iff M).2 (intensity_positive_ages M hint hpos)
  obtain ⟨hi, hμ⟩ := discountedIntensity_mean M hint hpos hmean
  have hf := measurable_discountedRootMean M χ hχ
  have hn : ∀ x, 0 ≤ discountedRootMean M χ x := fun x =>
    mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ =>
      regularCharacteristic_nonneg M χ hχ _ [] x)
  have hlim := BGW.Probability.keyRenewal ν hνpos (discountedIntensity_nonLattice M hnl)
    hi hμ _ hf hn (fun _ => discountedRootMean_negative M χ hχ)
    (directlyRiemannIntegrable_discountedRootMean M χ hχ)
  rw [integral_discountedIntensity_eq, show (∫ x in Ioi (0 : ℝ), discountedRootMean M χ x) =
    M.discountedExpectation χ from (M.discountedExpectation_eq χ).symm] at hlim
  obtain ⟨hm, hind, hu⟩ := reproduction_laws_of_regular M χ hχ
  refine hlim.congr fun t => ?_
  have h := lintegral_discounted_births M hm hind hint hu hmalth
    (g := fun u => ENNReal.ofReal (discountedRootMean M χ (t - u)))
    (hf.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => hn (t - u))
    (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable, ← h]
  congr 1
  apply lintegral_congr
  intro ω
  apply tsum_congr
  intro u
  split_ifs
  · rw [discount, ← ENNReal.ofReal_mul (Real.exp_nonneg _), discountedRootMean,
      ← mul_assoc, ← Real.exp_add,
      show -M.birthTime ω u + -(t - M.birthTime ω u) = -t by ring]
  · rfl

private theorem birth_data_congr (u : Address) (r s : ReproductionField)
    (h : ∀ v ≠ u, r v = s v) :
    (Present (tree r) u ↔ Present (tree s) u) ∧
      ∀ x, position x r u = position x s u := by
  induction u generalizing r s with
  | nil => simp
  | cons j u ih =>
    have hroot : r [] = s [] := h [] (by simp)
    obtain ⟨hp, hpos⟩ := ih (subfield r j) (subfield s j)
      (fun v hv => h (j :: v) (fun he => hv (List.cons.inj he).2))
    refine ⟨?_, fun x => ?_⟩
    · by_cases hj : 1 ≤ j ∧ j ≤ (s []).1
      · have hjr : 1 ≤ j ∧ j ≤ (r []).1 := hroot.symm ▸ hj
        rw [present_cons, present_cons, degree_tree, degree_tree, child_tree_eq r hjr,
          child_tree_eq s hj, hroot, hp]
      · rw [present_cons, present_cons, degree_tree, degree_tree, hroot]
        constructor <;> intro h <;> exact (hj ⟨h.1, h.2.1⟩).elim
    · rw [position_cons, position_cons, hroot, hpos]

open scoped Classical in
private def birthObservation (u : Address) (r : ReproductionField) : Bool × ℝ :=
  (if Present (tree r) u then true else false, position 0 r u)

private theorem measurable_birthObservation (u : Address) : Measurable (birthObservation u) := by
  apply Measurable.prodMk _ (measurable_position 0 u)
  have hm := (measurableSet_present u).preimage measurable_tree
  exact measurable_const.ite hm measurable_const

open scoped Classical in
/-- Presence and birth time use only ancestral reproduction, independently of the mark at birth. -/
public theorem indepFun_birthData_characteristic (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (u : Address) :
    IndepFun (fun ω => (if Present (M.tree ω) u then true else false, M.birthTime ω u))
      (fun ω => χ ω u) M.law := by
  classical
  have h := (regularCharacteristic_iff M χ).mp hχ
  have hj := h.2.2.2.1
  let S := ({u} : Set Address)ᶜ
  let T := ({u} : Set Address)
  have hST : Disjoint S T := disjoint_compl_left
  let reconstruct (p : S → Reproduction × (ℝ → ℝ)) : ReproductionField :=
    fun v => if hv : v ∈ S then (p ⟨v, hv⟩).1 else (0, fun _ => 0)
  have hrm : Measurable reconstruct := by
    apply Measurable.of_eval
    intro v
    by_cases hv : v ∈ S
    · simpa only [reconstruct, dite_eq_left hv] using!
        measurable_fst.comp (measurable_pi_apply (⟨v, hv⟩ : S))
    · simp only [reconstruct, dite_eq_right hv]
      exact measurable_const
  let mark (p : T → Reproduction × (ℝ → ℝ)) := (p ⟨u, by simp [T]⟩).2
  have hmm : Measurable mark := measurable_snd.comp (measurable_pi_apply _)
  have hi := (iIndepFun.indepFun_set S T hST h.2.2.2.2.1 hj).comp
    ((measurable_birthObservation u).comp hrm) hmm
  have he : (fun ω => (if Present (M.tree ω) u then true else false, M.birthTime ω u)) =
      fun ω => birthObservation u (reconstruct (fun v => (M.reproduction v ω, χ ω v))) := by
    funext ω
    rw [M.tree_eq, M.birthTime_eq]
    obtain ⟨hp, hpos⟩ := birth_data_congr u (fun v => M.reproduction v ω)
      (reconstruct (fun v => (M.reproduction v ω, χ ω v))) (fun v hv => by
        have hv' : v ∈ S := by simpa [S] using hv
        simp [reconstruct, hv'])
    simp only [birthObservation, hp, hpos 0]
  rw [he]
  exact hi

open scoped Classical in
/-- An address's birth data and its own litter are independent. -/
public theorem indepFun_birthData_reproduction (M : AddressedReproduction Ω)
    (hm : ∀ u, Measurable (M.reproduction u)) (hi : iIndepFun M.reproduction M.law)
    (u : Address) :
    IndepFun (fun ω => (if Present (M.tree ω) u then true else false, M.birthTime ω u))
      (M.reproduction u) M.law := by
  classical
  let S := ({u} : Set Address)ᶜ
  let T := ({u} : Set Address)
  let restore (p : S → Reproduction) : ReproductionField :=
    fun v => if hv : v ∈ S then p ⟨v, hv⟩ else (0, fun _ => 0)
  have hr : Measurable restore := by
    apply Measurable.of_eval
    intro v
    by_cases hv : v ∈ S
    · simpa only [restore, dite_eq_left hv] using! measurable_pi_apply (⟨v, hv⟩ : S)
    · simp only [restore, dite_eq_right hv]
      exact measurable_const
  have hind := (hi.indepFun_set S T disjoint_compl_left hm).comp
    ((measurable_birthObservation u).comp hr) (measurable_pi_apply (⟨u, by simp [T]⟩ : T))
  have he : (fun ω => (if Present (M.tree ω) u then true else false, M.birthTime ω u)) =
      fun ω => birthObservation u (restore (fun v => M.reproduction v ω)) := by
    funext ω
    rw [M.tree_eq, M.birthTime_eq]
    obtain ⟨hp, ht⟩ := birth_data_congr u (fun v => M.reproduction v ω)
      (restore (fun v => M.reproduction v ω)) (fun v hv => by
        have hv' : v ∈ S := by simpa [S] using hv
        simp [restore, hv'])
    simp only [birthObservation, hp, ht 0]
  rw [he]
  exact hind

open scoped Classical in
/-- Presence and birth time at a fixed address are measurable in the full field. -/
public theorem measurable_birthData (M : AddressedReproduction Ω)
    (hm : ∀ u, Measurable (M.reproduction u)) (u : Address) :
    Measurable (fun ω => (if Present (M.tree ω) u then true else false, M.birthTime ω u)) := by
  have he : (fun ω => (if Present (M.tree ω) u then true else false, M.birthTime ω u)) =
      birthObservation u ∘ (fun ω a => M.reproduction a ω) := by
    funext ω
    rw [M.tree_eq, M.birthTime_eq]
    rfl
  rw [he]
  exact (measurable_birthObservation u).comp (Measurable.of_eval hm)

private theorem second_discounted_moment_lt_one (M : AddressedReproduction Ω)
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths) (hmalth : M.MalthusianOne) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (-2 * u)) ∂M.intensity) < 1 := by
  let ν := discountedIntensity M
  let _ : IsProbabilityMeasure ν := discountedIntensity_probability M hmalth
  have hν : ν ≠ 0 := by
    intro h
    have h1 := measure_univ (μ := ν)
    simp [h] at h1
  have hlt : ∀ᵐ u ∂ν, discount u < 1 :=
    ((ae_discountedIntensity_iff M).2 (intensity_positive_ages M hint hpos)).mono
      fun _ hu => ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  have hle : (∫⁻ u, discount u ∂ν) ≤ 1 := by
    simpa using lintegral_mono_ae (hlt.mono fun _ h => h.le)
  have hq : (∫⁻ u, discount u ∂ν) < 1 := by
    simpa using lintegral_strict_mono (μ := ν) hν measurable_const.aemeasurable
      (ne_top_of_le_ne_top ENNReal.one_ne_top hle) hlt
  rw [show ν = M.intensity.withDensity discount from rfl,
    lintegral_withDensity_eq_lintegral_mul _ measurable_discount measurable_discount] at hq
  have he : (fun u : ℝ => ENNReal.ofReal (Real.exp (-2 * u))) = discount * discount := by
    funext u
    change _ = discount u * discount u
    rw [← discount_add, discount, show -2 * u = -(u + u) by ring]
  rwa [he]

/-- The expected finite-time birth count is finite under the Malthusian normalization. -/
public theorem lintegral_totalBirths_ne_top_of_regular (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law] (hint : M.HasReproductionIntensity)
    (hpos : M.PositiveBirths) (hmalth : M.MalthusianOne)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) (t : ℝ) :
    (∫⁻ ω, M.totalBirths t ω ∂M.law) ≠ ⊤ := by
  obtain ⟨hm, hind, hsame⟩ := reproduction_laws_of_regular M χ hχ
  have hb := lintegral_totalBirths_le M hm hind hint hsame t
  apply ne_top_of_le_ne_top _ hb
  rw [ENNReal.tsum_geometric]
  have hq := second_discounted_moment_lt_one M hint hpos hmalth
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne')

/-- The complete unmarked reproduction array has the iid product of the root litter law. -/
public theorem map_reproductionField_of_regular (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    M.law.map (fun ω u => M.reproduction u ω) =
      Measure.infinitePi (fun _ : Address => M.law.map (M.reproduction [])) := by
  obtain ⟨hm, hind, hsame⟩ := reproduction_laws_of_regular M χ hχ
  rw [hind.map_fun_eq_infinitePi_map hm]
  exact congrArg Measure.infinitePi (funext hsame)

/-- Positive ages and Malthusian normalization imply simultaneous finite birth counts. -/
public theorem ae_finite_births_of_regular (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law] (hint : M.HasReproductionIntensity)
    (hpos : M.PositiveBirths) (hmalth : M.MalthusianOne)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    ∀ᵐ ω ∂M.law, ∀ t : ℝ, M.totalBirths t ω ≠ ⊤ := by
  obtain ⟨hm, hind, hsame⟩ := reproduction_laws_of_regular M χ hχ
  have hq := second_discounted_moment_lt_one M hint hpos hmalth
  refine ae_totalBirths_ne_top_of_bound M _ hpos
    (fun n => (measurable_totalBirths M hm n).aemeasurable)
    (fun t _ => lintegral_totalBirths_le M hm hind hint hsame t) ?_
  intro t _
  rw [ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne')

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
