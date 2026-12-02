/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryLadderNerman
public import BGW.BranchingRandomWalk.FirstNegativeLineExpectationAux
public import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxRecords
import all BGW.BranchingRandomWalk.CriticalDaryLadderNerman
import all BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxIntensity
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxExpectation
import BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAuxLine
import BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAuxMoments

/-!
# Private bridges from the addressed `d`-ary ladder to its raw characteristics

The readdressing and root-data identities are private. This single
proof-only module uses them to identify the three addressed characteristic sums with the raw
sums owned by J3, and the three discounted expectations with the initial-line integrals.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAuxBridge

open BGW.LocallyFinite BGW.BranchingRandomWalk
open BGW.BranchingRandomWalk.AddressedNermanRatio
open BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
open BGW.BranchingRandomWalk.CriticalDaryLadderNermanAux

/-- Readdressing identifies any addressed characteristic sum with its raw `tsum`. -/
private theorem characteristicSum_eq_raw_aux (d : ℕ) (hd : 2 ≤ d)
    (χ : AddressedReproduction.Characteristic CriticalDaryLadderSample)
    (χraw : ReproductionField → Address → ℝ → ℝ) (ω : ReproductionField) (s : ℝ)
    (hloc : ∀ a ∈ rawLadderTree ω, (ladderChildren ω a).Finite)
    (hχ : ∀ u, Present ((criticalDaryLadderModel d hd).tree (ω, fun _ => ω)) u →
      χ (ω, fun _ => ω) u = χraw ω (rawAddress ω u)) :
    (criticalDaryLadderModel d hd).characteristicSum χ s (ω, fun _ => ω) =
      ∑' v : Address, (rawLadderTree ω).indicator (fun v =>
        χraw ω v (s - criticalDaryLadderPosition d ω v)) v := by
  classical
  let p : CriticalDaryLadderSample := (ω, fun _ => ω)
  let a : Address → Address := rawAddress ω
  have hbij : Set.BijOn a {u | Present ((criticalDaryLadderModel d hd).tree p) u}
      (rawLadderTree ω) := by
    rw [criticalDaryLadderModel_tree d hd]
    exact criticalDaryLadderAddress_bijOn d ω hloc
  have hb (u : Address) (hu : Present ((criticalDaryLadderModel d hd).tree p) u) :
      (criticalDaryLadderModel d hd).birthTime p u =
        criticalDaryLadderPosition d ω (a u) :=
    criticalDaryLadderModel_birthTime d hd p u hu
  rw [(criticalDaryLadderModel d hd).characteristicSum_eq]
  change (∑' u : Address, {v | Present ((criticalDaryLadderModel d hd).tree p) v}.indicator
    (fun v => χ p v (s - (criticalDaryLadderModel d hd).birthTime p v)) u) = _
  rw [← tsum_subtype]
  let F (u : Address) := χraw ω u (s - criticalDaryLadderPosition d ω u)
  let e := Equiv.ofBijective _ hbij.bijective
  change (∑' u : {u | Present ((criticalDaryLadderModel d hd).tree p) u}, _) = _
  calc
    _ = ∑' u : {u | Present ((criticalDaryLadderModel d hd).tree p) u}, F (e u) := by
      apply tsum_congr
      intro u
      change χ p u (s - (criticalDaryLadderModel d hd).birthTime p u) = F (a u)
      rw [hχ u u.property, hb u u.property]
    _ = ∑' v : rawLadderTree ω, F v := e.tsum_eq (fun v : rawLadderTree ω => F v)
    _ = _ := by rw [tsum_subtype]

/-- The addressed count sum is the raw `d`-ary count `tsum` on a finite-local-litter event. -/
theorem count_characteristicSum_eq_raw (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField)
    (hloc : ∀ a ∈ rawLadderTree ω, (ladderChildren ω a).Finite) :
    (criticalDaryLadderModel d hd).characteristicSum
        (criticalDaryAddressedCountCharacteristic d hd) s (ω, fun _ => ω) =
      ∑' v : Address, (rawLadderTree ω).indicator (fun v =>
        criticalDaryLadderCountCharacteristic d ω v
          (s - criticalDaryLadderPosition d ω v)) v := by
  apply characteristicSum_eq_raw_aux d hd _ _ ω s hloc
  intro u hu
  have hu' : Present (criticalDaryLadderRawTree d ω) u := by
    rw [criticalDaryLadderModel_tree d hd (ω, fun _ => ω)] at hu
    exact hu
  exact congrArg (fun z : LadderDatum => z.2.1)
    (criticalDaryLadderJointData_eq_raw d (ω, fun _ => ω) u hu')

/-- The addressed exponential sum is the raw `d`-ary exponential `tsum`. -/
theorem exponential_characteristicSum_eq_raw (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField)
    (hloc : ∀ a ∈ rawLadderTree ω, (ladderChildren ω a).Finite) :
    (criticalDaryLadderModel d hd).characteristicSum
        (criticalDaryAddressedExponentialCharacteristic d hd) s (ω, fun _ => ω) =
      ∑' v : Address, (rawLadderTree ω).indicator (fun v =>
        criticalDaryLadderExponentialCharacteristic d ω v
          (s - criticalDaryLadderPosition d ω v)) v := by
  apply characteristicSum_eq_raw_aux d hd _ _ ω s hloc
  intro u hu
  have hu' : Present (criticalDaryLadderRawTree d ω) u := by
    rw [criticalDaryLadderModel_tree d hd (ω, fun _ => ω)] at hu
    exact hu
  exact congrArg (fun z : LadderDatum => z.2.2.1)
    (criticalDaryLadderJointData_eq_raw d (ω, fun _ => ω) u hu')

/-- The addressed remainder sum is the raw `d`-ary remainder `tsum`. -/
theorem remainder_characteristicSum_eq_raw (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField)
    (hloc : ∀ a ∈ rawLadderTree ω, (ladderChildren ω a).Finite) :
    (criticalDaryLadderModel d hd).characteristicSum
        (criticalDaryAddressedRemainderCharacteristic d hd) s (ω, fun _ => ω) =
      ∑' v : Address, (rawLadderTree ω).indicator (fun v =>
        criticalDaryLadderRemainderCharacteristic d ω v
          (s - criticalDaryLadderPosition d ω v)) v := by
  apply characteristicSum_eq_raw_aux d hd _ _ ω s hloc
  intro u hu
  have hu' : Present (criticalDaryLadderRawTree d ω) u := by
    rw [criticalDaryLadderModel_tree d hd (ω, fun _ => ω)] at hu
    exact hu
  exact congrArg (fun z : LadderDatum => z.2.2.2)
    (criticalDaryLadderJointData_eq_raw d (ω, fun _ => ω) u hu')

private theorem measurable_crossingKernel_aux {K : ℝ → ℝ} (hK : Measurable K) :
    Measurable (Function.uncurry (crossingKernel K)) :=
  ((hK.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal).ite
    (measurableSet_lt measurable_fst measurable_snd) measurable_const

private theorem discountedKernel_eq_interval_aux {K : ℝ → ℝ} (a : ℝ) :
    discountedKernel K a = ∫⁻ t in Set.Ioo 0 a,
      ENNReal.ofReal (Real.exp (-t) * K (t - a)) ∂volume := by
  have h : (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) * crossingKernel K t a) =
      (Set.Iio a).indicator (fun t => ENNReal.ofReal (Real.exp (-t) * K (t - a))) := by
    funext t
    by_cases ht : t < a <;>
      simp [crossingKernel, ht, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [discountedKernel, h, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]

/-- On a finite litter, a `d`-ary weighted crossing is an integral over its litter measure. -/
private theorem daryWeightedCrossing_eq_litterIntegral (ω : ReproductionField) (u : Address)
    (d : ℕ) (K : ℝ → ℝ) (hK : Measurable K) (hKpos : ∀ x < 0, 0 ≤ K x)
    (hf : (ladderChildren ω u).Finite) (t : ℝ) (ht : 0 ≤ t) :
    daryWeightedCrossing d ω K u t =
      (∫⁻ a, crossingKernel K t a ∂AddressedReproduction.litterMeasure
        (daryLadderReproduction d u ω)).toReal := by
  classical
  let S := ladderChildren ω u
  let l := hf.toFinset.sort (· ≤ ·)
  let A : ℝ → ℝ≥0∞ := crossingKernel K t
  let f (v : Address) := A (daryLadderAge d u v ω)
  have hm : Measurable A := (measurable_crossingKernel_aux hK).comp measurable_prodMk_left
  have hsum : ∑ i : Fin l.length, f (l.get i) = ∑ v ∈ hf.toFinset, f v := by
    refine Finset.sum_bij (fun i _ => l.get i) ?_ ?_ ?_ (by simp)
    · intro i _
      exact (Finset.mem_sort _).mp (List.get_mem l i)
    · intro i _ j _ hij
      exact (Finset.sort_nodup _ _).injective_get hij
    · intro v hv
      have hv' : v ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hv
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv'
      exact ⟨i, Finset.mem_univ _, hi⟩
  rw [daryLadderReproduction, ladderChildrenList, dite_eq_left hf,
    AddressedReproduction.litterMeasure_eq]
  change daryWeightedCrossing d ω K u t =
    (∫⁻ a, A a ∂∑ i : Fin l.length,
      (Measure.dirac (active (ofActive l.length
        (fun j => daryLadderAge d u (l.get j) ω)) i))).toReal
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac' _ hm, active_ofActive]
  rw [hsum, daryWeightedCrossing, ite_eq_left ht]
  have hs : (∑' v : Address, {v | v ∈ S ∧ t < daryLadderAge d u v ω}.indicator (fun v =>
      K (t - daryLadderAge d u v ω)) v) = ∑ v ∈ hf.toFinset, (f v).toReal := by
    rw [sum_eq_tsum_indicator]
    apply tsum_congr
    intro v
    by_cases hv : v ∈ S
    · by_cases ha : t < daryLadderAge d u v ω
      · simp [f, A, crossingKernel, S, hv, ha, hf.coe_toFinset,
          ENNReal.toReal_ofReal (hKpos _ (sub_neg.mpr ha))]
      · simp [f, A, crossingKernel, ha, Set.indicator_apply]
    · simp [S, hv, hf.coe_toFinset]
  rw [hs, ENNReal.toReal_sum]
  intro v _
  simp only [f, A, crossingKernel]
  split <;> simp

/-- Tonelli reduction for a selected `d`-ary characteristic with weight `K`. -/
private theorem discounted_aux (d : ℕ) (hd : 2 ≤ d) (F : LadderDatum → ℝ → ℝ)
    (K : ℝ → ℝ)
    (hF : ∀ r a, F (daryRawJointDatum d r a) = daryWeightedCrossing d r K a)
    (hK : Measurable K) (h0 : ∀ x < 0, 0 ≤ K x) (h1 : ∀ x < 0, K x ≤ 1) :
    (criticalDaryLadderModel d hd).discountedExpectation
        (fun p u => F (darySelectedJointDatum d p u)) =
      (∫⁻ a, discountedKernel K a ∂daryLadderIntensityMeasure d hd).toReal := by
  rw [← intensity_eq_daryLadderIntensityMeasure d hd]
  have hm (t : ℝ) : Measurable (fun p => F (darySelectedJointDatum d p []) t) := by
    have hm0 : Measurable (fun p : CriticalDaryLadderSample =>
        daryWeightedCrossing d p.1 K [] t) :=
      (measurable_daryWeightedCrossing d K hK []).comp
        (measurable_fst.prodMk (measurable_const (a := t)))
    have hfun : (fun p : CriticalDaryLadderSample =>
        F (darySelectedJointDatum d p []) t) =
        (fun p => daryWeightedCrossing d p.1 K [] t) := by
      funext p
      rw [darySelectedJointDatum_nil, hF]
    rw [hfun]
    exact hm0
  have hnonneg (p : CriticalDaryLadderSample) (t : ℝ) :
      0 ≤ F (darySelectedJointDatum d p []) t := by
    rw [darySelectedJointDatum_nil, hF]
    classical
    unfold daryWeightedCrossing
    split_ifs
    · exact tsum_nonneg fun v => Set.indicator_nonneg
        (fun _ hv => h0 _ (sub_neg.mpr hv.2)) v
    · exact le_rfl
  apply discountedExpectation_eq_kernel (criticalDaryLadderModel d hd) _
    hm hnonneg (measurable_criticalDaryLadderModel_reproduction d hd [])
    (criticalDaryLadderModel_hasReproductionIntensity d hd)
    (criticalDaryLadderModel_finiteExpectedLitter d hd) K hK h1
  filter_upwards [darySample_ae_finite d hd] with p hp
  intro t ht
  rw [darySelectedJointDatum_nil, hF]
  have hrep : (criticalDaryLadderModel d hd).reproduction [] p =
      daryLadderReproduction d [] p.1 := by
    change (auxiliaryDaryLadderJointDataAt d p []).1 = _
    rw [auxiliaryDaryLadderJointDataAt_eq_darySelected, darySelectedJointDatum_nil]
    rfl
  rw [hrep]
  exact daryWeightedCrossing_eq_litterIntegral p.1 [] d K hK h0 (hp.1 []) t ht

private theorem lintegral_Ioo_eq_of_interval_aux {a r : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ t ∈ Set.Ioo 0 a, 0 ≤ f t)
    (hi : (∫ t in 0..a, f t) = r) (hr : 0 < r) :
    (∫⁻ t in Set.Ioo 0 a, ENNReal.ofReal (f t) ∂volume) = ENNReal.ofReal r := by
  have hpos : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 a)] f := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    exact h0 t ht
  rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae hpos hf.aestronglyMeasurable] at hi
  have htop : (∫⁻ t in Set.Ioo 0 a, ENNReal.ofReal (f t) ∂volume) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hi
    exact hr.ne' hi.symm
  exact (ENNReal.ofReal_toReal htop).symm.trans (congrArg ENNReal.ofReal hi)

private theorem discountedKernel_count {a : ℝ} (ha : 0 < a) :
    discountedKernel (fun _ => 1) a = 1 - ENNReal.ofReal (Real.exp (-a)) := by
  have hle : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  rw [discountedKernel_eq_interval_aux a]
  simp only [mul_one]
  rw [lintegral_Ioo_eq_of_interval_aux ha (by fun_prop) (fun _ _ => Real.exp_nonneg _) ?_
    (sub_pos.mpr hle), ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  rw [intervalIntegral.integral_comp_neg, integral_exp, neg_zero, Real.exp_zero]

private theorem discountedKernel_exponential (a : ℝ) :
    discountedKernel Real.exp a = ENNReal.ofReal a * ENNReal.ofReal (Real.exp (-a)) := by
  rw [discountedKernel_eq_interval_aux a]
  have he (t : ℝ) : Real.exp (-t) * Real.exp (t - a) = Real.exp (-a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    mul_comm (ENNReal.ofReal (Real.exp (-a)))]

private theorem discountedKernel_remainder {a : ℝ} (ha : 0 < a) :
    discountedKernel (fun x => -x * Real.exp x) a =
      ENNReal.ofReal (a ^ 2 / 2) * ENNReal.ofReal (Real.exp (-a)) := by
  rw [discountedKernel_eq_interval_aux a]
  have h (t : ℝ) : Real.exp (-t) * (-(t - a) * Real.exp (t - a)) =
      (a - t) * Real.exp (-a) := by
    rw [neg_sub, ← mul_left_comm, ← Real.exp_add]
    have he : -t + (t - a) = -a := by ring
    rw [he]
  simp_rw [h, mul_comm (a - _) (Real.exp (-a)), ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm (ENNReal.ofReal (Real.exp (-a))),
    lintegral_Ioo_eq_of_interval_aux (r := a ^ 2 / 2) ha (by fun_prop)
      (fun t ht => sub_nonneg.mpr ht.2.le) ?_ (by positivity)]
  have hm : IntervalIntegrable (fun t : ℝ => t) volume 0 a :=
    continuous_id.intervalIntegrable 0 a
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 a) hm,
    intervalIntegral.integral_const, integral_id]
  ring

private theorem discounted_count_value (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).discountedExpectation
        (criticalDaryAddressedCountCharacteristic d hd) =
      (1 - sharedShiftCriticalTilt d) /
        ((1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d) - 1 := by
  let ρ := sharedShiftCriticalTilt d
  have hρ : 0 < ρ := CriticalDaryDerivativeMartingaleAux.tilt_pos hd
  have hρlt : ρ < 1 - ρ := by
    rw [← (criticalDaryLaw_isCriticalLaw d hd).params.a_eq]
    exact (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_a
  have hden : 0 < (1 - ρ) - ρ := sub_pos.mpr hρlt
  have hbase := discounted_aux d hd (fun z => z.2.1) (fun _ => 1)
    (fun _ _ => rfl) measurable_const (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  have hmd : (∫⁻ a, ENNReal.ofReal (Real.exp (-a)) ∂daryLadderIntensityMeasure d hd) = 1 := by
    rw [← intensity_eq_daryLadderIntensityMeasure d hd]
    exact (malthusianOne_iff (criticalDaryLadderModel d hd)).mp
      (criticalDaryLadderModel_malthusianOne d hd)
  have hpos : ∀ᵐ a ∂daryLadderIntensityMeasure d hd, 0 < a := by
    rw [daryLadderIntensityMeasure, ae_withDensity_iff (by fun_prop)]
    filter_upwards [daryLadderAgeLaw_pos d hd] with a ha
    exact fun _ => ha
  have hmass : (1 : ℝ≥0∞) ≤ daryLadderIntensityMeasure d hd Set.univ := by
    rw [daryLadderIntensityMeasure_mass]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff]
    · exact (le_div_iff₀ hden).mpr (by nlinarith)
    · exact div_nonneg (by linarith) hden.le
  have hC : 0 ≤ (1 - ρ) / ((1 - ρ) - ρ) :=
    div_nonneg (by linarith) hden.le
  have hsub : 0 ≤ (1 - ρ) / ((1 - ρ) - ρ) - 1 := by
    rw [sub_nonneg, le_div_iff₀ hden]
    nlinarith
  change _ = (1 - ρ) / ((1 - ρ) - ρ) - 1
  rw [show (criticalDaryLadderModel d hd).discountedExpectation
      (criticalDaryAddressedCountCharacteristic d hd) =
      (∫⁻ a, discountedKernel (fun _ => 1) a ∂daryLadderIntensityMeasure d hd).toReal by
    have hchar : criticalDaryAddressedCountCharacteristic d hd =
        (fun p u => (darySelectedJointDatum d p u).2.1) := by
      funext p u
      exact congrArg (fun z : LadderDatum => z.2.1)
        (auxiliaryDaryLadderJointDataAt_eq_darySelected d p u)
    rw [hchar]
    exact hbase]
  rw [lintegral_congr_ae (hpos.mono fun _ ha => discountedKernel_count ha),
    lintegral_sub (by fun_prop) (by rw [hmd]; exact ENNReal.one_ne_top)
      (hpos.mono fun _ ha => by simpa using
        ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))),
    lintegral_const, one_mul, daryLadderIntensityMeasure_mass, hmd]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1),
    ENNReal.toReal_ofReal hsub]

private theorem discounted_exponential_value (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).discountedExpectation
        (criticalDaryAddressedExponentialCharacteristic d hd) =
      sharedShiftCriticalTilt d / (1 - sharedShiftCriticalTilt d) := by
  have hbase := discounted_aux d hd (fun z => z.2.2.1) Real.exp (fun _ _ => rfl)
    Real.measurable_exp (fun _ _ => Real.exp_nonneg _)
    (fun _ h => Real.exp_le_one_iff.mpr h.le)
  rw [show (criticalDaryLadderModel d hd).discountedExpectation
      (criticalDaryAddressedExponentialCharacteristic d hd) =
      (∫⁻ a, discountedKernel Real.exp a ∂daryLadderIntensityMeasure d hd).toReal by
    have hchar : criticalDaryAddressedExponentialCharacteristic d hd =
        (fun p u => (darySelectedJointDatum d p u).2.2.1) := by
      funext p u
      exact congrArg (fun z : LadderDatum => z.2.2.1)
        (auxiliaryDaryLadderJointDataAt_eq_darySelected d p u)
    rw [hchar]
    exact hbase]
  rw [lintegral_congr_ae (Filter.Eventually.of_forall discountedKernel_exponential),
    daryLadderIntensityMeasure_discountedMean, ENNReal.toReal_ofReal]
  exact div_nonneg (CriticalDaryDerivativeMartingaleAux.tilt_pos hd).le
    (by linarith [CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd])

private theorem dary_lintegral_pow_expMeasure {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (x ^ n) ∂expMeasure a) =
      ENNReal.ofReal ((n.factorial : ℝ) / a ^ n) := by
  let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have hpos : ∀ᵐ x ∂expMeasure a, 0 ≤ x := by
    have h : ∀ᵐ x ∂expMeasure a, x ∈ Set.Ioi (0 : ℝ) :=
      (mem_ae_iff_prob_eq_one measurableSet_Ioi).2 <| by
        rw [BGW.Probability.expMeasure_Ioi_of_nonneg ha le_rfl]
        simp
    exact h.mono fun _ hx => hx.le
  rw [← ofReal_integral_eq_lintegral_ofReal
    (CriticalDaryNermanRatiosAux.integrable_expMeasure_natPow a ha n)
    (hpos.mono fun _ hx => pow_nonneg hx n),
    CriticalDaryNermanRatiosAux.integral_expMeasure_natPow a ha n]

private theorem discounted_remainder_value (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).discountedExpectation
        (criticalDaryAddressedRemainderCharacteristic d hd) =
      (sharedShiftCriticalTilt d / (1 - sharedShiftCriticalTilt d)) ^ 2 := by
  let ρ := sharedShiftCriticalTilt d
  have hρ : 0 < ρ := CriticalDaryDerivativeMartingaleAux.tilt_pos hd
  have ha : 0 < 1 - ρ := CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd
  have hbase := discounted_aux d hd (fun z => z.2.2.2) (fun x => -x * Real.exp x)
    (fun _ _ => rfl) (by fun_prop) daryRemainderWeight_nonneg
    (fun x _ => daryRemainderWeight_le_one x)
  have hpos : ∀ᵐ a ∂daryLadderIntensityMeasure d hd, 0 < a := by
    rw [daryLadderIntensityMeasure, ae_withDensity_iff (by fun_prop)]
    filter_upwards [daryLadderAgeLaw_pos d hd] with a ha'
    exact fun _ => ha'
  rw [show (criticalDaryLadderModel d hd).discountedExpectation
      (criticalDaryAddressedRemainderCharacteristic d hd) =
      (∫⁻ a, discountedKernel (fun x => -x * Real.exp x) a
        ∂daryLadderIntensityMeasure d hd).toReal by
    have hchar : criticalDaryAddressedRemainderCharacteristic d hd =
        (fun p u => (darySelectedJointDatum d p u).2.2.2) := by
      funext p u
      exact congrArg (fun z : LadderDatum => z.2.2.2)
        (auxiliaryDaryLadderJointDataAt_eq_darySelected d p u)
    rw [hchar]
    exact hbase]
  rw [lintegral_congr_ae (hpos.mono fun _ ha' => discountedKernel_remainder ha'),
    daryLadderDiscountedIntegral d hd _ (by fun_prop), daryLadderAgeLaw_eq,
    lintegral_map (by fun_prop) (by fun_prop)]
  change ((∫⁻ x, ENNReal.ofReal ((ρ * x) ^ 2 / 2) ∂expMeasure (1 - ρ)).toReal) =
    (ρ / (1 - ρ)) ^ 2
  have hterm (x : ℝ) : ENNReal.ofReal ((ρ * x) ^ 2 / 2) =
      ENNReal.ofReal (ρ ^ 2 / 2) * ENNReal.ofReal (x ^ 2) := by
    rw [show (ρ * x) ^ 2 / 2 = (ρ ^ 2 / 2) * x ^ 2 by ring,
      ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  rw [lintegral_const_mul _ (by fun_prop), dary_lintegral_pow_expMeasure ha 2]
  norm_num [Nat.factorial]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp [ha.ne']

/-- Discounting the count characteristic gives the initial-line `1 - exp` integral. -/
theorem count_discountedExpectation_eq_line (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).discountedExpectation
        (criticalDaryAddressedCountCharacteristic d hd) =
      ∫ ω : ReproductionField, ∑' u : Address,
        (NermanRatiosAux.rawLine 0 ω).indicator (fun u =>
          1 - Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  rw [discounted_count_value]
  have hline := CriticalDaryNermanRatiosAux.criticalDary_line_one_sub_exp_aux d hd
  rw [hline]
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd
  have hρ : sharedShiftCriticalTilt d < 1 - sharedShiftCriticalTilt d := by
    rw [← (criticalDaryLaw_isCriticalLaw d hd).params.a_eq]
    exact (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_a
  have heq : (∫ ξ : ℕ → ℝ, Real.exp (sharedShiftCriticalTilt d *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) =
        ∫ x : ℝ, Real.exp (sharedShiftCriticalTilt d * x)
          ∂expMeasure (1 - sharedShiftCriticalTilt d) := by
    rw [← criticalDaryStepLaw_map_undershoot d hd]
    exact (integral_map (f := fun x : ℝ => Real.exp (sharedShiftCriticalTilt d * x))
      (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable (by fun_prop)).symm
  rw [heq, CriticalDaryNermanRatiosAux.integral_expMeasure_exp _ _ ha hρ]

/-- Discounting the exponential characteristic gives the initial-line negative-position
exponential integral. -/
theorem exponential_discountedExpectation_eq_line (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).discountedExpectation
        (criticalDaryAddressedExponentialCharacteristic d hd) =
      ∫ ω : ReproductionField, ∑' u : Address,
        (NermanRatiosAux.rawLine 0 ω).indicator (fun u =>
          -(sharedShiftCriticalTilt d * position 0 ω u) *
            Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  rw [discounted_exponential_value]
  have hline := CriticalDaryNermanRatiosAux.criticalDary_line_neg_tiltedPosition_mul_exp_aux d hd
  rw [hline]
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd
  have heq : (∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) =
        ∫ x : ℝ, x ∂expMeasure (1 - sharedShiftCriticalTilt d) := by
    rw [← criticalDaryStepLaw_map_undershoot d hd]
    exact (integral_map (f := fun x : ℝ => x)
      (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable (by fun_prop)).symm
  rw [heq]
  have hmoment := CriticalDaryNermanRatiosAux.integral_expMeasure_natPow _ ha 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hmoment
  rw [hmoment]
  ring

/-- Discounting the remainder characteristic gives the initial-line square-exponential integral. -/
theorem remainder_discountedExpectation_eq_line (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLadderModel d hd).discountedExpectation
        (criticalDaryAddressedRemainderCharacteristic d hd) =
      ∫ ω : ReproductionField, ∑' u : Address,
        (NermanRatiosAux.rawLine 0 ω).indicator (fun u =>
          (sharedShiftCriticalTilt d * position 0 ω u) ^ 2 / 2 *
            Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  rw [discounted_remainder_value]
  have hline := CriticalDaryNermanRatiosAux.criticalDary_line_sq_tiltedPosition_mul_exp_aux d hd
    (by
      have ha : 0 < 1 - sharedShiftCriticalTilt d :=
        CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd
      have hint := CriticalDaryNermanRatiosAux.integrable_expMeasure_natPow _ ha 2
      rw [← criticalDaryStepLaw_map_undershoot d hd] at hint
      exact hint.comp_aemeasurable
        (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable)
  rw [hline]
  have ha : 0 < 1 - sharedShiftCriticalTilt d :=
    CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd
  have heq : (∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ) ^ 2
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) =
        ∫ x : ℝ, x ^ 2 ∂expMeasure (1 - sharedShiftCriticalTilt d) := by
    rw [← criticalDaryStepLaw_map_undershoot d hd]
    exact (integral_map (f := fun x : ℝ => x ^ 2)
      (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable (by fun_prop)).symm
  rw [heq, CriticalDaryNermanRatiosAux.integral_expMeasure_natPow _ ha 2]
  norm_num [Nat.factorial]
  field_simp [ha.ne']

end BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAuxBridge
