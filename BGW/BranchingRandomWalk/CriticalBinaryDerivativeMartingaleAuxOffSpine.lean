/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingaleAuxDensity

/-!
# Independent subtrees and the second moment of the killed generation sums

Conditioning on the original joint litter allows the child subtrees to be integrated
independently. The mixed term is then bounded by the squared mean weights at the
two child gaps.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

local notation "μ" => (fieldLaw sharedShiftCriticalBinaryLaw)

private def criticalBinaryDerivativeGapWeight (x : ℝ) : ℝ≥0∞ :=
  if 0 < x then ENNReal.ofReal
    (criticalBinaryDerivativeBarrierRenewal x * Real.exp (-criticalBinaryTilt * x)) else 0

private theorem criticalBinaryDerivative_measurable_gapWeight : Measurable criticalBinaryDerivativeGapWeight := by
  unfold criticalBinaryDerivativeGapWeight criticalBinaryDerivativeBarrierRenewal
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

private def criticalBinaryDerivativeGapSumReal (n : ℕ) (a : ℝ) (ω : ReproductionField) : ℝ :=
  ∑ u ∈ generation (tree ω) n,
    if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
      criticalBinaryDerivativeBarrierRenewal (a - position 0 ω u) *
        Real.exp (-criticalBinaryTilt * (a - position 0 ω u))
    else 0

private def criticalBinaryDerivativeGapSum (n : ℕ) (a : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ENNReal.ofReal (criticalBinaryDerivativeGapSumReal n a ω)

private theorem criticalBinaryDerivative_gapSumReal_nonneg (n : ℕ) (a : ℝ) (ω : ReproductionField) :
    0 ≤ criticalBinaryDerivativeGapSumReal n a ω := by
  apply Finset.sum_nonneg
  intro u _
  split
  · rename_i h
    have hx : 0 < a - position 0 ω u := by
      simpa using sub_pos.mpr (h u.length le_rfl)
    exact mul_nonneg (criticalBinaryDerivative_barrierRenewal_pos hx.le).le (Real.exp_pos _).le
  · rfl

private theorem criticalBinaryDerivative_gapSum_of_nonpos {a : ℝ} (ha : a ≤ 0) (n : ℕ)
    (ω : ReproductionField) : criticalBinaryDerivativeGapSum n a ω = 0 := by
  unfold criticalBinaryDerivativeGapSum criticalBinaryDerivativeGapSumReal
  rw [Finset.sum_eq_zero]
  · simp
  · intro u _
    have h : ¬ ∀ k ≤ u.length, position 0 ω (u.take k) < a := fun h =>
      (not_lt_of_ge ha) (by simpa using h 0 (Nat.zero_le _))
    rw [ite_eq_right h]

private theorem criticalBinaryDerivative_gapSum_zero (a : ℝ) (ω : ReproductionField) :
    criticalBinaryDerivativeGapSum 0 a ω = criticalBinaryDerivativeGapWeight a := by
  simp [criticalBinaryDerivativeGapSum, criticalBinaryDerivativeGapSumReal, criticalBinaryDerivativeGapWeight, generation, apply_ite ENNReal.ofReal]

private theorem criticalBinaryDerivative_gapSum_eq_scaled (n : ℕ) (a : ℝ) (ω : ReproductionField) :
    criticalBinaryDerivativeGapSumReal n a ω =
      Real.exp (-criticalBinaryTilt * a) * criticalBinaryDerivativeUpperTruncated criticalBinaryTilt
        ((1 + sharedShiftCriticalRate 2) / 2) a n ω := by
  unfold criticalBinaryDerivativeGapSumReal criticalBinaryDerivativeUpperTruncated
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split
  · rw [show -criticalBinaryTilt * (a - position 0 ω u) =
      -criticalBinaryTilt * a + criticalBinaryTilt * position 0 ω u by ring, Real.exp_add]
    unfold criticalBinaryDerivativeBarrierRenewal
    ring
  · rw [mul_zero]

private theorem criticalBinaryDerivative_gapSum_eq_density {a : ℝ} (ha : 0 < a) (n : ℕ) (ω : ReproductionField) :
    criticalBinaryDerivativeGapSum n a ω = criticalBinaryDerivativeGapWeight a * criticalBinaryDerivativeUpperDensity a n ω := by
  unfold criticalBinaryDerivativeGapSum
  rw [criticalBinaryDerivative_gapSum_eq_scaled, criticalBinaryDerivative_upperDensity_eq ha, criticalBinaryDerivativeGapWeight, ite_eq_left ha,
    ← ENNReal.ofReal_mul (mul_nonneg (criticalBinaryDerivative_barrierRenewal_pos ha.le).le (Real.exp_pos _).le)]
  congr 1
  field_simp [(criticalBinaryDerivative_barrierRenewal_pos ha.le).ne']

private theorem criticalBinaryDerivative_measurable_gapSum (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => criticalBinaryDerivativeGapSum n p.1 p.2) := by
  classical
  let W (u : Address) (p : ℝ × ReproductionField) :=
    if u ∈ generation (tree p.2) n ∧
        ∀ k ≤ u.length, position 0 p.2 (u.take k) < p.1 then
      criticalBinaryDerivativeGapWeight (p.1 - position 0 p.2 u)
    else 0
  have hW (u : Address) : Measurable (W u) := by
    apply Measurable.ite
    · have hgen : MeasurableSet {p : ℝ × ReproductionField | u ∈ generation (tree p.2) n} :=
        (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
          ((measurable_generation n).comp (measurable_tree.comp measurable_snd))
      exact hgen.inter (criticalBinaryDerivative_measurableSet_below u)
    · exact criticalBinaryDerivative_measurable_gapWeight.comp
        (measurable_fst.sub ((measurable_position 0 u).comp measurable_snd))
    · exact measurable_const
  have hsum : Measurable (fun p : ℝ × ReproductionField => ∑' u : Address, W u p) :=
    Measurable.tsum hW
  convert hsum using 1
  funext p
  unfold criticalBinaryDerivativeGapSum criticalBinaryDerivativeGapSumReal
  rw [tsum_eq_sum (s := generation (tree p.2) n), ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun u hu => ?_
    simp only [W, hu, true_and]
    split_ifs with h
    · have hx : 0 < p.1 - position 0 p.2 u := by
        simpa using sub_pos.mpr (h u.length le_rfl)
      rw [criticalBinaryDerivativeGapWeight, ite_eq_left hx]
    · exact ENNReal.ofReal_zero
  · intro u _
    split
    · rename_i h
      have hx : 0 < p.1 - position 0 p.2 u := by
        simpa using sub_pos.mpr (h u.length le_rfl)
      exact mul_nonneg (criticalBinaryDerivative_barrierRenewal_pos hx.le).le (Real.exp_pos _).le
    · rfl
  · intro u hu
    simp [W, hu]

private theorem criticalBinaryDerivative_lintegral_gapSum (n : ℕ) (a : ℝ) :
    (∫⁻ ω, criticalBinaryDerivativeGapSum n a ω ∂μ) = criticalBinaryDerivativeGapWeight a := by
  by_cases ha : 0 < a
  · obtain ⟨Q, hQ, hden⟩ := criticalBinaryDerivative_upperDensity_law ha
    let _ := hQ
    simp_rw [criticalBinaryDerivative_gapSum_eq_density ha]
    rw [lintegral_const_mul _ ((criticalBinaryDerivative_measurable_upperDensity a n).mono
      (criticalGenerationMeasurableSpace_le n) le_rfl),
      criticalBinaryDerivative_density_lintegral (criticalBinaryDerivative_measurable_upperDensity a) hden n, mul_one]
  · simp [criticalBinaryDerivative_gapSum_of_nonpos (le_of_not_gt ha), criticalBinaryDerivativeGapWeight, ha]

private theorem criticalBinaryDerivative_sum_binary_succ {ω : ReproductionField} (hb : (ω []).1 = 2)
    (n : ℕ) (F : Address → ℝ) :
    (∑ u ∈ generation (tree ω) (n + 1), F u) =
      (∑ u ∈ generation (tree (subfield ω 1)) n, F (1 :: u)) +
        ∑ u ∈ generation (tree (subfield ω 2)) n, F (2 :: u) := by
  classical
  rw [generation, degree_tree, hb, Finset.sum_biUnion]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [Finset.sum_image, Finset.sum_image, child_tree_eq ω, child_tree_eq ω]
    all_goals first | (rw [hb]; norm_num) | exact fun _ _ _ _ h => (List.cons.inj h).2
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hi hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hj
    exact hij (Nat.succ.inj (List.cons.inj hw).1).symm

private theorem criticalBinaryDerivative_gapSum_succ {a : ℝ} (ha : 0 < a)
    (n : ℕ) (ω : ReproductionField) (hb : (ω []).1 = 2) :
    criticalBinaryDerivativeGapSum (n + 1) a ω =
      criticalBinaryDerivativeGapSum n (a - (ω []).2 0) (subfield ω 1) +
        criticalBinaryDerivativeGapSum n (a - (ω []).2 1) (subfield ω 2) := by
  have hpos (j : ℕ) (u : Address) : position 0 ω (j :: u) =
      (ω []).2 (j - 1) + position 0 (subfield ω j) u := by
    simp [position_eq_add_sum_increments]
  have htest (j : ℕ) (u : Address) :
      (∀ k ≤ (j :: u).length, position 0 ω ((j :: u).take k) < a) ↔
        ∀ k ≤ u.length, position 0 (subfield ω j) (u.take k) < a - (ω []).2 (j - 1) := by
    constructor
    · intro h k hk
      have h' := h (k + 1) (by simpa using hk)
      rw [List.take_succ_cons, hpos] at h'
      linarith
    · intro h k hk
      cases k with
      | zero => simpa using ha
      | succ k =>
        rw [List.take_succ_cons, hpos]
        have h' := h k (by simpa using hk)
        linarith
  have hsum (j : ℕ) :
      (∑ u ∈ generation (tree (subfield ω j)) n,
        if ∀ k ≤ (j :: u).length, position 0 ω ((j :: u).take k) < a then
          criticalBinaryDerivativeBarrierRenewal (a - position 0 ω (j :: u)) *
            Real.exp (-criticalBinaryTilt * (a - position 0 ω (j :: u)))
        else 0) =
      criticalBinaryDerivativeGapSumReal n (a - (ω []).2 (j - 1)) (subfield ω j) := by
    unfold criticalBinaryDerivativeGapSumReal
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show a - position 0 ω (j :: u) =
      a - (ω []).2 (j - 1) - position 0 (subfield ω j) u by rw [hpos]; ring]
    simp only [htest]
  unfold criticalBinaryDerivativeGapSum
  conv_lhs => rw [criticalBinaryDerivativeGapSumReal, criticalBinaryDerivative_sum_binary_succ hb n, hsum 1, hsum 2]
  exact ENNReal.ofReal_add (criticalBinaryDerivative_gapSumReal_nonneg _ _ _) (criticalBinaryDerivative_gapSumReal_nonneg _ _ _)

private theorem criticalBinaryDerivative_ae_binary_litter :
    ∀ᵐ r ∂sharedShiftCriticalBinaryLaw, r.1 = 2 := by
  have hm : Measurable (fun r : Reproduction => r.1) := measurable_fst
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, sharedShiftCriticalBinaryLaw_map_fst, ae_dirac_iff hs]

private def criticalBinaryDerivativeRootFields (ω : ReproductionField) :
    Reproduction × (Fin 2 → ReproductionField) :=
  (ω [], fun i => subfield ω (i.val + 1))

private theorem criticalBinaryDerivative_measurable_rootFields : Measurable criticalBinaryDerivativeRootFields :=
  (measurable_pi_apply []).prodMk (Measurable.of_eval fun i => measurable_subfield (i.val + 1))

private theorem criticalBinaryDerivative_ae_binary_root : ∀ᵐ ω ∂μ, (ω []).1 = 2 := by
  have h : ∀ᵐ r ∂(μ).map (fun ω => ω []), r.1 = 2 := by
    rw [fieldLaw_map_root]
    exact criticalBinaryDerivative_ae_binary_litter
  exact ae_of_ae_map (measurable_pi_apply []).aemeasurable h

private theorem criticalBinaryDerivative_rootFields_law :
    (μ).map criticalBinaryDerivativeRootFields =
      sharedShiftCriticalBinaryLaw.prod (Measure.pi fun _ : Fin 2 => μ) := by
  have hroot : (μ).restrict {ω | (ω []).1 = 2} = μ :=
    Measure.restrict_eq_self_of_ae_mem criticalBinaryDerivative_ae_binary_root
  have hL : sharedShiftCriticalBinaryLaw.restrict {r | r.1 = 2} =
      sharedShiftCriticalBinaryLaw :=
    Measure.restrict_eq_self_of_ae_mem criticalBinaryDerivative_ae_binary_litter
  unfold criticalBinaryDerivativeRootFields
  simpa only [hroot, hL] using fieldLaw_restrict_root sharedShiftCriticalBinaryLaw 2

private theorem criticalBinaryDerivative_add_square_le {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    2 * x * y ≤ x ^ 2 + y ^ 2 := by
  have h := two_mul_le_add_sq x.toReal y.toReal
  apply ENNReal.ofReal_le_ofReal at h
  simpa only [ENNReal.ofReal_mul
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (ENNReal.toReal_nonneg (a := x))),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx,
    ENNReal.ofReal_toReal hy] using h

private theorem criticalBinaryDerivative_gapWeight_ne_top (x : ℝ) : criticalBinaryDerivativeGapWeight x ≠ ⊤ := by
  unfold criticalBinaryDerivativeGapWeight
  split <;> simp

private theorem criticalBinaryDerivative_independent_square_bound {f g : ReproductionField → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    {u v : ℝ≥0∞} (hu : (∫⁻ x, f x ∂μ) = u) (hv : (∫⁻ x, g x ∂μ) = v)
    (huf : u ≠ ⊤) (hvf : v ≠ ⊤) :
    (∫⁻ p, (f p.1 + g p.2) ^ 2 ∂(μ).prod μ) ≤
      (∫⁻ x, f x ^ 2 ∂μ) + u ^ 2 + ((∫⁻ x, g x ^ 2 ∂μ) + v ^ 2) := by
  have heq (p : ReproductionField × ReproductionField) :
      (f p.1 + g p.2) ^ 2 = f p.1 ^ 2 + g p.2 ^ 2 + 2 * (f p.1 * g p.2) := by ring
  have hf2 : Measurable (fun x => f x ^ 2) := hf.pow_const _
  have hg2 : Measurable (fun x => g x ^ 2) := hg.pow_const _
  have hsum : Measurable (fun p : ReproductionField × ReproductionField =>
      f p.1 ^ 2 + g p.2 ^ 2) :=
    (hf2.comp measurable_fst).add (hg2.comp measurable_snd)
  have hf' : Measurable (fun p : ReproductionField × ReproductionField => f p.1 ^ 2) :=
    hf2.comp measurable_fst
  have hprod : Measurable (fun p : ReproductionField × ReproductionField => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  simp_rw [heq]
  rw [lintegral_add_left hsum _, lintegral_add_left hf' _,
    measurePreserving_fst.lintegral_comp hf2, measurePreserving_snd.lintegral_comp hg2,
    lintegral_const_mul _ hprod,
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable, hu, hv, ← mul_assoc]
  calc
    _ ≤ (∫⁻ x, f x ^ 2 ∂μ) + (∫⁻ x, g x ^ 2 ∂μ) + (u ^ 2 + v ^ 2) :=
      add_le_add_right (criticalBinaryDerivative_add_square_le huf hvf) _
    _ = _ := by ac_rfl

private def criticalBinaryDerivativeGapSecondMoment (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, criticalBinaryDerivativeGapSum n x ω ^ 2 ∂μ

private theorem criticalBinaryDerivative_measurable_gapSecondMoment (n : ℕ) :
    Measurable (criticalBinaryDerivativeGapSecondMoment n) :=
  ((criticalBinaryDerivative_measurable_gapSum n).pow_const 2).lintegral_prod_right'

private abbrev CriticalBinaryDerivativeRootPair := Reproduction × (ReproductionField × ReproductionField)

private def criticalBinaryDerivativeRootPair (ω : ReproductionField) : CriticalBinaryDerivativeRootPair :=
  (ω [], subfield ω 1, subfield ω 2)

private theorem criticalBinaryDerivative_measurable_rootPair : Measurable criticalBinaryDerivativeRootPair :=
  (measurable_pi_apply []).prodMk ((measurable_subfield 1).prodMk (measurable_subfield 2))

private theorem criticalBinaryDerivative_rootPair_law :
    (μ).map criticalBinaryDerivativeRootPair = sharedShiftCriticalBinaryLaw.prod ((μ).prod μ) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ReproductionField)
  have he : (Measure.pi fun _ : Fin 2 => μ).map e = (μ).prod μ :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)).map_eq
  rw [show criticalBinaryDerivativeRootPair = Prod.map id e ∘ criticalBinaryDerivativeRootFields from rfl,
    ← Measure.map_map (measurable_id.prodMap e.measurable) criticalBinaryDerivative_measurable_rootFields,
    criticalBinaryDerivative_rootFields_law, ← Measure.map_prod_map _ _ measurable_id e.measurable,
    he, Measure.map_id]

private theorem criticalBinaryDerivative_measurable_gapAfterDisplacement (n : ℕ) (a : ℝ) (i : ℕ) :
    Measurable (fun p : Reproduction × ReproductionField =>
      criticalBinaryDerivativeGapSum n (a - p.1.2 i) p.2) := by
  have hr : Measurable (fun r : Reproduction => r.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hmap : Measurable (fun p : Reproduction × ReproductionField =>
      (a - p.1.2 i, p.2)) :=
    (measurable_const.sub (hr.comp measurable_fst)).prodMk measurable_snd
  exact Measurable.fun_comp
    (g := fun q : ℝ × ReproductionField => criticalBinaryDerivativeGapSum n q.1 q.2)
    (f := fun p : Reproduction × ReproductionField => (a - p.1.2 i, p.2))
    (criticalBinaryDerivative_measurable_gapSum n) hmap

private theorem criticalBinaryDerivative_measurable_gapSum_at (n : ℕ) (x : ℝ) :
    Measurable (criticalBinaryDerivativeGapSum n x) :=
  Measurable.of_uncurry_left (f := criticalBinaryDerivativeGapSum n) (criticalBinaryDerivative_measurable_gapSum n)

private theorem criticalBinaryDerivative_gapSecondMoment_succ {a : ℝ} (ha : 0 < a) (n : ℕ) :
    criticalBinaryDerivativeGapSecondMoment (n + 1) a ≤
      ∫⁻ z, (criticalBinaryDerivativeGapSecondMoment n (a - z) + criticalBinaryDerivativeGapWeight (a - z) ^ 2)
        ∂intensity sharedShiftCriticalBinaryLaw := by
  let H : CriticalBinaryDerivativeRootPair → ℝ≥0∞ := fun p =>
    (criticalBinaryDerivativeGapSum n (a - p.1.2 0) p.2.1 + criticalBinaryDerivativeGapSum n (a - p.1.2 1) p.2.2) ^ 2
  have hH : Measurable H := by
    have h0 : Measurable (fun p : CriticalBinaryDerivativeRootPair => (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h1 : Measurable (fun p : CriticalBinaryDerivativeRootPair => (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact (((criticalBinaryDerivative_measurable_gapAfterDisplacement n a 0).comp h0).add
      ((criticalBinaryDerivative_measurable_gapAfterDisplacement n a 1).comp h1)).pow_const _
  let K (z : ℝ) := criticalBinaryDerivativeGapSecondMoment n (a - z) + criticalBinaryDerivativeGapWeight (a - z) ^ 2
  have hK : Measurable K := by
    have hgap : Measurable (fun z : ℝ => a - z) := measurable_const.sub measurable_id
    exact ((criticalBinaryDerivative_measurable_gapSecondMoment n).comp hgap).add
      ((criticalBinaryDerivative_measurable_gapWeight.comp hgap).pow_const _)
  calc
    criticalBinaryDerivativeGapSecondMoment (n + 1) a = ∫⁻ ω, H (criticalBinaryDerivativeRootPair ω) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [criticalBinaryDerivative_ae_binary_root] with ω hω
      exact congrArg (· ^ (2 : ℕ)) (criticalBinaryDerivative_gapSum_succ ha n ω hω)
    _ = ∫⁻ p, H p ∂((μ).map criticalBinaryDerivativeRootPair) :=
      (lintegral_map hH criticalBinaryDerivative_measurable_rootPair).symm
    _ = ∫⁻ r, (∫⁻ fs, H (r, fs) ∂(μ).prod μ) ∂sharedShiftCriticalBinaryLaw := by
      rw [criticalBinaryDerivative_rootPair_law, lintegral_prod _ hH.aemeasurable]
    _ ≤ ∫⁻ r, ∑ i : Fin r.1, K (r.2 i) ∂sharedShiftCriticalBinaryLaw := by
      apply lintegral_mono_ae
      filter_upwards [criticalBinaryDerivative_ae_binary_litter] with r hr
      have hr' : (∑ i : Fin r.1, K (r.2 i)) = K (r.2 0) + K (r.2 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => K (r.2 i)), hr,
          Finset.sum_range_succ, Finset.sum_range_one]
      rw [hr']
      exact criticalBinaryDerivative_independent_square_bound (criticalBinaryDerivative_measurable_gapSum_at n (a - r.2 0))
        (criticalBinaryDerivative_measurable_gapSum_at n (a - r.2 1)) (criticalBinaryDerivative_lintegral_gapSum _ _)
        (criticalBinaryDerivative_lintegral_gapSum _ _) (criticalBinaryDerivative_gapWeight_ne_top _) (criticalBinaryDerivative_gapWeight_ne_top _)
    _ = _ := (lintegral_intensity sharedShiftCriticalBinaryLaw hK).symm

end BGW.BranchingRandomWalk
