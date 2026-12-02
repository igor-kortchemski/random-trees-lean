/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryOvershootMoments
public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared
public import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWeightedExit
public import BGW.BranchingRandomWalk.UpperExitIndependence

/-!
# Exit configuration and first/second exponential moments for the `d`-ary AHZ proof.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open CriticalDaryProgenyEstimatesAux

open scoped Classical in
/-- The first-strict-upper-exit configuration in original `d`-ary coordinates. -/
private def criticalDaryExitConfig (d : ℕ) (L x : ℝ) (ω : ReproductionField)
    (u : Address) : ℝ :=
  if ω ∈ upperExitEvent L x u then
    Real.exp (sharedShiftCriticalTilt d * (position x ω u - L)) else 0

/-- The total exponential exit weight. -/
private def criticalDaryExitWeight (d : ℕ) (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u, ENNReal.ofReal (criticalDaryExitConfig d L x ω u)

private theorem criticalDaryExitConfig_nonneg (d : ℕ) (L x : ℝ)
    (ω : ReproductionField) (u : Address) : 0 ≤ criticalDaryExitConfig d L x ω u := by
  unfold criticalDaryExitConfig
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

private theorem measurable_criticalDaryExitConfig (d : ℕ) (L x : ℝ) :
    Measurable (criticalDaryExitConfig d L x) := by
  classical
  refine Measurable.of_eval fun u => ?_
  exact Measurable.ite (measurableSet_upperExitEvent L x u)
    (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_position x u).sub measurable_const))) measurable_const

private theorem measurable_criticalDaryExitWeight (d : ℕ) (L x : ℝ) :
    Measurable (criticalDaryExitWeight d L x) := by
  unfold criticalDaryExitWeight
  exact Measurable.tsum fun u =>
    ((measurable_pi_apply u).comp (measurable_criticalDaryExitConfig d L x)).ennreal_ofReal

/-- I4's first-exponential-moment bound, in the configuration notation used by K. -/
private theorem daryLeafTail_firstExponentialMoment_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ L x : ℝ,
      0 ≤ x → x ≤ L → 1 ≤ sharedShiftCriticalTilt d * L →
      (ENNReal.ofReal (L * Real.exp (sharedShiftCriticalTilt d * L))) *
        criticalDaryHighBarrierExponentialMoment d hd 0 L x ≤
          C * ENNReal.ofReal ((1 + x) * Real.exp (sharedShiftCriticalTilt d * x)) :=
  criticalDaryHighBarrierFirstExponentialMoment_le d hd

/-- I4's higher-exponential-moment bound at zero start. -/
private theorem daryLeafTail_higherExponentialMoment_zero_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ L : ℝ,
      1 ≤ sharedShiftCriticalTilt d * L →
      (ENNReal.ofReal (L * Real.exp (sharedShiftCriticalTilt d * L))) *
        criticalDaryHighBarrierExponentialMoment d hd ε L 0 ≤ C :=
  criticalDaryHighBarrierHigherExponentialMoment_zero_le d hd

private theorem daryLeafTail_sum_testedGeneration_zero (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) :
    (∑ u ∈ testedGeneration ω (ExitAt box exit x ω) 0, w (position x ω u)) =
      if x ∈ exit then w x else 0 := by
  by_cases hx : x ∈ exit <;> simp [testedGeneration, generation, ExitAt,
    Finset.filter_singleton, hx]

private theorem daryLeafTail_sum_testedGeneration_succ (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) (k : ℕ) :
    (∑ u ∈ testedGeneration ω (ExitAt box exit x ω) (k + 1), w (position x ω u)) =
      if x ∈ box then ∑ j ∈ Finset.range (ω []).1,
        ∑ v ∈ testedGeneration (subfield ω (j + 1))
          (ExitAt box exit (x + (ω []).2 j) (subfield ω (j + 1))) k,
          w (position (x + (ω []).2 j) (subfield ω (j + 1)) v)
      else 0 := by
  have hset := eq_biUnion_image_cons ω k (testedGeneration ω (ExitAt box exit x ω) (k + 1))
    (fun j => testedGeneration (subfield ω (j + 1))
      (fun u => ExitAt box exit x ω ((j + 1) :: u)) k)
    (ExitAt box exit x ω) (fun j u => ExitAt box exit x ω ((j + 1) :: u))
    (fun u => by simp [testedGeneration]) (fun j u => by simp [testedGeneration])
    (fun j u => Iff.rfl)
  have hdisj : (↑(Finset.range (ω []).1) : Set ℕ).PairwiseDisjoint fun j =>
      (testedGeneration (subfield ω (j + 1))
        (fun u => ExitAt box exit x ω ((j + 1) :: u)) k).image (List.cons (j + 1)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w', _, he⟩ := Finset.mem_image.mp hv
    exact hij (by simpa using (List.cons.inj he).1.symm)
  rw [hset, Finset.sum_biUnion hdisj]
  by_cases hx : x ∈ box
  · rw [ite_eq_left hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2)]
    have hfilt : testedGeneration (subfield ω (j + 1))
        (fun u => ExitAt box exit x ω ((j + 1) :: u)) k =
        testedGeneration (subfield ω (j + 1))
          (ExitAt box exit (x + (ω []).2 j) (subfield ω (j + 1))) k := by
      unfold testedGeneration
      refine Finset.filter_congr fun v _ => ?_
      rw [exitAt_cons]
      simp [hx]
    rw [hfilt]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [position_cons]
    simp
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    simp only [testedGeneration, Finset.mem_filter] at hv
    exact absurd ((exitAt_cons box exit x ω (j + 1) v).mp hv.2).1 hx

/-- The weighted exit sum at depth zero. -/
private theorem daryLeafTail_weighted_zero (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) :
    CriticalDaryOvershootMoments.weightedUpperExitCount box exit w 0 x ω = if x ∈ exit then w x else 0 := by
  rw [CriticalDaryOvershootMoments.weightedUpperExitCount, Finset.sum_range_one, daryLeafTail_sum_testedGeneration_zero]

/-- The root recursion of the weighted exit sum. -/
private theorem daryLeafTail_weighted_succ (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (n : ℕ)
    (x : ℝ)
    (ω : ReproductionField) :
    CriticalDaryOvershootMoments.weightedUpperExitCount box exit w (n + 1) x ω = (if x ∈ exit then w x else 0) +
      if x ∈ box then ∑ j ∈ Finset.range (ω []).1,
        CriticalDaryOvershootMoments.weightedUpperExitCount box exit w n (x + (ω []).2 j) (subfield ω (j + 1)) else
          0 := by
  unfold CriticalDaryOvershootMoments.weightedUpperExitCount
  rw [Finset.sum_range_succ', daryLeafTail_sum_testedGeneration_zero, add_comm]
  simp_rw [daryLeafTail_sum_testedGeneration_succ]
  by_cases hb : x ∈ box
  · simp only [hb, ↓reduceIte]
    rw [Finset.sum_comm]
  · simp [hb]

/-- The root recursion for a root litter of size `d`, as a sum over `Fin d`. -/
private theorem daryLeafTail_weighted_succ_of_count {box exit : Set ℝ} {w : ℝ → ℝ≥0∞}
    {n : ℕ} {x : ℝ}
    {ω : ReproductionField} {d : ℕ} (hω : (ω []).1 = d) :
    CriticalDaryOvershootMoments.weightedUpperExitCount box exit w (n + 1) x ω =
      (if x ∈ exit then w x else 0) + if x ∈ box then
      ∑ i : Fin d, CriticalDaryOvershootMoments.weightedUpperExitCount box exit w n
        (x + (ω []).2 i.val) (subfield ω (i.val + 1))
      else 0 := by
  rw [daryLeafTail_weighted_succ, hω, Fin.sum_univ_eq_sum_range
    (fun j => CriticalDaryOvershootMoments.weightedUpperExitCount box exit w n (x + (ω []).2 j) (subfield ω (j + 1)))]


namespace CriticalDaryLeafTailExitWeight

open CriticalDaryProgenyEstimatesAux

/-- A weighted version of M_A's general ordered-pair second-moment induction. -/
private theorem weighted_sq_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {L : ℝ} (W F G : ℝ → ℝ≥0∞)
    (hW : Measurable W) (hG : Measurable G)
    (hFstep : ∀ z ∈ Icc 0 L, (∫⁻ u, F (z + u) ∂intensity R) ≤ F z)
    (hterm : ∀ z ∈ Ioi L, W z ^ 2 ≤ G z)
    (hstep : ∀ z ∈ Icc 0 L, (∫⁻ u, G (z + u) ∂intensity R) +
      (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        F (z + r.2 i.val) * F (z + r.2 j.val) ∂R) ≤ G z)
    (hWle : ∀ z, W z ≤ F z) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W n x ω ^ 2
      ∂fieldLaw R) ≤ G x := by
  have hdisj : Disjoint (Icc 0 L) (Ioi L) :=
    disjoint_left.mpr fun _ hz hz' => not_lt_of_ge hz.2 hz'
  have hm (n : ℕ) : Measurable (fun p : ℝ × ReproductionField =>
      CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W n p.1 p.2) :=
    CriticalDaryOvershootMoments.measurable_weightedUpperExitCount measurableSet_Icc measurableSet_Ioi hW n
  have hmean (n : ℕ) (z : ℝ) :
      (∫⁻ ω, CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W n z ω
        ∂fieldLaw R) ≤ F z :=
    CriticalDaryOvershootMoments.lintegral_weightedUpperExitCount_le hR measurableSet_Icc measurableSet_Ioi hW
      (fun y _ => hWle y) hFstep (fun y hy hy' => (hdisj.le_bot ⟨hy, hy'⟩).elim) n z
  have hbase (z : ℝ) :
      ((if z ∈ Ioi L then W z else 0) : ℝ≥0∞) ^ 2 ≤ G z := by
    by_cases hz : z ∈ Ioi L
    · simpa [hz] using hterm z hz
    · simp [hz]
  induction n generalizing x with
  | zero =>
    have heq (ω : ReproductionField) :
        CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W 0 x ω ^ 2 =
          ((if x ∈ Ioi L then W x else 0) : ℝ≥0∞) ^ 2 := by
      rw [daryLeafTail_weighted_zero]
      rfl
    rw [lintegral_congr heq, lintegral_const, measure_univ, mul_one]
    exact hbase x
  | succ n ih =>
    by_cases hx : x ∈ Icc 0 L
    · have hnx : x ∉ Ioi L := disjoint_left.mp hdisj hx
      have hC : (fun ω => CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W (n + 1)
          x ω ^ 2) =ᵐ[fieldLaw R] fun ω =>
          (∑ i : Fin d, CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W n
            (x + (ω []).2 i.val) (subfield ω (i.val + 1))) ^ 2 := by
        filter_upwards [ae_forall_count_eq R d hR] with ω hω
        simp [daryLeafTail_weighted_succ_of_count (hω []), hx, hnx]
      rw [lintegral_congr_ae hC]
      exact (lintegral_children_sq_le hR (hm n) hG (hmean n) ih x).trans (hstep x hx)
    · have hC : (fun ω => CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W (n + 1)
          x ω ^ 2) =ᵐ[fieldLaw R]
          fun _ => ((if x ∈ Ioi L then W x else 0) : ℝ≥0∞) ^ 2 := by
        filter_upwards [ae_forall_count_eq R d hR] with ω hω
        simp [daryLeafTail_weighted_succ_of_count (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      exact hbase x

private theorem weighted_total_sq_le {R : Measure Reproduction} [IsProbabilityMeasure R]
    {d : ℕ} (hR : R.map Prod.fst = Measure.dirac d) {L x : ℝ}
    (W F G : ℝ → ℝ≥0∞) (hW : Measurable W) (hG : Measurable G)
    (hFstep : ∀ z ∈ Icc 0 L, (∫⁻ u, F (z + u) ∂intensity R) ≤ F z)
    (hterm : ∀ z ∈ Ioi L, W z ^ 2 ≤ G z)
    (hstep : ∀ z ∈ Icc 0 L, (∫⁻ u, G (z + u) ∂intensity R) +
      (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        F (z + r.2 i.val) * F (z + r.2 j.val) ∂R) ≤ G z)
    (hWle : ∀ z, W z ≤ F z) :
    (∫⁻ ω, (∑' n, ∑ u ∈ testedGeneration ω
      (ExitAt (Icc 0 L) (Ioi L) x ω) n, W (position x ω u)) ^ 2 ∂fieldLaw R) ≤ G x := by
  have hm (n : ℕ) : Measurable (CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W n x) := by
    have hp : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using
      (CriticalDaryOvershootMoments.measurable_weightedUpperExitCount measurableSet_Icc measurableSet_Ioi hW n).comp hp
  simp_rw [← CriticalDaryOvershootMoments.iSup_weightedUpperExitCount]
  have he (ω : ReproductionField) :
      (⨆ n, CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W n x ω) ^ 2 =
        ⨆ n, CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W n x ω ^ 2 := by
    let f : ℕ → ℝ≥0∞ := fun n =>
      CriticalDaryOvershootMoments.weightedUpperExitCount (Icc 0 L) (Ioi L) W n x ω
    change (⨆ n, f n) ^ 2 = ⨆ n, f n ^ 2
    simp only [pow_two, ENNReal.iSup_mul, ENNReal.mul_iSup]
    refine le_antisymm (iSup_le fun n => iSup_le fun m => ?_)
      (iSup_le fun n => (le_iSup (fun m => f m * f n) n).trans
        (le_iSup (fun k => ⨆ m, f m * f k) n))
    exact (mul_le_mul'
      (CriticalDaryOvershootMoments.weightedUpperExitCount_mono _ _ _ _ _ (le_max_right n m))
      (CriticalDaryOvershootMoments.weightedUpperExitCount_mono _ _ _ _ _ (le_max_left n m))).trans
      (le_iSup (fun k => f k * f k) (max n m))

  rw [lintegral_congr (fun ω => he ω),
    lintegral_iSup (fun n => (hm n).pow_const 2) (fun _ _ hnm ω =>
      pow_le_pow_left' (CriticalDaryOvershootMoments.weightedUpperExitCount_mono _ _ _ _ _ hnm) 2)]
  exact iSup_le fun n => weighted_sq_le hR W F G hW hG hFstep hterm hstep hWle n x

end CriticalDaryLeafTailExitWeight

namespace CriticalDaryLeafTailExitWeight

open CriticalDaryProgenyEstimatesAux


private theorem daryLeafTail_lintegral_intensity_two_rho (d : ℕ) (hd : 2 ≤ d) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (2 * (sharedShiftCriticalTilt d) * u)) ∂intensity
      (sharedShiftCriticalDaryLaw d hd)) = (d : ℝ≥0∞) := by
  have hlam : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos ((by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hρ := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hrr := (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_half
  have hform := exponentialIntensity_sharedShiftLaw_exp (Measure.dirac d) hlam
    (show -sharedShiftCriticalRate d < 2 * (sharedShiftCriticalTilt d) ∧ 2 *
      (sharedShiftCriticalTilt d) < 1 by
      have hρ1 := sharedShiftCriticalTilt_lt_one ((by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
      rw [sharedShiftCriticalTilt_eq] at hrr ⊢
      constructor <;> linarith)
  change exponentialIntensity (sharedShiftCriticalDaryLaw d hd) (2 * (sharedShiftCriticalTilt
    d)) = (d : ℝ≥0∞)
  have hform' : exponentialIntensity (sharedShiftCriticalDaryLaw d hd) (2 *
    (sharedShiftCriticalTilt d)) =
      (d : ℝ≥0∞) * ENNReal.ofReal
        (sharedShiftCriticalRate d /
          ((1 - 2 * (sharedShiftCriticalTilt d)) * (sharedShiftCriticalRate d + 2 *
            (sharedShiftCriticalTilt d)))) := by
    simpa only [sharedShiftCriticalDaryLaw,
      CriticalDaryProgenyEstimatesAux.offspringMean_dirac_natCast] using hform
  calc
    exponentialIntensity (sharedShiftCriticalDaryLaw d hd) (2 * (sharedShiftCriticalTilt d)) =
        (d : ℝ≥0∞) * ENNReal.ofReal
        (sharedShiftCriticalRate d /
          ((1 - 2 * (sharedShiftCriticalTilt d)) *
            (sharedShiftCriticalRate d + 2 * (sharedShiftCriticalTilt d)))) := hform'
    _ = ENNReal.ofReal ((d : ℝ) *
        (sharedShiftCriticalRate d /
          ((1 - 2 * (sharedShiftCriticalTilt d)) *
            (sharedShiftCriticalRate d + 2 * (sharedShiftCriticalTilt d))))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (d : ℝ) := by
      congr 1
      have hleft : 1 - 2 * (sharedShiftCriticalTilt d) = sharedShiftCriticalRate d := by
        rw [sharedShiftCriticalTilt_eq]
        ring
      rw [hleft]
      have hadd : sharedShiftCriticalRate d + 2 * (sharedShiftCriticalTilt d) = 1 := by
        rw [sharedShiftCriticalTilt_eq]
        ring
      rw [hadd]
      field_simp [hlam.ne']
    _ = (d : ℝ≥0∞) := ENNReal.ofReal_natCast d


private theorem daryLeafTail_lintegral_intensity_rho (d : ℕ) (hd : 2 ≤ d) (b : ℝ) :
    (∫⁻ u, ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (b + u))) ∂intensity
      (sharedShiftCriticalDaryLaw d hd)) =
      ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * b)) := by
  let _ := criticalDaryStepLaw_probability d hd
  let _ : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt d)) := by
    rw [← criticalDaryStepLaw_eq_laplaceLaw d hd]
    infer_instance
  have h := (criticalDaryLaw_isCriticalLaw d hd).lintegral_step b
    (g := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
  simpa only [lintegral_const, measure_univ, one_mul, mul_one] using h

/-- The residual of the tilted Laplace step at rate `(sharedShiftCriticalTilt d)`:
`∫_{u > t} e^{(sharedShiftCriticalTilt d) (u - t)} dQ = (1 - sharedShiftCriticalTilt d) / ((1 -
  sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d)) · (criticalDaryStepLaw d hd)(t, ∞)`. -/
private theorem daryLeafTail_lintegral_rhoResidual (d : ℕ) (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ u in Ioi t, ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (u - t)))
      ∂(criticalDaryStepLaw d hd)) =
      ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) / ((1 - sharedShiftCriticalTilt d) -
        (sharedShiftCriticalTilt d))) * (criticalDaryStepLaw d hd) (Ioi t) := by
  have ha : 0 < (1 - sharedShiftCriticalTilt d) := (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
  have hρa : 0 < (1 - sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d) := sub_pos.mpr
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_a
  rw [criticalDaryStepLaw_eq_laplaceLaw, laplaceLaw_Ioi ha ht, laplaceLaw, restrict_withDensity
    measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have he : (fun u : ℝ => ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) / 2 * Real.exp (-(1 -
    sharedShiftCriticalTilt d) * |u|)) *
      ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (u - t)))) =ᵐ[volume.restrict (Ioi t)]
      (fun u => ENNReal.ofReal
        (((1 - sharedShiftCriticalTilt d) / 2 * Real.exp (-(sharedShiftCriticalTilt d) * t)) *
          Real.exp (-((1 - sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d)) * u))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [abs_of_nonneg (ht.trans hu.le), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal,
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -((1 - sharedShiftCriticalTilt d) -
      (sharedShiftCriticalTilt d)) < 0),
    ← ENNReal.ofReal_mul (by positivity)]
  · congr 1
    rw [neg_div_neg_eq]
    have hexp : Real.exp (-(1 - sharedShiftCriticalTilt d) * t) = Real.exp
      (-(sharedShiftCriticalTilt d) * t) * Real.exp (-((1 - sharedShiftCriticalTilt d) -
        (sharedShiftCriticalTilt d)) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp
  · exact (integrableOn_exp_mul_Ioi (by linarith : -((1 - sharedShiftCriticalTilt d) -
    (sharedShiftCriticalTilt d)) < 0) t).const_mul _
  · exact ae_of_all _ fun _ => by positivity

/-- The second-moment harmonic weight: `e^{(sharedShiftCriticalTilt d) (z - L)}` times `(1 -
  sharedShiftCriticalTilt d) / ((1 - sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d))`
    times the
upper-exit probability inside the interval, and times `e^{(sharedShiftCriticalTilt d) (z - L)}`
  above it. -/
private def daryLeafTailSecondWeight (d : ℕ) (_hd : 2 ≤ d) (L z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (z - L))) *
    ((Icc 0 L).indicator (fun y => ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) / ((1 -
      sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d))) *
        ENNReal.ofReal (upperProfile (1 - sharedShiftCriticalTilt d) L y)) z +
      (Ioi L).indicator (fun y => ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (y -
        L)))) z)

private theorem measurable_daryLeafTailSecondWeight (d : ℕ) (hd : 2 ≤ d) (L : ℝ) : Measurable
  (daryLeafTailSecondWeight d hd L) := by
  unfold daryLeafTailSecondWeight upperProfile
  exact (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp
    ((sharedShiftCriticalTilt d) * (y - L))))).mul
    (((by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) /
      ((1 - sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d))) *
      ENNReal.ofReal ((1 + (1 - sharedShiftCriticalTilt d) * y) / (2 + (1 -
        sharedShiftCriticalTilt d) * L)))).indicator measurableSet_Icc).add
      ((by fun_prop : Measurable (fun y : ℝ =>
        ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (y - L))))).indicator
          measurableSet_Ioi))

private theorem daryLeafTailSecondWeight_step (d : ℕ) (hd : 2 ≤ d) {L z : ℝ} (hz : z ∈ Icc 0 L) :
    (∫⁻ u, daryLeafTailSecondWeight d hd L (z + u) ∂intensity (sharedShiftCriticalDaryLaw d hd)) ≤
      daryLeafTailSecondWeight d hd L z := by
  let f (u : ℝ) := (Icc 0 L).indicator (fun y => ENNReal.ofReal (upperProfile (1 -
    sharedShiftCriticalTilt d) L y)) (z + u)
  have hf : Measurable f :=
    ((by unfold upperProfile; fun_prop : Measurable (fun y =>
      ENNReal.ofReal (upperProfile (1 - sharedShiftCriticalTilt d) L y))).indicator
        measurableSet_Icc).comp
      (measurable_const.add measurable_id)
  have ht : 0 ≤ L - z := sub_nonneg.mpr hz.2
  have hW (u : ℝ) : daryLeafTailSecondWeight d hd L (z + u) =
      ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * ((z - L) + u))) *
        (ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) / ((1 - sharedShiftCriticalTilt d) -
          (sharedShiftCriticalTilt d))) * f u + (Ioi (L - z)).indicator
          (fun v => ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (v - (L - z))))) u)
            := by
    have hroot : z + u - L = (z - L) + u := by ring
    have hupper : z + u ∈ Ioi L ↔ u ∈ Ioi (L - z) := by
      simp only [mem_Ioi]
      constructor <;> intro h <;> linarith
    change L < z + u ↔ L - z < u at hupper
    simp [daryLeafTailSecondWeight, f, hroot, indicator_apply, mul_ite, hupper,
      show z - L + u = u - (L - z) by ring]
  have hB (u : ℝ) : upperBoundary (1 - sharedShiftCriticalTilt d) L (z + u) =
      f u + (Ioi (L - z)).indicator 1 u := by
    by_cases hb : z + u ∈ Icc 0 L
    · have ht' : u ∉ Ioi (L - z) := by
        intro hu
        have hn : ¬ L < z + u := by linarith [hb.2]
        change L - z < u at hu
        exact hn (by linarith)
      simp [f, upperBoundary, hb, ht']
    · have hiff : L - z < u ↔ L < z + u := by constructor <;> intro h <;> linarith
      dsimp only [f]
      rw [upperBoundary, ite_eq_right hb, indicator_of_notMem hb, zero_add]
      simp [indicator_apply, hiff]
  let g := (Ioi (L - z)).indicator
    (fun u => ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (u - (L - z)))))
  have hg : Measurable g :=
    (by fun_prop : Measurable (fun u =>
      ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (u - (L - z)))))).indicator
        measurableSet_Ioi
  simp_rw [hW]
  change (∫⁻ u, ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * ((z - L) + u))) *
      (ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) / ((1 - sharedShiftCriticalTilt d) -
        (sharedShiftCriticalTilt d))) * f u + g u) ∂intensity (sharedShiftCriticalDaryLaw d hd)) ≤ _
  have hfc : Measurable (fun u => ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) / ((1 -
    sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d))) * f u) :=
    measurable_const.mul hf
  have hts : (∫⁻ u, ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * ((z - L) + u))) *
      (ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) /
        ((1 - sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d))) * f u + g u)
      ∂intensity (sharedShiftCriticalDaryLaw d hd)) =
      ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (z - L))) *
        ∫⁻ u, ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) /
          ((1 - sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d))) * f u + g u
          ∂(criticalDaryStepLaw d hd) := by
    rw [criticalDaryStepLaw_eq_laplaceLaw d hd]
    exact (criticalDaryLaw_isCriticalLaw d hd).lintegral_step (z - L)
      (g := fun u => ENNReal.ofReal ((1 - sharedShiftCriticalTilt d) /
        ((1 - sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d))) * f u + g u)
      (hfc.add hg)
  rw [hts, lintegral_add_left hfc, lintegral_const_mul _ hf]
  dsimp only [g]
  rw [lintegral_indicator measurableSet_Ioi, daryLeafTail_lintegral_rhoResidual d hd ht, ← mul_add,
    ← lintegral_indicator_one (μ := (criticalDaryStepLaw d hd)) measurableSet_Ioi, ←
      lintegral_add_left hf]
  simp_rw [← hB]
  rw [criticalDaryStepLaw_eq_laplaceLaw d hd]
  rw [lintegral_upperBoundary (criticalDaryLaw_isCriticalLaw d hd).params.a_pos hz]
  have hnot : z ∉ Ioi L := not_lt.mpr hz.2
  simp only [daryLeafTailSecondWeight, indicator_of_mem hz, indicator_of_notMem hnot, add_zero,
    le_refl]

/-- The real form of the second-moment harmonic weight. -/
private def daryLeafTailSecondProfile (d : ℕ) (_hd : 2 ≤ d) (L y : ℝ) : ℝ :=
  Real.exp ((sharedShiftCriticalTilt d) * (y - L)) * (if y ∈ Icc 0 L then (1 -
    sharedShiftCriticalTilt d) / ((1 - sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt
      d)) * upperProfile (1 - sharedShiftCriticalTilt d) L y
    else if L < y then Real.exp ((sharedShiftCriticalTilt d) * (y - L)) else 0)

private theorem daryLeafTail_upperProfile_nonneg (d : ℕ) (hd : 2 ≤ d) {L y : ℝ} (hy : y ∈ Icc 0 L) :
    0 ≤ upperProfile (1 - sharedShiftCriticalTilt d) L y := by
  have ha := (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
  have hL : 0 ≤ L := hy.1.trans hy.2
  have := hy.1
  unfold upperProfile
  positivity

private theorem daryLeafTail_c_nonneg (d : ℕ) (hd : 2 ≤ d) : 0 ≤ (1 - sharedShiftCriticalTilt d) /
  ((1 - sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d)) :=
  div_nonneg (criticalDaryLaw_isCriticalLaw d hd).params.a_pos.le (sub_pos.mpr
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_a).le

private theorem daryLeafTailSecondProfile_nonneg (d : ℕ) (hd : 2 ≤ d) (L y : ℝ) : 0 ≤
  daryLeafTailSecondProfile d hd L y := by
  unfold daryLeafTailSecondProfile
  refine mul_nonneg (Real.exp_nonneg _) ?_
  split_ifs with h₁ h₂
  · exact mul_nonneg (daryLeafTail_c_nonneg d hd) (daryLeafTail_upperProfile_nonneg d hd h₁)
  · exact Real.exp_nonneg _
  · exact le_rfl

private theorem daryLeafTailSecondWeight_eq (d : ℕ) (hd : 2 ≤ d) (L y : ℝ) :
    daryLeafTailSecondWeight d hd L y = ENNReal.ofReal (daryLeafTailSecondProfile d hd L y) := by
  by_cases hy : y ∈ Icc 0 L
  · have hn : y ∉ Ioi L := not_lt.mpr hy.2
    simp only [daryLeafTailSecondWeight, daryLeafTailSecondProfile, indicator_of_mem hy,
      indicator_of_notMem hn, add_zero, ite_eq_left hy]
    rw [← ENNReal.ofReal_mul (daryLeafTail_c_nonneg d hd), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · by_cases hy' : L < y
    · have hm : y ∈ Ioi L := hy'
      simp only [daryLeafTailSecondWeight, daryLeafTailSecondProfile, indicator_of_notMem hy,
        indicator_of_mem hm, zero_add, ite_eq_right hy, ite_eq_left hy']
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · have hm : y ∉ Ioi L := hy'
      simp [daryLeafTailSecondWeight, daryLeafTailSecondProfile, hy, hy']

private theorem measurable_daryLeafTailSecondProfile (d : ℕ) (hd : 2 ≤ d) (L : ℝ) : Measurable
  (daryLeafTailSecondProfile d hd L) := by
  unfold daryLeafTailSecondProfile upperProfile
  exact (by fun_prop : Measurable fun y : ℝ => Real.exp ((sharedShiftCriticalTilt d) * (y - L))).mul
    (Measurable.ite measurableSet_Icc (by fun_prop)
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
        measurable_const))

/-- The second-moment supersolution `G = 2 W₂ + e^{(sharedShiftCriticalTilt d) y - 2
  (sharedShiftCriticalTilt d) L} - e^{2 (sharedShiftCriticalTilt d) (y - L)}`. -/
private def daryLeafTailSqProfile (d : ℕ) (hd : 2 ≤ d) (L y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * daryLeafTailSecondProfile d hd L y + Real.exp ((sharedShiftCriticalTilt d) * y
    - 2 * (sharedShiftCriticalTilt d) * L) -
    Real.exp (2 * (sharedShiftCriticalTilt d) * (y - L)))

private theorem measurable_daryLeafTailSqProfile (d : ℕ) (hd : 2 ≤ d) (L : ℝ) : Measurable
  (daryLeafTailSqProfile d hd L) := by
  unfold daryLeafTailSqProfile
  exact (((measurable_const.mul (measurable_daryLeafTailSecondProfile d hd L)).add
    (by fun_prop)).sub (by fun_prop)).ennreal_ofReal

/-- Inside the interval, `e^{(sharedShiftCriticalTilt d) (y - L)} ≤ (1 -
  sharedShiftCriticalTilt d) / ((1 - sharedShiftCriticalTilt d) - (sharedShiftCriticalTilt d))
    · (1 + (1 - sharedShiftCriticalTilt d) y) / (2 + (1 - sharedShiftCriticalTilt d) L)`. -/
private theorem daryLeafTailSqProfile_arg_nonneg_mem (d : ℕ) (hd : 2 ≤ d) (L y : ℝ)
    (hy : y ∈ Icc 0 L) :
    0 ≤ 4 * daryLeafTailSecondProfile d hd L y +
      Real.exp ((sharedShiftCriticalTilt d) * y - 2 * (sharedShiftCriticalTilt d) * L) -
      Real.exp (2 * (sharedShiftCriticalTilt d) * (y - L)) := by
  let ρ := sharedShiftCriticalTilt d
  let a := 1 - sharedShiftCriticalTilt d
  let c := a / (a - ρ)
  let P : ℝ → ℝ := fun z => (1 + a * z) / (2 + a * L)
  let F : ℝ → ℝ := fun z => 4 * c * P z + Real.exp (-ρ * L) - Real.exp (ρ * (z - L))
  have ha : 0 < a := (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hρa : sharedShiftCriticalTilt d < 1 - sharedShiftCriticalTilt d :=
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_a
  have hc : 1 ≤ c := by
    dsimp [c]
    apply (le_div_iff₀ (sub_pos.mpr (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_a)).mpr
    dsimp [a]
    linarith
  have hL : 0 ≤ L := hy.1.trans hy.2
  have hPL : 1 / 2 ≤ P L := by
    dsimp [P, a]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 + (1 - sharedShiftCriticalTilt d) * L)]
    nlinarith
  have hPL0 : 0 ≤ P L := le_trans (by norm_num) hPL
  have hc0 : 0 < c := one_pos.trans_le hc
  have hF0 : 0 ≤ F 0 := by
    have hp : 0 ≤ (1 + (1 - sharedShiftCriticalTilt d) * 0) /
        (2 + (1 - sharedShiftCriticalTilt d) * L) := by positivity
    dsimp [F, ρ, a]
    norm_num [P]
    exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc0.le)
      (by positivity)
  have hFL : 0 ≤ F L := by
    have h1 : (1 : ℝ) ≤ 4 * c * P L := by nlinarith
    dsimp [F, ρ, a]
    norm_num only [sub_self, mul_zero, Real.exp_zero]
    linarith [h1, Real.exp_pos (-(sharedShiftCriticalTilt d) * L)]
  have hconcave : ConcaveOn ℝ Set.univ F := by
    let g : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (-(sharedShiftCriticalTilt d * L))
      (sharedShiftCriticalTilt d * (1 - L))
    have hg : ∀ z : ℝ, g z = sharedShiftCriticalTilt d * (z - L) := by
      intro z
      simp [g, AffineMap.lineMap_apply]
      ring
    have he : ConvexOn ℝ Set.univ (fun z =>
        Real.exp (sharedShiftCriticalTilt d * (z - L))) := by
      have h := convexOn_exp.comp_affineMap g
      simpa only [Set.preimage_univ, Function.comp_def, hg] using h
    have hq' : ConcaveOn ℝ Set.univ (fun z => 4 * c * P z) := by
      refine ⟨convex_univ, fun x hx y hy α β hα hβ hαβ => ?_⟩
      dsimp [P]
      linear_combination (4 * c / (2 + a * L)) * hαβ
    have hneg := hq'.sub he
    have h := hneg.add_const (Real.exp (-(sharedShiftCriticalTilt d) * L))
    convert h using 1
    ext z
    dsimp [F]
    ring
  by_cases hLpos : 0 < L
  · have hy' : (1 - y / L) + y / L = 1 := by field_simp; ring
    have hm := hconcave.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ L)
      (show 0 ≤ 1 - y / L from sub_nonneg.mpr ((div_le_one hLpos).mpr hy.2)) (show 0 ≤ y / L
        from div_nonneg hy.1 hLpos.le) hy'
    have hrewrite : (1 - y / L) • (0 : ℝ) + (y / L) • L = y := by
      rw [smul_zero, zero_add, smul_eq_mul]
      field_simp
    rw [hrewrite] at hm
    have hfy : 0 ≤ F y := by
      have hnonneg : 0 ≤ (1 - y / L) • F 0 + (y / L) • F L := by
        have h0 : 0 ≤ 1 - y / L := (sub_nonneg.mpr
          ((div_le_one hLpos).mpr hy.2))
        have h1 : 0 ≤ y / L := div_nonneg hy.1 hLpos.le
        exact add_nonneg (mul_nonneg h0 hF0) (mul_nonneg h1 hFL)
      exact hnonneg.trans hm
    dsimp [F, P, c, a, ρ] at hfy
    rw [daryLeafTailSecondProfile, ite_eq_left hy]
    calc 0 ≤ Real.exp (sharedShiftCriticalTilt d * (y - L)) * F y :=
      mul_nonneg (Real.exp_nonneg _) hfy
      _ = 4 * (Real.exp (sharedShiftCriticalTilt d * (y - L)) *
          (((1 - sharedShiftCriticalTilt d) /
            ((1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d)) *
          ((1 + (1 - sharedShiftCriticalTilt d) * y) /
            (2 + (1 - sharedShiftCriticalTilt d) * L)))) +
          Real.exp (sharedShiftCriticalTilt d * y - 2 * sharedShiftCriticalTilt d * L) -
          Real.exp (2 * sharedShiftCriticalTilt d * (y - L)) := by
        have e1 : Real.exp (sharedShiftCriticalTilt d * (y - L)) *
            Real.exp (-sharedShiftCriticalTilt d * L) =
            Real.exp (sharedShiftCriticalTilt d * y - 2 * sharedShiftCriticalTilt d * L) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have e2 : Real.exp (sharedShiftCriticalTilt d * (y - L)) ^ 2 =
            Real.exp (2 * sharedShiftCriticalTilt d * (y - L)) := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
        dsimp [F, P, c, a, ρ]
        rw [mul_sub, mul_add]
        linear_combination e1 - e2
  · have hL0 : L = 0 := le_antisymm (le_of_not_gt hLpos) hL
    have hy0 : y = 0 := by linarith [hy.1, hy.2]
    subst L
    subst y
    have hc' : 0 ≤ (1 - sharedShiftCriticalTilt d) /
        ((1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d) :=
      le_trans zero_le_one hc
    have hp' : 0 ≤ (1 + (1 - sharedShiftCriticalTilt d) * 0) /
        (2 + (1 - sharedShiftCriticalTilt d) * 0) := by positivity
    simpa [daryLeafTailSecondProfile, upperProfile] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hc' hp')


private theorem daryLeafTailSqProfile_arg_nonneg (d : ℕ) (hd : 2 ≤ d) (L y : ℝ) :
    0 ≤ 4 * daryLeafTailSecondProfile d hd L y +
      Real.exp ((sharedShiftCriticalTilt d) * y - 2 * (sharedShiftCriticalTilt d) * L) -
      Real.exp (2 * (sharedShiftCriticalTilt d) * (y - L)) := by
  by_cases hy : y ∈ Icc 0 L
  · exact daryLeafTailSqProfile_arg_nonneg_mem d hd L y hy
  · by_cases hLy : L < y
    · have hsq : Real.exp (2 * (sharedShiftCriticalTilt d) * (y - L)) =
          Real.exp ((sharedShiftCriticalTilt d) * (y - L)) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      simp only [daryLeafTailSecondProfile, ite_eq_right hy, ite_eq_left hLy, hsq]
      have he1 := Real.exp_pos ((sharedShiftCriticalTilt d) * y -
        2 * (sharedShiftCriticalTilt d) * L)
      nlinarith [Real.exp_nonneg ((sharedShiftCriticalTilt d) * (y - L))]
    · have hyneg : y < 0 := by
        by_contra h
        exact hy ⟨not_lt.mp h, not_lt.mp hLy⟩
      have hle : Real.exp (2 * (sharedShiftCriticalTilt d) * (y - L)) ≤
          Real.exp ((sharedShiftCriticalTilt d) * y - 2 * (sharedShiftCriticalTilt d) * L) := by
        apply Real.exp_le_exp.mpr
        have hρ := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
        nlinarith
      simp only [daryLeafTailSecondProfile, ite_eq_right hy, ite_eq_right hLy,
        mul_zero, zero_add]
      linarith


private theorem daryLeafTailSqProfile_add (d : ℕ) (hd : 2 ≤ d) (L y : ℝ) :
    daryLeafTailSqProfile d hd L y + ENNReal.ofReal (Real.exp (2 * (sharedShiftCriticalTilt d) *
      (y - L))) =
      4 * daryLeafTailSecondWeight d hd L y + ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * y -
        2 * (sharedShiftCriticalTilt d) * L)) := by
  rw [daryLeafTailSqProfile, ← ENNReal.ofReal_add (daryLeafTailSqProfile_arg_nonneg d hd L y)
    (Real.exp_nonneg _)]
  calc
    ENNReal.ofReal (4 * daryLeafTailSecondProfile d hd L y +
          Real.exp ((sharedShiftCriticalTilt d) * y - 2 * (sharedShiftCriticalTilt d) * L) -
          Real.exp (2 * (sharedShiftCriticalTilt d) * (y - L)) +
          Real.exp (2 * (sharedShiftCriticalTilt d) * (y - L))) =
        ENNReal.ofReal (4 * daryLeafTailSecondProfile d hd L y +
          Real.exp ((sharedShiftCriticalTilt d) * y - 2 * (sharedShiftCriticalTilt d) * L)) := by
      congr 1
      ring
    _ = 4 * daryLeafTailSecondWeight d hd L y +
        ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * y -
          2 * (sharedShiftCriticalTilt d) * L)) := by
      rw [ENNReal.ofReal_add
          (mul_nonneg (by norm_num) (daryLeafTailSecondProfile_nonneg d hd L y))
          (Real.exp_nonneg _),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat 4,
        daryLeafTailSecondWeight_eq d hd]

private theorem daryLeafTail_upperBoundary_le_one (d : ℕ) (hd : 2 ≤ d) (L y : ℝ) : upperBoundary (1 -
  sharedShiftCriticalTilt d) L y ≤ 1 := by
  unfold upperBoundary
  split_ifs with h₁ h₂
  · rw [ENNReal.ofReal_le_one]
    have ha := (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
    have hL : 0 ≤ L := h₁.1.trans h₁.2
    unfold upperProfile
    rw [div_le_one (by positivity)]
    nlinarith [h₁.2]
  · exact le_rfl
  · exact zero_le_one

private theorem daryLeafTail_upperWeight_le_exp (d : ℕ) (hd : 2 ≤ d) (L y : ℝ) :
    upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L y ≤
      ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (y - L))) := by
  unfold upperWeight
  calc ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (y - L))) * upperBoundary (1 -
    sharedShiftCriticalTilt d) L y
      ≤ ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (y - L))) * 1 :=
        mul_le_mul' le_rfl (daryLeafTail_upperBoundary_le_one d hd L y)
    _ = _ := mul_one _

private theorem daryLeafTail_upperWeight_of_exit (d : ℕ) (_hd : 2 ≤ d) {L y : ℝ} (hy : L < y) :
    upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L y =
      ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (y - L))) := by
  have hn : y ∉ Icc 0 L := fun h => not_lt_of_ge h.2 hy
  simp [upperWeight, upperBoundary, hn, hy]

private theorem daryLeafTailSqProfile_step (d : ℕ) (hd : 2 ≤ d) {L z : ℝ} (hz : z ∈ Icc 0 L) :
    (∫⁻ u, daryLeafTailSqProfile d hd L (z + u) ∂intensity (sharedShiftCriticalDaryLaw d hd)) +
      (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L (z + r.2
          i.val) * upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L (z
            + r.2 j.val) ∂(sharedShiftCriticalDaryLaw d hd)) ≤
        daryLeafTailSqProfile d hd L z := by
  set e2 := ENNReal.ofReal (Real.exp (2 * (sharedShiftCriticalTilt d) * (z - L))) with he2_def
  have he2 : e2 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpair : (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
      upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L (z + r.2 i.val)
        * upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L (z + r.2
          j.val) ∂(sharedShiftCriticalDaryLaw d hd)) ≤
      ENNReal.ofReal ((d : ℝ) - 1) * e2 := by
    have hterm (r : Reproduction) : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L (z + r.2
          i.val) * upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L (z
            + r.2 j.val)) ≤
        e2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (r.2 i.val + r.2 j.val))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      refine (mul_le_mul' (daryLeafTail_upperWeight_le_exp d hd L _)
        (daryLeafTail_upperWeight_le_exp d hd L _)).trans (le_of_eq ?_)
      rw [he2_def, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    refine (lintegral_mono hterm).trans_eq ?_
    have hm : Measurable (fun r : Reproduction => ∑ i : Fin d,
        ∑ j ∈ Finset.univ.erase i,
          ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (r.2 i.val + r.2 j.val)))) :=
            by fun_prop
    rw [lintegral_const_mul _ hm, criticalDaryLaw_exp_orderedPair_moment d hd, mul_comm]
  have hGm : Measurable (fun u => daryLeafTailSqProfile d hd L (z + u)) :=
    (measurable_daryLeafTailSqProfile d hd L).comp (measurable_const.add measurable_id)
  have h2 : (∫⁻ u, ENNReal.ofReal (Real.exp (2 * (sharedShiftCriticalTilt d) * (z + u - L)))
    ∂intensity (sharedShiftCriticalDaryLaw d hd)) =
      (d : ℝ≥0∞) * e2 := by
    have hfun : (fun u => ENNReal.ofReal (Real.exp (2 * (sharedShiftCriticalTilt d) * (z + u -
      L)))) =
        fun u => e2 * ENNReal.ofReal (Real.exp (2 * (sharedShiftCriticalTilt d) * u)) := by
      funext u
      rw [he2_def, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    rw [hfun, lintegral_const_mul _ (by fun_prop), daryLeafTail_lintegral_intensity_two_rho d hd,
      mul_comm]
  have h1 : (∫⁻ u, ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (z + u) - 2 *
    (sharedShiftCriticalTilt d) * L)) ∂intensity (sharedShiftCriticalDaryLaw d hd)) =
      ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * z - 2 * (sharedShiftCriticalTilt
        d) * L)) := by
    have hfun : (fun u => ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (z + u) - 2 *
      (sharedShiftCriticalTilt d) * L))) =
        fun u => ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * ((z - 2 * L) + u))) := by
      funext u
      congr 2
      ring
    rw [hfun, daryLeafTail_lintegral_intensity_rho d hd]
    congr 2
    ring
  have hsum : (∫⁻ u, daryLeafTailSqProfile d hd L (z + u) ∂intensity (sharedShiftCriticalDaryLaw d
    hd)) + (d : ℝ≥0∞) * e2 =
      ∫⁻ u, (4 * daryLeafTailSecondWeight d hd L (z + u) +
        ENNReal.ofReal (Real.exp ((sharedShiftCriticalTilt d) * (z + u) - 2 *
          (sharedShiftCriticalTilt d) * L))) ∂intensity (sharedShiftCriticalDaryLaw d hd) := by
    rw [← h2, ← lintegral_add_left hGm]
    exact lintegral_congr fun u => daryLeafTailSqProfile_add d hd L (z + u)
  have hW2 : Measurable (fun u => daryLeafTailSecondWeight d hd L (z + u)) :=
    (measurable_daryLeafTailSecondWeight d hd L).comp (measurable_const.add measurable_id)
  have hint : (∫⁻ u, daryLeafTailSqProfile d hd L (z + u) ∂intensity (sharedShiftCriticalDaryLaw d
    hd)) + (d : ℝ≥0∞) * e2 ≤
      daryLeafTailSqProfile d hd L z + e2 := by
    rw [hsum, lintegral_add_left (hW2.const_mul 4), lintegral_const_mul _ hW2, h1,
      daryLeafTailSqProfile_add d hd L z]
    gcongr
    exact daryLeafTailSecondWeight_step d hd hz
  have hdne : ((d : ℝ≥0∞) * e2) ≠ ⊤ := ENNReal.mul_ne_top (by simp) he2
  apply ENNReal.le_of_add_le_add_right hdne
  calc (∫⁻ u, daryLeafTailSqProfile d hd L (z + u) ∂intensity (sharedShiftCriticalDaryLaw d hd)) +
        (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L (z + r.2
            i.val) * upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L
              (z + r.2 j.val) ∂(sharedShiftCriticalDaryLaw d hd)) +
          (d : ℝ≥0∞) * e2
      ≤ (∫⁻ u, daryLeafTailSqProfile d hd L (z + u) ∂intensity (sharedShiftCriticalDaryLaw d hd)) +
        (d : ℝ≥0∞) * e2 +
          ENNReal.ofReal ((d : ℝ) - 1) * e2 := by
        have h := add_le_add_right hpair ((d : ℝ≥0∞) * e2)
        have h' := add_le_add_left h
          (∫⁻ u, daryLeafTailSqProfile d hd L (z + u) ∂intensity (sharedShiftCriticalDaryLaw d hd))
        convert h' using 1 <;> ac_rfl
    _ ≤ daryLeafTailSqProfile d hd L z + e2 + ENNReal.ofReal ((d : ℝ) - 1) * e2 :=
      add_le_add_left hint _
    _ = daryLeafTailSqProfile d hd L z + (e2 + ENNReal.ofReal ((d : ℝ) - 1) * e2) := by
      ac_rfl
    _ = daryLeafTailSqProfile d hd L z + ((1 : ℝ≥0∞) + ENNReal.ofReal ((d : ℝ) - 1)) * e2 := by
      rw [add_mul, one_mul]
    _ = daryLeafTailSqProfile d hd L z + (d : ℝ≥0∞) * e2 := by
      have hcoef : (d : ℝ≥0∞) = 1 + ENNReal.ofReal ((d : ℝ) - 1) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ d by
            omega)))]
        congr 1
        ring
      rw [← hcoef]

end CriticalDaryLeafTailExitWeight

namespace CriticalDaryLeafTailAux

open CriticalDaryProgenyEstimatesAux
open CriticalDaryLeafTailExitWeight

private theorem criticalDaryExitWeight_eq_weighted_tsum (d : ℕ) (_hd : 2 ≤ d)
    (L x : ℝ) (ω : ReproductionField) :
    criticalDaryExitWeight d L x ω =
      ∑' n, ∑ u ∈ testedGeneration ω (ExitAt (Icc 0 L) (Ioi L) x ω) n,
        upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L
          (position x ω u) := by
  classical
  simp only [testedGeneration]
  rw [tsum_sum_filter_generation_eq_tsum_present]
  unfold criticalDaryExitWeight
  congr 1
  funext u
  by_cases h : ω ∈ upperExitEvent L x u
  · have h' : Present (tree ω) u ∧
        ExitAt (Icc 0 L) (Ioi L) x ω u := h
    rw [criticalDaryExitConfig, ite_eq_left h, ite_eq_left h']
    have hL : L < position x ω u := h.2.2
    have hout : position x ω u ∉ Icc 0 L := fun hc => (not_lt.mpr hc.2) hL
    simp [upperWeight, upperBoundary, hout, hL]
  · have h' : ¬(Present (tree ω) u ∧
        ExitAt (Icc 0 L) (Ioi L) x ω u) := h
    rw [criticalDaryExitConfig, ite_eq_right h, ite_eq_right h', ENNReal.ofReal_zero]

private theorem lintegral_criticalDaryExitWeight_le (d : ℕ) (hd : 2 ≤ d)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) :
    ∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) ≤
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * (x - L)) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) /
          (2 + (1 - sharedShiftCriticalTilt d) * L)) := by
  simp_rw [criticalDaryExitWeight_eq_weighted_tsum d hd]
  refine (CriticalDaryOvershootMoments.weightedUpperExit_total_le (criticalDaryLaw_isCriticalLaw d hd).count
    (upperWeight (sharedShiftCriticalTilt d) (1 - sharedShiftCriticalTilt d) L)
    (measurable_upperWeight _ _ _)
    (fun z hz => upperWeight_step (criticalDaryLaw_isCriticalLaw d hd) hz)).trans (le_of_eq ?_)
  rw [upperWeight, upperBoundary, ite_eq_left ⟨hx, hxL⟩, upperProfile]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_div_assoc]

private theorem lintegral_criticalDaryExitWeight_sq_le (d : ℕ) (hd : 2 ≤ d)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) :
    ∫⁻ ω, criticalDaryExitWeight d L x ω ^ 2 ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) ≤
      ENNReal.ofReal (4 * ((1 - sharedShiftCriticalTilt d) /
        ((1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d)) *
        Real.exp (sharedShiftCriticalTilt d * (x - L)) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) /
          (2 + (1 - sharedShiftCriticalTilt d) * L) +
          Real.exp (sharedShiftCriticalTilt d * x -
            2 * sharedShiftCriticalTilt d * L)) := by
  let ρ := sharedShiftCriticalTilt d
  let a := 1 - sharedShiftCriticalTilt d
  simp_rw [criticalDaryExitWeight_eq_weighted_tsum d hd]
  refine (CriticalDaryLeafTailExitWeight.weighted_total_sq_le (criticalDaryLaw_isCriticalLaw d hd).count
    (upperWeight ρ a L) (upperWeight ρ a L)
    (daryLeafTailSqProfile d hd L)
    (measurable_upperWeight _ _ _)
    (measurable_daryLeafTailSqProfile d hd L)
    (fun z hz => upperWeight_step (criticalDaryLaw_isCriticalLaw d hd) hz)
    (fun z hz => ?_)
    (fun z hz => daryLeafTailSqProfile_step d hd hz)
    (fun z => le_rfl)).trans ?_
  · rw [daryLeafTail_upperWeight_of_exit d hd hz, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
      daryLeafTailSqProfile]
    apply ENNReal.ofReal_le_ofReal
    have hn : z ∉ Icc 0 L := fun h => not_lt_of_ge h.2 hz
    have hsq : Real.exp (2 * ρ * (z - L)) = Real.exp (ρ * (z - L)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    change L < z at hz
    simp only [daryLeafTailSecondProfile, ite_eq_right hn, ite_eq_left hz]
    rw [hsq]
    nlinarith [Real.exp_pos (ρ * z - 2 * ρ * L)]
  · rw [daryLeafTailSqProfile]
    apply ENNReal.ofReal_le_ofReal
    have hxI : x ∈ Icc 0 L := ⟨hx, hxL⟩
    simp only [daryLeafTailSecondProfile, ite_eq_left hxI, upperProfile]
    have hArith : 4 * ((1 - sharedShiftCriticalTilt d) /
          ((1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d)) *
          Real.exp (sharedShiftCriticalTilt d * (x - L)) *
            (1 + (1 - sharedShiftCriticalTilt d) * x) /
              (2 + (1 - sharedShiftCriticalTilt d) * L) =
        4 * (Real.exp (sharedShiftCriticalTilt d * (x - L)) *
          (((1 - sharedShiftCriticalTilt d) /
            ((1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d)) *
          ((1 + (1 - sharedShiftCriticalTilt d) * x) /
            (2 + (1 - sharedShiftCriticalTilt d) * L)))) := by ring
    rw [hArith]
    nlinarith [Real.exp_pos (2 * sharedShiftCriticalTilt d * (x - L))]

end CriticalDaryLeafTailAux

end BGW.BranchingRandomWalk
