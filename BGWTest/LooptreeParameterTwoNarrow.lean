/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ParameterTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Narrow consumer of the parameter-two looptree interface

These examples use genuinely varying stable indices, range tightness, the uniform law limits,
and the explicit zero and ramp interfaces. The source index is `1 < q n < 2` for every `n`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees

open BGW.ContinuumTrees GromovHausdorff

private noncomputable def qTwo (n : ℕ) : ℝ := 2 - 1 / ((n : ℝ) + 2)

private theorem qTwo_mem (n : ℕ) : qTwo n ∈ Set.Ioo 1 2 := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hi : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn
  have hlt : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one hn]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  dsimp [qTwo]
  constructor <;> linarith

private theorem tendsto_qTwo : Tendsto qTwo atTop (𝓝[<] 2) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨Metric.tendsto_atTop.2 ?_, Eventually.of_forall fun n => (qTwo_mem n).2⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hepsN : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsmall : 1 / ((n : ℝ) + 2) < ε := by
    apply (div_lt_iff₀ hn0).2
    have hdenom : (N : ℝ) ≤ (n : ℝ) + 2 := by linarith
    rw [mul_comm] at hepsN
    exact hepsN.trans_le (mul_le_mul_of_nonneg_left hdenom hε.le)
  change |2 - 1 / ((n : ℝ) + 2) - 2| < ε
  rw [show 2 - 1 / ((n : ℝ) + 2) - 2 = -(1 / ((n : ℝ) + 2)) by ring,
    abs_neg, abs_of_pos (one_div_pos.mpr hn0)]
  exact hsmall

example : IsTightMeasureSet
    (Set.range fun n => (stableProcessLaw (qTwo n) 1 : Measure (D 1 ℝ))) :=
  isTightMeasureSet_stableProcessLaw_near_two qTwo qTwo_mem tendsto_qTwo

example : IsTightMeasureSet (Set.range fun n =>
    (loopPseudometricLaw (qTwo n) : Measure C(unitInterval × unitInterval, ℝ))) :=
  isTightMeasureSet_loopPseudometricLaw_near_two qTwo qTwo_mem tendsto_qTwo

example : Tendsto loopPseudometricLaw (𝓝[<] 2) (𝓝 brownianLoopPseudometricLaw) :=
  tendsto_loopPseudometricLaw_at_two

private theorem sqrtTwo_div_two_eq : (Real.sqrt 2 / 2 : ℝ) = 1 / Real.sqrt 2 := by
  have h : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  field_simp [h.ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

example (f : D 1 ℝ) (hf : ¬ IsLoopExcursion f) : loopPseudometric f = 0 := by
  simp [loopPseudometric, hf]

private def zeroPath : D 1 ℝ := ofContinuous (0 : C(unitInterval, ℝ))

private theorem zeroPath_apply (s : unitInterval) : zeroPath s = 0 := by
  change (0 : C(unitInterval, ℝ)) s = 0
  simp

example : loopPseudometric zeroPath = 0 := by
  have hc : Continuous zeroPath := (0 : C(unitInterval, ℝ)).continuous
  have hleft (s : unitInterval) : Function.leftLim zeroPath s = 0 :=
    hc.continuousAt.continuousWithinAt.leftLim_eq.trans (zeroPath_apply s)
  have hz : IsLoopExcursion zeroPath := by simp [IsLoopExcursion, zeroPath_apply, hleft]
  have hbound (s t : unitInterval) (hst : s < t) : excursionLoopDist zeroPath s t ≤ 0 := by
    have hinf : excursionInf zeroPath s t = 0 := by
      rw [excursionInf, show (zeroPath : unitInterval → ℝ) = (fun _ => 0) from
        funext zeroPath_apply, (nonempty_Icc.mpr hst.le).image_const, csInf_singleton]
    simpa [zeroPath_apply, hleft, hinf] using excursionLoopDist_le_control zeroPath hz s t hst
  rw [loopPseudometric_eq_excursionLoopDist zeroPath hz]
  apply ContinuousMap.ext
  intro p
  change excursionLoopDist zeroPath p.1 p.2 = 0
  apply le_antisymm
  · by_cases heq : p.1 = p.2
    · simpa only [heq] using (excursionLoopDist_self zeroPath hz p.2).le
    · rcases lt_or_gt_of_ne heq with h | h
      · exact hbound p.1 p.2 h
      · exact (excursionLoopDist_comm zeroPath hz p.1 p.2).le.trans (hbound p.2 p.1 h)
  · exact excursionLoopDist_nonneg zeroPath hz p.1 p.2

private theorem endpoints_zero (t : ℝ≥0) : straddlingEndpoints t DLoc.zero = (0, 0) := by
  let : Nonempty (Iic t) := ⟨⟨t, le_rfl⟩⟩
  have hL : localTimeNN DLoc.zero t = 0 := by
    simp [localTimeNN, localTime, runningInfLoc, DLoc.zero]
  let : IsEmpty (Iio (0 : ℝ≥0)) := ⟨fun a => not_lt_of_ge a.1.2 a.2⟩
  have hn (u : ℝ≥0) : ¬ DLoc.zero.1 u < -((0 : ℝ≥0) : ℝ) := by
    change ¬ (0 : ℝ) < -((0 : ℝ≥0) : ℝ)
    simp
  have hp : firstPassageBelow 0 DLoc.zero = ⊤ := by
    simp only [firstPassageBelow, DLoc.strictPassageBelow, hn, iInf_of_empty, iInf_const]
  unfold straddlingEndpoints straddleStart straddleEnd
  rw [hL]
  simp [passageTimeMinus, passageTime, hp]

example (t : ℝ≥0) :
    (straddlingEndpointLaw 1 t : Measure (ℝ × ℝ)) = Measure.dirac (0, 0) := by
  rw [straddlingEndpointLaw, ProbabilityMeasure.toMeasure_map]
  rw [stableLocalLaw_of_not (θ := 1) (fun h => (lt_irrefl (1 : ℝ)) h.1)]
  exact (Measure.map_dirac' (measurable_straddlingEndpoints t) DLoc.zero).trans
    (congrArg Measure.dirac (endpoints_zero t))

private theorem loopPseudometric_eq_zero_of_continuous (f : D 1 ℝ)
    (hc : Continuous f) : loopPseudometric f = 0 := by
  classical
  by_cases h : IsLoopExcursion f
  · rw [loopPseudometric_eq_excursionLoopDist f h]
    apply ContinuousMap.ext
    intro p
    change excursionLoopDist f p.1 p.2 = 0
    have hJ (r : unitInterval) : excursionJump f r = 0 := by
      rw [excursionJump, hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self]
    have hterm (r : unitInterval) : excursionLoopTerm f p.1 p.2 r = 0 := by
      have hz (u : unitInterval) : excursionTotalCoord f r u = 0 :=
        le_antisymm (by simpa only [hJ r] using (excursionTotalCoord_spec f h r u).1.2)
          (excursionTotalCoord_spec f h r u).1.1
      simp [excursionLoopTerm, loopCircleDist, hz, hJ]
    simp [excursionLoopDist, hterm]
  · simp [loopPseudometric, h]

example : (loopPseudometricLaw 2 : Measure C(unitInterval × unitInterval, ℝ)) =
    Measure.dirac 0 := by
  rw [loopPseudometricLaw, ProbabilityMeasure.toMeasure_map,
    BrownianIdentification.levyExcLaw_two]
  have hm : Measurable (fun e : C(unitInterval, ℝ) =>
      ofContinuous (T := 1) (Real.sqrt 2 • e)) :=
    BrownianIdentification.measurable_sqrtTwoPair.fst
  rw [Measure.map_map measurable_loopPseudometric hm]
  have heq : loopPseudometric ∘ (fun e : C(unitInterval, ℝ) =>
      ofContinuous (T := 1) (Real.sqrt 2 • e)) = fun _ => 0 :=
    funext fun e => loopPseudometric_eq_zero_of_continuous _ (Real.sqrt 2 • e).continuous
  rw [heq, Measure.map_const, measure_univ, one_smul]

private def ramp : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

private theorem codingDist_ramp (s t : unitInterval) :
    Coding.codingDist ramp s t = |(s : ℝ) - t| := by
  have hmin : Coding.intervalMin ramp s t = ((min s t : unitInterval) : ℝ) := by
    apply le_antisymm
    · exact Coding.intervalMin_le ramp s t
        (left_mem_Icc.mpr (min_le_max : min s t ≤ max s t))
    · exact Coding.le_intervalMin ramp s t (fun _ hr => hr.1)
  rw [Coding.codingDist, hmin]
  rcases le_total s t with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from h))]
    change (s : ℝ) + (t : ℝ) - 2 * (s : ℝ) = -((s : ℝ) - (t : ℝ))
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ (s : ℝ) from h))]
    change (s : ℝ) + (t : ℝ) - 2 * (t : ℝ) = (s : ℝ) - (t : ℝ)
    ring

private theorem codingPseudometric_ramp_endpoints : codingPseudometric ramp (0, 1) = 1 := by
  change Coding.codingDist ramp 0 1 = 1
  rw [codingDist_ramp]
  norm_num

example : ((Real.sqrt 2 / 2 : ℝ) • codingPseudometric ramp) (0, 1) =
    1 / Real.sqrt 2 := by
  change (Real.sqrt 2 / 2 : ℝ) * codingPseudometric ramp (0, 1) = 1 / Real.sqrt 2
  rw [codingPseudometric_ramp_endpoints, mul_one, sqrtTwo_div_two_eq]

example : codingPseudometric (0 : C(unitInterval, ℝ)) = 0 := by
  apply ContinuousMap.ext
  intro p
  obtain ⟨r, _, hr⟩ := Coding.exists_intervalMin (0 : C(unitInterval, ℝ)) p.1 p.2
  simp [codingPseudometric, Coding.codingDist, hr]

example (e : C(unitInterval, ℝ)) (s : unitInterval) :
    codingPseudometric e (s, s) = 0 := by
  exact Coding.codingDist_self e s

example (e : C(unitInterval, ℝ)) (s t : unitInterval) :
    codingPseudometric e (s, t) = codingPseudometric e (t, s) := by
  exact Coding.codingDist_comm e s t

example (f : D 1 ℝ) (t : unitInterval) :
    zeroExtendedExcursion f ⟨(t : ℝ), t.2.1⟩ = f t := by
  change (if h : (t : ℝ) ≤ 1 then f ⟨t, t.2.1, h⟩ else 0) = f t
  rw [dite_eq_left t.2.2]

example (f : D 1 ℝ) {t : ℝ≥0} (ht : 1 < (t : ℝ)) : zeroExtendedExcursion f t = 0 := by
  simp [zeroExtendedExcursion, not_le.2 ht]

private noncomputable def straddleObservation (θ : ℝ) (f : DLoc) : (ℝ × ℝ) × D 1 ℝ :=
  let p := straddlingEndpoints 1 f
  ((p.1, p.2 - p.1), excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 f)))

private theorem map_straddleObservation {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (Z : unitInterval → DLoc) (hZ : Measurable Z)
    (hZlaw : Measure.map Z (volume : Measure unitInterval) =
      (stableLocalLaw θ : Measure DLoc)) :
    Measure.map (straddleObservation θ ∘ Z) (volume : Measure unitInterval) =
      (straddleLaw θ 1).prod (levyExcLaw θ : Measure (D 1 ℝ)) := by
  let R := Prod.map (id : ℝ × ℝ → ℝ × ℝ) (excursionRestrict 1)
  have hR : Measurable R := measurable_id.prodMap (measurable_excursionRestrict 1)
  have hD : AEMeasurable (straddleData θ 1) (Measure.map Z (volume : Measure unitInterval)) :=
    hZlaw.symm ▸ aemeasurable_straddleData hθ 1
  change Measure.map (R ∘ straddleData θ 1 ∘ Z) volume = _
  have hDZ := hD.comp_measurable hZ
  rw [← hR.aemeasurable.map_map_of_aemeasurable hDZ,
    ← hD.map_map_of_aemeasurable hZ.aemeasurable, hZlaw,
    map_straddleData_eq_prod hθ (by simp)]
  have hlaw : Measure.map (excursionRestrict 1) (unitExcursionLaw θ : Measure Excursion) =
      (levyExcLaw θ : Measure (D 1 ℝ)) := rfl
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_excursionRestrict 1),
    Measure.map_id, hlaw]
  rfl

example :
    ∃ (X : ℕ → unitInterval → DLoc) (Y : unitInterval → DLoc),
      (∀ n, Measure.map (straddleObservation (qTwo n) ∘ X n)
        (volume : Measure unitInterval) =
          (straddleLaw (qTwo n) 1).prod (levyExcLaw (qTwo n) : Measure (D 1 ℝ))) ∧
      Measure.map (straddleObservation 2 ∘ Y) (volume : Measure unitInterval) =
        (straddleLaw 2 1).prod (levyExcLaw 2 : Measure (D 1 ℝ)) ∧
      (∀ n, Measure.map
        (fun ω => excursionRestrict 1 (normalizeExc (qTwo n) (straddlingExcursion 1 (X n ω))))
        (volume : Measure unitInterval) = (levyExcLaw (qTwo n) : Measure (D 1 ℝ))) ∧
      Measure.map
        (fun ω => excursionRestrict 1 (normalizeExc 2 (straddlingExcursion 1 (Y ω))))
          (volume : Measure unitInterval) =
        Measure.map (fun e => ofContinuous (T := 1) (Real.sqrt 2 • e))
          (BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)) ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval),
        Tendsto (fun n => straddlingEndpoints 1 (X n ω)) atTop
          (𝓝 (straddlingEndpoints 1 (Y ω))) ∧
        0 < straddleLife 1 (Y ω) ∧
        Tendsto (fun n => excursionRestrict 1 (normalizeExc (qTwo n) (straddlingExcursion 1
          (X n ω)))) atTop (𝓝 (excursionRestrict 1 (normalizeExc 2 (straddlingExcursion 1
            (Y ω))))) ∧
        ∀ T : ℝ≥0, Tendsto (fun n => ⨆ t : Set.Icc (0 : ℝ) (T : ℝ),
          dist (DLoc.restrict T (X n ω) t) (DLoc.restrict T (Y ω) t))
          atTop (𝓝 0) := by
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hXY⟩ :=
    exists_uniform_coupling_stableLocalLaw_at_two qTwo qTwo_mem tendsto_qTwo
  have hmap {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (Z : unitInterval → DLoc)
      (hZ : Measurable Z) (hZlaw : Measure.map Z volume = (stableLocalLaw θ : Measure DLoc)) :
      Measure.map (fun ω => excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 (Z ω))))
        (volume : Measure unitInterval) = (levyExcLaw θ : Measure (D 1 ℝ)) := by
    have hm := (measurable_excursionRestrict 1).comp_aemeasurable
      (aemeasurable_straddleData hθ 1).snd
    have hFm : AEMeasurable
        (fun f => excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 f)))
        (Measure.map Z (volume : Measure unitInterval)) := by
      rw [hZlaw]
      exact hm
    calc
      _ = Measure.map (fun f => excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 f)))
          (Measure.map Z (volume : Measure unitInterval)) :=
        (hFm.map_map_of_aemeasurable hZ.aemeasurable).symm
      _ = _ := by
        rw [hZlaw]
        exact map_straddling_restrict_eq_levyExcLaw hθ (t := 1) (by simp)
  have hp n : 1 < qTwo n ∧ qTwo n ≤ 2 := ⟨(qTwo_mem n).1, (qTwo_mem n).2.le⟩
  refine ⟨X, Y, fun n => map_straddleObservation (hp n) (X n) (hX n) (hXlaw n),
    map_straddleObservation (by norm_num) Y hY hYlaw,
    fun n => hmap (hp n) (X n) (hX n) (hXlaw n),
    (hmap (by norm_num) Y hY hYlaw).trans BrownianIdentification.levyExcLaw_two, ?_⟩
  have hlim := LooptreeBrownianLimit.ae_straddling_transfer_of_uniform_coupling qTwo_mem
    (tendsto_qTwo.mono_right nhdsWithin_le_nhds) hX hY hXlaw hYlaw hXY
  filter_upwards [hlim, hXY] with ω ⟨hg, hd, hpos, hshape⟩ hpath
  refine ⟨?_, hpos, hshape, hpath⟩
  exact (NNReal.continuous_coe.continuousAt.tendsto.comp hg).prodMk_nhds
    (NNReal.continuous_coe.continuousAt.tendsto.comp hd)

example : Tendsto (fun n => straddlingEndpointLaw (qTwo n) 1)
    atTop (𝓝 (straddlingEndpointLaw 2 1)) :=
  tendsto_straddlingEndpointLaw_at_two.comp tendsto_qTwo

example : Tendsto (fun n => levyExcLaw (qTwo n)) atTop (𝓝 (levyExcLaw 2)) :=
  tendsto_levyExcLaw_at_two.comp tendsto_qTwo

private noncomputable def halfTime : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def boundedScalar : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (min 1 x), continuous_const.max (continuous_const.min continuous_id)⟩
    1 (fun x y => by
      change |max 0 (min 1 x) - max 0 (min 1 y)| ≤ 1
      have hn (z : ℝ) : 0 ≤ max 0 (min 1 z) := le_max_left _ _
      have hle (z : ℝ) : max 0 (min 1 z) ≤ 1 :=
        max_le (by norm_num) (min_le_left _ _)
      exact abs_le.mpr ⟨by linarith [hn x, hle y], by linarith [hle x, hn y]⟩)

example : boundedScalar 0 ≠ boundedScalar 1 := by
  change max 0 (min 1 (0 : ℝ)) ≠ max 0 (min 1 (1 : ℝ))
  norm_num

example :
    Tendsto (fun n => ∫ d, boundedScalar (d (0, halfTime))
        ∂(loopPseudometricLaw (qTwo n) : Measure C(unitInterval × unitInterval, ℝ)))
      atTop (𝓝 (∫ e, boundedScalar ((1 / Real.sqrt 2) * codingPseudometric e (0, halfTime))
        ∂(BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)))) := by
  let E := C(unitInterval × unitInterval, ℝ)
  let F : BoundedContinuousFunction E ℝ :=
    boundedScalar.compContinuous ⟨_, continuous_eval_const (0, halfTime)⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_loopPseudometricLaw_at_two.comp tendsto_qTwo)) F
  have hm : Measurable (fun e : C(unitInterval, ℝ) =>
      (Real.sqrt 2 / 2 : ℝ) • codingPseudometric e) :=
    (continuous_codingPseudometric.const_smul (Real.sqrt 2 / 2 : ℝ)).measurable
  have he : (∫ d, F d ∂(brownianLoopPseudometricLaw : Measure E)) =
      ∫ e, boundedScalar ((1 / Real.sqrt 2) * codingPseudometric e (0, halfTime))
        ∂(BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)) := by
    rw [brownianLoopPseudometricLaw, ProbabilityMeasure.toMeasure_map,
      integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with e
    change boundedScalar ((Real.sqrt 2 / 2) * codingPseudometric e (0, halfTime)) = _
    rw [sqrtTwo_div_two_eq]
  rwa [he] at h

private theorem map_brownianLoopEvaluation (p : unitInterval × unitInterval) :
    brownianLoopPseudometricLaw.map (fun d => d p) =
      BGW.ContinuumTrees.VervaatBridge.law.map
        (fun e => (1 / Real.sqrt 2) * codingPseudometric e p) := by
  have hm : Measurable (fun e : C(unitInterval, ℝ) =>
      (Real.sqrt 2 / 2 : ℝ) • codingPseudometric e) :=
    (continuous_codingPseudometric.const_smul (Real.sqrt 2 / 2 : ℝ)).measurable
  apply Subtype.ext
  change Measure.map (fun d : C(unitInterval × unitInterval, ℝ) => d p)
      (Measure.map (fun e => (Real.sqrt 2 / 2 : ℝ) • codingPseudometric e)
        (BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ))) = _
  rw [Measure.map_map (continuous_eval_const p).measurable hm]
  congr 1
  funext e
  change (Real.sqrt 2 / 2) * codingPseudometric e p =
    (1 / Real.sqrt 2) * codingPseudometric e p
  rw [sqrtTwo_div_two_eq]

example :
    Tendsto (fun n => (loopPseudometricLaw (qTwo n)).map (fun d => d (0, halfTime))) atTop
      (𝓝 (BGW.ContinuumTrees.VervaatBridge.law.map (fun e =>
        (1 / Real.sqrt 2) * codingPseudometric e (0, halfTime)))) := by
  rw [← map_brownianLoopEvaluation (0, halfTime)]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_loopPseudometricLaw_at_two.comp tendsto_qTwo) (continuous_eval_const (0, halfTime))

example :
    Tendsto (fun n => (loopPseudometricLaw (qTwo n)).map (fun d => d (0, 0))) atTop
      (𝓝 (⟨Measure.dirac (0 : ℝ), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_loopPseudometricLaw_at_two.comp tendsto_qTwo) (continuous_eval_const (0, 0))
  rw [map_brownianLoopEvaluation (0, 0)] at h
  have he : (fun e : C(unitInterval, ℝ) => (1 / Real.sqrt 2) * codingPseudometric e (0, 0)) =
      fun _ => (0 : ℝ) := by
    funext e
    change (1 / Real.sqrt 2) * Coding.codingDist e 0 0 = 0
    rw [Coding.codingDist_self, mul_zero]
  rw [he] at h
  have hd : BGW.ContinuumTrees.VervaatBridge.law.map (fun _ => (0 : ℝ)) =
      (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply Subtype.ext
    change Measure.map (fun _ => (0 : ℝ))
      (BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)) = Measure.dirac 0
    rw [Measure.map_const, measure_univ, one_smul]
  rwa [hd] at h

private noncomputable def codingIsometryOfDistEq (g h : C(unitInterval, ℝ))
    (hdist : ∀ s t, Coding.codingDist g s t = Coding.codingDist h s t) :
    Coding.Space g ≃ᵢ Coding.Space h := by
  let Φ : Coding.Space g → Coding.Space h :=
    SeparationQuotient.lift (fun x : Coding.Point g => Coding.projection h x.time) (by
      intro x y hxy
      apply dist_eq_zero.mp
      rw [Coding.dist_projection]
      have hz : Coding.codingDist g x.time y.time = 0 := Metric.inseparable_iff.mp hxy
      rw [← hdist, hz])
  have hΦproj (t : unitInterval) : Φ (Coding.projection g t) = Coding.projection h t := rfl
  have hΦdist (x y : Coding.Space g) : dist (Φ x) (Φ y) = dist x y := by
    obtain ⟨s, rfl⟩ := Coding.projection_surjective g x
    obtain ⟨t, rfl⟩ := Coding.projection_surjective g y
    rw [hΦproj, hΦproj, Coding.dist_projection, Coding.dist_projection, hdist]
  have hΦiso : Isometry Φ := Isometry.of_dist_eq hΦdist
  have hΦsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨t, rfl⟩ := Coding.projection_surjective h y
    exact ⟨Coding.projection g t, hΦproj t⟩
  exact { toEquiv := Equiv.ofBijective Φ ⟨hΦiso.injective, hΦsurj⟩
          isometry_toFun := hΦiso }

attribute [local instance] ghMeasurableSpace ghBorelSpace

example (F : BoundedContinuousFunction GHSpace ℝ) :
    Tendsto (fun n => ∫ x, F x ∂(looptreeLaw (qTwo n) : Measure GHSpace))
      atTop (𝓝 (∫ e, F (toGHSpace (Coding.Space ((Real.sqrt 2 / 2 : ℝ) • e)))
        ∂(BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_looptreeLaw_at_two.comp tendsto_qTwo)) F
  rw [BrownianIdentification.excLaw_two, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_halfCodedTreeGH BrownianIdentification.measurable_sqrtTwoPair,
    integral_map
      (measurable_halfCodedTreeGH.comp BrownianIdentification.measurable_sqrtTwoPair).aemeasurable
      F.continuous.aestronglyMeasurable] at h
  have hdist (e : C(unitInterval, ℝ)) (s t : unitInterval) :
      Coding.codingDist ((1 / 2 : ℝ) • (Real.sqrt 2 • e)) s t =
        Coding.codingDist ((Real.sqrt 2 / 2 : ℝ) • e) s t := by
    rw [Coding.codingDist_smul _ _ (by norm_num),
      Coding.codingDist_smul _ _ (by positivity),
      Coding.codingDist_smul _ _ (by positivity)]
    ring
  have heq (e : C(unitInterval, ℝ)) :
      toGHSpace (Coding.Space ((1 / 2 : ℝ) • (Real.sqrt 2 • e))) =
        toGHSpace (Coding.Space ((Real.sqrt 2 / 2 : ℝ) • e)) :=
    toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨codingIsometryOfDistEq _ _ (hdist e)⟩
  let Q := (BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ))
  have hintegral :
      (∫ e, F (toGHSpace (Coding.Space ((1 / 2 : ℝ) • (Real.sqrt 2 • e)))) ∂Q) =
        ∫ e, F (toGHSpace (Coding.Space ((Real.sqrt 2 / 2 : ℝ) • e))) ∂Q :=
    integral_congr_ae (Eventually.of_forall fun e => congrArg (fun x => F x) (heq e))
  change Tendsto (fun n => ∫ x, F x ∂(looptreeLaw (qTwo n) : Measure GHSpace)) atTop
    (𝓝 (∫ e, F (toGHSpace (Coding.Space ((1 / 2 : ℝ) • (Real.sqrt 2 • e)))) ∂Q)) at h
  rwa [hintegral] at h

example (e : C(unitInterval, ℝ)) (s t : unitInterval) :
    Coding.codingDist ((1 / 2 : ℝ) • (Real.sqrt 2 • e)) s t =
      (Real.sqrt 2 / 2) * Coding.codingDist e s t := by
  rw [Coding.codingDist_smul _ _ (by norm_num),
    Coding.codingDist_smul _ _ (by positivity)]
  ring

end BGW.Looptrees
