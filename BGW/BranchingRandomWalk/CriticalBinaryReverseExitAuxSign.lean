/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxFinite
public import BGW.BranchingRandomWalk.CriticalUndershoot
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxFinite
import all BGW.BranchingRandomWalk.CriticalUndershoot

/-!
# Critical binary sign reversal

Exponential moments and sign invariance for the critical binary walk.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Positive-rate exponential times have finite first moment. -/
private theorem binaryReverseExit_integrable_id_expMeasure {a : ℝ} (ha : 0 < a) :
    Integrable id (expMeasure a) := by
  change Integrable id (volume.withDensity (exponentialPDF a))
  apply (integrable_withDensity_iff_integrable_smul₀'
    (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal a)).aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  have hIoi : IntegrableOn (fun x => (exponentialPDF a x).toReal • id x) (Set.Ioi 0) := by
    have hGamma : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Set.Ioi 0) := by
      convert Real.GammaIntegral_convergent (s := 2) (by norm_num) using 1; norm_num
    have hScaled := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x) * x) 0 ha).mpr (by simpa using hGamma)
    refine hScaled.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [exponentialPDF_of_nonneg hx.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ a * Real.exp (-(a * x)))]
    simp only [id_eq, smul_eq_mul]
    ring
  have hIic : IntegrableOn (fun x => (exponentialPDF a x).toReal • id x) (Set.Iic 0) := by
    apply integrableOn_zero.congr_fun_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · rw [exponentialPDF_of_neg (lt_of_le_of_ne hx hx0)]
      simp
  rw [← Measure.restrict_univ (μ := volume), ← Set.Iic_union_Ioi]
  exact integrableOn_union.mpr ⟨hIic, hIoi⟩

/-- Negation preserves the critical binary step law. -/
private theorem binaryReverseExit_criticalBinaryStepLaw_map_neg :
    criticalBinaryStepLaw.map Neg.neg = criticalBinaryStepLaw := by
  let μ : Measure ℕ := Measure.dirac 2
  let c : ℝ := sharedShiftCriticalRate 2 * 2 / (1 + sharedShiftCriticalRate 2)
  let a : ℝ := (1 + sharedShiftCriticalRate 2) / 2
  let g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (c * Real.exp (-a * |u|))
  have hmean : offspringMean μ = 2 := by simp [μ, offspringMean]
  have hm : 1 < (offspringMean μ).toReal := by simp [hmean]
  have hlaw : criticalBinaryStepLaw = volume.withDensity g := by
    have h := tiltedStepLaw_sharedShiftLaw_critical μ hm
    simp only [hmean] at h
    rw [binaryReverseExit_criticalBinaryStepLaw_eq]
    unfold sharedShiftCriticalBinaryLaw
    rw [h]
    congr 1
    funext u
    congr 2
    congr 1
    dsimp [a]
    ring
  ext s hs
  rw [hlaw, Measure.map_apply measurable_neg hs,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hvol : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  simpa only [g, abs_neg] using hvol.setLIntegral_comp_preimage_emb m g s

/-- Negation preserves the infinite product of the critical binary step law. -/
private theorem binaryReverseExit_infinitePi_map_neg :
    (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map (fun ξ n => -ξ n) =
      Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => criticalBinaryStepLaw)
    (f := fun _ : ℕ => Neg.neg) (fun _ => measurable_neg)]
  simp only [binaryReverseExit_criticalBinaryStepLaw_map_neg]

/-- Negating increments negates every canonical walk position. -/
private theorem binaryReverseExit_walkPositions_neg (ξ : ℕ → ℝ) :
    walkPositions 0 (fun n => -ξ n) = fun n => -walkPositions 0 ξ n := by
  funext n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [walkPositions_succ, walkPositions_succ, ih]
      ring

/-- The first negative time of the negated walk is the first strictly positive time. -/
private theorem binaryReverseExit_firstNegative_neg (ξ : ℕ → ℝ) :
    firstNegative (walkPositions 0 (fun n => -ξ n)) =
      MeasureTheory.hittingAfter (fun n (_ : Unit) => walkPositions 0 ξ n)
        (Set.Ioi 0) 0 () := by
  simp only [firstNegative, MeasureTheory.hittingAfter_def, binaryReverseExit_walkPositions_neg]
  by_cases h : ∃ j, 0 ≤ j ∧ walkPositions 0 ξ j ∈ Set.Ioi 0
  · have hn : ∃ j, 0 ≤ j ∧ -walkPositions 0 ξ j ∈ Set.Iio 0 := by simpa using h
    rw [ite_eq_left h, ite_eq_left hn]
    apply congrArg (fun n : ℕ => (n : ℕ∞))
    apply congrArg sInf
    ext j
    simp
  · have hn : ¬∃ j, 0 ≤ j ∧ -walkPositions 0 ξ j ∈ Set.Iio 0 := by simpa using h
    rw [ite_eq_right h, ite_eq_right hn]


/-- The first strictly positive hitting time. -/
private abbrev binaryReverseExit_firstStrictAbove (L : ℝ) (S : ℕ → ℝ) : ℕ∞ :=
  MeasureTheory.hittingAfter (fun n (_ : Unit) => S n) (Set.Ioi L) 0 ()

/-- Overshoot at the first strictly positive hitting time. -/
private abbrev binaryReverseExit_pathStrictAboveOvershoot (L : ℝ) (S : ℕ → ℝ) : ℝ :=
  if binaryReverseExit_firstStrictAbove L S = ⊤ then 0 else S (binaryReverseExit_firstStrictAbove L S).toNat - L

/-- Overshoot of the zero-start canonical walk. -/
private abbrev H : (ℕ → ℝ) → ℝ := fun ξ =>
  binaryReverseExit_pathStrictAboveOvershoot 0 (walkPositions 0 ξ)

private theorem binaryReverseExit_integrable_pathStrictAboveOvershoot :
    Integrable H
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) := by
  let μ : Measure ℕ := Measure.dirac 2
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
  let a : ℝ := (1 + sharedShiftCriticalRate 2) / 2
  let U : (ℕ → ℝ) → ℝ := fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)
  let N : (ℕ → ℝ) → (ℕ → ℝ) := fun ξ n => -ξ n
  have hmean : offspringMean μ = 2 := by simp [μ, offspringMean]
  have hm : 1 < (offspringMean μ).toReal := by simp [hmean]
  have ha : 0 < a := by
    have hlam : 0 < sharedShiftCriticalRate (2 : ℝ≥0∞) :=
      sharedShiftCriticalRate_pos (by norm_num)
    dsimp [a]
    positivity
  have hPi : P.map N = P := binaryReverseExit_infinitePi_map_neg
  have hpath (ξ : ℕ → ℝ) : walkPositions 0 (N ξ) = fun n => -walkPositions 0 ξ n :=
    binaryReverseExit_walkPositions_neg ξ
  have hfirst (ξ : ℕ → ℝ) : firstNegative (walkPositions 0 (N ξ)) =
      binaryReverseExit_firstStrictAbove 0 (walkPositions 0 ξ) := by
    exact binaryReverseExit_firstNegative_neg ξ
  have hU (ξ : ℕ → ℝ) : H ξ = U (N ξ) := by
    by_cases hτ : binaryReverseExit_firstStrictAbove 0 (walkPositions 0 ξ) = ⊤
    · have hn : firstNegative (walkPositions 0 (N ξ)) = ⊤ := (hfirst ξ).trans hτ
      simp [H, binaryReverseExit_pathStrictAboveOvershoot, hτ, hn, U,
        firstNegativeUndershoot_eq_zero_of_eq_top]
    · have hn : firstNegative (walkPositions 0 (N ξ)) ≠ ⊤ := by
        rw [hfirst]
        exact hτ
      simp only [H, binaryReverseExit_pathStrictAboveOvershoot, hτ,
        ↓reduceIte, U, firstNegativeUndershoot_of_ne_top hn]
      rw [hfirst, hpath]
      simp only [sub_zero, neg_neg]
  have hNU : P.map U = expMeasure a := by
    have h := map_firstNegativeUndershoot_sharedShiftCritical μ hm (le_refl 0)
    simpa only [binaryReverseExit_criticalBinaryStepLaw_eq, sharedShiftCriticalBinaryLaw,
      hmean, a, μ, U, P] using h
  have hmap : P.map H = expMeasure a := by
    calc
      P.map H = P.map (U ∘ N) := by
        apply Measure.map_congr
        exact ae_of_all _ hU
      _ = (P.map N).map U := (Measure.map_map
        (measurable_firstNegativeUndershoot_walkPositions 0)
        (Measurable.of_eval fun n => (measurable_pi_apply n).neg)).symm
      _ = P.map U := by rw [hPi]
      _ = expMeasure a := hNU
  have hIntExp : Integrable id (expMeasure a) := binaryReverseExit_integrable_id_expMeasure ha
  change Integrable H P
  rw [← hmap] at hIntExp
  have hfun : H = U ∘ N := funext hU
  have hN : Measurable N := Measurable.of_eval fun n => (measurable_pi_apply n).neg
  have hH : AEMeasurable H P := by
    rw [hfun]
    exact ((measurable_firstNegativeUndershoot_walkPositions 0).comp hN).aemeasurable
  have hi := (integrable_map_measure (μ := P)
    (f := H) (g := id)
    measurable_id.aestronglyMeasurable hH).1 hIntExp
  simpa only [Function.comp_def, id_eq] using hi

end BGW.BranchingRandomWalk
