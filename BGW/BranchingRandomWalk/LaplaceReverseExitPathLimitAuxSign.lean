/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxLaplace
public import BGW.BranchingRandomWalk.PositiveSpinalChange
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitCoordinates
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitCoordinates

/-!
Generic sign-reversal inputs for the Laplace reverse-exit proof.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Classical Topology
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite

variable {a : ℝ}

/-- Positive-rate exponential times have finite first moment. -/
private theorem laplaceReverseExit_integrable_id_expMeasure {a : ℝ} (ha : 0 < a) :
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

/-- Negation preserves the infinite product of the critical binary step law. -/
private theorem laplace_infinitePi_map_neg [IsProbabilityMeasure (laplaceLaw a)]
    (hsymm : (laplaceLaw a).map Neg.neg = laplaceLaw a) :
    (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)).map (fun ξ n => -ξ n) =
      Measure.infinitePi (fun _ : ℕ => laplaceLaw a) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := inferInstance
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => laplaceLaw a)
    (f := fun _ : ℕ => Neg.neg) (fun _ => measurable_neg)]
  simp only [hsymm]

/-- Negating increments negates every canonical walk position. -/
private theorem laplaceReverseExit_walkPositions_neg (ξ : ℕ → ℝ) :
    walkPositions 0 (fun n => -ξ n) = fun n => -walkPositions 0 ξ n := by
  funext n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [walkPositions_succ, walkPositions_succ, ih]
      ring

/-- The first negative time of the negated walk is the first strictly positive time. -/
private theorem laplaceReverseExit_firstNegative_neg (ξ : ℕ → ℝ) :
    firstNegative (walkPositions 0 (fun n => -ξ n)) =
      MeasureTheory.hittingAfter (fun n (_ : Unit) => walkPositions 0 ξ n)
        (Set.Ioi 0) 0 () := by
  simp only [firstNegative, MeasureTheory.hittingAfter_def, laplaceReverseExit_walkPositions_neg]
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
private abbrev laplaceReverseExit_firstStrictAbove (L : ℝ) (S : ℕ → ℝ) : ℕ∞ :=
  MeasureTheory.hittingAfter (fun n (_ : Unit) => S n) (Set.Ioi L) 0 ()

/-- Overshoot at the first strictly positive hitting time. -/
private abbrev laplaceReverseExit_pathStrictAboveOvershoot (L : ℝ) (S : ℕ → ℝ) : ℝ :=
  if laplaceReverseExit_firstStrictAbove L S = ⊤ then 0 else S (laplaceReverseExit_firstStrictAbove L S).toNat - L

/-- Overshoot of the zero-start canonical walk. -/
private abbrev p3_H : (ℕ → ℝ) → ℝ := fun ξ =>
  laplaceReverseExit_pathStrictAboveOvershoot 0 (walkPositions 0 ξ)

private theorem laplaceReverseExit_integrable_pathStrictAboveOvershoot
    [IsProbabilityMeasure (laplaceLaw a)] (ha : 0 < a)
    (hsymm : (laplaceLaw a).map Neg.neg = laplaceLaw a)
    (hUnder : (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)).map
      (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) = expMeasure a) :
    Integrable p3_H
      (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => laplaceLaw a)
  let U : (ℕ → ℝ) → ℝ := fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)
  let N : (ℕ → ℝ) → (ℕ → ℝ) := fun ξ n => -ξ n
  have hPi : P.map N = P := laplace_infinitePi_map_neg hsymm
  have hpath (ξ : ℕ → ℝ) : walkPositions 0 (N ξ) = fun n => -walkPositions 0 ξ n :=
    laplaceReverseExit_walkPositions_neg ξ
  have hfirst (ξ : ℕ → ℝ) : firstNegative (walkPositions 0 (N ξ)) =
      laplaceReverseExit_firstStrictAbove 0 (walkPositions 0 ξ) := by
    exact laplaceReverseExit_firstNegative_neg ξ
  have hU (ξ : ℕ → ℝ) : p3_H ξ = U (N ξ) := by
    by_cases hτ : laplaceReverseExit_firstStrictAbove 0 (walkPositions 0 ξ) = ⊤
    · have hn : firstNegative (walkPositions 0 (N ξ)) = ⊤ := (hfirst ξ).trans hτ
      simp [p3_H, laplaceReverseExit_pathStrictAboveOvershoot, hτ, hn, U,
        firstNegativeUndershoot_eq_zero_of_eq_top]
    · have hn : firstNegative (walkPositions 0 (N ξ)) ≠ ⊤ := by
        rw [hfirst]
        exact hτ
      simp only [p3_H, laplaceReverseExit_pathStrictAboveOvershoot, hτ,
        ↓reduceIte, U, firstNegativeUndershoot_of_ne_top hn]
      rw [hfirst, hpath]
      simp only [sub_zero, neg_neg]
  have hNU : P.map U = expMeasure a := hUnder
  have hmap : P.map p3_H = expMeasure a := by
    calc
      P.map p3_H = P.map (U ∘ N) := by
        apply Measure.map_congr
        exact ae_of_all _ hU
      _ = (P.map N).map U := (Measure.map_map
        (measurable_firstNegativeUndershoot_walkPositions 0)
        (Measurable.of_eval fun n => (measurable_pi_apply n).neg)).symm
      _ = P.map U := by rw [hPi]
      _ = expMeasure a := hNU
  have hIntExp : Integrable id (expMeasure a) := laplaceReverseExit_integrable_id_expMeasure ha
  change Integrable p3_H P
  rw [← hmap] at hIntExp
  have hfun : p3_H = U ∘ N := funext hU
  have hN : Measurable N := Measurable.of_eval fun n => (measurable_pi_apply n).neg
  have hH : AEMeasurable p3_H P := by
    rw [hfun]
    exact ((measurable_firstNegativeUndershoot_walkPositions 0).comp hN).aemeasurable
  have hi := (integrable_map_measure (μ := P)
    (f := p3_H) (g := id)
    measurable_id.aestronglyMeasurable hH).1 hIntExp
  simpa only [Function.comp_def, id_eq] using hi


namespace LaplaceReverseExit

/-- Generic first-ladder integrability from symmetry and the undershoot law. -/
private theorem integrable_firstLadder {a : ℝ} [IsProbabilityMeasure (laplaceLaw a)] (ha : 0 < a)
    (hsymm : (laplaceLaw a).map Neg.neg = laplaceLaw a)
    (hUnder : (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)).map
      (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) = expMeasure a) :
    Integrable criticalFirstStrictAscendingLadderHeight
      (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)) := by
  change Integrable (fun ξ => pathStrictAboveOvershoot 0 (walkPositions 0 ξ)) _
  exact laplaceReverseExit_integrable_pathStrictAboveOvershoot ha hsymm hUnder

/-- Generic positivity of the first-ladder mean from almost-sure crossing. -/
private theorem firstLadderMean_pos {a : ℝ} [IsProbabilityMeasure (laplaceLaw a)] (ha : 0 < a)
    (hsymm : (laplaceLaw a).map Neg.neg = laplaceLaw a)
    (hUnder : (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)).map
      (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) = expMeasure a)
    (hcross : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a),
      firstStrictAbove 0 (walkPositions 0 ξ) ≠ ⊤) :
    0 < ∫ ξ, criticalFirstStrictAscendingLadderHeight ξ
      ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a) := by
  have hpos : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a),
      0 < criticalFirstStrictAscendingLadderHeight ξ := by
    filter_upwards [hcross] with ξ hfin
    unfold criticalFirstStrictAscendingLadderHeight pathStrictAboveOvershoot
    rw [ite_eq_right hfin, sub_zero]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hfin' := hfin
    rw [firstStrictAbove_eq_hittingAfter] at hfin'
    have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hfin'
    rw [← firstStrictAbove_eq_hittingAfter] at hmem
    rw [← hn] at hmem ⊢
    have hnat : (↑n : ℕ∞).untopA = n := by
      have hcoe : ((↑n : ℕ∞).untopA : ℕ∞) = ↑n := by
        rw [WithTop.untopA_eq_untop (ENat.natCast_ne_top n)]
        exact WithTop.coe_untop (α := ℕ) (↑n) (ENat.natCast_ne_top n)
      exact ENat.natCast_inj.mp hcoe
    have hmem' : walkPositions 0 ξ n ∈ Set.Ioi 0 := hnat ▸ hmem
    exact hmem'
  have hnonneg := hpos.mono fun ξ hξ => hξ.le
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg
    (integrable_firstLadder ha hsymm hUnder)).2
  have hsupport : Function.support criticalFirstStrictAscendingLadderHeight =ᵐ[
      Measure.infinitePi (fun _ : ℕ => laplaceLaw a)] Set.univ := by
    filter_upwards [hpos] with ξ hξ
    exact eq_true (ne_of_gt hξ)
  rw [measure_congr hsupport, measure_univ]
  exact zero_lt_one

end LaplaceReverseExit

end BGW.BranchingRandomWalk
