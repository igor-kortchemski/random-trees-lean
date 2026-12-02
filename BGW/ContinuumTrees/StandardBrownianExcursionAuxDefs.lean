/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianBridge
public import BGW.ContinuumTrees.Vervaat

/-!
# Grid densities and centered rotation for the standard Brownian excursion

This module holds the definitions of the finite-grid identification of the standard Brownian
excursion: the scalar bridge grid density `Identification.bridgeGridDensity`, the radial grid
density `Identification.radialGridDensity` and the centered circular rotation
`Identification.centeredRotate`, with their measurability. They are stated before the
excursion law so that the auxiliary Stage C proof can use them. The home
`BGW.ContinuumTrees.StandardBrownianExcursion` imports this module publicly.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BGW.ContinuumTrees.StandardBrownianExcursion.Identification

/-- The scalar bridge density with respect to product Lebesgue measure on an increasing
interior grid. The endpoint coordinates are fixed at zero. The empty grid has density `1`.
A nonpositive gap in the grid augmented by `0` and `1` gives the totalized value `0`, with
no density interpretation there; the stage hypotheses exclude such gaps. -/
noncomputable def bridgeGridDensity {n : ℕ} (t : Fin n → unitInterval) (x : Fin n → ℝ) :
    ℝ≥0∞ :=
  let times : Fin (n + 2) → ℝ := Fin.cons 0 (Fin.snoc (fun i => (t i : ℝ)) 1)
  let values : Fin (n + 2) → ℝ := Fin.cons 0 (Fin.snoc x 0)
  ENNReal.ofReal ((∏ i : Fin (n + 1),
    gaussianPDFReal 0 (times i.succ - times i.castSucc).toNNReal
      (values i.succ - values i.castSucc)) / gaussianPDFReal 0 1 0)

/-- The radial bridge density on a nonempty increasing interior grid. On the positive orthant
it is the product of killed Gaussian transitions, weighted at the first and last times by
first-passage densities and normalized by `2 / p₁(0)`. It vanishes off that orthant.
A nonpositive gap in the grid augmented by `0` and `1` gives the totalized value `0`, with
no density interpretation there; the stage hypotheses exclude such gaps. -/
noncomputable def radialGridDensity {n : ℕ} (t : Fin (n + 1) → unitInterval)
    (x : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  let p := fun (h y : ℝ) => gaussianPDFReal 0 h.toNNReal y
  let q := fun (h y z : ℝ) => p h (z - y) - p h (z + y)
  let f := fun (h y : ℝ) => y * p h y / h
  if ∀ i, 0 < x i then
    ENNReal.ofReal (2 / p 1 0 * f (t 0) (x 0) *
      (∏ i : Fin n, q ((t i.succ : ℝ) - t i.castSucc) (x i.castSucc) (x i.succ)) *
      f (1 - (t (Fin.last n) : ℝ)) (x (Fin.last n)))
  else 0

/-- Rotate a loop by the supplied time and subtract its value at that time. The zero path is
used off the closed loop set, which has full excursion measure. -/
noncomputable def centeredRotate (z : C(unitInterval, ℝ) × unitInterval) : C(unitInterval, ℝ) :=
  if h : z.1 0 = z.1 1 then
    Vervaat.rotate z.1 h z.2 - ContinuousMap.const unitInterval (z.1 z.2)
  else 0

/-- Centered circular rotation is jointly measurable in the path and shift time. -/
theorem measurable_centeredRotate : Measurable centeredRotate := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let S : Set (C(unitInterval, ℝ) × unitInterval) := {z | z.1 0 = z.1 1}
  have hS : MeasurableSet S :=
    (isClosed_eq ((continuous_eval_const 0).comp continuous_fst)
      ((continuous_eval_const 1).comp continuous_fst)).measurableSet
  have heval : Measurable (fun p : C(unitInterval, ℝ) × unitInterval => p.1 p.2) :=
    continuous_eval.measurable
  have hshift : Measurable (fun z : C(unitInterval, ℝ) × unitInterval =>
      Coding.circularShift z.2 t) :=
    ((measurable_snd.subtype_coe.add measurable_const).fract).subtype_mk
  have hfun : (fun z : C(unitInterval, ℝ) × unitInterval => centeredRotate z t) =
      S.piecewise (fun z => z.1 (Coding.circularShift z.2 t) - z.1 z.2) 0 := by
    funext z
    by_cases hz : z.1 0 = z.1 1
    · simp [centeredRotate, S, hz, Set.piecewise]
    · simp [centeredRotate, S, hz, Set.piecewise]
  rw [hfun]
  exact Measurable.piecewise hS
    ((heval.comp (measurable_fst.prodMk hshift)).sub heval) measurable_const

/-- Each coordinate of a vector padded by zeros at both ends depends measurably on it. -/
private theorem measurable_cons_snoc_apply {n : ℕ} (k : Fin (n + 2)) :
    Measurable (fun x : Fin n → ℝ => (Fin.cons 0 (Fin.snoc x 0) : Fin (n + 2) → ℝ) k) := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cons_zero]
    exact measurable_const
  · simp only [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact measurable_const
    · simp only [Fin.snoc_castSucc]
      exact measurable_pi_apply i

/-- The scalar bridge grid density is measurable on every grid, so it can be used as the
density of `withDensity` without unfolding its formula. -/
theorem measurable_bridgeGridDensity {n : ℕ} (t : Fin n → unitInterval) :
    Measurable (bridgeGridDensity t) := by
  unfold bridgeGridDensity
  refine (((Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 _).comp
    ((measurable_cons_snoc_apply _).sub (measurable_cons_snoc_apply _)))).div_const
      _).ennreal_ofReal

/-- The radial grid density is measurable on every nonempty grid, so it can be used as the
density of `withDensity` without unfolding its formula. -/
theorem measurable_radialGridDensity {n : ℕ} (t : Fin (n + 1) → unitInterval) :
    Measurable (radialGridDensity t) := by
  have hp (h : ℝ) : Measurable (gaussianPDFReal 0 h.toNNReal) := measurable_gaussianPDFReal 0 _
  have hf (h : ℝ) (i : Fin (n + 1)) : Measurable
      (fun x : Fin (n + 1) → ℝ => x i * gaussianPDFReal 0 h.toNNReal (x i) / h) := by
    have := hp h
    fun_prop
  unfold radialGridDensity
  apply Measurable.ite
  · have hs : {x : Fin (n + 1) → ℝ | ∀ i, 0 < x i} =
        ⋂ i : Fin (n + 1), {x : Fin (n + 1) → ℝ | 0 < x i} := by ext; simp
    rw [hs]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  · refine ((((measurable_const.mul (hf _ 0)).mul
      (Finset.measurable_prod _ fun i _ => ?_)).mul (hf _ (Fin.last n)))).ennreal_ofReal
    have := hp ((t i.succ : ℝ) - t i.castSucc)
    fun_prop
  · exact measurable_const

end BGW.ContinuumTrees.StandardBrownianExcursion.Identification
