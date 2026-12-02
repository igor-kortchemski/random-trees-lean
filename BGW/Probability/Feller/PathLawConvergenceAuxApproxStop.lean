/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.PathLawConvergenceAuxStopped
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Approximation of bounded stopping times

The capped dyadic right approximations are stopping times for the raw coordinate filtration.
Right continuity at both observation times gives convergence of the squared increments.
-/

open Filter MeasureTheory Set
open scoped NNReal Topology ZeroAtInfty

namespace BGW.Probability.Feller.PathLawConvergence

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {T : ℝ}

private theorem finite_stop_dyadicRightTime (hT : 0 ≤ T) (n : ℕ)
    {τ : D T E → Icc (0 : ℝ) T} (hτ : IsStopTime (rawPathFiltration (E := E)) τ) :
    IsStopTime (rawPathFiltration (E := E)) (fun p => dyadicRightTime hT n (τ p)) ∧
      (range fun p => dyadicRightTime hT n (τ p)).Finite := by
  let k : ℝ := 2 ^ n
  have hk : 0 < k := by dsimp [k]; positivity
  let grid (i : ℕ) : Icc (0 : ℝ) T :=
    ⟨min ((i : ℝ) / k) T, le_min (by positivity) hT, min_le_right _ _⟩
  let index (t : Icc (0 : ℝ) T) := Nat.ceil (k * (t : ℝ))
  have hgrid : Monotone grid := by
    intro i j hij
    change min ((i : ℝ) / k) T ≤ min ((j : ℝ) / k) T
    exact min_le_min_right _ (div_le_div_of_nonneg_right (by exact_mod_cast hij) hk.le)
  have hround (t : Icc (0 : ℝ) T) : dyadicRightTime hT n t = grid (index t + 1) :=
    Subtype.ext rfl
  have hcut (t : Icc (0 : ℝ) T) (i : ℕ) : t ≤ grid i ↔ index t ≤ i := by
    change (t : ℝ) ≤ min ((i : ℝ) / k) T ↔ Nat.ceil (k * (t : ℝ)) ≤ i
    rw [le_min_iff, Nat.ceil_le, and_iff_left t.2.2, le_div_iff₀ hk, mul_comm (t : ℝ)]
  refine ⟨?_, ?_⟩
  · intro t
    rw [show {p | dyadicRightTime hT n (τ p) ≤ t} =
        ⋃ i : {i : ℕ // grid (i + 1) ≤ t}, {p | τ p ≤ grid i.1} by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, hround, hcut]
      constructor
      · intro hp
        exact ⟨⟨index (τ p), hp⟩, le_rfl⟩
      · rintro ⟨i, hi⟩
        exact (hgrid (Nat.add_le_add_right hi 1)).trans i.2]
    exact MeasurableSet.iUnion fun i => rawPathFiltration.mono
      ((hgrid (Nat.le_succ i.1)).trans i.2) _ (hτ (grid i.1))
  · refine ((Finset.range (Nat.ceil (k * T) + 1)).finite_toSet.image
      (fun i => grid (i + 1))).subset ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨index (τ p), ?_, (hround (τ p)).symm⟩
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.ceil_mono (mul_le_mul_of_nonneg_left (τ p).2.2 hk.le)))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tendsto_eval_from_right (p : D T E) {v : ℕ → Icc (0 : ℝ) T}
    {s : Icc (0 : ℝ) T} (hv : Tendsto v atTop (𝓝 s)) (hs : ∀ n, s ≤ v n) :
    Tendsto (fun n => p (v n)) atTop (𝓝 (p s)) :=
  (continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag p).isRightContinuous s)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hv, Eventually.of_forall hs⟩)

private theorem integral_squaredIncrement_stop [LocallyCompactSpace E]
    [TopologicalSpace.SeparableSpace E] (hT : 0 ≤ T) (S : C0FellerSemigroup E)
    (P : HasFellerPathLaw S (T := T)) (x : E) (f : C₀(E, ℝ)) {h B : ℝ} (hh : 0 ≤ h)
    (hB : ∀ d ≤ h.toNNReal, ∀ y, squaredPayoff S f d y ≤ B)
    {τ : D T E → Icc (0 : ℝ) T} (hτ : IsStopTime (rawPathFiltration (E := E)) τ) :
    (∫ p, squaredIncrement f p (τ p) (cappedAdd hT h (τ p))
      ∂(P.pathLaw x : Measure (D T E))) ≤ B := by
  let μ : Measure (D T E) := P.pathLaw x
  let q (n : ℕ) (p : D T E) := dyadicRightTime hT n (τ p)
  have hq (n : ℕ) := finite_stop_dyadicRightTime hT n hτ
  refine le_of_tendsto' (x := atTop) (f := fun n =>
    ∫ p, squaredIncrement f p (q n p) (cappedAdd hT h (q n p)) ∂μ) ?_ (fun n =>
    integral_squaredIncrement_finite_stop hT S P x f hh hB (hq n).1 (hq n).2)
  apply tendsto_integral_of_dominated_convergence (fun _ => (‖f‖ + ‖f‖) ^ 2)
  · intro n
    exact (measurable_squaredIncrement_stop hT h f (hq n).1).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ (fun p => norm_squaredIncrement_le f p (q n p) (cappedAdd hT h (q n p)))
  · apply ae_of_all
    intro p
    have hstart := tendsto_eval_from_right p (tendsto_dyadicRightTime hT (τ p))
      (fun n => le_dyadicRightTime hT n (τ p))
    have hend := tendsto_eval_from_right p
      (((continuous_cappedAdd hT h).tendsto (τ p)).comp (tendsto_dyadicRightTime hT (τ p)))
      (fun n => cappedAdd_mono hT h (le_dyadicRightTime hT n (τ p)))
    exact (((f.continuous.tendsto _).comp hend).sub
      ((f.continuous.tendsto _).comp hstart)).pow 2

end BGW.Probability.Feller.PathLawConvergence
