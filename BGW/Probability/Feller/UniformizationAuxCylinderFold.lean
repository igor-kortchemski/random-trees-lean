/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.UniformizationAuxCylinder
import all BGW.Probability.Feller.UniformizationAuxChain
import all BGW.Probability.Feller.UniformizationAuxClock
import all BGW.Probability.Feller.UniformizationAuxKernel
import all BGW.Probability.Feller.UniformizationAuxSemigroup

/-!
# Ordered cylinders on Skorokhod space

This identifies the folded semigroup expression with the nested operators on consecutive gaps.
It transports the chain-and-clock cylinder integral to the pushforward law.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.UniformizationAux

open BGW.Skorokhod

private abbrev cylinderFold (S : C0FellerSemigroup ℝ)
    (qs : List (ℝ≥0 × C₀(ℝ, ℝ))) : Option (ℝ≥0 × C₀(ℝ, ℝ)) :=
  qs.foldr (fun q acc => some (q.1,
    match acc with
    | none => q.2
    | some r => q.2 * S.op (r.1 - q.1) r.2)) none

private theorem orderedCylinderGap_zero {n : ℕ} (s : ℝ≥0) (t : Fin (n + 1) → ℝ≥0) :
    orderedCylinderGap s t 0 = t 0 - s := rfl

private theorem tail_orderedCylinderGap {n : ℕ} (s : ℝ≥0) (t : Fin (n + 2) → ℝ≥0) :
    Fin.tail (orderedCylinderGap s t) = orderedCylinderGap (t 0) (Fin.tail t) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [orderedCylinderGap, Fin.tail_def]
  · simp [orderedCylinderGap, Fin.tail_def]

private theorem cylinderFold_eq_nested (S : C0FellerSemigroup ℝ) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (f : Fin (n + 1) → C₀(ℝ, ℝ)) :
    ∃ g, cylinderFold S (List.ofFn fun i => (t i, f i)) = some (t 0, g) ∧
      ∀ s, S.op (t 0 - s) g = nestedCylinder S.op n (orderedCylinderGap s t) f := by
  induction n with
  | zero =>
      refine ⟨f 0, by simp [List.ofFn_succ, cylinderFold], fun s => ?_⟩
      rw [nestedCylinder, orderedCylinderGap_zero]
  | succ n ih =>
      obtain ⟨g, hg, hopp⟩ := ih (Fin.tail t) (Fin.tail f)
      refine ⟨f 0 * S.op (Fin.tail t 0 - t 0) g, ?_, fun s => ?_⟩
      · rw [List.ofFn_succ]
        change some (t 0, match cylinderFold S
            (List.ofFn fun i => (Fin.tail t i, Fin.tail f i)) with
          | none => f 0
          | some r => f 0 * S.op (r.1 - t 0) r.2) = _
        rw [hg]
      · rw [nestedCylinder, orderedCylinderGap_zero, tail_orderedCylinderGap, ← hopp]

private theorem measurable_map_chain_clock {E : Type*} [MeasurableSpace E]
    (K : Kernel ℝ ℝ) [IsMarkovKernel K] (path : (ℕ → ℝ) × (ℕ → ℝ) → E)
    (hpath : Measurable path) :
    Measurable (fun x => ((chainLaw K x).prod clockLaw).map path) := by
  let _ : IsProbabilityMeasure clockLaw := by unfold clockLaw; infer_instance
  have hchain : Measurable (chainLaw K) := by
    unfold chainLaw Kernel.trajMeasure
    exact (Measure.measurable_bind' (Kernel.measurable _)).comp
      ((Measure.measurable_map _ (MeasurableEquiv.piUnique _).symm.measurable).comp
        Measure.measurable_dirac)
  apply (Measure.measurable_map _ hpath).comp
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.prod_apply hs]
  exact (Measure.measurable_lintegral (measurable_measure_prodMk_left hs)).comp hchain

private theorem map_chainClock_eval_zero (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (x : ℝ) (T : ℝ≥0) (path : (ℕ → ℝ) × (ℕ → ℝ) → D (T : ℝ) ℝ)
    (hpath : Measurable path)
    (heval : ∀ᵐ w ∂(chainLaw K x).prod clockLaw, path w ⟨0, le_rfl, T.coe_nonneg⟩ = x) :
    (((chainLaw K x).prod clockLaw).map path).map (fun p => p ⟨0, le_rfl, T.coe_nonneg⟩) =
      Measure.dirac x := by
  let _ := chainLaw_isProbabilityMeasure K x
  let _ : IsProbabilityMeasure clockLaw := by unfold clockLaw; infer_instance
  rw [Measure.map_map (measurable_eval_zero T.coe_nonneg) hpath, Function.comp_def,
    Measure.map_congr heval, Measure.map_const, measure_univ, one_smul]

private theorem markov_pathClock_cylinders (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (F : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (hF : ∀ f x, F f x = ∫ y, f y ∂K x)
    (rate T : ℝ≥0) (path : (ℕ → ℝ) × (ℕ → ℝ) → D (T : ℝ) ℝ)
    (hpath : Measurable path)
    (μ : ℝ → ProbabilityMeasure (D (T : ℝ) ℝ))
    (hμ : ∀ x : ℝ, (μ x : Measure (D (T : ℝ) ℝ)) =
      ((chainLaw K x).prod clockLaw).map path)
    (heval : ∀ x, ∀ᵐ w ∂(chainLaw K x).prod clockLaw,
      ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
      path w t = w.1 (clockCount w.2 ((rate : ℝ) * (t : ℝ)))) :
    FellerMarkovCompatible
      (expSemigroup (integralC0Map K F hF) (integralC0Map_norm_le K F hF) rate) μ := by
  let S := expSemigroup (integralC0Map K F hF) (integralC0Map_norm_le K F hF) rate
  apply (fellerMarkovCompatible_iff_cylinders S μ).2
  intro x times functions hlength hordered
  let q := times.zip functions
  have hq : q.Pairwise (fun a b => a.1 ≤ b.1) := by
    rw [← List.map_fst_zip hlength.le] at hordered
    exact List.pairwise_map.1 hordered
  obtain ⟨k, v, hv⟩ : ∃ k, ∃ v : Fin k → Set.Icc (0 : ℝ) (T : ℝ) × C₀(ℝ, ℝ),
      List.ofFn v = q := ⟨q.length, q.get, List.ofFn_get q⟩
  rw [← hv] at hq
  rw [← show List.ofFn v = times.zip functions from hv]
  cases k with
  | zero => simp
  | succ n =>
      let t : Fin (n + 1) → ℝ≥0 := fun i => (v i).1.1.toNNReal
      let f : Fin (n + 1) → C₀(ℝ, ℝ) := fun i => (v i).2
      have hco (i : Fin (n + 1)) : (t i : ℝ) = (v i).1.1 :=
        Real.coe_toNNReal _ (v i).1.2.1
      have hmono : Monotone t := by
        intro i j hij
        apply Real.toNNReal_mono
        obtain rfl | hij := Fin.eq_or_lt_of_le hij
        · exact le_rfl
        · exact (List.pairwise_ofFn.1 hq hij)
      obtain ⟨g, hg, hnest⟩ := cylinderFold_eq_nested S n t f
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
      dsimp only [cylinderFold] at hg
      rw [show (fun i => ((v i).1.1.toNNReal, (v i).2)) = fun i => (t i, f i) by rfl]
      conv_rhs =>
        pattern List.foldr _ _ _
        equals some (t 0, g) =>
          convert hg using 2
          funext a acc
          cases acc <;> rfl
      have htest : Measurable (fun p : D (T : ℝ) ℝ => ∏ i, f i (p (v i).1)) :=
        Finset.measurable_prod _ fun i _ =>
          (map_continuous (f i)).measurable.comp (measurable_eval (v i).1)
      rw [hμ, integral_map hpath.aemeasurable htest.aestronglyMeasurable]
      calc
        _ = ∫ w, ∏ i, f i (w.1 (clockCount w.2 ((rate : ℝ) * (t i : ℝ))))
            ∂(chainLaw K x).prod clockLaw := by
          apply integral_congr_ae
          filter_upwards [heval x] with w hw
          simp only [hco]
          exact Finset.prod_congr rfl fun i _ => congrArg (f i) (hw (v i).1)
        _ = nestedCylinder S.op n (orderedCylinderGap 0 t) f x :=
          integral_counted_chain_cylinder K F hF rate x n t hmono f
        _ = _ := by rw [← hnest 0, tsub_zero]

end BGW.Probability.Feller.UniformizationAux
