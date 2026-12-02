/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Levy.FellerCoreAuxPathKernel
import all BGW.Probability.Levy.FellerCoreAuxSemigroup
import Mathlib.MeasureTheory.Integral.Pi

/-! # Private ordered-cylinder calculations for a Lévy path law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Levy.LevyFellerConstruction

open BGW.Skorokhod BGW.Probability.Feller

private noncomputable def nestedCylinder
    (op : ℝ≥0 → C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) :
    (n : ℕ) → (Fin (n + 1) → ℝ≥0) → (Fin (n + 1) → C₀(ℝ, ℝ)) → C₀(ℝ, ℝ)
  | 0, d, f => op (d 0) (f 0)
  | n + 1, d, f => op (d 0) (f 0 * nestedCylinder op n (Fin.tail d) (Fin.tail f))

private def cylinderGaps {n : ℕ} (t : Fin (n + 1) → ℝ≥0) : Fin (n + 1) → ℝ≥0 :=
  fun i => Fin.cases (t 0) (fun j => t j.succ - t j.castSucc) i

private def prependZero {n : ℕ} (t : Fin (n + 1) → ℝ≥0) : Fin (n + 2) → ℝ≥0 :=
  Fin.cons 0 t

private def baseGaps {n : ℕ} (s : ℝ≥0) (t : Fin (n + 1) → ℝ≥0) :
    Fin (n + 1) → ℝ≥0 :=
  fun i => Fin.cases (t 0 - s) (fun j => t j.succ - t j.castSucc) i

private theorem continuous_partialSum (n : ℕ) (i : Fin (n + 1)) :
    Continuous (fun z : Fin n → ℝ => Fin.partialSum z i) := by
  induction n with
  | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp only [Fin.partialSum_zero]
      exact continuous_const
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.partialSum_zero]
        exact continuous_const
      · have heq : (fun z : Fin (n + 1) → ℝ => Fin.partialSum z j.succ) =
            fun z => z 0 + Fin.partialSum (Fin.tail z) j := by
          funext z
          exact Fin.partialSum_succ' z j
        rw [heq]
        exact (continuous_apply 0).add ((ih j).comp (continuous_pi fun k =>
          continuous_apply k.succ))

private theorem continuous_cylinderIntegrand {n : ℕ} (f : Fin (n + 1) → C₀(ℝ, ℝ))
    (x : ℝ) : Continuous (fun z : Fin (n + 1) → ℝ =>
      ∏ i, f i (x + Fin.partialSum z i.succ)) := by
  apply continuous_finsetProd
  intro i _hi
  exact (map_continuous (f i)).comp (continuous_const.add (continuous_partialSum _ i.succ))

private theorem integrable_cylinderIntegrand {n : ℕ} (ν : Fin (n + 1) → ProbabilityMeasure ℝ)
    (f : Fin (n + 1) → C₀(ℝ, ℝ)) (x : ℝ) :
    Integrable (fun z : Fin (n + 1) → ℝ => ∏ i, f i (x + Fin.partialSum z i.succ))
      (Measure.pi fun i => (ν i : Measure ℝ)) := by
  apply Integrable.of_bound (continuous_cylinderIntegrand f x).aestronglyMeasurable
    (∏ i, ‖f i‖)
  filter_upwards [] with z
  rw [norm_prod]
  gcongr with i
  exact (f i).toBCF.norm_coe_le_norm _

private theorem cylinder_prod_cons {n : ℕ} (f : Fin (n + 2) → C₀(ℝ, ℝ))
    (x z₀ : ℝ) (z : Fin (n + 1) → ℝ) :
    (∏ i, f i (x + Fin.partialSum (Fin.cons z₀ z) i.succ)) =
      f 0 (x + z₀) * ∏ i, Fin.tail f i (x + z₀ + Fin.partialSum z i.succ) := by
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.partialSum_succ']
    simp
  · apply Finset.prod_congr rfl
    intro i _hi
    congr 1
    rw [Fin.partialSum_succ']
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_def, add_assoc]

private theorem integral_pi_cylinder {n : ℕ} (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (d : Fin (n + 1) → ℝ≥0)
    (f : Fin (n + 1) → C₀(ℝ, ℝ))
    (op : ℝ≥0 → C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ))
    (hop : ∀ t g x, op t g x = ∫ y, g (x + y) ∂(ν t : Measure ℝ)) (x : ℝ) :
    (∫ z, ∏ i, f i (x + Fin.partialSum z i.succ) ∂(Measure.pi fun i =>
      (ν (d i) : Measure ℝ))) = nestedCylinder op n d f x := by
  induction n generalizing x with
  | zero =>
      rw [nestedCylinder, hop]
      calc
        _ = ∫ z : Fin 1 → ℝ, f 0 (x + z 0) ∂(Measure.pi fun i =>
            (ν (d i) : Measure ℝ)) := by
          apply integral_congr_ae
          filter_upwards [] with z
          rw [Fin.prod_univ_one]
          rw [Fin.partialSum_succ]
          simp
        _ = ∫ z : Fin 1 → ℝ, f 0 (x +
            (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)) z) ∂(Measure.pi fun i =>
              (ν (d i) : Measure ℝ)) := by
          apply integral_congr_ae
          filter_upwards [] with z
          rfl
        _ = _ := (measurePreserving_piUnique (fun i : Fin 1 =>
          (ν (d i) : Measure ℝ))).integral_comp' (fun y => f 0 (x + y))
  | succ n ih =>
      let G : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun z =>
        f 0 (x + z.1) * ∏ i, Fin.tail f i
          (x + z.1 + Fin.partialSum z.2 i.succ)
      have hG : Integrable G (((ν (d 0) : ProbabilityMeasure ℝ) : Measure ℝ).prod
          (Measure.pi fun i : Fin (n + 1) => (ν (d i.succ) : Measure ℝ))) := by
        apply ((measurePreserving_piFinSuccAbove
          (fun i => (ν (d i) : Measure ℝ)) 0).integrable_comp_emb
            (MeasurableEquiv.measurableEmbedding _)).1
        have heq : G ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0) =
            fun z => ∏ i, f i (x + Fin.partialSum z i.succ) := by
          funext z
          change f 0 (x + z 0) * (∏ i, Fin.tail f i
            (x + z 0 + Fin.partialSum (Fin.tail z) i.succ)) = _
          exact (cylinder_prod_cons f x (z 0) (Fin.tail z)).symm.trans <|
            congrArg (fun w : Fin (n + 2) → ℝ =>
              ∏ i, f i (x + Fin.partialSum w i.succ)) (Fin.cons_self_tail z)
        rw [heq]
        exact integrable_cylinderIntegrand (fun i => ν (d i)) f x
      calc
        _ = ∫ z : ℝ × (Fin (n + 1) → ℝ), G z ∂
            (((ν (d 0) : ProbabilityMeasure ℝ) : Measure ℝ).prod
              (Measure.pi fun i : Fin (n + 1) => (ν (d i.succ) : Measure ℝ))) := by
          rw [← ((measurePreserving_piFinSuccAbove
            (fun i => (ν (d i) : Measure ℝ)) 0).symm).integral_comp']
          apply integral_congr_ae
          filter_upwards [] with z
          simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.zero_succAbove, Fin.insertNth_zero]
          exact cylinder_prod_cons f x z.1 z.2
        _ = ∫ y, ∫ z, G (y, z) ∂(Measure.pi fun i : Fin (n + 1) =>
            (ν (d i.succ) : Measure ℝ)) ∂(ν (d 0) : Measure ℝ) := integral_prod G hG
        _ = ∫ y, f 0 (x + y) * nestedCylinder op n (Fin.tail d) (Fin.tail f) (x + y)
            ∂(ν (d 0) : Measure ℝ) := by
          apply integral_congr_ae
          filter_upwards [] with y
          dsimp [G]
          rw [integral_const_mul]
          congr 1
          simpa only [Fin.tail_def] using ih (Fin.tail d) (Fin.tail f) (x + y)
        _ = nestedCylinder op (n + 1) d f x := by
          change (∫ y, (f 0 * nestedCylinder op n (Fin.tail d) (Fin.tail f)) (x + y)
            ∂(ν (d 0) : Measure ℝ)) = _
          rw [← hop (d 0)]
          rfl

private theorem partialSum_increments {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (p : DLoc) :
    ∀ i : Fin (n + 1),
    Fin.partialSum (fun j : Fin (n + 1) =>
      p.1 (prependZero t j.succ) - p.1 (prependZero t j.castSucc)) i.succ =
        p.1 (t i) - p.1 0 := by
  intro i
  induction i using Fin.induction with
  | zero =>
      rw [Fin.partialSum_succ' _ (0 : Fin (n + 1))]
      simp [prependZero]
  | succ i ih =>
      rw [Fin.partialSum_succ, Fin.castSucc_succ, ih]
      simp only [prependZero, Fin.cons_succ]
      ring

private theorem monotone_cons_zero {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) :
    Monotone (prependZero t) := by
  intro i j hij
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · exact (prependZero t j).2
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · simp at hij
    · exact ht (Fin.succ_le_succ_iff.mp hij)

private theorem measurable_increments {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (i : Fin (n + 1)) :
    Measurable (fun p : DLoc => p.1 (prependZero t i.succ) -
      p.1 (prependZero t i.castSucc)) :=
  (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)

private theorem increments_law {n : ℕ} (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure DLoc)
    (hind : HasIndepIncrements (fun t (p : DLoc) => p.1 t) (μ : Measure DLoc))
    (hinc : ∀ s t, s ≤ t → (μ : Measure DLoc).map (fun p => p.1 t - p.1 s) =
      (ν (t - s) : Measure ℝ)) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    (μ : Measure DLoc).map (fun p i => p.1 (prependZero t i.succ) -
      p.1 (prependZero t i.castSucc)) =
        Measure.pi (fun i => (ν (cylinderGaps t i) : Measure ℝ)) := by
  rw [(hind (n + 1) (prependZero t) (monotone_cons_zero ht)).map_fun_eq_pi_map
    (fun i => (measurable_increments t i).aemeasurable)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [cylinderGaps, prependZero] using hinc 0 (t 0) (t 0).2
  · simpa [cylinderGaps, prependZero] using
      hinc (t j.castSucc) (t j.succ) (ht (Fin.castSucc_le_succ j))

private theorem integral_incrementCylinder {n : ℕ} (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hsg : IsContinuousConvolutionSemigroup ν) (μ : ProbabilityMeasure DLoc)
    (hzero : (μ : Measure DLoc).map (DLoc.eval 0) = Measure.dirac 0)
    (hind : HasIndepIncrements (fun t (p : DLoc) => p.1 t) (μ : Measure DLoc))
    (hinc : ∀ s t, s ≤ t → (μ : Measure DLoc).map (fun p => p.1 t - p.1 s) =
      (ν (t - s) : Measure ℝ)) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t)
    (f : Fin (n + 1) → C₀(ℝ, ℝ)) (x : ℝ) :
    (∫ p, ∏ i, f i (x + p.1 (t i)) ∂(μ : Measure DLoc)) =
      nestedCylinder (convolutionC0Semigroup ν hsg).op n (cylinderGaps t) f x := by
  let X : DLoc → Fin (n + 1) → ℝ := fun p i =>
    p.1 (prependZero t i.succ) - p.1 (prependZero t i.castSucc)
  have hX : Measurable X := measurable_pi_iff.2 (measurable_increments t)
  have hstart : ∀ᵐ p ∂(μ : Measure DLoc), p.1 0 = 0 := by
    have hm : Measurable (fun p : DLoc => p.1 0) := DLoc.measurable_eval 0
    have hs : MeasurableSet {x : ℝ | x = 0} := measurableSet_singleton 0
    have hae : ∀ᵐ y ∂(μ : Measure DLoc).map (DLoc.eval 0), y = 0 := by
      rw [hzero]
      simp
    exact (ae_map_iff hm.aemeasurable hs).1 hae
  have hpath : ∀ᵐ p ∂(μ : Measure DLoc), ∀ i,
      x + p.1 (t i) = x + Fin.partialSum (X p) i.succ := by
    filter_upwards [hstart] with p hp i
    have hsum := partialSum_increments t p i
    change Fin.partialSum (X p) i.succ = p.1 (t i) - p.1 0 at hsum
    rw [hp, sub_zero] at hsum
    rw [hsum]
  have hG : AEStronglyMeasurable (fun z : Fin (n + 1) → ℝ =>
      ∏ i, f i (x + Fin.partialSum z i.succ))
      ((μ : Measure DLoc).map X) :=
    (continuous_cylinderIntegrand f x).aestronglyMeasurable
  calc
    _ = ∫ p, ∏ i, f i (x + Fin.partialSum (X p) i.succ) ∂(μ : Measure DLoc) := by
      apply integral_congr_ae
      filter_upwards [hpath] with p hp
      exact Finset.prod_congr rfl fun i _ => congrArg (f i) (hp i)
    _ = ∫ z, ∏ i, f i (x + Fin.partialSum z i.succ) ∂(Measure.pi fun i =>
        (ν (cylinderGaps t i) : Measure ℝ)) := by
      rw [← integral_map hX.aemeasurable hG, increments_law ν μ hind hinc t ht]
    _ = _ := by
      have hconv : ∀ s g z, (convolutionC0Semigroup ν hsg).op s g z =
          ∫ y, g (z + y) ∂(ν s : Measure ℝ) := by
        intro s g z
        exact convolutionC0Semigroup_apply ν hsg s g z
      have hn := integral_pi_cylinder ν (cylinderGaps t) f
        (convolutionC0Semigroup ν hsg).op hconv x
      simpa using hn

private noncomputable def foldCylinder (S : C0FellerSemigroup ℝ) :
    List (ℝ≥0 × C₀(ℝ, ℝ)) → Option (ℝ≥0 × C₀(ℝ, ℝ)) :=
  List.foldr (fun q acc => some (q.1,
    match acc with
    | none => q.2
    | some r => q.2 * S.op (r.1 - q.1) r.2)) none

private theorem foldCylinder_eq_nested {n : ℕ} (S : C0FellerSemigroup ℝ)
    (t : Fin (n + 1) → ℝ≥0) (f : Fin (n + 1) → C₀(ℝ, ℝ)) :
    ∃ g, foldCylinder S (List.ofFn fun i => (t i, f i)) = some (t 0, g) ∧
      ∀ s, S.op (t 0 - s) g = nestedCylinder S.op n
        (baseGaps s t) f := by
  induction n with
  | zero =>
      refine ⟨f 0, by simp [List.ofFn_succ, foldCylinder], fun s => ?_⟩
      rfl
  | succ n ih =>
      obtain ⟨g, hg, hopp⟩ := ih (Fin.tail t) (Fin.tail f)
      refine ⟨f 0 * S.op (Fin.tail t 0 - t 0) g, ?_, fun s => ?_⟩
      · rw [List.ofFn_succ]
        change some (t 0, match foldCylinder S
            (List.ofFn fun i => (Fin.tail t i, Fin.tail f i)) with
          | none => f 0
          | some r => f 0 * S.op (r.1 - t 0) r.2) = _
        rw [hg]
      · change S.op (t 0 - s) _ = S.op (t 0 - s) _
        have htail : Fin.tail (baseGaps s t) = baseGaps (t 0) (Fin.tail t) := by
          funext i
          cases i using Fin.cases <;> rfl
        rw [htail, ← hopp (t 0)]

private theorem markov_pathProbability {T : ℝ≥0} (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hsg : IsContinuousConvolutionSemigroup ν) (μ : ProbabilityMeasure DLoc)
    (F : ℝ × DLoc → D (T : ℝ) ℝ) (hF : Measurable F)
    (hFeval : ∀ x p (t : Set.Icc (0 : ℝ) (T : ℝ)), F (x, p) t = x + p.1 t.1.toNNReal)
    (hzero : (μ : Measure DLoc).map (DLoc.eval 0) = Measure.dirac 0)
    (hind : HasIndepIncrements (fun t (p : DLoc) => p.1 t) (μ : Measure DLoc))
    (hinc : ∀ s t, s ≤ t → (μ : Measure DLoc).map (fun p => p.1 t - p.1 s) =
      (ν (t - s) : Measure ℝ)) :
    FellerMarkovCompatible (convolutionC0Semigroup ν hsg) (pathProbability μ F hF) := by
  apply (fellerMarkovCompatible_iff_cylinders _ _).2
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
      obtain ⟨g, hg, hnest⟩ := foldCylinder_eq_nested (convolutionC0Semigroup ν hsg) t f
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
      dsimp only [foldCylinder] at hg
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
      rw [pathProbability_apply μ F hF, integral_map
        (φ := fun p : DLoc => F (x, p))
        (f := fun p : D (T : ℝ) ℝ => ∏ i, f i (p (v i).1))
        (hF.comp measurable_prodMk_left).aemeasurable htest.aestronglyMeasurable]
      calc
        _ = ∫ p, ∏ i, f i (x + p.1 (t i)) ∂(μ : Measure DLoc) := by
          apply integral_congr_ae
          filter_upwards [] with p
          apply Finset.prod_congr rfl
          intro i _hi
          rw [hFeval]
        _ = nestedCylinder (convolutionC0Semigroup ν hsg).op n (cylinderGaps t) f x :=
          integral_incrementCylinder ν hsg μ hzero hind hinc t hmono f x
        _ = _ := by
          have heq : baseGaps 0 t = cylinderGaps t := by
            funext i
            cases i using Fin.cases <;> simp [baseGaps, cylinderGaps]
          have hn : (convolutionC0Semigroup ν hsg).op (t 0) g =
              nestedCylinder (convolutionC0Semigroup ν hsg).op n (cylinderGaps t) f := by
            rw [← heq]
            simpa only [tsub_zero] using hnest 0
          exact congrArg (fun u : C₀(ℝ, ℝ) => u x) hn.symm

end BGW.Probability.Levy.LevyFellerConstruction
