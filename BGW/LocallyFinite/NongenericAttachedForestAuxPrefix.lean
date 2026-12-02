/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericAttachedIndependence
public import BGW.Probability.RealWalkExitCount
import BGW.Probability.TotalVariation.Discrete
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Finite attached-size prefixes and iid walk laws

The optional tree slots are pushed forward to centered real steps. On the iid side, a path
up to its terminal time only depends on its finite prefix, with the floor at that time included.
-/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedForest

open Filter MeasureTheory
open scoped Topology
open BGW.Probability.RealWalk
open BGW.StableTrees (stepPathLaw coe_stepPathLaw)
open BGW.Probability.TotalVariation (tvDist_map_le)
open BGW.Skorokhod (D realStepPath realStepPath_apply measurable_realStepPath)

noncomputable section

/-- The finite plane-tree carrier is discrete, as in the independence theorem. -/
local instance prefixTreeMeasurableSpace :
    MeasurableSpace PlaneTree := ⊤

/-- Singletons are measurable in the finite plane-tree carrier. -/
local instance prefixTreeMeasurableSingletonClass :
    MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

/-- Optional slots use the discrete structure of the independence theorem. -/
local instance prefixSlotMeasurableSpace :
    MeasurableSpace (Option PlaneTree) := ⊤

/-- Singletons are measurable in the optional slot carrier. -/
local instance prefixSlotMeasurableSingletonClass :
    MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩

/-- Each slot contributes its size, with absence contributing zero, minus the centering. -/
def centeredSlots {k : ℕ} (m : ℝ) (x : Fin k → Option PlaneTree) (i : Fin k) : ℝ :=
  ((x i).map PlaneTree.size).getD 0 - m

/-- Centering each iid optional tree slot pushes the prefix law to a product of real size laws. -/
lemma iidAttachedTreeLaw_map_centeredSlots (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (m : ℝ) (k : ℕ) :
    (iidAttachedTreeLaw μ k).map (centeredSlots m) =
      Measure.pi (fun _ : Fin k => (finiteBienaymeTreeLaw μ).map
        (fun t : PlaneTree => (t.size : ℝ) - m)) := by
  rw [iidAttachedTreeLaw, Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _)]
  exact Measure.pi_map_pi (μ := fun _ : Fin k => finiteBienaymeTreeLaw μ)
    (f := fun _ (t : PlaneTree) => (t.size : ℝ) - m)
    (fun _ => (measurable_of_countable _).aemeasurable)

/-- The size pushforward of the unconditioned finite-tree law, computed on locally finite trees
when extinction holds almost surely. -/
lemma finiteBienaymeTreeLaw_map_centeredSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hfin : ∀ᵐ T ∂bienaymeLaw μ, FiniteVertices T) (m : ℝ) :
    (finiteBienaymeTreeLaw μ).map (fun t : PlaneTree => (t.size : ℝ) - m) =
      (bienaymeLaw μ).map (fun T : Tree => ({u | Present T u}.ncard : ℝ) - m) := by
  let F : Tree → ℝ := fun T => ({u | Present T u}.ncard : ℝ) - m
  have hF : Measurable F := by
    apply (measurable_const (a := -m)).measurable_of_countable_ne
    apply (Set.countable_range PlaneTree.toLocallyFinite).mono
    intro T hT
    by_contra h
    have hInf : ¬ FiniteVertices T := by
      simpa only [range_toLocallyFinite, Set.mem_ofPred_eq] using h
    exact hT (by simp [F, Set.Infinite.ncard hInf])
  have hsize : F ∘ PlaneTree.toLocallyFinite = fun t => (t.size : ℝ) - m := by
    funext t
    simp only [Function.comp_apply, F, ncard_present_toLocallyFinite]
  have hrestrict : (bienaymeLaw μ).restrict {T | FiniteVertices T} = bienaymeLaw μ :=
    Measure.restrict_eq_self_of_ae_mem (s := {T | FiniteVertices T}) hfin
  rw [← hsize, ← Measure.map_map hF measurableEmbedding_toLocallyFinite.measurable,
    finiteBienaymeTreeLaw_map_toLocallyFinite, hrestrict]

/-- The centered walk from a finite vector, extended by zero steps. When the normalizer `b` is
zero, division by zero gives the zero path. -/
noncomputable def finiteStepPath (T : ℝ) (N : ℕ) (b : ℝ) {k : ℕ} (x : Fin k → ℝ) :
    D T ℝ :=
  realStepPath T N b (fun i => if hi : i < k then x ⟨i, hi⟩ else 0)

/-- Measurability of the step path from a finite vector. -/
lemma measurable_finiteStepPath (T : ℝ) (N : ℕ) (b : ℝ) (k : ℕ) :
    Measurable (finiteStepPath T N b (k := k)) := by
  apply (measurable_realStepPath T N b).comp
  apply Measurable.of_eval
  intro i
  by_cases hi : i < k
  · simpa only [dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : Fin k) :
      Measurable (fun x : Fin k → ℝ => x ⟨i, hi⟩))
  · simp only [dite_eq_right hi]
    exact measurable_const

/-- The step path agrees with the infinite walk whenever the last evaluated index is available. -/
private lemma finiteStepPath_prefixVec (T : ℝ) (N : ℕ) (b : ℝ) {k : ℕ}
    (hk : ⌊(N : ℝ) * T⌋₊ ≤ k) (x : ℕ → ℝ) :
    finiteStepPath T N b (prefixVec k x) = realStepPath T N b x := by
  apply BGW.Skorokhod.ext
  intro t
  rw [finiteStepPath, realStepPath_apply, realStepPath_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hfloor : ⌊(N : ℝ) * (t : ℝ)⌋₊ ≤ k :=
    (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg N))).trans hk
  simp [prefixVec, (Finset.mem_range.mp hi).trans_le hfloor]

/-- The iid finite-vector path has the canonical iid walk law. -/
lemma map_finiteStepPath_pi (ν : ProbabilityMeasure ℝ) (T : ℝ) (N : ℕ)
    (B : ℕ → ℝ) {k : ℕ} (hk : ⌊(N : ℝ) * T⌋₊ ≤ k) :
    (Measure.pi (fun _ : Fin k => (ν : Measure ℝ))).map (finiteStepPath T N (B N)) =
      (stepPathLaw ν T B N : Measure (D T ℝ)) := by
  rw [← iidLaw_map_prefix, Measure.map_map (measurable_finiteStepPath T N (B N) k)
    (measurable_prefixVec k), coe_stepPathLaw]
  congr 1
  funext x
  exact finiteStepPath_prefixVec T N (B N) hk x

/-- Pushing both prefix laws forward to centered paths contracts the original TV distance. -/
lemma tendsto_tvDist_centeredPrefixPaths {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ γ η T : ℝ} {L : ℝ → ℝ} {N : ℕ → ℕ} {b : ℕ → ℝ}
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ)
    (hη₀ : 0 < η) (hη₁ : η < 1) (m : ℝ) :
    Tendsto (fun n : ℕ =>
      let k := attachedForestCutoff γ η n
      let F := finiteStepPath T (N n) (b n) (k := k) ∘ centeredSlots m
      tvDist ((attachedTreePrefixLaw μ n k).map F) ((iidAttachedTreeLaw μ k).map F))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => tvDist_nonneg) ?_
    (nongeneric_attachedTreePrefix_tvDist h hγ hη₀ hη₁)
  intro n
  exact tvDist_map_le _ _ _ ((measurable_finiteStepPath _ _ _ _).comp
    (measurable_of_countable _))

/-- Translating every real step is the same as translating the sum by the accumulated
centering, including at a zero normalizer. -/
lemma scaledSumLaw_map_sub (ν ρ : ProbabilityMeasure ℝ) (m : ℝ)
    (hρ : (ρ : Measure ℝ) = (ν : Measure ℝ).map (fun x => x - m))
    (B : ℕ → ℝ) (n : ℕ) :
    (scaledSumLaw ρ B n : Measure ℝ) = (sumLaw ν n : Measure ℝ).map
      (fun x => (x - n * m) / B n) := by
  let C : (ℕ → ℝ) → (ℕ → ℝ) := fun x i => x i - m
  have hC : Measurable C := Measurable.of_eval fun i => by
    change Measurable (fun x : ℕ → ℝ => x i - m)
    have hi : Measurable (fun x : ℕ → ℝ => x i) := measurable_pi_apply i
    exact hi.sub_const m
  have hid : (iidLaw ρ : Measure (ℕ → ℝ)) = (iidLaw ν : Measure (ℕ → ℝ)).map C := by
    simp only [coe_iidLaw, hρ]
    exact (Measure.infinitePi_map_pi (fun _ : ℕ => (ν : Measure ℝ))
      (f := fun _ x => x - m) (fun _ => measurable_id.sub_const m)).symm
  change ((sumLaw ρ n : Measure ℝ).map (fun x => x / B n)) = _
  have hdiv : Measurable (fun x : ℝ => x / B n) := by fun_prop
  have hsub : Measurable (fun x : ℝ => (x - n * m) / B n) := by fun_prop
  rw [coe_sumLaw, coe_sumLaw, hid,
    Measure.map_map (measurable_partialSum n) hC,
    Measure.map_map hdiv ((measurable_partialSum n).comp hC),
    Measure.map_map hsub (measurable_partialSum n)]
  congr 1
  funext x
  simp only [Function.comp_apply, C, partialSum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma measureReal_le_add_tvDist {E : Type*} [MeasurableSpace E]
    (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : Set E) (hA : MeasurableSet A) : P.real A ≤ Q.real A + tvDist P Q := by
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real A - Q.real A| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation Set.univ
    rw [← Measure.toSignedMeasure_sub_apply hA, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation A).trans (measure_mono (Set.subset_univ A))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'
  linarith [le_abs_self (P.real A - Q.real A)]

/-- A vanishing TV error preserves weak convergence of the path laws. -/
lemma tendsto_of_tvDist {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    [SecondCountableTopology E] (P Q : ℕ → ProbabilityMeasure E) {R : ProbabilityMeasure E}
    (hQ : Tendsto Q atTop (𝓝 R))
    (hd : Tendsto (fun n => tvDist (P n : Measure E) (Q n : Measure E)) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 R) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)
  have heQ : Tendsto (fun n => e (Q n)) atTop (𝓝 (e R)) :=
    e.continuous.continuousAt.tendsto.comp hQ
  have hbound (n : ℕ) : dist (e (P n)) (e (Q n)) ≤
      tvDist (P n : Measure E) (Q n : Measure E) := by
    change levyProkhorovDist (P n : Measure E) (Q n : Measure E) ≤ _
    apply levyProkhorovDist_le_of_forall_le _ _ tvDist_nonneg
    intro ε A hε hA
    have hr := (measureReal_le_add_tvDist (P n : Measure E) (Q n : Measure E) A hA).trans
      (add_le_add_right hε.le _)
    have hε₀ := tvDist_nonneg.trans_lt hε
    have hm := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_add measureReal_nonneg hε₀.le, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at hm
    exact hm.trans (add_le_add (measure_mono (Metric.self_subset_thickening hε₀ A)) le_rfl)
  have hclose := squeeze_zero (fun _ => dist_nonneg) hbound hd
  have heP : Tendsto (fun n => e (P n)) atTop (𝓝 (e R)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle (e (P n)) (e (Q n)) (e R))
      (by simpa only [add_zero] using hclose.add (tendsto_iff_dist_tendsto_zero.mp heQ))
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    e.symm.continuous.continuousAt.tendsto.comp heP

end

end BGW.LocallyFinite.NongenericAttachedForest
