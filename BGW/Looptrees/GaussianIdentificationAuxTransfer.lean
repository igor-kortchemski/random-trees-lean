/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Spine.Trunk
public import BGW.StableTrees.Scalar.ForestBounds
public import BGW.Looptrees.GaussianHeight
import all BGW.Looptrees.GaussianHeightAuxLaw

/-!
# Marked-vertex transfer for the Gaussian identification

A dependent uniform-vertex event is decomposed into fibers of a prescribed trunk. Small fibers
are then bounded by the independent trunk-star law and the detached-forest density estimate.
-/

@[expose] public section

noncomputable section

attribute [local instance] BGW.Probability.planeTreeMeasurableSpace
attribute [local instance] Classical.propDecidable

open BGW BGW.PlaneTree BGW.StableTrees BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Classical ENNReal NNReal

namespace BGW.Looptrees.GaussianIdentification

open BGW.Spine

private noncomputable instance criticalTrunkStarLaw_isProbabilityMeasure
    (μ : PMF ℕ) (hμ : IsCritical μ) (h : ℕ) :
    IsProbabilityMeasure (criticalTrunkStarLaw μ hμ h) := by
  unfold criticalTrunkStarLaw trunkStarLaw
  infer_instance

private noncomputable def trunkAtomReal (μ : PMF ℕ) (hμ : IsCritical μ)
    (s : List SpineStep) : ℝ :=
  (criticalTrunkStarLaw μ hμ s.length).real {(List.equivSigmaTuple s).2}

private theorem trunkAtomReal_ofFn (μ : PMF ℕ) (hμ : IsCritical μ)
    {h : ℕ} (x : Fin h → SpineStep) :
    trunkAtomReal μ hμ (List.ofFn x) = (criticalTrunkStarLaw μ hμ h).real {x} := by
  have hleft := criticalTrunkStarLaw_apply_singleton hμ
    (s := (List.equivSigmaTuple (List.ofFn x)).2)
  have hright := criticalTrunkStarLaw_apply_singleton hμ (s := x)
  unfold trunkAtomReal
  change ((criticalTrunkStarLaw μ hμ (List.equivSigmaTuple (List.ofFn x)).1)
    {(List.equivSigmaTuple (List.ofFn x)).2}).toReal =
      ((criticalTrunkStarLaw μ hμ h) {x}).toReal
  rw [hleft, hright]
  have hl : List.ofFn (List.equivSigmaTuple (List.ofFn x)).2 = List.ofFn x :=
    List.equivSigmaTuple.symm_apply_apply (List.ofFn x)
  rw [hl]

private theorem trunkAtomReal_nonneg (μ : PMF ℕ) (hμ : IsCritical μ)
    (s : List SpineStep) : 0 ≤ trunkAtomReal μ hμ s := measureReal_nonneg

/-- Vertex-carrier form of the exact uniform-vertex probability. -/
private noncomputable def vertexProbV (μ : PMF ℕ) (n : ℕ)
    (A : (τ : PlaneTree) → τ.Vertex → Prop) : ℝ :=
  ∑' τ : {τ : PlaneTree // τ.size = n},
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.1.toLocallyFinite}).toReal *
      ((n : ℝ)⁻¹ * ∑ v : τ.1.Vertex, if A τ.1 v then (1 : ℝ) else 0)

private noncomputable def markedWeight (μ : PMF ℕ) (n : ℕ)
    (A : (τ : PlaneTree) → τ.Vertex → Prop)
    (q : Σ τ : PlaneTree, τ.Vertex) : ℝ :=
  if q.1.size = n then
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {q.1.toLocallyFinite}).toReal *
      (n : ℝ)⁻¹ * if A q.1 q.2 then (1 : ℝ) else 0 else 0

private noncomputable def unitMarkedWeight (μ : PMF ℕ) (n : ℕ)
    (q : Σ τ : PlaneTree, τ.Vertex) : ℝ :=
  if q.1.size = n then
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {q.1.toLocallyFinite}).toReal *
      (n : ℝ)⁻¹ else 0

private theorem summable_unitMarkedWeight {μ : PMF ℕ} {n : ℕ} (hn : n ≠ 0)
    (htrue : vertexProbV μ n (fun _ _ => True) = 1) :
    Summable (unitMarkedWeight μ n) := by
  let H : PlaneTree → ℝ := fun τ => if τ.size = n then
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal else 0
  have hHsum : (∑' τ, H τ) = 1 := by
    rw [← htrue]
    unfold vertexProbV H
    simp only [ite_true]
    let F : PlaneTree → ℝ := fun τ =>
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
        ((n : ℝ)⁻¹ * ∑ _v : τ.Vertex, (1 : ℝ))
    calc
      _ = ∑' τ : PlaneTree, Set.indicator {τ : PlaneTree | τ.size = n} F τ := by
        apply tsum_congr
        intro τ
        by_cases hτ : τ.size = n
        · simp only [Set.indicator_of_mem, Set.mem_ofPred_eq, hτ, F]
          have hcard : (∑ _v : τ.Vertex, (1 : ℝ)) = n := by simp [← hτ]
          rw [hcard]
          field_simp [hn]
          simp
        · simp [F, Set.indicator, hτ]
      _ = ∑' τ : {τ : PlaneTree // τ.size = n}, F τ :=
        (@tsum_subtype ℝ PlaneTree _ _ {τ : PlaneTree | τ.size = n} F).symm
      _ = _ := rfl
  have hH : Summable H := by
    by_contra hs
    rw [tsum_eq_zero_of_not_summable hs] at hHsum
    norm_num at hHsum
  rw [summable_sigma_of_nonneg (fun q => by
    dsimp [unitMarkedWeight]
    positivity)]
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  apply hH.congr
  intro τ
  by_cases hτ : τ.size = n
  · simp only [unitMarkedWeight, hτ, ↓reduceIte, tsum_fintype]
    simp [H, hτ]
    field_simp [hn]
  · simp [unitMarkedWeight, H, hτ]

private theorem summable_markedWeight {μ : PMF ℕ} {n : ℕ} (hn : n ≠ 0)
    (htrue : vertexProbV μ n (fun _ _ => True) = 1)
    (A : (τ : PlaneTree) → τ.Vertex → Prop) :
    Summable (markedWeight μ n A) := by
  have hG := summable_unitMarkedWeight hn htrue
  have hnonneg (q : Σ τ : PlaneTree, τ.Vertex) : 0 ≤ unitMarkedWeight μ n q := by
    dsimp [unitMarkedWeight]
    positivity
  have hle (q : Σ τ : PlaneTree, τ.Vertex) :
      markedWeight μ n A q ≤ unitMarkedWeight μ n q := by
    by_cases hsize : q.1.size = n
    · by_cases hA : A q.1 q.2
      · simp [markedWeight, unitMarkedWeight, hsize, hA]
      · simp [markedWeight, unitMarkedWeight, hsize, hA]
        positivity
    · simp [markedWeight, unitMarkedWeight, hsize]
  have hF0 : 0 ≤ markedWeight μ n A := fun q => by
    dsimp [markedWeight]
    positivity
  exact Summable.of_nonneg_of_le hF0 hle hG

private theorem vertexProbV_eq_marked {μ : PMF ℕ} {n : ℕ} (hn : n ≠ 0)
    (htrue : vertexProbV μ n (fun _ _ => True) = 1)
    (A : (τ : PlaneTree) → τ.Vertex → Prop) :
    vertexProbV μ n A = ∑' q : Σ τ : PlaneTree, τ.Vertex, markedWeight μ n A q := by
  have hF := summable_markedWeight hn htrue A
  unfold vertexProbV
  calc
    _ = ∑' τ : PlaneTree, if τ.size = n then
        ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
          ((n : ℝ)⁻¹ * ∑ v : τ.Vertex, if A τ v then (1 : ℝ) else 0) else 0 := by
      calc
        _ = ∑' τ : PlaneTree, Set.indicator {τ : PlaneTree | τ.size = n} (fun τ =>
            ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
              ((n : ℝ)⁻¹ * ∑ v : τ.Vertex, if A τ v then (1 : ℝ) else 0)) τ :=
          @tsum_subtype ℝ PlaneTree _ _ {τ : PlaneTree | τ.size = n} (fun τ =>
            ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
              ((n : ℝ)⁻¹ * ∑ v : τ.Vertex, if A τ v then (1 : ℝ) else 0))
        _ = _ := by apply tsum_congr; intro τ; simp [Set.indicator]
    _ = ∑' τ : PlaneTree, ∑' v : τ.Vertex, markedWeight μ n A ⟨τ, v⟩ := by
      apply tsum_congr
      intro τ
      by_cases hτ : τ.size = n
      · simp only [hτ, ↓reduceIte, tsum_fintype, markedWeight]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hAv : A τ v <;> simp [hAv]
      · simp [markedWeight, hτ]
    _ = _ := hF.tsum_sigma.symm

/-- Reindex a summable real series by fibers of any map. -/
private theorem tsum_fiberwise_real {β γ : Type*}
    (f : β → ℝ) (hf : Summable f) (g : β → γ) :
    (∑' x, ∑' b : g ⁻¹' {x}, f b) = ∑' i, f i := by
  apply HasSum.tsum_eq
  let e := Equiv.sigmaFiberEquiv g
  apply (e.hasSum_iff.mpr hf.hasSum).sigma
  exact fun _ => (hf.subtype _).hasSum_iff.mpr rfl

private noncomputable def trunkDensityReal (μ : PMF ℕ) (n : ℕ) (s : List SpineStep) : ℝ :=
  (forestWeight μ (trunkLeaves s) (n - s.length) /
    ((n : ℝ≥0∞) * bienaymeLaw μ.toMeasure (sizeEvent n))).toReal

/-- The real-valued exact atom at a prescribed trunk. -/
private theorem trunk_atom_toReal {μ : PMF ℕ} (hμ : IsCritical μ)
    {n : ℕ} (hn : Admissible μ n) {h : ℕ} (s : Fin h → SpineStep) :
    (n : ℝ)⁻¹ * ∑' τ : {τ : PlaneTree // τ.size = n},
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.1.toLocallyFinite}).toReal *
        (Finset.univ.filter
          (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = List.ofFn s)).card =
      (criticalTrunkStarLaw μ hμ h).real {s} * trunkDensityReal μ n (List.ofFn s) := by
  let L : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ * ∑' τ : {τ : PlaneTree // τ.size = n},
    (bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.1.toLocallyFinite} *
      (Finset.univ.filter
        (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = List.ofFn s)).card
  let R : ℝ≥0∞ := criticalTrunkStarLaw μ hμ h {s} *
    forestWeight μ (trunkLeaves (List.ofFn s)) (n - h) /
      ((n : ℝ≥0∞) * bienaymeLaw μ.toMeasure (sizeEvent n))
  have hE : L = R := exactUniformVertex_trunkSteps_eq hμ hn s
  have hreal := congrArg ENNReal.toReal hE
  dsimp [L, R] at hreal
  rw [mul_div_assoc] at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hreal
  rw [ENNReal.tsum_toReal_eq (fun τ => ENNReal.mul_ne_top (measure_ne_top _ _)
    (ENNReal.natCast_ne_top _))] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  simpa only [measureReal_def, trunkDensityReal, List.length_ofFn] using hreal

private noncomputable def trunkOf (q : Σ τ : PlaneTree, τ.Vertex) : List SpineStep :=
  trunkSteps q.1 q.2.1

private def fiberEquiv (s : List SpineStep) :
    (trunkOf ⁻¹' {s}) ≃
      Σ τ : PlaneTree, {v : τ.Vertex // trunkSteps τ v.1 = s} where
  toFun q := ⟨q.1.1, q.1.2, q.2⟩
  invFun q := ⟨⟨q.1, q.2.1⟩, q.2.2⟩
  left_inv := by rintro ⟨⟨τ, v⟩, h⟩; rfl
  right_inv := by rintro ⟨τ, v, h⟩; rfl

private theorem marked_fiber_eq {μ : PMF ℕ} (hμ : IsCritical μ)
    {n : ℕ} (hn : Admissible μ n)
    (htrue : vertexProbV μ n (fun _ _ => True) = 1)
    (A : (τ : PlaneTree) → τ.Vertex → Prop) (T : List SpineStep → Prop)
    (hA : ∀ τ v, A τ v ↔ T (trunkSteps τ v.1)) (s : List SpineStep) :
    (∑' q : trunkOf ⁻¹' {s}, markedWeight μ n A q) =
      if T s then
        trunkAtomReal μ hμ s *
          trunkDensityReal μ n s else 0 := by
  have hn0 : n ≠ 0 := by
    intro hzero
    subst n
    exact hn (by simp [sizeEvent_zero])
  have hF := summable_markedWeight hn0 htrue A
  have hf : Summable (fun q : trunkOf ⁻¹' {s} => markedWeight μ n A q) := hF.subtype _
  have hreindex : (∑' q : trunkOf ⁻¹' {s}, markedWeight μ n A q) =
      ∑' q : Σ τ : PlaneTree, {v : τ.Vertex // trunkSteps τ v.1 = s},
        markedWeight μ n A ⟨q.1, q.2.1⟩ := by
    convert (fiberEquiv s).tsum_eq (fun q :
      Σ τ : PlaneTree, {v : τ.Vertex // trunkSteps τ v.1 = s} =>
        markedWeight μ n A ⟨q.1, q.2.1⟩) using 1
    apply tsum_congr
    intro q
    rfl
  rw [hreindex]
  have hs : Summable (fun q : Σ τ : PlaneTree, {v : τ.Vertex // trunkSteps τ v.1 = s} =>
      markedWeight μ n A ⟨q.1, q.2.1⟩) := by
    rw [← (fiberEquiv s).summable_iff]
    exact hf
  rw [hs.tsum_sigma]
  by_cases hTs : T s
  · simp only [hTs, ↓reduceIte]
    calc
      _ = (n : ℝ)⁻¹ * ∑' τ : {τ : PlaneTree // τ.size = n},
          ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.1.toLocallyFinite}).toReal *
            (Finset.univ.filter
              (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = s)).card := by
        rw [← tsum_mul_left]
        calc
          _ = ∑' τ : PlaneTree, if τ.size = n then (n : ℝ)⁻¹ *
              (((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
                (Finset.univ.filter
                  (fun v : τ.Vertex => trunkSteps τ v.1 = s)).card) else 0 := by
            apply tsum_congr
            intro τ
            by_cases hτ : τ.size = n
            · simp only [markedWeight, hτ, ↓reduceIte, tsum_fintype]
              have he : (∑' _v : {v : τ.Vertex // trunkSteps τ v.1 = s},
                  ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
                    (n : ℝ)⁻¹ * if A τ _v.1 then (1 : ℝ) else 0) =
                  ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
                    (n : ℝ)⁻¹ * (Finset.univ.filter
                      (fun v : τ.Vertex => trunkSteps τ v.1 = s)).card := by
                simp only [tsum_fintype]
                calc
                  _ = ∑ _v : {v : τ.Vertex // trunkSteps τ v.1 = s},
                      ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
                        (n : ℝ)⁻¹ := by
                    apply Finset.sum_congr rfl
                    intro v hv
                    have htr : trunkSteps τ v.1.1 = s := v.2
                    have hAv : A τ v.1 := (hA τ v.1).2 (by rwa [htr])
                    simp [hAv]
                  _ = _ := by
                    have hc : Fintype.card {v : τ.Vertex // trunkSteps τ v.1 = s} =
                        (Finset.univ.filter (fun v : τ.Vertex => trunkSteps τ v.1 = s)).card :=
                      Fintype.card_subtype _
                    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]
                    ring
              simp only [tsum_fintype] at he
              rw [he]
              ring
            · simp [markedWeight, hτ]
          _ = _ := by
            symm
            convert (@tsum_subtype ℝ PlaneTree _ _ {τ : PlaneTree | τ.size = n}
              (fun τ => (n : ℝ)⁻¹ *
                (((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
                  (Finset.univ.filter
                    (fun v : τ.Vertex => trunkSteps τ v.1 = s)).card))) using 1 <;>
              apply tsum_congr <;> intro τ <;> simp only [Set.indicator, Set.mem_ofPred_eq]
      _ = _ := by
        have ht := trunk_atom_toReal hμ hn (List.equivSigmaTuple s).2
        have hl : List.ofFn (List.equivSigmaTuple s).2 = s :=
          List.equivSigmaTuple.symm_apply_apply s
        rw [hl] at ht
        unfold trunkAtomReal
        change _ = (criticalTrunkStarLaw μ hμ (List.equivSigmaTuple s).1).real
          {(List.equivSigmaTuple s).2} * trunkDensityReal μ n s
        exact ht
  · simp only [hTs, ↓reduceIte]
    calc
      _ = ∑' _τ : PlaneTree, (0 : ℝ) := by
        apply tsum_congr
        intro τ
        by_cases hτ : τ.size = n
        · simp only [markedWeight, hτ, ↓reduceIte, tsum_fintype]
          apply Finset.sum_eq_zero
          intro v hv
          have hnA : ¬A τ v.1 := by
            intro ha
            apply hTs
            rw [← v.2]
            exact (hA τ v.1).1 ha
          simp [hnA]
        · simp [markedWeight, hτ]
      _ = 0 := tsum_zero


private theorem measureReal_set_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Countable Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (S : Set Ω) : ν.real S = ∑' x, S.indicator (fun x => ν.real {x}) x := by
  calc
    _ = ∑' x : S, ν.real {x.1} • (1 : ℝ) := by
      rw [← setIntegral_countable (fun _ : Ω => (1 : ℝ)) S.to_countable
        (integrable_const (1 : ℝ)).integrableOn]
      simp
    _ = ∑' x : S, ν.real {x.1} := by simp
    _ = _ := @tsum_subtype ℝ Ω _ _ S (fun x => ν.real {x})

private theorem summable_measureReal_atoms {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Countable Ω] (ν : Measure Ω) [IsFiniteMeasure ν] :
    Summable (fun x : Ω => ν.real {x}) := by
  have hi : Integrable (fun _ : Ω => (1 : ℝ)) ν := integrable_const _
  rw [← Measure.sum_smul_dirac ν] at hi
  have hs := hi.summable_of_dirac
  simpa only [measureReal_def, norm_one, mul_one] using hs

private noncomputable def heightWeight (μ : PMF ℕ) (hμ : IsCritical μ)
    (D H : ℝ) (s : List SpineStep) : ℝ :=
  if (s.length : ℝ) ≤ H then
    D * trunkAtomReal μ hμ s else 0

private theorem summable_heightWeight {μ : PMF ℕ} (hμ : IsCritical μ)
    {D H : ℝ} (hD : 0 ≤ D) : Summable (heightWeight μ hμ D H) := by
  rw [← List.equivSigmaTuple.symm.summable_iff]
  change Summable (fun q : Σ h : ℕ, (Fin h → SpineStep) =>
    heightWeight μ hμ D H (List.ofFn q.2))
  rw [summable_sigma_of_nonneg (fun q => by
    dsimp [heightWeight]
    split_ifs
    · exact mul_nonneg hD (trunkAtomReal_nonneg μ hμ _)
    · exact le_rfl)]
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hh : (h : ℝ) ≤ H
    · have hs := (summable_measureReal_atoms (criticalTrunkStarLaw μ hμ h)).mul_left D
      convert hs using 1
      ext x
      simp [heightWeight, hh, trunkAtomReal_ofFn]
    · simp [heightWeight, hh]
  let V : ℕ → ℝ := fun h => if (h : ℝ) ≤ H then D else 0
  have hV : Summable V := by
    apply summable_of_ne_finset_zero (s := Finset.range (⌊H⌋₊ + 1))
    intro h hh
    rw [Finset.mem_range] at hh
    have hH : H < h := by
      have hf := Nat.lt_floor_add_one H
      have hh' : ⌊H⌋₊ + 1 ≤ h := by omega
      have hhR : (⌊H⌋₊ + 1 : ℝ) ≤ h := by exact_mod_cast hh'
      linarith
    simp [V, (not_le_of_gt hH)]
  apply hV.congr
  intro h
  symm
  by_cases hh : (h : ℝ) ≤ H
  · calc
      (∑' x : Fin h → SpineStep, heightWeight μ hμ D H (List.ofFn x)) =
          ∑' _x : Fin h → SpineStep,
            D * (criticalTrunkStarLaw μ hμ h).real {_x} := by
        apply tsum_congr
        intro x
        simp [heightWeight, hh, trunkAtomReal_ofFn]
      _ = D * (criticalTrunkStarLaw μ hμ h).real Set.univ := by
        rw [measureReal_set_eq_tsum]
        simp only [Set.indicator_of_mem, Set.mem_univ]
        rw [← tsum_mul_left]
      _ = V h := by simp [V, hh, measureReal_def]
  · simp [heightWeight, hh, V]

private noncomputable def smallMajor (μ : PMF ℕ) (hμ : IsCritical μ)
    (D : ℝ) (bad small : List SpineStep → Prop) (s : List SpineStep) : ℝ :=
  if bad s ∧ small s then D * trunkAtomReal μ hμ s else 0

private theorem smallMajor_le_heightWeight {μ : PMF ℕ} (hμ : IsCritical μ)
    {D H J : ℝ} (hD : 0 ≤ D) (bad : List SpineStep → Prop) (s : List SpineStep) :
    smallMajor μ hμ D bad (fun s => (s.length : ℝ) ≤ H ∧ (trunkLeaves s : ℝ) ≤ J) s ≤
      heightWeight μ hμ D H s := by
  by_cases hb : bad s
  · by_cases hs : (s.length : ℝ) ≤ H
    · by_cases hj : (trunkLeaves s : ℝ) ≤ J
      · simp [smallMajor, heightWeight, hb, hs, hj]
      · simp [smallMajor, heightWeight, hb, hs, hj]
        exact mul_nonneg hD (trunkAtomReal_nonneg μ hμ s)
    · simp [smallMajor, heightWeight, hb, hs]
  · simp [smallMajor, heightWeight, hb]
    split_ifs
    · exact mul_nonneg hD (trunkAtomReal_nonneg μ hμ s)
    · exact le_rfl

private theorem summable_smallMajor {μ : PMF ℕ} (hμ : IsCritical μ)
    {D H J : ℝ} (hD : 0 ≤ D) (bad : List SpineStep → Prop) :
    Summable (smallMajor μ hμ D bad
      (fun s => (s.length : ℝ) ≤ H ∧ (trunkLeaves s : ℝ) ≤ J)) := by
  have hW := summable_heightWeight hμ hD (H := H)
  exact hW.of_nonneg_of_le (fun s => by
    dsimp [smallMajor]
    split_ifs
    · exact mul_nonneg hD (trunkAtomReal_nonneg μ hμ s)
    · exact le_rfl)
    (smallMajor_le_heightWeight hμ hD bad)

/-- Estimate the small-trunk fibers by the supremum of the independent bad events. -/
private theorem vertexProbV_small_le {μ : PMF ℕ} (hμ : IsCritical μ)
    {n : ℕ} (hn : Admissible μ n)
    (htrue : vertexProbV μ n (fun _ _ => True) = 1)
    (bad : List SpineStep → Prop) {H J D : ℝ}
    (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hdens : ∀ s : List SpineStep,
      (s.length : ℝ) ≤ H ∧ (trunkLeaves s : ℝ) ≤ J →
        trunkDensityReal μ n s ≤ D)
    (A : (τ : PlaneTree) → τ.Vertex → Prop)
    (hA : ∀ τ v, A τ v ↔ bad (trunkSteps τ v.1) ∧
      ((trunkSteps τ v.1).length : ℝ) ≤ H ∧
        (trunkLeaves (trunkSteps τ v.1) : ℝ) ≤ J) :
    vertexProbV μ n A ≤ D * (H + 1) *
      (⨆ h : {h : ℕ // (h : ℝ) ≤ H},
        (criticalTrunkStarLaw μ hμ h.1).real {x | bad (List.ofFn x)}) := by
  have hn0 : n ≠ 0 := by
    intro hzero
    subst n
    exact hn (by simp [sizeEvent_zero])
  let small : List SpineStep → Prop := fun s =>
    (s.length : ℝ) ≤ H ∧ (trunkLeaves s : ℝ) ≤ J
  have hF := summable_markedWeight hn0 htrue A
  rw [vertexProbV_eq_marked hn0 htrue]
  rw [← tsum_fiberwise_real (markedWeight μ n A) hF trunkOf]
  have hfiber (s : List SpineStep) :
      (∑' q : trunkOf ⁻¹' {s}, markedWeight μ n A q) =
        if bad s ∧ small s then
          trunkAtomReal μ hμ s *
            trunkDensityReal μ n s else 0 :=
  by
    have hAT : ∀ τ v, A τ v ↔ bad (trunkSteps τ v.1) ∧ small (trunkSteps τ v.1) := by
      intro τ v
      rw [hA]
    rw [marked_fiber_eq hμ hn htrue A (fun s => bad s ∧ small s) hAT s]
    split_ifs <;> rfl
  simp_rw [hfiber]
  have hG := summable_smallMajor hμ hD bad (H := H) (J := J)
  have hpoint (s : List SpineStep) :
      (if bad s ∧ small s then
        trunkAtomReal μ hμ s *
          trunkDensityReal μ n s else 0) ≤ smallMajor μ hμ D bad small s := by
    by_cases hs : bad s ∧ small s
    · simp [smallMajor, hs]
      calc
        _ ≤ trunkAtomReal μ hμ s * D :=
          mul_le_mul_of_nonneg_left (hdens s hs.2) (trunkAtomReal_nonneg μ hμ s)
        _ = _ := mul_comm _ _
    · simp [hs, smallMajor]
  have hFsmall : Summable (fun s : List SpineStep =>
      if bad s ∧ small s then
        trunkAtomReal μ hμ s *
          trunkDensityReal μ n s else 0) := by
    have htot : HasSum (fun s : List SpineStep =>
        ∑' q : trunkOf ⁻¹' {s}, markedWeight μ n A q)
        (∑' q : Σ τ : PlaneTree, τ.Vertex, markedWeight μ n A q) := by
      let e := Equiv.sigmaFiberEquiv trunkOf
      apply (e.hasSum_iff.mpr hF.hasSum).sigma
      exact fun s => (hF.subtype _).hasSum_iff.mpr rfl
    simpa only [hfiber] using htot.summable
  calc
    _ ≤ ∑' s : List SpineStep, smallMajor μ hμ D bad small s :=
      hFsmall.tsum_le_tsum hpoint hG
    _ ≤ D * (H + 1) * (⨆ h : {h : ℕ // (h : ℝ) ≤ H},
        (criticalTrunkStarLaw μ hμ h.1).real {x | bad (List.ofFn x)}) := by
      have hGre0 : Summable (smallMajor μ hμ D bad small ∘
          List.equivSigmaTuple.symm) := List.equivSigmaTuple.symm.summable_iff.mpr hG
      have hGre : Summable (fun q : Σ h : ℕ, (Fin h → SpineStep) =>
          smallMajor μ hμ D bad small (List.ofFn q.2)) := by
        simpa only [Function.comp_def, List.equivSigmaTuple_symm_apply] using hGre0
      rw [← List.equivSigmaTuple.symm.tsum_eq]
      change (∑' q : Σ h : ℕ, (Fin h → SpineStep),
        smallMajor μ hμ D bad small (List.ofFn q.2)) ≤ _
      rw [show (∑' q : Σ h : ℕ, (Fin h → SpineStep),
        smallMajor μ hμ D bad small (List.ofFn q.2)) =
          ∑' h : ℕ, ∑' x : Fin h → SpineStep,
            smallMajor μ hμ D bad small (List.ofFn x) from hGre.tsum_sigma]
      let U : ℝ := ⨆ h : {h : ℕ // (h : ℝ) ≤ H},
        (criticalTrunkStarLaw μ hμ h.1).real {x | bad (List.ofFn x)}
      let V : ℕ → ℝ := fun h => if (h : ℝ) ≤ H then D * U else 0
      have hU0 : 0 ≤ U := Real.iSup_nonneg fun _ => measureReal_nonneg
      have hV : Summable V := by
        apply summable_of_ne_finset_zero (s := Finset.range (⌊H⌋₊ + 1))
        intro h hh
        rw [Finset.mem_range] at hh
        have hlt : H < h := by
          have hfloor := Nat.lt_floor_add_one H
          have hh' : (⌊H⌋₊ + 1 : ℝ) ≤ h := by
            exact_mod_cast (show ⌊H⌋₊ + 1 ≤ h by omega)
          linarith
        simp [V, (not_le_of_gt hlt)]
      have houter (h : ℕ) : (∑' x : Fin h → SpineStep,
          smallMajor μ hμ D bad small (List.ofFn x)) ≤ V h := by
        by_cases hh : (h : ℝ) ≤ H
        · have hbdd : BddAbove (Set.range fun z : {z : ℕ // (z : ℝ) ≤ H} =>
              (criticalTrunkStarLaw μ hμ z.1).real {x | bad (List.ofFn x)}) := by
            refine ⟨1, ?_⟩
            rintro y ⟨z, rfl⟩
            exact measureReal_le_one
          have hbadU : (criticalTrunkStarLaw μ hμ h).real {x | bad (List.ofFn x)} ≤ U :=
            le_ciSup hbdd ⟨h, hh⟩
          calc
            _ ≤ ∑' x : Fin h → SpineStep,
                D * (if bad (List.ofFn x) then
                  (criticalTrunkStarLaw μ hμ h).real {x} else 0) := by
              let T : Set (Fin h → SpineStep) := {x | bad (List.ofFn x)}
              have hm : Summable (fun x : Fin h → SpineStep =>
                  D * (T.indicator (fun x =>
                    (criticalTrunkStarLaw μ hμ h).real {x}) x)) :=
                ((summable_measureReal_atoms (criticalTrunkStarLaw μ hμ h)).indicator
                  T).mul_left D
              have hp (x : Fin h → SpineStep) :
                  smallMajor μ hμ D bad small (List.ofFn x) ≤
                    D * (T.indicator (fun x =>
                      (criticalTrunkStarLaw μ hμ h).real {x}) x) := by
                by_cases hx : bad (List.ofFn x)
                · by_cases hxs : small (List.ofFn x)
                  · simp [smallMajor, hx, hxs, T, trunkAtomReal_ofFn]
                  · simp [smallMajor, hxs, T, hx]
                    positivity
                · simp [smallMajor, hx, T]
              have hmi : Summable (fun x : Fin h → SpineStep =>
                  smallMajor μ hμ D bad small (List.ofFn x)) :=
                Summable.of_nonneg_of_le (fun x => by
                  dsimp [smallMajor]
                  split_ifs
                  · exact mul_nonneg hD (trunkAtomReal_nonneg μ hμ _)
                  · exact le_rfl) hp hm
              exact hmi.tsum_le_tsum hp hm
            _ = D * (criticalTrunkStarLaw μ hμ h).real {x | bad (List.ofFn x)} := by
              rw [measureReal_set_eq_tsum]
              simp only [Set.indicator_apply, Set.mem_ofPred_eq]
              rw [← tsum_mul_left]
            _ ≤ V h := by
              simp only [V, hh, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left hbadU hD
        · simp [smallMajor, small, hh, V]
      have hminor : Summable (fun h : ℕ => ∑' x : Fin h → SpineStep,
          smallMajor μ hμ D bad small (List.ofFn x)) := by
        rw [summable_sigma_of_nonneg (fun q => by
          dsimp [smallMajor]
          split_ifs
          · exact mul_nonneg hD (trunkAtomReal_nonneg μ hμ _)
          · exact le_rfl)] at hGre
        exact hGre.2
      calc
        _ ≤ ∑' h, V h := hminor.tsum_le_tsum houter hV
        _ = (⌊H⌋₊ + 1 : ℝ) * (D * U) := by
          rw [tsum_eq_sum (s := Finset.range (⌊H⌋₊ + 1)) (by
            intro h hh
            rw [Finset.mem_range] at hh
            have hlt : H < h := by
              have hfloor := Nat.lt_floor_add_one H
              have hh' : (⌊H⌋₊ + 1 : ℝ) ≤ h := by
                exact_mod_cast (show ⌊H⌋₊ + 1 ≤ h by omega)
              linarith
            simp [V, (not_le_of_gt hlt)])]
          calc
            _ = ∑ _h ∈ Finset.range (⌊H⌋₊ + 1), D * U := by
              apply Finset.sum_congr rfl
              intro h hh
              rw [Finset.mem_range] at hh
              have hhleN : h ≤ ⌊H⌋₊ := by omega
              have hhle : (h : ℝ) ≤ H := by
                calc
                  (h : ℝ) ≤ (⌊H⌋₊ : ℝ) := by exact_mod_cast hhleN
                  _ ≤ H := Nat.floor_le hH
              simp [V, hhle]
            _ = _ := by simp
        _ ≤ (H + 1) * (D * U) := by
          have hfloor : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH
          have hu : 0 ≤ D * U := mul_nonneg hD hU0
          exact mul_le_mul_of_nonneg_right (by linarith) hu
        _ = _ := by dsimp [U]; ring

private theorem exactPlaneTreeLaw_atom {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n)
    (τ : PlaneTree) : (exactPlaneTreeLaw μ n : Measure PlaneTree) {τ} =
      (bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite} := by
  change Measure.map finiteTreeOrLeaf (DiscreteForest.exactTreeLaw μ n : Measure _) {τ} = _
  rw [Measure.map_apply measurable_finiteTreeOrLeaf (measurableSet_singleton τ),
    DiscreteForest.exactTreeLaw_toMeasure μ n hn]
  apply measure_congr
  filter_upwards [ae_cond_mem (LocallyFinite.measurableSet_sizeEvent n)] with t ht
  obtain ⟨σ, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff t).mpr ht.1
  simp [finiteTreeOrLeaf_toLocallyFinite, PlaneTree.toLocallyFinite_injective.eq_iff]

/-- A dependent vertex event is bounded by any tree event containing all its marked vertices. -/
private theorem vertexProbV_le_law {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n)
    (A : (τ : PlaneTree) → τ.Vertex → Prop) (E : Set PlaneTree)
    (hAE : ∀ τ : PlaneTree, τ.size = n → ∀ v : τ.Vertex, A τ v → τ ∈ E) :
    vertexProbV μ n A ≤ (exactPlaneTreeLaw μ n : Measure PlaneTree).real E := by
  have hn0 : n ≠ 0 := by
    intro hzero
    subst n
    exact hn (by simp [sizeEvent_zero])
  let F : PlaneTree → ℝ := fun τ => if τ.size = n then
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
      ((n : ℝ)⁻¹ * ∑ v : τ.Vertex, if A τ v then (1 : ℝ) else 0) else 0
  let G : PlaneTree → ℝ := E.indicator (fun τ =>
    (exactPlaneTreeLaw μ n : Measure PlaneTree).real {τ})
  have hG : Summable G := (summable_measureReal_atoms
    (exactPlaneTreeLaw μ n : Measure PlaneTree)).indicator E
  have hpoint (τ : PlaneTree) : F τ ≤ G τ := by
    by_cases hsize : τ.size = n
    · by_cases hE : τ ∈ E
      · have haverage : (n : ℝ)⁻¹ *
          (∑ v : τ.Vertex, if A τ v then (1 : ℝ) else 0) ≤ 1 := by
          have hs : (∑ v : τ.Vertex, if A τ v then (1 : ℝ) else 0) ≤
              ∑ _v : τ.Vertex, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro v hv
            by_cases hAv : A τ v <;> simp [hAv]
          calc
            _ ≤ (n : ℝ)⁻¹ * ∑ _v : τ.Vertex, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left hs (by positivity)
            _ = 1 := by
              have hτ0 : τ.size ≠ 0 := by omega
              simp [← hsize, hτ0]
        simp only [F, G, hsize, hE, Set.indicator_of_mem, ↓reduceIte]
        rw [measureReal_def, exactPlaneTreeLaw_atom hn]
        calc
          _ ≤ ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal * 1 :=
            mul_le_mul_of_nonneg_left haverage ENNReal.toReal_nonneg
          _ = _ := mul_one _
      · have hz : (∑ v : τ.Vertex, if A τ v then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          have hnA : ¬A τ v := fun hAv => hE (hAE τ hsize v hAv)
          simp [hnA]
        simp only [F, G, hsize, ↓reduceIte]
        rw [hz]
        simp only [mul_zero]
        exact Set.indicator_nonneg (fun _ _ => measureReal_nonneg) _
    · simp only [F, G, hsize, ↓reduceIte]
      exact Set.indicator_nonneg (fun _ _ => measureReal_nonneg) _
  have hF : Summable F := Summable.of_nonneg_of_le (fun τ => by dsimp [F]; positivity)
    hpoint hG
  calc
    vertexProbV μ n A = ∑' τ : PlaneTree, F τ := by
      unfold vertexProbV F
      calc
        _ = ∑' τ : PlaneTree, Set.indicator {τ : PlaneTree | τ.size = n} (fun τ =>
            ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
              ((n : ℝ)⁻¹ * ∑ v : τ.Vertex, if A τ v then (1 : ℝ) else 0)) τ :=
          @tsum_subtype ℝ PlaneTree _ _ {τ : PlaneTree | τ.size = n} (fun τ =>
            ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal *
              ((n : ℝ)⁻¹ * ∑ v : τ.Vertex, if A τ v then (1 : ℝ) else 0))
        _ = _ := by apply tsum_congr; intro τ; simp [Set.indicator]
    _ ≤ ∑' τ : PlaneTree, G τ := hF.tsum_le_tsum hpoint hG
    _ = _ := (measureReal_set_eq_tsum (exactPlaneTreeLaw μ n : Measure PlaneTree) E).symm

private theorem vertexProbV_union_le {μ : PMF ℕ} {n : ℕ} (hn : n ≠ 0)
    (htrue : vertexProbV μ n (fun _ _ => True) = 1)
    (A B C : (τ : PlaneTree) → τ.Vertex → Prop)
    (h : ∀ τ v, A τ v → B τ v ∨ C τ v) :
    vertexProbV μ n A ≤ vertexProbV μ n B + vertexProbV μ n C := by
  have hA := summable_markedWeight hn htrue A
  have hB := summable_markedWeight hn htrue B
  have hC := summable_markedWeight hn htrue C
  have hnonneg (q : Σ τ : PlaneTree, τ.Vertex) :
      0 ≤ if q.1.size = n then
        ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {q.1.toLocallyFinite}).toReal *
          (n : ℝ)⁻¹ else 0 := by
    by_cases hq : q.1.size = n
    · simp only [hq, ↓reduceIte]
      positivity
    · simp only [hq, ↓reduceIte, le_refl]
  rw [vertexProbV_eq_marked hn htrue, vertexProbV_eq_marked hn htrue,
    vertexProbV_eq_marked hn htrue]
  rw [← hB.tsum_add hC]
  apply hA.tsum_le_tsum _ (hB.add hC)
  intro q
  by_cases hAq : A q.1 q.2
  · have hBC := h q.1 q.2 hAq
    by_cases hBq : B q.1 q.2 <;> by_cases hCq : C q.1 q.2 <;>
      simp_all [markedWeight]
  · by_cases hBq : B q.1 q.2 <;> by_cases hCq : C q.1 q.2 <;>
      simp_all [markedWeight]

/-- The residual event on a list of spine contributions. -/
private def trunkBad (f : SpineStep → ℝ) (a : ℝ) (s : List SpineStep) : Prop :=
  a < |∑ i : Fin s.length, f (List.equivSigmaTuple s |>.2 i)|

private theorem trunkBad_ofFn (f : SpineStep → ℝ) (a : ℝ) {h : ℕ}
    (x : Fin h → SpineStep) :
    trunkBad f a (List.ofFn x) = (a < |∑ i : Fin h, f (x i)|) := by
  simp only [trunkBad, List.equivSigmaTuple]
  congr 1
  congr 1
  apply Finset.sum_bij
    (fun i _ => (⟨i.1, by simpa only [List.length_ofFn] using i.2⟩ : Fin h))
  · intro i hi
    simp
  · intro i hi j hj heq
    have hval : i.1 = j.1 := congrArg (fun z : Fin h => z.1) heq
    exact Fin.ext hval
  · intro j hj
    exact ⟨⟨j.1, by simpa only [List.length_ofFn] using j.2⟩, Finset.mem_univ _, rfl⟩
  · intro i hi
    congr 1
    simp

/-- The Gaussian identification on the vertex-carrier probability. -/
private theorem vertexProbV_trunkBad_tendsto {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {f : SpineStep → ℝ}
    (right left : List SpineStep → ℕ)
    (hbranch : ∀ τ v, τ.lukasiewicz (τ.dfsEquiv.symm v).1 = (right (trunkSteps τ v.1) : ℤ))
    (hdecomp : ∀ s : List SpineStep, trunkLeaves s - 1 = right s + left s)
    (hmirror : ∀ n (S : Set ℤ), vertexProbV μ n
      (fun τ v => (left (trunkSteps τ v.1) : ℤ) ∈ S) =
      vertexProbV μ n (fun τ v => τ.lukasiewicz (τ.dfsEquiv.symm v).1 ∈ S))
    (htrue : ∀ k, vertexProbV μ (q k) (fun _ _ => True) = 1)
    (hwlln : ∀ {K ε : ℝ}, 0 < K → 0 < ε → Tendsto (fun n : ℕ =>
      ⨆ h : {h : ℕ // (h : ℝ) ≤ K * (n : ℝ) / B n},
        (criticalTrunkStarLaw μ hSD.critical h.1).real
          {x | trunkBad f (ε * B n) (List.ofFn x)}) atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C)
    (hdensity : ∀ n : ℕ, Admissible μ n → ∀ s : List SpineStep,
      2 * s.length ≤ n → trunkDensityReal μ n s ≤ C * (trunkLeaves s : ℝ) / n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => vertexProbV μ (q k) (fun τ v =>
      trunkBad f (ε * B (q k)) (trunkSteps τ v.1))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, hK, dH, hdH, hheight⟩ := eventually_height_bounds hSD hqtop hq one_pos
    (show 0 < η / 8 by positivity)
  obtain ⟨M, hM, dW, hdW, hwalk⟩ := eventually_walk_bounds hSD hqtop hq one_pos
    (show 0 < η / 8 by positivity)
  have hnat : Tendsto (fun k => (q k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hqtop
  have hBtop : Tendsto (fun k => B (q k)) atTop atTop :=
    (Survival.tendsto_B_atTop hSD).comp hqtop
  have hinvB : Tendsto (fun k => 1 / B (q k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hBtop
  have hBn : Tendsto (fun k => B (q k) / q k) atTop (𝓝 0) :=
    (Survival.tendsto_B_div_n hSD).comp hqtop
  have hinvn : Tendsto (fun k => 1 / (q k : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hnat
  have hcoef : Tendsto (fun k => C * (2 * M * K + K / B (q k) +
      2 * M * (B (q k) / q k) + 1 / (q k : ℝ))) atTop (𝓝 (C * (2 * M * K))) := by
    have hKinv : Tendsto (fun k => K / B (q k)) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_zero] using hc.mul hinvB
    have hadd : Tendsto (fun k => 2 * M * K + K / B (q k)) atTop
        (𝓝 (2 * M * K)) := by
      have hc : Tendsto (fun _ : ℕ => 2 * M * K) atTop (𝓝 (2 * M * K)) :=
        tendsto_const_nhds
      simpa only [add_zero] using hc.add hKinv
    have hmul : Tendsto (fun k => 2 * M * (B (q k) / q k) + 1 / (q k : ℝ)) atTop
        (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => 2 * M) atTop (𝓝 (2 * M)) := tendsto_const_nhds
      simpa only [mul_zero, add_zero] using (hc.mul hBn).add hinvn
    have hh := (hadd.add hmul).const_mul C
    convert hh using 1 <;> ring
  have hprod : Tendsto (fun k => C * (2 * M * K + K / B (q k) +
      2 * M * (B (q k) / q k) + 1 / (q k : ℝ)) *
      (⨆ h : {h : ℕ // (h : ℝ) ≤ K * (q k : ℝ) / B (q k)},
        (criticalTrunkStarLaw μ hSD.critical h.1).real
          {x | trunkBad f (ε * B (q k)) (List.ofFn x)})) atTop (𝓝 0) := by
    have hu := (hwlln hK hε).comp hqtop
    convert hcoef.mul hu using 1 <;> simp
  filter_upwards [Filter.Eventually.of_forall hheight, hwalk,
    hprod.eventually (gt_mem_nhds (half_pos hη)),
    (show ∀ᶠ k in atTop, 2 * K ≤ B (q k) from
      hBtop.eventually_ge_atTop (2 * K)), hqtop.eventually_ge_atTop 1]
    with k hheightk hwalkk hprodk hBK hqk1
  have hn : Admissible μ (q k) := hq k
  have hn0 : q k ≠ 0 := by
    intro hz
    exact hn (by simp [hz, sizeEvent_zero])
  have hnpos : (0 : ℝ) < q k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)
  have hBn0 : 0 < B (q k) := hSD.pos (q k) hqk1
  have hheightV : vertexProbV μ (q k) (fun τ v =>
      K * (q k : ℝ) / B (q k) < (τ.height (τ.dfsEquiv.symm v) : ℝ)) < η / 8 := by
    apply (vertexProbV_le_law hn _ _ ?_).trans_lt hheightk
    intro τ hτ v hv hgood
    let i : Fin τ.size := τ.dfsEquiv.symm v
    have hb := hgood.1 (heightNodeTime τ i i.isLt.le)
    rw [← hτ] at hb
    rw [treeHeightPath_heightNodeTime] at hb
    have hbpos : 0 < B τ.size := by rw [hτ]; exact hBn0
    have hsizepos : (0 : ℝ) < τ.size := by exact_mod_cast τ.size_pos
    have hb' : (B τ.size / τ.size) * (τ.height i : ℝ) ≤ K := by
      have hnonneg : 0 ≤ (B τ.size / τ.size) * (τ.heightSeq i.1 : ℝ) := by
        positivity
      rw [abs_of_nonneg hnonneg, heightSeq_of_lt τ i.isLt] at hb
      simpa using hb
    rw [hτ] at hb'
    have hle : (τ.height i : ℝ) ≤ K * (q k : ℝ) / B (q k) := by
      rw [show K * (q k : ℝ) / B (q k) = K / (B (q k) / q k) by
        field_simp [hnpos.ne', hBn0.ne']]
      apply (le_div_iff₀ (div_pos hBn0 hnpos)).2
      nlinarith [hb']
    exact (not_lt_of_ge hle) hv
  have hwalkV : vertexProbV μ (q k) (fun τ v =>
      M * B (q k) < τ.lukasiewicz (τ.dfsEquiv.symm v).1) < η / 8 := by
    apply (vertexProbV_le_law hn _ _ ?_).trans_lt hwalkk
    intro τ hτ v hv hgood
    let i : Fin τ.size := τ.dfsEquiv.symm v
    have hb := hgood.1 (heightNodeTime τ i i.isLt.le)
    rw [stepPath_heightNodeTime] at hb
    have hb' : |(τ.lukasiewicz i : ℝ) / B (q k)| ≤ M := hb
    have hle : (τ.lukasiewicz i : ℝ) ≤ M * B (q k) :=
      (div_le_iff₀ hBn0).mp ((le_abs_self _).trans hb')
    exact (not_lt_of_ge hle) hv
  have hleftV : vertexProbV μ (q k) (fun τ v =>
      M * B (q k) < (left (trunkSteps τ v.1) : ℝ)) < η / 8 := by
    have hm := hmirror (q k) {z : ℤ | M * B (q k) < (z : ℝ)}
    rw [show vertexProbV μ (q k) (fun τ v =>
        M * B (q k) < (left (trunkSteps τ v.1) : ℝ)) =
      vertexProbV μ (q k) (fun τ v =>
        M * B (q k) < τ.lukasiewicz (τ.dfsEquiv.symm v).1) by
      simpa only [Set.mem_ofPred_eq, Int.cast_natCast] using hm]
    exact hwalkV
  have hsmall : vertexProbV μ (q k) (fun τ v => trunkBad f (ε * B (q k))
      (trunkSteps τ v.1) ∧
      ((trunkSteps τ v.1).length : ℝ) ≤ K * (q k : ℝ) / B (q k) ∧
      (trunkLeaves (trunkSteps τ v.1) : ℝ) ≤ 2 * M * B (q k) + 1) <
      η / 2 := by
    have hdens : ∀ s : List SpineStep,
        (s.length : ℝ) ≤ K * (q k : ℝ) / B (q k) ∧
          (trunkLeaves s : ℝ) ≤ 2 * M * B (q k) + 1 →
          trunkDensityReal μ (q k) s ≤
            C * (2 * M * B (q k) + 1) / q k := by
      intro s hs
      have hlength : 2 * s.length ≤ q k := by
        have hl : 2 * (s.length : ℝ) ≤ q k := by
          calc
            _ ≤ 2 * (K * (q k : ℝ) / B (q k)) := by linarith [hs.1]
            _ ≤ _ := by
              rw [show 2 * (K * (q k : ℝ) / B (q k)) =
                (2 * K * q k) / B (q k) by ring]
              apply (div_le_iff₀ hBn0).2
              nlinarith [mul_le_mul_of_nonneg_right hBK hnpos.le]
        exact_mod_cast hl
      exact (hdensity (q k) hn s hlength).trans (by
        have hle : C * (trunkLeaves s : ℝ) / q k ≤
            C * (2 * M * B (q k) + 1) / q k := by
          gcongr
          exact hs.2
        exact hle)
    have hb := vertexProbV_small_le hSD.critical hn (htrue k)
      (trunkBad f (ε * B (q k)))
      (D := C * (2 * M * B (q k) + 1) / q k)
      (H := K * (q k : ℝ) / B (q k)) (J := 2 * M * B (q k) + 1)
      (by positivity) (by positivity) hdens _ (by intro τ v; rfl)
    apply hb.trans_lt
    convert hprodk using 1
    field_simp
    ring
  have hfull : vertexProbV μ (q k) (fun τ v =>
      trunkBad f (ε * B (q k)) (trunkSteps τ v.1)) ≤
      vertexProbV μ (q k) (fun τ v => trunkBad f (ε * B (q k)) (trunkSteps τ v.1) ∧
        ((trunkSteps τ v.1).length : ℝ) ≤ K * (q k : ℝ) / B (q k) ∧
        (trunkLeaves (trunkSteps τ v.1) : ℝ) ≤ 2 * M * B (q k) + 1) +
      vertexProbV μ (q k) (fun τ v => K * (q k : ℝ) / B (q k) <
        (τ.height (τ.dfsEquiv.symm v) : ℝ)) +
      (vertexProbV μ (q k) (fun τ v => M * B (q k) <
        τ.lukasiewicz (τ.dfsEquiv.symm v).1) +
      vertexProbV μ (q k) (fun τ v => M * B (q k) <
        (left (trunkSteps τ v.1) : ℝ))) := by
    calc
      _ ≤ vertexProbV μ (q k) (fun τ v => trunkBad f (ε * B (q k))
          (trunkSteps τ v.1) ∧
          ((trunkSteps τ v.1).length : ℝ) ≤ K * (q k : ℝ) / B (q k) ∧
          (trunkLeaves (trunkSteps τ v.1) : ℝ) ≤ 2 * M * B (q k) + 1) +
        vertexProbV μ (q k) (fun τ v =>
          (K * (q k : ℝ) / B (q k) < (τ.height (τ.dfsEquiv.symm v) : ℝ)) ∨
          (M * B (q k) < τ.lukasiewicz (τ.dfsEquiv.symm v).1) ∨
          (M * B (q k) < (left (trunkSteps τ v.1) : ℝ))) := by
        apply vertexProbV_union_le hn0 (htrue k)
        intro τ v hbad
        by_cases hs : trunkBad f (ε * B (q k)) (trunkSteps τ v.1) ∧
          ((trunkSteps τ v.1).length : ℝ) ≤ K * (q k : ℝ) / B (q k) ∧
          (trunkLeaves (trunkSteps τ v.1) : ℝ) ≤ 2 * M * B (q k) + 1
        · exact Or.inl hs
        · right
          by_cases hh : K * (q k : ℝ) / B (q k) < ((trunkSteps τ v.1).length : ℝ)
          · apply Or.inl
            rw [height_eq_length_trunkSteps τ (τ.dfsEquiv.symm v)]
            simpa only [Equiv.apply_symm_apply] using hh
          · by_cases hw : M * B (q k) < τ.lukasiewicz (τ.dfsEquiv.symm v).1
            · exact Or.inr (Or.inl hw)
            · apply Or.inr (Or.inr ?_)
              have hbig : 2 * M * B (q k) + 1 < (trunkLeaves (trunkSteps τ v.1) : ℝ) := by
                have hle : ((trunkSteps τ v.1).length : ℝ) ≤ K * (q k : ℝ) / B (q k) :=
                  le_of_not_gt hh
                by_contra hnot
                exact hs ⟨hbad, hle, le_of_not_gt hnot⟩
              have hdl := hdecomp (trunkSteps τ v.1)
              have hone : 1 ≤ trunkLeaves (trunkSteps τ v.1) := one_le_trunkLeaves _
              have hdreal := congrArg (fun n : ℕ => (n : ℝ)) hdl
              rw [Nat.cast_sub hone] at hdreal
              push_cast at hdreal
              rw [hbranch τ v] at hw
              by_contra hl
              have hL : (left (trunkSteps τ v.1) : ℝ) ≤ M * B (q k) := le_of_not_gt hl
              have hR : (right (trunkSteps τ v.1) : ℝ) ≤ M * B (q k) := le_of_not_gt hw
              linarith
      _ ≤ vertexProbV μ (q k) (fun τ v => trunkBad f (ε * B (q k))
          (trunkSteps τ v.1) ∧
          ((trunkSteps τ v.1).length : ℝ) ≤ K * (q k : ℝ) / B (q k) ∧
          (trunkLeaves (trunkSteps τ v.1) : ℝ) ≤ 2 * M * B (q k) + 1) +
        (vertexProbV μ (q k) (fun τ v => K * (q k : ℝ) / B (q k) <
          (τ.height (τ.dfsEquiv.symm v) : ℝ)) +
        (vertexProbV μ (q k) (fun τ v => M * B (q k) <
          τ.lukasiewicz (τ.dfsEquiv.symm v).1) +
        vertexProbV μ (q k) (fun τ v => M * B (q k) <
          (left (trunkSteps τ v.1) : ℝ)))) := by
        gcongr
        calc
          _ ≤ vertexProbV μ (q k) (fun τ v => K * (q k : ℝ) / B (q k) <
              (τ.height (τ.dfsEquiv.symm v) : ℝ)) +
            vertexProbV μ (q k) (fun τ v =>
              (M * B (q k) < τ.lukasiewicz (τ.dfsEquiv.symm v).1) ∨
              (M * B (q k) < (left (trunkSteps τ v.1) : ℝ))) := by
            apply vertexProbV_union_le hn0 (htrue k)
            intro τ v h
            exact h
          _ ≤ _ := add_le_add_right (by
            apply vertexProbV_union_le hn0 (htrue k)
              (fun τ v => (M * B (q k) < τ.lukasiewicz (τ.dfsEquiv.symm v).1) ∨
                (M * B (q k) < (left (trunkSteps τ v.1) : ℝ)))
              (fun τ v => M * B (q k) < τ.lukasiewicz (τ.dfsEquiv.symm v).1)
              (fun τ v => M * B (q k) < (left (trunkSteps τ v.1) : ℝ))
            intro τ v h
            exact h) _
      _ = _ := by ring

  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    unfold vertexProbV
    positivity)]
  have htotal : vertexProbV μ (q k) (fun τ v =>
      trunkBad f (ε * B (q k)) (trunkSteps τ v.1)) < η := by
    have hleft' := hleftV
    have hw' := hwalkV
    have hh' := hheightV
    have hs' := hsmall
    linarith
  exact htotal

end BGW.Looptrees.GaussianIdentification
