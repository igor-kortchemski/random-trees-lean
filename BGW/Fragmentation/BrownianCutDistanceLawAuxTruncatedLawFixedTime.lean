/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLawIntegrands
import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedRooted
import BGW.Fragmentation.BrownianCutDistanceLawAuxInput
import BGW.Fragmentation.BrownianCutDistanceLawAuxProbeLawBrownian
import BGW.Fragmentation.BrownianCutDistanceLawAuxProbeLawCayley
import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedJointPrefix
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.Condexp

/-!
# Weighted finite arc survival at fixed horizons
-/

@[expose] public section

namespace BGW.Fragmentation.BrownianCutDistanceLaw

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal unitInterval MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

private abbrev RootedMatrix (m : ℕ) := Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ

private def probePrefix (k p r : ℕ) : Fin (k + 1) → Fin (k + p + r + 1) :=
  Fin.castLE (by omega)

private def probeTests {k r : ℕ} (p : ℕ) (d : Fin r → CutProbeTerm k) (t : Fin r → ℝ) :
    Fin (Fintype.card (Fin r ⊕ {i : Fin r // (d i).pair.isSome})) →
      Fin (k + p + r + 1) × Fin (k + p + r + 1) × ℝ≥0 := by
  classical
  intro l
  exact ((Fintype.equivFin (Fin r ⊕ {i : Fin r // (d i).pair.isSome})).symm l).elim
    (fun i => (probePrefix k p r (d i).mark, (Fin.natAdd (k + p) i).succ, (t i).toNNReal))
    (fun (i : {i : Fin r // (d i).pair.isSome}) =>
      let pair := (d i.val).pair.get i.property
      (probePrefix k p r pair.1, probePrefix k p r pair.2, (t i.val).toNNReal))

private theorem probeTests_iff {k r : ℕ} (p : ℕ) (d : Fin r → CutProbeTerm k) (t : Fin r → ℝ)
    (R : Fin (k + p + r + 1) → Fin (k + p + r + 1) → ℝ≥0 → Prop) :
    (∀ l, R (probeTests p d t l).1 (probeTests p d t l).2.1 (probeTests p d t l).2.2) ↔
      ∀ i, R (probePrefix k p r (d i).mark) (Fin.natAdd (k + p) i).succ (t i).toNNReal ∧
        (d i).pair.elim True
          (fun a => R (probePrefix k p r a.1) (probePrefix k p r a.2) (t i).toNNReal) := by
  classical
  let E := Fintype.equivFin (Fin r ⊕ {i : Fin r // (d i).pair.isSome})
  have hleft (i : Fin r) : probeTests p d t (E (.inl i)) =
      (probePrefix k p r (d i).mark, (Fin.natAdd (k + p) i).succ, (t i).toNNReal) := by
    simp [probeTests, E]
  have hright (i : Fin r) (hi : (d i).pair.isSome) (a : Fin (k + 1) × Fin (k + 1))
      (ha : (d i).pair = some a) : probeTests p d t (E (.inr ⟨i, hi⟩)) =
        (probePrefix k p r a.1, probePrefix k p r a.2, (t i).toNNReal) := by
    simp [probeTests, E, Option.get_of_eq_some hi ha]
  constructor
  · intro h i
    have hprobe := h (E (.inl i))
    rw [hleft] at hprobe
    refine ⟨hprobe, ?_⟩
    cases hp : (d i).pair with
    | none => trivial
    | some a =>
      have hi : (d i).pair.isSome := by simp [hp]
      have hpair := h (E (.inr ⟨i, hi⟩))
      rw [hright i hi a hp] at hpair
      exact hpair
  · intro h l
    obtain ⟨j, rfl⟩ := E.surjective l
    rcases j with i | ⟨i, hi⟩
    · rw [hleft]
      exact (h i).1
    · have hp := (h i).2
      cases ha : (d i).pair with
      | none => simp [ha] at hi
      | some a =>
        rw [hright i hi a ha]
        simpa [ha] using hp

private theorem cayleyProbeTests_iff {n k p r : ℕ} (hn : 0 < n)
    (x : CayleyMarkedInput n (k + p)) (u : Fin r → Fin n)
    (d : Fin r → CutProbeTerm k) (t : Fin r → ℝ) :
    (∀ l, let a := probeTests p d t l
      (cayleyCutGraph x.1 (fun f => x.2.2 (.inl f.val)) a.2.2).Reachable
        (cayleyRootedMarks hn (appendCayleyProbes x u) a.1)
        (cayleyRootedMarks hn (appendCayleyProbes x u) a.2.1)) ↔
      ∀ i, (d i).survives (cayleyCutProbeArc hn x) (t i) (u i) := by
  rw [probeTests_iff p d t (fun a b s =>
    (cayleyCutGraph x.1 (fun f => x.2.2 (.inl f.val)) s).Reachable
      (cayleyRootedMarks hn (appendCayleyProbes x u) a)
      (cayleyRootedMarks hn (appendCayleyProbes x u) b))]
  apply forall_congr' fun i => ?_
  unfold CutProbeTerm.survives
  have hp (a : Fin (k + 1)) :
      cayleyRootedMarks hn (appendCayleyProbes x u) (probePrefix k p r a) =
        cayleyRootedMarks hn x (Fin.castLE (by omega) a) :=
    cayleyRootedMarks_appendCast hn x u (Fin.castLE (by omega) a)
  apply and_congr
  · rw [hp, cayleyRootedMarks_appendProbe]
    rfl
  · cases ha : (d i).pair with
    | none => rfl
    | some a =>
      change (cayleyCutGraph x.1 (fun f => x.2.2 (.inl f.val)) (t i).toNNReal).Reachable
          (cayleyRootedMarks hn (appendCayleyProbes x u) (probePrefix k p r a.1))
          (cayleyRootedMarks hn (appendCayleyProbes x u) (probePrefix k p r a.2)) ↔ _
      rw [hp, hp]
      rfl

private theorem brownianCutLocations_toNNReal (f : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab) (s : ℝ) :
    brownianCutLocations f v points (s.toNNReal : ℝ) = brownianCutLocations f v points s := by
  by_cases hs : 0 ≤ s
  · rw [Real.coe_toNNReal s hs]
  · have hzero : brownianCutLocations f v points 0 = ∅ := geometricRain_zero _ _ _ _
    rw [Real.toNNReal_of_nonpos (le_of_not_ge hs), NNReal.coe_zero, hzero]
    exact (Set.eq_empty_of_subset_empty
      ((geometricRain_mono _ _ _ _ (le_of_not_ge hs)).trans_eq hzero)).symm

private theorem brownianProbeTests_iff {k p r : ℕ} (f : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (u : Fin r → unitInterval) (points : RainSlab → FiniteSlab)
    (d : Fin r → CutProbeTerm k) (t : Fin r → ℝ) :
    (∀ l, let a := probeTests p d t l
      Disjoint (RealTree.segment (codedMarks f (insertJointProbeTimes (k + p) u v) a.1.val)
        (codedMarks f (insertJointProbeTimes (k + p) u v) a.2.1.val))
        (brownianCutLocations f v points a.2.2)) ↔
      ∀ i, (d i).survives (brownianCutProbeArc f v points) (t i) (u i) := by
  rw [probeTests_iff p d t (fun a b s => Disjoint
    (RealTree.segment (codedMarks f (insertJointProbeTimes (k + p) u v) a.val)
      (codedMarks f (insertJointProbeTimes (k + p) u v) b.val))
    (brownianCutLocations f v points s))]
  apply forall_congr' fun i => ?_
  unfold CutProbeTerm.survives
  have hp (a : Fin (k + 1)) :
      codedMarks f (insertJointProbeTimes (k + p) u v) (probePrefix k p r a).val =
        codedMarks f v a.val :=
    codedMarks_insertPrefix (k + p) f v u (Fin.castLE (by omega) a)
  apply and_congr
  · rw [hp, codedMarks_insertProbe, brownianCutLocations_toNNReal]
    exact (brownianCutProbeArc_iff f v points (.inl (d i).mark) (.inr (u i)) (t i)).symm
  · cases ha : (d i).pair with
    | none => rfl
    | some a =>
      change Disjoint
        (RealTree.segment (codedMarks f (insertJointProbeTimes (k + p) u v)
          (probePrefix k p r a.1).val) (codedMarks f (insertJointProbeTimes (k + p) u v)
          (probePrefix k p r a.2).val))
        (brownianCutLocations f v points ((t i).toNNReal : ℝ)) ↔ _
      rw [hp, hp, brownianCutLocations_toNNReal]
      exact (brownianCutProbeArc_iff f v points (.inl a.1) (.inl a.2) (t i)).symm

private theorem bounded_integrable {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {g : A → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ a, ‖g a‖ ≤ C) :
    Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hC)

private theorem measurable_probeIndicator {A : Type*} [MeasurableSpace A] {S : A → Prop}
    (hS : Measurable S) : Measurable (fun x => cutProbeIndicator (S x)) :=
  Measurable.ite hS.setOf measurable_const measurable_const

private theorem norm_probeIndicator_le (s : Prop) : ‖cutProbeIndicator s‖ ≤ 1 := by
  by_cases h : s <;> simp [cutProbeIndicator, h]

private theorem integral_probeIndicator {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {S : A → Prop} (hS : Measurable S) :
    (∫ x, cutProbeIndicator (S x) ∂μ) = μ.real {x | S x} := by
  classical
  exact integral_indicator_one hS.setOf

private def weightedExposure {m r q : ℕ} (f : RootedMatrix m →ᵇ ℝ)
    (tests : Fin q → Fin (m + r + 1) × Fin (m + r + 1) × ℝ≥0) :
    RootedMatrix (m + r) →ᵇ ℝ := by
  let g (D : RootedMatrix (m + r)) :=
    f (restrictRootedInputMatrix (r := r) D) * Real.exp (-cutArcExposure D tests)
  have hg : Continuous g := (f.continuous.comp (continuous_restrictRootedInputMatrix m r)).mul
    (Real.continuous_exp.comp (continuous_jointCutExposure tests).neg)
  have hb (D : RootedMatrix (m + r)) : ‖g D‖ ≤ ‖f‖ := by
    have he : ‖Real.exp (-cutArcExposure D tests)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (jointCutExposure_nonneg D tests)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) he).trans (f.norm_coe_le_norm _)
  exact BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * ‖f‖)
    (BoundedContinuousFunction.dist_le_two_norm' hb)

private theorem weightedExposure_apply {m r q : ℕ} (f : RootedMatrix m →ᵇ ℝ)
    (tests : Fin q → Fin (m + r + 1) × Fin (m + r + 1) × ℝ≥0) (D : RootedMatrix (m + r)) :
    weightedExposure f tests D =
      f (restrictRootedInputMatrix (r := r) D) * Real.exp (-cutArcExposure D tests) :=
  rfl

private theorem cayley_integral_jointSurvival {n m r q : ℕ} (hn : 0 < n)
    (f : RootedMatrix m →ᵇ ℝ) (tests : Fin q → Fin (m + r + 1) × Fin (m + r + 1) × ℝ≥0) :
    let M := cayleyMarkedInputMeasure n (m + r)
    let D := cayleyRootedInputMatrix (m := m + r) hn
    let S (x : CayleyMarkedInput n (m + r)) := ∀ l,
      (cayleyCutGraph x.1 (fun a => x.2.2 (.inl a.val)) (tests l).2.2).Reachable
        (cayleyRootedMarks hn x (tests l).1) (cayleyRootedMarks hn x (tests l).2.1)
    (∫ x, f (restrictRootedInputMatrix (r := r) (D x)) * cutProbeIndicator (S x) ∂M) =
      ∫ x, weightedExposure f tests (D x) ∂M := by
  dsimp only
  let D := cayleyRootedInputMatrix (m := m + r) hn
  let W (x : CayleyMarkedInput n (m + r)) := f (restrictRootedInputMatrix (r := r) (D x))
  let S (x : CayleyMarkedInput n (m + r)) := ∀ l,
    (cayleyCutGraph x.1 (fun a => x.2.2 (.inl a.val)) (tests l).2.2).Reachable
      (cayleyRootedMarks hn x (tests l).1) (cayleyRootedMarks hn x (tests l).2.1)
  let F (x : CayleyMarkedInput n (m + r)) := W x * cutProbeIndicator (S x)
  let G (x : CayleyMarkedInput n (m + r)) := weightedExposure f tests (D x)
  let μ := uniformCayleyLaw n
  let ν := Measure.pi fun _ : Fin (m + r) =>
    Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  let κ := cayleyClockSourceLaw n (1 / Real.sqrt n)
  let _ := isProbabilityMeasure_uniformCayleyLaw hn
  let _ := isProbabilityMeasure_cayleyClockSourceLaw n (by positivity : 0 < 1 / Real.sqrt n)
  let M := cayleyMarkedInputMeasure n (m + r)
  let _ : IsProbabilityMeasure M := isProbabilityMeasure_cayleyMarkedInputMeasure hn _
  have hD : Measurable D := measurable_cayleyRootedInputMatrix hn _
  have hW : Measurable W :=
    (f.continuous.comp (continuous_restrictRootedInputMatrix m r)).measurable.comp hD
  have hS : Measurable S := measurable_cayleyJointSurvival hn tests
  have hF : Measurable F := hW.mul (measurable_probeIndicator hS)
  have hG : Measurable G := (weightedExposure f tests).continuous.measurable.comp hD
  have hFint : Integrable F M := bounded_integrable hF (fun x => by
    rw [show F x = W x * cutProbeIndicator (S x) from rfl, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_probeIndicator_le _)).trans
      (f.norm_coe_le_norm _))
  have hGint : Integrable G M := bounded_integrable hG
    (fun x => (weightedExposure f tests).norm_coe_le_norm (D x))
  have hA := measurePreserving_prodAssoc μ ν κ
  change (∫ x, F x ∂M) = ∫ x, G x ∂M
  change MeasurePreserving (MeasurableEquiv.prodAssoc : _ ≃ᵐ CayleyMarkedInput n (m + r))
    ((μ.prod ν).prod κ) M at hA
  rw [← hA.integral_comp' F, ← hA.integral_comp' G]
  change (∫ z, (F ∘ MeasurableEquiv.prodAssoc) z ∂((μ.prod ν).prod κ)) =
    ∫ z, (G ∘ MeasurableEquiv.prodAssoc) z ∂((μ.prod ν).prod κ)
  rw [integral_prod _ (hA.integrable_comp_of_integrable hFint),
    integral_prod _ (hA.integrable_comp_of_integrable hGint)]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  change (∫ τ, W (z.1, z.2, τ) * cutProbeIndicator (S (z.1, z.2, τ)) ∂κ) =
    ∫ τ, G (z.1, z.2, τ) ∂κ
  have hm : Measurable (fun τ => S (z.1, z.2, τ)) :=
    hS.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change (∫ τ, W (z.1, z.2, fun _ => 0) * cutProbeIndicator (S (z.1, z.2, τ)) ∂κ) =
    ∫ _, G (z.1, z.2, fun _ => 0) ∂κ
  rw [integral_const_mul, integral_probeIndicator κ hm,
    cayleyJointSurvival_clockLaw hn z.1 z.2 tests, integral_const, probReal_univ, one_smul]
  exact (weightedExposure_apply f tests (D (z.1, z.2, fun _ => 0))).symm

private theorem cayley_cutProbeAtTime_eq {n k p r : ℕ} (hn : 0 < n)
    (f : RootedMatrix (k + p) →ᵇ ℝ) (d : Fin r → CutProbeTerm k) (t : Fin r → ℝ) :
    cutProbeAtTime (cayleyMarkedInputMeasure n (k + p))
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) (cayleyCutProbeArc hn)
      (fun x => f (cayleyRootedInputMatrix hn x)) d t =
      ∫ D, weightedExposure f (probeTests p d t) D
        ∂((cayleyMarkedInputLaw hn (k + p + r)).map (cayleyRootedInputMatrix hn)).toMeasure := by
  let tests := probeTests p d t
  let M := cayleyMarkedInputMeasure n (k + p + r)
  let μ := cayleyMarkedInputMeasure n (k + p)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_cayleyMarkedInputMeasure hn _
  let ν := Measure.pi fun _ : Fin r => Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  let D := cayleyRootedInputMatrix (m := k + p + r) hn
  let S (x : CayleyMarkedInput n (k + p + r)) := ∀ l,
    (cayleyCutGraph x.1 (fun a => x.2.2 (.inl a.val)) (tests l).2.2).Reachable
      (cayleyRootedMarks hn x (tests l).1) (cayleyRootedMarks hn x (tests l).2.1)
  let G (x : CayleyMarkedInput n (k + p + r)) :=
    f (restrictRootedInputMatrix (r := r) (D x)) * cutProbeIndicator (S x)
  let _ : IsProbabilityMeasure M := isProbabilityMeasure_cayleyMarkedInputMeasure hn _
  have hD : Measurable D := measurable_cayleyRootedInputMatrix hn _
  have hG : Measurable G :=
    ((f.continuous.comp (continuous_restrictRootedInputMatrix (k + p) r)).measurable.comp hD).mul
      (measurable_probeIndicator (measurable_cayleyJointSurvival hn tests))
  have hGint : Integrable G M := bounded_integrable hG (fun x => by
    rw [show G x = f (restrictRootedInputMatrix (r := r) (D x)) *
      cutProbeIndicator (S x) from rfl, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_probeIndicator_le _)).trans
      (f.norm_coe_le_norm _))
  have happ : MeasurePreserving
      (fun z : CayleyMarkedInput n (k + p) × (Fin r → Fin n) => appendCayleyProbes z.1 z.2)
      (μ.prod ν) M := measurePreserving_appendCayleyProbes hn (k + p) r
  calc
    _ = ∫ u, ∫ x, G (appendCayleyProbes x u) ∂μ ∂ν := by
      unfold cutProbeAtTime
      apply integral_congr_ae (ae_of_all _ fun u => ?_)
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      have he : S (appendCayleyProbes x u) ↔
          ∀ i, (d i).survives (cayleyCutProbeArc hn x) (t i) (u i) :=
        cayleyProbeTests_iff hn x u d t
      simp only [G, D, restrictRootedInputMatrix_cayley, he]
    _ = ∫ z : CayleyMarkedInput n (k + p) × (Fin r → Fin n),
        G (appendCayleyProbes z.1 z.2) ∂(μ.prod ν) :=
      (integral_prod_symm _ (happ.integrable_comp_of_integrable hGint)).symm
    _ = ∫ x, G x ∂M := by
      rw [← happ.map_eq]
      exact (integral_map happ.measurable.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ x, weightedExposure f tests (D x) ∂M :=
      cayley_integral_jointSurvival hn f tests
    _ = _ := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact (integral_map hD.aemeasurable
        (weightedExposure f tests).continuous.measurable.aestronglyMeasurable).symm

section Brownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

private theorem brownian_integral_jointSurvival (hP : IsBrownianCutRainSource P e v points ξ)
    {m r q : ℕ} (u : Fin r → unitInterval) (f : RootedMatrix m →ᵇ ℝ)
    (tests : Fin q → Fin (m + r + 1) × Fin (m + r + 1) × ℝ≥0) :
    let D (ω : Ω) := brownianRootedInputMatrix (m + r) (e ω) (insertJointProbeTimes m u (v ω))
    let S (ω : Ω) := ∀ l, Disjoint
      (RealTree.segment (codedMarks (e ω) (insertJointProbeTimes m u (v ω)) (tests l).1.val)
        (codedMarks (e ω) (insertJointProbeTimes m u (v ω)) (tests l).2.1.val))
      (brownianCutLocations (e ω) (v ω) (points ω) (tests l).2.2)
    (∫ ω, f (brownianRootedInputMatrix m (e ω) (v ω)) * cutProbeIndicator (S ω) ∂(P : Measure Ω)) =
      ∫ ω, weightedExposure f tests (D ω) ∂(P : Measure Ω) := by
  dsimp only
  let aug (ω : Ω) := insertJointProbeTimes m u (v ω)
  let D (ω : Ω) := brownianRootedInputMatrix (m + r) (e ω) (aug ω)
  let w (ω : Ω) := f (brownianRootedInputMatrix m (e ω) (v ω))
  let S (ω : Ω) := ∀ l, Disjoint
    (RealTree.segment (codedMarks (e ω) (aug ω) (tests l).1.val)
      (codedMarks (e ω) (aug ω) (tests l).2.1.val))
    (brownianCutLocations (e ω) (v ω) (points ω) (tests l).2.2)
  let g (ω : Ω) := cutProbeIndicator (S ω)
  let μ := (P : Measure Ω)
  have hm : excursionMarkMeasurableSpace e v ≤ mΩ :=
    (hP.measurable_excursion.prodMk hP.measurable_times).comap_le
  have hw : Measurable[excursionMarkMeasurableSpace e v] w :=
    (f.continuous.measurable.comp (measurable_brownianRootedInputMatrix m)).comp
      (comap_measurable (fun ω : Ω => (e ω, v ω)))
  have hI : Measurable aug := (measurable_insertJointProbeTimes m r).comp
    (measurable_const.prodMk hP.measurable_times)
  have hS : Measurable S := by
    apply Measurable.forall
    intro l
    let a (ω : Ω) := markTime (aug ω) (tests l).1.val
    let b (ω : Ω) := markTime (aug ω) (tests l).2.1.val
    have he (ω : Ω) :
        Disjoint (RealTree.segment (codedMarks (e ω) (aug ω) (tests l).1.val)
          (codedMarks (e ω) (aug ω) (tests l).2.1.val))
          (brownianCutLocations (e ω) (v ω) (points ω) (tests l).2.2) ↔
        arcCount (e ω) (v ω) (points ω) (a ω) (b ω) (tests l).2.2 = 0 := by
      unfold arcCount
      rw [projection_markTime, projection_markTime]
      exact (geomMeasure_arcStrip_eq_zero_iff _ _ _ _ _ _ _).symm
    simp_rw [he]
    exact (measurable_arcCount hP.measurable_excursion hP.measurable_times hP.measurable_points
      ((measurable_markTime _).comp hI) ((measurable_markTime _).comp hI)
      measurable_const).eq_const 0
  have hg : Measurable g := measurable_probeIndicator hS
  have hgi : Integrable g μ := bounded_integrable hg (fun _ => norm_probeIndicator_le _)
  have hwgi : Integrable (w * g) μ := bounded_integrable ((hw.mono hm le_rfl).mul hg) (fun ω => by
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_probeIndicator_le _)).trans
      (f.norm_coe_le_norm _))
  have hcond := condExp_ae_eq_integral_condExpKernel hm hgi
  have hpull := condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hwgi hgi
  have hlaw := ae_insertedJointSurvival_condLaw hP u tests
  change (∫ ω, (w * g) ω ∂μ) = ∫ ω, weightedExposure f tests (D ω) ∂μ
  rw [← integral_condExp (μ := μ) (f := w * g) hm]
  apply integral_congr_ae
  filter_upwards [hpull, hcond, hlaw] with ω hω hc hl
  rw [hω, Pi.mul_apply, hc]
  change w ω * (∫ y, cutProbeIndicator (S y)
    ∂condExpKernel μ (excursionMarkMeasurableSpace e v) ω) = _
  rw [integral_probeIndicator _ hS]
  change (condExpKernel μ (excursionMarkMeasurableSpace e v) ω).real {y | S y} =
    Real.exp (-cutArcExposure (D ω) tests) at hl
  rw [hl, weightedExposure_apply]
  exact congrArg (fun z => f z * Real.exp (-cutArcExposure (D ω) tests))
    (restrictRootedInputMatrix_brownian m (e ω) (v ω) u).symm

private theorem brownian_cutProbeAtTime_eq (hP : IsBrownianCutRainSource P e v points ξ)
    {k p r : ℕ} (f : RootedMatrix (k + p) →ᵇ ℝ) (d : Fin r → CutProbeTerm k) (t : Fin r → ℝ) :
    cutProbeAtTime (P : Measure Ω) volume
      (fun ω => brownianCutProbeArc (e ω) (v ω) (points ω))
      (fun ω => f (brownianRootedInputMatrix (k + p) (e ω) (v ω))) d t =
      ∫ D, weightedExposure f (probeTests p d t) D
        ∂(brownianMarkCoordinatesLaw.map (fun z =>
          brownianRootedInputMatrix (k + p + r) z.1 z.2)).toMeasure := by
  let tests := probeTests p d t
  let μ := (P : Measure Ω)
  let ν := Measure.pi fun _ : Fin r => (volume : Measure unitInterval)
  let D (z : Ω × (Fin r → unitInterval)) :=
    brownianRootedInputMatrix (k + p + r) (e z.1) (insertJointProbeTimes (k + p) z.2 (v z.1))
  let g := weightedExposure f tests
  have hD : Measurable D := (measurable_brownianRootedInputMatrix _).comp
    ((hP.measurable_excursion.comp measurable_fst).prodMk
      ((measurable_insertJointProbeTimes (k + p) r).comp
        (measurable_snd.prodMk (hP.measurable_times.comp measurable_fst))))
  have hg : Integrable (fun z => g (D z)) (μ.prod ν) :=
    bounded_integrable (g.continuous.measurable.comp hD) (fun z => g.norm_coe_le_norm (D z))
  calc
    _ = ∫ u, ∫ ω, g (D (ω, u)) ∂μ ∂ν := by
      unfold cutProbeAtTime
      apply integral_congr_ae (ae_of_all _ fun u => ?_)
      refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
        (brownian_integral_jointSurvival hP u f tests)
      have he := (brownianProbeTests_iff (p := p) (e ω) (v ω) u (points ω) d t).symm
      exact congrArg (fun S => f (brownianRootedInputMatrix (k + p) (e ω) (v ω)) *
        cutProbeIndicator S) (propext he)
    _ = ∫ z, g (D z) ∂(μ.prod ν) := (integral_prod_symm _ hg).symm
    _ = _ := by
      have hmap := map_brownianRootedInputMatrix_insertJointProbeTimes_of_source hP (k + p) r
      change (μ.prod ν).map D = _ at hmap
      rw [ProbabilityMeasure.toMeasure_map]
      exact (integral_map hD.aemeasurable g.continuous.measurable.aestronglyMeasurable).symm.trans
        (congrArg (fun ρ : Measure (RootedMatrix (k + p + r)) => ∫ y, g y ∂ρ) hmap)

/-- Bounded continuous input weights and finite joint survival tests converge at fixed times. -/
theorem tendsto_cutProbeAtTime (hP : IsBrownianCutRainSource P e v points ξ)
    {k p r : ℕ} (f : Matrix (Fin (k + p + 1)) (Fin (k + p + 1)) ℝ →ᵇ ℝ)
    (d : Fin r → CutProbeTerm k) (t : Fin r → ℝ) :
    Tendsto (fun n : ℕ =>
      let hn := Nat.zero_lt_succ n
      cutProbeAtTime (cayleyMarkedInputMeasure (n + 1) (k + p))
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))) (cayleyCutProbeArc hn)
        (fun x => f (cayleyRootedInputMatrix hn x)) d t) atTop
      (𝓝 (cutProbeAtTime (P : Measure Ω) volume
        (fun ω => brownianCutProbeArc (e ω) (v ω) (points ω))
        (fun ω => f (brownianRootedInputMatrix (k + p) (e ω) (v ω))) d t)) := by
  rw [brownian_cutProbeAtTime_eq hP f d t]
  simp_rw [cayley_cutProbeAtTime_eq (p := p) _ f d t]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_cayleyRootedInputMatrix_law (k + p + r)) (weightedExposure f (probeTests p d t))

end Brownian

end

end BGW.Fragmentation.BrownianCutDistanceLaw
