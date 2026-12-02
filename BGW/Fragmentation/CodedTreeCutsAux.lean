/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.SkeletonPoissonCuts
import all BGW.ContinuumTrees.LengthMeasure
import all Mathlib.Probability.Independence.InfinitePi
import all Mathlib.MeasureTheory.Measure.Portmanteau

/-!
Private implementation helpers for random tree cuts.
-/

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Fragmentation.CodedTreeCuts

open BGW.ContinuumTrees.RealTree BGW.Fragmentation.FiniteCuts BGW.Probability
open BGW.MetricMeasure

/-- One-step finite-span recursion, using the public `ReducedTree` API. -/
theorem sampledSpan_succ {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (n : ℕ) :
    span (fun i : Fin (n + 2) => x i) = span (fun i : Fin (n + 1) => x i) ∪
      segment (spanProjection h4 hseg (fun i : Fin (n + 1) => x i) (x (n + 1)))
        (x (n + 1)) := by
  let v : Fin (n + 2) → X := fun i => x i
  let z := v (Fin.last (n + 1))
  let S := span (Fin.init v)
  let p := spanProjection h4 hseg (Fin.init v) z
  have hpref : prefixSample v (Fin.last n) = Fin.init v := by
    ext i
    rfl
  have hp : p ∈ S := spanProjection_mem h4 hseg (Fin.init v) z
  have hSv : S ⊆ span v := by
    intro q hq
    apply span_prefix_subset_span v (Fin.last n)
    rwa [hpref]
  have hpv : p ∈ span v := hSv hp
  have hzv : z ∈ span v := sample_mem_span v (Fin.last (n + 1))
  have hnew {q : X} (hq : q ∈ S) : segment q z ⊆ S ∪ segment p z := by
    obtain ⟨γ, hγ⟩ := hseg q z
    obtain ⟨γqp, hγqp⟩ := hseg q p
    obtain ⟨γpz, hγpz⟩ := hseg p z
    have hqp : JoinedIn (S ∪ segment p z) q p := joinedIn_of_segment_subset h4
      (fun _ hr => Or.inl (segment_subset_span h4 hseg (Fin.init v) hq hp hr)) hγqp
    have hpz : JoinedIn (S ∪ segment p z) p z :=
      joinedIn_of_segment_subset h4 (fun _ hr => Or.inr hr) hγpz
    intro w hw
    rw [segment_eq_image h4 hγ] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    obtain ⟨u, hu, heq⟩ := mem_image_of_isSegment h4 hγ
      (hqp.trans hpz).somePath.continuous_extend.continuousOn
      (hqp.trans hpz).somePath.extend_zero (hqp.trans hpz).somePath.extend_one ha
    rw [← heq, (hqp.trans hpz).somePath.extend_extends' ⟨u, hu⟩]
    exact (hqp.trans hpz).somePath_mem (⟨u, hu⟩ : Set.Icc (0 : ℝ) 1)
  change span v = S ∪ segment p z
  apply Subset.antisymm
  · intro w hw
    simp only [span, mem_iUnion] at hw
    obtain ⟨i, j, hw⟩ := hw
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · exact Or.inl (segment_subset_span h4 hseg (Fin.init v)
          (sample_mem_span _ _) (sample_mem_span _ _) hw)
      · exact hnew (sample_mem_span _ _) hw
    · obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · rw [segment_comm] at hw
        exact hnew (sample_mem_span _ _) hw
      · have hwz : w = z := by
          change dist z w + dist w z = dist z z at hw
          rw [dist_self] at hw
          have h₁ := dist_nonneg (x := z) (y := w)
          have h₂ := dist_nonneg (x := w) (y := z)
          exact dist_eq_zero.mp (by linarith)
        subst w
        exact Or.inr (right_mem_segment p z)
  · rintro w (hw | hw)
    · exact hSv hw
    · exact segment_subset_span h4 hseg v hpv hzv hw

lemma measurable_restrict_prefix (n : ℕ) :
    Measurable (fun ξ : Measure (ℝ≥0 × (ℕ × ℝ)) => ξ.restrict (stickExhaustionPrefix n)) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [Measure.restrict_apply' (measurableSet_stickExhaustionPrefix n)]
  exact Measure.measurable_coe (hB.inter (measurableSet_stickExhaustionPrefix n))

noncomputable def somePRM (T : ℝ≥0) (ℓ : ℕ → ℝ) : Type :=
  Classical.choose (exists_stickExhaustionPoissonCuts T ℓ)

noncomputable instance somePRM_measurableSpace (T : ℝ≥0) (ℓ : ℕ → ℝ) :
    MeasurableSpace (somePRM T ℓ) :=
  Classical.choose (Classical.choose_spec (exists_stickExhaustionPoissonCuts T ℓ))

noncomputable def somePRMMeasure (T : ℝ≥0) (ℓ : ℕ → ℝ) : Measure (somePRM T ℓ) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (exists_stickExhaustionPoissonCuts T ℓ)))

noncomputable def somePRMValue (T : ℝ≥0) (ℓ : ℕ → ℝ) :
    somePRM T ℓ → Measure (ℝ≥0 × (ℕ × ℝ)) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_stickExhaustionPoissonCuts T ℓ)))))

lemma some_stickExhaustionPRM (T : ℝ≥0) (ℓ : ℕ → ℝ) :
    IsPoissonRandomMeasure (somePRMMeasure T ℓ) (somePRMValue T ℓ)
      (stickExhaustionIntensity T ℓ) := by
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (exists_stickExhaustionPoissonCuts T ℓ))))))).1

lemma measurable_intensity_apply (T : ℝ≥0) (A : Set (ℝ≥0 × (ℕ × ℝ)))
    (hA : MeasurableSet A) : Measurable (fun ℓ => stickExhaustionIntensity T ℓ A) := by
  unfold stickExhaustionIntensity
  simp_rw [Measure.sum_apply _ hA]
  apply Measurable.tsum
  intro k
  let _ : IsFiniteMeasure (lebNN.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, lebNN_Ioc]; simp⟩
  let F : Nat × ℝ → ℝ≥0∞ := fun p =>
    (lebNN.restrict (Ioc 0 T)) ((fun t => (t, p)) ⁻¹' A)
  have hF : Measurable F := measurable_measure_prodMk_right hA
  have heq : (fun ℓ : ℕ → ℝ =>
      (((lebNN.restrict (Ioc 0 T)).prod
        ((Measure.dirac k).prod (volume.restrict (Ioo 0 (ℓ k))))) A)) =
      (fun ℓ : ℕ → ℝ => ∫⁻ u, (Ioo 0 (ℓ k)).indicator (fun u => F (k, u)) u) := by
    funext ℓ
    rw [Measure.prod_apply_symm hA,
      lintegral_prod _ (measurable_measure_prodMk_right hA).aemeasurable, lintegral_dirac,
      ← lintegral_indicator measurableSet_Ioo]
  rw [heq]
  have hS : MeasurableSet {p : ℝ × (ℕ → ℝ) | 0 < p.1 ∧ p.1 < p.2 k} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst ((measurable_pi_apply k).comp measurable_snd))
  have hbase : Measurable (fun p : ℝ × (ℕ → ℝ) => F (k, p.1)) :=
    hF.comp (measurable_const.prodMk measurable_fst)
  have hi : Measurable (Function.uncurry fun u (ℓ : ℕ → ℝ) =>
      (Ioo 0 (ℓ k)).indicator (fun u => F (k, u)) u) := by
    exact hbase.indicator hS
  exact hi.lintegral_prod_left

lemma measurable_intensity_toNNReal (T : ℝ≥0) (A : Set (ℝ≥0 × (ℕ × ℝ)))
    (hA : MeasurableSet A) :
    Measurable (fun ℓ => (stickExhaustionIntensity T ℓ A).toNNReal) :=
  (measurable_intensity_apply T A hA).ennreal_toNNReal

lemma measurable_probabilityMeasure_toMeasure {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E] :
    @Measurable (ProbabilityMeasure E) (Measure E) (borel _) inferInstance
      (fun μ => (μ : Measure E)) := by
  let _ : MeasurableSpace (ProbabilityMeasure E) := borel _
  let _ : BorelSpace (ProbabilityMeasure E) := ⟨rfl⟩
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hA' : @MeasurableSet E (borel E) A := BorelSpace.measurable_eq (α := E) ▸ hA
  induction A, hA' using MeasurableSpace.induction_on_inter
    (borel_eq_generateFrom_isClosed (α := E)) isPiSystem_isClosed with
  | empty => simp
  | basic C hC =>
      apply UpperSemicontinuous.measurable
      rw [upperSemicontinuous_iff_limsup_le]
      intro μ
      exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hC
  | compl C hC ih =>
      have hC₀ : @MeasurableSet E _ C := BorelSpace.measurable_eq (α := E).symm ▸ hC
      rw [show (fun μ : ProbabilityMeasure E => (μ : Measure E) Cᶜ) =
        (fun _ : ProbabilityMeasure E => (1 : ℝ≥0∞)) -
          (fun μ : ProbabilityMeasure E => (μ : Measure E) C) by
          funext μ
          rw [measure_compl hC₀ (measure_ne_top _ _), measure_univ]
          rfl]
      exact measurable_const.sub (ih hC₀)
  | iUnion f hfd hfm ihf =>
      have hfm₀ (i : ℕ) : @MeasurableSet E _ (f i) :=
        BorelSpace.measurable_eq (α := E).symm ▸ hfm i
      simpa only [measure_iUnion hfd hfm₀] using Measurable.tsum (fun i => ihf i (hfm₀ i))

end BGW.Fragmentation.CodedTreeCuts
