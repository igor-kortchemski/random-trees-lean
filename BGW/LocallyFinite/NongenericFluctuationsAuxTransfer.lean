/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericInvariance
public import BGW.LocallyFinite.NongenericLocation
public import BGW.StableTrees.StableLaw
import BGW.Probability.SkorokhodRepresentationReal
import all BGW.LocallyFinite.NongenericFluctuationsAuxRestricted
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import BGW.StableTrees.Attraction.TransformConvergence

/-! Private weak-convergence transfer for `NongenericFluctuations`. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericFluctuations

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Probability.WordStatistics
open BGW.Probability.RandomWalk (intWalk)
open BGW.Probability.TotalVariation (tvDist_map_le)
open BGW.StableTrees
open BGW.StableTrees.Attraction
open Complex

noncomputable section

private lemma levy_le_tv {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (P Q : Measure S) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : levyProkhorovDist P Q ≤ tvDist P Q := by
  apply levyProkhorovDist_le_of_forall_le P Q tvDist_nonneg
  intro ε s hε hs
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real s - Q.real s| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation Set.univ
    rw [← Measure.toSignedMeasure_sub_apply hs, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation s).trans (measure_mono (Set.subset_univ s))
  have hd := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hd
  have hr : P.real s ≤ Q.real s + ε := by
    linarith [(le_abs_self (P.real s - Q.real s)).trans hd]
  have hε' : 0 < ε := tvDist_nonneg.trans_lt hε
  have hm := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_add measureReal_nonneg hε'.le, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P s),
    ENNReal.ofReal_toReal (measure_ne_top Q s)] at hm
  exact hm.trans (add_le_add (measure_mono (Metric.self_subset_thickening hε' s)) le_rfl)

private lemma tendsto_of_tv {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] {P Q : ℕ → ProbabilityMeasure S}
    {Q₀ : ProbabilityMeasure S} (h : Tendsto P atTop (𝓝 Q₀))
    (htv : Tendsto (fun n => tvDist (P n).toMeasure (Q n).toMeasure) atTop (𝓝 0)) :
    Tendsto Q atTop (𝓝 Q₀) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := S)
  have hP : Tendsto (fun n => e (P n)) atTop (𝓝 (e Q₀)) :=
    e.continuous.continuousAt.tendsto.comp h
  have hd : Tendsto (fun n => dist (e (P n)) (e (Q n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) ?_ htv
    intro n
    change levyProkhorovDist (P n).toMeasure (Q n).toMeasure ≤ _
    exact levy_le_tv _ _
  have he : Tendsto (fun n => e (Q n)) atTop (𝓝 (e Q₀)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle (e (Q n)) (e (P n)) (e Q₀)).trans_eq (by
        rw [dist_comm (e (Q n)) (e (P n))]))
      (by simpa only [add_zero] using hd.add (tendsto_iff_dist_tendsto_zero.mp hP))
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    e.symm.continuous.continuousAt.tendsto.comp he

private lemma affine {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hP : Tendsto P atTop (𝓝 Q)) {r : ℕ → ℝ} {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map (fun x => r n * x + c n)) atTop
      (𝓝 (Q.map (fun x => r₀ * x))) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hm := Scalar.tendsto_charFun_moving hP (hr.mul_const t)
  have he : Tendsto (fun n => Complex.exp ((t * c n : ℝ) * Complex.I)) atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => ((t * c n : ℝ) * Complex.I)) atTop (𝓝 0) := by
      convert (tendsto_const_nhds.mul hc).ofReal.mul_const Complex.I using 1
      simp
    simpa only [Function.comp_def, Complex.exp_zero] using
      Complex.continuous_exp.continuousAt.tendsto.comp hh
  have hmul := he.mul hm
  simp only [one_mul] at hmul
  have hmul' : Tendsto (fun n => Complex.exp ((t * c n : ℝ) * Complex.I) *
      charFun (P n : Measure ℝ) (r n * t)) atTop
      (𝓝 (charFun ((Q.map (fun x => r₀ * x) : ProbabilityMeasure ℝ) : Measure ℝ) t)) := by
    simpa only [ProbabilityMeasure.toMeasure_map, charFun_map_mul] using hmul
  apply hmul'.congr'
  filter_upwards [] with n
  rw [ProbabilityMeasure.toMeasure_map]
  have hlaw : (P n : Measure ℝ).map (fun x => r n * x + c n) =
      ((P n : Measure ℝ).map (fun x => r n * x)).map (fun x => x + c n) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hlaw, charFun_map_add_const, charFun_map_mul]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma cdf {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : Tendsto P atTop (𝓝 Q)) {x : ℝ} (hx : (Q : Measure ℝ) {x} = 0) :
    Tendsto (fun n => (P n : Measure ℝ).real (Set.Iic x)) atTop
      (𝓝 ((Q : Measure ℝ).real (Set.Iic x))) := by
  have hf : (Q : Measure ℝ) (frontier (Set.Iic x)) = 0 :=
    measure_mono_null (frontier_Iic_subset x) hx
  simpa only [measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (Q : Measure ℝ) (Set.Iic x))).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hf)

private def probability {Ω : Type*} [MeasurableSpace Ω] [Inhabited Ω]
    (P : Measure Ω) : ProbabilityMeasure Ω := by
  classical
  exact if h : IsProbabilityMeasure P then ⟨P, h⟩ else ⟨Measure.dirac default, inferInstance⟩

private lemma coe_probability {Ω : Type*} [MeasurableSpace Ω] [Inhabited Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (probability P : Measure Ω) = P := by
  classical
  unfold probability
  erw [dite_eq_left]
  all_goals try infer_instance
  rfl

private def stat (γ : ℝ) (B : ℕ → ℝ) (n : ℕ) (z : Fin (n - 1) → ℤ) : ℝ :=
  ((-∑ i, (z i : ℝ)) - γ * n) / B n

private def baseLaw (ν : Measure ℤ) (γ : ℝ) (B : ℕ → ℝ)
    (n : ℕ) : ProbabilityMeasure ℝ :=
  probability ((intWalk ν (n - 1)).map
    (fun z : ℤ => ((z : ℝ) + (n - 1 : ℕ) * γ) / B (n - 1)))

private def residualLaw (μ : Measure ℕ) (γ : ℝ) (B : ℕ → ℝ)
    (n : ℕ) : ProbabilityMeasure ℝ :=
  probability (((bridgeCountsLaw μ n).map (deletedIncrements n)).map (stat γ B n))

private def iidLaw (μ : Measure ℕ) (γ : ℝ) (B : ℕ → ℝ)
    (n : ℕ) : ProbabilityMeasure ℝ :=
  probability ((Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).map (stat γ B n))

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ} {B : ℕ → ℝ}

private lemma base_tendsto [IsProbabilityMeasure μ]
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (baseLaw (incrementLaw μ) γ B) atTop (𝓝 (stableLaw (min θ 2))) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  obtain ⟨X, hX, hL, hconv⟩ := hB.converges
  have hXeq : X = (stableLaw (min θ 2) : Measure ℝ) :=
    eq_stableLaw_of_laplace hB.alpha_mem hL
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hh := (hconv f).comp (tendsto_sub_atTop_nat 1)
  simpa only [baseLaw, coe_probability, ProbabilityMeasure.toMeasure_map, Function.comp_def,
    mul_neg, sub_neg_eq_add, hXeq] using hh

private lemma ratio_tendsto [IsProbabilityMeasure μ]
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (fun n : ℕ => B (n - 1) / B n) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  have hm : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / n) atTop (𝓝 1) := by
      have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      convert tendsto_const_nhds.sub h0 using 1
      norm_num
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Nat.cast_sub hn]
    push_cast
    field_simp
  have ht := TransformConvergence.tendsto_div_of_tendsto_div' (incrementLaw μ) hB hB one_pos hm
  convert ht using 1
  norm_num

private lemma shift_tendsto [IsProbabilityMeasure μ]
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (fun n : ℕ => -γ / B n) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  have ht := (TransformConvergence.tendsto_atTop (incrementLaw μ) hB).inv_tendsto_atTop
  convert ht.const_mul (-γ) using 1 <;>
    simp only [Pi.inv_apply, div_eq_mul_inv, mul_zero]

private lemma iid_tendsto [IsProbabilityMeasure μ]
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (iidLaw μ γ B) atTop (𝓝 ((stableLaw (min θ 2)).map (fun y : ℝ => -y))) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  have ha := affine (base_tendsto hB) (ratio_tendsto hB).neg (shift_tendsto hB)
  have ha' : Tendsto (fun n => (baseLaw (incrementLaw μ) γ B n).map
      (fun x => -(B (n - 1) / B n) * x + -γ / B n)) atTop
      (𝓝 ((stableLaw (min θ 2)).map (fun y : ℝ => -y))) := by
    convert ha using 1
    simp only [neg_one_mul]
  apply ha'.congr'
  obtain ⟨N, hN⟩ := hB.pos
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < B (n - 1) := by
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    exact hN (n - 1) (by omega)
  filter_upwards [eventually_ge_atTop 1, hpos] with n hn1 hnB
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ ((baseLaw (incrementLaw μ) γ B n : ProbabilityMeasure ℝ) : Measure ℝ) =
    (iidLaw μ γ B n : Measure ℝ)
  rw [baseLaw, coe_probability, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk]
  unfold iidLaw
  rw [coe_probability, Measure.map_map (by fun_prop) (measurable_of_countable _),
    Measure.map_map (by fun_prop) (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [] with z
  dsimp only [stat, Function.comp_def]
  have hbr : B (n - 1) ≠ 0 := hnB.ne'
  rw [← Int.cast_sum, Nat.cast_sub hn1]
  push_cast
  field_simp
  ring

private lemma eventually_bridge_probability [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) :
    ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (bridgeCountsLaw μ n) := by
  filter_upwards [nongeneric_eventually_sizeEvent_ne_zero h, eventually_gt_atTop 0] with n hn hn0
  exact isProbabilityMeasure_cond_pi_countBridges μ (Nat.ne_of_gt hn0) hn

private lemma residual_tendsto [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (residualLaw μ γ B) atTop (𝓝 ((stableLaw (min θ 2)).map (fun y : ℝ => -y))) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  apply tendsto_of_tv (iid_tendsto hB)
  apply Tendsto.congr' ?_ (show Tendsto (fun n : ℕ => tvDist
    ((Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).map (stat γ B n))
    (((bridgeCountsLaw μ n).map (deletedIncrements n)).map (stat γ B n))) atTop (𝓝 0) by
    apply squeeze_zero (fun _ => tvDist_nonneg) ?_ h.tendsto_tvDist_deletedIncrements
    intro n
    let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ n) := by
      unfold bridgeCountsLaw
      infer_instance
    calc
      _ ≤ tvDist (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ)
          ((bridgeCountsLaw μ n).map (deletedIncrements n)) :=
        tvDist_map_le _ _ (stat γ B n) (measurable_of_countable _)
      _ = tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
          (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) := tvDist_comm _ _)
  filter_upwards [eventually_bridge_probability h] with n hn
  let _ := hn
  unfold iidLaw residualLaw
  simp only [coe_probability]

private lemma sum_deleted {n : ℕ} (ω : Fin n → ℕ) :
    (∑ i, deletedIncrements n ω i) = (deletedMaximumWord (List.ofFn ω)).sum := by
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  by_cases hn : n = 0
  · subst n
    rfl
  have hne : List.ofFn ω ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at hlen
    exact hn hlen
  have hlen : (deletedMaximumWord (List.ofFn ω)).length = n - 1 := by
    simpa only [List.length_ofFn] using length_deletedMaximumWord hne
  apply List.ext_getElem (by simp only [List.length_ofFn, hlen])
  intro k hk₁ hk₂
  have hk : k < n - 1 := by rwa [← hlen]
  simp only [deletedIncrements, List.getD_eq_getElem _ _ hk₂, List.getElem_ofFn]

private lemma map_stat_eq (n : ℕ) :
    ((bridgeCountsLaw μ n).map (deletedIncrements n)).map (stat γ B n) =
      (bridgeCountsLaw μ n).map (fun ω : Fin n → ℕ =>
        ((listMaxDegree (List.ofFn ω) : ℝ) - γ * n) / B n) := by
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  apply Measure.map_congr
  filter_upwards [ProbabilityTheory.ae_cond_mem
    (μ := Measure.pi fun _ : Fin n => μ)
    (Set.to_countable (countBridges n)).measurableSet] with ω hω
  have hb : (List.ofFn ω).sum + 1 = (List.ofFn ω).length := by
    change ∑ i, ω i + 1 = n at hω
    simpa only [List.sum_ofFn, List.length_ofFn] using hω
  have hm := maxDegree_eq_neg_deleted_sum hb
  rw [← sum_deleted ω] at hm
  dsimp only [stat, Function.comp_def]
  have hm' : (listMaxDegree (List.ofFn ω) : ℝ) =
      -∑ i, (deletedIncrements n ω i : ℝ) := by exact_mod_cast hm
  rw [hm']

private lemma bridge_tendsto [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (fun n : ℕ => probability ((bridgeCountsLaw μ n).map (fun ω : Fin n → ℕ =>
      ((listMaxDegree (List.ofFn ω) : ℝ) - γ * n) / B n))) atTop
      (𝓝 ((stableLaw (min θ 2)).map (fun y : ℝ => -y))) := by
  apply (residual_tendsto h hB).congr'
  filter_upwards [eventually_bridge_probability h] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  change (probability (((bridgeCountsLaw μ n).map (deletedIncrements n)).map (stat γ B n)) :
    Measure ℝ) = _
  let _ := hn
  simp only [coe_probability]
  exact map_stat_eq (μ := μ) (γ := γ) (B := B) n

private lemma bridge_integral [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, f (((listMaxDegree (List.ofFn ω) : ℝ) - γ * n) / B n)
        ∂(bridgeCountsLaw μ n)) atTop
      (𝓝 (∫ y, f (-y) ∂(stableLaw (min θ 2) : Measure ℝ))) := by
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (bridge_tendsto h hB) f
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable] at hh
  apply hh.congr'
  filter_upwards [eventually_bridge_probability h] with n hn
  let _ := hn
  let _ : IsProbabilityMeasure ((bridgeCountsLaw μ n).map (fun ω : Fin n → ℕ =>
    ((listMaxDegree (List.ofFn ω) : ℝ) - γ * n) / B n)) := inferInstance
  unfold probability
  erw [dite_eq_left]
  all_goals try infer_instance
  exact integral_map (measurable_of_countable _).aemeasurable f.continuous.aestronglyMeasurable

private lemma tree_tendsto [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) (x : ℝ)
    (hx : ((stableLaw (min θ 2) : Measure ℝ).map (fun y => -y)) {x} = 0) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / B n ≤ x)) atTop
      (𝓝 (((stableLaw (min θ 2) : Measure ℝ).map (fun y => -y)).real (Set.Iic x))) := by
  let T : ℕ → Set Tree := fun n =>
    BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t : PlaneTree =>
      ((PlaneTree.maxDegree t : ℝ) - γ * n) / B n ≤ x
  let E : (n : ℕ) → Set (Fin n → ℕ) := fun n =>
    {ω | ((listMaxDegree (List.ofFn ω) : ℝ) - γ * n) / B n ≤ x}
  have hh := cdf (bridge_tendsto h hB) hx
  have hh' : Tendsto (fun n => (bridgeCountsLaw μ n).real (E n)) atTop
      (𝓝 (((stableLaw (min θ 2) : Measure ℝ).map (fun y => -y)).real (Set.Iic x))) := by
    apply hh.congr'
    filter_upwards [eventually_bridge_probability h] with n hn
    let _ := hn
    simp only [coe_probability]
    rw [measureReal_def, measureReal_def,
      Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
    rfl
  have hu : Tendsto (fun n =>
      ((bienaymeLaw μ)[|sizeEvent n]).real uniqueMaxTreeEvent) atTop (𝓝 1) := by
    simpa only [uniqueMaxTreeEvent] using nongeneric_uniqueMaxDegree h
  have herr : Tendsto (fun n => 2 * (1 -
      ((bienaymeLaw μ)[|sizeEvent n]).real uniqueMaxTreeEvent)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hu).const_mul (2 : ℝ)
  have hdiff : Tendsto (fun n => dist (((bienaymeLaw μ)[|sizeEvent n]).real (T n))
      ((bridgeCountsLaw μ n).real (E n))) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ herr
    filter_upwards [nongeneric_eventually_sizeEvent_ne_zero h,
      eventually_bridge_probability h] with n hnT hnB
    let _ : IsProbabilityMeasure ((bienaymeLaw μ)[|sizeEvent n]) :=
      isProbabilityMeasure_cond_sizeEvent μ hnT
    let _ := hnB
    apply dist_measureReal_le_two_mul_one_sub_unique
    · exact BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _
    · exact (Set.to_countable (uniqueMaxCountsEvent n)).measurableSet
    · exact tree_bridge_inter_unique (μ := μ) (n := n)
        (q := fun t : PlaneTree => ((PlaneTree.maxDegree t : ℝ) - γ * n) / B n ≤ x)
        (Q := fun ds : List ℕ => ((listMaxDegree ds : ℝ) - γ * n) / B n ≤ x)
        (fun _ => Iff.rfl) (fun _ _ hperm => by rw [listMaxDegree_perm hperm])
    · exact tree_bridge_unique (μ := μ) n
    · exact (tree_bridge_inter_unique (μ := μ) (n := n)
        (q := fun t : PlaneTree => ((PlaneTree.maxDegree t : ℝ) - γ * n) / B n ≤ x)
        (Q := fun ds : List ℕ => ((listMaxDegree ds : ℝ) - γ * n) / B n ≤ x)
        (fun _ => Iff.rfl) (fun _ _ hperm => by rw [listMaxDegree_perm hperm])).symm
    · exact (tree_bridge_unique (μ := μ) n).symm
  have hb := tendsto_iff_dist_tendsto_zero.mp hh'
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_
    (by simpa only [add_zero] using hdiff.add hb)
  filter_upwards [] with n
  exact dist_triangle _ _ _

end

end BGW.LocallyFinite.NongenericFluctuations
