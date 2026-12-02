/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.CircleLimit
import BGWTest.NegativeDriftHittingTailNarrow

/-!
# Narrow checks for the circle scaling limit
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
open BGW BGW.Looptrees BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open BGW.LocallyFinite (offspringMean)
open BGW.StableTrees (stepLaw)
open BGW.MetricMeasure GromovHausdorff
open NegativeDriftHittingTailNarrow

namespace BGWTest.CircleLimitNarrow

noncomputable section

local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSpace GromovHausdorff.GHSpace :=
  borel GromovHausdorff.GHSpace
local instance : BorelSpace GromovHausdorff.GHSpace := ⟨rfl⟩
local instance : IsProbabilityMeasure fixtureSteps := steps_isProbabilityMeasure

private theorem stepLaw_fixture : stepLaw fixtureOffspring = fixtureSteps :=
  offspring_shift

private noncomputable def C : ℝ := Classical.choose offspring_tail

private theorem C_pos : 0 < C := (Classical.choose_spec offspring_tail).1

private theorem fixture_tail (j : ℕ) (hj : 1 ≤ j) :
    (fixtureOffspring.toMeasure (Ici j)).toReal = C / (j : ℝ) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h : Ici (n + 1) = {k : ℕ | n < k} := by ext k; simp
  rw [h, ← measureReal_def, Nat.cast_succ]
  exact (Classical.choose_spec offspring_tail).2.2 n

private theorem fixture_mean : offspringMean fixtureOffspring.toMeasure = 1 / 2 := by
  have hint := fixtureSteps_integrable
  rw [← stepLaw_fixture, stepLaw, integrable_map_measure
    (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable] at hint
  have hnat : Integrable (fun j : ℕ => (j : ℝ)) fixtureOffspring.toMeasure := by
    convert hint.add (integrable_const (1 : ℝ)) using 1
    funext j
    simp [Function.comp_def]
  have hpos : ∀ᵐ j : ℕ ∂fixtureOffspring.toMeasure, 0 ≤ (j : ℝ) :=
    Eventually.of_forall fun j => Nat.cast_nonneg j
  have hfin : offspringMean fixtureOffspring.toMeasure ≠ ∞ := by
    have h := (hasFiniteIntegral_iff_ofReal hpos).mp hnat.2
    simpa only [offspringMean, ENNReal.ofReal_natCast, lt_top_iff_ne_top] using h
  have h := integral_eq_lintegral_of_nonneg_ae hpos hnat.1
  simp only [ENNReal.ofReal_natCast, offspring_mean] at h
  change (1 : ℝ) / 2 = (offspringMean fixtureOffspring.toMeasure).toReal at h
  apply (ENNReal.toReal_eq_toReal_iff' hfin (by norm_num)).mp
  simpa [ENNReal.toReal_div] using h.symm

private theorem fixture_subcritical : offspringMean fixtureOffspring.toMeasure < 1 := by
  rw [fixture_mean]
  norm_num

private theorem fixture_scale : 1 - (offspringMean fixtureOffspring.toMeasure).toReal = 1 / 2 := by
  rw [fixture_mean, ENNReal.toReal_div]
  norm_num

private theorem hreg : IsRegVaryAtTop (rightTail (stepLaw fixtureOffspring)) (-(2 : ℝ)) := by
  rw [stepLaw_fixture]
  exact fixtureSteps_regularVariation

private theorem hreg_from_offspring_tail :
    IsRegVaryAtTop (rightTail (stepLaw fixtureOffspring)) (-(2 : ℝ)) := by
  apply isRegVaryAtTop_rightTail_stepLaw (L := fun _ => C) measurable_const
    (fun _ _ => C_pos.le)
  · intro _ _
    simpa only [div_self C_pos.ne'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  · intro j hj
    rw [fixture_tail j hj, Real.rpow_neg (Nat.cast_nonneg j), Real.rpow_two]
    ring

example : Integrable (fun z : ℤ => (z : ℝ)) (stepLaw fixtureOffspring) :=
  integrable_stepLaw_of_offspringMean_ne_top (by rw [fixture_mean]; norm_num)

example : mean (stepLaw fixtureOffspring) = -(1 / 2) := by
  rw [mean_stepLaw_of_offspringMean_ne_top (by rw [fixture_mean]; norm_num), fixture_scale]

example : mean (stepLaw fixtureOffspring) = -(1 / 2) := stepLaw_fixture ▸ fixtureSteps_mean

private noncomputable def fixturePareto : ProbabilityMeasure ℝ :=
  paretoJumpLaw (show (0 : ℝ) < 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)

example : Tendsto (fun n : ℕ => (tailPlaneTreeLaw fixtureOffspring n).map
      (fun t : PlaneTree => (t.maxDegree : ℝ) / (n : ℝ))) atTop (𝓝 fixturePareto) := by
  have hβ : (1 : ℝ) < 2 := by norm_num
  have he : paretoJumpLaw (zero_lt_one.trans hβ)
      (one_sub_toReal_offspringMean_pos fixture_subcritical) = fixturePareto := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [fixturePareto, paretoJumpLaw_toMeasure, fixture_scale]
  rw [← he]
  exact tendsto_tailPlaneTreeLaw_maxDegree_div fixtureOffspring hβ fixture_subcritical hreg

example : fixturePareto.toMeasure.real (Ici 1) = 1 / 4 := by
  unfold fixturePareto
  rw [paretoJumpLaw_real_Ici _ _ (by norm_num), Real.rpow_two]
  norm_num

example : fixturePareto.toMeasure.real (Ici (1 / 2)) = 1 := by
  unfold fixturePareto
  rw [paretoJumpLaw_real_Ici _ _ le_rfl, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  simp

example : Tendsto (fun n : ℕ => (tailPlaneTreeLaw fixtureOffspring n).toMeasure.real
      {t | t.maximalVertices.card = 1}) atTop (𝓝 1) :=
  tendsto_tailPlaneTreeLaw_uniqueMaxDegree fixtureOffspring (by norm_num) fixture_subcritical hreg

private theorem detached_limit (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (tailPlaneTreeLaw fixtureOffspring n).toMeasure.real
      {t | ε <
        (largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) / n})
      atTop (𝓝 0) :=
  tendsto_tailPlaneTreeLaw_largestDetachedSize_div
    fixtureOffspring (by norm_num) fixture_subcritical hreg hε

example : Tendsto (fun n : ℕ => (tailPlaneTreeLaw fixtureOffspring n).toMeasure.real
      {t | 1 / 10 <
        (largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) / n})
      atTop (𝓝 0) :=
  detached_limit (1 / 10) (by norm_num)

private def tree8 : PlaneTree :=
  .node [.leaf, .node [.leaf, .leaf, .leaf, .leaf], .leaf]

private def middle : tree8.Vertex := ⟨[1], ⟨.node [.leaf, .leaf, .leaf, .leaf], rfl⟩⟩

example : tree8.maxDegree = 4 := by decide
example : tree8.maximalVertices = {[1]} := by decide
example : tree8.maximalVertices.card = 1 := by decide
example : tree8.maxDegreeVertex = [1] := by decide
example : tree8.maxDegreeVertex ≠ [] := by decide
example : outsideComponentSize tree8 middle = 3 := by decide

private theorem tree8_child (i : ℕ) (hi : i < 4) : childComponentSize tree8 middle i = 1 := by
  interval_cases i <;> decide

example : largestDetachedSize tree8 middle = 3 := by decide

example (i : ℕ) (hi : i < 4) :
    childComponentSize tree8 middle i < outsideComponentSize tree8 middle := by
  rw [tree8_child i hi]
  decide

private def path8 (i : ℕ) : ℤ := ([2, -1, 3, -1, -1, -1, -1, -1] : List ℤ)[i]?.getD 5

private theorem path8_code : (List.range tree8.size).map path8 = tree8.increments := by decide

private theorem path8_hitting : walkHitting path8 = (8 : ℕ∞) :=
  walkHitting_eq_size_of_increments path8_code

example : firstPassagePlaneTree path8 = tree8 := firstPassagePlaneTree_eq_of_increments path8_code

example : (firstPassagePlaneTree path8).size = 8 := by
  apply size_firstPassagePlaneTree path8_hitting
  intro i hi
  interval_cases i <;> decide

private theorem zero_hitting : walkHitting 0 = ⊤ := by
  apply top_unique
  rw [← ENat.iSup_natCast]
  apply iSup_le
  intro n
  have h : (0 : ℕ → ℤ) ∈ prefixEvent n := by simp [prefixEvent, walkPath]
  rw [prefixEvent_eq_le_walkHitting n] at h
  exact h

example : firstPassagePlaneTree 0 = .leaf :=
  firstPassagePlaneTree_of_walkHitting_eq_top zero_hitting

example : walkHitting (fun _ => -1) = (1 : ℕ∞) :=
  walkHitting_eq_size_of_increments (t := .leaf) rfl

example : firstPassagePlaneTree (fun _ => -1) = .leaf :=
  firstPassagePlaneTree_eq_of_increments (t := .leaf) rfl

private def chain : PlaneTree := .node [.node [.leaf]]
private def chainRoot : chain.Vertex := ⟨[], chain.isVertex_nil⟩

example : chain.maximalVertices.card = 2 := by decide
example : chain.maxDegreeVertex = [] := by decide
example : largestDetachedSize chain chainRoot = 2 := by decide

private theorem fixture_atom_pos_of_pos {j : ℕ} (hj : 1 ≤ j) :
    fixtureOffspring.toMeasure {j} ≠ 0 := by
  let μ := fixtureOffspring.toMeasure
  have hs : Ici j \ {j} = Ici (j + 1) := by ext k; simp
  have hd := measureReal_sdiff (μ := μ) (singleton_subset_iff.mpr (le_refl j) : {j} ⊆ Ici j)
    (measurableSet_singleton j)
  rw [hs] at hd
  have ht : μ.real (Ici (j + 1)) < μ.real (Ici j) := by
    simp only [μ, measureReal_def, fixture_tail j hj, fixture_tail (j + 1) (by omega)]
    apply div_lt_div_of_pos_left C_pos
    · positivity
    · rw [Nat.cast_add, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
  intro hz
  have he : μ.real {j} = 0 := by simp [μ, measureReal_def, hz]
  rw [he, sub_zero] at hd
  exact ht.ne hd

private theorem fixture_zero_atom : fixtureOffspring.toMeasure {0} ≠ 0 := by
  let μ := fixtureOffspring.toMeasure
  have hm : μ (Ici 1) ≤ offspringMean μ := by
    rw [offspringMean, ← lintegral_indicator_one
      (μ := μ) (MeasurableSet.of_discrete : MeasurableSet (Ici (1 : ℕ)))]
    apply lintegral_mono
    intro j
    by_cases h : j ∈ Ici (1 : ℕ)
    · simpa [Set.indicator_of_mem h] using (show (1 : ℝ≥0∞) ≤ j by exact_mod_cast h)
    · simp [Set.indicator_of_notMem h]
  have he : ({0} : Set ℕ)ᶜ = Ici 1 := by ext j; simp; omega
  intro hz
  have h := measure_add_measure_compl (μ := μ) (measurableSet_singleton (0 : ℕ))
  rw [he, show μ {0} = 0 from hz, zero_add, measure_univ] at h
  rw [h, show offspringMean μ = 1 / 2 from fixture_mean] at hm
  norm_num at hm

private theorem fixture_step_atom (d : ℕ)
    (hd : fixtureOffspring.toMeasure {d} ≠ 0) :
    stepLaw fixtureOffspring {(d : ℤ) - 1} ≠ 0 := by
  rw [stepLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hs : (fun j : ℕ => (j : ℤ) - 1) ⁻¹' {(d : ℤ) - 1} = {d} := by
    ext j
    simp
  rwa [hs]

private theorem fixture_one_ne_one : fixtureOffspring 1 ≠ 1 := by
  intro h
  have hle := ENNReal.le_tsum (f := fun j : ℕ => (j : ℝ≥0∞) * fixtureOffspring j) 1
  rw [← LocallyFinite.offspringMean_toMeasure, h, Nat.cast_one, mul_one, fixture_mean] at hle
  norm_num at hle

example : (tailPlaneTreeLaw fixtureOffspring 8 : Measure PlaneTree) {tree8} ≠ 0 := by
  classical
  let P := Measure.infinitePi fun _ : ℕ => stepLaw fixtureOffspring
  let B := (Finset.range 8 : Set ℕ).pi (fun i => ({path8 i} : Set ℤ))
  have hB : P B ≠ 0 := by
    change (Measure.infinitePi fun _ : ℕ => stepLaw fixtureOffspring)
      ((Finset.range 8 : Set ℕ).pi fun i => {path8 i}) ≠ 0
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hil : i < 8 := Finset.mem_range.mp hi
    interval_cases i
    · exact fixture_step_atom 3 (fixture_atom_pos_of_pos (by decide))
    · exact fixture_step_atom 0 fixture_zero_atom
    · exact fixture_step_atom 4 (fixture_atom_pos_of_pos (by decide))
    all_goals exact fixture_step_atom 0 fixture_zero_atom
  have hsub : B ⊆ prefixEvent 8 ∩ firstPassagePlaneTree ⁻¹' {tree8} := by
    intro ω hω
    have hw : (List.range tree8.size).map ω = tree8.increments := by
      rw [← path8_code]
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi' : i < 8 := by simpa [show tree8.size = 8 by decide] using hi
      have he : ω i = path8 i := hω i (Finset.mem_range.mpr hi')
      simpa using he
    have hh : walkHitting ω = (8 : ℕ∞) := walkHitting_eq_size_of_increments hw
    refine ⟨?_, firstPassagePlaneTree_eq_of_increments hw⟩
    rw [prefixEvent_eq_le_walkHitting]
    change (8 : ℕ∞) ≤ walkHitting ω
    rw [hh]
  have hP : P (prefixEvent 8) ≠ 0 := by
    exact ne_of_gt ((pos_iff_ne_zero.mpr hB).trans_le
      (measure_mono (hsub.trans Set.inter_subset_left)))
  rw [← map_firstPassagePlaneTree_conditionedPathLaw _ fixture_subcritical.le fixture_one_ne_one,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_firstPassagePlaneTree (measurableSet_singleton _),
    conditionedPathLaw_toMeasure _ hP,
    cond_apply' ((measurableSet_singleton _).preimage measurable_firstPassagePlaneTree)]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ne_of_gt ((pos_iff_ne_zero.mpr hB).trans_le (measure_mono hsub)))

private noncomputable def deltaZero : PMF ℕ := PMF.pure 0

private theorem deltaZero_mean : offspringMean deltaZero.toMeasure ≤ 1 := by
  simp [deltaZero, PMF.toMeasure_pure, offspringMean]

private theorem deltaZero_one : deltaZero 1 ≠ 1 := by
  simp [deltaZero]

private theorem deltaZero_prefix :
    (Measure.infinitePi fun _ : ℕ => stepLaw deltaZero) (prefixEvent 2) = 0 := by
  have hstep : stepLaw deltaZero = Measure.dirac (-1) := by
    rw [stepLaw, deltaZero, PMF.toMeasure_pure, Measure.map_dirac' (measurable_of_countable _)]
    rfl
  let P := Measure.infinitePi fun _ : ℕ => stepLaw deltaZero
  have hf : P ((fun ω : ℕ → ℤ => ω 0) ⁻¹' Ici 0) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.of_discrete :
      MeasurableSet (Ici (0 : ℤ)))]
    rw [show P.map (fun ω => ω 0) = stepLaw deltaZero from
      Measure.infinitePi_map_eval _ _, hstep]
    simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet (Ici (0 : ℤ)))]
  apply measure_mono_null _ hf
  intro ω hω
  exact (by simpa [walkPath] using hω 1 (by decide) : 0 ≤ ω 0)

private theorem deltaZero_decoded :
    ((conditionedPathLaw (stepLaw deltaZero) 2).map firstPassagePlaneTree : Measure PlaneTree) =
      Measure.dirac PlaneTree.leaf := by
  rw [ProbabilityMeasure.toMeasure_map, conditionedPathLaw_eq_dirac _ deltaZero_prefix,
    Measure.map_dirac' measurable_firstPassagePlaneTree,
    firstPassagePlaneTree_of_walkHitting_eq_top zero_hitting]

example : (conditionedPathLaw (stepLaw deltaZero) 2).map firstPassagePlaneTree =
    tailPlaneTreeLaw deltaZero 2 :=
  map_firstPassagePlaneTree_conditionedPathLaw deltaZero deltaZero_mean deltaZero_one 2

example : (tailPlaneTreeLaw deltaZero 2 : Measure PlaneTree) = Measure.dirac PlaneTree.leaf := by
  rw [← map_firstPassagePlaneTree_conditionedPathLaw deltaZero deltaZero_mean deltaZero_one]
  exact deltaZero_decoded


/-! ## Circle geometry and the three-child star -/

private def star (k : ℕ) : PlaneTree := .node (List.replicate k .leaf)

private theorem star_maxDegree (k : ℕ) : (star k).maxDegree = k := by
  change BGW.Probability.WordStatistics.listMaxDegree (star k).degrees = k
  apply le_antisymm
  · apply BGW.Probability.WordStatistics.listMaxDegree_le_of_forall
    intro d hd
    simp only [star, PlaneTree.degrees_node, List.mem_cons, List.mem_flatten,
      List.mem_map] at hd
    rcases hd with rfl | ⟨l, hl, hdl⟩
    · simp
    · obtain ⟨t, ht, rfl⟩ := hl
      have htl : t = PlaneTree.leaf := List.eq_of_mem_replicate ht
      subst t
      have hleaf : PlaneTree.leaf.degrees = [0] := by decide
      rw [hleaf] at hdl
      have hd0 : d = 0 := by simpa using hdl
      omega
  · apply BGW.Probability.WordStatistics.le_listMaxDegree_of_mem
    simp only [star, PlaneTree.degrees_node, List.mem_cons]
    exact Or.inl (by simp)

private theorem star_root_degreeAt (k : ℕ) : (star k).degreeAt [] = k := by
  simp [PlaneTree.degreeAt, star]

private theorem star_maxDegreeVertex (k : ℕ) : (star k).maxDegreeVertex = [] := by
  apply le_antisymm
  · apply PlaneTree.maxDegreeVertex_le (PlaneTree.isVertex_nil _)
    rw [star_maxDegree, star_root_degreeAt]
  · generalize h : (star k).maxDegreeVertex = u
    cases u with
    | nil => exact le_rfl
    | cons a u =>
      have hlt : ([] : List ℕ) < a :: u := List.Lex.nil
      exact hlt.le

example (k : ℕ) : childCount (star k) (star k).maxDegreeVertex = k := by
  rw [star_maxDegreeVertex]
  simp [childCount, star]

example (k : ℕ) : Fintype.card (LoopPrimePoint (star k)) = k + 1 := by
  rw [card_loopPrimePoint]
  simp [star, Nat.add_comm]

example (k : ℕ) : (((star k).maxDegree : ℝ) + 1) / ((k : ℝ) + 1) = 1 := by
  rw [star_maxDegree]
  exact div_self (by positivity)

private def star3Root : (star 3).Vertex := ⟨[], (star 3).isVertex_nil⟩

private theorem star3_cycle_dist :
    dist (vertexCyclePoint (star 3) star3Root 0)
      (vertexCyclePoint (star 3) star3Root 2) = 2 := by
  rw [dist_vertexCyclePoint]
  norm_num [cycleDist, Nat.dist, star3Root, star, childCount]

example : dist (circleGH 1) (circleGH (1 / 2)) ≤ 1 / 2 := by
  have h := lipschitzWith_circleGH.dist_le_mul 1 (1 / 2 : ℝ)
  norm_num [Real.dist_eq] at h ⊢
  exact h

example : circleGH 1 =
    toGHSpace (ScaledMetric (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)) (AddCircle (1 : ℝ))) :=
  circleGH_of_pos zero_lt_one

example : dist (tailLoopPrimeGH 4 (star 3)) (circleGH 1) ≤ 3 / 8 := by
  have h := dist_tailLoopPrimeGH_circleGH_le (star 3) (n := 4) (by decide)
  have hA : largestDetachedSize (star 3)
      ⟨(star 3).maxDegreeVertex, (star 3).maxDegreeVertex_isVertex⟩ = 1 := by decide
  norm_num [star_maxDegree, hA] at h
  exact h

private noncomputable def star3Scale : Set.Ioi (0 : ℝ) := ⟨1 / 4, by norm_num⟩

example : dist (ScaledMetric.toScaled star3Scale (vertexCyclePoint (star 3) star3Root 0))
    (ScaledMetric.toScaled star3Scale (vertexCyclePoint (star 3) star3Root 2)) = 1 / 2 := by
  rw [ScaledMetric.dist_toScaled, star3_cycle_dist]
  norm_num [star3Scale]

example : dist (((((0 : Fin 4) : ℕ) : ℝ)) : AddCircle (4 : ℝ))
    (((((2 : Fin 4) : ℕ) : ℝ)) : AddCircle (4 : ℝ)) = 2 := by
  rw [dist_addCircle_natCast_eq_cycleDist]
  norm_num [cycleDist, Nat.dist]

example : scaledAddCircleUnitEquiv star3Scale (show (0 : ℝ) < 4 by norm_num)
      (ScaledMetric.toScaled star3Scale (((2 : ℕ) : ℝ) : AddCircle (4 : ℝ))) =
    ScaledMetric.toScaled (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [scaledAddCircleUnitEquiv_apply_coe]
  have hscale : (⟨(star3Scale : ℝ) * 4,
      mul_pos star3Scale.2 (show (0 : ℝ) < 4 by norm_num)⟩ : Set.Ioi (0 : ℝ)) =
      ⟨1, zero_lt_one⟩ := by
    apply Subtype.ext
    norm_num [star3Scale]
  rw [hscale]
  norm_num

/-! ## The Pareto-random circle limit -/

example : Tendsto (fun n : ℕ => (tailPlaneTreeLaw fixtureOffspring n).map
      (tailLoopPrimeGH n)) atTop (𝓝 (fixturePareto.map circleGH)) := by
  have hβ : (1 : ℝ) < 2 := by norm_num
  have he : paretoJumpLaw (zero_lt_one.trans hβ)
      (one_sub_toReal_offspringMean_pos fixture_subcritical) = fixturePareto := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [fixturePareto, paretoJumpLaw_toMeasure, fixture_scale]
  rw [← he]
  exact tendsto_tailPlaneTreeLaw_loop_gh fixtureOffspring hβ fixture_subcritical hreg

example : Tendsto (fun n : ℕ => (tailPlaneTreeLaw fixtureOffspring n).map
      (tailLoopPrimeGH n)) atTop (𝓝 (fixturePareto.map circleGH)) := by
  have hβ : (1 : ℝ) < 2 := by norm_num
  have he : paretoJumpLaw (zero_lt_one.trans hβ)
      (one_sub_toReal_offspringMean_pos fixture_subcritical) = fixturePareto := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [fixturePareto, paretoJumpLaw_toMeasure, fixture_scale]
  rw [← he]
  exact tendsto_tailPlaneTreeLaw_loop_gh fixtureOffspring hβ fixture_subcritical
    hreg_from_offspring_tail

/-! ## The selected maximizer and the upward component -/

example : tree8.size = 8 := by decide
example : tree8.vertices[2]? = some [1] := by decide
example : (tree8.fringe? [1]).map PlaneTree.size = some 5 := by decide
example : (tree8.fringe? [1]).map PlaneTree.increments =
    some ((tree8.increments.drop 2).take 5) := by decide
example : walkPath path8 2 = 1 := by decide
example : walkPath path8 7 = 0 := by decide

example : dist (tailLoopPrimeGH 8 tree8)
      (circleGH (((tree8.maxDegree : ℝ) + 1) / 8)) ≤
    ((largestDetachedSize tree8
      ⟨tree8.maxDegreeVertex, tree8.maxDegreeVertex_isVertex⟩ : ℝ) + 1 / 2) / 8 :=
  dist_tailLoopPrimeGH_circleGH_le tree8 (by decide)

/-! ## Degenerate circles, a tied chain, and scale one at zero -/

example : circleGH 0 = toGHSpace PUnit.{1} := circleGH_of_nonpos le_rfl
example : circleGH (-1) = toGHSpace PUnit.{1} := circleGH_of_nonpos (by norm_num)

example {r : ℝ} (hr : 0 < r) : circleGH r =
    toGHSpace (ScaledMetric (⟨r, hr⟩ : Set.Ioi (0 : ℝ)) (AddCircle (1 : ℝ))) :=
  circleGH_of_pos hr

example : dist (tailLoopPrimeGH 3 chain)
      (circleGH (((chain.maxDegree : ℝ) + 1) / 3)) ≤
    ((largestDetachedSize chain
      ⟨chain.maxDegreeVertex, chain.maxDegreeVertex_isVertex⟩ : ℝ) + 1 / 2) / 3 :=
  dist_tailLoopPrimeGH_circleGH_le chain (by decide)

example (τ : PlaneTree) : tailLoopPrimeGH 0 τ =
    toGHSpace (ScaledMetric (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)) (LoopPrimePoint τ)) := by
  unfold tailLoopPrimeGH
  have hmax : max ((0 : ℕ) : ℝ) 1 = 1 :=
    max_eq_right (by norm_num : ((0 : ℕ) : ℝ) ≤ 1)
  apply congrArg (fun c : Set.Ioi (0 : ℝ) =>
    toGHSpace (ScaledMetric c (LoopPrimePoint τ)))
  apply Subtype.ext
  change 1 / max ((0 : ℕ) : ℝ) 1 = 1
  rw [hmax]
  norm_num

end

end BGWTest.CircleLimitNarrow
