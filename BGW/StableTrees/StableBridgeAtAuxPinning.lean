/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.StableBridgeAtAuxPrefix
import all BGW.StableTrees.StableBridgeAtAuxOpen
import all BGW.StableTrees.StableBridgeAtAuxClose
import BGW.Skorokhod.MeasurableExtrema
import BGW.Skorokhod.Prefix
import Mathlib.MeasureTheory.Integral.Indicator
import BGW.StableTrees.Scalar.DensityPositive
import BGW.StableTrees.StableProcessMarkovAux
import BGW.StableTrees.StableBridgeClosed

/-!
# Terminal pinning at an arbitrary level

Residual endpoint marginals and prefix reversal reduce terminal excursions to initial excursions
and a small-time stable tail. The latter tends to zero by right continuity at zero.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open BGW.Skorokhod
open scoped ENNReal

namespace BGW.StableTrees.StableBridgeAt

variable {lam : ℝ}

private def earlyBad (a δ ε : ℝ) : Set (D a ℝ) :=
  {g | ∃ t : Icc (0 : ℝ) a, (t : ℝ) ≤ δ ∧ ε < |g t|}

private def lateBad (lam a b ε : ℝ) : Set (D a ℝ) :=
  {g | ∃ t : Icc (0 : ℝ) a, b < (t : ℝ) ∧ ε < |g t - lam|}

private theorem measurableSet_visit {a : ℝ} (J : Set (Icc (0 : ℝ) a))
    (hJ : J.OrdConnected) (ε c : ℝ) :
    MeasurableSet {g : D a ℝ | ∃ t : J, ε < |g t - c|} := by
  obtain ⟨K, hKc, hK⟩ := exists_countable_detecting_times hJ
  let : Countable K := hKc
  have heq : {g : D a ℝ | ∃ t : J, ε < |g t - c|} =
      ⋃ t : K, {g : D a ℝ | ε < |g t.val.val - c|} := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨q, hq, hval⟩ := hK ℝ g {x | ε < |x - c|}
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))) t ht
      exact ⟨⟨q, hq⟩, hval⟩
    · rintro ⟨t, ht⟩
      exact ⟨t.val, ht⟩
  rw [heq]
  exact MeasurableSet.iUnion fun t => measurableSet_lt measurable_const
    ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
      (BGW.Skorokhod.measurable_eval _))

private theorem measurableSet_earlyBad (a δ ε : ℝ) : MeasurableSet (earlyBad a δ ε) := by
  let J : Set (Icc (0 : ℝ) a) := {t | (t : ℝ) ≤ δ}
  have hJ : J.OrdConnected := by
    constructor
    intro x _ y hy u hu
    change (y : ℝ) ≤ δ at hy
    exact (show (u : ℝ) ≤ (y : ℝ) from hu.2).trans hy
  have heq : earlyBad a δ ε = {g : D a ℝ | ∃ t : J, ε < |g t|} := by
    ext g
    constructor
    · rintro ⟨t, ht, hv⟩
      exact ⟨⟨t, ht⟩, hv⟩
    · rintro ⟨t, ht⟩
      exact ⟨t.val, t.property, ht⟩
  rw [heq]
  simpa only [sub_zero] using measurableSet_visit J hJ ε 0

private theorem measurableSet_lateBad (a b ε : ℝ) : MeasurableSet (lateBad lam a b ε) := by
  let J : Set (Icc (0 : ℝ) a) := {t | b < (t : ℝ)}
  have hJ : J.OrdConnected := by
    constructor
    intro x hx y _ u hu
    change b < (x : ℝ) at hx
    exact hx.trans_le hu.1
  have heq : lateBad lam a b ε = {g : D a ℝ | ∃ t : J, ε < |g t - lam|} := by
    ext g
    constructor
    · rintro ⟨t, ht, hv⟩
      exact ⟨⟨t, ht⟩, hv⟩
    · rintro ⟨t, ht⟩
      exact ⟨t.val, t.property, ht⟩
  rw [heq]
  exact measurableSet_visit J hJ ε lam

private theorem earlyBad_restrict {a b δ ε : ℝ} (hab : b ≤ a) (hδ : δ ≤ b) :
    earlyBad a δ ε = (restrict hab) ⁻¹' earlyBad b δ ε := by
  ext g
  constructor
  · rintro ⟨t, ht, hv⟩
    exact ⟨⟨t, t.property.1, ht.trans hδ⟩, ht, hv⟩
  · rintro ⟨t, ht, hv⟩
    exact ⟨⟨t, t.property.1, t.property.2.trans hab⟩, ht, hv⟩

private theorem lateBad_reversal_bound {θ a b ε : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (ha : 0 < a) (ha1 : a < 1)
    {P : ProbabilityMeasure (D a ℝ)} (hP : IsStableLevyLaw θ a P)
    (hreverse : (bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))).map
        (reverseIncrements ha.le) = bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))) :
    bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ)) (lateBad lam a b (2 * ε)) ≤
      bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))
        {g | ε < |g ⟨a, ha.le, le_rfl⟩ - lam|} +
      bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ)) (earlyBad a (1 - b) ε) := by
  let μ := bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))
  let J : Set (Icc (0 : ℝ) a) := {t | b < (t : ℝ)}
  have hJ : J.OrdConnected := by
    constructor
    intro x hx y _ u hu
    change b < (x : ℝ) at hx
    exact hx.trans_le hu.1
  obtain ⟨K, hKc, hK⟩ := exists_countable_detecting_times hJ
  let : Countable K := hKc
  have hcont : ∀ᵐ g : D a ℝ ∂μ, ∀ t : K, Function.leftLim g t.val.val = g t.val.val := by
    apply ae_all_iff.mpr
    intro t
    filter_upwards [(bridgePrefixLaw_absolutelyContinuous θ a ha.le P).ae_le
      (hP.ae_continuousAt hθ ha t.val.val)] with g hg
    exact hg.continuousWithinAt.leftLim_eq
  have hsub : lateBad lam a b (2 * ε) ≤ᵐ[μ]
      {g | ε < |g ⟨a, ha.le, le_rfl⟩ - lam|} ∪
        reverseIncrements ha.le ⁻¹' earlyBad a (1 - b) ε := by
    filter_upwards [hcont] with g hg
    rintro ⟨t, ht, hv⟩
    by_cases hend : ε < |g ⟨a, ha.le, le_rfl⟩ - lam|
    · exact Or.inl hend
    right
    obtain ⟨q, hq, hqv⟩ := hK ℝ g {x | 2 * ε < |x - lam|}
      (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
        ⟨t, ht⟩ hv
    let s : Icc (0 : ℝ) a := q.val
    have hs : b < (s : ℝ) := q.property
    let u : Icc (0 : ℝ) a :=
      ⟨a - (s : ℝ), sub_nonneg.mpr s.property.2, sub_le_self _ s.property.1⟩
    have hu : (u : ℝ) ≤ 1 - b := by
      dsimp [u]
      linarith
    refine ⟨u, hu, ?_⟩
    have heq : reverseIncrements ha.le g u = g ⟨a, ha.le, le_rfl⟩ - g s := by
      rw [reverseIncrements_apply]
      have hpoint : (⟨a - (u : ℝ), by linarith [u.property.2],
          sub_le_self _ u.property.1⟩ : Icc (0 : ℝ) a) = s := by
        apply Subtype.ext
        dsimp [u]
        ring
      rw [hpoint, hg ⟨q, hq⟩]
    rw [heq]
    have htri := abs_add_le (g ⟨a, ha.le, le_rfl⟩ - lam)
      (g s - g ⟨a, ha.le, le_rfl⟩)
    have hv' : 2 * ε < |g s - lam| := hqv
    have hend' := le_of_not_gt hend
    rw [abs_sub_comm (g s) (g ⟨a, ha.le, le_rfl⟩)] at htri
    have he : g ⟨a, ha.le, le_rfl⟩ - lam +
        (g s - g ⟨a, ha.le, le_rfl⟩) = g s - lam := by ring
    rw [he] at htri
    linarith
  calc
    μ (lateBad lam a b (2 * ε)) ≤ μ ({g | ε < |g ⟨a, ha.le, le_rfl⟩ - lam|} ∪
        reverseIncrements ha.le ⁻¹' earlyBad a (1 - b) ε) := measure_mono_ae hsub
    _ ≤ μ {g | ε < |g ⟨a, ha.le, le_rfl⟩ - lam|} +
        μ (reverseIncrements ha.le ⁻¹' earlyBad a (1 - b) ε) := measure_union_le _ _
    _ = _ := by
      rw [← Measure.map_apply (measurable_reverseIncrements ha.le)
        (measurableSet_earlyBad _ _ _), hreverse]

private def initialBad (n : ℕ) (ε : ℝ) : Set BridgeOpen :=
  CompatiblePaths.coord 0 ⁻¹' earlyBad (bridgeHorizon 0) (1 - bridgeHorizon n) ε

private def terminalBad (lam : ℝ) (n : ℕ) (ε : ℝ) : Set BridgeOpen :=
  ⋃ m : ℕ, CompatiblePaths.coord m ⁻¹' lateBad lam (bridgeHorizon m) (bridgeHorizon n) ε

private theorem measurableSet_initialBad (n : ℕ) (ε : ℝ) :
    MeasurableSet (initialBad n ε) :=
  (measurableSet_earlyBad _ _ _).preimage
    (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon 0)

private theorem measurableSet_terminalBad (n : ℕ) (ε : ℝ) :
    MeasurableSet (terminalBad lam n ε) :=
  MeasurableSet.iUnion fun m => (measurableSet_lateBad _ _ _).preimage
    (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon m)

private theorem initialBad_antitone (ε : ℝ) : Antitone (fun n => initialBad n ε) := by
  intro n m hnm f hf
  obtain ⟨t, ht, hv⟩ := hf
  exact ⟨t, ht.trans (sub_le_sub_left (strictMono_bridgeHorizon.monotone hnm) 1), hv⟩

private theorem initialBad_eventually_not (f : BridgeOpen)
    (hf : f.1 0 ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, f ∉ initialBad n ε := by
  let z : Icc (0 : ℝ) (bridgeHorizon 0) := ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩
  have hset : insert z (Ioi z) = univ := by
    ext t
    simp only [mem_insert_iff, mem_Ioi, mem_univ, iff_true]
    have hz : z ≤ t := t.property.1
    rcases eq_or_lt_of_le hz with ht | ht
    · exact Or.inl ht.symm
    · exact Or.inr ht
  have hc : ContinuousAt (f.1 0) z := by
    have hi := ((isCadlag (f.1 0)).isRightContinuous z).insert
    simpa only [hset, continuousWithinAt_univ] using hi
  obtain ⟨η, hη, hbound⟩ := (Metric.continuousAt_iff.mp hc) ε hε
  obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge (show 1 - η / 2 < 1 by linarith)
  refine ⟨n, ?_⟩
  rintro ⟨t, ht, hv⟩
  have hdist : dist t z < η := by
    have heq : dist t z = (t : ℝ) := by
      simp only [Subtype.dist_eq, Real.dist_eq, z, sub_zero, abs_of_nonneg t.property.1]
    rw [heq]
    linarith
  have hval := hbound hdist
  have hz : f.1 0 z = 0 := hf
  rw [hz, Real.dist_eq, sub_zero] at hval
  exact not_lt_of_ge hval.le hv

private theorem initialBad_tendsto_zero (Q : ProbabilityMeasure BridgeOpen)
    (hstart : ∀ᵐ f : BridgeOpen ∂(Q : Measure BridgeOpen),
      f.1 0 ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Q : Measure BridgeOpen) (initialBad n ε)) atTop (𝓝 0) := by
  have hinter : (Q : Measure BridgeOpen) (⋂ n, initialBad n ε) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hstart] with f hf
    obtain ⟨n, hn⟩ := initialBad_eventually_not f hf hε
    intro hall
    exact hn (mem_iInter.mp hall n)
  simpa only [Function.comp_def, hinter] using
    tendsto_measure_iInter_atTop (μ := (Q : Measure BridgeOpen))
      (fun n => (measurableSet_initialBad n ε).nullMeasurableSet)
      (initialBad_antitone ε) ⟨0, measure_ne_top _ _⟩

private theorem one_sub_bridgeHorizon_le (n : ℕ) :
    1 - bridgeHorizon n ≤ bridgeHorizon 0 := by
  have hn := strictMono_bridgeHorizon.monotone (Nat.zero_le n)
  have hz : bridgeHorizon 0 = 1 / 2 := by norm_num [bridgeHorizon]
  linarith

section Abstract

variable {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
  (P : ∀ a : ℝ, ProbabilityMeasure (D a ℝ))
  (hP : ∀ a, 0 < a → a < 1 → IsStableLevyLaw θ a (P a))
  (Q : ProbabilityMeasure BridgeOpen)
  (hQ : ∀ n, (Q : Measure BridgeOpen).map (CompatiblePaths.coord n) =
    bridgePrefixLaw θ lam (bridgeHorizon n) (bridgeHorizon_pos n).le
      (P (bridgeHorizon n) : Measure (D (bridgeHorizon n) ℝ)))

include hθ hP hQ in
private theorem open_eval_tail {a ε : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (Q : Measure BridgeOpen) {f | ε < |f.eval a - lam|} =
      bridgePrefixLaw θ lam a ha.le (P a : Measure (D a ℝ))
        {g | ε < |g ⟨a, ha.le, le_rfl⟩ - lam|} := by
  let A : Set (D a ℝ) := {g | ε < |g ⟨a, ha.le, le_rfl⟩ - lam|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
      (BGW.Skorokhod.measurable_eval _))
  have heq : {f : BridgeOpen | ε < |f.eval a - lam|} = BridgeOpen.prefix a ha1 ⁻¹' A := by
    ext f
    change (ε < |f.eval a - lam|) ↔ ε < |f.prefix a ha1 ⟨a, ha.le, le_rfl⟩ - lam|
    rw [BridgeOpen.prefix_eval]
  rw [heq, ← Measure.map_apply (BridgeOpen.measurable_prefix a ha1) hA,
    map_prefix_bridgeOpen hθ P hP Q hQ ha ha1]

include hθ hP hQ in
private theorem prefix_earlyBad (n m : ℕ) (ε : ℝ) :
    bridgePrefixLaw θ lam (bridgeHorizon m) (bridgeHorizon_pos m).le
        (P (bridgeHorizon m) : Measure (D (bridgeHorizon m) ℝ))
        (earlyBad (bridgeHorizon m) (1 - bridgeHorizon n) ε) =
      (Q : Measure BridgeOpen) (initialBad n ε) := by
  have hrestrict := earlyBad_restrict
    (strictMono_bridgeHorizon.monotone (Nat.zero_le m)) (one_sub_bridgeHorizon_le n)
    (ε := ε)
  rw [hrestrict, ← Measure.map_apply (measurable_restrict _)
    (measurableSet_earlyBad _ _ _)]
  rw [bridgePrefix_consistent hθ (bridgeHorizon_pos 0)
    (strictMono_bridgeHorizon.monotone (Nat.zero_le m)) (bridgeHorizon_lt_one m)
    (hP _ (bridgeHorizon_pos 0) (bridgeHorizon_lt_one 0))
    (hP _ (bridgeHorizon_pos m) (bridgeHorizon_lt_one m))]
  change _ = (Q : Measure BridgeOpen)
    (CompatiblePaths.coord 0 ⁻¹' earlyBad (bridgeHorizon 0) (1 - bridgeHorizon n) ε)
  rw [← Measure.map_apply
    (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon 0)
    (measurableSet_earlyBad _ _ _), hQ 0]

private noncomputable def smallTime (m : ℕ) : Set.Icc (0 : ℝ) (bridgeHorizon 0) :=
  ⟨1 - bridgeHorizon m, (sub_pos.mpr (bridgeHorizon_lt_one m)).le,
    one_sub_bridgeHorizon_le m⟩

private def smallTimeSet (m : ℕ) (ε : ℝ) : Set (D (bridgeHorizon 0) ℝ) :=
  {f | ε < |f (smallTime m)|}

omit hθ hP hQ in
private theorem measurableSet_smallTimeSet (m : ℕ) (ε : ℝ) :
    MeasurableSet (smallTimeSet m ε) := by
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (BGW.Skorokhod.measurable_eval _))

omit hθ hP hQ in
private theorem smallTime_tendsto : Tendsto smallTime atTop
    (𝓝 ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hreal : Tendsto (fun n : ℕ => 1 - bridgeHorizon n) atTop (𝓝 0) := by
    have h := hpow.comp (tendsto_add_atTop_nat 1)
    simpa only [bridgeHorizon, sub_sub_cancel, Function.comp_def] using h
  exact tendsto_subtype_rng.mpr hreal

omit P hP Q hQ in
private theorem stableSmallTimeSet_tendsto {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => (stableProcessLaw θ (bridgeHorizon 0) :
      Measure (D (bridgeHorizon 0) ℝ)) (smallTimeSet m ε)) atTop (𝓝 0) := by
  let z : Set.Icc (0 : ℝ) (bridgeHorizon 0) := ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩
  let μ := stableProcessLaw θ (bridgeHorizon 0)
  have hstart : ∀ᵐ f : D (bridgeHorizon 0) ℝ ∂(μ : Measure (D (bridgeHorizon 0) ℝ)),
      f z = 0 := isStableLevyLaw_stableProcessLaw hθ (bridgeHorizon_pos 0) |>.start
    (bridgeHorizon_pos 0).le
  have hlim : ∀ᵐ f : D (bridgeHorizon 0) ℝ ∂(μ : Measure (D (bridgeHorizon 0) ℝ)),
      ∀ᶠ m in atTop, f ∈ smallTimeSet m ε ↔
        f ∈ (∅ : Set (D (bridgeHorizon 0) ℝ)) := by
    filter_upwards [hstart] with f hf
    have hset : insert z (Set.Ioi z) = Set.univ := by
      ext t
      simp only [Set.mem_insert_iff, Set.mem_Ioi, Set.mem_univ, iff_true]
      have hzt : z ≤ t := t.property.1
      rcases eq_or_lt_of_le hzt with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    have hc : ContinuousAt f z := by
      simpa only [hset, continuousWithinAt_univ] using ((isCadlag f).isRightContinuous z).insert
    have ht : Tendsto (fun m => f (smallTime m)) atTop (𝓝 0) := by
      simpa only [hf, Function.comp_def] using hc.tendsto.comp smallTime_tendsto
    filter_upwards [(Metric.tendsto_nhds.mp ht) ε hε] with m hm
    simp only [smallTimeSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [Real.dist_eq, sub_zero] at hm
    exact not_lt_of_ge hm.le
  simpa only [measure_empty] using
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (μ := (μ : Measure (D (bridgeHorizon 0) ℝ))) MeasurableSet.empty
      (fun m => measurableSet_smallTimeSet m ε) hlim)

omit P hP Q hQ in
private theorem stableLawAt_tail_eq_smallTimeSet {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (m : ℕ) (ε : ℝ) :
    (stableLawAt θ (1 - bridgeHorizon m) : Measure ℝ) {x | ε < |x|} =
      (stableProcessLaw θ (bridgeHorizon 0) : Measure (D (bridgeHorizon 0) ℝ))
        (smallTimeSet m ε) := by
  have hA : MeasurableSet {x : ℝ | ε < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  change _ = (stableProcessLaw θ (bridgeHorizon 0) : Measure (D (bridgeHorizon 0) ℝ))
    ((fun f : D (bridgeHorizon 0) ℝ => f (smallTime m)) ⁻¹' {x | ε < |x|})
  rw [← Measure.map_apply (BGW.Skorokhod.measurable_eval (smallTime m)) hA]
  rw [map_eval_stableProcessLaw hθ (bridgeHorizon_pos 0) (smallTime m)
    (sub_pos.mpr (bridgeHorizon_lt_one m))]
  rfl

omit hθ hP Q hQ in
private noncomputable def endpointDensity (θ lam a : ℝ) : ℝ → ℝ≥0∞ := fun x =>
  ENNReal.ofReal (stableDensityAt θ a x) *
    ENNReal.ofReal (stableDensityAt θ (1 - a) (lam - x) / Scalar.stableDensity θ lam)

omit hθ hP Q hQ in
private theorem volume_map_const_sub (lam : ℝ) :
    Measure.map (fun x : ℝ => lam - x) volume = volume := by
  rw [show (fun x : ℝ => lam - x) = (fun x : ℝ => lam + x) ∘ Neg.neg from by
    funext x; simp [sub_eq_add_neg]]
  calc
    Measure.map ((fun x : ℝ => lam + x) ∘ Neg.neg) volume =
        Measure.map (fun x : ℝ => lam + x) (Measure.map Neg.neg volume) :=
      (Measure.map_map (measurable_const_add lam) measurable_neg).symm
    _ = Measure.map (fun x : ℝ => lam + x) volume := by rw [Measure.map_neg_eq_self]
    _ = volume :=
      Measure.IsAddLeftInvariant.map_add_left_eq_self lam

private theorem prefixEndpointTail_le {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {lam : ℝ}
    (m : ℕ) (ε : ℝ) {P : ProbabilityMeasure (D (bridgeHorizon m) ℝ)}
    (hP : IsStableLevyLaw θ (bridgeHorizon m) P)
    (C : ℝ)
    (hC : ∀ t : ℝ, bridgeHorizon 0 ≤ t → ∀ x : ℝ, stableDensityAt θ t x ≤ C) :
    bridgePrefixLaw θ lam (bridgeHorizon m) (bridgeHorizon_pos m).le
        (P : Measure (D (bridgeHorizon m) ℝ))
        {g | ε < |g ⟨bridgeHorizon m, (bridgeHorizon_pos m).le, le_rfl⟩ - lam|} ≤
      ENNReal.ofReal (C / Scalar.stableDensity θ lam) *
        (stableProcessLaw θ (bridgeHorizon 0) : Measure (D (bridgeHorizon 0) ℝ))
        (smallTimeSet m ε) := by
  let a := bridgeHorizon m
  let s := 1 - a
  let p := Scalar.stableDensity θ lam
  let A : Set ℝ := {x | ε < |x - lam|}
  let B : Set ℝ := {y | ε < |y|}
  have ha : 0 < a := bridgeHorizon_pos m
  have ha1 : a < 1 := bridgeHorizon_lt_one m
  have hs : 0 < s := sub_pos.mpr ha1
  have ha0 : bridgeHorizon 0 ≤ a := strictMono_bridgeHorizon.monotone (Nat.zero_le m)
  have hh : 0 < bridgeHorizon 0 := bridgeHorizon_pos 0
  have hp : 0 < p := stableDensity_pos hθ lam
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hB : MeasurableSet B := measurableSet_lt measurable_const continuous_abs.measurable
  have hF : Measurable (endpointDensity θ lam a) :=
    (stableDensityAt_continuous hθ).measurable.ennreal_ofReal.mul
      (((stableDensityAt_continuous hθ).measurable.comp
        (measurable_const.sub measurable_id)).div_const _).ennreal_ofReal
  have htransform (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ x, A.indicator F x ∂volume) = ∫⁻ y, A.indicator F (lam - y) ∂volume := by
    calc
      _ = ∫⁻ x, A.indicator F x ∂Measure.map (fun x : ℝ => lam - x) volume := by
        rw [volume_map_const_sub]
      _ = _ := lintegral_map (hF.indicator hA) (measurable_const.sub measurable_id)
  have hC0 : 0 ≤ C := by
    exact (stableDensityAt_nonneg hθ (show 0 < a from ha) 0).trans (hC a ha0 0)
  let K : ℝ≥0∞ := ENNReal.ofReal (C / p)
  change (bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))
    ((fun f : D a ℝ => f ⟨a, ha.le, le_rfl⟩) ⁻¹' A)) ≤ _
  rw [← Measure.map_apply (BGW.Skorokhod.measurable_eval _) hA,
    map_endpoint_bridgePrefixLaw hθ ha hP, withDensity_apply _ hA,
    ← lintegral_indicator hA]
  change (∫⁻ x, A.indicator (endpointDensity θ lam a) x ∂volume) ≤ _
  rw [htransform _ hF]
  have hpoint (y : ℝ) : A.indicator (endpointDensity θ lam a) (lam - y) =
      B.indicator (fun y => ENNReal.ofReal (stableDensityAt θ a (lam - y)) *
        ENNReal.ofReal (stableDensityAt θ s y / p)) y := by
    by_cases hy : ε < |y|
    · have hyA : lam - y ∈ A := by
        change ε < |(lam - y) - lam|
        rw [show (lam - y) - lam = -y by ring, abs_neg]
        exact hy
      have hyB : y ∈ B := hy
      simp only [Set.indicator_of_mem hyA, Set.indicator_of_mem hyB, endpointDensity, s, p,
        show lam - (lam - y) = y by ring]
    · have hyA : lam - y ∉ A := by
        change ¬ ε < |(lam - y) - lam|
        rw [show (lam - y) - lam = -y by ring, abs_neg]
        exact hy
      have hyB : y ∉ B := hy
      simp only [Set.indicator_of_notMem hyA, Set.indicator_of_notMem hyB]
  calc
    _ = ∫⁻ y, B.indicator (fun y => ENNReal.ofReal (stableDensityAt θ a (lam - y)) *
        ENNReal.ofReal (stableDensityAt θ s y / p)) y ∂volume := by
      apply lintegral_congr
      exact hpoint
    _ ≤ ∫⁻ y, B.indicator
        (fun y => K * ENNReal.ofReal (stableDensityAt θ s y)) y ∂volume := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ B
      · simp only [Set.indicator_of_mem hy]
        rw [← ENNReal.ofReal_mul (stableDensityAt_nonneg hθ ha (lam - y)),
          ← ENNReal.ofReal_mul (div_nonneg hC0 hp.le)]
        apply ENNReal.ofReal_le_ofReal
        have hd : stableDensityAt θ a (lam - y) ≤ C := hC a ha0 (lam - y)
        calc
          stableDensityAt θ a (lam - y) * (stableDensityAt θ s y / p) ≤
              C * (stableDensityAt θ s y / p) :=
            mul_le_mul_of_nonneg_right hd
              (div_nonneg (stableDensityAt_nonneg hθ hs y) hp.le)
          _ = C / p * stableDensityAt θ s y := by ring
      · simp [Set.indicator_of_notMem hy]
    _ = K * ∫⁻ y, B.indicator
        (fun y => ENNReal.ofReal (stableDensityAt θ s y)) y ∂volume := by
      have hG : Measurable (fun y => ENNReal.ofReal (stableDensityAt θ s y)) :=
        (stableDensityAt_continuous hθ).measurable.ennreal_ofReal
      rw [← lintegral_const_mul _ (hG.indicator hB)]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy, K]
    _ = K * (stableLawAt θ s : Measure ℝ) B := by
      rw [stableLawAt_eq_withDensity hθ hs, withDensity_apply _ hB, ← lintegral_indicator hB]
    _ = _ := by rw [stableLawAt_tail_eq_smallTimeSet hθ m ε]
omit Q hQ in
private theorem prefixEndpointTail_tendsto {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {lam : ℝ}
    (P : ∀ a : ℝ, ProbabilityMeasure (D a ℝ))
    (hP : ∀ a, 0 < a → a < 1 → IsStableLevyLaw θ a (P a))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => bridgePrefixLaw θ lam (bridgeHorizon m) (bridgeHorizon_pos m).le
      (P (bridgeHorizon m) : Measure (D (bridgeHorizon m) ℝ))
      {g | ε < |g ⟨bridgeHorizon m, (bridgeHorizon_pos m).le, le_rfl⟩ - lam|})
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := stableDensityAt_le_of_ge hθ (bridgeHorizon_pos 0)
  let K := ENNReal.ofReal (C / Scalar.stableDensity θ lam)
  have hsmall := stableSmallTimeSet_tendsto (θ := θ) (ε := ε) hθ hε
  have hupper : Tendsto (fun m => K * (stableProcessLaw θ (bridgeHorizon 0) :
      Measure (D (bridgeHorizon 0) ℝ)) (smallTimeSet m ε)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hsmall (Or.inr (by simp [K]))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall fun _ => bot_le
  · exact Eventually.of_forall fun m => prefixEndpointTail_le hθ m ε
      (hP _ (bridgeHorizon_pos m) (bridgeHorizon_lt_one m)) C hC

include hθ hP hQ in
private theorem finite_terminalBad_le
    (hreverse : ∀ {a : ℝ} (ha : 0 < a) (_ha1 : a < 1)
      {P : ProbabilityMeasure (D a ℝ)}, IsStableLevyLaw θ a P →
      (bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))).map (reverseIncrements ha.le) =
        bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))) (n m : ℕ) (ε : ℝ) :
    (Q : Measure BridgeOpen)
        (CompatiblePaths.coord m ⁻¹'
          lateBad lam (bridgeHorizon m) (bridgeHorizon n) (2 * ε)) ≤
      bridgePrefixLaw θ lam (bridgeHorizon m) (bridgeHorizon_pos m).le
        (P (bridgeHorizon m) : Measure (D (bridgeHorizon m) ℝ))
        {g | ε < |g ⟨bridgeHorizon m, (bridgeHorizon_pos m).le, le_rfl⟩ - lam|} +
      (Q : Measure BridgeOpen) (initialBad n ε) +
        (Q : Measure BridgeOpen) (initialBad n ε) := by
  by_cases hnm : n ≤ m
  · rw [← Measure.map_apply
      (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon m)
      (measurableSet_lateBad _ _ _), hQ m]
    calc
      _ ≤ _ := lateBad_reversal_bound hθ (bridgeHorizon_pos m) (bridgeHorizon_lt_one m)
        (hP _ (bridgeHorizon_pos m) (bridgeHorizon_lt_one m))
        (hreverse (bridgeHorizon_pos m) (bridgeHorizon_lt_one m)
          (hP _ (bridgeHorizon_pos m) (bridgeHorizon_lt_one m)))
      _ ≤ _ := by
        exact (add_le_add le_rfl (prefix_earlyBad hθ P hP Q hQ n m ε).le).trans
          (le_add_right le_rfl)
  · have hempty : CompatiblePaths.coord (hb := strictMono_bridgeHorizon) m ⁻¹'
        lateBad lam (bridgeHorizon m) (bridgeHorizon n) (2 * ε) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro f ⟨t, ht, _⟩
      have hmn := strictMono_bridgeHorizon.monotone (le_of_not_ge hnm)
      exact not_lt_of_ge (t.property.2.trans hmn) ht
    rw [hempty, measure_empty]
    exact bot_le

include hθ hP hQ in
private theorem terminalBad_le
    (hreverse : ∀ {a : ℝ} (ha : 0 < a) (_ha1 : a < 1)
      {P : ProbabilityMeasure (D a ℝ)}, IsStableLevyLaw θ a P →
      (bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))).map (reverseIncrements ha.le) =
        bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (Q : Measure BridgeOpen) (terminalBad lam n (2 * ε)) ≤
      (Q : Measure BridgeOpen) (initialBad n ε) +
        (Q : Measure BridgeOpen) (initialBad n ε) := by
  have hmono : Monotone (fun m => CompatiblePaths.coord (hb := strictMono_bridgeHorizon) m ⁻¹'
      lateBad lam (bridgeHorizon m) (bridgeHorizon n) (2 * ε)) := by
    intro i j hij f hf
    obtain ⟨t, ht, hv⟩ := hf
    refine ⟨⟨t, t.property.1,
      t.property.2.trans (strictMono_bridgeHorizon.monotone hij)⟩, ht, ?_⟩
    have heq := congrArg (fun g : D (bridgeHorizon i) ℝ => g t)
      (BridgeOpen.coord_restrict f hij)
    change (f.1 j) ⟨t, t.property.1,
      t.property.2.trans (strictMono_bridgeHorizon.monotone hij)⟩ = (f.1 i) t at heq
    exact lt_of_lt_of_eq hv (congrArg (fun x => |x - lam|) heq).symm
  change (Q : Measure BridgeOpen) (⋃ m, CompatiblePaths.coord m ⁻¹'
    lateBad lam (bridgeHorizon m) (bridgeHorizon n) (2 * ε)) ≤ _
  rw [hmono.measure_iUnion]
  let F : ℕ → ℝ≥0∞ := fun m => (Q : Measure BridgeOpen)
    (CompatiblePaths.coord m ⁻¹' lateBad lam (bridgeHorizon m) (bridgeHorizon n) (2 * ε))
  let R : ℝ≥0∞ := (Q : Measure BridgeOpen) (initialBad n ε)
  have hFm : Monotone F := fun _ _ h => measure_mono (hmono h)
  have htail : Tendsto (fun m => bridgePrefixLaw θ lam (bridgeHorizon m)
      (bridgeHorizon_pos m).le (P (bridgeHorizon m) : Measure (D (bridgeHorizon m) ℝ))
      {g | ε < |g ⟨bridgeHorizon m, (bridgeHorizon_pos m).le, le_rfl⟩ - lam|})
      atTop (𝓝 0) :=
    prefixEndpointTail_tendsto (lam := lam) hθ P hP hε
  have hbound : Tendsto (fun m => bridgePrefixLaw θ lam (bridgeHorizon m)
      (bridgeHorizon_pos m).le (P (bridgeHorizon m) : Measure (D (bridgeHorizon m) ℝ))
      {g | ε < |g ⟨bridgeHorizon m, (bridgeHorizon_pos m).le, le_rfl⟩ - lam|} + R + R)
      atTop (𝓝 (R + R)) := by simpa using (htail.add_const R).add_const R
  exact le_of_tendsto_of_tendsto (tendsto_atTop_iSup hFm) hbound
    (.of_forall fun m => finite_terminalBad_le hθ P hP Q hQ hreverse n m ε)

end Abstract

/-- **Terminal pinning, abstract form.** Any law on the open carrier with the tilted prefix
marginals has full path limit `lam` at the terminal time, almost surely. -/
theorem bridgeOpen_ae_terminal_limit {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (P : ∀ a : ℝ, ProbabilityMeasure (D a ℝ))
    (hP : ∀ a, 0 < a → a < 1 → IsStableLevyLaw θ a (P a))
    (hreverse : ∀ {a : ℝ} (ha : 0 < a) (_ha1 : a < 1)
      {P : ProbabilityMeasure (D a ℝ)}, IsStableLevyLaw θ a P →
      (bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))).map (reverseIncrements ha.le) =
        bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ)))
    (Q : ProbabilityMeasure BridgeOpen)
    (hQ : ∀ n, (Q : Measure BridgeOpen).map (CompatiblePaths.coord n) =
      bridgePrefixLaw θ lam (bridgeHorizon n) (bridgeHorizon_pos n).le
        (P (bridgeHorizon n) : Measure (D (bridgeHorizon n) ℝ))) :
    ∀ᵐ f ∂(Q : Measure BridgeOpen), Tendsto f.eval (𝓝[<] (1 : ℝ)) (𝓝 lam) := by
  classical
  have hstart : ∀ᵐ f : BridgeOpen ∂(Q : Measure BridgeOpen),
      f.1 0 ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩ = 0 := by
    have hz := bridgePrefixLaw_ae_zero (lam := lam) (bridgeHorizon_pos 0).le
      (hP _ (bridgeHorizon_pos 0) (bridgeHorizon_lt_one 0))
    rw [← hQ 0] at hz
    have hs : MeasurableSet {g : D (bridgeHorizon 0) ℝ |
        g ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩ = 0} :=
      (BGW.Skorokhod.measurable_eval _) (measurableSet_singleton 0)
    exact (ae_map_iff
      (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon 0).aemeasurable
      hs).mp hz
  have hbad (ε : ℝ) (hε : 0 < ε) :
      (Q : Measure BridgeOpen) (⋂ n, terminalBad lam n (2 * ε)) = 0 := by
    have hlim := initialBad_tendsto_zero Q hstart hε
    have hlim2 : Tendsto (fun n => (Q : Measure BridgeOpen) (initialBad n ε) +
        (Q : Measure BridgeOpen) (initialBad n ε)) atTop (𝓝 0) := by
      simpa only [add_zero] using hlim.add hlim
    have hle (n : ℕ) : (Q : Measure BridgeOpen) (⋂ n, terminalBad lam n (2 * ε)) ≤
        (Q : Measure BridgeOpen) (initialBad n ε) +
          (Q : Measure BridgeOpen) (initialBad n ε) :=
      (measure_mono (iInter_subset _ n)).trans (terminalBad_le hθ P hP Q hQ hreverse n ε hε)
    have hzero := le_of_tendsto_of_tendsto tendsto_const_nhds hlim2
      (Filter.Eventually.of_forall hle)
    exact le_antisymm hzero bot_le
  have hgood (k : ℕ) : ∀ᵐ f : BridgeOpen ∂(Q : Measure BridgeOpen),
      ∃ n, f ∉ terminalBad lam n (1 / (k + 1 : ℝ)) := by
    have hz := hbad ((1 / (k + 1 : ℝ)) / 2) (by positivity)
    have heq : 2 * ((1 / (k + 1 : ℝ)) / 2) = 1 / (k + 1 : ℝ) := by ring
    rw [heq] at hz
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with f hf
    simpa only [mem_iInter, not_forall] using hf
  filter_upwards [ae_all_iff.mpr hgood] with f hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := hf k
  filter_upwards [Ioo_mem_nhdsLT (bridgeHorizon_lt_one n)] with t ht
  obtain ⟨m, hm⟩ := exists_bridgeHorizon_ge ht.2
  have ht0 : 0 ≤ t := (bridgeHorizon_pos n).le.trans ht.1.le
  have hval : |f.eval t - lam| ≤ 1 / (k + 1 : ℝ) := by
    by_contra! hgt
    apply hn
    apply mem_iUnion.mpr
    refine ⟨m, ⟨⟨t, ht0, hm⟩, ht.1, ?_⟩⟩
    have heval := BridgeOpen.eval_eq_coord f m ⟨t, ht0, hm⟩
    change f.eval t = _ at heval
    rwa [heval] at hgt
  simpa only [Real.dist_eq] using hval.trans_lt hk

/-- **Terminal pinning for the stable bridge**: the open stable bridge converges to `lam` at time
`1` almost surely. -/
theorem bridgeOpenLaw_ae_terminal_limit {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (hreverse : ∀ {a : ℝ} (ha : 0 < a) (_ha1 : a < 1)
      {P : ProbabilityMeasure (D a ℝ)}, IsStableLevyLaw θ a P →
      (bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))).map (reverseIncrements ha.le) =
        bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))) :
    ∀ᵐ f ∂(bridgeOpenLaw θ lam : Measure BridgeOpen),
      Tendsto f.eval (𝓝[<] (1 : ℝ)) (𝓝 lam) := by
  exact bridgeOpen_ae_terminal_limit hθ (fun a => stableProcessLaw θ a)
    (fun _ ha _ => isStableLevyLaw_stableProcessLaw hθ ha) hreverse
    (bridgeOpenLaw θ lam) (map_coord_bridgeOpenLaw hθ)


private theorem closeBridge_one_of_mem {lam : ℝ} {f : BridgeOpen}
    (hf : f ∈ BridgeOpen.terminalLimitAt lam) :
    closeBridge lam f ⟨1, zero_le_one, le_rfl⟩ = lam := by
  classical
  simp only [closeBridge, dite_eq_left hf, BGW.Skorokhod.coe_mk, lt_self_iff_false, ite_false]

private theorem closeBridge_leftLim_one_of_mem {lam : ℝ} {f : BridgeOpen}
    (hf : f ∈ BridgeOpen.terminalLimitAt lam) :
    Function.leftLim (closeBridge lam f) ⟨1, zero_le_one, le_rfl⟩ = lam := by
  classical
  let top : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hbot : Tendsto (fun u : Set.Icc (0 : ℝ) 1 => (u : ℝ))
      (𝓝[<] top) (𝓝[<] (1 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hu
  have hleft : ContinuousWithinAt (closeBridge lam f) (Set.Iio top) top := by
    change Tendsto (closeBridge lam f) (𝓝[<] top) (𝓝 (closeBridge lam f top))
    rw [closeBridge_one_of_mem hf]
    have heq : (fun t => closeBridge lam f t) =ᶠ[𝓝[<] top] fun t => f.eval t := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [closeBridge, dite_eq_left hf, BGW.Skorokhod.coe_mk,
        ite_eq_left (show (u : ℝ) < 1 from hu)]
    exact (tendsto_congr' heq).2 (hf.comp hbot)
  have hclosed : ContinuousWithinAt (closeBridge lam f) (Set.Iic top) top := by
    simpa only [Set.Iio_insert] using hleft.insert
  exact hclosed.leftLim_eq.trans (closeBridge_one_of_mem hf)

private theorem bridgeOpenLawAt_ae_zero {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ) :
    ∀ᵐ f ∂(bridgeOpenLaw θ lam : Measure BridgeOpen), f.eval 0 = 0 := by
  have hzero := bridgePrefixLaw_ae_zero (lam := lam) (bridgeHorizon_pos 0).le
    (isStableLevyLaw_stableProcessLaw hθ (bridgeHorizon_pos 0))
  rw [← map_coord_bridgeOpenLaw hθ 0] at hzero
  have hs : MeasurableSet {g : D (bridgeHorizon 0) ℝ |
      g ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩ = 0} :=
    (BGW.Skorokhod.measurable_eval _) (measurableSet_singleton 0)
  have hz := (ae_map_iff
    (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon 0).aemeasurable
    hs).mp hzero
  filter_upwards [hz] with f hf
  rw [BridgeOpen.eval_eq_coord f 0 ⟨0, le_rfl, (bridgeHorizon_pos 0).le⟩]
  exact hf

private theorem closedOpenLaw_endpoints {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ)
    (hreverse : ∀ {a : ℝ} (ha : 0 < a) (_ha1 : a < 1)
      {P : ProbabilityMeasure (D a ℝ)}, IsStableLevyLaw θ a P →
      (bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))).map (reverseIncrements ha.le) =
        bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))) :
    ∀ᵐ f : D 1 ℝ ∂(closedOpenLaw θ lam : Measure (D 1 ℝ)),
      f ⟨0, le_rfl, zero_le_one⟩ = 0 ∧ f ⟨1, zero_le_one, le_rfl⟩ = lam ∧
        Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = lam := by
  classical
  have hs : MeasurableSet {f : D 1 ℝ |
      f ⟨0, le_rfl, zero_le_one⟩ = 0 ∧ f ⟨1, zero_le_one, le_rfl⟩ = lam ∧
        Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = lam} :=
    ((BGW.Skorokhod.measurable_eval _) (measurableSet_singleton 0)).inter
      (((BGW.Skorokhod.measurable_eval _) (measurableSet_singleton lam)).inter
        ((measurable_leftLim_eval _) (measurableSet_singleton lam)))
  change ∀ᵐ f : D 1 ℝ
    ∂((bridgeOpenLaw θ lam : Measure BridgeOpen).map (closeBridge lam)), _
  rw [ae_map_iff (measurable_closeBridge (lam := lam)).aemeasurable hs]
  filter_upwards [bridgeOpenLaw_ae_terminal_limit hθ hreverse,
    bridgeOpenLawAt_ae_zero hθ lam] with f hf hz
  refine ⟨?_, closeBridge_one_of_mem hf, closeBridge_leftLim_one_of_mem hf⟩
  have heq : closeBridge lam f =
      ⟨fun t => if (t : ℝ) < 1 then f.eval t else lam, isCadlag_closeFun hf⟩ :=
    dite_eq_left hf
  rw [heq]
  change (if (0 : ℝ) < 1 then f.eval 0 else lam) = 0
  simpa using hz

private theorem map_restrict_closedOpenLaw {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ)
    (ha : 0 < a) (ha1 : a < 1)
    (hreverse : ∀ {a : ℝ} (ha : 0 < a) (_ha1 : a < 1)
      {P : ProbabilityMeasure (D a ℝ)}, IsStableLevyLaw θ a P →
      (bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))).map (reverseIncrements ha.le) =
        bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))) :
    (closedOpenLaw θ lam : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
      bridgePrefixLaw θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ)) := by
  obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge ha1
  have hhor :
      (closedOpenLaw θ lam : Measure (D 1 ℝ)).map
          (restrict (bridgeHorizon_lt_one n).le) =
        bridgePrefixLaw θ lam (bridgeHorizon n) (bridgeHorizon_pos n).le
          (stableProcessLaw θ (bridgeHorizon n) : Measure (D (bridgeHorizon n) ℝ)) := by
    change ((bridgeOpenLaw θ lam : Measure BridgeOpen).map (closeBridge lam)).map
      (restrict (bridgeHorizon_lt_one n).le) = _
    rw [Measure.map_map (measurable_restrict _) (measurable_closeBridge (lam := lam))]
    have heq : (restrict (bridgeHorizon_lt_one n).le ∘ closeBridge lam) =ᵐ[
        (bridgeOpenLaw θ lam : Measure BridgeOpen)] CompatiblePaths.coord n := by
      filter_upwards [bridgeOpenLaw_ae_terminal_limit hθ hreverse] with f hf
      exact restrict_closeBridge hf n
    rw [Measure.map_congr heq]
    exact map_coord_bridgeOpenLaw hθ n
  have hcomp : restrict (E := ℝ) ha1.le =
      (restrict hn : D (bridgeHorizon n) ℝ → D a ℝ) ∘
        restrict (bridgeHorizon_lt_one n).le := rfl
  rw [hcomp, ← Measure.map_map (measurable_restrict _) (measurable_restrict _), hhor]
  exact bridgePrefix_consistent hθ ha hn (bridgeHorizon_lt_one n)
    (isStableLevyLaw_stableProcessLaw hθ ha)
    (isStableLevyLaw_stableProcessLaw hθ (bridgeHorizon_pos n))

private theorem continuousAt_top_of_leftLim_eq_at {f : D 1 ℝ}
    (h : f ⟨1, zero_le_one, le_rfl⟩ = Function.leftLim f ⟨1, zero_le_one, le_rfl⟩) :
    ContinuousAt f ⟨1, zero_le_one, le_rfl⟩ := by
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (isCadlag f).isRightContinuous _⟩
  rw [ContinuousWithinAt, h]
  exact (isCadlag f).tendsto_nhdsLT_leftLim _

private theorem unique_of_prefixes_noJump_at {θ lam : ℝ}
    {Q R : ProbabilityMeasure (D 1 ℝ)}
    (hQ : ∀ a : ℝ, ∀ ha : 0 < a, ∀ ha1 : a < 1,
      (Q : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
        bridgePrefixLaw θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ)))
    (hR : ∀ a : ℝ, ∀ ha : 0 < a, ∀ ha1 : a < 1,
      (R : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
        bridgePrefixLaw θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ)))
    (hjumpQ : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      f ⟨1, zero_le_one, le_rfl⟩ = Function.leftLim f ⟨1, zero_le_one, le_rfl⟩)
    (hjumpR : ∀ᵐ f : D 1 ℝ ∂(R : Measure (D 1 ℝ)),
      f ⟨1, zero_le_one, le_rfl⟩ =
        Function.leftLim f ⟨1, zero_le_one, le_rfl⟩) : Q = R := by
  apply ext_of_restrict (P := Q) (Q := R) zero_lt_one
    (fun k => bridgeHorizon_lt_one k) (by
      change Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 1)
      have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (hpow.comp (tendsto_add_atTop_nat 1)))
  · filter_upwards [hjumpQ] with f hf
    exact continuousAt_top_of_leftLim_eq_at hf
  · filter_upwards [hjumpR] with f hf
    exact continuousAt_top_of_leftLim_eq_at hf
  · intro k
    apply ProbabilityMeasure.toMeasure_injective
    change (Q : Measure (D 1 ℝ)).map (restrict (bridgeHorizon_lt_one k).le) =
      (R : Measure (D 1 ℝ)).map (restrict (bridgeHorizon_lt_one k).le)
    rw [hQ _ (bridgeHorizon_pos k) (bridgeHorizon_lt_one k),
      hR _ (bridgeHorizon_pos k) (bridgeHorizon_lt_one k)]

end BGW.StableTrees.StableBridgeAt
