/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianD
public import BGW.Skorokhod.MeasurableExtrema
public import BGW.ContinuumTrees.Coding

/-!
# Brownian-path immediate oscillation

Immediate one-sided oscillation of Brownian motion and its transfer to Brownian-bridge windows.
These path-only results sit below the lamination layer.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BGW.ContinuumTrees.BrownianAux

open BGW.ContinuumTrees
open BGW.ContinuumTrees.BrownianBridge

/-- A shifted Brownian increment at a fixed positive time is not almost surely nonnegative. -/
theorem not_ae_nonneg_shifted_brownian (a t : ℝ≥0) (ht : 0 < t) :
    ¬ (∀ᵐ ω ∂gaussianLimit,
      0 ≤ brownian (a + t) ω - brownian a ω) := by
  let X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun s ω => brownian (a + s) ω - brownian a ω
  have hpre : IsPreBrownianReal X gaussianLimit :=
    isBrownianReal_brownian.toIsPreBrownianReal.shift a
  have hlaw : HasLaw (X t) (gaussianReal 0 t) gaussianLimit := hpre.hasLaw_eval t
  intro hnonneg
  have hd : ∀ᵐ x ∂(gaussianReal 0 t), 0 ≤ x :=
    (hlaw.ae_iff (by fun_prop)).mp hnonneg
  have hnl : HasLaw (-X t) (gaussianReal 0 t) gaussianLimit := by
    simpa only [neg_zero] using gaussianReal_neg hlaw
  have hneg : ∀ᵐ ω ∂gaussianLimit, 0 ≤ -X t ω :=
    (hnl.ae_iff (by fun_prop)).mpr hd
  have hzero : ∀ᵐ ω ∂gaussianLimit, X t ω = 0 := by
    filter_upwards [hnonneg, hneg] with ω h₁ h₂
    change 0 ≤ X t ω at h₁
    linarith
  have hvzero : Var[X t; gaussianLimit] = 0 := by
    rw [variance_congr (Y := 0) hzero, variance_zero]
  have hvpos : 0 < Var[X t; gaussianLimit] := by
    rw [hlaw.variance_eq, variance_id_gaussianReal]
    exact_mod_cast ht
  linarith

/-- A positive-time shifted Brownian increment has probability at most one half of being
nonnegative. -/
theorem measure_nonneg_shifted_brownian_le (a t : ℝ≥0) (ht : 0 < t) :
    gaussianLimit {ω | 0 ≤ brownian (a + t) ω - brownian a ω} ≤ 1 / 2 := by
  let X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun s ω => brownian (a + s) ω - brownian a ω
  have hpre : IsPreBrownianReal X gaussianLimit :=
    isBrownianReal_brownian.toIsPreBrownianReal.shift a
  have hlaw : HasLaw (X t) (gaussianReal 0 t) gaussianLimit := hpre.hasLaw_eval t
  have hnl : HasLaw (-X t) (gaussianReal 0 t) gaussianLimit := by
    simpa only [neg_zero] using gaussianReal_neg hlaw
  let A : Set (ℝ≥0 → ℝ) := {ω | 0 ≤ X t ω}
  let B : Set (ℝ≥0 → ℝ) := {ω | X t ω ≤ 0}
  have hmB : MeasurableSet B := measurableSet_le
    ((measurable_brownian (a + t)).sub (measurable_brownian a)) measurable_const
  have hcover : A ∪ B = Set.univ := by
    ext ω
    simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total 0 (X t ω)
  let : NullSingletonClass (gaussianReal 0 t) :=
    nullSingletonClass_gaussianReal (ne_of_gt ht)
  have hnull : gaussianLimit {ω | X t ω = 0} = 0 := by
    calc
      gaussianLimit {ω | X t ω = 0} = Measure.map (X t) gaussianLimit {0} :=
        (Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0)).symm
      _ = 0 := by rw [hlaw.map_eq, measure_singleton]
  have hdisjoint : AEDisjoint gaussianLimit A B := by
    rw [AEDisjoint]
    apply measure_mono_null (show A ∩ B ⊆ {ω | X t ω = 0} from ?_) hnull
    intro ω hω
    exact le_antisymm hω.2 hω.1
  have hsum : gaussianLimit A + gaussianLimit B = 1 := by
    rw [← measure_union₀ hmB.nullMeasurableSet hdisjoint, hcover, measure_univ]
  have heq : gaussianLimit A = gaussianLimit B := by
    calc
      gaussianLimit A = (gaussianReal 0 t) (Set.Ici 0) := by
        rw [← hlaw.map_eq]
        exact (Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ici).symm
      _ = gaussianLimit {ω | 0 ≤ -X t ω} := by
        rw [← hnl.map_eq]
        exact Measure.map_apply_of_aemeasurable hnl.aemeasurable measurableSet_Ici
      _ = gaussianLimit B := by
        congr 1
        ext ω
        simp only [B, mem_ofPred_eq, Left.nonneg_neg_iff]
  by_contra h
  have hgt : (1 / 2 : ℝ≥0∞) < gaussianLimit A := lt_of_not_ge h
  have hgt' : (1 : ℝ≥0∞) < gaussianLimit A + gaussianLimit A := by
    calc
      (1 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) + 1 / 2 := by
        simpa only [one_div] using ENNReal.inv_two_add_inv_two.symm
      _ < gaussianLimit A + gaussianLimit A :=
        ENNReal.add_lt_add_of_lt_of_le (by finiteness) hgt hgt.le
  rw [← heq] at hsum
  exact (not_le_of_gt hgt') hsum.le

/-- Restriction of a process with continuous sample paths to a compact initial segment is
measurable as soon as its evaluations on that segment are measurable. -/
theorem measurable_compactPath {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ ω, Continuous (X · ω)) (δ : ℝ≥0)
    (hm : ∀ t : ℝ≥0, t ≤ δ → Measurable (X t)) :
    Measurable (fun ω => (⟨fun t : Set.Icc (0 : ℝ) (δ : ℝ) => X ⟨t.1, t.2.1⟩ ω,
      (hX ω).comp (continuous_subtype_val.subtype_mk _)⟩ :
        C(Set.Icc (0 : ℝ) (δ : ℝ), ℝ))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact hm ⟨t.1, t.2.1⟩ t.2.2

/-- Brownian motion almost surely does not stay above its initial value on any interval
immediately to the right of a fixed time. -/
theorem measure_immediate_nonneg_brownian (a : ℝ≥0) :
    gaussianLimit {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) →
      0 ≤ brownian (a + t) ω - brownian a ω} = 0 := by
  let X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω => brownian (a + t) ω - brownian a ω
  let δ : ℕ → ℝ≥0 := fun n => 1 / (n + 1)
  let C : ℕ → Set (ℝ≥0 → ℝ) := fun n =>
    {ω | ∀ t : ℝ≥0, t ≤ δ n → 0 ≤ X t ω}
  have hXm (t : ℝ≥0) : Measurable (X t) := by
    dsimp only [X]
    fun_prop
  have hXcont : ∀ ω, Continuous (X · ω) := by
    intro ω
    exact ((continuous_brownian ω).comp (continuous_const.add continuous_id)).sub
      continuous_const
  let G (n : ℕ) (ω : ℝ≥0 → ℝ) : C(Set.Icc (0 : ℝ) (δ n : ℝ), ℝ) :=
    ⟨fun t => X ⟨t.1, t.2.1⟩ ω, by
      exact (hXcont ω).comp (continuous_subtype_val.subtype_mk _)⟩
  have hB : IsBrownianReal X gaussianLimit := {
    toIsPreBrownianReal := isBrownianReal_brownian.toIsPreBrownianReal.shift a
    cont := ae_of_all _ hXcont }
  have hXM (s t : ℝ≥0) (ht : t ≤ s) :
      Measurable[Filtration.natural X (fun t => (hXm t).stronglyMeasurable) s] (X t) := by
    have hn : Measurable[Filtration.natural X
        (fun t => (hXm t).stronglyMeasurable) s] (fun ω (j : Set.Iic s) => X j.1 ω) := by
      rw [Filtration.natural_eq_comap]
      exact comap_measurable _
    exact (measurable_pi_apply (⟨t, ht⟩ : Set.Iic s)).comp hn
  have hCm (s : ℝ≥0) (n : ℕ) (ht : δ n ≤ s) :
      MeasurableSet[Filtration.natural X (fun t => (hXm t).stronglyMeasurable) s] (C n) := by
    have hG : Measurable[Filtration.natural X
        (fun t => (hXm t).stronglyMeasurable) s] (G n) := by
      exact @measurable_compactPath (ℝ≥0 → ℝ)
        (Filtration.natural X (fun t => (hXm t).stronglyMeasurable) s)
        X hXcont (δ n) fun t ht' => hXM s t (ht'.trans ht)
    have hset : C n = G n ⁻¹' {g | ∀ t, 0 ≤ g t} := by
      ext ω
      constructor
      · intro hω t
        exact hω ⟨t.1, t.2.1⟩ t.2.2
      · intro hω t ht
        exact hω ⟨(t : ℝ), ⟨t.property, ht⟩⟩
    rw [hset]
    have hc : IsClosed {g : C(Set.Icc (0 : ℝ) (δ n : ℝ), ℝ) | ∀ t, 0 ≤ g t} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le continuous_const (continuous_eval_const t)
    exact hc.measurableSet.preimage hG
  have hAgerm : MeasurableSet[⨅ s > 0,
      Filtration.natural X (fun t => (hXm t).stronglyMeasurable) s] (⋃ n, C n) := by
    rw [MeasurableSpace.measurableSet_iInf]
    intro s
    rw [MeasurableSpace.measurableSet_iInf]
    intro hs
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < s from hs)
    have hNs : δ N ≤ s := by
      change 1 / (N + 1 : ℝ) ≤ (s : ℝ)
      exact hN.le
    have hset : (⋃ n, C n) = ⋃ n ∈ Set.Ici N, C n := by
      apply subset_antisymm
      · intro ω hω
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
        refine Set.mem_iUnion.mpr ⟨max n N, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
        · exact Set.mem_Ici.mpr (le_max_right n N)
        · intro t ht
          apply hn t
          apply ht.trans
          change 1 / ((max n N : ℕ) + 1 : ℝ) ≤ 1 / (n + 1 : ℝ)
          exact one_div_le_one_div_of_le (by positivity) (by
            exact_mod_cast Nat.add_le_add_right (le_max_left n N) 1)
      · intro ω hω
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
        exact Set.mem_iUnion.mpr ⟨n, (Set.mem_iUnion.mp hn).2⟩
    rw [hset]
    apply MeasurableSet.biUnion (Set.to_countable _)
    intro n hn
    apply hCm s n
    exact (show δ n ≤ δ N from by
      change 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ)
      exact one_div_le_one_div_of_le (by positivity) (by
        exact_mod_cast Nat.add_le_add_right hn 1)).trans hNs
  have hCδ {n m : ℕ} (hnm : n ≤ m) : δ m ≤ δ n := by
    change 1 / (m + 1 : ℝ) ≤ 1 / (n + 1 : ℝ)
    exact one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast Nat.add_le_add_right hnm 1)
  have hmono : Monotone C := by
    intro n m hnm ω hω t ht
    exact hω t (ht.trans (hCδ hnm))
  have hbound (n : ℕ) : gaussianLimit (C n) ≤ 1 / 2 := by
    have hδ : 0 < δ n := by
      change 0 < 1 / (n + 1 : ℝ)
      positivity
    have hpoint := measure_nonneg_shifted_brownian_le a (δ n) hδ
    apply (measure_mono (show C n ⊆ {ω | 0 ≤ brownian (a + δ n) ω - brownian a ω}
      from ?_)).trans hpoint
    intro ω hω
    exact hω (δ n) le_rfl
  have hnotOne : gaussianLimit (⋃ n, C n) ≠ 1 := by
    intro hone
    have hlim := tendsto_measure_iUnion_atTop (μ := gaussianLimit) hmono
    rw [hone] at hlim
    have hev : ∀ᶠ n in atTop, 1 / 2 < gaussianLimit (C n) := by
      apply hlim.eventually
      exact Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
    obtain ⟨n, hn⟩ := hev.exists
    exact (not_le_of_gt hn) (hbound n)
  have hfinal : {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) →
      0 ≤ brownian (a + t) ω - brownian a ω} = ⋃ n, C n := by
    ext ω
    simp only [C, X, δ, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hfinal]
  rcases hB.indep_zero hXm hXcont hAgerm with hzero | hone
  · exact hzero
  · exact (hnotOne hone).elim


open BGW.ContinuumTrees
open BGW.ContinuumTrees.BrownianBridge
open BGW.Skorokhod

/-- A pre-Brownian process is nonnegative at a fixed positive time with probability at most one
half. -/
theorem measure_nonneg_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hpre : IsPreBrownianReal X P) (hXm : ∀ t, Measurable (X t))
    {t : ℝ≥0} (ht : 0 < t) :
    P {ω | 0 ≤ X t ω} ≤ 1 / 2 := by
  have : IsProbabilityMeasure P := hpre.isGaussianProcess.isProbabilityMeasure
  have hlaw : HasLaw (X t) (gaussianReal 0 t) P := hpre.hasLaw_eval t
  have hnl : HasLaw (-X t) (gaussianReal 0 t) P := by
    simpa only [neg_zero] using gaussianReal_neg hlaw
  let A : Set Ω := {ω | 0 ≤ X t ω}
  let B : Set Ω := {ω | X t ω ≤ 0}
  have hmB : MeasurableSet B := measurableSet_le (hXm t) measurable_const
  have hcover : A ∪ B = Set.univ := by
    ext ω
    simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total 0 (X t ω)
  let : NullSingletonClass (gaussianReal 0 t) :=
    nullSingletonClass_gaussianReal (ne_of_gt ht)
  have hnull : P {ω | X t ω = 0} = 0 := by
    calc
      P {ω | X t ω = 0} = Measure.map (X t) P {0} :=
        (Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0)).symm
      _ = 0 := by rw [hlaw.map_eq, measure_singleton]
  have hdisjoint : AEDisjoint P A B := by
    rw [AEDisjoint]
    apply measure_mono_null (show A ∩ B ⊆ {ω | X t ω = 0} from ?_) hnull
    intro ω hω
    exact le_antisymm hω.2 hω.1
  have hsum : P A + P B = 1 := by
    rw [← measure_union₀ hmB.nullMeasurableSet hdisjoint, hcover, measure_univ]
  have heq : P A = P B := by
    calc
      P A = (gaussianReal 0 t) (Set.Ici 0) := by
        rw [← hlaw.map_eq]
        exact (Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ici).symm
      _ = P {ω | 0 ≤ -X t ω} := by
        rw [← hnl.map_eq]
        exact Measure.map_apply_of_aemeasurable hnl.aemeasurable measurableSet_Ici
      _ = P B := by
        congr 1
        ext ω
        simp only [B, mem_ofPred_eq, Left.nonneg_neg_iff]
  by_contra h
  have hgt : (1 / 2 : ℝ≥0∞) < P A := lt_of_not_ge h
  have hgt' : (1 : ℝ≥0∞) < P A + P A := by
    calc
      (1 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) + 1 / 2 := by
        simpa only [one_div] using ENNReal.inv_two_add_inv_two.symm
      _ < P A + P A := ENNReal.add_lt_add_of_lt_of_le (by finiteness) hgt hgt.le
  rw [← heq] at hsum
  exact (not_le_of_gt hgt') hsum.le

/-- **Blumenthal**: a Brownian process with continuous paths does not stay nonnegative on any
initial time interval, almost surely. -/
theorem measure_immediate_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal X P) (hXm : ∀ t, Measurable (X t))
    (hXcont : ∀ ω, Continuous (X · ω)) :
    P {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) → 0 ≤ X t ω} = 0 := by
  let δ : ℕ → ℝ≥0 := fun n => 1 / (n + 1)
  let C : ℕ → Set Ω := fun n => {ω | ∀ t : ℝ≥0, t ≤ δ n → 0 ≤ X t ω}
  let G (n : ℕ) (ω : Ω) : C(Set.Icc (0 : ℝ) (δ n : ℝ), ℝ) :=
    ⟨fun t => X ⟨t.1, t.2.1⟩ ω, by
      exact (hXcont ω).comp (continuous_subtype_val.subtype_mk _)⟩
  have hXM (s t : ℝ≥0) (ht : t ≤ s) :
      Measurable[Filtration.natural X (fun t => (hXm t).stronglyMeasurable) s] (X t) := by
    have hn : Measurable[Filtration.natural X
        (fun t => (hXm t).stronglyMeasurable) s] (fun ω (j : Set.Iic s) => X j.1 ω) := by
      rw [Filtration.natural_eq_comap]
      exact comap_measurable _
    exact (measurable_pi_apply (⟨t, ht⟩ : Set.Iic s)).comp hn
  have hCm (s : ℝ≥0) (n : ℕ) (ht : δ n ≤ s) :
      MeasurableSet[Filtration.natural X (fun t => (hXm t).stronglyMeasurable) s] (C n) := by
    have hG : Measurable[Filtration.natural X
        (fun t => (hXm t).stronglyMeasurable) s] (G n) := by
      exact @measurable_compactPath Ω
        (Filtration.natural X (fun t => (hXm t).stronglyMeasurable) s)
        X hXcont (δ n) fun t ht' => hXM s t (ht'.trans ht)
    have hset : C n = G n ⁻¹' {g | ∀ t, 0 ≤ g t} := by
      ext ω
      constructor
      · intro hω t
        exact hω ⟨t.1, t.2.1⟩ t.2.2
      · intro hω t ht
        exact hω ⟨(t : ℝ), ⟨t.property, ht⟩⟩
    rw [hset]
    have hc : IsClosed {g : C(Set.Icc (0 : ℝ) (δ n : ℝ), ℝ) | ∀ t, 0 ≤ g t} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le continuous_const (continuous_eval_const t)
    exact hc.measurableSet.preimage hG
  have hCδ {n m : ℕ} (hnm : n ≤ m) : δ m ≤ δ n := by
    change 1 / (m + 1 : ℝ) ≤ 1 / (n + 1 : ℝ)
    exact one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast Nat.add_le_add_right hnm 1)
  have hAgerm : MeasurableSet[⨅ s > 0,
      Filtration.natural X (fun t => (hXm t).stronglyMeasurable) s] (⋃ n, C n) := by
    rw [MeasurableSpace.measurableSet_iInf]
    intro s
    rw [MeasurableSpace.measurableSet_iInf]
    intro hs
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < s from hs)
    have hNs : δ N ≤ s := by
      change 1 / (N + 1 : ℝ) ≤ (s : ℝ)
      exact hN.le
    have hset : (⋃ n, C n) = ⋃ n ∈ Set.Ici N, C n := by
      apply subset_antisymm
      · intro ω hω
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
        refine Set.mem_iUnion.mpr ⟨max n N, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
        · exact Set.mem_Ici.mpr (le_max_right n N)
        · intro t ht
          exact hn t (ht.trans (hCδ (le_max_left n N)))
      · intro ω hω
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
        exact Set.mem_iUnion.mpr ⟨n, (Set.mem_iUnion.mp hn).2⟩
    rw [hset]
    apply MeasurableSet.biUnion (Set.to_countable _)
    intro n hn
    exact hCm s n ((hCδ hn).trans hNs)
  have hmono : Monotone C := by
    intro n m hnm ω hω t ht
    exact hω t (ht.trans (hCδ hnm))
  have hbound (n : ℕ) : P (C n) ≤ 1 / 2 := by
    have hδ : 0 < δ n := by
      change 0 < 1 / (n + 1 : ℝ)
      positivity
    apply (measure_mono (show C n ⊆ {ω | 0 ≤ X (δ n) ω} from fun ω hω => hω (δ n) le_rfl)).trans
    exact measure_nonneg_le_half hB.toIsPreBrownianReal hXm hδ
  have hnotOne : P (⋃ n, C n) ≠ 1 := by
    intro hone
    have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
    rw [hone] at hlim
    have hev : ∀ᶠ n in atTop, 1 / 2 < P (C n) := by
      apply hlim.eventually
      exact Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
    obtain ⟨n, hn⟩ := hev.exists
    exact (not_le_of_gt hn) (hbound n)
  have hfinal : {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) → 0 ≤ X t ω} = ⋃ n, C n := by
    ext ω
    simp only [C, δ, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hfinal]
  rcases hB.indep_zero hXm hXcont hAgerm with hzero | hone
  · exact hzero
  · exact (hnotOne hone).elim

/-- Brownian motion almost surely does not stay below its value at a fixed time on any interval
immediately to the right of that time. -/
theorem measure_immediate_nonpos_brownian (a : ℝ≥0) :
    gaussianLimit {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) →
      0 ≤ brownian a ω - brownian (a + t) ω} = 0 := by
  let X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω => brownian (a + t) ω - brownian a ω
  have hXm (t : ℝ≥0) : Measurable (X t) := by
    dsimp only [X]
    fun_prop
  have hXcont : ∀ ω, Continuous (X · ω) := fun ω =>
    ((continuous_brownian ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hB : IsBrownianReal X gaussianLimit := {
    toIsPreBrownianReal := isBrownianReal_brownian.toIsPreBrownianReal.shift a
    cont := ae_of_all _ hXcont }
  have h := measure_immediate_nonneg (-X) hB.neg (fun t => (hXm t).neg)
    (fun ω => (hXcont ω).neg)
  have hset : {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) →
      0 ≤ brownian a ω - brownian (a + t) ω} =
      {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) → 0 ≤ (-X) t ω} := by
    ext ω
    simp only [X, Pi.neg_apply, neg_sub, Set.mem_ofPred_eq]
  rw [hset]
  exact h

/-- Equality between the value at the left endpoint and the supremum over a càdlàg time window. -/
def leftWindowSupEventD {T : ℝ} (a b : Set.Icc (0 : ℝ) T) : Set (D T ℝ) :=
  {f | f a = ⨆ t : Set.uIcc a b, f t}

/-- Càdlàg left-window supremum events are measurable. -/
theorem measurableSet_leftWindowSupEventD {T : ℝ} (a b : Set.Icc (0 : ℝ) T) :
    MeasurableSet (leftWindowSupEventD a b) :=
  measurableSet_eq_fun (measurable_eval a) (measurable_iSup_eval ordConnected_uIcc)

/-- A bounded-range upper bound for a càdlàg window supremum. -/
theorem le_ciSup_window {T : ℝ} {f : D T ℝ} {a b : Set.Icc (0 : ℝ) T}
    (t : Set.uIcc a b) : f t ≤ ⨆ s : Set.uIcc a b, f s :=
  le_ciSup (f := fun s : Set.uIcc a b => f s) ((isBounded_range f).bddAbove.mono (by
    rintro _ ⟨s, rfl⟩
    exact ⟨s.1, rfl⟩)) t

/-- Brownian bridge paths almost surely exceed their value at a fixed time immediately after
that time. -/
theorem ae_bridge_exists_gt_left (a : unitInterval) (ha : (a : ℝ) < 1) :
    ∀ᵐ f ∂(law : Measure C(unitInterval, ℝ)),
      ∀ b : unitInterval, a < b → ∃ t ∈ Icc a b, f a < f t := by
  let T : ℝ := ((a : ℝ) + 1) / 2
  have ha0 : (0 : ℝ) ≤ a := unitInterval.nonneg a
  have haT : (a : ℝ) < T := by dsimp [T]; linarith
  have hT : T < 1 := by dsimp [T]; linarith
  have hT0 : (0 : ℝ) ≤ T := ha0.trans haT.le
  let aNN : ℝ≥0 := BrownianBridge.time a
  let δ : ℕ → ℝ≥0 := fun n => 1 / (n + 1)
  have hδlim : 0 < T - (a : ℝ) := sub_pos.mpr haT
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδlim
  let aT : Set.Icc (0 : ℝ) T := ⟨a, ha0, haT.le⟩
  have hbδ {n : ℕ} (hn : N ≤ n) : (δ n : ℝ) < T - (a : ℝ) := by
    have hle : (δ n : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by
        exact_mod_cast Nat.add_le_add_right hn 1)
    exact hle.trans_lt hN
  let b (n : {n : ℕ // N ≤ n}) : Set.Icc (0 : ℝ) T :=
    ⟨(a : ℝ) + δ n.1, add_nonneg ha0 (NNReal.coe_nonneg _), by
      have hδ := hbδ n.2
      linarith⟩
  let E : Set (D T ℝ) := ⋃ n : {n : ℕ // N ≤ n}, leftWindowSupEventD aT (b n)
  have hmE : MeasurableSet E := MeasurableSet.iUnion fun n =>
    measurableSet_leftWindowSupEventD aT (b n)
  let F : (ℝ≥0 → ℝ) → D T ℝ := fun ω =>
    ofContinuous ((1 : ℝ) • BrownianD.brownianPath T ω)
  have hmScale : Measurable (fun ω => (1 : ℝ) • BrownianD.brownianPath T ω) := by
    fun_prop
  have hmF : Measurable F := BrownianD.measurable_ofContinuous.comp hmScale
  have hbad : gaussianLimit {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) →
      0 ≤ brownian aNN ω - brownian (aNN + t) ω} = 0 :=
    measure_immediate_nonpos_brownian aNN
  have hsub : F ⁻¹' E ⊆ {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) →
      0 ≤ brownian aNN ω - brownian (aNN + t) ω} := by
    intro ω hω
    obtain ⟨n, hmax⟩ := Set.mem_iUnion.mp hω
    refine ⟨n.1, fun t ht => ?_⟩
    have htT : (a : ℝ) + t ≤ T := by
      have ht' : (t : ℝ) ≤ 1 / (n.1 + 1 : ℝ) := ht
      have hδ : (1 / (n.1 + 1 : ℝ)) < T - (a : ℝ) := hbδ n.2
      linarith
    have habn : aT ≤ b n := by
      exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
    let u : Set.uIcc aT (b n) :=
      ⟨⟨(a : ℝ) + t, add_nonneg ha0 (NNReal.coe_nonneg _), htT⟩, by
        rw [Set.uIcc_of_le habn]
        exact ⟨le_add_of_nonneg_right (NNReal.coe_nonneg _), by
          change (a : ℝ) + t ≤ (a : ℝ) + δ n.1
          have htR' : (t : ℝ) ≤ ((1 / (n.1 + 1) : ℝ≥0) : ℝ) := ht
          linarith⟩⟩
    have hle := le_ciSup_window (f := F ω) u
    rw [← hmax] at hle
    have hle' := hle
    change F ω u ≤ F ω aT at hle'
    simp only [F, ofContinuous, coe_mk, one_smul,
      BrownianD.brownianPath] at hle'
    change brownian ⟨(a : ℝ) + t, add_nonneg ha0 (NNReal.coe_nonneg _)⟩ ω - brownian 0 ω ≤
      brownian (BrownianBridge.time a) ω - brownian 0 ω at hle'
    have heq : BrownianBridge.time a + t =
        ⟨(a : ℝ) + t, add_nonneg ha0 (NNReal.coe_nonneg _)⟩ := by
      apply Subtype.ext
      rfl
    rw [← heq] at hle'
    change 0 ≤ brownian aNN ω - brownian (aNN + t) ω
    dsimp only [aNN, BrownianBridge.time] at hle' ⊢
    linarith
  have hmap : Measure.map F gaussianLimit =
      Measure.map ofContinuous (Measure.map
        (fun ω => (1 : ℝ) • BrownianD.brownianPath T ω) gaussianLimit) := by
    exact (Measure.map_map BrownianD.measurable_ofContinuous hmScale).symm
  have hwz : (BrownianD.wienerD 1 T : Measure (D T ℝ)) E = 0 := by
    change Measure.map ofContinuous (Measure.map
      (fun ω => (1 : ℝ) • BrownianD.brownianPath T ω) gaussianLimit) E = 0
    rw [← hmap, Measure.map_apply hmF hmE]
    exact measure_mono_null hsub hbad
  have hac := BrownianD.map_restrict_bridgeD_absolutelyContinuous
    (c := 1) (by norm_num) hT0 hT
  have hbz : ((BrownianD.bridgeD 1 : Measure (D 1 ℝ)).map
      (restrict (E := ℝ) hT.le)) E = 0 := hac hwz
  have hpre : ∀ᵐ g ∂(BrownianD.bridgeD 1 : Measure (D 1 ℝ)), restrict hT.le g ∉ E :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.preimage_null_of_map_null
      (BrownianD.measurable_restrict hT.le).aemeasurable hbz)
  rw [BrownianD.coe_bridgeD] at hpre
  have hmBridge : Measurable (fun f : C(unitInterval, ℝ) => ofContinuous ((1 : ℝ) • f)) :=
    BrownianD.measurable_ofContinuous.comp (by fun_prop)
  have hu : ∀ᵐ f ∂(law : Measure C(unitInterval, ℝ)),
      restrict hT.le (ofContinuous ((1 : ℝ) • f)) ∉ E :=
    ae_of_ae_map hmBridge.aemeasurable hpre
  filter_upwards [hu] with f hf c hac
  by_contra hnot
  push Not at hnot
  apply hf
  have hminPos : 0 < min ((c : ℝ) - a) (T - a) := lt_min (sub_pos.mpr hac) hδlim
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hminPos
  let k := max n N
  have hNk : N ≤ k := le_max_right _ _
  have hδb : (δ k : ℝ) < (c : ℝ) - a := by
    have hkn : (δ k : ℝ) ≤ 1 / (n + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by
        exact_mod_cast Nat.add_le_add_right (le_max_left n N) 1)
    exact hkn.trans_lt ((lt_min_iff.mp hn).1)
  let : Nonempty (Set.uIcc aT (b ⟨k, hNk⟩)) := ⟨⟨aT, by simp⟩⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨k, hNk⟩, ?_⟩
  change restrict hT.le (ofContinuous ((1 : ℝ) • f)) aT =
    ⨆ t : Set.uIcc aT (b ⟨k, hNk⟩), restrict hT.le (ofContinuous ((1 : ℝ) • f)) t
  apply le_antisymm
  · exact le_ciSup_window (f := restrict hT.le (ofContinuous ((1 : ℝ) • f))) ⟨aT, by simp⟩
  · apply ciSup_le
    intro t
    let u : unitInterval := ⟨t.1.1, t.1.2.1, t.1.2.2.trans hT.le⟩
    have htmem : u ∈ Icc a c := by
      have habk : aT < b ⟨k, hNk⟩ := by
        change (a : ℝ) < (a : ℝ) + δ k
        have hδ : 0 < δ k := by
          change 0 < 1 / (k + 1 : ℝ)
          positivity
        exact lt_add_of_pos_right (a : ℝ) hδ
      have ht : aT ≤ t.1 ∧ t.1 ≤ b ⟨k, hNk⟩ :=
        (Set.mem_uIcc.mp t.2).resolve_right fun hrev =>
          (not_le_of_gt habk) (hrev.1.trans hrev.2)
      refine ⟨ht.1, ?_⟩
      have htk : (t.1.1 : ℝ) ≤ (a : ℝ) + δ k := ht.2
      exact htk.trans (by dsimp [u] at *; linarith)
    have huval : f u ≤ f a := hnot u htmem
    simpa only [Skorokhod.restrict, ofContinuous, coe_mk, one_smul] using huval


open BGW.ContinuumTrees
open BGW.ContinuumTrees.BrownianBridge
open BGW.Skorokhod

/-- Equality between the value at the left endpoint and the infimum over a càdlàg time window. -/
def leftWindowEventD {T : ℝ} (a b : Set.Icc (0 : ℝ) T) : Set (D T ℝ) :=
  {f | f a = ⨅ t : Set.uIcc a b, f t}

/-- Càdlàg left-window endpoint events are measurable. -/
theorem measurableSet_leftWindowEventD {T : ℝ} (a b : Set.Icc (0 : ℝ) T) :
    MeasurableSet (leftWindowEventD a b) :=
  measurableSet_eq_fun (measurable_eval a) (measurable_iInf_eval ordConnected_uIcc)

/-- A bounded-range lower bound for a càdlàg window infimum. -/
theorem ciInf_window_le {T : ℝ} {f : D T ℝ} {a b : Set.Icc (0 : ℝ) T}
    (t : Set.uIcc a b) : (⨅ s : Set.uIcc a b, f s) ≤ f t := by
  apply ciInf_le
  exact (isBounded_range f).bddBelow.mono (by
    rintro _ ⟨s, rfl⟩
    exact ⟨s.1, rfl⟩)

/-- Brownian bridge paths almost surely have no later-window minimum at a fixed left endpoint. -/
theorem ae_bridge_intervalMin_ne_left (a : unitInterval) (ha : (a : ℝ) < 1) :
    ∀ᵐ f ∂(law : Measure C(unitInterval, ℝ)),
      ∀ b : unitInterval, a < b → BGW.ContinuumTrees.Coding.intervalMin f a b ≠ f a := by
  let T : ℝ := ((a : ℝ) + 1) / 2
  have ha0 : (0 : ℝ) ≤ a := unitInterval.nonneg a
  have haT : (a : ℝ) < T := by dsimp [T]; linarith
  have hT : T < 1 := by dsimp [T]; linarith
  have hT0 : (0 : ℝ) ≤ T := ha0.trans haT.le
  let aNN : ℝ≥0 := BrownianBridge.time a
  let δ : ℕ → ℝ≥0 := fun n => 1 / (n + 1)
  have hδlim : 0 < T - (a : ℝ) := sub_pos.mpr haT
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδlim
  let aT : Set.Icc (0 : ℝ) T := ⟨a, ha0, haT.le⟩
  have hbδ {n : ℕ} (hn : N ≤ n) : (δ n : ℝ) < T - (a : ℝ) := by
    have hle : (δ n : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by
        exact_mod_cast Nat.add_le_add_right hn 1)
    exact hle.trans_lt hN
  let b (n : {n : ℕ // N ≤ n}) : Set.Icc (0 : ℝ) T :=
    ⟨(a : ℝ) + δ n.1, add_nonneg ha0 (NNReal.coe_nonneg _), by
      have hδ := hbδ n.2
      linarith⟩
  let E : Set (D T ℝ) := ⋃ n : {n : ℕ // N ≤ n}, leftWindowEventD aT (b n)
  have hmE : MeasurableSet E := MeasurableSet.iUnion fun n =>
    measurableSet_leftWindowEventD aT (b n)
  let F : (ℝ≥0 → ℝ) → D T ℝ := fun ω =>
    ofContinuous ((1 : ℝ) • BrownianD.brownianPath T ω)
  have hmScale : Measurable (fun ω => (1 : ℝ) • BrownianD.brownianPath T ω) := by
    fun_prop
  have hmF : Measurable F := BrownianD.measurable_ofContinuous.comp hmScale
  have hbad : gaussianLimit {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) →
      0 ≤ brownian (aNN + t) ω - brownian aNN ω} = 0 :=
    measure_immediate_nonneg_brownian aNN
  have hsub : F ⁻¹' E ⊆ {ω | ∃ n : ℕ, ∀ t : ℝ≥0, t ≤ 1 / (n + 1) →
      0 ≤ brownian (aNN + t) ω - brownian aNN ω} := by
    intro ω hω
    obtain ⟨n, hmin⟩ := Set.mem_iUnion.mp hω
    refine ⟨n.1, fun t ht => ?_⟩
    have htT : (a : ℝ) + t ≤ T := by
      have ht' : (t : ℝ) ≤ 1 / (n.1 + 1 : ℝ) := ht
      have hδ : (1 / (n.1 + 1 : ℝ)) < T - (a : ℝ) := hbδ n.2
      linarith
    have habn : aT ≤ b n := by
      exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
    let u : Set.uIcc aT (b n) :=
      ⟨⟨(a : ℝ) + t, add_nonneg ha0 (NNReal.coe_nonneg _), htT⟩, by
        rw [Set.uIcc_of_le habn]
        exact ⟨le_add_of_nonneg_right (NNReal.coe_nonneg _), by
          change (a : ℝ) + t ≤ (a : ℝ) + δ n.1
          have htR : (t : ℝ) ≤ 1 / (n.1 + 1 : ℝ) := ht
          have htR' : (t : ℝ) ≤ ((1 / (n.1 + 1) : ℝ≥0) : ℝ) := ht
          linarith⟩⟩
    have hle := ciInf_window_le (f := F ω) u
    rw [← hmin] at hle
    have hle' := hle
    change F ω aT ≤ F ω u at hle'
    simp only [F, ofContinuous, coe_mk, one_smul,
      BrownianD.brownianPath] at hle'
    change brownian (BrownianBridge.time a) ω - brownian 0 ω ≤
      brownian ⟨(a : ℝ) + t, add_nonneg ha0 (NNReal.coe_nonneg _)⟩ ω - brownian 0 ω at hle'
    have heq : BrownianBridge.time a + t =
        ⟨(a : ℝ) + t, add_nonneg ha0 (NNReal.coe_nonneg _)⟩ := by
      apply Subtype.ext
      rfl
    rw [← heq] at hle'
    change 0 ≤ brownian (aNN + t) ω - brownian aNN ω
    dsimp only [aNN, BrownianBridge.time] at hle' ⊢
    linarith
  have hmap : Measure.map F gaussianLimit =
      Measure.map ofContinuous (Measure.map
        (fun ω => (1 : ℝ) • BrownianD.brownianPath T ω) gaussianLimit) := by
    exact (Measure.map_map BrownianD.measurable_ofContinuous hmScale).symm
  have hwz : (BrownianD.wienerD 1 T : Measure (D T ℝ)) E = 0 := by
    change Measure.map ofContinuous (Measure.map
      (fun ω => (1 : ℝ) • BrownianD.brownianPath T ω) gaussianLimit) E = 0
    rw [← hmap, Measure.map_apply hmF hmE]
    exact measure_mono_null hsub hbad
  have hac := BrownianD.map_restrict_bridgeD_absolutelyContinuous
    (c := 1) (by norm_num) hT0 hT
  have hbz : ((BrownianD.bridgeD 1 : Measure (D 1 ℝ)).map
      (restrict (E := ℝ) hT.le)) E = 0 := hac hwz
  have hpre : ∀ᵐ g ∂(BrownianD.bridgeD 1 : Measure (D 1 ℝ)), restrict hT.le g ∉ E :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.preimage_null_of_map_null
      (BrownianD.measurable_restrict hT.le).aemeasurable hbz)
  rw [BrownianD.coe_bridgeD] at hpre
  have hmBridge : Measurable (fun f : C(unitInterval, ℝ) => ofContinuous ((1 : ℝ) • f)) :=
    BrownianD.measurable_ofContinuous.comp (by fun_prop)
  have hu : ∀ᵐ f ∂(law : Measure C(unitInterval, ℝ)),
      restrict hT.le (ofContinuous ((1 : ℝ) • f)) ∉ E :=
    ae_of_ae_map hmBridge.aemeasurable hpre
  filter_upwards [hu] with f hf c hac hmin
  apply hf
  have hminPos : 0 < min ((c : ℝ) - a) (T - a) := lt_min (sub_pos.mpr hac) hδlim
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hminPos
  let k := max n N
  have hNk : N ≤ k := le_max_right _ _
  have hδb : (δ k : ℝ) < (c : ℝ) - a := by
    have hkn : (δ k : ℝ) ≤ 1 / (n + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by
        exact_mod_cast Nat.add_le_add_right (le_max_left n N) 1)
    exact hkn.trans_lt ((lt_min_iff.mp hn).1)
  let : Nonempty (Set.uIcc aT (b ⟨k, hNk⟩)) := ⟨⟨aT, by simp⟩⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨k, hNk⟩, ?_⟩
  change restrict hT.le (ofContinuous ((1 : ℝ) • f)) aT =
    ⨅ t : Set.uIcc aT (b ⟨k, hNk⟩), restrict hT.le (ofContinuous ((1 : ℝ) • f)) t
  apply le_antisymm
  · apply le_ciInf
    intro t
    let u : unitInterval := ⟨t.1.1, t.1.2.1, t.1.2.2.trans hT.le⟩
    have htmem : u ∈ Set.uIcc a c := by
      rw [Set.uIcc_of_le hac.le]
      have habk : aT < b ⟨k, hNk⟩ := by
        change (a : ℝ) < (a : ℝ) + δ k
        have hδ : 0 < δ k := by
          change 0 < 1 / (k + 1 : ℝ)
          positivity
        exact lt_add_of_pos_right (a : ℝ) hδ
      have ht : aT ≤ t.1 ∧ t.1 ≤ b ⟨k, hNk⟩ :=
        (Set.mem_uIcc.mp t.2).resolve_right fun hrev => (not_le_of_gt habk) (hrev.1.trans hrev.2)
      refine ⟨ht.1, ?_⟩
      have htk : (t.1.1 : ℝ) ≤ (a : ℝ) + δ k := ht.2
      exact htk.trans (by dsimp [u] at *; linarith)
    have huval : f a ≤ f u := by
      rw [← hmin]
      exact BGW.ContinuumTrees.Coding.intervalMin_le f a c htmem
    simpa only [Skorokhod.restrict, ofContinuous, coe_mk, one_smul] using huval
  · exact ciInf_window_le (f := restrict hT.le (ofContinuous ((1 : ℝ) • f))) ⟨aT, by simp⟩

end BGW.ContinuumTrees.BrownianAux
