/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Skorokhod.AldousCriterionModulus
import all BGW.Skorokhod.MetricAldousModulusAuxExits

/-!
# Metric-valued modulus estimates for Aldous's criterion
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace BGW.Skorokhod.MetricAldousModulusAux



variable {T : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace.SeparableSpace E]

/-- Uniform deterministic-offset bounds control large displacements between nearby optional
times, with no independence assumption.

Reference: Billingsley 1999, Section 16. -/
private theorem measure_short_aldous_pair_le {Ω : Type*} [m : MeasurableSpace Ω]
    (hT : 0 ≤ T) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration (Icc (0 : ℝ) T) m) (X : Ω → D T E) (hX : Measurable X)
    (τ σ : Ω → Icc (0 : ℝ) T) (hτ : IsOptionalTime 𝓕 τ) (hσ : IsOptionalTime 𝓕 σ)
    {ε δ : ℝ} {η : ℝ≥0∞} (hδ : 0 < δ)
    (hbound : ∀ ρ : Ω → Icc (0 : ℝ) T, IsOptionalTime 𝓕 ρ →
      ∀ u : ℝ, 0 ≤ u → u ≤ 2 * δ →
        P {ω | ε < dist (X ω (projIcc 0 T hT (ρ ω + u))) (X ω (ρ ω))} ≤ η) :
    P {ω | τ ω ≤ σ ω ∧ (σ ω : ℝ) - τ ω ≤ δ ∧
      2 * ε < dist (X ω (σ ω)) (X ω (τ ω))} ≤ 4 * η := by
  classical
  let F (ρ : Ω → Icc (0 : ℝ) T) (p : ℝ × Ω) : ℝ :=
    dist (X p.2 (projIcc 0 T hT ((ρ p.2 : ℝ) + p.1))) (X p.2 (ρ p.2))
  have hF (ρ : Ω → Icc (0 : ℝ) T) (hρ : IsOptionalTime 𝓕 ρ) : Measurable (F ρ) := by
    have hρsnd : Measurable (fun p : ℝ × Ω => ρ p.2) :=
      hρ.measurable.comp measurable_snd
    have htime : Measurable (fun p : ℝ × Ω =>
        projIcc 0 T hT ((ρ p.2 : ℝ) + p.1)) :=
      continuous_projIcc.measurable.comp
        (((continuous_subtype_val.measurable).comp hρsnd).add measurable_fst)
    exact
      ((measurable_eval₂.comp ((hX.comp measurable_snd).prodMk htime)).dist
        (measurable_eval₂.comp ((hX.comp measurable_snd).prodMk hρsnd)))
  let B (ρ : Ω → Icc (0 : ℝ) T) : Set (ℝ × Ω) :=
    {p | p.1 ∈ Icc (0 : ℝ) (2 * δ) ∧ ε < F ρ p}
  have hB (ρ) (hρ : IsOptionalTime 𝓕 ρ) : MeasurableSet (B ρ) :=
    (measurable_fst measurableSet_Icc).inter (measurableSet_lt measurable_const (hF ρ hρ))
  let A (ρ : Ω → Icc (0 : ℝ) T) (u : ℝ) (ω : Ω) : ℝ≥0∞ :=
    (B ρ).indicator (fun _ => 1) (u, ω)
  have hA (ρ) (hρ : IsOptionalTime 𝓕 ρ) : Measurable (Function.uncurry (A ρ)) :=
    measurable_const.indicator (hB ρ hρ)
  have hAbound (ρ) (hρ : IsOptionalTime 𝓕 ρ) (u : ℝ) :
      (∫⁻ ω, A ρ u ω ∂P) ≤ (Icc (0 : ℝ) (2 * δ)).indicator (fun _ => η) u := by
    by_cases hu : u ∈ Icc (0 : ℝ) (2 * δ)
    · rw [indicator_of_mem hu]
      have heq : (fun ω => A ρ u ω) =
          {ω | ε < F ρ (u, ω)}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ω
        simp only [A, B, indicator, mem_ofPred_eq, hu, true_and]
      have hset : MeasurableSet {ω : Ω | ε < F ρ (u, ω)} :=
        measurableSet_lt measurable_const
          ((hF ρ hρ).comp (measurable_const.prodMk measurable_id))
      rw [heq, lintegral_indicator_const hset, one_mul]
      exact hbound ρ hρ u hu.1 hu.2
    · have heq : (fun ω => A ρ u ω) = 0 := by
        funext ω
        simp only [A, B, indicator, mem_ofPred_eq, hu, false_and, ite_false, Pi.zero_apply]
      rw [heq, indicator_of_notMem hu]
      change (∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P) ≤ 0
      simp only [lintegral_zero, le_refl]
  let E : Set Ω := {ω | τ ω ≤ σ ω ∧ (σ ω : ℝ) - τ ω ≤ δ ∧
    2 * ε < dist (X ω (σ ω)) (X ω (τ ω))}
  have hE : MeasurableSet E := by
    have hτval := continuous_subtype_val.measurable.comp hτ.measurable
    have hσval := continuous_subtype_val.measurable.comp hσ.measurable
    have hdiff := (measurable_eval₂.comp (hX.prodMk hσ.measurable)).dist
      (measurable_eval₂.comp (hX.prodMk hτ.measurable))
    exact (measurableSet_le hτ.measurable hσ.measurable).inter
      ((measurableSet_le (hσval.sub hτval) measurable_const).inter
        (measurableSet_lt measurable_const (hdiff)))
  apply measure_le_four_mul_of_aldous_cover P hδ (hA τ hτ) (hA σ hσ) hE
    (fun ω => (σ ω : ℝ) - τ ω) ?_ (hAbound τ hτ) (hAbound σ hσ)
  intro ω hω u hu
  have hd0 : 0 ≤ (σ ω : ℝ) - τ ω := sub_nonneg.mpr hω.1
  have hv : u - ((σ ω : ℝ) - τ ω) ∈ Icc (0 : ℝ) (2 * δ) := by
    constructor <;> linarith [hu.1, hu.2, hω.2.1]
  have hu' : u ∈ Icc (0 : ℝ) (2 * δ) := ⟨hδ.le.trans hu.1, hu.2⟩
  by_cases hfirst : ε < F τ (u, ω)
  · have hmem : (u, ω) ∈ B τ := ⟨hu', hfirst⟩
    change 1 ≤ (B τ).indicator (fun _ => 1) (u, ω) + _
    rw [indicator_of_mem hmem]
    exact le_add_of_nonneg_right bot_le
  · have hsecond : ε < F σ (u - ((σ ω : ℝ) - τ ω), ω) := by
      have heq : projIcc 0 T hT ((σ ω : ℝ) + (u - ((σ ω : ℝ) - τ ω))) =
          projIcc 0 T hT ((τ ω : ℝ) + u) := by congr 1; ring
      have hfirst' : dist (X ω (projIcc 0 T hT ((τ ω : ℝ) + u))) (X ω (τ ω)) ≤ ε :=
        le_of_not_gt hfirst
      by_contra! hsecond
      change dist (X ω (projIcc 0 T hT
        ((σ ω : ℝ) + (u - ((σ ω : ℝ) - τ ω))))) (X ω (σ ω)) ≤ ε at hsecond
      rw [heq, dist_comm] at hsecond
      have htri := dist_triangle (X ω (σ ω))
        (X ω (projIcc 0 T hT ((τ ω : ℝ) + u))) (X ω (τ ω))
      linarith [hω.2.2]
    have hmem : (u - ((σ ω : ℝ) - τ ω), ω) ∈ B σ := ⟨hv, hsecond⟩
    change 1 ≤ _ + (B σ).indicator (fun _ => 1) (u - ((σ ω : ℝ) - τ ω), ω)
    rw [indicator_of_mem hmem]
    exact le_add_of_nonneg_left bot_le

/-- Aldous's sequence condition bounds every genuine short exit gap uniformly in its index.
The terminal sentinel is excluded because its gap can be arbitrarily short.

Reference: Billingsley 1999, Section 16. -/
private theorem exists_uniform_aldous_exit_gap_bound (hT : 0 < T)
    {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (𝓕 : ∀ n, Filtration (Icc (0 : ℝ) T) (m n))
    (X : ∀ n, Ω n → D T E) (hX : ∀ n, Measurable (X n))
    (hadapted : ∀ n t, Measurable[𝓕 n t] (fun ω => X n ω t))
    (hAldous : ∀ (τ : ∀ n, Ω n → Icc (0 : ℝ) T), (∀ n, IsStopTime (𝓕 n) (τ n)) →
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → Filter.Tendsto h Filter.atTop (𝓝 0) →
      ∀ ε > 0, Filter.Tendsto
        (fun n => P n {ω | ε ≤ dist
          (X n ω (projIcc 0 T hT.le (τ n ω + h n))) (X n ω (τ n ω))})
        Filter.atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ,
      P n {ω | (aldousExitTimes hT.le (X n ω) ε (k + 1) : ℝ) < T ∧
        (aldousExitTimes hT.le (X n ω) ε (k + 1) : ℝ) -
          aldousExitTimes hT.le (X n ω) ε k ≤ δ} ≤ 4 * ENNReal.ofReal η := by
  obtain ⟨d, hd, N, hbound⟩ := exists_uniform_aldous_optional_bound hT P 𝓕 X hAldous
    (show 0 < ε / 3 by positivity) hη
  refine ⟨d / 2, half_pos hd, N, fun n hn k => ?_⟩
  let τ (ω : Ω n) := aldousExitTimes hT.le (X n ω) ε k
  let σ (ω : Ω n) := aldousExitTimes hT.le (X n ω) ε (k + 1)
  have hτ : IsOptionalTime (𝓕 n) τ :=
    isOptionalTime_aldousExitTimes hT.le (𝓕 n) (X n) (hadapted n) ε k
  have hσ : IsOptionalTime (𝓕 n) σ :=
    isOptionalTime_aldousExitTimes hT.le (𝓕 n) (X n) (hadapted n) ε (k + 1)
  have hpair := measure_short_aldous_pair_le hT.le (P n) (𝓕 n) (X n) (hX n)
    τ σ hτ hσ (half_pos hd) (ε := ε / 3) (η := ENNReal.ofReal η) (by
      intro ρ hρ u hu hud
      exact hbound n hn ρ hρ u hu (by linarith))
  apply (measure_mono ?_).trans hpair
  intro ω hω
  have hinc : ε ≤ dist (X n ω (σ ω)) (X n ω (τ ω)) :=
    le_dist_aldousExitTime (X n ω) ε (τ ω) hω.1
  exact ⟨le_aldousExitTime (X n ω) ε (τ ω), hω.2, by linarith⟩



variable {T : ℝ} {E : Type*} [MetricSpace E]

/-- In a bounded nondecreasing time sequence, at least half of sufficiently many gaps are
short. This statement counts capped gaps too; probability applications exclude them separately.

Reference: Billingsley 1999, Section 16. -/
private theorem half_le_card_short_aldous_gaps (hT : 0 ≤ T) (f : D T E) (ε : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 2 * T < (K : ℝ) * δ) :
    K ≤ 2 * ((Finset.range K).filter fun k =>
      (aldousExitTimes hT f ε (k + 1) : ℝ) - aldousExitTimes hT f ε k ≤ δ).card := by
  classical
  let τ := aldousExitTimes hT f ε
  let g (k : ℕ) := (τ (k + 1) : ℝ) - τ k
  let S := (Finset.range K).filter fun k => g k ≤ δ
  let L := (Finset.range K).filter fun k => ¬ g k ≤ δ
  have hg (k) : 0 ≤ g k := sub_nonneg.mpr (le_aldousExitTime f ε _)
  have htel (N : ℕ) : ∑ k ∈ Finset.range N, g k = (τ N : ℝ) - τ 0 := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; dsimp [g]; ring
  have hlong : (L.card : ℝ) * δ ≤ T := by
    calc
      (L.card : ℝ) * δ = ∑ _k ∈ L, δ := by simp
      _ ≤ ∑ k ∈ L, g k := Finset.sum_le_sum fun k hk =>
        (lt_of_not_ge (Finset.mem_filter.mp hk).2).le
      _ ≤ ∑ k ∈ Finset.range K, g k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hg k)
      _ = (τ K : ℝ) := by rw [htel]; simp [τ, aldousExitTimes]
      _ ≤ T := (τ K).2.2
  have hcard : (S.card : ℝ) + (L.card : ℝ) = K := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s := Finset.range K) (fun k => g k ≤ δ)).trans (Finset.card_range K)
  have hhalf : (K : ℝ) ≤ 2 * S.card := by nlinarith
  exact_mod_cast hhalf

open Classical in
/-- If an event forces membership in at least half of a finite family of events, each of
measure at most `η`, its measure is at most `2 * η`.

Reference: Billingsley 1999, Section 16. -/
private theorem measure_le_two_mul_of_half_cover {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (P : Measure Ω) {E : Set Ω} (hE : MeasurableSet E)
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) {η : ℝ≥0∞}
    (hprob : ∀ i, P (A i) ≤ η)
    (hcount : ∀ ω ∈ E,
      Fintype.card ι ≤ 2 * (Finset.univ.filter fun i => ω ∈ A i).card) : P E ≤ 2 * η := by
  classical
  let c : ℝ≥0∞ := Fintype.card ι
  have hpoint (ω) : c * E.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
      2 * ∑ i, (A i).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, mul_one]
      have hsum : (∑ i, (A i).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
          ((Finset.univ.filter fun i => ω ∈ A i).card : ℝ≥0∞) := by
        simp only [indicator_apply, Finset.sum_boole]
      rw [hsum]
      dsimp [c]
      exact_mod_cast hcount ω hω
    · simp only [indicator_of_notMem hω, mul_zero, zero_le]
  have hsum_meas : Measurable (fun ω => ∑ i, (A i).indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hA i))
  have hint := lintegral_mono (μ := P) hpoint
  rw [lintegral_const_mul c (measurable_const.indicator hE),
    lintegral_indicator_const hE, one_mul,
    lintegral_const_mul 2 hsum_meas,
    lintegral_finsetSum Finset.univ (fun i _ => measurable_const.indicator (hA i))] at hint
  simp only [lintegral_indicator_const, hA, one_mul] at hint
  have hsum : ∑ i, P (A i) ≤ c * η := by
    calc
      ∑ i, P (A i) ≤ ∑ _i : ι, η := Finset.sum_le_sum fun i _ => hprob i
      _ = c * η := by simp [c]
  have htotal : c * P E ≤ c * (2 * η) := by
    calc
      c * P E ≤ 2 * ∑ i, P (A i) := hint
      _ ≤ 2 * (c * η) := by gcongr
      _ = c * (2 * η) := by ring
  have hcancel : c⁻¹ * (c * P E) ≤ c⁻¹ * (c * (2 * η)) := by gcongr 1
  have hc : c ≠ 0 := by simp [c, Fintype.card_ne_zero]
  have hctop : c ≠ ⊤ := by simp [c]
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc hctop, one_mul] using hcancel

/-- Uniform bounds on individual genuine short gaps bound the tail of the number of exits.

Reference: Billingsley 1999, Section 16. -/
private theorem measure_aldousExitTimes_lt_terminal_le {Ω : Type*} [m : MeasurableSpace Ω]
    (hT : 0 ≤ T) (P : Measure Ω) (𝓕 : Filtration (Icc (0 : ℝ) T) m)
    (X : Ω → D T E) [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E]
    (hadapted : ∀ t, Measurable[𝓕 t] (fun ω => X ω t)) (ε : ℝ)
    {δ : ℝ} {η : ℝ≥0∞} (hδ : 0 < δ) {K : ℕ}
    (hK : 2 * T < (K : ℝ) * δ)
    (hgap : ∀ k, P {ω | (aldousExitTimes hT (X ω) ε (k + 1) : ℝ) < T ∧
      (aldousExitTimes hT (X ω) ε (k + 1) : ℝ) -
        aldousExitTimes hT (X ω) ε k ≤ δ} ≤ η) :
    P {ω | (aldousExitTimes hT (X ω) ε K : ℝ) < T} ≤ 2 * η := by
  classical
  let τ (k : ℕ) (ω : Ω) := aldousExitTimes hT (X ω) ε k
  have hm (k) : Measurable (τ k) :=
    (isOptionalTime_aldousExitTimes hT 𝓕 X hadapted ε k).measurable
  have hmv (k) : Measurable (fun ω => (τ k ω : ℝ)) :=
    continuous_subtype_val.measurable.comp (hm k)
  let E : Set Ω := {ω | (τ K ω : ℝ) < T}
  let A (i : Fin K) : Set Ω := {ω | (τ (i + 1) ω : ℝ) < T ∧
    (τ (i + 1) ω : ℝ) - τ i ω ≤ δ}
  have hKpos : 0 < K := by
    by_contra! hz
    have : K = 0 := Nat.eq_zero_of_le_zero hz
    subst K
    simp only [Nat.cast_zero, zero_mul] at hK
    linarith
  let : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
  apply measure_le_two_mul_of_half_cover (ι := Fin K) P (E := E) (η := η)
    (measurableSet_lt (hmv K) measurable_const) A
    (fun i => (measurableSet_lt (hmv (i + 1)) measurable_const).inter
      (measurableSet_le ((hmv (i + 1)).sub (hmv i)) measurable_const))
    (fun i => hgap i)
  intro ω hω
  have hgenuine (i : Fin K) : (τ (i + 1) ω : ℝ) < T := by
    have hle : (τ (i + 1) ω : ℝ) ≤ (τ K ω : ℝ) :=
      (monotone_aldousExitTimes hT (X ω) ε) (show i.val + 1 ≤ K from i.isLt)
    exact hle.trans_lt hω
  have hcard : (Finset.univ.filter fun i : Fin K => ω ∈ A i).card =
      ((Finset.range K).filter fun k => (τ (k + 1) ω : ℝ) - τ k ω ≤ δ).card := by
    have hsum := Fin.sum_univ_eq_sum_range
      (fun k => if (τ (k + 1) ω : ℝ) - τ k ω ≤ δ then (1 : ℕ) else 0) K
    simp only [Finset.sum_boole] at hsum
    convert hsum using 1
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, mem_ofPred_eq,
      hgenuine i]
  have hhalf : K ≤ 2 * ((Finset.range K).filter fun k =>
      (τ (k + 1) ω : ℝ) - τ k ω ≤ δ).card :=
    half_le_card_short_aldous_gaps hT (X ω) ε hδ hK
  have htarget : K ≤ 2 * (Finset.univ.filter fun i : Fin K => ω ∈ A i).card :=
    hhalf.trans_eq (congrArg (fun j : ℕ => 2 * j) hcard.symm)
  convert htarget using 1
  · exact Fintype.card_fin K
  · congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]



variable {T : ℝ} {E : Type*} [MetricSpace E]

/-- Separated interior cuts and a controlled terminal window give a valid modulus partition,
even if the final gap is short.

Reference: Billingsley 1999, Section 16. -/
private theorem cadlagModulus_le_of_terminal_merge (f : D T E) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hδT : 4 * δ < T)
    (τ : ℕ → ℝ) (L : ℕ) (hτ0 : τ 0 = 0) (hτT : τ (L + 1) = T)
    (hτlt : ∀ j ≤ L, τ j < T)
    (hgap : ∀ j < L, 2 * δ < τ (j + 1) - τ j)
    (hosc : ∀ j ≤ L, ∀ s u : Icc (0 : ℝ) T,
      τ j ≤ s → (s : ℝ) < τ (j + 1) → τ j ≤ u → (u : ℝ) < τ (j + 1) →
        dist (f s) (f u) ≤ 2 * ε)
    (hterm : ∀ t : Icc (0 : ℝ) T, T - 2 * δ ≤ t →
      dist (f t) (f ⟨T - 2 * δ, by constructor <;> linarith⟩) ≤ ε) :
    cadlagModulus f δ ≤ 4 * ε := by
  classical
  let K := if 0 < L ∧ T - τ L ≤ δ then L - 1 else L
  have hcases : K = L ∧ δ < T - τ L ∨
      K = 0 ∧ L = 0 ∨ 0 < L ∧ K + 1 = L ∧ T - τ L ≤ δ := by
    by_cases hL : 0 < L
    · by_cases ht : T - τ L ≤ δ
      · right; right
        exact ⟨hL, by dsimp [K]; simp only [hL, ht, and_self, ite_true]; omega, ht⟩
      · left
        exact ⟨by simp only [K, hL, ht, and_false, ite_false], lt_of_not_ge ht⟩
    · right; left
      have hL0 : L = 0 := Nat.eq_zero_of_not_pos hL
      exact ⟨by simp [K, hL0], hL0⟩
  have hKL : K ≤ L := by rcases hcases with h | h | h <;> omega
  let p (i : Fin (K + 2)) : ℝ := if i.val = K + 1 then T else τ i
  have hp0 : p 0 = 0 := by simp [p, hτ0]
  have hpT : p (Fin.last (K + 1)) = T := by simp [p]
  have hpleft (i : Fin (K + 1)) : p i.castSucc = τ i := by
    simp only [p, Fin.val_castSucc, ite_eq_right (by omega : i.val ≠ K + 1)]
  have hpright (i : Fin (K + 1)) : p i.succ = if i.val = K then T else τ (i + 1) := by
    simp only [p, Fin.val_succ, Nat.add_right_cancel_iff]
  have hpstep (i : Fin (K + 1)) : δ < p i.succ - p i.castSucc := by
    rw [hpleft, hpright]
    by_cases hi : i.val = K
    · rw [ite_eq_left hi, hi]
      rcases hcases with h | h | h
      · simpa only [h.1] using h.2
      · simp only [h.1, hτ0]
        linarith
      · have hg := hgap K (by omega)
        rw [h.2.1] at hg
        have hlast := hτlt L le_rfl
        linarith
    · rw [ite_eq_right hi]
      have hg := hgap i (by omega)
      linarith
  have hpmono : StrictMono p := Fin.strictMono_iff_lt_succ.mpr (fun i => by
    have hg := hpstep i
    linarith)
  apply cadlagModulus_le_of_partition f (by positivity) p hp0 hpT hpmono hpstep
  intro i s u hs hs' hu hu'
  rw [hpleft] at hs hu
  rw [hpright] at hs' hu'
  by_cases hi : i.val = K
  · rw [ite_eq_left hi] at hs' hu'
    rcases hcases with h | h | h
    · rw [hi, h.1] at hs hu
      exact (hosc L le_rfl s u hs (hs'.trans_eq hτT.symm)
        hu (hu'.trans_eq hτT.symm)).trans (by linarith)
    · have hi0 : i.val = 0 := by omega
      rw [hi0] at hs hu
      have hτ1 : τ 1 = T := by simpa only [h.2] using hτT
      exact (hosc 0 (by omega) s u hs (hs'.trans_eq hτ1.symm)
        hu (hu'.trans_eq hτ1.symm)).trans (by linarith)
    · have hiL : i.val + 1 = L := by omega
      let q : Icc (0 : ℝ) T := ⟨T - 2 * δ, by constructor <;> linarith⟩
      have hqhi : (q : ℝ) < τ L := by dsimp [q]; linarith [h.2.2]
      have hqlo : τ i ≤ q := by
        have hg := hgap i (by omega)
        rw [hiL] at hg
        have hlast := hτlt L le_rfl
        dsimp [q]
        linarith
      have hpoint (v : Icc (0 : ℝ) T) (hv : τ i ≤ v) : dist (f v) (f q) ≤ 2 * ε := by
        by_cases hvL : (v : ℝ) < τ L
        · have hqhi' : (q : ℝ) < τ (i.val + 1) := by rwa [hiL]
          have hvL' : (v : ℝ) < τ (i.val + 1) := by rwa [hiL]
          exact hosc i (by omega) v q hv hvL' hqlo hqhi'
        · have hvq : T - 2 * δ ≤ v := by dsimp [q] at hqhi; linarith
          exact (hterm v hvq).trans (by linarith)
      have hsbound := hpoint s hs
      have hubound := hpoint u hu
      have htri := dist_triangle (f s) (f q) (f u)
      rw [dist_comm (f q)] at htri
      linarith
  · rw [ite_eq_right hi] at hs' hu'
    exact (hosc i (by omega) s u hs hs' hu hu').trans (by linarith)

/-- Genuine exit gaps suffice for a modulus bound once the terminal window is controlled.

Reference: Billingsley 1999, Section 16. -/
private theorem cadlagModulus_le_of_aldous_gaps (hT : 0 < T) (f : D T E) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hδT : 4 * δ < T) (K : ℕ)
    (hstop : (aldousExitTimes hT.le f ε K : ℝ) = T)
    (hgap : ∀ j < K, (aldousExitTimes hT.le f ε (j + 1) : ℝ) < T →
      2 * δ < (aldousExitTimes hT.le f ε (j + 1) : ℝ) - aldousExitTimes hT.le f ε j)
    (hterm : ∀ t : Icc (0 : ℝ) T, T - 2 * δ ≤ t →
      dist (f t) (f ⟨T - 2 * δ, by constructor <;> linarith⟩) ≤ ε) :
    cadlagModulus f δ ≤ 4 * ε := by
  let τ := aldousExitTimes hT.le f ε
  have hex : ∃ j, (τ j : ℝ) = T := ⟨K, hstop⟩
  let N := Nat.find hex
  have hNT : (τ N : ℝ) = T := Nat.find_spec hex
  have hNK : N ≤ K := Nat.find_le hstop
  have hbefore (j : ℕ) (hj : j < N) : (τ j : ℝ) < T :=
    lt_of_le_of_ne (τ j).2.2 (Nat.find_min hex hj)
  have hNpos : 0 < N := by
    by_contra! hz
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero hz
    have : (0 : ℝ) = T := by simpa only [hN0, τ, aldousExitTimes] using hNT
    linarith
  let L := N - 1
  have hLN : L + 1 = N := Nat.sub_add_cancel hNpos
  apply cadlagModulus_le_of_terminal_merge f hε hδ hδT (fun j => (τ j : ℝ)) L
    rfl (by simpa only [hLN] using hNT) (fun j hj => hbefore j (by omega))
    (fun j hj => hgap j (by omega) (hbefore (j + 1) (by omega))) ?_ hterm
  intro j _ s u hs hs' hu hu'
  have hsbound : dist (f s) (f (τ j)) ≤ ε :=
    dist_le_before_aldousExitTime f hε hs hs'
  have hubound : dist (f u) (f (τ j)) ≤ ε :=
    dist_le_before_aldousExitTime f hε hu hu'
  have htri := dist_triangle (f s) (f (τ j)) (f u)
  rw [dist_comm (f (τ j))] at htri
  linarith



variable {T : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace.SeparableSpace E]

/-- Uniform Aldous increment bounds control oscillation in a deterministic terminal window.

Reference: Billingsley 1999, Section 16. -/
private theorem measure_aldous_terminal_oscillation_le {Ω : Type*} [m : MeasurableSpace Ω]
    (hT : 0 ≤ T) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration (Icc (0 : ℝ) T) m) (X : Ω → D T E) (hX : Measurable X)
    (hadapted : ∀ t, Measurable[𝓕 t] (fun ω => X ω t))
    (a : Icc (0 : ℝ) T) {ε δ : ℝ} {η : ℝ≥0∞} (hε : 0 < ε) (hδ : 0 < δ)
    (hwindow : T - a ≤ δ)
    (hbound : ∀ ρ : Ω → Icc (0 : ℝ) T, IsOptionalTime 𝓕 ρ →
      ∀ u : ℝ, 0 ≤ u → u ≤ 2 * δ →
        P {ω | ε / 3 < dist (X ω (projIcc 0 T hT (ρ ω + u))) (X ω (ρ ω))} ≤ η) :
    P {ω | ∃ t : Icc (0 : ℝ) T, a ≤ t ∧ ε < dist (X ω t) (X ω a)} ≤ 4 * η := by
  let τ : Ω → Icc (0 : ℝ) T := fun _ => a
  let σ (ω : Ω) := aldousExitTime (X ω) ε a
  have hτ : IsOptionalTime 𝓕 τ := by
    intro t
    change MeasurableSet[𝓕 t] {ω : Ω | a < t}
    exact MeasurableSet.const _
  have hσ : IsOptionalTime 𝓕 σ :=
    MetricAldousModulusAux.IsOptionalTime.aldousExitTime hτ X hadapted ε
  have hpair := measure_short_aldous_pair_le hT P 𝓕 X hX τ σ hτ hσ hδ hbound
  apply (measure_mono ?_).trans hpair
  intro ω hω
  have hinc : ε ≤ dist (X ω (σ ω)) (X ω a) :=
    le_dist_aldousExitTime_of_exists (X ω) hε.le a hω
  refine ⟨le_aldousExitTime (X ω) ε a, ?_, by dsimp [τ]; linarith⟩
  have hσT := (σ ω).2.2
  dsimp [τ]
  linarith



variable {T : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace.SeparableSpace E]

/-- Aldous's sequence condition controls the càdlàg modulus, uniformly for large indices.

Reference: Billingsley 1999, Section 16. -/
private theorem metric_aldous_modulus_aux (hT : 0 < T)
    {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (𝓕 : ∀ n, Filtration (Icc (0 : ℝ) T) (m n))
    (X : ∀ n, Ω n → D T E) (hX : ∀ n, Measurable (X n))
    (hadapted : ∀ n t, Measurable[𝓕 n t] (fun ω => X n ω t))
    (hAldous : ∀ (τ : ∀ n, Ω n → Icc (0 : ℝ) T), (∀ n, IsStopTime (𝓕 n) (τ n)) →
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → Tendsto h atTop (𝓝 0) →
      ∀ ε > 0, Tendsto
        (fun n => P n {ω | ε ≤ dist
          (X n ω (projIcc 0 T hT.le (τ n ω + h n))) (X n ω (τ n ω))})
        atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < T ∧ ∃ N : ℕ, ∀ n ≥ N,
      P n {ω | 4 * ε < cadlagModulus (X n ω) δ} ≤ 16 * ENNReal.ofReal η := by
  classical
  obtain ⟨d₀, hd₀, N₀, hbase⟩ := exists_uniform_aldous_exit_gap_bound
    hT P 𝓕 X hX hadapted hAldous hε hη
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * T / d₀)
  have hK' : 2 * T < (K : ℝ) * d₀ := (div_lt_iff₀ hd₀).mp hK
  have hden : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨d₁, hd₁, N₁, hsmall⟩ := exists_uniform_aldous_exit_gap_bound
    hT P 𝓕 X hX hadapted hAldous hε (div_pos hη hden)
  obtain ⟨d₂, hd₂, N₂, hoptional⟩ := exists_uniform_aldous_optional_bound
    hT P 𝓕 X hAldous (show 0 < ε / 3 by positivity) hη
  let δ := min (T / 8) (min (d₁ / 2) (d₂ / 4))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδT : 4 * δ < T := by
    have hle : δ ≤ T / 8 := min_le_left _ _
    linarith
  have hδ₁ : 2 * δ ≤ d₁ := by
    have hle : δ ≤ d₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ₂ : 4 * δ ≤ d₂ := by
    have hle : δ ≤ d₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let a : Icc (0 : ℝ) T := ⟨T - 2 * δ, by constructor <;> linarith⟩
  refine ⟨δ, hδ, by linarith, max N₀ (max N₁ N₂), fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  let τ (j : ℕ) (ω : Ω n) := aldousExitTimes hT.le (X n ω) ε j
  let A : Set (Ω n) := {ω | (τ K ω : ℝ) < T}
  let B (i : Fin K) : Set (Ω n) := {ω | (τ (i + 1) ω : ℝ) < T ∧
    (τ (i + 1) ω : ℝ) - τ i ω ≤ d₁}
  let C : Set (Ω n) := {ω | ∃ t : Icc (0 : ℝ) T, a ≤ t ∧ ε < dist (X n ω t) (X n ω a)}
  have hA : P n A ≤ 8 * ENNReal.ofReal η := by
    have h := measure_aldousExitTimes_lt_terminal_le hT.le (P n) (𝓕 n) (X n)
      (hadapted n) ε hd₀ hK' (hbase n hn₀)
    convert h using 1; ring
  have hB : P n (⋃ i, B i) ≤ 4 * ENNReal.ofReal η := by
    have hreal : (K : ℝ) * (4 * (η / (K + 1))) ≤ 4 * η := by
      have hc : ((K : ℝ) + 1) * (η / (K + 1)) = η := by field_simp
      have hq : 0 ≤ η / (K + 1) := (div_pos hη hden).le
      nlinarith
    calc
      P n (⋃ i, B i) ≤ ∑ i, P n (B i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin K, 4 * ENNReal.ofReal (η / (K + 1)) :=
        Finset.sum_le_sum fun i _ => hsmall n hn₁ i
      _ = ENNReal.ofReal ((K : ℝ) * (4 * (η / (K + 1)))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ ≤ ENNReal.ofReal (4 * η) := ENNReal.ofReal_le_ofReal hreal
      _ = 4 * ENNReal.ofReal η := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hC : P n C ≤ 4 * ENNReal.ofReal η :=
    measure_aldous_terminal_oscillation_le hT.le (P n) (𝓕 n) (X n) (hX n)
      (hadapted n) a hε (show 0 < 2 * δ by positivity)
      (by dsimp [a]; linarith) (by
        intro ρ hρ u hu hud
        exact hoptional n hn₂ ρ hρ u hu (by linarith))
  have hsub : {ω | 4 * ε < cadlagModulus (X n ω) δ} ⊆ A ∪ ((⋃ i, B i) ∪ C) := by
    intro ω hω
    by_contra hbad
    have hnotA : ω ∉ A := fun h => hbad (Or.inl h)
    have hnotB : ∀ i, ω ∉ B i := fun i h => hbad (Or.inr (Or.inl (mem_iUnion.mpr ⟨i, h⟩)))
    have hnotC : ω ∉ C := fun h => hbad (Or.inr (Or.inr h))
    have hstop : (τ K ω : ℝ) = T := le_antisymm (τ K ω).2.2 (le_of_not_gt hnotA)
    have hmod := cadlagModulus_le_of_aldous_gaps hT (X n ω) hε.le hδ hδT K hstop
      (by
        intro j hj hterminal
        have hnot : ¬ ((τ (j + 1) ω : ℝ) - τ j ω ≤ d₁) :=
          fun h => hnotB ⟨j, hj⟩ ⟨hterminal, h⟩
        exact hδ₁.trans_lt (lt_of_not_ge hnot))
      (by
        intro t ht
        exact le_of_not_gt (fun h => hnotC ⟨t, ht, h⟩))
    exact (not_lt_of_ge hmod) hω
  calc
    P n {ω | 4 * ε < cadlagModulus (X n ω) δ} ≤ P n (A ∪ ((⋃ i, B i) ∪ C)) :=
      measure_mono hsub
    _ ≤ P n A + (P n (⋃ i, B i) + P n C) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ 8 * ENNReal.ofReal η + (4 * ENNReal.ofReal η + 4 * ENNReal.ofReal η) :=
      add_le_add hA (add_le_add hB hC)
    _ = 16 * ENNReal.ofReal η := by ring

end BGW.Skorokhod.MetricAldousModulusAux
