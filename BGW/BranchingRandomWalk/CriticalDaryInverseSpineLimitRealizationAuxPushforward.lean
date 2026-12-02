/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitReverseCoordinates
import Mathlib.Topology.Instances.ENNReal.ENatENNReal
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Countable witnesses for the sample properties on the pushforward law -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

private abbrev Sample := CriticalHighBarrierInverseSpineSample

private def counting (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (μ : Measure ℝ) : Prop :=
  ∀ A : Set ℝ, MeasurableSet A → (∃ n : ℕ, μ A = (n : ℝ≥0∞)) ∨ μ A = ⊤

private theorem mem_count_range (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (x : ℝ≥0∞) :
    x ∈ Set.range ENat.toENNReal ↔ (∃ n : ℕ, x = (n : ℝ≥0∞)) ∨ x = ⊤ := by
  constructor
  · rintro ⟨m, rfl⟩
    induction m using ENat.recTopCoe with
    | top => exact Or.inr rfl
    | coe n => exact Or.inl ⟨n, rfl⟩
  · rintro (⟨n, rfl⟩ | rfl)
    · exact ⟨(n : ℕ∞), rfl⟩
    · exact ⟨⊤, rfl⟩

private theorem tsum_mem_count_range (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (f : ℕ → ℝ≥0∞)
    (hf : ∀ n, f n ∈ Set.range ENat.toENNReal) :
    ∑' n, f n ∈ Set.range ENat.toENNReal := by
  apply ENat.isClosedEmbedding_toENNReal.isClosed_range.mem_of_tendsto
    ENNReal.summable.hasSum.tendsto_sum_nat
  filter_upwards [] with N
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hf N
    exact ⟨a + b, by rw [Finset.sum_range_succ, ENat.toENNReal_add, ha, hb]⟩

private theorem measurableSet_finite_counting (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) :
    MeasurableSet {μ : Measure ℝ | μ Set.univ < ⊤ ∧ counting _d₀ _hd₀ μ} := by
  let R := Set.range ENat.toENNReal
  have heq : {μ : Measure ℝ | μ Set.univ < ⊤ ∧ counting _d₀ _hd₀ μ} =
      {μ | μ Set.univ < ⊤ ∧ μ Set.univ ∈ R ∧
        ∀ q r : ℚ, μ (Set.Icc (q : ℝ) (r : ℝ)) ∈ R} := by
    ext μ
    constructor
    · rintro ⟨hμ, h⟩
      exact ⟨hμ, (mem_count_range _d₀ _hd₀ _).2 (h _ .univ),
        fun _ _ => (mem_count_range _d₀ _hd₀ _).2 (h _ measurableSet_Icc)⟩
    · rintro ⟨hμ, hu, hI⟩
      let : IsFiniteMeasure μ := ⟨hμ⟩
      refine ⟨hμ, fun A hA => (mem_count_range _d₀ _hd₀ _).1 ?_⟩
      induction A, hA using MeasurableSpace.induction_on_inter
        (BorelSpace.measurable_eq.trans Rat.denseRange_cast.borel_eq_generateFrom_Icc_mem)
        (isPiSystem_Icc_mem (Set.range ((↑) : ℚ → ℝ)) (Set.range ((↑) : ℚ → ℝ))) with
      | empty => exact ⟨0, by simp⟩
      | basic s hs =>
        rcases hs with ⟨_, ⟨q, rfl⟩, _, ⟨r, rfl⟩, _, rfl⟩
        exact hI q r
      | compl A hA ih =>
        obtain ⟨m, hm⟩ := ih
        obtain ⟨n, hn⟩ := hu
        exact ⟨n - m, by rw [measure_compl hA (measure_ne_top _ _), ENat.toENNReal_sub, hn, hm]⟩
      | iUnion f hd hm ih =>
        rw [measure_iUnion hd hm]
        exact tsum_mem_count_range _d₀ _hd₀ _ ih
  rw [heq]
  have hm := ENat.isClosedEmbedding_toENNReal.isClosed_range.measurableSet
  refine (measurableSet_lt (Measure.measurable_coe .univ) measurable_const).inter
    ((hm.preimage (Measure.measurable_coe .univ)).inter ?_)
  change MeasurableSet {μ : Measure ℝ | ∀ q r : ℚ, μ (Set.Icc (q : ℝ) r) ∈ R}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun q : ℚ => MeasurableSet.iInter fun r : ℚ =>
    hm.preimage (Measure.measurable_coe (measurableSet_Icc (a := (q : ℝ)) (b := (r : ℝ))))

private def sameMasses (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (μ ν : Measure ℝ) : Prop :=
  μ Set.univ = ν Set.univ ∧ ∀ q r : ℚ, μ (Set.Icc (q : ℝ) (r : ℝ)) = ν (Set.Icc q r)

private theorem sameMasses_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {μ ν : Measure ℝ} [IsFiniteMeasure μ] :
    sameMasses _d₀ _hd₀ μ ν ↔ μ = ν := by
  constructor
  · rintro ⟨hu, hI⟩
    refine ext_of_generate_finite _
      (BorelSpace.measurable_eq.trans Rat.denseRange_cast.borel_eq_generateFrom_Icc_mem)
      (isPiSystem_Icc_mem (Set.range ((↑) : ℚ → ℝ)) (Set.range ((↑) : ℚ → ℝ))) ?_ hu
    rintro _ ⟨_, ⟨q, rfl⟩, _, ⟨r, rfl⟩, _, rfl⟩
    exact hI q r
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩

/-- The increasing integer masses eventually reach the finite full mass. Domination then
identifies the measures on every Borel set at once. -/
private theorem eventually_eq_full (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : Sample) [IsFiniteMeasure p.1.1]
    (hf : counting _d₀ _hd₀ p.1.1)
    (hg : ∀ c : ℝ, 1 ≤ c → counting _d₀ _hd₀ (p.1.2.1 c) ∧ p.1.2.1 c ≤ p.1.1)
    (hex : Tendsto (fun c : ℝ => p.1.2.1 c Set.univ) atTop (𝓝 (p.1.1 Set.univ))) :
    ∀ᶠ c : ℝ in atTop, p.1.2.1 c = p.1.1 := by
  obtain ⟨n, hn⟩ := (hf _ .univ).resolve_right (measure_ne_top _ _)
  rw [hn] at hex
  have hmass : ∀ᶠ c : ℝ in atTop, p.1.2.1 c Set.univ = (n : ℝ≥0∞) := by
    cases n with
    | zero =>
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
      exact le_antisymm (((hg c hc).2 _).trans hn.le) (by simp)
    | succ n =>
      have hlt : (n : ℝ≥0∞) < (n.succ : ℝ≥0∞) := by exact_mod_cast n.lt_succ_self
      filter_upwards [hex.eventually (Ioi_mem_nhds hlt), eventually_ge_atTop (1 : ℝ)] with c hgt hc
      have hle := ((hg c hc).2 Set.univ).trans hn.le
      obtain ⟨m, hm⟩ := ((hg c hc).1 _ .univ).resolve_right
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle)
      change (n : ℝ≥0∞) < p.1.2.1 c Set.univ at hgt
      rw [hm] at hgt hle ⊢
      exact_mod_cast le_antisymm (Nat.cast_le.mp hle) (Nat.succ_le_of_lt (Nat.cast_lt.mp hgt))
  filter_upwards [hmass, eventually_ge_atTop (1 : ℝ)] with c he hc
  let : IsFiniteMeasure (p.1.2.1 c) := ⟨((hg c hc).2 _).trans_lt (measure_lt_top _ _)⟩
  exact Measure.eq_of_le_of_measure_univ_eq (hg c hc).2 (he.trans hn.symm)

private theorem measurable_good_coordinate (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (c : ℝ) : Measurable (fun p :
  Sample => p.1.2.1 c) :=
  (measurable_pi_apply c).comp (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))

/-- Only integer parameters and rational intervals are tested in this sample event. -/
private def cofinalAgreement (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : Sample) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → sameMasses _d₀ _hd₀ p.1.1 (p.1.2.1 n)

private theorem measurableSet_cofinalAgreement (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : MeasurableSet {p |
  cofinalAgreement _d₀ _hd₀ p} := by
  have hm (n : ℕ) : MeasurableSet {p : Sample | sameMasses _d₀ _hd₀ p.1.1 (p.1.2.1 n)} := by
    have he (s : Set ℝ) (hs : MeasurableSet s) : MeasurableSet
        {p : Sample | p.1.1 s = p.1.2.1 n s} :=
      measurableSet_eq_fun ((Measure.measurable_coe hs).comp (measurable_fst.comp measurable_fst))
        ((Measure.measurable_coe hs).comp (measurable_good_coordinate _d₀ _hd₀ n))
    refine (he _ .univ).inter ?_
    change MeasurableSet {p : Sample | ∀ q r : ℚ,
      p.1.1 (Set.Icc (q : ℝ) r) = p.1.2.1 n (Set.Icc q r)}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun q : ℚ => MeasurableSet.iInter fun r : ℚ =>
      he _ (measurableSet_Icc (a := (q : ℝ)) (b := (r : ℝ)))
  simp only [cofinalAgreement, Set.ofPred_exists, Set.ofPred_forall]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => hm n

private theorem cofinalAgreement_consequences (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (p : Sample)
  [IsFiniteMeasure
  p.1.1]
    (h : cofinalAgreement _d₀ _hd₀ p) :
    (∀ c : ℝ, 1 ≤ c → p.1.2.1 c ≤ p.1.1) ∧
      ∀ᶠ c : ℝ in atTop, p.1.2.1 c = p.1.1 := by
  obtain ⟨N, hN⟩ := h
  have hdom (c : ℝ) (hc : 1 ≤ c) : p.1.2.1 c ≤ p.1.1 := by
    obtain ⟨m, hm⟩ := exists_nat_ge c
    let n := max m N
    have he := (sameMasses_iff _d₀ _hd₀).mp (hN n (le_max_right _ _))
    exact (p.1.2.2 c n hc (hm.trans (by exact_mod_cast le_max_left m N))).trans he.ge
  refine ⟨hdom, ?_⟩
  let n := max N 1
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_max_right N 1
  have he := (sameMasses_iff _d₀ _hd₀).mp (hN n (le_max_left _ _))
  filter_upwards [eventually_ge_atTop (n : ℝ)] with c hc
  exact le_antisymm (hdom c (h1.trans hc)) (he.le.trans (p.1.2.2 n c h1 hc))

private def sampleProperties (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (Q : Measure Sample) (g : ℝ → ℝ) : Prop :=
  (∀ᵐ p ∂Q, p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 ∧ counting _d₀ _hd₀ p.1.1 ∧
    (∀ c : ℝ, 1 ≤ c → p.1.2.1 c (Set.Iic 0) = 0 ∧ p.1.2.1 c ≤ p.1.1) ∧
    (∀ A : Set ℝ, MeasurableSet A →
      Tendsto (fun c : ℝ => p.1.2.1 c A) atTop (𝓝 (p.1.1 A))) ∧
    0 < p.2 ∧ Integrable g p.1.1 ∧ p.2 = ∫ y, g y ∂p.1.1) ∧
    ∀ c : ℝ, 1 ≤ c → ∀ᵐ p ∂Q, counting _d₀ _hd₀ (p.1.2.1 c)

private theorem sampleProperties_map (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {Ω : Type*} [MeasurableSpace Ω] (P :
  Measure Ω)
    (S : Ω → Sample) (hS : Measurable S) (g : ℝ → ℝ) (hg : Measurable g)
    (hn : ∀ y, 0 ≤ g y)
    (hs : ∀ᵐ ω ∂P, let p := S ω
      IsFiniteMeasure p.1.1 ∧ p.1.1 (Set.Iic 0) = 0 ∧ counting _d₀ _hd₀ p.1.1 ∧
      (∀ c : ℝ, 1 ≤ c → counting _d₀ _hd₀ (p.1.2.1 c) ∧ p.1.2.1 c ≤ p.1.1) ∧
      Tendsto (fun c : ℝ => p.1.2.1 c Set.univ) atTop (𝓝 (p.1.1 Set.univ)) ∧
      0 < p.2 ∧ Integrable g p.1.1 ∧ p.2 = ∫ y, g y ∂p.1.1) :
    sampleProperties _d₀ _hd₀ (P.map S) g := by
  let m (p : Sample) := ∫⁻ y, ENNReal.ofReal (g y) ∂p.1.1
  have hμ : Measurable (fun p : Sample => p.1.1) := measurable_fst.comp measurable_fst
  have hm : Measurable m := (Measure.measurable_lintegral hg.ennreal_ofReal).comp hμ
  have hcount : ∀ᵐ p ∂P.map S, p.1.1 Set.univ < ⊤ ∧ counting _d₀ _hd₀ p.1.1 := by
    apply (ae_map_iff hS.aemeasurable ((measurableSet_finite_counting _d₀ _hd₀).preimage hμ)).2
    exact hs.mono fun _ h => ⟨h.1.measure_univ_lt_top, h.2.2.1⟩
  have hsupp : ∀ᵐ p ∂P.map S, p.1.1 (Set.Iic 0) = 0 := by
    apply (ae_map_iff hS.aemeasurable (measurableSet_eq_fun
      ((Measure.measurable_coe measurableSet_Iic).comp hμ) measurable_const)).2
    exact hs.mono fun _ h => h.2.1
  have hco : ∀ᵐ p ∂P.map S, cofinalAgreement _d₀ _hd₀ p := by
    apply (ae_map_iff hS.aemeasurable (measurableSet_cofinalAgreement _d₀ _hd₀)).2
    filter_upwards [hs] with ω h
    let := h.1
    have he := eventually_eq_full _d₀ _hd₀ (S ω) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually he)
    exact ⟨N, fun n hn => (sameMasses_iff _d₀ _hd₀).mpr (hN n hn).symm⟩
  have hnonneg (μ : Measure ℝ) : ∀ᵐ y ∂μ, 0 ≤ g y := ae_of_all μ hn
  have hmass : ∀ᵐ p ∂P.map S, 0 < p.2 ∧ m p < ⊤ ∧ p.2 = (m p).toReal := by
    apply (ae_map_iff hS.aemeasurable ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt hm measurable_const).inter
        (measurableSet_eq_fun measurable_snd hm.ennreal_toReal)))).2
    filter_upwards [hs] with ω h
    obtain ⟨hp, hi, he⟩ := h.2.2.2.2.2
    exact ⟨hp, (hasFiniteIntegral_iff_ofReal (hnonneg _)).mp hi.hasFiniteIntegral,
      he.trans (integral_eq_lintegral_of_nonneg_ae (hnonneg _) hg.aestronglyMeasurable)⟩
  constructor
  · filter_upwards [hcount, hsupp, hco, hmass] with p hf h0 hc hm'
    let : IsFiniteMeasure p.1.1 := ⟨hf.1⟩
    obtain ⟨hdom, he⟩ := cofinalAgreement_consequences _d₀ _hd₀ p hc
    refine ⟨h0, inferInstance, hf.2, fun c hc => ⟨?_, hdom c hc⟩, fun A _ => ?_, hm'.1,
      ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hnonneg _)).mpr hm'.2.1⟩, ?_⟩
    · exact le_antisymm ((hdom c hc _).trans h0.le) zero_le
    · apply tendsto_const_nhds.congr'
      filter_upwards [he] with c hc
      exact congrArg (fun μ : Measure ℝ => μ A) hc.symm
    · exact hm'.2.2.trans
        (integral_eq_lintegral_of_nonneg_ae (hnonneg _) hg.aestronglyMeasurable).symm
  · intro c hc
    have h : ∀ᵐ p ∂P.map S, p.1.2.1 c Set.univ < ⊤ ∧ counting _d₀ _hd₀ (p.1.2.1 c) := by
      apply (ae_map_iff hS.aemeasurable
        ((measurableSet_finite_counting _d₀ _hd₀).preimage (measurable_good_coordinate _d₀ _hd₀
          c))).2
      filter_upwards [hs] with ω h
      obtain ⟨hcount, hle⟩ := h.2.2.2.1 c hc
      exact ⟨(hle _).trans_lt h.1.measure_univ_lt_top, hcount⟩
    exact h.mono fun _ hp => hp.2

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
