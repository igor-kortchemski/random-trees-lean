/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCap
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCapLaw
import all BGW.Probability.TimeChange.LampertiAssemblyAuxExcursion
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRemainders
import all BGW.Probability.TimeChange.LampertiAssemblyAuxWeak
import BGW.MetricMeasure.WeakPerturbation
import BGW.Probability.TimeChange.AbsorbedConvergenceAux

/-!
# Cap bounds and counting-clock replacement

Positive capped clock limits give a lower bound on the duration from large starts. In
combination with restart, this bounds post-cap excursions using just an absorption moment.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

open BGW.Skorokhod BGW.Analysis.RegularVariation AbsorbedConvergenceAux

private theorem eventually_positive_upper_tail {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {Ω₀ E : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀)
    {Y : ∀ n, Ω n → E} {α : ∀ n, Ω n → ℝ} {y : Ω₀ → E} {v : Ω₀ → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hα : ∀ n, Measurable (α n))
    (hy : Measurable y) (hv : Measurable v) (hv₀ : ∀ ω, 0 < v ω)
    (hlim : Tendsto (fun n => (μ n).map (fun ω => (Y n ω, α n ω))) atTop
      (𝓝 (ν.map (fun ω => (y ω, v ω))))) :
    ∃ t d : ℝ, 0 < t ∧ 0 < d ∧
      ∀ᶠ n in atTop, d < (μ n : Measure _).real {ω | t < α n ω} := by
  have hUnion : (⋃ k : ℕ, {ω | 1 / ((k : ℝ) + 1) < v ω}) = univ := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (hv₀ ω)).exists
  have hpos : ∃ k : ℕ, 0 < (ν : Measure Ω₀) {ω | 1 / ((k : ℝ) + 1) < v ω} := by
    by_contra! h
    have hz := measure_iUnion_null (fun k => le_antisymm (h k) bot_le)
    rw [hUnion, measure_univ] at hz
    exact one_ne_zero hz
  obtain ⟨k, hk⟩ := hpos
  let t := 1 / ((k : ℝ) + 1)
  let S := {x : E × ℝ | t < x.2}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_snd
  have hmap₀ : (ν.map (fun ω => (y ω, v ω)) : Measure (E × ℝ)) S =
      (ν : Measure Ω₀) {ω | t < v ω} :=
    Measure.map_apply (hy.prodMk hv) hS.measurableSet
  have hνpos : 0 < ((ν : Measure Ω₀) {ω | t < v ω}).toReal :=
    ENNReal.toReal_pos hk.ne' (measure_ne_top _ _)
  let d := ((ν : Measure Ω₀) {ω | t < v ω}).toReal / 2
  have hd : 0 < d := half_pos hνpos
  refine ⟨t, d, by dsimp [t]; positivity, hd, ?_⟩
  have hlt : ENNReal.ofReal d < (ν : Measure Ω₀) {ω | t < v ω} := by
    exact (ENNReal.ofReal_lt_iff_lt_toReal hd.le (measure_ne_top _ _)).mpr
      (half_lt_self hνpos)
  have hb := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hS
  rw [hmap₀] at hb
  filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hb)] with n hn
  change ENNReal.ofReal d < ((μ n : Measure _).map (fun ω => (Y n ω, α n ω))) S at hn
  rw [Measure.map_apply ((hY n).prodMk (hα n)) hS.measurableSet] at hn
  exact (ENNReal.ofReal_lt_iff_lt_toReal hd.le (measure_ne_top _ _)).mp hn

private theorem measureReal_map_preimage {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {f : Ω → E} (hf : Measurable f) {s : Set E} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [measureReal_def, Measure.map_apply hf hs, measureReal_def]

private theorem eventually_survival_of_upper_tail {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, ProbabilityMeasure (Ω n))
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {M : ℕ} {t d : ℝ}
    {chain : ∀ n, Ω n → ℕ → ℕ} (hchain : ∀ n, Measurable (chain n))
    (hlaw : ∀ n, (μ n : Measure (Ω n)).map (chain n) = canonicalChainMeasure P n)
    {α c : ∀ n, Ω n → ℝ} {N : ∀ n, Ω n → ℝ → ℝ}
    (hα : ∀ n, ∀ᵐ ω ∂(μ n : Measure _), c n ω ≤ α n ω ∧
      chainAbsorption M (chain n ω) = ENNReal.ofReal (N n ω (α n ω)))
    (hN : ∀ n, 1 ≤ n → ∀ ω, Monotone (N n ω))
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (ht : 0 < t) (hd : 0 < d)
    (hlower : ∀ᶠ n in atTop, d < (μ n : Measure _).real {ω | t < c n ω})
    (hclock : Tendsto (fun n => (μ n : Measure _).real
      {ω | ∃ u ∈ Icc 0 t, t / 4 < |N n ω u / a n - u|}) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, d / 2 ≤ (canonicalChainMeasure P n).real
      {x | ENNReal.ofReal (t * a n / 2) < chainAbsorption M x} := by
  filter_upwards [hlower, eventually_ge_atTop (1 : ℕ),
    hclock.eventually_lt_const (half_pos hd)] with n hn hn' hsmall
  let A := {x | ENNReal.ofReal (t * a n / 2) < chainAbsorption M x}
  let B := {ω | ∃ u ∈ Icc 0 t, t / 4 < |N n ω u / a n - u|}
  have hA : MeasurableSet A := (measurable_chainAbsorption M) measurableSet_Ioi
  have hsub : ∀ᵐ ω ∂(μ n : Measure _), t < c n ω → ω ∈ (chain n) ⁻¹' A ∪ B := by
    filter_upwards [hα n] with ω ⟨hc, he⟩ h
    by_cases hB : ω ∈ B
    · exact Or.inr hB
    left
    have hg : |N n ω t / a n - t| ≤ t / 4 :=
      le_of_not_gt fun h => hB ⟨t, ⟨ht.le, le_rfl⟩, h⟩
    have hlt : t * a n / 2 < N n ω t := by
      have hlt' : t / 2 < N n ω t / a n := by linarith [(abs_le.mp hg).1]
      calc
        _ = t / 2 * a n := by ring
        _ < _ := (lt_div_iff₀ (hpos n hn')).mp hlt' 
    change ENNReal.ofReal (t * a n / 2) < chainAbsorption M (chain n ω)
    rw [he]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (div_nonneg (mul_nonneg ht.le (hpos n hn').le) (by norm_num))).mpr
      (hlt.trans_le (hN n hn' ω (h.le.trans hc)))
  have h := ((measureReal_mono_ae hsub).trans (measureReal_union_le _ _))
  rw [← measureReal_map_preimage (hchain n) hA, hlaw n] at h
  change d / 2 ≤ (canonicalChainMeasure P n).real A
  change (μ n : Measure (Ω n)).real B < d / 2 at hsmall
  have htotal := hn.trans_le h
  linarith only [htotal, hsmall]

private theorem tendsto_probabilityMap_exchange_path {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, ProbabilityMeasure (Ω n))
    {H : ℝ} {Y Z : ∀ n, Ω n → D H ℝ} {A : ∀ n, Ω n → ℝ}
    {ρ : ProbabilityMeasure (D H ℝ × ℝ)}
    (hY : ∀ n, Measurable (Y n)) (hZ : ∀ n, Measurable (Z n)) (hA : ∀ n, Measurable (A n))
    (herror : ∀ ε > 0, Tendsto (fun n => (μ n : Measure _).real
      {ω | ε < dist (Y n ω) (Z n ω)}) atTop (𝓝 0))
    (hlim : Tendsto (fun n => (μ n).map (fun ω => (Y n ω, A n ω))) atTop (𝓝 ρ)) :
    Tendsto (fun n => (μ n).map (fun ω => (Z n ω, A n ω))) atTop (𝓝 ρ) := by
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability μ
    (fun n => (hZ n).prodMk (hA n)) (fun n => (hY n).prodMk (hA n)) ?_ hlim
  intro ε hε
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] using herror ε hε

private theorem exists_absorption_truncation
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {M : ℕ}
    (hfin : ∀ n, ∀ᵐ x ∂canonicalChainMeasure P n, chainAbsorption M x ≠ ⊤) :
    ∃ q : ℕ → ℕ, Tendsto (fun n => (canonicalChainMeasure P n).real
      {x | (q n : ℝ≥0∞) < chainAbsorption M x}) atTop (𝓝 0) := by
  classical
  have hex (n : ℕ) : ∃ q : ℕ, (canonicalChainMeasure P n).real
      {x | (q : ℝ≥0∞) < chainAbsorption M x} < 1 / ((n : ℝ) + 1) := by
    let f (T : ℝ≥0) (x : ℕ → ℕ) : ℝ :=
      if (T : ℝ≥0∞) < chainAbsorption M x then 1 else 0
    have hfm (T : ℝ≥0) : Measurable (f T) :=
      measurable_const.ite
        (measurableSet_lt measurable_const (measurable_chainAbsorption M)) measurable_const
    have hconv : ∀ᵐ x ∂canonicalChainMeasure P n, Tendsto (fun T => f T x) atTop (𝓝 0) := by
      filter_upwards [hfin n] with x hx
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ENat.toENNReal_ne_top.mp hx)
      have hc : chainAbsorption M x = (k : ℝ≥0∞) :=
        (congrArg ENat.toENNReal hk.symm).trans (ENat.toENNReal_coe k)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (k : ℝ≥0)] with T hT
      have hle : (k : ℝ≥0∞) ≤ (T : ℝ≥0∞) := by exact_mod_cast hT
      simp only [f, hc, hle.not_gt, ite_false]
    have h := tendsto_measureReal_tail_of_ae (canonicalChainMeasure P n)
      hfm hconv (by norm_num : 0 < (1 / 2 : ℝ))
    obtain ⟨T, hT⟩ := (h.eventually_lt_const
      (show 0 < 1 / ((n : ℝ) + 1) by positivity)).exists
    obtain ⟨q, hq⟩ := exists_nat_ge T
    have hq' : (T : ℝ≥0∞) ≤ q := by exact_mod_cast hq
    refine ⟨q, (measureReal_mono (s₂ := {x | (1 / 2 : ℝ) < f T x}) ?_).trans_lt hT⟩
    intro x hx
    have hx' := hq'.trans_lt hx
    norm_num [f, hx']
  choose q hq using hex
  exact ⟨q, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => (hq n).le)⟩

private theorem measureReal_product_after_cap_le
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {M q N n : ℕ}
    (ν : ProbabilityMeasure (ℕ → ℝ)) (T : ℝ≥0) (η b : ℝ) (hb : 0 ≤ b)
    (h : ∀ j, M < j → (j : ℝ) ≤ η * n →
      (canonicalChainMeasure P j).real {x | highBeforeLow chainCoord M N x} ≤ b) :
    let k := capIndex a M q T
    ((canonicalChainMeasure P n).prod (ν : Measure _)).real {p |
      M < p.1 (k p) ∧ (p.1 (k p) : ℝ) ≤ η * n ∧
        highBeforeLow chainCoord M N (fun l => p.1 (k p + l))} ≤ b := by
  intro k
  let S := {j : ℕ | M < j ∧ (j : ℝ) ≤ η * n}
  let B := {x | highBeforeLow chainCoord M N x}
  have hB : MeasurableSet B := measurableSet_chain_crossing M N
  let E := {p : (ℕ → ℕ) × (ℕ → ℝ) | M < p.1 (k p) ∧
    (p.1 (k p) : ℝ) ≤ η * n ∧ highBeforeLow chainCoord M N (fun l => p.1 (k p + l))}
  have hshift : Measurable (fun p : (ℕ → ℕ) × ℕ => fun l => p.1 (p.2 + l)) :=
    measurable_from_prod_countable_left (fun j =>
      Measurable.of_eval fun l => measurable_pi_apply (j + l))
  have heval : Measurable (fun p : (ℕ → ℕ) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left measurable_pi_apply
  have hk := measurable_fst.prodMk (measurable_capIndex a M q T)
  have hE : MeasurableSet E := by
    have hmS : MeasurableSet S := MeasurableSet.of_discrete
    have h := (heval.comp hk hmS).inter (hshift.comp hk hB)
    refine h.congr ?_
    ext p
    exact and_assoc
  change ((canonicalChainMeasure P n).prod (ν : Measure (ℕ → ℝ))).real E ≤ b
  refine measureReal_prod_le_of_sections _ _ hE hb fun z => ?_
  refine (measureReal_mono ?_).trans (measureReal_restart_le
    (capIndex_isStoppingTime a M q T z) n (S := S) hB hb (fun j hj => h j hj.1 hj.2))
  intro x hx
  exact ⟨k (x, z), rfl, ⟨hx.1, hx.2.1⟩, hx.2.2⟩

end BGW.Probability.TimeChange.Lamperti
