/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.WeakConvergence

/-!
# Sequential transfer of weak convergence

Closed sets of outputs give decreasing closed envelopes of the corresponding input events.
A sequential graph condition identifies their intersection under the limit law.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace BGW.Probability.TimeChange.Lamperti

private theorem tendsto_probabilityMap_of_seq_graph
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {S E : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀)
    {X : (n : ℕ) → Ω n → S} {Y : (n : ℕ) → Ω n → E}
    {x₀ : Ω₀ → S} {y₀ : Ω₀ → E}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hx₀ : Measurable x₀) (hy₀ : Measurable y₀)
    (hlim : Tendsto (fun n => (μ n).map (X n)) atTop (𝓝 (ν.map x₀)))
    (hseq : ∀ᵐ ω ∂(ν : Measure Ω₀), ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∀ z : (m : ℕ) → Ω (k m), Tendsto (fun m => X (k m) (z m)) atTop (𝓝 (x₀ ω)) →
        Tendsto (fun m => Y (k m) (z m)) atTop (𝓝 (y₀ ω))) :
    Tendsto (fun n => (μ n).map (Y n)) atTop (𝓝 (ν.map y₀)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  let A (m : ℕ) := {x : S | ∃ n ≥ m, ∃ z : Ω n, X n z = x ∧ Y n z ∈ F}
  let B (m : ℕ) := closure (A m)
  have hmono : Antitone B := by
    intro m n hmn
    apply closure_mono
    rintro x ⟨k, hk, z, rfl, hz⟩
    exact ⟨k, hmn.trans hk, z, rfl, hz⟩
  have hB (m : ℕ) : IsClosed (B m) := isClosed_closure
  have hsub (m : ℕ) : ∀ᶠ n in atTop,
      ((μ n).map (Y n) : Measure E) F ≤ ((μ n).map (X n) : Measure S) (B m) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    change ((μ n : Measure (Ω n)).map (Y n)) F ≤ ((μ n : Measure (Ω n)).map (X n)) (B m)
    rw [Measure.map_apply (hY n) hF.measurableSet, Measure.map_apply (hX n) (hB m).measurableSet]
    exact measure_mono fun z hz => subset_closure ⟨n, hn, z, rfl, hz⟩
  have hlimB (m : ℕ) :
      limsup (fun n => ((μ n).map (Y n) : Measure E) F) atTop ≤
        (ν.map x₀ : Measure S) (B m) :=
    (limsup_le_limsup (hsub m) (by isBoundedDefault) (by isBoundedDefault)).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hB m))
  have hgraph : ∀ᵐ ω ∂(ν : Measure Ω₀), x₀ ω ∈ ⋂ m, B m → y₀ ω ∈ F := by
    classical
    filter_upwards [hseq] with ω hω hm
    have hm' (m : ℕ) : ∃ n ≥ m, ∃ z : Ω n, Y n z ∈ F ∧
        dist (x₀ ω) (X n z) < 1 / ((m : ℝ) + 1) := by
      obtain ⟨x, ⟨n, hn, z, rfl, hz⟩, hx⟩ :=
        Metric.mem_closure_iff.mp (mem_iInter.mp hm m) (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨n, hn, z, hz, hx⟩
    choose k hk z hz hd using hm'
    have hk' : Tendsto k atTop atTop := tendsto_atTop_mono (fun m => hk m) tendsto_id
    have hx : Tendsto (fun m => X (k m) (z m)) atTop (𝓝 (x₀ ω)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hsmall := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
      filter_upwards [hsmall] with m hm
      exact (dist_comm (x₀ ω) (X (k m) (z m)) ▸ hd m).trans hm
    exact hF.mem_of_tendsto (hω k hk' z hx) (Eventually.of_forall hz)
  calc
    _ ≤ (ν.map x₀ : Measure S) (⋂ m, B m) := by
      rw [hmono.measure_iInter (fun m => (hB m).measurableSet.nullMeasurableSet)
        ⟨0, measure_ne_top _ _⟩]
      exact le_iInf hlimB
    _ ≤ (ν.map y₀ : Measure E) F := by
      change ((ν : Measure Ω₀).map x₀) (⋂ m, B m) ≤ ((ν : Measure Ω₀).map y₀) F
      rw [Measure.map_apply hx₀ (MeasurableSet.iInter fun m => (hB m).measurableSet),
        Measure.map_apply hy₀ hF.measurableSet]
      exact measure_mono_ae hgraph

private theorem tendsto_measureReal_of_seq_exclusion
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀)
    {X : (n : ℕ) → Ω n → S} {x₀ : Ω₀ → S}
    (hX : ∀ n, Measurable (X n)) (hx₀ : Measurable x₀)
    (hlim : Tendsto (fun n => (μ n).map (X n)) atTop (𝓝 (ν.map x₀)))
    (bad : (n : ℕ) → Set (Ω n)) (good : ℕ → (n : ℕ) → Set (Ω n))
    (hgood : ∀ m, Tendsto (fun n => (μ n : Measure (Ω n)).real (good m n)ᶜ) atTop (𝓝 0))
    (hseq : ∀ᵐ ω ∂(ν : Measure Ω₀), ∀ k : ℕ → ℕ, (∀ m, m ≤ k m) →
      ∀ z : (m : ℕ) → Ω (k m), (∀ m, z m ∈ good m (k m)) →
        Tendsto (fun m => X (k m) (z m)) atTop (𝓝 (x₀ ω)) →
          ∀ᶠ m in atTop, z m ∉ bad (k m)) :
    Tendsto (fun n => (μ n : Measure (Ω n)).real (bad n)) atTop (𝓝 0) := by
  let B (m : ℕ) := closure {x : S | ∃ n ≥ m, ∃ z : Ω n,
    X n z = x ∧ z ∈ bad n ∧ z ∈ good m n}
  let D (m : ℕ) := ⋂ i ≤ m, B i
  have hB (m : ℕ) : IsClosed (B m) := isClosed_closure
  have hD (m : ℕ) : IsClosed (D m) :=
    isClosed_iInter fun i => isClosed_iInter fun _ => hB i
  have hanti : Antitone D := by
    intro i j hij x hx
    exact mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hx k (hk.trans hij)
  have hgraph : ∀ᵐ ω ∂(ν : Measure Ω₀), x₀ ω ∉ ⋂ m, D m := by
    classical
    filter_upwards [hseq] with ω hω hm
    have hm' (m : ℕ) : ∃ n ≥ m, ∃ z : Ω n, z ∈ bad n ∧ z ∈ good m n ∧
        dist (x₀ ω) (X n z) < 1 / ((m : ℝ) + 1) := by
      have hmem := mem_iInter₂.mp (mem_iInter.mp hm m) m le_rfl
      obtain ⟨x, ⟨n, hn, z, rfl, hz, hg⟩, hx⟩ :=
        Metric.mem_closure_iff.mp hmem (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨n, hn, z, hz, hg, hx⟩
    choose k hk z hz hg hd using hm'
    have hx : Tendsto (fun m => X (k m) (z m)) atTop (𝓝 (x₀ ω)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards
        [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε] with m hm
      exact (dist_comm (x₀ ω) (X (k m) (z m)) ▸ hd m).trans hm
    obtain ⟨m, hb⟩ := (hω k hk z hg hx).exists
    exact hb (hz m)
  have hz : (ν.map x₀ : Measure S) (⋂ m, D m) = 0 := by
    change ((ν : Measure Ω₀).map x₀) (⋂ m, D m) = 0
    rw [Measure.map_apply hx₀ (MeasurableSet.iInter fun m => (hD m).measurableSet)]
    apply le_antisymm _ bot_le
    change (ν : Measure Ω₀) (x₀ ⁻¹' ⋂ m, D m) ≤ (0 : ℝ≥0∞)
    simpa only [measure_empty] using
      (measure_mono_ae (μ := (ν : Measure Ω₀)) (t := (∅ : Set Ω₀))
        (s := x₀ ⁻¹' ⋂ m, D m) (hgraph.mono fun _ h hx => (h hx).elim))
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg, ?_⟩
  intro b hb
  have hDlim := tendsto_measure_iInter_atTop (μ := (ν.map x₀ : Measure S))
    (fun m => (hD m).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hz] at hDlim
  obtain ⟨m, hm⟩ := (hDlim.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hb))).exists
  have hp := eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hD m)).trans_lt hm)
  have herr : ∀ᶠ n in atTop, ∑ i ∈ Finset.range (m + 1),
      (μ n : Measure (Ω n)).real (good i n)ᶜ < b / 2 := by
    have ht : Tendsto (fun n => ∑ i ∈ Finset.range (m + 1),
        (μ n : Measure (Ω n)).real (good i n)ᶜ) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (m + 1)) (fun i _ => hgood i)
    exact ht.eventually_lt_const (half_pos hb)
  filter_upwards [hp, herr, eventually_ge_atTop m] with n hn he hmn
  have hsubset : bad n ⊆ X n ⁻¹' D m ∪ ⋃ i ∈ Finset.range (m + 1), (good i n)ᶜ := by
    intro z hz
    by_cases hg : ∀ i ≤ m, z ∈ good i n
    · exact Or.inl (mem_iInter₂.mpr fun i hi =>
        subset_closure ⟨n, hi.trans hmn, z, rfl, hz, hg i hi⟩)
    · push Not at hg
      obtain ⟨i, hi, hzi⟩ := hg
      exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hzi⟩)
  have hbound : (μ n : Measure (Ω n)).real (X n ⁻¹' D m) < b / 2 := by
    change ((μ n : Measure (Ω n)).map (X n)) (D m) < _ at hn
    rw [Measure.map_apply (hX n) (hD m).measurableSet] at hn
    exact ENNReal.toReal_lt_of_lt_ofReal hn
  exact ((measureReal_mono hsubset).trans
    ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))).trans_lt (by linarith)

private theorem tendsto_probabilityMap_snd
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀)
    {Y : (n : ℕ) → Ω n → E} {A : (n : ℕ) → Ω n → ℝ}
    {y₀ : Ω₀ → E} {I₀ : Ω₀ → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hA : ∀ n, Measurable (A n))
    (hy₀ : Measurable y₀) (hI₀ : Measurable I₀)
    (hjoint : Tendsto (fun n => (μ n).map (fun ω => (Y n ω, A n ω))) atTop
      (𝓝 (ν.map (fun ω => (y₀ ω, I₀ ω))))) :
    Tendsto (fun n => (μ n).map (A n)) atTop (𝓝 (ν.map I₀)) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint
    (continuous_snd : Continuous (Prod.snd : E × ℝ → ℝ))
  have hpre (n : ℕ) :
      ((μ n).map (fun ω => (Y n ω, A n ω))).map Prod.snd = (μ n).map (A n) := by
    apply Subtype.ext
    change (((μ n : Measure (Ω n)).map _).map Prod.snd) = _
    rw [Measure.map_map measurable_snd ((hY n).prodMk (hA n))]
    rfl
  have hlim : (ν.map (fun ω => (y₀ ω, I₀ ω))).map Prod.snd = ν.map I₀ := by
    apply Subtype.ext
    change (((ν : Measure Ω₀).map _).map Prod.snd) = _
    rw [Measure.map_map measurable_snd (hy₀.prodMk hI₀)]
    rfl
  simpa only [hpre, hlim] using hmap

end BGW.Probability.TimeChange.Lamperti
