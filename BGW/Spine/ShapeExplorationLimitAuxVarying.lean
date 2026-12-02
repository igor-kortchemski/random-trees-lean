/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.WeakConvergence

/-!
# Continuous mapping for a varying sequence of maps

A closed-tail Portmanteau argument transfers almost-everywhere convergence along deterministic
approximating sequences to convergence of the associated probability laws.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace BGW.Spine

private theorem tendsto_map_of_ae_tendsto_of_good {S S' : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace S'] [MeasurableSpace S'] [OpensMeasurableSpace S']
    {P : ℕ → ProbabilityMeasure S} {Q : ProbabilityMeasure S}
    (hPQ : Tendsto P atTop (𝓝 Q)) {f : ℕ → S → S'} {g : S → S'} {G : ℕ → S → Prop}
    (hf : ∀ n, AEMeasurable (f n) (P n)) (hg : AEMeasurable g Q)
    (hG : ∀ n, ∀ᵐ q ∂(P n).toMeasure, G n q)
    (hlim : ∀ᵐ q₀ ∂Q.toMeasure, ∀ (q : ℕ → S) (r : ℕ → ℕ),
      Tendsto r atTop atTop → (∀ n, G (r n) (q n)) → Tendsto q atTop (𝓝 q₀) →
        Tendsto (fun n => f (r n) (q n)) atTop (𝓝 (g q₀))) :
    Tendsto (fun n => (P n).map (f n)) atTop (𝓝 (Q.map g)) := by
  apply MeasureTheory.tendsto_of_forall_isClosed_limsup_le
  intro F hF
  have hupperMap (n : ℕ) : ((P n).map (f n)) F ≤ 1 := by
    calc
      ((P n).map (f n)) F ≤ ((P n).map (f n)) Set.univ :=
        ProbabilityMeasure.apply_mono _ (Set.subset_univ _)
      _ = 1 := ProbabilityMeasure.coeFn_univ _
  have haux : ENNReal.ofNNReal (atTop.limsup (fun n => ((P n).map (f n)) F)) =
      atTop.limsup (fun n => (((P n).map (f n) : Measure S') F)) := by
    simpa only [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      (Monotone.map_limsup_of_continuousAt (F := atTop) ENNReal.coe_mono
        (fun n => ((P n).map (f n)) F) (by fun_prop)
        (isBoundedUnder_of ⟨1, hupperMap⟩)
        (Filter.isCoboundedUnder_le_of_le atTop fun _ => bot_le))
  apply (ENNReal.coe_le_coe).mp
  let A : ℕ → Set S := fun n => {q | G n q} ∩ f n ⁻¹' F
  let B : ℕ → Set S := fun N => closure (⋃ n : ℕ, ⋃ (_ : N ≤ n), A n)
  let C : Set S := {q₀ | ∀ (q : ℕ → S) (r : ℕ → ℕ), Tendsto r atTop atTop →
    (∀ n, G (r n) (q n)) → Tendsto q atTop (𝓝 q₀) →
      Tendsto (fun n => f (r n) (q n)) atTop (𝓝 (g q₀))}
  have hnull : (Q : Measure S) Cᶜ = 0 := by
    apply ae_iff.mp
    simpa only [C, Set.mem_ofPred_eq] using hlim
  have hdecreasing : Antitone B := by
    intro N M hNM
    apply closure_mono
    intro q hq
    simp only [Set.mem_iUnion] at hq ⊢
    obtain ⟨n, hn, hq⟩ := hq
    exact ⟨n, hNM.trans hn, hq⟩
  have hBlimit : Tendsto (fun N => (Q : Measure S) (B N)) atTop
      (𝓝 ((Q : Measure S) (⋂ N, B N))) := by
    exact tendsto_measure_iInter_atTop (s := B)
      (fun _ => isClosed_closure.measurableSet.nullMeasurableSet) hdecreasing
      ⟨(0 : ℕ), measure_ne_top _ _⟩
  have htail (N : ℕ) : atTop.limsup (fun n => (P n : Measure S) (A n)) ≤
      (Q : Measure S) (B N) := by
    have hev : ∀ᶠ n in atTop, (P n : Measure S) (A n) ≤ (P n : Measure S) (B N) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      apply measure_mono
      intro q hq
      apply subset_closure
      simp only [Set.mem_iUnion]
      exact ⟨n, hn, hq⟩
    have hupper : ∀ n, (P n : Measure S) (B N) ≤ 1 := fun _ => prob_le_one
    calc
      atTop.limsup (fun n => (P n : Measure S) (A n)) ≤
          atTop.limsup (fun n => (P n : Measure S) (B N)) :=
        Filter.limsup_le_limsup hev
          (Filter.isCoboundedUnder_le_of_le atTop fun _ => bot_le)
          (isBoundedUnder_of ⟨1, hupper⟩)
      _ ≤ (Q : Measure S) (B N) :=
        ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPQ isClosed_closure
  have hlimit : atTop.limsup (fun n => (P n : Measure S) (A n)) ≤
      (Q : Measure S) (⋂ N, B N) :=
    ge_of_tendsto hBlimit (Filter.Eventually.of_forall htail)
  have hsubset : (⋂ N, B N) ⊆ g ⁻¹' F ∪ Cᶜ := by
    intro q₀ hq₀
    by_cases hqC : q₀ ∈ C
    · apply Or.inl
      have hex (N : ℕ) : ∃ (y : S) (n : ℕ), N ≤ n ∧ y ∈ A n ∧
          dist y q₀ < 1 / (N + 1 : ℝ) := by
        have hc : q₀ ∈ closure (⋃ n : ℕ, ⋃ (_ : N ≤ n), A n) :=
          Set.mem_iInter.mp hq₀ N
        obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hc (1 / (N + 1 : ℝ)) (by positivity)
        simp only [Set.mem_iUnion] at hy
        obtain ⟨n, hn, hy⟩ := hy
        exact ⟨y, n, hn, hy, by simpa only [dist_comm] using hd⟩
      choose y n hn hyA hyd using hex
      have hy : Tendsto y atTop (𝓝 q₀) := by
        apply tendsto_iff_dist_tendsto_zero.mpr
        exact squeeze_zero (fun _ => dist_nonneg) (fun N => (hyd N).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hnTop : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
      have hout : Tendsto (fun N => f (n N) (y N)) atTop (𝓝 (g q₀)) :=
        hqC y n hnTop (fun N => (hyA N).1) hy
      exact hF.mem_of_tendsto hout (Filter.Eventually.of_forall fun N => (hyA N).2)
    · exact Or.inr hqC
  have hmapQ : (Q.map g : Measure S') F = (Q : Measure S) (g ⁻¹' F) := by
    change Measure.map g (Q : Measure S) F = (Q : Measure S) (g ⁻¹' F)
    exact Measure.map_apply_of_aemeasurable hg hF.measurableSet
  have hmaps (n : ℕ) : ((P n).map (f n) : Measure S') F = (P n : Measure S) (A n) := by
    change Measure.map (f n) (P n : Measure S) F = (P n : Measure S) (A n)
    rw [Measure.map_apply_of_aemeasurable (hf n) hF.measurableSet]
    symm
    apply measure_congr
    filter_upwards [hG n] with q hq
    simp [A, hq]
  calc
    ENNReal.ofNNReal (atTop.limsup (fun n => ((P n).map (f n)) F)) =
        atTop.limsup (fun n => (((P n).map (f n) : Measure S') F)) := haux
    _ = atTop.limsup (fun n => (P n : Measure S) (A n)) :=
      Filter.limsup_congr (Filter.Eventually.of_forall hmaps)
    _ ≤ (Q : Measure S) (⋂ N, B N) := hlimit
    _ ≤ (Q : Measure S) (g ⁻¹' F) := by
      calc
        (Q : Measure S) (⋂ N, B N) ≤ (Q : Measure S) (g ⁻¹' F ∪ Cᶜ) :=
          measure_mono hsubset
        _ ≤ (Q : Measure S) (g ⁻¹' F) + (Q : Measure S) Cᶜ := measure_union_le _ _
        _ = (Q : Measure S) (g ⁻¹' F) := by rw [hnull, add_zero]
    _ = ENNReal.ofNNReal ((Q.map g) F) := by
      simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hmapQ.symm

end BGW.Spine

end
