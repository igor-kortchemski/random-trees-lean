/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRegroup

/-!
# Path regularity of crossing characteristics

On a finite litter each contribution is a continuous weight on an interval
closed at the birth age zero and open at the child's crossing age.
-/

public section

noncomputable section

open Filter BGW.LocallyFinite
open scoped Topology BigOperators

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private theorem crossingTerm_left {a t : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ l : ℝ, Tendsto (fun x => (Set.Ico 0 a).indicator f x) (𝓝[<] t) (𝓝 l) := by
  by_cases ht : 0 < t ∧ t ≤ a
  · refine ⟨f t, (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1), self_mem_nhdsWithin] with x h0 hxt
    exact (Set.indicator_of_mem (show x ∈ Set.Ico 0 a from ⟨h0.le, hxt.trans_le ht.2⟩) f).symm
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    by_cases h : t ≤ 0
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (Set.indicator_of_notMem (fun hx' => (not_lt_of_ge hx'.1) (hx.trans_le h)) _).symm
    · have ha : a < t := lt_of_not_ge (fun ha => ht ⟨lt_of_not_ge h, ha⟩)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with x hx
      exact (Set.indicator_of_notMem (fun hx' => (not_lt_of_ge hx.le) hx'.2) _).symm

private theorem crossingTerm_right {a t : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun x => (Set.Ico 0 a).indicator f x) (𝓝[>] t)
      (𝓝 ((Set.Ico 0 a).indicator f t)) := by
  by_cases ht : t ∈ Set.Ico (0 : ℝ) a
  · rw [Set.indicator_of_mem ht]
    refine (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with x hxa htx
    exact (Set.indicator_of_mem (show x ∈ Set.Ico 0 a from ⟨ht.1.trans htx.le, hxa⟩) f).symm
  · rw [Set.indicator_of_notMem ht]
    refine tendsto_const_nhds.congr' ?_
    by_cases h : t < 0
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with x hx
      exact (Set.indicator_of_notMem (fun hx' => (not_lt_of_ge hx'.1) hx) _).symm
    · have ha : a ≤ t := le_of_not_gt (fun ha => ht ⟨le_of_not_gt h, ha⟩)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (Set.indicator_of_notMem (fun hx' => (not_lt_of_ge (ha.trans hx.le)) hx'.2) _).symm

private theorem weightedCrossing_eq_sum (ω : ReproductionField) (K : ℝ → ℝ) (u : Address)
    (hf : (ladderChildren ω u).Finite) (t : ℝ) :
    weightedCrossing ω K u t = ∑ v ∈ hf.toFinset,
      (Set.Ico 0 (ladderAge u v ω)).indicator (fun x => K (x - ladderAge u v ω)) t := by
  classical
  by_cases ht : 0 ≤ t
  · rw [weightedCrossing, ite_eq_left ht]
    symm
    rw [sum_eq_tsum_indicator]
    apply tsum_congr
    intro v
    by_cases hv : v ∈ ladderChildren ω u <;>
      simp [Set.indicator_apply, hf.coe_toFinset, ht, hv]
  · simp [weightedCrossing, ht]

/-- On a finite litter the weighted crossing path has left limits and is right-continuous. -/
theorem weightedCrossing_limits (ω : ReproductionField) (K : ℝ → ℝ) (u : Address)
    (hK : Continuous K) (hf : (ladderChildren ω u).Finite) :
    DPath (weightedCrossing ω K u) ∧
      ∀ t : ℝ, Tendsto (weightedCrossing ω K u) (𝓝[>] t)
        (𝓝 (weightedCrossing ω K u t)) := by
  classical
  let f (v : Address) := (Set.Ico 0 (ladderAge u v ω)).indicator
    (fun x => K (x - ladderAge u v ω))
  have hc (v : Address) : Continuous fun x => K (x - ladderAge u v ω) :=
    hK.comp (continuous_id.sub continuous_const)
  have he : weightedCrossing ω K u = fun t => ∑ v ∈ hf.toFinset, f v t :=
    funext (weightedCrossing_eq_sum ω K u hf)
  have hr (t : ℝ) : Tendsto (weightedCrossing ω K u) (𝓝[>] t)
      (𝓝 (weightedCrossing ω K u t)) := by
    rw [he]
    exact tendsto_finsetSum _ fun v _ => crossingTerm_right (hc v)
  refine ⟨(dPath_iff _).2 fun t => ⟨?_, weightedCrossing ω K u t, hr t⟩, hr⟩
  choose l hl using fun v : Address => crossingTerm_left (t := t) (hc v)
  refine ⟨∑ v ∈ hf.toFinset, l v, ?_⟩
  rw [he]
  exact tendsto_finsetSum _ fun v _ => hl v

/-- Right-continuity gives a common separant consisting of the rational times. -/
theorem separableOn_rat_of_right {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, Tendsto f (𝓝[>] t) (𝓝 (f t))) :
    SeparableOn (Set.range ((↑) : ℚ → ℝ)) f := by
  apply (separableOn_iff _ _).2
  intro t
  obtain ⟨a, _, ha, ht⟩ :=
    (Rat.denseRange_cast (𝕜 := ℝ)).exists_seq_strictAnti_tendsto Rat.cast_strictMono.monotone t
  refine ⟨fun n => (a n : ℝ), fun n => ⟨a n, rfl⟩, ht, (hf t).comp ?_⟩
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (.of_forall ha)

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
