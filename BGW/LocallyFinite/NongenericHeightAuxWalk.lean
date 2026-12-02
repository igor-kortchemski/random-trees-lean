/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxFringe
public import BGW.Probability.RandomWalk.NegativeDriftHittingTail
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux

/-! Truncation of reversed residual windows by the negative-drift strong law. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter ProbabilityTheory
open BGW.Probability.WordStatistics BGW.Probability.RandomWalk
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open scoped Topology

noncomputable section

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} {L : ℝ → ℝ}

lemma step_integrable_mean (h : IsNongenericLaw μ θ L) :
    Integrable (fun z : ℤ => (z : ℝ)) (incrementLaw μ) ∧
      mean (incrementLaw μ) = (∫ k, (k : ℝ) ∂μ) - 1 := by
  have hk : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    exact h.mean_pos.ne' (integral_undef hn)
  have hmeas : Measurable (fun k : ℕ => (k : ℤ) - 1) := measurable_of_countable _
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  constructor
  · rw [incrementLaw, integrable_map_measure hcast.aestronglyMeasurable hmeas.aemeasurable]
    have he : (fun z : ℤ => (z : ℝ)) ∘ (fun k : ℕ => (k : ℤ) - 1) =
        (fun k : ℕ => (k : ℝ)) - (fun _ => (1 : ℝ)) := by
      funext k
      simp only [Function.comp_apply, Int.cast_sub, Int.cast_natCast, Int.cast_one, Pi.sub_apply]
    rw [he]
    exact hk.sub (integrable_const (1 : ℝ))
  · rw [mean, incrementLaw, integral_map hmeas.aemeasurable hcast.aestronglyMeasurable]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [integral_sub hk (integrable_const 1), integral_const, probReal_univ, one_smul]

/-- Walks that are nonnegative at some time at or beyond the cutoff. -/
def lateWalk (K : ℕ) : Set (ℕ → ℤ) := {ω | ∃ j ≥ K, 0 ≤ walkPath ω j}

lemma measurableSet_lateWalk (K : ℕ) : MeasurableSet (lateWalk K) := by
  rw [show lateWalk K = ⋃ (j : ℕ) (_ : K ≤ j), {ω | 0 ≤ walkPath ω j} by
    ext ω
    simp [lateWalk]]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (measurable_walkPath j)

lemma lateWalk_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0) :
    Tendsto (fun K : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real (lateWalk K))
      atTop (𝓝 0) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  have hzero : P (⋂ K : ℕ, lateWalk K) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_tendsto_intWalkAverage ν hi] with ω hω
    have hw : Tendsto (fun j : ℕ => (walkPath ω j : ℝ)) atTop atBot := by
      apply (hω.neg_mul_atTop hm (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
      have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
      change (∑ i ∈ Finset.range j, (ω i : ℝ)) / (j : ℝ) * j = (walkPath ω j : ℝ)
      rw [div_mul_cancel₀ _ hj', walkPath, Int.cast_sum]
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hw.eventually_lt_atBot 0)
    intro hmem
    obtain ⟨j, hj, hnonneg⟩ := Set.mem_iInter.mp hmem K
    exact (hK j hj).not_ge (by exact_mod_cast hnonneg)
  have ht := tendsto_measure_iInter_atTop (μ := P) (s := lateWalk)
    (fun K => (measurableSet_lateWalk K).nullMeasurableSet)
    (fun _ _ hle _ ⟨j, hj, hw⟩ => ⟨j, hle.trans hj, hw⟩) ⟨0, measure_ne_top _ _⟩
  rw [hzero] at ht
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

/-- A zero of a sufficiently long reversed prefix. -/
private def reversedLateZero (K : ℕ) : Set (List ℤ) :=
  {ds | ∃ j ≥ K, j ≤ ds.length ∧ (ds.reverse.take j).sum = 0}

private lemma sum_reverse_prefix (ω : ℕ → ℤ) {m j : ℕ} (hj : j ≤ m) :
    ((List.ofFn fun i : Fin m => ω (i.rev : Fin m).val).reverse.take j).sum =
      walkPath ω j := by
  have hrev : (List.ofFn fun i : Fin m => ω (i.rev : Fin m).val).reverse =
      List.ofFn (fun i : Fin m => ω i.val) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have hi : i < m := by simpa using h₂
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Fin.val_rev]
    congr 1
    omega
  have htake : (List.ofFn fun i : Fin m => ω i.val).take j =
      List.ofFn (fun i : Fin j => ω i.val) := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hj])
    intro i h₁ h₂
    simp only [List.getElem_take, List.getElem_ofFn]
  rw [hrev, htake, List.sum_ofFn, walkPath, Fin.sum_univ_eq_sum_range]

private lemma iid_reversedLateZero_le (ν : Measure ℤ) [IsProbabilityMeasure ν] (m K : ℕ) :
    (Measure.pi fun _ : Fin m => ν).real (List.ofFn ⁻¹' reversedLateZero K) ≤
      (Measure.infinitePi fun _ : ℕ => ν).real (lateWalk K) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let R (ω : ℕ → ℤ) (i : Fin m) := ω (i.rev : Fin m).val
  have hmap : P.map R = Measure.pi fun _ : Fin m => ν :=
    (Measure.map_infinitePi_infinitePi_of_inj
      (Fin.val_injective.comp Fin.rev_injective)).trans (Measure.infinitePi_eq_pi _)
  rw [← hmap, map_measureReal_apply (by fun_prop) MeasurableSet.of_discrete]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  obtain ⟨j, hj, hj', hz⟩ := hω
  have hm : j ≤ m := by simpa [R] using hj'
  exact ⟨j, hj, le_of_eq ((sum_reverse_prefix ω hm).symm.trans hz).symm⟩

lemma outside_fringe_eventually_small (h : IsNongenericLaw μ θ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t => K ≤ t.size - t.maxDegreeFringe.size) ≤ ε := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  obtain ⟨hi, hm⟩ := step_integrable_mean h
  have hneg : mean (incrementLaw μ) < 0 := by rw [hm]; linarith [h.mean_lt_one]
  obtain ⟨K, hK⟩ := ((lateWalk_tendsto _ hi hneg).eventually_lt_const
    (show 0 < ε / 2 by positivity)).exists
  refine ⟨K, ?_⟩
  have hdiff := residual_event_tendsto_difference h (fun _ => reversedLateZero K)
  filter_upwards [hdiff.eventually_lt_const (show 0 < ε / 2 by positivity)] with n hn
  have hiid := iid_reversedLateZero_le (incrementLaw μ) (n - 1) K
  have hsub : (finiteTreeEvent fun t => K ≤ t.size - t.maxDegreeFringe.size) ⊆
      (finiteTreeEvent fun t => residualSteps t.degrees ∈ reversedLateZero K) := by
    rintro _ ⟨t, rfl, ht⟩
    have hzero := reversed_residual_zero_of_fringe_endpoint t
    exact ⟨t, rfl, t.size - t.maxDegreeFringe.size, ht, hzero.2, hzero.1⟩
  have hle := measureReal_mono (μ := (bienaymeLaw μ)[|sizeEvent n]) hsub
  linarith

end

end BGW.LocallyFinite.NongenericHeight
