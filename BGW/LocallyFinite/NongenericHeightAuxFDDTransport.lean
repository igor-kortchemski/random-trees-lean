/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxFDDEntry
public import BGW.LocallyFinite.FiniteTreeDecode
import BGW.Probability.TotalVariation.Bounds
import BGW.LocallyFinite.NongenericHeightAuxTall

/-! Transfer of the conditioned height vector to a function of an iid residual word. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter ProbabilityTheory BGW.PlaneTree
open BGW.Probability.WordStatistics
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open scoped Topology

noncomputable section

/-- Local discrete measurable structure for finite-tree transport. -/
local instance fddPlaneTreeMeasurableSpace : MeasurableSpace PlaneTree := ⊤
local instance fddPlaneTreeMeasurableSingletonClass :
    MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

/-- Height vector obtained by inserting the maximum at the index read from the residual. Both
subtractions in the observation index are natural-number subtraction and saturate at zero. -/
def residualHeightVector {k : ℕ} (time : Fin k → ℝ) (n : ℕ) (ds : List ℤ) :
    Fin k → ℕ :=
  fun j => 1 + wordHeight ds ds.length +
    wordHeight ds (⌊(n : ℝ) * time j⌋₊ - terminalShift ds - 1)

/-- The reference vector formed from iid increments in residual order. -/
def iidResidualHeightLaw (ν : Measure ℤ) {k : ℕ} (time : Fin k → ℝ) (n : ℕ) :
    Measure (Fin k → ℕ) :=
  (Measure.pi fun _ : Fin (n - 1) => ν).map (residualHeightVector time n ∘ List.ofFn)

private lemma decoded_event_eq {μ : Measure ℕ} [IsProbabilityMeasure μ] (n : ℕ)
    {E : Type*}
    (f : PlaneTree → E) (A : Set E) :
    ((bienaymeLaw μ)[|sizeEvent n]).real
      ((f ∘ BGW.Looptrees.finiteTreeOrLeaf) ⁻¹' A) =
    ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent fun t => f t ∈ A) := by
  apply congrArg ENNReal.toReal
  simp only [ProbabilityTheory.cond_apply (measurableSet_sizeEvent n)]
  congr 2
  ext T
  constructor
  · rintro ⟨hT, hp⟩
    rw [sizeEvent_eq_image] at hT
    obtain ⟨t, ht, rfl⟩ := hT
    have he : f t ∈ A := by
      simpa only [Set.mem_preimage, Function.comp_apply,
        BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using hp
    exact ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mpr ht, t, rfl, he⟩
  · rintro ⟨hT, t, rfl, ht⟩
    exact ⟨hT, by
      simpa only [Set.mem_preimage, Function.comp_apply,
        BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using ht⟩

lemma tendsto_tvDist_tree_residualHeights {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) {k : ℕ} {time : Fin k → ℝ}
    (ht₀ : ∀ j, 0 < time j) (ht₁ : ∀ j, time j < 1) :
    Tendsto (fun n =>
      tvDist (((bienaymeLaw μ)[|sizeEvent n]).map (fun T j =>
        (BGW.Looptrees.finiteTreeOrLeaf T).heightSeq ⌊(n : ℝ) * time j⌋₊))
        (iidResidualHeightLaw (incrementLaw μ) time n)) atTop (𝓝 0) := by
  classical
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  let T (n : ℕ) := (bienaymeLaw μ)[|sizeEvent n]
  let I (n : ℕ) := Measure.pi fun _ : Fin (n - 1) => incrementLaw μ
  let R (n : ℕ) := (bridgeCountsLaw μ n).map (deletedIncrements n)
  let B (n : ℕ) := finiteTreeEvent fun t => ¬ ∀ j,
    firstMaxIndex t.degrees < ⌊(n : ℝ) * time j⌋₊ ∧
      ⌊(n : ℝ) * time j⌋₊ < firstMaxIndex t.degrees + t.maxDegreeFringe.size
  let U := finiteTreeEvent fun t => t.maximalVertices.card = 1
  have hlim : Tendsto (fun n => 2 * ((T n).real (B n) + (1 - (T n).real U) +
      tvDist (R n) (I n))) atTop (𝓝 0) := by
    have hU : Tendsto (fun n => 1 - (T n).real U) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (nongeneric_uniqueMaxDegree h)
    have hB : Tendsto (fun n => (T n).real (B n)) atTop (𝓝 0) :=
      interior_index_tendsto_fringe h ht₀ ht₁
    simpa only [add_zero, mul_zero] using
      ((hB.add hU).add h.tendsto_tvDist_deletedIncrements).const_mul (2 : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun _ => tvDist_nonneg) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let n := m + 1
  let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ n) := by
    unfold bridgeCountsLaw
    infer_instance
  let f (t : PlaneTree) (j : Fin k) := t.heightSeq ⌊(n : ℝ) * time j⌋₊
  let g := residualHeightVector time n
  let F := f ∘ BGW.Looptrees.finiteTreeOrLeaf
  have hmF : Measurable F := (measurable_of_countable f).comp
    BGW.Looptrees.measurable_finiteTreeOrLeaf
  let _ : IsFiniteMeasure ((T n).map F) := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (iidResidualHeightLaw (incrementLaw μ) time n) := by
    unfold iidResidualHeightLaw
    infer_instance
  apply BGW.Probability.TotalVariation.tvDist_le_of_forall_set
  intro A hA
  let S : Set (Fin (n - 1) → ℤ) := (g ∘ List.ofFn) ⁻¹' A
  let A' := g ⁻¹' A
  let D := finiteTreeEvent fun t => f t ∈ A
  let E := finiteTreeEvent fun t => g (residualSteps t.degrees) ∈ A
  have hDE : |(T n).real D - (T n).real E| ≤ (T n).real (B n) := by
    have hrel (t : PlaneTree) (ht : t.toLocallyFinite ∉ B n) :
        f t = g (residualSteps t.degrees) := by
      have hh : ∀ j, firstMaxIndex t.degrees < ⌊(n : ℝ) * time j⌋₊ ∧
          ⌊(n : ℝ) * time j⌋₊ < firstMaxIndex t.degrees + t.maxDegreeFringe.size := by
        by_contra hc
        exact ht ⟨t, rfl, hc⟩
      funext j
      exact (heightSeq_fringe_records t _ (hh j).1 (hh j).2).trans (by
        change _ = residualHeightVector time n (residualSteps t.degrees) j
        rw [residualHeightVector, wordHeight_residual_terminal, terminalShift_residual])
    have hD : D ⊆ E ∪ B n := by
      rintro _ ⟨t, rfl, ht⟩
      by_cases hmem : t.toLocallyFinite ∈ B n
      · exact Or.inr hmem
      · refine Or.inl ⟨t, rfl, ?_⟩
        change g (residualSteps t.degrees) ∈ A
        rw [← hrel t hmem]
        exact ht
    have hE : E ⊆ D ∪ B n := by
      rintro _ ⟨t, rfl, ht⟩
      by_cases hmem : t.toLocallyFinite ∈ B n
      · exact Or.inr hmem
      · refine Or.inl ⟨t, rfl, ?_⟩
        change f t ∈ A
        rw [hrel t hmem]
        exact ht
    rw [abs_le]
    constructor
    · linarith [(measureReal_mono (μ := T n) hE).trans (measureReal_union_le _ _)]
    · linarith [(measureReal_mono (μ := T n) hD).trans (measureReal_union_le _ _)]
  have hRI : |(R n).real S - (I n).real S| ≤ tvDist (R n) (I n) := by
    have h₁ := measureReal_le_add_tv (R n) (I n) S MeasurableSet.of_discrete
    have h₂ := measureReal_le_add_tv (I n) (R n) S MeasurableSet.of_discrete
    rw [tvDist_comm (I n) (R n)] at h₂
    rw [abs_le]
    constructor <;> linarith
  change |((T n).map F).real A - (iidResidualHeightLaw (incrementLaw μ) time n).real A| ≤ _
  rw [map_measureReal_apply hmF hA, decoded_event_eq n f A, iidResidualHeightLaw,
    map_measureReal_apply (measurable_of_countable _) hA]
  change |(T n).real D - (I n).real S| ≤ _
  have hER : |(T n).real E - (R n).real S| ≤ 1 - (T n).real U := residual_event_error m A'
  simpa only [add_assoc] using (abs_sub_le _ ((T n).real E) _).trans
    (add_le_add hDE ((abs_sub_le _ ((R n).real S) _).trans (add_le_add hER hRI)))

end

end BGW.LocallyFinite.NongenericHeight
