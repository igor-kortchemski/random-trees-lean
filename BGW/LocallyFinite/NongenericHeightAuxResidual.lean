/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
public import BGW.LocallyFinite.NongenericAttachedIndependenceAuxCyclic
import BGW.LocallyFinite.NongenericAttachedIndependenceAuxTransfer
import BGW.LocallyFinite.NongenericHeightAuxTall

/-! Eventwise transfer from the cyclic residual of the conditioned tree to iid steps. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter ProbabilityTheory
open BGW.Probability.WordStatistics
open BGW.StableTrees.LeafConditioning (finiteTreeEvent measurableSet_finiteTreeEvent)
open scoped Topology

noncomputable section

/-- Degree increments cyclically aligned at a maximal vertex, shifted to residual steps. -/
def residualSteps (ds : List ℕ) : List ℤ :=
  (NongenericAttachedIndependence.alignedCounts ds).map fun d : ℕ => (d : ℤ) - 1

lemma residual_event_error {μ : Measure ℕ} [IsProbabilityMeasure μ] (m : ℕ)
    (A : Set (List ℤ)) :
    let n := m + 1
    let T := (bienaymeLaw μ)[|sizeEvent n]
    let Q := bridgeCountsLaw μ n
    let U := finiteTreeEvent fun t => t.maximalVertices.card = 1
    |T.real (finiteTreeEvent fun t => residualSteps t.degrees ∈ A) -
       (Q.map (deletedIncrements n)).real (List.ofFn ⁻¹' A)| ≤ 1 - T.real U := by
  classical
  let n := m + 1
  let T := (bienaymeLaw μ)[|sizeEvent n]
  let Q := bridgeCountsLaw μ n
  let U := finiteTreeEvent fun t => t.maximalVertices.card = 1
  let V : Set (Fin n → ℕ) := {ω | NongenericAttachedIndependence.uniqueDegree (List.ofFn ω)}
  let D := finiteTreeEvent fun t => residualSteps t.degrees ∈ A
  let E : Set (Fin n → ℕ) := (List.ofFn ∘ deletedIncrements n) ⁻¹' A
  let _ : IsZeroOrProbabilityMeasure Q := by unfold Q bridgeCountsLaw; infer_instance
  have hU : MeasurableSet U := measurableSet_finiteTreeEvent _
  have hV : MeasurableSet V := MeasurableSet.of_discrete
  have hUV : T.real U = Q.real V := by
    have he : finiteDegreeEvent NongenericAttachedIndependence.uniqueDegree = U := by
      unfold finiteDegreeEvent U
      congr 1
      funext t
      exact propext (NongenericAttachedIndependence.uniqueDegree_tree t)
    rw [← he]
    exact congrArg ENNReal.toReal
      (bridge_degree_permutation_event μ NongenericAttachedIndependence.uniqueDegree
        (fun _ _ hp => NongenericAttachedIndependence.uniqueDegree_perm hp)).symm
  have hDE : T.real (D ∩ U) = Q.real (E ∩ V) := by
    apply congrArg ENNReal.toReal
    let pred := fun ds => NongenericAttachedIndependence.uniqueDegree ds ∧ residualSteps ds ∈ A
    have hset : D ∩ U = finiteDegreeEvent pred := by
      ext t
      constructor
      · rintro ⟨⟨s, rfl, hs⟩, r, hr, hu⟩
        have he := PlaneTree.toLocallyFinite_injective hr
        subst r
        exact ⟨s, rfl, (NongenericAttachedIndependence.uniqueDegree_tree s).mpr hu, hs⟩
      · rintro ⟨s, rfl, hu, hs⟩
        exact ⟨⟨s, rfl, hs⟩, s, rfl, (NongenericAttachedIndependence.uniqueDegree_tree s).mp hu⟩
    have hrot (ds : List ℕ) (i : ℕ) : pred (ds.rotate i) ↔ pred ds := by
      have he := NongenericAttachedIndependence.uniqueDegree_perm (List.rotate_perm ds i)
      constructor
      · rintro ⟨hu, ha⟩
        exact ⟨he.mp hu, by
          simpa [residualSteps, NongenericAttachedIndependence.alignedCounts_rotate (he.mp hu) i] using ha⟩
      · rintro ⟨hu, ha⟩
        exact ⟨he.mpr hu, by simpa [residualSteps, NongenericAttachedIndependence.alignedCounts_rotate hu i] using ha⟩
    rw [hset, ← NongenericAttachedIndependence.bridge_degree_rotation_event μ pred hrot]
    dsimp only [pred, residualSteps, Q, n]
    refine (NongenericAttachedIndependence.bridge_alignedCounts_event μ (m := m)
      (fun ds => ds.map (fun d : ℕ => (d : ℤ) - 1) ∈ A)).trans ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, E, V, Set.mem_preimage,
      Function.comp_apply, NongenericAttachedIndependence.ofFn_deletedIncrements, deletedMaximumWord]
    exact and_comm
  change |T.real D - (Q.map (deletedIncrements n)).real (List.ofFn ⁻¹' A)| ≤ 1 - T.real U
  rw [map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  change |T.real D - Q.real E| ≤ 1 - T.real U
  exact NongenericAttachedIndependence.abs_measureReal_sub_le T Q hU hV hDE hUV

lemma residual_event_tendsto_difference {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) (A : ℕ → Set (List ℤ)) :
    Tendsto (fun n : ℕ =>
      ((bienaymeLaw μ)[|sizeEvent n]).real
          (finiteTreeEvent fun t => residualSteps t.degrees ∈ A n) -
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real (List.ofFn ⁻¹' A n))
      atTop (𝓝 0) := by
  classical
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  let T (n : ℕ) := (bienaymeLaw μ)[|sizeEvent n]
  let U := finiteTreeEvent fun t => t.maximalVertices.card = 1
  let I (n : ℕ) := Measure.pi fun _ : Fin (n - 1) => incrementLaw μ
  let R (n : ℕ) := (bridgeCountsLaw μ n).map (deletedIncrements n)
  have hU : Tendsto (fun n => 1 - (T n).real U) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (nongeneric_uniqueMaxDegree h)
  have hTV : Tendsto (fun n => tvDist (R n) (I n)) atTop (𝓝 0) :=
    h.tendsto_tvDist_deletedIncrements
  rw [tendsto_iff_dist_tendsto_zero]
  have herr : Tendsto (fun n => 1 - (T n).real U + tvDist (R n) (I n)) atTop (𝓝 0) := by
    simpa only [add_zero] using hU.add hTV
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let n := m + 1
  let S : Set (Fin (n - 1) → ℤ) := List.ofFn ⁻¹' A n
  let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ n) := by
    unfold bridgeCountsLaw
    infer_instance
  have hRI : |(R n).real S - (I n).real S| ≤ tvDist (R n) (I n) := by
    have h₁ := measureReal_le_add_tv (R n) (I n) S MeasurableSet.of_discrete
    have h₂ := measureReal_le_add_tv (I n) (R n) S MeasurableSet.of_discrete
    rw [tvDist_comm (I n) (R n)] at h₂
    rw [abs_le]
    constructor <;> linarith
  rw [Real.dist_eq, sub_zero]
  exact (abs_sub_le _ ((R n).real S) _).trans
    (add_le_add (residual_event_error m (A n)) hRI)

end

end BGW.LocallyFinite.NongenericHeight
