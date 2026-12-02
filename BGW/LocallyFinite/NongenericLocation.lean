/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Defs
public import BGW.LocallyFinite.AttachedForestHeight
public import BGW.LocallyFinite.MaximumDeletion
public import BGW.LocallyFinite.SizeTailConditioning
public import Mathlib.MeasureTheory.Measure.Real
public import BGW.LocallyFinite.NongenericInvariance
import all BGW.LocallyFinite.NongenericLocationAuxUniqueness
import all BGW.LocallyFinite.NongenericLocationAuxPrefix

/-!
# Location of the maximum-degree vertex in a non-generic Bienaymé tree

For an offspring law satisfying `(H_θ)` from [Kortchemski2015NongenericTrees], let `τ_n` have the
Bienaymé law conditioned on size `n`, and let `γ = 1 - ∫ k ∂μ`. The largest outdegree divided
by `γn` tends to one in probability, the maximum is unique with probability tending to one, and the
zero-based DFS index of its first maximizer at a fixed index `i` has limit `γ P(ζ ≥ i + 1)`,
where `ζ` is the total progeny of an unconditioned Bienaymé tree.

At a nonnull `sizeEvent n`, `(bienaymeLaw μ)[|sizeEvent n]` is the normalized conditional
probability measure; at a null size it is the zero measure. Under `(H_θ)`, size classes are nonnull
eventually, so the fallback does not affect these limits. Finite-tree predicates are embedded by
`BGW.StableTrees.LeafConditioning.finiteTreeEvent`.

`PlaneTree.maxDegree` is read from the root-first DFS degree word. `firstMaxIndex t.degrees` is
zero-based and chooses the first maximum. `maxDegreeVertex_eq_getElem?_firstMaxIndex` identifies
it with the lexicographically first maximum-degree vertex. Uniqueness is
`(PlaneTree.maximalVertices t).card = 1`, without discarding tied maximizers. Convergence in
probability is expressed directly through the real masses of the strict-error events. The
inclusive unconditioned total-progeny tail is `sizeGeEvent (i + 1)`, and total variation is
Mathlib's full `tvDist`.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology
open BGW (countBridges)
open BGW.Analysis.RegularVariation
open BGW.Probability.WordStatistics
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open BGW.StableTrees.Attraction (sizeGeEvent)

noncomputable section

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}

/-- Condensation: under `(H_θ)` and `γ = 1 - ∫ k ∂μ`, the maximum outdegree of the
size-conditioned Bienaymé tree divided by `γn` tends to one in probability. -/
theorem nongeneric_maxDegree_div_tendsto [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ε < |(PlaneTree.maxDegree t : ℝ) / (γ * (n : ℝ)) - 1|)) atTop (𝓝 0) := by
  exact max_sub_normalized_error_le h hγ hε

/-- With probability tending to one, exactly one vertex of the size-conditioned Bienaymé tree
attains the maximum outdegree. Ties are counted by `maximalVertices`, not resolved by DFS order. -/
theorem nongeneric_uniqueMaxDegree [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => t.maximalVertices.card = 1)) atTop (𝓝 1) := by
  exact nongeneric_uniqueMaxDegree_aux h

/-- For each fixed `i`, the probability that the zero-based DFS index of the first maximum-degree
vertex is `i` tends to `γ P(ζ ≥ i + 1)`, where `ζ` is the unconditioned Bienaymé total
progeny. The statement includes `i = 0`; it makes no depth assertion. -/
theorem nongeneric_firstMaxIndex_limit [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (i : ℕ) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => firstMaxIndex t.degrees = i)) atTop
        (𝓝 (γ * (bienaymeLaw μ).real (sizeGeEvent (i + 1)))) := by
  let U : Set Tree := finiteTreeEvent (fun t : PlaneTree => t.maximalVertices.card = 1)
  let A : Set Tree := finiteTreeEvent (fun t : PlaneTree => firstMaxIndex t.degrees = i)
  let T (n : ℕ) := (bienaymeLaw μ)[|sizeEvent n]
  let R (n : ℕ) := (bridgeCountsLaw μ n).map (deletedIncrements n)
  let I (n : ℕ) := Measure.pi fun _ : Fin (n - 1) => incrementLaw μ
  let E (n : ℕ) : Set (Fin (n - 1) → ℤ) := {y | positionResidual i y}
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hiid : Tendsto (fun n => (I n).real (E n)) atTop
      (𝓝 (γ * (bienaymeLaw μ).real (sizeGeEvent (i + 1)))) := by
    have hs := (reverseNegativeInt_limit h hγ).comp (tendsto_sub_atTop_nat (i + 1))
    have hp := hs.mul (tendsto_const_nhds (x := (bienaymeLaw μ).real (sizeGeEvent (i + 1))))
    refine hp.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have he := positionResidual_iid_mass μ (m := n - 1) i (by omega)
    rw [show n - 1 - i = n - (i + 1) by omega] at he
    exact (mul_comm _ _).trans he.symm
  have herr : Tendsto (fun n => (1 - (T n).real U) + (1 - (T n).real U) +
      tvDist (R n) (I n)) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => 1 - (T n).real U) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (nongeneric_uniqueMaxDegree h)
    simpa [R, I] using (hu.add hu).add h.tendsto_tvDist_deletedIncrements
  have hdiff : Tendsto (fun n => (T n).real A - (I n).real (E n)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
    filter_upwards [nongeneric_eventually_sizeEvent_ne_zero h, eventually_ge_atTop (i + 1)]
      with n hn hni
    cases n with
    | zero => omega
    | succ m =>
      let j : Fin (m + 1) := ⟨i, by omega⟩
      let _ : IsProbabilityMeasure (T (m + 1)) := isProbabilityMeasure_cond_sizeEvent μ hn
      let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ (m + 1)) := by
        unfold bridgeCountsLaw
        infer_instance
      let S := strictResidual m
      have hU : MeasurableSet U :=
        BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _
      have hstrict : (R (m + 1)).real S = (T (m + 1)).real U := by
        have hB : bridgeCountsLaw μ (m + 1) {ω | uniqueMaximum (List.ofFn ω)} =
            (T (m + 1)) U := by
          have hperm (ds es : List ℕ) (hp : ds.Perm es) :
              uniqueMaximum ds ↔ uniqueMaximum es := by
            simp only [uniqueMaximum, listMaxDegree_perm hp, hp.countP_eq]
          have ht : finiteDegreeEvent uniqueMaximum = U := by
            unfold U finiteDegreeEvent
            simp only [uniqueMaximum, maximalVertices_card_eq_count, PlaneTree.maxDegree]
            rfl
          rw [← ht]
          exact bridge_degree_permutation_event μ uniqueMaximum hperm
        unfold R Measure.real
        rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable S).measurableSet,
          ← hB]
        apply congrArg ENNReal.toReal
        apply measure_congr
        filter_upwards [ProbabilityTheory.ae_cond_mem
          (μ := Measure.pi fun _ : Fin (m + 1) => μ)
          (Set.to_countable (countBridges (m + 1))).measurableSet] with ω hb
        exact propext (strictResidual_iff_unique hb)
      have hloc : (T (m + 1)).real (A ∩ U) = (R (m + 1)).real (E (m + 1) ∩ S) := by
        have hu (t : PlaneTree) : uniqueMaximum t.degrees ↔ t.maximalVertices.card = 1 := by
          rw [uniqueMaximum, maximalVertices_card_eq_count, PlaneTree.maxDegree]
        have hset : A ∩ U = finiteDegreeEvent
            (fun ds => firstMaxIndex ds = j ∧ uniqueMaximum ds) := by
          ext X
          constructor
          · rintro ⟨⟨t, rfl, ht⟩, hmem⟩
            have hm :=
              (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ _).mp hmem
            exact ⟨t, rfl, ht, (hu t).2 hm⟩
          · rintro ⟨t, rfl, ht, huniq⟩
            exact ⟨⟨t, rfl, ht⟩, ⟨t, rfl, (hu t).1 huniq⟩⟩
        rw [hset, conditioned_position_eq_strict_residual μ j]
        congr 1
        ext y
        exact and_comm
      have hbound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
          (D H : Set Ω) (hH : MeasurableSet H) (hP : P.real Set.univ ≤ 1) :
          0 ≤ P.real D - P.real (D ∩ H) ∧
            P.real D - P.real (D ∩ H) ≤ 1 - P.real H := by
        have hmono : P.real (D ∩ H) ≤ P.real D := measureReal_mono Set.inter_subset_left
        have hsub : P.real (D \ H) ≤ P.real Hᶜ := measureReal_mono (fun _ hx => hx.2)
        rw [measureReal_compl hH] at hsub
        have hsplit := measureReal_sdiff_add_inter (μ := P) (s := D) hH
        exact ⟨sub_nonneg.mpr hmono, by linarith⟩
      have ht := hbound (T (m + 1)) A U hU measureReal_le_one
      have hR : (R (m + 1)).real Set.univ ≤ 1 := by
        change ((bridgeCountsLaw μ (m + 1)).map (deletedIncrements (m + 1))).real Set.univ ≤ 1
        exact measureReal_le_one
      have hr := hbound (R (m + 1)) (E (m + 1)) S (Set.to_countable S).measurableSet hR
      rw [hloc] at ht
      rw [hstrict] at hr
      have htv₁ := measureReal_le_add_tvDist (R (m + 1)) (I (m + 1)) (E (m + 1))
        (Set.to_countable _).measurableSet
      have htv₂ := measureReal_le_add_tvDist (I (m + 1)) (R (m + 1)) (E (m + 1))
        (Set.to_countable _).measurableSet
      rw [tvDist_comm] at htv₂
      rw [Real.dist_eq, sub_zero, abs_le]
      constructor <;> linarith only [ht.1, ht.2, hr.1, hr.2, htv₁, htv₂]
  have hout := hdiff.add hiid
  simpa only [zero_add, sub_add_cancel] using hout

end

end BGW.LocallyFinite
