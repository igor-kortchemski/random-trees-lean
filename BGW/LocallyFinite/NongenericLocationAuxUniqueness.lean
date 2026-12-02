/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericInvariance
import all BGW.LocallyFinite.NongenericLocationAuxConcentration
import BGW.LocallyFinite.AttachedForestHeight

/-!
# Asymptotic uniqueness of the non-generic maximum

Ties leave a second copy of the maximum after first-maximum deletion. Conditional on a good
normalized maximum, this is a linear-size iid residual count and hence negligible. Positive atoms
at zero and at a positive degree give nonnull size classes, so the uniqueness probability tends to
one.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Probability.WordStatistics

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem nongeneric_zero_atom_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) : μ {0} ≠ 0 := by
  intro h0
  have hint := nongeneric_integrable h
  have hle : (1 : ℝ) ≤ ∫ k, (k : ℝ) ∂μ := by
    calc
      (1 : ℝ) = ∫ _k : ℕ, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ k, (k : ℝ) ∂μ := by
        apply integral_mono_ae (integrable_const 1) hint
        have hae : ∀ᵐ k : ℕ ∂μ, k ≠ 0 := by
          simp [ae_iff, h0]
        filter_upwards [hae] with k hk
        have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        exact_mod_cast hk'
  exact (not_le_of_gt h.mean_lt_one) hle

private theorem nongeneric_eventually_sizeEvent_ne_zero {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) :
    ∀ᶠ n : ℕ in atTop, bienaymeLaw μ (sizeEvent n) ≠ 0 := by
  have hnat : ∀ᶠ k : ℕ in atTop, 0 < L (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h.eventually_pos
  have hprev : ∀ᶠ n : ℕ in atTop, 0 < L ((n - 1 : ℕ) : ℝ) :=
    (tendsto_sub_atTop_nat 1).eventually hnat
  filter_upwards [hprev, eventually_gt_atTop 1] with n hnL hn
  have hn1 : 1 ≤ n - 1 := by omega
  have hnpos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast hn1
  have hden : 0 < ((n - 1 : ℕ) : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hnpos _
  have hreal : 0 < μ.real {n - 1} := by rw [h.atom (n - 1) hn1]; positivity
  have hμn : μ {n - 1} ≠ 0 := by
    intro hz
    simp [Measure.real, hz] at hreal
  rw [bienaymeLaw_sizeEvent_ne_zero_iff]
  let t : PlaneTree := .node (List.replicate (n - 1) .leaf)
  refine ⟨t, ?_, ?_⟩
  · simp only [t, PlaneTree.size_node, List.map_replicate, List.sum_replicate,
      PlaneTree.leaf, List.map_nil, List.sum_nil, add_zero, nsmul_eq_mul, mul_one]
    exact Nat.add_sub_cancel' (by omega)
  · simp only [t, PlaneTree.weight_node, List.length_replicate, List.map_replicate,
      List.prod_replicate, PlaneTree.weight_leaf]
    exact mul_ne_zero hμn (pow_ne_zero _ (nongeneric_zero_atom_pos h))

private theorem maximalVertices_card_eq_count (t : PlaneTree) :
    t.maximalVertices.card = t.degrees.countP (fun d => d = t.maxDegree) := by
  rw [PlaneTree.maximalVertices, t.nodup_vertices.card_eq_countP]
  rw [← PlaneTree.map_degreeAt_vertices]
  simp only [List.countP_map, PlaneTree.maxDegree, Function.comp_def]

private theorem nonunique_count {ds : List ℕ} (hne : ds ≠ [])
    (hcard : ds.countP (fun d => d = listMaxDegree ds) ≠ 1) :
    2 ≤ ds.countP (fun d => d = listMaxDegree ds) := by
  have hmem := listMaxDegree_mem hne
  have hpos : 0 < ds.countP (fun d => d = listMaxDegree ds) :=
    List.countP_pos_iff.mpr ⟨listMaxDegree ds, hmem, by simp⟩
  omega

private theorem mem_deleteMaxCounts_of_count {ds : List ℕ}
    (h : 2 ≤ ds.countP (fun d => d = listMaxDegree ds)) :
    listMaxDegree ds ∈ deleteMaxCounts ds := by
  have hmem : listMaxDegree ds ∈ ds := by
    apply listMaxDegree_mem
    intro hn
    subst ds
    simp at h
  have hc : 0 < (deleteMaxCounts ds).countP (fun d => d = listMaxDegree ds) := by
    rw [deleteMaxCounts, List.countP_erase]
    simp only [hmem, true_and, decide_true, ↓reduceIte]
    omega
  obtain ⟨d, hd, hdm⟩ := List.countP_pos_iff.mp hc
  have hdeq : d = listMaxDegree ds := of_decide_eq_true hdm
  rwa [hdeq] at hd

private theorem nongeneric_uniqueMaxDegree_aux {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (BGW.StableTrees.LeafConditioning.finiteTreeEvent
        fun t : PlaneTree => t.maximalVertices.card = 1)) atTop (𝓝 1) := by
  let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂μ
  have hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ := by dsimp [γ]; ring
  have hγpos : 0 < γ := by dsimp [γ]; exact sub_pos.mpr h.mean_lt_one
  let δ : ℝ := γ / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let U : ℕ → Set Tree := fun n => BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t : PlaneTree => t.maximalVertices.card = 1)
  let B : ℕ → Set Tree := fun n => BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t : PlaneTree => (1 / 2 : ℝ) <
      |(PlaneTree.maxDegree t : ℝ) / (γ * (n : ℝ)) - 1|)
  let N : ℕ → Set Tree := fun n => BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t : PlaneTree => t.maximalVertices.card ≠ 1)
  have hBN : ∀ n, ((bienaymeLaw μ)[|sizeEvent n]).real (N n) ≤
      ((bienaymeLaw μ)[|sizeEvent n]).real (B n) +
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real
          {z | ∃ j, δ * (n : ℝ) < (z j : ℝ) + 1} +
        tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
          (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) := by
    intro n
    let Q : List ℕ → Prop := fun ds =>
      2 ≤ ds.countP (fun d => d = listMaxDegree ds) ∧
        ¬(1 / 2 : ℝ) < |(listMaxDegree ds : ℝ) / (γ * (n : ℝ)) - 1|
    let E : Set (Fin (n - 1) → ℤ) := {z | ∃ j, δ * (n : ℝ) < (z j : ℝ) + 1}
    have hQperm : ∀ ds es : List ℕ, ds.Perm es → (Q ds ↔ Q es) := by
      intro ds es hp
      simp only [Q, listMaxDegree_perm hp, hp.countP_eq]
    have hNsub : N n ⊆ B n ∪ BGW.StableTrees.LeafConditioning.finiteTreeEvent
        (fun t : PlaneTree => Q t.degrees) := by
      rintro T ⟨t, rfl, ht⟩
      by_cases hb : (1 / 2 : ℝ) <
          |(PlaneTree.maxDegree t : ℝ) / (γ * (n : ℝ)) - 1|
      · exact Or.inl ⟨t, rfl, hb⟩
      · refine Or.inr ⟨t, rfl, ?_, hb⟩
        have hne : t.degrees ≠ [] := by
          intro hn
          have hl := congrArg List.length hn
          have hp := PlaneTree.size_pos t
          simp only [PlaneTree.length_degrees, List.length_nil] at hl
          omega
        apply nonunique_count hne
        rw [← PlaneTree.maxDegree, ← maximalVertices_card_eq_count t]
        exact ht
    have hNQ : ((bienaymeLaw μ)[|sizeEvent n]).real
        (BGW.StableTrees.LeafConditioning.finiteTreeEvent
          (fun t : PlaneTree => Q t.degrees)) =
        (bridgeCountsLaw μ n).real {ω | Q (List.ofFn ω)} := by
      unfold Measure.real
      rw [show BGW.StableTrees.LeafConditioning.finiteTreeEvent
        (fun t : PlaneTree => Q t.degrees) = finiteDegreeEvent Q from rfl]
      exact congrArg ENNReal.toReal (bridge_degree_permutation_event μ Q hQperm).symm
    let R : Set (Fin n → ℕ) := {ω | ω ∈ countBridges n ∧ Q (List.ofFn ω)}
    have hQtv : (bridgeCountsLaw μ n).real {ω | Q (List.ofFn ω)} ≤
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real E +
          tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
            (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) := by
      let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ n) := by
        unfold bridgeCountsLaw
        infer_instance
      let _ : IsProbabilityMeasure (incrementLaw μ) := by
        unfold incrementLaw
        infer_instance
      calc
        _ = (bridgeCountsLaw μ n).real R := by
          apply congrArg ENNReal.toReal
          apply measure_congr
          filter_upwards [ProbabilityTheory.ae_cond_mem
            (μ := Measure.pi fun _ : Fin n => μ)
            (Set.to_countable (countBridges n)).measurableSet] with ω hω
          simp only [R, Set.mem_ofPred_eq, hω, true_and]
        _ ≤ ((bridgeCountsLaw μ n).map (deletedIncrements n)).real E := by
          rw [map_measureReal_apply (measurable_of_countable _)
            (Set.to_countable E).measurableSet]
          refine measureReal_mono ?_ (measure_ne_top _ _)
          rintro ω ⟨hω, hQ⟩
          have hbridge : (List.ofFn ω).sum + 1 = (List.ofFn ω).length := by
            change (∑ i, ω i) + 1 = n at hω
            simpa only [List.sum_ofFn, List.length_ofFn] using hω
          obtain ⟨hc, hg⟩ := hQ
          have hmem := mem_deleteMaxCounts_of_count hc
          have hmem' : (listMaxDegree (List.ofFn ω) : ℤ) - 1 ∈
              deletedMaximumWord (List.ofFn ω) := by
            exact List.mem_map.mpr ⟨listMaxDegree (List.ofFn ω), hmem, rfl⟩
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem'
          have hn : n ≠ 0 := by
            intro hn
            subst n
            simp at hbridge
          have hne : List.ofFn ω ≠ [] := by
            intro hnil
            have hlen0 := congrArg List.length hnil
            simp only [List.length_ofFn, List.length_nil] at hlen0
            exact hn hlen0
          have hlen : (deletedMaximumWord (List.ofFn ω)).length = n - 1 := by
            simpa only [List.length_ofFn] using length_deletedMaximumWord hne
          let j : Fin (n - 1) := ⟨k, by rwa [← hlen]⟩
          refine ⟨j, ?_⟩
          have hj : deletedIncrements n ω j = (listMaxDegree (List.ofFn ω) : ℤ) - 1 := by
            change (deletedMaximumWord (List.ofFn ω)).getD (j : ℕ) 0 = _
            rw [List.getD_eq_getElem _ _ (by simpa [j, hlen] using hk)]
            exact hget
          have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
          have hmaxpos : 0 ≤ (listMaxDegree (List.ofFn ω) : ℝ) := Nat.cast_nonneg _
          have hdiv : 1 / 2 * (γ * (n : ℝ)) ≤ (listMaxDegree (List.ofFn ω) : ℝ) := by
            have habs : |(listMaxDegree (List.ofFn ω) : ℝ) /
                (γ * (n : ℝ)) - 1| ≤ 1 / 2 := le_of_not_gt hg
            have hlo := (abs_le.mp habs).1
            have hpos : 0 < γ * (n : ℝ) := mul_pos hγpos hnR
            have hreal : (1 / 2 : ℝ) ≤ (listMaxDegree (List.ofFn ω) : ℝ) /
                (γ * (n : ℝ)) := by linarith
            exact (le_div_iff₀ hpos).mp hreal
          have hz : (listMaxDegree (List.ofFn ω) : ℝ) =
              (deletedIncrements n ω j : ℝ) + 1 := by
            rw [hj]
            push_cast
            ring
          rw [hz] at hdiv
          dsimp [δ]
          nlinarith
        _ ≤ _ := measureReal_le_add_tvDist _ _ E (Set.to_countable E).measurableSet
    calc
      _ ≤ ((bienaymeLaw μ)[|sizeEvent n]).real
          (B n ∪ BGW.StableTrees.LeafConditioning.finiteTreeEvent
            (fun t : PlaneTree => Q t.degrees)) :=
        measureReal_mono hNsub (measure_ne_top _ _)
      _ ≤ ((bienaymeLaw μ)[|sizeEvent n]).real (B n) +
          ((bienaymeLaw μ)[|sizeEvent n]).real
            (BGW.StableTrees.LeafConditioning.finiteTreeEvent
              (fun t : PlaneTree => Q t.degrees)) := measureReal_union_le _ _
      _ ≤ _ := by
        rw [hNQ]
        simpa only [add_assoc] using add_le_add_right hQtv
          (((bienaymeLaw μ)[|sizeEvent n]).real (B n))
  have hN0 : Tendsto (fun n => ((bienaymeLaw μ)[|sizeEvent n]).real (N n)) atTop (𝓝 0) := by
    have hlim := ((max_sub_normalized_error_le h hγ (by norm_num : (0 : ℝ) < 1 / 2)).add
      (tendsto_iid_large_count h hδ)).add h.tendsto_tvDist_deletedIncrements
    simp only [add_zero] at hlim
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
      (Filter.Eventually.of_forall hBN) hlim
  have hU : ∀ᶠ n : ℕ in atTop, ((bienaymeLaw μ)[|sizeEvent n]).real (U n) =
      1 - ((bienaymeLaw μ)[|sizeEvent n]).real (N n) := by
    filter_upwards [nongeneric_eventually_sizeEvent_ne_zero h] with n hn
    let _ : IsProbabilityMeasure ((bienaymeLaw μ)[|sizeEvent n]) :=
      isProbabilityMeasure_cond_sizeEvent μ hn
    have hsets : ((bienaymeLaw μ)[|sizeEvent n]).real (N n) =
        ((bienaymeLaw μ)[|sizeEvent n]).real (U n)ᶜ := by
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [ae_cond_mem (measurableSet_sizeEvent n)] with T hT
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT.1
      simp only [N, U, Set.mem_compl_iff,
        BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff]
    change ((bienaymeLaw μ)[|sizeEvent n]).real (U n) =
      1 - ((bienaymeLaw μ)[|sizeEvent n]).real (N n)
    rw [hsets, measureReal_compl (BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _),
      probReal_univ]
    change ((bienaymeLaw μ)[|sizeEvent n]).real (U n) =
      1 - (1 - ((bienaymeLaw μ)[|sizeEvent n]).real (U n))
    ring
  have hlim : Tendsto (fun n => 1 - ((bienaymeLaw μ)[|sizeEvent n]).real (N n))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hN0
  have heq : (fun n => 1 - ((bienaymeLaw μ)[|sizeEvent n]).real (N n)) =ᶠ[atTop]
      (fun n => ((bienaymeLaw μ)[|sizeEvent n]).real (U n)) :=
    hU.mono fun _ hn => hn.symm
  simpa only [sub_zero] using hlim.congr' heq

end

end BGW.LocallyFinite
