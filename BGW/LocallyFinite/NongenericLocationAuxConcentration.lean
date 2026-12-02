/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericInvariance
import all BGW.LocallyFinite.NongenericInvarianceAuxResidual
import all BGW.LocallyFinite.MaximumDeletion
import all BGW.Probability.OneLargeJump.LocalBigJumpLinearAux

/-!
# Residual concentration for the non-generic location theorem

Total-variation event transfer and the two finite-product estimates used for condensation and
uniqueness: concentration of the centered residual sum and absence of a linear-size residual
count.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Probability.WordStatistics

noncomputable section

private theorem measureReal_le_add_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : Set Ω) (hA : MeasurableSet A) :
    P.real A ≤ Q.real A + tvDist P Q := by
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real A - Q.real A| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation Set.univ
    rw [← Measure.toSignedMeasure_sub_apply hA, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation A).trans (measure_mono (Set.subset_univ A))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'
  linarith [le_abs_self (P.real A - Q.real A)]

private theorem nongeneric_integrable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    (h : IsNongenericLaw μ θ L) :
    Integrable (fun k : ℕ => (k : ℝ)) μ := by
  by_contra hn
  have hp := h.mean_pos
  rw [integral_undef hn] at hp
  exact lt_irrefl 0 hp

private theorem nongeneric_increment_integral {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    Integrable (fun z : ℤ => (z : ℝ)) (incrementLaw μ) ∧
      ∫ z, (z : ℝ) ∂incrementLaw μ = -γ := by
  have hintNat := nongeneric_integrable h
  have hint : Integrable (fun z : ℤ => (z : ℝ)) (incrementLaw μ) := by
    rw [incrementLaw]
    apply (integrable_map_measure (g := fun z : ℤ => (z : ℝ))
      (by fun_prop) (measurable_of_countable _).aemeasurable).2
    have hi : Integrable (fun k : ℕ => (k : ℝ) - 1) μ :=
      hintNat.sub (integrable_const 1)
    apply hi.congr
    filter_upwards [] with k
    simp only [Function.comp_apply, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨hint, ?_⟩
  rw [incrementLaw, integral_map (measurable_of_countable _).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun z : ℤ => (z : ℝ)) _)]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [integral_sub hintNat (integrable_const 1), integral_const, probReal_univ, hγ]
  simp only [smul_eq_mul, one_mul]
  ring

private theorem nongeneric_centered_integrable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    Integrable (fun x : ℝ => x) (centeredIncrementLaw μ γ) ∧
      ∫ x, x ∂centeredIncrementLaw μ γ = 0 := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  obtain ⟨hint, hmean⟩ := nongeneric_increment_integral h hγ
  have hmap : (incrementLaw μ).map (fun z : ℤ => (z : ℝ) + γ) =
      centeredIncrementLaw μ γ := by
    rw [incrementLaw, centeredIncrementLaw, Measure.map_map
      ((measurable_of_countable _).add_const γ) (measurable_of_countable _)]
    congr 1
    funext z
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [← hmap]
  exact ⟨BGW.Probability.OneLargeJump.integrable_translatedStepLaw _ hint γ,
    BGW.Probability.OneLargeJump.integral_translatedStepLaw _ hint hmean⟩

private theorem tendsto_iid_centered_sum {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real
      {z | η * (n : ℝ) < |∑ i, ((z i : ℝ) + γ)|}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  let _ : IsProbabilityMeasure (centeredIncrementLaw μ γ) := by
    unfold centeredIncrementLaw
    infer_instance
  obtain ⟨hint, hmean⟩ := nongeneric_centered_integrable h hγ
  have hmax := RandomJumpBridge.tendsto_pi_maxPrefix (centeredIncrementLaw μ γ) hint hmean η hη
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hmax
  let F : Set (Fin (n - 1) → ℝ) := {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * (n : ℝ) <
    |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|}
  have hF : MeasurableSet F := by
    rw [show F = ⋃ k : ℕ, {y : Fin (n - 1) → ℝ | k ≤ n - 1 ∧ η * (n : ℝ) <
      |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|} by
        ext y; simp [F]]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ n - 1
    · simpa only [hk, true_and] using measurableSet_lt measurable_const (by fun_prop)
    · simp [hk]
  let A : Set (Fin (n - 1) → ℤ) := {z | η * (n : ℝ) < |∑ i, ((z i : ℝ) + γ)|}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hmap : (Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ) =
      (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).map (integerCentering γ) :=
    pi_centered_eq_map_integerCentering μ γ (n - 1)
  rw [hmap, map_measureReal_apply (measurableEmbedding_integerCentering γ _).measurable hF]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  refine ⟨n - 1, le_rfl, ?_⟩
  simpa [integerCentering] using hz

private theorem tendsto_iid_large_count {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real
      {z | ∃ j, δ * (n : ℝ) < (z j : ℝ) + 1}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hintNat := nongeneric_integrable h
  have htail := BGW.Probability.OneLargeJump.tendsto_nat_mul_measureReal_Ioi
    (μ.map (fun k : ℕ => (k : ℝ))) (by
      apply (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable
        (measurable_of_countable _).aemeasurable).2
      exact hintNat) hδ
  have htail' : Tendsto (fun n : ℕ => (n : ℝ) * μ.real {k | δ * (n : ℝ) < (k : ℝ)})
      atTop (𝓝 0) := by
    apply htail.congr'
    filter_upwards [] with n
    rw [map_measureReal_apply (measurable_of_countable _) measurableSet_Ioi]
    rfl
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) htail'
  let A : Set (Fin (n - 1) → ℤ) := {z | ∃ j, δ * (n : ℝ) < (z j : ℝ) + 1}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  calc
    _ ≤ ∑ j : Fin (n - 1),
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real
          {z | δ * (n : ℝ) < (z j : ℝ) + 1} := by
      change (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real A ≤ _
      rw [show A = ⋃ j, {z : Fin (n - 1) → ℤ | δ * (n : ℝ) < (z j : ℝ) + 1} by
        ext z; simp [A]]
      exact measureReal_iUnion_fintype_le _
    _ = ∑ _j : Fin (n - 1), μ.real {k | δ * (n : ℝ) < (k : ℝ)} := by
      apply Finset.sum_congr rfl
      intro j _
      have hAj : MeasurableSet {z : ℤ | δ * (n : ℝ) < (z : ℝ) + 1} :=
        (Set.to_countable _).measurableSet
      have hevent : {z : Fin (n - 1) → ℤ | δ * (n : ℝ) < (z j : ℝ) + 1} =
          (fun z => z j) ⁻¹' {z : ℤ | δ * (n : ℝ) < (z : ℝ) + 1} := rfl
      rw [hevent, ← map_measureReal_apply (measurable_pi_apply j) hAj]
      rw [Measure.pi_map_eval]
      simp only [measure_univ, Finset.prod_const_one, one_smul]
      rw [incrementLaw, map_measureReal_apply (measurable_of_countable _) hAj]
      congr 1
      ext k
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      push_cast
      ring_nf
    _ = (n - 1 : ℕ) * μ.real {k | δ * (n : ℝ) < (k : ℝ)} := by
      simp
    _ ≤ (n : ℝ) * μ.real {k | δ * (n : ℝ) < (k : ℝ)} := by
      gcongr
      exact_mod_cast Nat.sub_le n 1

private theorem sum_deletedIncrements {n : ℕ} (ω : Fin n → ℕ) :
    (∑ i, deletedIncrements n ω i) = (deletedMaximumWord (List.ofFn ω)).sum := by
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  by_cases hn : n = 0
  · subst n
    rfl
  have hne : List.ofFn ω ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at hlen
    exact hn hlen
  have hlen : (deletedMaximumWord (List.ofFn ω)).length = n - 1 := by
    simpa only [List.length_ofFn] using length_deletedMaximumWord hne
  apply List.ext_getElem (by simp only [List.length_ofFn, hlen])
  intro k hk₁ hk₂
  have hk : k < n - 1 := by rwa [← hlen]
  simp only [deletedIncrements, List.getD_eq_getElem _ _ hk₂, List.getElem_ofFn]

private theorem max_sub_normalized_error_le {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t : PlaneTree =>
        ε < |(PlaneTree.maxDegree t : ℝ) / (γ * (n : ℝ)) - 1|)) atTop (𝓝 0) := by
  have hγpos : 0 < γ := by
    have hm := h.mean_lt_one
    rw [hγ] at hm
    linarith
  let η : ℝ := ε * γ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, γ < η * (n : ℝ) := by
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually_gt_atTop γ
  have hbad := tendsto_iid_centered_sum h hγ hη
  have hsum := hbad.add h.tendsto_tvDist_deletedIncrements
  rw [add_zero] at hsum
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [hsmall] with n hnγ
  let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ n) := by
    unfold bridgeCountsLaw
    infer_instance
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hlaw := conditioned_maxDegree_event μ (n := n)
    ({r : ℕ | ε < |(r : ℝ) / (γ * (n : ℝ)) - 1|} : Set ℕ)
  have hreal : ((bienaymeLaw μ)[|sizeEvent n]).real
      (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t : PlaneTree =>
        ε < |(PlaneTree.maxDegree t : ℝ) / (γ * (n : ℝ)) - 1|) =
      (bridgeCountsLaw μ n).real {ω | ε <
        |(listMaxDegree (List.ofFn ω) : ℝ) / (γ * (n : ℝ)) - 1|} := by
    have hset : (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t : PlaneTree =>
        ε < |(PlaneTree.maxDegree t : ℝ) / (γ * (n : ℝ)) - 1|) =
        PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈
          {r : ℕ | ε < |(r : ℝ) / (γ * (n : ℝ)) - 1|}} := by
      ext T
      constructor
      · rintro ⟨t, rfl, ht⟩
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, rfl, ht⟩
    rw [hset]
    unfold Measure.real
    rw [hlaw]
    rfl
  rw [hreal]
  let A : Set (Fin (n - 1) → ℤ) :=
    {z | η * (n : ℝ) < |∑ i, ((z i : ℝ) + γ)|}
  let B : Set (Fin n → ℕ) := {ω | ω ∈ countBridges n ∧ ε <
    |(listMaxDegree (List.ofFn ω) : ℝ) / (γ * (n : ℝ)) - 1|}
  calc
    (bridgeCountsLaw μ n).real {ω | ε <
        |(listMaxDegree (List.ofFn ω) : ℝ) / (γ * (n : ℝ)) - 1|} =
        (bridgeCountsLaw μ n).real B := by
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [ProbabilityTheory.ae_cond_mem
        (μ := Measure.pi fun _ : Fin n => μ)
        (Set.to_countable (countBridges n)).measurableSet] with ω hω
      simp only [Set.mem_ofPred_eq, B, hω, true_and]
    _ ≤ ((bridgeCountsLaw μ n).map (deletedIncrements n)).real A := by
      rw [map_measureReal_apply (measurable_of_countable _) (Set.to_countable A).measurableSet]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ω ⟨hω, hb⟩
      have hbridge : (List.ofFn ω).sum + 1 = (List.ofFn ω).length := by
        change (∑ i, ω i) + 1 = n at hω
        simpa only [List.sum_ofFn, List.length_ofFn] using hω
      have hmax := maxDegree_eq_neg_deleted_sum hbridge
      rw [← sum_deletedIncrements] at hmax
      have hrealmax : (listMaxDegree (List.ofFn ω) : ℝ) =
          -(∑ i, deletedIncrements n ω i : ℝ) := by exact_mod_cast hmax
      have hn : n ≠ 0 := by
        intro hn
        subst n
        simp at hbridge
      have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hne : γ * (n : ℝ) ≠ 0 := mul_ne_zero hγpos.ne' hnR.ne'
      have hsubcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
      have heq : -(∑ i, deletedIncrements n ω i : ℝ) / (γ * (n : ℝ)) - 1 =
          -((∑ i, ((deletedIncrements n ω i : ℝ) + γ)) + γ) /
            (γ * (n : ℝ)) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hsubcast]
        field_simp
        ring
      rw [hrealmax, heq, abs_div, abs_neg, abs_of_pos (mul_pos hγpos hnR)] at hb
      change η * (n : ℝ) < |∑ i, ((deletedIncrements n ω i : ℝ) + γ)|
      rw [lt_div_iff₀ (mul_pos hγpos hnR)] at hb
      have htri : |(∑ i, ((deletedIncrements n ω i : ℝ) + γ)) + γ| ≤
          |(∑ i, ((deletedIncrements n ω i : ℝ) + γ))| + |γ| := abs_add_le _ _
      rw [abs_of_pos hγpos] at htri
      change ε * (γ * (n : ℝ)) < _ at hb
      dsimp [η] at hnγ ⊢
      nlinarith
    _ ≤ (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real A +
        tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
          (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) := by
      exact measureReal_le_add_tvDist _ _ A (Set.to_countable A).measurableSet

private theorem deleted_event_le_iid_add_tv {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (n : ℕ) (A : Set (Fin (n - 1) → ℤ)) :
    ((bridgeCountsLaw μ n).map (deletedIncrements n)).real A ≤
      (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real A +
        tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
          (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) := by
  let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ n) := by
    unfold bridgeCountsLaw
    infer_instance
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  exact measureReal_le_add_tvDist _ _ A (Set.to_countable A).measurableSet

end

end BGW.LocallyFinite
