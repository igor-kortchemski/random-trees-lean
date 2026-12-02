/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxTime
import all BGW.Probability.OneLargeJump.RandomJumpBridgeAuxPath

/-!
# Uniformity of the first-maximum position

On the strict-maximum event the first-maximum position is uniform whenever all strict cells have
the same mass.  The defect is bounded by twice the mass of the non-strict event.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.RandomJumpBridge

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Probability.OneLargeJump.ArmendarizLoulakis
open BGW.Probability.TotalVariation (tvDist_eq_tsum_abs)

noncomputable section

/-- Some coordinate is the unique strict maximum. -/
private def strictMaxEvent (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {z | ∃ k, alStrictMaxAt k z}

/-- The strict-maximum event is measurable. -/
private theorem measurableSet_strictMaxEvent (m : ℕ) : MeasurableSet (strictMaxEvent m) := by
  rw [show strictMaxEvent m = ⋃ k : Fin (m + 1), {z | alStrictMaxAt k z} by
    ext z; simp [strictMaxEvent]]
  exact MeasurableSet.iUnion fun k => al_strictMaxAt_measurableSet k

private theorem strictMaxAt_pairwise_disjoint {m : ℕ} :
    Set.univ.PairwiseDisjoint (fun k : Fin (m + 1) => {z : Fin (m + 1) → ℝ |
      alStrictMaxAt k z}) := by
  intro k _ l _ hkl
  simp only [Set.disjoint_left, Set.mem_ofPred_eq]
  intro z hk hl
  exact hkl ((firstMaxIndex_eq_of_strictMaxAt z hk).symm.trans
    (firstMaxIndex_eq_of_strictMaxAt z hl))

private theorem strictMaxEvent_eq_iUnion (m : ℕ) :
    strictMaxEvent m = ⋃ k : Fin (m + 1), {z | alStrictMaxAt k z} := by
  ext z
  simp [strictMaxEvent]

/-- The strict event is the disjoint union of its cells. -/
private theorem measureReal_strictMaxEvent {m : ℕ} (P : Measure (Fin (m + 1) → ℝ))
    [IsFiniteMeasure P] :
    P.real (strictMaxEvent m) = ∑ k : Fin (m + 1), P.real {z | alStrictMaxAt k z} := by
  rw [strictMaxEvent_eq_iUnion]
  simpa using measureReal_biUnion_finset (μ := P) (s := Finset.univ)
    (f := fun k : Fin (m + 1) => {z : Fin (m + 1) → ℝ | alStrictMaxAt k z})
    (by simpa using strictMaxAt_pairwise_disjoint (m := m))
    (fun k _ => al_strictMaxAt_measurableSet k)

private theorem strictMaxAt_subset_firstMax_fiber {m : ℕ} (k : Fin (m + 1)) :
    {z : Fin (m + 1) → ℝ | alStrictMaxAt k z} ⊆ {z | firstMaxIndex z = k} := by
  intro z hz
  exact firstMaxIndex_eq_of_strictMaxAt z hz

/-- Equal strict-cell masses make the first-maximum law uniform up to the non-strict defect. -/
private theorem tvDist_map_firstMax_le {m : ℕ} (P : Measure (Fin (m + 1) → ℝ))
    [IsProbabilityMeasure P]
    (hcell : ∀ k l : Fin (m + 1),
      P.real {z | alStrictMaxAt k z} = P.real {z | alStrictMaxAt l z}) :
    tvDist (P.map firstMaxIndex) (uniformOn Set.univ : Measure (Fin (m + 1))) ≤
      2 * P.real (strictMaxEvent m)ᶜ := by
  classical
  let U : ℝ := P.real (strictMaxEvent m)
  let B : ℝ := P.real (strictMaxEvent m)ᶜ
  let N : ℝ := (m + 1 : ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hBU : B = 1 - U := by
    dsimp [B, U]
    simpa only [probReal_univ] using
      (measureReal_compl (μ := P) (measurableSet_strictMaxEvent m))
  have hsumc : U = ∑ k : Fin (m + 1), P.real {z | alStrictMaxAt k z} :=
    measureReal_strictMaxEvent P
  let k0 : Fin (m + 1) := 0
  have hcval (k : Fin (m + 1)) : P.real {z | alStrictMaxAt k z} = U / N := by
    have hconst : (∑ _j : Fin (m + 1), P.real {z | alStrictMaxAt k0 z}) = N *
        P.real {z | alStrictMaxAt k0 z} := by
      simp [N, nsmul_eq_mul]
    have hsum : U = N * P.real {z | alStrictMaxAt k0 z} := by
      rw [hsumc]
      simp_rw [hcell _ k0]
      exact hconst
    rw [hcell k k0]
    apply (eq_div_iff hN.ne').2
    calc
      P.real {z | alStrictMaxAt k0 z} * N = N * P.real {z | alStrictMaxAt k0 z} :=
        mul_comm _ _
      _ = U := hsum.symm
  have hsuma : (∑ k : Fin (m + 1), P.real {z | firstMaxIndex z = k}) = 1 := by
    have h := sum_measureReal_preimage_singleton (μ := P) (Finset.univ : Finset (Fin (m + 1)))
      (f := firstMaxIndex) (fun k _ => al_firstMaxIndex_measurable (measurableSet_singleton k))
    simpa only [Set.preimage, Set.mem_singleton_iff, Finset.coe_univ,
      Set.preimage_univ, Set.mem_univ, Set.ofPred_true, probReal_univ] using h
  have hsum_diff :
      (∑ k : Fin (m + 1), (P.real {z | firstMaxIndex z = k} - U / N)) = B := by
    rw [Finset.sum_sub_distrib, hsuma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change 1 - (m + 1 : ℕ) * (U / N) = B
    rw [hBU]
    field_simp [hN.ne']
    ring
  have hcard : B / N ≥ 0 := div_nonneg measureReal_nonneg hN.le
  have hpoint (k : Fin (m + 1)) :
      |P.real {z | firstMaxIndex z = k} - 1 / N| ≤
        (P.real {z | firstMaxIndex z = k} - U / N) + B / N := by
    have hle : P.real {z | alStrictMaxAt k z} ≤ P.real {z | firstMaxIndex z = k} :=
      measureReal_mono (strictMaxAt_subset_firstMax_fiber k)
    rw [hcval k] at hle
    have hcabs : |U / N - 1 / N| = B / N := by
      rw [show U / N - 1 / N = -(B / N) by rw [hBU]; field_simp; ring,
        abs_neg, abs_of_nonneg hcard]
    calc
      |P.real {z | firstMaxIndex z = k} - 1 / N| =
          |(P.real {z | firstMaxIndex z = k} - U / N) + (U / N - 1 / N)| := by ring_nf
      _ ≤ |P.real {z | firstMaxIndex z = k} - U / N| + |U / N - 1 / N| := abs_add_le _ _
      _ = (P.real {z | firstMaxIndex z = k} - U / N) + B / N := by
        rw [hcabs, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [tvDist_eq_tsum_abs, tsum_fintype]
  simp_rw [map_measureReal_apply al_firstMaxIndex_measurable (measurableSet_singleton _)]
  simp only [Set.preimage, Set.mem_singleton_iff]
  have huniform (k : Fin (m + 1)) :
      (uniformOn Set.univ : Measure (Fin (m + 1))).real {k} = 1 / N := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, N]
  simp_rw [huniform]
  calc
    (∑ k : Fin (m + 1), |P.real {z | firstMaxIndex z = k} - 1 / N|) ≤
        ∑ k : Fin (m + 1), ((P.real {z | firstMaxIndex z = k} - U / N) + B / N) :=
      Finset.sum_le_sum fun k _ => hpoint k
    _ = 2 * B := by
      rw [Finset.sum_add_distrib, hsum_diff]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change B + (m + 1 : ℕ) * (B / N) = 2 * B
      field_simp [hN.ne']
      ring
    _ = 2 * P.real (strictMaxEvent m)ᶜ := rfl

/-- Exchangeability makes all conditioned strict-maximum cells equally likely. -/
private theorem cond_strictMaxAt_real_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {x : ℝ}
    {m : ℕ} (k l : Fin (m + 1)) :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin (m + 1) => ρ)
      {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}).real {z | alStrictMaxAt k z} =
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin (m + 1) => ρ)
      {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}).real {z | alStrictMaxAt l z} := by
  let R : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ => ρ
  let E : Set (Fin (m + 1) → ℝ) := {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}
  have hE : MeasurableSet E := measurableSet_Ioc.preimage
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
  have hcell (j : Fin (m + 1)) : alCell j Set.univ Set.univ x = E ∩ {z | alStrictMaxAt j z} := by
    ext z
    simp only [alCell, E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, true_and,
      and_comm]
  have heq := al_cell_measure ρ k Set.univ Set.univ x MeasurableSet.univ MeasurableSet.univ
  have heq' := al_cell_measure ρ l Set.univ Set.univ x MeasurableSet.univ MeasurableSet.univ
  have heqkl : R (E ∩ {z | alStrictMaxAt k z}) = R (E ∩ {z | alStrictMaxAt l z}) := by
    rw [← hcell k, ← hcell l]
    exact heq.trans heq'.symm
  change (ProbabilityTheory.cond R E).real {z | alStrictMaxAt k z} =
    (ProbabilityTheory.cond R E).real {z | alStrictMaxAt l z}
  rw [measureReal_def, measureReal_def, ProbabilityTheory.cond_apply hE,
    ProbabilityTheory.cond_apply hE, heqkl]

/-- On a large enough window, residual-prefix control excludes a tie at the first maximum. -/
private theorem strictMaxAt_firstMax_of_residual {m : ℕ} {η b x : ℝ} (hb : 0 < b)
    (z : Fin (m + 1) → ℝ) (hz : ∑ i, z i ∈ Set.Ioc x (x + 1))
    (hr : alResidual (firstMaxIndex z) z ∉ residualBad η b m)
    (hscale : 3 * η + 1 / b < x / b) :
    alStrictMaxAt (firstMaxIndex z) z := by
  intro j hj
  apply lt_of_le_of_ne (le_firstMaxIndex z j)
  intro heq
  obtain ⟨i, hi⟩ := exists_alResidual_eq_of_ne (firstMaxIndex z) z hj
  have hsmall := abs_apply_le_of_not_mem_residualBad hr i
  rw [hi, heq] at hsmall
  have hmax := abs_apply_sub_le_of_window z (firstMaxIndex z) hz
  have hfull := abs_finPrefix_le_of_not_mem_residualBad hr le_rfl
  have hxbound : x / b ≤ 3 * η + 1 / b := by
    have habs : |x| ≤ 3 * (η * b) + 1 := by
      calc
        |x| = |z (firstMaxIndex z) - (z (firstMaxIndex z) - x)| := by ring_nf
        _ ≤ |z (firstMaxIndex z)| + |z (firstMaxIndex z) - x| := abs_sub _ _
        _ ≤ 2 * (η * b) + (|finPrefix (alResidual (firstMaxIndex z) z) m| + 1) :=
          add_le_add hsmall hmax
        _ ≤ 3 * (η * b) + 1 := by linarith
    calc
      x / b ≤ |x| / b := div_le_div_of_nonneg_right (le_abs_self x) hb.le
      _ ≤ (3 * (η * b) + 1) / b := div_le_div_of_nonneg_right habs hb.le
      _ = 3 * η + 1 / b := by field_simp
  exact (not_lt_of_ge hxbound) hscale

/-- Conditioning charges only the conditioning window. -/
private theorem cond_real_compl_window (ρ : Measure ℝ) {x : ℝ} {n : ℕ} :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
      {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}).real
      {z | ∑ i, z i ∉ Set.Ioc x (x + 1)} = 0 := by
  have hE : MeasurableSet {z : Fin n → ℝ | ∑ i, z i ∈ Set.Ioc x (x + 1)} :=
    measurableSet_Ioc.preimage (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
  rw [show {z : Fin n → ℝ | ∑ i, z i ∉ Set.Ioc x (x + 1)} =
    {z : Fin n → ℝ | ∑ i, z i ∈ Set.Ioc x (x + 1)}ᶜ from rfl]
  rw [measureReal_def, ProbabilityTheory.cond_apply' hE.compl,
    Set.inter_compl_self, measure_empty, mul_zero, ENNReal.toReal_zero]

/-- Away from the conditioning event's complement, a non-strict maximum lies in the residual
bad event. -/
private theorem cond_strictMaxEvent_compl_le (ρ : Measure ℝ)
    {η b x : ℝ} (hb : 0 < b) (hscale : 3 * η + 1 / b < x / b) (m : ℕ) :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin (m + 1) => ρ)
      {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}).real (strictMaxEvent m)ᶜ ≤
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin (m + 1) => ρ)
      {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}).real
      {z | alResidual (firstMaxIndex z) z ∈ residualBad η b m} := by
  let P : Measure (Fin (m + 1) → ℝ) := ProbabilityTheory.cond (Measure.pi fun _ => ρ)
    {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}
  let E : Set (Fin (m + 1) → ℝ) := {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}
  let A : Set (Fin (m + 1) → ℝ) := {z | alResidual (firstMaxIndex z) z ∈ residualBad η b m}
  have hsub : (strictMaxEvent m)ᶜ ⊆ A ∪ Eᶜ := by
    intro z hz
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    · by_cases hzE : z ∈ E
      · exfalso
        apply hz
        exact ⟨firstMaxIndex z, strictMaxAt_firstMax_of_residual hb z hzE hzA hscale⟩
      · exact Or.inr hzE
  have hzE : P.real Eᶜ = 0 := cond_real_compl_window ρ
  calc
    P.real (strictMaxEvent m)ᶜ ≤ P.real (A ∪ Eᶜ) := measureReal_mono hsub
    _ ≤ P.real A + P.real Eᶜ := measureReal_union_le _ _
    _ = P.real A := by rw [hzE, add_zero]

end

end BGW.Probability.OneLargeJump.RandomJumpBridge
