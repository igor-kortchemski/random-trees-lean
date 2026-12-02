/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomMaps.ScoopLawAuxFreeBase
import Mathlib.Probability.ConditionalProbability
import all BGW.RandomMaps.ScoopLawAuxWeights

/-! Countable perimeter and size partitions for conditional scoop laws. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open BGW.PlaneTree
open scoped ENNReal NNReal Classical Function

namespace BGW.RandomMaps

/-- Discrete measurable structure on maps of [KortchemskiRichier2020]. -/
local instance optionalBoundaryMapPartitionMeasurableSpace : MeasurableSpace OptionalBoundaryMap := ⊤

private theorem normalize_smul_eq {α : Type*} [MeasurableSpace α]
    (c x : ℝ≥0∞) (ν : Measure α) (h0 : c * x ≠ 0) (hTop : c * x ≠ ∞) :
    (c * x)⁻¹ • (c • ν) = x⁻¹ • ν := by
  have hc0 : c ≠ 0 := fun hc => h0 (by simp [hc])
  have hx0 : x ≠ 0 := fun hx => h0 (by simp [hx])
  have hcTop : c ≠ ∞ := fun hc => hTop (by simp [hc, hx0])
  have hxTop : x ≠ ∞ := fun hx => hTop (by simp [hx, hc0])
  have hInv : (c * x)⁻¹ = c⁻¹ * x⁻¹ := by
    exact ENNReal.mul_inv (Or.inl hc0) (Or.inl hcTop)
  rw [hInv, smul_smul]
  have hscalar : c⁻¹ * x⁻¹ * c = x⁻¹ := by
    calc
      c⁻¹ * x⁻¹ * c = c⁻¹ * c * x⁻¹ := by ac_rfl
      _ = x⁻¹ := by rw [ENNReal.inv_mul_cancel hc0 hcTop, one_mul]
  rw [hscalar]

private theorem fillingWeight_eq_zero_of_odd (q : ℕ → ℝ≥0) (M : Σ m, BoundaryMap m)
    (hp : ¬ Even M.2.perimeter) : fillingWeight q M = 0 := by
  rcases M with ⟨m, M⟩
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [fillingWeight_ofRaw, rawFillingWeight]
  apply fillingProduct_eq_zero_of_odd q R
  simpa only [BoundaryMap.perimeter_ofRaw] using hp

private theorem fillingPartition_eq_zero_of_odd (q : ℕ → ℝ≥0) (p : ℕ)
    (hp : ¬ Even p) : fillingPartition q p = 0 := by
  rw [fillingPartition]
  apply ENNReal.tsum_eq_zero.mpr
  intro F
  have hw : fillingWeight q F.1 = 0 :=
    fillingWeight_eq_zero_of_odd q F.1 (by rwa [F.2.2])
  simp [hw]

/-- Under the per-degree Ric17 equations, even BGW size cells have zero mass. -/
private theorem bienaymeLaw_evenSizeMass_eq_zero (q : ℕ → ℝ≥0)
    (R : Ric17ScoopIdentification q) (k : ℕ) :
    BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
      (BGW.LocallyFinite.sizeEvent (2 * k)) = 0 := by
  have hνodd (n : ℕ) (hn : ¬ Even n) : R.ν n = 0 := by
    have hnpos : 1 ≤ n := by
      by_contra hzero
      have : n = 0 := by omega
      subst n
      exact hn ⟨0, rfl⟩
    have hdeg := R.degree_eq n hnpos
    rw [fillingPartition_eq_zero_of_odd q n hn, zero_mul] at hdeg
    have ha : (R.a : ℝ≥0∞) ^ (n - 1) ≠ 0 :=
      pow_ne_zero _ (ENNReal.coe_ne_zero.mpr R.a_pos.ne')
    exact (mul_eq_zero.mp hdeg.symm).resolve_left ha
  cases k with
  | zero => simp [BGW.LocallyFinite.sizeEvent_zero]
  | succ k =>
    rw [BGW.LocallyFinite.bienaymeLaw_sizeEvent]
    apply ENNReal.tsum_eq_zero.mpr
    intro t
    by_cases ht : t.size = 2 * (k + 1)
    · rw [ite_eq_left ht]
      by_contra hw
      have hodd := tree_size_odd_of_weight_ne_zero
        (fun n => R.ν.toMeasure {n}) (fun n hn => by
          rw [PMF.toMeasure_apply_singleton R.ν n (measurableSet_singleton n)]
          exact hνodd n hn) t hw
      rw [ht] at hodd
      obtain ⟨j, hj⟩ := hodd
      omega
    · rw [ite_eq_right ht]

private theorem map_cells_disjoint :
    Pairwise (Disjoint on perimeterEvent) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun M hi hj => hij ?_
  cases M with
  | none =>
    rw [none_mem_perimeterEvent] at hi hj
    omega
  | some M =>
    rw [some_mem_perimeterEvent] at hi hj
    omega

private theorem map_cell_subset_tail {k j : ℕ} (hj : k ≤ j) :
    perimeterEvent j ⊆ atLeastPerimeterEvent k := by
  intro M hM
  cases M with
  | none =>
    rw [none_mem_perimeterEvent] at hM
    rw [none_mem_atLeastPerimeterEvent]
    omega
  | some M =>
    rw [some_mem_perimeterEvent] at hM
    rw [some_mem_atLeastPerimeterEvent]
    omega

private theorem map_tail_ae_union (μ : Measure OptionalBoundaryMap) (k : ℕ)
    (hEven : ∀ᵐ M ∂μ, ∀ N, M = some N → Even N.2.perimeter) :
    atLeastPerimeterEvent k =ᵐ[μ] ⋃ j : {j : ℕ // k ≤ j}, perimeterEvent j.1 := by
  filter_upwards [hEven] with M hEven
  apply propext
  rw [Set.mem_iUnion]
  refine ⟨?_, fun ⟨j, hj⟩ => map_cell_subset_tail j.2 hj⟩
  cases M with
  | none =>
    intro h
    have hk := (none_mem_atLeastPerimeterEvent k).mp h
    subst k
    exact ⟨⟨0, le_rfl⟩, (none_mem_perimeterEvent 0).mpr rfl⟩
  | some M =>
    intro h
    obtain ⟨j, hj⟩ := hEven M rfl
    rw [some_mem_atLeastPerimeterEvent] at h
    exact ⟨⟨j, by omega⟩, (some_mem_perimeterEvent j M).mpr (by omega)⟩

private theorem size_cells_disjoint :
    Pairwise (Disjoint on fun j : ℕ => BGW.LocallyFinite.sizeEvent (2 * j + 1)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun T hi hj => hij ?_
  have hi' := hi.2
  have hj' := hj.2
  omega

private theorem tree_tail_ae_union (q : ℕ → ℝ≥0) (R : Ric17ScoopIdentification q) (k : ℕ) :
    BGW.StableTrees.Attraction.sizeGeEvent (2 * k + 1)
      =ᵐ[BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure]
        ⋃ j : {j : ℕ // k ≤ j}, BGW.LocallyFinite.sizeEvent (2 * j.1 + 1) := by
  have hEven : ∀ j : ℕ, ∀ᵐ T ∂BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure,
      T ∉ BGW.LocallyFinite.sizeEvent (2 * j) :=
    fun j => compl_mem_ae_iff.mpr (bienaymeLaw_evenSizeMass_eq_zero q R j)
  filter_upwards [R.finite_ae, ae_all_iff.mpr hEven] with T hT hOdd
  apply propext
  rw [Set.mem_iUnion]
  change (¬ BGW.LocallyFinite.FiniteVertices T ∨
    2 * k + 1 ≤ {u | BGW.LocallyFinite.Present T u}.ncard) ↔ _
  constructor
  · rintro (hInf | hSize)
    · exact (hInf hT).elim
    let n := {u | BGW.LocallyFinite.Present T u}.ncard
    have hn : n ≠ 2 * (n / 2) := fun h => hOdd (n / 2) ⟨hT, h⟩
    exact ⟨⟨n / 2, by omega⟩, hT, show n = 2 * (n / 2) + 1 by omega⟩
  · rintro ⟨j, _, hj⟩
    have hj' := j.2
    exact Or.inr (by omega)

private theorem map_restrict_apply_partition {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable ι] (μ : Measure α) {A : Set α} {C : ι → Set α}
    (hUnion : A =ᵐ[μ] ⋃ j, C j) (hd : Pairwise (Disjoint on C))
    (hm : ∀ j, MeasurableSet (C j)) {f : α → β} (hf : Measurable f)
    {S : Set β} (hS : MeasurableSet S) :
    Measure.map f (μ.restrict A) S = ∑' j, Measure.map f (μ.restrict (C j)) S := by
  simp only [Measure.map_apply hf hS]
  rw [Measure.restrict_congr_set hUnion]
  exact Measure.restrict_iUnion_apply hd hm (hf hS)

private theorem map_tail_restrict_eq {μ : Measure OptionalBoundaryMap}
    (hEven : ∀ᵐ M ∂μ, ∀ N, M = some N → Even N.2.perimeter)
    {q : ℕ → ℝ≥0} (R : Ric17ScoopIdentification q) (k : ℕ) (c : ℝ≥0∞)
    {β : Type*} [MeasurableSpace β] {f : OptionalBoundaryMap → β}
    {g : BGW.LocallyFinite.Tree → β} (hf : Measurable f) (hg : Measurable g)
    (hCell : ∀ j, k ≤ j → Measure.map f (μ.restrict (perimeterEvent j)) =
      c • Measure.map g ((BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure).restrict
        (BGW.LocallyFinite.sizeEvent (2 * j + 1)))) :
    Measure.map f (μ.restrict (atLeastPerimeterEvent k)) =
      c • Measure.map g ((BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure).restrict
        (BGW.StableTrees.Attraction.sizeGeEvent (2 * k + 1))) := by
  ext S hS
  rw [map_restrict_apply_partition μ (map_tail_ae_union μ k hEven)
    (fun i j hij => map_cells_disjoint (Subtype.val_injective.ne hij)) (fun _ => by trivial)
    hf hS]
  rw [Measure.smul_apply, smul_eq_mul,
    map_restrict_apply_partition _ (tree_tail_ae_union q R k)
      (fun i j hij => size_cells_disjoint (Subtype.val_injective.ne hij))
      (fun j => BGW.LocallyFinite.measurableSet_sizeEvent (2 * j.1 + 1)) hg hS,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [hCell j.1 j.2, Measure.smul_apply, smul_eq_mul]

private theorem map_restrict_mass {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (A : Set α) {f : α → β} (hf : Measurable f) :
    Measure.map f (μ.restrict A) Set.univ = μ A := by
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]

private theorem map_cond_of_restrict_eq {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (A : Set α) (B : Set β) (c : ℝ≥0∞)
    {f : α → γ} {g : β → γ} (hf : Measurable f) (hg : Measurable g)
    (h : Measure.map f (μ.restrict A) = c • Measure.map g (ν.restrict B))
    (h0 : μ A ≠ 0) (hTop : μ A ≠ ∞) :
    Measure.map f (μ[|A]) = Measure.map g (ν[|B]) := by
  have hMass := congrArg (fun m : Measure γ => m Set.univ) h
  simp only [Measure.smul_apply, smul_eq_mul, map_restrict_mass _ _ hf,
    map_restrict_mass _ _ hg] at hMass
  simp only [ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hg.aemeasurable, h, hMass]
  exact normalize_smul_eq c (ν B) _ (hMass ▸ h0) (hMass ▸ hTop)

private theorem map_ae_even_of_tsum (μ : Measure OptionalBoundaryMap) (w : OptionalBoundaryMap → ℝ≥0∞)
    (hμ : ∀ S : Set OptionalBoundaryMap, μ S = ∑' M, if M ∈ S then w M else 0)
    (hOdd : ∀ M : Σ m, BoundaryMap m, ¬ Even M.2.perimeter → w (some M) = 0) :
    ∀ᵐ M ∂μ, ∀ N, M = some N → Even N.2.perimeter := by
  rw [ae_iff, hμ]
  apply ENNReal.tsum_eq_zero.mpr
  intro M
  split_ifs with hM
  · cases M with
    | none => exact (hM (by simp)).elim
    | some M =>
      apply hOdd M
      intro h
      apply hM
      intro N hN
      cases hN
      exact h
  · rfl

/-- Odd-perimeter map cells have zero Boltzmann mass. -/
private theorem mapOddPerimeterMass_eq_zero (q : ℕ → ℝ≥0) (k : ℕ) :
    mapBoltzmannMeasure q
      {M | match M with | none => False | some N => N.2.perimeter = 2 * k + 1} = 0 := by
  rw [ScoopLaw.mapBoltzmannMeasure_apply_tsum _ _ (by trivial)]
  apply ENNReal.tsum_eq_zero.mpr
  intro M
  cases M with
  | none => simp
  | some N =>
    by_cases h : N.2.perimeter = 2 * k + 1
    · have hOdd : ¬ Even N.2.perimeter := by
        rintro ⟨j, hj⟩
        omega
      simp [ScoopLaw.mapWeight_eq_zero_of_odd q N hOdd]
    · simp [h]

private theorem boltzmann_ae_even (q : ℕ → ℝ≥0) :
    ∀ᵐ M ∂mapBoltzmannMeasure q, ∀ N, M = some N → Even N.2.perimeter := by
  have hOdd (k : ℕ) : ∀ᵐ M ∂mapBoltzmannMeasure q,
      M ∉ {M | match M with | none => False | some N => N.2.perimeter = 2 * k + 1} :=
    compl_mem_ae_iff.mpr (mapOddPerimeterMass_eq_zero q k)
  filter_upwards [ae_all_iff.mpr hOdd] with M hM N hN
  subst M
  have h : N.2.perimeter ≠ 2 * (N.2.perimeter / 2) + 1 := hM (N.2.perimeter / 2)
  exact ⟨N.2.perimeter / 2, by omega⟩

private theorem free_measure_ae_even (q : ℕ → ℝ≥0) (r : ℝ≥0) :
    ∀ᵐ M ∂ric17FreePerimeterMeasure q r, ∀ N, M = some N → Even N.2.perimeter :=
  map_ae_even_of_tsum _ _
    (fun S => ScoopLaw.ric17FreePerimeterMeasure_apply_tsum q r S (by trivial))
    (fun M h => by simp [ric17FreePerimeterWeight, fillingWeight_eq_zero_of_odd q M h])

private theorem cell_mass_smul_map_cond {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (A : Set α) {f : α → β} (hf : Measurable f) (hT : μ A ≠ ∞) :
    μ A • Measure.map f (μ[|A]) = Measure.map f (μ.restrict A) := by
  by_cases h0 : μ A = 0
  · simp [h0, Measure.restrict_eq_zero.mpr h0]
  · rw [ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel h0 hT, one_smul]

end BGW.RandomMaps
