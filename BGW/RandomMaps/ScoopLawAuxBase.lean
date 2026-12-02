/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.Scoop
import all BGW.RandomMaps.ScoopLawAuxWeights
import all BGW.RandomMaps.ScoopLawAuxSums
import all BGW.RandomMaps.ScoopLawAuxSplitWeights

/-! # Filling weights and normalized counting measures

Filling-fibre sums and normalized atomic cell masses for the scoop law.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

/-! ## Filling weights and normalized counting measures -/

/-- Boundary maps of [KortchemskiRichier2020], extended by the perimeter-zero vertex map
`† = none`. -/
abbrev OptionalBoundaryMap : Type := Option (Σ m, BoundaryMap m)

/-- The raw face product, with zero weight whenever a face has odd degree. -/
def rawMapWeight (q : ℕ → ℝ≥0) {m : ℕ} (R : RawBoundaryMap m) : ℝ≥0 :=
  ∏ f : OrbitClass R.rotation.facePerm,
    if Even (R.rotation.faceDegree f) then q (R.rotation.faceDegree f / 2) else 0

/-- The raw Boltzmann weight computes as the product of its face weights. -/
theorem rawMapWeight_eq_faceProduct (q : ℕ → ℝ≥0) {m : ℕ} (R : RawBoundaryMap m) :
    rawMapWeight q R =
      ∏ f : OrbitClass R.rotation.facePerm,
        if Even (R.rotation.faceDegree f) then q (R.rotation.faceDegree f / 2) else 0 := by
  rfl

/-- Rooted isomorphisms preserve the raw Boltzmann face product. -/
private theorem rawMapWeight_eq_of_iso (q : ℕ → ℝ≥0) {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : rawMapWeight q R = rawMapWeight q S := by
  exact faceProduct_eq_of_iso q h

/-- The Boltzmann face product on the rooted quotient. -/
def boundaryMapWeight (q : ℕ → ℝ≥0) {m : ℕ} : BoundaryMap m → ℝ≥0 :=
  BoundaryMap.elim (rawMapWeight q) fun _ _ => rawMapWeight_eq_of_iso q

/-- The representative computation of the quotient face product. -/
@[simp] theorem boundaryMapWeight_ofRaw (q : ℕ → ℝ≥0) {m : ℕ} (R : RawBoundaryMap m) :
    boundaryMapWeight q (BoundaryMap.ofRaw R) = rawMapWeight q R := by
  apply BoundaryMap.elim_ofRaw

/-- The Boltzmann weight of a map in [KortchemskiRichier2020], with weight one at `†`. -/
def mapWeight (q : ℕ → ℝ≥0) : OptionalBoundaryMap → ℝ≥0
  | none => 1
  | some M => boundaryMapWeight q M.2

/-- The vertex map has unit Boltzmann weight. -/
@[simp] theorem mapWeight_none (q : ℕ → ℝ≥0) : mapWeight q none = 1 := by
  rfl

/-- A nonvertex map has the quotient-level face-product weight. -/
@[simp] theorem mapWeight_some (q : ℕ → ℝ≥0) (M : Σ m, BoundaryMap m) :
    mapWeight q (some M) = boundaryMapWeight q M.2 := by
  rfl

/-- Odd-perimeter map cells have zero Boltzmann mass. -/
theorem ScoopLaw.mapWeight_eq_zero_of_odd (q : ℕ → ℝ≥0) (M : Σ m, BoundaryMap m)
    (hp : ¬ Even M.2.perimeter) : mapWeight q (some M) = 0 := by
  rcases M with ⟨m, M⟩
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [mapWeight_some, boundaryMapWeight_ofRaw, rawMapWeight]
  apply faceProduct_eq_zero_of_odd q R
  simpa only [BoundaryMap.perimeter_ofRaw] using hp


/-- The raw product over nonexternal faces, with odd-degree faces assigned weight zero. -/
@[expose] def rawFillingWeight (q : ℕ → ℝ≥0) {m : ℕ} (R : RawBoundaryMap m) : ℝ≥0 :=
  ∏ f ∈ Finset.univ.erase R.externalFace,
    if Even (R.rotation.faceDegree f) then q (R.rotation.faceDegree f / 2) else 0

/-- Rooted isomorphisms preserve the product over nonexternal faces. -/
private theorem rawFillingWeight_eq_of_iso (q : ℕ → ℝ≥0) {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) : rawFillingWeight q R = rawFillingWeight q S := by
  exact fillingProduct_eq_of_iso q h

/-- The nonexternal-face product on a filling, avoiding division by the root-face weight. -/
def fillingWeight (q : ℕ → ℝ≥0) (M : Σ m, BoundaryMap m) : ℝ≥0 :=
  BoundaryMap.elim (rawFillingWeight q) (fun _ _ => rawFillingWeight_eq_of_iso q) M.2

/-- The representative computation of the quotient filling weight. -/
@[simp] theorem fillingWeight_ofRaw (q : ℕ → ℝ≥0) {m : ℕ} (R : RawBoundaryMap m) :
    fillingWeight q ⟨m, BoundaryMap.ofRaw R⟩ = rawFillingWeight q R := by
  apply BoundaryMap.elim_ofRaw

/-- The external-face factor: `q k` at perimeter `2*k`, and zero at odd perimeter. -/
@[expose] def rootFaceWeight (q : ℕ → ℝ≥0) (M : Σ m, BoundaryMap m) : ℝ≥0 :=
  if Even M.2.perimeter then q (M.2.perimeter / 2) else 0

/-- Map weights factor into their root-face and remaining-face weights. -/
theorem ScoopLaw.mapWeight_eq_rootFaceWeight_mul_fillingWeight
    (q : ℕ → ℝ≥0) (M : Σ m, BoundaryMap m) :
    (mapWeight q (some M) : ℝ≥0∞) =
      ((rootFaceWeight q M * fillingWeight q M : ℝ≥0) : ℝ≥0∞) := by
  rcases M with ⟨m, M⟩
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [mapWeight_some, boundaryMapWeight_ofRaw, fillingWeight_ofRaw]
  have hfactor : rawMapWeight q R =
      rootFaceWeight q ⟨m, BoundaryMap.ofRaw R⟩ * rawFillingWeight q R := by
    calc
      rawMapWeight q R =
          (if Even (R.rotation.faceDegree R.externalFace) then
              q (R.rotation.faceDegree R.externalFace / 2) else 0) *
            rawFillingWeight q R := by
        rw [rawMapWeight, rawFillingWeight]
        exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ R.externalFace)).symm
      _ = _ := by
        rw [rootFaceWeight, BoundaryMap.perimeter_ofRaw, R.perimeter_eq_faceDegree]
  exact_mod_cast hfactor

/-- The simple-boundary partition function with the external face excluded. -/
@[expose] def fillingPartition (q : ℕ → ℝ≥0) (p : ℕ) : ℝ≥0∞ :=
  ∑' F : SimpleFilling p, (fillingWeight q F.1 : ℝ≥0∞)

/-- The product of filling weights along the odd-depth vertices of a scoop tree. -/
def scoopWeight (q : ℕ → ℝ≥0) (D : ScoopData) : ℝ≥0 :=
  ∏ᶠ b : BlackVertex D.1.1, fillingWeight q (D.2 b).1

/-- The root-face-free filling weight is the weight of the scoop decomposition. -/
theorem ScoopLaw.fillingWeight_eq_scoopEquiv_weight (q : ℕ → ℝ≥0)
    (M : Σ m, BoundaryMap m) : fillingWeight q M = scoopWeight q (scoopEquiv M) := by
  rcases M with ⟨m, M⟩
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [fillingWeight_ofRaw, scoopEquiv_apply, BoundaryMap.scoopSplit_ofRaw]
  let _ : Finite (BlackVertex R.scoopTree) :=
    Finite.of_injective (fun b : BlackVertex R.scoopTree => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex R.scoopTree)
  change rawFillingWeight q R = ∏ᶠ b : BlackVertex R.scoopTree,
    rawFillingWeight q (R.rawFilling (R.componentEquiv b))
  rw [finprod_eq_prod_of_fintype]
  rw [rawFillingWeight, raw_nonExternal_weight_factor]
  symm
  apply Fintype.prod_equiv R.componentEquiv
  intro c
  rfl

/-- Factoring the map weight through `scoopEquiv` retains exactly one external-face factor. -/
theorem map_scoopEquiv_weight (q : ℕ → ℝ≥0) (M : Σ m, BoundaryMap m) :
    (mapWeight q (some M) : ℝ≥0∞) =
      ((rootFaceWeight q M * scoopWeight q (scoopEquiv M) : ℝ≥0) : ℝ≥0∞) := by
  classical
  rcases M with ⟨m, M⟩
  obtain ⟨R, rfl⟩ := BoundaryMap.ofRaw_surjective M
  rw [mapWeight_some, boundaryMapWeight_ofRaw, scoopEquiv_apply,
    BoundaryMap.scoopSplit_ofRaw]
  have hfilling : scoopWeight q R.scoopSplit =
      ∏ c : R.Component, rawFillingWeight q (R.rawFilling c) := by
    let _ : Finite (BlackVertex R.scoopTree) :=
      Finite.of_injective (fun b : BlackVertex R.scoopTree => b.1) Subtype.val_injective
    let _ := Fintype.ofFinite (BlackVertex R.scoopTree)
    change (∏ᶠ b : BlackVertex R.scoopTree,
      rawFillingWeight q (R.rawFilling (R.componentEquiv b))) = _
    rw [finprod_eq_prod_of_fintype]
    apply Fintype.prod_equiv R.componentEquiv
    intro b
    rfl
  have hfactor : rawMapWeight q R = rootFaceWeight q ⟨m, BoundaryMap.ofRaw R⟩ *
      scoopWeight q R.scoopSplit := by
    calc
      rawMapWeight q R =
          (if Even (R.rotation.faceDegree R.externalFace) then
              q (R.rotation.faceDegree R.externalFace / 2) else 0) *
            rawFillingWeight q R := by
        rw [rawMapWeight, rawFillingWeight]
        exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ R.externalFace)).symm
      _ = _ := by
        rw [hfilling, show rawFillingWeight q R =
          (∏ c : R.Component, rawFillingWeight q (R.rawFilling c)) from
            raw_nonExternal_weight_factor q R, rootFaceWeight, BoundaryMap.perimeter_ofRaw,
          R.perimeter_eq_faceDegree]
  exact_mod_cast hfactor

/-- The size-at-least-two tree carrier used to index scoop fibres. -/
abbrev ScoopTree : Type := {t : PlaneTree // 2 ≤ t.size}

/-- Scoop data whose component tree is the prescribed tree. -/
abbrev ScoopFibre (t : ScoopTree) : Type := {D : ScoopData // D.1 = t}

/-- The total filling weight of one scoop-tree fibre. -/
@[expose] def scoopedTreeWeight (q : ℕ → ℝ≥0) (t : ScoopTree) : ℝ≥0∞ :=
  ∑' D : ScoopFibre t, (scoopWeight q D.1 : ℝ≥0∞)

/-- The alternating tree weight obtained by summing independently at every black vertex. -/
@[expose] def blackFillingWeight (q : ℕ → ℝ≥0) (t : PlaneTree) : ℝ≥0∞ :=
  ∏ᶠ b : BlackVertex t, fillingPartition q (childCount t b.1.1 + 1)

/-- **Filling-fibre sum:** independent filling sums give the alternating tree weight. -/
theorem sum_scoopWeight (q : ℕ → ℝ≥0) (t : ScoopTree) :
    scoopedTreeWeight q t = blackFillingWeight q t.1 := by
  classical
  let _ : Finite (BlackVertex t.1) :=
    Finite.of_injective (fun b : BlackVertex t.1 => b.1) Subtype.val_injective
  let _ := Fintype.ofFinite (BlackVertex t.1)
  let E : ScoopFibre t ≃ (∀ b : BlackVertex t.1,
      SimpleFilling (childCount t.1 b.1.1 + 1)) :=
    { toFun := fun D => D.2 ▸ D.1.2
      invFun := fun f => ⟨⟨t, f⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨u, f⟩, rfl⟩
        rfl
      right_inv := fun f => rfl }
  calc
    scoopedTreeWeight q t = ∑' f : (∀ b : BlackVertex t.1,
        SimpleFilling (childCount t.1 b.1.1 + 1)),
        (scoopWeight q (E.symm f) : ℝ≥0∞) := by
      simpa [scoopedTreeWeight] using
        E.tsum_eq (fun f => (scoopWeight q (E.symm f) : ℝ≥0∞))
    _ = ∑' f : (∀ b : BlackVertex t.1,
        SimpleFilling (childCount t.1 b.1.1 + 1)),
        ∏ b, (fillingWeight q (f b).1 : ℝ≥0∞) := by
      apply tsum_congr
      intro f
      simp [E, scoopWeight, finprod_eq_prod_of_fintype, ENNReal.ofNNReal_finsetProd]
    _ = ∏ b : BlackVertex t.1, ∑' F : SimpleFilling (childCount t.1 b.1.1 + 1),
        (fillingWeight q F.1 : ℝ≥0∞) :=
      tsum_pi_prod (M := fun b : BlackVertex t.1 =>
        SimpleFilling (childCount t.1 b.1.1 + 1))
        (v := fun _ F => (fillingWeight q F.1 : ℝ≥0∞))
    _ = blackFillingWeight q t.1 := by
      simp [blackFillingWeight, fillingPartition, finprod_eq_prod_of_fintype]

/-- The total alternating weight of trees of size `n`. -/
@[expose] def scoopTreeCellMass (q : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∑' t : {t : PlaneTree // t.size = n}, blackFillingWeight q t.1

/-- The discrete sigma-algebra makes every event on `OptionalBoundaryMap` measurable. -/
local instance optionalBoundaryMapMeasurableSpace : MeasurableSpace OptionalBoundaryMap := ⊤

/-- The unnormalized counting Boltzmann measure on maps of [KortchemskiRichier2020],
including `†`. -/
@[expose] def mapBoltzmannMeasure (q : ℕ → ℝ≥0) : Measure OptionalBoundaryMap :=
  Measure.sum fun M : OptionalBoundaryMap =>
    (mapWeight q M : ℝ≥0∞) • Measure.dirac M

/-- The Boltzmann measure of a map atom is its extended weight. -/
@[simp] theorem mapBoltzmannMeasure_singleton (q : ℕ → ℝ≥0) (M : OptionalBoundaryMap) :
    mapBoltzmannMeasure q {M} = (mapWeight q M : ℝ≥0∞) := by
  classical
  simp only [mapBoltzmannMeasure, Measure.sum_apply _ (measurableSet_singleton M),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton M), smul_eq_mul]
  rw [tsum_eq_single M (fun N hN => by simp [hN])]
  simp

/-- The event of perimeter exactly `2*k`. -/
def perimeterEvent (k : ℕ) : Set OptionalBoundaryMap :=
  {M | match M with | none => k = 0 | some N => N.2.perimeter = 2 * k}

/-- Membership in the exact perimeter-`2*k` event. -/
theorem mem_perimeterEvent (k : ℕ) (M : OptionalBoundaryMap) :
    M ∈ perimeterEvent k ↔
      (match M with | none => k = 0 | some N => N.2.perimeter = 2 * k) := by
  rfl

/-- The vertex map belongs exactly to the perimeter-zero cell. -/
@[simp] theorem none_mem_perimeterEvent (k : ℕ) :
    none ∈ perimeterEvent k ↔ k = 0 := by
  rfl

/-- Membership of a nonvertex map in the exact perimeter-`2*k` event. -/
@[simp] theorem some_mem_perimeterEvent (k : ℕ) (M : Σ m, BoundaryMap m) :
    some M ∈ perimeterEvent k ↔ M.2.perimeter = 2 * k := by
  rfl

/-- The event of perimeter at least `2*k`; `†` belongs only when `k = 0`. -/
def atLeastPerimeterEvent (k : ℕ) : Set OptionalBoundaryMap :=
  {M | match M with | none => k = 0 | some N => 2 * k ≤ N.2.perimeter}

/-- The vertex map belongs to a tail event exactly at threshold zero. -/
@[simp] theorem none_mem_atLeastPerimeterEvent (k : ℕ) :
    none ∈ atLeastPerimeterEvent k ↔ k = 0 := by
  rfl

/-- Membership of a nonvertex map in the at-least perimeter-`2*k` event. -/
@[simp] theorem some_mem_atLeastPerimeterEvent (k : ℕ) (M : Σ m, BoundaryMap m) :
    some M ∈ atLeastPerimeterEvent k ↔ 2 * k ≤ M.2.perimeter := by
  rfl

/-- Perimeter is zero precisely for the vertex map `†`. -/
theorem perimeterEvent_zero : perimeterEvent 0 = {none} := by
  ext M
  cases M with
  | none => simp
  | some N =>
    obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective N.2
    have hp : N.2.perimeter ≠ 0 := by
      rw [← hR, BoundaryMap.perimeter_ofRaw]
      exact R.perimeter_pos.ne'
    simp [hp]

theorem ScoopLaw.mapBoltzmannMeasure_apply_tsum (q : ℕ → ℝ≥0) (S : Set OptionalBoundaryMap)
    (hS : MeasurableSet S) :
    mapBoltzmannMeasure q S = ∑' M : OptionalBoundaryMap,
      if M ∈ S then (mapWeight q M : ℝ≥0∞) else 0 := by
  rw [mapBoltzmannMeasure, Measure.sum_apply _ hS]
  apply tsum_congr
  intro M
  by_cases hM : M ∈ S <;>
    simp [Measure.smul_apply, Measure.dirac_apply' _ hS, hM]

/-- The perimeter-zero Boltzmann mass is one. -/
theorem mapPerimeterMass_zero (q : ℕ → ℝ≥0) :
    mapBoltzmannMeasure q (perimeterEvent 0) = 1 := by
  rw [perimeterEvent_zero, mapBoltzmannMeasure_singleton, mapWeight_none]
  simp

/-- In positive perimeter cells, summing filling fibres leaves one factor `q k`. -/
theorem mapPerimeterMass_eq (q : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    mapBoltzmannMeasure q (perimeterEvent k) =
      (q k : ℝ≥0∞) * scoopTreeCellMass q (2 * k + 1) := by
  classical
  let n := 2 * k + 1
  have hn : 2 ≤ n := by omega
  let E : {t : ScoopTree | t.1.size = n} ≃ {t : PlaneTree // t.size = n} :=
    { toFun := fun t => ⟨t.1.1, t.2⟩
      invFun := fun t => ⟨⟨t.1, by omega⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    mapBoltzmannMeasure q (perimeterEvent k) = ∑' M : OptionalBoundaryMap,
        if M ∈ perimeterEvent k then (mapWeight q M : ℝ≥0∞) else 0 := by
      have hS : MeasurableSet (perimeterEvent k) := by trivial
      rw [mapBoltzmannMeasure, Measure.sum_apply _ hS]
      apply tsum_congr
      intro M
      by_cases hM : M ∈ perimeterEvent k <;>
        simp [Measure.smul_apply, Measure.dirac_apply' _ hS, hM]
    _ = ∑' M : Σ m, BoundaryMap m,
        if M.2.perimeter = 2 * k then (mapWeight q (some M) : ℝ≥0∞) else 0 := by
      rw [tsum_optionScoopLaw]
      simp [hk.ne']
    _ = ∑' D : ScoopData, if (scoopEquiv.symm D).2.perimeter = 2 * k then
        (mapWeight q (some (scoopEquiv.symm D)) : ℝ≥0∞) else 0 :=
      (scoopEquiv.symm.tsum_eq _).symm
    _ = ∑' D : ScoopData, if D.1.1.size = n then
        (mapWeight q (some D.glue) : ℝ≥0∞) else 0 := by
      apply tsum_congr
      intro D
      have hp : D.glue.2.perimeter = 2 * k ↔ D.1.1.size = n := by
        have h := D.perimeter_glue
        dsimp [n]
        omega
      have hp' : (scoopEquiv.symm D).2.perimeter = 2 * k ↔ D.1.1.size = n := by
        rw [scoopEquiv_symm_apply]
        exact hp
      simp only [scoopEquiv_symm_apply]
      exact if_congr hp' rfl rfl
    _ = ∑' D : ScoopData, if D.1.1.size = n then
        (q k : ℝ≥0∞) * (scoopWeight q D : ℝ≥0∞) else 0 := by
      apply tsum_congr
      intro D
      by_cases ht : D.1.1.size = n
      · have hp : D.glue.2.perimeter = 2 * k := by
          have h := D.perimeter_glue
          omega
        have hroot : rootFaceWeight q D.glue = q k := by
          simp [rootFaceWeight, hp]
        rw [ite_eq_left ht, map_scoopEquiv_weight, hroot]
        have he : scoopEquiv D.glue = D := by
          rw [← scoopEquiv_symm_apply D, Equiv.apply_symm_apply]
        rw [he, ite_eq_left ht]
        norm_cast
      · simp [ht]
    _ = ∑' t : ScoopTree, ∑' D : ScoopFibre t,
        if D.1.1.1.size = n then
          (q k : ℝ≥0∞) * (scoopWeight q D.1 : ℝ≥0∞) else 0 :=
      (ENNReal.tsum_fiberwise _ (fun D : ScoopData => D.1)).symm
    _ = ∑' t : ScoopTree, if t.1.size = n then
        (q k : ℝ≥0∞) * scoopedTreeWeight q t else 0 := by
      apply tsum_congr
      intro t
      by_cases ht : t.1.size = n
      · rw [ite_eq_left ht]
        calc
          (∑' D : ScoopFibre t, if D.1.1.1.size = n then
              (q k : ℝ≥0∞) * (scoopWeight q D.1 : ℝ≥0∞) else 0) =
              ∑' D : ScoopFibre t,
                (q k : ℝ≥0∞) * (scoopWeight q D.1 : ℝ≥0∞) := by
            apply tsum_congr
            intro D
            rw [ite_eq_left]
            simpa [D.2] using ht
          _ = (q k : ℝ≥0∞) * scoopedTreeWeight q t := ENNReal.tsum_mul_left
      · rw [ite_eq_right ht]
        apply ENNReal.tsum_eq_zero.mpr
        intro D
        rw [ite_eq_right]
        intro hD
        apply ht
        simpa [D.2] using hD
    _ = ∑' t : {t : ScoopTree | t.1.size = n},
        (q k : ℝ≥0∞) * scoopedTreeWeight q t.1 := by
      simpa [Set.indicator] using
        (tsum_subtype {t : ScoopTree | t.1.size = n}
          (fun t => (q k : ℝ≥0∞) * scoopedTreeWeight q t)).symm
    _ = (q k : ℝ≥0∞) * ∑' t : {t : ScoopTree | t.1.size = n},
        blackFillingWeight q t.1.1 := by
      rw [ENNReal.tsum_mul_left]
      congr 1
      apply tsum_congr
      intro t
      exact sum_scoopWeight q t.1
    _ = (q k : ℝ≥0∞) * scoopTreeCellMass q n := by
      congr 1
      exact E.tsum_eq (fun t => blackFillingWeight q t.1)

/-- In a positive tail, the factor `q j` remains in each perimeter-`2*j` contribution. -/
theorem mapAtLeastPerimeterMass_eq (q : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) :
    mapBoltzmannMeasure q (atLeastPerimeterEvent k) =
      ∑' j : {j : ℕ // k ≤ j},
        (q j.1 : ℝ≥0∞) * scoopTreeCellMass q (2 * j.1 + 1) := by
  classical
  have hcell (j : ℕ) (hj : k ≤ j) :
      (∑' M : {M : (Σ m, BoundaryMap m) // M.2.perimeter / 2 = j},
        (mapWeight q (some M.1) : ℝ≥0∞)) = mapBoltzmannMeasure q (perimeterEvent j) := by
    have hodd (M : (Σ m, BoundaryMap m)) (hw : (mapWeight q (some M) : ℝ≥0∞) ≠ 0) :
        Even M.2.perimeter := by
      by_contra hp
      simp [ScoopLaw.mapWeight_eq_zero_of_odd q M hp] at hw
    have hsupport : Function.support
        (fun M : {M : (Σ m, BoundaryMap m) // M.2.perimeter / 2 = j} =>
        (mapWeight q (some M.1) : ℝ≥0∞)) ⊆ {M | M.1.2.perimeter = 2 * j} := by
      intro M hM
      obtain ⟨a, ha⟩ := hodd M.1 hM
      dsimp at *
      omega
    let E : {M : {M : (Σ m, BoundaryMap m) // M.2.perimeter / 2 = j} //
        M.1.2.perimeter = 2 * j} ≃ {M : (Σ m, BoundaryMap m) // M.2.perimeter = 2 * j} :=
      { toFun := fun M => ⟨M.1.1, M.2⟩
        invFun := fun M => ⟨⟨M.1, by omega⟩, M.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hmap : mapBoltzmannMeasure q (perimeterEvent j) = ∑' M : (Σ m, BoundaryMap m),
        if M.2.perimeter = 2 * j then (mapWeight q (some M) : ℝ≥0∞) else 0 := by
      rw [ScoopLaw.mapBoltzmannMeasure_apply_tsum q _ (by trivial), tsum_optionScoopLaw]
      simp [show j ≠ 0 by omega]
    rw [hmap]
    calc
      (∑' M : {M : (Σ m, BoundaryMap m) // M.2.perimeter / 2 = j},
          (mapWeight q (some M.1) : ℝ≥0∞)) =
          ∑' M : {M : {M : (Σ m, BoundaryMap m) // M.2.perimeter / 2 = j} //
            M.1.2.perimeter = 2 * j},
            (mapWeight q (some M.1.1) : ℝ≥0∞) :=
        (tsum_subtype_eq_of_support_subset hsupport).symm
      _ = ∑' M : {M : (Σ m, BoundaryMap m) // M.2.perimeter = 2 * j},
          (mapWeight q (some M.1) : ℝ≥0∞) := by
        simpa [E] using E.tsum_eq (fun M => (mapWeight q (some M.1) : ℝ≥0∞))
      _ = ∑' M : {M : Σ m, BoundaryMap m | M.2.perimeter = 2 * j},
          (mapWeight q (some M.1) : ℝ≥0∞) := by
        let E0 : {M : Σ m, BoundaryMap m // M.2.perimeter = 2 * j} ≃
            {M : Σ m, BoundaryMap m | M.2.perimeter = 2 * j} :=
          { toFun := fun M => M
            invFun := fun M => M
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact E0.tsum_eq (fun M => (mapWeight q (some M.1) : ℝ≥0∞))
      _ = ∑' M : (Σ m, BoundaryMap m), if M.2.perimeter = 2 * j then
          (mapWeight q (some M) : ℝ≥0∞) else 0 := by
        simpa [Set.indicator] using
          (tsum_subtype {M : Σ m, BoundaryMap m | M.2.perimeter = 2 * j}
            (fun M => (mapWeight q (some M) : ℝ≥0∞)))
  calc
    mapBoltzmannMeasure q (atLeastPerimeterEvent k) = ∑' M : (Σ m, BoundaryMap m),
        if 2 * k ≤ M.2.perimeter then (mapWeight q (some M) : ℝ≥0∞) else 0 := by
      rw [ScoopLaw.mapBoltzmannMeasure_apply_tsum q _ (by trivial), tsum_optionScoopLaw]
      simp [hk.ne']
    _ = ∑' j : ℕ, ∑' M : {M : (Σ m, BoundaryMap m) // M.2.perimeter / 2 = j},
        if 2 * k ≤ M.1.2.perimeter then (mapWeight q (some M.1) : ℝ≥0∞) else 0 :=
      (ENNReal.tsum_fiberwise _ (fun M : (Σ m, BoundaryMap m) => M.2.perimeter / 2)).symm
    _ = ∑' j : ℕ, if k ≤ j then mapBoltzmannMeasure q (perimeterEvent j) else 0 := by
      apply tsum_congr
      intro j
      by_cases hj : k ≤ j
      · rw [ite_eq_left hj]
        calc
          (∑' M : {M : (Σ m, BoundaryMap m) // M.2.perimeter / 2 = j},
              if 2 * k ≤ M.1.2.perimeter then
                (mapWeight q (some M.1) : ℝ≥0∞) else 0) =
              ∑' M : {M : (Σ m, BoundaryMap m) // M.2.perimeter / 2 = j},
                (mapWeight q (some M.1) : ℝ≥0∞) := by
            apply tsum_congr
            intro M
            rw [ite_eq_left]
            omega
          _ = _ := hcell j hj
      · rw [ite_eq_right hj]
        apply ENNReal.tsum_eq_zero.mpr
        intro M
        rw [ite_eq_right]
        intro hM
        have hp : M.1.2.perimeter / 2 = j := M.2
        omega
    _ = ∑' j : {j : ℕ | k ≤ j}, mapBoltzmannMeasure q (perimeterEvent j.1) := by
      simpa [Set.indicator] using
        (tsum_subtype {j : ℕ | k ≤ j}
          (fun j => mapBoltzmannMeasure q (perimeterEvent j))).symm
    _ = ∑' j : {j : ℕ // k ≤ j}, mapBoltzmannMeasure q (perimeterEvent j.1) := by
      let E : {j : ℕ // k ≤ j} ≃ {j : ℕ | k ≤ j} :=
        { toFun := fun j => j
          invFun := fun j => j
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (E.tsum_eq (fun j => mapBoltzmannMeasure q (perimeterEvent j.1))).symm
    _ = _ := by
      apply tsum_congr
      intro j
      exact mapPerimeterMass_eq q (lt_of_lt_of_le hk j.2)


end BGW.RandomMaps

end
