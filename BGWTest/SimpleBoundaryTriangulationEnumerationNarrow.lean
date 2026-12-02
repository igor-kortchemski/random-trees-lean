/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomMaps.SimpleBoundaryTriangulationEnumeration
import BGW.RandomMaps.Scoop

/-!
# Narrow checks for simple-boundary triangulation enumeration

Ordinary-import test of every enumeration item, including a fresh monogon.
-/

noncomputable section

namespace BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationNarrow

open BGW.RandomMaps
open scoped ENNReal NNReal
open Equiv Equiv.Perm

private def monogonEdge : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private def monogonVertex : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2

private theorem monogon_connected : RotationConnected monogonEdge monogonVertex := by
  apply (rotationConnected_iff _ _).mpr
  intro d e
  fin_cases d <;> fin_cases e <;>
    first
    | exact ⟨[], by simp, rfl⟩
    | exact ⟨[monogonEdge], by simp, by decide⟩
    | exact ⟨[monogonVertex], by simp, by decide⟩
    | exact ⟨[monogonVertex, monogonVertex], by simp, by decide⟩
    | exact ⟨[monogonVertex, monogonEdge], by simp, by decide⟩
    | exact ⟨[monogonEdge, monogonVertex], by simp, by decide⟩
    | exact ⟨[monogonVertex, monogonVertex, monogonEdge], by simp, by decide⟩
    | exact ⟨[monogonEdge, monogonVertex, monogonVertex], by simp, by decide⟩

private theorem sameCycle_invariant {D ι : Type*} [Finite D]
    (f : Perm D) (c : D → ι) (hc : ∀ d, c (f d) = c d) {a b : D}
    (hab : f.SameCycle a b) : c a = c b := by
  obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
  have hp (n : ℕ) : c ((f ^ n) a) = c a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_apply, hc]
      exact ih
  rw [← hn, hp]

private theorem orbitCard_of_representatives {D : Type*} [Finite D] (f : Perm D) {k : ℕ}
    (label : D → Fin k) (representative : Fin k → D)
    (hlabel : ∀ d, label (f d) = label d)
    (hrep : ∀ d, f.SameCycle d (representative (label d)))
    (hround : ∀ i, label (representative i) = i) : Nat.card (OrbitClass f) = k := by
  let e : OrbitClass f ≃ Fin k :=
    { toFun := Quotient.lift label (fun _ _ hab =>
        sameCycle_invariant f label hlabel hab)
      invFun := fun i => orbit f (representative i)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | _ d =>
          simp only [orbit_eq_mk]
          exact Quotient.sound (hrep d).symm
      right_inv := by
        intro i
        simp only [orbit_eq_mk]
        exact hround i }
  simpa using Nat.card_congr e

private theorem monogon_vertex_card :
    Nat.card (OrbitClass monogonVertex) = 2 := by
  apply orbitCard_of_representatives _ (fun d : Fin 4 => if d = 3 then 1 else 0)
    (fun i : Fin 2 => if i = 1 then 3 else 0)
  · intro d
    fin_cases d <;> decide +revert
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
  · intro i
    fin_cases i <;> decide

private theorem monogon_face_card :
    Nat.card (OrbitClass (monogonEdge.trans monogonVertex)) = 2 := by
  apply orbitCard_of_representatives _ (fun d : Fin 4 => if d = 0 then 0 else 1)
    (fun i : Fin 2 => if i = 0 then 0 else 1)
  · intro d
    fin_cases d <;> decide +revert
  · intro d
    fin_cases d <;>
      first
      | exact SameCycle.refl _ _
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
  · intro i
    fin_cases i <;> decide

private def monogonMap : RawBoundaryMap 2 :=
  { rotation :=
      { edge := monogonEdge
        vertex := monogonVertex
        edge_involutive := by decide
        edge_fixedPointFree := by decide
        connected := monogon_connected
        genus_zero := by rw [monogon_vertex_card, monogon_face_card] }
    rootDart := 1 }

private theorem monogon_isExternal (d : Fin 4) : monogonMap.IsExternal d ↔ d = 0 := by
  change SameCycle (monogonEdge.trans monogonVertex) (monogonEdge 1) d ↔ _
  let label : Fin 4 → Bool := fun d => decide (d = 0)
  have hinv : ∀ d, label ((monogonEdge.trans monogonVertex) d) = label d := by decide
  constructor
  · intro hd
    have he := sameCycle_invariant _ label hinv hd
    have hr : label (monogonEdge 1) = true := by decide
    exact of_decide_eq_true (he.symm.trans hr)
  · rintro rfl
    exact SameCycle.refl _ _

private theorem monogon_perimeter : monogonMap.perimeter = 1 := by
  rw [RawBoundaryMap.perimeter, Nat.card_congr (Equiv.subtypeEquivRight monogon_isExternal)]
  exact Nat.card_unique

private theorem monogon_exterior_card : Nat.card monogonMap.ExteriorVertex = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨orbit monogonMap.rotation.vertex 0,
    ⟨0, (monogon_isExternal 0).mpr rfl, rfl⟩⟩, ?_⟩
  rintro ⟨v, d, hd, rfl⟩
  apply Subtype.ext
  have hzero : d = 0 := (monogon_isExternal d).mp hd
  subst d
  rfl

private theorem monogon_simple : monogonMap.IsSimpleBoundary := by
  rw [RawBoundaryMap.IsSimpleBoundary, monogon_exterior_card, monogon_perimeter]

private theorem card_exterior_add_inner {m : ℕ} (R : RawBoundaryMap m) :
    Nat.card R.ExteriorVertex + R.innerVertexCount = Nat.card (OrbitClass R.rotation.vertex) := by
  classical
  let E : R.ExteriorVertex ⊕ {v : OrbitClass R.rotation.vertex //
      ∀ d, orbit R.rotation.vertex d = v → ¬ R.IsExternal d} ≃
      OrbitClass R.rotation.vertex :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun v => by
      constructor
      · intro h hex
        obtain ⟨d, he, hd⟩ := hex
        exact h d hd he
      · intro h d hd he
        exact h ⟨d, he, hd⟩))).trans
      (Equiv.sumCompl fun v : OrbitClass R.rotation.vertex =>
        ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v)
  rw [RawBoundaryMap.innerVertexCount, ← Nat.card_congr E, Nat.card_sum]

private theorem monogon_innerVertexCount :
    (BoundaryMap.ofRaw monogonMap).innerVertexCount = 1 := by
  rw [BoundaryMap.innerVertexCount_ofRaw]
  have h := card_exterior_add_inner monogonMap
  rw [monogon_exterior_card] at h
  have hv : Nat.card (OrbitClass monogonMap.rotation.vertex) = 2 := monogon_vertex_card
  rw [hv] at h
  omega

private theorem monogon_internal_faceDegree (d : Fin 4) (hd : d ≠ 0) :
    monogonMap.rotation.faceDegree (orbit monogonMap.rotation.facePerm d) = 3 := by
  let E : {e : Fin 4 // orbit monogonMap.rotation.facePerm e =
      orbit monogonMap.rotation.facePerm d} ≃ {e : Fin 4 // e ≠ 0} :=
    Equiv.subtypeEquivRight (fun e => by
      constructor
      · intro h he
        subst e
        have hex : monogonMap.IsExternal d :=
          (monogonMap.orbit_eq_externalFace_iff d).mp h.symm
        exact hd ((monogon_isExternal d).mp hex)
      · intro he
        simp only [orbit_eq_mk]
        apply Quotient.sound
        change SameCycle (monogonEdge.trans monogonVertex) e d
        fin_cases e <;> fin_cases d <;> simp_all <;>
          first
          | exact SameCycle.refl _ _
          | exact ⟨1, by decide⟩
          | exact ⟨2, by decide⟩)
  let F : {e : Fin 4 // e ≠ 0} ≃ Fin 3 :=
    { toFun := fun e => if e.1 = 1 then 0 else if e.1 = 2 then 1 else 2
      invFun := fun i => if i = 0 then ⟨1, by decide⟩ else if i = 1 then ⟨2, by decide⟩
        else ⟨3, by decide⟩
      left_inv := by
        intro e
        fin_cases e <;> simp_all
      right_inv := by
        intro i
        fin_cases i <;> decide }
  exact (Nat.card_congr (E.trans F)).trans (by simp)

private theorem monogon_triangulation :
    (BoundaryMap.ofRaw monogonMap).IsTriangulation := by
  rw [BoundaryMap.isTriangulation_ofRaw]
  intro f hf
  induction f using Quotient.inductionOn with
  | _ d =>
    rw [← orbit_eq_mk] at hf ⊢
    have hd : d ≠ 0 := by
      intro hd
      subst d
      apply hf
      rfl
    exact monogon_internal_faceDegree d hd

/-- The explicit simple-boundary filling of perimeter one. -/
private def monogonFilling : SimpleFilling 1 :=
  ⟨⟨2, BoundaryMap.ofRaw monogonMap⟩,
    BoundaryMap.isSimpleBoundary_ofRaw _ |>.mpr monogon_simple,
    BoundaryMap.perimeter_ofRaw _ |>.trans monogon_perimeter⟩

private theorem monogonFilling_triangulation : monogonFilling.1.2.IsTriangulation :=
  monogon_triangulation

private theorem monogonFilling_innerVertexCount :
    monogonFilling.1.2.innerVertexCount = 1 :=
  monogon_innerVertexCount



/-- Test 1: the empty sum is derived directly from the perimeter-zero emptiness theorem. -/
example : criticalFillingPartition 0 = 0 := by
  let _ := isEmpty_simpleFilling_zero
  simp only [criticalFillingPartition_def, tsum_empty]

example : criticalFillingPartition 0 = 0 := criticalFillingPartition_zero

/-- Test 2: the distinguished edge is unique and has rooted cardinality one. -/
example : singleEdgeTriangulation.1.1 = (⟨1, singleEdge⟩ : Σ m, BoundaryMap m) := by
  apply (eq_singleEdge_iff singleEdgeTriangulation.1.1.2).mpr
  exact ⟨singleEdgeTriangulation.1.2.1, singleEdgeTriangulation.1.2.2,
    singleEdgeTriangulation.2.1, singleEdgeTriangulation.2.2⟩

example (T : SimpleBoundaryTriangulation 0 2) : T = singleEdgeTriangulation := by
  have hT : T.1.1 = (⟨1, singleEdge⟩ : Σ m, BoundaryMap m) := by
    apply (eq_singleEdge_iff T.1.1.2).mpr
    exact ⟨T.1.2.1, T.1.2.2, T.2.1, T.2.2⟩
  have hE : singleEdgeTriangulation.1.1 = (⟨1, singleEdge⟩ : Σ m, BoundaryMap m) := by
    apply (eq_singleEdge_iff singleEdgeTriangulation.1.1.2).mpr
    exact ⟨singleEdgeTriangulation.1.2.1, singleEdgeTriangulation.1.2.2,
      singleEdgeTriangulation.2.1, singleEdgeTriangulation.2.2⟩
  exact Subtype.ext (Subtype.ext (hT.trans hE.symm))

example : simpleBoundaryTriangulationCount 0 2 = 1 := simpleBoundaryTriangulationCount_zero_two

private def narrowMonogonTriangulation : SimpleBoundaryTriangulation 1 1 :=
  ⟨monogonFilling, monogonFilling_triangulation, monogonFilling_innerVertexCount⟩

/-- Test 3: the freshly constructed rooted monogon gives positive cardinality. -/
example : 0 < simpleBoundaryTriangulationCount 1 1 := by
  rw [simpleBoundaryTriangulationCount_def]
  let _ := finite_simpleBoundaryTriangulation 1 1
  exact Finite.card_pos_iff.mpr ⟨narrowMonogonTriangulation⟩

/-- Test 3: the freshly constructed rooted monogon has positive critical weight. -/
example : 0 < criticalFillingPartition 1 := by
  classical
  have hw : 0 < (criticalFillingWeight monogonFilling.1 : ℝ≥0∞) := by
    have hr : criticalFillingWeight monogonFilling.1 = criticalExposureRadius := by
      simp [criticalFillingWeight_apply, monogonFilling_triangulation,
        monogonFilling_innerVertexCount]
    rw [hr]
    exact_mod_cast criticalExposureRadius_pos
  rw [criticalFillingPartition_def]
  exact hw.trans_le (ENNReal.le_tsum
    (f := fun F : SimpleFilling 1 => (criticalFillingWeight F.1 : ℝ≥0∞)) monogonFilling)

/-- Test 4: the fixed-perimeter series and its finiteness. -/
example (p : ℕ) : (∑' j : ℕ, (simpleBoundaryTriangulationCount j p : ℝ≥0∞) *
    (criticalExposureRadius : ℝ≥0∞)^j) ≠ ∞ := by
  rw [← criticalFillingPartition_eq_tsum_count]
  exact criticalFillingPartition_ne_top p

/-- Test 5: the interior formula at zero. -/
example : HasSum (fun p : ℕ => (criticalFillingPartition p).toReal * (0 : ℝ)^p) 0 := by
  convert hasSum_criticalFillingPartition_mul_pow (y := 0)
    (by norm_num) (by norm_num) using 1
  all_goals norm_num [criticalFillingPartition_zero]

example : HasSum (fun p : {p : ℕ // 1 ≤ p} =>
    (criticalFillingPartition p.1).toReal * (1 / 12 : ℝ)^p.1)
    ((Real.sqrt 3 - 1) * (criticalExposureRadius : ℝ) / 2) := by
  let f : ℕ → ℝ := fun p => (criticalFillingPartition p).toReal * (1 / 12 : ℝ)^p
  let A := (1 / 12 : ℝ) / 2 +
    ((1 - 12 * (1 / 12 : ℝ))^(3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)
  have hfull : HasSum f A :=
    hasSum_criticalFillingPartition_mul_pow (y := 1 / 12) (by norm_num) (by norm_num)
  have htail : HasSum (fun n : ℕ => f (n + 1)) (A - f 0) := by
    simpa [Finset.sum_range_succ, criticalFillingPartition_zero] using
      (hasSum_nat_add_iff' 1).mpr hfull
  let e : ℕ ≃ {p : ℕ // 1 ≤ p} :=
    { toFun := fun n => ⟨n + 1, by omega⟩
      invFun := fun p => p.1 - 1
      left_inv := fun n => by
        change n + 1 - 1 = n
        exact Nat.add_sub_cancel n 1
      right_inv := fun p => by apply Subtype.ext; dsimp; omega }
  have hzero : f 0 = 0 := by simp [f, criticalFillingPartition_zero]
  have hvalue : A - f 0 = (Real.sqrt 3 - 1) * (criticalExposureRadius : ℝ) / 2 := by
    rw [hzero, sub_zero, coe_criticalExposureRadius]
    have hs432 : Real.sqrt 432 = 12 * Real.sqrt 3 := by
      calc
        Real.sqrt 432 = Real.sqrt (12^2 * 3) := by norm_num
        _ = Real.sqrt (12^2) * Real.sqrt 3 := Real.sqrt_mul (by positivity) _
        _ = 12 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]
    rw [hs432]
    norm_num [A, Real.zero_rpow]
    field_simp
    ring
  rw [hvalue] at htail
  apply e.hasSum_iff.mp
  simpa [e, f, Function.comp_def, Nat.succ_eq_add_one] using htail

/-- Test 6: Krikun's coefficient at `(1,2)` is three. -/
example : Nat.card (SimpleBoundaryTriangulation 1 2) = 3 := by
  rw [simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient]
  norm_num [krikunSimpleBoundaryCoefficient_def, Nat.doubleFactorial, Nat.factorial,
    Nat.choose]

end BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationNarrow
