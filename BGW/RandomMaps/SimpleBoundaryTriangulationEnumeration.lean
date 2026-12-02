/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import BGW.RandomMaps.ScoopAuxEuler
public import BGW.RandomMaps.ScoopAuxGlueSingle
public import BGW.RandomMaps.ScoopAuxSplitFill
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxCore
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMonogon
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxSeries
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRaabe
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxPolynomial
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxMajorant
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxGenerating
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxCritical
import all BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxRootCount

/-!
# Enumeration of simple-boundary triangulations

The type `SimpleBoundaryTriangulation j p` consists of rooted quotient maps with simple boundary
of perimeter `p`, all nonexternal faces triangular, and exactly `j` inner vertices. Loops and
multiple edges are allowed by the rotation-system carrier. Its cardinality is Krikun's coefficient
`w_{j,p}`. The degenerate single edge is the unique member with `(j,p) = (0,2)`. Partition
functions use `ℝ≥0∞`; real generating functions use `ENNReal.toReal` only alongside explicit
finiteness results. No enumeration or summability hypothesis appears in a public theorem.

The independently defined `krikunSimpleBoundaryCoefficient` is the coefficient of `x³U₀(x,y)` at
bidegree `(3j + 2p,p)`. It uses Krikun's denominator-cleared closed formula for `j,p ≥ 1`, Catalan
numbers for `j = 0` and `p ≥ 2`, and zero at `p = 0` and `(j,p) = (0,1)`
[Krikun2007, Theorem 1, (2), (4)]. The theorem
`simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient` identifies these
coefficients with the rooted cardinalities.

Krikun's critical generating-function formula, as used in [CurienKortchemski2015, §2.4], is stated
for every real `0 ≤ y ≤ 1/12`. Euler's formula gives the edge convention `3j + 2p = m + 3` on
nonempty simple boundary, equivalently `m = 3j + 2p - 3` in the source.

Perimeter zero is empty, so its partition sum is zero. At `(0,2)`, `singleEdge` proves
`w_{0,2} = 1`. At `(1,1)`, the monogon gives a positive coefficient and positive critical
partition function. At `y = 1/12`, Krikun's formula specializes to
`(sqrt 3 - 1) * r_c / 2`.
-/


public section

noncomputable section

open scoped ENNReal NNReal

namespace BGW.RandomMaps

/-- Rooted simple-boundary triangulations with `j` inner vertices and perimeter `p`. -/
abbrev SimpleBoundaryTriangulation (j p : ℕ) : Type :=
  {F : SimpleFilling p // F.1.2.IsTriangulation ∧ F.1.2.innerVertexCount = j}

/--
Krikun's coefficient `w_{j,p} = [x^j y^p] W(x,y)`, counted on rooted isomorphism classes.
`Nat.card` is zero on an infinite type; `finite_simpleBoundaryTriangulation` excludes that case.
The independent closed formula is supplied by `krikunSimpleBoundaryCoefficient`.
-/
def simpleBoundaryTriangulationCount (j p : ℕ) : ℕ :=
  Nat.card (SimpleBoundaryTriangulation j p)

/-- The defining body of the simple-boundary triangulation count. -/
theorem simpleBoundaryTriangulationCount_def (j p : ℕ) :
    simpleBoundaryTriangulationCount j p = Nat.card (SimpleBoundaryTriangulation j p) := by
  rfl

/--
The coefficient of `x³U₀(x,y)` at bidegree `(3j + 2p,p)`, by Krikun's explicit formula.
For `j,p ≥ 1`, natural division is exact by Krikun's denominator-cleared identity [Krikun2007].
The Catalan branch covers `j = 0`, `p ≥ 2`; the zero branch covers `p = 0` and `(0,1)`.
-/
def krikunSimpleBoundaryCoefficient (j p : ℕ) : ℕ :=
  if p = 0 ∨ (j = 0 ∧ p = 1) then 0
  else if j = 0 then catalan (p - 2)
  else
    (4^(j - 1) * Nat.doubleFactorial (2 * p + 3 * j - 5) * p * Nat.choose (2 * p) p) /
      (Nat.factorial j * Nat.doubleFactorial (2 * p + j - 1))

/-- The defining body of Krikun's explicit coefficient. -/
theorem krikunSimpleBoundaryCoefficient_def (j p : ℕ) :
    krikunSimpleBoundaryCoefficient j p =
      if p = 0 ∨ (j = 0 ∧ p = 1) then 0
      else if j = 0 then catalan (p - 2)
      else
        (4^(j - 1) * Nat.doubleFactorial (2 * p + 3 * j - 5) * p *
          Nat.choose (2 * p) p) /
        (Nat.factorial j * Nat.doubleFactorial (2 * p + j - 1)) := by
  rfl

/-- Krikun's closed formula is the integer coefficient `[t^j] W_p` of the parametrization. -/
private theorem krikunSimpleBoundaryCoefficient_eq_s15iaQ (j p : ℕ) :
    (krikunSimpleBoundaryCoefficient j p : ℤ) = simpleBoundaryCoefficient j p := by
  rw [simpleBoundaryCoefficient_eq_formula]
  rfl

/--
The rooted cardinality is the coefficient of `x³U₀(x,y)` at bidegree `(3j + 2p,p)`.
Equivalently, for `j,p ≥ 1`, the closed formula satisfies
`w * j! * (2p + j - 1)!! = 4^(j-1) * (2p + 3j - 5)!! * p * (2p).choose p`.
-/
theorem simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient (j p : ℕ) :
    Nat.card (SimpleBoundaryTriangulation j p) = krikunSimpleBoundaryCoefficient j p := by
  have hzero (j : ℕ) : Nat.card (SimpleBoundaryTriangulation j 0) = 0 := by
    have hE : IsEmpty (SimpleBoundaryTriangulation j 0) := ⟨fun T => by
      obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective T.1.1.2
      have hp := R.perimeter_pos
      have hz : R.perimeter = 0 := by
        rw [← BoundaryMap.perimeter_ofRaw, hR]
        exact T.1.2.2
      omega⟩
    exact Nat.card_of_isEmpty
  have h01 : Nat.card (SimpleBoundaryTriangulation 0 1) = 0 := by
    have hE : IsEmpty (SimpleBoundaryTriangulation 0 1) := ⟨fun T => by
      have h := boundaryMap_edgeCount_simpleTriangulation T.1.1.2 T.1.2.1 T.2.1
      rw [T.2.2, T.1.2.2] at h
      omega⟩
    exact Nat.card_of_isEmpty
  -- Krikun's root-edge recursion on the carrier [Krikun2007, §2.1, cases (A)-(B), equation for
  -- `U_0`]: removing the root edge leaves either one triangulation of perimeter `p + 1` (third
  -- vertex inner) or two pinched at the third vertex, with perimeters `a + 1` and `p - a`; the
  -- term `[p = 2 ∧ j = 0]` is the single edge. The bijection is `RootDecomposition.card_rec`.
  have hrec : ∀ j p, 1 ≤ p → Nat.card (SimpleBoundaryTriangulation j p) =
      (if j = 0 then 0 else Nat.card (SimpleBoundaryTriangulation (j - 1) (p + 1))) +
        ∑ a ∈ Finset.range p, ∑ x ∈ Finset.antidiagonal j,
          Nat.card (SimpleBoundaryTriangulation x.1 (a + 1)) *
            Nat.card (SimpleBoundaryTriangulation x.2 (p - a)) +
        if p = 2 ∧ j = 0 then 1 else 0 := by
    intro j p hp
    refine (RootDecomposition.card_rec j p hp).trans ?_
    congr 1
    split_ifs with hb
    · obtain ⟨rfl, rfl⟩ := hb
      have hsE := (eq_singleEdge_iff singleEdge).mp rfl
      apply Nat.card_eq_one_iff_unique.mpr
      refine ⟨⟨fun T U => ?_⟩,
        ⟨⟨⟨⟨⟨1, singleEdge⟩, hsE.1, hsE.2.1⟩, hsE.2.2.1, hsE.2.2.2⟩,
          rfl⟩⟩⟩
      have hT := (eq_singleEdge_iff T.1.1.1.2).mpr ⟨T.1.1.2.1, T.1.1.2.2, T.1.2.1, T.1.2.2⟩
      have hU := (eq_singleEdge_iff U.1.1.1.2).mpr ⟨U.1.1.2.1, U.1.1.2.2, U.1.2.1, U.1.2.2⟩
      exact Subtype.ext (Subtype.ext (Subtype.ext (hT.trans hU.symm)))
    · have : IsEmpty {T : SimpleBoundaryTriangulation j p // T.1.1.1 = 1} := ⟨fun T => by
        have h := boundaryMap_edgeCount_simpleTriangulation T.1.1.1.2 T.1.1.2.1 T.1.2.1
        rw [T.1.2.2, T.1.1.2.2, T.2] at h
        omega⟩
      exact Nat.card_of_isEmpty
  have hN := simpleBoundary_eq_of_rec
    (N := fun j p => (Nat.card (SimpleBoundaryTriangulation j p) : ℤ)) (M := simpleBoundaryCoefficient)
    (fun j => by simp only [hzero, Nat.cast_zero]) simpleBoundaryCoefficient_zero_right
    (by simp only [h01, Nat.cast_zero]) simpleBoundaryCoefficient_zero_one
    (fun j p hp => by
      rw [hrec j p hp, simpleBoundaryRecRHS]
      push_cast
      rfl)
    (fun j p hp => simpleBoundaryCoefficient_rec j p hp) j p
  exact_mod_cast hN.trans (krikunSimpleBoundaryCoefficient_eq_s15iaQ j p).symm

/-- Every class with fixed inner-vertex count and perimeter is finite. -/
theorem finite_simpleBoundaryTriangulation (j p : ℕ) :
    Finite (SimpleBoundaryTriangulation j p) := by
  let _ (m : ℕ) := finite_boundaryMap m
  let N := 3 * j + 2 * p - 3
  let f : SimpleBoundaryTriangulation j p → Σ m : Fin (N + 1), BoundaryMap m.1 :=
    fun T => ⟨⟨T.1.1.1, by
      have h := boundaryMap_edgeCount_simpleTriangulation T.1.1.2 T.1.2.1 T.2.1
      rw [T.2.2, T.1.2.2] at h
      dsimp [N]
      omega⟩, T.1.1.2⟩
  apply Finite.of_injective f
  intro S T h
  obtain ⟨hm, hM⟩ := Sigma.mk.inj_iff.mp h
  have hm' : S.1.1.1 = T.1.1.1 := congrArg Fin.val hm
  apply Subtype.ext
  apply Subtype.ext
  apply Sigma.ext hm'
  exact hM.trans (by simp)

/-- Euler's edge formula; the projection `T.1.1.1` is the underlying map's edge count. -/
theorem edgeCount_simpleBoundaryTriangulation {j p : ℕ}
    (T : SimpleBoundaryTriangulation j p) : 3 * j + 2 * p = T.1.1.1 + 3 := by
  have h := boundaryMap_edgeCount_simpleTriangulation T.1.1.2 T.1.2.1 T.2.1
  rw [T.2.2, T.1.2.2] at h
  exact h

/-- The distinguished single-edge filling. -/
private def singleEdgeFilling : SimpleFilling 2 :=
  ⟨⟨1, singleEdge⟩,
    ((eq_singleEdge_iff singleEdge).mp rfl).1,
    ((eq_singleEdge_iff singleEdge).mp rfl).2.1⟩

/-- The distinguished single-edge triangulation with zero inner vertices. -/
def singleEdgeTriangulation : SimpleBoundaryTriangulation 0 2 :=
  ⟨singleEdgeFilling,
    ((eq_singleEdge_iff singleEdge).mp rfl).2.2.1,
    ((eq_singleEdge_iff singleEdge).mp rfl).2.2.2⟩

/-- Every `(0,2)` quotient representative is the distinguished single edge. -/
theorem eq_singleEdgeTriangulation (T : SimpleBoundaryTriangulation 0 2) :
    T = singleEdgeTriangulation := by
  exact Subtype.ext (Subtype.ext ((eq_singleEdge_iff T.1.1.2).mpr
    ⟨T.1.2.1, T.1.2.2, T.2.1, T.2.2⟩))

/-- The edge-triangulation convention gives `w_{0,2} = 1`. -/
theorem simpleBoundaryTriangulationCount_zero_two :
    simpleBoundaryTriangulationCount 0 2 = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro T U
    rw [eq_singleEdgeTriangulation T, eq_singleEdgeTriangulation U]
  · exact ⟨singleEdgeTriangulation⟩

/-- The rooted monogon makes `w_{1,1}` positive. -/
theorem simpleBoundaryTriangulationCount_one_one_pos :
    0 < simpleBoundaryTriangulationCount 1 1 := by
  let T : SimpleBoundaryTriangulation 1 1 :=
    ⟨monogonFilling, monogonFilling_triangulation, monogonFilling_innerVertexCount⟩
  let _ := finite_simpleBoundaryTriangulation 1 1
  exact Finite.card_pos_iff.mpr ⟨T⟩

/-! ## Critical weights and coefficient series -/

/-- Krikun's critical radius `1 / sqrt 432`. -/
def criticalExposureRadius : ℝ≥0 := Real.toNNReal (1 / Real.sqrt 432)

open scoped Classical in
/-- The critical weight of a simple filling, zero outside triangulations. -/
def criticalFillingWeight (M : Σ m, BoundaryMap m) : ℝ≥0 :=
  if M.2.IsTriangulation then criticalExposureRadius ^ M.2.innerVertexCount else 0

open scoped Classical in
/-- The defining body of the critical weight of a simple filling. -/
theorem criticalFillingWeight_apply (M : Σ m, BoundaryMap m) :
    criticalFillingWeight M =
      if M.2.IsTriangulation then criticalExposureRadius ^ M.2.innerVertexCount else 0 := by
  rfl

/-- The simple-filling partition function at fixed perimeter. -/
def criticalFillingPartition (p : ℕ) : ℝ≥0∞ :=
  ∑' F : SimpleFilling p, (criticalFillingWeight F.1 : ℝ≥0∞)

/-- The defining body of the simple-filling partition function. -/
theorem criticalFillingPartition_def (p : ℕ) :
    criticalFillingPartition p =
      ∑' F : SimpleFilling p, (criticalFillingWeight F.1 : ℝ≥0∞) := by
  rfl

/-- The real value of the critical radius. -/
theorem coe_criticalExposureRadius :
    (criticalExposureRadius : ℝ) = 1 / Real.sqrt 432 := by
  exact Real.coe_toNNReal _ (by positivity)

/-- The critical radius is positive. -/
theorem criticalExposureRadius_pos : 0 < criticalExposureRadius := by
  rw [← NNReal.coe_lt_coe, coe_criticalExposureRadius]
  simp only [NNReal.coe_zero]
  positivity

/-- The fixed-perimeter partition is the series of Krikun's coefficients. -/
theorem criticalFillingPartition_eq_tsum_count (p : ℕ) :
    criticalFillingPartition p = ∑' j : ℕ,
      (simpleBoundaryTriangulationCount j p : ℝ≥0∞) *
        (criticalExposureRadius : ℝ≥0∞)^j := by
  classical
  let α := {F : SimpleFilling p // F.1.2.IsTriangulation}
  let g : α → ℕ := fun F => F.1.1.2.innerVertexCount
  let E (j : ℕ) : g ⁻¹' {j} ≃ SimpleBoundaryTriangulation j p :=
    { toFun := fun F => ⟨F.1.1, F.1.2, F.2⟩
      invFun := fun T => ⟨⟨T.1, T.2.1⟩, T.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard (j : ℕ) : (ENat.card (g ⁻¹' {j}) : ℝ≥0∞) =
      (simpleBoundaryTriangulationCount j p : ℝ≥0∞) := by
    let _ := finite_simpleBoundaryTriangulation j p
    let _ : Finite (g ⁻¹' {j}) := Finite.of_equiv _ (E j).symm
    rw [ENat.card_congr (E j), ENat.card_eq_coe_natCard]
    rfl
  have hpos : (∑' F : {F : SimpleFilling p // F.1.2.IsTriangulation},
      (criticalFillingWeight F.1.1 : ℝ≥0∞)) =
      ∑' F : α, (criticalExposureRadius : ℝ≥0∞) ^ g F := by
    apply tsum_congr
    intro F
    simp [α, g, criticalFillingWeight, F.2]
  have hfalse : (∑' F : {F : SimpleFilling p // ¬F.1.2.IsTriangulation},
      (criticalFillingWeight F.1.1 : ℝ≥0∞)) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro F
    simp [criticalFillingWeight, F.2]
  calc
    criticalFillingPartition p = ∑' F : α,
        (criticalExposureRadius : ℝ≥0∞) ^ g F := by
      rw [criticalFillingPartition,
        ← (Equiv.sumCompl (fun F : SimpleFilling p => F.1.2.IsTriangulation)).tsum_eq,
        ENNReal.summable.tsum_sum ENNReal.summable]
      simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      rw [hfalse, add_zero]
      exact hpos
    _ = ∑' j : ℕ, ∑' F : g ⁻¹' {j}, (criticalExposureRadius : ℝ≥0∞) ^ g F :=
      (ENNReal.tsum_fiberwise (fun F : α => (criticalExposureRadius : ℝ≥0∞) ^ g F) g).symm
    _ = ∑' j : ℕ, (simpleBoundaryTriangulationCount j p : ℝ≥0∞) *
        (criticalExposureRadius : ℝ≥0∞)^j := by
      apply tsum_congr
      intro j
      calc
        _ = ∑' _F : g ⁻¹' {j}, (criticalExposureRadius : ℝ≥0∞) ^ j := by
          apply tsum_congr
          intro F
          rw [show g F = j from F.2]
        _ = (ENat.card (g ⁻¹' {j}) : ℝ≥0∞) *
            (criticalExposureRadius : ℝ≥0∞) ^ j := ENNReal.tsum_const _
        _ = _ := by rw [hcard j]

private theorem toReal_criticalFillingPartition_eq_tsum_krikun (p : ℕ) :
    (criticalFillingPartition p).toReal = ∑' j : ℕ,
      (krikunSimpleBoundaryCoefficient j p : ℝ) * (criticalExposureRadius : ℝ)^j := by
  rw [criticalFillingPartition_eq_tsum_count]
  simp_rw [simpleBoundaryTriangulationCount,
    simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient]
  exact simpleBoundary_toReal_tsum_natCast_mul_nnreal_pow _ _

private theorem simpleBoundary_oddCoefficient_le_majorant (p k : ℕ) (hp : p ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) :
    (krikunSimpleBoundaryCoefficient (2 * k + 1) p : ℝ) * r^(2 * k + 1) ≤
      oddCoefficientMajorant p k r := by
  have hA : 2 * p + 3 * (2 * k + 1) - 5 = 2 * (p + 3 * k - 1) := by omega
  have hB : 2 * p + (2 * k + 1) - 1 = 2 * (p + k) := by omega
  simp [krikunSimpleBoundaryCoefficient, hp, hA, hB, Nat.doubleFactorial_two_mul]
  apply le_trans (mul_le_mul_of_nonneg_right Nat.cast_div_le (pow_nonneg hr _))
  apply le_of_eq
  unfold oddCoefficientMajorant
  push_cast
  ring

private theorem simpleBoundary_evenCoefficient_le_majorant (p k : ℕ) (hp : p ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) :
    (krikunSimpleBoundaryCoefficient (2 * k + 2) p : ℝ) * r^(2 * k + 2) ≤
      seriesEvalTermenMajorant p k r := by
  have hA : 2 * p + 3 * (2 * k + 2) - 5 = 2 * (p + 3 * k) + 1 := by omega
  have hB : 2 * p + (2 * k + 2) - 1 = 2 * (p + k) + 1 := by omega
  simp [krikunSimpleBoundaryCoefficient, hp, hA, hB]
  apply le_trans (mul_le_mul_of_nonneg_right Nat.cast_div_le (pow_nonneg hr _))
  apply le_of_eq
  push_cast
  rw [simpleBoundary_doubleFactorial_two_mul_add_one_cast, simpleBoundary_doubleFactorial_two_mul_add_one_cast]
  unfold seriesEvalTermenMajorant
  push_cast
  field_simp

private theorem simpleBoundary_oddMajorant_summable (p : ℕ) (hp : p ≠ 0) (r : ℝ)
    (hr : 0 < r) (hr2 : r^2 = 1 / 432) :
    Summable (fun k : ℕ => oddCoefficientMajorant p k r) := by
  apply simpleBoundary_summable_of_ratio_le_square (fun k => oddCoefficientMajorant_pos p k hp hr) (p^2)
  intro n hn
  rw [oddCoefficientMajorant_succ p n hp r]
  apply mul_le_mul_of_nonneg_left ?_ (oddCoefficientMajorant_pos p n hp hr).le
  have hr64 : 64 * r^2 = 4 / 27 := by nlinarith
  rw [hr64, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [simpleBoundary_odd_polynomial_bound p n (Nat.one_le_iff_ne_zero.mpr hp) hn]

private theorem simpleBoundary_evenMajorant_summable (p : ℕ) (hp : p ≠ 0) (r : ℝ)
    (hr : 0 < r) (hr2 : r^2 = 1 / 432) :
    Summable (fun k : ℕ => seriesEvalTermenMajorant p k r) := by
  apply simpleBoundary_summable_of_ratio_le_square (fun k => seriesEvalTermenMajorant_pos p k hp hr) (p^2)
  intro n hn
  rw [seriesEvalTermenMajorant_succ]
  apply mul_le_mul_of_nonneg_left ?_ (seriesEvalTermenMajorant_pos p n hp hr).le
  have hr4 : 4 * r^2 = 1 / 108 := by nlinarith
  rw [hr4, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [simpleBoundary_even_polynomial_bound p n hn]

private theorem simpleBoundary_oddCoefficient_summable (p : ℕ) (hp : p ≠ 0) (r : ℝ)
    (hr : 0 < r) (hr2 : r^2 = 1 / 432) :
    Summable (fun k : ℕ =>
      (krikunSimpleBoundaryCoefficient (2 * k + 1) p : ℝ) * r^(2 * k + 1)) := by
  refine Summable.of_nonneg_of_le (β := ℕ)
    (g := fun k : ℕ => (krikunSimpleBoundaryCoefficient (2 * k + 1) p : ℝ) *
      r^(2 * k + 1)) (f := fun k : ℕ => oddCoefficientMajorant p k r)
    (fun k => by positivity) (fun k => simpleBoundary_oddCoefficient_le_majorant p k hp r hr.le)
    (simpleBoundary_oddMajorant_summable p hp r hr hr2)

private theorem simpleBoundary_evenCoefficient_summable (p : ℕ) (hp : p ≠ 0) (r : ℝ)
    (hr : 0 < r) (hr2 : r^2 = 1 / 432) :
    Summable (fun k : ℕ =>
      (krikunSimpleBoundaryCoefficient (2 * k + 2) p : ℝ) * r^(2 * k + 2)) := by
  refine Summable.of_nonneg_of_le (β := ℕ)
    (g := fun k : ℕ => (krikunSimpleBoundaryCoefficient (2 * k + 2) p : ℝ) *
      r^(2 * k + 2)) (f := fun k : ℕ => seriesEvalTermenMajorant p k r)
    (fun k => by positivity) (fun k => simpleBoundary_evenCoefficient_le_majorant p k hp r hr.le)
    (simpleBoundary_evenMajorant_summable p hp r hr hr2)

/-- Krikun's explicit generating function makes every filling partition finite. -/
theorem criticalFillingPartition_ne_top (p : ℕ) :
    criticalFillingPartition p ≠ ∞ := by
  rw [criticalFillingPartition_eq_tsum_count]
  simp_rw [simpleBoundaryTriangulationCount,
    simpleBoundaryTriangulationCount_eq_krikunSimpleBoundaryCoefficient]
  apply simpleBoundary_tsum_natCast_mul_nnreal_pow_ne_top_of_summable
  have hr : 0 < (criticalExposureRadius : ℝ) := by
    exact_mod_cast criticalExposureRadius_pos
  have hr2 : (criticalExposureRadius : ℝ)^2 = 1 / 432 := by
    rw [coe_criticalExposureRadius, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  by_cases hp : p = 0
  · subst p
    simp [krikunSimpleBoundaryCoefficient]
  apply Summable.even_add_odd
  · rw [← summable_nat_add_iff 1]
    simpa only [Nat.mul_add, Nat.mul_one] using
      simpleBoundary_evenCoefficient_summable p hp (criticalExposureRadius : ℝ) hr hr2
  · exact simpleBoundary_oddCoefficient_summable p hp (criticalExposureRadius : ℝ) hr hr2

/-- There are no perimeter-zero rooted boundary maps, so the empty sum vanishes. -/
theorem isEmpty_simpleFilling_zero : IsEmpty (SimpleFilling 0) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨R, hR⟩ := BoundaryMap.ofRaw_surjective F.1.2
  have hp := R.perimeter_pos
  have hz : R.perimeter = 0 := by
    rw [← BoundaryMap.perimeter_ofRaw, hR]
    exact F.2.2
  omega

/-- The perimeter-zero partition function is the empty sum. -/
theorem criticalFillingPartition_zero : criticalFillingPartition 0 = 0 := by
  let _ := isEmpty_simpleFilling_zero
  simp [criticalFillingPartition]

/-- The rooted monogon gives positive perimeter-one critical weight. -/
theorem criticalFillingPartition_one_pos : 0 < criticalFillingPartition 1 := by
  classical
  let T : SimpleBoundaryTriangulation 1 1 :=
    ⟨monogonFilling, monogonFilling_triangulation, monogonFilling_innerVertexCount⟩
  have hw : 0 < (criticalFillingWeight T.1.1 : ℝ≥0∞) := by
    have hr : criticalFillingWeight T.1.1 = criticalExposureRadius := by
      simp [criticalFillingWeight, T.2.1, T.2.2]
    rw [hr]
    exact_mod_cast criticalExposureRadius_pos
  unfold criticalFillingPartition
  exact hw.trans_le (ENNReal.le_tsum
    (f := fun F : SimpleFilling 1 => (criticalFillingWeight F.1 : ℝ≥0∞)) T.1)

/-- Krikun's exact critical generating function throughout `0 ≤ y ≤ 1/12`. -/
theorem hasSum_criticalFillingPartition_mul_pow {y : ℝ}
    (hy₀ : 0 ≤ y) (hy : y ≤ 1 / 12) :
    HasSum (fun p : ℕ => (criticalFillingPartition p).toReal * y^p)
      (y / 2 + ((1 - 12 * y)^(3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)) := by
  have hK (j p : ℕ) : (krikunSimpleBoundaryCoefficient j p : ℝ) = (simpleBoundaryCoefficient j p : ℝ) := by
    rw [← krikunSimpleBoundaryCoefficient_eq_s15iaQ]
    norm_cast
  simp_rw [toReal_criticalFillingPartition_eq_tsum_krikun, coe_criticalExposureRadius, hK]
  exact simpleBoundary_hasSum_critical hy₀ hy

/-- At the endpoint, the positive-perimeter series is `(sqrt 3 - 1) * r_c / 2`. -/
theorem hasSum_criticalFillingPartition_endpoint :
    HasSum (fun p : {p : ℕ // 1 ≤ p} =>
      (criticalFillingPartition p.1).toReal * (1 / 12 : ℝ)^p.1)
      ((Real.sqrt 3 - 1) * (criticalExposureRadius : ℝ) / 2) := by
  let f : ℕ → ℝ := fun p => (criticalFillingPartition p).toReal * (1 / 12 : ℝ)^p
  let A := (1 / 12 : ℝ) / 2 +
    ((1 - 12 * (1 / 12 : ℝ))^(3 / 2 : ℝ) - 1) / (24 * Real.sqrt 3)
  have hfull : HasSum f A := hasSum_criticalFillingPartition_mul_pow (by norm_num) (by norm_num)
  have htail : HasSum (fun n : ℕ => f (n + 1)) (A - f 0) := by
    simpa [ Finset.sum_range_succ, criticalFillingPartition_zero] using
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

end BGW.RandomMaps

end
