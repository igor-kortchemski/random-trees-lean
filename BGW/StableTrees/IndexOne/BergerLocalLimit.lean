/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.StableTrees.IndexOne.SmallMaximum
public import BGW.StableTrees.IndexOne.BergerLocalLimitAux
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Berger's centered integer local limit
Insertion-cell bounds and the centered integer local limit for a finite-mean, skip-free
index-one step law with a positive tail.
-/
@[expose] public section
namespace BGW.StableTrees.IndexOne
open MeasureTheory Filter Topology ProbabilityTheory
open BGW.Analysis.RegularVariation
open BGW.Probability.OneLargeJump
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
/-- Local auxiliary or interface documentation. -/
private lemma berger_insert_weight {m : ℕ} (ν : Measure ℤ) (i : Fin (m + 1))
    (w : ℤ) (y : Fin m → ℤ) :
    (∏ j, ν {Fin.insertNth (α := fun _ => ℤ) i w y j}) =
      ν {w} * ∏ j, ν {y j} := by
  rw [← Fin.prod_insertNth (M := ℝ≥0∞) i (ν {w}) (fun j => ν {y j})]
  apply Finset.prod_congr rfl
  intro k _; refine Fin.succAboveCases i ?_ (fun j => ?_) k <;> simp
/-- Local auxiliary or interface documentation. -/
private lemma berger_fixed_cell {m : ℕ} (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (i : Fin (m + 1)) (T : ℤ) (B : Set ℤ) :
    (Measure.pi fun _ : Fin (m + 1) => ν)
      {x | (∑ j, x j) = T ∧ x i ∈ B} =
      ∑' y : Fin m → ℤ,
        (if T - ∑ j, y j ∈ B then ν {T - ∑ j, y j} else 0) *
          ∏ j, ν {y j} := by
  classical
  let e := Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℤ) i
  let A : Set (Fin (m + 1) → ℤ) := {x | (∑ j, x j) = T ∧ x i ∈ B}
  let g : (Fin (m + 1) → ℤ) → ℝ≥0∞ := fun x =>
    A.indicator (fun v => ∏ j, ν {v j}) x
  have hterm (y : Fin m → ℤ) : (∑' w : ℤ, g (e (w, y))) =
      (if T - ∑ j, y j ∈ B then ν {T - ∑ j, y j} else 0) *
        ∏ j, ν {y j} := by
    let w₀ := T - ∑ j, y j
    have hsum : w₀ + ∑ j, y j = T := by dsimp [w₀]; ring
    have hne (w : ℤ) (hw : w ≠ w₀) : g (e (w, y)) = 0 := by
      apply Set.indicator_of_notMem; intro hmem
      change (∑ j, Fin.insertNth (α := fun _ => ℤ) i w y j) = T ∧ _ at hmem
      rw [Fin.sum_insertNth] at hmem; apply hw; dsimp [w₀]; omega
    rw [tsum_eq_single w₀ hne]; by_cases hw : w₀ ∈ B
    · have hmem : e (w₀, y) ∈ A := by
        change (∑ j, Fin.insertNth (α := fun _ => ℤ) i w₀ y j) = T ∧ _
        rw [Fin.sum_insertNth, hsum]
        exact ⟨rfl, by simpa only [e, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same] using hw⟩
      change A.indicator (fun v => ∏ j, ν {v j}) (e (w₀, y)) = _
      rw [Set.indicator_of_mem hmem]
      change (∏ j, ν {Fin.insertNth (α := fun _ => ℤ) i w₀ y j}) = _
      rw [berger_insert_weight]
      change ν {w₀} * _ = (if w₀ ∈ B then ν {w₀} else 0) * _
      rw [ite_eq_left hw]
    · have hnotmem : e (w₀, y) ∉ A := by
        intro hmem; exact hw (by simpa only [e, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same] using hmem.2)
      change A.indicator (fun v => ∏ j, ν {v j}) (e (w₀, y)) = _
      rw [Set.indicator_of_notMem hnotmem]; change 0 = (if w₀ ∈ B then ν {w₀} else 0) * _
      rw [ite_eq_right hw, zero_mul]
  calc
    (Measure.pi fun _ : Fin (m + 1) => ν) A =
        ∑' x, A.indicator (fun x => (Measure.pi fun _ : Fin (m + 1) => ν) {x}) x := by
      rw [Measure.tsum_indicator_apply_singleton _ A (Set.to_countable A).measurableSet]
    _ = ∑' x, g x := by
      apply tsum_congr; intro x; by_cases hx : x ∈ A <;> simp [g, hx, Measure.pi_singleton]
    _ = ∑' p : ℤ × (Fin m → ℤ), g (e p) := (e.tsum_eq g).symm
    _ = ∑' w : ℤ, ∑' y : Fin m → ℤ, g (e (w, y)) :=
      ENNReal.tsum_prod (f := fun (w : ℤ) (y : Fin m → ℤ) => g (e (w, y)))
    _ = ∑' y : Fin m → ℤ, ∑' w : ℤ, g (e (w, y)) := ENNReal.tsum_comm
    _ = _ := tsum_congr hterm
/-- Local auxiliary or interface documentation. -/
private lemma berger_big_jump_union {m : ℕ} (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (T : ℤ) (B : Set ℤ) :
    (Measure.pi fun _ : Fin (m + 1) => ν)
      {x | (∑ j, x j) = T ∧ ∃ i, x i ∈ B} ≤
      (m + 1 : ℝ≥0∞) * ∑' y : Fin m → ℤ,
        (if T - ∑ j, y j ∈ B then ν {T - ∑ j, y j} else 0) *
          ∏ j, ν {y j} := by
  classical
  let A : Fin (m + 1) → Set (Fin (m + 1) → ℤ) := fun i =>
    {x | (∑ j, x j) = T ∧ x i ∈ B}
  calc
    _ ≤ (Measure.pi fun _ : Fin (m + 1) => ν) (⋃ i, A i) := by
      apply measure_mono
      rintro x ⟨hsum, i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hsum, hi⟩
    _ ≤ ∑' i, (Measure.pi fun _ : Fin (m + 1) => ν) (A i) := measure_iUnion_le _
    _ = ∑' _i : Fin (m + 1), ∑' y : Fin m → ℤ,
        (if T - ∑ j, y j ∈ B then ν {T - ∑ j, y j} else 0) *
          ∏ j, ν {y j} := by
      apply tsum_congr; intro i; exact berger_fixed_cell ν i T B
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; rfl
/-- Local auxiliary or interface documentation. -/
private lemma berger_weight_event {m : ℕ} (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (G : Set (Fin m → ℤ)) :
    (∑' y : Fin m → ℤ, G.indicator (fun y => ∏ j, ν {y j}) y) =
      (Measure.pi fun _ : Fin m => ν) G := by
  rw [← Measure.tsum_indicator_apply_singleton
    (Measure.pi fun _ : Fin m => ν) G (Set.to_countable G).measurableSet]
  apply tsum_congr; intro y; by_cases hy : y ∈ G <;> simp [hy, Measure.pi_singleton]
/-- Local auxiliary or interface documentation. -/
private lemma berger_total_weight {m : ℕ} (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    (∑' y : Fin m → ℤ, ∏ j, ν {y j}) = 1 := by
  calc
    _ = ∑' y : Fin m → ℤ, Set.univ.indicator (fun y => ∏ j, ν {y j}) y := by
      apply tsum_congr; intro y; simp
    _ = (Measure.pi fun _ : Fin m => ν) Set.univ := berger_weight_event ν Set.univ
    _ = 1 := measure_univ
/-- Local auxiliary or interface documentation. -/
private lemma berger_near_cell_bound {m : ℕ} (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (T : ℤ) (B : Set ℤ) (C : ℝ≥0∞) (z : ℤ)
    (hmass : ∀ w ∈ B, ν {w} ≤ C * ν {z}) :
    (Measure.pi fun _ : Fin (m + 1) => ν)
      {x | (∑ j, x j) = T ∧ ∃ i, x i ∈ B} ≤
      (m + 1 : ℝ≥0∞) * C * ν {z} := by
  calc
    _ ≤ (m + 1 : ℝ≥0∞) * ∑' y : Fin m → ℤ,
        (if T - ∑ j, y j ∈ B then ν {T - ∑ j, y j} else 0) *
          ∏ j, ν {y j} := berger_big_jump_union ν T B
    _ ≤ (m + 1 : ℝ≥0∞) * ∑' y : Fin m → ℤ,
        (C * ν {z}) * ∏ j, ν {y j} := by
      apply mul_le_mul_right
      apply ENNReal.tsum_le_tsum
      intro y
      by_cases hy : T - ∑ j, y j ∈ B
      · simp only [hy, ↓reduceIte]
        exact mul_le_mul_left (hmass _ hy) _
      · simp [hy]
    _ = (m + 1 : ℝ≥0∞) * C * ν {z} := by
      rw [ENNReal.tsum_mul_left, berger_total_weight, mul_one]; ring
/-- Local auxiliary or interface documentation. -/
private lemma berger_far_cell_bound {m : ℕ} (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (T : ℤ) (B : Set ℤ) (G : Set (Fin m → ℤ)) (C : ℝ≥0∞) (z : ℤ)
    (hmass : ∀ w ∈ B, ν {w} ≤ C * ν {z})
    (hbad : ∀ y : Fin m → ℤ, T - ∑ j, y j ∈ B → y ∈ G) :
    (Measure.pi fun _ : Fin (m + 1) => ν)
      {x | (∑ j, x j) = T ∧ ∃ i, x i ∈ B} ≤
      (m + 1 : ℝ≥0∞) * C * ν {z} * (Measure.pi fun _ : Fin m => ν) G := by
  calc
    _ ≤ (m + 1 : ℝ≥0∞) * ∑' y : Fin m → ℤ,
        (if T - ∑ j, y j ∈ B then ν {T - ∑ j, y j} else 0) *
          ∏ j, ν {y j} := berger_big_jump_union ν T B
    _ ≤ (m + 1 : ℝ≥0∞) * ∑' y : Fin m → ℤ,
        (C * ν {z}) * G.indicator (fun y => ∏ j, ν {y j}) y := by
      apply mul_le_mul_right
      apply ENNReal.tsum_le_tsum
      intro y
      by_cases hy : T - ∑ j, y j ∈ B
      · rw [Set.indicator_of_mem (hbad y hy)]
        simp only [hy, ↓reduceIte]; exact mul_le_mul_left (hmass _ hy) _
      · simp [hy, Set.indicator]
    _ = (m + 1 : ℝ≥0∞) * C * ν {z} * (Measure.pi fun _ : Fin m => ν) G := by
      rw [ENNReal.tsum_mul_left, berger_weight_event]; ring
/-- Local auxiliary or interface documentation. -/
private lemma berger_insert_injective {m : ℕ}
    (f : (Fin m → ℤ) → ℤ)
    (G : Set (Fin m → ℤ))
    (hstrict : ∀ y ∈ G, ∀ j, y j < f y) :
    Function.Injective (fun x : G × Fin (m + 1) =>
      Fin.insertNth (α := fun _ => ℤ) x.2 (f x.1.1) x.1.1) := by
  rintro ⟨y, i⟩ ⟨y', i'⟩ h
  have hi : i = i' := by
    by_contra hne
    obtain ⟨j, hij⟩ := Fin.exists_succAbove_eq hne
    obtain ⟨k, hki⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have hv₁ := congrFun h i
    have hv₂ := congrFun h i'
    rw [← hij] at hv₁; rw [← hki] at hv₂
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hv₁ hv₂
    have hlt₁ := hstrict y'.1 y'.2 j
    have hlt₂ := hstrict y.1 y.2 k
    omega
  subst i'
  have hw : f y.1 = f y'.1 := by
    have hv := congrFun h i
    simpa only [Fin.insertNth_apply_same] using hv
  have hy : y.1 = y'.1 := by
    funext j
    have hv := congrFun h (i.succAbove j)
    simpa only [Fin.insertNth_apply_succAbove] using hv
  have hy' : y = y' := Subtype.ext hy
  subst y'
  rfl
/-- Local auxiliary or interface documentation. -/
private lemma berger_lower_insertions {m : ℕ} (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (T : ℤ) (G : Set (Fin m → ℤ)) (B : Set ℤ) (c : ℝ≥0∞) (z : ℤ)
    (hnear : ∀ y ∈ G, T - ∑ j, y j ∈ B)
    (hstrict : ∀ y ∈ G, ∀ j, y j < T - ∑ k, y k)
    (hmass : ∀ w ∈ B, c * ν {z} ≤ ν {w}) :
    c * (m + 1 : ℝ≥0∞) * ν {z} * (Measure.pi fun _ : Fin m => ν) G ≤
      (Measure.pi fun _ : Fin (m + 1) => ν) {x | ∑ j, x j = T} := by
  classical
  let f : (G × Fin (m + 1)) → (Fin (m + 1) → ℤ) := fun x =>
    Fin.insertNth (α := fun _ => ℤ) x.2 (T - ∑ j, x.1.1 j) x.1.1
  let E : Set (Fin (m + 1) → ℤ) := {x | ∑ j, x j = T}
  have hfmem (x : G × Fin (m + 1)) : f x ∈ E := by
    change (∑ j, f x j) = T; dsimp [f]; rw [Fin.sum_insertNth]; ring
  have hfinj : Function.Injective f := by
    apply berger_insert_injective (fun y => T - ∑ j, y j) G hstrict
  have hsum_const : (∑' x : G × Fin (m + 1),
      c * ν {z} * ∏ j, ν {x.1.1 j}) =
      c * (m + 1 : ℝ≥0∞) * ν {z} * (Measure.pi fun _ : Fin m => ν) G := by
    calc
      _ = ∑' y : G, ∑' _i : Fin (m + 1),
          c * ν {z} * ∏ j, ν {y.1 j} :=
        ENNReal.tsum_prod (f := fun (y : G) (_i : Fin (m + 1)) =>
          c * ν {z} * ∏ j, ν {y.1 j})
      _ = ∑' y : G, (m + 1 : ℝ≥0∞) *
          (c * ν {z} * ∏ j, ν {y.1 j}) := by
        apply tsum_congr; intro y
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; rfl
      _ = _ := by
        simp_rw [show ∀ y : G, (m + 1 : ℝ≥0∞) *
          (c * ν {z} * ∏ j, ν {y.1 j}) =
          (c * (m + 1 : ℝ≥0∞) * ν {z}) * ∏ j, ν {y.1 j} from
            fun y => by ring]
        rw [ENNReal.tsum_mul_left]; congr 1; rw [← berger_weight_event ν G, ← tsum_subtype]
  calc
    c * (m + 1 : ℝ≥0∞) * ν {z} * (Measure.pi fun _ : Fin m => ν) G =
        ∑' x : G × Fin (m + 1), c * ν {z} * ∏ j, ν {x.1.1 j} := hsum_const.symm
    _ ≤ ∑' x : G × Fin (m + 1),
        E.indicator (fun x => ∏ j, ν {x j}) (f x) := by
      apply ENNReal.tsum_le_tsum; intro x; rw [Set.indicator_of_mem (hfmem x)]
      change c * ν {z} * ∏ j, ν {x.1.1 j} ≤
        ∏ j, ν {(Fin.insertNth (α := fun _ => ℤ) x.2
          (T - ∑ k, x.1.1 k) x.1.1) j}
      rw [berger_insert_weight]
      have hn := hnear x.1.1 x.1.2
      exact mul_le_mul_left (by simpa only [mul_comm] using hmass _ hn) _
    _ ≤ ∑' x : Fin (m + 1) → ℤ,
        E.indicator (fun x => ∏ j, ν {x j}) x :=
      ENNReal.tsum_comp_le_tsum_of_injective hfinj _
    _ = (Measure.pi fun _ : Fin (m + 1) => ν) E := by
      rw [← Measure.tsum_indicator_apply_singleton
        (Measure.pi fun _ : Fin (m + 1) => ν) E (Set.to_countable E).measurableSet]
      apply tsum_congr; intro x; by_cases hx : x ∈ E <;> simp [hx, Measure.pi_singleton]
/-- One-position insertion upper bound. For an integer probability law `ν`, if every atom in
`B` is at most `C` times the atom at `z`, then the mass of exact sum `T` with some coordinate in
`B` is at most `(m + 1) * C * ν.real {z}`. The constant `C` is nonnegative. Empty residual blocks
are allowed. -/
theorem measureReal_pi_sum_exists_mem_le
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (m : ℕ)
    (T : ℤ) (B : Set ℤ) (C : ℝ) (z : ℤ) (hC : 0 ≤ C)
    (hmass : ∀ w ∈ B, ν.real {w} ≤ C * ν.real {z}) :
    (Measure.pi fun _ : Fin (m + 1) => ν).real
      {x | (∑ j, x j) = T ∧ ∃ i, x i ∈ B} ≤
        ((m : ℝ) + 1) * C * ν.real {z} := by
  have hmass' : ∀ w ∈ B, ν {w} ≤ ENNReal.ofReal C * ν {z} := by
    intro w hw; apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simpa [Measure.real, ENNReal.toReal_ofReal hC] using hmass w hw
  have hh := berger_near_cell_bound (m := m) ν T B (ENNReal.ofReal C) z hmass'
  have hr := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr hh
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hr
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_one] at hr
  simpa only [Measure.real, Nat.cast_add, Nat.cast_one] using hr
/-- Residual-refined insertion upper bound. Under the same atom comparison, suppose every
residual vector whose required insertion belongs to `B` lies in `G`. Then the insertion-cell
mass is at most `(m + 1) * C * ν.real {z}` times the residual mass of `G`. The constant `C` is
nonnegative, and `m = 0` and `G = ∅` are permitted. -/
theorem measureReal_pi_sum_exists_mem_residual_le
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {m : ℕ}
    (T : ℤ) (B : Set ℤ) (G : Set (Fin m → ℤ)) (C : ℝ) (z : ℤ)
    (hC : 0 ≤ C) (hmass : ∀ w ∈ B, ν.real {w} ≤ C * ν.real {z})
    (hbad : ∀ y : Fin m → ℤ, T - ∑ j, y j ∈ B → y ∈ G) :
    (Measure.pi fun _ : Fin (m + 1) => ν).real
      {x | (∑ j, x j) = T ∧ ∃ i, x i ∈ B} ≤
        ((m : ℝ) + 1) * C * ν.real {z} *
          (Measure.pi fun _ : Fin m => ν).real G := by
  have hmass' : ∀ w ∈ B, ν {w} ≤ ENNReal.ofReal C * ν {z} := by
    intro w hw; apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simpa [Measure.real, ENNReal.toReal_ofReal hC] using hmass w hw
  have hh := berger_far_cell_bound (m := m) ν T B G (ENNReal.ofReal C) z hmass' hbad
  have hr := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr hh
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hr
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_one] at hr
  simpa only [Measure.real, Nat.cast_add, Nat.cast_one] using hr
/-- Lower bound by disjoint strict-maximum insertions. Suppose every residual in `G` has its
required insertion in `B`, that insertion strictly exceeds every residual coordinate, and every
atom in `B` is at least `c` times the atom at `z`. Then `c * (m + 1) * ν.real {z} * P_m(G)` is a
lower bound for the mass of exact sum `T`. The constant `c` may be any real. When `c ≤ 0`, the
inequality follows from nonnegativity of the right side. The bound allows the empty residual
vector at `m = 0` and the empty event `G = ∅`. -/
theorem measureReal_pi_sum_le_of_strict_insertions
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {m : ℕ}
    (T : ℤ) (G : Set (Fin m → ℤ)) (B : Set ℤ) (c : ℝ) (z : ℤ)
    (hnear : ∀ y ∈ G, T - ∑ j, y j ∈ B)
    (hstrict : ∀ y ∈ G, ∀ j, y j < T - ∑ k, y k)
    (hmass : ∀ w ∈ B, c * ν.real {z} ≤ ν.real {w}) :
    c * ((m : ℝ) + 1) * ν.real {z} *
        (Measure.pi fun _ : Fin m => ν).real G ≤
      (Measure.pi fun _ : Fin (m + 1) => ν).real {x | ∑ j, x j = T} := by
  by_cases hc : 0 ≤ c
  · have hmass' : ∀ w ∈ B, ENNReal.ofReal c * ν {z} ≤ ν {w} := by
      intro w hw; apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      simpa [Measure.real, ENNReal.toReal_ofReal hc] using hmass w hw
    have hh := berger_lower_insertions (m := m) ν T G B (ENNReal.ofReal c) z
      hnear hstrict hmass'
    have hr := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr hh
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hr
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
    simp only [ENNReal.toReal_natCast, ENNReal.toReal_one] at hr
    simpa only [Measure.real, Nat.cast_add, Nat.cast_one] using hr
  · have hc' : c ≤ 0 := le_of_not_ge hc
    have hfac : 0 ≤ ((m : ℝ) + 1) * ν.real {z} *
        (Measure.pi fun _ : Fin m => ν).real G := by positivity
    have hnonneg : 0 ≤ (Measure.pi fun _ : Fin (m + 1) => ν).real
        {x | ∑ j, x j = T} := measureReal_nonneg
    nlinarith

private def bergerNearSet (ε : ℝ) (z : ℤ) : Set ℤ :=
  {w | (1 - ε) * (z : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (1 + ε) * (z : ℝ)}
private def bergerFarSet (δ ε : ℝ) (z : ℤ) : Set ℤ :=
  {w | δ * (z : ℝ) < (w : ℝ) ∧ w ∉ bergerNearSet ε z}
private def bergerGoodSet {m : ℕ} (K A : ℝ) (z : ℤ) (dev : (Fin m → ℤ) → ℝ) :
    Set (Fin m → ℤ) :=
  {y | |dev y| ≤ K * A ∧ ∀ i, (y i : ℝ) ≤ (z : ℝ) / 2}
private lemma berger_residual_spec {m : ℕ} (T z : ℤ) (dev : (Fin m → ℤ) → ℝ)
    (δ ε K A d : ℝ)
    (hcenter : ∀ y : Fin m → ℤ,
      ((T - ∑ i, y i : ℤ) : ℝ) = (z : ℝ) + d - dev y)
    (hε : ε < 1 / 2) (hz : 0 < (z : ℝ)) (hβ : K * A + |d| < ε * (z : ℝ)) :
    (∀ y ∈ bergerGoodSet K A z dev, T - ∑ i, y i ∈ bergerNearSet ε z) ∧
    (∀ y ∈ bergerGoodSet K A z dev, ∀ i, y i < T - ∑ k, y k) ∧
    (∀ y : Fin m → ℤ, T - ∑ i, y i ∈ bergerFarSet δ ε z →
      y ∈ (bergerGoodSet K A z dev)ᶜ) := by
  have hnear : ∀ y ∈ bergerGoodSet K A z dev, T - ∑ i, y i ∈ bergerNearSet ε z := by
    intro y hy
    have hdev := hy.1
    have hw := hcenter y
    change |dev y| ≤ K * A at hdev; rw [abs_le] at hdev
    change (1 - ε) * (z : ℝ) ≤ ((T - ∑ i, y i : ℤ) : ℝ) ∧
      ((T - ∑ i, y i : ℤ) : ℝ) ≤ (1 + ε) * (z : ℝ)
    rw [hw]
    have hdabs := le_abs_self d
    have hdabs' := neg_abs_le d
    constructor <;> nlinarith only [hdev.1, hdev.2, hdabs, hdabs', hβ]
  refine ⟨hnear, ?_, ?_⟩
  · intro y hy i
    have hn := hnear y hy
    have hi := hy.2 i
    have hz' : (z : ℝ) / 2 < ((T - ∑ k, y k : ℤ) : ℝ) := by
      have hlo := hn.1
      have hεz : 0 < (1 / 2 - ε) * (z : ℝ) := mul_pos (by linarith) hz
      nlinarith only [hlo, hεz]
    have hi' : (y i : ℝ) < ((T - ∑ k, y k : ℤ) : ℝ) := lt_of_le_of_lt hi hz'
    exact_mod_cast hi'
  · intro y hy
    simp only [bergerGoodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and]; intro hdev
    exfalso
    have hw := hcenter y
    have hfar := hy
    change δ * (z : ℝ) < ((T - ∑ i, y i : ℤ) : ℝ) ∧
      (T - ∑ i, y i : ℤ) ∉ bergerNearSet ε z at hfar
    rw [hw] at hfar; change |dev y| ≤ K * A at hdev; rw [abs_le] at hdev
    have hfar2 := hfar.2
    simp only [bergerNearSet, Set.mem_ofPred_eq] at hfar2; rw [hw] at hfar2
    have hdlo := neg_abs_le d
    have hdhi := le_abs_self d
    by_cases hh : (z : ℝ) + d - dev y ≤ (1 + ε) * (z : ℝ)
    · have hl : ¬(1 - ε) * (z : ℝ) ≤ (z : ℝ) + d - dev y := by
        intro hl; exact hfar2 ⟨hl, hh⟩
      nlinarith only [hdev.1, hdev.2, hdlo, hdhi, hβ, hl]
    · nlinarith only [hdev.1, hdev.2, hdlo, hdhi, hβ, hh, hz, hε]
private lemma berger_good_compl_subset {m : ℕ} (K A : ℝ) (z : ℤ)
    (dev : (Fin m → ℤ) → ℝ) (hKz : K * A < (z : ℝ) / 2) :
    (bergerGoodSet K A z dev)ᶜ ⊆
      {y : Fin m → ℤ | K * A < |dev y|} ∪ {y | ∃ i, K * A < (y i : ℝ)} := by
  intro y hy
  simp only [bergerGoodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall] at hy
  by_cases hs : |dev y| ≤ K * A
  · right
    obtain ⟨i, hi⟩ := hy hs
    exact ⟨i, hKz.trans (lt_of_not_ge hi)⟩
  · exact Or.inl (lt_of_not_ge hs)
private lemma berger_near_ratio {ε : ℝ} {z w : ℤ} (hz : 0 < (z : ℝ))
    (hw : w ∈ bergerNearSet ε z) : (w : ℝ) / (z : ℝ) ∈ Set.Icc (1 - ε) (1 + ε) := by
  exact ⟨(le_div_iff₀ hz).mpr hw.1, (div_le_iff₀ hz).mpr hw.2⟩
private lemma berger_swap_ratio {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {z w : ℤ} (hz : 0 < (z : ℝ)) (hw : w ∈ bergerNearSet ε z) :
    (z : ℝ) / (w : ℝ) ∈ Set.Icc (1 + ε)⁻¹ (1 - ε)⁻¹ := by
  change (1 - ε) * (z : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (1 + ε) * (z : ℝ) at hw
  have hεa : 0 < 1 - ε := by linarith
  have hw0 : 0 < (w : ℝ) := (mul_pos hεa hz).trans_le hw.1
  constructor
  · rw [le_div_iff₀ hw0, inv_mul_eq_div, div_le_iff₀ (by linarith)]
    nlinarith [hw.2]
  · rw [div_le_iff₀ hw0, inv_mul_eq_div, le_div_iff₀ hεa]
    nlinarith [hw.1]
private lemma berger_truncMean_eq_oneSided {ν : Measure ℤ}
    (hν : IsIndexOneStepLaw ν) {r : ℝ} (hr : 1 ≤ r) :
    truncMean ν r = ∫ z, if (z : ℝ) ≤ r then (z : ℝ) else 0 ∂ν := by
  unfold truncMean; apply integral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν.skipFree] with z hz
  have hz' : -1 ≤ z := by exact_mod_cast le_of_not_gt hz
  by_cases hz0 : 0 ≤ z
  · rw [abs_of_nonneg (by exact_mod_cast hz0 : (0 : ℝ) ≤ z)]
  · have hzm1 : z = -1 := by omega
    subst z
    norm_num; simp [show (-1 : ℝ) ≤ r by linarith]; exact hr
private lemma berger_truncMean_abs_le_integral_abs {ν : Measure ℤ}
    (hν : IsIndexOneStepLaw ν) {y : ℝ} (hy : 1 ≤ y) :
    |truncMean ν y| ≤ ∫ z, |(z : ℝ)| ∂ν := by
  rw [berger_truncMean_eq_oneSided hν hy]
  let f : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then (z : ℝ) else 0
  have hfint : Integrable (fun z => ‖f z‖) ν := by
    apply hν.integrable.norm.mono' Measurable.of_discrete.aestronglyMeasurable
    filter_upwards [] with z
    dsimp [f]; split_ifs <;> simp
  calc
    |∫ z, f z ∂ν| = ‖∫ z, f z ∂ν‖ := Real.norm_eq_abs _
    _ ≤ ∫ z, ‖f z‖ ∂ν := norm_integral_le_integral_norm f
    _ ≤ ∫ z, |(z : ℝ)| ∂ν := by
      apply integral_mono_ae hfint hν.integrable.norm
      filter_upwards [] with z
      dsimp [f]; split_ifs <;> simp

private lemma berger_center_identity {m : ℕ} (z q : ℤ) (b : ℝ) (y : Fin m → ℤ) :
    (((z + q) - ∑ i, y i : ℤ) : ℝ) =
      (z : ℝ) + ((q : ℝ) - (m : ℝ) * b) -
        ((∑ i, (y i : ℝ)) - (m : ℝ) * b) := by
  rw [Int.cast_sub, Int.cast_add, Int.cast_sum]; ring
/-- The finite-mean, skip-free, positive-tail index-one specialization of [Berger2019],
Theorem 2.4, (2.10). The hypotheses are those of `IsIndexOneStepLaw.pi_sum_smallMax`.
For each `τ > 0`, one pair `N, R` bounds the relative error by `τ` for every `n ≥ N` and
integer `z ≥ R * a n`. The endpoint is `z + ⌊truncCentering ν a n⌋`. The floor
makes the truncated center an integer. The denominator uses the atom at the unshifted `z`,
multiplied by `n`. The local model gives eventual positivity of that atom, and the proof
chooses the thresholds so that the denominator is positive throughout the returned range. -/
theorem IsIndexOneStepLaw.pi_sum_local_limit
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    (hminus : 0 < ν.real {-1})
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    ∀ τ : ℝ, 0 < τ → ∃ N : ℕ, ∃ R : ℝ, ∀ n : ℕ, N ≤ n → ∀ z : ℤ,
      R * a n ≤ (z : ℝ) →
        |(Measure.pi fun _ : Fin n => ν).real
            {x | ∑ i, x i = z + ⌊truncCentering ν a n⌋} /
          ((n : ℝ) * ν.real {z}) - 1| ≤ τ := by
  intro τ hτ
  let t := min τ 1
  have ht0 : 0 < t := lt_min hτ zero_lt_one
  have ht1 : t ≤ 1 := min_le_right _ _
  have htτ : t ≤ τ := min_le_left _ _
  have haTop := hν.tendsto_scale_atTop ha
  let η := t / 48
  have hη : 0 < η := by dsimp [η]; positivity
  let ε := min (1 / 4 : ℝ) η
  have hε : 0 < ε := lt_min (by norm_num) hη
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεη : ε ≤ η := min_le_right _ _
  have hε1 : ε < 1 / 2 := hε4.trans_lt (by norm_num)
  have hεa : 0 < 1 - ε := by linarith
  let Au := 1 / (1 - ε) ^ 2 + η
  have hAu_le : Au ≤ 1 + t / 3 := by
    have hquad : 0 ≤ 6 - 15 * ε + 8 * ε ^ 2 := by nlinarith only [sq_nonneg ε, hε4]
    have hpoly : 0 ≤ (1 + 8 * ε) * (1 - ε) ^ 2 - 1 := by
      have hid : (1 + 8 * ε) * (1 - ε) ^ 2 - 1 =
          ε * (6 - 15 * ε + 8 * ε ^ 2) := by ring
      rw [hid]; positivity
    have hratio : 1 / (1 - ε) ^ 2 ≤ 1 + 8 * ε := by
      have hsq : 0 < (1 - ε) ^ 2 := sq_pos_of_pos hεa
      rw [div_le_iff₀ hsq]; linarith only [hpoly]
    have hεt : 8 * ε + η ≤ t / 3 := by dsimp [η] at hεη ⊢; linarith
    dsimp [Au]; linarith
  let Bl := (1 + ε) ^ 2 + η
  have hBl : 0 < Bl := by dsimp [Bl]; positivity
  have hBl_le : Bl ≤ 1 + t / 3 := by
    have hε1' : ε ≤ 1 := hε4.trans (by norm_num)
    have hs : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith [sq_nonneg ε]
    have ht : 3 * ε + η ≤ t / 3 := by dsimp [η] at hεη ⊢; linarith
    dsimp [Bl]; linarith
  let Cl := Bl⁻¹
  have hCl : 0 < Cl := inv_pos.mpr hBl
  have hCl_lower : 1 - t / 3 ≤ Cl := by
    have hprod : (1 - t / 3) * Bl ≤ 1 := by
      calc
        _ ≤ (1 - t / 3) * (1 + t / 3) := by gcongr; linarith
        _ = 1 - t ^ 2 / 9 := by ring
        _ ≤ 1 := by nlinarith [sq_nonneg t]
    dsimp [Cl]; rw [inv_eq_one_div]; exact (le_div_iff₀ hBl).mpr hprod
  obtain ⟨δ, hδ, hδhalf, N₀, R₀, hsmall⟩ := hν.pi_sum_smallMax hpos hLmeas hLsv
    hlocal hminus ha (t / 3) (by positivity)
  obtain ⟨C, hC, hCbound⟩ := atom_potter_of_local ν hpos hLmeas hLsv hlocal
    (haTop.const_mul_atTop zero_lt_one) hδ
  let κ := min (t / 6) ((t / 3) / C / 2)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκt : κ ≤ t / 6 := min_le_left _ _
  have hκC : 2 * κ ≤ (t / 3) / C := by
    have hh := min_le_right (t / 6) ((t / 3) / C / 2)
    dsimp [κ]; linarith
  obtain ⟨K₁, hK₁, N₁, hsum₁⟩ := measureReal_pi_deviation_tight hν ha κ hκ
  obtain ⟨K₂, hK₂, N₂, hmax₂⟩ := measureReal_pi_max_tight hν ha κ hκ
  let K := max K₁ K₂
  have hK : 0 < K := lt_of_lt_of_le hK₁ (le_max_left _ _)
  have hK₁K : K₁ ≤ K := le_max_left _ _
  have hK₂K : K₂ ≤ K := le_max_right _ _
  let R := max 1 (max R₀ (max ((K + 1) / ε) (3 * K)))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRR₀ : R₀ ≤ R := (le_max_left R₀ _).trans (le_max_right 1 _)
  have hRε : (K + 1) / ε ≤ R :=
    ((le_max_left ((K + 1) / ε) (3 * K)).trans (le_max_right R₀ _)).trans (le_max_right 1 _)
  have hRK : 3 * K ≤ R :=
    ((le_max_right ((K + 1) / ε) (3 * K)).trans (le_max_right R₀ _)).trans (le_max_right 1 _)
  have hbase : Tendsto (fun n => R * a n) atTop atTop := haTop.const_mul_atTop hR
  have hbaseLower : Tendsto (fun n => (1 - ε) * (R * a n)) atTop atTop :=
    hbase.const_mul_atTop hεa
  have hnearUpper := atom_ratio_compact_of_local ν hpos hLmeas hLsv hlocal
    (r := 1 - ε) (s := 1 + ε) hεa hbase η hη
  have hnearLower := atom_ratio_compact_of_local ν hpos hLmeas hLsv hlocal
    (r := (1 + ε)⁻¹) (s := (1 - ε)⁻¹) (inv_pos.mpr (by linarith)) hbaseLower η hη
  have hatom : ∀ᶠ n : ℕ in atTop, 0 < ν.real {(n : ℤ)} := by
    filter_upwards [hlocal.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < L n / (n : ℝ) ^ 2 := div_pos (hpos _ hnR) (sq_pos_of_pos hnR)
    simpa only [Set.ofPred_eq_eq_singleton] using (div_pos_iff_of_pos_right hden).mp hn
  obtain ⟨M, hM⟩ := eventually_atTop.mp hatom
  let U : ℝ := (∫ z, |(z : ℝ)| ∂ν) + 1
  have hU : 0 < U := by dsimp [U]; positivity
  have hevent : ∀ᶠ n : ℕ in atTop, (2 ≤ n ∧ 1 ≤ a n ∧ U + 1 ≤ a n) ∧
      (M : ℝ) ≤ R * a n ∧ (M : ℝ) ≤ (1 - ε) * (R * a n) := by
    filter_upwards [eventually_ge_atTop 2, haTop.eventually_ge_atTop 1,
      haTop.eventually_ge_atTop (U + 1), hbase.eventually_ge_atTop (M : ℝ),
      hbaseLower.eventually_ge_atTop (M : ℝ)] with n hn ha1 haU hMR hML
    exact ⟨⟨hn, ha1, haU⟩, hMR, hML⟩
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hevent
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp hnearUpper
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp hnearLower
  obtain ⟨N₆, hN₆⟩ := eventually_atTop.mp hCbound
  let N := max N₀ (max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆)))))
  refine ⟨N, R, ?_⟩; intro n hn z hz
  have hn₀ : N₀ ≤ n := by dsimp [N] at hn; omega
  have hn₁ : N₁ ≤ n := by dsimp [N] at hn; omega
  have hn₂ : N₂ ≤ n := by dsimp [N] at hn; omega
  have hn₃ : N₃ ≤ n := by dsimp [N] at hn; omega
  have hn₄ : N₄ ≤ n := by dsimp [N] at hn; omega
  have hn₅ : N₅ ≤ n := by dsimp [N] at hn; omega
  have hn₆ : N₆ ≤ n := by dsimp [N] at hn; omega
  obtain ⟨⟨hn2, ha1, haU⟩, hMR, hML⟩ := hN₃ n hn₃
  have ha0 : 0 < a n := zero_lt_one.trans_le ha1
  have hzR₀ : R₀ * a n ≤ (z : ℝ) := (mul_le_mul_of_nonneg_right hRR₀ ha0.le).trans hz
  have hz0 : (0 : ℝ) < z := by
    have hR1 : 1 ≤ R := le_max_left _ _
    have hp : (0 : ℝ) < 1 * a n := by simpa using ha0
    exact hp.trans_le ((mul_le_mul_of_nonneg_right hR1 ha0.le).trans hz)
  have hznonneg : 0 ≤ z := by exact_mod_cast hz0.le
  have hzNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hznonneg
  have hzM : M ≤ z.toNat := by
    have hh : (M : ℝ) ≤ (z : ℝ) := hMR.trans hz
    rw [← hzNat] at hh; exact_mod_cast hh
  have hpz : 0 < ν.real {z} := by simpa only [hzNat] using hM z.toNat hzM
  cases n with
  | zero => omega
  | succ m =>
    have hD : 0 < ((m + 1 : ℕ) : ℝ) * ν.real {z} := by positivity
    generalize hT : z + ⌊truncCentering ν a (m + 1)⌋ = T
    generalize hma : truncMean ν (a (m + 1)) = ma
    generalize hdEq : (⌊truncCentering ν a (m + 1)⌋ : ℝ) - (m : ℝ) * ma = d
    generalize hdev : (fun y : Fin m → ℤ =>
      (∑ i, (y i : ℝ)) - (m : ℝ) * ma) = dev
    generalize hBn : bergerNearSet ε z = Bnear; generalize hBf : bergerFarSet δ ε z = Bfar
    generalize hG : bergerGoodSet K (a (m + 1)) z dev = G
    have hdform : d = (⌊truncCentering ν a (m + 1)⌋ : ℝ) -
        truncCentering ν a (m + 1) + ma := by
      rw [← hdEq, ← hma, truncCentering]; push_cast; ring
    have hfloor :
        |(⌊truncCentering ν a (m + 1)⌋ : ℝ) - truncCentering ν a (m + 1)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (truncCentering ν a (m + 1)),
        Int.lt_floor_add_one (truncCentering ν a (m + 1))]
    have hmU : |ma| < U := by
      rw [← hma]
      exact (berger_truncMean_abs_le_integral_abs hν ha1).trans_lt (by dsimp [U]; linarith)
    have hd : |d| < a (m + 1) := by
      have htri : |d| ≤ |(⌊truncCentering ν a (m + 1)⌋ : ℝ) -
          truncCentering ν a (m + 1)| + |ma| := by rw [hdform]; exact abs_add_le _ _
      linarith only [htri, hfloor, hmU, haU]
    have hβ : K * a (m + 1) + |d| < ε * (z : ℝ) := by
      have hscale : (K + 1) * a (m + 1) ≤ ε * (z : ℝ) := by
        have hmul : K + 1 ≤ ε * R := by simpa only [mul_comm] using (div_le_iff₀ hε).mp hRε
        calc
          _ ≤ (ε * R) * a (m + 1) := by gcongr
          _ = ε * (R * a (m + 1)) := by ring
          _ ≤ ε * (z : ℝ) := mul_le_mul_of_nonneg_left hz hε.le
      nlinarith
    have hKz : K * a (m + 1) < (z : ℝ) / 2 := by
      have hscale : 3 * K * a (m + 1) ≤ (z : ℝ) :=
        (mul_le_mul_of_nonneg_right hRK ha0.le).trans hz
      have hKa : 0 < K * a (m + 1) := mul_pos hK ha0
      nlinarith only [hscale, hKa]
    have hcenter (y : Fin m → ℤ) :
        ((T - ∑ i, y i : ℤ) : ℝ) = (z : ℝ) + d - dev y := by
      rw [← hT, ← hdEq, ← hdev]
      exact berger_center_identity z ⌊truncCentering ν a (m + 1)⌋ ma y
    have hspec := berger_residual_spec (m := m) (T := T) (z := z) (dev := dev)
      (δ := δ) (ε := ε) (K := K) (A := a (m + 1)) (d := d) hcenter hε1 hz0 hβ
    have hnearGood : ∀ y ∈ bergerGoodSet K (a (m + 1)) z dev,
        T - ∑ i, y i ∈ bergerNearSet ε z := hspec.1
    have hstrict := hspec.2.1
    have hsumK : (Measure.pi fun _ : Fin m => ν).real
        {y | K * a (m + 1) < |dev y|} ≤ κ := by
      have hsub : {y : Fin m → ℤ | K * a (m + 1) < |dev y|} ⊆
          {y | K₁ * a (m + 1) < |dev y|} := fun y hy =>
        (mul_le_mul_of_nonneg_right hK₁K ha0.le).trans_lt hy
      calc
        _ ≤ (Measure.pi fun _ : Fin m => ν).real
            {y | K₁ * a (m + 1) < |dev y|} :=
          measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ κ := by rw [← hdev]; simpa only [hma] using hsum₁ (m + 1) hn₁ m (Nat.le_succ m)
    have hmaxK : (Measure.pi fun _ : Fin m => ν).real
        {y | ∃ i, K * a (m + 1) < (y i : ℝ)} ≤ κ := by
      apply (measureReal_mono ?_ (measure_ne_top _ _)).trans
        (hmax₂ (m + 1) hn₂ m (Nat.le_succ m))
      rintro y ⟨i, hi⟩
      exact ⟨i, (mul_le_mul_of_nonneg_right hK₂K ha0.le).trans_lt hi⟩
    have hGc : (Measure.pi fun _ : Fin m => ν).real Gᶜ ≤ 2 * κ := by
      have hsub : Gᶜ ⊆ {y : Fin m → ℤ | K * a (m + 1) < |dev y|} ∪
          {y | ∃ i, K * a (m + 1) < (y i : ℝ)} := by
        simpa only [← hG] using berger_good_compl_subset K (a (m + 1)) z dev hKz
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (by linarith))
    have hGprob : 1 - t / 3 ≤ (Measure.pi fun _ : Fin m => ν).real G := by
      have hc : (Measure.pi fun _ : Fin m => ν).real Gᶜ =
          1 - (Measure.pi fun _ : Fin m => ν).real G := by
        rw [measureReal_compl (Set.to_countable G).measurableSet]; simp [Measure.real]
      rw [hc] at hGc; linarith
    have hFarBad : ∀ y : Fin m → ℤ, T - ∑ i, y i ∈ Bfar → y ∈ Gᶜ := by
      intro y hy; rw [← hBf] at hy; rw [← hG]; exact hspec.2.2 y hy
    have hNearMass (w : ℤ) (hw : w ∈ Bnear) : ν.real {w} ≤ (1 + t / 3) * ν.real {z} := by
      rw [← hBn] at hw
      have hrat := hN₄ (m + 1) hn₄ z w hz (berger_near_ratio hz0 hw)
      have hdiv : ν.real {w} ≤ Au * ν.real {z} := by
        apply (div_le_iff₀ hpz).mp; simpa only [Au, one_div] using hrat.le
      exact hdiv.trans (mul_le_mul_of_nonneg_right hAu_le measureReal_nonneg)
    have hnearMassPos (w : ℤ) (hw : w ∈ Bnear) : 0 < ν.real {w} := by
      rw [← hBn] at hw
      have hwbase : (1 - ε) * (R * a (m + 1)) ≤ (w : ℝ) :=
        (mul_le_mul_of_nonneg_left hz hεa.le).trans hw.1
      have hw0 : 0 ≤ w := by
        have hh : (0 : ℝ) ≤ w := (mul_nonneg hεa.le hz0.le).trans hw.1
        exact_mod_cast hh
      have hwNat : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hw0
      have hwM : M ≤ w.toNat := by
        have hh : (M : ℝ) ≤ (w : ℝ) := hML.trans hwbase
        rw [← hwNat] at hh; exact_mod_cast hh
      simpa only [hwNat] using hM w.toNat hwM
    have hLowerMass (w : ℤ) (hw : w ∈ Bnear) : Cl * ν.real {z} ≤ ν.real {w} := by
      rw [← hBn] at hw
      have hwbase : (1 - ε) * (R * a (m + 1)) ≤ (w : ℝ) :=
        (mul_le_mul_of_nonneg_left hz hεa.le).trans hw.1
      have hrat := hN₅ (m + 1) hn₅ w z hwbase (berger_swap_ratio hε (by linarith) hz0 hw)
      have hBlform : (((1 + ε)⁻¹) ^ 2)⁻¹ + η = Bl := by dsimp [Bl]; field_simp
      rw [hBlform] at hrat
      have hmul : ν.real {z} ≤ Bl * ν.real {w} :=
        (div_le_iff₀ (hnearMassPos w (by rwa [← hBn]))).mp hrat.le
      dsimp [Cl]; rw [inv_mul_eq_div]
      exact (div_le_iff₀ hBl).mpr (by simpa only [mul_comm] using hmul)
    have hnear : (Measure.pi fun _ : Fin (m + 1) => ν).real
        {x | (∑ j, x j) = T ∧ ∃ i, x i ∈ Bnear} ≤
        ((m : ℝ) + 1) * (1 + t / 3) * ν.real {z} :=
      measureReal_pi_sum_exists_mem_le ν m T Bnear (1 + t / 3) z (by positivity) hNearMass
    have hfar : (Measure.pi fun _ : Fin (m + 1) => ν).real
        {x | (∑ j, x j) = T ∧ ∃ i, x i ∈ Bfar} ≤
        ((m : ℝ) + 1) * C * ν.real {z} * (2 * κ) := by
      have hmass (w : ℤ) (hw : w ∈ Bfar) : ν.real {w} ≤ C * ν.real {z} := by
        rw [← hBf] at hw
        exact hN₆ (m + 1) hn₆ z w
          ((mul_le_mul_of_nonneg_right (le_max_left 1 _) ha0.le).trans hz) hw.1.le
      exact (measureReal_pi_sum_exists_mem_residual_le ν T Bfar Gᶜ C z hC.le hmass hFarBad).trans
        (mul_le_mul_of_nonneg_left hGc (by positivity))
    have hsmall' : (Measure.pi fun _ : Fin (m + 1) => ν).real
        {x | ∑ i, x i = T ∧ ∀ i, (x i : ℝ) ≤ δ * (z : ℝ)} ≤
        (t / 3) * (((m + 1 : ℕ) : ℝ) * ν.real {z}) := by
      simpa only [hT] using hsmall (m + 1) hn₀ z hzR₀
    let E : Set (Fin (m + 1) → ℤ) := {x | ∑ i, x i = T}; let S : Set (Fin (m + 1) → ℤ) :=
      {x | ∑ i, x i = T ∧ ∀ i, (x i : ℝ) ≤ δ * (z : ℝ)}
    let V : Set (Fin (m + 1) → ℤ) := {x | ∑ i, x i = T ∧ ∃ i, x i ∈ Bnear}
    let F : Set (Fin (m + 1) → ℤ) := {x | ∑ i, x i = T ∧ ∃ i, x i ∈ Bfar}
    have hEsub : E ⊆ S ∪ (V ∪ F) := by
      intro x hx; by_cases hs : ∀ i, (x i : ℝ) ≤ δ * (z : ℝ)
      · exact Or.inl ⟨hx, hs⟩
      · push Not at hs
        obtain ⟨i, hi⟩ := hs
        by_cases hn : x i ∈ Bnear
        · exact Or.inr (Or.inl ⟨hx, i, hn⟩)
        · have hfar : x i ∈ Bfar := by
            rw [← hBn] at hn; rw [← hBf]; exact ⟨hi, hn⟩
          exact Or.inr (Or.inr ⟨hx, i, hfar⟩)
    have hupper : (Measure.pi fun _ : Fin (m + 1) => ν).real E ≤
        (1 + t) * (((m + 1 : ℕ) : ℝ) * ν.real {z}) := by
      have hsplit := (measureReal_mono hEsub (measure_ne_top _ _)).trans
        ((measureReal_union_le (μ := Measure.pi fun _ : Fin (m + 1) => ν) S (V ∪ F)).trans
          (add_le_add le_rfl
            (measureReal_union_le (μ := Measure.pi fun _ : Fin (m + 1) => ν) V F)))
      calc
        _ ≤ _ + (_ + _) := hsplit
        _ ≤ _ := add_le_add hsmall' (add_le_add hnear hfar)
        _ ≤ _ := by
          have hCκ : ((m : ℝ) + 1) * C * ν.real {z} * (2 * κ) ≤
              (t / 3) * (((m + 1 : ℕ) : ℝ) * ν.real {z}) := by
            calc
              _ ≤ ((m : ℝ) + 1) * C * ν.real {z} * ((t / 3) / C) := by gcongr
              _ = _ := by push_cast; field_simp
          simp only [Nat.cast_add, Nat.cast_one] at hCκ ⊢
          ring_nf at hCκ ⊢
          linarith only [hCκ]
    have hlowerRaw : Cl * ((m : ℝ) + 1) * ν.real {z} *
        (Measure.pi fun _ : Fin m => ν).real G ≤
        (Measure.pi fun _ : Fin (m + 1) => ν).real E := by
      rw [← hG]; apply measureReal_pi_sum_le_of_strict_insertions ν T
        (bergerGoodSet K (a (m + 1)) z dev) (bergerNearSet ε z) Cl z
        hnearGood hstrict
      rw [hBn]; exact hLowerMass
    have hlower : (1 - t) * (((m + 1 : ℕ) : ℝ) * ν.real {z}) ≤
        (Measure.pi fun _ : Fin (m + 1) => ν).real E := by
      have hcoef : 1 - t ≤ Cl * (1 - t / 3) := by
        calc
          _ ≤ (1 - t / 3) * (1 - t / 3) := by nlinarith only [sq_nonneg (t / 3), ht0]
          _ ≤ _ := by gcongr; linarith
      have hrealcoef : (1 - t) * (((m + 1 : ℕ) : ℝ) * ν.real {z}) ≤
          Cl * ((m : ℝ) + 1) * ν.real {z} * (Measure.pi fun _ : Fin m => ν).real G := by
        calc
          _ ≤ (Cl * (1 - t / 3)) * (((m + 1 : ℕ) : ℝ) * ν.real {z}) := by
            gcongr
          _ ≤ _ := by
            have hg := mul_le_mul_of_nonneg_left hGprob
              (show 0 ≤ Cl * ((m : ℝ) + 1) * ν.real {z} by positivity)
            push_cast; linarith
      exact hrealcoef.trans hlowerRaw
    change |(Measure.pi fun _ : Fin (m + 1) => ν).real E /
      (((m + 1 : ℕ) : ℝ) * ν.real {z}) - 1| ≤ τ
    have hlo : 1 - t ≤ (Measure.pi fun _ : Fin (m + 1) => ν).real E /
        (((m + 1 : ℕ) : ℝ) * ν.real {z}) :=
      (le_div_iff₀ hD).mpr (by simpa only [mul_comm] using hlower)
    have hhi : (Measure.pi fun _ : Fin (m + 1) => ν).real E /
        (((m + 1 : ℕ) : ℝ) * ν.real {z}) ≤ 1 + t :=
      (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hupper)
    exact abs_le.mpr ⟨by linarith only [hlo, htτ], by linarith only [hhi, htτ]⟩
end
end BGW.StableTrees.IndexOne
