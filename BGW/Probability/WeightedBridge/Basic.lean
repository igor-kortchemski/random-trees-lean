/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.WeightedFinite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.OfMap

import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite weighted bridges

A bridge is represented by its nonnegative integer increments, whose sum is the
prescribed endpoint. Step weights are arbitrary nonnegative real numbers, without a
summability assumption. This module defines their normalized finite laws and proves
invariance under exponential tilting, including the empty-path boundary case.

Provenance: donor `2402.04098v3-levymaps`.
Snapshot SHA-256: f422836ea7285c0ee07d7cfbc0165806fb4291a6a7c3e9fb6f624df305dac3b3.
Sources:
`LevyMaps/Discrete/WeightedBridge.lean`.
-/

@[expose] public section

namespace BGW.Probability.WeightedBridge

open scoped BigOperators NNReal ENNReal

/-- Nonnegative increments of a length-`n` path from zero to `m`. -/
def Bridge (n m : ℕ) := {x : Fin n → ℕ // ∑ i, x i = m}

/-- Each increment is bounded by the prescribed endpoint. -/
theorem step_le {n m : ℕ} (p : Bridge n m) (i : Fin n) : p.val i ≤ m := by
  calc
    p.val i ≤ ∑ j, p.val j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = m := p.property

/-- Finiteness is proved by embedding into bounded increment vectors. -/
noncomputable instance (n m : ℕ) : Fintype (Bridge n m) :=
  Fintype.ofInjective
    (fun p i => (⟨p.val i, Nat.lt_succ_of_le (step_le p i)⟩ : Fin (m + 1)))
    (by
      intro p q h
      apply Subtype.ext
      funext i
      exact congrArg Fin.val (congrFun h i))

/-- Product of step weights along the bridge. -/
def weight {n m : ℕ} (w : ℕ → ℝ≥0) (p : Bridge n m) : ℝ≥0 :=
  ∏ i, w (p.val i)

/-- Total weight of all bridges with the specified length and endpoint. -/
noncomputable def normalizer (w : ℕ → ℝ≥0) (n m : ℕ) : ℝ≥0 :=
  ∑ p : Bridge n m, weight w p

private def blockIndexEquiv {n a : ℕ} (h : Bridge n a) :
    (Σ i : Fin n, Fin (h.val i)) ≃ Fin a :=
  finSigmaFinEquiv.trans (finCongr h.property)

private def blockFlattenEquiv {n a : ℕ} (h : Bridge n a) (b : ℕ) :
    ((j : Bridge n b) × (∀ i, Bridge (h.val i) (j.val i))) ≃ Bridge a b :=
  let e := blockIndexEquiv h
  { toFun := fun x =>
      ⟨fun k => (x.2 (e.symm k).1).val (e.symm k).2, by
        calc
          ∑ k : Fin a, (x.2 (e.symm k).1).val (e.symm k).2 =
              ∑ s : Σ i : Fin n, Fin (h.val i), (x.2 s.1).val s.2 :=
            Equiv.sum_comp e.symm (fun s : Σ i : Fin n, Fin (h.val i) =>
              (x.2 s.1).val s.2)
          _ = ∑ i, x.1.val i := by
            rw [Fintype.sum_sigma]
            exact Finset.sum_congr rfl fun i _ => (x.2 i).property
          _ = b := x.1.property⟩
    invFun := fun r =>
      let j : Bridge n b :=
        ⟨fun i => ∑ t : Fin (h.val i), r.val (e ⟨i, t⟩), by
          calc
            ∑ i, ∑ t : Fin (h.val i), r.val (e ⟨i, t⟩) =
                ∑ s : Σ i : Fin n, Fin (h.val i), r.val (e s) := by
              rw [Fintype.sum_sigma]
            _ = ∑ k, r.val k := Equiv.sum_comp e _
            _ = b := r.property⟩
      ⟨j, fun i => ⟨fun t => r.val (e ⟨i, t⟩), rfl⟩⟩
    left_inv := by
      rintro ⟨j, q⟩
      dsimp only [e]
      have hval (s : Σ i : Fin n, Fin (h.val i)) :
          (q ((blockIndexEquiv h).symm (blockIndexEquiv h s)).1).val
              ((blockIndexEquiv h).symm (blockIndexEquiv h s)).2 =
            (q s.1).val s.2 :=
        congrArg (fun s : Σ i : Fin n, Fin (h.val i) => (q s.1).val s.2)
          (Equiv.symm_apply_apply _ _)
      have hji (i : Fin n) :
          (∑ t : Fin (h.val i),
            (q ((blockIndexEquiv h).symm (blockIndexEquiv h ⟨i, t⟩)).1).val
              ((blockIndexEquiv h).symm (blockIndexEquiv h ⟨i, t⟩)).2) = j.val i := by
        calc
          _ = ∑ t : Fin (h.val i), (q i).val t :=
            Finset.sum_congr rfl fun t _ => hval ⟨i, t⟩
          _ = j.val i := (q i).property
      apply Sigma.ext
      · apply Subtype.ext
        funext i
        exact hji i
      · apply Function.hfunext rfl
        intro i i' hii
        cases hii
        apply (Subtype.heq_iff_coe_eq fun x => by
          change (∑ t, x t = ∑ t : Fin (h.val i),
            (q ((blockIndexEquiv h).symm (blockIndexEquiv h ⟨i, t⟩)).1).val
              ((blockIndexEquiv h).symm (blockIndexEquiv h ⟨i, t⟩)).2) ↔
            (∑ t, x t = j.val i)
          rw [hji i]).2
        funext t
        exact hval ⟨i, t⟩
    right_inv := by
      intro r
      apply Subtype.ext
      funext k
      change r.val (e (e.symm k)) = r.val k
      rw [e.apply_symm_apply] }

private theorem weight_blockFlatten {n a : ℕ} (h : Bridge n a) (b : ℕ) (w : ℕ → ℝ≥0)
    (x : (j : Bridge n b) × (∀ i, Bridge (h.val i) (j.val i))) :
    weight w (blockFlattenEquiv h b x) = ∏ i, weight w (x.2 i) := by
  let e := blockIndexEquiv h
  calc
    weight w (blockFlattenEquiv h b x) =
        ∏ s : Σ i : Fin n, Fin (h.val i), w ((x.2 s.1).val s.2) := by
      unfold weight blockFlattenEquiv
      exact Equiv.prod_comp e.symm (fun s : Σ i : Fin n, Fin (h.val i) =>
        w ((x.2 s.1).val s.2))
    _ = ∏ i, weight w (x.2 i) := by
      rw [Fintype.prod_sigma]
      rfl

/-- Flattening scalar blocks with prescribed lengths and sums distributes their total weight. -/
private theorem sum_prod_normalizer {n a : ℕ} (w : ℕ → ℝ≥0) (h : Bridge n a) (b : ℕ) :
    ∑ j : Bridge n b, ∏ i, normalizer w (h.val i) (j.val i) = normalizer w a b := by
  classical
  calc
    ∑ j : Bridge n b, ∏ i, normalizer w (h.val i) (j.val i) =
        ∑ j : Bridge n b, ∑ q : ∀ i, Bridge (h.val i) (j.val i),
          ∏ i, weight w (q i) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [normalizer, Fintype.prod_sum]
    _ = ∑ x : (j : Bridge n b) × (∀ i, Bridge (h.val i) (j.val i)),
        ∏ i, weight w (x.2 i) := by
      rw [Fintype.sum_sigma]
    _ = ∑ x : (j : Bridge n b) × (∀ i, Bridge (h.val i) (j.val i)),
        weight w (blockFlattenEquiv h b x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [weight_blockFlatten]
    _ = ∑ r : Bridge a b, weight w r := Equiv.sum_comp (blockFlattenEquiv h b) _
    _ = normalizer w a b := rfl

/-- The product of a length-`n` black bridge normalizer and a length-`a` white bridge normalizer
expands over black bridges with sum `a` and length-`n` vectors of white block totals with sum
`b`. The black steps give the white block lengths. -/
theorem normalizer_mul_eq_sum (w₀ w₁ : ℕ → ℝ≥0) (n a b : ℕ) :
    normalizer w₀ n a * normalizer w₁ a b =
      ∑ p : Bridge n a × Bridge n b,
        weight w₀ p.1 * ∏ i, normalizer w₁ (p.1.val i) (p.2.val i) := by
  calc
    normalizer w₀ n a * normalizer w₁ a b =
        ∑ h : Bridge n a, weight w₀ h * normalizer w₁ a b := by
      rw [normalizer, Finset.sum_mul]
    _ = ∑ h : Bridge n a, weight w₀ h *
        ∑ j : Bridge n b, ∏ i, normalizer w₁ (h.val i) (j.val i) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [sum_prod_normalizer]
    _ = ∑ h : Bridge n a, ∑ j : Bridge n b, weight w₀ h *
        ∏ i, normalizer w₁ (h.val i) (j.val i) := by
      simp_rw [Finset.mul_sum]
    _ = ∑ p : Bridge n a × Bridge n b,
        weight w₀ p.1 * ∏ i, normalizer w₁ (p.1.val i) (p.2.val i) := by
      rw [Fintype.sum_prod_type]

/-- Exponential tilting of step weights; no generating series is needed. -/
def tilt (w : ℕ → ℝ≥0) (a b : ℝ≥0) : ℕ → ℝ≥0 :=
  fun k => a * b ^ k * w k

/-- The common change in weight on a fixed-endpoint bridge. -/
theorem weight_tilt {n m : ℕ} (w : ℕ → ℝ≥0) (a b : ℝ≥0) (p : Bridge n m) :
    weight (tilt w a b) p = a ^ n * b ^ m * weight w p := by
  simp only [weight, tilt, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, p.property]

/-- The normalizer changes by the same common factor. -/
theorem normalizer_tilt (w : ℕ → ℝ≥0) (a b : ℝ≥0) (n m : ℕ) :
    normalizer (tilt w a b) n m = a ^ n * b ^ m * normalizer w n m := by
  simp only [normalizer, weight_tilt, Finset.mul_sum]

/-- Positive tilting preserves compatibility of the endpoint and the weights. -/
theorem normalizer_tilt_pos_iff (w : ℕ → ℝ≥0) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (n m : ℕ) :
    0 < normalizer (tilt w a b) n m ↔ 0 < normalizer w n m := by
  rw [normalizer_tilt]
  exact mul_pos_iff_of_pos_left (mul_pos (pow_pos ha n) (pow_pos hb m))

/-- Normalized masses sum to one when the total weight is positive. -/
theorem sum_normalized_weight (w : ℕ → ℝ≥0) (n m : ℕ)
    (h : 0 < normalizer w n m) :
    ∑ p : Bridge n m, weight w p / normalizer w n m = 1 := by
  rw [← Finset.sum_div, ← normalizer, div_self (ne_of_gt h)]

/-- The finite weighted-bridge probability law, defined only for positive total weight. -/
noncomputable def law (w : ℕ → ℝ≥0) (n m : ℕ) (h : 0 < normalizer w n m) :
    PMF (Bridge n m) :=
  PMF.ofFintype (fun p => ((weight w p / normalizer w n m : ℝ≥0) : ℝ≥0∞))
    (by exact_mod_cast sum_normalized_weight w n m h)

/-- The mass assigned to a bridge is its normalized weight. -/
@[simp]
theorem law_apply (w : ℕ → ℝ≥0) (n m : ℕ) (h : 0 < normalizer w n m)
    (p : Bridge n m) :
    law w n m h p = ((weight w p / normalizer w n m : ℝ≥0) : ℝ≥0∞) := rfl

/-- The bridge law is normalization of its finite nonnegative real weights. -/
theorem law_eq_weightedFinitePMFNNReal (w : ℕ → ℝ≥0) (n m : ℕ)
    (h : 0 < normalizer w n m) :
    law w n m h = BGW.Probability.weightedFinitePMFNNReal (weight w)
      (by simpa [normalizer] using h) := by
  apply PMF.ext
  intro p
  rw [law_apply]
  unfold BGW.Probability.weightedFinitePMFNNReal
  rw [BGW.Probability.weightedFinitePMF_apply]
  change ((weight w p / normalizer w n m : ℝ≥0) : ℝ≥0∞) =
    (weight w p : ℝ≥0∞) / ∑ q, (weight w q : ℝ≥0∞)
  rw [ENNReal.coe_div (ne_of_gt h), ← ENNReal.ofNNReal_finsetSum]
  rfl

/-- Lemma 3.1(i) of [KM23]: exponential tilting preserves the entire bridge law. -/
theorem law_tilt (w : ℕ → ℝ≥0) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (n m : ℕ) (h : 0 < normalizer w n m) :
    law (tilt w a b) n m ((normalizer_tilt_pos_iff w ha hb n m).2 h) =
      law w n m h := by
  apply PMF.ext
  intro p
  simp only [law_apply, weight_tilt, normalizer_tilt]
  rw [mul_div_mul_left _ _ (ne_of_gt (mul_pos (pow_pos ha n) (pow_pos hb m)))]

/-- An incompatible endpoint remains incompatible after positive tilting. -/
theorem normalizer_tilt_eq_zero_iff (w : ℕ → ℝ≥0) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (n m : ℕ) :
    normalizer (tilt w a b) n m = 0 ↔ normalizer w n m = 0 := by
  rw [normalizer_tilt, mul_eq_zero]
  simp [ne_of_gt ha, ne_of_gt hb]

/-- Zero total weight means every admissible increment vector has zero weight. -/
theorem normalizer_eq_zero_iff (w : ℕ → ℝ≥0) (n m : ℕ) :
    normalizer w n m = 0 ↔ ∀ p : Bridge n m, weight w p = 0 := by
  simp [normalizer]

/-- The unique bridge of length zero and endpoint zero. -/
def emptyBridge : Bridge 0 0 := ⟨Fin.elim0, by simp⟩

/-- The empty increment vector is the only empty bridge. -/
instance : Unique (Bridge 0 0) where
  default := emptyBridge
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-- The empty bridge has total weight one. -/
@[simp]
theorem normalizer_empty (w : ℕ → ℝ≥0) : normalizer w 0 0 = 1 := by
  simp [normalizer, weight]

/-- A positive endpoint is impossible for a path of length zero. -/
theorem normalizer_empty_of_ne_zero (w : ℕ → ℝ≥0) {m : ℕ} (hm : m ≠ 0) :
    normalizer w 0 m = 0 := by
  have : IsEmpty (Bridge 0 m) := ⟨fun p => hm (by simpa using p.property.symm)⟩
  simp [normalizer]

/-- At the admissible empty endpoint the law is the point mass at the empty path. -/
theorem law_empty (w : ℕ → ℝ≥0) :
    law w 0 0 (by simp) = PMF.pure emptyBridge := by
  apply PMF.ext
  intro p
  have hp : p = emptyBridge := Subsingleton.elim _ _
  subst p
  simp [law_apply, weight]

end BGW.Probability.WeightedBridge
