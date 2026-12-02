/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Basic.ENNReal.Inv

/-!
# Constant weights in finite fibers

A product parametrization with the same auxiliary choices in each fiber
gives a uniform marginal when the points in the product have constant mass.
-/

namespace BGW.Fragmentation.CayleyCutComparisonAux

open scoped ENNReal

/-- Count a total mass and a conditional atom through a product parametrization. -/
public theorem uniformFiberMass {A B C : Type*} [Finite B] [Finite C] [Nonempty B] [Nonempty C]
    {p : A → Prop} [DecidablePred p] [DecidableEq B] (f : A → B)
    (e : {a // p a} ≃ B × C) (he : ∀ a, (e a).1 = f a.val)
    {r : ℝ≥0∞} (hr : 0 < r) (hr' : r < ∞) :
    let w (a : A) := if p a then r else 0
    (0 < (∑' a, w a) ∧ (∑' a, w a) < ∞) ∧
      ∀ b : B, (∑' a, if f a = b then w a else 0) / (∑' a, w a) =
        (Nat.card B : ℝ≥0∞)⁻¹ := by
  classical
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite C
  have hs (g : B → ℝ≥0∞) :
      (∑' a : A, if p a then g (f a) else 0) = ∑' bc : B × C, g bc.1 := by
    calc
      _ = ∑' a : A, {a : A | p a}.indicator (fun z => g (f z)) a := by
        apply tsum_congr
        intro a
        by_cases ha : p a <;> simp [ha]
      _ = ∑' a : {a // p a}, g (f a.val) :=
        (tsum_subtype {a : A | p a} (fun a => g (f a))).symm
      _ = ∑' a : {a // p a}, g (e a).1 := tsum_congr fun a => by rw [he a]
      _ = _ := e.tsum_eq (fun bc => g bc.1)
  let c : ℝ≥0∞ := (Nat.card C : ℝ≥0∞) * r
  have hden : (∑' a : A, if p a then r else 0) = (Nat.card B : ℝ≥0∞) * c := by
    rw [hs (fun _ => r), ENNReal.tsum_prod']
    simp [c, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hc : 0 < c := ENNReal.mul_pos_iff.mpr ⟨by exact_mod_cast (Nat.card_pos (α := C)), hr⟩
  have hc' : c < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hr'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hden]
    exact ENNReal.mul_pos_iff.mpr ⟨by exact_mod_cast (Nat.card_pos (α := B)), hc⟩
  · rw [hden]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hc'
  · intro b
    have hnum : (∑' a : A, if f a = b then (if p a then r else 0) else 0) = c := by
      calc
        _ = ∑' a : A, if p a then (if f a = b then r else 0) else 0 := by
          refine tsum_congr fun a => ?_
          by_cases h : p a <;> simp [h]
        _ = ∑' bc : B × C, if bc.1 = b then r else 0 := hs (fun b' => if b' = b then r else 0)
        _ = c := by
          rw [ENNReal.tsum_prod', tsum_eq_single b]
          · simp [c, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
          · intro b' h
            simp [h]
    rw [hnum, hden]
    calc
      _ = (1 * c) / ((Nat.card B : ℝ≥0∞) * c) := by rw [one_mul]
      _ = 1 / (Nat.card B : ℝ≥0∞) := ENNReal.mul_div_mul_right _ _ hc.ne' hc'.ne
      _ = _ := one_div _

end BGW.Fragmentation.CayleyCutComparisonAux
