/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Separating two marked blocks under permutation invariance

The ordered positions of two distinct indices under a uniform permutation have equal
fiber cardinalities. An exchangeable row with two marked blocks therefore has a
quantitatively positive chance to display a marked pair in two separated regions.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace BGW.Skorokhod.ExchangeableBlockBridge

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma exists_perm_pair (p q : ι × ι) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    ∃ π : Equiv.Perm ι, π p.1 = q.1 ∧ π p.2 = q.2 := by
  let f (p : ι × ι) (b : Bool) := if b then p.1 else p.2
  have hinj (p : ι × ι) (hp : p.1 ≠ p.2) : Function.Injective (f p) := by
    intro b c e
    cases b <;> cases c <;> simp_all [f, Ne.symm hp]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (f p) (f q) (hinj p hp) (hinj q hq)
  exact ⟨π, hπ true, hπ false⟩

private lemma card_place_pair [DecidableEq ι] (a b : ι) (hab : a ≠ b)
    (S : Finset (ι × ι)) (hS : ∀ p ∈ S, p.1 ≠ p.2) :
    S.card * Fintype.card (Equiv.Perm ι) ≤
      (Fintype.card ι) ^ 2 *
        ((Finset.univ : Finset (Equiv.Perm ι)).filter
          (fun π => (π.symm a, π.symm b) ∈ S)).card := by
  classical
  let D := (Finset.univ : Finset (ι × ι)).filter fun p => p.1 ≠ p.2
  let f (π : Equiv.Perm ι) := (π.symm a, π.symm b)
  let M (p : ι × ι) := ((Finset.univ : Finset (Equiv.Perm ι)).filter
    (fun π => f π = p)).card
  have hpos (p : ι × ι) (hp : p ∈ D) : M p = M (a, b) := by
    obtain ⟨τ, hτ₁, hτ₂⟩ := exists_perm_pair p (a, b) (Finset.mem_filter.mp hp).2 hab
    let e : Equiv.Perm (Equiv.Perm ι) :=
      { toFun := fun π => τ.symm.trans π
        invFun := fun π => τ.trans π
        left_inv := by intro π; ext i; simp
        right_inv := by intro π; ext i; simp }
    apply Finset.card_bijective e e.bijective
    intro π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have he : f (e π) = (τ (f π).1, τ (f π).2) := rfl
    rw [he]
    constructor
    · intro h
      rw [h]
      exact Prod.ext hτ₁ hτ₂
    · intro h
      exact Prod.ext (τ.injective ((congrArg Prod.fst h).trans hτ₁.symm))
        (τ.injective ((congrArg Prod.snd h).trans hτ₂.symm))
  have hDS : S ⊆ D := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS p hp⟩
  have htotal : Fintype.card (Equiv.Perm ι) = D.card * M (a, b) := by
    rw [Fintype.card, Finset.card_eq_sum_card_fiberwise (f := f) (t := D)
      (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hab (π.symm.injective h)⟩)]
    rw [Finset.sum_congr rfl hpos]
    simp
  have hpart : ((Finset.univ : Finset (Equiv.Perm ι)).filter
      (fun π => f π ∈ S)).card = S.card * M (a, b) := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    rw [Finset.sum_congr rfl (fun p hp => hpos p (hDS hp))]
    simp
  have hD : D.card ≤ (Fintype.card ι) ^ 2 := by
    simpa [pow_two] using Finset.card_le_univ D
  change _ ≤ _ * (Finset.univ.filter fun π => f π ∈ S).card
  rw [htotal, hpart]
  calc
    S.card * (D.card * M (a, b)) = D.card * (S.card * M (a, b)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hD

/-- For an exchangeable row, the probability of two marked coordinates is controlled by
the probability of a marked pair within any chosen set of ordered distinct positions. -/
theorem measure_two_marked_le {B : Type*} [MeasurableSpace B] [DecidableEq ι]
    (μ : Measure (ι → B)) [IsFiniteMeasure μ]
    (hex : ∀ π : Equiv.Perm ι, Measure.map (fun (x : ι → B) i => x (π i)) μ = μ)
    (E : Set B) (hE : MeasurableSet E)
    (S : Finset (ι × ι)) (hS : ∀ p ∈ S, p.1 ≠ p.2) :
    (S.card : ℝ) * μ.real {x | ∃ a b : ι, a ≠ b ∧ x a ∈ E ∧ x b ∈ E} ≤
      (Fintype.card ι : ℝ) ^ 2 * μ.real {x | ∃ p ∈ S, x p.1 ∈ E ∧ x p.2 ∈ E} := by
  classical
  let A : Set (ι → B) := {x | ∃ a b : ι, a ≠ b ∧ x a ∈ E ∧ x b ∈ E}
  let C : Set (ι → B) := {x | ∃ p ∈ S, x p.1 ∈ E ∧ x p.2 ∈ E}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ a : ι, ⋃ b : ι,
        ({x | a ≠ b} ∩ ((fun x : ι → B => x a) ⁻¹' E) ∩
          ((fun x : ι → B => x b) ⁻¹' E)) by
      ext x
      simp [A, and_assoc]]
    apply MeasurableSet.iUnion
    intro a
    apply MeasurableSet.iUnion
    intro b
    exact ((MeasurableSet.const (a ≠ b)).inter (hE.preimage (measurable_pi_apply a))).inter
      (hE.preimage (measurable_pi_apply b))
  have hC : MeasurableSet C := by
    rw [show C = ⋃ p : ι × ι,
        ({x | p ∈ S} ∩ ((fun x : ι → B => x p.1) ⁻¹' E) ∩
          ((fun x : ι → B => x p.2) ⁻¹' E)) by
      ext x
      simp [C, and_assoc]]
    apply MeasurableSet.iUnion
    intro p
    exact ((MeasurableSet.const (p ∈ S)).inter (hE.preimage (measurable_pi_apply p.1))).inter
      (hE.preimage (measurable_pi_apply p.2))
  have hCind : Measurable (C.indicator (1 : (ι → B) → ℝ)) :=
    (show Measurable (1 : (ι → B) → ℝ) from measurable_const).indicator hC
  let J (π : Equiv.Perm ι) (x : ι → B) :=
    C.indicator (1 : (ι → B) → ℝ) (fun i => x (π i))
  have hJ (π : Equiv.Perm ι) : Integrable (J π) μ := by
    have hm : Measurable (fun (x : ι → B) i => x (π i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (π i)
    change Integrable ((C.indicator (1 : (ι → B) → ℝ)) ∘ _) μ
    rw [← integrable_map_measure hCind.aestronglyMeasurable
      hm.aemeasurable, hex π]
    exact (integrable_const _).indicator hC
  have hint (π : Equiv.Perm ι) : ∫ x, J π x ∂μ = μ.real C := by
    have hm : Measurable (fun (x : ι → B) i => x (π i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (π i)
    rw [← integral_map hm.aemeasurable hCind.aestronglyMeasurable,
      hex π, integral_indicator_one hC]
  have hpoint (x : ι → B) :
      ((S.card * Fintype.card (Equiv.Perm ι) : ℕ) : ℝ) *
          A.indicator (1 : (ι → B) → ℝ) x ≤
        (Fintype.card ι : ℝ) ^ 2 * ∑ π, J π x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      obtain ⟨a, b, hab, ha, hb⟩ := hx
      let U := Finset.univ.filter (fun π : Equiv.Perm ι => (fun i => x (π i)) ∈ C)
      have hsub :
          (Finset.univ.filter (fun π : Equiv.Perm ι => (π.symm a, π.symm b) ∈ S)) ⊆ U := by
        intro π hπ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (show (fun i => x (π i)) ∈ C from
            ⟨(π.symm a, π.symm b), (Finset.mem_filter.mp hπ).2,
              by simpa using ha, by simpa using hb⟩)⟩
      have hcount : S.card * Fintype.card (Equiv.Perm ι) ≤ (Fintype.card ι) ^ 2 * U.card :=
        (card_place_pair a b hab S hS).trans (Nat.mul_le_mul_left _
          (Finset.card_le_card hsub))
      have heq : ∑ π, J π x = (U.card : ℝ) := by
        have h : (U.card : ℝ) = ∑ _π ∈ U, (1 : ℝ) := by simp
        rw [h]
        dsimp only [U]
        rw [Finset.sum_filter]
        simp only [J, indicator_apply, Pi.one_apply]
      rw [heq]
      exact_mod_cast hcount
    · rw [indicator_of_notMem hx, mul_zero]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun π _ => indicator_nonneg
        (fun _ _ => zero_le_one) _)
  have hI : Integrable (A.indicator (1 : (ι → B) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hle := integral_mono (hI.const_mul ((S.card * Fintype.card (Equiv.Perm ι) : ℕ) : ℝ))
    ((integrable_finsetSum _ fun π _ => hJ π).const_mul ((Fintype.card ι : ℝ) ^ 2)) hpoint
  rw [integral_const_mul, integral_const_mul, integral_indicator_one hA,
    integral_finsetSum _ (fun π _ => hJ π)] at hle
  simp only [hint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul] at hle
  have hpos : 0 < (Fintype.card (Equiv.Perm ι) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  change (S.card : ℝ) * μ.real A ≤ (Fintype.card ι : ℝ) ^ 2 * μ.real C
  exact (mul_le_mul_iff_right₀ hpos).mp (by
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hle)

end BGW.Skorokhod.ExchangeableBlockBridge
