/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import BGW.Skorokhod.ExchangeableBlockBridgeAuxSeparation
import Mathlib.Order.Interval.Finset.Fin

/-!
# Detecting two large increments in separated quarters

For a mesh divisible by four, a marked block in the first quarter and another in the
last quarter cannot both meet a short bridge window.
-/

public section

open MeasureTheory Set

namespace BGW.Skorokhod.ExchangeableBlockBridge

private lemma measurableSet_markedPair {ι B : Type*} [Finite ι] [MeasurableSpace B]
    (P : ι → ι → Prop) (E : Set B) (hE : MeasurableSet E) :
    MeasurableSet {x : ι → B | ∃ i j, P i j ∧ x i ∈ E ∧ x j ∈ E} := by
  rw [show {x : ι → B | ∃ i j, P i j ∧ x i ∈ E ∧ x j ∈ E} =
      ⋃ i : ι, ⋃ j : ι, ({x | P i j} ∩ ((fun x : ι → B => x i) ⁻¹' E) ∩
        ((fun x : ι → B => x j) ⁻¹' E)) by
    ext x
    simp [and_assoc]]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  exact ((MeasurableSet.const (P i j)).inter (hE.preimage (measurable_pi_apply i))).inter
    (hE.preimage (measurable_pi_apply j))

/-- Exchangeability bounds the mass of a two-marked row by sixteen times the mass of rows
with marked coordinates in the first and last quarters. -/
theorem measure_two_marked_le_of_quarters {Ω B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : ℕ} (hm : 0 < m) (X : Ω → Fin (4 * m) → B) (hX : Measurable X)
    (hex : ∀ π : Equiv.Perm (Fin (4 * m)),
      Measure.map (fun ω i => X ω (π i)) μ = Measure.map X μ)
    (E : Set B) (hE : MeasurableSet E) :
    μ.real {ω | ∃ i j : Fin (4 * m), i ≠ j ∧ X ω i ∈ E ∧ X ω j ∈ E} ≤
      16 * μ.real {ω | ∃ i j : Fin (4 * m),
        (i.val < m ∧ 3 * m ≤ j.val) ∧ X ω i ∈ E ∧ X ω j ∈ E} := by
  let a : Fin (4 * m) := ⟨m, by omega⟩
  let b : Fin (4 * m) := ⟨3 * m, by omega⟩
  let S := Finset.Iio a ×ˢ Finset.Ici b
  have hs (i j : Fin (4 * m)) : (i, j) ∈ S ↔ i.val < m ∧ 3 * m ≤ j.val := by
    simp only [S, Finset.mem_product, Finset.mem_Iio, Finset.mem_Ici]
    rfl
  have hsep (p : Fin (4 * m) × Fin (4 * m)) (hp : p ∈ S) : p.1 ≠ p.2 := by
    have h := (hs p.1 p.2).mp hp
    intro he
    rw [he] at h
    omega
  have hn : S.card = m ^ 2 := by
    dsimp only [S]
    rw [Finset.card_product, Fin.card_Iio, Fin.card_Ici]
    change m * (4 * m - 3 * m) = m ^ 2
    rw [show 4 * m - 3 * m = m by omega, pow_two]
  let ν := Measure.map X μ
  have hν (π : Equiv.Perm (Fin (4 * m))) :
      Measure.map (fun (x : Fin (4 * m) → B) i => x (π i)) ν = ν := by
    exact (Measure.map_map (Measurable.of_eval fun i => measurable_pi_apply (π i)) hX).trans
      (hex π)
  have h := measure_two_marked_le ν hν E hE S hsep
  have heq : {x : Fin (4 * m) → B | ∃ p ∈ S, x p.1 ∈ E ∧ x p.2 ∈ E} =
      {x | ∃ i j : Fin (4 * m), (i.val < m ∧ 3 * m ≤ j.val) ∧ x i ∈ E ∧ x j ∈ E} := by
    ext x
    constructor
    · rintro ⟨⟨i, j⟩, hij, hxi, hxj⟩
      exact ⟨i, j, (hs i j).mp hij, hxi, hxj⟩
    · rintro ⟨i, j, hij, hxi, hxj⟩
      exact ⟨(i, j), (hs i j).mpr hij, hxi, hxj⟩
  rw [heq] at h
  dsimp only [ν] at h
  rw [map_measureReal_apply hX (measurableSet_markedPair (fun i j => i ≠ j) E hE),
    map_measureReal_apply hX
      (measurableSet_markedPair (fun i j : Fin (4 * m) => i.val < m ∧ 3 * m ≤ j.val) E hE),
    hn, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  change (m : ℝ) ^ 2 * μ.real
      {ω | ∃ i j, i ≠ j ∧ X ω i ∈ E ∧ X ω j ∈ E} ≤ (4 * (m : ℝ)) ^ 2 * μ.real
      {ω | ∃ i j, (i.val < m ∧ 3 * m ≤ j.val) ∧ X ω i ∈ E ∧ X ω j ∈ E} at h
  have hm' : 0 < (m : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hm) _
  apply (mul_le_mul_iff_of_pos_left hm').mp
  exact h.trans_eq (by ring)

/-- Either the first-quarter block ends before the transition or the last-quarter block
starts after it. The centered increment of whichever block is outside the transition is
bounded by twice the window tolerance. -/
theorem small_centered_edges_of_window (b : unitInterval → ℝ) (u : unitInterval)
    {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hp : ∀ t : unitInterval, (t : ℝ) ≤ u → |b t + (t : ℝ)| ≤ ε)
    (hs : ∀ t : unitInterval, (u : ℝ) + ε ≤ t → |b t - (1 - (t : ℝ))| ≤ ε)
    (l₁ r₁ l₂ r₂ : unitInterval)
    (hle₁ : (l₁ : ℝ) ≤ r₁) (hle₂ : (l₂ : ℝ) ≤ r₂)
    (hr₁ : (r₁ : ℝ) ≤ 1 / 4) (hl₂ : 3 / 4 ≤ (l₂ : ℝ)) :
    |b r₁ - b l₁ + ((r₁ : ℝ) - (l₁ : ℝ))| ≤ 2 * ε ∨
      |b r₂ - b l₂ + ((r₂ : ℝ) - (l₂ : ℝ))| ≤ 2 * ε := by
  by_cases hu : (r₁ : ℝ) ≤ u
  · left
    have h := add_le_add (hp r₁ hu) (hp l₁ (hle₁.trans hu))
    rw [show b r₁ - b l₁ + ((r₁ : ℝ) - (l₁ : ℝ)) =
        (b r₁ + r₁) - (b l₁ + l₁) by ring]
    exact (abs_sub _ _).trans (h.trans_eq (by ring))
  · right
    have hu' : (u : ℝ) + ε ≤ l₂ := by linarith
    have h := add_le_add (hs r₂ (hu'.trans hle₂)) (hs l₂ hu')
    rw [show b r₂ - b l₂ + ((r₂ : ℝ) - (l₂ : ℝ)) =
        (b r₂ - (1 - (r₂ : ℝ))) - (b l₂ - (1 - (l₂ : ℝ))) by ring]
    exact (abs_sub _ _).trans (h.trans_eq (by ring))

end BGW.Skorokhod.ExchangeableBlockBridge
