/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import BGW.Skorokhod.ExchangeableBlockBridgeAuxSubsets
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Phases of whole-block endpoint increments

The centered values of a bridge at zero and one differ by one. Their phases therefore agree,
and the phase of the last whole-block increment closes the cyclic grid.
-/

public section

open MeasureTheory

namespace BGW.Skorokhod.ExchangeableBlockBridge

/-- The phase is a continuous function of the centered increment. -/
theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private lemma phase_sub (x y : ℝ) : phase (x - y) = phase x / phase y := by
  have hy : phase y ≠ 0 := by
    intro he
    simpa [he] using norm_phase y
  rw [eq_div_iff hy, ← phase_add, sub_add_cancel]

/-- The phase of a centered grid increment is the ratio of the two cyclic vertex phases.
The formula at the wrap uses the equality of the original bridge endpoints. -/
theorem phase_centeredEdge_eq {n : ℕ} [NeZero n] (b : unitInterval → ℝ)
    (hb : b 1 = b 0) (L R : Fin n → unitInterval)
    (hL : ∀ i, (L i : ℝ) = (i : ℝ) / n)
    (hR : ∀ i, (R i : ℝ) = (i : ℝ) / n + 1 / n) (i : Fin n) :
    phase (b (L (i + 1)) + (L (i + 1) : ℝ)) /
        phase (b (L i) + (L i : ℝ)) =
      phase (b (R i) - b (L i) + 1 / n) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hmod : (i + 1).val = (i.val + 1) % n := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hr : b (R i) - b (L i) + 1 / n =
      (b (R i) + (R i : ℝ)) - (b (L i) + (L i : ℝ)) := by
    rw [hL, hR]
    ring
  rw [hr, phase_sub]
  congr 1
  by_cases hi : i.val + 1 < n
  · have he : L (i + 1) = R i := by
      apply Subtype.ext
      rw [hL, hR]
      rw [hmod, Nat.mod_eq_of_lt hi, Nat.cast_add, Nat.cast_one, add_div]
    rw [he]
  · have hi' : i.val + 1 = n := by omega
    have hl : L (i + 1) = 0 := by
      apply Subtype.ext
      rw [hL]
      change ((i + 1).val : ℝ) / n = 0
      simp [hmod, hi']
    have hr : R i = 1 := by
      apply Subtype.ext
      rw [hR, ← add_div]
      change ((i.val : ℝ) + 1) / n = 1
      rw [show (i.val : ℝ) + 1 = n from by exact_mod_cast hi', div_self hn.ne']
    rw [hl, hr]
    change phase (b 0 + 0) = phase (b 1 + 1)
    rw [hb, add_zero, phase_add, phase_one, mul_one]

/-- A measurable coordinate function transports exchangeability to a row that agrees
almost everywhere with its coordinatewise application. -/
theorem map_exchangeable_of_ae_coord {Ω ι B C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure Ω) (F : Ω → ι → B) (hF : Measurable F)
    (f : B → C) (hf : Measurable f) (Z : Ω → ι → C)
    (heq : ∀ᵐ ω ∂μ, ∀ i, Z ω i = f (F ω i))
    (hex : ∀ π : Equiv.Perm ι, Measure.map (fun ω i => F ω (π i)) μ = Measure.map F μ)
    (π : Equiv.Perm ι) :
    Measure.map (fun ω i => Z ω (π i)) μ = Measure.map Z μ := by
  let T (v : ι → B) (i : ι) := f (v i)
  have hT : Measurable T := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hFπ : Measurable (fun ω i => F ω (π i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (π i)).comp hF
  have hleft : (fun ω i => Z ω (π i)) =ᵐ[μ] T ∘ (fun ω i => F ω (π i)) :=
    heq.mono fun ω h => funext fun i => h (π i)
  have hright : Z =ᵐ[μ] T ∘ F := heq.mono fun ω h => funext h
  rw [Measure.map_congr hleft, Measure.map_congr hright, ← Measure.map_map hT hFπ,
    hex π, Measure.map_map hT hF]

end BGW.Skorokhod.ExchangeableBlockBridge
