/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMeasures
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMeasurability
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-!
# Continuity of nonkilled exit integrals

Only finitely many generations can contribute near the given barrier. Comparisons along
their finite paths are locally constant off the equality levels.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

private theorem window_position_add (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (a s : ℝ) (ω : ReproductionField) (u
  :
  Address) :
    position (a + s) ω u = position a ω u + s := by
  induction u generalizing a ω with
  | nil => rfl
  | cons j u ih =>
    simp only [position_cons]
    rw [show a + s + (ω []).2 (j - 1) = a + (ω []).2 (j - 1) + s by ring, ih]

private theorem eventually_le_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousAt f t) (hg : ContinuousAt g t) (hne : f t ≠ g t) :
    ∀ᶠ s in 𝓝 t, f s ≤ g s ↔ f t ≤ g t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [hf.eventually_lt hg hlt] with s hs
    exact iff_of_true hs.le hlt.le
  · filter_upwards [hg.eventually_lt hf hgt] with s hs
    exact iff_of_false (not_le_of_gt hs) (not_le_of_gt hgt)

private def nonkilledExitAt (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (a : ℝ) (ω : ReproductionField) (u :
  Address) :
  Prop :=
  (∀ k < u.length, position a ω (u.take k) ≤ 1) ∧ 1 < position a ω u

private theorem eventually_nonkilledExitAt (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (a t : ℝ) (ω :
  ReproductionField)
    (hne : ∀ u, position (a + t) ω u ≠ 1) (u : Address) :
    ∀ᶠ s in 𝓝 t, nonkilledExitAt _d₀ _hd₀ (a + s) ω u ↔ nonkilledExitAt _d₀ _hd₀ (a + t) ω u := by
  have h (v : Address) : ∀ᶠ s in 𝓝 t,
      position (a + s) ω v ≤ 1 ↔ position (a + t) ω v ≤ 1 := by
    apply eventually_le_iff _d₀ _hd₀ _ continuousAt_const (hne v)
    simp only [window_position_add _d₀ _hd₀]
    fun_prop
  have hp : ∀ᶠ s in 𝓝 t, ∀ k : Fin u.length,
      position (a + s) ω (u.take k) ≤ 1 ↔ position (a + t) ω (u.take k) ≤ 1 :=
    Filter.eventually_all.mpr fun k => h (u.take k)
  filter_upwards [hp, h u] with s hs hu
  have hall : (∀ k < u.length, position (a + s) ω (u.take k) ≤ 1) ↔
      ∀ k < u.length, position (a + t) ω (u.take k) ≤ 1 :=
    ⟨fun h k hk => (hs ⟨k, hk⟩).mp (h k hk), fun h k hk => (hs ⟨k, hk⟩).mpr (h k hk)⟩
  simpa only [nonkilledExitAt, not_le] using and_congr hall (not_congr hu)

private def windowSiblingWeight (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (r : Reproduction) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r.1 => (i : ℕ) + 1 ≠ j),
    (1 + Real.exp (sharedShiftCriticalTilt _d₀ * active r i))

private theorem measurable_windowSiblingWeight (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (j : ℕ) :
    Measurable (fun r => windowSiblingWeight _d₀ _hd₀ r j) := by
  simpa only [windowSiblingWeight, Finset.sum_filter, Function.comp_def, active, id_eq]
    using
    (measurable_activeSum_excluding _d₀ _hd₀ (fun y => 1 + Real.exp (sharedShiftCriticalTilt _d₀ *
      y))
      (by fun_prop)).comp (measurable_id.prodMk (measurable_const : Measurable fun _ => j))

private theorem eventually_goodSiblingPath (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (c a t : ℝ) (ω :
  ReproductionField)
    (hne : ∀ v : Address, ∀ j : ℕ, windowSiblingWeight _d₀ _hd₀ (ω v) j ≠
      Real.exp (sharedShiftCriticalTilt _d₀ *
        (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀) - position (a + t) ω v) / 2))
    (u : Address) :
    ∀ᶠ s in 𝓝 t,
      GoodSiblingPath (sharedShiftCriticalTilt _d₀)
        (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)) (a + s) ω u ↔
      GoodSiblingPath (sharedShiftCriticalTilt _d₀)
        (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)) (a + t) ω u := by
  have h : ∀ᶠ s in 𝓝 t, ∀ k : Fin u.length,
      windowSiblingWeight _d₀ _hd₀ (ω (u.take k)) (u.get k) ≤
        Real.exp (sharedShiftCriticalTilt _d₀ *
          (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀) - position (a + s) ω (u.take k)) / 2)
            ↔
      windowSiblingWeight _d₀ _hd₀ (ω (u.take k)) (u.get k) ≤
        Real.exp (sharedShiftCriticalTilt _d₀ *
          (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀) - position (a + t) ω (u.take k)) / 2)
            :=
            by
    rw [Filter.eventually_all]
    intro k
    have hc : ContinuousAt (fun s => Real.exp (sharedShiftCriticalTilt _d₀ *
        (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀) - position (a + s) ω (u.take k)) / 2)) t
          := by
      simp only [window_position_add _d₀ _hd₀]
      fun_prop
    exact eventually_le_iff _d₀ _hd₀ continuousAt_const hc (hne _ _)
  filter_upwards [h] with s hs
  exact forall_congr' hs

private def nonkilledExitWeight (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (a : ℝ) (ω :
  ReproductionField)
    (u : Address) : Prop :=
  match κ with
  | none => nonkilledExitAt _d₀ _hd₀ a ω u
  | some c => nonkilledExitAt _d₀ _hd₀ a ω u ∧ GoodSiblingPath (sharedShiftCriticalTilt _d₀)
        (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)) a ω u

private def nonkilledExitMeasure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (a : ℝ) (ω :
  ReproductionField) :
    Measure ℝ :=
  match κ with
  | none => nonkilledHighBarrierOvershootMeasure 1 a ω
  | some c => nonkilledTiltedHighBarrierGoodOvershootMeasure (sharedShiftCriticalTilt _d₀) c 1 a ω

private theorem lintegral_nonkilledExitMeasure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (a : ℝ) (ω
  :
  ReproductionField)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂nonkilledExitMeasure _d₀ _hd₀ κ a ω) =
      ∑' n : ℕ, ∑ u ∈ (generation (tree ω) n).filter (nonkilledExitWeight _d₀ _hd₀ κ a ω),
        g (position a ω u - 1) := by
  cases κ with
  | none =>
    rw [nonkilledExitMeasure, lintegral_nonkilledHighBarrierOvershootMeasure _ _ _ _ hg]
    congr 1
    funext n
    apply Finset.sum_congr
    · exact Finset.filter_congr (fun _ _ => Iff.rfl)
    · exact fun _ _ => rfl
  | some c =>
    simp only [nonkilledExitMeasure, nonkilledExitWeight, nonkilledExitAt]
    rw [nonkilledGoodOvershoot_eq_sum _d₀ _hd₀, lintegral_sum_measure]
    congr 1
    funext n
    rw [lintegral_finsetSum_measure]
    apply Finset.sum_congr
    · exact Finset.filter_congr (fun _ _ => Iff.rfl)
    · intro u hu
      exact lintegral_dirac' _ hg

private theorem locally_finite_nonkilledExitIntegral (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option ℝ) (a t
  :
  ℝ)
    (ω : ReproductionField)
    (hN : ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ generation (tree ω) n,
      position 0 ω u < 1 - (a + t) - 1)
    (hstable : ∀ u, ∀ᶠ s in 𝓝 t,
      nonkilledExitWeight _d₀ _hd₀ κ (a + s) ω u ↔ nonkilledExitWeight _d₀ _hd₀ κ (a + t) ω u)
    (g : ℝ → ℝ) (hg : Continuous g) (hgpos : ∀ y, 0 ≤ g y) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ s, 0 ≤ G s) ∧
      (fun s => ∫⁻ y, ENNReal.ofReal (g y) ∂nonkilledExitMeasure _d₀ _hd₀ κ (a + s) ω) =ᶠ[𝓝 t]
        fun s => ENNReal.ofReal (G s) := by
  obtain ⟨N, hN⟩ := hN
  let exits (n : ℕ) := (generation (tree ω) n).filter (nonkilledExitWeight _d₀ _hd₀ κ (a + t) ω)
  let G := fun s => ∑ n ∈ Finset.range N, ∑ u ∈ exits n, g (position (a + s) ω u - 1)
  refine ⟨G, ?_, fun s => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hgpos _, ?_⟩
  · dsimp only [G]
    simp only [window_position_add _d₀ _hd₀]
    fun_prop
  have hprefix : ∀ᶠ s in 𝓝 t, ∀ n : Fin N,
      (generation (tree ω) n).filter (nonkilledExitWeight _d₀ _hd₀ κ (a + s) ω) = exits n := by
    rw [Filter.eventually_all]
    intro n
    filter_upwards [(Filter.eventually_all_finset (generation (tree ω) n)).mpr
      (fun u _ => hstable u)] with s hs
    exact Finset.filter_congr hs
  filter_upwards [hprefix, Iio_mem_nhds (show t < t + 1 by linarith)] with s hs hst
  have hnone (n : ℕ) (hn : n ∉ Finset.range N) :
      (generation (tree ω) n).filter (nonkilledExitWeight _d₀ _hd₀ κ (a + s) ω) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hgen, he⟩ := Finset.mem_filter.mp hu
    have hlt := hN n (by simpa only [Finset.mem_range, not_lt] using hn) u hgen
    have hst' : s < t + 1 := hst
    have hexit : nonkilledExitAt _d₀ _hd₀ (a + s) ω u := by
      cases κ with
      | none => exact he
      | some c => exact he.1
    have hupper : 1 < position (a + s) ω u := hexit.2
    rw [show a + s = 0 + (a + s) by ring, window_position_add _d₀ _hd₀] at hupper
    exact (not_lt_of_ge (show position 0 ω u + (a + s) ≤ 1 by linarith only [hlt, hst'])) hupper
  rw [lintegral_nonkilledExitMeasure _d₀ _hd₀ _ _ _ _ hg.measurable.ennreal_ofReal,
    tsum_eq_sum (s := Finset.range N)]
  · rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hgpos _)]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hs ⟨n, Finset.mem_range.mp hn⟩]
    exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => hgpos _)).symm
  · intro n hn
    simp [hnone n hn]

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
