/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLTAux
import BGW.Skorokhod.JumpMatching
import BGW.Skorokhod.StepApprox

/-!
# Finite large-jump matching for critical-drift square sums

Uniform value and left-limit control places every macroscopic jump in a finite aligned family.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Topology
open BGW.Skorokhod

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquaresH

private noncomputable def largeTerm (δ : ℝ) (f : D 1 ℝ) (t : unitInterval) : ℝ :=
  if δ < |pathJump f t| then pathJump f t ^ 2 else 0

private lemma leftLim_comp_timeChange_aux (u : D 1 ℝ) (σ : TimeChange 1)
    (t : unitInterval) :
    Function.leftLim u (σ t) = Function.leftLim (fun s => u (σ s)) t := by
  by_cases ht : t = 0
  · subst t
    have hσ : σ (0 : unitInterval) = 0 := TimeChange.apply_zero σ zero_le_one
    simp only [leftLim_eq_of_isBot (a := (0 : unitInterval)) isBot_bot, hσ]
  · have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    symm
    apply leftLim_eq_of_tendsto
    apply ((isCadlag u).tendsto_nhdsLT_leftLim (σ t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨σ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact σ.strictMono hs

private lemma aligned_value_bddAbove (u f : D 1 ℝ) (σ : TimeChange 1) :
    BddAbove (Set.range fun t : unitInterval => |u (σ t) - f t|) := by
  simpa only [Real.dist_eq, abs_sub_comm] using bddAbove_range_dist f u σ

private lemma leftLim_aligned_abs_le_aux (u f : D 1 ℝ) (σ : TimeChange 1)
    (t : unitInterval) :
    |Function.leftLim u (σ t) - Function.leftLim f t| ≤
      ⨆ s : unitInterval, |u (σ s) - f s| := by
  rw [leftLim_comp_timeChange_aux]
  by_cases ht : t = 0
  · subst t
    simp only [leftLim_eq_of_isBot (a := (0 : unitInterval)) isBot_bot]
    exact le_ciSup_of_le (aligned_value_bddAbove u f σ) 0 le_rfl
  · have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    have hu : Tendsto (fun s => u (σ s)) (𝓝[<] t)
        (𝓝 (Function.leftLim (fun s => u (σ s)) t)) := by
      apply tendsto_leftLim_of_tendsto
      refine ⟨Function.leftLim u (σ t), ?_⟩
      apply ((isCadlag u).tendsto_nhdsLT_leftLim (σ t)).comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨σ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact σ.strictMono hs
    have hf := (isCadlag f).tendsto_nhdsLT_leftLim t
    apply le_of_tendsto (hu.sub hf).abs
    exact Eventually.of_forall fun s =>
      le_ciSup_of_le (aligned_value_bddAbove u f σ) s le_rfl

private lemma leftLim_aligned_bddAbove_aux (u f : D 1 ℝ) (σ : TimeChange 1) :
    BddAbove (Set.range fun t : unitInterval =>
      |Function.leftLim u (σ t) - Function.leftLim f t|) := by
  refine ⟨⨆ s : unitInterval, |u (σ s) - f s|, ?_⟩
  rintro x ⟨t, rfl⟩
  exact leftLim_aligned_abs_le_aux u f σ t

private theorem tsum_largeTerm_eq_sum {f : D 1 ℝ} {δ : ℝ} (hδ : 0 < δ)
    (S : Finset unitInterval)
    (hS : ∀ t : unitInterval, δ / 2 < |pathJump f t| → t ∈ S) :
    (∑' t : unitInterval, largeTerm δ f t) = ∑ s : S, largeTerm δ f s := by
  classical
  have hsub : Function.support (largeTerm δ f) ⊆ Set.range ((↑) : S → unitInterval) := by
    intro t ht
    change largeTerm δ f t ≠ 0 at ht
    have hj : δ / 2 < |pathJump f t| := by
      by_contra h
      have hz : largeTerm δ f t = 0 := by
        simp only [largeTerm]
        split_ifs with hl
        · linarith
        · rfl
      exact ht hz
    exact ⟨⟨t, hS t hj⟩, rfl⟩
  have heq := (Subtype.val_injective : Function.Injective ((↑) : S → unitInterval)).tsum_eq hsub
  simpa only [tsum_fintype] using heq.symm

private theorem tendsto_largeTerm_of_jumpAligned {u : ℕ → D 1 ℝ} {f : D 1 ℝ}
    {σ : ℕ → TimeChange 1} (h : JumpAligned u f σ) {δ : ℝ} (hδ : 0 < δ)
    (hδcont : ∀ t : unitInterval, |pathJump f t| ≠ δ) :
    Tendsto (fun n => ∑' t : unitInterval, largeTerm δ (u n) t) atTop
      (𝓝 (∑' t : unitInterval, largeTerm δ f t)) := by
  classical
  let S : Finset unitInterval := (finite_setOf_jump_gt f (half_pos hδ)).toFinset
  have hmem (t : unitInterval) (ht : δ / 2 < |pathJump f t|) : t ∈ S := by
    simp only [S, Set.Finite.mem_toFinset]
    change δ / 2 < dist (Function.leftLim f t) (f t)
    simpa only [Real.dist_eq, pathJump, abs_sub_comm] using ht
  have hS : ∀ r ∈ S, pathJump f r ≠ 0 := by
    intro r hr
    have hr' : δ / 2 < dist (Function.leftLim f r) (f r) := by
      simp only [S, Set.Finite.mem_toFinset] at hr
      exact hr
    have hrpos : 0 < |pathJump f r| := by
      simpa only [pathJump, Real.dist_eq, abs_sub_comm] using (half_pos hδ).trans hr'
    exact abs_pos.mp hrpos
  have hmatch := (finite_jump_matching h S hS).2.1
  have hval : ∀ᶠ n in atTop, (⨆ t : unitInterval, |u n (σ n t) - f t|) < δ / 4 :=
    h.2.eventually (Iio_mem_nhds (by positivity))
  have hleft : ∀ᶠ n in atTop,
      (⨆ t : unitInterval, |Function.leftLim (u n) (σ n t) - Function.leftLim f t|) < δ / 4 :=
    (jumpAligned_leftLim h).eventually (Iio_mem_nhds (by positivity))
  have hsub : ∀ᶠ n in atTop, Function.support (largeTerm δ (u n)) ⊆
      Set.range (fun s : S => σ n s) := by
    filter_upwards [hval, hleft] with n hn hnleft t ht
    change largeTerm δ (u n) t ≠ 0 at ht
    have htδ : δ < |pathJump (u n) t| := by
      by_contra hnot
      exact ht (by simp [largeTerm, hnot])
    let s : unitInterval := (σ n).symm t
    have hst : σ n s = t := (σ n).apply_symm_apply t
    have hv : |u n t - f s| ≤ ⨆ q : unitInterval, |u n (σ n q) - f q| := by
      rw [← hst]
      exact le_ciSup_of_le (aligned_value_bddAbove (u n) f (σ n)) s le_rfl
    have hl : |Function.leftLim (u n) t - Function.leftLim f s| ≤
        ⨆ q : unitInterval, |Function.leftLim (u n) (σ n q) - Function.leftLim f q| := by
      rw [← hst]
      exact le_ciSup_of_le (leftLim_aligned_bddAbove_aux (u n) f (σ n)) s le_rfl
    have herr : |pathJump (u n) t - pathJump f s| < δ / 2 := by
      calc
        |pathJump (u n) t - pathJump f s| =
            |(u n t - f s) - (Function.leftLim (u n) t - Function.leftLim f s)| := by
          congr 1
          simp only [pathJump]
          ring
        _ ≤ |u n t - f s| + |Function.leftLim (u n) t - Function.leftLim f s| :=
          abs_sub _ _
        _ ≤ (⨆ q : unitInterval, |u n (σ n q) - f q|) +
            (⨆ q : unitInterval,
              |Function.leftLim (u n) (σ n q) - Function.leftLim f q|) := add_le_add hv hl
        _ < δ / 4 + δ / 4 := add_lt_add hn hnleft
        _ = δ / 2 := by ring
    have hsδ : δ / 2 < |pathJump f s| := by
      have htri : |pathJump (u n) t| ≤
          |pathJump (u n) t - pathJump f s| + |pathJump f s| := by
        simpa only [sub_add_cancel] using
          abs_add_le (pathJump (u n) t - pathJump f s) (pathJump f s)
      linarith
    exact ⟨⟨s, hmem s hsδ⟩, hst⟩
  have hsum : Tendsto (fun n => ∑ s : S, largeTerm δ (u n) (σ n s)) atTop
      (𝓝 (∑ s : S, largeTerm δ f s)) := by
    apply tendsto_finsetSum Finset.univ
    intro s hs
    have hj := (hmatch s s.2).2.2.2
    rcases lt_or_gt_of_ne (hδcont s) with hlt | hgt
    · apply Tendsto.congr' _ tendsto_const_nhds
      have hev := (continuous_abs.continuousAt.tendsto.comp hj).eventually
        (Iio_mem_nhds hlt)
      filter_upwards [hev] with n hn
      change |pathJump (u n) (σ n s)| < δ at hn
      simp [largeTerm, not_lt.mpr hlt.le, not_lt.mpr hn.le]
    · have hlim : largeTerm δ f s = pathJump f s ^ 2 := by
        simp only [largeTerm, hgt, ↓reduceIte]
      rw [hlim]
      apply Tendsto.congr' _ (hj.pow 2)
      have hev := (continuous_abs.continuousAt.tendsto.comp hj).eventually
        (Ioi_mem_nhds hgt)
      filter_upwards [hev] with n hn
      change δ < |pathJump (u n) (σ n s)| at hn
      simp [largeTerm, hn]
  rw [tsum_largeTerm_eq_sum hδ S hmem]
  apply hsum.congr'
  filter_upwards [hsub] with n hn
  have heq := ((σ n).injective.comp Subtype.val_injective).tsum_eq hn
  simpa only [tsum_fintype, Function.comp_apply] using heq

end BGW.Probability.BridgeConvergence.CriticalDriftSquaresH
