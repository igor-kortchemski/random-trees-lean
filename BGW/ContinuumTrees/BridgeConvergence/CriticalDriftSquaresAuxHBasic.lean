/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLTAux
import BGW.Skorokhod.JumpEnumeration
import BGW.Skorokhod.JumpMatching
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Deterministic helpers for critical-drift jump squares

A measurable countable jump cover gives measurable thresholded square sums. Dominated
convergence identifies the residual after removing large jumps.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Topology
open BGW.Skorokhod

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquaresH

private noncomputable def jumpTerm (P : ℝ → Prop) [DecidablePred P]
    (f : D 1 ℝ) (t : unitInterval) : ℝ :=
  if P (pathJump f t) then pathJump f t ^ 2 else 0

private noncomputable def coveredJumpTerm (P : ℝ → Prop) [DecidablePred P]
    (n : ℕ) (f : D 1 ℝ) : ℝ :=
  if ∀ m < n, unitJumpTimeCover m f ≠ unitJumpTimeCover n f then
    jumpTerm P f (unitJumpTimeCover n f)
  else 0

private theorem measurable_jumpTerm {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) :
    Measurable fun p : D 1 ℝ × unitInterval => jumpTerm P p.1 p.2 := by
  have hj : Measurable fun p : D 1 ℝ × unitInterval => pathJump p.1 p.2 :=
    BGW.Skorokhod.measurable_eval₂.sub measurable_unitLeftLim
  exact Measurable.ite (hP.preimage hj) (hj.pow_const 2) measurable_const

private theorem measurable_coveredJumpTerm {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) (n : ℕ) : Measurable (coveredJumpTerm P n) := by
  have hj : Measurable (fun p : D 1 ℝ × unitInterval => jumpTerm P p.1 p.2) :=
    measurable_jumpTerm hP
  have hjn := hj.comp (measurable_id.prodMk (unitJumpTimeCover_spec.1 n))
  apply Measurable.ite _ hjn measurable_const
  have hmeas : MeasurableSet (⋂ m : Fin n,
      {f : D 1 ℝ | unitJumpTimeCover m f ≠ unitJumpTimeCover n f}) :=
    MeasurableSet.iInter fun m =>
      (measurableSet_eq_fun (unitJumpTimeCover_spec.1 m)
        (unitJumpTimeCover_spec.1 n)).compl
  convert hmeas using 1
  ext f
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro h m
    exact h m m.isLt
  · intro h m hm
    exact h ⟨m, hm⟩

private theorem tsum_jumpTerm_eq_covered {P : ℝ → Prop} [DecidablePred P]
    (f : D 1 ℝ) :
    ∑' t : unitInterval, jumpTerm P f t = ∑' n : ℕ, coveredJumpTerm P n f := by
  classical
  let i : Function.support (fun n => coveredJumpTerm P n f) → unitInterval :=
    fun n => unitJumpTimeCover n.1 f
  have hi : Function.Injective i := by
    intro m n hmn
    change unitJumpTimeCover m.1 f = unitJumpTimeCover n.1 f at hmn
    apply Subtype.ext
    by_contra hne
    rcases lt_trichotomy m.1 n.1 with h | h | h
    · have hnfirst : ∀ k < n.1,
          unitJumpTimeCover k f ≠ unitJumpTimeCover n.1 f := by
        by_contra hn
        exact n.2 (by simp [coveredJumpTerm, hn])
      exact hnfirst m.1 h hmn
    · exact hne h
    · have hmfirst : ∀ k < m.1,
          unitJumpTimeCover k f ≠ unitJumpTimeCover m.1 f := by
        by_contra hm
        exact m.2 (by simp [coveredJumpTerm, hm])
      exact hmfirst n.1 h hmn.symm
  apply tsum_eq_tsum_of_ne_zero_bij i hi
  · intro t ht
    change jumpTerm P f t ≠ 0 at ht
    have hj : pathJump f t ≠ 0 := by
      intro hj
      simp [jumpTerm, hj] at ht
    have hj' : f t - Function.leftLim f t ≠ 0 := by simpa [pathJump] using hj
    obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 f t (sub_ne_zero.mp hj')
    let hex : ∃ n, unitJumpTimeCover n f = t := ⟨n, hn⟩
    let N := Nat.find hex
    have hN : unitJumpTimeCover N f = t := Nat.find_spec hex
    have hfirst : ∀ m < N, unitJumpTimeCover m f ≠ unitJumpTimeCover N f := by
      intro m hm hmt
      exact Nat.find_min hex hm (hmt.trans hN)
    have hterm : coveredJumpTerm P N f ≠ 0 := by
      unfold coveredJumpTerm
      split_ifs
      simpa only [hN] using ht
    exact ⟨⟨N, hterm⟩, hN⟩
  · intro n
    by_cases hfirst : ∀ m < n.1,
        unitJumpTimeCover m f ≠ unitJumpTimeCover n.1 f
    · unfold coveredJumpTerm
      split_ifs with h
      · rfl
      · exact (h hfirst).elim
    · exact (n.2 (by simp [coveredJumpTerm, hfirst])).elim

private theorem measurable_tsum_jumpTerm {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) :
    Measurable (fun f : D 1 ℝ => ∑' t : unitInterval, jumpTerm P f t) := by
  simp_rw [tsum_jumpTerm_eq_covered]
  exact Measurable.tsum (measurable_coveredJumpTerm hP)

private theorem measurable_tsum_pathJump_sq :
    Measurable (fun f : D 1 ℝ => ∑' t : unitInterval, pathJump f t ^ 2) := by
  simpa only [jumpTerm, ite_true] using
    (measurable_tsum_jumpTerm (P := fun _ => True) MeasurableSet.univ)

private theorem measurable_tsum_large_pathJump_sq (δ : ℝ) :
    Measurable (fun f : D 1 ℝ => ∑' t : unitInterval,
      if δ < |pathJump f t| then pathJump f t ^ 2 else 0) := by
  simpa only [jumpTerm] using
    (measurable_tsum_jumpTerm (P := fun x => δ < |x|)
      (measurableSet_lt measurable_const continuous_abs.measurable))

private theorem measurable_tsum_small_pathJump_sq (δ : ℝ) :
    Measurable (fun f : D 1 ℝ => ∑' t : unitInterval,
      if |pathJump f t| ≤ δ then pathJump f t ^ 2 else 0) := by
  simpa only [jumpTerm] using
    (measurable_tsum_jumpTerm (P := fun x => |x| ≤ δ)
      (measurableSet_le continuous_abs.measurable measurable_const))

private theorem summable_large_pathJump_sq {f : D 1 ℝ}
    (hf : Summable fun t : unitInterval => pathJump f t ^ 2) (δ : ℝ) :
    Summable (fun t : unitInterval =>
      if δ < |pathJump f t| then pathJump f t ^ 2 else 0) := by
  apply Summable.of_nonneg_of_le (fun t => by split_ifs <;> positivity) _ hf
  intro t
  split_ifs with h
  · exact le_rfl
  · exact sq_nonneg _

private theorem summable_small_pathJump_sq {f : D 1 ℝ}
    (hf : Summable fun t : unitInterval => pathJump f t ^ 2) (δ : ℝ) :
    Summable (fun t : unitInterval =>
      if |pathJump f t| ≤ δ then pathJump f t ^ 2 else 0) := by
  apply Summable.of_nonneg_of_le (fun t => by split_ifs <;> positivity) _ hf
  intro t
  split_ifs with h
  · exact le_rfl
  · exact sq_nonneg _

private theorem large_add_small_pathJump_sq {f : D 1 ℝ}
    (hf : Summable fun t : unitInterval => pathJump f t ^ 2) (δ : ℝ) :
    (∑' t : unitInterval, if δ < |pathJump f t| then pathJump f t ^ 2 else 0) +
      (∑' t : unitInterval, if |pathJump f t| ≤ δ then pathJump f t ^ 2 else 0) =
        ∑' t : unitInterval, pathJump f t ^ 2 := by
  rw [← (summable_large_pathJump_sq hf δ).tsum_add (summable_small_pathJump_sq hf δ)]
  apply tsum_congr
  intro t
  by_cases h : δ < |pathJump f t| <;> simp [h, not_lt.mp]

private theorem tendsto_small_pathJump_sq {f : D 1 ℝ}
    (hf : Summable fun t : unitInterval => pathJump f t ^ 2) :
    Tendsto (fun δ => ∑' t : unitInterval,
      if |pathJump f t| ≤ δ then pathJump f t ^ 2 else 0) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun δ => ∑' t : unitInterval,
      if |pathJump f t| ≤ δ then pathJump f t ^ 2 else 0) (𝓝[>] 0)
      (𝓝 (∑' _t : unitInterval, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hf
    · intro t
      by_cases hj : pathJump f t = 0
      · simp [hj]
      · have habs : 0 < |pathJump f t| := abs_pos.mpr hj
        apply Tendsto.congr' _ tendsto_const_nhds
        have hev : ∀ᶠ δ in 𝓝[>] 0, δ < |pathJump f t| :=
          nhdsWithin_le_nhds (Iio_mem_nhds habs)
        filter_upwards [hev] with δ hδ'
        simp [not_le.mpr hδ']
    · exact Eventually.of_forall fun δ t => by
        rw [Real.norm_eq_abs]
        split_ifs
        · exact le_of_eq (abs_of_nonneg (sq_nonneg _))
        · simpa using sq_nonneg (pathJump f t)
  simpa using hlim



private theorem jumpTerm_nonneg (P : ℝ → Prop) [DecidablePred P]
    (f : D 1 ℝ) (t : unitInterval) : 0 ≤ jumpTerm P f t := by
  unfold jumpTerm
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private theorem ofReal_coveredJumpTerm_ne_zero_iff {P : ℝ → Prop} [DecidablePred P]
    (n : ℕ) (f : D 1 ℝ) :
    ENNReal.ofReal (coveredJumpTerm P n f) ≠ 0 ↔ coveredJumpTerm P n f ≠ 0 := by
  have hn : 0 ≤ coveredJumpTerm P n f := by
    unfold coveredJumpTerm
    split_ifs
    · exact jumpTerm_nonneg P f _
    · exact le_rfl
  constructor
  · intro h heq
    exact h (by simp [heq])
  · intro h heq
    exact h (le_antisymm (ENNReal.ofReal_eq_zero.mp heq) hn)

private theorem tsum_ofReal_jumpTerm_eq_covered {P : ℝ → Prop} [DecidablePred P]
    (f : D 1 ℝ) :
    ∑' t : unitInterval, ENNReal.ofReal (jumpTerm P f t) =
      ∑' n : ℕ, ENNReal.ofReal (coveredJumpTerm P n f) := by
  classical
  let i : Function.support (fun n => ENNReal.ofReal (coveredJumpTerm P n f)) → unitInterval :=
    fun n => unitJumpTimeCover n.1 f
  have hi : Function.Injective i := by
    intro m n hmn
    change unitJumpTimeCover m.1 f = unitJumpTimeCover n.1 f at hmn
    apply Subtype.ext
    by_contra hne
    rcases lt_trichotomy m.1 n.1 with h | h | h
    · have hnfirst : ∀ k < n.1,
          unitJumpTimeCover k f ≠ unitJumpTimeCover n.1 f := by
        by_contra hn
        exact (ofReal_coveredJumpTerm_ne_zero_iff n.1 f).mp n.2
          (by simp [coveredJumpTerm, hn])
      exact hnfirst m.1 h hmn
    · exact hne h
    · have hmfirst : ∀ k < m.1,
          unitJumpTimeCover k f ≠ unitJumpTimeCover m.1 f := by
        by_contra hm
        exact (ofReal_coveredJumpTerm_ne_zero_iff m.1 f).mp m.2
          (by simp [coveredJumpTerm, hm])
      exact hmfirst n.1 h hmn.symm
  apply tsum_eq_tsum_of_ne_zero_bij i hi
  · intro t ht
    change ENNReal.ofReal (jumpTerm P f t) ≠ 0 at ht
    have hj : pathJump f t ≠ 0 := by
      intro hj
      simp [jumpTerm, hj] at ht
    have hj' : f t - Function.leftLim f t ≠ 0 := by simpa [pathJump] using hj
    obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 f t (sub_ne_zero.mp hj')
    let hex : ∃ n, unitJumpTimeCover n f = t := ⟨n, hn⟩
    let N := Nat.find hex
    have hN : unitJumpTimeCover N f = t := Nat.find_spec hex
    have hfirst : ∀ m < N, unitJumpTimeCover m f ≠ unitJumpTimeCover N f := by
      intro m hm hmt
      exact Nat.find_min hex hm (hmt.trans hN)
    have hterm : coveredJumpTerm P N f ≠ 0 := by
      apply (ofReal_coveredJumpTerm_ne_zero_iff N f).mp
      unfold coveredJumpTerm
      split_ifs
      simpa only [hN] using ht
    exact ⟨⟨N, (ofReal_coveredJumpTerm_ne_zero_iff N f).mpr hterm⟩, hN⟩
  · intro n
    have hn : coveredJumpTerm P n.1 f ≠ 0 :=
      (ofReal_coveredJumpTerm_ne_zero_iff n.1 f).mp n.2
    by_cases hfirst : ∀ m < n.1,
        unitJumpTimeCover m f ≠ unitJumpTimeCover n.1 f
    · unfold coveredJumpTerm
      split_ifs with h
      · simp only [i]
      · exact (h hfirst).elim
    · exact (hn (by simp [coveredJumpTerm, hfirst])).elim

private theorem summable_jumpTerm_iff {P : ℝ → Prop} [DecidablePred P] (f : D 1 ℝ) :
    Summable (jumpTerm P f) ↔ ∑' n : ℕ, ENNReal.ofReal (coveredJumpTerm P n f) ≠ ∞ := by
  rw [← tsum_ofReal_jumpTerm_eq_covered]
  have hnonneg (t : unitInterval) : 0 ≤ jumpTerm P f t := jumpTerm_nonneg P f t
  have hsum : (∑' t : unitInterval, ENNReal.ofReal (jumpTerm P f t)) =
      ∑' t : unitInterval, (Real.toNNReal (jumpTerm P f t) : ℝ≥0∞) := by
    apply tsum_congr
    intro t
    exact (ENNReal.ofNNReal_toNNReal _).symm
  rw [hsum]
  have hreal : (fun t : unitInterval => (Real.toNNReal (jumpTerm P f t) : ℝ)) =
      jumpTerm P f := by
    funext t
    exact Real.coe_toNNReal _ (hnonneg t)
  have hleft : Summable (jumpTerm P f) ↔
      Summable (fun t : unitInterval => (Real.toNNReal (jumpTerm P f t) : ℝ)) := by
    rw [hreal]
  exact hleft.trans ((NNReal.summable_coe (f := fun t : unitInterval =>
    Real.toNNReal (jumpTerm P f t))).trans
    (ENNReal.tsum_coe_ne_top_iff_summable (f := fun t : unitInterval =>
      Real.toNNReal (jumpTerm P f t))).symm)

private theorem measurableSet_summable_jumpTerm {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {x | P x}) :
    MeasurableSet {f : D 1 ℝ | Summable (jumpTerm P f)} := by
  have hm : Measurable (fun f : D 1 ℝ =>
      ∑' n : ℕ, ENNReal.ofReal (coveredJumpTerm P n f)) :=
    Measurable.tsum fun n => ENNReal.measurable_ofReal.comp (measurable_coveredJumpTerm hP n)
  have hset : MeasurableSet {f : D 1 ℝ |
      ∑' n : ℕ, ENNReal.ofReal (coveredJumpTerm P n f) < ∞} := hm measurableSet_Iio
  convert hset using 1
  ext f
  change Summable (jumpTerm P f) ↔
    (∑' n : ℕ, ENNReal.ofReal (coveredJumpTerm P n f)) < ∞
  rw [lt_top_iff_ne_top]
  exact summable_jumpTerm_iff (P := P) f

private theorem pathJump_driftPath_aux (c : ℝ) (f : D 1 ℝ) (t : unitInterval) :
    pathJump (driftPath c f) t = pathJump f t := by
  by_cases ht : t = 0
  · subst t
    simp [pathJump, driftPath_apply,
      leftLim_eq_of_isBot (a := (0 : unitInterval)) isBot_bot]
  · have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    have hlin : Tendsto (fun s : unitInterval => c * (s : ℝ))
        (𝓝[<] t) (𝓝 (c * (t : ℝ))) :=
      (continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hleft : Function.leftLim (driftPath c f) t =
        Function.leftLim f t - c * (t : ℝ) := by
      apply leftLim_eq_of_tendsto
      exact (BGW.Skorokhod.isCadlag f).tendsto_nhdsLT_leftLim t |>.sub hlin
    simp only [pathJump, driftPath_apply, hleft]
    ring

end BGW.Probability.BridgeConvergence.CriticalDriftSquaresH
