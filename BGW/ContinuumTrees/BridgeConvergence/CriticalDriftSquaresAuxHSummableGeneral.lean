/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Skorokhod.JumpEnumeration
import BGW.Skorokhod.JumpMatching
import BGW.StableTrees.LadderJumpEstimateAux

/-!
# Measurable square-summability on arbitrary compact horizons

The local jump-stopping-time cover gives a measurable countable representation of the sum of
squared jumps on any nonnegative compact time horizon.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Topology
open BGW.Skorokhod

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquaresH

private noncomputable def cadlagJump {T : ℝ≥0} (f : D (T : ℝ) ℝ)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ := f t - Function.leftLim f t

private noncomputable def clampTime (T : ℝ≥0) (u : ℝ≥0) : Set.Icc (0 : ℝ) (T : ℝ) :=
  ⟨min (u : ℝ) T, le_min u.2 T.2, min_le_right _ _⟩

private noncomputable def jumpTimeCover (T : ℝ≥0) (n : ℕ) (f : D (T : ℝ) ℝ) :
    Set.Icc (0 : ℝ) (T : ℝ) :=
  clampTime T ((localJumpTimeCover n (extendToDLoc T f)).untopD 0)

private theorem jumpTimeCover_spec (T : ℝ≥0) :
    (∀ n, Measurable (jumpTimeCover T n)) ∧
    ∀ (f : D (T : ℝ) ℝ) (t : Set.Icc (0 : ℝ) (T : ℝ)),
      f t ≠ Function.leftLim f t → ∃ n, jumpTimeCover T n f = t := by
  constructor
  · intro n
    have hc : Continuous (clampTime T) :=
      (continuous_subtype_val.min continuous_const).subtype_mk _
    exact hc.measurable.comp ((localJumpTimeCover_spec.1 n).comp
      (measurable_extendToDLoc T) |>.untopD 0)
  · intro f t hj
    let z : Set.Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.2⟩
    have ht : z < t := by
      by_contra h
      have he : t = z := le_antisymm (le_of_not_gt h) (by exact t.2.1)
      subst t
      exact hj (leftLim_eq_of_isBot (fun b : Set.Icc (0 : ℝ) (T : ℝ) => b.2.1)).symm
    have ht' : (0 : ℝ≥0) < ⟨t, t.2.1⟩ := ht
    have hleft : Function.leftLim (extendToDLoc T f).1 ⟨t, t.2.1⟩ =
        Function.leftLim f t := by
      have hh := BGW.StableTrees.leftLim_restrict_ladder T (extendToDLoc T f) t
      rw [restrict_extendToDLoc] at hh
      exact hh.symm
    have hv : (extendToDLoc T f).1 ⟨t, t.2.1⟩ = f t := by
      have hh := congrArg (fun g : D (T : ℝ) ℝ => g t) (restrict_extendToDLoc T f)
      exact hh
    obtain ⟨n, hn⟩ := localJumpTimeCover_spec.2 (extendToDLoc T f) ⟨t, t.2.1⟩ ht'
      (by rwa [hleft, hv])
    refine ⟨n, ?_⟩
    change clampTime T ((localJumpTimeCover n (extendToDLoc T f)).untopD 0) = t
    rw [show localJumpTimeCover n (extendToDLoc T f) = _ from hn]
    apply Subtype.ext
    exact min_eq_left t.2.2

private noncomputable def coveredSquareENN (T : ℝ≥0) (n : ℕ) (f : D (T : ℝ) ℝ) :
    ℝ≥0∞ :=
  if ∀ m < n, jumpTimeCover T m f ≠ jumpTimeCover T n f then
    ENNReal.ofReal (cadlagJump f (jumpTimeCover T n f) ^ 2)
  else 0

private theorem measurable_coveredSquareENN (T : ℝ≥0) (n : ℕ) :
    Measurable (coveredSquareENN T n) := by
  let loc : D (T : ℝ) ℝ × Set.Icc (0 : ℝ) (T : ℝ) → ℝ≥0 :=
    fun p => ⟨p.2, p.2.2.1⟩
  have hloc : Measurable loc := Measurable.subtype_mk (by fun_prop)
  have hl : Measurable (fun p : D (T : ℝ) ℝ × Set.Icc (0 : ℝ) (T : ℝ) =>
      Function.leftLim (extendToDLoc T p.1).1 (loc p)) :=
    (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun f => f.2).comp
      (((measurable_extendToDLoc T).comp measurable_fst).prodMk hloc)
  have hj : Measurable (fun p : D (T : ℝ) ℝ × Set.Icc (0 : ℝ) (T : ℝ) =>
      cadlagJump p.1 p.2) := by
    apply BGW.Skorokhod.measurable_eval₂.sub
    have heq : (fun p : D (T : ℝ) ℝ × Set.Icc (0 : ℝ) (T : ℝ) =>
        Function.leftLim p.1 p.2) = fun p => Function.leftLim (extendToDLoc T p.1).1 (loc p) := by
      funext p
      have hh := BGW.StableTrees.leftLim_restrict_ladder T (extendToDLoc T p.1) p.2
      rw [restrict_extendToDLoc] at hh
      exact hh
    rw [heq]
    exact hl
  have hjn : Measurable (fun f : D (T : ℝ) ℝ =>
      ENNReal.ofReal (cadlagJump f (jumpTimeCover T n f) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hj.comp (measurable_id.prodMk ((jumpTimeCover_spec T).1 n))).pow_const 2)
  apply Measurable.ite _ hjn measurable_const
  have hmeas : MeasurableSet (⋂ m : Fin n, {f : D (T : ℝ) ℝ |
      jumpTimeCover T m f ≠ jumpTimeCover T n f}) :=
    MeasurableSet.iInter fun m =>
      (measurableSet_eq_fun ((jumpTimeCover_spec T).1 m) ((jumpTimeCover_spec T).1 n)).compl
  convert hmeas using 1
  ext f
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro h m
    exact h m m.isLt
  · intro h m hm
    exact h ⟨m, hm⟩

private theorem tsum_ofReal_cadlagJump_sq_eq_covered (T : ℝ≥0) (f : D (T : ℝ) ℝ) :
    ∑' t : Set.Icc (0 : ℝ) (T : ℝ), ENNReal.ofReal (cadlagJump f t ^ 2) =
      ∑' n : ℕ, coveredSquareENN T n f := by
  classical
  let i : Function.support (coveredSquareENN T · f) → Set.Icc (0 : ℝ) (T : ℝ) :=
    fun n => jumpTimeCover T n.1 f
  have hi : Function.Injective i := by
    intro m n hmn
    change jumpTimeCover T m.1 f = jumpTimeCover T n.1 f at hmn
    apply Subtype.ext
    by_contra hne
    rcases lt_trichotomy m.1 n.1 with h | h | h
    · have hnfirst : ∀ k < n.1, jumpTimeCover T k f ≠ jumpTimeCover T n.1 f := by
        by_contra hn
        exact n.2 (by simp [coveredSquareENN, hn])
      exact hnfirst m.1 h hmn
    · exact hne h
    · have hmfirst : ∀ k < m.1, jumpTimeCover T k f ≠ jumpTimeCover T m.1 f := by
        by_contra hm
        exact m.2 (by simp [coveredSquareENN, hm])
      exact hmfirst n.1 h hmn.symm
  apply tsum_eq_tsum_of_ne_zero_bij i hi
  · intro t ht
    change ENNReal.ofReal (cadlagJump f t ^ 2) ≠ 0 at ht
    have hj : cadlagJump f t ≠ 0 := by
      intro hj
      simp [hj] at ht
    have hj' : f t - Function.leftLim f t ≠ 0 := by simpa [cadlagJump] using hj
    obtain ⟨n, hn⟩ := (jumpTimeCover_spec T).2 f t (sub_ne_zero.mp hj')
    let hex : ∃ n, jumpTimeCover T n f = t := ⟨n, hn⟩
    let N := Nat.find hex
    have hN : jumpTimeCover T N f = t := Nat.find_spec hex
    have hfirst : ∀ m < N, jumpTimeCover T m f ≠ jumpTimeCover T N f := by
      intro m hm hmt
      exact Nat.find_min hex hm (hmt.trans hN)
    have hterm : coveredSquareENN T N f ≠ 0 := by
      unfold coveredSquareENN
      split_ifs
      simpa only [hN] using ht
    exact ⟨⟨N, hterm⟩, hN⟩
  · intro n
    by_cases hfirst : ∀ m < n.1, jumpTimeCover T m f ≠ jumpTimeCover T n.1 f
    · unfold coveredSquareENN
      split_ifs with h
      · simp only [i]
      · exact (h hfirst).elim
    · exact (n.2 (by simp [coveredSquareENN, hfirst])).elim

private theorem summable_cadlagJump_sq_iff (T : ℝ≥0) (f : D (T : ℝ) ℝ) :
    (Summable fun t : Set.Icc (0 : ℝ) (T : ℝ) => cadlagJump f t ^ 2) ↔
      ∑' n : ℕ, coveredSquareENN T n f ≠ ∞ := by
  rw [← tsum_ofReal_cadlagJump_sq_eq_covered]
  have hnonneg (t : Set.Icc (0 : ℝ) (T : ℝ)) : 0 ≤ cadlagJump f t ^ 2 := sq_nonneg _
  have hsum : (∑' t : Set.Icc (0 : ℝ) (T : ℝ), ENNReal.ofReal (cadlagJump f t ^ 2)) =
      ∑' t : Set.Icc (0 : ℝ) (T : ℝ), (Real.toNNReal (cadlagJump f t ^ 2) : ℝ≥0∞) := by
    apply tsum_congr
    intro t
    exact (ENNReal.ofNNReal_toNNReal _).symm
  rw [hsum]
  have hreal : (fun t : Set.Icc (0 : ℝ) (T : ℝ) =>
      (Real.toNNReal (cadlagJump f t ^ 2) : ℝ)) = fun t => cadlagJump f t ^ 2 := by
    funext t
    exact Real.coe_toNNReal _ (hnonneg t)
  have hleft : (Summable fun t : Set.Icc (0 : ℝ) (T : ℝ) => cadlagJump f t ^ 2) ↔
      Summable (fun t : Set.Icc (0 : ℝ) (T : ℝ) =>
        (Real.toNNReal (cadlagJump f t ^ 2) : ℝ)) := by rw [hreal]
  exact hleft.trans ((NNReal.summable_coe (f := fun t : Set.Icc (0 : ℝ) (T : ℝ) =>
    Real.toNNReal (cadlagJump f t ^ 2))).trans
    (ENNReal.tsum_coe_ne_top_iff_summable (f := fun t : Set.Icc (0 : ℝ) (T : ℝ) =>
      Real.toNNReal (cadlagJump f t ^ 2))).symm)

private theorem measurableSet_summable_cadlagJump_sq (T : ℝ≥0) :
    MeasurableSet {f : D (T : ℝ) ℝ |
      Summable fun t : Set.Icc (0 : ℝ) (T : ℝ) => cadlagJump f t ^ 2} := by
  have hm : Measurable (fun f : D (T : ℝ) ℝ => ∑' n : ℕ, coveredSquareENN T n f) :=
    Measurable.tsum (measurable_coveredSquareENN T)
  have hset : MeasurableSet {f : D (T : ℝ) ℝ | ∑' n : ℕ, coveredSquareENN T n f < ∞} :=
    hm measurableSet_Iio
  convert hset using 1
  ext f
  change (Summable fun t : Set.Icc (0 : ℝ) (T : ℝ) => cadlagJump f t ^ 2) ↔
    (∑' n : ℕ, coveredSquareENN T n f) < ∞
  rw [lt_top_iff_ne_top]
  exact summable_cadlagJump_sq_iff T f

end BGW.Probability.BridgeConvergence.CriticalDriftSquaresH
