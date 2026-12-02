/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExitSum
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Retained window data along the marked spine

On a regular marked spine with a nonempty window, the retained critical d-ary reverse-window data
list the active siblings of the last `K` spine generations with their original descendant fields and
absolute starts, and the window goodness tests are the global sibling tests on that window. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

/-- Window hypotheses on a marked field. -/
private structure WindowRegular (L x : ℝ) (K : ℕ) (m : CriticalMarkedField) : Prop where
  spine : SpineRegular L x m
  fin : firstStrictAbove L (criticalMarkedPath x m) ≠ ⊤
  time : (firstStrictAbove L (criticalMarkedPath x m)).toNat = criticalUpperSpineTime L x m
  window : K < criticalUpperSpineTime L x m

/-- The retained critical d-ary window data of a marked field. -/
private def retained (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (K : ℕ) (m : CriticalMarkedField) :
  CriticalReverseWindowData :=
  criticalReverseWindowRetain L K (markedStrictAboveReverseExit L x K m)
    (criticalReverseWindowData L x m)

variable {L x : ℝ} {K : ℕ} {m : CriticalMarkedField}

private theorem reverseExit_fst (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) :
    (markedStrictAboveReverseExit L x K m).1 =
      criticalMarkedPosition x m (criticalUpperSpineTime L x m) - L := by
  simp only [markedStrictAboveReverseExit_def, pathStrictAboveOvershoot_def,
    hw.fin, hw.time, ite_false, criticalMarkedPath_apply _d₀ _hd₀]

private theorem reverseExit_snd (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) (i : Fin K)
  :
    (markedStrictAboveReverseExit L x K m).2 i - (markedStrictAboveReverseExit L x K m).1 =
      L - criticalMarkedPosition x m (criticalUpperSpineTime L x m - (i.val + 1)) := by
  have hik : i.val + 1 ≤ criticalUpperSpineTime L x m := by
    have := i.isLt
    have := hw.window
    omega
  rw [reverseExit_fst _d₀ _hd₀ hw]
  simp only [markedStrictAboveReverseExit_def, pathReversedStrictAboveIncrements_def, hw.fin,
    hw.time, ite_false, ite_eq_left hik, criticalMarkedPath_apply _d₀ _hd₀]
  ring

private theorem retained_time (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) : (retained _d₀ _hd₀ L x K m).1.1 = K := by
  unfold retained
  simp only [criticalReverseWindowRetain_def, criticalReverseWindowAssemble_def]

private theorem retained_dir (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) {k : ℕ} (hk :
  k <
  K) :
    (retained _d₀ _hd₀ L x K m).1.2.1 k = m.2 (k + (criticalUpperSpineTime L x m - K)) := by
  have hτ := hw.window
  have hlt : criticalUpperSpineTime L x m - (K - (k + 1) + 1) <
      criticalUpperSpineTime L x m := by omega
  have he : criticalUpperSpineTime L x m - (K - (k + 1) + 1) =
      k + (criticalUpperSpineTime L x m - K) := by omega
  unfold retained
  simp only [criticalReverseWindowRetain_def, criticalReverseWindowAssemble_def]
  simp only [hk, dite_eq_left, criticalReverseWindowData_def, criticalEncodeStoppedSpineData_def,
    criticalStoppedSpineData]
  rw [ite_eq_left hlt, he]

private theorem retained_litter (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) {k : ℕ} (hk
  :
  k < K) :
    (retained _d₀ _hd₀ L x K m).1.2.2 k = (restrictActive
      (m.1 (criticalSpineAddress m.2 (k + (criticalUpperSpineTime L x m - K)))), true) := by
  have hτ := hw.window
  have hlt : criticalUpperSpineTime L x m - (K - (k + 1) + 1) <
      criticalUpperSpineTime L x m := by omega
  have he : criticalUpperSpineTime L x m - (K - (k + 1) + 1) =
      k + (criticalUpperSpineTime L x m - K) := by omega
  unfold retained
  simp only [criticalReverseWindowRetain_def, criticalReverseWindowAssemble_def]
  simp only [hk, dite_eq_left, criticalReverseWindowData_def, criticalEncodeStoppedSpineData_def,
    criticalStoppedSpineData]
  rw [ite_eq_left hlt, he, criticalEncodeObservedReproduction_inl]

private theorem retained_sibling_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) (kj :
  ℕ ×
  ℕ) :
    criticalReverseWindowDataSibling K (retained _d₀ _hd₀ L x K m).1 kj ↔
      kj.1 < K ∧ criticalOffSpineSibling (criticalStoppedSpineData L x m)
        (kj.1 + (criticalUpperSpineTime L x m - K), kj.2) := by
  have hτ := hw.window
  rw [criticalReverseWindowDataSibling_iff, criticalReverseWindowOffSpineSibling_iff,
    retained_time _d₀ _hd₀]
  constructor
  · rintro ⟨⟨hk, hj1, hjs, -, hjc⟩, -, -⟩
    have hk' : kj.1 < K := hk
    rw [retained_dir _d₀ _hd₀ hw hk'] at hjs
    rw [retained_litter _d₀ _hd₀ hw hk'] at hjc
    exact ⟨hk', offSpineSibling_of_bounds _d₀ _hd₀ (by omega) hj1 hjs hjc⟩
  · rintro ⟨hk, hs⟩
    obtain ⟨-, hj1, hjs, hjc⟩ := offSpineSibling_bounds _d₀ _hd₀ hs
    refine ⟨⟨hk, hj1, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [retained_dir _d₀ _hd₀ hw hk]
      exact hjs
    · rw [retained_litter _d₀ _hd₀ hw hk]
    · rw [retained_litter _d₀ _hd₀ hw hk]
      exact hjc
    · omega
    · omega

private theorem retained_field (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) {kj : ℕ × ℕ}
    (hkj : criticalReverseWindowDataSibling K (retained _d₀ _hd₀ L x K m).1 kj) :
    (retained _d₀ _hd₀ L x K m).2.1 kj = criticalDescendantField m.1
      (sib _d₀ _hd₀ m (kj.1 + (criticalUpperSpineTime L x m - K), kj.2)) := by
  obtain ⟨-, hs⟩ := (retained_sibling_iff _d₀ _hd₀ hw kj).mp hkj
  have h1 : (retained _d₀ _hd₀ L x K m).2.1 kj = criticalOffSpineFields L x m
      (kj.1 + (criticalUpperSpineTime L x m - K), kj.2) := by
    have hkj' := hkj
    unfold retained at hkj' ⊢
    simp only [criticalReverseWindowRetain_def, criticalReverseWindowAssemble_def] at hkj' ⊢
    simp only [hkj', ite_eq_left]
    simp only [criticalReverseWindowData_def, criticalEncodeStoppedSpineData_def,
      criticalStoppedSpineData]
  rw [h1]
  exact ite_eq_left hs

private theorem position_append_singleton (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (x : ℝ) (ω :
  ReproductionField)
  (v : Address)
    (j : ℕ) : position x ω (v ++ [j]) = position x ω v + (ω v).2 (j - 1) := by
  rw [position_append _d₀ _hd₀, position_cons, position_nil, criticalDescendantField_apply,
    List.append_nil]

private theorem retained_start (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) {kj : ℕ × ℕ}
    (hkj : criticalReverseWindowDataSibling K (retained _d₀ _hd₀ L x K m).1 kj) :
    (retained _d₀ _hd₀ L x K m).2.2 kj = position x m.1
      (sib _d₀ _hd₀ m (kj.1 + (criticalUpperSpineTime L x m - K), kj.2)) := by
  have hτ := hw.window
  obtain ⟨hk, hs⟩ := (retained_sibling_iff _d₀ _hd₀ hw kj).mp hkj
  obtain ⟨-, hj1, -, hjc⟩ := offSpineSibling_bounds _d₀ _hd₀ hs
  have hj1' : 1 ≤ kj.2 := hj1
  have hjc' : kj.2 ≤ (m.1 (criticalSpineAddress m.2
      (kj.1 + (criticalUpperSpineTime L x m - K)))).1 := hjc
  have hi : K - (kj.1 + 1) < K := by omega
  have hlt : criticalUpperSpineTime L x m - (K - (kj.1 + 1) + 1) <
      criticalUpperSpineTime L x m := by omega
  have he : criticalUpperSpineTime L x m - (K - (kj.1 + 1) + 1) =
      kj.1 + (criticalUpperSpineTime L x m - K) := by omega
  have h1 : (retained _d₀ _hd₀ L x K m).2.2 kj =
      L - ((markedStrictAboveReverseExit L x K m).2 ⟨K - (kj.1 + 1), hi⟩ -
        (markedStrictAboveReverseExit L x K m).1) +
      (restrictActive (m.1 (criticalSpineAddress m.2
        (kj.1 + (criticalUpperSpineTime L x m - K))))).2 (kj.2 - 1) := by
    have hkj' := hkj
    unfold retained at hkj' ⊢
    simp only [criticalReverseWindowRetain_def, criticalReverseWindowAssemble_def] at hkj' ⊢
    simp only [hkj', dite_eq_left]
    simp only [criticalReverseWindowData_def, criticalEncodeStoppedSpineData_def,
      criticalStoppedSpineData]
    rw [ite_eq_left hlt, he]
    simp only [criticalEncodeObservedReproduction_inl]
  rw [h1, reverseExit_snd _d₀ _hd₀ hw, sib, position_append_singleton _d₀ _hd₀,
    restrictActive_displacement,
    ite_eq_left (by omega)]
  change L - (L - criticalMarkedPosition x m _) + _ = criticalMarkedPosition x m _ + _
  rw [show criticalUpperSpineTime L x m - (K - (kj.1 + 1) + 1) =
    kj.1 + (criticalUpperSpineTime L x m - K) from he]
  ring

/-- Reindex a retained critical d-ary window sum by the original sibling indices. -/
private theorem tsum_retained_reindex (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) (Φ :
  ℕ ×
  ℕ → ℝ≥0∞) :
    (∑' kj, if criticalReverseWindowDataSibling K (retained _d₀ _hd₀ L x K m).1 kj then Φ kj else
      0) =
      ∑' kj, if criticalOffSpineSibling (criticalStoppedSpineData L x m) kj ∧
          criticalUpperSpineTime L x m - K ≤ kj.1 then
        Φ (kj.1 - (criticalUpperSpineTime L x m - K), kj.2) else 0 := by
  have hτ := hw.window
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun kj => (kj.1.1 - (criticalUpperSpineTime L x m - K), kj.1.2)) ?_ ?_ ?_
  · rintro ⟨⟨k, j⟩, hp⟩ ⟨⟨k', j'⟩, hp'⟩ h
    rw [Function.mem_support] at hp hp'
    have h1 : criticalUpperSpineTime L x m - K ≤ k := by
      by_contra hc
      exact hp (ite_eq_right (fun h => hc h.2))
    have h2 : criticalUpperSpineTime L x m - K ≤ k' := by
      by_contra hc
      exact hp' (ite_eq_right (fun h => hc h.2))
    simp only [Prod.mk.injEq] at h
    have hk : k = k' := by omega
    rw [Subtype.mk.injEq, hk, h.2]
  · intro kj hkj
    rw [Function.mem_support] at hkj
    have hs : criticalReverseWindowDataSibling K (retained _d₀ _hd₀ L x K m).1 kj := by
      by_contra hs
      exact hkj (ite_eq_right hs)
    rw [ite_eq_left hs] at hkj
    obtain ⟨hk, hsib⟩ := (retained_sibling_iff _d₀ _hd₀ hw kj).mp hs
    refine ⟨⟨(kj.1 + (criticalUpperSpineTime L x m - K), kj.2), ?_⟩, ?_⟩
    · rw [Function.mem_support, ite_eq_left ⟨hsib, by omega⟩]
      simpa using hkj
    · simp
  · rintro ⟨⟨k, j⟩, hp⟩
    rw [Function.mem_support] at hp
    have h1 : criticalOffSpineSibling (criticalStoppedSpineData L x m) (k, j) ∧
        criticalUpperSpineTime L x m - K ≤ k := by
      by_contra hc
      exact hp (ite_eq_right hc)
    have hk : k - (criticalUpperSpineTime L x m - K) < K := by
      have := (offSpineSibling_bounds _d₀ _hd₀ h1.1).1
      omega
    have hs : criticalReverseWindowDataSibling K (retained _d₀ _hd₀ L x K m).1
        (k - (criticalUpperSpineTime L x m - K), j) := by
      rw [retained_sibling_iff _d₀ _hd₀ hw]
      refine ⟨hk, ?_⟩
      rw [show k - (criticalUpperSpineTime L x m - K) + (criticalUpperSpineTime L x m - K) = k by
        omega]
      exact h1.1
    dsimp only
    rw [ite_eq_left hs, ite_eq_left h1]

/-! ## Window goodness -/

private theorem windowSiblingWeight_restrictActive (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (r : Reproduction) (j
  :
  ℕ) :
    windowSiblingWeight _d₀ _hd₀ (restrictActive r) j = windowSiblingWeight _d₀ _hd₀ r j := by
  unfold windowSiblingWeight
  apply Finset.sum_congr
  · exact Finset.filter_congr (fun _ _ => Iff.rfl)
  · intro k' _
    rw [congrFun (active_restrictActive r) k']

/-- The global edge threshold at level `L + 2 log c / ρ` is the window threshold. -/
private theorem exp_goodLevel (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (c L a : ℝ) :
    Real.exp (sharedShiftCriticalTilt _d₀ * (L + 2 * Real.log c / (sharedShiftCriticalTilt _d₀) - a)
      /
      2) =
      Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ * (L - a) / 2) := by
  have hρ : sharedShiftCriticalTilt _d₀ ≠ 0 := ((criticalDaryLaw_isCriticalLaw _d₀
    _hd₀).params.rho_pos).ne'
  congr 1
  field_simp
  ring

/-- The window edge test at reverse index `i` is the global edge test at depth `τ - (i + 1)`. -/
private theorem retained_goodEdge_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) (c :
  ℝ)
    (sel : ℕ) (i : Fin K) :
    criticalDaryReverseWindowGoodEdge _d₀ _hd₀ c K (markedStrictAboveReverseExit L x K m)
        (retained _d₀ _hd₀ L x K m).1 sel i ↔
      windowSiblingWeight _d₀ _hd₀ (m.1 (criticalSpineAddress m.2
          (criticalUpperSpineTime L x m - (i.val + 1)))) sel ≤
        Real.exp (sharedShiftCriticalTilt _d₀ * (L + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)
          -
          criticalMarkedPosition x m (criticalUpperSpineTime L x m - (i.val + 1))) / 2) := by
  have hτ := hw.window
  have hi := i.isLt
  have hk : K - (i.val + 1) < K := by omega
  have hidx : K - (i.val + 1) + (criticalUpperSpineTime L x m - K) =
      criticalUpperSpineTime L x m - (i.val + 1) := by omega
  simp only [criticalDaryReverseWindowGoodEdge_iff _d₀ _hd₀]
  rw [retained_time _d₀ _hd₀]
  change windowSiblingWeight _d₀ _hd₀ ((retained _d₀ _hd₀ L x K m).1.2.2 (K - (i.val + 1))).1 sel ≤
      Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ *
        ((markedStrictAboveReverseExit L x K m).2 i -
          (markedStrictAboveReverseExit L x K m).1) / 2) ↔ _
  rw [retained_litter _d₀ _hd₀ hw hk, hidx, windowSiblingWeight_restrictActive _d₀ _hd₀,
    reverseExit_snd _d₀ _hd₀ hw,
    exp_goodLevel _d₀ _hd₀]

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
