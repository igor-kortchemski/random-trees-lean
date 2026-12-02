/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitRealizationAuxWindowMatch

/-! # Full and retained-window exit masses

Outside the distant-exit, early-fatality and returning-exit events, every full or good killed
exit mass of the field equals the corresponding retained-window mass. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization

open BGW.LocallyFinite

/-- The good-window event in the shared vocabulary of `exists_windowBadSet`. -/
private structure WindowGood (L x : ℝ) (K : ℕ) (m : CriticalMarkedField) : Prop where
  distant : ∀ kj : ℕ × ℕ, kj.1 + K < criticalUpperSpineTime L x m →
    criticalOffSpineSibling (criticalStoppedSpineData L x m) kj →
    absorbedAtLevel L (position x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]))
      (criticalOffSpineFields L x m kj) = 0
  early : ∀ k : ℕ, k + K < criticalUpperSpineTime L x m →
    GoodSiblingPath criticalBinaryTilt L x m.1 (criticalSpineAddress m.2 (k + 1))
  noReturn : ∀ kj : ℕ × ℕ, criticalOffSpineSibling (criticalStoppedSpineData L x m) kj →
    criticalUpperSpineTime L x m - K < kj.1 + 1 →
    ∀ (n : ℕ), ∀ u ∈ generation (tree (criticalOffSpineFields L x m kj)) n,
      (∀ i < u.length, position (position x m.1
        (criticalSpineAddress m.2 kj.1 ++ [kj.2])) (criticalOffSpineFields L x m kj)
          (u.take i) ≤ L) →
      L < position (position x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]))
        (criticalOffSpineFields L x m kj) u →
      ∀ i < u.length, 0 ≤ position (position x m.1
        (criticalSpineAddress m.2 kj.1 ++ [kj.2])) (criticalOffSpineFields L x m kj)
          (u.take i)

variable {L x : ℝ} {K : ℕ} {m : CriticalMarkedField}

private theorem not_upperExit_of_absorbed {L y : ℝ} {F : ReproductionField}
    (h : absorbedAtLevel L y F = 0) (v : Address) : ¬criticalUpperExit L y F v := by
  intro hv
  have h0 := ENNReal.tsum_eq_zero.mp h v.length
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 ((mem_generation _ _ _).mpr ⟨hv.1, rfl⟩) hv.2

private theorem offSpineFields_eq {L x : ℝ} {m : CriticalMarkedField} {kj : ℕ × ℕ}
    (hs : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj) :
    criticalOffSpineFields L x m kj = criticalDescendantField m.1 (sib m kj) :=
  ite_eq_left hs

private theorem upperExit_iff_of_noReturn {L y : ℝ} {F : ReproductionField}
    (h : ∀ (n : ℕ), ∀ u ∈ generation (tree F) n,
      (∀ i < u.length, position y F (u.take i) ≤ L) → L < position y F u →
      ∀ i < u.length, 0 ≤ position y F (u.take i)) (v : Address) :
    criticalUpperExit L y F v ↔
      Present (tree F) v ∧ ((∀ k < v.length, position y F (v.take k) ≤ L) ∧
        L < position y F v) := by
  constructor
  · rintro ⟨hp, hb, hu⟩
    exact ⟨hp, fun k hk => (hb k hk).2, hu⟩
  · rintro ⟨hp, hb, hu⟩
    exact ⟨hp, fun k hk => ⟨h v.length v ((mem_generation _ _ _).mpr ⟨hp, rfl⟩) hb hu k hk,
      hb k hk⟩, hu⟩

/-- The full killed exit mass equals the retained-window full mass. -/
private theorem fullMass_eq_window (hw : WindowRegular L x K m) (hg : WindowGood L x K m)
    {g : ℝ → ℝ≥0∞} (hgm : Measurable g) :
    ∫⁻ y, g y ∂highBarrierOvershootMeasure L x m.1 =
      g (markedStrictAboveReverseExit L x K m).1 +
        ∑' kj, if criticalReverseWindowDataSibling K (retained L x K m).1 kj then
          ∫⁻ y, g y ∂nonkilledHighBarrierOvershootMeasure L ((retained L x K m).2.2 kj)
            ((retained L x K m).2.1 kj) else 0 := by
  have hτ := hw.window
  rw [lintegral_overshoot_eq_tsum,
    tsum_upperExit_decomp hw.spine (fun u => g (position x m.1 u - L)), reverseExit_fst hw]
  congr 1
  rw [tsum_retained_reindex hw]
  refine tsum_congr fun kj => ?_
  by_cases hs : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj
  · by_cases hwin : criticalUpperSpineTime L x m - K ≤ kj.1
    · rw [ite_eq_left hs, ite_eq_left ⟨hs, hwin⟩]
      have he : kj.1 - (criticalUpperSpineTime L x m - K) +
          (criticalUpperSpineTime L x m - K) = kj.1 := by omega
      have hk : kj.1 - (criticalUpperSpineTime L x m - K) < K := by
        have := (offSpineSibling_bounds hs).1
        omega
      have hkj : criticalReverseWindowDataSibling K (retained L x K m).1
          (kj.1 - (criticalUpperSpineTime L x m - K), kj.2) :=
        (retained_sibling_iff hw _).mpr ⟨hk, by rw [he]; exact hs⟩
      rw [retained_start hw hkj, retained_field hw hkj]
      simp only [he]
      rw [lintegral_nonkilledOvershoot_eq_tsum _ _ _ hgm]
      refine tsum_congr fun v => ?_
      rw [position_append]
      have hnr := hg.noReturn kj hs (by omega)
      rw [offSpineFields_eq hs] at hnr
      exact if_congr (upperExit_iff_of_noReturn hnr v) rfl rfl
    · rw [ite_eq_left hs, ite_eq_right (fun h => hwin h.2)]
      have hab := hg.distant kj (by omega) hs
      rw [offSpineFields_eq hs] at hab
      exact ENNReal.tsum_eq_zero.mpr fun v => ite_eq_right (not_upperExit_of_absorbed hab v)
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.1)]

/-! ## Goodness along the window -/

private theorem getElem_spineAddress (s : ℕ → ℕ) {k n : ℕ} (hk : k < n)
    (h : k < (criticalSpineAddress s n).length) : (criticalSpineAddress s n)[k] = s k := by
  have h1 : (criticalSpineAddress s n)[k] = ((criticalSpineAddress s n).take (k + 1))[k]'(by
      simp; omega) := by
    rw [List.getElem_take]
  rw [h1]
  simp only [take_criticalSpineAddress s (show k + 1 ≤ n by omega), criticalSpineAddress_succ]
  simp

/-- The global spine edge test at depth `n` and level `L + 2 log c / ρ`. -/
private def spineEdgeGood (L x c : ℝ) (m : CriticalMarkedField) (n : ℕ) : Prop :=
  windowSiblingWeight (m.1 (criticalSpineAddress m.2 n)) (m.2 n) ≤
    Real.exp (criticalBinaryTilt * (L + 2 * Real.log c / criticalBinaryTilt -
      criticalMarkedPosition x m n) / 2)

private theorem goodSiblingPath_spine_iff (L x c : ℝ) (m : CriticalMarkedField) (n : ℕ) :
    GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log c / criticalBinaryTilt) x m.1
        (criticalSpineAddress m.2 n) ↔ ∀ k < n, spineEdgeGood L x c m k := by
  rw [goodSiblingPath_iff]
  constructor
  · intro h k hk
    have h' := h k (by simpa using hk)
    rwa [take_criticalSpineAddress m.2 hk.le, getElem_spineAddress m.2 hk] at h'
  · intro h k hk
    rw [length_criticalSpineAddress] at hk
    rw [take_criticalSpineAddress m.2 hk.le, getElem_spineAddress m.2 hk]
    exact h k hk

private theorem goodSiblingPath_sib_iff (L x c : ℝ) (m : CriticalMarkedField) (kj : ℕ × ℕ) :
    GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log c / criticalBinaryTilt) x m.1
        (sib m kj) ↔ (∀ k < kj.1, spineEdgeGood L x c m k) ∧
      windowSiblingWeight (m.1 (criticalSpineAddress m.2 kj.1)) kj.2 ≤
        Real.exp (criticalBinaryTilt * (L + 2 * Real.log c / criticalBinaryTilt -
          criticalMarkedPosition x m kj.1) / 2) := by
  rw [sib, goodSiblingPath_append, goodSiblingPath_spine_iff, goodSiblingPath_iff]
  apply and_congr Iff.rfl
  constructor
  · intro h
    have h' := h 0 (by simp)
    simpa [criticalDescendantField_apply, criticalMarkedPosition] using h'
  · intro h k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simpa [criticalDescendantField_apply, criticalMarkedPosition] using h

/-- Before the window, the spine edges pass the good test at every level `c ≥ 1`. -/
private theorem spineEdgeGood_early (hg : WindowGood L x K m) {c : ℝ} (hc : 1 ≤ c) {n : ℕ}
    (hn : n + K < criticalUpperSpineTime L x m) : spineEdgeGood L x c m n := by
  have h := (goodSiblingPath_iff L x m.1 _).mp (hg.early n hn) n (by simp)
  rw [take_criticalSpineAddress m.2 (Nat.le_succ n),
    getElem_spineAddress m.2 (Nat.lt_succ_self n)] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hl : 0 ≤ 2 * Real.log c / criticalBinaryTilt :=
    div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hc)) hρ.le
  change criticalBinaryTilt * (L - criticalMarkedPosition x m n) / 2 ≤ _
  nlinarith

private theorem retained_goodFrom_iff (hw : WindowRegular L x K m) (c : ℝ) (r : ℕ) :
    criticalReverseWindowGoodFrom c K (markedStrictAboveReverseExit L x K m)
        (retained L x K m).1 r ↔
      ∀ n, criticalUpperSpineTime L x m - K ≤ n → n + r + 1 ≤ criticalUpperSpineTime L x m →
        spineEdgeGood L x c m n := by
  have hτ := hw.window
  rw [criticalReverseWindowGoodFrom_iff]
  constructor
  · intro h n hn1 hn2
    have hi : criticalUpperSpineTime L x m - (n + 1) < K := by omega
    have he := h ⟨criticalUpperSpineTime L x m - (n + 1), hi⟩ (by simp; omega)
    have hsel : (retained L x K m).1.2.1 ((retained L x K m).1.1 -
        (criticalUpperSpineTime L x m - (n + 1) + 1)) = m.2 n := by
      rw [retained_time, retained_dir hw (by omega)]
      exact congrArg m.2 (by omega)
    rw [hsel, retained_goodEdge_iff hw c] at he
    have hn : criticalUpperSpineTime L x m - (criticalUpperSpineTime L x m - (n + 1) + 1) =
        n := by omega
    simp only [hn] at he
    exact he
  · intro h j hj
    have hsel : (retained L x K m).1.2.1 ((retained L x K m).1.1 - (j.val + 1)) =
        m.2 (criticalUpperSpineTime L x m - (j.val + 1)) := by
      rw [retained_time, retained_dir hw (by omega)]
      have := j.isLt
      exact congrArg m.2 (by omega)
    rw [hsel, retained_goodEdge_iff hw c]
    exact h _ (by have := j.isLt; omega) (by have := j.isLt; omega)

private theorem retained_rootGood_iff (hw : WindowRegular L x K m) (hg : WindowGood L x K m)
    {c : ℝ} (hc : 1 ≤ c) :
    criticalReverseWindowRootGood c K (markedStrictAboveReverseExit L x K m)
        (retained L x K m).1 ↔
      GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log c / criticalBinaryTilt) x m.1
        (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) := by
  have hτ := hw.window
  rw [criticalReverseWindowRootGood_iff, retained_goodFrom_iff hw c,
    goodSiblingPath_spine_iff]
  constructor
  · intro h n hn
    by_cases hwin : criticalUpperSpineTime L x m - K ≤ n
    · exact h n hwin (by omega)
    · exact spineEdgeGood_early hg hc (by omega)
  · intro h n _ hn
    exact h n (by omega)

private theorem retained_siblingGood_iff (hw : WindowRegular L x K m) (hg : WindowGood L x K m)
    {c : ℝ} (hc : 1 ≤ c) {kj : ℕ × ℕ} (hk : kj.1 < K) :
    criticalReverseWindowSiblingGood c K (markedStrictAboveReverseExit L x K m)
        (retained L x K m).1 kj ↔
      GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log c / criticalBinaryTilt) x m.1
        (sib m (kj.1 + (criticalUpperSpineTime L x m - K), kj.2)) := by
  have hτ := hw.window
  rw [goodSiblingPath_sib_iff, criticalReverseWindowSiblingGood_iff,
    retained_time, retained_goodFrom_iff hw c]
  have hidx : K - (kj.1 + 1) < K := by omega
  have hdepth : criticalUpperSpineTime L x m - (K - (kj.1 + 1) + 1) =
      kj.1 + (criticalUpperSpineTime L x m - K) := by omega
  have hedge : (∀ j : Fin K, j.val = K - (kj.1 + 1) →
      criticalReverseWindowGoodEdge c K (markedStrictAboveReverseExit L x K m)
        (retained L x K m).1 kj.2 j) ↔
      windowSiblingWeight (m.1 (criticalSpineAddress m.2
          (kj.1 + (criticalUpperSpineTime L x m - K)))) kj.2 ≤
        Real.exp (criticalBinaryTilt * (L + 2 * Real.log c / criticalBinaryTilt -
          criticalMarkedPosition x m (kj.1 + (criticalUpperSpineTime L x m - K))) / 2) := by
    constructor
    · intro h
      have he := h ⟨K - (kj.1 + 1), hidx⟩ rfl
      rw [retained_goodEdge_iff hw c] at he
      simp only [hdepth] at he
      exact he
    · intro h j hj
      rw [retained_goodEdge_iff hw c, hj]
      simp only [hdepth]
      exact h
  rw [hedge, and_comm]
  dsimp only
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h n hn
    by_cases hwin : criticalUpperSpineTime L x m - K ≤ n
    · exact h n hwin (by omega)
    · exact spineEdgeGood_early hg hc (by omega)
  · intro h n _ hn
    exact h n (by omega)

/-- The good killed exit mass equals the retained-window good mass. -/
private theorem goodMass_eq_window (hw : WindowRegular L x K m) (hg : WindowGood L x K m)
    {c : ℝ} (hc : 1 ≤ c) {g : ℝ → ℝ≥0∞} (hgm : Measurable g) :
    ∫⁻ y, g y ∂highBarrierGoodOvershootMeasure c L x m.1 =
      (if criticalReverseWindowRootGood c K (markedStrictAboveReverseExit L x K m)
          (retained L x K m).1 then g (markedStrictAboveReverseExit L x K m).1 else 0) +
        ∑' kj, if criticalReverseWindowDataSibling K (retained L x K m).1 kj then
          (if criticalReverseWindowSiblingGood c K (markedStrictAboveReverseExit L x K m)
              (retained L x K m).1 kj then
            ∫⁻ y, g y ∂nonkilledHighBarrierGoodOvershootMeasure c L
              ((retained L x K m).2.2 kj) ((retained L x K m).2.1 kj) else 0) else 0 := by
  have hτ := hw.window
  rw [lintegral_goodOvershoot_eq_tsum,
    tsum_upperExit_decomp hw.spine (fun u => if GoodSiblingPath criticalBinaryTilt
      (L + 2 * Real.log c / criticalBinaryTilt) x m.1 u then g (position x m.1 u - L) else 0),
    reverseExit_fst hw]
  congr 1
  · exact if_congr (retained_rootGood_iff hw hg hc).symm rfl rfl
  rw [tsum_retained_reindex hw]
  refine tsum_congr fun kj => ?_
  by_cases hs : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj
  · by_cases hwin : criticalUpperSpineTime L x m - K ≤ kj.1
    · rw [ite_eq_left hs, ite_eq_left ⟨hs, hwin⟩]
      have he : kj.1 - (criticalUpperSpineTime L x m - K) +
          (criticalUpperSpineTime L x m - K) = kj.1 := by omega
      have hk : kj.1 - (criticalUpperSpineTime L x m - K) < K := by
        have := (offSpineSibling_bounds hs).1
        omega
      have hkj : criticalReverseWindowDataSibling K (retained L x K m).1
          (kj.1 - (criticalUpperSpineTime L x m - K), kj.2) :=
        (retained_sibling_iff hw _).mpr ⟨hk, by rw [he]; exact hs⟩
      rw [retained_start hw hkj, retained_field hw hkj, retained_siblingGood_iff hw hg hc hk]
      simp only [he]
      have hnr := hg.noReturn kj hs (by omega)
      rw [offSpineFields_eq hs] at hnr
      by_cases hgood : GoodSiblingPath criticalBinaryTilt
          (L + 2 * Real.log c / criticalBinaryTilt) x m.1 (sib m kj)
      · rw [ite_eq_left hgood, lintegral_nonkilledGoodOvershoot_eq_tsum _ _ _ _ hgm]
        refine tsum_congr fun v => ?_
        by_cases hv : criticalUpperExit L (position x m.1 (sib m kj))
            (criticalDescendantField m.1 (sib m kj)) v
        · have hv' := (upperExit_iff_of_noReturn hnr v).mp hv
          rw [ite_eq_left hv]
          by_cases hvg : GoodSiblingPath criticalBinaryTilt
              (L + 2 * Real.log c / criticalBinaryTilt) (position x m.1 (sib m kj))
              (criticalDescendantField m.1 (sib m kj)) v
          · rw [ite_eq_left ((goodSiblingPath_append _ _ _ _ _).mpr ⟨hgood, hvg⟩),
              ite_eq_left ⟨hv'.1, hv'.2, hvg⟩, position_append]
          · rw [ite_eq_right (fun h => hvg ((goodSiblingPath_append _ _ _ _ _).mp h).2),
              ite_eq_right (fun h => hvg h.2.2)]
        · rw [ite_eq_right hv, ite_eq_right (fun h => hv
            ((upperExit_iff_of_noReturn hnr v).mpr ⟨h.1, h.2.1⟩))]
      · rw [ite_eq_right hgood]
        refine ENNReal.tsum_eq_zero.mpr fun v => ?_
        by_cases hv : criticalUpperExit L (position x m.1 (sib m kj))
            (criticalDescendantField m.1 (sib m kj)) v
        · rw [ite_eq_left hv]
          exact ite_eq_right (fun h => hgood ((goodSiblingPath_append _ _ _ _ _).mp h).1)
        · exact ite_eq_right hv
    · rw [ite_eq_left hs, ite_eq_right (fun h => hwin h.2)]
      have hab := hg.distant kj (by omega) hs
      rw [offSpineFields_eq hs] at hab
      exact ENNReal.tsum_eq_zero.mpr fun v => ite_eq_right (not_upperExit_of_absorbed hab v)
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.1)]

end BGW.BranchingRandomWalk.CriticalBinaryInverseSpineRealization
