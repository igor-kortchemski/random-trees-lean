/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMatch
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Full and retained-window exit masses

Outside the distant-exit, early-fatality and returning-exit events, every full or good killed
exit mass of the field equals the corresponding retained-window mass for the common critical
family. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

/-- The good-window event in the shared vocabulary of `exists_windowBadSet _d₀ _hd₀`. -/
private structure WindowGood (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (K : ℕ) (m : CriticalMarkedField)
  : Prop where
  distant : ∀ kj : ℕ × ℕ, kj.1 + K < criticalUpperSpineTime L x m →
    criticalOffSpineSibling (criticalStoppedSpineData L x m) kj →
    absorbedAtLevel L (position x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]))
      (criticalOffSpineFields L x m kj) = 0
  early : ∀ k : ℕ, k + K < criticalUpperSpineTime L x m →
    GoodSiblingPath (sharedShiftCriticalTilt _d₀) L x m.1 (criticalSpineAddress m.2 (k + 1))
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

private theorem not_upperExit_of_absorbed (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L y : ℝ} {F :
  ReproductionField}
    (h : absorbedAtLevel L y F = 0) (v : Address) : ¬criticalUpperExit L y F v := by
  intro hv
  have h0 := ENNReal.tsum_eq_zero.mp h v.length
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 ((mem_generation _ _ _).mpr ⟨hv.1, rfl⟩) hv.2

private theorem offSpineFields_eq (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} {m : CriticalMarkedField}
  {kj :
  ℕ × ℕ}
    (hs : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj) :
    criticalOffSpineFields L x m kj = criticalDescendantField m.1 (sib _d₀ _hd₀ m kj) :=
  ite_eq_left hs

private theorem upperExit_iff_of_noReturn (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L y : ℝ} {F :
  ReproductionField}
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

/-- The full killed exit mass equals the retained-window full mass for the common critical
family. -/
private theorem fullMass_eq_window (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) (hg :
  WindowGood _d₀ _hd₀ L x K m)
    {g : ℝ → ℝ≥0∞} (hgm : Measurable g) :
    ∫⁻ y, g y ∂highBarrierOvershootMeasure L x m.1 =
      g (markedStrictAboveReverseExit L x K m).1 +
        ∑' kj, if criticalReverseWindowDataSibling K (retained _d₀ _hd₀ L x K m).1 kj then
          ∫⁻ y, g y ∂nonkilledHighBarrierOvershootMeasure L ((retained _d₀ _hd₀ L x K m).2.2 kj)
            ((retained _d₀ _hd₀ L x K m).2.1 kj) else 0 := by
  have hτ := hw.window
  rw [lintegral_overshoot_eq_tsum _d₀ _hd₀,
    tsum_upperExit_decomp _d₀ _hd₀ hw.spine (fun u => g (position x m.1 u - L)), reverseExit_fst _d₀
      _hd₀ hw]
  congr 1
  rw [tsum_retained_reindex _d₀ _hd₀ hw]
  refine tsum_congr fun kj => ?_
  by_cases hs : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj
  · by_cases hwin : criticalUpperSpineTime L x m - K ≤ kj.1
    · rw [ite_eq_left hs, ite_eq_left ⟨hs, hwin⟩]
      have he : kj.1 - (criticalUpperSpineTime L x m - K) +
          (criticalUpperSpineTime L x m - K) = kj.1 := by omega
      have hk : kj.1 - (criticalUpperSpineTime L x m - K) < K := by
        have := (offSpineSibling_bounds _d₀ _hd₀ hs).1
        omega
      have hkj : criticalReverseWindowDataSibling K (retained _d₀ _hd₀ L x K m).1
          (kj.1 - (criticalUpperSpineTime L x m - K), kj.2) :=
        (retained_sibling_iff _d₀ _hd₀ hw _).mpr ⟨hk, by rw [he]; exact hs⟩
      rw [retained_start _d₀ _hd₀ hw hkj, retained_field _d₀ _hd₀ hw hkj]
      simp only [he]
      rw [lintegral_nonkilledOvershoot_eq_tsum _d₀ _hd₀ _ _ _ hgm]
      refine tsum_congr fun v => ?_
      rw [position_append _d₀ _hd₀]
      have hnr := hg.noReturn kj hs (by omega)
      rw [offSpineFields_eq _d₀ _hd₀ hs] at hnr
      exact if_congr (upperExit_iff_of_noReturn _d₀ _hd₀ hnr v) rfl rfl
    · rw [ite_eq_left hs, ite_eq_right (fun h => hwin h.2)]
      have hab := hg.distant kj (by omega) hs
      rw [offSpineFields_eq _d₀ _hd₀ hs] at hab
      exact ENNReal.tsum_eq_zero.mpr fun v => ite_eq_right (not_upperExit_of_absorbed _d₀ _hd₀ hab
        v)
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.1)]

/-! ## Goodness along the window -/

private theorem getElem_spineAddress (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (s : ℕ → ℕ) {k n : ℕ} (hk : k < n)
    (h : k < (criticalSpineAddress s n).length) : (criticalSpineAddress s n)[k] = s k := by
  have h1 : (criticalSpineAddress s n)[k] = ((criticalSpineAddress s n).take (k + 1))[k]'(by
      simp; omega) := by
    rw [List.getElem_take]
  rw [h1]
  simp only [take_criticalSpineAddress s (show k + 1 ≤ n by omega), criticalSpineAddress_succ]
  simp

/-- The global spine edge test at depth `n` and level `L + 2 log c / ρ`. -/
private def spineEdgeGood (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x c : ℝ) (m : CriticalMarkedField) (n : ℕ) :
  Prop :=
  windowSiblingWeight _d₀ _hd₀ (m.1 (criticalSpineAddress m.2 n)) (m.2 n) ≤
    Real.exp (sharedShiftCriticalTilt _d₀ * (L + 2 * Real.log c / (sharedShiftCriticalTilt _d₀) -
      criticalMarkedPosition x m n) / 2)

private theorem goodSiblingPath_spine_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x c : ℝ) (m :
  CriticalMarkedField) (n : ℕ) :
    GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log c / (sharedShiftCriticalTilt
      _d₀)) x
      m.1
        (criticalSpineAddress m.2 n) ↔ ∀ k < n, spineEdgeGood _d₀ _hd₀ L x c m k := by
  rw [goodSiblingPath_iff _d₀ _hd₀]
  constructor
  · intro h k hk
    have h' := h k (by simpa using hk)
    rwa [take_criticalSpineAddress m.2 hk.le, getElem_spineAddress _d₀ _hd₀ m.2 hk] at h'
  · intro h k hk
    rw [length_criticalSpineAddress] at hk
    rw [take_criticalSpineAddress m.2 hk.le, getElem_spineAddress _d₀ _hd₀ m.2 hk]
    exact h k hk

private theorem goodSiblingPath_sib_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x c : ℝ) (m :
  CriticalMarkedField) (kj : ℕ × ℕ) :
    GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log c / (sharedShiftCriticalTilt
      _d₀)) x
      m.1
        (sib _d₀ _hd₀ m kj) ↔ (∀ k < kj.1, spineEdgeGood _d₀ _hd₀ L x c m k) ∧
      windowSiblingWeight _d₀ _hd₀ (m.1 (criticalSpineAddress m.2 kj.1)) kj.2 ≤
        Real.exp (sharedShiftCriticalTilt _d₀ * (L + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)
          -
          criticalMarkedPosition x m kj.1) / 2) := by
  rw [sib, goodSiblingPath_append _d₀ _hd₀, goodSiblingPath_spine_iff _d₀ _hd₀,
    goodSiblingPath_iff _d₀ _hd₀]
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
private theorem spineEdgeGood_early (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hg : WindowGood _d₀ _hd₀ L x K m) {c
  : ℝ}
  (hc :
  1 ≤ c) {n : ℕ}
    (hn : n + K < criticalUpperSpineTime L x m) : spineEdgeGood _d₀ _hd₀ L x c m n := by
  have h := (goodSiblingPath_iff _d₀ _hd₀ L x m.1 _).mp (hg.early n hn) n (by simp)
  rw [take_criticalSpineAddress m.2 (Nat.le_succ n),
    getElem_spineAddress _d₀ _hd₀ m.2 (Nat.lt_succ_self n)] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hρ : 0 < sharedShiftCriticalTilt _d₀ := (criticalDaryLaw_isCriticalLaw _d₀
    _hd₀).params.rho_pos
  have hl : 0 ≤ 2 * Real.log c / (sharedShiftCriticalTilt _d₀) :=
    div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hc)) hρ.le
  change sharedShiftCriticalTilt _d₀ * (L - criticalMarkedPosition x m n) / 2 ≤ _
  nlinarith

private theorem retained_goodFrom_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) (c :
  ℝ)
  (r : ℕ) :
    criticalDaryReverseWindowGoodFrom _d₀ _hd₀ c K (markedStrictAboveReverseExit L x K m)
        (retained _d₀ _hd₀ L x K m).1 r ↔
      ∀ n, criticalUpperSpineTime L x m - K ≤ n → n + r + 1 ≤ criticalUpperSpineTime L x m →
        spineEdgeGood _d₀ _hd₀ L x c m n := by
  have hτ := hw.window
  rw [criticalDaryReverseWindowGoodFrom_iff _d₀ _hd₀]
  constructor
  · intro h n hn1 hn2
    have hi : criticalUpperSpineTime L x m - (n + 1) < K := by omega
    have he := h ⟨criticalUpperSpineTime L x m - (n + 1), hi⟩ (by simp; omega)
    have hsel : (retained _d₀ _hd₀ L x K m).1.2.1 ((retained _d₀ _hd₀ L x K m).1.1 -
        (criticalUpperSpineTime L x m - (n + 1) + 1)) = m.2 n := by
      rw [retained_time _d₀ _hd₀, retained_dir _d₀ _hd₀ hw (by omega)]
      exact congrArg m.2 (by omega)
    rw [hsel, retained_goodEdge_iff _d₀ _hd₀ hw c] at he
    have hn : criticalUpperSpineTime L x m - (criticalUpperSpineTime L x m - (n + 1) + 1) =
        n := by omega
    simp only [hn] at he
    exact he
  · intro h j hj
    have hsel : (retained _d₀ _hd₀ L x K m).1.2.1 ((retained _d₀ _hd₀ L x K m).1.1 - (j.val + 1)) =
        m.2 (criticalUpperSpineTime L x m - (j.val + 1)) := by
      rw [retained_time _d₀ _hd₀, retained_dir _d₀ _hd₀ hw (by omega)]
      have := j.isLt
      exact congrArg m.2 (by omega)
    rw [hsel, retained_goodEdge_iff _d₀ _hd₀ hw c]
    exact h _ (by have := j.isLt; omega) (by have := j.isLt; omega)

private theorem retained_rootGood_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) (hg :
  WindowGood _d₀ _hd₀ L x K m)
    {c : ℝ} (hc : 1 ≤ c) :
    criticalDaryReverseWindowRootGood _d₀ _hd₀ c K (markedStrictAboveReverseExit L x K m)
        (retained _d₀ _hd₀ L x K m).1 ↔
      GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log c / (sharedShiftCriticalTilt
        _d₀))
        x m.1
        (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) := by
  have hτ := hw.window
  rw [criticalDaryReverseWindowRootGood_iff _d₀ _hd₀, retained_goodFrom_iff _d₀ _hd₀ hw c,
    goodSiblingPath_spine_iff _d₀ _hd₀]
  constructor
  · intro h n hn
    by_cases hwin : criticalUpperSpineTime L x m - K ≤ n
    · exact h n hwin (by omega)
    · exact spineEdgeGood_early _d₀ _hd₀ hg hc (by omega)
  · intro h n _ hn
    exact h n (by omega)

private theorem retained_siblingGood_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m)
  (hg :
  WindowGood _d₀ _hd₀ L x K m)
    {c : ℝ} (hc : 1 ≤ c) {kj : ℕ × ℕ} (hk : kj.1 < K) :
    criticalDaryReverseWindowSiblingGood _d₀ _hd₀ c K (markedStrictAboveReverseExit L x K m)
        (retained _d₀ _hd₀ L x K m).1 kj ↔
      GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log c / (sharedShiftCriticalTilt
        _d₀))
        x m.1
        (sib _d₀ _hd₀ m (kj.1 + (criticalUpperSpineTime L x m - K), kj.2)) := by
  have hτ := hw.window
  rw [goodSiblingPath_sib_iff _d₀ _hd₀, criticalDaryReverseWindowSiblingGood_iff _d₀ _hd₀,
    retained_time _d₀ _hd₀, retained_goodFrom_iff _d₀ _hd₀ hw c]
  have hidx : K - (kj.1 + 1) < K := by omega
  have hdepth : criticalUpperSpineTime L x m - (K - (kj.1 + 1) + 1) =
      kj.1 + (criticalUpperSpineTime L x m - K) := by omega
  have hedge : (∀ j : Fin K, j.val = K - (kj.1 + 1) →
      criticalDaryReverseWindowGoodEdge _d₀ _hd₀ c K (markedStrictAboveReverseExit L x K m)
        (retained _d₀ _hd₀ L x K m).1 kj.2 j) ↔
      windowSiblingWeight _d₀ _hd₀ (m.1 (criticalSpineAddress m.2
          (kj.1 + (criticalUpperSpineTime L x m - K)))) kj.2 ≤
        Real.exp (sharedShiftCriticalTilt _d₀ * (L + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)
          -
          criticalMarkedPosition x m (kj.1 + (criticalUpperSpineTime L x m - K))) / 2) := by
    constructor
    · intro h
      have he := h ⟨K - (kj.1 + 1), hidx⟩ rfl
      rw [retained_goodEdge_iff _d₀ _hd₀ hw c] at he
      simp only [hdepth] at he
      exact he
    · intro h j hj
      rw [retained_goodEdge_iff _d₀ _hd₀ hw c, hj]
      simp only [hdepth]
      exact h
  rw [hedge, and_comm]
  dsimp only
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h n hn
    by_cases hwin : criticalUpperSpineTime L x m - K ≤ n
    · exact h n hwin (by omega)
    · exact spineEdgeGood_early _d₀ _hd₀ hg hc (by omega)
  · intro h n _ hn
    exact h n (by omega)

/-- The good killed exit mass equals the retained-window good mass for the common critical
family. -/
private theorem goodMass_eq_window (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (hw : WindowRegular L x K m) (hg :
  WindowGood _d₀ _hd₀ L x K m)
    {c : ℝ} (hc : 1 ≤ c) {g : ℝ → ℝ≥0∞} (hgm : Measurable g) :
    ∫⁻ y, g y ∂criticalDaryHighBarrierGoodOvershootMeasure _d₀ _hd₀ c L x m.1 =
      (if criticalDaryReverseWindowRootGood _d₀ _hd₀ c K (markedStrictAboveReverseExit L x K m)
          (retained _d₀ _hd₀ L x K m).1 then g (markedStrictAboveReverseExit L x K m).1 else 0) +
        ∑' kj, if criticalReverseWindowDataSibling K (retained _d₀ _hd₀ L x K m).1 kj then
          (if criticalDaryReverseWindowSiblingGood _d₀ _hd₀ c K (markedStrictAboveReverseExit L x K
            m)
              (retained _d₀ _hd₀ L x K m).1 kj then
            ∫⁻ y, g y ∂nonkilledTiltedHighBarrierGoodOvershootMeasure (sharedShiftCriticalTilt _d₀)
              c L
              ((retained _d₀ _hd₀ L x K m).2.2 kj) ((retained _d₀ _hd₀ L x K m).2.1 kj) else 0)
                else 0
                := by
  have hτ := hw.window
  rw [lintegral_goodOvershoot_eq_tsum _d₀ _hd₀,
    tsum_upperExit_decomp _d₀ _hd₀ hw.spine (fun u => if GoodSiblingPath (sharedShiftCriticalTilt
      _d₀)
      (L + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)) x m.1 u then g (position x m.1 u - L)
        else
        0),
    reverseExit_fst _d₀ _hd₀ hw]
  congr 1
  · exact if_congr (retained_rootGood_iff _d₀ _hd₀ hw hg hc).symm rfl rfl
  rw [tsum_retained_reindex _d₀ _hd₀ hw]
  refine tsum_congr fun kj => ?_
  by_cases hs : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj
  · by_cases hwin : criticalUpperSpineTime L x m - K ≤ kj.1
    · rw [ite_eq_left hs, ite_eq_left ⟨hs, hwin⟩]
      have he : kj.1 - (criticalUpperSpineTime L x m - K) +
          (criticalUpperSpineTime L x m - K) = kj.1 := by omega
      have hk : kj.1 - (criticalUpperSpineTime L x m - K) < K := by
        have := (offSpineSibling_bounds _d₀ _hd₀ hs).1
        omega
      have hkj : criticalReverseWindowDataSibling K (retained _d₀ _hd₀ L x K m).1
          (kj.1 - (criticalUpperSpineTime L x m - K), kj.2) :=
        (retained_sibling_iff _d₀ _hd₀ hw _).mpr ⟨hk, by rw [he]; exact hs⟩
      rw [retained_start _d₀ _hd₀ hw hkj, retained_field _d₀ _hd₀ hw hkj, retained_siblingGood_iff
        _d₀
        _hd₀ hw hg hc hk]
      simp only [he]
      have hnr := hg.noReturn kj hs (by omega)
      rw [offSpineFields_eq _d₀ _hd₀ hs] at hnr
      by_cases hgood : GoodSiblingPath (sharedShiftCriticalTilt _d₀)
          (L + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)) x m.1 (sib _d₀ _hd₀ m kj)
      · rw [ite_eq_left hgood, lintegral_nonkilledGoodOvershoot_eq_tsum _d₀ _hd₀ _ _ _ _ hgm]
        refine tsum_congr fun v => ?_
        by_cases hv : criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m kj))
            (criticalDescendantField m.1 (sib _d₀ _hd₀ m kj)) v
        · have hv' := (upperExit_iff_of_noReturn _d₀ _hd₀ hnr v).mp hv
          rw [ite_eq_left hv]
          by_cases hvg : GoodSiblingPath (sharedShiftCriticalTilt _d₀)
              (L + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)) (position x m.1 (sib _d₀ _hd₀ m
                kj))
              (criticalDescendantField m.1 (sib _d₀ _hd₀ m kj)) v
          · rw [ite_eq_left ((goodSiblingPath_append _d₀ _hd₀ _ _ _ _ _).mpr ⟨hgood, hvg⟩),
              ite_eq_left ⟨hv'.1, hv'.2, hvg⟩, position_append _d₀ _hd₀]
          · rw [ite_eq_right (fun h => hvg ((goodSiblingPath_append _d₀ _hd₀ _ _ _ _ _).mp h).2),
              ite_eq_right (fun h => hvg h.2.2)]
        · rw [ite_eq_right hv, ite_eq_right (fun h => hv
            ((upperExit_iff_of_noReturn _d₀ _hd₀ hnr v).mpr ⟨h.1, h.2.1⟩))]
      · rw [ite_eq_right hgood]
        refine ENNReal.tsum_eq_zero.mpr fun v => ?_
        by_cases hv : criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m kj))
            (criticalDescendantField m.1 (sib _d₀ _hd₀ m kj)) v
        · rw [ite_eq_left hv]
          exact ite_eq_right (fun h => hgood ((goodSiblingPath_append _d₀ _hd₀ _ _ _ _ _).mp h).1)
        · exact ite_eq_right hv
    · rw [ite_eq_left hs, ite_eq_right (fun h => hwin h.2)]
      have hab := hg.distant kj (by omega) hs
      rw [offSpineFields_eq _d₀ _hd₀ hs] at hab
      exact ENNReal.tsum_eq_zero.mpr fun v => ite_eq_right (not_upperExit_of_absorbed _d₀ _hd₀ hab
        v)
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.1)]

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
