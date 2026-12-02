/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxMass
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxSample
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxThreshold
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExtension
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExhaustion
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExit
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Limit of assembled reverse-spine windows -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

private def prefixSiblingIndex (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) (kj : ℕ × ℕ) : ℕ × ℕ :=
  (reverseSpinePrefixIndex _d₀ _hd₀ K kj.1, kj.2)

private theorem prefixSiblingIndex_involutive (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) :
    Function.Involutive (prefixSiblingIndex _d₀ _hd₀ K) := fun kj =>
  Prod.ext (reverseSpinePrefixIndex_involutive _d₀ _hd₀ K kj.1) rfl

private theorem windowSibling_prefix (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (K : ℕ) (kj
  : ℕ
  × ℕ) :
    criticalReverseWindowDataSibling K (reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2).1
        (prefixSiblingIndex _d₀ _hd₀ K kj) ↔
      kj.1 < K ∧ reverseSpineSiblingActive _d₀ _hd₀ q.2.1 kj := by
  by_cases h : kj.1 < K
  · have hj : K - (kj.1 + 1) < K := by omega
    have hrev : K - (K - (kj.1 + 1) + 1) = kj.1 := by omega
    have hpos : 0 < K - (kj.1 + 1) + 1 := by omega
    have hle : K - (kj.1 + 1) + 1 ≤ K := by omega
    have he : prefixSiblingIndex _d₀ _hd₀ K kj = (K - (kj.1 + 1), kj.2) := by
      simp [prefixSiblingIndex, reverseSpinePrefixIndex, h]
    rw [he]
    simp [criticalReverseWindowDataSibling_iff, criticalReverseWindowOffSpineSibling_iff,
      reverseSpineAssemblePrefix, criticalReverseWindowAssemble_def, hj, hrev, hpos, hle,
      reverseSpineSiblingActive, h]
    tauto
  · simp [criticalReverseWindowDataSibling_iff, criticalReverseWindowOffSpineSibling_iff,
      prefixSiblingIndex, reverseSpinePrefixIndex, reverseSpineAssemblePrefix,
      criticalReverseWindowAssemble_def, h]

private theorem windowSiblingData_prefix (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (K : ℕ)
  (kj
  : ℕ × ℕ)
    (hj : kj.1 < K ∧ reverseSpineSiblingActive _d₀ _hd₀ q.2.1 kj) :
    let w := reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2
    w.2.1 (prefixSiblingIndex _d₀ _hd₀ K kj) = q.2.2 kj ∧
    w.2.2 (prefixSiblingIndex _d₀ _hd₀ K kj) =
      reverseSpineSiblingStart _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 kj := by
  have h := (windowSibling_prefix _d₀ _hd₀ q K kj).mpr hj
  have hk : K - (K - (kj.1 + 1) + 1) = kj.1 := by omega
  dsimp only
  unfold reverseSpineAssemblePrefix at h ⊢
  simp only [criticalReverseWindowAssemble_def] at h ⊢
  simp only [h, ite_eq_left, dite_eq_left]
  constructor
  · exact congrArg q.2.2 (prefixSiblingIndex_involutive _d₀ _hd₀ K kj)
  · simp [reverseSpineSiblingStart, reverseSpineTime,
    reverseExitLimitObservation_eq_height,
      prefixSiblingIndex, reverseSpinePrefixIndex, hj.1, hk]

private theorem windowSiblingGood_prefix (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (K : ℕ)
  (kj
  : ℕ × ℕ)
    (hK : kj.1 < K) {c : ℝ} (hc : 0 < c) :
    criticalDaryReverseWindowSiblingGood _d₀ _hd₀ c K (reverseExitLimitObservation K q.1)
      (reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2).1 (prefixSiblingIndex _d₀ _hd₀ K kj) ↔
    reverseSpineThreshold _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 kj.1 kj.2 ≤ c ∧
      ∀ i, kj.1 < i → i < K → markedThreshold _d₀ _hd₀ q i ≤ c := by
  have heq : K - ((prefixSiblingIndex _d₀ _hd₀ K kj).1 + 1) = kj.1 := by
    simp only [prefixSiblingIndex, reverseSpinePrefixIndex, ite_eq_left hK]
    omega
  simp only [criticalDaryReverseWindowSiblingGood_iff _d₀ _hd₀]
  simp only [prefix_time _d₀ _hd₀, heq]
  rw [windowGoodFrom_prefix _d₀ _hd₀ q hc]
  refine and_congr_left' ?_
  constructor
  · intro h
    exact (windowGoodEdge_prefix _d₀ _hd₀ q ⟨kj.1, hK⟩ kj.2 hc).mp (h ⟨kj.1, hK⟩ rfl)
  · intro h i hi
    have he : i = ⟨kj.1, hK⟩ := Fin.ext hi
    subst i
    exact (windowGoodEdge_prefix _d₀ _hd₀ q ⟨kj.1, hK⟩ kj.2 hc).mpr h

private def prefixGood (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (K : ℕ) (c : ℝ) :
  ReverseSpineAtom → Prop
  | none => ∀ k < K, markedThreshold _d₀ _hd₀ q k ≤ c
  | some (kj, u) =>
    reverseSpineThreshold _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 kj.1 kj.2 ≤ c ∧
    (∀ k, kj.1 < k → k < K → markedThreshold _d₀ _hd₀ q k ≤ c) ∧
    (∀ k : Fin u.length,
      windowSiblingWeight _d₀ _hd₀ (q.2.2 kj (u.take k)) (u.get k) *
        Real.exp (sharedShiftCriticalTilt _d₀ *
          (position (reverseSpineSiblingStart _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1
            kj)
            (q.2.2 kj) (u.take k) - 1) / 2) ≤ c)

private def prefixKeeps (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) : ReverseSpineAtom → Prop
  | none => True
  | some (kj, _) => kj.1 < K

private def prefixAtomMass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (κ : Option ℝ)
    (g : ℝ → ℝ≥0∞) (K : ℕ) (u : ReverseSpineAtom) : ℝ≥0∞ :=
  if reverseSpineExit _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u ∧
      prefixKeeps _d₀ _hd₀ K u ∧ ∀ c, κ = some c → prefixGood _d₀ _hd₀ q K c u
  then g (reverseSpineOvershoot _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u)
  else 0

private theorem windowNumeratorMass_eq (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (K : ℕ) (κ
  :
  Option ℝ)
    (hκ : ∀ c, κ = some c → 0 < c) (f : ℝ → ℝ) (hf : Measurable f) :
    criticalDaryReverseWindowNumeratorMass _d₀ _hd₀ κ 1 K f (reverseExitLimitObservation K q.1)
        (reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2) =
      ∑' u, prefixAtomMass _d₀ _hd₀ q κ (fun y => ENNReal.ofReal (f y)) K u := by
  let z := reverseExitLimitObservation K q.1
  let w := reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2
  let F := fun y => ENNReal.ofReal (f y)
  rw [tsum_option_add _d₀ _hd₀, ENNReal.tsum_prod', criticalDaryReverseWindowNumeratorMass_def _d₀
    _hd₀]
  congr 1
  · cases κ with
    | none => simp [prefixAtomMass, prefixKeeps, reverseSpineExit,
      reverseSpineOvershoot,
        reverseSpineTime, reverseExitLimitObservation_eq_height]
    | some c =>
      have hp : criticalDaryReverseWindowRootGood _d₀ _hd₀ c K z w.1 ↔
          ∀ k < K, markedThreshold _d₀ _hd₀ q k ≤ c := by
        rw [criticalDaryReverseWindowRootGood_iff _d₀ _hd₀]
        simpa only [Nat.zero_le, true_implies] using
          windowGoodFrom_prefix _d₀ _hd₀ (K := K) (r := 0) q (hκ c rfl)
      change (if criticalDaryReverseWindowRootGood _d₀ _hd₀ c K z w.1 then ENNReal.ofReal (f z.1)
        else 0) = _
      by_cases hc : ∀ k < K, markedThreshold _d₀ _hd₀ q k ≤ c
      · rw [ite_eq_left (hp.mpr hc)]
        have hkeep : reverseSpineExit _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2
          none ∧
            prefixKeeps _d₀ _hd₀ K none ∧ ∀ d, some c = some d → prefixGood _d₀ _hd₀ q K d none :=
          ⟨trivial, trivial, fun d hd => Option.some.inj hd ▸ hc⟩
        rw [prefixAtomMass, ite_eq_left hkeep]
        simp only [reverseSpineOvershoot, reverseSpineTime_eq _d₀ _hd₀, z,
          reverseExitLimitObservation_eq_height]
      · rw [ite_eq_right (mt hp.mp hc)]
        simp [prefixAtomMass, prefixKeeps, prefixGood, reverseSpineExit, hc]
  · let e : (ℕ × ℕ) ≃ (ℕ × ℕ) := (prefixSiblingIndex_involutive _d₀ _hd₀ K).toPerm _
    have he : ⇑e = prefixSiblingIndex _d₀ _hd₀ K := rfl
    rw [← e.tsum_eq]
    simp_rw [he]
    apply tsum_congr
    intro kj
    change (if criticalReverseWindowDataSibling K w.1 (prefixSiblingIndex _d₀ _hd₀ K kj) then _ else
      _) = _
    rw [windowSibling_prefix _d₀ _hd₀]
    by_cases hj : kj.1 < K ∧ reverseSpineSiblingActive _d₀ _hd₀ q.2.1 kj
    · rw [ite_eq_left hj]
      obtain ⟨hf', hs⟩ := windowSiblingData_prefix _d₀ _hd₀ q K kj hj
      let a := reverseSpineSiblingStart _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 kj
      cases κ with
      | none =>
        dsimp only
        have h := lintegral_nonkilledExitMeasure_address _d₀ _hd₀ none a (q.2.2 kj)
          F hf.ennreal_ofReal
        rw [nonkilledExitMeasure] at h
        rw [hf', hs, h]
        apply tsum_congr
        intro u
        simp [F, a, prefixAtomMass, prefixKeeps, reverseSpineExit,
          reverseSpineOvershoot,
          nonkilledExitWeight, hj.1, hj.2]
        split_ifs with hExit
        · exact ite_eq_left hExit
        · exact ite_eq_right hExit
      | some c =>
        dsimp only
        rw [windowSiblingGood_prefix _d₀ _hd₀ q K kj hj.1 (hκ c rfl)]
        by_cases hg : reverseSpineThreshold _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1
          kj.1
          kj.2 ≤ c ∧
            ∀ i, kj.1 < i → i < K → markedThreshold _d₀ _hd₀ q i ≤ c
        · have h := lintegral_nonkilledExitMeasure_address _d₀ _hd₀ (some c) a (q.2.2 kj)
            F hf.ennreal_ofReal
          rw [nonkilledExitMeasure] at h
          rw [ite_eq_left hg, hf', hs, h]
          apply tsum_congr
          intro u
          simp [F, a, prefixAtomMass, prefixKeeps, reverseSpineExit,
            reverseSpineOvershoot,
            nonkilledExitWeight, goodSiblingPath_iff_thresholds _d₀ _hd₀ (hκ c rfl),
            hj.1, hj.2, prefixGood, hg.1, and_assoc]
          have hTail := hg.2
          split_ifs <;> first | rfl | (exfalso; tauto)
        · rw [ite_eq_right hg]
          symm
          apply ENNReal.tsum_eq_zero.mpr
          intro u
          have hn : ¬prefixGood _d₀ _hd₀ q K c (some (kj, u)) := fun h => hg ⟨h.1, h.2.1⟩
          simp [prefixAtomMass, hn]
    · rw [ite_eq_right hj]
      symm
      apply ENNReal.tsum_eq_zero.mpr
      intro u
      have hn : ¬(reverseSpineExit _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2
          (some (kj, u)) ∧ prefixKeeps _d₀ _hd₀ K (some (kj, u))) := fun h => hj ⟨h.2, h.1.1⟩
      simp only [prefixAtomMass, ← and_assoc, hn, false_and, ite_false]

private theorem windowDenominatorMass_eq (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (K : ℕ) :
    criticalDaryReverseWindowDenominatorMass _d₀ _hd₀ 1 K (reverseExitLimitObservation K q.1)
        (reverseSpineAssemblePrefix _d₀ _hd₀ q.1 K q.2) =
      ∑' u, prefixAtomMass _d₀ _hd₀ q none (fun y => ENNReal.ofReal (spineExp _d₀ _hd₀ y)) K u := by
  have h := windowNumeratorMass_eq _d₀ _hd₀ q K none (by simp) (spineExp _d₀ _hd₀)
    (measurable_spineExp _d₀ _hd₀)
  rw [criticalDaryReverseWindowNumeratorMass_def _d₀ _hd₀] at h
  rw [criticalDaryReverseWindowDenominatorMass_def _d₀ _hd₀]
  exact h

private theorem eventually_prefixGood_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (c : ℝ)
  (u
  : ReverseSpineAtom) :
    ∀ᶠ K in atTop, prefixGood _d₀ _hd₀ q K c u ↔
      reverseSpineGood _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 c u := by
  have eventual (r : ℕ) : ∀ᶠ K in atTop,
      (∀ k, r ≤ k → k < K → markedThreshold _d₀ _hd₀ q k ≤ c) ↔
      ∀ k, r ≤ k → markedThreshold _d₀ _hd₀ q k ≤ c := by
    by_cases h : ∀ k, r ≤ k → markedThreshold _d₀ _hd₀ q k ≤ c
    · exact Eventually.of_forall fun _ => iff_of_true (fun k hk _ => h k hk) h
    · push Not at h
      obtain ⟨k, hk, hbad⟩ := h
      filter_upwards [eventually_gt_atTop k] with K hK
      exact iff_of_false (fun hf => hbad.not_ge (hf k hk hK))
        (fun hf => hbad.not_ge (hf k hk))
  cases u with
  | none =>
    simpa [prefixGood, reverseSpineGood, markedThreshold] using eventual
      0
  | some u =>
    obtain ⟨kj, u⟩ := u
    filter_upwards [eventual (kj.1 + 1)] with K hK
    have hTail : (∀ k, kj.1 < k → k < K → markedThreshold _d₀ _hd₀ q k ≤ c) ↔
        ∀ k > kj.1, markedThreshold _d₀ _hd₀ q k ≤ c := hK
    change _ ∧ (∀ k, kj.1 < k → k < K → markedThreshold _d₀ _hd₀ q k ≤ c) ∧ _ ↔
      _ ∧ (∀ k > kj.1, markedThreshold _d₀ _hd₀ q k ≤ c) ∧ _
    rw [hTail]

private theorem tendsto_prefixAtomMass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (q : ReverseSpineData) (κ :
  Option ℝ)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    (hfin : (∫⁻ y, g y ∂spineMeasure _d₀ _hd₀ none q) ≠ ⊤) :
    Tendsto (fun K => ∑' u, prefixAtomMass _d₀ _hd₀ q κ g K u) atTop
      (𝓝 (∫⁻ y, g y ∂spineMeasure _d₀ _hd₀ κ q)) := by
  let : MeasurableSpace ReverseSpineAtom := ⊤
  let : DiscreteMeasurableSpace ReverseSpineAtom := ⟨fun _ => trivial⟩
  have hm (K : ℕ) : Measurable (prefixAtomMass _d₀ _hd₀ q κ g K) := measurable_of_countable _
  let B := fun u : ReverseSpineAtom =>
    if reverseSpineExit _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u then
      g (reverseSpineOvershoot _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u) else 0
  let F := fun u : ReverseSpineAtom =>
    if reverseSpineExit _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u ∧
        (∀ c, κ = some c → reverseSpineGood _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1
          q.2.2
          c u)
    then g (reverseSpineOvershoot _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u)
      else 0
  have hB : ∀ (K : ℕ) (u : ReverseSpineAtom), prefixAtomMass _d₀ _hd₀ q κ g K u ≤ B u := by
    intro K u
    by_cases hu : reverseSpineExit _d₀ _hd₀ (reverseSpineTime _d₀ _hd₀ q.1) q.1.2 q.2.1 q.2.2 u
    · simp only [B, ite_eq_left hu, prefixAtomMass]
      split_ifs <;> simp
    · simp [B, prefixAtomMass, hu]
  have hEq (u : ReverseSpineAtom) : (fun K => prefixAtomMass _d₀ _hd₀ q κ g K u) =ᶠ[atTop] fun _ =>
    F
    u := by
    have hkeep : ∀ᶠ K in atTop, prefixKeeps _d₀ _hd₀ K u := by
      cases u with
      | none => exact Eventually.of_forall fun _ => trivial
      | some a => exact eventually_gt_atTop a.1.1
    cases κ with
    | none =>
      filter_upwards [hkeep] with K hK
      simp [prefixAtomMass, F, hK]
    | some c =>
      filter_upwards [hkeep, eventually_prefixGood_iff _d₀ _hd₀ q c u] with K hK hc
      simp [prefixAtomMass, F, hK, hc]
  have hBfin : (∫⁻ u, B u ∂Measure.count) ≠ ⊤ := by
    rw [lintegral_count]
    rw [lintegral_spineMeasure_atoms _d₀ _hd₀ q none g hg] at hfin
    simpa [B] using hfin
  have ht := tendsto_lintegral_of_dominated_convergence B hm
    (fun K => Eventually.of_forall (hB K)) hBfin
    (Eventually.of_forall fun u => tendsto_const_nhds.congr' (hEq u).symm)
  simp_rw [lintegral_count] at ht
  simpa only [lintegral_spineMeasure_atoms _d₀ _hd₀ q κ g hg, F] using ht

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
