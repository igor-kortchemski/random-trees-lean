/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxContinuity
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExit
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxVertexFiniteness
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxContinuity
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExitFiniteness
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-!
# Local stability of retained critical d-ary window goodness

Away from equality with the exponential threshold, every retained critical d-ary goodness edge
has a locally constant truth value. Finite intersections give the same conclusion for full and
sibling paths.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

private theorem eventually_goodEdge_iff_of_ne (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (c : ℝ) (K : ℕ)
    (z : Fin K → ℝ) (d : CriticalReverseWindowStoppedData) (selected : ℕ)
    (i : Fin K) (t : ℝ)
    (hne : (∑ j ∈ Finset.univ.filter
        (fun j : Fin (d.2.2 (d.1 - (i.val + 1))).1.1 =>
          (j : ℕ) + 1 ≠ selected),
        (1 + Real.exp (sharedShiftCriticalTilt _d₀ *
          active (d.2.2 (d.1 - (i.val + 1))).1 j))) ≠
      Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ * (z i - t) / 2)) :
    ∀ᶠ s in 𝓝 t, criticalDaryReverseWindowGoodEdge _d₀ _hd₀ c K (s, z) d selected i ↔
      criticalDaryReverseWindowGoodEdge _d₀ _hd₀ c K (t, z) d selected i := by
  let A := ∑ j ∈ Finset.univ.filter
      (fun j : Fin (d.2.2 (d.1 - (i.val + 1))).1.1 => (j : ℕ) + 1 ≠ selected),
      (1 + Real.exp (sharedShiftCriticalTilt _d₀ * active (d.2.2 (d.1 - (i.val + 1))).1 j))
  let B : ℝ → ℝ := fun s => Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ * (z i - s) / 2)
  have hB : ContinuousAt B t := by
    dsimp [B]
    fun_prop
  have hne' : A ≠ B t := hne
  simp only [criticalDaryReverseWindowGoodEdge_iff _d₀ _hd₀]
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · filter_upwards [continuousAt_const.eventually_lt hB hlt] with s hs
    change A ≤ B s ↔ A ≤ B t
    exact iff_of_true hs.le hlt.le
  · filter_upwards [hB.eventually_lt continuousAt_const hgt] with s hs
    change A ≤ B s ↔ A ≤ B t
    exact iff_of_false (not_le_of_gt hs) (not_le_of_gt hgt)

private theorem eventually_goodFrom_iff_of_ne (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (c : ℝ) (K : ℕ)
    (z : Fin K → ℝ) (d : CriticalReverseWindowStoppedData) (r : ℕ) (t : ℝ)
    (hne : ∀ j : Fin K, (∑ u ∈ Finset.univ.filter
        (fun u : Fin (d.2.2 (d.1 - (j.val + 1))).1.1 =>
          (u : ℕ) + 1 ≠ d.2.1 (d.1 - (j.val + 1))),
        (1 + Real.exp (sharedShiftCriticalTilt _d₀ *
          active (d.2.2 (d.1 - (j.val + 1))).1 u))) ≠
      Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ * (z j - t) / 2)) :
    ∀ᶠ s in 𝓝 t, criticalDaryReverseWindowGoodFrom _d₀ _hd₀ c K (s, z) d r ↔
      criticalDaryReverseWindowGoodFrom _d₀ _hd₀ c K (t, z) d r := by
  have h : ∀ᶠ s in 𝓝 t, ∀ j : Fin K,
      criticalDaryReverseWindowGoodEdge _d₀ _hd₀ c K (s, z) d
          (d.2.1 (d.1 - (j.val + 1))) j ↔
        criticalDaryReverseWindowGoodEdge _d₀ _hd₀ c K (t, z) d
          (d.2.1 (d.1 - (j.val + 1))) j := by
    rw [Filter.eventually_all]
    intro j
    exact eventually_goodEdge_iff_of_ne _d₀ _hd₀ c K z d _ j t (hne j)
  filter_upwards [h] with s hs
  simp only [criticalDaryReverseWindowGoodFrom_iff _d₀ _hd₀]
  constructor
  · intro h j hj
    exact (hs j).mp (h j hj)
  · intro h j hj
    exact (hs j).mpr (h j hj)

private theorem eventually_rootGood_iff_of_ne (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (c : ℝ) (K : ℕ)
    (z : Fin K → ℝ) (d : CriticalReverseWindowStoppedData) (t : ℝ)
    (hne : ∀ j : Fin K, (∑ u ∈ Finset.univ.filter
        (fun u : Fin (d.2.2 (d.1 - (j.val + 1))).1.1 =>
          (u : ℕ) + 1 ≠ d.2.1 (d.1 - (j.val + 1))),
        (1 + Real.exp (sharedShiftCriticalTilt _d₀ *
          active (d.2.2 (d.1 - (j.val + 1))).1 u))) ≠
      Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ * (z j - t) / 2)) :
    ∀ᶠ s in 𝓝 t, criticalDaryReverseWindowRootGood _d₀ _hd₀ c K (s, z) d ↔
      criticalDaryReverseWindowRootGood _d₀ _hd₀ c K (t, z) d := by
  simpa only [criticalDaryReverseWindowRootGood_iff _d₀ _hd₀] using eventually_goodFrom_iff_of_ne
    _d₀
    _hd₀ c K z d 0 t hne

private theorem eventually_siblingGood_iff_of_ne (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (c : ℝ) (K : ℕ)
    (z : Fin K → ℝ) (d : CriticalReverseWindowStoppedData) (kj : ℕ × ℕ) (t : ℝ)
    (hedge : ∀ j : Fin K, j.val = d.1 - (kj.1 + 1) →
      (∑ u ∈ Finset.univ.filter
        (fun u : Fin (d.2.2 (d.1 - (j.val + 1))).1.1 => (u : ℕ) + 1 ≠ kj.2),
        (1 + Real.exp (sharedShiftCriticalTilt _d₀ *
          active (d.2.2 (d.1 - (j.val + 1))).1 u))) ≠
        Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ * (z j - t) / 2))
    (hpath : ∀ j : Fin K, (∑ u ∈ Finset.univ.filter
        (fun u : Fin (d.2.2 (d.1 - (j.val + 1))).1.1 =>
          (u : ℕ) + 1 ≠ d.2.1 (d.1 - (j.val + 1))),
        (1 + Real.exp (sharedShiftCriticalTilt _d₀ *
          active (d.2.2 (d.1 - (j.val + 1))).1 u))) ≠
      Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ * (z j - t) / 2)) :
    ∀ᶠ s in 𝓝 t, criticalDaryReverseWindowSiblingGood _d₀ _hd₀ c K (s, z) d kj ↔
      criticalDaryReverseWindowSiblingGood _d₀ _hd₀ c K (t, z) d kj := by
  have hfrom := eventually_goodFrom_iff_of_ne _d₀ _hd₀ c K z d (d.1 - (kj.1 + 1) + 1) t hpath
  have he : ∀ᶠ s in 𝓝 t, ∀ j : Fin K, j.val = d.1 - (kj.1 + 1) →
      (criticalDaryReverseWindowGoodEdge _d₀ _hd₀ c K (s, z) d kj.2 j ↔
        criticalDaryReverseWindowGoodEdge _d₀ _hd₀ c K (t, z) d kj.2 j) := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j.val = d.1 - (kj.1 + 1)
    · filter_upwards [eventually_goodEdge_iff_of_ne _d₀ _hd₀ c K z d kj.2 j t
        (hedge j hj)] with s hs
      exact fun _ => hs
    · exact Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [hfrom, he] with s hs hes
  simp only [criticalDaryReverseWindowSiblingGood_iff _d₀ _hd₀]
  apply and_congr
  · constructor
    · intro h j hj
      exact (hes j hj).mp (h j hj)
    · intro h j hj
      exact (hes j hj).mpr (h j hj)
  · exact hs

open BGW.LocallyFinite
open scoped Classical

private abbrev WindowMarks (K : ℕ) :=
  (Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)

private def windowAt (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (z : Fin K → ℝ) (p : WindowMarks K) (s : ℝ)
  :
    CriticalReverseWindowData :=
  criticalReverseWindowAssemble 1 K (s, z) p.1 p.2

private theorem measurable_windowAt (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (z : Fin K → ℝ) (s : ℝ) :
    Measurable (fun p => windowAt _d₀ _hd₀ z p s) :=
  measurable_criticalReverseWindowAssemble _d₀ _hd₀ 1 K (s, z)

private theorem windowAt_data (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (z : Fin K → ℝ) (p : WindowMarks K)
  (s : ℝ) :
    (windowAt _d₀ _hd₀ z p s).1 = (windowAt _d₀ _hd₀ z p 0).1 := by
  simp only [windowAt, criticalReverseWindowAssemble_def]

private theorem windowAt_time (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (z : Fin K → ℝ) (p : WindowMarks K)
  (s : ℝ) :
    (windowAt _d₀ _hd₀ z p s).1.1 = K := by
  simp only [windowAt, criticalReverseWindowAssemble_def]

private theorem windowAt_sibling (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (z : Fin K → ℝ) (p :
  WindowMarks K)
    (s : ℝ) (kj : ℕ × ℕ)
    (hj : criticalReverseWindowDataSibling K (windowAt _d₀ _hd₀ z p 0).1 kj) :
    (windowAt _d₀ _hd₀ z p s).2.1 kj = p.2 kj ∧
      (windowAt _d₀ _hd₀ z p s).2.2 kj = (windowAt _d₀ _hd₀ z p 0).2.2 kj + s := by
  unfold windowAt at hj ⊢
  simp only [criticalReverseWindowAssemble_def] at hj ⊢
  simp only [hj, ite_eq_left, dite_eq_left]
  exact ⟨trivial, by ring⟩

private def locallyFiniteMass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (A : ℝ → ℝ≥0∞) (t : ℝ) : Prop :=
  ∃ G : ℝ → ℝ, Continuous G ∧ (∀ s, 0 ≤ G s) ∧
    A =ᶠ[𝓝 t] fun s => ENNReal.ofReal (G s)

private theorem locallyFiniteMass.congr (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {A B : ℝ → ℝ≥0∞} {t : ℝ}
    (h : locallyFiniteMass _d₀ _hd₀ A t) (he : A =ᶠ[𝓝 t] B) : locallyFiniteMass _d₀ _hd₀ B t := by
  obtain ⟨G, hc, hp, heq⟩ := h
  exact ⟨G, hc, hp, he.symm.trans heq⟩

private theorem locallyFiniteMass.ofReal (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {G : ℝ → ℝ} {t : ℝ}
    (hc : Continuous G) (hp : ∀ s, 0 ≤ G s) :
    locallyFiniteMass _d₀ _hd₀ (fun s => ENNReal.ofReal (G s)) t :=
  ⟨G, hc, hp, EventuallyEq.rfl⟩

private theorem locallyFiniteMass.add (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {A B : ℝ → ℝ≥0∞} {t : ℝ}
    (ha : locallyFiniteMass _d₀ _hd₀ A t) (hb : locallyFiniteMass _d₀ _hd₀ B t) :
    locallyFiniteMass _d₀ _hd₀ (fun s => A s + B s) t := by
  obtain ⟨F, hF, hFpos, hFeq⟩ := ha
  obtain ⟨G, hG, hGpos, hGeq⟩ := hb
  refine ⟨fun s => F s + G s, hF.add hG, fun s => add_nonneg (hFpos s) (hGpos s), ?_⟩
  filter_upwards [hFeq, hGeq] with s hsF hsG
  rw [hsF, hsG, ENNReal.ofReal_add (hFpos s) (hGpos s)]

private theorem locallyFiniteMass.indicator (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {P : ℝ → Prop} {t : ℝ}
    (hP : ∀ᶠ s in 𝓝 t, P s ↔ P t) {A : ℝ → ℝ≥0∞}
    (hA : locallyFiniteMass _d₀ _hd₀ A t) :
    locallyFiniteMass _d₀ _hd₀ (fun s => if P s then A s else 0) t := by
  by_cases ht : P t
  · apply hA.congr
    filter_upwards [hP] with s hs
    simp only [ite_eq_left (hs.mpr ht)]
  · have h : locallyFiniteMass _d₀ _hd₀ (fun _ => 0) t := by
      simpa only [ENNReal.ofReal_zero] using
        (locallyFiniteMass.ofReal _d₀ _hd₀ (t := t) continuous_const (fun _ => le_rfl) :
          locallyFiniteMass _d₀ _hd₀ (fun _ => ENNReal.ofReal 0) t)
    apply h.congr
    filter_upwards [hP] with s hs
    simp [show ¬P s from fun h => ht (hs.mp h)]

private theorem locallyFiniteMass.sum (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {ι : Type*} (S : Finset ι) {t : ℝ}
    (A : ℝ → ι → ℝ≥0∞) (hA : ∀ j ∈ S, locallyFiniteMass _d₀ _hd₀ (fun s => A s j) t) :
    locallyFiniteMass _d₀ _hd₀ (fun s => ∑ j ∈ S, A s j) t := by
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, ENNReal.ofReal_zero] using
      (locallyFiniteMass.ofReal _d₀ _hd₀ (t := t) continuous_const (fun _ => le_rfl) :
        locallyFiniteMass _d₀ _hd₀ (fun _ => ENNReal.ofReal 0) t)
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact locallyFiniteMass.add _d₀ _hd₀ (hA j (Finset.mem_insert_self _ _))
      (ih fun k hk => hA k (Finset.mem_insert_of_mem hk))

private theorem locallyFiniteMass.siblingSum (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (z : Fin K → ℝ)
    (p : WindowMarks K) (t : ℝ) (A : ℝ → (ℕ × ℕ) → ℝ≥0∞)
    (hA : ∀ kj, criticalReverseWindowDataSibling K (windowAt _d₀ _hd₀ z p 0).1 kj →
      locallyFiniteMass _d₀ _hd₀ (fun s => A s kj) t) :
    locallyFiniteMass _d₀ _hd₀ (fun s => ∑' kj,
      if criticalReverseWindowDataSibling K (windowAt _d₀ _hd₀ z p s).1 kj then A s kj else 0) t :=
        by
  let d := (windowAt _d₀ _hd₀ z p 0).1
  let S := (finite_reverseWindowDataSibling _d₀ _hd₀ K d (windowAt_time _d₀ _hd₀ z p 0)).toFinset
  have hS (kj : ℕ × ℕ) : kj ∈ S ↔ criticalReverseWindowDataSibling K d kj :=
    Set.Finite.mem_toFinset _
  apply (locallyFiniteMass.sum _d₀ _hd₀ S A fun j hj => hA j ((hS j).mp hj)).congr
  filter_upwards with s
  simp only [windowAt_data _d₀ _hd₀ z p s]
  rw [tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl fun j hj => (ite_eq_left ((hS j).mp hj)).symm
  · intro j hj
    have hj' : ¬criticalReverseWindowDataSibling K (windowAt _d₀ _hd₀ z p 0).1 j :=
      fun h => hj ((hS j).mpr h)
    exact ite_eq_right hj'

private theorem continuousAt_assembled_ratio_of_local_masses (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ}
    (κ : Option ℝ) (z : Fin K → ℝ) (hz : ∀ i, 0 ≤ z i)
    (f : ℝ → ℝ) (p : WindowMarks K) (t : ℝ) (ht : 0 < t)
    (hnum : locallyFiniteMass _d₀ _hd₀
      (fun s => criticalDaryReverseWindowNumeratorMass _d₀ _hd₀ κ 1 K f (s, z) (windowAt _d₀ _hd₀ z
        p
        s)) t)
    (hden : locallyFiniteMass _d₀ _hd₀
      (fun s => criticalDaryReverseWindowDenominatorMass _d₀ _hd₀ 1 K (s, z) (windowAt _d₀ _hd₀ z p
        s))
        t) :
    ContinuousAt (fun s => criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ 1 K f (s, z) (windowAt _d₀
      _hd₀ z
      p s)) t := by
  obtain ⟨A, hA, hApos, hAeq⟩ := hnum
  obtain ⟨B, hB, hBpos, hBeq⟩ := hden
  have hBbound : Real.exp (sharedShiftCriticalTilt _d₀ * t) ≤ B t := by
    have h := hBeq.self_of_nhds
    have hle : ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ * t)) ≤
        criticalDaryReverseWindowDenominatorMass _d₀ _hd₀ 1 K (t, z) (windowAt _d₀ _hd₀ z p t) := by
      simp only [criticalDaryReverseWindowDenominatorMass_def _d₀ _hd₀]
      exact le_self_add
    change criticalDaryReverseWindowDenominatorMass _d₀ _hd₀ 1 K (t, z) (windowAt _d₀ _hd₀ z p t) =
      ENNReal.ofReal (B t) at h
    rw [h] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (hBpos t)).mp hle
  have hc : ContinuousAt (fun s => Real.exp (-A s) / B s) t :=
    (Real.continuous_exp.comp hA.neg).continuousAt.div hB.continuousAt
      ((Real.exp_pos _).trans_le hBbound).ne'
  apply hc.congr_of_eventuallyEq
  filter_upwards [hAeq, hBeq, Ioi_mem_nhds ht] with s hsA hsB hs
  change criticalDaryReverseWindowNumeratorMass _d₀ _hd₀ κ 1 K f (s, z) (windowAt _d₀ _hd₀ z p s) =
    ENNReal.ofReal (A s) at hsA
  change criticalDaryReverseWindowDenominatorMass _d₀ _hd₀ 1 K (s, z) (windowAt _d₀ _hd₀ z p s) =
    ENNReal.ofReal (B s) at hsB
  have hOK : criticalDaryReverseWindowDataOK _d₀ _hd₀ κ 1 K f (s, z) (windowAt _d₀ _hd₀ z p s) :=
    (criticalDaryReverseWindowDataOK_iff _d₀ _hd₀ _ _ _ _ _ _).mpr ⟨zero_lt_one, hs, hz,
      by rw [hsA]; exact ENNReal.ofReal_ne_top,
      by rw [hsB]; exact ENNReal.ofReal_ne_top⟩
  simp [criticalDaryInfiniteWindowRatio_def _d₀ _hd₀, hOK, criticalDaryReverseWindowNumerator_def
    _d₀
    _hd₀,
    criticalDaryReverseWindowDenominator_def _d₀ _hd₀, hsA, hsB, ENNReal.toReal_ofReal (hApos s),
    ENNReal.toReal_ofReal (hBpos s)]

private theorem continuousAt_assembled_ratio (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (κ : Option ℝ)
    (z : Fin K → ℝ) (hz : ∀ i, 0 ≤ z i) (f : ℝ → ℝ)
    (hf : Continuous f) (hfpos : ∀ y, 0 ≤ f y)
    (p : WindowMarks K) (t : ℝ) (ht : 0 < t)
    (hfinite : ∀ kj : ℕ × ℕ, ∀ a : ℝ, ∃ N : ℕ,
      ∀ n ≥ N, ∀ u ∈ generation (tree (p.2 kj)) n, position 0 (p.2 kj) u < a)
    (hexit : ∀ kj u, position ((windowAt _d₀ _hd₀ z p 0).2.2 kj + t) (p.2 kj) u ≠ 1)
    (hgood : ∀ c, κ = some c →
      (∀ (i : Fin K) (j : ℕ),
        windowSiblingWeight _d₀ _hd₀ ((windowAt _d₀ _hd₀ z p 0).1.2.2 (K - (i.val + 1))).1 j ≠
          Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ * (z i - t) / 2)) ∧
      (∀ (kj : ℕ × ℕ) (u : Address) (j : ℕ), windowSiblingWeight _d₀ _hd₀ (p.2 kj u) j ≠
        Real.exp (sharedShiftCriticalTilt _d₀ * (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)
          -
          position ((windowAt _d₀ _hd₀ z p 0).2.2 kj + t) (p.2 kj) u) / 2))) :
    ContinuousAt (fun s => criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ 1 K f (s, z) (windowAt _d₀
      _hd₀ z
      p s)) t := by
  let d := (windowAt _d₀ _hd₀ z p 0).1
  have hd1 : d.1 = K := windowAt_time _d₀ _hd₀ z p 0
  have hsibling (κ' : Option ℝ) (hk : ∀ c, κ' = some c → κ = some c)
      (g : ℝ → ℝ) (hg : Continuous g) (hgpos : ∀ y, 0 ≤ g y)
      (kj : ℕ × ℕ) (hj : criticalReverseWindowDataSibling K d kj) :
      locallyFiniteMass _d₀ _hd₀ (fun s => ∫⁻ y, ENNReal.ofReal (g y)
        ∂nonkilledExitMeasure _d₀ _hd₀ κ' ((windowAt _d₀ _hd₀ z p s).2.2 kj) ((windowAt _d₀ _hd₀ z p
          s).2.1 kj)) t := by
    let a := (windowAt _d₀ _hd₀ z p 0).2.2 kj
    have he (u : Address) := eventually_nonkilledExitAt _d₀ _hd₀ a t (p.2 kj) (hexit kj) u
    have hstable (u : Address) : ∀ᶠ s in 𝓝 t,
        nonkilledExitWeight _d₀ _hd₀ κ' (a + s) (p.2 kj) u ↔
          nonkilledExitWeight _d₀ _hd₀ κ' (a + t) (p.2 kj) u := by
      cases κ' with
      | none => simpa [nonkilledExitWeight] using he u
      | some c =>
        have hpath := eventually_goodSiblingPath _d₀ _hd₀ c a t (p.2 kj)
          (fun u j => (hgood c (hk c rfl)).2 kj u j) u
        filter_upwards [he u, hpath] with s he' hp
        exact and_congr he' hp
    have h : locallyFiniteMass _d₀ _hd₀ (fun s => ∫⁻ y, ENNReal.ofReal (g y)
        ∂nonkilledExitMeasure _d₀ _hd₀ κ' (a + s) (p.2 kj)) t :=
      locally_finite_nonkilledExitIntegral _d₀ _hd₀ κ' a t (p.2 kj) (hfinite kj _) hstable g hg
        hgpos
    apply h.congr
    filter_upwards with s
    obtain ⟨hf', hx⟩ := windowAt_sibling _d₀ _hd₀ z p s kj hj
    rw [hf', hx]
  apply continuousAt_assembled_ratio_of_local_masses _d₀ _hd₀ κ z hz f p t ht
  · simp only [criticalDaryReverseWindowNumeratorMass_def _d₀ _hd₀]
    apply locallyFiniteMass.add _d₀ _hd₀
    · cases κ with
      | none => exact locallyFiniteMass.ofReal _d₀ _hd₀ hf hfpos
      | some c =>
        simp only [windowAt_data _d₀ _hd₀]
        apply locallyFiniteMass.indicator _d₀ _hd₀ _ (locallyFiniteMass.ofReal _d₀ _hd₀ hf hfpos)
        exact eventually_rootGood_iff_of_ne _d₀ _hd₀ c K z d t
          (fun i => by rw [hd1]; exact (hgood c rfl).1 i _)
    · apply locallyFiniteMass.siblingSum _d₀ _hd₀
      intro kj hj
      cases κ with
      | none => exact hsibling none (by simp) f hf hfpos kj hj
      | some c =>
        simp only [windowAt_data _d₀ _hd₀]
        have hg : ∀ᶠ s in 𝓝 t,
            criticalDaryReverseWindowSiblingGood _d₀ _hd₀ c K (s, z) d kj ↔
              criticalDaryReverseWindowSiblingGood _d₀ _hd₀ c K (t, z) d kj :=
          eventually_siblingGood_iff_of_ne _d₀ _hd₀ c K z d kj t
            (fun i _ => by rw [hd1]; exact (hgood c rfl).1 i _)
            (fun i => by rw [hd1]; exact (hgood c rfl).1 i _)
        exact locallyFiniteMass.indicator _d₀ _hd₀ hg (hsibling (some c) (fun _ h => h) f hf hfpos
          kj
          hj)
  · simp only [criticalDaryReverseWindowDenominatorMass_def _d₀ _hd₀]
    apply locallyFiniteMass.add _d₀ _hd₀
    · exact locallyFiniteMass.ofReal _d₀ _hd₀ (by fun_prop) (fun _ => (Real.exp_pos _).le)
    · apply locallyFiniteMass.siblingSum _d₀ _hd₀
      intro kj hj
      exact hsibling none (by simp) _ (by fun_prop) (fun _ => (Real.exp_pos _).le) kj hj

private theorem countable_ae_avoid_levels (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {Ω ι : Type*} [MeasurableSpace
  Ω]
    [Countable ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    ∃ Λ : Set ℝ, Λ.Countable ∧ ∀ t ∉ Λ, ∀ᵐ p ∂μ, ∀ i, t ≠ X i p := by
  refine ⟨⋃ i, {t | 0 < μ {p | X i p = t}}, ?_, ?_⟩
  · exact Set.countable_iUnion fun i => countable_positive_measure_levels _d₀ _hd₀ μ (X i) (hX i)
  intro t ht
  apply ae_all_iff.mpr
  intro i
  have hz : μ {p | X i p = t} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp fun h => ht (Set.mem_iUnion.mpr ⟨i, h⟩))
  simpa only [Set.mem_ofPred_eq, ne_comm] using
    (measure_eq_zero_iff_ae_notMem.mp hz)

private theorem time_eq_of_eq_exp (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {A b t ρ : ℝ} (hρ : 0 < ρ)
    (h : A = Real.exp (b - ρ * t / 2)) :
    t = (b - Real.log A) * 2 / ρ := by
  rw [h, Real.log_exp, eq_div_iff hρ.ne']
  ring

private theorem ae_window_finite_generations (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (z : Fin K → ℝ) :
    ∀ᵐ p ∂oneParameterWindowLaw _d₀ _hd₀ K z, ∀ kj : ℕ × ℕ, ∀ a : ℝ,
      ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ generation (tree (p.2 kj)) n,
        position 0 (p.2 kj) u < a := by
  apply ae_all_iff.mpr
  intro kj
  have hev := (measurePreserving_eval_infinitePi
    (fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)) kj).quasiMeasurePreserving
  exact (hev.comp Measure.quasiMeasurePreserving_snd).ae (ae_eventually_generation_below _d₀ _hd₀)

private theorem measurable_window_start (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (z : Fin K → ℝ) (kj : ℕ ×
  ℕ) :
    Measurable (fun p => (windowAt _d₀ _hd₀ z p 0).2.2 kj) :=
  (measurable_pi_apply kj).comp (measurable_snd.comp
    (measurable_snd.comp (measurable_windowAt _d₀ _hd₀ z 0)))

private theorem measurable_window_litter (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (z : Fin K → ℝ) (i : Fin
  K) :
    Measurable (fun p => ((windowAt _d₀ _hd₀ z p 0).1.2.2 (K - (i.val + 1))).1) :=
  measurable_fst.comp ((measurable_pi_apply (K - (i.val + 1))).comp
    (measurable_snd.comp (measurable_snd.comp
      (measurable_fst.comp (measurable_windowAt _d₀ _hd₀ z 0)))))


private theorem countable_ae_windowGoodEdge (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (c : ℝ) (z : Fin K →
  ℝ)
  :
    ∃ Λ : Set ℝ, Λ.Countable ∧ ∀ t ∉ Λ, ∀ᵐ p ∂oneParameterWindowLaw _d₀ _hd₀ K z,
      ∀ (i : Fin K) (j : ℕ),
        windowSiblingWeight _d₀ _hd₀ ((windowAt _d₀ _hd₀ z p 0).1.2.2 (K - (i.val + 1))).1 j ≠
          Real.exp (Real.log c + sharedShiftCriticalTilt _d₀ * (z i - t) / 2) := by
  let μ := oneParameterWindowLaw _d₀ _hd₀ K z
  let _ : IsProbabilityMeasure μ := oneParameterWindowLaw_probability _d₀ _hd₀ K z
  let ρ := sharedShiftCriticalTilt _d₀
  have hρ : 0 < ρ := (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).params.rho_pos
  let X (i : Fin K × ℕ) (p : WindowMarks K) :=
    (Real.log c + ρ * z i.1 / 2 -
      Real.log (windowSiblingWeight _d₀ _hd₀ ((windowAt _d₀ _hd₀ z p 0).1.2.2 (K - (i.1.val + 1))).1
        i.2)) *
      2 / ρ
  have hX (i : Fin K × ℕ) : Measurable (X i) := by
    have hlog := Real.measurable_log.comp
      ((measurable_windowSiblingWeight _d₀ _hd₀ i.2).comp (measurable_window_litter _d₀ _hd₀ z i.1))
    exact ((measurable_const.sub hlog).mul_const 2).div_const ρ
  obtain ⟨Λ, hΛ, ha⟩ := countable_ae_avoid_levels _d₀ _hd₀ μ X hX
  refine ⟨Λ, hΛ, fun t ht => ?_⟩
  filter_upwards [ha t ht] with p hp
  intro i j hij
  apply hp (i, j)
  apply time_eq_of_eq_exp _d₀ _hd₀ hρ
  rw [hij]
  congr 1
  dsimp only [ρ]
  ring

private theorem countable_ae_assembled_ratio (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {K : ℕ} (κ : Option ℝ)
    (z : Fin K → ℝ) (hz : ∀ i, 0 ≤ z i) (f : ℝ → ℝ)
    (hf : Continuous f) (hfpos : ∀ y, 0 ≤ f y) :
    ∃ Λ : Set ℝ, Λ.Countable ∧ ∀ t ∉ Λ, ∀ᵐ p ∂oneParameterWindowLaw _d₀ _hd₀ K z,
      ContinuousAt (fun s => criticalDaryInfiniteWindowRatio _d₀ _hd₀ κ 1 K f (s, z)
        (windowAt _d₀ _hd₀ z p s)) t := by
  let μ := oneParameterWindowLaw _d₀ _hd₀ K z
  let _ : IsProbabilityMeasure μ := oneParameterWindowLaw_probability _d₀ _hd₀ K z
  let ρ := sharedShiftCriticalTilt _d₀
  have hρ : 0 < ρ := (criticalDaryLaw_isCriticalLaw _d₀ _hd₀).params.rho_pos
  let Y (i : (ℕ × ℕ) × Address) (p : WindowMarks K) :=
    (windowAt _d₀ _hd₀ z p 0).2.2 i.1 + position 0 (p.2 i.1) i.2
  have hY (i : (ℕ × ℕ) × Address) : Measurable (Y i) :=
    (measurable_window_start _d₀ _hd₀ z i.1).add
      ((measurable_position 0 i.2).comp ((measurable_pi_apply i.1).comp measurable_snd))
  obtain ⟨Λ, hΛ, hexit⟩ := countable_ae_avoid_levels _d₀ _hd₀ μ
    (fun i p => 1 - Y i p) (fun i => measurable_const.sub (hY i))
  let c := κ.getD 1
  obtain ⟨Λ', hΛ', hw⟩ := countable_ae_windowGoodEdge _d₀ _hd₀ c z
  let H (i : ((ℕ × ℕ) × Address) × ℕ) (p : WindowMarks K) :=
    (ρ * (1 + 2 * Real.log c / ρ - Y i.1 p) / 2 -
      Real.log (windowSiblingWeight _d₀ _hd₀ (p.2 i.1.1 i.1.2) i.2)) * 2 / ρ
  have hH (i : ((ℕ × ℕ) × Address) × ℕ) : Measurable (H i) := by
    have hr : Measurable (fun p : WindowMarks K => p.2 i.1.1 i.1.2) :=
      (measurable_pi_apply i.1.2).comp ((measurable_pi_apply i.1.1).comp measurable_snd)
    exact ((((measurable_const.sub (hY i.1)).const_mul ρ).div_const 2).sub
      (Real.measurable_log.comp ((measurable_windowSiblingWeight _d₀ _hd₀ i.2).comp hr))).mul_const
        2
        |>.div_const ρ
  obtain ⟨Λ'', hΛ'', hsib⟩ := countable_ae_avoid_levels _d₀ _hd₀ μ H hH
  refine ⟨Λ ∪ Λ' ∪ Λ'' ∪ {0}, ((hΛ.union hΛ').union hΛ'').union
    (Set.countable_singleton _), ?_⟩
  intro t ht
  have ht0 : t ≠ 0 := fun h => ht (Or.inr h)
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · apply Eventually.of_forall
    intro p
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hneg] with s hs
    have hs' : ¬criticalDaryReverseWindowDataOK _d₀ _hd₀ κ 1 K f (s, z) (windowAt _d₀ _hd₀ z p s) :=
      fun h => (not_lt_of_ge hs.le) ((criticalDaryReverseWindowDataOK_iff _d₀ _hd₀ _ _ _ _ _ _).mp
        h).2.1
    simp [criticalDaryInfiniteWindowRatio_def _d₀ _hd₀, hs']
  filter_upwards [ae_window_finite_generations _d₀ _hd₀ z,
    hexit t (fun h => ht (Or.inl (Or.inl (Or.inl h)))),
    hw t (fun h => ht (Or.inl (Or.inl (Or.inr h)))),
    hsib t (fun h => ht (Or.inl (Or.inr h)))] with p hp hx hw' hs
  apply continuousAt_assembled_ratio _d₀ _hd₀ κ z hz f hf hfpos p t hpos hp
  · intro kj u hu
    apply hx (kj, u)
    rw [show (windowAt _d₀ _hd₀ z p 0).2.2 kj + t =
      0 + ((windowAt _d₀ _hd₀ z p 0).2.2 kj + t) by ring, window_position_add _d₀ _hd₀] at hu
    change t = 1 - ((windowAt _d₀ _hd₀ z p 0).2.2 kj + position 0 (p.2 kj) u)
    linarith
  · intro b hb
    have hc : c = b := by simp [c, hb]
    constructor
    · simpa only [hc] using hw'
    · intro kj u j hij
      apply hs ((kj, u), j)
      apply time_eq_of_eq_exp _d₀ _hd₀ hρ
      rw [hc, hij]
      congr 1
      rw [show (windowAt _d₀ _hd₀ z p 0).2.2 kj + t =
        0 + ((windowAt _d₀ _hd₀ z p 0).2.2 kj + t) by ring, window_position_add _d₀ _hd₀]
      dsimp only [Y, ρ]
      ring

/-- Continuous nonnegative tests give reverse-exit tests on every retained critical d-ary window. -/
private theorem reverseExitTest_infiniteWindowFunctional_one (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ : Option
  ℝ)
    (K : ℕ) (f : ℝ → ℝ) (hf : Continuous f) (hfpos : ∀ y, 0 ≤ f y) :
    ReverseExitTest K (criticalDaryInfiniteWindowFunctional _d₀ _hd₀ κ 1 K f) := by
  apply reverseExitTest_infiniteWindowFunctional_one_of_countable _d₀ _hd₀ κ K f hf.measurable
  intro z hz
  obtain ⟨Λ, hΛ, h⟩ := countable_ae_assembled_ratio _d₀ _hd₀ κ z hz f hf hfpos
  exact countable_discontinuities_infiniteWindowFunctional_one_of_ae _d₀ _hd₀
    κ K f hf.measurable z Λ hΛ h

private def windowSpineBad (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K r : ℕ) (q : (ℝ × (Fin K → ℝ)) ×
  CriticalReverseWindowData) :
    ℝ :=
  if criticalDaryReverseWindowGoodFrom _d₀ _hd₀ 1 K q.1 q.2.1 r then 0 else 1

private theorem measurable_windowSpineBad (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K r : ℕ) : Measurable
  (windowSpineBad _d₀ _hd₀ K r) :=
  Measurable.ite ((measurableSet_goodFrom_joint _d₀ _hd₀ 1 K r).preimage
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    measurable_const measurable_const

private def windowSpineBadTest (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K r : ℕ) (z : ℝ × (Fin K → ℝ)) : ℝ :=
  ∫ w, windowSpineBad _d₀ _hd₀ K r (z, w) ∂criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ 1 K
    z

private theorem windowSpineBadTest_eq_integral (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K r : ℕ) (z : Fin K → ℝ)
  (t
  : ℝ) :
    windowSpineBadTest _d₀ _hd₀ K r (t, z) =
      ∫ p, windowSpineBad _d₀ _hd₀ K r ((t, z), windowAt _d₀ _hd₀ z p t) ∂oneParameterWindowLaw _d₀
        _hd₀
        K z := by
  unfold windowSpineBadTest
  rw [show criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ 1 K (t, z) =
      (oneParameterWindowLaw _d₀ _hd₀ K z).map (fun p => windowAt _d₀ _hd₀ z p t) by
    simp only [criticalDaryReverseWindowSiblingMarkMeasure_def _d₀ _hd₀, oneParameterWindowLaw,
      criticalReverseWindowIncrement_def, windowAt]]
  exact integral_map (measurable_windowAt _d₀ _hd₀ z t).aemeasurable
    ((measurable_windowSpineBad _d₀ _hd₀ K r).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable

private theorem reverseExitTest_windowSpineBadTest (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K r : ℕ) :
    ReverseExitTest K (windowSpineBadTest _d₀ _hd₀ K r) := by
  refine (reverseExitTest_iff K _).mpr
    ⟨measurable_integral_siblingMarkMeasure _d₀ _hd₀ 1 K _ (measurable_windowSpineBad _d₀ _hd₀ K r),
      ?_, ?_⟩
  · refine ⟨1, ?_⟩
    rintro ⟨t, z⟩
    let _ := oneParameterWindowLaw_probability _d₀ _hd₀ K z
    rw [windowSpineBadTest_eq_integral _d₀ _hd₀, ← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := oneParameterWindowLaw _d₀ _hd₀ K z) (C := 1)
      (Eventually.of_forall fun p => show ‖windowSpineBad _d₀ _hd₀ K r ((t, z), windowAt _d₀ _hd₀ z
        p
        t)‖ ≤ 1
        by unfold windowSpineBad; split_ifs <;> simp)
    simpa [Measure.real] using h
  · intro z _
    let _ := oneParameterWindowLaw_probability _d₀ _hd₀ K z
    obtain ⟨Λ, hΛ, h⟩ := countable_ae_windowGoodEdge _d₀ _hd₀ 1 z
    rw [show (fun t => windowSpineBadTest _d₀ _hd₀ K r (t, z)) =
      (fun t => ∫ p, windowSpineBad _d₀ _hd₀ K r ((t, z), windowAt _d₀ _hd₀ z p t)
        ∂oneParameterWindowLaw _d₀ _hd₀ K z) from funext (windowSpineBadTest_eq_integral _d₀ _hd₀ K
          r
          z)]
    refine countable_discontinuities_integral_of_ae _d₀ _hd₀ (oneParameterWindowLaw _d₀ _hd₀ K z) _
      1
      (fun t => ((measurable_windowSpineBad _d₀ _hd₀ K r).comp
        (measurable_const.prodMk (measurable_windowAt _d₀ _hd₀ z t))).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun p => by unfold windowSpineBad; split_ifs <;> simp)
      Λ hΛ ?_
    intro t ht
    filter_upwards [h t ht] with p hp
    let d := (windowAt _d₀ _hd₀ z p 0).1
    have hd1 : d.1 = K := windowAt_time _d₀ _hd₀ z p 0
    have hc : ContinuousAt (fun _ : ℝ => windowSpineBad _d₀ _hd₀ K r ((t, z), windowAt _d₀ _hd₀ z p
      t))
      t :=
      continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_goodFrom_iff_of_ne _d₀ _hd₀ 1 K z d r t
      (fun i => by rw [hd1]; exact hp i _)] with s hs
    simp only [windowSpineBad, windowAt_data _d₀ _hd₀]
    by_cases ht' : criticalDaryReverseWindowGoodFrom _d₀ _hd₀ 1 K (t, z) d r
    · exact (ite_eq_left (hs.mpr ht')).trans (ite_eq_left ht').symm
    · exact (ite_eq_right fun h => ht' (hs.mp h)).trans (ite_eq_right ht').symm

private theorem lintegral_window_average_le (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {x : ℝ} (hx : 0 ≤ x) (L : ℝ)
  (K
  : ℕ)
    (g : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, ∫⁻ w, g (z, w) ∂criticalDaryReverseWindowSiblingMarkMeasure _d₀ _hd₀ L K z
      ∂((criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x).restrict
        (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K)) ≤
    ∫⁻ m, g (markedStrictAboveReverseExit L x K m,
      criticalReverseWindowRetain L K (markedStrictAboveReverseExit L x K m)
        (criticalReverseWindowData L x m)) ∂criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x := by
  let _ : StandardBorelSpace ((ℕ × ℕ) → ReproductionField) := StandardBorelSpace.pi_countable
  let _ : StandardBorelSpace ((ℕ × ℕ) → ℝ) := StandardBorelSpace.pi_countable
  let _ := criticalDaryPositiveMarkedFieldLaw_probability _d₀ _hd₀ hx
  let Q := criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x
  let H := markedStrictAboveHistoryEvent L x K
  let X := markedStrictAboveReverseExit L x K
  let W := criticalReverseWindowData L x
  let C := criticalDaryReverseWindowConditionalKernel _d₀ _hd₀ L x hx K
  let G (q : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData) :=
    g (q.1, criticalReverseWindowRetain L K q.1 q.2)
  have hX := measurable_markedStrictAboveReverseExit L x K
  have hW := measurable_criticalReverseWindowData L x
  have hG : Measurable G := hg.comp (measurable_fst.prodMk
    (measurable_criticalReverseWindowRetain_uncurry _d₀ _hd₀ L K))
  have hC : (Q.map X) ⊗ₘ C = Q.map (fun m => (X m, W m)) := by
    simp only [C, criticalDaryReverseWindowConditionalKernel_def _d₀ _hd₀]
    exact compProd_map_condDistrib hX.aemeasurable hW.aemeasurable
  let _ : IsMarkovKernel C := by
    simp only [C, criticalDaryReverseWindowConditionalKernel_def _d₀ _hd₀]
    infer_instance
  calc
    _ = ∫⁻ z, ∫⁻ w, G (z, w) ∂C z ∂(Q.restrict H).map X := by
      apply lintegral_congr_ae
      filter_upwards [ae_criticalDaryReverseWindowConditionalKernel_eq_product _d₀ _hd₀ L x hx K]
        with z hz
      rw [← hz]
      have hm : Measurable (fun w => g (z, w)) :=
        hg.comp (measurable_const.prodMk measurable_id)
      exact lintegral_map hm (measurable_criticalReverseWindowRetain _d₀ _hd₀ L K z)
    _ ≤ ∫⁻ z, ∫⁻ w, G (z, w) ∂C z ∂Q.map X :=
      lintegral_mono' (Measure.map_mono Measure.restrict_le_self hX) le_rfl
    _ = _ := by
      rw [← Measure.lintegral_compProd hG, hC, lintegral_map hG (hX.prodMk hW)]


private theorem windowSpineBad_implies_early (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {x L : ℝ} (K r : ℕ)
    (m : CriticalMarkedField)
    (hfin : firstStrictAbove L (criticalMarkedPath x m) ≠ ⊤)
    (htime : (firstStrictAbove L (criticalMarkedPath x m)).toNat =
      criticalUpperSpineTime L x m)
    (hK : K < criticalUpperSpineTime L x m)
    (hbad : ¬criticalDaryReverseWindowGoodFrom _d₀ _hd₀ 1 K (markedStrictAboveReverseExit L x K m)
      (criticalReverseWindowRetain L K (markedStrictAboveReverseExit L x K m)
        (criticalReverseWindowData L x m)).1 r) :
    ∃ k : ℕ, k + r < criticalUpperSpineTime L x m ∧
      ¬GoodSiblingPath (sharedShiftCriticalTilt _d₀) L x m.1 (criticalSpineAddress m.2 (k + 1)) :=
        by
  classical
  let n := criticalUpperSpineTime L x m
  let z := markedStrictAboveReverseExit L x K m
  let w := criticalReverseWindowData L x m
  let d := (criticalReverseWindowRetain L K z w).1
  rw [criticalDaryReverseWindowGoodFrom_iff _d₀ _hd₀] at hbad
  change ¬∀ i : Fin K, r ≤ i.val →
    criticalDaryReverseWindowGoodEdge _d₀ _hd₀ 1 K z d (d.2.1 (d.1 - (i.val + 1))) i at hbad
  push Not at hbad
  obtain ⟨i, hir, hi⟩ := hbad
  let k := n - (i.val + 1)
  have hik : i.val + 1 ≤ n := by have := i.isLt; omega
  have hk : k < n := by dsimp [k]; omega
  have hkr : k + r < n := by dsimp [k]; omega
  refine ⟨k, hkr, ?_⟩
  intro hgood
  let u := criticalSpineAddress m.2 (k + 1)
  have hlen : u.length = k + 1 := length_criticalSpineAddress _ _
  let j : Fin u.length := ⟨k, by rw [hlen]; omega⟩
  have htake : u.take j.val = criticalSpineAddress m.2 k :=
    take_criticalSpineAddress _ (Nat.le_succ k)
  have hget : u.get j = m.2 k := by
    simp [u, j, criticalSpineAddress_succ, List.get_eq_getElem, List.getElem_append_right]
  have hgoodj := hgood j
  rw [htake, hget] at hgoodj
  change windowSiblingWeight _d₀ _hd₀ (m.1 (criticalSpineAddress m.2 k)) (m.2 k) ≤
    Real.exp (sharedShiftCriticalTilt _d₀ *
      (L - criticalMarkedPosition x m k) / 2) at hgoodj
  have hik' : i.val + 1 ≤ criticalUpperSpineTime L x m := hik
  have hz : z.2 i - z.1 = L - criticalMarkedPosition x m k := by
    simp only [z, markedStrictAboveReverseExit_def]
    simp only [pathReversedStrictAboveIncrements_def, pathStrictAboveOvershoot_def, hfin, htime,
      ite_false, ite_eq_left hik', criticalMarkedPath_apply _d₀ _hd₀]
    change criticalMarkedPosition x m n - criticalMarkedPosition x m k -
      (criticalMarkedPosition x m n - L) = _
    ring
  apply hi
  have hrev : K - (K - (i.val + 1) + 1) = i.val := by have := i.isLt; omega
  have hrevmem : K - (i.val + 1) < K := by have := i.isLt; omega
  have hdsel : d.2.1 (d.1 - (i.val + 1)) = m.2 k := by
    simp only [d, criticalReverseWindowRetain_def, criticalReverseWindowAssemble_def]
    simp only [hrevmem, dite_eq_left, hrev, w, criticalReverseWindowData_def,
      criticalEncodeStoppedSpineData_def, criticalStoppedSpineData]
    exact ite_eq_left hk
  have hdlitter : (d.2.2 (d.1 - (i.val + 1))).1 =
      restrictActive (m.1 (criticalSpineAddress m.2 k)) := by
    simp only [d, criticalReverseWindowRetain_def, criticalReverseWindowAssemble_def]
    simp only [hrevmem, dite_eq_left, hrev, w, criticalReverseWindowData_def,
      criticalEncodeStoppedSpineData_def, criticalStoppedSpineData]
    change (criticalEncodeObservedReproduction
      (if k < n then Sum.inl (restrictActive (m.1 (criticalSpineAddress m.2 k)))
        else Sum.inr ())).1 = _
    rw [ite_eq_left hk, criticalEncodeObservedReproduction_inl]
  simp only [criticalDaryReverseWindowGoodEdge_iff _d₀ _hd₀]
  change windowSiblingWeight _d₀ _hd₀ (d.2.2 (d.1 - (i.val + 1))).1
      (d.2.1 (d.1 - (i.val + 1))) ≤
    Real.exp (Real.log 1 + sharedShiftCriticalTilt _d₀ * (z.2 i - z.1) / 2)
  rw [hdsel, hdlitter, hz, Real.log_one, zero_add]
  have heq (r' : Reproduction) (j' : ℕ) :
      windowSiblingWeight _d₀ _hd₀ (restrictActive r') j' = windowSiblingWeight _d₀ _hd₀ r' j' := by
    unfold windowSiblingWeight
    apply Finset.sum_congr
    · exact Finset.filter_congr (fun _ _ => Iff.rfl)
    · intro k' _
      rw [congrFun (active_restrictActive r') k']
  rw [heq]
  exact hgoodj

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
