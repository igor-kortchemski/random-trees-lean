/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Path regularity from holding intervals
-/

open Filter Set Topology
open scoped ENNReal

namespace BGW.Probability.JumpHold

private theorem find_holdIndex {J : ℕ → ℝ≥0∞} (hJ : Monotone J) {a : ℝ≥0∞}
    {n : ℕ} (hl : J n ≤ a) (hr : a < J (n + 1)) :
    Nat.find (show ∃ k, a < J (k + 1) from ⟨n, hr⟩) = n := by
  refine (Nat.find_eq_iff _).mpr ⟨hr, ?_⟩
  intro m hm
  exact not_lt_of_ge ((hJ (by omega)).trans hl)

private theorem prev_holdTime_le {J : ℕ → ℝ≥0∞} (h0 : J 0 = 0) {a : ℝ≥0∞}
    (h : ∃ k, a < J (k + 1)) : J (Nat.find h) ≤ a := by
  generalize hn : Nat.find h = n
  cases n with
  | zero => simp [h0]
  | succ n => exact le_of_not_gt (Nat.find_min h (by omega))

open scoped Classical in
private theorem cadlag_holdingIntervals {T : ℝ}
    (z : ℕ → WithTop ℝ) (J : ℕ → ℝ≥0∞) (h0 : J 0 = 0) (hJ : Monotone J)
    (hescape : (∃ M : ℕ, ∀ k, J k ≤ M) → Tendsto z atTop (𝓝 ⊤)) :
    IsCadlag (fun t : Icc (0 : ℝ) T =>
      if h : ∃ k, ENNReal.ofReal t.1 < J (k + 1) then z (Nat.find h) else ⊤) := by
  classical
  let A (t : Icc (0 : ℝ) T) := ENNReal.ofReal t.1
  have hA : Continuous A := ENNReal.continuous_ofReal.comp continuous_subtype_val
  have hmono : Monotone A := fun _ _ h => ENNReal.ofReal_le_ofReal h
  have hstrict : StrictMono A := fun s t h =>
    (ENNReal.ofReal_lt_ofReal_iff (s.2.1.trans_lt h)).2 h
  let p (t : Icc (0 : ℝ) T) :=
    if h : ∃ k, A t < J (k + 1) then z (Nat.find h) else ⊤
  change IsCadlag p
  have hband {t : Icc (0 : ℝ) T} {k : ℕ} (hl : J k ≤ A t) (hr : A t < J (k + 1)) :
      p t = z k := by
    dsimp only [p]
    rw [dite_eq_left ⟨k, hr⟩, find_holdIndex hJ hl hr]
  constructor
  · intro t
    change Tendsto p (𝓝[>] t) (𝓝 (p t))
    by_cases h : ∃ k, A t < J (k + 1)
    · have hr := Nat.find_spec h
      have hl := prev_holdTime_le h0 h
      apply tendsto_const_nhds.congr'
      filter_upwards [(hA.continuousWithinAt : ContinuousWithinAt A (Ioi t) t)
        (Iio_mem_nhds hr), self_mem_nhdsWithin] with s hs hst
      exact (hband (t := t) hl hr).trans (hband (t := s) (hl.trans (hmono hst.le)) hs).symm
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with s hs
      have h' : ¬ ∃ k, A s < J (k + 1) := by
        rintro ⟨k, hk⟩
        exact h ⟨k, (hmono hs.le).trans_lt hk⟩
      simp [p, h, h']
  · intro t
    by_cases h : ∃ k, A t ≤ J (k + 1)
    · have hr := Nat.find_spec h
      refine ⟨z (Nat.find h), tendsto_const_nhds.congr' ?_⟩
      have hl : ∀ᶠ s in 𝓝[<] t, J (Nat.find h) ≤ A s := by
        generalize hn : Nat.find h = n
        cases n with
        | zero => simp [h0]
        | succ n =>
          have hlt : J (n + 1) < A t := lt_of_not_ge (Nat.find_min h (by omega))
          have ha : ∀ᶠ s in 𝓝[<] t, J (n + 1) < A s :=
            (hA.continuousWithinAt : ContinuousWithinAt A (Iio t) t) (Ioi_mem_nhds hlt)
          exact ha.mono fun _ hs => hs.le
      filter_upwards [hl, self_mem_nhdsWithin (s := Iio t)] with s hs hst
      exact (hband hs ((hstrict hst).trans_le hr)).symm
    · push Not at h
      obtain ⟨M, hM⟩ := exists_nat_ge t.1
      have hz := hescape ⟨M, fun k =>
        ((hJ (Nat.le_succ k)).trans (h k).le).trans (by
          simpa [A] using ENNReal.ofReal_le_ofReal hM)⟩
      refine ⟨⊤, WithTop.tendsto_nhds_top_iff p |>.mpr ?_⟩
      intro b
      obtain ⟨k, hk⟩ := eventually_atTop.mp ((WithTop.tendsto_nhds_top_iff z).mp hz b)
      filter_upwards [(hA.continuousWithinAt : ContinuousWithinAt A (Iio t) t)
        (Ioi_mem_nhds (h k))] with s hs
      by_cases he : ∃ n, A s < J (n + 1)
      · dsimp only [p]
        rw [dite_eq_left he]
        apply hk
        by_contra! hlt
        exact (not_lt_of_ge ((hJ (by omega)).trans hs.le)) (Nat.find_spec he)
      · simp [p, he]

end BGW.Probability.JumpHold
