/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import BGW.Probability.PoissonCharacterizationBasic

/-! Private finite-graph measurability helpers for the Cayley cut compensator. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace BGW.Fragmentation.CayleyCutCompensatorAux

/-- Reachability by a walk of exactly the displayed number of edges. -/
private def BoundedReachable {V : Type*} (r : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, r u w ∧ BoundedReachable r k w v

/-- Graph reachability is the existential over bounded reachability. -/
private theorem reachable_iff_exists_boundedReachable {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.Reachable u v ↔ ∃ k, BoundedReachable G.Adj k u v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨0, rfl⟩
    | cons huv _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, huv, hk⟩
  · rintro ⟨k, hk⟩
    induction k generalizing u with
    | zero =>
      change u = v at hk
      subst v
      exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      obtain ⟨w, huw, hwv⟩ := hk
      exact (SimpleGraph.Adj.reachable huw).trans (ih (u := w) hwv)

/-- Bounded reachability is measurable when every adjacency predicate is measurable. -/
private theorem measurable_boundedReachable {Ω V : Type*} [MeasurableSpace Ω] [Countable V]
    (r : Ω → V → V → Prop) (hr : ∀ u v, Measurable fun ω => r ω u v) :
    ∀ k u v, Measurable fun ω => BoundedReachable (r ω) k u v := by
  intro k
  induction k with
  | zero =>
    intro u v
    exact measurable_const
  | succ k ih =>
    intro u v
    exact Measurable.exists fun w => (hr u w).and (ih w v)

/-- Reachability in a varying graph is measurable on a countable vertex type. -/
theorem measurable_reachable {Ω V : Type*} [MeasurableSpace Ω] [Countable V]
    (G : Ω → SimpleGraph V) (hG : ∀ u v, Measurable fun ω => (G ω).Adj u v) (u v : V) :
    Measurable fun ω => (G ω).Reachable u v := by
  have heq : (fun ω => (G ω).Reachable u v) =
      fun ω => ∃ k, BoundedReachable (G ω).Adj k u v := by
    funext ω
    exact propext (reachable_iff_exists_boundedReachable (G ω) u v)
  rw [heq]
  exact Measurable.exists fun k => measurable_boundedReachable (fun ω => (G ω).Adj) hG k u v


/-- A clock revealed by a point-measure history. Unrevealed labels receive the sentinel `t + 1`.
For general measures the branch is only a restricted first-moment construction: an infinite
integral becomes zero through `toNNReal`. The unit-Dirac fixture below guarantees recovery of a
single revealed clock. The mark restriction excludes other labels. -/
noncomputable def revealedClock {M : Type*} [MeasurableSpace M]
    (t : ℝ≥0) (e : M) (μ : Measure (ℝ≥0 × M)) : ℝ≥0 :=
  if μ (Iic t ×ˢ {e}) = 0 then t + 1 else
    (∫⁻ r, (r : ℝ≥0∞) ∂((μ.restrict (Iic t ×ˢ {e})).map Prod.fst)).toNNReal

/-- The revealed clock depends measurably on the whole cut point measure. -/
theorem measurable_revealedClock {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    (t : ℝ≥0) (e : M) : Measurable (revealedClock t e) := by
  have hA : MeasurableSet (Iic t ×ˢ ({e} : Set M)) :=
    measurableSet_Iic.prod (measurableSet_singleton e)
  have hzero : MeasurableSet {μ : Measure (ℝ≥0 × M) | μ (Iic t ×ˢ {e}) = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe hA) measurable_const
  apply Measurable.ite hzero measurable_const
  have hrestr : Measurable fun μ : Measure (ℝ≥0 × M) => μ.restrict (Iic t ×ˢ {e}) :=
    BGW.Probability.measurable_restrict_pointMeasure measurable_id hA
  have hmap : Measurable fun μ : Measure (ℝ≥0 × M) =>
      (μ.restrict (Iic t ×ˢ {e})).map Prod.fst :=
    (Measure.measurable_map Prod.fst measurable_fst).comp hrestr
  exact ((Measure.measurable_lintegral (by fun_prop)).comp hmap).ennreal_toNNReal


/-- Restricting a point measure to its time-`t` history does not change any revealed clock. -/
theorem revealedClock_restrict_history {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    (t : ℝ≥0) (e : M) (μ : Measure (ℝ≥0 × M)) :
    revealedClock t e (μ.restrict (Iic t ×ˢ univ)) = revealedClock t e μ := by
  have hB : MeasurableSet (Iic t ×ˢ ({e} : Set M)) :=
    measurableSet_Iic.prod (measurableSet_singleton e)
  have hU : MeasurableSet (Iic t ×ˢ (univ : Set M)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  have hsub : Iic t ×ˢ ({e} : Set M) ⊆ Iic t ×ˢ (univ : Set M) :=
    prod_mono Subset.rfl (subset_univ _)
  have hre : (μ.restrict (Iic t ×ˢ univ)).restrict (Iic t ×ˢ {e}) =
      μ.restrict (Iic t ×ˢ {e}) :=
    Measure.restrict_restrict_of_subset hsub
  simp only [revealedClock, Measure.restrict_apply' hU, inter_eq_left.mpr hsub, hre]

/-- A finite sum of marked Dirac masses has only one possible contribution at each mark. -/
private theorem sum_dirac_pair {M : Type*} [Fintype M] [MeasurableSpace M]
    (τ : M → ℝ≥0) (B : Set (ℝ≥0 × M)) (e : M) (hB : MeasurableSet B)
    (hBe : ∀ p ∈ B, p.2 = e) :
    (∑ k : M, Measure.dirac (τ k, k)) B =
      (by classical exact if (τ e, e) ∈ B then 1 else 0) := by
  classical
  rw [← Measure.sum_fintype, Measure.sum_apply _ hB, tsum_fintype]
  simp only [Measure.dirac_apply' _ hB, Set.indicator_apply]
  by_cases h : (τ e, e) ∈ B
  · rw [ite_eq_left h, Finset.sum_eq_single e]
    · simp [h]
    · intro b _ hb
      have hn : (τ b, b) ∉ B := fun hmem => hb (hBe _ hmem)
      simp [hn]
    · simp
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro b _
    by_cases hb : b = e
    · subst b
      simp [h]
    · have hn : (τ b, b) ∉ B := fun hmem => hb (hBe _ hmem)
      simp [hn]

/-- On a finite family of unit point masses, revelation returns the clock at most `t` and the
sentinel `t + 1` otherwise. -/
theorem revealedClock_sum_dirac {M : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (t : ℝ≥0) (e : M) (τ : M → ℝ≥0) :
    revealedClock t e (∑ k : M, Measure.dirac (τ k, k)) =
      if τ e ≤ t then τ e else t + 1 := by
  classical
  have hB : MeasurableSet (Iic t ×ˢ ({e} : Set M)) :=
    measurableSet_Iic.prod (measurableSet_singleton e)
  have hmass : (∑ k : M, Measure.dirac (τ k, k)) (Iic t ×ˢ {e}) =
      if τ e ≤ t then 1 else 0 := by
    rw [sum_dirac_pair τ _ e hB (fun p hp => by simpa using hp.2)]
    by_cases h : τ e ≤ t <;> simp [h]
  have hmap : (((∑ k : M, Measure.dirac (τ k, k)).restrict
      (Iic t ×ˢ {e})).map Prod.fst) = if τ e ≤ t then Measure.dirac (τ e) else 0 := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply' hB]
    rw [sum_dirac_pair τ _ e ((measurable_fst hA).inter hB)
      (fun p hp => by simpa using hp.2.2)]
    by_cases h : τ e ≤ t
    · by_cases hmem : τ e ∈ A <;>
        simp [h, hmem, Measure.dirac_apply' _ hA]
    · simp [h]
  by_cases h : τ e ≤ t
  · simp [revealedClock, hmass, h, hmap]
  · simp [revealedClock, hmass, h]

end BGW.Fragmentation.CayleyCutCompensatorAux
