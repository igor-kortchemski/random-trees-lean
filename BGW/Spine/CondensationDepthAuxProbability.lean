/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.CondensationTree
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import BGW.LocallyFinite.NongenericLocation
import BGW.LocallyFinite.NongenericAttachedForestAuxProgeny

/-!
# Probability helpers for condensation depth

Capped cylinders form a measurable open pi-system. Finite unions therefore inherit local
convergence, and the mass of a countable union of open cylinders is approximated from below by
finite subfamilies. The remaining helpers derive maximum-degree growth and fixed-index tightness
from the convergence of first-maximum index atoms.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
open BGW
open BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning
  (finiteTreeEvent measurableSet_finiteTreeEvent toLocallyFinite_mem_finiteTreeEvent_iff)
open BGW.StableTrees.Attraction (sizeGeEvent)
open BGW.Probability.WordStatistics (incrementLaw)
open BGW.Probability.RandomWalk
open BGW.Analysis.RegularVariation

namespace BGW.Spine.CondensationDepthAuxProbability

private theorem capped_atom (a : ℕ∞) (K : ℕ) :
    {x | min x ((K : ℕ∞) + 1) = min a ((K : ℕ∞) + 1)} =
      if a ≤ (K : ℕ∞) then {a} else Set.Ioi (K : ℕ∞) := by
  ext x
  split_ifs with ha
  · have ha' : a ≤ (K : ℕ∞) + 1 := ha.trans (by exact_mod_cast Nat.le_succ K)
    rw [min_eq_left ha']
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      by_cases hx : x ≤ (K : ℕ∞) + 1
      · rwa [min_eq_left hx] at h
      · rw [min_eq_right (le_of_not_ge hx)] at h
        have hlt : a < (K : ℕ∞) + 1 := lt_of_le_of_lt ha (by
          exact ENat.natCast_lt_add_one_iff.mpr le_rfl)
        rw [← h] at hlt
        exact (lt_irrefl _ hlt).elim
    · rintro rfl
      exact min_eq_left ha'
  · have ha' : (K : ℕ∞) + 1 ≤ a := by
      exact ENat.natCast_add_one_le_iff.mpr (lt_of_not_ge ha)
    rw [min_eq_right ha']
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hx : (K : ℕ∞) + 1 ≤ x
      · exact ENat.natCast_add_one_le_iff.mp hx
      · have hx' : x ≤ (K : ℕ∞) + 1 := le_of_not_ge hx
        rw [min_eq_left hx'] at h
        rw [h] at hx
        exact (hx le_rfl).elim
    · intro hx
      have hx' : (K : ℕ∞) + 1 ≤ x := ENat.natCast_add_one_le_iff.mpr hx
      exact min_eq_right hx'

private theorem isOpen_capped_atom (a : ℕ∞) (K : ℕ) :
    IsOpen {x | min x ((K : ℕ∞) + 1) = min a ((K : ℕ∞) + 1)} := by
  rw [capped_atom]
  split_ifs with ha
  · exact ENat.isOpen_singleton (ne_top_of_le_ne_top (ENat.natCast_ne_top K) ha)
  · exact isOpen_Ioi

private theorem measurableSet_capped_atom (a : ℕ∞) (K : ℕ) :
    MeasurableSet {x | min x ((K : ℕ∞) + 1) = min a ((K : ℕ∞) + 1)} := by
  rw [capped_atom]
  split_ifs
  · exact (Set.to_countable _).measurableSet
  · exact (Set.to_countable _).measurableSet

/-- Capped cylinders are open in the coordinatewise topology. -/
theorem isOpen_cappedCylinder (A : Finset Address) (a : Address → ℕ∞) (C : Address → ℕ) :
    IsOpen (Extended.cappedCylinder A a C) := by
  rw [show Extended.cappedCylinder A a C = ⋂ u ∈ A,
      (fun T : Extended.Tree => T.val u) ⁻¹'
        {x | min x ((C u : ℕ∞) + 1) = min (a u) ((C u : ℕ∞) + 1)} by
    ext T
    simp [Extended.cappedCylinder]]
  exact isOpen_biInter_finset fun u _ =>
    (isOpen_capped_atom (a u) (C u)).preimage (Extended.continuous_offspring u)

/-- Capped cylinders are measurable. -/
theorem measurableSet_cappedCylinder (A : Finset Address) (a : Address → ℕ∞) (C : Address → ℕ) :
    MeasurableSet (Extended.cappedCylinder A a C) := by
  rw [show Extended.cappedCylinder A a C = ⋂ u ∈ A,
      (fun T : Extended.Tree => T.val u) ⁻¹'
        {x | min x ((C u : ℕ∞) + 1) = min (a u) ((C u : ℕ∞) + 1)} by
    ext T
    simp [Extended.cappedCylinder]]
  exact MeasurableSet.biInter A.countable_toSet fun u _ =>
    (measurableSet_capped_atom (a u) (C u)).preimage
      ((measurable_pi_apply u).comp measurable_subtype_coe)

private theorem truncate_eq_of_truncate_eq {x y k K : ℕ∞} (hk : k ≤ K)
    (h : min x K = min y K) : min x k = min y k := by
  have h' := congrArg (fun z : ℕ∞ => min z k) h
  simpa only [min_assoc, min_eq_right hk] using h'

private theorem cappedCylinder_inter_nonempty {A B : Finset Address}
    {a b : Address → ℕ∞} {C D : Address → ℕ}
    (hne : (Extended.cappedCylinder A a C ∩ Extended.cappedCylinder B b D).Nonempty) :
    ∃ (E : Finset Address) (c : Address → ℕ∞) (F : Address → ℕ),
      Extended.cappedCylinder A a C ∩ Extended.cappedCylinder B b D =
        Extended.cappedCylinder E c F := by
  classical
  obtain ⟨S, hS⟩ := hne
  let C' : Address → ℕ := fun u => if u ∈ A then C u else 0
  let D' : Address → ℕ := fun u => if u ∈ B then D u else 0
  let F : Address → ℕ := fun u => max (C' u) (D' u)
  refine ⟨A ∪ B, S.val, F, ?_⟩
  ext T
  constructor
  · rintro ⟨hT₁, hT₂⟩ u hu
    rcases Finset.mem_union.mp hu with huA | huB
    · have h₁ : min (T.val u) ((C u : ℕ∞) + 1) = min (S.val u) ((C u : ℕ∞) + 1) :=
        (hT₁ u huA).trans (hS.1 u huA).symm
      by_cases huB' : u ∈ B
      · have h₂ : min (T.val u) ((D u : ℕ∞) + 1) = min (S.val u) ((D u : ℕ∞) + 1) :=
          (hT₂ u huB').trans (hS.2 u huB').symm
        rcases max_choice (C' u) (D' u) with hm | hm <;>
          simp only [F, C', D', huA, huB', ite_true, hm]
        · exact h₁
        · exact h₂
      · simpa only [F, C', D', huA, huB', ite_true, ite_false,
          max_eq_left (Nat.zero_le _)] using h₁
    · have h₂ : min (T.val u) ((D u : ℕ∞) + 1) = min (S.val u) ((D u : ℕ∞) + 1) :=
        (hT₂ u huB).trans (hS.2 u huB).symm
      by_cases huA' : u ∈ A
      · have h₁ : min (T.val u) ((C u : ℕ∞) + 1) = min (S.val u) ((C u : ℕ∞) + 1) :=
          (hT₁ u huA').trans (hS.1 u huA').symm
        rcases max_choice (C' u) (D' u) with hm | hm <;>
          simp only [F, C', D', huA', huB, ite_true, hm]
        · exact h₁
        · exact h₂
      · simpa only [F, C', D', huA', huB, ite_true, ite_false,
          max_eq_right (Nat.zero_le _)] using h₂
  · intro hT
    constructor
    · intro u hu
      have hCK : (C u : ℕ∞) + 1 ≤ (F u : ℕ∞) + 1 := by
        have hle : C u ≤ F u := by simp [F, C', hu]
        exact_mod_cast Nat.add_le_add_right hle 1
      exact (truncate_eq_of_truncate_eq hCK (hT u (Finset.mem_union_left B hu))).trans
        (hS.1 u hu)
    · intro u hu
      have hDK : (D u : ℕ∞) + 1 ≤ (F u : ℕ∞) + 1 := by
        have hle : D u ≤ F u := by simp [F, D', hu]
        exact_mod_cast Nat.add_le_add_right hle 1
      exact (truncate_eq_of_truncate_eq hDK (hT u (Finset.mem_union_right A hu))).trans
        (hS.2 u hu)

/-- The capped cylinders form a pi-system. -/
theorem isPiSystem_cappedCylinder :
    IsPiSystem {s : Set Extended.Tree | ∃ A a C, s = Extended.cappedCylinder A a C} := by
  rintro _ ⟨A, a, C, rfl⟩ _ ⟨B, b, D, rfl⟩ hne
  obtain ⟨E, c, F, hE⟩ := cappedCylinder_inter_nonempty hne
  exact ⟨E, c, F, hE⟩

/-- Local convergence on capped cylinders passes to every finite union. -/
theorem tendsto_biUnion_cappedCylinder {ι : Type*} {l : Filter ι}
    (P : ι → Measure Extended.Tree) (Q : Measure Extended.Tree)
    [IsFiniteMeasure Q] [∀ i, IsFiniteMeasure (P i)]
    (hcyl : ∀ A a C, Tendsto (fun i => (P i).real (Extended.cappedCylinder A a C)) l
      (𝓝 (Q.real (Extended.cappedCylinder A a C))))
    (t : Finset (Set Extended.Tree))
    (ht : ∀ s ∈ t, ∃ A a C, s = Extended.cappedCylinder A a C) :
    Tendsto (fun i => (P i).real (⋃ s ∈ t, s)) l (𝓝 (Q.real (⋃ s ∈ t, s))) := by
  apply isPiSystem_cappedCylinder.tendsto_measureReal_biUnion ht
    (hν := fun _ _ => measure_ne_top _ _) (hμ := fun _ _ _ => measure_ne_top _ _)
  · rintro s ⟨A, a, C, rfl⟩
    exact measurableSet_cappedCylinder A a C
  · rintro s ⟨A, a, C, rfl⟩
    exact hcyl A a C

/-- A countable union of open sets is approximated from below in real mass by finite subfamilies. -/
theorem exists_finset_biUnion_real_gt {ι Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [SecondCountableTopology Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : ι → Set Ω) (hs : ∀ i, IsOpen (s i))
    {r : ℝ} (hr : r < P.real (⋃ i, s i)) :
    ∃ t : Finset ι, r < P.real (⋃ i ∈ t, s i) := by
  classical
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable s hs
  by_cases hTe : T.Nonempty
  · obtain ⟨f, hf⟩ := hTc.exists_eq_range hTe
    let V : ℕ → Set Ω := fun N => ⋃ n ∈ Finset.range N, s (f n)
    have hmono : Monotone V := by
      intro N M hNM x hx
      simp only [V, Set.mem_iUnion, Finset.mem_range] at hx ⊢
      obtain ⟨n, hn, hx⟩ := hx
      exact ⟨n, by omega, hx⟩
    have hV : (⋃ N, V N) = ⋃ i, s i := by
      rw [← hT, hf]
      ext x
      simp only [Set.mem_iUnion, V, Finset.mem_range]
      constructor
      · rintro ⟨N, n, _, hx⟩
        exact ⟨f n, ⟨n, rfl⟩, hx⟩
      · rintro ⟨_, ⟨n, rfl⟩, hx⟩
        exact ⟨n + 1, n, Nat.lt_succ_self n, hx⟩
    have htend : Tendsto (fun N => P.real (V N)) atTop (𝓝 (P.real (⋃ i, s i))) := by
      rw [← hV]
      apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mpr
      exact tendsto_measure_iUnion_atTop hmono
    obtain ⟨N, hN⟩ := (htend.eventually (eventually_gt_nhds hr)).exists
    refine ⟨(Finset.range N).image f, ?_⟩
    simpa [V] using hN
  · have hTempty : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hTe
    rw [hTempty] at hT
    simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty] at hT
    rw [← hT] at hr
    refine ⟨∅, ?_⟩
    simpa using hr

/-- Real offspring mean, including the totalized Bochner integral convention. -/
theorem mean_eq_toReal (μ : Measure ℕ) :
    (∫ k, (k : ℝ) ∂μ) = (offspringMean μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun k => Nat.cast_nonneg k)
    (measurable_of_countable _).aestronglyMeasurable]
  simp [offspringMean]

/-- The conditioned law has mass at most one, including at null sizes. -/
theorem cond_mass_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) (s : Set Tree) :
    ((bienaymeLaw μ)[|sizeEvent n]).real s ≤ 1 :=
  measureReal_le_one

/-- The size-conditioned tree is finite almost everywhere, even at null sizes. -/
theorem ae_cond_finite (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ T ∂((bienaymeLaw μ)[|sizeEvent n]), ∃ t : PlaneTree, t.toLocallyFinite = T :=
  (ae_cond_mem (μ := bienaymeLaw μ) (measurableSet_sizeEvent n)).mono
    fun T hT => (exists_toLocallyFinite_iff T).mpr hT.1

/-- Fixed degree thresholds are eventually exceeded with probability tending to one. -/
theorem small_max_mass_tendsto {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) (M : ℕ) :
    Tendsto (fun n => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t => t.maxDegree ≤ M)) atTop (𝓝 0) := by
  let γ := 1 - ∫ k, (k : ℝ) ∂μ
  have hγ : 0 < γ := sub_pos.mpr h.mean_lt_one
  have hmean : ∫ k, (k : ℝ) ∂μ = 1 - γ := by dsimp [γ]; ring
  have hlarge : ∀ᶠ n : ℕ in atTop, (4 * (M : ℝ) + 1) ≤ γ * n :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hγ).eventually_ge_atTop _
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    (nongeneric_maxDegree_div_tendsto h hmean (ε := 1 / 2) (by norm_num))
  filter_upwards [hlarge] with n hn
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro T ⟨t, ht, htM⟩
  refine ⟨t, ht, ?_⟩
  have hden : 0 < γ * (n : ℝ) := by linarith
  have htM' : (t.maxDegree : ℝ) ≤ M := by exact_mod_cast htM
  have hdiv : (t.maxDegree : ℝ) / (γ * (n : ℝ)) < 1 / 2 :=
    (div_lt_iff₀ hden).2 (by linarith)
  have hneg : (1 / 2 : ℝ) < -((t.maxDegree : ℝ) / (γ * (n : ℝ)) - 1) := by linarith
  exact hneg.trans_le (neg_le_abs _)

private theorem first_index_le_mass {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (n J : ℕ) :
    ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t => firstMaxIndex t.degrees < J) =
      ∑ j ∈ Finset.range J, ((bienaymeLaw μ)[|sizeEvent n]).real
        (finiteTreeEvent fun t => firstMaxIndex t.degrees = j) := by
  let E (j : ℕ) := finiteTreeEvent fun t => firstMaxIndex t.degrees = j
  have hE : finiteTreeEvent (fun t => firstMaxIndex t.degrees < J) =
      ⋃ j ∈ Finset.range J, E j := by
    ext T
    simp only [Set.mem_iUnion, Finset.mem_range, E]
    constructor
    · rintro ⟨t, ht, hj⟩
      exact ⟨_, hj, t, ht, rfl⟩
    · rintro ⟨j, hj, t, ht, rfl⟩
      exact ⟨t, ht, hj⟩
  rw [hE, measureReal_biUnion_finset]
  · intro j hj k hk hjk
    change Disjoint (E j) (E k)
    rw [Set.disjoint_left]
    rintro T ⟨t, rfl, ht⟩ hk'
    exact hjk (ht.symm.trans ((toLocallyFinite_mem_finiteTreeEvent_iff _ t).mp hk'))
  · exact fun _ _ => measurableSet_finiteTreeEvent _

/-- The first-maximum index atoms are tight: their sum is the mean deficit times the mean progeny.
-/
theorem eventually_first_index_tail_lt {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J ≥ K, ∀ᶠ n : ℕ in atTop, ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t => J < firstMaxIndex t.degrees) < ε := by
  let γ := 1 - ∫ k, (k : ℝ) ∂μ
  have hγ : 0 < γ := sub_pos.mpr h.mean_lt_one
  have hmean : ∫ k, (k : ℝ) ∂μ = 1 - γ := by dsimp [γ]; ring
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  obtain ⟨hint, hstep⟩ := BGW.LocallyFinite.NongenericAttachedForest.increment_integrable_mean h hmean
  obtain ⟨_, hL⟩ := h.exists_isLocalRegVaryStepLaw
  have htail (j : ℕ) := BGW.LocallyFinite.NongenericAttachedForest.survivalTail_eq_sizeGe (μ := μ) j
  have hsum : HasSum (fun j => γ * (bienaymeLaw μ).real (sizeGeEvent (j + 1))) 1 := by
    simp_rw [← htail]
    have hs := summable_survivalTail_add_one (incrementLaw μ) hγ hint hstep hL.skipFree
    have he := (hs.hasSum.mul_left γ)
    change HasSum _ (γ * expectedHittingTime (incrementLaw μ)) at he
    rwa [expectedHittingTime_eq_inv (incrementLaw μ) hγ hint hstep hL.skipFree,
      mul_inv_cancel₀ hγ.ne'] at he
  have hpartial := hsum.tendsto_sum_nat
  have hnear : 1 - ε < 1 := by linarith
  obtain ⟨J, hJ⟩ := (hpartial.eventually (eventually_gt_nhds hnear)).exists
  refine ⟨max J K, le_max_right J K, ?_⟩
  have hc := tendsto_finsetSum (Finset.range J) fun j _ => nongeneric_firstMaxIndex_limit h hmean j
  filter_upwards [hc.eventually (eventually_gt_nhds hJ)] with n hn
  rw [← first_index_le_mass] at hn
  let P := (bienaymeLaw μ)[|sizeEvent n]
  let A := finiteTreeEvent fun t => firstMaxIndex t.degrees < J
  let B := finiteTreeEvent fun t => max J K < firstMaxIndex t.degrees
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro T ⟨t, rfl, ht⟩ ht'
    have hj := (toLocallyFinite_mem_finiteTreeEvent_iff
      (fun t => max J K < firstMaxIndex t.degrees) t).mp ht'
    have hle : J ≤ max J K := le_max_left _ _
    omega
  have hab := cond_mass_le_one μ n (A ∪ B)
  rw [measureReal_union hdis (measurableSet_finiteTreeEvent _)] at hab
  change 1 - ε < P.real A at hn
  change P.real B < ε
  linarith

end BGW.Spine.CondensationDepthAuxProbability
