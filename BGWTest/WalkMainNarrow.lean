/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkPrefix
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkTerminal
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkMain
import BGWTest.WalkMainFixtures

import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.WalkLattice
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeEvents
import BGW.LocallyFinite.SizeConditioning

/-!
# Narrow test for whole arbitrary-mark bridge and tree-walk convergence

Exact finite-word, junk-time, asymptotic, leaf-replay, null-mark, and oscillation fixtures.
-/

namespace BGWTest.MarkedBridgeWalkNarrow

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.DiscreteForest
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.Vervaat.Cyclic
open BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal
open BGW.StableTrees.LeafConditioning.LeafLimits.BridgeTerminal
open BGWTest.WalkMainFixtures
open scoped ENNReal NNReal Topology

noncomputable section

example :
    Tendsto (fun k => (aBridgeLaw acceptanceBinaryPMF {0, 2} (2 * k + 1)).map
      (Skorokhod.restrict (show (1 / 2 : ℝ) ≤ 1 by norm_num) ∘
        aBridgeWalkPath {0, 2} (norming (stepLaw acceptanceBinaryPMF) 2) (2 * k + 1))) atTop
      (𝓝 ((stableBridgeLaw 2).map
        (Skorokhod.restrict (show (1 / 2 : ℝ) ≤ 1 by norm_num)))) :=
  aBridge_prefix_tendsto acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptance_real_attraction acceptanceOdd_tendsto acceptance_full_admissible_odd
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
example :
    Tendsto (fun k => (aBridgeLaw acceptanceBinaryPMF {0, 2} (2 * k + 1)).map
      (aBridgeWalkPath {0, 2} (norming (stepLaw acceptanceBinaryPMF) 2) (2 * k + 1)))
      atTop (𝓝 (stableBridgeLaw 2)) :=
  tendsto_aBridgeWalkPath acceptanceBinary_critical acceptanceBinary_nondegenerate
    (fun _ => Or.inl (Set.finite_insert.mpr (Set.finite_singleton 2)))
    acceptance_real_attraction acceptanceOdd_tendsto acceptance_full_admissible_odd
example :
    Tendsto (fun k => (zetaATreeLaw acceptanceBinaryPMF {0, 2} (2 * k + 1)).map
      (fun τ => rescaledLuka (treeSize τ)
        ((norming (stepLaw acceptanceBinaryPMF) 2) (treeSize τ)) τ))
      atTop (𝓝 (levyExcLaw 2)) :=
  tendsto_zetaATreeLaw_rescaledLuka acceptanceBinary_critical acceptanceBinary_nondegenerate
    (fun _ => Or.inl (Set.finite_insert.mpr (Set.finite_singleton 2)))
    acceptance_real_attraction acceptanceOdd_tendsto acceptance_full_admissible_odd
example (n : ℕ) :
    zetaATreeLaw acceptanceBinaryPMF {0, 2} n = exactTreeLaw acceptanceBinaryPMF n :=
  full_marks_law_eq acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_full_mass
example {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (aBridgeLaw acceptanceBinaryPMF {2} (k + 1) : Measure (ℕ → ℕ)).real
      {ω | ε * (norming (stepLaw acceptanceBinaryPMF) 2) (aMarkTime {2} (k + 1) ω) <
        (ω (aMarkTime {2} (k + 1) ω - 1) : ℝ)}) atTop (𝓝 0) :=
  tendsto_aBridge_lastMark_small acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptance_real_attraction acceptancePartial_tendsto
    (fun k => acceptance_partial_admissible (Nat.succ_pos k)) hε
example (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j < 1)
    (hlim : Tendsto a atTop (𝓝 1)) (hr : (1 / 2 : ℝ) ≤ 1) :
    ∀ η > 0, Tendsto (fun j => limsup (fun k =>
      (aBridgeLaw acceptanceBinaryPMF {2} (k + 1) : Measure (ℕ → ℕ)).real
        {ω | η < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // a j ≤ (s : ℝ)},
          dist (aBridgeWalkPath {2} (norming (stepLaw acceptanceBinaryPMF) 2) (k + 1) ω s)
            (aBridgeWalkPath {2} (norming (stepLaw acceptanceBinaryPMF) 2) (k + 1) ω
              ⟨a j, ha0 j, (ha1 j).le⟩)}) atTop) atTop (𝓝 0) := by
  have hpre := aBridge_prefix_tendsto acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptance_real_attraction acceptancePartial_tendsto
    (fun k => acceptance_partial_admissible (Nat.succ_pos k))
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  exact aBridge_terminal_oscillation acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptance_real_attraction acceptancePartial_tendsto
    (fun k => acceptance_partial_admissible (Nat.succ_pos k)) hr hpre ha0 ha1 hlim
example {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun k => (aBridgeLaw acceptanceBinaryPMF {2} (k + 1)).map
      (Skorokhod.restrict ha1.le ∘ aBridgeWalkPath {2}
        (norming (stepLaw acceptanceBinaryPMF) 2) (k + 1))) atTop
      (𝓝 ((stableBridgeLaw 2).map (Skorokhod.restrict ha1.le))) :=
  aBridge_prefix_tendsto acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptance_real_attraction acceptancePartial_tendsto
    (fun k => acceptance_partial_admissible (Nat.succ_pos k)) ha0 ha1
example :
    Tendsto (fun k => (aBridgeLaw acceptanceBinaryPMF {2} (k + 1)).map
      (aBridgeWalkPath {2} (norming (stepLaw acceptanceBinaryPMF) 2) (k + 1)))
      atTop (𝓝 (stableBridgeLaw 2)) :=
  tendsto_aBridgeWalkPath acceptanceBinary_critical acceptanceBinary_nondegenerate
    (fun _ => Or.inl (Set.finite_singleton 2)) acceptance_real_attraction
    acceptancePartial_tendsto (fun k => acceptance_partial_admissible (Nat.succ_pos k))
example :
    Tendsto (fun k => (zetaATreeLaw acceptanceBinaryPMF {2} (k + 1)).map
      (fun τ => rescaledLuka (treeSize τ)
        ((norming (stepLaw acceptanceBinaryPMF) 2) (treeSize τ)) τ))
      atTop (𝓝 (levyExcLaw 2)) :=
  tendsto_zetaATreeLaw_rescaledLuka acceptanceBinary_critical acceptanceBinary_nondegenerate
    (fun _ => Or.inl (Set.finite_singleton 2)) acceptance_real_attraction
    acceptancePartial_tendsto (fun k => acceptance_partial_admissible (Nat.succ_pos k))
-- The canonical binary norming for the explicit oscillation fixture.
/-- The canonical binary norming, identified with `norming` in the shared D-5 fixture. -/
private noncomputable def acceptanceBinaryB (t : ℕ) : ℝ := Real.sqrt ((t : ℝ) / 2)
/-- The oscillation parameter giving `8 / η = 1 / √2`. -/
private noncomputable def acceptanceBinaryEta : ℝ := 8 * Real.sqrt 2
private theorem acceptanceBinary_left_norming_eq :
    8 / acceptanceBinaryEta = acceptanceBinaryB 1 := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [acceptanceBinaryEta, acceptanceBinaryB]
  norm_num only [Nat.cast_one]
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  field_simp [hsqrt.ne']
/-- The norming premise holds at every time in the tail required at `n = 1`. -/
private theorem acceptanceBinary_norming (t : ℕ) (ht : 1 ≤ t) :
    8 / acceptanceBinaryEta ≤ acceptanceBinaryB t := by
  rw [acceptanceBinary_left_norming_eq, acceptanceBinaryB, acceptanceBinaryB]
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (by norm_num)
private theorem acceptanceBinary_window_three :
    8 / acceptanceBinaryEta ≤ acceptanceBinaryB 3 ∧
      acceptanceBinaryB 3 < 16 / acceptanceBinaryEta := by
  refine ⟨acceptanceBinary_norming 3 (by norm_num), ?_⟩
  have hleft : 16 / acceptanceBinaryEta = 2 * acceptanceBinaryB 1 := by
    calc 16 / acceptanceBinaryEta = 2 * (8 / acceptanceBinaryEta) := by ring
      _ = 2 * acceptanceBinaryB 1 := by rw [acceptanceBinary_left_norming_eq]
  rw [hleft, acceptanceBinaryB, acceptanceBinaryB]
  have hs : 2 * Real.sqrt ((1 : ℕ) / (2 : ℝ)) = Real.sqrt 2 := by
    have hfour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num only [Nat.cast_one]
    calc 2 * Real.sqrt (1 / (2 : ℝ)) = Real.sqrt 4 * Real.sqrt (1 / 2) := by rw [hfour]
      _ = Real.sqrt (4 * (1 / 2)) := (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt 2 := by norm_num
  rw [hs]
  apply Real.sqrt_lt_sqrt (by positivity)
  norm_num
private theorem acceptanceBinary_final_three :
    acceptanceBinaryEta * acceptanceBinaryB 3 / 8 < 2 := by
  rw [acceptanceBinaryEta, acceptanceBinaryB]
  norm_num only [Nat.cast_ofNat]
  have he : 8 * Real.sqrt 2 * Real.sqrt ((3 : ℝ) / 2) / 8 = Real.sqrt 3 := by
    rw [show 8 * Real.sqrt 2 * Real.sqrt ((3 : ℝ) / 2) / 8 =
      Real.sqrt 2 * Real.sqrt ((3 : ℝ) / 2) by ring]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [he]
  have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    (show (3 : ℝ) < 4 by norm_num)
  have hfour : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [hfour] at h
private theorem acceptance_ae_binary :
    ∀ᵐ ω ∂iidWalk acceptanceBinaryPMF, ∀ i, ω i = 0 ∨ ω i = 2 := by
  rw [ae_all_iff]
  intro i
  have hm : Measurable (fun ω : ℕ → ℕ => ω i) := measurable_pi_apply i
  apply (ae_map_iff hm.aemeasurable
    (MeasurableSet.of_discrete (s := {j : ℕ | j = 0 ∨ j = 2}))).mp
  change ∀ᵐ j ∂(Measure.infinitePi fun _ : ℕ => acceptanceBinaryPMF.toMeasure).map
    (fun ω => ω i), j = 0 ∨ j = 2
  rw [Measure.infinitePi_map_eval, ae_iff]
  apply (PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete)).2
  refine Set.disjoint_left.2 ?_
  intro j hj hbad
  change ¬ (j = 0 ∨ j = 2) at hbad
  exact (PMF.mem_support_iff _ _).mp hj
    (by simp [acceptanceBinaryPMF_apply, (not_or.mp hbad).1, (not_or.mp hbad).2])
private theorem acceptance_walkSum_binary' {ω : ℕ → ℕ}
    (hω : ∀ i, ω i = 0 ∨ ω i = 2) (k : ℕ) :
    walkSum ω k = 2 * (walkACount {2} ω k : ℤ) - k := by
  induction k with
  | zero => simp [walkSum, walkACount]
  | succ k ih =>
    rcases hω k with h | h <;>
      simp only [walkSum, Finset.sum_range_succ, walkACount_succ, h,
        Set.mem_singleton_iff, Nat.reduceEqDiff, ite_false, ite_true, Nat.cast_succ,
        Nat.cast_zero, add_zero] at * <;> omega
private theorem acceptance_walkACount_five (ω : ℕ → ℕ) :
    walkACount {2} ω 5 =
      (((((if ω 0 = 2 then 1 else 0) + (if ω 1 = 2 then 1 else 0)) +
        (if ω 2 = 2 then 1 else 0)) + (if ω 3 = 2 then 1 else 0)) +
          (if ω 4 = 2 then 1 else 0)) := by
  rw [walkACount_succ, walkACount_succ, walkACount_succ, walkACount_succ,
    walkACount_succ]
  simp [walkACount]
private theorem acceptance_walkACount_four (ω : ℕ → ℕ) :
    walkACount {2} ω 4 =
      (((if ω 0 = 2 then 1 else 0) + (if ω 1 = 2 then 1 else 0)) +
        (if ω 2 = 2 then 1 else 0)) + (if ω 3 = 2 then 1 else 0) := by
  rw [walkACount_succ, walkACount_succ, walkACount_succ, walkACount_succ]
  simp [walkACount]
/-- On every positive partial-mark bridge, the final marked offspring value is two. -/
private theorem acceptance_partial_final_offspring {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂(aBridgeLaw acceptanceBinaryPMF {2} n : Measure (ℕ → ℕ)),
      ω (aMarkTime {2} n ω - 1) = 2 := by
  rw [coe_aBridgeLaw hn (acceptance_partial_admissible hn)]
  filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark {2} n)] with ω hω
  obtain ⟨k, hk, -⟩ := hω
  rw [aMarkTime_eq hk]
  have hkpos : 0 < k := by
    by_contra hk0
    have hzero : k = 0 := by omega
    have hn0 : n = 0 := by simpa [hzero, walkACount] using hk.1.symm
    omega
  have hprev := hk.2 (k - 1) (by omega)
  have hsucc := walkACount_succ {2} ω (k - 1)
  rw [Nat.sub_add_cancel hkpos, hk.1] at hsucc
  by_contra hv
  simp [hv] at hsucc
  omega

/-- The final walk increment is therefore `+1` almost surely. -/
private theorem acceptance_partial_final_increment {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂(aBridgeLaw acceptanceBinaryPMF {2} n : Measure (ℕ → ℕ)),
      (ω (aMarkTime {2} n ω - 1) : ℤ) - 1 = 1 := by
  filter_upwards [acceptance_partial_final_offspring hn] with ω hω
  norm_num [hω]
/-- The degree-two one-mark bridge has clock three almost surely. -/
private theorem acceptanceBinary_clock :
    ∀ᵐ ω ∂(aBridgeLaw acceptanceBinaryPMF {2} 1 : Measure (ℕ → ℕ)),
      aMarkTime {2} 1 ω = 3 := by
  have hadm : ZetaAAdmissible acceptanceBinaryPMF {2} 1 := acceptance_partial_admissible le_rfl
  rw [coe_aBridgeLaw le_rfl hadm]
  filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark {2} 1),
    cond_absolutelyContinuous.ae_le acceptance_ae_binary] with ω hω hbin
  obtain ⟨k, hk, hs⟩ := hω
  have he := (acceptance_walkSum_binary' hbin k).symm.trans hs
  have hk3 : k = 3 := by
    have hcount := hk.1
    omega
  rw [aMarkTime_eq hk, hk3]
/-- The realized clock lies in the required nonempty oscillation window almost surely. -/
private theorem acceptanceBinary_clock_window :
    ∀ᵐ ω ∂(aBridgeLaw acceptanceBinaryPMF {2} 1 : Measure (ℕ → ℕ)),
      8 / acceptanceBinaryEta ≤ acceptanceBinaryB (aMarkTime {2} 1 ω) ∧
        acceptanceBinaryB (aMarkTime {2} 1 ω) < 16 / acceptanceBinaryEta := by
  filter_upwards [acceptanceBinary_clock] with ω hω
  rw [hω]
  exact acceptanceBinary_window_three
/-- The actual final-mark correction event has mass one in the one-mark fixture. -/
private theorem acceptanceBinary_final_mark_event :
    (aBridgeLaw acceptanceBinaryPMF {2} 1 : Measure (ℕ → ℕ)).real
      {ω | acceptanceBinaryEta / 8 * acceptanceBinaryB (aMarkTime {2} 1 ω) <
        (ω (aMarkTime {2} 1 ω - 1) : ℝ)} = 1 := by
  change (_ : ℝ≥0∞).toReal = 1
  apply (ENNReal.toReal_eq_one_iff _).2
  have he : {ω : ℕ → ℕ |
      acceptanceBinaryEta / 8 * acceptanceBinaryB (aMarkTime {2} 1 ω) <
        (ω (aMarkTime {2} 1 ω - 1) : ℝ)} =ᵐ[
        (aBridgeLaw acceptanceBinaryPMF {2} 1 : Measure (ℕ → ℕ))] Set.univ := by
    filter_upwards [acceptanceBinary_clock, acceptance_partial_final_offspring le_rfl]
      with ω hclock hvalue
    rw [hclock] at hvalue
    apply propext
    simpa only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hclock, hvalue,
      div_mul_eq_mul_div, Nat.cast_ofNat] using acceptanceBinary_final_three
  rw [measure_congr he, measure_univ]
example :
    (aBridgeLaw acceptanceBinaryPMF {2} 1 : Measure (ℕ → ℕ))
      {ω | acceptanceBinaryEta < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // (3 / 4 : ℝ) ≤ (s : ℝ)},
        dist (aBridgeWalkPath {2} acceptanceBinaryB 1 ω s)
          (aBridgeWalkPath {2} acceptanceBinaryB 1 ω
            ⟨3 / 4, by norm_num, by norm_num⟩)} ≤
    (aBridgeLaw acceptanceBinaryPMF {2} 1 : Measure (ℕ → ℕ))
      ((Skorokhod.restrict (show (1 / 2 : ℝ) ≤ 1 by norm_num) ∘
        aBridgeWalkPath {2} acceptanceBinaryB 1) ⁻¹'
          startEscape (1 / 2) (1 / 3) (acceptanceBinaryEta / 4)) +
    (aBridgeLaw acceptanceBinaryPMF {2} 1 : Measure (ℕ → ℕ))
      {ω | acceptanceBinaryEta / 8 * acceptanceBinaryB (aMarkTime {2} 1 ω) <
        (ω (aMarkTime {2} 1 ω - 1) : ℝ)} := by
  exact aBridgeLaw_osc_le (μ := acceptanceBinaryPMF) (A := {2})
    (B := acceptanceBinaryB) (n := 1) le_rfl (acceptance_partial_admissible le_rfl)
    (show 0 < acceptanceBinaryEta by
      dsimp [acceptanceBinaryEta]
      positivity)
    (fun T hT => acceptanceBinary_norming T hT)
    (b := 3 / 4) (by norm_num) (by norm_num) (δ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
/-- The four stopped words at two degree-two marks. -/
private def acceptanceTwoWords : List (List ℤ) :=
  [[1, -1, -1, -1, 1], [-1, 1, -1, -1, 1],
    [-1, -1, 1, -1, 1], [-1, -1, -1, 1, 1]]
private theorem acceptance_mem_of_twoWords {ω : ℕ → ℕ} {w : List ℤ}
    (hw : w ∈ acceptanceTwoWords) (hω : walkWord ω 5 = w) :
    ω ∈ bridgeAtAMark {2} 2 := by
  have hcount : walkACount {2} ω 5 = 2 := by
    rw [← wordACount_walkWord, hω]
    simp only [acceptanceTwoWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> norm_num [BGW.wordACount]
  refine ⟨5, ⟨hcount, ?_⟩, ?_⟩
  · intro q hq
    rw [← wordACount_walkWord, ← take_walkWord ω hq.le, hω]
    simp only [acceptanceTwoWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      interval_cases q <;> norm_num [BGW.wordACount]
  · rw [← sum_walkWord, hω]
    simp only [acceptanceTwoWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> norm_num
private theorem acceptance_two_bridge_ae :
    ∀ᵐ ω ∂(aBridgeLaw acceptanceBinaryPMF {2} 2 : Measure (ℕ → ℕ)),
      walkWord ω 5 ∈ acceptanceTwoWords := by
  have hadm : ZetaAAdmissible acceptanceBinaryPMF {2} 2 :=
    acceptance_partial_admissible (by norm_num)
  rw [coe_aBridgeLaw (by norm_num) hadm]
  filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark {2} 2),
    cond_absolutelyContinuous.ae_le acceptance_ae_binary] with ω hω hbin
  obtain ⟨k, hk, hs⟩ := hω
  have he := (acceptance_walkSum_binary' hbin k).symm.trans hs
  have hk5 : k = 5 := by
    have hcount := hk.1
    rw [hcount] at he
    norm_num at he
    omega
  subst k
  have hpre := hk.2 4 (by omega)
  have hcount := hk.1
  rw [acceptance_walkACount_five] at hcount
  rw [acceptance_walkACount_four] at hpre
  change walkWord ω 5 ∈ acceptanceTwoWords
  have hword : walkWord ω 5 = [(ω 0 : ℤ) - 1, (ω 1 : ℤ) - 1, (ω 2 : ℤ) - 1,
    (ω 3 : ℤ) - 1, (ω 4 : ℤ) - 1] := rfl
  rw [hword]
  rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;>
    rcases hbin 2 with h2 | h2 <;> rcases hbin 3 with h3 | h3 <;>
    rcases hbin 4 with h4 | h4
  all_goals simp_all [walkACount_succ, acceptanceTwoWords]
private theorem acceptance_two_clock_ae :
    ∀ᵐ ω ∂(aBridgeLaw acceptanceBinaryPMF {2} 2 : Measure (ℕ → ℕ)),
      aMarkTime {2} 2 ω = 5 := by
  have hadm : ZetaAAdmissible acceptanceBinaryPMF {2} 2 :=
    acceptance_partial_admissible (by norm_num)
  rw [coe_aBridgeLaw (by norm_num) hadm]
  filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark {2} 2),
    cond_absolutelyContinuous.ae_le acceptance_ae_binary] with ω hω hbin
  obtain ⟨k, hk, hs⟩ := hω
  have he := (acceptance_walkSum_binary' hbin k).symm.trans hs
  have hk3 : k = 5 := by
    have hcount := hk.1
    rw [hcount] at he
    norm_num at he
    omega
  rw [aMarkTime_eq hk, hk3]
private theorem acceptance_measure_word_cylinders (m : ℕ) (L : List (List ℤ))
    (hL : L.Pairwise (fun a b => a ≠ b)) :
    iidWalk acceptanceBinaryPMF (⋃ w ∈ L, {ω : ℕ → ℕ | walkWord ω m = w}) =
      (L.map (fun w =>
        iidWalk acceptanceBinaryPMF {ω : ℕ → ℕ | walkWord ω m = w})).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hu : (⋃ w ∈ a :: L, {ω : ℕ → ℕ | walkWord ω m = w}) =
        {ω | walkWord ω m = a} ∪ ⋃ w ∈ L, {ω | walkWord ω m = w} := by
      ext ω
      simp only [List.mem_cons, Set.mem_iUnion, Set.mem_union]
      aesop
    have hd : Disjoint {ω : ℕ → ℕ | walkWord ω m = a}
        (⋃ w ∈ L, {ω : ℕ → ℕ | walkWord ω m = w}) := by
      apply Set.disjoint_left.2
      intro ω ha hω
      obtain ⟨w, hω⟩ := Set.mem_iUnion.1 hω
      obtain ⟨hw, hword⟩ := Set.mem_iUnion.1 hω
      have hne := (List.pairwise_cons.1 hL).1 w hw
      apply hne
      change walkWord ω m = a at ha
      exact ha.symm.trans hword
    have hm : MeasurableSet (⋃ w ∈ L, {ω : ℕ → ℕ | walkWord ω m = w}) := by
      apply MeasurableSet.iUnion
      intro w
      apply MeasurableSet.iUnion
      intro _
      exact measurableSet_walkWord_eq m w
    rw [hu, measure_union hd hm, ih (List.pairwise_cons.1 hL).2, List.map_cons, List.sum_cons]
private theorem acceptance_two_word_atom (w : List ℤ) (hw : w ∈ acceptanceTwoWords) :
    iidWalk acceptanceBinaryPMF {ω | walkWord ω 5 = w} = 1 / 32 := by
  have hlen : w.length = 5 := by
    simp only [acceptanceTwoWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> rfl
  rw [show 5 = w.length by exact hlen.symm, walkWord_atom]
  simp only [acceptanceTwoWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;>
    norm_num [acceptanceBinaryMeasure_apply, ENNReal.mul_inv] <;>
      exact acceptance_inv_thirtytwo_prod.symm
private theorem acceptance_two_bridge_mass :
    iidWalk acceptanceBinaryPMF (bridgeAtAMark {2} 2) = 1 / 8 := by
  have he : bridgeAtAMark {2} 2 =ᵐ[iidWalk acceptanceBinaryPMF]
      ⋃ w ∈ acceptanceTwoWords, {ω : ℕ → ℕ | walkWord ω 5 = w} := by
    filter_upwards [acceptance_ae_binary] with ω hbin
    apply propext
    constructor
    · rintro ⟨k, hk, hs⟩
      have hend := (acceptance_walkSum_binary' hbin k).symm.trans hs
      have hk5 : k = 5 := by
        have hcount := hk.1
        rw [hcount] at hend
        norm_num at hend
        omega
      subst k
      have hpre := hk.2 4 (by omega)
      have hcount := hk.1
      rw [acceptance_walkACount_five] at hcount
      rw [acceptance_walkACount_four] at hpre
      have hword : walkWord ω 5 = [(ω 0 : ℤ) - 1, (ω 1 : ℤ) - 1, (ω 2 : ℤ) - 1,
        (ω 3 : ℤ) - 1, (ω 4 : ℤ) - 1] := rfl
      have hw : walkWord ω 5 ∈ acceptanceTwoWords := by
        rw [hword]
        rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;>
          rcases hbin 2 with h2 | h2 <;> rcases hbin 3 with h3 | h3 <;>
          rcases hbin 4 with h4 | h4
        all_goals simp_all [walkACount_succ, acceptanceTwoWords]
      exact Set.mem_iUnion.2 ⟨walkWord ω 5, Set.mem_iUnion.2 ⟨hw, rfl⟩⟩
    · intro hω
      obtain ⟨w, hω⟩ := Set.mem_iUnion.1 hω
      obtain ⟨hw, hword⟩ := Set.mem_iUnion.1 hω
      exact acceptance_mem_of_twoWords hw hword
  rw [measure_congr he,
    acceptance_measure_word_cylinders 5 acceptanceTwoWords (by decide)]
  simp only [acceptanceTwoWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [acceptance_two_word_atom [1, -1, -1, -1, 1] (by decide),
    acceptance_two_word_atom [-1, 1, -1, -1, 1] (by decide),
    acceptance_two_word_atom [-1, -1, 1, -1, 1] (by decide),
    acceptance_two_word_atom [-1, -1, -1, 1, 1] (by decide)]
  simp only [div_eq_mul_inv, one_mul]
  calc
    _ = 4 * (32 : ℝ≥0∞)⁻¹ := by ring
    _ = 8⁻¹ := by
      rw [show (32 : ℝ≥0∞) = 4 * 8 by norm_num,
        acceptance_inv_two_mul 4 8 (by norm_num) (by norm_num)]
      have h4 : (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      calc (4 : ℝ≥0∞) * ((4 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹) =
          (8 : ℝ≥0∞)⁻¹ * (4 * 4⁻¹) := by ring
        _ = (8 : ℝ≥0∞)⁻¹ * 1 := by rw [h4]
        _ = 8⁻¹ := mul_one _
private theorem acceptanceBinary_mark_exchange_two :
    (aBridgeLaw acceptanceBinaryPMF {2} 2 : Measure (ℕ → ℕ))
      {ω | ω (aMarkTime {2} 2 ω - 1) = 2} = 1 := by
  have he : {ω : ℕ → ℕ | ω (aMarkTime {2} 2 ω - 1) = 2} =ᵐ[
      (aBridgeLaw acceptanceBinaryPMF {2} 2 : Measure (ℕ → ℕ))] Set.univ := by
    filter_upwards [acceptance_two_clock_ae, acceptance_two_bridge_ae] with ω hclock hword
    apply propext
    rw [hclock]
    norm_num only [Nat.reduceSub]
    simp only [acceptanceTwoWords, List.mem_cons, List.not_mem_nil, or_false] at hword
    rcases hword with h | h | h | h
    all_goals
      constructor
      · intro _
        trivial
      · intro _
        have h4 := congrArg (fun x : List ℤ => x.getD 4 0) h
        norm_num [walkWord, List.getD_eq_getElem?_getD, List.getElem?_range] at h4
        omega
  rw [measure_congr he, measure_univ]
example :
    (aBridgeLaw acceptanceBinaryPMF {2} 2 : Measure (ℕ → ℕ))
      {ω | ω (aMarkTime {2} 1 ω - 1) = 2} = 1 := by
  have he := aBridge_mark_exchange (μ := acceptanceBinaryPMF) (A := {2}) (n := 2)
    ({(5, 2)} : Set (ℕ × ℕ))
  have hlast : (aBridgeLaw acceptanceBinaryPMF {2} 2 : Measure (ℕ → ℕ))
      {ω | (aMarkTime {2} 2 ω, ω (aMarkTime {2} 2 ω - 1)) ∈ ({(5, 2)} : Set (ℕ × ℕ))} =
      (aBridgeLaw acceptanceBinaryPMF {2} 2 : Measure (ℕ → ℕ))
        {ω | ω (aMarkTime {2} 2 ω - 1) = 2} := by
    apply measure_congr
    filter_upwards [acceptance_two_clock_ae] with ω hω
    simp [hω]
  have hp : (aBridgeLaw acceptanceBinaryPMF {2} 2 : Measure (ℕ → ℕ))
      {ω | (aMarkTime {2} 2 ω, ω (aMarkTime {2} 1 ω - 1)) ∈ ({(5, 2)} :
        Set (ℕ × ℕ))} = 1 := by
    rw [← he, hlast]
    exact acceptanceBinary_mark_exchange_two
  apply le_antisymm prob_le_one
  rw [← hp]
  apply measure_mono
  intro ω hω
  simpa using congrArg Prod.snd hω
example :
    (aBridgeLaw acceptanceBinaryPMF {2} 2 : Measure (ℕ → ℕ))
      {ω | walkWord ω 5 = [1, -1, -1, -1, 1]} = 1 / 4 := by
  rw [coe_aBridgeLaw (by norm_num) (acceptance_partial_admissible (by norm_num)),
    cond_apply (measurableSet_bridgeAtAMark {2} 2)]
  have hsub : bridgeAtAMark {2} 2 ∩ {ω : ℕ → ℕ | walkWord ω 5 = [1, -1, -1, -1, 1]} =
      {ω | walkWord ω 5 = [1, -1, -1, -1, 1]} := by
    apply Set.inter_eq_right.2
    intro ω hω
    exact acceptance_mem_of_twoWords (by simp [acceptanceTwoWords]) hω
  rw [hsub]
  rw [show 5 = [1, -1, -1, -1, 1].length by decide,
    walkWord_atom, acceptance_two_bridge_mass]
  norm_num [acceptanceBinaryMeasure_apply, ENNReal.mul_inv]
  rw [← acceptance_inv_thirtytwo_prod]
  exact acceptance_eight_mul_inv_thirtytwo
private def acceptanceAdjacentWalk (i : ℕ) : ℕ :=
  if i = 0 ∨ i = 3 then 2 else 0
private theorem acceptanceAdjacentWalk_hit : IsAMarkTime {2} 2 acceptanceAdjacentWalk 4 ∧
    walkSum acceptanceAdjacentWalk 4 = 0 := by
  norm_num [IsAMarkTime, walkACount, walkSum, acceptanceAdjacentWalk]
  decide

example : acceptanceAdjacentWalk ∉ bridgeAtAMark {2} 2 := by
  rintro ⟨k, hk, hs⟩
  have hk4 : k = 4 := IsAMarkTime.unique hk acceptanceAdjacentWalk_hit.1
  subst k
  rw [acceptanceAdjacentWalk_hit.2] at hs
  norm_num at hs
private def acceptanceFullWords : List (List ℤ) := [[1, -1, -1], [-1, 1, -1], [-1, -1, 1]]
private theorem acceptance_count_full {ω : ℕ → ℕ}
    (hω : ∀ i, ω i = 0 ∨ ω i = 2) (k : ℕ) :
    walkACount {0, 2} ω k = k := by
  induction k with
  | zero => simp [walkACount]
  | succ k ih =>
    rw [walkACount_succ, ih]
    rcases hω k with h | h <;> simp [h]
private theorem acceptance_mem_of_fullWords {ω : ℕ → ℕ} {w : List ℤ}
    (hw : w ∈ acceptanceFullWords) (hω : walkWord ω 3 = w) :
    ω ∈ bridgeAtAMark {0, 2} 3 := by
  have hcount : walkACount {0, 2} ω 3 = 3 := by
    rw [← wordACount_walkWord, hω]
    simp only [acceptanceFullWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> norm_num [BGW.wordACount]
  refine ⟨3, ⟨hcount, ?_⟩, ?_⟩
  · intro q hq
    rw [← wordACount_walkWord, ← take_walkWord ω hq.le, hω]
    simp only [acceptanceFullWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;>
      interval_cases q <;> norm_num [BGW.wordACount]
  · rw [← sum_walkWord, hω]
    simp only [acceptanceFullWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> norm_num
private theorem acceptance_full_word_atom (w : List ℤ) (hw : w ∈ acceptanceFullWords) :
    iidWalk acceptanceBinaryPMF {ω | walkWord ω 3 = w} = 1 / 8 := by
  have hlen : w.length = 3 := by
    simp only [acceptanceFullWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> rfl
  rw [show 3 = w.length by exact hlen.symm, walkWord_atom]
  simp only [acceptanceFullWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;>
    norm_num [acceptanceBinaryMeasure_apply, ENNReal.mul_inv] <;>
      exact acceptance_inv_eight_prod.symm
private theorem acceptance_full_three_bridge_mass :
    iidWalk acceptanceBinaryPMF (bridgeAtAMark {0, 2} 3) = 3 / 8 := by
  have he : bridgeAtAMark {0, 2} 3 =ᵐ[iidWalk acceptanceBinaryPMF]
      ⋃ w ∈ acceptanceFullWords, {ω : ℕ → ℕ | walkWord ω 3 = w} := by
    filter_upwards [acceptance_ae_binary] with ω hbin
    apply propext
    constructor
    · rintro ⟨k, hk, hs⟩
      have hk3 : k = 3 := by
        have hc := acceptance_count_full hbin k
        have hmark := hk.1
        omega
      subst k
      have hword : walkWord ω 3 = [(ω 0 : ℤ) - 1, (ω 1 : ℤ) - 1,
        (ω 2 : ℤ) - 1] := rfl
      have hw : walkWord ω 3 ∈ acceptanceFullWords := by
        rw [hword]
        rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;>
          rcases hbin 2 with h2 | h2
        all_goals norm_num [walkSum, Finset.sum_range_succ, h0, h1, h2] at hs
        all_goals simp_all [acceptanceFullWords]
      exact Set.mem_iUnion.2 ⟨walkWord ω 3, Set.mem_iUnion.2 ⟨hw, rfl⟩⟩
    · intro hω
      obtain ⟨w, hω⟩ := Set.mem_iUnion.1 hω
      obtain ⟨hw, hword⟩ := Set.mem_iUnion.1 hω
      exact acceptance_mem_of_fullWords hw hword
  rw [measure_congr he, acceptance_measure_word_cylinders 3 acceptanceFullWords (by decide)]
  simp only [acceptanceFullWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [acceptance_full_word_atom [1, -1, -1] (by decide),
    acceptance_full_word_atom [-1, 1, -1] (by decide),
    acceptance_full_word_atom [-1, -1, 1] (by decide)]
  simp only [div_eq_mul_inv, one_mul]
  ring
private theorem acceptance_full_words_ae :
    ∀ᵐ ω ∂(aBridgeLaw acceptanceBinaryPMF {0, 2} 3 : Measure (ℕ → ℕ)),
      walkWord ω 3 ∈ acceptanceFullWords := by
  rw [coe_aBridgeLaw (by norm_num) (acceptance_full_admissible_odd 1)]
  filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark {0, 2} 3),
    cond_absolutelyContinuous.ae_le acceptance_ae_binary] with ω hω hbin
  obtain ⟨k, hk, hs⟩ := hω
  have hk3 : k = 3 := by
    have hc := acceptance_count_full hbin k
    have hmark := hk.1
    omega
  subst k
  have hword : walkWord ω 3 = [(ω 0 : ℤ) - 1, (ω 1 : ℤ) - 1,
    (ω 2 : ℤ) - 1] := rfl
  rw [hword]
  rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;>
    rcases hbin 2 with h2 | h2
  all_goals norm_num [walkSum, Finset.sum_range_succ, h0, h1, h2] at hs
  all_goals simp_all [acceptanceFullWords]
private theorem acceptance_full_one_clock_ae :
    ∀ᵐ ω ∂(aBridgeLaw acceptanceBinaryPMF {0, 2} 3 : Measure (ℕ → ℕ)),
      aMarkTime {0, 2} 1 ω = 1 := by
  rw [coe_aBridgeLaw (by norm_num) (acceptance_full_admissible_odd 1)]
  filter_upwards [cond_absolutelyContinuous.ae_le acceptance_ae_binary] with ω hbin
  apply aMarkTime_eq
  have hcount : walkACount {0, 2} ω 1 = 1 := by
    exact acceptance_count_full hbin 1
  refine ⟨hcount, ?_⟩
  intro q hq
  have hq0 : q = 0 := by omega
  subst q
  simp [walkACount]
private theorem acceptance_full_three_clock_ae :
    ∀ᵐ ω ∂(aBridgeLaw acceptanceBinaryPMF {0, 2} 3 : Measure (ℕ → ℕ)),
      aMarkTime {0, 2} 3 ω = 3 := by
  rw [coe_aBridgeLaw (by norm_num) (acceptance_full_admissible_odd 1)]
  filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark {0, 2} 3),
    cond_absolutelyContinuous.ae_le acceptance_ae_binary] with ω hω hbin
  obtain ⟨k, hk, -⟩ := hω
  have hc := acceptance_count_full hbin k
  have hmark := hk.1
  have hk3 : k = 3 := by omega
  rw [aMarkTime_eq hk, hk3]
private theorem acceptance_full_three_atom (w : List ℤ) (hw : w ∈ acceptanceFullWords) :
    (aBridgeLaw acceptanceBinaryPMF {0, 2} 3 : Measure (ℕ → ℕ))
      {ω | walkWord ω 3 = w} = 1 / 3 := by
  rw [coe_aBridgeLaw (by norm_num) (acceptance_full_admissible_odd 1),
    cond_apply (measurableSet_bridgeAtAMark {0, 2} 3)]
  have hsub : bridgeAtAMark {0, 2} 3 ∩ {ω : ℕ → ℕ | walkWord ω 3 = w} =
      {ω | walkWord ω 3 = w} := Set.inter_eq_right.2
        (fun ω hω => acceptance_mem_of_fullWords hw hω)
  rw [hsub]
  have hlen : w.length = 3 := by
    simp only [acceptanceFullWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> rfl
  rw [show 3 = w.length by exact hlen.symm, walkWord_atom, hlen,
    acceptance_full_three_bridge_mass]
  simp only [acceptanceFullWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;>
    norm_num [acceptanceBinaryMeasure_apply, ENNReal.mul_inv]
  · rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    exact acceptance_full_three_cancel
  · rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    exact acceptance_full_three_cancel
  · rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    exact acceptance_full_three_cancel
example :
    (aBridgeLaw acceptanceBinaryPMF {0, 2} 3 : Measure (ℕ → ℕ))
      {ω | ω (aMarkTime {0, 2} 3 ω - 1) = 2} = 1 / 3 := by
  have he : {ω : ℕ → ℕ | ω (aMarkTime {0, 2} 3 ω - 1) = 2} =ᵐ[
      (aBridgeLaw acceptanceBinaryPMF {0, 2} 3 : Measure (ℕ → ℕ))]
      {ω | walkWord ω 3 = [-1, -1, 1]} := by
    filter_upwards [acceptance_full_three_clock_ae, acceptance_full_words_ae] with ω hclock hword
    apply propext
    rw [hclock]
    norm_num only [Nat.reduceSub]
    simp only [acceptanceFullWords, List.mem_cons, List.not_mem_nil, or_false] at hword
    rcases hword with h | h | h
    · constructor
      · intro ha
        exfalso
        have h2 := congrArg (fun x : List ℤ => x.getD 2 0) h
        norm_num [walkWord, List.getD_eq_getElem?_getD, List.getElem?_range] at h2
        omega
      · intro ha
        rw [h] at ha
        norm_num at ha
    · constructor
      · intro ha
        exfalso
        have h2 := congrArg (fun x : List ℤ => x.getD 2 0) h
        norm_num [walkWord, List.getD_eq_getElem?_getD, List.getElem?_range] at h2
        omega
      · intro ha
        rw [h] at ha
        norm_num at ha
    · constructor
      · intro _
        exact h
      · intro _
        have h2 := congrArg (fun x : List ℤ => x.getD 2 0) h
        norm_num [walkWord, List.getD_eq_getElem?_getD, List.getElem?_range] at h2
        omega
  rw [measure_congr he]
  exact acceptance_full_three_atom [-1, -1, 1] (by simp [acceptanceFullWords])
example :
    (aBridgeLaw acceptanceBinaryPMF {0, 2} 3 : Measure (ℕ → ℕ))
      {ω | ω (aMarkTime {0, 2} 1 ω - 1) = 2} = 1 / 3 := by
  have he : {ω : ℕ → ℕ | ω (aMarkTime {0, 2} 1 ω - 1) = 2} =ᵐ[
      (aBridgeLaw acceptanceBinaryPMF {0, 2} 3 : Measure (ℕ → ℕ))]
      {ω | walkWord ω 3 = [1, -1, -1]} := by
    filter_upwards [acceptance_full_one_clock_ae, acceptance_full_words_ae] with ω hclock hword
    apply propext
    rw [hclock]
    norm_num only [Nat.reduceSub]
    simp only [acceptanceFullWords, List.mem_cons, List.not_mem_nil, or_false] at hword
    rcases hword with h | h | h
    · constructor
      · intro _
        exact h
      · intro _
        have h0 := congrArg (fun x : List ℤ => x.getD 0 0) h
        norm_num [walkWord, List.getD_eq_getElem?_getD, List.getElem?_range] at h0
        omega
    · constructor
      · intro ha
        exfalso
        have h0 := congrArg (fun x : List ℤ => x.getD 0 0) h
        norm_num [walkWord, List.getD_eq_getElem?_getD, List.getElem?_range] at h0
        omega
      · intro ha
        rw [h] at ha
        norm_num at ha
    · constructor
      · intro ha
        exfalso
        have h0 := congrArg (fun x : List ℤ => x.getD 0 0) h
        norm_num [walkWord, List.getD_eq_getElem?_getD, List.getElem?_range] at h0
        omega
      · intro ha
        rw [h] at ha
        norm_num at ha
  rw [measure_congr he]
  exact acceptance_full_three_atom [1, -1, -1] (by simp [acceptanceFullWords])
-- Exact marked time reversal at the asymmetric three-step atom.
private def acceptanceReversePath : Fin 4 → ℤ := ![0, 1, 0, -1]
example :
    iidWalk acceptanceBinaryPMF
      (aTimeReversalEvent {0, 2} 3 3 (-1) ∩ walkPath 3 ⁻¹' {acceptanceReversePath}) =
      iidWalk acceptanceBinaryPMF
        (aTimeReversalEvent {0, 2} 3 3 (-1) ∩ reversedPath 3 ⁻¹' {acceptanceReversePath}) :=
  iidWalk_aTimeReversal acceptanceBinaryPMF {0, 2} 3 3 (-1) {acceptanceReversePath}
private def acceptanceForwardWalk (i : ℕ) : ℕ := if i = 0 then 2 else 0
example : walkWord acceptanceForwardWalk 3 = [1, -1, -1] := by decide
example : walkPath 3 acceptanceForwardWalk = acceptanceReversePath := by decide
example : reversedPath 3 acceptanceForwardWalk = ![0, -1, -2, -1] := by decide

private theorem acceptance_forward_event_eq :
    aTimeReversalEvent {0, 2} 3 3 (-1) ∩ walkPath 3 ⁻¹' {acceptanceReversePath} =
      {ω | walkWord ω 3 = [1, -1, -1]} := by
  ext ω
  constructor
  · rintro ⟨⟨hs, -⟩, hp⟩
    have hp1 := congrFun hp ⟨1, by norm_num⟩
    have hp2 := congrFun hp ⟨2, by norm_num⟩
    have hp3 := congrFun hp ⟨3, by norm_num⟩
    norm_num [walkPath, acceptanceReversePath, walkSum, Finset.sum_range_succ] at hp1 hp2 hp3 hs
    have h0 : ω 0 = 2 := by omega
    have h1 : ω 1 = 0 := by omega
    have h2 : ω 2 = 0 := by omega
    change [(ω 0 : ℤ) - 1, (ω 1 : ℤ) - 1, (ω 2 : ℤ) - 1] = [1, -1, -1]
    norm_num [h0, h1, h2]
  · intro hw
    have hw0 := congrArg (fun x : List ℤ => x.getD 0 0) hw
    have hw1 := congrArg (fun x : List ℤ => x.getD 1 0) hw
    have hw2 := congrArg (fun x : List ℤ => x.getD 2 0) hw
    norm_num [walkWord, List.getD_eq_getElem?_getD, List.getElem?_range] at hw0 hw1 hw2
    have h0 : ω 0 = 2 := by omega
    have h1 : ω 1 = 0 := by omega
    have h2 : ω 2 = 0 := by omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · norm_num [walkSum, Finset.sum_range_succ, h0, h1, h2]
    · norm_num [walkACount_succ, walkACount, Finset.range_add_one, Finset.filter_insert,
        Finset.filter_singleton, h0, h1, h2]
    · funext i
      fin_cases i <;>
        norm_num [walkPath, acceptanceReversePath, walkSum, Finset.sum_range_succ, h0, h1, h2]

private theorem acceptance_reverse_event_eq :
    aTimeReversalEvent {0, 2} 3 3 (-1) ∩ reversedPath 3 ⁻¹' {acceptanceReversePath} =
      {ω | walkWord ω 3 = [-1, -1, 1]} := by
  ext ω
  constructor
  · rintro ⟨⟨hs, -⟩, hp⟩
    have hp1 := congrFun hp ⟨1, by norm_num⟩
    have hp2 := congrFun hp ⟨2, by norm_num⟩
    have hp3 := congrFun hp ⟨3, by norm_num⟩
    norm_num [BGW.StableTrees.LeafConditioning.reversedPath, acceptanceReversePath,
      walkSum, Finset.sum_range_succ] at hp1 hp2 hp3 hs
    have h0 : ω 0 = 0 := by omega
    have h1 : ω 1 = 0 := by omega
    have h2 : ω 2 = 2 := by omega
    change [(ω 0 : ℤ) - 1, (ω 1 : ℤ) - 1, (ω 2 : ℤ) - 1] = [-1, -1, 1]
    norm_num [h0, h1, h2]
  · intro hw
    have hw0 := congrArg (fun x : List ℤ => x.getD 0 0) hw
    have hw1 := congrArg (fun x : List ℤ => x.getD 1 0) hw
    have hw2 := congrArg (fun x : List ℤ => x.getD 2 0) hw
    norm_num [walkWord, List.getD_eq_getElem?_getD, List.getElem?_range] at hw0 hw1 hw2
    have h0 : ω 0 = 0 := by omega
    have h1 : ω 1 = 0 := by omega
    have h2 : ω 2 = 2 := by omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · norm_num [walkSum, Finset.sum_range_succ, h0, h1, h2]
    · norm_num [walkACount_succ, walkACount, Finset.range_add_one, Finset.filter_insert,
        Finset.filter_singleton, h0, h1, h2]
    · funext i
      fin_cases i <;>
        norm_num [BGW.StableTrees.LeafConditioning.reversedPath, acceptanceReversePath,
          walkSum, Finset.sum_range_succ, h0, h1, h2]

private theorem acceptance_forward_word_mass :
    iidWalk acceptanceBinaryPMF {ω | walkWord ω 3 = [1, -1, -1]} = 1 / 8 :=
  acceptance_full_word_atom [1, -1, -1] (by simp [acceptanceFullWords])

example : iidWalk acceptanceBinaryPMF
    (aTimeReversalEvent {0, 2} 3 3 (-1) ∩ walkPath 3 ⁻¹' {acceptanceReversePath}) =
      1 / 8 := by
  rw [acceptance_forward_event_eq]
  exact acceptance_forward_word_mass

example : iidWalk acceptanceBinaryPMF
    (aTimeReversalEvent {0, 2} 3 3 (-1) ∩ reversedPath 3 ⁻¹' {acceptanceReversePath}) =
      1 / 8 := by
  rw [acceptance_reverse_event_eq]
  exact acceptance_full_word_atom [-1, -1, 1] (by simp [acceptanceFullWords])
-- Explicit path evaluation, missing-hit normalization, and zero-time junk behavior.
private def acceptancePathWalk (i : ℕ) : ℕ := if i = 2 then 2 else 0
private theorem acceptancePathWalk_hit :
    IsAMarkTime {2} 1 acceptancePathWalk 3 ∧ walkSum acceptancePathWalk 3 = -1 := by
  norm_num [IsAMarkTime, walkACount, walkSum, acceptancePathWalk]
  decide
example (B : ℕ → ℝ) (t : Set.Icc (0 : ℝ) 1) :
    aBridgeWalkPath {2} B 1 acceptancePathWalk t =
      (walkSum acceptancePathWalk ⌊(3 : ℝ) * (t : ℝ)⌋₊ : ℝ) / B 3 := by
  rw [aBridgeWalkPath_apply, aMarkTime_eq acceptancePathWalk_hit.1]
  norm_num
private theorem acceptance_missing_clock (B : ℕ → ℝ) (t : Set.Icc (0 : ℝ) 1) :
    aMarkTime {2} 1 (fun _ => 0) = 0 ∧
      aBridgeWalkPath {2} B 1 (fun _ => 0) t = 0 := by
  have hc (m : ℕ) : walkLeafCount (markIndicator {2} (fun _ => 0)) m = 0 := by
    simp [walkLeafCount, markIndicator]
  have ht : aMarkTime {2} 1 (fun _ => 0) = 0 := by
    unfold aMarkTime markTime walkLeafTime
    simp only [hc] at *
    simp
  refine ⟨ht, ?_⟩
  simp [aBridgeWalkPath_apply, ht, walkSum]
example (t : Set.Icc (0 : ℝ) 1) :
    aBridgeWalkPath {2} (fun _ => 0) 1 (fun _ => 0) t = 0 :=
  (acceptance_missing_clock (fun _ => 0) t).2
example (t : Set.Icc (0 : ℝ) 1) :
    aBridgeWalkPath {2} (fun _ => 1) 1 (fun _ => 0) t = 0 :=
  (acceptance_missing_clock (fun _ => 1) t).2
-- Singleton-zero leaf replay.
example {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (bridgeWalkLaw μ (q k)).map (bridgeWalkPath B (q k)))
      atTop (𝓝 (stableBridgeLaw θ)) := by
  have ha (k : ℕ) : ZetaAAdmissible μ {0} (q k) :=
    (zetaAAdmissible_singleton_zero μ (q k)).2 (hq k)
  have ht := tendsto_aBridgeWalkPath (A := {0}) hc hne
    (fun _ => Or.inl (Set.finite_singleton 0)) hB hqtop ha
  apply ht.congr'
  filter_upwards [] with k
  rw [aBridgeLaw_singleton_zero]
  congr 1
  funext ω
  exact aBridgeWalkPath_singleton_zero B (q k) ω
example {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map
      (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ))
      atTop (𝓝 (levyExcLaw θ)) := by
  have ha (k : ℕ) : ZetaAAdmissible μ {0} (q k) :=
    (zetaAAdmissible_singleton_zero μ (q k)).2 (hq k)
  have ht := tendsto_zetaATreeLaw_rescaledLuka (A := {0}) hc hne
    (fun _ => Or.inl (Set.finite_singleton 0)) hB hqtop ha
  simpa only [zetaATreeLaw_singleton_zero] using ht
-- Null marks exclude every unbounded admissible sequence.
example {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, ZetaAAdmissible acceptanceBinaryPMF {1} (q k)) : False := by
  have h := measure_ne_zero_of_sequence acceptanceBinary_critical
    acceptanceBinary_nondegenerate hqtop hq
  have hzero : acceptanceBinaryPMF.toMeasure {1} = 0 := by
    simp [acceptanceBinaryMeasure_apply]
  exact h hzero
end
end BGWTest.MarkedBridgeWalkNarrow
