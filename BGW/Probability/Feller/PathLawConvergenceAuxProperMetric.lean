/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# A compatible proper metric on a locally compact separable metric space

A compact exhaustion and a locally finite family of Urysohn cutoffs give a continuous proper
height. Adding its variation to the original distance gives a proper compatible metric.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty BigOperators

namespace BGW.Probability.Feller.PathLawConvergence

variable {E : Type*} [MetricSpace E]
  [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E]

private def ProperState (E : Type*) := E

private noncomputable def exhaustion (E : Type*) [TopologicalSpace E]
    [WeaklyLocallyCompactSpace E] [SigmaCompactSpace E] : CompactExhaustion E :=
  CompactExhaustion.choice E

private theorem cutoff_exists (n : ℕ) :
    ∃ f : C(E, ℝ), EqOn f 0 (exhaustion E n) ∧
      EqOn f 1 (interior (exhaustion E (n + 1)))ᶜ ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
  exists_continuous_zero_one_of_isCompact ((exhaustion E).isCompact n)
    isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr ((exhaustion E).subset_interior_succ n))

private noncomputable def cutoff (n : ℕ) : C(E, ℝ) := (@cutoff_exists E _ _ _ n).choose

private theorem cutoff_spec (n : ℕ) : EqOn (cutoff (E := E) n) 0 (exhaustion E n) ∧
    EqOn (cutoff n) 1 (interior (exhaustion E (n + 1)))ᶜ ∧
    ∀ x, cutoff (E := E) n x ∈ Icc (0 : ℝ) 1 :=
  (@cutoff_exists E _ _ _ n).choose_spec

private theorem cutoff_zero {n : ℕ} {x : E} (hx : x ∈ exhaustion E n) : cutoff n x = 0 :=
  (cutoff_spec (E := E) n).1 hx

private theorem cutoff_one {n : ℕ} {x : E} (hx : x ∉ exhaustion E (n + 1)) :
    cutoff n x = 1 := (cutoff_spec (E := E) n).2.1 (fun h => hx (interior_subset h))

private theorem cutoff_nonneg (n : ℕ) (x : E) : 0 ≤ cutoff n x :=
  ((cutoff_spec (E := E) n).2.2 x).1

private theorem cutoff_le_one (n : ℕ) (x : E) : cutoff n x ≤ 1 :=
  ((cutoff_spec (E := E) n).2.2 x).2

private theorem cutoff_continuous (n : ℕ) : Continuous (cutoff (E := E) n) :=
  (cutoff n).continuous

private theorem cutoff_eq_zero_of_mem {n m : ℕ} {x : E} (h : m ≤ n)
    (hx : x ∈ exhaustion E m) : cutoff n x = 0 :=
  cutoff_zero ((exhaustion E).subset h hx)

private noncomputable def height (x : E) : ℝ := ∑' n, cutoff n x

private theorem height_eq_sum_of_mem {m : ℕ} {x : E} (hx : x ∈ exhaustion E m) :
    height x = ∑ n ∈ Finset.range (m + 1), cutoff n x := by
  rw [height, tsum_eq_sum (s := Finset.range (m + 1))]
  intro n hn
  apply cutoff_eq_zero_of_mem (m := m) _ hx
  have : m + 1 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
  omega

private theorem height_continuous : Continuous (height (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨m, hm⟩ := (exhaustion E).exists_mem_nhds x
  have hsum : ContinuousAt (fun y => ∑ n ∈ Finset.range (m + 1), cutoff n y) x := by
    fun_prop (disch := exact cutoff_continuous _)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hm] with y hy
  exact height_eq_sum_of_mem hy

private theorem cutoff_summable (x : E) : Summable (fun n => cutoff n x) := by
  obtain ⟨m, hm⟩ := (exhaustion E).exists_mem x
  exact summable_of_hasFiniteSupport ((Finset.finite_toSet (Finset.range (m + 1))).subset
    (fun n hn => by
      by_contra hnr
      have hlt : m + 1 ≤ n := by simpa only [Finset.mem_coe, Finset.mem_range, not_lt] using hnr
      exact hn (cutoff_eq_zero_of_mem (by omega) hm)))

private theorem height_nonneg (x : E) : 0 ≤ height x := by
  rw [height]
  exact tsum_nonneg (fun n => cutoff_nonneg n x)

private theorem le_height_of_not_mem {m : ℕ} {x : E} (hx : x ∉ exhaustion E (m + 1)) :
    (m : ℝ) ≤ height x := by
  have hs : ∀ n ∈ Finset.range m, cutoff n x = 1 := by
    intro n hn
    apply cutoff_one
    intro hmem
    have hnm : n < m := Finset.mem_range.mp hn
    exact hx ((exhaustion E).subset (by omega) hmem)
  calc
    (m : ℝ) = ∑ n ∈ Finset.range m, cutoff n x := by
      symm
      calc
        _ = ∑ _n ∈ Finset.range m, (1 : ℝ) := Finset.sum_congr rfl hs
        _ = _ := by simp
    _ ≤ ∑' n, cutoff n x := (cutoff_summable x).sum_le_tsum _ (by
      intro n hn
      exact cutoff_nonneg n x)
    _ = height x := rfl

private noncomputable instance properStateMetric : MetricSpace (ProperState E) where
  dist x y := @dist E _ (x : E) (y : E) + |height (E := E) (x : E) - height (E := E) (y : E)|
  dist_self x := by
    rw [@dist_self E _ (x : E), sub_self, abs_zero, add_zero]
  dist_comm x y := by
    rw [@dist_comm E _ (x : E) (y : E), abs_sub_comm]
  dist_triangle x y z := by
    calc
      _ ≤ @dist E _ (x : E) (y : E) + @dist E _ (y : E) (z : E) +
          (|height (E := E) (x : E) - height (E := E) (y : E)| +
            |height (E := E) (y : E) - height (E := E) (z : E)|) :=
        add_le_add (@dist_triangle E _ (x : E) (y : E) (z : E)) (abs_sub_le _ _ _)
      _ = @dist E _ (x : E) (y : E) +
          |height (E := E) (x : E) - height (E := E) (y : E)| +
        (@dist E _ (y : E) (z : E) +
          |height (E := E) (y : E) - height (E := E) (z : E)|) := by ring
  eq_of_dist_eq_zero {x y} h := by
    have hd : @dist E _ (x : E) (y : E) = 0 := by
      have hnonneg : 0 ≤ |height (E := E) (x : E) - height (E := E) (y : E)| := abs_nonneg _
      have hdist : 0 ≤ @dist E _ (x : E) (y : E) := dist_nonneg
      change @dist E _ (x : E) (y : E) +
        |height (E := E) (x : E) - height (E := E) (y : E)| = 0 at h
      linarith
    exact (@dist_eq_zero E _ (x : E) (y : E)).mp hd

private theorem properState_dist (x y : ProperState E) :
    dist x y = @dist E _ (x : E) (y : E) +
      |height (E := E) (x : E) - height (E := E) (y : E)| := rfl

private noncomputable def properStateHomeomorph : ProperState E ≃ₜ E where
  toFun x := (x : E)
  invFun x := (x : ProperState E)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_iff_seqContinuous.mpr
    intro u x hu
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun n =>
      le_add_of_nonneg_right
        (abs_nonneg (height (E := E) (u n : E) - height (E := E) (x : E))))
    exact tendsto_iff_dist_tendsto_zero.mp hu
  continuous_invFun := by
    apply continuous_iff_seqContinuous.mpr
    intro u x hu
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hdu := tendsto_iff_dist_tendsto_zero.mp hu
    have hh : Tendsto (fun n => height (E := E) (u n)) atTop
        (𝓝 (height (E := E) x)) := (height_continuous (E := E)).continuousAt.tendsto.comp hu
    have hh' := tendsto_iff_dist_tendsto_zero.mp hh
    have hsum := hdu.add hh'
    convert hsum using 1
    funext n
    exact properState_dist (u n) x
    all_goals simp

private noncomputable instance properStateProper : ProperSpace (ProperState E) where
  isCompact_closedBall x r := by
    let N : ℕ := ⌈max 0 (r + height (E := E) (x : E))⌉₊ + 1
    have hNR : r + height (E := E) (x : E) < (N : ℝ) := by
      have hceil : max 0 (r + height (E := E) (x : E)) ≤
          (⌈max 0 (r + height (E := E) (x : E))⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hnonneg : (0 : ℝ) ≤ ⌈max 0 (r + height (E := E) (x : E))⌉₊ := by positivity
      dsimp [N]
      push_cast
      linarith [le_max_right 0 (r + height (E := E) (x : E))]
    have hsubset : Metric.closedBall x r ⊆
        properStateHomeomorph.symm '' exhaustion E (N + 1) := by
      intro y hy
      have hheight : height (E := E) (y : E) ≤ r + height (E := E) (x : E) := by
        have hdy : @dist E _ (y : E) (x : E) +
            |height (E := E) (y : E) - height (E := E) (x : E)| ≤ r := hy
        have hnonneg := @dist_nonneg E _ (y : E) (x : E)
        have habs : height (E := E) (y : E) - height (E := E) (x : E) ≤
            |height (E := E) (y : E) - height (E := E) (x : E)| :=
          le_abs_self _
        change @dist E _ (y : E) (x : E) +
          |height (E := E) (y : E) - height (E := E) (x : E)| ≤ r at hdy
        linarith
      refine ⟨(y : E), ?_, rfl⟩
      by_contra hymem
      have hlarge := le_height_of_not_mem (E := E) (m := N) hymem
      linarith
    exact (((exhaustion E).isCompact (N + 1)).image
      properStateHomeomorph.symm.continuous).of_isClosed_subset
        Metric.isClosed_closedBall hsubset

variable [MeasurableSpace E] [BorelSpace E]

private noncomputable instance properStateMeasurable : MeasurableSpace (ProperState E) :=
  ‹MeasurableSpace E›

private noncomputable instance properStateBorel : BorelSpace (ProperState E) := by
  have hm : Measurable (properStateHomeomorph (E := E)) := by
    change Measurable (fun x : ProperState E => (x : E))
    exact measurable_id
  have he : MeasurableEmbedding (properStateHomeomorph (E := E)) := by
    change MeasurableEmbedding (fun x : ProperState E => (x : E))
    exact MeasurableEmbedding.id
  exact he.borelSpace properStateHomeomorph.isInducing




/-- A locally compact separable metric topology is completely metrizable. -/
private theorem completeMetrizable {F : Type*} [MetricSpace F]
    [TopologicalSpace.SeparableSpace F] [LocallyCompactSpace F] :
    TopologicalSpace.IsCompletelyMetrizableSpace F where
  complete := by
    let oldMetric : MetricSpace F := inferInstance
    let sep : TopologicalSpace.SeparableSpace F := inferInstance
    let lc : LocallyCompactSpace F := inferInstance
    have htop := (properStateHomeomorph (E := F)).isInducing.eq_induced
    have hid : (properStateHomeomorph (E := F) : F → F) = id := rfl
    have hc : @CompleteSpace (ProperState F)
        (@properStateMetric F oldMetric sep lc).toUniformSpace := by
      let hp : @ProperSpace (ProperState F)
          (@properStateMetric F oldMetric sep lc).toPseudoMetricSpace :=
        @properStateProper F oldMetric sep lc
      exact @complete_of_proper (ProperState F)
        (@properStateMetric F oldMetric sep lc).toPseudoMetricSpace hp
    rw [hid] at htop
    have ht := htop.trans (induced_id (t := oldMetric.toUniformSpace.toTopologicalSpace))
    refine ⟨@properStateMetric F oldMetric sep lc, ?_, hc⟩
    exact ht


end BGW.Probability.Feller.PathLawConvergence
