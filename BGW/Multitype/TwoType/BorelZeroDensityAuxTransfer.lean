/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.OrdinaryVervaatAuxLimits
import BGW.Probability.TotalVariation.Discrete
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferConstructionAux
import BGW.Multitype.TwoType.BorelOffspringRows
import all BGW.Multitype.TwoType.JointBridgeLimitCoreAux
import BGW.Multitype.TwoType.OrdinaryVervaatAux
import BGW.Multitype.TwoType.OrdinaryVervaat

/-! Private total-variation transfer tools for the zero-density [FerayKortchemski2018] regime. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

open BGW.Probability.TotalVariation
open BGW.Probability.BridgeConvergence
open BGW.Skorokhod
open BGW.ContinuumTrees.BrownianD


private theorem borelZeroDensity_count_pos {m K : ℕ} (hKm : K < m) :
    0 < _root_.BGW.Multitype.TwoType.countNormalizer
      (rows (m - K) (K + 1)) .even (m - K) (K + 1) := by
  have hN : 0 < m - K := by omega
  have hA : 0 < K + 1 := by omega
  let t := positiveCellTree_mem (m - K) (K + 1) hN hA
  unfold _root_.BGW.Multitype.TwoType.countNormalizer
  refine Finset.sum_pos' (fun _ _ => zero_le) ⟨t, Finset.mem_univ _, ?_⟩
  exact twoTypeWeight_positiveCellTree_pos (rows (m - K) (K + 1))
    (m - K) (K + 1) hN hA (fun c k => row_pos (parameter_pos hN hA c) k)

private theorem ordinary_shifted_path_tv_le (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hc : 0 < _root_.BGW.Multitype.TwoType.countNormalizer w .even N A)
    (hs : 0 < _root_.BGW.Multitype.TwoType.rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) (B : ℝ) :
    let _ : MeasurableSpace (CountCell .even N A) := ⊤
    tvDist
      (_root_.BGW.Multitype.TwoType.ordinaryResidualPathLaw w N A hc B).toMeasure
      (_root_.BGW.Multitype.TwoType.shiftedResidualPathLaw w N A hs B).toMeasure ≤
    tvDist (countPMF w .even N A hc).toMeasure
      (_root_.BGW.Multitype.TwoType.shiftedRootCountLaw w N A hs).toMeasure := by
  let _ : MeasurableSpace (CountCell .even N A) := ⊤
  exact tvDist_map_le _ _ _ Measurable.of_discrete


private theorem ordinaryTree_vervaat_borelZeroDensity (m K : ℕ → ℕ) (n : ℕ)
    (hKm : K n < m n) (hD : 0 < Dcirc (m n) (K n)) :
    (ordinaryResidualLaw (fun n => rows (m n - K n) (K n + 1))
        (fun n => m n - K n) (fun n => K n + 1)
        (fun n => Dcirc (m n) (K n)) n (Nat.sub_pos_of_lt hKm)
        (twoCoordinateNormalizer_pos_of_countNormalizer_pos _ (borelZeroDensity_count_pos hKm))).map vervaatD =
      _root_.BGW.Multitype.TwoType.ordinaryResidualPathLaw
        (rows (m n - K n) (K n + 1)) (m n - K n) (K n + 1)
        (borelZeroDensity_count_pos hKm) (Dcirc (m n) (K n)) := by
  simpa only [ordinaryResidualLaw] using
    (ordinaryTreeLaw_vervaat (rows (m n - K n) (K n + 1)) (m n - K n) (K n + 1)
      (borelZeroDensity_count_pos hKm) (Dcirc (m n) (K n)) hD).symm

private theorem tendsto_probabilityMeasure_of_tvDist {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    {P Q : ℕ → ProbabilityMeasure S} {L : ProbabilityMeasure S}
    (h : Tendsto P atTop (𝓝 L))
    (htv : Tendsto (fun n => tvDist (P n).toMeasure (Q n).toMeasure) atTop (𝓝 0)) :
    Tendsto Q atTop (𝓝 L) := by
  exact ordinaryVervaat_tendsto_of_tv h htv

end BGW.Multitype.TwoType.LongCycleFactorization
