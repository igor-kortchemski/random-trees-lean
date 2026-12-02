/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.JointBridgeLimit
public import BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux
public import BGW.Skorokhod.VervaatContinuity
public import BGW.Skorokhod.VervaatStep
public import BGW.StableTrees.BrownianExcursion
public import BGW.Probability.TotalVariation.Bounds
public import Mathlib.MeasureTheory.Measure.DiracProba
import all BGW.Multitype.TwoType.OrdinaryVervaatAux
import all BGW.Multitype.TwoType.OrdinaryVervaatAuxClock
import all BGW.Multitype.TwoType.OrdinaryVervaatAuxCoding
import all BGW.Multitype.TwoType.OrdinaryVervaatAuxLimits
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux
import all BGW.Multitype.TwoType.JointBridgeLimitCoreAux

/-!
# Ordinary two-type Vervaat transfer

This module rotates the residual and clock data at the residual minimum, identifies the
resulting path with the ordinary conditioned tree, and transfers bounded-cell limits to the
ordinary excursion theorem.
The target on `D 2 ℝ` is the zero-padded path on `[-1,1]`, with source time `u` encoded by
`t = u + 1`. The scaling `sqrt (1 + α ^ 2)` is retained; at `α = 1` it is exactly `sqrt 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators Topology

namespace BGW.Multitype.TwoType

open BGW.Skorokhod
open BGW.ContinuumTrees.BrownianD
open BGW.Probability.BridgeConvergence

/-- The finite residual word associated with grouped two-coordinate increments. -/
def ordinaryResidualIncrements (N : ℕ) (x : ℕ → ℕ × ℕ) : List ℤ :=
  (List.range N).map fun i => ((x i).2 : ℤ) - 1

/-- The ordinary residual path is the floor-step path of its finite residual word. -/
theorem ordinaryResidualPath_eq_stepPath (N : ℕ) (Dcirc : ℝ) (x : ℕ → ℕ × ℕ) :
    ordinaryResidualPath N Dcirc x = stepPath (ordinaryResidualIncrements N x) Dcirc := by
  apply BGW.Skorokhod.ext
  intro t
  change (∑ i ∈ Finset.range ⌊(N : ℝ) * (t : ℝ)⌋₊,
    ((((x i).2 : ℤ) - 1 : ℤ) : ℝ)) / Dcirc = _
  have hk : ⌊(N : ℝ) * (t : ℝ)⌋₊ ≤ N := Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg N) t.2.2)
  have hs := congrArg (fun z : ℤ => (z : ℝ)) (ordinaryVervaat_sum_take_residual N _ x hk)
  simpa [stepPath, ordinaryResidualIncrements, Int.cast_sum] using
    (congrArg (fun z : ℝ => z / Dcirc) hs).symm

/-- For a nonempty word with a negative prefix, rotate at its first discrete minimizing
prefix; that minimizing prefix may be terminal. The hypothesis `hx` excludes the empty word. -/
theorem vervaatD_ordinaryResidualPath_eq_stepPath (N : ℕ) (Dcirc : ℝ) (x : ℕ → ℕ × ℕ)
    (hx : ∃ j, 1 ≤ j ∧ j ≤ N ∧
      ((ordinaryResidualIncrements N x).take j).sum < 0) (hD : 0 < Dcirc) :
    vervaatD (ordinaryResidualPath N Dcirc x) =
      stepPath ((ordinaryResidualIncrements N x).rotate
        (vervaatIndex (ordinaryResidualIncrements N x))) Dcirc := by
  rw [ordinaryResidualPath_eq_stepPath]
  apply vervaatD_stepPath (x := ordinaryResidualIncrements N x) ?_ hD
  simpa [ordinaryResidualIncrements] using hx

/-- The finite white-child clock word associated with grouped increments. -/
def ordinaryClockIncrements (N : ℕ) (x : ℕ → ℕ × ℕ) : List ℤ :=
  (List.range N).map fun i => ((x i).1 : ℤ)

/-- The joint discrete Vervaat observation. Both coordinates rotate at the residual word's first
minimum; the second coordinate uses the same clock denominator before and after rotation.
At `N = 0` both coordinates are the zero path. `Dcirc = 0` makes the residual coordinate zero
and `A = 0` makes the clock coordinate zero. The common index is computed from the signed
residual word independently of either denominator. -/
noncomputable def jointVervaatStep (N : ℕ) (Dcirc : ℝ) (A : ℕ) (x : ℕ → ℕ × ℕ) :
    D 1 (ℝ × ℝ) :=
  let r := ordinaryResidualIncrements N x
  let j := vervaatIndex r
  pairedPath (stepPath (r.rotate j) Dcirc)
    (stepPath ((ordinaryClockIncrements N x).rotate j) A)

private noncomputable def zeroPadTime (t : Set.Icc (0 : ℝ) 2) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one ((t : ℝ) - 1)

private theorem continuous_zeroPadTime : Continuous zeroPadTime := by
  exact continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)

private theorem zeroPadTime_apply_of_ge {t : Set.Icc (0 : ℝ) 2} (ht : 1 ≤ (t : ℝ)) :
    (zeroPadTime t : ℝ) = (t : ℝ) - 1 := by
  rw [zeroPadTime, Set.projIcc_of_mem zero_le_one]
  exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

private noncomputable def zeroPadFun (f : D 1 ℝ) (t : Set.Icc (0 : ℝ) 2) : ℝ :=
  if (t : ℝ) < 1 then 0 else f (zeroPadTime t)

private theorem isCadlag_zeroPadFun (f : D 1 ℝ) : IsCadlag (zeroPadFun f) := by
  constructor
  · intro t
    by_cases ht : (t : ℝ) < 1
    · change Tendsto (zeroPadFun f) (𝓝[>] t) (𝓝 (zeroPadFun f t))
      have hmem : (fun u : Set.Icc (0 : ℝ) 2 => (u : ℝ)) ⁻¹' Iio 1 ∈ 𝓝 t :=
        continuous_subtype_val.continuousAt (isOpen_Iio.mem_nhds ht)
      have heq : (fun _ : Set.Icc (0 : ℝ) 2 => (0 : ℝ)) =ᶠ[𝓝[>] t] zeroPadFun f := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with u hu
        change (u : ℝ) < 1 at hu
        simp [zeroPadFun, hu]
      simpa [zeroPadFun, ht] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] t)).congr' heq
    · change Tendsto (zeroPadFun f) (𝓝[>] t) (𝓝 (zeroPadFun f t))
      have hmap : MapsTo zeroPadTime (Ioi t) (Ioi (zeroPadTime t)) := by
        intro u hu
        have hut : (t : ℝ) < (u : ℝ) := hu
        have hu1 : 1 ≤ (u : ℝ) := by linarith
        change (zeroPadTime t : ℝ) < (zeroPadTime u : ℝ)
        rw [zeroPadTime_apply_of_ge (le_of_not_gt ht), zeroPadTime_apply_of_ge hu1]
        exact sub_lt_sub_right hut 1
      have hcont := (isCadlag f).isRightContinuous (zeroPadTime t) |>.comp
        continuous_zeroPadTime.continuousAt.continuousWithinAt hmap
      have heq : (f ∘ zeroPadTime) =ᶠ[𝓝[>] t] zeroPadFun f := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hut : (t : ℝ) < (u : ℝ) := hu
        have hu1 : ¬(u : ℝ) < 1 := by linarith
        simp [zeroPadFun, hu1]
      simpa [zeroPadFun, ht] using hcont.congr' heq
  · intro t
    by_cases ht : (t : ℝ) ≤ 1
    · refine ⟨0, ?_⟩
      have heq : (fun _ : Set.Icc (0 : ℝ) 2 => (0 : ℝ)) =ᶠ[𝓝[<] t] zeroPadFun f := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hut : (u : ℝ) < (t : ℝ) := hu
        simp [zeroPadFun, show (u : ℝ) < 1 by linarith]
      exact (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[<] t)).congr' heq
    · have ht1 : 1 < (t : ℝ) := lt_of_not_ge ht
      have hmap : MapsTo zeroPadTime (Iio t) (Iio (zeroPadTime t)) := by
        intro u hu
        have hut : (u : ℝ) < (t : ℝ) := hu
        change (zeroPadTime u : ℝ) < (zeroPadTime t : ℝ)
        rw [zeroPadTime_apply_of_ge ht1.le]
        by_cases hu1 : 1 ≤ (u : ℝ)
        · rw [zeroPadTime_apply_of_ge hu1]
          exact sub_lt_sub_right hut 1
        · have hu0 : (zeroPadTime u : ℝ) = 0 := by
            rw [zeroPadTime, Set.projIcc_of_le_left]
            simp
            simp only [not_le] at hu1
            linarith
          rw [hu0]
          linarith
      have hg : Tendsto zeroPadTime (𝓝[<] t) (𝓝[<] zeroPadTime t) :=
        tendsto_nhdsWithin_iff.mpr ⟨continuous_zeroPadTime.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact hmap hu⟩
      obtain ⟨l, hl⟩ := (isCadlag f).tendsto_nhdsLT (zeroPadTime t)
      refine ⟨l, ?_⟩
      have hcont := hl.comp hg
      have hmem : (fun u : Set.Icc (0 : ℝ) 2 => (u : ℝ)) ⁻¹' Ioi 1 ∈ 𝓝 t :=
        continuous_subtype_val.continuousAt (isOpen_Ioi.mem_nhds ht1)
      have heq : (f ∘ zeroPadTime) =ᶠ[𝓝[<] t] zeroPadFun f := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with u hu
        change 1 < (u : ℝ) at hu
        have hu1 : ¬(u : ℝ) < 1 := not_lt_of_ge hu.le
        simp [zeroPadFun, hu1]
      exact hcont.congr' heq

/-- Zero-pad a unit path on the translated carrier `D 2 ℝ`: source time `u` is `t = u + 1`. -/
@[no_expose] noncomputable def zeroPad (f : D 1 ℝ) : D 2 ℝ where
  toFun := zeroPadFun f
  isCadlag' := isCadlag_zeroPadFun f

/-- Before translated time `1`, zero padding has value zero. -/
theorem zeroPad_apply_of_lt (f : D 1 ℝ) {t : Set.Icc (0 : ℝ) 2}
    (h : (t : ℝ) < 1) : zeroPad f t = 0 := by
  simp [zeroPad, zeroPadFun, h]

/-- From translated time `1`, zero padding evaluates the source at time `t - 1`. -/
theorem zeroPad_apply_of_one_le (f : D 1 ℝ) {t : Set.Icc (0 : ℝ) 2}
    (h : 1 ≤ (t : ℝ)) :
    zeroPad f t = f (Set.projIcc 0 1 zero_le_one ((t : ℝ) - 1)) := by
  simp [zeroPad, zeroPadFun, h, zeroPadTime]

/-- Zero padding is J1-continuous. Extend each source time change by the identity before
translated time `1` and by `u ↦ 1 + λ (u - 1)` afterwards. -/
theorem continuous_zeroPad : Continuous zeroPad := by
  suffices h : LipschitzWith 1 zeroPad from h.continuous
  let _ : Nonempty (Icc (0 : ℝ) 2) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  apply LipschitzWith.mk_one
  intro f g
  rw [dist_eq_j1Dist]
  change _ ≤ ⨅ σ : TimeChange 1,
    max (⨆ t, |(σ t : ℝ) - t|) (⨆ t, dist (f t) (g (σ t)))
  apply le_ciInf
  intro σ
  refine (j1Dist_le_timeChange_cost (by norm_num) _ _ (ordinaryVervaatPadChange σ)).trans
    (max_le_max ?_ ?_)
  · apply ciSup_le
    intro t
    by_cases h : (t : ℝ) < 1
    · rw [ordinaryVervaatPadChange_of_lt σ h, sub_self, abs_zero]
      exact displacement_nonneg σ zero_le_one
    · have h' := le_of_not_gt h
      rw [ordinaryVervaatPadChange_of_ge σ h']
      have he : (ordinaryVervaatTranslateUp (σ (ordinaryVervaatTranslateDown t h')) : ℝ) - t =
          (σ (ordinaryVervaatTranslateDown t h') : ℝ) - ordinaryVervaatTranslateDown t h' := by
        change (σ (ordinaryVervaatTranslateDown t h') : ℝ) + 1 - t =
          (σ (ordinaryVervaatTranslateDown t h') : ℝ) - ((t : ℝ) - 1)
        ring
      rw [he]
      exact le_ciSup (bddAbove_displacement zero_le_one σ) _
  · apply ciSup_le
    intro t
    by_cases h : (t : ℝ) < 1
    · rw [ordinaryVervaatPadChange_of_lt σ h, zeroPad_apply_of_lt f h, zeroPad_apply_of_lt g h, dist_self]
      exact (dist_nonneg (x := f 0) (y := g (σ 0))).trans
        (le_ciSup (bddAbove_range_dist f g σ) 0)
    · have h' := le_of_not_gt h
      rw [ordinaryVervaatPadChange_of_ge σ h', zeroPad_apply_of_one_le f h',
        ordinaryVervaatTranslateDown_proj h', zeroPad_apply_of_one_le g (ordinaryVervaatTranslateUp_ge _),
        ordinaryVervaatTranslateUp_proj]
      exact le_ciSup (bddAbove_range_dist f g σ) _

/-- The padded Vervaat transform used for the `D[-1,1]` formulation. -/
noncomputable def paddedVervaat (f : D 1 ℝ) : D 2 ℝ :=
  zeroPad (vervaatD f)

/-- Zero padding is measurable as a consequence of its `J1` continuity. -/
theorem measurable_zeroPad : Measurable zeroPad := by
  exact continuous_zeroPad.measurable

/-- The padded Vervaat transform is measurable on the J1 Borel structure. -/
theorem measurable_paddedVervaat : Measurable paddedVervaat := by
  exact measurable_zeroPad.comp measurable_vervaatD

/-- The constructed standard Brownian excursion, viewed as a càdlàg path law. -/
noncomputable def brownianExcursionLaw : ProbabilityMeasure (D 1 ℝ) :=
  BGW.ContinuumTrees.VervaatBridge.law.map ofContinuous

/-- Brownian excursion with the residual variance factor `1 + α²`. At `α = 1`
this is `sqrt 2` times the standard Brownian excursion. -/
noncomputable def ordinaryExcursionLimitLaw (α : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  brownianExcursionLaw.map (mulPath (Real.sqrt (1 + α ^ 2)))

/-- The zero-padded form of `ordinaryExcursionLimitLaw`. -/
noncomputable def paddedOrdinaryExcursionLimitLaw (α : ℝ) : ProbabilityMeasure (D 2 ℝ) :=
  (ordinaryExcursionLimitLaw α).map zeroPad

/-- Vervaat sends the standard Brownian bridge to the constructed standard excursion. -/
theorem map_vervaatD_bridgeD :
    (bridgeD 1).map vervaatD = brownianExcursionLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map vervaatD (bridgeD 1 : Measure (D 1 ℝ)) =
    Measure.map ofContinuous (BGW.ContinuumTrees.VervaatBridge.law : Measure _)
  rw [BGW.ContinuumTrees.VervaatBridge.coe_law]
  have hBrown : Measurable (fun ω : ℝ≥0 → ℝ => ofContinuous
      (BGW.ContinuumTrees.BrownianBridge.path ω)) :=
    BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp
      BGW.ContinuumTrees.BrownianBridge.measurable_path
  have hb : (bridgeD 1 : Measure (D 1 ℝ)) =
      Measure.map (fun ω : ℝ≥0 → ℝ => ofContinuous
        (BGW.ContinuumTrees.BrownianBridge.path ω)) ProbabilityTheory.gaussianLimit := by
    have hunit : (bridgeD 1 : Measure (D 1 ℝ)) =
        Measure.map ofContinuous (BGW.ContinuumTrees.BrownianBridge.law : Measure _) := by
      simpa using coe_bridgeD 1
    rw [hunit]
    change Measure.map ofContinuous
      (Measure.map BGW.ContinuumTrees.BrownianBridge.path ProbabilityTheory.gaussianLimit) = _
    rw [Measure.map_map BGW.ContinuumTrees.BrownianD.measurable_ofContinuous
      BGW.ContinuumTrees.BrownianBridge.measurable_path]
    rfl
  rw [hb, Measure.map_map measurable_vervaatD hBrown,
    Measure.map_map BGW.ContinuumTrees.BrownianD.measurable_ofContinuous
      BGW.ContinuumTrees.VervaatBridge.measurable_path]
  · apply congrArg (fun F : (ℝ≥0 → ℝ) → D 1 ℝ =>
      Measure.map F ProbabilityTheory.gaussianLimit)
    funext ω
    exact ordinaryVervaatD_ofContinuous _ ((BGW.ContinuumTrees.BrownianBridge.path_zero ω).trans
      (BGW.ContinuumTrees.BrownianBridge.path_one ω).symm)

/-- The padded standard-bridge image, including the value at source time zero. -/
theorem map_paddedVervaat_bridgeD :
    (bridgeD 1).map paddedVervaat = paddedOrdinaryExcursionLimitLaw 0 := by
  have hid : mulPath (T := 1) (Real.sqrt (1 + (0 : ℝ) ^ 2)) = id := by
    funext f
    apply BGW.Skorokhod.ext
    intro t
    simp [mulPath]
  rw [paddedOrdinaryExcursionLimitLaw, ordinaryExcursionLimitLaw, ← map_vervaatD_bridgeD]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change Measure.map (zeroPad ∘ vervaatD) (bridgeD 1 : Measure (D 1 ℝ)) = _
  rw [hid]
  simp only [Measure.map_id]
  exact (Measure.map_map measurable_zeroPad measurable_vervaatD).symm

/-- For positive `N`, the grouped bridge normalizer is `N` times the ordinary tree
normalizer. Each good grouped word has a cyclic orbit of `N` equal-weight bridge representatives.
Separately, its weight is summed over the ordered-tree fiber: for example, the two ordered trees
with two white children at the root and their sole black grandchild under either white child give
the same grouped word. The normalizer factor is the orbit size, not a change of tree weight. -/
theorem natCast_mul_countNormalizer_eq_twoCoordinateNormalizer
    (w : VertexType → ℕ → ℝ≥0) {N : ℕ} (A : ℕ) (hN : 0 < N) :
    (N : ℝ≥0) * countNormalizer w .even N A =
      twoCoordinateNormalizer w N A (N - 1) := by
  exact ordinaryVervaat_countNormalizer_eq_twoCoordinateNormalizer w A hN

/-- Positivity transports from an ordinary tree cell to its grouped bridge cell. The proof
derives `0 < N` using `count_pos_of_countNormalizer_pos` and `one_le_count_rootType`, then
transports positivity through `natCast_mul_countNormalizer_eq_twoCoordinateNormalizer`. -/
theorem twoCoordinateNormalizer_pos_of_countNormalizer_pos
    (w : VertexType → ℕ → ℝ≥0) {N A : ℕ} (hc : 0 < countNormalizer w .even N A) :
    0 < twoCoordinateNormalizer w N A (N - 1) := by
  rw [← natCast_mul_countNormalizer_eq_twoCoordinateNormalizer w A
    (ordinaryVervaat_count_pos w hc)]
  exact mul_pos (by exact_mod_cast ordinaryVervaat_count_pos w hc) hc

/-- Positive ordinary black-root weight forces a positive black count. -/
theorem count_pos_of_countNormalizer_pos (w : VertexType → ℕ → ℝ≥0) {N A : ℕ}
    (hc : 0 < countNormalizer w .even N A) : 0 < N := by
  exact ordinaryVervaat_count_pos w hc

/-- Joint finite coding: the ordinary tree's residual and actual clock are the two coordinates
of the grouped bridge after rotation at one common residual minimum. The finite step follows
the cycle/packet coding of [FerayKortchemski2018]. The factor `N` arises after summing each
packet: all `N` cyclic representatives have equal weight, and distinct ordered trees in one
packet can have the same grouped word. The normalization factor therefore cancels. -/
theorem jointBridgeLaw_vervaat (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hc : 0 < countNormalizer w .even N A) (Dcirc : ℝ) :
    let _ : MeasurableSpace (CountCell .even N A) := ⊤
    let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
    (countPMF w .even N A hc).toMeasure.map (fun t =>
      pairedPath (blackResidualPath t.1.tree Dcirc) (whiteChildPrefixClock t.1.tree A)) =
    (twoCoordinateLaw w N A (N - 1)
      (twoCoordinateNormalizer_pos_of_countNormalizer_pos w hc)).toMeasure.map (fun p =>
      jointVervaatStep N Dcirc A fun i =>
        (extendIncrements (fun k => (p.val k).1) i,
          extendIncrements (fun k => (p.val k).2) i)) := by
  let _ : MeasurableSpace (CountCell .even N A) := ⊤
  let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, Measure.map_apply Measurable.of_discrete hs,
    PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toMeasure_apply_eq_toOuterMeasure]
  have hN := count_pos_of_countNormalizer_pos w hc
  simpa only [Set.preimage, Set.mem_ofPred_eq, ordinaryVervaat_treeWordPaths, ordinaryVervaat_rotatedWordPaths,
    jointVervaatStep, ordinaryResidualIncrements, ordinaryClockIncrements] using
    ordinaryVervaat_wordLaw w N A hN hc (twoCoordinateNormalizer_pos_of_countNormalizer_pos w hc)
      (natCast_mul_countNormalizer_eq_twoCoordinateNormalizer w A hN)
      (ordinaryVervaatWordPaths Dcirc A ⁻¹' s)

/-- The ordinary conditioned tree residual is the Vervaat image of the grouped bridge.
Both laws are on `D 1 ℝ`; the same finite minimum rotates all paired clock data. Index `0`
and the constant families merely adapt the sequence-indexed law to this fixed cell. -/
theorem ordinaryTreeLaw_vervaat (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hc : 0 < countNormalizer w .even N A) (Dcirc : ℝ) (hD : 0 < Dcirc) :
    ordinaryResidualPathLaw w N A hc Dcirc =
      (ordinaryResidualLaw (fun _ => w) (fun _ => N) (fun _ => A) (fun _ => Dcirc) 0
        (count_pos_of_countNormalizer_pos w hc)
        (twoCoordinateNormalizer_pos_of_countNormalizer_pos w hc)).map vervaatD := by
  let _ : MeasurableSpace (CountCell .even N A) := ⊤
  let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
  have hcont : Continuous (pairFst : D 1 (ℝ × ℝ) → D 1 ℝ) := by
    apply D.continuous_postcomp
  have hmeas := hcont.measurable
  have hj := congrArg (Measure.map pairFst) (jointBridgeLaw_vervaat w N A hc Dcirc)
  rw [Measure.map_map hmeas Measurable.of_discrete,
    Measure.map_map hmeas Measurable.of_discrete] at hj
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  rw [ordinaryResidualLaw_eq_map]
  change (countPMF w .even N A hc).toMeasure.map (fun t => blackResidualPath t.1.tree Dcirc) =
    Measure.map vervaatD _
  rw [Measure.map_map measurable_vervaatD Measurable.of_discrete]
  rw [show (fun t : CountCell .even N A => blackResidualPath t.1.tree Dcirc) =
      pairFst ∘ (fun t => pairedPath (blackResidualPath t.1.tree Dcirc)
        (whiteChildPrefixClock t.1.tree A)) by
    funext t
    apply Skorokhod.ext
    intro s
    rfl, hj]
  congr 1
  funext p
  let x : ℕ → ℕ × ℕ := fun i =>
    (extendIncrements (fun k => (p.val k).1) i, extendIncrements (fun k => (p.val k).2) i)
  symm
  apply vervaatD_ordinaryResidualPath_eq_stepPath N Dcirc x ?_ hD
  have hN := count_pos_of_countNormalizer_pos w hc
  refine ⟨N, hN, le_rfl, ?_⟩
  rw [show (ordinaryResidualIncrements N x).take N = ordinaryResidualIncrements N x by
      simp [ordinaryResidualIncrements]]
  change ((List.range N).map fun i => ((extendIncrements (fun k => (p.val k).2) i : ℕ) : ℤ)
    - 1).sum < 0
  rw [ordinaryVervaat_bridgeResidual_sum hN p]
  norm_num

/-- Ordinary residual bridge-to-excursion convergence in both the unit and padded carriers.
The unscaled limit retains `sqrt (1 + α²)`. -/
theorem tendsto_ordinaryResidualExcursionLaw
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ)
    (Dbullet Dcirc : ℕ → ℝ) (α : ℝ)
    (hN : ∀ n, 0 < N n)
    (hpos : ∀ n, 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1))
    (hbridge : Tendsto (fun n => jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))))
    (hα : Tendsto (fun n => (N n : ℝ) * Dbullet n / ((A n : ℝ) * Dcirc n))
      atTop (𝓝 α)) :
    (Tendsto (fun n => (ordinaryResidualLaw w N A Dcirc n (hN n) (hpos n)).map vervaatD)
      atTop (𝓝 (ordinaryExcursionLimitLaw α))) ∧
    Tendsto (fun n => (ordinaryResidualLaw w N A Dcirc n (hN n) (hpos n)).map paddedVervaat)
      atTop (𝓝 (paddedOrdinaryExcursionLimitLaw α)) := by
  let c : ℝ≥0 := ⟨Real.sqrt (1 + α ^ 2), Real.sqrt_nonneg _⟩
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have h := ordinaryResidualLaw_tendsto w N A Dbullet Dcirc α hN hpos hbridge hα
  rw [independentBridge_add_law] at h
  have hmap : (bridgeD c).map vervaatD = ordinaryExcursionLimitLaw α := by
    rw [ordinaryVervaat_scaledBridge_vervaat c hc, map_vervaatD_bridgeD]
    rfl
  have hv := BGW.Probability.tendsto_map_of_ae_continuousAt h
    (fun _ => measurable_vervaatD.aemeasurable) (ordinaryVervaat_scaledBridge_ae_continuousAt c hc)
  rw [hmap] at hv
  refine ⟨hv, ?_⟩
  have hz := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hv continuous_zeroPad
  apply hz.congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map measurable_zeroPad measurable_vervaatD

/-- Bridge-side helper. The residual coordinate is padded-Vervaat transformed; the second
coordinate is the unrotated `clockError` with denominator `K`. The common residual/clock
rotation is established separately by `jointBridgeLaw_vervaat` and the ordinary-tree proof;
it is not asserted by this theorem. -/
theorem tendsto_ordinaryResidualClockExcursionLaw
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A K : ℕ → ℕ)
    (Dbullet Dcirc : ℕ → ℝ) (α : ℝ)
    (hN : ∀ n, 0 < N n)
    (hpos : ∀ n, 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1))
    (hA : ∀ᶠ n in atTop, A n = K n + 1) (hK : Tendsto K atTop atTop)
    (hDb : ∀ᶠ n in atTop, 0 < Dbullet n)
    (hDbK : Tendsto (fun n => Dbullet n / (K n : ℝ)) atTop (𝓝 0))
    (hbridge : Tendsto (fun n => jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))))
    (hα : Tendsto (fun n => (N n : ℝ) * Dbullet n / ((A n : ℝ) * Dcirc n))
      atTop (𝓝 α)) :
    Tendsto (fun n => (ordinaryResidualClockLaw w N A K Dcirc n (hN n) (hpos n)).map
      (fun p => (paddedVervaat p.1, p.2))) atTop
      (𝓝 ((paddedOrdinaryExcursionLimitLaw α).prod
        (diracProba (0 : ℝ)))) := by
  let c : ℝ≥0 := ⟨Real.sqrt (1 + α ^ 2), Real.sqrt_nonneg _⟩
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have h := ordinaryJointClock_tendsto w N A K Dbullet Dcirc α hN hpos hA hK hDb hDbK
    hbridge hα
  rw [independentBridge_add_law] at h
  let F : D 1 ℝ × ℝ → D 2 ℝ × ℝ := fun p => (paddedVervaat p.1, p.2)
  have hm : Measurable F := (measurable_paddedVervaat.comp measurable_fst).prodMk measurable_snd
  have hcont : ∀ᵐ p ∂(((bridgeD c).prod (diracProba (0 : ℝ))) : Measure (D 1 ℝ × ℝ)),
      ContinuousAt F p := by
    rw [ProbabilityMeasure.toMeasure_prod]
    change ∀ᵐ p ∂((bridgeD c : Measure (D 1 ℝ)).prod (Measure.dirac 0)), _
    rw [Measure.prod_dirac]
    have hι : Measurable (fun x : D 1 ℝ => (x, (0 : ℝ))) :=
      measurable_id.prodMk measurable_const
    apply (ae_map_iff hι.aemeasurable (measurableSet_of_continuousAt F)).mpr
    filter_upwards [ordinaryVervaat_scaledBridge_ae_continuousAt c hc] with f hf
    change ContinuousAt F (f, 0)
    have hfst : ContinuousAt Prod.fst (f, (0 : ℝ)) := continuous_fst.continuousAt
    have hsnd : ContinuousAt Prod.snd (f, (0 : ℝ)) := continuous_snd.continuousAt
    exact (continuous_zeroPad.continuousAt.comp (hf.comp hfst)).prodMk hsnd
  have hv := BGW.Probability.tendsto_map_of_ae_continuousAt h
    (fun _ => hm.aemeasurable) hcont
  have hmap : (bridgeD c).map paddedVervaat = paddedOrdinaryExcursionLimitLaw α := by
    unfold paddedOrdinaryExcursionLimitLaw ordinaryExcursionLimitLaw
    rw [← map_vervaatD_bridgeD]
    change _ = (((bridgeD 1).map vervaatD).map (mulPath (c : ℝ))).map zeroPad
    rw [← ordinaryVervaat_scaledBridge_vervaat c hc]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact (Measure.map_map measurable_zeroPad measurable_vervaatD).symm
  have hprod : ((bridgeD c).prod (diracProba (0 : ℝ))).map F =
      (paddedOrdinaryExcursionLimitLaw α).prod (diracProba (0 : ℝ)) := by
    rw [← hmap]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    rw [show F = Prod.map paddedVervaat id by funext p; cases p; rfl]
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (bridgeD c : Measure (D 1 ℝ))
        (diracProba (0 : ℝ) : Measure ℝ) measurable_paddedVervaat measurable_id).symm
  exact hprod ▸ hv

/-- For positive scale, the first minimum of an ordinary tree's black residual path is terminal,
so Vervaat rotation leaves it unchanged. For negative `Dcirc`, `vervaatD` instead rotates the
negatively rescaled path at its own first minimum. -/
theorem vervaatD_blackResidualPath (t : BGW.PlaneTree) (Dcirc : ℝ) (hD : 0 < Dcirc) :
    vervaatD (blackResidualPath t Dcirc) = blackResidualPath t Dcirc := by
  exact ordinaryVervaat_blackResidual_vervaat t Dcirc hD

/-- Joint padded residual and clock law on an ordinary conditioned tree.
For `0 < Dcirc`, the tree's Łukasiewicz word has nonnegative proper prefix sums and terminal
sum `-1`, so its first minimum is terminal and `paddedVervaat` is merely zero padding. For negative
`Dcirc`, the negatively rescaled path is rotated at its own minimum. At `Dcirc = 0` the residual
and padded paths are zero. At `A = 0` the clock error is `1`. -/
noncomputable def ordinaryTreeExcursionClockLaw (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hc : 0 < countNormalizer w .even N A) (Dcirc : ℝ) :
    ProbabilityMeasure (D 2 ℝ × ℝ) :=
  let _ : MeasurableSpace (CountCell .even N A) := ⊤
  ⟨(countPMF w .even N A hc).toMeasure.map fun t =>
    (paddedVervaat (blackResidualPath t.1.tree Dcirc),
      whiteChildPrefixClockError t.1.tree A), inferInstance⟩

/-- The ordinary tree version of the joint excursion/vanishing-clock limit. Positive `Dcirc`
is needed for the exact finite Vervaat coding identity. The finite step follows
the cycle/packet coding and original `prop:final` of [FerayKortchemski2018]. The limiting step
uses the residual bridge adapter from [FerayKortchemski2018Corrigendum]. For the
clock proof, write `e_A` for the unrotated
denominator-`A` error, `e_Arot` after common rotation, and `e_K` for the bridge-side error.
On `A = K + 1` with `K > 0`, prove `e_Arot ≤ 2 * e_A` and `e_A ≤ e_K + 1 / K`, hence
`e_Arot ≤ 2 * e_K + 2 / K`, and combine this with `jointBridgeLaw_vervaat`. -/
theorem tendsto_ordinaryTreeExcursionLaw
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A K : ℕ → ℕ)
    (Dbullet Dcirc : ℕ → ℝ) (α : ℝ)
    (hc : ∀ n, 0 < countNormalizer (w n) .even (N n) (A n))
    (hA : ∀ᶠ n in atTop, A n = K n + 1) (hK : Tendsto K atTop atTop)
    (hDb : ∀ᶠ n in atTop, 0 < Dbullet n)
    (hDbK : Tendsto (fun n => Dbullet n / (K n : ℝ)) atTop (𝓝 0))
    (hDc : ∀ᶠ n in atTop, 0 < Dcirc n)
    (hbridge : Tendsto (fun n => jointBridgeLaw w N A Dbullet Dcirc n
      (count_pos_of_countNormalizer_pos (w n) (hc n))
      (twoCoordinateNormalizer_pos_of_countNormalizer_pos (w n) (hc n))) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))))
    (hα : Tendsto (fun n => (N n : ℝ) * Dbullet n / ((A n : ℝ) * Dcirc n))
      atTop (𝓝 α)) :
    Tendsto (fun n => ordinaryTreeExcursionClockLaw (w n) (N n) (A n) (hc n) (Dcirc n))
      atTop (𝓝 ((paddedOrdinaryExcursionLimitLaw α).prod
        (diracProba (0 : ℝ)))) := by
  let hN := fun n => count_pos_of_countNormalizer_pos (w n) (hc n)
  let hp := fun n => twoCoordinateNormalizer_pos_of_countNormalizer_pos (w n) (hc n)
  let _ (n : ℕ) : MeasurableSpace (CountCell .even (N n) (A n)) := ⊤
  let _ (n : ℕ) : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
  let μ (n : ℕ) : ProbabilityMeasure (CountCell .even (N n) (A n)) :=
    ⟨(countPMF (w n) .even (N n) (A n) (hc n)).toMeasure, inferInstance⟩
  let X (n : ℕ) (t : CountCell .even (N n) (A n)) :=
    paddedVervaat (blackResidualPath t.1.tree (Dcirc n))
  let Y (n : ℕ) (t : CountCell .even (N n) (A n)) :=
    whiteChildPrefixClockError t.1.tree (A n)
  let L := paddedOrdinaryExcursionLimitLaw α
  have hlim : Tendsto (fun n => (μ n).map (X n)) atTop (𝓝 L) := by
    apply (tendsto_ordinaryResidualExcursionLaw w N A Dbullet Dcirc α
      hN hp hbridge hα).2.congr'
    filter_upwards [hDc] with n hd
    have hrow := ordinaryTreeLaw_vervaat (w n) (N n) (A n) (hc n) (Dcirc n) hd
    have hcomp : (ordinaryResidualLaw w N A Dcirc n (hN n) (hp n)).map paddedVervaat =
        (ordinaryResidualPathLaw (w n) (N n) (A n) (hc n) (Dcirc n)).map zeroPad := by
      rw [hrow]
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      exact (Measure.map_map measurable_zeroPad measurable_vervaatD).symm
    rw [hcomp]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    change Measure.map zeroPad ((μ n).toMeasure.map
      (fun t : CountCell .even (N n) (A n) => blackResidualPath t.1.tree (Dcirc n))) =
      Measure.map (X n) (μ n).toMeasure
    rw [Measure.map_map measurable_zeroPad Measurable.of_discrete]
    congr 1
    funext t
    exact congrArg zeroPad (vervaatD_blackResidualPath _ _ hd).symm
  have hclock := tendsto_ordinaryResidualClockExcursionLaw w N A K Dbullet Dcirc α
    hN hp hA hK hDb hDbK hbridge hα
  have htail : ∀ ε > 0, Tendsto (fun n =>
      (μ n : Measure _).real {t | ε < dist (Y n t) (0 : ℝ)}) atTop (𝓝 0) := by
    intro ε hε
    let δ := ε / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let S : Set (D 2 ℝ × ℝ) := {p | δ ≤ p.2}
    have hS : IsClosed S := isClosed_le continuous_const continuous_snd
    have hb := ordinaryVervaat_tail_real hclock hS (ordinaryVervaat_prod_dirac_tail L hδ)
    have hrecip : Tendsto (fun n => 2 / (K n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hK)).const_mul (2 : ℝ)
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hb
    filter_upwards [hA, hK.eventually_ge_atTop 1, hrecip.eventually (gt_mem_nhds (show
      0 < ε / 2 by positivity))] with n ha hk hr
    let V : Set (D 1 (ℝ × ℝ)) := {p | ε < ordinaryVervaatPathError (pairSnd p)}
    have hV : MeasurableSet V := measurableSet_lt measurable_const
      (ordinaryVervaatPathError_measurable.comp (D.continuous_postcomp
        ⟨Prod.snd, continuous_snd⟩).measurable)
    have hEq := congrArg (fun m : Measure (D 1 (ℝ × ℝ)) => m V)
      (jointBridgeLaw_vervaat (w n) (N n) (A n) (hc n) (Dcirc n))
    rw [Measure.map_apply Measurable.of_discrete hV,
      Measure.map_apply Measurable.of_discrete hV] at hEq
    have hmap : Measurable (fun p : D 1 ℝ × ℝ => (paddedVervaat p.1, p.2)) :=
      (measurable_paddedVervaat.comp measurable_fst).prodMk measurable_snd
    rw [Measure.real, Measure.real, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hmap hS.measurableSet, ordinaryResidualClockLaw_eq_map,
      Measure.map_apply Measurable.of_discrete (hmap hS.measurableSet)]
    have hY (t) : 0 ≤ Y n t := ordinaryVervaatPathError_nonneg _
    have hleft : {t | ε < dist (Y n t) (0 : ℝ)} =
        (fun t : CountCell .even (N n) (A n) =>
          pairedPath (blackResidualPath t.1.tree (Dcirc n))
            (whiteChildPrefixClock t.1.tree (A n))) ⁻¹' V := by
      ext t
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hY t), Set.mem_preimage]
      rfl
    change ((countPMF (w n) .even (N n) (A n) (hc n)).toMeasure
      {t | ε < dist (Y n t) (0 : ℝ)}).toReal ≤ _
    rw [hleft, hEq]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro p hp'
    let x := extendTwoCoordinateIncrements p
    let r := ordinaryResidualIncrements (N n) x
    let l := ordinaryClockIncrements (N n) x
    let j := vervaatIndex r
    change ε < ordinaryVervaatPathError (stepPath (l.rotate j) (A n)) at hp'
    change δ ≤ clockError (N n) (K n) x
    have hl : l.length = N n := by simp [l, ordinaryClockIncrements]
    have hj : j ≤ l.length := by
      rw [hl]
      simpa [j, r, ordinaryResidualIncrements] using ordinaryVervaat_index_le
        (x := r) (by simpa [r, ordinaryResidualIncrements] using hN n)
    have hs : l.sum = (A n : ℤ) := ordinaryVervaat_bridgeClock_sum p
    have hs' : (l.sum : ℝ) = (A n : ℝ) := by exact_mod_cast hs
    have hnonneg : ∀ z ∈ l, 0 ≤ z := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      positivity
    have hsum : l.sum = (K n : ℤ) + 1 := by rw [hs, ha, Nat.cast_add, Nat.cast_one]
    have hrot := ordinaryVervaat_clock_rotate_bound l hj (by rw [hl]; exact hN n)
      (show 0 < (A n : ℝ) by rw [ha]; positivity) hs'
    have hden := ordinaryVervaat_clock_denominator_bound l (K n) hk hnonneg hsum
    rw [show (K n : ℝ) + 1 = (A n : ℝ) by simp [ha]] at hden
    have hstep : ordinaryVervaatPathError (stepPath l (K n)) = clockError (N n) (K n) x :=
      ordinaryVervaat_stepPath_clock _ _ _
    rw [hstep] at hden
    simp only [div_eq_mul_inv, one_mul] at hr hden
    dsimp [δ]
    linarith
  have hj := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error μ
    (fun _ => Measurable.of_discrete) (fun _ => Measurable.of_discrete) hlim htail
  have htarget : L.map (fun z => (z, (0 : ℝ))) = L.prod (diracProba (0 : ℝ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    exact (Measure.prod_dirac (μ := L.toMeasure) (0 : ℝ)).symm
  rw [htarget] at hj
  exact hj

/-- The bounded-cell ordinary excursion premise. For each fixed box, `hc` is the original
positive-count witness. The hypotheses are the corresponding grouped bridge limits, not an
ordinary excursion assumption. The conclusion uses the same exact indices and clock denominator.
The caller must derive the bridge limit separately for every fixed shifted cell; one
unshifted `hbridge` and arithmetic alone do not provide those shifted-cell local limit
inputs. Already `(a,U,V) = (0,0,0)` has black count `N-1`, so the unshifted row supplies
no instance of it directly. Fixed shifts preserve the bulk endpoint regime, and geometric
weights make cells with two positive counts positive. To discharge `hordinary`, apply
this theorem for every `C`, choose the corresponding `n₀` and `hc`, and package the results
as `∀ C, ∃ n₀, ∃ hc, ...`. Uniformity over each finite box follows by taking finitely many
convergence thresholds. -/
theorem ordinaryExcursionClock_boundedCell
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ)
    (Dbullet Dcirc : ℕ → ℝ) (α : ℝ)
    (C n₀ : ℕ)
    (hc : ∀ (n : Set.Ici n₀) (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C →
      0 < countNormalizer (w n) .even (N n - 1 - V) (A n - a - U))
    (hA : Tendsto A atTop atTop)
    (hbridge : ∀ (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C),
      Tendsto (fun n : Set.Ici n₀ => jointBridgeLaw
        w (fun m => N m - 1 - V) (fun m => A m - a - U)
        Dbullet Dcirc n
        (count_pos_of_countNormalizer_pos (w n.1) (hc n a U V ha hU hV))
        (twoCoordinateNormalizer_pos_of_countNormalizer_pos (w n.1)
          (hc n a U V ha hU hV))) atTop
        (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))))
    (hα : ∀ (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C → Tendsto
      (fun n : Set.Ici n₀ => ((N n - 1 - V : ℕ) : ℝ) * Dbullet n /
        (((A n - a - U : ℕ) : ℝ) * Dcirc n)) atTop (𝓝 α))
    (hDbK : ∀ (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C → Tendsto
      (fun n : Set.Ici n₀ => Dbullet n / (((A n - a - U : ℕ) - 1 : ℕ) : ℝ))
      atTop (𝓝 0))
    (hDb : ∀ (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C →
      ∀ᶠ n : Set.Ici n₀ in atTop, 0 < Dbullet n)
    (hDc : ∀ (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C →
      ∀ᶠ n : Set.Ici n₀ in atTop, 0 < Dcirc n)
    (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C) :
    (Tendsto (fun n : Set.Ici n₀ => ordinaryResidualPathLaw (w n)
      (N n - 1 - V) (A n - a - U) (hc n a U V ha hU hV) (Dcirc n)) atTop
      (𝓝 (ordinaryExcursionLimitLaw α))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : Set.Ici n₀ =>
      ENNReal.toReal (PMF.toOuterMeasure
        (countPMF (w n) .even (N n - 1 - V) (A n - a - U) (hc n a U V ha hU hV))
        {s | ε ≤ whiteChildPrefixClockError s.1.tree (A n - a - U)})) atTop (𝓝 0) := by
  let i (k : ℕ) : Set.Ici n₀ := ⟨k + n₀, Nat.le_add_left _ _⟩
  let j (n : Set.Ici n₀) : ℕ := n.1 - n₀
  have hi : Tendsto i atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b.1] with k hk
    change b.1 ≤ k + n₀
    omega
  have hj : Tendsto j atTop atTop :=
    (tendsto_sub_atTop_nat n₀).comp (tendsto_comp_val_Ici_atTop.mpr tendsto_id)
  have hij (n : Set.Ici n₀) : i (j n) = n := Subtype.ext (Nat.sub_add_cancel n.2)
  let w' k := w (i k)
  let N' k := N (i k) - 1 - V
  let A' k := A (i k) - a - U
  let K' k := A' k - 1
  let Db' k := Dbullet (i k)
  let Dc' k := Dcirc (i k)
  have hc' k := hc (i k) a U V ha hU hV
  have hN' k := count_pos_of_countNormalizer_pos (w' k) (hc' k)
  have hp' k := twoCoordinateNormalizer_pos_of_countNormalizer_pos (w' k) (hc' k)
  have hbridge' : Tendsto (fun k => jointBridgeLaw w' N' A' Db' Dc' k (hN' k) (hp' k)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) :=
    (hbridge a U V ha hU hV).comp hi
  have hα' := (hα a U V ha hU hV).comp hi
  have hDc' := hi.eventually (hDc a U V ha hU hV)
  have hpath := (tendsto_ordinaryResidualExcursionLaw w' N' A' Db' Dc' α
    hN' hp' hbridge' hα').1
  have hpath' : Tendsto (fun k => ordinaryResidualPathLaw (w' k) (N' k) (A' k) (hc' k) (Dc' k))
      atTop (𝓝 (ordinaryExcursionLimitLaw α)) := by
    apply hpath.congr'
    filter_upwards [hDc'] with k hk
    exact (ordinaryTreeLaw_vervaat _ _ _ (hc' k) _ hk).symm
  refine ⟨(hpath'.comp hj).congr fun n => ?_, ?_⟩
  · change ordinaryResidualPathLaw (w (i (j n))) (N (i (j n)) - 1 - V)
      (A (i (j n)) - a - U) (hc (i (j n)) a U V ha hU hV) (Dcirc (i (j n))) = _
    rw [hij]
  intro ε hε
  have hA' : Tendsto A' atTop atTop :=
    (tendsto_sub_atTop_nat U).comp ((tendsto_sub_atTop_nat a).comp
      (hA.comp ((tendsto_comp_val_Ici_atTop.mpr tendsto_id).comp hi)))
  have hK' : Tendsto K' atTop atTop := (tendsto_sub_atTop_nat 1).comp hA'
  have hAeq : ∀ᶠ k in atTop, A' k = K' k + 1 := by
    filter_upwards [hA'.eventually_ge_atTop 1] with k hk
    exact (Nat.sub_add_cancel hk).symm
  have ht := tendsto_ordinaryTreeExcursionLaw w' N' A' K' Db' Dc' α hc' hAeq hK'
    (hi.eventually (hDb a U V ha hU hV)) ((hDbK a U V ha hU hV).comp hi)
    hDc' hbridge' hα'
  let S : Set (D 2 ℝ × ℝ) := {p | ε ≤ p.2}
  have hS : IsClosed S := isClosed_le continuous_const continuous_snd
  have htail := ordinaryVervaat_tail_real ht hS (ordinaryVervaat_prod_dirac_tail _ hε)
  refine (htail.comp hj).congr fun n => ?_
  change (ordinaryTreeExcursionClockLaw (w (i (j n))) (N (i (j n)) - 1 - V)
    (A (i (j n)) - a - U) (hc (i (j n)) a U V ha hU hV) (Dcirc (i (j n))) : Measure _).real S = _
  rw [hij]
  let _ : MeasurableSpace (CountCell .even (N n - 1 - V) (A n - a - U)) := ⊤
  change (Measure.map (fun t =>
      (paddedVervaat (blackResidualPath t.1.tree (Dcirc n)),
        whiteChildPrefixClockError t.1.tree (A n - a - U)))
      (countPMF (w n) .even (N n - 1 - V) (A n - a - U) (hc n a U V ha hU hV)).toMeasure
      S).toReal = _
  rw [Measure.map_apply Measurable.of_discrete hS.measurableSet,
    PMF.toMeasure_apply_eq_toOuterMeasure]
  rfl

/-- Shifted-root transfer through total variation. The application takes the ordinary and
shifted-root padded path laws as the two sequences; total variation controls every path event. -/
theorem tendsto_shiftedRootExcursionLaw_of_tv
    (ordinary shifted : ℕ → ProbabilityMeasure (D 2 ℝ))
    (limit : ProbabilityMeasure (D 2 ℝ))
    (hordinary : Tendsto ordinary atTop (𝓝 limit))
    (htv : Tendsto (fun n => tvDist (ordinary n).toMeasure (shifted n).toMeasure)
      atTop (𝓝 0)) :
    Tendsto shifted atTop (𝓝 limit) := by
  exact ordinaryVervaat_tendsto_of_tv hordinary htv

end BGW.Multitype.TwoType
