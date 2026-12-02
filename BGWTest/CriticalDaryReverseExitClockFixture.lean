/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Notation
import BGW.BranchingRandomWalk.CriticalDaryReverseExitWindowFunctionals
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindowFunctionals
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Measure.GiryMonad
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCore
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxLaw
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCarriers

/-!
# Retained ternary siblings and their sampled clock

The selected litter in a one-step retained window is lifted to the samples of the shared-shift
reproduction law, with its independent descendant fields still attached.
-/

noncomputable section

local instance : MeasurableSpace (List ℕ) := ⊤

open BGW.BranchingRandomWalk BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitNarrow

private theorem hd3 : 2 ≤ 3 := by norm_num

/-! ## Retained ternary siblings under the conditional joint law -/

private abbrev fixtureTiltedLaw : Measure CriticalMarkedField :=
  tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw 3 hd3) (sharedShiftCriticalTilt 3)
    (criticalDaryLaw_isCriticalLaw 3 hd3).intensity_eq 0

private abbrev fixtureSelectedKernel : Kernel ℝ (Reproduction × ℕ) :=
  selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw 3 hd3) (sharedShiftCriticalTilt 3)
    (criticalDaryLaw_isCriticalLaw 3 hd3).intensity_eq

private def fixtureRootWeight (j : ℕ) (r : Reproduction) : ℝ≥0∞ :=
  if 1 ≤ j ∧ j ≤ r.1 then ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 3 * r.2 (j - 1)))
  else 0

private theorem fixtureMeasurableRootWeight (j : ℕ) : Measurable (fixtureRootWeight j) := by
  unfold fixtureRootWeight
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (MeasurableSet.of_discrete (s := {n : ℕ | 1 ≤ j ∧ j ≤ n})).preimage measurable_fst
  · exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul ((measurable_pi_apply (j - 1)).comp measurable_snd)).exp)

private theorem fixtureTiltedVertexWeight_one (ω : ReproductionField) (j : ℕ) :
    tiltedVertexWeight (sharedShiftCriticalTilt 3) 0 1 ω [j] = fixtureRootWeight j (ω []) := by
  have hp : ([j].length = 1 ∧ Present (tree ω) [j]) ↔ (1 ≤ j ∧ j ≤ (ω []).1) := by
    simp [degree_tree]
  unfold tiltedVertexWeight fixtureRootWeight
  by_cases h : 1 ≤ j ∧ j ≤ (ω []).1
  · rw [ite_eq_left (hp.mpr h), ite_eq_left h]
    simp [position_cons]
  · rw [ite_eq_right (fun h' => h (hp.mp h')), ite_eq_right h]

private theorem fixtureMeasurableSet_root_gen {S : Set Reproduction} (hS : MeasurableSet S) :
    MeasurableSet[criticalGenerationMeasurableSpace 1]
      {ω : ReproductionField | restrictActive (ω []) ∈ S} := by
  unfold criticalGenerationMeasurableSpace
  refine ⟨{f | f [] ∈ Sum.inl '' S}, (measurable_pi_apply ([] : Address)) hS.inl_image, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, criticalGenerationRestriction]
  rw [ite_eq_left (by simp)]
  exact Sum.inl_injective.mem_set_image

private theorem fixtureTiltedLaw_slice (j : ℕ) {S : Set Reproduction}
    (hS : MeasurableSet S) :
    fixtureTiltedLaw {m | restrictActive (m.1 []) ∈ S ∧ m.2 0 = j} =
      ∫⁻ r in restrictActive ⁻¹' S, fixtureRootWeight j r ∂sharedShiftCriticalDaryLaw 3 hd3 := by
  have hset : {m : CriticalMarkedField | restrictActive (m.1 []) ∈ S ∧ m.2 0 = j} =
      {m | m.1 ∈ {ω : ReproductionField | restrictActive (ω []) ∈ S} ∧
        criticalSpineAddress m.2 1 = [j]} := by
    ext m
    simp [criticalSpineAddress]
  rw [hset, tiltedMarkedFieldLaw_generation_spine_selection _ _ _ 0 1 [j] _
    (fixtureMeasurableSet_root_gen hS)]
  simp_rw [fixtureTiltedVertexWeight_one]
  have hmap := setLIntegral_map (μ := fieldLaw (sharedShiftCriticalDaryLaw 3 hd3))
    (hS.preimage measurable_restrictActive) (fixtureMeasurableRootWeight j)
    (measurable_pi_apply ([] : Address))
  rw [fieldLaw_map_root] at hmap
  exact hmap.symm

private theorem fixtureMeasurableRootLitterMark : Measurable criticalRootLitterMark :=
  (measurable_restrictActive.comp ((measurable_pi_apply ([] : Address)).comp measurable_fst)).prodMk
    ((measurable_pi_apply 0).comp measurable_snd)

private theorem fixtureTiltedLaw_map_mark :
    fixtureTiltedLaw.map criticalRootLitterMark =
      Measure.sum (fun j : ℕ =>
        ((sharedShiftCriticalDaryLaw 3 hd3).withDensity (fixtureRootWeight j)).map
          (fun r => (restrictActive r, j))) := by
  ext E hE
  rw [Measure.map_apply fixtureMeasurableRootLitterMark hE, Measure.sum_apply _ hE]
  let piece : ℕ → Set CriticalMarkedField := fun j =>
    {m | restrictActive (m.1 []) ∈ (fun r => (r, j)) ⁻¹' E ∧ m.2 0 = j}
  have hpiece (j : ℕ) : MeasurableSet (piece j) :=
    ((measurable_prodMk_right hE).preimage
      (measurable_restrictActive.comp ((measurable_pi_apply ([] : Address)).comp
        measurable_fst))).inter
      ((measurableSet_singleton j).preimage ((measurable_pi_apply 0).comp measurable_snd))
  have hdisj : Pairwise (Function.onFun Disjoint piece) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun m hi hj => hij (hi.2.symm.trans hj.2)
  have hU : criticalRootLitterMark ⁻¹' E = ⋃ j : ℕ, piece j := by
    ext m
    simp only [Set.mem_preimage, Set.mem_iUnion, piece, Set.mem_ofPred_eq,
      criticalRootLitterMark]
    constructor
    · intro h
      exact ⟨m.2 0, h, rfl⟩
    · rintro ⟨j, h, rfl⟩
      exact h
  rw [hU, measure_iUnion hdisj hpiece]
  congr 1
  funext j
  have hgj : Measurable (fun r : Reproduction => (restrictActive r, j)) :=
    measurable_restrictActive.prodMk measurable_const
  change fixtureTiltedLaw {m | restrictActive (m.1 []) ∈ (fun r => (r, j)) ⁻¹' E ∧ m.2 0 = j} = _
  rw [fixtureTiltedLaw_slice j (measurable_prodMk_right hE), Measure.map_apply hgj hE,
    withDensity_apply _ (hgj hE)]
  rfl

/-- A valid ternary selected litter and a one-based selected-child direction. -/
private def fixtureTernaryMarkOK (mark : Reproduction × ℕ) : Prop :=
  mark.1.1 = 3 ∧ 1 ≤ mark.2 ∧ mark.2 ≤ 3

private theorem fixtureMeasurableSet_ternaryMarkOK :
    MeasurableSet {mark | fixtureTernaryMarkOK mark} := by
  exact ((measurableSet_singleton 3).preimage (measurable_fst.comp measurable_fst)).inter
    (((MeasurableSet.of_discrete (s := {j : ℕ | 1 ≤ j})).preimage measurable_snd).inter
      ((MeasurableSet.of_discrete (s := {j : ℕ | j ≤ 3})).preimage measurable_snd))

private theorem fixture_ae_tilted_markOK :
    ∀ᵐ m ∂fixtureTiltedLaw, fixtureTernaryMarkOK (criticalRootLitterMark m) := by
  have hcount : ∀ᵐ r ∂sharedShiftCriticalDaryLaw 3 hd3, r.1 = 3 := by
    have hs : MeasurableSet {k : ℕ | k = 3} := measurableSet_singleton _
    rw [← ae_map_iff measurable_fst.aemeasurable hs,
      (criticalDaryLaw_isCriticalLaw 3 hd3).count, ae_dirac_iff hs]
  have hmapped : ∀ᵐ mark ∂fixtureTiltedLaw.map criticalRootLitterMark,
      mark.1.1 = 3 := by
    rw [fixtureTiltedLaw_map_mark, Measure.ae_sum_iff]
    intro j
    have hgj : Measurable (fun r : Reproduction => (restrictActive r, j)) :=
      measurable_restrictActive.prodMk measurable_const
    apply (ae_map_iff hgj.aemeasurable
      ((measurableSet_singleton 3).preimage (measurable_fst.comp measurable_fst))).mpr
    apply (ae_withDensity_iff (fixtureMeasurableRootWeight j)).mpr
    filter_upwards [hcount] with r hr
    intro _
    simpa only [Function.comp_apply, restrictActive_count, Set.mem_singleton_iff] using hr
  have hcount' : ∀ᵐ m ∂fixtureTiltedLaw, (criticalRootLitterMark m).1.1 = 3 :=
    (ae_map_iff fixtureMeasurableRootLitterMark.aemeasurable
      ((measurableSet_singleton 3).preimage (measurable_fst.comp measurable_fst))).mp hmapped
  filter_upwards [hcount', ae_tiltedMarkedRay (sharedShiftCriticalDaryLaw 3 hd3)
    (sharedShiftCriticalTilt 3) (criticalDaryLaw_isCriticalLaw 3 hd3).intensity_eq 0]
    with m hc hm
  have hv : Present (tree m.1) [m.2 0] := hm 1
  rw [present_cons, degree_tree] at hv
  have hc' : (m.1 []).1 = 3 := by simpa only [criticalRootLitterMark, restrictActive_count] using hc
  exact ⟨hc, hv.1, by simpa only [criticalRootLitterMark, hc'] using hv.2.1⟩

private theorem fixture_ae_selected_markOK :
    ∀ᵐ y ∂criticalDaryStepLaw 3 hd3, ∀ᵐ mark ∂fixtureSelectedKernel y,
      fixtureTernaryMarkOK mark := by
  let _ : IsProbabilityMeasure (criticalDaryStepLaw 3 hd3) := criticalDaryStepLaw_probability 3 hd3
  let _ : IsMarkovKernel fixtureSelectedKernel := by
    exact selectedIncrementSiblingKernel_isMarkov (sharedShiftCriticalDaryLaw 3 hd3)
      (sharedShiftCriticalTilt 3) (criticalDaryLaw_isCriticalLaw 3 hd3).intensity_eq
  have hpair : Measurable (fun m : CriticalMarkedField =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) :=
    (LhutTransform.measurable_markedPosition 0 1).prodMk fixtureMeasurableRootLitterMark
  have hsource : ∀ᵐ q ∂fixtureTiltedLaw.map (fun m =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)),
      fixtureTernaryMarkOK q.2 := by
    apply (ae_map_iff hpair.aemeasurable
      (fixtureMeasurableSet_ternaryMarkOK.preimage measurable_snd)).mpr
    exact fixture_ae_tilted_markOK
  rw [selectedIncrementSiblingKernel_jointLaw] at hsource
  have hκm : Measurable (fun y => (fixtureSelectedKernel y).map (fun mark => (y, mark))) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have happly (y : ℝ) : (fixtureSelectedKernel y).map (fun mark => (y, mark)) B =
        fixtureSelectedKernel y (Prod.mk y ⁻¹' B) :=
      Measure.map_apply measurable_prodMk_left hB
    simp_rw [happly]
    exact Kernel.measurable_kernel_prodMk_left hB
  have hrows := Measure.ae_ae_of_ae_bind hκm.aemeasurable hsource
  filter_upwards [hrows] with y hy
  exact (ae_map_iff measurable_prodMk_left.aemeasurable
    (fixtureMeasurableSet_ternaryMarkOK.preimage measurable_snd)).mp hy

private def fixtureKernelBadSet : Set ℝ :=
  toMeasurable (criticalDaryStepLaw 3 hd3) {y |
    ¬∀ᵐ mark ∂fixtureSelectedKernel y, fixtureTernaryMarkOK mark}

private theorem fixtureMeasurableSet_kernelBadSet : MeasurableSet fixtureKernelBadSet :=
  measurableSet_toMeasurable _ _

private theorem fixtureMeasure_kernelBadSet : criticalDaryStepLaw 3 hd3 fixtureKernelBadSet = 0 := by
  rw [fixtureKernelBadSet, measure_toMeasurable, ← ae_iff]
  exact fixture_ae_selected_markOK

private theorem fixtureMarkOK_of_notMem_badSet {y : ℝ} (hy : y ∉ fixtureKernelBadSet) :
    ∀ᵐ mark ∂fixtureSelectedKernel y, fixtureTernaryMarkOK mark := by
  by_contra hne
  exact hy (subset_toMeasurable _ _ hne)

private theorem fixture_ae_walkTransform_notMem {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} {Q : Measure (ℕ → ℝ)} {x : ℝ}
    (hQ : IsPositiveWalkTransform μ h Q x) {A : Set ℝ} (hA : MeasurableSet A)
    (hμA : μ A = 0) : ∀ᵐ ξ ∂Q, ∀ j : ℕ, ξ j ∉ A := by
  classical
  let _ : IsProbabilityMeasure Q := hQ.1
  rw [ae_all_iff]
  intro j
  let jj : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
  let g : (Fin (j + 1 + 1) → ℝ) → ℝ := fun p =>
    if p jj.succ - p jj.castSucc ∈ A then 1 else 0
  have hg : Measurable g := measurable_const.ite
    (hA.preimage ((measurable_pi_apply _).sub (measurable_pi_apply _))) measurable_const
  have hgb : ∃ C : ℝ, ∀ p, |g p| ≤ C :=
    ⟨1, fun p => by dsimp [g]; split_ifs <;> simp⟩
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hPmap : ∀ᵐ z ∂P.map (fun ξ : ℕ → ℝ => ξ j), z ∉ A := by
    rw [Measure.infinitePi_map_eval]
    exact measure_eq_zero_iff_ae_notMem.mp hμA
  have hP : ∀ᵐ ξ ∂P, ξ j ∉ A :=
    (ae_map_iff (μ := P) (measurable_pi_apply j).aemeasurable hA.compl).mp hPmap
  have hzero :
      (∫ ξ, (if ∀ k ≤ j + 1, 0 ≤ walkPositions x ξ k then
          h (walkPositions x ξ (j + 1)) else 0) *
        g (fun i => walkPositions x ξ i.val) ∂P) = 0 := by
    calc
      _ = ∫ _ξ, (0 : ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards [hP] with ξ hξ
        have hg0 : g (fun i => walkPositions x ξ i.val) = 0 := by
          simp [g, jj, walkPositions_succ, hξ]
        rw [hg0, mul_zero]
      _ = 0 := integral_zero _ _
  have hint := hQ.2 (j + 1) g hg hgb
  rw [hzero, zero_div] at hint
  let Aj := {ξ : ℕ → ℝ | ξ j ∈ A}
  have hAj : MeasurableSet Aj := hA.preimage (measurable_pi_apply j)
  have hI : (fun ξ => g (fun i => walkPositions x ξ i.val)) =
      Aj.indicator (1 : (ℕ → ℝ) → ℝ) := by
    funext ξ
    by_cases hξ : ξ j ∈ A <;>
      simp [g, hξ, Aj, jj, walkPositions_succ]
  rw [hI, integral_indicator_one hAj, measureReal_def] at hint
  have hQA : Q Aj = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hint).resolve_right (measure_ne_top _ _)
  exact measure_eq_zero_iff_ae_notMem.mp hQA

private theorem fixtureReverseWindowIncrement_zero {n : ℕ} (ξ : ℕ → ℝ)
    (hτ : firstStrictAbove 2 (walkPositions 0 ξ) = (n : ℕ∞)) (hn : 1 ≤ n) :
    criticalReverseWindowIncrement 1 (strictAboveReverseExit 2 0 1 ξ) 0 = ξ (n - 1) := by
  rw [strictAboveReverseExit_eq_of_hit 2 0 1 n ξ hτ hn]
  simp only [criticalReverseWindowIncrement_def, Fin.val_zero, ↓reduceDIte]
  change walkPositions 0 ξ n - walkPositions 0 ξ (n - 1) = ξ (n - 1)
  have hnpred : n - 1 + 1 = n := by omega
  calc
    walkPositions 0 ξ n - walkPositions 0 ξ (n - 1) =
        walkPositions 0 ξ (n - 1 + 1) - walkPositions 0 ξ (n - 1) := by rw [hnpred]
    _ = ξ (n - 1) := by rw [walkPositions_succ]; ring

private theorem fixture_ae_history_increment_notMem {A : Set ℝ}
    (hA : MeasurableSet A) (hnull : criticalDaryStepLaw 3 hd3 A = 0) :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw 3 hd3 0).restrict
      (markedStrictAboveHistoryEvent 2 0 1)).map (markedStrictAboveReverseExit 2 0 1),
      criticalReverseWindowIncrement 1 z 0 ∉ A := by
  let _ : IsProbabilityMeasure (criticalDaryStepLaw 3 hd3) := criticalDaryStepLaw_probability 3 hd3
  have hwalk : @IsPositiveWalkTransform (criticalDaryStepLaw 3 hd3)
      (criticalDaryStepLaw_probability 3 hd3)
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt 3) * y else 0)
      ((criticalDaryPositiveMarkedFieldLaw 3 hd3 0).map (criticalMarkedIncrements 0)) 0 := by
    rw [criticalDaryPositiveMarkedFieldLaw_eq]
    exact positiveMarkedFieldLaw_walkTransform (sharedShiftCriticalDaryLaw 3 hd3)
      (sharedShiftCriticalTilt 3) (criticalDaryLaw_isCriticalLaw 3 hd3).intensity_eq
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt 3) * y else 0)
      (criticalDary_laplaceLaw_killedHarmonic 3 hd3) (le_refl 0)
  have hQ := fixture_ae_walkTransform_notMem hwalk hA
    hnull
  have hinc : Measurable (criticalMarkedIncrements (0 : ℝ)) := Measurable.of_eval fun n =>
    (LhutTransform.measurable_markedPosition 0 (n + 1)).sub
      (LhutTransform.measurable_markedPosition 0 n)
  have hsteps : ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw 3 hd3 0, ∀ j : ℕ,
      criticalMarkedIncrements 0 m j ∉ A := by
    filter_upwards [ae_of_ae_map hinc.aemeasurable hQ] with m hm
    exact hm
  have hfin : ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw 3 hd3 0,
      firstStrictAbove 2 (walkPositions 0 (criticalMarkedIncrements 0 m)) ≠ ⊤ := by
    have hμ : criticalDaryPositiveMarkedFieldLaw 3 hd3 0 =
        CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw 3 hd3 0 := by
      rw [criticalDaryPositiveMarkedFieldLaw_eq, CriticalDaryMarkedField.criticalDaryPositiveMarkedFieldLaw,
        ite_eq_left (le_refl 0)]
    rw [hμ]
    filter_upwards [CriticalDaryMarkedField.ae_criticalDaryPositiveMarkedFieldLaw_crossing 3 hd3 (le_refl 0)
      (by norm_num : (0 : ℝ) < 2)] with m hm
    rw [walkPositions_criticalMarkedIncrements]
    rw [CriticalDaryReverseExitWindow.firstStrictAbove_eq_time m hm]
    exact ENat.natCast_ne_top _
  have hP : ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw 3 hd3 0,
      m ∈ markedStrictAboveHistoryEvent 2 0 1 →
        criticalReverseWindowIncrement 1 (markedStrictAboveReverseExit 2 0 1 m) 0 ∉
          A := by
    filter_upwards [hsteps, hfin] with m hs hf hmH
    let n := (firstStrictAbove 2 (walkPositions 0 (criticalMarkedIncrements 0 m))).toNat
    have hτ : firstStrictAbove 2 (walkPositions 0 (criticalMarkedIncrements 0 m)) =
        (n : ℕ∞) := ENat.natCast_toNat_eq_self.mpr hf |>.symm
    rw [mem_markedStrictAboveHistoryEvent, ← walkPositions_criticalMarkedIncrements] at hmH
    have hn : 1 < n := by
      have h' : (1 : ℕ∞) < (n : ℕ∞) := hτ ▸ hmH
      exact_mod_cast h'
    rw [markedStrictAboveReverseExit_eq_strictAboveReverseExit,
      fixtureReverseWindowIncrement_zero _ hτ (by omega)]
    exact hs (n - 1)
  have hsource : ∀ᵐ m ∂(criticalDaryPositiveMarkedFieldLaw 3 hd3 0).restrict
      (markedStrictAboveHistoryEvent 2 0 1),
      criticalReverseWindowIncrement 1 (markedStrictAboveReverseExit 2 0 1 m) 0 ∉
        A := by
    filter_upwards [ae_restrict_of_ae hP,
      ae_restrict_mem (measurableSet_markedStrictAboveHistoryEvent 2 0 1)] with m hm hmH
    exact hm hmH
  have hmeas : Measurable (fun z : ℝ × (Fin 1 → ℝ) =>
      criticalReverseWindowIncrement 1 z 0) := by
    classical
    simp only [criticalReverseWindowIncrement_def]
    fun_prop
  exact (ae_map_iff (measurable_markedStrictAboveReverseExit 2 0 1).aemeasurable
    (hA.compl.preimage hmeas)).mpr hsource

private theorem fixture_ae_history_kernelGood :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw 3 hd3 0).restrict
      (markedStrictAboveHistoryEvent 2 0 1)).map (markedStrictAboveReverseExit 2 0 1),
      criticalReverseWindowIncrement 1 z 0 ∉ fixtureKernelBadSet :=
  fixture_ae_history_increment_notMem fixtureMeasurableSet_kernelBadSet fixtureMeasure_kernelBadSet

/-- All active siblings and their starts from the observed parent position. -/
private def fixtureRetainedTernaryOK (L : ℝ) (z : ℝ × (Fin 1 → ℝ))
    (w : CriticalReverseWindowData) : Prop :=
  (w.1.2.2 0).1.1 = 3 ∧ ∀ j : Fin 3, (j : ℕ) + 1 ≠ w.1.2.1 0 →
    criticalReverseWindowDataSibling 1 w.1 (0, (j : ℕ) + 1) ∧
    w.2.2 (0, (j : ℕ) + 1) = L - (z.2 0 - z.1) + (w.1.2.2 0).1.2 j

private theorem fixtureMeasurableSet_dataSibling (K : ℕ) (kj : ℕ × ℕ) :
    MeasurableSet {d : CriticalReverseWindowStoppedData |
      criticalReverseWindowDataSibling K d kj} := by
  classical
  by_cases hj : 1 ≤ kj.2
  · have htime : MeasurableSet {d : CriticalReverseWindowStoppedData | kj.1 < d.1} :=
      measurableSet_lt measurable_const measurable_fst
    have hdir : Measurable (fun d : CriticalReverseWindowStoppedData => d.2.1 kj.1) :=
      (measurable_pi_apply kj.1).comp (measurable_fst.comp measurable_snd)
    have hne : MeasurableSet {d : CriticalReverseWindowStoppedData |
        kj.2 ≠ d.2.1 kj.1} := (measurableSet_eq_fun measurable_const hdir).compl
    have hobs : Measurable (fun d : CriticalReverseWindowStoppedData => d.2.2 kj.1) :=
      (measurable_pi_apply kj.1).comp (measurable_snd.comp measurable_snd)
    have hbool : MeasurableSet {d : CriticalReverseWindowStoppedData |
        (d.2.2 kj.1).2} := measurableSet_eq_fun (measurable_snd.comp hobs) measurable_const
    have hcount : MeasurableSet {d : CriticalReverseWindowStoppedData |
        kj.2 ≤ (d.2.2 kj.1).1.1} := measurableSet_le measurable_const
      (measurable_fst.comp (measurable_fst.comp hobs))
    have hlast : MeasurableSet {d : CriticalReverseWindowStoppedData |
        d.1 - K < kj.1 + 1 ∧ kj.1 + 1 ≤ d.1} :=
      (measurableSet_lt (measurable_fst.sub measurable_const) measurable_const).inter
        (measurableSet_le measurable_const measurable_fst)
    simpa only [criticalReverseWindowDataSibling_iff, criticalReverseWindowOffSpineSibling_iff,
      hj, true_and, Set.inter_def, Set.mem_ofPred_eq, and_assoc] using
    ((((htime.inter hne).inter hbool).inter hcount).inter hlast)
  · simp [criticalReverseWindowDataSibling_iff, criticalReverseWindowOffSpineSibling_iff, hj]

private theorem fixtureMeasurableSet_retainedTernaryOK (L : ℝ) (z : ℝ × (Fin 1 → ℝ)) :
    MeasurableSet {w | fixtureRetainedTernaryOK L z w} := by
  have hstart (kj : ℕ × ℕ) : Measurable (fun w : CriticalReverseWindowData => w.2.2 kj) :=
    (measurable_pi_apply kj).comp (measurable_snd.comp measurable_snd)
  have hlitter : Measurable (fun w : CriticalReverseWindowData => (w.1.2.2 0).1) :=
    measurable_fst.comp ((measurable_pi_apply 0).comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hselected : Measurable (fun w : CriticalReverseWindowData => w.1.2.1 0) :=
    (measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hactive (j : ℕ) : Measurable (fun w : CriticalReverseWindowData =>
      (w.1.2.2 0).1.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp hlitter)
  have hclock (kj : ℕ × ℕ) (j : ℕ) : MeasurableSet {w : CriticalReverseWindowData |
      w.2.2 kj = L - (z.2 0 - z.1) + (w.1.2.2 0).1.2 j} :=
    measurableSet_eq_fun (hstart kj) (measurable_const.add (hactive j))
  have hclause (j : Fin 3) : MeasurableSet {w : CriticalReverseWindowData |
      (j : ℕ) + 1 ≠ w.1.2.1 0 →
        criticalReverseWindowDataSibling 1 w.1 (0, (j : ℕ) + 1) ∧
        w.2.2 (0, (j : ℕ) + 1) = L - (z.2 0 - z.1) + (w.1.2.2 0).1.2 j} := by
    have hne : MeasurableSet {w : CriticalReverseWindowData |
        (j : ℕ) + 1 ≠ w.1.2.1 0} :=
      (measurableSet_eq_fun measurable_const hselected).compl
    have hs : MeasurableSet {w : CriticalReverseWindowData |
        criticalReverseWindowDataSibling 1 w.1 (0, (j : ℕ) + 1)} :=
      (fixtureMeasurableSet_dataSibling 1 (0, (j : ℕ) + 1)).preimage
        (measurable_fst : Measurable (fun w : CriticalReverseWindowData => w.1))
    rw [show {w : CriticalReverseWindowData | (j : ℕ) + 1 ≠ w.1.2.1 0 →
        criticalReverseWindowDataSibling 1 w.1 (0, (j : ℕ) + 1) ∧
        w.2.2 (0, (j : ℕ) + 1) = L - (z.2 0 - z.1) + (w.1.2.2 0).1.2 j} =
      {w | (j : ℕ) + 1 ≠ w.1.2.1 0}ᶜ ∪
        ({w | criticalReverseWindowDataSibling 1 w.1 (0, (j : ℕ) + 1)} ∩
          {w | w.2.2 (0, (j : ℕ) + 1) =
            L - (z.2 0 - z.1) + (w.1.2.2 0).1.2 j}) by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
        imp_iff_not_or]]
    exact hne.compl.union (hs.inter (hclock (0, (j : ℕ) + 1) j))
  have hcount : MeasurableSet {w : CriticalReverseWindowData | (w.1.2.2 0).1.1 = 3} :=
    measurableSet_eq_fun (measurable_fst.comp hlitter) measurable_const
  have hall : MeasurableSet {w : CriticalReverseWindowData | ∀ j : Fin 3,
      (j : ℕ) + 1 ≠ w.1.2.1 0 →
        criticalReverseWindowDataSibling 1 w.1 (0, (j : ℕ) + 1) ∧
        w.2.2 (0, (j : ℕ) + 1) = L - (z.2 0 - z.1) + (w.1.2.2 0).1.2 j} := by
    rw [show {w : CriticalReverseWindowData | ∀ j : Fin 3,
        (j : ℕ) + 1 ≠ w.1.2.1 0 →
          criticalReverseWindowDataSibling 1 w.1 (0, (j : ℕ) + 1) ∧
          w.2.2 (0, (j : ℕ) + 1) = L - (z.2 0 - z.1) + (w.1.2.2 0).1.2 j} =
        ⋂ j : Fin 3, {w | (j : ℕ) + 1 ≠ w.1.2.1 0 →
          criticalReverseWindowDataSibling 1 w.1 (0, (j : ℕ) + 1) ∧
          w.2.2 (0, (j : ℕ) + 1) = L - (z.2 0 - z.1) + (w.1.2.2 0).1.2 j} by
      ext w
      simp]
    exact MeasurableSet.iInter hclause
  simpa only [fixtureRetainedTernaryOK, Set.inter_def, Set.mem_ofPred_eq] using hcount.inter hall

private theorem fixture_assembledTernaryOK (L : ℝ) (z : ℝ × (Fin 1 → ℝ))
    (a : Fin 1 → Reproduction × ℕ) (ha : fixtureTernaryMarkOK (a 0))
    (fields : (ℕ × ℕ) → ReproductionField) :
    fixtureRetainedTernaryOK L z (criticalReverseWindowAssemble L 1 z a fields) := by
  rcases ha with ⟨hcount, hlo, hhi⟩
  have hfin (i : Fin 1) : i = 0 := Subsingleton.elim _ _
  refine ⟨?_, fun j hj => ?_⟩
  · simpa [criticalReverseWindowAssemble_def] using hcount
  · norm_num [criticalReverseWindowAssemble_def, hfin] at hj
    fin_cases j <;>
      norm_num [criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
        criticalReverseWindowOffSpineSibling_iff, hcount, hj, hfin]

private theorem fixture_ae_retainedTernaryOK_product (L : ℝ) (z : ℝ × (Fin 1 → ℝ))
    (hz : ∀ᵐ mark ∂fixtureSelectedKernel (criticalReverseWindowIncrement 1 z 0),
      fixtureTernaryMarkOK mark) :
    ∀ᵐ w ∂criticalDaryReverseWindowSiblingMarkMeasure 3 hd3 L 1 z,
      fixtureRetainedTernaryOK L z w := by
  let _ : IsProbabilityMeasure (criticalDaryMarkedTiltedFieldLaw 3 hd3 0) :=
    criticalDaryMarkedTiltedFieldLaw_probability 3 hd3 0
  let _ : IsMarkovKernel (selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw 3 hd3)
      (sharedShiftCriticalTilt 3) (criticalDaryLaw_isCriticalLaw 3 hd3).intensity_eq) := by
    dsimp [selectedIncrementSiblingKernel]
    infer_instance
  let assemble := fun p : (Fin 1 → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField) =>
    criticalReverseWindowAssemble L 1 z p.1 p.2
  have hassemble : Measurable assemble :=
    (BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow.measurable_assemble_uncurry L 1).comp
      (measurable_const.prodMk measurable_id)
  rw [criticalDaryReverseWindowSiblingMarkMeasure_def, ae_map_iff hassemble.aemeasurable
    (fixtureMeasurableSet_retainedTernaryOK L z)]
  apply (Measure.ae_prod_iff_ae_ae
    ((fixtureMeasurableSet_retainedTernaryOK L z).preimage hassemble)).mpr
  have hmark : ∀ᵐ a ∂Measure.infinitePi (fun i : Fin 1 =>
      fixtureSelectedKernel (criticalReverseWindowIncrement 1 z i)),
      fixtureTernaryMarkOK (a 0) := by
    apply (ae_map_iff (measurable_pi_apply (0 : Fin 1)).aemeasurable
      fixtureMeasurableSet_ternaryMarkOK).mp
    rw [Measure.infinitePi_map_eval]
    exact hz
  filter_upwards [hmark] with a ha
  exact ae_of_all _ (fixture_assembledTernaryOK L z a ha)

/-- Over the positive-mass history, the retained conditional law keeps both active ternary
siblings. Their starts use the observed parent position and the two displacements of the selected
litter; the independently sampled descendant fields are not identified. -/
example :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw 3 hd3 0).restrict
      (markedStrictAboveHistoryEvent 2 0 1)).map (markedStrictAboveReverseExit 2 0 1),
      ∀ᵐ w ∂((criticalDaryReverseWindowConditionalKernel 3 hd3 2 0 (le_refl 0) 1 z).map
        (criticalReverseWindowRetain 2 1 z)), fixtureRetainedTernaryOK 2 z w := by
  filter_upwards [ae_criticalDaryReverseWindowConditionalKernel_eq_product 3 hd3 2 0
    (le_refl 0) 1, fixture_ae_history_kernelGood] with z heq hz
  rw [heq]
  exact fixture_ae_retainedTernaryOK_product 2 z (fixtureMarkOK_of_notMem_badSet hz)

/-- Subtracting sibling starts cancels the common parent position. -/
private def fixtureStartDifferenceOK (w : CriticalReverseWindowData) : Prop :=
  ∀ i j : Fin 3, (i : ℕ) + 1 ≠ w.1.2.1 0 → (j : ℕ) + 1 ≠ w.1.2.1 0 →
    w.2.2 (0, (i : ℕ) + 1) - w.2.2 (0, (j : ℕ) + 1) =
      (w.1.2.2 0).1.2 i - (w.1.2.2 0).1.2 j

/-- Under the retained law, the difference of starts is the difference of displacements. -/
example :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw 3 hd3 0).restrict
      (markedStrictAboveHistoryEvent 2 0 1)).map (markedStrictAboveReverseExit 2 0 1),
      ∀ᵐ w ∂((criticalDaryReverseWindowConditionalKernel 3 hd3 2 0 (le_refl 0) 1 z).map
        (criticalReverseWindowRetain 2 1 z)), fixtureStartDifferenceOK w := by
  filter_upwards [ae_criticalDaryReverseWindowConditionalKernel_eq_product 3 hd3 2 0
    (le_refl 0) 1, fixture_ae_history_kernelGood] with z heq hz
  rw [heq]
  filter_upwards [fixture_ae_retainedTernaryOK_product 2 z
    (fixtureMarkOK_of_notMem_badSet hz)] with w hw
  intro i j hi hj
  rw [(hw.2 i hi).2, (hw.2 j hj).2]
  ring

private abbrev ClockSample := (ℕ × ℝ) × (ℕ → ℝ)
private abbrev SelectedClockSample := ClockSample × ℕ
private abbrev SiblingFields := (ℕ × ℕ) → ReproductionField

/-- The unweighted samples of the count, shared clock and individual delays. -/
private def clockSource : Measure ClockSample :=
  ((Measure.dirac (3 : ℕ)).prod (expMeasure 1)).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure (sharedShiftCriticalRate 3))

private def clockReproduction (s : ClockSample) : Reproduction :=
  (s.1.1, fun j => s.1.2 - s.2 j)

private theorem measurable_clockReproduction : Measurable clockReproduction :=
  (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun j =>
    (measurable_snd.comp measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd))

private theorem clockSource_map : clockSource.map clockReproduction =
    sharedShiftCriticalDaryLaw 3 hd3 := rfl

private def clockMark (s : SelectedClockSample) : Reproduction × ℕ :=
  (restrictActive (clockReproduction s.1), s.2)

private theorem measurable_clockMark : Measurable clockMark :=
  (measurable_restrictActive.comp (measurable_clockReproduction.comp measurable_fst)).prodMk
    measurable_snd

/-- Tilt and select the child on the sampling space, before discarding the clock and delays. -/
private def clockTiltedLaw : Measure SelectedClockSample :=
  Measure.sum fun j : ℕ =>
    (clockSource.withDensity (fixtureRootWeight j ∘ clockReproduction)).map (fun s => (s, j))

private theorem clockTiltedLaw_map_mark :
    clockTiltedLaw.map clockMark = fixtureTiltedLaw.map criticalRootLitterMark := by
  rw [clockTiltedLaw, Measure.map_sum measurable_clockMark.aemeasurable, fixtureTiltedLaw_map_mark]
  congr 1
  funext j
  have hdensity :
      (clockSource.withDensity (fixtureRootWeight j ∘ clockReproduction)).map clockReproduction =
        (sharedShiftCriticalDaryLaw 3 hd3).withDensity (fixtureRootWeight j) := by
    ext s hs
    rw [Measure.map_apply measurable_clockReproduction hs,
      withDensity_apply _ (measurable_clockReproduction hs), withDensity_apply _ hs,
      ← clockSource_map, setLIntegral_map hs (fixtureMeasurableRootWeight j)
        measurable_clockReproduction]
    rfl
  have hinj : Measurable (fun s : ClockSample => (s, j)) :=
    measurable_id.prodMk measurable_const
  rw [Measure.map_map measurable_clockMark hinj,
    ← hdensity, Measure.map_map (measurable_restrictActive.prodMk measurable_const)
      measurable_clockReproduction]
  rfl

private instance : IsFiniteMeasure clockTiltedLaw := by
  let _ : IsProbabilityMeasure fixtureTiltedLaw :=
    tiltedMarkedFieldLaw_probability _ _ _ _
  let _ : IsFiniteMeasure (clockTiltedLaw.map clockMark) :=
    clockTiltedLaw_map_mark ▸ inferInstanceAs (IsFiniteMeasure
      (fixtureTiltedLaw.map criticalRootLitterMark))
  exact Measure.isFiniteMeasure_of_map measurable_clockMark.aemeasurable

private def selectedMarkIncrement (mark : Reproduction × ℕ) : ℝ :=
  mark.1.2 (mark.2 - 1)

private theorem measurable_selectedMarkIncrement : Measurable selectedMarkIncrement :=
  measurable_from_prod_countable_left fun j => (measurable_pi_apply (j - 1)).comp measurable_snd

private theorem ae_selectedMarkIncrement_eq :
    selectedMarkIncrement ∘ criticalRootLitterMark =ᵐ[fixtureTiltedLaw]
      criticalRootMarkedDisplacement := by
  filter_upwards [fixture_ae_tilted_markOK] with m hm
  have hactive : m.2 0 - 1 < (m.1 []).1 := by
    rcases hm with ⟨hc, hlo, hhi⟩
    change (m.1 []).1 = 3 at hc
    change 1 ≤ m.2 0 at hlo
    change m.2 0 ≤ 3 at hhi
    omega
  simp [selectedMarkIncrement, criticalRootLitterMark, criticalRootMarkedDisplacement,
    criticalMarkedPosition, criticalSpineAddress, restrictActive_displacement, hactive]

private def clockSelectedKernel : Kernel ℝ SelectedClockSample :=
  condDistrib id (selectedMarkIncrement ∘ clockMark) clockTiltedLaw

private theorem ae_clockSelectedKernel_map :
    ∀ᵐ y ∂criticalDaryStepLaw 3 hd3,
      (clockSelectedKernel y).map clockMark = fixtureSelectedKernel y := by
  let _ : IsProbabilityMeasure fixtureTiltedLaw := tiltedMarkedFieldLaw_probability _ _ _ _
  let _ : IsMarkovKernel fixtureSelectedKernel := selectedIncrementSiblingKernel_isMarkov _ _ _
  have hstep : fixtureTiltedLaw.map criticalRootMarkedDisplacement = criticalDaryStepLaw 3 hd3 :=
    tiltedMarkedFieldLaw_rootMarkedDisplacement _ _ _
  have hstep_m := measurable_selectedMarkIncrement
  have hroot : Measurable criticalRootMarkedDisplacement :=
    LhutTransform.measurable_markedPosition 0 1
  have hclock : clockTiltedLaw.map (selectedMarkIncrement ∘ clockMark) =
      criticalDaryStepLaw 3 hd3 := by
    rw [← Measure.map_map hstep_m measurable_clockMark, clockTiltedLaw_map_mark,
      Measure.map_map hstep_m fixtureMeasurableRootLitterMark,
      Measure.map_congr ae_selectedMarkIncrement_eq, hstep]
  have hjoint : clockTiltedLaw.map (fun s => ((selectedMarkIncrement ∘ clockMark) s, clockMark s)) =
      fixtureTiltedLaw.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) :=
    by
      let pair := fun mark : Reproduction × ℕ => (selectedMarkIncrement mark, mark)
      have hpair : Measurable pair := hstep_m.prodMk measurable_id
      change clockTiltedLaw.map (pair ∘ clockMark) = _
      rw [← Measure.map_map hpair measurable_clockMark, clockTiltedLaw_map_mark,
        Measure.map_map hpair fixtureMeasurableRootLitterMark]
      apply Measure.map_congr
      filter_upwards [ae_selectedMarkIncrement_eq] with m hm
      exact congrArg (fun y => (y, criticalRootLitterMark m)) hm
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd (μ := clockTiltedLaw)
    (hstep_m.comp measurable_clockMark).aemeasurable measurable_clockMark.aemeasurable
    (κ := fixtureSelectedKernel) (by
      rw [hjoint, hclock, ← hstep]
      exact (compProd_map_condDistrib hroot.aemeasurable
        fixtureMeasurableRootLitterMark.aemeasurable).symm)
  have hproject := condDistrib_comp (μ := clockTiltedLaw) (Y := id)
    (hstep_m.comp measurable_clockMark).aemeasurable measurable_id.aemeasurable measurable_clockMark
  rw [hclock] at hproject hcond
  filter_upwards [hproject, hcond] with y hp hs
  rw [← Kernel.map_apply _ measurable_clockMark]
  exact hp.symm.trans hs

/-- At an observed step, keep the tilted clock sample and the independent descendant fields. -/
private def clockWindowLaw (z : ℝ × (Fin 1 → ℝ)) : Measure (SelectedClockSample × SiblingFields) :=
  (clockSelectedKernel (criticalReverseWindowIncrement 1 z 0)).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw 3 hd3))

private def clockWindowData (z : ℝ × (Fin 1 → ℝ)) (p : SelectedClockSample × SiblingFields) :
    CriticalReverseWindowData :=
  criticalReverseWindowAssemble 2 1 z (fun _ => clockMark p.1) p.2

private theorem clockWindowLaw_map (z : ℝ × (Fin 1 → ℝ))
    (hy : (clockSelectedKernel (criticalReverseWindowIncrement 1 z 0)).map clockMark =
      fixtureSelectedKernel (criticalReverseWindowIncrement 1 z 0)) :
    (clockWindowLaw z).map (clockWindowData z) =
      criticalDaryReverseWindowSiblingMarkMeasure 3 hd3 2 1 z := by
  let sample := fun i : Fin 1 => fixtureSelectedKernel (criticalReverseWindowIncrement 1 z i)
  let _ : IsMarkovKernel fixtureSelectedKernel := selectedIncrementSiblingKernel_isMarkov _ _ _
  let _ (i : Fin 1) : IsProbabilityMeasure (sample i) :=
    inferInstanceAs (IsProbabilityMeasure (fixtureSelectedKernel (criticalReverseWindowIncrement 1 z i)))
  let constantMark := fun mark : Reproduction × ℕ => fun _ : Fin 1 => mark
  have hm : Measurable constantMark := Measurable.of_eval fun _ => measurable_id
  have hpi : (sample 0).map constantMark = Measure.infinitePi sample := by
    rw [← Measure.infinitePi_map_eval sample 0, Measure.map_map hm (measurable_pi_apply 0)]
    have hfun : constantMark ∘ (fun a : Fin 1 → Reproduction × ℕ => a 0) = id := by
      funext a i
      exact congrArg a (Subsingleton.elim 0 i)
    rw [hfun, Measure.map_id]
  let assemble := fun p : (Fin 1 → Reproduction × ℕ) × SiblingFields =>
    criticalReverseWindowAssemble 2 1 z p.1 p.2
  have hassemble : Measurable assemble :=
    (BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow.measurable_assemble_uncurry 2 1).comp
      (measurable_const.prodMk measurable_id)
  let fields : Measure SiblingFields :=
    Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw 3 hd3)
  let _ : IsProbabilityMeasure fields := by dsimp [fields]; infer_instance
  have hprod := Measure.map_prod_map (clockSelectedKernel (criticalReverseWindowIncrement 1 z 0))
    fields (hm.comp measurable_clockMark) measurable_id
  simp only [Measure.map_id] at hprod
  rw [criticalDaryReverseWindowSiblingMarkMeasure_def]
  change _ = ((Measure.infinitePi sample).prod fields).map assemble
  rw [← hpi]
  change _ = (((fixtureSelectedKernel (criticalReverseWindowIncrement 1 z 0)).map
    constantMark).prod fields).map assemble
  rw [← hy, Measure.map_map hm measurable_clockMark,
    hprod,
    Measure.map_map hassemble ((hm.comp measurable_clockMark).prodMap measurable_id)]
  rfl

/-- The lifted conditional law has the retained window as its marginal, including on the
positive-mass two-step history. Each active off-spine child has displacement `E - Y j` with the
same sampled `E`. Independent exponential clocks would leave `E j - E i` in `X j - X i`.
Their equality has probability zero before tilting and remains null under the tilted law. -/
example :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw 3 hd3 0).restrict
      (markedStrictAboveHistoryEvent 2 0 1)).map (markedStrictAboveReverseExit 2 0 1),
      (clockWindowLaw z).map (clockWindowData z) =
        (criticalDaryReverseWindowConditionalKernel 3 hd3 2 0 (le_refl 0) 1 z).map
          (criticalReverseWindowRetain 2 1 z) ∧
      ∀ᵐ p ∂clockWindowLaw z,
        let w := clockWindowData z p
        let E := p.1.1.1.2
        let Y := p.1.1.2
        (w.1.2.2 0).1.1 = 3 ∧ 1 ≤ w.1.2.1 0 ∧ w.1.2.1 0 ≤ 3 ∧
        ∀ j : Fin 3, (j : ℕ) + 1 ≠ w.1.2.1 0 →
          criticalReverseWindowDataSibling 1 w.1 (0, (j : ℕ) + 1) ∧
          (w.1.2.2 0).1.2 j = E - Y j := by
  let bad : Set ℝ := toMeasurable (criticalDaryStepLaw 3 hd3) {y |
    (clockSelectedKernel y).map clockMark ≠ fixtureSelectedKernel y}
  have hbad : criticalDaryStepLaw 3 hd3 bad = 0 := by
    change criticalDaryStepLaw 3 hd3 (toMeasurable _ _) = 0
    rw [measure_toMeasurable, ← ae_iff]
    exact ae_clockSelectedKernel_map
  filter_upwards [ae_criticalDaryReverseWindowConditionalKernel_eq_product 3 hd3 2 0
    (le_refl 0) 1, fixture_ae_history_kernelGood,
    fixture_ae_history_increment_notMem (measurableSet_toMeasurable _ _) hbad] with z heq hok hz
  have hy : (clockSelectedKernel (criticalReverseWindowIncrement 1 z 0)).map clockMark =
      fixtureSelectedKernel (criticalReverseWindowIncrement 1 z 0) := by
    by_contra h
    exact hz (subset_toMeasurable _ _ h)
  refine ⟨(clockWindowLaw_map z hy).trans heq.symm, ?_⟩
  have hmark : ∀ᵐ s ∂clockSelectedKernel (criticalReverseWindowIncrement 1 z 0),
      fixtureTernaryMarkOK (clockMark s) :=
    ae_of_ae_map measurable_clockMark.aemeasurable
      (hy.symm ▸ fixtureMarkOK_of_notMem_badSet hok)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmark] with p hp
  have hw := fixture_assembledTernaryOK 2 z (fun _ => clockMark p.1) hp p.2
  rcases hp with ⟨hc, hlo, hhi⟩
  change p.1.1.1.1 = 3 at hc
  have hdir : (clockWindowData z p).1.2.1 0 = p.1.2 := by
    simp [clockWindowData, criticalReverseWindowAssemble_def, clockMark]
  refine ⟨hw.1, hdir.symm ▸ hlo, hdir.symm ▸ hhi, fun j hj => ⟨(hw.2 j hj).1, ?_⟩⟩
  have hjlt : (j : ℕ) < p.1.1.1.1 := hc.symm ▸ j.isLt
  simp [clockWindowData, criticalReverseWindowAssemble_def, clockMark, clockReproduction,
    restrictActive_displacement, hjlt]

end BGW.BranchingRandomWalk.CriticalDaryReverseExitNarrow
