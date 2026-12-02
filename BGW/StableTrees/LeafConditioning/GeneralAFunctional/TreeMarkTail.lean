/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreePrefix
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkBridgeClock
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkVervaat
import BGW.StableTrees.LeafConditioning.LeafConcentration.OeLemmas

/-!
# Concentration of total size under marked conditioning

The Vervaat word identity identifies total tree size with the first-hit mark clock. The proved
conditional clock concentration therefore gives total-size concentration at the reciprocal mark
probability along every admissible sequence that tends to infinity.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
open scoped ENNReal NNReal Topology BigOperators Classical

noncomputable section

private theorem measurable_treeIncrements [MeasurableSpace (List ℤ)] :
    Measurable PathTail.treeIncrements := by
  exact measurable_of_eq_of_not_finiteVertices fun τ τ' h h' => by
    simp [PathTail.treeIncrements, h, h']

private theorem treeSize_real_eq_clock_real {μ : PMF ℕ} {A : Set ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hadm : ZetaAAdmissible μ A n) {ε : ℝ} :
    (zetaATreeLaw μ A n).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / n - 1 / (μ.toMeasure A).toReal|} =
    (aBridgeLaw μ A n).toMeasure.real
      {ω | ε < dist ((aMarkTime A n ω : ℝ) / n)
        (1 / (μ.toMeasure A).toReal)} := by
  let _ : MeasurableSpace (List ℤ) := ⊤
  let _ : DiscreteMeasurableSpace (List ℤ) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hm := zetaATreeLaw_map_treeIncrements_treeSize_eq_cond_aWalkVWord_aMarkTime
    μ A hn hadm
  have hmap := congrArg (fun M : Measure (List ℤ × ℕ) => M.map Prod.snd) hm
  rw [Measure.map_map measurable_snd (measurable_treeIncrements.prodMk
      measurable_treeSize),
    Measure.map_map measurable_snd ((measurable_aWalkVWord A n).prodMk
      (measurable_aMarkTime A n))] at hmap
  simp only [Function.comp_def] at hmap
  rw [coe_aBridgeLaw hn hadm]
  let E : Set ℕ := {z | ε < |(z : ℝ) / n - 1 / (μ.toMeasure A).toReal|}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  change (zetaATreeLaw μ A n).toMeasure.real (treeSize ⁻¹' E) =
    ((iidWalk μ)[|bridgeAtAMark A n]).real {ω |
      ε < |(aMarkTime A n ω : ℝ) / n - 1 / (μ.toMeasure A).toReal|}
  rw [show {ω | ε < |(aMarkTime A n ω : ℝ) / n - 1 / (μ.toMeasure A).toReal|} =
      aMarkTime A n ⁻¹' E by rfl]
  rw [← map_measureReal_apply measurable_treeSize hE,
    ← map_measureReal_apply (measurable_aMarkTime A n) hE, hmap]

private def clockBad (A : Set ℕ) (p : ℝ) (n : ℕ) : Set (ℕ → ℕ) :=
  {ω | (¬ ∃ k, IsAMarkTime A n ω k) ∨ ∃ k, IsAMarkTime A n ω k ∧
    1 / (n : ℝ) ^ (1 / 4 : ℝ) < |(k : ℝ) / n - 1 / p|}

/-- Along every admissible marked-count sequence `q` that tends to infinity, total tree size
normalized by `q k` concentrates at the reciprocal mark mass. `_hfc` is intentionally unused by
the proof and is retained as the paper's standing infinite-variance qualification.
The hypotheses `hqtop` and `hq` give eventual positive `q k` and positive real mark mass. -/
@[nolint unusedArguments]
theorem tendsto_treeSize_div_marked {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hDA : ∃ a, StableDomain μ θ a)
    {A : Set ℕ}
    (_hfc : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) →
      A.Finite ∨ Aᶜ.Finite)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, ZetaAAdmissible μ A (q k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / q k - 1 / (μ.toMeasure A).toReal|})
      atTop (𝓝 0) := by
  have hmass := measure_ne_zero_of_sequence hc hne hqtop hq
  have hbad : Summable (fun n : ℕ => (n : ℝ) ^ 2 *
      (iidWalk μ).real (clockBad A (μ.toMeasure A).toReal n)) := by
    have hh := LeafConcentration.OeLemmas.IsOe.poly_mul (by norm_num : (0 : ℝ) < 1 / 2)
      (isOe_aMarkTime_ratio_deviation_all μ A hmass) (2 : ℝ)
    simpa only [Real.rpow_two, clockBad, iidWalk] using
      (LeafConcentration.OeLemmas.IsOe.tail (ε := (1 / 2 : ℝ))
      (x := fun n : ℕ => (n : ℝ) ^ 2 *
        (iidWalk μ).real (clockBad A (μ.toMeasure A).toReal n))
      (by norm_num) (fun _ => by positivity) hh).1
  have hsmall : Tendsto (fun k => (q k : ℝ) ^ 2 *
      (iidWalk μ).real (clockBad A (μ.toMeasure A).toReal (q k))) atTop (𝓝 0) :=
    hbad.tendsto_atTop_zero.comp hqtop
  have hb := tendsto_bridge_small_events hc hDA hqtop hq
    (fun k => clockBad A (μ.toMeasure A).toReal (q k)) hsmall
  have hrate : Tendsto (fun k => 1 / (q k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).comp hqtop).const_div_atTop 1
  have ht : Tendsto (fun k => (aBridgeLaw μ A (q k)).toMeasure.real
      {ω | ε < dist ((aMarkTime A (q k) ω : ℝ) / q k)
        (1 / (μ.toMeasure A).toReal)}) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hb
    filter_upwards [hrate.eventually (gt_mem_nhds hε)] with k hk
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    by_contra hnot
    obtain ⟨T, hT⟩ : ∃ T, IsAMarkTime A (q k) ω T := not_not.mp (not_or.mp hnot).1
    have hle : |(T : ℝ) / q k - 1 / (μ.toMeasure A).toReal| ≤
        1 / (q k : ℝ) ^ (1 / 4 : ℝ) :=
      le_of_not_gt (fun h => (not_or.mp hnot).2 ⟨T, hT, h⟩)
    change ε < dist ((aMarkTime A (q k) ω : ℝ) / q k)
      (1 / (μ.toMeasure A).toReal) at hω
    rw [aMarkTime_eq hT, Real.dist_eq] at hω
    linarith
  apply ht.congr'
  filter_upwards [hqtop.eventually_ge_atTop 1] with k hk
  exact (treeSize_real_eq_clock_real hk (hq k)).symm

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
