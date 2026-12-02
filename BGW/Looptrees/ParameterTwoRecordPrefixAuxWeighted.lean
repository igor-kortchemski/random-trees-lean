/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LadderJumpEstimate
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxLevy
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxMoments

/-!
# Private moments of finite weighted record counts

The finite weighted-count law transports the product-Poisson moments to the stable record
point process.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux

private theorem weightedCount_moments {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) {k : ℕ}
    (A : Fin k → Set (ℝ × ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ladderMarkMeasure θ (A i) < ⊤)
    (s t : Fin k → ℝ≥0) (hst : ∀ i, s i ≤ t i)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => Ioc (s i) (t i) ×ˢ A i))
    (w : Fin k → ℝ) :
    let r := fun i => (t i - s i) * (ladderMarkMeasure θ (A i)).toNNReal
    MemLp (fun f : DLoc => ∑ i, w i *
        (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
          (Ioc (s i) (t i) ×ˢ A i) : ℝ)) 2 (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, (∑ i, w i * (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
        (Ioc (s i) (t i) ×ˢ A i) : ℝ)) ∂(stableLocalLaw θ : Measure DLoc)) =
        ∑ i, w i * (r i : ℝ) ∧
      Var[(fun f : DLoc => ∑ i, w i *
        (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
          (Ioc (s i) (t i) ×ˢ A i) : ℝ)); (stableLocalLaw θ : Measure DLoc)] =
        ∑ i, w i ^ 2 * (r i : ℝ) := by
  dsimp only
  let r := fun i => (t i - s i) * (ladderMarkMeasure θ (A i)).toNNReal
  let Q := Measure.pi (fun i => poissonMeasure (r i))
  let S := fun n : Fin k → ℕ => ∑ i, w i * (n i : ℝ)
  let F := fun f : DLoc => ∑ i, w i *
    (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
      (Ioc (s i) (t i) ×ˢ A i) : ℝ)
  have hmap : (stableLocalLaw θ : Measure DLoc).map F = Q.map S :=
    map_weightedCount_ladder hθ A hA hfin s t hst hdisj w
  have hS : Measurable S := by
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul (Measurable.of_discrete.comp (measurable_pi_apply i))
  have hF : Measurable F := by
    apply Finset.measurable_sum
    intro i _
    apply measurable_const.mul
    exact Measurable.of_discrete.comp (BGW.Probability.measurable_natCount
      (isTimeSimpleLevy_supremumJumpPointMeasure hθ).measurable
      (BGW.Probability.measurable_box (hA i)))
  have hpm := poisson_weightedSum_moments r w
  have hm := moments_of_map_eq (P := (stableLocalLaw θ : Measure DLoc))
    (Q := Q) (F := F) (S := S)
    hF hS hmap hpm.1
  refine ⟨hm.1, ?_, ?_⟩
  · exact hm.2.1.trans hpm.2.1
  · exact hm.2.2.trans hpm.2.2


private theorem weightedCount_moments_fintype {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {ι : Type*} [Fintype ι] (A : ι → Set (ℝ × ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ladderMarkMeasure θ (A i) < ⊤)
    (s t : ℝ≥0) (hst : s ≤ t) (w : ι → ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => Ioc s t ×ˢ A i)) :
    let r := fun i => (t - s) * (ladderMarkMeasure θ (A i)).toNNReal
    MemLp (fun f : DLoc => ∑ i, w i *
        (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
          (Ioc s t ×ˢ A i) : ℝ)) 2 (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, (∑ i, w i * (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
        (Ioc s t ×ˢ A i) : ℝ)) ∂(stableLocalLaw θ : Measure DLoc)) =
        ∑ i, w i * (r i : ℝ) ∧
      Var[(fun f : DLoc => ∑ i, w i *
        (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
          (Ioc s t ×ˢ A i) : ℝ)); (stableLocalLaw θ : Measure DLoc)] =
        ∑ i, w i ^ 2 * (r i : ℝ) := by
  classical
  dsimp only
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hd : Pairwise (Function.onFun Disjoint
      fun i : Fin (Fintype.card ι) => Ioc s t ×ˢ A (e i)) := by
    exact hdisj.comp_of_injective e.injective
  have h := weightedCount_moments hθ (fun i => A (e i)) (fun i => hA (e i))
    (fun i => hfin (e i)) (fun _ => s) (fun _ => t) (fun _ => hst) hd (fun i => w (e i))
  dsimp only at h ⊢
  have hF : (fun f : DLoc => ∑ i : Fin (Fintype.card ι), w (e i) *
      (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
        (Ioc s t ×ˢ A (e i)) : ℝ)) = (fun f => ∑ i, w i *
      (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
        (Ioc s t ×ˢ A i) : ℝ)) := by
    funext f
    exact Equiv.sum_comp e (fun y : ι => w y *
      (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
        (Ioc s t ×ˢ A y) : ℝ))
  have hmean : (∑ i : Fin (Fintype.card ι), w (e i) *
      (((t - s) * (ladderMarkMeasure θ (A (e i))).toNNReal : ℝ≥0) : ℝ)) =
      ∑ i, w i * (((t - s) * (ladderMarkMeasure θ (A i)).toNNReal : ℝ≥0) : ℝ) :=
    Equiv.sum_comp e (fun y : ι => w y *
      (((t - s) * (ladderMarkMeasure θ (A y)).toNNReal : ℝ≥0) : ℝ))
  have hvar : (∑ i : Fin (Fintype.card ι), w (e i) ^ 2 *
      (((t - s) * (ladderMarkMeasure θ (A (e i))).toNNReal : ℝ≥0) : ℝ)) =
      ∑ i, w i ^ 2 * (((t - s) * (ladderMarkMeasure θ (A i)).toNNReal : ℝ≥0) : ℝ) :=
    Equiv.sum_comp e (fun y : ι => w y ^ 2 *
      (((t - s) * (ladderMarkMeasure θ (A y)).toNNReal : ℝ≥0) : ℝ))
  rw [← hF, ← hmean, ← hvar]
  exact h

end BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux
