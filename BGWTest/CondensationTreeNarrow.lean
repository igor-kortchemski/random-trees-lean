/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.CondensationTree
import BGW.Analysis.RegularVariation.Karamata
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Narrow consumer for the extended condensation tree

Public-interface checks for finite embeddings, clopen mixed windows, geometric and ordered spine
laws, branch placement, product marginals, and size-conditioned convergence.
-/

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.LocallyFinite
open scoped ENNReal BigOperators Topology

namespace CondensationTreeNarrow

noncomputable section

example : Extended.child (Extended.prune (fun _ => 0)) 1 = Extended.leaf := by
  rw [Extended.child_prune]
  simp

example : Extended.degree (Extended.ofPlaneTree PlaneTree.leaf) = 0 := by simp

example : Extended.degree (Extended.rootedStar 3) = 3 := rfl

example :
    Tendsto (fun n : ℕ => Extended.rootedStar (n : ℕ∞)) atTop
      (𝓝 (Extended.rootedStar ⊤)) :=
  Extended.tendsto_rootedStar_natCast

example : Topology.IsEmbedding Extended.ofTree := Extended.isEmbedding_ofTree

private theorem continuous_ofTree_consumer : Continuous Extended.ofTree :=
  Extended.continuous_ofTree

example (A : Finset Address) (a : Address → ℕ∞) :
    Extended.ofTree ⁻¹' Extended.cylinder A a =
      offspringCylinder A (fun u => {k | (k : ℕ∞) = a u}) :=
  Extended.preimage_ofTree_cylinder A a

private theorem largeCap_exactCylinder_consumer :
    Extended.cappedCylinder {[], [1]} (fun _ => (2 : ℕ∞)) (fun _ => 3) =
      Extended.cylinder {[], [1]} (fun _ => (2 : ℕ∞)) :=
  Extended.cappedCylinder_eq_cylinder {[], [1]} (fun _ => 2) (fun _ => 3) (by simp)

example : Extended.cappedCylinder {[]} (fun _ => ⊤) (fun _ => 2) =
    {T | (2 : ℕ∞) < Extended.degree T} := by
  exact Extended.cappedCylinder_singleton_top [] 2

example : IsClopen (Extended.cappedCylinder {[], [1]}
    (fun u => if u = [] then ⊤ else 2) (fun _ => 3)) :=
  Extended.isClopen_cappedCylinder _ _ _

private theorem mixedWindow_cappedLimit (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L)
    (hm1 : (offspringMean μ).toReal < 1) :
    Tendsto
      (fun n => Spine.sizeConditionedExtendedLaw μ n
        (Extended.cappedCylinder {[], [1]}
          (fun u => if u = [] then ⊤ else 2) (fun _ => 3))) atTop
      (𝓝 (Spine.condensationLawOfMean μ hm0 hmfin hm1
        (Extended.cappedCylinder {[], [1]}
          (fun u => if u = [] then ⊤ else 2) (fun _ => 3)))) :=
  Spine.sizeConditioned_cappedCylinder_tendsto μ hθ hm0 hmfin hm1 {[], [1]}
    (fun u => if u = [] then ⊤ else 2) (fun _ => 3)

example (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) (i : ℕ) :
    Spine.spineDepthLaw m hm hm1 {i} = ENNReal.ofReal ((1 - m) * m ^ i) :=
  Spine.spineDepthLaw_apply m hm hm1 i

example : Spine.leftAllocationLaw 2 1 = (3 : ℝ≥0∞)⁻¹ := by
  rw [Spine.leftAllocationLaw_apply]
  norm_num

example (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    (Spine.degreeLeftLaw μ hm0 hmfin).map Prod.fst =
      Spine.offSpineDegreeLaw μ hm0 hmfin :=
  Spine.degreeLeftLaw_map_fst μ hm0 hmfin

example (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (k : ℕ) (hk : Spine.offSpineDegreeLaw μ hm0 hmfin k ≠ 0) :
    (ProbabilityTheory.cond (Spine.degreeLeftLaw μ hm0 hmfin).toMeasure
      {p | p.1 = k}).map Prod.snd = (Spine.leftAllocationLaw k).toMeasure :=
  Spine.degreeLeftLaw_cond_snd μ hm0 hmfin k hk

private theorem degreeLeftLaw_spineStep_consumer (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hm0 : offspringMean μ ≠ 0)
    (hmfin : offspringMean μ ≠ ⊤) :
    Spine.degreeLeftLaw μ hm0 hmfin =
      (Spine.spineStepLaw μ hm0 hmfin).map (fun p => (p.1.1 - 1, p.1.2 - 1)) :=
  Spine.degreeLeftLaw_eq_map_spineStepLaw μ hm0 hmfin

private def step : Spine.SpineStep := ⟨(2, 1), by decide⟩

private def input : Spine.CondensationInput where
  depth := 1
  steps := fun _ => step
  off := fun _ _ => LocallyFinite.leaf
  terminal := fun _ => LocallyFinite.leaf

example : Extended.degree (Extended.subtree (Spine.condensationTree input)
    (Spine.condensationSpineAddress input 1)) = ⊤ := by
  rw [Spine.degree_condensationSpineAddress input 1 (by decide)]
  simp [input]

example : Extended.subtree (Spine.condensationTree input)
    (Spine.condensationSpineAddress input 0 ++ [2]) =
      Extended.ofTree (input.off 0 2) := by
  apply Spine.subtree_condensationTree_off input 0 (by decide) 2
  · constructor <;> decide
  · decide

example (j : ℕ) (hj : 1 ≤ j) : Extended.subtree (Spine.condensationTree input)
    (Spine.condensationSpineAddress input 1 ++ [j]) =
      Extended.ofTree (input.terminal j) :=
  Spine.subtree_condensationTree_terminal input j hj

private def threeTwoStep : Spine.SpineStep := ⟨(3, 2), by decide⟩

private def threeTwoInput : Spine.CondensationInput where
  depth := 1
  steps := fun _ => threeTwoStep
  off := fun _ j => if j = 3 then
    (PlaneTree.node [PlaneTree.leaf]).toLocallyFinite else PlaneTree.leaf.toLocallyFinite
  terminal := fun j => if j = 1 then
    (PlaneTree.node [PlaneTree.leaf]).toLocallyFinite else PlaneTree.leaf.toLocallyFinite

private theorem threeTwo_address_bridge :
    Spine.condensationSpineAddress threeTwoInput 1 = [2] := by
  rw [Spine.condensationSpineAddress_eq_spineAddress]
  rfl

private theorem threeTwo_terminal_present :
    Extended.Present (Spine.condensationTree threeTwoInput)
      (Spine.condensationSpineAddress threeTwoInput 1) :=
  Spine.present_condensationSpineAddress threeTwoInput 1 (by decide)

private theorem threeTwo_off_one :
    Extended.subtree (Spine.condensationTree threeTwoInput)
      (Spine.condensationSpineAddress threeTwoInput 0 ++ [1]) =
        Extended.ofTree (threeTwoInput.off 0 1) :=
  Spine.subtree_condensationTree_off threeTwoInput 0 (by decide) 1 (by decide) (by decide)

private theorem threeTwo_off_three :
    Extended.subtree (Spine.condensationTree threeTwoInput)
      (Spine.condensationSpineAddress threeTwoInput 0 ++ [3]) =
        Extended.ofTree (threeTwoInput.off 0 3) :=
  Spine.subtree_condensationTree_off threeTwoInput 0 (by decide) 3 (by decide) (by decide)

private theorem threeTwo_terminal_subtree :
    Extended.subtree (Spine.condensationTree threeTwoInput)
      (Spine.condensationSpineAddress threeTwoInput 1 ++ [1]) =
        Extended.ofTree (threeTwoInput.terminal 1) :=
  Spine.subtree_condensationTree_terminal threeTwoInput 1 (by decide)

private theorem threeTwo_off_branches_distinct :
    threeTwoInput.off 0 1 ≠ threeTwoInput.off 0 3 := by
  intro h
  have hd := congrArg LocallyFinite.degree h
  norm_num [threeTwoInput, PlaneTree.rootDegree] at hd

example (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) :
    (Spine.condensationInputLaw μ hm0 hmfin m hm hm1).map (fun z => z.2.2.2) =
      Measure.infinitePi (fun _ : ℕ => bienaymeLaw μ) :=
  Spine.condensationInputLaw_map_terminal μ hm0 hmfin m hm hm1

private theorem offBranch_marginal_consumer (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) :
    (Spine.condensationInputLaw μ hm0 hmfin m hm hm1).map (fun z => z.2.2.1) =
      Measure.infinitePi (fun _ : ℕ => Measure.infinitePi
        (fun _ : ℕ => bienaymeLaw μ)) :=
  Spine.condensationInputLaw_map_off μ hm0 hmfin m hm hm1

private theorem condensationLaw_apply_consumer (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) (s : Set Extended.Tree)
    (hs : MeasurableSet s) :
    Spine.condensationLaw μ hm0 hmfin m hm hm1 s =
      Spine.condensationInputLaw μ hm0 hmfin m hm hm1
        ((fun z => Spine.condensationTree ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩) ⁻¹' s) :=
  Spine.condensationLaw_apply μ hm0 hmfin m hm hm1 s hs

private theorem condensationLawOfMean_probability_consumer (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hm0 : offspringMean μ ≠ 0)
    (hmfin : offspringMean μ ≠ ⊤) (hm1 : (offspringMean μ).toReal < 1) :
    IsProbabilityMeasure (Spine.condensationLawOfMean μ hm0 hmfin hm1) :=
  Spine.condensationLaw_probability μ hm0 hmfin _ ENNReal.toReal_nonneg hm1

example (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L)
    (hm1 : (offspringMean μ).toReal < 1) (A : Finset Address) (a : Address → ℕ∞)
    (K : Address → ℕ) :
    Tendsto
      (fun n => Spine.sizeConditionedExtendedLaw μ n (Extended.cappedCylinder A a K)) atTop
      (𝓝 (Spine.condensationLawOfMean μ hm0 hmfin hm1
        (Extended.cappedCylinder A a K))) :=
  Spine.sizeConditioned_cappedCylinder_tendsto μ hθ hm0 hmfin hm1 A a K

private theorem cubic_shifted_rpow_sum_le (s : ℝ) (hs : 0 < s) :
    ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s - 1) ≤ 1 + 1 / s := by
  apply Real.tsum_le_of_sum_range_le (fun j => Real.rpow_nonneg (by positivity) _)
  intro N
  cases N with
  | zero => simp; positivity
  | succ N =>
      have hshift : ∀ M : ℕ,
          (∑ j ∈ Finset.range M, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-s - 1)) =
            ∑ q ∈ Finset.Ioc 1 (M + 1), (q : ℝ) ^ (-s - 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (by omega : 1 ≤ M + 1)]
      calc
        (∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1) ^ (-s - 1)) =
            ((0 : ℝ) + 1) ^ (-s - 1) +
              ∑ j ∈ Finset.range N, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-s - 1) := by
          rw [Finset.sum_range_succ', add_comm (((0 : ℝ) + 1) ^ (-s - 1))]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro j _
            congr 2
            push_cast
            ring
          · norm_num
        _ = 1 + ∑ q ∈ Finset.Ioc 1 (N + 1), (q : ℝ) ^ (-s - 1) := by
          rw [hshift]
          norm_num
        _ ≤ 1 + (1 : ℝ) ^ (-s) / s := by
          simpa only [Nat.cast_one] using add_le_add (le_refl (1 : ℝ))
            (BGW.Analysis.RegularVariation.sum_Ioc_rpow_neg_le hs le_rfl (N + 1))
        _ = 1 + 1 / s := by norm_num

private def cubicPowerLaw (p c : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) • Measure.dirac k

private theorem cubic_shifted_summable {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-p)) := by
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact ((summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ (-p)) 1).2 hs).congr
    (fun j => by simp only [Nat.cast_add, Nat.cast_one])

private theorem cubicPowerLaw_tsum_tail {p c : ℝ} (hp : 1 < p) :
    ∑' k : ℕ, (k : ℝ) ^ (-p) / c = (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hg : Summable g := Summable.div_const
    (Real.summable_nat_rpow.mpr (by linarith)) c
  have hshift := hg.sum_add_tsum_nat_add 1
  change (∑' k : ℕ, g k) = _
  rw [← hshift]
  have hzero : (0 : ℝ) ^ (-p) / c = 0 := by
    rw [Real.zero_rpow (by linarith : -p ≠ 0), zero_div]
  simp only [g, Finset.sum_range_one, Nat.cast_zero, hzero, zero_add, Nat.cast_add,
    Nat.cast_one, tsum_div_const]

private theorem cubicPowerLaw_apply (p c : ℝ) (k : ℕ) :
    cubicPowerLaw p c {k} = ENNReal.ofReal (if k = 0 then
      1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) := by
  classical
  simp only [cubicPowerLaw, Measure.sum_apply _ (measurableSet_singleton k),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_singleton, Pi.single_apply, Pi.one_apply, smul_eq_mul]
  let f : ℕ → ℝ≥0∞ := fun i => (if i = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((i : ℝ) ^ (-p) / c)) * if i = k then 1 else 0
  change (∑' i, f i) = ENNReal.ofReal (if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c)
  calc
    _ = f k := tsum_eq_single k (fun j hj => by simp [f, hj])
    _ = _ := by dsimp only [f]; simp only [ite_true, mul_one]; split_ifs <;> rfl

private theorem cubicPowerLaw_probability {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    IsProbabilityMeasure (cubicPowerLaw p c) := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  let w : ℕ → ℝ := fun k => if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else g k
  have hg : Summable g := Summable.div_const (Real.summable_nat_rpow.mpr (by linarith)) c
  have hw : Summable w := by
    apply (summable_nat_add_iff (f := w) 1).1
    exact ((summable_nat_add_iff (f := g) 1).2 hg).congr (fun k => by simp [w])
  have hwnn (k : ℕ) : 0 ≤ w k := by
    by_cases hk : k = 0
    · simp [w, hk, hbound]
    · simp only [w, hk, ↓reduceIte, g]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _) hc.le
  have hwt : ∑' k, w k = 1 := by
    have hw0 := hw.tsum_eq_add_tsum_ite 0
    have hg0 := hg.tsum_eq_add_tsum_ite 0
    calc
      ∑' k, w k = w 0 + ∑' k, if k = 0 then 0 else w k := hw0
      _ = w 0 + ∑' k, g k := by
        congr 1
        calc
          (∑' k, if k = 0 then 0 else w k) = g 0 + ∑' k, if k = 0 then 0 else g k := by
            rw [show g 0 = 0 by simp [g, Real.zero_rpow (by linarith : -p ≠ 0)], zero_add]
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [w, hk]
          _ = ∑' k, g k := hg0.symm
      _ = 1 := by rw [cubicPowerLaw_tsum_tail hp]; simp [w]
  refine ⟨?_⟩
  change (Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) • Measure.dirac k) Set.univ = 1
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  calc
    _ = ∑' k, ENNReal.ofReal (w k) := by
      apply tsum_congr
      intro k
      simp only [w, g]
      split_ifs <;> rfl
    _ = ENNReal.ofReal (1) := by rw [← hwt, ENNReal.ofReal_tsum_of_nonneg hwnn hw]
    _ = 1 := ENNReal.ofReal_one

private theorem cubicPowerLaw_integral {p c : ℝ} (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂cubicPowerLaw p c = ∑' k : ℕ, (k : ℝ) *
      (if k = 0 then 1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c
        else (k : ℝ) ^ (-p) / c) := by
  classical
  rw [cubicPowerLaw, integral_sum_dirac (c := fun k : ℕ => if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) (f := fun k : ℕ => (k : ℝ))
    (x := fun k : ℕ => k) (fun _ => by split_ifs <;> exact ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]
  split_ifs with hk
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hbound)]
    ring
  · rw [ENNReal.toReal_ofReal
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le)]
    ring

private theorem cubicPowerLaw_mean {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂cubicPowerLaw p c =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1)) / c := by
  rw [cubicPowerLaw_integral hc hbound]
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hterm : Summable (fun k : ℕ => (k : ℝ) * g k) := by
    have hs' : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-p + 1) / c) :=
      (cubic_shifted_summable (p := p - 1) (by linarith)).div_const c |>.congr
        (fun k => by rw [show -(p - 1) = -p + 1 by ring])
    apply (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * g k) 1).1
    exact hs'.congr (fun k => by
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring)
  have hshift := hterm.sum_add_tsum_nat_add 1
  calc
    ∑' k : ℕ, (k : ℝ) * (if k = 0 then
        1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) =
        ∑' k : ℕ, (k : ℝ) * g k := by
      apply tsum_congr
      intro k
      by_cases hk : k = 0 <;> simp [hk, g]
    _ = ∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1) / c := by
      rw [← hshift]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add]
      apply tsum_congr
      intro j
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring
    _ = _ := tsum_div_const

private theorem cubicPowerLaw_real_apply_ne_zero {p c : ℝ} {k : ℕ} (hc : 0 < c)
    (hk : k ≠ 0) : (cubicPowerLaw p c).real {k} = (k : ℝ) ^ (-p) / c := by
  rw [measureReal_def, cubicPowerLaw_apply]
  simp only [hk, ↓reduceIte]
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le

/-- The requested cubic law: `μ_k = 1 / (4 * k ^ 3)` for every `k ≥ 1`. -/

private def cubicLaw : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 4)
    else ENNReal.ofReal ((k : ℝ) ^ (-(3 : ℝ)) / 4)) • Measure.dirac k

private local instance cubicLaw_isProbabilityMeasure :
    IsProbabilityMeasure cubicLaw := by
  change IsProbabilityMeasure (cubicPowerLaw 3 4)
  apply cubicPowerLaw_probability (by norm_num) (by norm_num)
  have h := cubic_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith

/-- The cubic law satisfies `(H_2)` with `L ≡ 1/4`. -/

private theorem cubicLaw_isNongeneric :
    IsNongenericLaw cubicLaw 2 (fun _ => 1 / 4) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 4 ≤ 1 := by
    have h := cubic_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂cubicLaw =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ))) / 4 := by
    change (∫ k, (k : ℝ) ∂cubicPowerLaw 3 4) = _
    simpa only [show -(3 : ℝ) + 1 = -(2 : ℝ) by norm_num] using
      (cubicPowerLaw_mean (p := 3) (c := 4) (by norm_num) (by norm_num) hprob)
  have hmle := cubic_shifted_rpow_sum_le (1 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂cubicLaw := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(2 : ℝ))) :=
      cubic_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (cubicPowerLaw 3 4).real {k} = _
    rw [cubicPowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (2 : ℝ) = 3 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith

private theorem cubic_mean_integral :
    ∫ k, (k : ℝ) ∂cubicLaw = (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ))) / 4 := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 4 ≤ 1 := by
    have h := cubic_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  change (∫ k, (k : ℝ) ∂cubicPowerLaw 3 4) = _
  simpa only [show -(3 : ℝ) + 1 = -(2 : ℝ) by norm_num] using
    (cubicPowerLaw_mean (p := 3) (c := 4) (by norm_num) (by norm_num) hprob)

private theorem cubic_mean_toReal :
    (offspringMean cubicLaw).toReal = (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ))) / 4 := by
  rw [← cubic_mean_integral, offspringMean]
  exact (integral_toReal (measurable_of_countable _).aemeasurable
    (Filter.Eventually.of_forall fun k => ENNReal.natCast_lt_top k)).symm

private theorem cubic_integrable : Integrable (fun k : ℕ => (k : ℝ)) cubicLaw := by
  by_contra hn
  have hp := cubicLaw_isNongeneric.mean_pos
  rw [integral_undef hn] at hp
  exact (lt_irrefl 0 hp)

private theorem cubic_offspringMean_ne_top : offspringMean cubicLaw ≠ ⊤ := by
  have h := ofReal_integral_eq_lintegral_ofReal cubic_integrable
    (Filter.Eventually.of_forall fun k : ℕ => Nat.cast_nonneg k)
  simp only [ENNReal.ofReal_natCast] at h
  rw [offspringMean, ← h]
  exact ENNReal.ofReal_ne_top

private theorem cubic_offspringMean_ne_zero : offspringMean cubicLaw ≠ 0 := by
  have hp : 0 < (offspringMean cubicLaw).toReal := by
    rw [cubic_mean_toReal, ← cubic_mean_integral]
    exact cubicLaw_isNongeneric.mean_pos
  exact (ENNReal.toReal_pos_iff.mp hp).1.ne'

private theorem cubic_offspringMean_toReal_lt_one :
    (offspringMean cubicLaw).toReal < 1 := by
  rw [cubic_mean_toReal, ← cubic_mean_integral]
  exact cubicLaw_isNongeneric.mean_lt_one

private theorem cubic_exactCylinder_limit (A : Finset Address) (a : Address → ℕ) :
    Tendsto
      (fun n => Spine.sizeConditionedExtendedLaw cubicLaw n
        (Extended.cylinder A (fun u => (a u : ℕ∞)))) atTop
      (𝓝 (Spine.condensationLawOfMean cubicLaw cubic_offspringMean_ne_zero
        cubic_offspringMean_ne_top cubic_offspringMean_toReal_lt_one
        (Extended.cylinder A (fun u => (a u : ℕ∞))))) :=
  Spine.sizeConditioned_cylinder_tendsto cubicLaw cubicLaw_isNongeneric
    cubic_offspringMean_ne_zero cubic_offspringMean_ne_top cubic_offspringMean_toReal_lt_one A a

private theorem cubic_rootDegree_limit (K : ℕ) :
    Tendsto
      (fun n => Spine.sizeConditionedExtendedLaw cubicLaw n
        {T | (K : ℕ∞) < Extended.degree T}) atTop
      (𝓝 (Spine.condensationLawOfMean cubicLaw cubic_offspringMean_ne_zero
        cubic_offspringMean_ne_top cubic_offspringMean_toReal_lt_one
        {T | (K : ℕ∞) < Extended.degree T})) :=
  Spine.sizeConditioned_rootDegree_tendsto cubicLaw cubicLaw_isNongeneric
    cubic_offspringMean_ne_zero cubic_offspringMean_ne_top cubic_offspringMean_toReal_lt_one K

/-- The requested concrete non-generic consumer, with `μ k = 1 / (4 * k ^ 3)` for `k ≥ 1`. -/
example (A : Finset Address) (a : Address → ℕ∞) (K : Address → ℕ) :
    Tendsto
      (fun n => Spine.sizeConditionedExtendedLaw cubicLaw n
        (Extended.cappedCylinder A a K)) atTop
      (𝓝 (Spine.condensationLawOfMean cubicLaw cubic_offspringMean_ne_zero
        cubic_offspringMean_ne_top cubic_offspringMean_toReal_lt_one
        (Extended.cappedCylinder A a K))) :=
  Spine.sizeConditioned_cappedCylinder_tendsto cubicLaw cubicLaw_isNongeneric
    cubic_offspringMean_ne_zero cubic_offspringMean_ne_top cubic_offspringMean_toReal_lt_one A a K

end

end CondensationTreeNarrow
