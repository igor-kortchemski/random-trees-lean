/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.CondensationDepth
import BGW.Analysis.RegularVariation.Karamata
import BGW.LocallyFinite.Normalization

/-! # Narrow consumer for condensation depth -/

open Lean Elab Command in
run_cmd do
  for m in (← getEnv).allImportedModuleNames do
    if m.components.contains `BrownianMotion || m.components.contains `KolmogorovExtension4 then
      throwError "Unexpected import in the condensation-depth consumer: {m}"

open BGW BGW.LocallyFinite BGW.Spine BGW.Spine.CondensationDepth
open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
open BGW.Analysis.RegularVariation
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)

namespace CondensationDepthNarrow

noncomputable section

private def cherry : PlaneTree := .node [.leaf, .leaf]
private def chain : PlaneTree := .node [.node [.leaf]]

example : dfsAddress (Extended.ofPlaneTree PlaneTree.leaf) 0 = [] := by simp

example :
    dfsAddress (Extended.ofPlaneTree cherry) 0 = [] ∧
      dfsAddress (Extended.ofPlaneTree cherry) 1 = [1] ∧
      dfsAddress (Extended.ofPlaneTree cherry) 2 = [2] := by
  refine ⟨dfsAddress_zero _, ?_, ?_⟩
  · exact dfsAddress_ofPlaneTree cherry (k := 1) (by decide)
  · exact dfsAddress_ofPlaneTree cherry (k := 2) (by decide)

example :
    dfsAddress (Extended.ofPlaneTree chain) 0 = [] ∧
      dfsAddress (Extended.ofPlaneTree chain) 1 = [1] ∧
      dfsAddress (Extended.ofPlaneTree chain) 2 = [1, 1] := by
  refine ⟨dfsAddress_zero _, ?_, ?_⟩
  · exact dfsAddress_ofPlaneTree chain (k := 1) (by decide)
  · exact dfsAddress_ofPlaneTree chain (k := 2) (by decide)

example :
    firstDfsIndexOf (Extended.ofPlaneTree chain) [] = some 0 := by
  have haddr : PlaneTree.positiveAddress chain.maxDegreeVertex = [] := by decide
  simpa [haddr, show firstMaxIndex chain.degrees = 0 by decide] using
    firstDfsIndexOf_ofPlaneTree_maxDegreeVertex chain

private def stepOne : SpineStep := ⟨(1, 1), by decide⟩
private def stepTwo : SpineStep := ⟨(2, 2), by decide⟩

private def depthZero : CondensationInput :=
  ⟨0, fun _ => stepOne, fun _ _ => leaf, fun _ => leaf⟩

example :
    terminalSpineVertex (condensationTree depthZero) = [] ∧
      terminalSpineDepth (condensationTree depthZero) = 0 ∧
      condensationTree depthZero ∈ boundedTerminalDepthEvent 0 0 := by
  refine ⟨terminalSpineVertex_condensationTree _, terminalSpineDepth_condensationTree _, ?_⟩
  have h := (isTerminalSpineVertex_condensationTree depthZero).2
  refine ⟨0, le_rfl, ?_, by simp⟩
  rw [dfsAddress_zero]
  exact h

private def depthTwo : CondensationInput :=
  ⟨2, fun n => if n = 0 then stepTwo else stepOne, fun _ _ => leaf, fun _ => leaf⟩

private abbrev T₂ := condensationTree depthTwo

private theorem depthTwo_root : T₂.val [] = 2 := by
  have h := degree_condensationTree depthTwo
  simpa [T₂, Extended.degree, depthTwo, stepTwo] using h

private theorem depthTwo_left : T₂.val [1] = 0 := by
  have h := subtree_condensationTree_off depthTwo 0 (by decide) 1 (by decide) (by decide)
  have hd := congrArg (fun T : Extended.Tree => T.val []) h
  simpa [T₂, depthTwo, condensationSpineAddress, spineAddress] using hd

private theorem depthTwo_spine : T₂.val [2] = 1 := by
  have h := degree_condensationSpineAddress depthTwo 1 (by decide)
  simpa [T₂, depthTwo, stepOne, stepTwo, Extended.degree, condensationSpineAddress,
    spineAddress] using h

private theorem depthTwo_terminal : T₂.val [2, 1] = ⊤ :=
  (isTerminalSpineVertex_condensationTree depthTwo).2

private theorem depthTwo_visitOne : dfsAddress T₂ 1 = [1] := by
  simpa using dfsAddress_succ_child T₂ 0 (Or.inl rfl)
    (by simp [depthTwo_root])

private theorem depthTwo_visitTwo : dfsAddress T₂ 2 = [2] :=
  dfsAddress_succ_sibling T₂ 1 [] 1 depthTwo_visitOne depthTwo_left
    (depthTwo_root.symm ▸ (le_rfl : (2 : ℕ∞) ≤ 2))

private theorem depthTwo_visitThree : dfsAddress T₂ 3 = [2, 1] := by
  simpa [depthTwo_visitTwo] using dfsAddress_succ_child T₂ 2
    (Or.inr (by simp [depthTwo_visitTwo])) (by simp [depthTwo_visitTwo, depthTwo_spine])

private theorem depthTwo_first : firstDfsIndexOf T₂ [2, 1] = some 3 := by
  apply (firstDfsIndexOf_eq_some_iff _ _ _).mpr
  refine ⟨depthTwo_visitThree, fun j hj => ?_⟩
  interval_cases j <;> simp [depthTwo_visitOne, depthTwo_visitTwo]

example :
    (∃! u, IsTerminalSpineVertex T₂ u) ∧
      terminalSpineVertex T₂ = [2, 1] ∧ terminalSpineDepth T₂ = 2 ∧
      firstDfsIndexOf T₂ [2, 1] = some 3 ∧
      T₂ ∉ boundedTerminalDepthEvent 2 2 ∧ T₂ ∈ boundedTerminalDepthEvent 3 2 := by
  refine ⟨existsUnique_isTerminalSpineVertex_condensationTree _,
    terminalSpineVertex_condensationTree _, terminalSpineDepth_condensationTree _,
    depthTwo_first, ?_, ?_⟩
  · rw [mem_boundedTerminalDepthEvent_condensationTree]
    change ¬((∃ k ≤ 2, firstDfsIndexOf T₂ [2, 1] = some k) ∧ 2 = 2)
    rintro ⟨⟨k, hk, hfirst⟩, _⟩
    rw [depthTwo_first, Option.some.injEq] at hfirst
    omega
  · exact ⟨3, le_rfl, by rw [depthTwo_visitThree, depthTwo_terminal],
      by simp [depthTwo_visitThree]⟩

private def matchingFinite : PlaneTree :=
  .node [.leaf, .node [.node [.leaf, .leaf, .leaf]]]

private def matchingCylinder : Set Extended.Tree :=
  Extended.cappedCylinder {[], [1], [2], [2, 1]} T₂.val (fun _ => 2)

example : T₂ ∈ matchingCylinder := by
  intro u hu
  rfl

example : Extended.ofPlaneTree matchingFinite ∈ matchingCylinder := by
  intro u hu
  change u ∈ ({[], [1], [2], [2, 1]} : Finset Address) at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · rw [depthTwo_root, Extended.ofPlaneTree, Extended.ofTree_offspring]
    rfl
  · rw [depthTwo_left, Extended.ofPlaneTree, Extended.ofTree_offspring]
    rfl
  · rw [depthTwo_spine, Extended.ofPlaneTree, Extended.ofTree_offspring]
    rfl
  · rw [depthTwo_terminal, Extended.ofPlaneTree, Extended.ofTree_offspring]
    norm_num [show matchingFinite.toLocallyFinite.val [2, 1] = 3 by rfl]

example : matchingFinite.maxDegree = 3 ∧ firstMaxIndex matchingFinite.degrees = 3 ∧
    matchingFinite.maxDegreeDepth = 2 := by decide

private def unary : LocallyFinite.Tree := by
  classical
  refine ⟨fun u => if ∀ j ∈ u, j = 1 then 1 else 0, ?_⟩
  intro u j hj
  by_contra hn
  have hall : ∀ i ∈ u ++ [j], i = 1 := by
    by_contra h
    exact hn (ite_eq_right h)
  have hu : ∀ i ∈ u, i = 1 := fun i hi => hall i (List.mem_append_left _ hi)
  apply hj
  have he : j = 1 := hall j (by simp)
  subst j
  change 1 ≤ 1 ∧ 1 ≤ (if ∀ i ∈ u, i = 1 then 1 else 0)
  rw [ite_eq_left hu]
  exact ⟨le_rfl, le_rfl⟩

private def blocked : CondensationInput :=
  ⟨1, fun _ => stepTwo, fun _ _ => unary, fun _ => leaf⟩

private abbrev T₁ := condensationTree blocked

private theorem blocked_root : T₁.val [] = 2 := by
  simpa [T₁, Extended.degree, blocked, stepTwo] using degree_condensationTree blocked

private theorem blocked_branch : Extended.subtree T₁ [1] = Extended.ofTree unary :=
  subtree_condensationTree_off blocked 0 (by decide) 1 (by decide) (by decide)

private theorem blocked_visit : ∀ k : ℕ, dfsAddress T₁ (k + 1) = 1 :: List.replicate k 1 := by
  intro k
  induction k with
  | zero =>
    simpa using dfsAddress_succ_child T₁ 0 (Or.inl rfl) (by simp [blocked_root])
  | succ k ih =>
    have hdeg : T₁.val (dfsAddress T₁ (k + 1)) ≠ 0 := by
      rw [ih]
      change (Extended.subtree T₁ [1]).val (List.replicate k 1) ≠ 0
      rw [blocked_branch, Extended.ofTree_offspring]
      have hall : ∀ j ∈ List.replicate k (1 : ℕ), j = 1 :=
        fun _ hj => List.eq_of_mem_replicate hj
      change (((if ∀ j ∈ List.replicate k (1 : ℕ), j = 1 then 1 else 0) : ℕ) : ℕ∞) ≠ 0
      rw [ite_eq_left hall]
      exact one_ne_zero
    rw [dfsAddress_succ_child T₁ (k + 1) (Or.inr (by simp [ih])) hdeg, ih]
    simp [List.replicate_succ']

private theorem blocked_first : firstDfsIndexOf T₁ [2] = none := by
  apply (firstDfsIndexOf_eq_none_iff _ _).mpr
  intro k
  cases k with
  | zero => simp
  | succ k => simp [blocked_visit k]

example (K : ℕ) :
    (∃! u, IsTerminalSpineVertex T₁ u) ∧
      terminalSpineVertex T₁ = [2] ∧ terminalSpineDepth T₁ = 1 ∧
      firstDfsIndexOf T₁ [2] = none ∧ T₁ ∉ boundedTerminalDepthEvent K 1 := by
  refine ⟨existsUnique_isTerminalSpineVertex_condensationTree _,
    terminalSpineVertex_condensationTree _, terminalSpineDepth_condensationTree _,
    blocked_first, ?_⟩
  rw [mem_boundedTerminalDepthEvent_condensationTree]
  change ¬((∃ k ≤ K, firstDfsIndexOf T₁ [2] = some k) ∧ 1 = 1)
  simp [blocked_first]

example : spineDepthLaw 0 le_rfl (by norm_num) {0} = 1 := by
  rw [spineDepthLaw_apply]
  norm_num

example (i : ℕ) : spineDepthLaw 0 le_rfl (by norm_num) {i + 1} = 0 := by
  rw [spineDepthLaw_apply]
  simp

private theorem acceptance_shifted_rpow_sum_le (s : ℝ) (hs : 0 < s) :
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

private def acceptancePowerLaw (p c : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) • Measure.dirac k

private theorem acceptance_shifted_summable {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-p)) := by
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact ((summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ (-p)) 1).2 hs).congr
    (fun j => by simp only [Nat.cast_add, Nat.cast_one])

private theorem acceptancePowerLaw_tsum_tail {p c : ℝ} (hp : 1 < p) :
    ∑' k : ℕ, (k : ℝ) ^ (-p) / c = (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hg : Summable g := by
    apply Summable.div_const
    exact Real.summable_nat_rpow.mpr (by linarith)
  have hshift := hg.sum_add_tsum_nat_add 1
  change (∑' k : ℕ, g k) = _
  rw [← hshift]
  have hzero : (0 : ℝ) ^ (-p) / c = 0 := by
    rw [Real.zero_rpow (by linarith : -p ≠ 0), zero_div]
  simp only [g, Finset.sum_range_one, Nat.cast_zero, hzero, zero_add, Nat.cast_add,
    Nat.cast_one, tsum_div_const]

private theorem acceptancePowerLaw_apply (p c : ℝ) (k : ℕ) :
    acceptancePowerLaw p c {k} = ENNReal.ofReal (if k = 0 then
      1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) := by
  classical
  simp only [acceptancePowerLaw, Measure.sum_apply _ (measurableSet_singleton k),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_singleton, Pi.single_apply, Pi.one_apply, smul_eq_mul]
  let f : ℕ → ℝ≥0∞ := fun i => (if i = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((i : ℝ) ^ (-p) / c)) * if i = k then 1 else 0
  change (∑' i, f i) = ENNReal.ofReal (if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c)
  calc
    _ = f k := tsum_eq_single k (fun j hj => by simp [f, hj])
    _ = _ := by
      dsimp only [f]
      simp only [ite_true, mul_one]
      split_ifs <;> rfl

private theorem acceptancePowerLaw_probability {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    IsProbabilityMeasure (acceptancePowerLaw p c) := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  let w : ℕ → ℝ := fun k => if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else g k
  have hg : Summable g := by
    apply Summable.div_const
    exact Real.summable_nat_rpow.mpr (by linarith)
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
      _ = 1 := by
        rw [acceptancePowerLaw_tsum_tail hp]
        simp [w]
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
    _ = ENNReal.ofReal (1) := by
      rw [← hwt, ENNReal.ofReal_tsum_of_nonneg hwnn hw]
    _ = 1 := ENNReal.ofReal_one


private theorem acceptancePowerLaw_integral {p c : ℝ} (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptancePowerLaw p c = ∑' k : ℕ, (k : ℝ) *
      (if k = 0 then 1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c
        else (k : ℝ) ^ (-p) / c) := by
  classical
  rw [acceptancePowerLaw, integral_sum_dirac (f := fun k : ℕ => (k : ℝ)) (x := fun k : ℕ => k)
    (c := fun k : ℕ => if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
      else ENNReal.ofReal ((k : ℝ) ^ (-p) / c))
    (fun _ => by split_ifs <;> exact ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]
  split_ifs with hk
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hbound)]
    ring
  · rw [ENNReal.toReal_ofReal
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le)]
    ring

private theorem acceptancePowerLaw_mean {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptancePowerLaw p c =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1)) / c := by
  rw [acceptancePowerLaw_integral hc hbound]
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hterm : Summable (fun k : ℕ => (k : ℝ) * g k) := by
    have hs' : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-p + 1) / c) := by
      have hs := (acceptance_shifted_summable (p := p - 1) (by linarith)).div_const c
      simpa only [show -(p - 1) = -p + 1 by ring] using hs
    have hshift_term (k : ℕ) : ((k + 1 : ℕ) : ℝ) * g (k + 1) =
        ((k : ℝ) + 1) ^ (-p + 1) / c := by
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring
    apply (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * g k) 1).1
    exact hs'.congr (fun k => (hshift_term k).symm)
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

private theorem acceptancePowerLaw_real_apply_ne_zero {p c : ℝ} {k : ℕ} (hc : 0 < c)
    (hk : k ≠ 0) :
    (acceptancePowerLaw p c).real {k} = (k : ℝ) ^ (-p) / c := by
  rw [measureReal_def, acceptancePowerLaw_apply]
  simp only [hk, ↓reduceIte]
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le

/-- Offspring law of example A: `μ_k = k^{-5/2}/4` for `k ≥ 1`, remaining mass at `0`. -/
private def acceptanceOffspringA : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4)
    else ENNReal.ofReal ((k : ℝ) ^ (-(5 / 2 : ℝ)) / 4)) • Measure.dirac k

/-- Offspring law of example B: `μ_k = k^{-4}/2` for `k ≥ 1`, remaining mass at `0`. -/
private def acceptanceOffspringB : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(4 : ℝ))) / 2)
    else ENNReal.ofReal ((k : ℝ) ^ (-(4 : ℝ)) / 2)) • Measure.dirac k

private instance acceptanceOffspringA_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringA := by
  change IsProbabilityMeasure (acceptancePowerLaw (5 / 2) 4)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith

private instance acceptanceOffspringB_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringB := by
  change IsProbabilityMeasure (acceptancePowerLaw 4 2)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith

/-- Example A satisfies `(H_{3/2})` with `L ≡ 1/4` (infinite variance). -/
private theorem acceptanceOffspringA_isNongeneric :
    IsNongenericLaw acceptanceOffspringA (3 / 2) (fun _ => 1 / 4) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) / 4 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw (5 / 2) 4) = _
    simpa only [show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 5 / 2) (c := 4) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (1 / 2 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringA := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw (5 / 2) 4).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (3 / 2 : ℝ) = 5 / 2 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith

/-- Example B satisfies `(H_3)` with `L ≡ 1/2` (finite variance). -/
private theorem acceptanceOffspringB_isNongeneric :
    IsNongenericLaw acceptanceOffspringB 3 (fun _ => 1 / 2) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(4 : ℝ))) / 2 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringB =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 2 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw 4 2) = _
    simpa only [show -(4 : ℝ) + 1 = -(3 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 4) (c := 2) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringB := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw 4 2).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (3 : ℝ) = 4 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith


private theorem meanWitnesses {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    (h : IsNongenericLaw μ θ L) :
    offspringMean μ ≠ 0 ∧ offspringMean μ ≠ ⊤ ∧ (offspringMean μ).toReal < 1 := by
  have hm : (∫ k, (k : ℝ) ∂μ) = (offspringMean μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun k => Nat.cast_nonneg k)
      (measurable_of_countable _).aestronglyMeasurable]
    simp [offspringMean]
  have hp := hm ▸ h.mean_pos
  exact ⟨fun hz => by simp [hz] at hp, fun hz => by simp [hz] at hp, hm ▸ h.mean_lt_one⟩

private theorem boundedAtTwo {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) (i : ℕ) :
    let w := meanWitnesses h
    Tendsto (fun n => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent (boundedFirstMaxDepthEvent 2 i))) atTop
      (𝓝 ((condensationLawOfMean μ w.1 w.2.1 w.2.2).real
        (boundedTerminalDepthEvent 2 i))) :=
  sizeConditioned_boundedFirstMaxDepth_tendsto μ h
    (meanWitnesses h).1 (meanWitnesses h).2.1 (meanWitnesses h).2.2 2 i

example := boundedAtTwo acceptanceOffspringA_isNongeneric 0
example := boundedAtTwo acceptanceOffspringB_isNongeneric 2

example :
    let w := meanWitnesses acceptanceOffspringA_isNongeneric
    (condensationLawOfMean acceptanceOffspringA w.1 w.2.1 w.2.2).real
      {T | terminalSpineDepth T = 0} = 1 - (offspringMean acceptanceOffspringA).toReal := by
  dsimp only
  rw [condensationTerminalSpineDepthLaw_apply, pow_zero, mul_one]

example :
    let w := meanWitnesses acceptanceOffspringB_isNongeneric
    let m := (offspringMean acceptanceOffspringB).toReal
    (condensationLawOfMean acceptanceOffspringB w.1 w.2.1 w.2.2).real
      {T | terminalSpineDepth T = 2} = (1 - m) * m ^ 2 :=
  condensationTerminalSpineDepthLaw_apply acceptanceOffspringB
    (meanWitnesses acceptanceOffspringB_isNongeneric).1
    (meanWitnesses acceptanceOffspringB_isNongeneric).2.1 _
    ENNReal.toReal_nonneg (meanWitnesses acceptanceOffspringB_isNongeneric).2.2 2

example :
    Tendsto (fun n => ((bienaymeLaw acceptanceOffspringA)[|sizeEvent n]).real
      (finiteTreeEvent fun t => t.maxDegreeDepth = 0)) atTop
        (𝓝 (1 - (offspringMean acceptanceOffspringA).toReal)) := by
  simpa only [pow_zero, mul_one] using
    nongeneric_maxDegreeDepth_limit acceptanceOffspringA acceptanceOffspringA_isNongeneric 0

example :
    let m := (offspringMean acceptanceOffspringB).toReal
    Tendsto (fun n => ((bienaymeLaw acceptanceOffspringB)[|sizeEvent n]).real
      (finiteTreeEvent fun t => t.maxDegreeDepth = 2)) atTop (𝓝 ((1 - m) * m ^ 2)) :=
  nongeneric_maxDegreeDepth_limit acceptanceOffspringB acceptanceOffspringB_isNongeneric 2

end

end CondensationDepthNarrow
