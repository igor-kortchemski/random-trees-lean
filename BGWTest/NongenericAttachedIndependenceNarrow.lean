/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.NongenericAttachedIndependence
import BGW.Analysis.RegularVariation.Karamata
import BGW.LocallyFinite.Normalization
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Narrow consumer for independence of the attached forest

This standalone specification checks the exact-slot decoding, prefix projections, measure
interface, degenerate sizes, and fixed-two consequence of the growing power-law instance.
The attached-size pushforward is deliberately left to the attached-forest consumer.
-/

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal

noncomputable section

example : True := by
  fail_if_success have _ := inferInstanceAs (MeasurableSpace PlaneTree)
  trivial

local instance attachedPrefixNarrowPlaneTreeMeasurableSpace : MeasurableSpace PlaneTree := ⊤
local instance attachedPrefixNarrowPlaneTreeMeasurableSingletonClass :
    MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩
local instance attachedPrefixNarrowOptionPlaneTreeMeasurableSpace : MeasurableSpace (Option PlaneTree) := ⊤
local instance attachedPrefixNarrowOptionPlaneTreeMeasurableSingletonClass :
    MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩

/-! ## Narrow-consumer test fixtures -/

namespace NongenericAttachedIndependence

/-- Concrete test tree: the first rooted three-leaf star is selected. -/
private def slotFixture : PlaneTree :=
  PlaneTree.node [PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf],
    PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]]

private theorem slotFixture_degrees :
    slotFixture.degrees = [2, 3, 0, 0, 0, 3, 0, 0, 0] := by
  decide

private theorem slotFixture_vertex : PlaneTree.maxDegreeVertex slotFixture = [0] := by
  have hget : slotFixture.vertices[firstMaxIndex slotFixture.degrees]? = some [0] := by
    rw [slotFixture_degrees]
    decide
  exact (Option.some.inj (hget.symm.trans
    (PlaneTree.maxDegreeVertex_eq_getElem?_firstMaxIndex slotFixture))).symm

private theorem slotFixture_fringe : PlaneTree.maxDegreeFringe slotFixture =
    PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf] := by
  have hf := PlaneTree.fringe_maxDegreeVertex slotFixture
  rw [slotFixture_vertex] at hf
  exact Option.some.inj (hf.symm.trans (rfl : slotFixture.fringe? [0] =
    some (PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf])))

private theorem slotFixture_forest : PlaneTree.attachedForest slotFixture =
    [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf] := by
  simp [PlaneTree.attachedForest, slotFixture_fringe]

/-- Test: the selected star has three leaf children and no fourth child. -/
private theorem slotFixture_present_and_absent :
    attachedTreePrefix slotFixture 4 0 = some PlaneTree.leaf ∧
      attachedTreePrefix slotFixture 4 1 = some PlaneTree.leaf ∧
      attachedTreePrefix slotFixture 4 2 = some PlaneTree.leaf ∧
      attachedTreePrefix slotFixture 4 3 = none := by
  simp [attachedTreePrefix, PlaneTree.attachedChild, slotFixture_forest]

/-- Test: projection to fixed `k = 2` retains the first two of four explicit slots. -/
example (x : Fin 4 → Option PlaneTree) :
    projectAttachedTreePrefix (by decide : 2 ≤ 4) x 0 = x 0 ∧
      projectAttachedTreePrefix (by decide : 2 ≤ 4) x 1 = x 1 := by
  exact ⟨rfl, rfl⟩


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

private def acceptanceOffspringA : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4)
    else ENNReal.ofReal ((k : ℝ) ^ (-(5 / 2 : ℝ)) / 4)) • Measure.dirac k
private local instance acceptanceOffspringA_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringA := by
  change IsProbabilityMeasure (acceptancePowerLaw (5 / 2) 4)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith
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

private theorem acceptanceOffspringA_mean :
    ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) / 4 := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  change (∫ k, (k : ℝ) ∂acceptancePowerLaw (5 / 2) 4) = _
  simpa only [show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num] using
    (acceptancePowerLaw_mean (p := 5 / 2) (c := 4) (by norm_num) (by norm_num) hprob)

private theorem acceptanceOffspringA_mean_gap :
    ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA) := by
  ring

private theorem finiteVertices_mass_one_of_nongeneric {μ : Measure ℕ} {θ : ℝ}
    {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) :
    bienaymeLaw μ {T | FiniteVertices T} = 1 := by
  have hintNat : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact lt_irrefl 0 hp
  have hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ k, (k : ℝ) ∂μ) := by
    simpa only [ENNReal.ofReal_natCast] using
      (ofReal_integral_eq_lintegral_ofReal hintNat
        (ae_of_all μ fun k : ℕ => Nat.cast_nonneg k)).symm
  have hne : μ {1} ≠ 1 := by
    intro hμ1
    have hae : ∀ᵐ k : ℕ ∂μ, k = 1 := by
      rw [ae_iff, show {a : ℕ | ¬a = 1} = {1}ᶜ from by ext k; simp]
      exact (prob_compl_eq_zero_iff (measurableSet_singleton (1 : ℕ))).2 hμ1
    have hm1 : ∫ k, (k : ℝ) ∂μ = 1 := by
      calc
        _ = ∫ _ : ℕ, (1 : ℝ) ∂μ := integral_congr_ae (hae.mono fun k hk => by simp [hk])
        _ = 1 := by simp
    exact h.mean_lt_one.ne hm1
  apply bienaymeLaw_finiteVertices_eq_one μ
  · rw [hm]
    exact (ENNReal.ofReal_le_one).2 h.mean_lt_one.le
  · exact hne

private theorem acceptanceOffspringA_finiteVertices :
    bienaymeLaw acceptanceOffspringA {T | FiniteVertices T} = 1 :=
  finiteVertices_mass_one_of_nongeneric acceptanceOffspringA_isNongeneric

/-- Test: both exported measure projections, including the necessary finiteness premise. -/
example (n : ℕ) :
    ((attachedTreePrefixLaw acceptanceOffspringA n 4).map
      (projectAttachedTreePrefix (by decide : 2 ≤ 4)) =
        attachedTreePrefixLaw acceptanceOffspringA n 2) ∧
      ((iidAttachedTreeLaw acceptanceOffspringA 4).map
        (projectAttachedTreePrefix (by decide : 2 ≤ 4)) =
          iidAttachedTreeLaw acceptanceOffspringA 2) := by
  exact ⟨attachedTreePrefixLaw_map_project _ _,
    iidAttachedTreeLaw_map_project acceptanceOffspringA_finiteVertices _⟩

/-- Test: all three finite-measure instances synthesize through the ordinary import. -/
example :
    IsFiniteMeasure (finiteBienaymeTreeLaw acceptanceOffspringA) ∧
      IsFiniteMeasure (iidAttachedTreeLaw acceptanceOffspringA 2) ∧
      IsFiniteMeasure (attachedTreePrefixLaw acceptanceOffspringA 3 2) := by
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Test: non-genericity supplies the finiteness premise needed for total iid mass one. -/
example (k : ℕ) : iidAttachedTreeLaw acceptanceOffspringA k Set.univ = 1 :=
  iidAttachedTreeLaw_mass_one acceptanceOffspringA_finiteVertices k

/-- Test: an all-present singleton has positive mass in the deterministic leaf case. -/
example : iidAttachedTreeLaw (Measure.dirac 0) 1 {fun _ => some PlaneTree.leaf} = 1 := by
  rw [show (fun _ : Fin 1 => some PlaneTree.leaf) =
    presentAttachedTreePrefix (fun _ => PlaneTree.leaf) from rfl,
    iidAttachedTreeLaw_present_singleton]
  simp

/-- Test: an explicit absent-slot singleton has zero reference mass. -/
example : iidAttachedTreeLaw (Measure.dirac 0) 1 {fun _ => none} = 0 := by
  rw [iidAttachedTreeLaw, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  have hpre : presentAttachedTreePrefix ⁻¹'
      {fun _ : Fin 1 => (none : Option PlaneTree)} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hzero := congrFun hx 0
    simp [presentAttachedTreePrefix] at hzero
  rw [hpre, measure_empty]

/-- Test: concrete-event semantics of the exact conditioned prefix law. -/
example : attachedTreePrefixLaw (Measure.dirac 0) 1 1 {fun _ => some PlaneTree.leaf} =
    (bienaymeLaw (Measure.dirac 0))[|sizeEvent 1]
      (PlaneTree.toLocallyFinite ''
        {t | attachedTreePrefix t 1 ∈ ({fun _ => some PlaneTree.leaf} :
          Set (Fin 1 → Option PlaneTree))}) :=
  attachedTreePrefixLaw_apply 1 1 _

/-- Test: pushforward characterization with finite-tree decoding. -/
example (k : ℕ) : attachedTreePrefixLaw (Measure.dirac 0) 1 k =
    ((bienaymeLaw (Measure.dirac 0))[|sizeEvent 1]).map (fun T =>
      letI := Classical.propDecidable (FiniteVertices T)
      attachedTreePrefix
        (if h : FiniteVertices T then
          PlaneTree.equivFiniteVertices.symm ⟨T, h⟩ else PlaneTree.leaf) k) :=
  attachedTreePrefixLaw_eq_map _ _

private theorem leaf_of_size_one {t : PlaneTree} (ht : t.size = 1) : t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
      simpa only [List.length_map] using
        List.length_le_sum_of_one_le (ts.map PlaneTree.size) (by
          intro m hm
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
          exact PlaneTree.size_pos s)
    have hnil : ts = [] := List.length_eq_zero_iff.mp (by omega)
    simp [PlaneTree.leaf, hnil]

private theorem dirac_zero_size_mass_one :
    bienaymeLaw (Measure.dirac 0) (sizeEvent 1) = 1 := by
  classical
  rw [bienaymeLaw_sizeEvent, tsum_eq_single PlaneTree.leaf]
  · simp
  · intro t ht
    by_cases hsize : t.size = 1
    · exact (ht (leaf_of_size_one hsize)).elim
    · simp [hsize]

private theorem dirac_zero_size_nonnull :
    bienaymeLaw (Measure.dirac 0) (sizeEvent 1) ≠ 0 := by
  rw [dirac_zero_size_mass_one]
  exact one_ne_zero

/-- Test: size one is nonnull for `δ₀`, and its prefix law has total mass one. -/
example : bienaymeLaw (Measure.dirac 0) (sizeEvent 1) ≠ 0 ∧
    ∀ k : ℕ, attachedTreePrefixLaw (Measure.dirac 0) 1 k Set.univ = 1 := by
  exact ⟨by rw [dirac_zero_size_mass_one]; exact one_ne_zero,
    fun k => attachedTreePrefixLaw_mass_one dirac_zero_size_nonnull k⟩

/-- Test: size zero is null, with the zero conditioned prefix law. -/
example (k : ℕ) : bienaymeLaw (Measure.dirac 0) (sizeEvent 0) = 0 ∧
    attachedTreePrefixLaw (Measure.dirac 0) 0 k = 0 := by
  have hzero : bienaymeLaw (Measure.dirac 0) (sizeEvent 0) = 0 := by
    simp [sizeEvent_zero]
  refine ⟨hzero, ?_⟩
  rw [attachedTreePrefixLaw, cond_sizeEvent_eq_zero _ hzero]
  simp

private theorem measure_subsingleton_eq_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Subsingleton α] (ν : Measure α) (x : α)
    (hν : ν Set.univ = 1) : ν = Measure.dirac x := by
  ext A hA
  by_cases hx : x ∈ A
  · have hu : A = Set.univ := Set.eq_univ_of_forall fun y => by
      simpa only [Subsingleton.elim y x] using hx
    simp [hu, hν]
  · have he : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => hx (by
      simpa only [Subsingleton.elim y x] using hy)
    simp [he]

/-- Test: nonnull size and empty prefix give the unit Dirac law. -/
example : attachedTreePrefixLaw (Measure.dirac 0) 1 0 =
    Measure.dirac (fun j : Fin 0 => j.elim0) := by
  apply measure_subsingleton_eq_dirac
  exact attachedTreePrefixLaw_mass_one dirac_zero_size_nonnull 0

/-- Test: the empty iid product is also the unit Dirac law. -/
example : iidAttachedTreeLaw acceptanceOffspringA 0 =
    Measure.dirac (fun j : Fin 0 => j.elim0) := by
  apply measure_subsingleton_eq_dirac
  exact iidAttachedTreeLaw_mass_one acceptanceOffspringA_finiteVertices 0

/-- Test: the cutoff vanishes at zero and has a positive arithmetic instance. -/
example : attachedForestCutoff (1 / 2) (1 / 2) 0 = 0 ∧
    attachedForestCutoff (1 / 2) (1 / 2) 8 = 2 := by
  constructor
  · simp [attachedForestCutoff]
  · norm_num [attachedForestCutoff, Nat.floor_eq_iff]

private theorem acceptance_growing (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    Tendsto (fun n : ℕ => tvDist
      (attachedTreePrefixLaw acceptanceOffspringA n
        (attachedForestCutoff (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA) η n))
      (iidAttachedTreeLaw acceptanceOffspringA
        (attachedForestCutoff (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA) η n)))
      atTop (𝓝 0) :=
  nongeneric_attachedTreePrefix_tvDist acceptanceOffspringA_isNongeneric
    acceptanceOffspringA_mean_gap hη₀ hη₁

/-- Test: derive the fixed-two marginal directly from the growing theorem by projection. -/
example : Tendsto (fun n : ℕ => tvDist (attachedTreePrefixLaw acceptanceOffspringA n 2)
    (iidAttachedTreeLaw acceptanceOffspringA 2)) atTop (𝓝 0) := by
  let γ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
  have hγpos : 0 < γ := sub_pos.mpr acceptanceOffspringA_isNongeneric.mean_lt_one
  have hreal : Tendsto (fun n : ℕ => γ * (1 / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hγpos (by norm_num))
  have hcut : Tendsto (fun n => attachedForestCutoff γ (1 / 2) n) atTop atTop :=
    tendsto_nat_floor_atTop.comp hreal
  have hg : Tendsto (fun n : ℕ => tvDist
      (attachedTreePrefixLaw acceptanceOffspringA n (attachedForestCutoff γ (1 / 2) n))
      (iidAttachedTreeLaw acceptanceOffspringA (attachedForestCutoff γ (1 / 2) n)))
      atTop (𝓝 0) := acceptance_growing _ (by norm_num) (by norm_num)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hg) ε hε,
    hcut.eventually_ge_atTop 2] with n hn hkn
  have hc := BGW.Probability.TotalVariation.tvDist_map_le
    (attachedTreePrefixLaw acceptanceOffspringA n (attachedForestCutoff γ (1 / 2) n))
    (iidAttachedTreeLaw acceptanceOffspringA (attachedForestCutoff γ (1 / 2) n))
    (projectAttachedTreePrefix hkn) (measurable_of_countable _)
  rw [attachedTreePrefixLaw_map_project,
    iidAttachedTreeLaw_map_project acceptanceOffspringA_finiteVertices] at hc
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hn ⊢
  exact hc.trans_lt hn


end NongenericAttachedIndependence

end

end BGW.LocallyFinite
