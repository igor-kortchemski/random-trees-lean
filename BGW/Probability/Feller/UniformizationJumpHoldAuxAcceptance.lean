/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.UniformizationJumpHoldAuxLatent
import all BGW.Probability.Feller.UniformizationJumpHoldAuxRetain

/-!
# Eventual acceptance at positive rate

A run of padding marks with acceptance probability bounded below by a positive number has
geometrically decreasing probability.
-/

open Filter MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal Topology

namespace BGW.Probability.Feller.UniformizationJumpHoldAux

open BGW.Probability.JumpHold (lastStateKernel)

private theorem markedKernel_false (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (y : ℝ) :
    markedKernel J C y ({false} ×ˢ (univ : Set ℝ)) = 1 - C⁻¹ * J y univ := by
  have ht : Measurable (fun r : ℝ => (true, r)) := measurable_const.prodMk measurable_id
  have hf : Measurable (fun r : ℝ => (false, r)) := measurable_const.prodMk measurable_id
  have hm : MeasurableSet ({false} ×ˢ (univ : Set ℝ)) :=
    (measurableSet_singleton _).prod MeasurableSet.univ
  change ((C⁻¹ • J y).map (fun r => (true, r)) +
    ((1 - C⁻¹ * J y univ) • Measure.dirac y).map (fun r => (false, r))) _ = _
  rw [Measure.add_apply, Measure.map_apply ht hm, Measure.map_apply hf hm]
  have htrue : (fun r : ℝ => (true, r)) ⁻¹' ({false} ×ˢ (univ : Set ℝ)) = ∅ := by
    ext r
    simp
  have hfalse : (fun r : ℝ => (false, r)) ⁻¹' ({false} ×ˢ (univ : Set ℝ)) = univ := by
    ext r
    simp
  simp [htrue, hfalse]

private theorem ae_markedChain_accept (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (hCtop : C ≠ ⊤)
    (x : ℝ) [IsMarkovKernel (markedKernel J C)] :
    ∀ᵐ z ∂markedChainLaw J C x, ∀ j,
      J (z j).2 univ ≠ 0 → ∃ k, j < k ∧ (z k).1 = true := by
  classical
  let : ∀ n, IsMarkovKernel (lastStateKernel (markedStateKernel J C) n) := by
    intro n
    unfold lastStateKernel
    infer_instance
  let Q := markedChainLaw J C x
  let _ : IsProbabilityMeasure Q := by unfold Q markedChainLaw; infer_instance
  let q (y : ℝ) := C⁻¹ * J y univ
  have hq : Measurable q :=
    measurable_const.mul ((Measure.measurable_coe MeasurableSet.univ).comp (Kernel.measurable J))
  apply ae_all_iff.mpr
  intro j
  let E (a : ℝ≥0∞) (n : ℕ) : Set (Finset.Iic (j + n) → Bool × ℝ) :=
    {p | (∀ k : Fin (n + 1), a ≤ q (p ⟨j + k, by simp; omega⟩).2) ∧
      ∀ k : Fin n, (p ⟨j + k + 1, by simp⟩).1 = false}
  let B (a : ℝ≥0∞) (n : ℕ) : Set (ℕ → Bool × ℝ) := frestrictLe (j + n) ⁻¹' E a n
  have hE (a : ℝ≥0∞) (n : ℕ) : MeasurableSet (E a n) := by
    let P := Finset.Iic (j + n) → Bool × ℝ
    let u (k : Fin (n + 1)) (p : P) := q (p ⟨j + k, by simp; omega⟩).2
    let v (k : Fin n) (p : P) := (p ⟨j + k + 1, by simp⟩).1
    have he : E a n = (⋂ k, {p | a ≤ u k p}) ∩ (⋂ k, {p | v k p = false}) := by
      ext p
      simp only [mem_inter_iff, mem_iInter]
      rfl
    rw [he]
    apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun k => measurableSet_le measurable_const
        (hq.comp (measurable_snd.comp (measurable_pi_apply _)))
    · exact MeasurableSet.iInter fun k => measurableSet_eq_fun
        (measurable_fst.comp (measurable_pi_apply _)) measurable_const
  let D : Set (Bool × ℝ) := {false} ×ˢ univ
  have hD : MeasurableSet D := (measurableSet_singleton _).prod MeasurableSet.univ
  have hbound (a : ℝ≥0∞) (n : ℕ) : Q (B a n) ≤ (1 - a) ^ n := by
    induction n with
    | zero =>
        simpa only [pow_zero, measure_univ] using
          (measure_mono (μ := Q) (subset_univ (B a 0)))
    | succ n ih =>
      let s := j + n
      let pair (z : ℕ → Bool × ℝ) := (frestrictLe s z, z (s + 1))
      have hm : Measurable pair :=
        (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
      have hpair : Q.map pair = Q.map (frestrictLe s) ⊗ₘ
          lastStateKernel (markedStateKernel J C) s := by
        unfold Q markedChainLaw
        exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
      have hsub : B a (n + 1) ⊆ pair ⁻¹' (E a n ×ˢ D) := by
        intro z hz
        change (∀ k : Fin (n + 2), a ≤ q (z (j + k)).2) ∧
          (∀ k : Fin (n + 1), (z (j + k + 1)).1 = false) at hz
        change ((∀ k : Fin (n + 1), a ≤ q (z (j + k)).2) ∧
          (∀ k : Fin n, (z (j + k + 1)).1 = false)) ∧ (z (s + 1)).1 = false ∧ True
        exact ⟨⟨fun k => hz.1 k.castSucc, fun k => hz.2 k.castSucc⟩,
          hz.2 ⟨n, Nat.lt_succ_self n⟩, trivial⟩
      calc
        Q (B a (n + 1)) ≤ Q.map pair (E a n ×ˢ D) := by
          rw [Measure.map_apply hm ((hE a n).prod hD)]
          exact measure_mono hsub
        _ = ∫⁻ p in E a n, 1 - q (p ⟨s, by simp [s]⟩).2 ∂Q.map (frestrictLe s) := by
          rw [hpair, Measure.compProd_apply_prod (hE a n) hD]
          exact lintegral_congr fun p => markedKernel_false J C _
        _ ≤ ∫⁻ _ in E a n, 1 - a ∂Q.map (frestrictLe s) := by
          apply setLIntegral_mono' (hE a n)
          intro p hp
          exact tsub_le_tsub_left (hp.1 ⟨n, Nat.lt_succ_self n⟩) _
        _ = (1 - a) * Q (B a n) := by
          rw [setLIntegral_const, Measure.map_apply (measurable_frestrictLe s) (hE a n)]
        _ ≤ (1 - a) ^ (n + 1) := by
          rw [pow_succ']
          gcongr
  have hpositive (a : ℝ≥0∞) (ha : 0 < a) : ∀ᵐ z ∂Q, ¬∀ n, z ∈ B a n := by
    rw [ae_iff]
    push Not
    apply le_antisymm _ bot_le
    have ha1 : 1 - a < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ha.ne'
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ha1)
    exact Eventually.of_forall fun n => by
      have hs : {z : ℕ → Bool × ℝ | ∀ k, z ∈ B a k} ⊆ B a n := fun z hz =>
        (show ∀ k, z ∈ B a k from hz) n
      exact (measure_mono hs).trans (hbound a n)
  have hall : ∀ᵐ z ∂Q, ∀ a : ℕ, ¬∀ n, z ∈ B ((a : ℝ≥0∞)⁻¹) n :=
    ae_all_iff.mpr fun a => hpositive _ (pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (by simp)))
  filter_upwards [hall, ae_markedChain_padding J C x] with z hz hp hpos
  by_contra hn
  have hfalse (k : ℕ) : (z (j + k + 1)).1 = false := by
    exact Bool.eq_false_iff.mpr fun h => hn ⟨j + k + 1, by omega, h⟩
  have hstay (k : ℕ) : (z (j + k)).2 = (z j).2 := by
    induction k with
    | zero => rfl
    | succ k ih => exact ((hp (j + k)).1 (hfalse k)).trans ih
  have hqpos : q (z j).2 ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.mpr hCtop) hpos
  obtain ⟨a, ha⟩ := ENNReal.exists_inv_nat_lt hqpos
  apply hz a
  intro n
  exact ⟨fun k => (hstay k).symm ▸ ha.le, fun k => hfalse k⟩

private theorem markedKernel_true_singleton (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x y : ℝ) :
    markedKernel J C x {(true, y)} = C⁻¹ * J x {y} := by
  have ht : Measurable (fun r : ℝ => (true, r)) := measurable_const.prodMk measurable_id
  have hf : Measurable (fun r : ℝ => (false, r)) := measurable_const.prodMk measurable_id
  have htrue : (fun r : ℝ => (true, r)) ⁻¹' {(true, y)} = {y} := by
    ext r
    simp
  have hfalse : (fun r : ℝ => (false, r)) ⁻¹' {(true, y)} = ∅ := by
    ext r
    simp
  change ((C⁻¹ • J x).map (fun r => (true, r)) +
    ((1 - C⁻¹ * J x univ) • Measure.dirac x).map (fun r => (false, r))) _ = _
  rw [Measure.add_apply, Measure.map_apply ht (measurableSet_singleton _),
    Measure.map_apply hf (measurableSet_singleton _), htrue, hfalse]
  simp [Measure.smul_apply]

private theorem markedChain_firstSelfDraw_retained
    (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x : ℝ) (hpos : J x univ ≠ 0)
    [IsMarkovKernel (markedKernel J C)] :
    markedChainLaw J C x {z | z 1 = (true, x) ∧
      retainedIndex (fun y => J y univ) z 1 = 1} = C⁻¹ * J x {x} := by
  let Q := markedChainLaw J C x
  have hz : ∀ᵐ z ∂Q, z 0 = (true, x) := ae_markedChain_initial J C x
  have he : {z | z 1 = (true, x) ∧ retainedIndex (fun y => J y univ) z 1 = 1} =ᵐ[Q]
      (fun z => z 1) ⁻¹' {(true, x)} := by
    filter_upwards [hz] with z hz
    apply propext
    change (z 1 = (true, x) ∧ retainedIndex (fun y => J y univ) z 1 = 1) ↔
      z 1 = (true, x)
    exact ⟨And.left, fun h => ⟨h, retainedIndex_one_of_mark
      (by simpa only [hz] using hpos) (congrArg Prod.fst h)⟩⟩
  change Q _ = _
  rw [measure_congr he, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _),
    map_markedChain_firstTick, markedKernel_true_singleton]

private noncomputable def mixedRetentionKernel : Kernel ℝ ℝ :=
  Kernel.piecewise (measurableSet_singleton (0 : ℝ))
    (Kernel.const ℝ (Measure.dirac 0 + Measure.dirac 1)) 0

private theorem mixedRetentionKernel_bound (y : ℝ) : mixedRetentionKernel y univ ≤ 4 := by
  by_cases hy : y = 0
  · subst y
    norm_num [mixedRetentionKernel, Kernel.piecewise_apply, Measure.add_apply]
  · simp [mixedRetentionKernel, Kernel.piecewise_apply, hy]

local instance : IsMarkovKernel (markedKernel mixedRetentionKernel 4) :=
  isMarkovKernel_markedKernel mixedRetentionKernel (by norm_num) (by simp)
    mixedRetentionKernel_bound

example :
    markedChainLaw mixedRetentionKernel 4 0 {z | z 1 = (true, 0) ∧
      retainedIndex (fun y => mixedRetentionKernel y univ) z 1 = 1} = 1 / 4 := by
  have hpos : mixedRetentionKernel 0 univ ≠ 0 := by
    norm_num [mixedRetentionKernel, Kernel.piecewise_apply, Measure.add_apply]
  have hmass : mixedRetentionKernel 0 ({0} : Set ℝ) = 1 := by
    norm_num [mixedRetentionKernel, Kernel.piecewise_apply, Measure.add_apply]
  rw [markedChain_firstSelfDraw_retained mixedRetentionKernel 4 0 hpos,
    hmass, mul_one, one_div]

end BGW.Probability.Feller.UniformizationJumpHoldAux
