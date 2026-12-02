/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRows
import BGW.LocallyFinite.ForestSize
import BGW.Probability.WeightedBridge.Conditioning
import Mathlib.Probability.Distributions.Poisson.Basic

/-! Private forest and Poisson ingredients for the Borel--Tanner identity. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

open BGW BGW.LocallyFinite
open BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge

private theorem borelZeroDensity_stepWeights_row (p : ℝ≥0) (hp : p < 1) :
    stepWeights (rowPMF p) = row p := by
  funext k
  apply NNReal.coe_injective
  change ((rowPMF p k).toNNReal : ℝ) = (row p k : ℝ)
  simp [rowPMF_apply p hp]

private theorem borelZeroDensity_map_sum_poisson (p : ℝ≥0) (r : ℕ) :
    (Measure.pi (fun _ : Fin r => poissonMeasure p)).map
      (fun ω : Fin r → ℕ => ∑ i, ω i) = poissonMeasure ((r : ℝ≥0) * p) := by
  induction r with
  | zero =>
    rw [Measure.pi_of_empty, Measure.map_dirac' (by fun_prop)]
    symm
    apply Measure.ext_of_singleton
    intro n
    cases n <;> simp [poissonMeasure_singleton]
  | succ r ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℕ) 0
    have hcomp : (fun ω : Fin (r + 1) → ℕ => ∑ i, ω i) =
        (fun z : ℕ × (Fin r → ℕ) => z.1 + ∑ i, z.2 i) ∘ e := by
      funext ω
      simp [e, Fin.sum_univ_succ, Fin.tail]
    rw [hcomp, ← Measure.map_map (by fun_prop) e.measurable,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => poissonMeasure p) 0).map_eq]
    have hadd : (fun z : ℕ × (Fin r → ℕ) => z.1 + ∑ i, z.2 i) =
        (fun z : ℕ × ℕ => z.1 + z.2) ∘ Prod.map id (fun ω => ∑ i, ω i) := rfl
    rw [hadd, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map]
    · simp only [ih, Measure.map_id, Nat.cast_succ, add_mul, one_mul]
      simpa [Measure.conv, add_comm] using
        (poissonMeasure_conv_poissonMeasure p ((r : ℝ≥0) * p))
    · exact measurable_id
    · fun_prop

private noncomputable def borelTreeStep (T : Tree) : ℕ :=
  {u | Present T u}.ncard - 1

private theorem borelTreeStep_toLocallyFinite (t : PlaneTree) :
    borelTreeStep t.toLocallyFinite = t.size - 1 := by
  rw [borelTreeStep, ncard_present_toLocallyFinite]

private theorem borelZeroDensity_measurable_treeStep : Measurable borelTreeStep := by
  apply measurable_to_countable'
  intro k
  have hset : borelTreeStep ⁻¹' {k} =
      sizeEvent (k + 1) ∪ if k = 0 then {T : Tree | ¬ FiniteVertices T} else ∅ := by
    ext T
    by_cases hT : FiniteVertices T
    · obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
      rw [Set.mem_preimage, Set.mem_singleton_iff, borelTreeStep_toLocallyFinite]
      have hs := PlaneTree.size_pos t
      simp only [Set.mem_union, Set.mem_ite_empty_right, Set.mem_ofPred_eq]
      rw [show t.toLocallyFinite ∈ sizeEvent (k + 1) ↔ t.size = k + 1 from
        toLocallyFinite_mem_sizeEvent_iff t (k + 1)]
      simp only [t.finiteVertices_toLocallyFinite, not_true_eq_false, and_false, or_false]
      exact Nat.sub_eq_iff_eq_add hs
    · have hinf : {u | Present T u}.Infinite := hT
      have hn : {u | Present T u}.ncard = 0 := hinf.ncard
      simp [borelTreeStep, hn, hT, sizeEvent, eq_comm]
  rw [hset]
  exact (measurableSet_sizeEvent _).union (by
    split_ifs
    · exact measurableSet_finiteVertices.compl
    · exact MeasurableSet.empty)

private theorem borelZeroDensity_poisson_size_atom (p : ℝ≥0) (k : ℕ) :
    bienaymeLaw (poissonMeasure p) (sizeEvent (k + 1)) = (row p k : ℝ≥0∞) := by
  have he : countBridges (k + 1) = {ω : Fin (k + 1) → ℕ | ∑ i, ω i = k} := by
    ext ω
    simp [countBridges]
  have hmap := congrArg (fun μ : Measure ℕ => μ {k}) (borelZeroDensity_map_sum_poisson p (k + 1))
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hmap
  have h := natCast_mul_bienaymeLaw_sizeEvent_eq_pi (poissonMeasure p) (k + 1)
  rw [he] at h
  rw [show {ω : Fin (k + 1) → ℕ | ∑ i, ω i = k} =
    (fun ω : Fin (k + 1) → ℕ => ∑ i, ω i) ⁻¹' {k} from rfl, hmap] at h
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.coe_ne_top |>.mp
  have hr := congrArg ENNReal.toReal h
  rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  rw [ENNReal.coe_toReal, coe_row]
  push_cast at hr
  apply (mul_right_inj' (by positivity : (k : ℝ) + 1 ≠ 0)).mp
  rw [hr, Nat.factorial_succ, mul_pow, mul_pow, ← Real.exp_nat_mul]
  push_cast
  rw [show -(((k : ℝ) + 1) * p) = -(p : ℝ) + k * -(p : ℝ) by ring,
    Real.exp_add]
  field_simp

private theorem borelZeroDensity_map_treeStep (p : ℝ≥0) (hp : p < 1) :
    (bienaymeLaw (poissonMeasure p)).map borelTreeStep = (rowPMF p).toMeasure := by
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply borelZeroDensity_measurable_treeStep (measurableSet_singleton k),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), rowPMF_apply p hp]
  have hfin : ∀ᵐ T ∂bienaymeLaw (poissonMeasure p), FiniteVertices T :=
    ae_finiteVertices_bienaymeLaw (poissonMeasure p)
      (by rw [poisson_mean]; exact_mod_cast hp.le) (poisson_not_one_aux p)
  have heq : borelTreeStep ⁻¹' {k} =ᵐ[bienaymeLaw (poissonMeasure p)] sizeEvent (k + 1) := by
    filter_upwards [hfin] with T hT
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
    rw [Set.mem_preimage, Set.mem_singleton_iff, borelTreeStep_toLocallyFinite,
      toLocallyFinite_mem_sizeEvent_iff]
    apply propext
    exact Nat.sub_eq_iff_eq_add (PlaneTree.size_pos t)
  rw [measure_congr heq, borelZeroDensity_poisson_size_atom]


private theorem borelZeroDensity_normalizer_eq_pi (p : ℝ≥0) (hp : p < 1) (ell k : ℕ) :
    (normalizer (row p) ell k : ℝ≥0∞) =
      Measure.pi (fun _ : Fin ell => (rowPMF p).toMeasure) (sumEvent ell k) := by
  have ht : stepTotalMass (row p) = 1 := row_prob p hp
  have h0 : stepTotalMass (row p) ≠ 0 := by simp [ht]
  have h1 : stepTotalMass (row p) ≠ ⊤ := by simp [ht]
  have he : normalizedStepLaw (row p) h0 h1 = rowPMF p := by
    ext j
    simp [ht]
    exact (rowPMF_apply p hp j).symm
  have hi := iidStepMeasure_sumEvent (row p) h0 h1 ell k
  change (Measure.pi (fun _ : Fin ell =>
    (normalizedStepLaw (row p) h0 h1).toMeasure)) (sumEvent ell k) = _ at hi
  rw [he, ht, one_pow, div_one] at hi
  exact hi.symm

private theorem borelZeroDensity_pi_forest_event (p : ℝ≥0) (hp : p < 1) (ell k : ℕ) :
    (Measure.pi (fun _ : Fin ell => bienaymeLaw (poissonMeasure p)))
      ((fun F : Fin ell → Tree => ∑ i, borelTreeStep (F i)) ⁻¹' {k}) =
    forestWeight (fun d => poissonMeasure p {d}) ell (ell + k) := by
  rw [← forestLaw_forestSizeEvent (poissonMeasure p) ell (ell + k)]
  have hfin_one (p : ℝ≥0) (hp : p < 1) :
      ∀ᵐ T ∂bienaymeLaw (poissonMeasure p), FiniteVertices T :=
    ae_finiteVertices_bienaymeLaw (poissonMeasure p)
      (by rw [poisson_mean]; exact_mod_cast hp.le) (poisson_not_one_aux p)
  have hfin_i (i : Fin ell) :
      ∀ᵐ F ∂(Measure.pi (fun _ : Fin ell => bienaymeLaw (poissonMeasure p))),
        FiniteVertices (F i) := by
    have hm : (Measure.pi (fun _ : Fin ell => bienaymeLaw (poissonMeasure p))).map
        (Function.eval i) = bienaymeLaw (poissonMeasure p) := by
      simpa using (measurePreserving_eval
        (fun _ : Fin ell => bienaymeLaw (poissonMeasure p)) i).map_eq
    have hh : ∀ᵐ T ∂((Measure.pi (fun _ : Fin ell => bienaymeLaw (poissonMeasure p))).map
        (Function.eval i)), FiniteVertices T := by
      rw [hm]
      exact hfin_one p hp
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable
      measurableSet_finiteVertices).mp hh
  apply measure_congr
  filter_upwards [ae_all_iff.mpr hfin_i] with F hF
  let ts : Fin ell → PlaneTree := fun i =>
    Classical.choose ((exists_toLocallyFinite_iff (F i)).mpr (hF i))
  have hts (i : Fin ell) : (ts i).toLocallyFinite = F i :=
    Classical.choose_spec ((exists_toLocallyFinite_iff (F i)).mpr (hF i))
  have hsum : (∑ i, borelTreeStep (F i)) + ell = ∑ i, (ts i).size := by
    calc
      (∑ i, borelTreeStep (F i)) + ell =
          (∑ i, borelTreeStep (F i)) + ∑ _i : Fin ell, 1 := by simp
      _ = ∑ i, (borelTreeStep (F i) + 1) := Finset.sum_add_distrib.symm
      _ = ∑ i, (ts i).size := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hts i, borelTreeStep_toLocallyFinite]
        exact Nat.sub_add_cancel (PlaneTree.size_pos (ts i))
  apply propext
  change ((∑ i, borelTreeStep (F i)) = k ↔ F ∈ forestSizeEvent ell (ell + k))
  constructor
  · intro hk
    refine ⟨ts, ?_, funext fun i => (hts i).symm⟩
    omega
  · rintro ⟨ss, hss, hFss⟩
    have heq : ss = ts := by
      funext i
      apply PlaneTree.toLocallyFinite_injective
      exact (congrFun hFss i).symm.trans (hts i).symm
    subst ss
    change (∑ i, borelTreeStep (F i)) = k
    omega

private theorem borelZeroDensity_normalizer_eq_forestWeight (p : ℝ≥0) (hp : p < 1) (ell k : ℕ) :
    (normalizer (row p) ell k : ℝ≥0∞) =
      forestWeight (fun d => poissonMeasure p {d}) ell (ell + k) := by
  rw [borelZeroDensity_normalizer_eq_pi p hp]
  let μ : Fin ell → Measure Tree := fun _ => bienaymeLaw (poissonMeasure p)
  let g : (Fin ell → Tree) → (Fin ell → ℕ) := fun F i => borelTreeStep (F i)
  let S : (Fin ell → ℕ) → ℕ := fun ω => ∑ i, ω i
  have hg : Measurable g := Measurable.of_eval fun i =>
    borelZeroDensity_measurable_treeStep.comp (measurable_pi_apply i)
  have hS : Measurable S := by fun_prop
  have hmaps : (Measure.pi μ).map (S ∘ g) = (Measure.pi
      (fun _ : Fin ell => (rowPMF p).toMeasure)).map S := by
    rw [← Measure.map_map hS hg,
      Measure.pi_map_pi (fun _ => borelZeroDensity_measurable_treeStep.aemeasurable)]
    simp only [μ, borelZeroDensity_map_treeStep p hp]
  have hev := congrArg (fun ν : Measure ℕ => ν {k}) hmaps
  rw [Measure.map_apply (hS.comp hg) (measurableSet_singleton k),
    Measure.map_apply hS (measurableSet_singleton k)] at hev
  change (Measure.pi (fun _ : Fin ell => (rowPMF p).toMeasure)) (S ⁻¹' {k}) = _
  rw [← hev]
  exact borelZeroDensity_pi_forest_event p hp ell k

private theorem borelZeroDensity_normalizer_real (p : ℝ≥0) (hp : p < 1) {ell : ℕ}
    (hell : 0 < ell) (k : ℕ) :
    (normalizer (stepWeights (rowPMF p)) ell k : ℝ) =
      (ell : ℝ) / (ell + k : ℕ) *
        (Real.exp (-((p : ℝ) * (ell + k : ℕ))) *
          ((p : ℝ) * (ell + k : ℕ)) ^ k / k.factorial) := by
  rw [borelZeroDensity_stepWeights_row p hp]
  have hcount : countForestBridges ell (ell + k) =
      {ω : Fin (ell + k) → ℕ | ∑ i, ω i = k} := by
    ext ω
    simp only [countForestBridges, Set.mem_ofPred_eq]
    omega
  have hmap := congrArg (fun μ : Measure ℕ => μ {k}) (borelZeroDensity_map_sum_poisson p (ell + k))
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton k)] at hmap
  change Measure.pi (fun _ : Fin (ell + k) => poissonMeasure p)
    {ω | ∑ i, ω i = k} = _ at hmap
  have hk := natCast_mul_forestWeight_eq_pi (poissonMeasure p) (Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt hell)) (ell + k)
  rw [hcount, hmap, poissonMeasure_singleton] at hk
  have hr := congrArg ENNReal.toReal hk
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  apply (mul_right_inj' (by positivity : ((ell + k : ℕ) : ℝ) ≠ 0)).mp
  have hn := congrArg ENNReal.toReal (borelZeroDensity_normalizer_eq_forestWeight p hp ell k)
  rw [ENNReal.coe_toReal] at hn
  calc
    ((ell + k : ℕ) : ℝ) * (normalizer (row p) ell k : ℝ) =
        ((ell + k : ℕ) : ℝ) * (forestWeight (fun d => poissonMeasure p {d})
          ell (ell + k)).toReal := by rw [hn]
    _ = (ell : ℝ) * (Real.exp (-(((ell + k : ℕ) : ℝ≥0) * p : ℝ≥0) : ℝ) *
          ((((ell + k : ℕ) : ℝ≥0) * p : ℝ≥0) : ℝ) ^ k / k.factorial) := hr
    _ = ((ell + k : ℕ) : ℝ) * ((ell : ℝ) / (ell + k : ℕ) *
        (Real.exp (-((p : ℝ) * (ell + k : ℕ))) *
          ((p : ℝ) * (ell + k : ℕ)) ^ k / k.factorial)) := by
      push_cast
      field_simp

end BGW.Multitype.TwoType.LongCycleFactorization
