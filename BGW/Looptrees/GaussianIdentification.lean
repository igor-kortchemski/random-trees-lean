/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.GaussianHeight
public import BGW.LocallyFinite.FringeLaw
public import BGW.Spine.Trunk
public import BGW.StableTrees.Scalar.ForestBounds
public import BGW.StableTrees.OffspringMean
import all BGW.Looptrees.GaussianIdentificationAuxMoments
import all BGW.Looptrees.GaussianIdentificationAuxMirror
import all BGW.Looptrees.GaussianIdentificationAuxAsymptotics
import all BGW.Looptrees.GaussianIdentificationAuxTransfer
import Mathlib.Tactic.Linarith

/-!
# Gaussian looptree-height identification

Finite-trunk transfer identifies the centered looptree height at a uniform depth-first vertex,
with coefficient `1-evenMass μ/4`, up to Gaussian-scale errors negligible in probability.

Source: [KortchemskiRichier2020], `prop:bias`, `thm:trunk2`, and `lem:tightfd` (ii).
-/

@[expose] public section

noncomputable section

attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

open BGW BGW.PlaneTree BGW.StableTrees BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Classical ENNReal NNReal

namespace BGW.Looptrees

open BGW.Spine

/-- Cycle distance contributed by one spine step. The branch coordinate is `k-j+1`; this is the
existing `cycleDist`, not a second looptree-distance definition. -/
def spineLoopHeight (st : SpineStep) : ℕ :=
  cycleDist (st.1.1 + 1) 0 (st.1.1 - st.1.2 + 1)

/-- Number of children to the right of the spine child. -/
def spineRight (st : SpineStep) : ℕ := st.1.1 - st.1.2

/-- Number of children to the left of the spine child. -/
def spineLeft (st : SpineStep) : ℕ := st.1.2 - 1

/-- The spine cycle contribution in the direct minimum formula `min(k-j+1,j)`. -/
theorem spineLoopHeight_eq_min (st : SpineStep) :
    spineLoopHeight st = min (st.1.1 - st.1.2 + 1) st.1.2 := by
  have hst := st.2
  simp only [spineLoopHeight, cycleDist, Nat.dist_zero_left]
  congr 1
  omega

/-- Real mass of the even offspring degrees, with zero included. -/
noncomputable def evenMass (μ : PMF ℕ) : ℝ := (μ.toMeasure).real {k | Even k}

/-- The centered spine contribution whose exact-size average identifies the looptree height.
The same constant is subtracted at every step; sum over children within each degree before using
criticality to cancel across degrees. -/
noncomputable def loopDefect (μ : PMF ℕ) (st : SpineStep) : ℝ :=
  (spineLoopHeight st : ℝ) - (spineRight st : ℝ) / 2 - (1 - evenMass μ / 4)

/-- Sum of the defect over all one-based children of a fixed degree. -/
noncomputable def degreeLoopDefectSum (μ : PMF ℕ) (k : ℕ) : ℝ :=
  ∑ j : Fin k, loopDefect μ ⟨(k, j.1 + 1), by omega⟩

private theorem loopDefect_step_two (μ : PMF ℕ) {k j : ℕ} (hj : j < k) :
    loopDefect μ ⟨(k + 2, j + 2), by omega⟩ =
      loopDefect μ ⟨(k, j + 1), by omega⟩ + 1 / 2 := by
  rw [loopDefect, loopDefect, spineLoopHeight_eq_min, spineLoopHeight_eq_min]
  have hmin : min (k + 2 - (j + 2) + 1) (j + 2) = min (k - (j + 1) + 1) (j + 1) + 1 := by
    omega
  simp only [spineRight]
  rw [hmin]
  have hright : k + 2 - (j + 2) = k - (j + 1) + 1 := by omega
  rw [hright]
  push_cast
  ring

/-- Exact fixed-degree defect sum; this sum need not vanish. The odd-degree term remains outside
the factor multiplying `k`, so criticality can cancel the degree averages in both variance
regimes. -/
theorem degreeLoopDefectSum_eq (μ : PMF ℕ) (k : ℕ) :
    degreeLoopDefectSum μ k =
      (k : ℝ) * (3 / 4 - (1 - evenMass μ / 4)) +
        (if Odd k then (1 / 4 : ℝ) else 0) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [degreeLoopDefectSum]
  | one =>
      simp [degreeLoopDefectSum, loopDefect, spineLoopHeight_eq_min, spineRight]
      ring
  | more k ih _ =>
      unfold degreeLoopDefectSum
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      have hinter : (∑ j : Fin k, loopDefect μ ⟨(k + 2, j.1 + 1 + 1), by omega⟩) =
          degreeLoopDefectSum μ k + (k : ℝ) / 2 := by
        calc
          _ = ∑ j : Fin k, (loopDefect μ ⟨(k, j.1 + 1), by omega⟩ + 1 / 2) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact loopDefect_step_two μ j.2
          _ = degreeLoopDefectSum μ k + ∑ _j : Fin k, (1 / 2 : ℝ) := by
            rw [Finset.sum_add_distrib, degreeLoopDefectSum]
          _ = _ := by simp [div_eq_mul_inv]
      have hone : loopDefect μ ⟨(k + 2, 0 + 1), by omega⟩ =
          1 - ((k + 2 - (0 + 1) : ℕ) : ℝ) / 2 - (1 - evenMass μ / 4) := by
        simp [loopDefect, spineLoopHeight_eq_min, spineRight]
      have hlast : loopDefect μ ⟨(k + 2, k + 1 + 1), by omega⟩ =
          1 - (1 - evenMass μ / 4) := by
        simp [loopDefect, spineLoopHeight_eq_min, spineRight]
      have hparity : (if Odd (k + 2) then (1 / 4 : ℝ) else 0) =
          if Odd k then (1 / 4 : ℝ) else 0 := by
        simp [Nat.odd_add_one]
      rw [hone, hlast, hparity, hinter, ih]
      push_cast
      ring

private theorem hasSum_pmf_real_set (μ : PMF ℕ) (S : Set ℕ) :
    HasSum (S.indicator (fun k => (μ k).toReal)) (μ.toMeasure.real S) := by
  have hsum : Summable (fun k => (μ k).toReal) := by
    apply ENNReal.summable_toReal
    rw [PMF.tsum_coe]
    exact ENNReal.one_ne_top
  have heval : (∑' k, S.indicator (fun k => (μ k).toReal) k) = μ.toMeasure.real S := by
    calc
      _ = ∑' k : S, (μ k.1).toReal :=
        (@tsum_subtype ℝ ℕ _ _ S (fun k => (μ k).toReal)).symm
      _ = ∑' k : S, μ.toMeasure.real {k.1} := by
        apply tsum_congr
        intro k
        change (μ k.1).toReal = (μ.toMeasure {k.1}).toReal
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      _ = ∑' k : S, μ.toMeasure.real {k.1} • (1 : ℝ) := by
        apply tsum_congr
        intro k
        rw [smul_eq_mul, mul_one]
      _ = ∫ _k in S, (1 : ℝ) ∂μ.toMeasure := by
        rw [setIntegral_countable (fun _ : ℕ => (1 : ℝ)) S.to_countable
          (integrable_const (1 : ℝ)).integrableOn]
      _ = _ := by simp
  rw [← heval]
  exact (hsum.indicator S).hasSum

private theorem hasSum_degree_masses {μ : PMF ℕ} (hμ : IsCritical μ) :
    HasSum (fun k : ℕ => (k : ℝ) * (μ k).toReal) 1 := by
  have hsum : (∑' k : ℕ, (k : ℝ≥0∞) * μ k) ≠ ⊤ := by
    rw [hμ]
    exact ENNReal.one_ne_top
  have hreal := ENNReal.hasSum_toReal hsum
  have hone : (∑' k : ℕ, (k : ℝ≥0∞) * μ k).toReal = 1 := by
    rw [hμ, ENNReal.toReal_one]
  convert hreal using 1
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  · rw [← hone, ENNReal.tsum_toReal_eq (f := fun k : ℕ => (k : ℝ≥0∞) * μ k)
      (fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (PMF.apply_ne_top μ k))]

/-- For a critical offspring law, summing over children within each degree first gives an
absolutely summable degree-averaged defect whose sum across degrees is zero, in both finite and
infinite variance. Degree-truncated means need not vanish and require a separate bound in the
infinite-variance proof. -/
theorem hasSum_degree_sum_loopDefect {μ : PMF ℕ} (hμ : IsCritical μ) :
    HasSum (fun k : ℕ => (μ k).toReal * degreeLoopDefectSum μ k) 0 := by
  have hoddCompl : {k : ℕ | Odd k} = {k : ℕ | Even k}ᶜ := by
    ext k
    simp [Nat.not_even_iff_odd]
  have hoddMass : μ.toMeasure.real {k : ℕ | Odd k} = 1 - evenMass μ := by
    rw [hoddCompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ, evenMass]
  have hmean := hasSum_degree_masses hμ
  have hodd := hasSum_pmf_real_set μ {k | Odd k}
  rw [hoddMass] at hodd
  have hsum := ((hmean.mul_left (evenMass μ)).sub hmean).add hodd |>.mul_left (1 / 4)
  rw [show (1 / 4 : ℝ) * (evenMass μ * 1 - 1 + (1 - evenMass μ)) = 0 by ring] at hsum
  apply hsum.congr
  intro t
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [degreeLoopDefectSum_eq]
  split_ifs <;> ring

/-- In finite variance the defect is integrable under the size-biased trunk-step law. -/
theorem integrable_loopDefect {μ : PMF ℕ} (hμ : IsCritical μ)
    (hfin : MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure) :
    Integrable (loopDefect μ)
      (spineStepLaw μ.toMeasure
        (by
          have hm : offspringMean μ.toMeasure = 1 :=
            (isCritical_iff_offspringMean_eq_one μ).mp hμ
          rw [hm]
          exact one_ne_zero)
        (by
          have hm : offspringMean μ.toMeasure = 1 :=
            (isCritical_iff_offspringMean_eq_one μ).mp hμ
          rw [hm]
          exact ENNReal.one_ne_top)).toMeasure := by
  let hm0 : offspringMean μ.toMeasure ≠ 0 := by
    rw [(isCritical_iff_offspringMean_eq_one μ).mp hμ]
    exact one_ne_zero
  let hmfin : offspringMean μ.toMeasure ≠ ⊤ := by
    rw [(isCritical_iff_offspringMean_eq_one μ).mp hμ]
    exact ENNReal.one_ne_top
  let ν := spineStepLaw μ.toMeasure hm0 hmfin
  change Integrable (loopDefect μ) ν.toMeasure
  apply GaussianIdentification.integrable_pmf_of_summable
  have hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal) :=
    (hasSum_degree_masses hμ).summable
  have hsqi : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure :=
    (memLp_two_iff_integrable_sq
      (measurable_of_countable _).aestronglyMeasurable).1 hfin
  have hsq : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) := by
    rw [← Measure.sum_smul_dirac μ.toMeasure] at hsqi
    have hs := hsqi.summable_of_dirac
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Real.norm_of_nonneg (sq_nonneg _)] at hs
    convert hs using 1
    ext k
    ring
  have hbound (st : SpineStep) : ‖loopDefect μ st‖ ≤
      2 * (st.1.1 : ℝ) + |1 - evenMass μ / 4| := by
    have hloop : spineLoopHeight st ≤ st.1.1 := by
      rw [spineLoopHeight_eq_min]
      exact (min_le_right _ _).trans st.2.2
    have hright : spineRight st ≤ st.1.1 := Nat.sub_le _ _
    rw [loopDefect, Real.norm_eq_abs]
    calc
      |(spineLoopHeight st : ℝ) - (spineRight st : ℝ) / 2 -
          (1 - evenMass μ / 4)| ≤
          |(spineLoopHeight st : ℝ) - (spineRight st : ℝ) / 2| +
            |1 - evenMass μ / 4| := GaussianIdentification.abs_sub_two_le
          ((spineLoopHeight st : ℝ) - (spineRight st : ℝ) / 2) (1 - evenMass μ / 4)
      _ ≤ |(spineLoopHeight st : ℝ)| + |(spineRight st : ℝ) / 2| +
          |1 - evenMass μ / 4| := add_le_add_left (abs_sub _ _) _
      _ = (spineLoopHeight st : ℝ) + (spineRight st : ℝ) / 2 +
          |1 - evenMass μ / 4| := by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      _ ≤ _ := by
        have hl : (spineLoopHeight st : ℝ) ≤ (st.1.1 : ℝ) := by exact_mod_cast hloop
        have hr : (spineRight st : ℝ) ≤ (st.1.1 : ℝ) := by exact_mod_cast hright
        linarith
  have hs := GaussianIdentification.summable_spineStep_of_moments
    (f := loopDefect μ) (A := 2) (C := |1 - evenMass μ / 4|)
    hbound hsq hmean
  convert hs using 1
  ext st
  simp only [ν, spineStepLaw_apply,
    show offspringMean μ.toMeasure = 1 from
      (isCritical_iff_offspringMean_eq_one μ).mp hμ,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), div_one]

/-- In finite variance the defect has integral zero under the size-biased trunk-step law. -/
theorem integral_loopDefect {μ : PMF ℕ} (hμ : IsCritical μ)
    (hfin : MemLp (fun k : ℕ => (k : ℝ)) 2 μ.toMeasure) :
    ∫ st, loopDefect μ st ∂(spineStepLaw μ.toMeasure
      (by
        have hm : offspringMean μ.toMeasure = 1 :=
          (isCritical_iff_offspringMean_eq_one μ).mp hμ
        rw [hm]
        exact one_ne_zero)
      (by
        have hm : offspringMean μ.toMeasure = 1 :=
          (isCritical_iff_offspringMean_eq_one μ).mp hμ
        rw [hm]
        exact ENNReal.one_ne_top)).toMeasure = 0 := by
  let hm0 : offspringMean μ.toMeasure ≠ 0 := by
    rw [(isCritical_iff_offspringMean_eq_one μ).mp hμ]
    exact one_ne_zero
  let hmfin : offspringMean μ.toMeasure ≠ ⊤ := by
    rw [(isCritical_iff_offspringMean_eq_one μ).mp hμ]
    exact ENNReal.one_ne_top
  let ν := spineStepLaw μ.toMeasure hm0 hmfin
  change ∫ st, loopDefect μ st ∂ν.toMeasure = 0
  have hint : Integrable (loopDefect μ) ν.toMeasure := integrable_loopDefect hμ hfin
  rw [PMF.integral_eq_tsum ν _ hint]
  have hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal) :=
    (hasSum_degree_masses hμ).summable
  have hsqi : Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ.toMeasure :=
    (memLp_two_iff_integrable_sq
      (measurable_of_countable _).aestronglyMeasurable).1 hfin
  have hsq : Summable (fun k : ℕ => (k : ℝ) ^ 2 * (μ k).toReal) := by
    rw [← Measure.sum_smul_dirac μ.toMeasure] at hsqi
    have hs := hsqi.summable_of_dirac
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Real.norm_of_nonneg (sq_nonneg _)] at hs
    convert hs using 1
    ext k
    ring
  have hbound (st : SpineStep) : ‖loopDefect μ st‖ ≤
      2 * (st.1.1 : ℝ) + |1 - evenMass μ / 4| := by
    have hloop : spineLoopHeight st ≤ st.1.1 := by
      rw [spineLoopHeight_eq_min]
      exact (min_le_right _ _).trans st.2.2
    have hright : spineRight st ≤ st.1.1 := Nat.sub_le _ _
    rw [loopDefect, Real.norm_eq_abs]
    calc
      |(spineLoopHeight st : ℝ) - (spineRight st : ℝ) / 2 -
          (1 - evenMass μ / 4)| ≤
          |(spineLoopHeight st : ℝ) - (spineRight st : ℝ) / 2| +
            |1 - evenMass μ / 4| := GaussianIdentification.abs_sub_two_le
          ((spineLoopHeight st : ℝ) - (spineRight st : ℝ) / 2) (1 - evenMass μ / 4)
      _ ≤ |(spineLoopHeight st : ℝ)| + |(spineRight st : ℝ) / 2| +
          |1 - evenMass μ / 4| := add_le_add_left (abs_sub _ _) _
      _ = (spineLoopHeight st : ℝ) + (spineRight st : ℝ) / 2 +
          |1 - evenMass μ / 4| := by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      _ ≤ _ := by
        have hl : (spineLoopHeight st : ℝ) ≤ (st.1.1 : ℝ) := by exact_mod_cast hloop
        have hr : (spineRight st : ℝ) ≤ (st.1.1 : ℝ) := by exact_mod_cast hright
        linarith
  have hs := GaussianIdentification.summable_spineStep_of_moments
    (f := loopDefect μ) (A := 2) (C := |1 - evenMass μ / 4|)
    hbound hsq hmean
  have hatom (st : SpineStep) : (ν st).toReal = (μ st.1.1).toReal := by
    simp only [ν, spineStepLaw_apply,
      show offspringMean μ.toMeasure = 1 from
        (isCritical_iff_offspringMean_eq_one μ).mp hμ,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), div_one]
  simp_rw [hatom, smul_eq_mul]
  rw [GaussianIdentification.tsum_spineStep_weighted (by
    convert hs using 1)]
  simpa only [degreeLoopDefectSum] using (hasSum_degree_sum_loopDefect hμ).tsum_eq

private theorem strict_prefix_address_length {τ : PlaneTree} {i j : Fin τ.size}
    (hpre : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) (hne : i ≠ j) :
    (τ.dfsEquiv i).1.length < (τ.dfsEquiv j).1.length := by
  have hlen := hpre.length_le
  have haddr : (τ.dfsEquiv i).1 ≠ (τ.dfsEquiv j).1 := by
    intro heq
    exact hne (τ.dfsEquiv.injective (Subtype.ext heq))
  by_contra hnlt
  have heq : (τ.dfsEquiv i).1.length = (τ.dfsEquiv j).1.length := by omega
  exact haddr (hpre.eq_of_length heq)

private theorem sum_strict_ancestors (τ : PlaneTree) (j : Fin τ.size)
    (F : List ℕ → ℕ) :
    ∑ i : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 ∧ i ≠ j,
        F (τ.dfsEquiv i).1 =
      ∑ l ∈ Finset.range (τ.dfsEquiv j).1.length, F ((τ.dfsEquiv j).1.take l) := by
  let u := (τ.dfsEquiv j).1
  let S := Finset.univ.filter (fun i : Fin τ.size =>
    (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 ∧ i ≠ j)
  change ∑ i ∈ S, F (τ.dfsEquiv i).1 = ∑ l ∈ Finset.range u.length, F (u.take l)
  have huvert : τ.IsVertex u := (τ.dfsEquiv j).2
  apply Finset.sum_bij (fun i hi => (τ.dfsEquiv i).1.length)
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_range.mpr (strict_prefix_address_length hi.2.1 hi.2.2)
  · intro i hi k hk heq
    rw [Finset.mem_filter] at hi hk
    apply τ.dfsEquiv.injective
    apply Subtype.ext
    calc
      (τ.dfsEquiv i).1 = ((τ.dfsEquiv j).1).take (τ.dfsEquiv i).1.length :=
        List.prefix_iff_eq_take.mp hi.2.1
      _ = ((τ.dfsEquiv j).1).take (τ.dfsEquiv k).1.length := by rw [heq]
      _ = (τ.dfsEquiv k).1 := (List.prefix_iff_eq_take.mp hk.2.1).symm
  · intro l hl
    rw [Finset.mem_range] at hl
    have hpre : τ.IsVertex (u.take l) := by
      apply PlaneTree.IsVertex.prefix (t := τ) (u := u.take l) (v := u.drop l)
      simpa only [List.take_append_drop] using huvert
    let i : Fin τ.size := τ.dfsEquiv.symm ⟨u.take l, hpre⟩
    have hiv : (τ.dfsEquiv i).1 = u.take l := by
      exact congrArg Subtype.val (τ.dfsEquiv.apply_symm_apply ⟨u.take l, hpre⟩)
    have hipref : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1 := by
      rw [hiv]
      exact List.take_prefix _ _
    have hine : i ≠ j := by
      intro heq
      have hlen : l = u.length := by
        calc
          l = (u.take l).length := (List.length_take_of_le hl.le).symm
          _ = (τ.dfsEquiv i).1.length := (congrArg List.length hiv).symm
          _ = (τ.dfsEquiv j).1.length := congrArg (fun x =>
            (τ.dfsEquiv x).1.length) heq
          _ = u.length := rfl
      exact hl.ne hlen
    refine ⟨i, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨hipref, hine⟩⟩
    · rw [hiv, List.length_take_of_le hl.le]
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hl := strict_prefix_address_length hi.2.1 hi.2.2
    have haddr : (τ.dfsEquiv i).1 = u.take (τ.dfsEquiv i).1.length :=
      List.prefix_iff_eq_take.mp hi.2.1
    rw [haddr, List.length_take_of_le hl.le]

private def nextEntry (u : List ℕ) (l : ℕ) : ℕ := u[l]?.getD 0

private theorem range_loopHeight_eq_trunkSteps (τ : PlaneTree) (u : List ℕ)
    (hu : τ.IsVertex u) :
    (∑ l ∈ Finset.range u.length,
      cycleDist (childCount τ (u.take l) + 1) 0
        (childCount τ (u.take l) - nextEntry u l)) =
      ((trunkSteps τ u).map spineLoopHeight).sum := by
  induction τ generalizing u with
  | node ts ih =>
      cases u with
      | nil => simp [trunkSteps]
      | cons j v =>
          by_cases hj : j < ts.length
          · have hv : ts[j].IsVertex v := by
              simpa [PlaneTree.IsVertex, hj] using hu
            rw [List.length_cons, Finset.sum_range_succ']
            have htail : (∑ l ∈ Finset.range v.length,
                cycleDist (childCount (PlaneTree.node ts) ((j :: v).take (l + 1)) + 1) 0
                  (childCount (PlaneTree.node ts) ((j :: v).take (l + 1)) -
                    nextEntry (j :: v) (l + 1))) =
                ((trunkSteps ts[j] v).map spineLoopHeight).sum := by
              have hcc (l : ℕ) : childCount (PlaneTree.node ts) ((j :: v).take (l + 1)) =
                  childCount ts[j] (v.take l) := by
                simp [childCount, hj]
              simp_rw [hcc]
              simpa [nextEntry] using ih _ (List.getElem_mem hj) v hv
            rw [htail]
            simp only [trunkSteps, PlaneTree.children_node, hj, ↓reduceDIte,
              List.map_cons, List.sum_cons, List.take_zero, nextEntry,
              List.getElem?_cons_zero, Option.getD_some, spineLoopHeight]
            have hroot : childCount (PlaneTree.node ts) [] = ts.length := by
              simp [childCount]
            rw [hroot]
            have harg : ts.length - (j + 1) + 1 = ts.length - j := by omega
            rw [harg, Nat.add_comm]
          · simp [PlaneTree.IsVertex, hj] at hu

/-- Looptree height as the sum of cycle contributions along the actual ancestral trunk. -/
theorem loopHeight_eq_sum_trunkSteps (τ : PlaneTree) (i : Fin τ.size) :
    loopHeight τ i =
      ((trunkSteps τ (τ.dfsEquiv i).1).map spineLoopHeight).sum := by
  rw [loopHeight_eq_sum]
  let u := (τ.dfsEquiv i).1
  let S := Finset.univ.filter (fun l : Fin τ.size =>
    (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i)
  have hu : τ.IsVertex u := (τ.dfsEquiv i).2
  calc
    _ = ∑ l ∈ S, cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0
        (ancestorCoord τ (τ.dfsEquiv l).1 u) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_filter] at hl
      rw [lukasiewiczCoord_eq_ancestorCoord τ l i hl.2.1 hl.2.2]
      simp
      rfl
    _ = ∑ l ∈ Finset.range u.length, cycleDist (childCount τ (u.take l) + 1) 0
        (ancestorCoord τ (u.take l) u) := by
      change ∑ l: Fin τ.size with (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i,
        (fun w => cycleDist (childCount τ w + 1) 0 (ancestorCoord τ w u))
          (τ.dfsEquiv l).1 = _
      simpa only [u] using sum_strict_ancestors τ i
        (fun w => cycleDist (childCount τ w + 1) 0 (ancestorCoord τ w u))
    _ = ∑ l ∈ Finset.range u.length, cycleDist (childCount τ (u.take l) + 1) 0
        (childCount τ (u.take l) - nextEntry u l) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      have hdecomp : u.take l ++ nextEntry u l :: u.drop (l + 1) = u := by
        unfold nextEntry
        rw [List.getElem?_eq_getElem hl, Option.getD_some]
        calc
          u.take l ++ u[l] :: u.drop (l + 1) = u.take (l + 1) ++ u.drop (l + 1) := by
            rw [← List.singleton_append, ← List.append_assoc]
            exact congrArg (fun x => x ++ u.drop (l + 1))
              (List.take_succ_eq_append_getElem hl).symm
          _ = u := List.take_append_drop (l + 1) u
      have huv : τ.IsVertex (u.take l ++ nextEntry u l :: u.drop (l + 1)) := by
        rw [hdecomp]
        exact hu
      obtain ⟨_, hcoord⟩ := ancestorCoord_append_cons τ (u.take l) (u.drop (l + 1))
        (nextEntry u l) huv
      congr 2
      calc
        ancestorCoord τ (u.take l) u = ancestorCoord τ (u.take l)
            (u.take l ++ nextEntry u l :: u.drop (l + 1)) := by rw [hdecomp]
        _ = _ := hcoord
    _ = _ := range_loopHeight_eq_trunkSteps τ u hu

private theorem rightBranchingOffLocal_cons {ts : PlaneForest} {τ : PlaneTree} {j : ℕ}
    {u : List ℕ} (hj : ts[j]? = some τ) :
    rightBranchingOffLocal (PlaneTree.node ts) (j :: u) =
      ((ts.length : ℤ) - 1 - j) + rightBranchingOffLocal τ u := by
  unfold rightBranchingOffLocal
  simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, List.take_zero, List.getD_cons_zero]
  congr 1
  · simp [PlaneTree.degreeAt]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    simp only [List.take_succ_cons, List.getD_cons_succ]
    have hf : (PlaneTree.node ts).fringe? (j :: u.take l) =
        τ.fringe? (u.take l) := by simp [hj]
    cases h : τ.fringe? (u.take l) <;> simp [PlaneTree.degreeAt, hf, h]

private theorem cast_sum_trunkSteps_right (τ : PlaneTree) (u : List ℕ) (hu : τ.IsVertex u) :
    (((trunkSteps τ u).map spineRight).sum : ℤ) = rightBranchingOffLocal τ u := by
  induction τ generalizing u with
  | node ts ih =>
      cases u with
      | nil => simp [trunkSteps, rightBranchingOffLocal]
      | cons j v =>
          by_cases hj : j < ts.length
          · have hv : ts[j].IsVertex v := by
              simpa [PlaneTree.IsVertex, hj] using hu
            have hs := ih _ (List.getElem_mem hj) v hv
            simp only [trunkSteps, PlaneTree.children_node, hj, ↓reduceDIte,
              List.map_cons, List.sum_cons, spineRight, Nat.cast_add]
            rw [rightBranchingOffLocal_cons (List.getElem?_eq_getElem hj), ← hs]
            have hle : j + 1 ≤ ts.length := by omega
            rw [Nat.cast_sub hle]
            push_cast
            ring
          · simp [PlaneTree.IsVertex, hj] at hu

/-- The Łukasiewicz value at an actual vertex is the trunk's total right branching, obtained
by re-indexing the ancestor sum identity for the walk. -/
theorem lukasiewicz_eq_sum_trunkSteps (τ : PlaneTree) (i : Fin τ.size) :
    τ.lukasiewicz i = ((trunkSteps τ (τ.dfsEquiv i).1).map spineRight).sum := by
  have hi : τ.vertices[i.1]? = some (τ.dfsEquiv i).1 := by
    rw [List.getElem?_eq_getElem (by simpa only [PlaneTree.length_vertices] using i.2)]
    rfl
  rw [lukasiewicz_eq_rightBOLocal τ i _ hi]
  exact (cast_sum_trunkSteps_right τ (τ.dfsEquiv i).1 (τ.dfsEquiv i).2).symm

/-- The nonterminal detached components split into total left and right branching. -/
theorem trunkLeaves_sub_one_eq_right_add_left (s : List SpineStep) :
    trunkLeaves s - 1 = (s.map spineRight).sum + (s.map spineLeft).sum := by
  induction s with
  | nil => simp [trunkLeaves]
  | cons st s ih =>
      have hst := st.2
      simp only [trunkLeaves, List.map_cons, List.sum_cons, spineRight, spineLeft] at ih ⊢
      omega

/-- Real probability of a dependent vertex event under exact-size conditioning and a uniform DFS
index. The conditional finite-tree atoms avoid imposing a new global measurable space on trees.
The defining tree family is summable and the value is zero at inadmissible sizes, including
`n = 0`. -/
noncomputable def exactUniformVertexProbability (μ : PMF ℕ) (n : ℕ)
    (A : (τ : PlaneTree) → Fin τ.size → Prop) : ℝ :=
  ∑' τ : {τ : PlaneTree // τ.size = n},
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.1.toLocallyFinite}).toReal *
      ((n : ℝ)⁻¹ * ∑ i : Fin τ.1.size, if A τ.1 i then (1 : ℝ) else 0)

private theorem exactPlaneTreeLaw_atom {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n)
    (τ : PlaneTree) :
    (exactPlaneTreeLaw μ n : Measure PlaneTree) {τ} =
      (bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite} := by
  change Measure.map finiteTreeOrLeaf (DiscreteForest.exactTreeLaw μ n : Measure _) {τ} = _
  rw [Measure.map_apply measurable_finiteTreeOrLeaf (measurableSet_singleton τ),
    DiscreteForest.exactTreeLaw_toMeasure μ n hn]
  apply measure_congr
  filter_upwards [ae_cond_mem (LocallyFinite.measurableSet_sizeEvent n)] with t ht
  obtain ⟨σ, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff t).mpr ht.1
  simp [finiteTreeOrLeaf_toLocallyFinite, PlaneTree.toLocallyFinite_injective.eq_iff]

private theorem ae_exact_plane_size_of_finite_size {μ : PMF ℕ} {n : ℕ}
    (hn : Admissible μ n) :
    ∀ᵐ τ ∂(exactPlaneTreeLaw μ n : Measure PlaneTree), τ.size = n := by
  change ∀ᵐ τ ∂Measure.map finiteTreeOrLeaf (DiscreteForest.exactTreeLaw μ n : Measure _),
    τ.size = n
  apply (ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable
    (MeasurableSet.of_discrete : MeasurableSet {τ : PlaneTree | τ.size = n})).2
  filter_upwards [ae_exactTreeLaw_finite_size hn] with τ ht using ht.2

private theorem n_ne_zero_of_admissible {μ : PMF ℕ} {n : ℕ}
    (hn : Admissible μ n) : n ≠ 0 := by
  intro h
  subst n
  exact hn (by simp [sizeEvent_zero])

/-- At admissible size, the exact uniform-vertex probability is the corresponding integral under
the exact plane-tree law. The discrete plane-tree measurable space is local to this statement. -/
theorem exactUniformVertexProbability_eq_integral (μ : PMF ℕ) {n : ℕ}
    (hn : Admissible μ n) (A : (τ : PlaneTree) → Fin τ.size → Prop) :
    letI : MeasurableSpace PlaneTree := BGW.Probability.planeTreeMeasurableSpace
    exactUniformVertexProbability μ n A =
      ∫ τ, (n : ℝ)⁻¹ * ∑ i : Fin τ.size, if A τ i then (1 : ℝ) else 0
        ∂(exactPlaneTreeLaw μ n : Measure PlaneTree) := by
  let F : PlaneTree → ℝ := fun τ =>
    (n : ℝ)⁻¹ * ∑ i : Fin τ.size, if A τ i then (1 : ℝ) else 0
  have hn0 := n_ne_zero_of_admissible hn
  have hbound (τ : PlaneTree) (hτ : τ.size = n) : ‖F τ‖ ≤ 1 := by
    have hs : ∑ i : Fin τ.size, (if A τ i then (1 : ℝ) else 0) ≤
        ∑ _i : Fin τ.size, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs <;> norm_num
    have hnonneg : 0 ≤ F τ := by
      dsimp [F]
      positivity
    rw [Real.norm_of_nonneg hnonneg]
    calc
      F τ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin τ.size, 1 := by
        exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 := by simp [hτ, hn0]
  have hint : Integrable F (exactPlaneTreeLaw μ n : Measure PlaneTree) := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_of_countable F).aestronglyMeasurable
    filter_upwards [ae_exact_plane_size_of_finite_size hn] with τ hτ
    exact hbound τ hτ
  change exactUniformVertexProbability μ n A =
    ∫ τ, F τ ∂(exactPlaneTreeLaw μ n : Measure PlaneTree)
  calc
    exactUniformVertexProbability μ n A = ∑' τ : PlaneTree,
        if τ.size = n then
          ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal * F τ else 0 := by
      unfold exactUniformVertexProbability
      calc
        _ = ∑' τ : PlaneTree, Set.indicator {τ : PlaneTree | τ.size = n} (fun τ =>
            ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal * F τ) τ :=
          @tsum_subtype ℝ PlaneTree _ _ {τ : PlaneTree | τ.size = n} (fun τ =>
            ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.toLocallyFinite}).toReal * F τ)
        _ = _ := by
          apply tsum_congr
          intro τ
          simp [Set.indicator, F]
    _ = ∑' τ : PlaneTree, (exactPlaneTreeLaw μ n : Measure PlaneTree).real {τ} • F τ := by
      apply tsum_congr
      intro τ
      rw [measureReal_def, exactPlaneTreeLaw_atom hn τ]
      by_cases hτ : τ.size = n
      · simp only [ite_eq_left hτ, smul_eq_mul]
      · rw [cond_sizeEvent_singleton]
        simp only [ite_eq_right hτ, ENNReal.toReal_zero, zero_smul]
    _ = _ := (integral_countable hint).symm

/-- The trivial vertex event has exact uniform-vertex probability one at admissible size. -/
theorem exactUniformVertexProbability_true (μ : PMF ℕ) {n : ℕ}
    (hn : Admissible μ n) :
    exactUniformVertexProbability μ n (fun _ _ => True) = 1 := by
  rw [exactUniformVertexProbability_eq_integral μ hn]
  have hn0 := n_ne_zero_of_admissible hn
  have hconst : ∀ᵐ τ ∂(exactPlaneTreeLaw μ n : Measure PlaneTree),
      (n : ℝ)⁻¹ * ∑ _i : Fin τ.size, (1 : ℝ) = 1 := by
    filter_upwards [ae_exact_plane_size_of_finite_size hn] with τ hτ
    simp [hτ, hn0]
  simp only [ite_true]
  rw [integral_congr_ae hconst]
  simp

/-- The left-branching count at a vertex. -/
def leftBranching (τ : PlaneTree) (i : Fin τ.size) : ℕ :=
  ((trunkSteps τ (τ.dfsEquiv i).1).map spineLeft).sum

private theorem map_spineLeft_trunkSteps (τ : PlaneTree) (u : List ℕ)
    (hu : τ.IsVertex u) : (trunkSteps τ u).map spineLeft = u := by
  induction τ generalizing u with
  | node ts ih =>
      cases u with
      | nil => simp [trunkSteps]
      | cons j v =>
          by_cases hj : j < ts.length
          · have hv : ts[j].IsVertex v := by
              simpa [PlaneTree.IsVertex, hj] using hu
            simp only [trunkSteps, PlaneTree.children_node, hj, ↓reduceDIte,
              List.map_cons, spineLeft]
            rw [ih _ (List.getElem_mem hj) v hv]
            simp
          · simp [PlaneTree.IsVertex, hj] at hu

private theorem leftBranchingOff_cons (j : ℕ) (u : List ℕ) :
    leftBranchingOffLocal (j :: u) =
      (j : ℤ) + leftBranchingOffLocal u := by
  simp [leftBranchingOffLocal, List.range_succ_eq_map, List.map_map, Function.comp_def]

private theorem leftBranchingOff_eq_sum (u : List ℕ) :
    leftBranchingOffLocal u = ((u.map fun j => (j : ℤ))).sum := by
  induction u with
  | nil => simp [leftBranchingOffLocal]
  | cons j u ih => simp [leftBranchingOff_cons, ih]

private theorem cast_leftBranching (τ : PlaneTree) (i : Fin τ.size) :
    (leftBranching τ i : ℤ) =
      leftBranchingOffLocal (τ.dfsEquiv i).1 := by
  rw [leftBranching, map_spineLeft_trunkSteps τ _ (τ.dfsEquiv i).2]
  induction (τ.dfsEquiv i).1 with
  | nil => simp [leftBranchingOffLocal]
  | cons j u ih =>
      rw [leftBranchingOffLocal_cons]
      simp only [List.sum_cons, Nat.cast_add, ih]

/-- Mirror symmetry identifies the exact uniform-vertex laws of left and right branching on
every integer event, including singleton and tail events. -/
theorem exactUniformVertex_leftBranching_eq (μ : PMF ℕ) (n : ℕ) (S : Set ℤ) :
    exactUniformVertexProbability μ n
        (fun τ i => (leftBranching τ i : ℤ) ∈ S) =
      exactUniformVertexProbability μ n (fun τ i => τ.lukasiewicz i ∈ S) := by
  let e : {τ : PlaneTree // τ.size = n} ≃ {τ : PlaneTree // τ.size = n} :=
    { toFun := fun τ => ⟨τ.1.mirror, by simpa only [mirror_size'] using τ.2⟩
      invFun := fun τ => ⟨τ.1.mirror, by simpa only [mirror_size'] using τ.2⟩
      left_inv := fun τ => by apply Subtype.ext; exact PlaneTree.mirror_mirror τ.1
      right_inv := fun τ => by apply Subtype.ext; exact PlaneTree.mirror_mirror τ.1 }
  unfold exactUniformVertexProbability
  rw [← e.tsum_eq]
  apply tsum_congr
  intro τ
  have hsize : τ.1.mirror.size = n := by simpa only [mirror_size'] using τ.2
  have havg := average_leftBranching_eq_mirror leftBranching cast_leftBranching τ.1.mirror S
  rw [PlaneTree.mirror_mirror τ.1] at havg
  have hatom : ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.1.toLocallyFinite}).toReal =
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.1.mirror.toLocallyFinite}).toReal := by
    rw [cond_sizeEvent_singleton, cond_sizeEvent_singleton, τ.2, hsize,
      PlaneTree.weight_mirror]
  rw [hatom]
  congr 2



/-- Singleton specialization of mirror symmetry for left and right branching. -/
theorem exactUniformVertex_leftBranching_eq_singleton (μ : PMF ℕ) (n : ℕ) (z : ℤ) :
    exactUniformVertexProbability μ n (fun τ i => (leftBranching τ i : ℤ) = z) =
      exactUniformVertexProbability μ n (fun τ i => τ.lukasiewicz i = z) := by
  simpa only [Set.mem_singleton_iff] using
    exactUniformVertex_leftBranching_eq μ n {z}

/-- Uniform smallness of centered independent trunk sums at every height of order `n/B_n`.
The exceptional probabilities are real suprema over the displayed natural heights. In infinite
variance the proof must first sum within each degree, then use critical cancellation across degrees
and bound the generally nonzero degree-truncated mean before truncation; no `MemLp` premise is
added. -/
theorem trunkStar_defectSum_tendsto {μ : PMF ℕ} {B : ℕ → ℝ}
    (hSD : StableDomain μ 2 B) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ⨆ h : {h : ℕ // (h : ℝ) ≤ K * (n : ℝ) / B n},
        (criticalTrunkStarLaw μ hSD.critical h.1).real
          {x | ε * B n < |∑ i : Fin h.1, loopDefect μ (x i)|})
      atTop (𝓝 0) := by
  let κ : ℝ := 1 - evenMass μ / 4
  let Cf : ℝ := 2 + |κ|
  have hCf : 0 ≤ Cf := by dsimp [Cf]; positivity
  have heven0 : 0 ≤ evenMass μ := measureReal_nonneg
  have heven1 : evenMass μ ≤ 1 := measureReal_le_one
  have hf (st : SpineStep) : ‖loopDefect μ st‖ ≤ Cf * ((st.1.1 : ℝ) + 1) := by
    have hloop : spineLoopHeight st ≤ st.1.1 := by
      rw [spineLoopHeight_eq_min]
      exact (min_le_right _ _).trans st.2.2
    have hright : spineRight st ≤ st.1.1 := Nat.sub_le _ _
    have hl : (spineLoopHeight st : ℝ) ≤ (st.1.1 : ℝ) := by exact_mod_cast hloop
    have hr : (spineRight st : ℝ) ≤ (st.1.1 : ℝ) := by exact_mod_cast hright
    rw [loopDefect, Real.norm_eq_abs]
    calc
      |(spineLoopHeight st : ℝ) - (spineRight st : ℝ) / 2 - κ| ≤
          |(spineLoopHeight st : ℝ) - (spineRight st : ℝ) / 2| + |κ| :=
        GaussianIdentification.abs_sub_two_le _ _
      _ ≤ |(spineLoopHeight st : ℝ)| + |(spineRight st : ℝ) / 2| + |κ| :=
        add_le_add_left (abs_sub _ _) _
      _ = (spineLoopHeight st : ℝ) + (spineRight st : ℝ) / 2 + |κ| := by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      _ ≤ _ := by
        dsimp [Cf]
        have hk0 : 0 ≤ (st.1.1 : ℝ) := Nat.cast_nonneg _
        have ha : 0 ≤ |κ| := abs_nonneg _
        nlinarith
  apply GaussianIdentification.trunkStar_tendsto_gaussian hSD
    (f := loopDefect μ) (D := degreeLoopDefectSum μ) (C₁ := 1)
    (C₂ := 4 * Cf ^ 2) (Cf := Cf) (hrow := fun _ => rfl)
    (hasSum_degree_sum_loopDefect hSD.critical) zero_le_one ?_
    (by positivity) ?_ hCf hf hK hε
  · intro k
    rw [degreeLoopDefectSum_eq]
    by_cases hk : k = 0
    · subst k
      simp
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
    have hcoef : |3 / 4 - κ| ≤ 1 / 4 := by
      dsimp [κ]
      rw [abs_le]
      constructor <;> linarith
    have hodd : |(if Odd k then (1 / 4 : ℝ) else 0)| ≤ 1 / 4 := by
      split_ifs <;> norm_num
    calc
      |(k : ℝ) * (3 / 4 - κ) + (if Odd k then (1 / 4 : ℝ) else 0)| ≤
          |(k : ℝ) * (3 / 4 - κ)| + |if Odd k then (1 / 4 : ℝ) else 0| :=
        abs_add_le _ _
      _ ≤ (k : ℝ) * (1 / 4) + 1 / 4 := by
        apply add_le_add _ hodd
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg _)
      _ ≤ 1 * (k : ℝ) := by linarith
  · intro k
    by_cases hk : k = 0
    · subst k
      simp
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
    calc
      (∑ j : Fin k, (loopDefect μ ⟨(k, j.1 + 1), by omega⟩) ^ 2) =
          ∑ j : Fin k, |loopDefect μ ⟨(k, j.1 + 1), by omega⟩| ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [sq_abs]
      _ ≤ ∑ _j : Fin k, (2 * Cf * (k : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hb := hf ⟨(k, j.1 + 1), by omega⟩
        rw [Real.norm_eq_abs] at hb
        have hb' : |loopDefect μ ⟨(k, j.1 + 1), by omega⟩| ≤ 2 * Cf * (k : ℝ) := by
          calc
            _ ≤ Cf * ((k : ℝ) + 1) := hb
            _ ≤ _ := by nlinarith [show 0 ≤ Cf from hCf]
        exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
      _ = 4 * Cf ^ 2 * (k : ℝ) ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Uniform bound on the density of the uniform-vertex trunk atom with respect to the
independent trunk-star atom. The displayed quotient contains only the detached-forest weight,
the exact-size normalizer and `n`; the independent trunk-star atom is not a factor. -/
theorem trunkDensity_le {μ : PMF ℕ} {B : ℕ → ℝ} (h : StableDomain μ 2 B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Admissible μ n → ∀ s : List SpineStep,
      2 * s.length ≤ n →
        (forestWeight μ (trunkLeaves s) (n - s.length) /
          ((n : ℝ≥0∞) * bienaymeLaw μ.toMeasure (sizeEvent n))).toReal ≤
            C * (trunkLeaves s : ℝ) / n := by
  obtain ⟨C, hC⟩ := Scalar.forestWeight_toReal_le h
  obtain ⟨c, D, hc, hD, htree⟩ := Scalar.tree_size_asymp h
  let A := max C 1
  have hA : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨R, hR, hPotter⟩ := (Scalar.regularlyVaryingSeq h).exists_potter_global
    h.monotone h.pos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : 0 < (1 : ℝ) / 2)
  refine ⟨4 * A * R / c, by positivity, ?_⟩
  intro n hn s hs
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (n_ne_zero_of_admissible hn)
  have hsize : 2 * s.length ≤ n := hs
  have hq : 1 ≤ n - s.length := by omega
  have hq2 : n ≤ 2 * (n - s.length) := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hqR : (0 : ℝ) < (n - s.length : ℕ) := by exact_mod_cast hq
  have hBn : 0 < B n := h.pos n hn1
  have hBq : 0 < B (n - s.length) := h.pos (n - s.length) hq
  have hden := (htree n hn1 hn).1
  have hdenpos : 0 < (n : ℝ) * (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
    have hreal : 0 < (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hn (measure_ne_top _ _)
    positivity
  have hminor : c / B n ≤ (n : ℝ) * (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
    calc
      c / B n = (n : ℝ) * (c / ((n : ℝ) * B n)) := by field_simp
      _ ≤ _ := by exact mul_le_mul_of_nonneg_left hden hnR.le
  have hmono : B (n - s.length) ≤ B n := h.monotone (Nat.sub_le _ _)
  have hratio : (forestWeight μ (trunkLeaves s) (n - s.length) /
      ((n : ℝ≥0∞) * bienaymeLaw μ.toMeasure (sizeEvent n))).toReal =
      (forestWeight μ (trunkLeaves s) (n - s.length)).toReal /
        ((n : ℝ) * (bienaymeLaw μ.toMeasure).real (sizeEvent n)) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rfl
  rw [hratio]
  calc
    _ ≤ (C * (trunkLeaves s : ℝ) / ((n - s.length : ℕ) * B (n - s.length))) /
        ((n : ℝ) * (c / ((n : ℝ) * B n))) := by
      have hnumer := hC.2 (trunkLeaves s) (n - s.length) hq
      have hlower : (n : ℝ) * (c / ((n : ℝ) * B n)) ≤
          (n : ℝ) * (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
        calc
          _ = c / B n := by field_simp [hBn.ne']
          _ ≤ _ := hminor
      have hlowerpos : 0 < (n : ℝ) * (c / ((n : ℝ) * B n)) := by positivity
      have hlower0 : 0 ≤ (n : ℝ) * (c / ((n : ℝ) * B n)) := hlowerpos.le
      have hnumer0 : 0 ≤
          C * (trunkLeaves s : ℝ) / ((n - s.length : ℕ) * B (n - s.length)) :=
        div_nonneg (mul_nonneg hC.1 (Nat.cast_nonneg _)) (mul_nonneg hqR.le hBq.le)
      exact (div_le_div_iff₀ hdenpos hlowerpos).mpr
        (mul_le_mul hnumer hlower hlower0 hnumer0)
    _ = (C / c) * (trunkLeaves s : ℝ) * B n /
        ((n - s.length : ℕ) * B (n - s.length)) := by field_simp
    _ ≤ (A / c) * (trunkLeaves s : ℝ) * B n /
        ((n - s.length : ℕ) * B (n - s.length)) := by gcongr; exact le_max_left _ _
    _ ≤ (A / c) * (trunkLeaves s : ℝ) * (R * ((n : ℝ) /
          (n - s.length : ℕ)) ^ (1 : ℝ) * B (n - s.length)) /
        ((n - s.length : ℕ) * B (n - s.length)) := by
      gcongr
      simpa only [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using
        (hPotter (n - s.length) n hq (by omega)).1
    _ = A * R / c * (trunkLeaves s : ℝ) * (n : ℝ) / (n - s.length : ℕ) ^ 2 := by
      simp only [Real.rpow_one]
      field_simp [hqR.ne', hBq.ne']
    _ ≤ (4 * A * R / c) * (trunkLeaves s : ℝ) / n := by
      have hmain : (n : ℝ) / (n - s.length : ℕ) ^ 2 ≤
          (4 : ℝ) / n := by
        apply (div_le_div_iff₀ (pow_pos hqR 2) hnR).mpr
        have hq2R : (n : ℝ) ≤ 2 * (n - s.length : ℕ) := by exact_mod_cast hq2
        nlinarith [sq_nonneg (2 * (n - s.length : ℕ) - n)]
      have hscaled := mul_le_mul_of_nonneg_left hmain
        (show 0 ≤ A * R / c * (trunkLeaves s : ℝ) by positivity)
      convert hscaled using 1 <;> ring

private theorem exactUniformVertexProbability_eq_vertexProbV (μ : PMF ℕ) (n : ℕ)
    (A : (τ : PlaneTree) → Fin τ.size → Prop) :
    exactUniformVertexProbability μ n A = GaussianIdentification.vertexProbV μ n
      (fun τ v => A τ (τ.dfsEquiv.symm v)) := by
  unfold exactUniformVertexProbability GaussianIdentification.vertexProbV
  apply tsum_congr
  intro τ
  congr 2
  rw [← τ.1.dfsEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]

private theorem residual_eq_trunkBad (τ : PlaneTree) (i : Fin τ.size) (μ : PMF ℕ) (a : ℝ) :
    a < |(loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 -
        (1 - evenMass μ / 4) * (τ.height i : ℝ)| ↔
      GaussianIdentification.trunkBad (loopDefect μ) a
        (trunkSteps τ (τ.dfsEquiv i).1) := by
  let s := trunkSteps τ (τ.dfsEquiv i).1
  change _ ↔ GaussianIdentification.trunkBad (loopDefect μ) a s
  have hfin : (∑ j : Fin s.length,
      loopDefect μ (List.equivSigmaTuple s |>.2 j)) =
      (((s.map (loopDefect μ)).sum : ℝ)) := by
    simp [List.equivSigmaTuple]
  unfold GaussianIdentification.trunkBad
  have hres : (loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 -
      (1 - evenMass μ / 4) * (τ.height i : ℝ) =
      (((s.map (loopDefect μ)).sum : ℝ)) := by
    rw [loopHeight_eq_sum_trunkSteps, lukasiewicz_eq_sum_trunkSteps,
      height_eq_length_trunkSteps]
    change ((s.map spineLoopHeight).sum : ℝ) - ((s.map spineRight).sum : ℝ) / 2 -
      (1 - evenMass μ / 4) * (s.length : ℝ) = ((s.map (loopDefect μ)).sum : ℝ)
    induction s with
    | nil => simp
    | cons st s ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [loopDefect]
        push_cast at ih ⊢
        linarith
  rw [hres, hfin]

/-- Gaussian marginal identification, averaged over DFS indices at admissible sizes.
The coefficient is `1-evenMass μ/4` in both variance regimes.
Source: [KortchemskiRichier2020], `lem:tightfd` (ii). -/
theorem tendsto_exactLoopHeight_identification {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => exactUniformVertexProbability μ (q k) (fun τ i =>
      ε * B (q k) < |(loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 -
        (1 - evenMass μ / 4) * (τ.height i : ℝ)|)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hdensity⟩ := trunkDensity_le h
  rw [show (fun k => exactUniformVertexProbability μ (q k) (fun τ i =>
      ε * B (q k) < |(loopHeight τ i : ℝ) - (τ.lukasiewicz i : ℝ) / 2 -
        (1 - evenMass μ / 4) * (τ.height i : ℝ)|)) = (fun k =>
      GaussianIdentification.vertexProbV μ (q k) (fun τ v =>
        GaussianIdentification.trunkBad (loopDefect μ) (ε * B (q k))
          (trunkSteps τ v.1))) by
    funext k
    rw [exactUniformVertexProbability_eq_vertexProbV]
    apply tsum_congr
    intro τ
    congr 2
    apply Finset.sum_congr rfl
    intro v hv
    simpa only [Equiv.apply_symm_apply] using
      if_congr (residual_eq_trunkBad τ.1 (τ.1.dfsEquiv.symm v) μ (ε * B (q k))) rfl rfl]
  apply GaussianIdentification.vertexProbV_trunkBad_tendsto h hqtop hq
    (fun s => (s.map spineRight).sum) (fun s => (s.map spineLeft).sum)
    ?_ trunkLeaves_sub_one_eq_right_add_left ?_ ?_ ?_ hC ?_ hε
  · intro τ v
    simpa only [Equiv.apply_symm_apply] using lukasiewicz_eq_sum_trunkSteps τ (τ.dfsEquiv.symm v)
  · intro n S
    calc
      _ = exactUniformVertexProbability μ n (fun τ i => (leftBranching τ i : ℤ) ∈ S) := by
        rw [exactUniformVertexProbability_eq_vertexProbV μ n
          (fun τ i => (leftBranching τ i : ℤ) ∈ S)]
        apply tsum_congr
        intro τ
        congr 2
        apply Finset.sum_congr rfl
        intro v hv
        simp only [leftBranching, Equiv.apply_symm_apply]
      _ = _ := exactUniformVertex_leftBranching_eq μ n S
      _ = _ := exactUniformVertexProbability_eq_vertexProbV μ n
        (fun τ i => τ.lukasiewicz i ∈ S)
  · intro k
    rw [← exactUniformVertexProbability_eq_vertexProbV μ (q k) (fun _ _ => True)]
    exact exactUniformVertexProbability_true μ (hq k)
  · intro K δ hK hδ
    simpa only [GaussianIdentification.trunkBad_ofFn]
      using trunkStar_defectSum_tendsto h hK hδ
  · intro n hn s hs
    simpa only [GaussianIdentification.trunkDensityReal] using hdensity n hn s hs

end BGW.Looptrees
