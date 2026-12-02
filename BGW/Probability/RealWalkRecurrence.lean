/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RealWalk
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Recurrence of centered real walks

Centered iid real walks with finite nonzero second moment attain arbitrarily large positive and
negative positions almost surely. The proof combines tail zero–one laws with the central limit
theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace BGW.Probability.RealWalk

private def upperBounded (ω : ℕ → ℝ) : Prop := ∃ c : ℝ, ∀ n, partialSum ω n ≤ c

@[instance_reducible] private def coordSigma (k : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  MeasurableSpace.comap (fun ω => ω k) inferInstance

private theorem partialSum_shift_upperBounded_iff (ω : ℕ → ℝ) (k : ℕ) :
    upperBounded ω ↔ ∃ c : ℝ, ∀ n, partialSum (shift k ω) n ≤ c := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c - partialSum ω k, fun n => ?_⟩
    have h := hc (k + n)
    rw [partialSum_add, blockSum_eq_partialSum_shift] at h
    linarith
  · rintro ⟨c, hc⟩
    let D := ∑ i ∈ Finset.range (k + 1), |partialSum ω i|
    refine ⟨D + |c|, fun n => ?_⟩
    have habs (i : ℕ) (hi : i < k + 1) : |partialSum ω i| ≤ D := by
      exact Finset.single_le_sum (fun j _ => abs_nonneg (partialSum ω j))
        (Finset.mem_range.mpr hi)
    by_cases hn : n < k
    · calc
        partialSum ω n ≤ |partialSum ω n| := le_abs_self _
        _ ≤ D := habs n (by omega)
        _ ≤ D + |c| := le_add_of_nonneg_right (abs_nonneg c)
    · have hkn : k ≤ n := Nat.le_of_not_gt hn
      have htail := hc (n - k)
      have hsum := partialSum_add ω k (n - k)
      rw [Nat.add_sub_of_le hkn, blockSum_eq_partialSum_shift] at hsum
      rw [hsum]
      calc
        partialSum ω k + partialSum (shift k ω) (n - k) ≤ |partialSum ω k| + c := by
          gcongr
          exact le_abs_self _
        _ ≤ D + |c| := add_le_add (habs k (by omega)) (le_abs_self c)

private theorem upperBounded_eq_iUnion (ω : ℕ → ℝ) :
    upperBounded ω ↔ ∃ N : ℕ, ∀ n, partialSum ω n ≤ N := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨N, hN⟩ := exists_nat_ge c
    exact ⟨N, fun n => (hc n).trans hN⟩
  · rintro ⟨N, hN⟩
    exact ⟨(N : ℝ), hN⟩

private theorem measurable_partialSum_shift_tail (k n : ℕ) :
    Measurable[⨆ i ≥ k, coordSigma i] (fun ω => partialSum (shift k ω) n) := by
  have hcoord (i : ℕ) (hi : k ≤ i) :
      Measurable[⨆ j ≥ k, coordSigma j] (fun ω : ℕ → ℝ => ω i) := by
    exact Measurable.of_comap_le (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
  unfold partialSum shift
  exact Finset.measurable_sum _ (fun i _ => hcoord (k + i) (Nat.le_add_right k i))

private theorem upperBounded_mem_tail :
    MeasurableSet[limsup coordSigma atTop]
      {ω | upperBounded ω} := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat,
    MeasurableSpace.measurableSet_iInf]
  intro k
  have heq : {ω | upperBounded ω} = ⋃ N : ℕ, ⋂ n : ℕ,
      {ω | partialSum (shift k ω) n ≤ (N : ℝ)} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [partialSum_shift_upperBounded_iff]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨N, hN⟩ := exists_nat_ge c
      exact ⟨N, fun n => (hc n).trans hN⟩
    · rintro ⟨N, hN⟩
      exact ⟨(N : ℝ), hN⟩
  rw [heq]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    (measurable_partialSum_shift_tail k n) measurableSet_Iic

private theorem zero_or_one_upperBounded (ν : ProbabilityMeasure ℝ) :
    (iidLaw ν : Measure (ℕ → ℝ)) {ω | upperBounded ω} = 0 ∨
      (iidLaw ν : Measure (ℕ → ℝ)) {ω | upperBounded ω} = 1 := by
  apply measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun n => (measurable_pi_apply n).comap_le) (iIndepFun_coord ν).iIndep
  exact upperBounded_mem_tail

private theorem measure_upperBounded_ne_one (ν : ProbabilityMeasure ℝ)
    (hmem : MemLp id 2 (ν : Measure ℝ))
    (hmean : (∫ x, x ∂(ν : Measure ℝ)) = 0)
    (hnondeg : variance id (ν : Measure ℝ) ≠ 0)
    (hP : (iidLaw ν : Measure (ℕ → ℝ)) {ω | upperBounded ω} = 1) : False := by
  let P : Measure (ℕ → ℝ) := iidLaw ν
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hd (i : ℕ) : IdentDistrib (fun ω : ℕ → ℝ => ω i) id P (ν : Measure ℝ) :=
    ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
      simpa [P] using map_coord ν i⟩
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P := (hd i).trans (hd 0).symm
  have hmemP : MemLp (X 0) 2 P := (hd 0).memLp_iff.mpr hmem
  have hmeanP : P[X 0] = 0 := by
    change (∫ ω, ω 0 ∂P) = 0
    rw [(hd 0).integral_eq]
    exact hmean
  have hvarP : Var[X 0; P] = variance id (ν : Measure ℝ) := (hd 0).variance_eq
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω => (√n)⁻¹ * partialSum ω n) atTop id (fun _ => P)
      (gaussianReal 0 Var[X 0; P].toNNReal) := by
    simpa [hmeanP, partialSum] using
      (tendstoInDistribution_inv_sqrt_mul_sum_sub (X := X) (Y := id)
        HasLaw.id hmemP (iIndepFun_coord ν) hident)
  have hv : Var[X 0; P].toNNReal ≠ 0 := by
    rw [hvarP]
    exact (Real.toNNReal_pos.mpr
      (lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hnondeg))).ne' 
  let G : Set ℝ := Set.Ioi (1 : ℝ)
  let g : ℝ≥0∞ := gaussianReal 0 Var[X 0; P].toNNReal G
  have hgpos : 0 < g := by
    apply pos_iff_ne_zero.mpr
    intro hg
    have habs := gaussianReal_absolutelyContinuous' (μ := (0 : ℝ)) hv
    have hvol : volume G = 0 := habs hg
    simp [G] at hvol
  have hlimA : Tendsto (fun (n : ℕ) => (P.map (fun ω => (√n)⁻¹ * partialSum ω n)) G)
      atTop (𝓝 g) := by
    have : NullSingletonClass (gaussianReal 0 Var[X 0; P].toNNReal) :=
      nullSingletonClass_gaussianReal hv
    have hnull : gaussianReal 0 Var[X 0; P].toNNReal (frontier G) = 0 := by
      change gaussianReal 0 Var[X 0; P].toNNReal (frontier (Set.Ioi 1)) = 0
      rw [frontier_Ioi, measure_singleton]
    simpa [G, g] using ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (E := G) hclt.tendsto (by simpa using hnull)
  let B : ℕ → Set (ℕ → ℝ) := fun N => {ω | ∀ n, partialSum ω n ≤ (N : ℝ)}
  have hBm (N : ℕ) : MeasurableSet (B N) := by
    change MeasurableSet {ω : ℕ → ℝ | ∀ n, partialSum ω n ≤ (N : ℝ)}
    have heq : {ω : ℕ → ℝ | ∀ n : ℕ, partialSum ω n ≤ (N : ℝ)} =
        ⋂ n : ℕ, {ω : ℕ → ℝ | partialSum ω n ≤ (N : ℝ)} := by
      ext ω
      simp
    rw [heq]
    exact MeasurableSet.iInter fun n => (measurable_partialSum n) measurableSet_Iic
  have hUnion : (⋃ N, B N) = {ω | upperBounded ω} := by
    ext ω
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact (upperBounded_eq_iUnion ω).symm
  have hmono : Monotone B := by
    intro N M hNM ω hω n
    exact (hω n).trans (Nat.cast_le.mpr hNM)
  have hlimB : Tendsto (fun N => P (B N)) atTop (𝓝 1) := by
    have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
    simp only [Function.comp_def] at hlim
    have hP' : P {ω | upperBounded ω} = 1 := hP
    rw [hUnion, hP'] at hlim
    exact hlim
  have hZn (n : ℕ) : Measurable (fun ω => (√n)⁻¹ * partialSum ω n) :=
    measurable_const.mul (measurable_partialSum n)
  have hbound (N : ℕ) : ∀ᶠ n : ℕ in atTop,
      (P.map (fun ω => (√n)⁻¹ * partialSum ω n)) G ≤ 1 - P (B N) := by
    have hsqrt : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hNlim : Tendsto (fun n : ℕ => (N : ℝ) * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hsqrt
    filter_upwards [(tendsto_order.1 hNlim).2 1 zero_lt_one] with n hn
    rw [Measure.map_apply (hZn n) measurableSet_Ioi]
    apply ENNReal.le_sub_of_add_le_right (measure_ne_top _ _)
    have hdisj : Disjoint ((fun ω => (√n)⁻¹ * partialSum ω n) ⁻¹' G) (B N) := by
      rw [Set.disjoint_left]
      intro ω hpos hle
      have hpath := hle n
      have hstep : partialSum ω n / √(n : ℝ) ≤ (N : ℝ) / √(n : ℝ) :=
        div_le_div_of_nonneg_right hpath (Real.sqrt_nonneg _)
      have hstep' : partialSum ω n / √(n : ℝ) < 1 := by
        calc
          _ ≤ (N : ℝ) / √(n : ℝ) := hstep
          _ < 1 := by simpa [div_eq_mul_inv] using hn
      have hpos' : 1 < partialSum ω n / √(n : ℝ) := by
        simpa [G, div_eq_mul_inv, mul_comm] using hpos
      exact (not_lt_of_ge hstep'.le) hpos'
    rw [← measure_univ (μ := P), ← measure_union hdisj (hBm N)]
    exact measure_mono (Set.subset_univ _)
  have hg (N : ℕ) : g ≤ 1 - P (B N) := le_of_tendsto hlimA (hbound N)
  have hgAdd (N : ℕ) : g + P (B N) ≤ 1 := by
    have hle : P (B N) ≤ 1 := (measure_mono (Set.subset_univ (B N))).trans_eq measure_univ
    simpa [add_comm] using
      (ENNReal.le_sub_iff_add_le_left (measure_ne_top _ _) hle).mp (hg N)
  have hzero : g = 0 := by
    have hlim : Tendsto (fun N : ℕ => g + P (B N)) atTop (𝓝 (g + 1)) :=
      tendsto_const_nhds.add hlimB
    have hg1 : g + 1 ≤ 1 := le_of_tendsto' hlim hgAdd
    apply nonpos_iff_eq_zero.mp
    apply (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
    simpa using hg1
  exact hgpos.ne' hzero

private theorem ae_unbounded_above (ν : ProbabilityMeasure ℝ)
    (hmem : MemLp id 2 (ν : Measure ℝ))
    (hmean : (∫ x, x ∂(ν : Measure ℝ)) = 0)
    (hnondeg : variance id (ν : Measure ℝ) ≠ 0) :
    ∀ᵐ ω ∂(iidLaw ν : Measure (ℕ → ℝ)),
      ∀ c : ℝ, ∃ n : ℕ, c < partialSum ω n := by
  rcases zero_or_one_upperBounded ν with hzero | hone
  · filter_upwards [compl_mem_ae_iff.mpr hzero] with ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    intro c
    by_contra! h
    exact hω ⟨c, h⟩
  · exact (measure_upperBounded_ne_one ν hmem hmean hnondeg hone).elim

private noncomputable def negLaw (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ν.map (fun x => -x)

private noncomputable def negSequence (ω : ℕ → ℝ) : ℕ → ℝ := fun i => -ω i

private theorem map_negSequence (ν : ProbabilityMeasure ℝ) :
    (iidLaw ν : Measure (ℕ → ℝ)).map negSequence =
      (iidLaw (negLaw ν) : Measure (ℕ → ℝ)) := by
  rw [coe_iidLaw, coe_iidLaw]
  exact Measure.infinitePi_map_pi (fun _ : ℕ => (ν : Measure ℝ))
    (fun _ : ℕ => (measurable_neg : Measurable fun x : ℝ => -x))

private theorem ae_unbounded_below (ν : ProbabilityMeasure ℝ)
    (hmem : MemLp id 2 (ν : Measure ℝ))
    (hmean : (∫ x, x ∂(ν : Measure ℝ)) = 0)
    (hnondeg : variance id (ν : Measure ℝ) ≠ 0) :
    ∀ᵐ ω ∂(iidLaw ν : Measure (ℕ → ℝ)),
      ∀ c : ℝ, ∃ n : ℕ, partialSum ω n < c := by
  have hmemNeg : MemLp id 2 (negLaw ν : Measure ℝ) := by
    change MemLp id 2 ((ν : Measure ℝ).map (fun x => -x))
    rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
    have hneg : (fun x : ℝ => -x) = -id := by funext x; rfl
    rw [hneg]
    exact hmem.neg
  have hmeanNeg : (∫ x, x ∂(negLaw ν : Measure ℝ)) = 0 := by
    change (∫ x, x ∂(ν : Measure ℝ).map (fun x => -x)) = 0
    rw [integral_map (by fun_prop) (by fun_prop)]
    rw [integral_neg, hmean, neg_zero]
  have hnondegNeg : variance id (negLaw ν : Measure ℝ) ≠ 0 := by
    change variance id ((ν : Measure ℝ).map (fun x => -x)) ≠ 0
    rw [variance_map (by fun_prop) (by fun_prop)]
    have hneg : (fun x : ℝ => -x) = -id := by funext x; rfl
    rw [hneg]
    have hcomp : id ∘ (-id : ℝ → ℝ) = -id := by funext x; rfl
    rw [hcomp, variance_neg]
    exact hnondeg
  have h := ae_unbounded_above (negLaw ν) hmemNeg hmeanNeg hnondegNeg
  rw [← map_negSequence ν] at h
  have h' := h.mono (fun ω hω => fun N : ℕ => hω (N : ℝ))
  have heq : {ω : ℕ → ℝ | ∀ N : ℕ, ∃ n : ℕ, (N : ℝ) < partialSum ω n} =
      ⋂ N : ℕ, ⋃ n : ℕ, {ω : ℕ → ℝ | (N : ℝ) < partialSum ω n} := by
    ext ω
    simp
  have hset : MeasurableSet {ω : ℕ → ℝ | ∀ N : ℕ,
      ∃ n : ℕ, (N : ℝ) < partialSum ω n} := by
    rw [heq]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_partialSum n)
  have hm : Measurable negSequence := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply i).neg
  have hpre := (ae_map_iff hm.aemeasurable hset).mp h'
  filter_upwards [hpre] with ω hω
  intro c
  obtain ⟨N, hN⟩ := exists_nat_gt (-c)
  obtain ⟨n, hn⟩ := hω N
  refine ⟨n, ?_⟩
  have hsum : partialSum (negSequence ω) n = -partialSum ω n := by
    simp [partialSum, negSequence, Finset.sum_neg_distrib]
  rw [hsum] at hn
  have hNR : -(N : ℝ) < c := by linarith
  linarith

/-- Almost every centered, nondegenerate, square-integrable iid real walk is unbounded both below
and above: for every real level there are times strictly below and strictly above it. -/
public theorem ae_partialSum_unbounded (ν : ProbabilityMeasure ℝ)
    (hmem : MemLp id 2 (ν : Measure ℝ))
    (hmean : (∫ x, x ∂(ν : Measure ℝ)) = 0)
    (hnondeg : variance id (ν : Measure ℝ) ≠ 0) :
    ∀ᵐ ω ∂(iidLaw ν : Measure (ℕ → ℝ)),
      (∀ c : ℝ, ∃ n : ℕ, partialSum ω n < c) ∧
        (∀ c : ℝ, ∃ n : ℕ, c < partialSum ω n) := by
  filter_upwards [ae_unbounded_below ν hmem hmean hnondeg,
    ae_unbounded_above ν hmem hmean hnondeg] with ω hbelow habove
  exact ⟨hbelow, habove⟩

end BGW.Probability.RealWalk
