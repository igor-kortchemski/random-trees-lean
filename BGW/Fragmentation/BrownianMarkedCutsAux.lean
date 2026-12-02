/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Tactic.Linter.Header
import Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
import Mathlib.Tactic.Linter.Style

public import BGW.Fragmentation.BrownianMarkedCutsAuxSlab
import BGW.Fragmentation.BrownianMarkedCutsAuxCounts
public import BGW.ContinuumTrees.VervaatBridge
public import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Proof-local superposition for marked rains

This module adapts the countable superposition argument from an infinite product to an
independent family on one measurable source space. It is used only by `BrownianMarkedCuts`.
-/

open Set Filter Topology Metric MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal NNReal BigOperators unitInterval

@[expose] public section

namespace BGW.Fragmentation.MarkedPoissonCuts

open BGW.Fragmentation BGW.Probability BGW.MetricMeasure
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
variable {P : Measure Ω} {ζ : Ω → ℕ → Measure M} {η : ℕ → Measure M}

private lemma measurable_eval (hζ : ∀ i, IsPoissonRandomMeasure P (fun ω => ζ ω i) (η i))
    {A : Set M} (hA : MeasurableSet A) (i : ℕ) :
    Measurable (fun ω => prmCount (ζ ω i) A) :=
  Measurable.nat_floor (((Measure.measurable_coe hA).comp (hζ i).measurable).ennreal_toNNReal)

private lemma measurable_sum (hζ : ∀ i, IsPoissonRandomMeasure P (fun ω => ζ ω i) (η i)) :
    Measurable (fun ω => Measure.sum fun i => ζ ω i) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Measure.sum_apply _ hA]
  exact Measurable.tsum fun i => (Measure.measurable_coe hA).comp (hζ i).measurable

private lemma local_finite {A : Set M} (hfin : (Measure.sum η) A < ⊤)
    (hA : MeasurableSet A) (i : ℕ) :
    η i A < ⊤ := by
  rw [Measure.sum_apply _ hA] at hfin
  exact (ENNReal.ne_top_of_tsum_ne_top hfin.ne i).lt_top

private lemma map_count_sum_range
    (hζ : ∀ i, IsPoissonRandomMeasure P (fun ω => ζ ω i) (η i))
    (hindep : iIndepFun (fun i ω => ζ ω i) P) {A : Set M} (hA : MeasurableSet A)
    (hfin : (Measure.sum η) A < ⊤) (n : ℕ) :
    P.map (fun ω => ∑ i ∈ Finset.range n, prmCount (ζ ω i) A) =
      poissonMeasure (∑ i ∈ Finset.range n, (η i A).toNNReal) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hfi (i : ℕ) := local_finite (η := η) hfin hA i
  induction n with
  | zero =>
      have hp0 : poissonMeasure 0 = Measure.dirac 0 := by
        apply Measure.ext_iff_singleton.mpr
        intro m
        cases m <;> simp [poissonMeasure_singleton]
      simp [hp0]
  | succ n ih =>
      have hm (i : ℕ) := measurable_eval hζ hA i
      have hind : iIndepFun (fun i ω => prmCount (ζ ω i) A) P := by
        have h := hindep.comp (fun _ μ => prmCount μ A)
          (fun _ => (Measure.measurable_coe hA).ennreal_toNNReal.nat_floor)
        simpa only [Function.comp_def] using h
      have hfun : (∑ i ∈ Finset.range n, fun ω => prmCount (ζ ω i) A) =
          (fun ω => ∑ i ∈ Finset.range n, prmCount (ζ ω i) A) := by
        funext ω
        simp
      have hsum : HasLaw (∑ i ∈ Finset.range n, fun ω => prmCount (ζ ω i) A)
          (poissonMeasure (∑ i ∈ Finset.range n, (η i A).toNNReal)) P := by
        rw [hfun]
        exact ⟨Finset.measurable_sum _ (fun i _ => hm i) |>.aemeasurable, ih⟩
      have hnew := (hind.indepFun_sum_range_succ hm n).hasLaw_add_poissonMeasure hsum
        ⟨hm n |>.aemeasurable, (hζ n).poisson A hA (hfi n)⟩
      rw [hfun] at hnew
      have hadd : ((fun ω => ∑ i ∈ Finset.range n, prmCount (ζ ω i) A) +
          fun ω => prmCount (ζ ω n) A) =
          (fun ω => (∑ i ∈ Finset.range n, prmCount (ζ ω i) A) +
            prmCount (ζ ω n) A) := rfl
      rw [hadd] at hnew
      simpa only [Finset.sum_range_succ] using hnew.map_eq

private lemma ae_sum_mass_lt_top
    (hζ : ∀ i, IsPoissonRandomMeasure P (fun ω => ζ ω i) (η i))
    {A : Set M} (hA : MeasurableSet A) (hfin : (Measure.sum η) A < ⊤) :
    ∀ᵐ ω ∂P, (Measure.sum fun i => ζ ω i) A < ⊤ := by
  have hfi (i : ℕ) := local_finite (η := η) hfin hA i
  have hm (i : ℕ) : Measurable (fun ω => ζ ω i A) :=
    (Measure.measurable_coe hA).comp (hζ i).measurable
  have hint : ∫⁻ ω, (Measure.sum fun i => ζ ω i) A ∂P =
      ((Measure.sum η A).toNNReal : ℝ≥0∞) := by
    simp_rw [Measure.sum_apply _ hA]
    rw [lintegral_tsum fun i => (hm i).aemeasurable]
    simp_rw [lintegral_prm_mass (hζ _) hA (hfi _)]
    have hs : Summable (fun i => (η i A).toNNReal) :=
      ENNReal.summable_toNNReal_of_tsum_ne_top (by
        rw [← Measure.sum_apply _ hA]
        exact hfin.ne)
    calc
      (∑' i, ((η i A).toNNReal : ℝ≥0∞)) = ↑(∑' i, (η i A).toNNReal) :=
        (ENNReal.coe_tsum hs).symm
      _ = _ := by rw [ENNReal.tsum_toNNReal_eq (fun i => (hfi i).ne)]
  apply ae_lt_top ((Measure.measurable_coe hA).comp (measurable_sum hζ))
  change (∫⁻ ω, (Measure.sum fun i => ζ ω i) A ∂P) ≠ ⊤
  rw [hint]
  simp

private lemma counting_sum
    (hζ : ∀ i, IsPoissonRandomMeasure P (fun ω => ζ ω i) (η i))
    {A : Set M} (hA : MeasurableSet A) (hfin : (Measure.sum η) A < ⊤) :
    ∀ᵐ ω ∂P, ∃ points : List M,
      (Measure.sum fun i => ζ ω i).restrict A = (points.map Measure.dirac).sum := by
  have hfi (i : ℕ) := local_finite (η := η) hfin hA i
  have hrep : ∀ᵐ ω ∂P, ∀ i, ∃ points : List M,
      (ζ ω i).restrict A = (points.map Measure.dirac).sum := by
    rw [ae_all_iff]
    exact fun i => (hζ i).counting A hA (hfi i)
  filter_upwards [hrep, ae_sum_mass_lt_top hζ hA hfin] with ω hω hωfin
  choose L hL using hω
  have hmass (i : ℕ) : ((L i).map Measure.dirac).sum A = listCount A (L i) :=
    list_dirac_mass _ hA
  have heval (i : ℕ) : ((L i).map Measure.dirac).sum A = ζ ω i A := by
    rw [← hL, Measure.restrict_apply hA, Set.inter_self]
  have hsum : (Measure.sum fun i => ((L i).map Measure.dirac).sum) A < ⊤ := by
    rw [Measure.sum_apply _ hA]
    simp_rw [heval]
    rw [← Measure.sum_apply _ hA]
    exact hωfin
  rw [Measure.sum_apply _ hA] at hsum
  have hfinite : {i | listCount A (L i) ≠ 0}.Finite := by
    have hf := ENNReal.finite_const_le_of_tsum_ne_top hsum.ne (ε := 1) one_ne_zero
    apply hf.subset
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi ⊢
    rw [hmass]
    exact_mod_cast Nat.pos_of_ne_zero hi
  obtain ⟨points, hpoints⟩ := exists_list_dirac_sum_finset hfinite.toFinset L
  refine ⟨points, ?_⟩
  rw [Measure.restrict_sum _ hA]
  simp_rw [hL]
  rw [hpoints]
  apply Measure.ext
  intro B hB
  rw [Measure.sum_apply _ hB, Measure.coe_finsetSum, Finset.sum_apply,
    tsum_eq_sum (s := hfinite.toFinset)]
  intro i hi
  have hz : listCount A (L i) = 0 := by
    by_contra hne
    exact hi (hfinite.mem_toFinset.mpr hne)
  have hzA : ((L i).map Measure.dirac).sum A = 0 := by simp [hmass, hz]
  have hrestr : ((L i).map Measure.dirac).sum =
      (((L i).map Measure.dirac).sum).restrict A := by
    rw [← hL, Measure.restrict_restrict hA, Set.inter_self]
  have hzero : ((L i).map Measure.dirac).sum = 0 := by
    rw [hrestr, Measure.restrict_eq_zero]
    exact hzA
  rw [hzero]
  simp only [Measure.coe_zero, Pi.zero_apply]

private lemma ae_threshold_sum
    (hζ : ∀ i, IsPoissonRandomMeasure P (fun ω => ζ ω i) (η i))
    {k : ℕ} (A : Fin k → Set M) (hA : ∀ j, MeasurableSet (A j))
    (hfin : ∀ j, (Measure.sum η) (A j) < ⊤) (J : Finset (Fin k)) (q : Fin k → ℕ) :
    (⋂ j ∈ J, (fun ω => prmCount (Measure.sum fun i => ζ ω i) (A j)) ⁻¹' Iic (q j))
    =ᵐ[P]
    ⋂ n, ⋂ j ∈ J, (fun ω => ∑ i ∈ Finset.range n, prmCount (ζ ω i) (A j)) ⁻¹'
      Iic (q j) := by
  have hfi (i : ℕ) (j : Fin k) := local_finite (η := η) (hfin j) (hA j) i
  have hc : ∀ᵐ ω ∂P, ∀ i j, (prmCount (ζ ω i) (A j) : ℝ≥0∞) = ζ ω i (A j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact fun j => ae_natCount_cast (hζ i) (hA j) (hfi i j)
  have hg : ∀ᵐ ω ∂P, ∀ j, (prmCount (Measure.sum fun i => ζ ω i) (A j) : ℝ≥0∞) =
      (Measure.sum fun i => ζ ω i) (A j) := by
    rw [ae_all_iff]
    exact fun j => ae_count_cast (hA j) (counting_sum hζ (hA j) (hfin j))
  filter_upwards [hc, hg] with ω hcω hgω
  have hpre (n : ℕ) (j : Fin k) :
      ((∑ i ∈ Finset.range n, prmCount (ζ ω i) (A j) : ℕ) : ℝ≥0∞) =
        ∑ i ∈ Finset.range n, (prmCount (ζ ω i) (A j) : ℝ≥0∞) := by rw [Nat.cast_sum]
  have hgEq (j : Fin k) :
      (prmCount (Measure.sum fun i => ζ ω i) (A j) : ℝ≥0∞) =
        ∑' i, (prmCount (ζ ω i) (A j) : ℝ≥0∞) := by
    rw [hgω j, Measure.sum_apply _ (hA j)]
    exact tsum_congr fun i => (hcω i j).symm
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
  apply propext
  constructor
  · intro h n j hj
    have hle : (∑ i ∈ Finset.range n, (prmCount (ζ ω i) (A j) : ℝ≥0∞)) ≤
        ∑' i, (prmCount (ζ ω i) (A j) : ℝ≥0∞) := ENNReal.sum_le_tsum _
    have hleN : ((∑ i ∈ Finset.range n, prmCount (ζ ω i) (A j) : ℕ) : ℝ≥0∞) ≤
        (prmCount (Measure.sum fun i => ζ ω i) (A j) : ℝ≥0∞) := by
      rw [hpre, hgEq]
      exact hle
    have hleQ : (prmCount (Measure.sum fun i => ζ ω i) (A j) : ℝ≥0∞) ≤
        (q j : ℝ≥0∞) := by exact_mod_cast h j hj
    exact_mod_cast hleN.trans hleQ
  · intro h j hj
    have hb : (∑' i, (prmCount (ζ ω i) (A j) : ℝ≥0∞)) ≤ (q j : ℝ≥0∞) := by
      apply le_of_tendsto' (ENNReal.tendsto_nat_tsum
        (fun i => (prmCount (ζ ω i) (A j) : ℝ≥0∞)))
      intro n
      rw [← hpre]
      exact_mod_cast h n j hj
    have hleN : (prmCount (Measure.sum fun i => ζ ω i) (A j) : ℝ≥0∞) ≤
        (q j : ℝ≥0∞) := by rw [hgEq]; exact hb
    exact_mod_cast hleN

private lemma map_count_sum
    (hζ : ∀ i, IsPoissonRandomMeasure P (fun ω => ζ ω i) (η i))
    (hindep : iIndepFun (fun i ω => ζ ω i) P) {A : Set M} (hA : MeasurableSet A)
    (hfin : (Measure.sum η) A < ⊤) :
    P.map (fun ω => prmCount (Measure.sum fun i => ζ ω i) A) =
      poissonMeasure ((Measure.sum η A).toNNReal) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let N : ℕ → Ω → ℕ := fun n ω => ∑ i ∈ Finset.range n, prmCount (ζ ω i) A
  let G : Ω → ℕ := fun ω => prmCount (Measure.sum fun i => ζ ω i) A
  have hm (n : ℕ) : Measurable (N n) :=
    Finset.measurable_sum _ (fun i _ => measurable_eval hζ hA i)
  have hmG : Measurable G := Measurable.nat_floor
    (((Measure.measurable_coe hA).comp (measurable_sum hζ)).ennreal_toNNReal)
  apply Measure.ext_of_Iic
  intro q
  have hae : G ⁻¹' Iic q =ᵐ[P] ⋂ n, N n ⁻¹' Iic q := by
    have h := ae_threshold_sum hζ (fun _ : Fin 1 => A) (fun _ => hA)
      (fun _ => hfin) {0} (fun _ => q)
    simpa [G, N] using h
  have hanti : Antitone (fun n => N n ⁻¹' Iic q) := by
    intro a b hab ω hω
    change N b ω ≤ q at hω
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono hab)).trans hω
  have hmain := tendsto_measure_iInter_atTop
    (μ := P) (fun n => (hm n measurableSet_Iic).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have hfin' := hfin
  rw [Measure.sum_apply _ hA] at hfin'
  have hfi (i : ℕ) : η i A ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hfin'.ne i
  have hs : Summable (fun i => (η i A).toNNReal) :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hfin'.ne
  have hr : Tendsto (fun n => ∑ i ∈ Finset.range n, (η i A).toNNReal) atTop
      (nhds ((Measure.sum η A).toNNReal)) := by
    rw [Measure.sum_apply _ hA, ENNReal.tsum_toNNReal_eq hfi]
    exact hs.hasSum.tendsto_sum_nat
  have hcdf := ((tendsto_poissonMeasure_Iic q ((Measure.sum η A).toNNReal)).comp hr).congr'
    (Filter.Eventually.of_forall fun n => by
      change poissonMeasure (∑ i ∈ Finset.range n, (η i A).toNNReal) (Iic q) = _
      rw [← map_count_sum_range hζ hindep hA hfin n, Measure.map_apply (hm n) measurableSet_Iic])
  rw [Measure.map_apply hmG measurableSet_Iic, measure_congr hae]
  exact tendsto_nhds_unique (by simpa only [Function.comp_def] using hmain) hcdf

private lemma measure_prefix_Iic
    (hζ : ∀ i, IsPoissonRandomMeasure P (fun ω => ζ ω i) (η i))
    (hindep : iIndepFun (fun i ω => ζ ω i) P) {k : ℕ} (A : Fin k → Set M)
    (hA : ∀ j, MeasurableSet (A j)) (hfin : ∀ j, (Measure.sum η) (A j) < ⊤)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (J : Finset (Fin k)) (q : Fin k → ℕ) (n : ℕ) :
    P (⋂ j ∈ J, (fun ω => ∑ i ∈ Finset.range n, prmCount (ζ ω i) (A j)) ⁻¹'
      Iic (q j)) = ∏ j ∈ J, P
        ((fun ω => ∑ i ∈ Finset.range n, prmCount (ζ ω i) (A j)) ⁻¹' Iic (q j)) := by
  have hfi (i : ℕ) (j : Fin k) := local_finite (η := η) (hfin j) (hA j) i
  have hmf (i : ℕ) (j : Fin k) := measurable_eval hζ (hA j) i
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hvec : iIndepFun (fun i ω => fun j => prmCount (ζ ω i) (A j)) P := by
    have h := hindep.comp (fun _ μ j => prmCount μ (A j)) (fun _ => measurable_pi_iff.mpr fun j =>
      (Measure.measurable_coe (hA j)).ennreal_toNNReal.nat_floor)
    simpa only [Function.comp_def] using h
  have hwithin (i : ℕ) : iIndepFun (fun j ω => prmCount (ζ ω i) (A j)) P :=
    (hζ i).indep k A hA (hfi i) hdisj
  have hpair : iIndepFun (fun (p : ℕ × Fin k) ω => prmCount (ζ ω p.1) (A p.2)) P :=
    iIndepFun_uncurry' hmf hvec hwithin
  have h := measure_sum_range_Iic (μ := P)
    (fun i j ω => prmCount (ζ ω i) (A j)) hmf hpair J q n
  have hrange (j : Fin k) :
      (fun ω => ∑ i : Fin n, prmCount (ζ ω i) (A j)) =
      (fun ω => ∑ i ∈ Finset.range n, prmCount (ζ ω i) (A j)) := by
    funext ω
    exact Fin.sum_univ_eq_sum_range (fun i => prmCount (ζ ω i) (A j)) n
  simpa only [hrange] using h

/-- Independent Poisson random measures on one source superpose to a Poisson random measure. -/
theorem independent_sum_prm
    (hζ : ∀ i, IsPoissonRandomMeasure P (fun ω => ζ ω i) (η i))
    (hindep : iIndepFun (fun i ω => ζ ω i) P) :
    IsPoissonRandomMeasure P (fun ω => Measure.sum fun i => ζ ω i) (Measure.sum η) := by
  refine ⟨measurable_sum hζ, ?_, ?_, ?_⟩
  · intro A hA hfin
    exact counting_sum hζ hA hfin
  · intro A hA hfin
    exact map_count_sum hζ hindep hA hfin
  · intro k A hA hfin hdisj
    let F : Fin k → Ω → ℕ := fun j ω => prmCount (Measure.sum fun i => ζ ω i) (A j)
    let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
    change iIndepFun F P
    refine indep_of_nat_thresholds F (fun j => Measurable.nat_floor
      (((Measure.measurable_coe (hA j)).comp (measurable_sum hζ)).ennreal_toNNReal)) ?_
    intro J q
    let N (n : ℕ) (j : Fin k) (ω : Ω) := ∑ i ∈ Finset.range n, prmCount (ζ ω i) (A j)
    refine measure_threshold_limit (μ := P) J (fun j => F j ⁻¹' Iic (q j))
      (fun n j => N n j ⁻¹' Iic (q j)) ?_ ?_ ?_ ?_ ?_
    · exact fun n j => (Finset.measurable_sum (Finset.range n) fun i _ =>
        measurable_eval hζ (hA j) i) measurableSet_Iic
    · intro j a b hab ω hω
      change N b j ω ≤ q j at hω
      change N a j ω ≤ q j
      exact (Finset.sum_le_sum_of_subset (Finset.range_mono hab)).trans hω
    · intro j
      have hs := ae_threshold_sum hζ A hA hfin {j} q
      simpa only [Finset.mem_singleton, iInter_iInter_eq_left] using hs
    · exact ae_threshold_sum hζ A hA hfin J q
    · exact measure_prefix_Iic hζ hindep A hA hfin hdisj J q

/-- Almost-everywhere equality preserves the PRM structure when the replacement is measurable. -/
theorem prm_congr_ae {ξ' : Ω → Measure M} {η' : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ' η')
    (χ : Ω → Measure M) (hχ : Measurable χ) (h : ∀ᵐ ω ∂P, ξ' ω = χ ω) :
    IsPoissonRandomMeasure P χ η' := by
  refine ⟨hχ, ?_, ?_, ?_⟩
  · intro A hA hfin
    filter_upwards [hξ.counting A hA hfin, h] with ω hc heq
    obtain ⟨L, hL⟩ := hc
    exact ⟨L, by rw [← heq]; exact hL⟩
  · intro A hA hfin
    calc
      P.map (fun ω => prmCount (χ ω) A) = P.map (fun ω => prmCount (ξ' ω) A) := by
        apply Measure.map_congr
        filter_upwards [h] with ω heq
        rw [heq]
      _ = _ := hξ.poisson A hA hfin
  · intro k A hA hfin hdisj
    apply (hξ.indep k A hA hfin hdisj).congr
    intro i
    filter_upwards [h] with ω heq
    change prmCount (ξ' ω) (A i) = prmCount (χ ω) (A i)
    rw [heq]

/-- A measurable mark map transports a Poisson random measure, retaining multiplicities. -/
theorem prm_map {N : Type*} [MeasurableSpace N] {ξ' : Ω → Measure M} {η' : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ' η') (f : M → N) (hf : Measurable f) :
    IsPoissonRandomMeasure P (fun ω => (ξ' ω).map f) (η'.map f) := by
  have hmaplist (L : List M) : (((L.map Measure.dirac).sum).map f) =
      ((L.map fun a => Measure.dirac (f a)).sum) := by
    induction L with
    | nil => simp
    | cons a L ih =>
        simp only [List.map_cons, List.sum_cons, Measure.map_add _ _ hf,
          Measure.map_dirac' hf, ih]
  have hm : Measurable (fun ω => (ξ' ω).map f) :=
    (Measure.measurable_map _ hf).comp hξ.measurable
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro A hA hfin
    rw [Measure.map_apply hf hA] at hfin
    filter_upwards [hξ.counting (f ⁻¹' A) (hA.preimage hf) hfin] with ω hω
    obtain ⟨L, hL⟩ := hω
    refine ⟨L.map f, ?_⟩
    rw [Measure.restrict_map hf hA, hL, hmaplist, List.map_map]
    rfl
  · intro A hA hfin
    rw [Measure.map_apply hf hA] at hfin
    simp_rw [Measure.map_apply hf hA]
    exact hξ.poisson (f ⁻¹' A) (hA.preimage hf) hfin
  · intro k A hA hfin hdisj
    have hfin' (i : Fin k) : η' (f ⁻¹' A i) < ⊤ := by
      have hi := hfin i
      rwa [Measure.map_apply hf (hA i)] at hi
    simp_rw [Measure.map_apply hf (hA _)]
    apply hξ.indep k (fun i => f ⁻¹' A i) (fun i => hA i |>.preimage hf) hfin'
    intro i j hij
    exact (hdisj i j hij).preimage f

/-- Realizing a finite-stick cut is measurable, with a root-valued value outside the valid
open offset interval. -/
theorem measurable_cutPoint_if_valid {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) :
    Measurable (fun p : ℕ × ℝ =>
      if hu : 0 < p.2 ∧ p.2 < sampledStickSequence x p.1 then
        FiniteCuts.cutPoint h4 hseg (fun i : Fin (p.1 + 2) => x i)
          (⟨p.2, hu.1, hu.2⟩ :
            FiniteCuts.StickCut
            (BGW.MetricMeasure.distanceMatrix (p.1 + 2) (fun i : Fin (p.1 + 2) => x i))
            (Fin.last p.1))
      else x 0) := by
  classical
  apply measurable_from_prod_countable_right
  intro k
  let a := spanProjection h4 hseg
    (prefixSample (fun i : Fin (k + 2) => x i) (Fin.last k)) (x (k + 1))
  let z := x (k + 1)
  let L := dist a z
  obtain ⟨γ, hγ⟩ := hseg a z
  let F : ℝ → ℝ := fun u => max 0 (min L (L - u))
  let V : Set ℝ := Ioo 0 L
  have hF : Continuous F := by fun_prop
  have hγF : Continuous (fun u => γ (F u)) := by
    apply hγ.continuousOn.comp_continuous hF
    intro u
    constructor
    · exact le_max_left _ _
    · exact max_le dist_nonneg (min_le_left _ _)
  have hV : MeasurableSet V := isOpen_Ioo.measurableSet
  have hL : sampledStickSequence x k = L := by
    dsimp only [a, z, L]
    rw [dist_comm]
    exact sampledStickSequence_eq_dist_spanProjection h4 hseg x k
  have hreal (u : ℝ) :
      (if hu : 0 < u ∧ u < sampledStickSequence x k then
        FiniteCuts.cutPoint h4 hseg (fun i : Fin (k + 2) => x i)
          (⟨u, hu.1, hu.2⟩ : FiniteCuts.StickCut
            (BGW.MetricMeasure.distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i))
            (Fin.last k))
        else x 0) = V.piecewise (fun u => γ (F u)) (fun _ => x 0) u := by
    by_cases hu : u ∈ V
    · have hu' : 0 < u ∧ u < L := hu
      simp only [Set.piecewise, hu]
      have hvalid : 0 < u ∧ u < sampledStickSequence x k := by rwa [hL]
      rw [dite_eq_left hvalid]
      have hc : FiniteCuts.cutPoint h4 hseg (fun i : Fin (k + 2) => x i)
          (⟨u, hvalid.1, hvalid.2⟩ : FiniteCuts.StickCut
            (BGW.MetricMeasure.distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i))
            (Fin.last k)) ∈ segment a z := by
        exact FiniteCuts.cutPoint_mem_segment h4 hseg _ _
      have hforward : FiniteCuts.cutPoint h4 hseg (fun i : Fin (k + 2) => x i)
          (⟨u, hvalid.1, hvalid.2⟩ : FiniteCuts.StickCut
            (BGW.MetricMeasure.distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i))
            (Fin.last k)) = γ (dist a (FiniteCuts.cutPoint h4 hseg
            (fun i : Fin (k + 2) => x i)
            (⟨u, hvalid.1, hvalid.2⟩ : FiniteCuts.StickCut
              (BGW.MetricMeasure.distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i))
              (Fin.last k)))) :=
        (eq_of_dist_add_dist h4 hγ hc).symm
      have hdist : dist a (FiniteCuts.cutPoint h4 hseg (fun i : Fin (k + 2) => x i)
          (⟨u, hvalid.1, hvalid.2⟩ : FiniteCuts.StickCut
            (BGW.MetricMeasure.distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i))
            (Fin.last k))) = L - u := by
        have hs := hc
        rw [mem_segment_iff] at hs
        have hd := FiniteCuts.dist_newSample_cutPoint h4 hseg
          (fun i : Fin (k + 2) => x i)
          (⟨u, hvalid.1, hvalid.2⟩ : FiniteCuts.StickCut
            (BGW.MetricMeasure.distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i))
            (Fin.last k))
        rw [show dist a z = L from rfl] at hs
        change dist z (FiniteCuts.cutPoint h4 hseg (fun i : Fin (k + 2) => x i)
          (⟨u, hvalid.1, hvalid.2⟩ : FiniteCuts.StickCut
            (BGW.MetricMeasure.distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i))
            (Fin.last k))) = u at hd
        rw [dist_comm z] at hd
        linarith
      rw [hforward, hdist]
      congr 1
      dsimp only [F]
      rw [min_eq_right (by linarith [hu'.1] : L - u ≤ L),
        max_eq_right (by linarith [hu'.2] : 0 ≤ L - u)]
    · have hinvalid : ¬(0 < u ∧ u < sampledStickSequence x k) := by
        intro h
        apply hu
        have h' := h
        rw [hL] at h'
        exact h'
      rw [dite_eq_right hinvalid]
      simp only [Set.piecewise, hu, ite_false]
  rw [show (fun u => if hu : 0 < u ∧ u < sampledStickSequence x k then
      FiniteCuts.cutPoint h4 hseg (fun i : Fin (k + 2) => x i)
        (⟨u, hu.1, hu.2⟩ : FiniteCuts.StickCut
          (BGW.MetricMeasure.distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i))
          (Fin.last k)) else x 0) = _ from funext hreal]
  exact hγF.measurable.piecewise hV measurable_const

/-- Independence pulls back along a measurable map with prescribed image measure. -/
private theorem indepFun_comp_of_map_eq {Ω Ω' α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {μ : Measure Ω'} {f : Ω → Ω'} {X : Ω' → α} {Y : Ω' → β}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hf : Measurable f) (hmap : P.map f = μ) (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun X Y μ) : IndepFun (fun ω => X (f ω)) (fun ω => Y (f ω)) P := by
  change IndepFun (X ∘ f) (Y ∘ f) P
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.comp hf).aemeasurable
    (hY.comp hf).aemeasurable]
  change P.map ((fun x => (X x, Y x)) ∘ f) =
    (P.map (X ∘ f)).prod (P.map (Y ∘ f))
  rw [← Measure.map_map (hX.prodMk hY) hf, hmap, ← Measure.map_map hX hf, hmap,
    ← Measure.map_map hY hf, hmap]
  exact h.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

/-- Joint independence pulls back along a measurable map with prescribed image measure. -/
theorem iIndepFun_comp_of_map_eq {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {μ : Measure Ω'} {f : Ω → Ω'} {X : ∀ i, Ω' → β i}
    (hf : Measurable f) (hmap : P.map f = μ) (hX : ∀ i, Measurable (X i))
    (h : iIndepFun X μ) : iIndepFun (fun i ω => X i (f ω)) P := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure P := by
    have htot : P.map f univ = 1 := by rw [hmap, measure_univ]
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ] at htot
    exact ⟨htot⟩
  have hPi : P.map ((fun x i => X i x) ∘ f) = μ.map (fun ω i => X i ω) := by
    rw [← Measure.map_map (measurable_pi_iff.mpr hX) hf, hmap]
  change iIndepFun (fun i => X i ∘ f) P
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (P := P) (fun i => (hX i).comp hf)]
  change P.map ((fun x i => X i x) ∘ f) = _
  have hmarg : ∀ i, P.map (X i ∘ f) = μ.map (X i) := by
    intro i
    rw [← Measure.map_map (hX i) hf, hmap]
  rw [hPi]
  simpa only [hmarg] using (iIndepFun_iff_map_fun_eq_infinitePi_map hX).mp h

/-- Joint laws and marginal laws are unchanged when computed on the image space. -/
theorem iIndepFun_map {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {f : Ω → Ω'} {X : ∀ i, Ω' → β i}
    (hf : Measurable f) (hX : ∀ i, Measurable (X i))
    (h : iIndepFun (fun i => X i ∘ f) P) : iIndepFun X (P.map f) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure (P.map f) := inferInstance
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX]
  simp_rw [Measure.map_map (hX _) hf]
  rw [Measure.map_map (measurable_pi_iff.mpr hX) hf]
  exact (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hX i).comp hf)).mp h

/-- Restricting a finite counting measure filters its list of atoms. -/
theorem restrict_list_dirac_eq {M : Type*} [MeasurableSpace M] (L : List M)
    {A : Set M} (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    ((L.map Measure.dirac).sum).restrict A =
      ((L.filter (fun p => decide (p ∈ A))).map Measure.dirac).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
      simp only [List.map_cons, List.sum_cons, Measure.restrict_add, restrict_dirac' hA, ih]
      by_cases hp : p ∈ A <;> simp [hp]

private theorem restrict_list_dirac {M : Type*} [MeasurableSpace M] (L : List M)
    {A : Set M} (hA : MeasurableSet A) :
    ∃ K : List M, ((L.map Measure.dirac).sum).restrict A = (K.map Measure.dirac).sum := by
  classical
  exact ⟨_, restrict_list_dirac_eq L hA⟩

/-- Passing to the law of the underlying coordinates preserves a PRM with sure counting. -/
theorem prm_of_map {Ω Ω' M : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace M] {P : Measure Ω} {f : Ω → Ω'}
    {ξ : Ω' → Measure M} {η : Measure M} (hf : Measurable f) (hξm : Measurable ξ)
    (hξ : IsPoissonRandomMeasure P (ξ ∘ f) η)
    (hcount : ∀ x A, MeasurableSet A → ∃ L : List M,
      (ξ x).restrict A = (L.map Measure.dirac).sum) :
    IsPoissonRandomMeasure (P.map f) ξ η := by
  refine ⟨hξm, fun A hA _ => Filter.Eventually.of_forall (fun x => hcount x A hA), ?_, ?_⟩
  · intro A hA hfin
    have hm : Measurable (fun x => prmCount (ξ x) A) :=
      ((Measure.measurable_coe hA).comp hξm).ennreal_toNNReal.nat_floor
    change (P.map f).map (fun x => prmCount (ξ x) A) = _
    rw [Measure.map_map hm hf]
    exact hξ.poisson A hA hfin
  · intro k A hA hfin hd
    exact iIndepFun_map hf
      (fun i => ((Measure.measurable_coe (hA i)).comp hξm).ennreal_toNNReal.nat_floor)
      (hξ.indep k A hA hfin hd)

/-- The random measure of a finite slab retains each point with its multiplicity. -/
noncomputable def finiteSlabMeasure (p : Σ n : ℕ, Fin n → (ℝ≥0 × ℝ)) :
    Measure (ℝ≥0 × ℝ) :=
  ((List.ofFn p.2).map Measure.dirac).sum

theorem measurable_finiteSlabMeasure : Measurable finiteSlabMeasure := by
  intro A hA
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  have h : Measurable (fun x : Fin n → (ℝ≥0 × ℝ) => finiteSlabMeasure ⟨n, x⟩) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [finiteSlabMeasure, List.map_ofFn, List.sum_ofFn, Measure.coe_finsetSum,
      Finset.sum_apply, Function.comp_apply]
    exact Finset.measurable_sum _ fun i _ =>
      ((Measure.measurable_coe hB).comp Measure.measurable_dirac).comp (measurable_pi_apply i)
  exact h hA

/-- A PRM pulls back along a measurable map with prescribed image measure. -/
theorem prm_comp_of_map_eq {Ω Ω' M : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace M] {P : Measure Ω} {μ : Measure Ω'} {f : Ω → Ω'}
    {ξ : Ω' → Measure M} {η : Measure M} (hf : Measurable f) (hmap : P.map f = μ)
    (hξ : IsPoissonRandomMeasure μ ξ η) :
    IsPoissonRandomMeasure P (fun ω => ξ (f ω)) η := by
  have hcount {A : Set M} (hA : MeasurableSet A) :
      Measurable (fun x => prmCount (ξ x) A) :=
    (Measure.measurable_coe hA).comp hξ.measurable |>.ennreal_toNNReal.nat_floor
  refine ⟨(hξ.measurable.comp hf), ?_, ?_, ?_⟩
  · intro A hA hfin
    have hlift : ∀ᵐ x ∂P.map f, ∃ points : List M,
        (ξ x).restrict A = (points.map Measure.dirac).sum := by
      rw [hmap]
      exact hξ.counting A hA hfin
    exact ae_of_ae_map hf.aemeasurable hlift
  · intro A hA hfin
    change P.map ((fun x => prmCount (ξ x) A) ∘ f) = _
    rw [← Measure.map_map (hcount hA) hf, hmap]
    exact hξ.poisson A hA hfin
  · intro k A hA hfin hdisj
    exact iIndepFun_comp_of_map_eq hf hmap (fun i => hcount (hA i))
      (hξ.indep k A hA hfin hdisj)

/-- Functions of different coordinates of a product probability measure are independent. -/
private theorem indepFun_product {A B α β : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : A → α) (g : B → β)
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun p : A × B => f p.1) (fun p : A × B => g p.2) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hS hT
  have hpre : ((fun p : A × B => f p.1) ⁻¹' S) ∩
      ((fun p : A × B => g p.2) ⁻¹' T) = (f ⁻¹' S) ×ˢ (g ⁻¹' T) := by
    ext p
    rfl
  rw [hpre, Measure.prod_prod]
  have hfactor : μ.prod ν ((fun p : A × B => p.1) ⁻¹' (f ⁻¹' S)) = μ (f ⁻¹' S) := by
    rw [← Measure.map_apply measurable_fst (hS.preimage hf), measurePreserving_fst.map_eq]
  have hgfactor : μ.prod ν ((fun p : A × B => p.2) ⁻¹' (g ⁻¹' T)) = ν (g ⁻¹' T) := by
    rw [← Measure.map_apply measurable_snd (hT.preimage hg), measurePreserving_snd.map_eq]
  change μ (f ⁻¹' S) * ν (g ⁻¹' T) = μ.prod ν (Prod.fst ⁻¹' (f ⁻¹' S)) *
    μ.prod ν (Prod.snd ⁻¹' (g ⁻¹' T))
  rw [hfactor, hgfactor]

private theorem slabIntensity_finite : IsFiniteMeasure slabIntensity := by
  let _ : IsFiniteMeasure (lebNN.restrict (Ioc 0 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, lebNN_Ioc]; simp⟩
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  refine ⟨?_⟩
  rw [← Set.univ_prod_univ, slabIntensity, Measure.prod_prod,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, lebNN_Ioc, Real.volume_Ioo]
  simp

/-- The ambient space in which a finite slab is represented by a zero-padded sequence. -/
abbrev PaddedSlab := ℕ × (ℕ → (ℝ≥0 × ℝ))

/-- Pad a finite slab by zero at every index beyond its retained length. -/
noncomputable def padSlab (c : FiniteSlab) : PaddedSlab :=
  (c.1, fun i => if hi : i < c.1 then c.2 ⟨i, hi⟩ else 0)

/-- Truncate a padded slab to its recorded finite length, discarding all later values. -/
def truncateSlab (p : PaddedSlab) : FiniteSlab :=
  ⟨p.1, fun i => p.2 i⟩

theorem truncateSlab_padSlab (c : FiniteSlab) : truncateSlab (padSlab c) = c := by
  obtain ⟨n, x⟩ := c
  simp [truncateSlab, padSlab]

theorem measurable_padSlab : Measurable padSlab := by
  intro A hA
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  have h : Measurable (fun x : Fin n → (ℝ≥0 × ℝ) => padSlab ⟨n, x⟩) := by
    refine measurable_const.prodMk (measurable_pi_iff.mpr fun i => ?_)
    by_cases hi : i < n
    · simpa [padSlab, hi] using (measurable_pi_apply (⟨i, hi⟩ : Fin n))
    · simp [hi]
  exact h hA

theorem measurable_truncateSlab : Measurable truncateSlab := by
  intro A hA
  have heq : truncateSlab ⁻¹' A = ⋃ n : ℕ, {p : PaddedSlab | p.1 = n} ∩
      ((fun p : PaddedSlab => fun i : Fin n => p.2 i) ⁻¹'
        ((fun x : Fin n → (ℝ≥0 × ℝ) => (⟨n, x⟩ : FiniteSlab)) ⁻¹' A)) := by
    ext p
    simp only [mem_preimage, mem_iUnion]
    exact ⟨fun hp => ⟨p.1, rfl, hp⟩, by rintro ⟨n, rfl, hn⟩; exact hn⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => (measurableSet_eq_fun measurable_fst measurable_const).inter
    ((show MeasurableSet
      ((fun x : Fin n → (ℝ≥0 × ℝ) => (⟨n, x⟩ : FiniteSlab)) ⁻¹' A)
      from MeasurableSpace.measurableSet_iInf.mp hA n).preimage ?_)
  exact measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (i : ℕ)).comp (measurable_snd (α := ℕ) (β := ℕ → ℝ≥0 × ℝ))

/-- The canonical standard-Borel finite-list source for the unit local slab. -/
private theorem exists_slabSource :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → Measure (ℝ≥0 × ℝ)) (points : Ω → FiniteSlab),
      Measurable points ∧ IsPoissonRandomMeasure P ξ slabIntensity ∧
      ∀ᵐ ω ∂P, ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i) := by
  let _ : IsFiniteMeasure slabIntensity := slabIntensity_finite
  obtain ⟨Ω, mΩ, P, hP, ξ, points, hp, hξ, hrep⟩ :=
    exists_isPoissonRandomMeasure slabIntensity
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure P := hP
  have hrep' : ξ =ᵐ[P] finiteSlabMeasure ∘ points := by
    filter_upwards [hrep] with ω hω
    simpa [finiteSlabMeasure, List.map_ofFn, List.sum_ofFn] using hω
  have hprm := prm_congr_ae hξ (finiteSlabMeasure ∘ points)
    (measurable_finiteSlabMeasure.comp hp) hrep'
  let Q := P.map (padSlab ∘ points)
  let _ : IsProbabilityMeasure Q := inferInstance
  have hcomp : truncateSlab ∘ (padSlab ∘ points) = points := by
    funext ω
    exact truncateSlab_padSlab (points ω)
  have hmap : Q.map truncateSlab = P.map points := by
    rw [Measure.map_map measurable_truncateSlab (measurable_padSlab.comp hp), hcomp]
  refine ⟨PaddedSlab, inferInstance, inferInstance, Q, inferInstance,
    finiteSlabMeasure ∘ truncateSlab, truncateSlab, measurable_truncateSlab,
    prm_comp_of_map_eq (f := truncateSlab) (ξ := finiteSlabMeasure) measurable_truncateSlab hmap
      (prm_of_map (f := points) (ξ := finiteSlabMeasure) hp measurable_finiteSlabMeasure hprm
        (fun p _ hA => restrict_list_dirac _ hA)), Filter.Eventually.of_forall fun p => ?_⟩
  simp [finiteSlabMeasure, List.map_ofFn, List.sum_ofFn]

/-- Product construction of the excursion, iid coding times and independent slab sources. -/
theorem exists_rainSource :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (e : Ω → C(unitInterval, ℝ))
      (v : Ω → ℕ → unitInterval)
      (points : Ω → RainSlab → FiniteSlab)
      (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
      Measurable e ∧ P.map e = (VervaatBridge.law : Measure C(unitInterval, ℝ)) ∧
      Measurable v ∧
      P.map v = Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) ∧
      (∀ q, Measurable (fun ω => points ω q) ∧
        IsPoissonRandomMeasure P (fun ω => ξ ω q) slabIntensity ∧
        ∀ᵐ ω ∂P, ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum) ∧
      iIndepFun (fun q ω => points ω q) P ∧ IndepFun e v P ∧
      IndepFun (fun ω => (e ω, v ω)) (fun ω q => points ω q) P := by
  classical
  obtain ⟨Ωc, mc, sc, Pc, hPc, ξc, pointc, hpoint, hξ, hrepr⟩ := exists_slabSource
  let A := C(unitInterval, ℝ) × (ℕ → unitInterval)
  let W := RainSlab → Ωc
  let U := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
  let PW := Measure.infinitePi (fun _ : RainSlab => Pc)
  let PA := (VervaatBridge.law : Measure C(unitInterval, ℝ)).prod U
  let P := PA.prod PW
  let eA : A → C(unitInterval, ℝ) := fun a => a.1
  let vA : A → (ℕ → unitInterval) := fun a => a.2
  let pointsW : W → RainSlab → FiniteSlab := fun w q => pointc (w q)
  have hU : IsProbabilityMeasure U := inferInstance
  have hPW : IsProbabilityMeasure PW := inferInstance
  have hPA : IsProbabilityMeasure PA := inferInstance
  have hP : IsProbabilityMeasure P := inferInstance
  have heA : Measurable eA := measurable_fst
  have hvA : Measurable vA := measurable_snd
  have hpoints : Measurable pointsW :=
    measurable_pi_iff.mpr fun q => hpoint.comp (measurable_pi_apply q)
  have hFst : P.map (Prod.fst : A × W → A) = PA := measurePreserving_fst.map_eq
  have hSnd : P.map (Prod.snd : A × W → W) = PW := measurePreserving_snd.map_eq
  have he : Measurable (fun ω : A × W => eA ω.1) := heA.comp measurable_fst
  have hv : Measurable (fun ω : A × W => vA ω.1) := hvA.comp measurable_fst
  have heval : ∀ q, Measurable (fun ω : A × W => pointc (ω.2 q)) := by
    intro q
    exact hpoint.comp ((measurable_pi_apply q).comp measurable_snd)
  have hmapq (q : RainSlab) : P.map (fun ω : A × W => ω.2 q) = Pc := by
    rw [show (fun ω : A × W => ω.2 q) = (fun w : W => w q) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply q) measurable_snd, hSnd]
    exact Measure.infinitePi_map_eval _ q
  have heLaw : P.map (fun ω : A × W => eA ω.1) =
      (VervaatBridge.law : Measure C(unitInterval, ℝ)) := by
    rw [show (fun ω : A × W => eA ω.1) = eA ∘ Prod.fst from rfl,
      ← Measure.map_map heA measurable_fst, hFst]
    exact measurePreserving_fst.map_eq
  have hvLaw : P.map (fun ω : A × W => vA ω.1) = U := by
    rw [show (fun ω : A × W => vA ω.1) = vA ∘ Prod.fst from rfl,
      ← Measure.map_map hvA measurable_fst, hFst]
    exact measurePreserving_snd.map_eq
  have hev : IndepFun (fun ω : A × W => eA ω.1) (fun ω : A × W => vA ω.1) P := by
    apply indepFun_comp_of_map_eq measurable_fst hFst heA hvA
    exact indepFun_product id id measurable_id measurable_id
  have hslab : iIndepFun (fun q (ω : A × W) => pointc (ω.2 q)) P := by
    exact iIndepFun_comp_of_map_eq (f := (Prod.snd : A × W → W))
      (X := fun (q : RainSlab) (w : W) => pointc (w q)) measurable_snd hSnd
      (fun q => measurable_pi_iff.mp hpoints q)
      (iIndepFun_infinitePi (P := fun _ : RainSlab => Pc)
        (X := fun _ x => pointc x) (fun _ => hpoint))
  refine ⟨A × W, inferInstance, inferInstance, P, hP,
    (fun ω => eA ω.1), (fun ω => vA ω.1), (fun ω q => pointc (ω.2 q)),
    (fun ω q => ξc (ω.2 q)), he, heLaw, hv, hvLaw, ?_, hslab, hev, ?_⟩
  · intro q
    refine ⟨heval q, prm_comp_of_map_eq ((measurable_pi_apply q).comp measurable_snd)
      (hmapq q) hξ, ?_⟩
    have hlift : ∀ᵐ x ∂P.map (fun ω : A × W => ω.2 q),
        ξc x = ((List.ofFn (pointc x).2).map Measure.dirac).sum := by
      rw [hmapq q]
      filter_upwards [hrepr] with x hx
      simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using hx
    exact ae_of_ae_map ((measurable_pi_apply q).comp measurable_snd).aemeasurable hlift
  · exact indepFun_product (fun a => (eA a, vA a)) pointsW (heA.prodMk hvA) hpoints

/-- A standard-Borel random variable is concentrated on its own fibre under the conditional
expectation kernel for the σ-algebra it generates. -/
theorem ae_condExpKernel_comap_eq {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    [mβ : MeasurableSpace β] [StandardBorelSpace Ω] [StandardBorelSpace β] [Nonempty β]
    (P : Measure Ω) [IsFiniteMeasure P] {Z : Ω → β} (hZ : Measurable Z) :
    ∀ᵐ ω ∂P,
      ∀ᵐ ω' ∂condExpKernel (mΩ := mΩ) P (MeasurableSpace.comap Z inferInstance) ω,
      Z ω' = Z ω := by
  classical
  have hself : ∀ᵐ ω ∂P, condDistrib Z Z P (Z ω) = Kernel.id (Z ω) :=
    ae_of_ae_map hZ.aemeasurable (condDistrib_self hZ.aemeasurable)
  have hEval (n : ℕ) : ∀ᵐ ω ∂P,
      (condExpKernel (mΩ := mΩ) P (MeasurableSpace.comap Z inferInstance) ω).map Z
        (natGeneratingSequence β n) =
        if Z ω ∈ natGeneratingSequence β n then 1 else 0 := by
    have he := condDistrib_apply_ae_eq_condExpKernel_map (μ := P) hZ hZ
      (measurableSet_natGeneratingSequence n)
    filter_upwards [he, hself] with ω heω hsω
    rw [← Kernel.map_apply _ hZ ω, ← heω, hsω]
    by_cases hn : Z ω ∈ natGeneratingSequence β n <;> simp [Kernel.id_apply, hn]
  have hEvalAll : ∀ᵐ ω ∂P, ∀ n,
      (condExpKernel (mΩ := mΩ) P (MeasurableSpace.comap Z inferInstance) ω).map Z
        (natGeneratingSequence β n) =
        if Z ω ∈ natGeneratingSequence β n then 1 else 0 := by
    rw [ae_all_iff]
    exact hEval
  filter_upwards [hEvalAll] with ω hω
  have hmem : ∀ᵐ ω' ∂condExpKernel (mΩ := mΩ) P
      (MeasurableSpace.comap Z inferInstance) ω, ∀ n,
      Z ω' ∈ (if Z ω ∈ natGeneratingSequence β n then natGeneratingSequence β n
        else (natGeneratingSequence β n)ᶜ) := by
    rw [ae_all_iff]
    intro n
    have hmass := hω n
    by_cases hn : Z ω ∈ natGeneratingSequence β n
    · simp only [hn, ite_true] at hmass ⊢
      apply ae_of_ae_map hZ.aemeasurable
      exact (mem_ae_iff_prob_eq_one (measurableSet_natGeneratingSequence n)).mpr hmass
    · simp only [hn, ite_false] at hmass ⊢
      apply ae_of_ae_map hZ.aemeasurable
      exact ae_iff.mpr (by simpa using hmass)
  filter_upwards [hmem] with ω' hmemω'
  have hatom (n : ℕ) : Z ω' ∈ natGeneratingSequence β n ↔ Z ω ∈ natGeneratingSequence β n := by
    have h := hmemω' n
    by_cases hn : Z ω ∈ natGeneratingSequence β n
    · simp only [hn, ite_true] at h
      exact iff_of_true h hn
    · simp only [hn, ite_false, mem_compl_iff] at h
      exact iff_of_false h hn
  have hsep : @SeparatesPoints β (generateFrom (range (natGeneratingSequence β))) := by
    rw [generateFrom_natGeneratingSequence]
    infer_instance
  exact @separating_of_generateFrom β (range (natGeneratingSequence β)) hsep
    (Z ω') (Z ω) (fun s hs => by
      obtain ⟨n, rfl⟩ := hs
      exact hatom n)

end BGW.Fragmentation.MarkedPoissonCuts
