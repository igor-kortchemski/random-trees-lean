/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

/-!
Poisson random measures tested on measurable sets of finite intensity (the total intensity may be
infinite), their measurable restrictions, and, for a finite total intensity, their construction
from a Poisson number of independent samples from the normalized intensity.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory BigOperators

namespace BGW.Probability

universe u

variable {Ω : Type*} {M : Type u} [MeasurableSpace Ω] [MeasurableSpace M]

/-- A Poisson random measure, tested on measurable sets of finite intensity;
the total intensity may be infinite. Finite counting-measure representations retain repeated
points. On every tested set the represented mass is a finite natural number almost surely, so the
natural-floor count is exact and never reads infinite mass through the `toNNReal` junk value.
Counts have Poisson laws and counts on disjoint tested families are jointly independent. -/
structure IsPoissonRandomMeasure (P : Measure Ω) (ξ : Ω → Measure M)
    (η : Measure M) : Prop where
  /-- The random measure is measurable for the Giry measurable space on measures. -/
  measurable : Measurable ξ
  /-- On a measurable finite-intensity set, finitely many unit atoms represent the restriction
  almost surely. Hence its mass is a finite natural number, with multiplicities retained. -/
  counting : ∀ A : Set M, MeasurableSet A → η A < ⊤ → ∀ᵐ ω ∂P,
    ∃ points : List M, (ξ ω).restrict A = (points.map Measure.dirac).sum
  /-- The natural-floor count has the required Poisson law. At `A = ∅`, this also forces
  `P univ = 1`, so the structure needs no separate probability-measure hypothesis. -/
  poisson : ∀ A : Set M, MeasurableSet A → η A < ⊤ →
    P.map (fun ω => ⌊ENNReal.toNNReal (ξ ω A)⌋₊) = poissonMeasure (η A).toNNReal
  /-- Counts on every pairwise-disjoint measurable finite-intensity family are jointly
  independent. -/
  indep : ∀ (k : ℕ) (A : Fin k → Set M),
    (∀ i, MeasurableSet (A i)) → (∀ i, η (A i) < ⊤) →
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
    iIndepFun (fun i ω => ⌊ENNReal.toNNReal (ξ ω (A i))⌋₊) P

private lemma measurable_restrict {ξ : Ω → Measure M} (hξ : Measurable ξ)
    {A : Set M} (hA : MeasurableSet A) : Measurable (fun ω => (ξ ω).restrict A) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [Measure.restrict_apply' hA]
  exact (Measure.measurable_coe (hB.inter hA)).comp hξ

/-- Every measurable restriction of a Poisson random measure is again one, with
the correspondingly restricted intensity. -/
theorem IsPoissonRandomMeasure.restrict {P : Measure Ω} {ξ : Ω → Measure M}
    {η : Measure M} (hξ : IsPoissonRandomMeasure P ξ η)
    {A : Set M} (hA : MeasurableSet A) :
    IsPoissonRandomMeasure P (fun ω => (ξ ω).restrict A) (η.restrict A) := by
  refine ⟨measurable_restrict hξ.measurable hA, ?_, ?_, ?_⟩
  · intro B hB hηB
    have hfin : η (B ∩ A) < ⊤ := by
      rw [Measure.restrict_apply hB] at hηB
      exact hηB
    filter_upwards [hξ.counting (B ∩ A) (hB.inter hA) hfin] with ω hω
    obtain ⟨points, hpoints⟩ := hω
    refine ⟨points, ?_⟩
    rw [Measure.restrict_restrict hB]
    exact hpoints
  · intro B hB hηB
    have heval : ∀ ω, (ξ ω).restrict A B = ξ ω (B ∩ A) := fun ω => by
      rw [Measure.restrict_apply hB]
    simp only [heval]
    rw [Measure.restrict_apply hB] at hηB ⊢
    exact hξ.poisson (B ∩ A) (hB.inter hA) hηB
  · intro k B hB hfin hdisj
    have heval : ∀ i ω, (ξ ω).restrict A (B i) = ξ ω (B i ∩ A) := fun i ω => by
      rw [Measure.restrict_apply (hB i)]
    simp only [heval]
    apply hξ.indep k (fun i => B i ∩ A) (fun i => (hB i).inter hA)
    · intro i
      simpa only [Measure.restrict_apply (hB i)] using hfin i
    · intro i j hij
      exact (hdisj i j hij).mono inter_subset_left inter_subset_left

private noncomputable def sampleCount {n : ℕ} (A : Set M) (x : Fin n → M) : ℕ := by
  classical
  exact ∑ i, if x i ∈ A then 1 else 0

private lemma measurable_sampleCount {n : ℕ} {A : Set M} (hA : MeasurableSet A) :
    Measurable (sampleCount (n := n) A) := by
  classical
  unfold sampleCount
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (hA.preimage (measurable_pi_apply i)) measurable_const measurable_const

private lemma singleton_poisson_succ (r : ℝ≥0) (n : ℕ) :
    (↑(n + 1) : ℝ≥0∞) * poissonMeasure r {n + 1} =
      (r : ℝ≥0∞) * poissonMeasure r {n} := by
  have hw (m : ℕ) : poissonMeasure r {m} =
      ENNReal.ofReal (Real.exp (-(r : ℝ))) *
        (r : ℝ≥0∞) ^ m / (m.factorial : ℝ≥0∞) := by
    rw [poissonMeasure_singleton, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
    simp
  rw [hw, hw, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  calc
    _ = (ENNReal.ofReal (Real.exp (-(r : ℝ))) * (r : ℝ≥0∞) ^ n * r /
        (n.factorial : ℝ≥0∞)) * ((n + 1 : ℕ) : ℝ≥0∞) /
        ((n + 1 : ℕ) : ℝ≥0∞) := by
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp))]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [ENNReal.mul_div_cancel_right (by positivity) (by simp)]
      simp only [div_eq_mul_inv]
      ring

private def countEvent {ι : Type*} {n : ℕ} (B : ι → Set M) (q : ι → ℕ) :
    Set (Fin n → M) :=
  {x | ∀ i, sampleCount (B i) x = q i}

private lemma measurableSet_countEvent {ι : Type*} [Fintype ι] {n : ℕ}
    {B : ι → Set M} (hB : ∀ i, MeasurableSet (B i)) (q : ι → ℕ) :
    MeasurableSet (countEvent (n := n) B q) := by
  rw [show countEvent (n := n) B q = ⋂ i, sampleCount (B i) ⁻¹' {q i} by
    ext x
    simp [countEvent]]
  exact MeasurableSet.iInter fun i =>
    (measurable_sampleCount (hB i)) (measurableSet_singleton _)

omit [MeasurableSpace M] in
private lemma countEvent_total {ι : Type*} [Fintype ι] {n : ℕ}
    {B : ι → Set M} (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hu : ⋃ i, B i = univ)
    {q : ι → ℕ} {x : Fin n → M} (hx : x ∈ countEvent B q) :
    ∑ i, q i = n := by
  classical
  have hterm (j : Fin n) : (∑ i, if x j ∈ B i then (1 : ℕ) else 0) = 1 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu ▸ Set.mem_univ (x j))
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hk
      exact ite_eq_right fun h => Set.disjoint_left.mp (hd hk) h hi
    · simp
  change ∀ i, sampleCount (B i) x = q i at hx
  simp_rw [← hx, sampleCount]
  rw [Finset.sum_comm]
  simp [hterm]

private lemma countEvent_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (ν : Measure M) [IsProbabilityMeasure ν]
    {B : ι → Set M} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hu : ⋃ i, B i = univ) (q : ι → ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => ν) (countEvent B q) =
      ∑ i, if q i = 0 then 0 else
        ν (B i) * (Measure.pi fun _ : Fin n => ν)
          (countEvent B (Function.update q i (q i - 1))) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => M) 0
  let R : ι → Set (M × (Fin n → M)) := fun i =>
    if q i = 0 then ∅ else B i ×ˢ countEvent B (Function.update q i (q i - 1))
  have hm (i) : MeasurableSet (R i) := by
    by_cases hi : q i = 0
    · simp [R, hi]
    · simpa [R, hi] using (hB i).prod (measurableSet_countEvent hB _)
  have hpre :
      countEvent (n := n + 1) B q = e ⁻¹' (⋃ i, R i) := by
    ext x
    simp only [countEvent, mem_ofPred_eq, mem_preimage, mem_iUnion, R]
    have hcount (i : ι) : sampleCount (B i) x =
        (if x 0 ∈ B i then 1 else 0) + sampleCount (B i) (e x).2 := by
      simp only [sampleCount, Fin.sum_univ_succ]
      rfl
    have hfst : (e x).1 = x 0 := rfl
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu ▸ Set.mem_univ (x 0))
      have hxi := hx i
      rw [hcount, ite_eq_left hi] at hxi
      have hq : q i ≠ 0 := by omega
      refine ⟨i, ?_⟩
      simp only [hq, ite_false, Set.mem_prod, hfst, hi, true_and]
      intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        omega
      · have hnot : x 0 ∉ B j := fun h => Set.disjoint_left.mp (hd hj) h hi
        simpa [hcount, hnot, Function.update_of_ne hj] using hx j
    · rintro ⟨i, hi⟩ j
      by_cases hq : q i = 0
      · simp [hq] at hi
      simp only [hq, ite_false, Set.mem_prod, hfst] at hi
      obtain ⟨hi, ht⟩ := hi
      have hj' := ht j
      rw [hcount]
      by_cases hj : j = i
      · subst j
        rw [ite_eq_left hi]
        rw [Function.update_self] at hj'
        omega
      · have hnot : x 0 ∉ B j := fun h => Set.disjoint_left.mp (hd hj) h hi
        simpa [hnot, Function.update_of_ne hj] using hj'
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => ν)
      (ν.prod (Measure.pi fun _ : Fin n => ν)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
  rw [hpre, ← Measure.map_apply hmp.measurable (MeasurableSet.iUnion hm), hmp.map_eq,
    measure_iUnion]
  · rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : q i = 0
    · simp [R, hi]
    · simp [R, hi, Measure.prod_prod]
  · intro i j hij
    change Disjoint (R i) (R j)
    by_cases hi : q i = 0
    · simp [R, hi]
    by_cases hj : q j = 0
    · simp [R, hj]
    simp only [R, hi, hj, ite_false]
    exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (hd hij) hx.1 hy.1
  · exact hm

private lemma poisson_partition_mass {ι : Type*} [Fintype ι] (ν : Measure M)
    [IsProbabilityMeasure ν] (r : ℝ≥0) {B : ι → Set M} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hu : ⋃ i, B i = univ) {n : ℕ} (q : ι → ℕ)
    (hq : ∑ i, q i = n) :
    poissonMeasure r {n} * (Measure.pi fun _ : Fin n => ν) (countEvent B q) =
      ∏ i, poissonMeasure (r * (ν (B i)).toNNReal) {q i} := by
  classical
  let rate : ι → ℝ≥0 := fun i => r * (ν (B i)).toNNReal
  have hr (i) : (rate i : ℝ≥0∞) = (r : ℝ≥0∞) * ν (B i) := by
    simp [rate, ENNReal.coe_toNNReal, measure_ne_top]
  change _ = ∏ i, poissonMeasure (rate i) {q i}
  induction n generalizing q with
  | zero =>
    have hz (i) : q i = 0 := (Finset.sum_eq_zero_iff.mp hq) i (Finset.mem_univ i)
    have he : countEvent (n := 0) B q = univ := by
      ext x
      simp [countEvent, sampleCount, hz]
    have hm : (∑ i, ν (B i)) = 1 := by
      simpa only [hu, measure_univ, tsum_fintype] using (measure_iUnion (μ := ν) hd hB).symm
    have hsum : ∑ i, rate i = r := by
      apply ENNReal.coe_injective
      simp only [ENNReal.ofNNReal_finsetSum, hr, ← Finset.mul_sum]
      rw [hm, mul_one]
    simp only [he, measure_univ, mul_one, hz, poissonMeasure_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _), ← Real.exp_sum,
      Finset.sum_neg_distrib, ← NNReal.coe_sum, hsum]
  | succ n ih =>
    apply (ENNReal.mul_right_inj (a := ((n + 1 : ℕ) : ℝ≥0∞)) (by positivity) (by simp)).mp
    have hqn : ((n + 1 : ℕ) : ℝ≥0∞) = ∑ i, (q i : ℝ≥0∞) := by
      rw [← Nat.cast_sum, hq]
    rw [← mul_assoc, singleton_poisson_succ, countEvent_succ ν hB hd hu,
      hqn, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : q i = 0
    · simp [hi]
    · rw [ite_eq_right hi]
      let q' := Function.update q i (q i - 1)
      have hq' : ∑ j, q' j = n := by
        rw [show (∑ j, q' j) = q i - 1 + ∑ j ∈ Finset.univ.erase i, q j by
          change (∑ j, Function.update q i (q i - 1) j) = _
          rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]]
        have hs := Finset.sum_erase_add Finset.univ q (Finset.mem_univ i)
        rw [hq] at hs
        omega
      have hqi : q i - 1 + 1 = q i := by omega
      calc
        _ = (rate i : ℝ≥0∞) * (poissonMeasure r {n} *
            (Measure.pi fun _ : Fin n => ν) (countEvent B q')) := by
          rw [hr]
          ring
        _ = _ := by
          rw [ih q' hq', Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i]
          have hprod :
              (∏ j ∈ ({i} : Finset ι)ᶜ, poissonMeasure (rate j) {q' j}) =
              ∏ j ∈ ({i} : Finset ι)ᶜ, poissonMeasure (rate j) {q j} := by
            apply Finset.prod_congr rfl
            intro j hj
            have hji : j ≠ i := by simpa only [Finset.mem_compl, Finset.mem_singleton] using hj
            rw [show q' j = q j from Function.update_of_ne hji _ _]
          rw [hprod, show q' i = q i - 1 by simp [q'], ← mul_assoc, ← mul_assoc,
            ← singleton_poisson_succ, hqi]

private abbrev Samples (M : Type*) := Σ n : ℕ, Fin n → M

private lemma measurable_sample_mk (n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun n => Fin n → M) n) := by
  apply Measurable.of_le_map
  exact iInf_le (fun n : ℕ =>
    (inferInstance : MeasurableSpace (Fin n → M)).map (@Sigma.mk ℕ (fun n => Fin n → M) n)) n

private lemma measurable_from_samples {Y : Type*} [MeasurableSpace Y] {f : Samples M → Y}
    (hf : ∀ n, Measurable (fun x : Fin n → M => f ⟨n, x⟩)) : Measurable f := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => hf n hs

private noncomputable def sampleLaw (ν : Measure M) (r : ℝ≥0) : Measure (Samples M) :=
  Measure.sum fun n : ℕ => poissonMeasure r {n} •
    (Measure.pi fun _ : Fin n => ν).map (Sigma.mk n)

private lemma sampleLaw_univ (ν : Measure M) [IsProbabilityMeasure ν] (r : ℝ≥0) :
    sampleLaw ν r univ = 1 := by
  rw [sampleLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_sample_mk _)
    MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
  have hd : Pairwise (fun i j : ℕ => Disjoint ({i} : Set ℕ) {j}) :=
    fun _ _ hij => Set.disjoint_singleton.2 hij
  rw [← measure_iUnion hd (fun _ => measurableSet_singleton _), iUnion_of_singleton, measure_univ]

private noncomputable def sampleMeasure (x : Samples M) : Measure M :=
  ∑ i : Fin x.1, Measure.dirac (x.2 i)

private lemma measurable_sampleMeasure : Measurable (sampleMeasure (M := M)) := by
  apply measurable_from_samples
  intro n
  change Measurable (fun x : Fin n → M => ∑ i, Measure.dirac (x i))
  exact Finset.measurable_sum _ fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i)

private lemma eval_sampleMeasure {A : Set M} (hA : MeasurableSet A) (x : Samples M) :
    sampleMeasure x A = (sampleCount A x.2 : ℝ≥0∞) := by
  classical
  rw [sampleMeasure, Measure.coe_finsetSum, Finset.sum_apply, sampleCount, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x.2 i ∈ A <;> simp [Measure.dirac_apply' _ hA, hi]

private noncomputable def sampleCounts {ι : Type*} (B : ι → Set M) (x : Samples M) (i : ι) :
    ℕ := sampleCount (B i) x.2

private lemma sampleCounts_law {ι : Type*} [Fintype ι] (ν : Measure M)
    [IsProbabilityMeasure ν] (r : ℝ≥0) {B : ι → Set M} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hu : ⋃ i, B i = univ) :
    (sampleLaw ν r).map (sampleCounts B) =
      Measure.pi (fun i => poissonMeasure (r * (ν (B i)).toNNReal)) := by
  classical
  have hm : Measurable (sampleCounts B) := measurable_pi_iff.mpr fun i =>
    measurable_from_samples fun _ => measurable_sampleCount (hB i)
  apply Measure.ext_iff_singleton.mpr
  intro q
  have he (n : ℕ) :
      (@Sigma.mk ℕ (fun n => Fin n → M) n) ⁻¹' (sampleCounts B ⁻¹' {q}) =
        countEvent B q := by
    ext x
    simp [sampleCounts, countEvent, funext_iff]
  rw [Measure.map_apply hm (measurableSet_singleton _), sampleLaw,
    Measure.sum_apply _ (hm (measurableSet_singleton _))]
  simp only [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_sample_mk _) (hm (measurableSet_singleton _)), he]
  let N := ∑ i, q i
  rw [tsum_eq_single N, ← Set.univ_pi_singleton, Measure.pi_pi]
  · exact poisson_partition_mass ν r hB hd hu q rfl
  · intro n hn
    have hz : countEvent (n := n) B q = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hn (countEvent_total hd hu hx).symm
    rw [hz, measure_empty, mul_zero]

private lemma measurable_sampleCounts {ι : Type*} {B : ι → Set M}
    (hB : ∀ i, MeasurableSet (B i)) : Measurable (sampleCounts B) :=
  measurable_pi_iff.mpr fun i => measurable_from_samples fun _ => measurable_sampleCount (hB i)

private lemma sampleLaw_eval {ι : Type*} [Fintype ι] (ν : Measure M) (r : ℝ≥0)
    {B : ι → Set M} (hB : ∀ i, MeasurableSet (B i))
    (hmap : (sampleLaw ν r).map (sampleCounts B) =
      Measure.pi (fun i => poissonMeasure (r * (ν (B i)).toNNReal))) (i : ι) :
    (sampleLaw ν r).map (fun x => sampleCounts B x i) =
      poissonMeasure (r * (ν (B i)).toNNReal) := by
  have hev : Measurable (fun x : ι → ℕ => x i) := measurable_pi_apply i
  calc
    _ = ((sampleLaw ν r).map (sampleCounts B)).map (fun x => x i) :=
      (Measure.map_map hev (measurable_sampleCounts hB)).symm
    _ = _ := by
      rw [hmap]
      exact (measurePreserving_eval (fun i => poissonMeasure (r * (ν (B i)).toNNReal)) i).map_eq

private lemma sampleLaw_marginal (ν : Measure M) [IsProbabilityMeasure ν]
    (r : ℝ≥0) {A : Set M} (hA : MeasurableSet A) :
    (sampleLaw ν r).map (fun x : Samples M => sampleCount A x.2) =
      poissonMeasure (r * (ν A).toNNReal) := by
  let B : Bool → Set M := fun b => if b then A else Aᶜ
  have hB (b) : MeasurableSet (B b) := by cases b <;> simp [B, hA, hA.compl]
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [B, disjoint_compl_right, disjoint_compl_left]
  have hu : ⋃ i, B i = univ := by
    ext x
    simp [B, Bool.exists_bool]
    exact (em (x ∈ A)).symm
  exact sampleLaw_eval ν r hB (sampleCounts_law ν r hB hd hu) true

private lemma sampleLaw_indep (ν : Measure M) [IsProbabilityMeasure ν]
    (r : ℝ≥0) {k : ℕ} (A : Fin k → Set M) (hA : ∀ i, MeasurableSet (A i))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    iIndepFun (fun i (x : Samples M) => sampleCount (A i) x.2) (sampleLaw ν r) := by
  let _ : IsProbabilityMeasure (sampleLaw ν r) := ⟨sampleLaw_univ ν r⟩
  let B : Option (Fin k) → Set M := fun i => i.elim (⋃ j, A j)ᶜ A
  have hB (i) : MeasurableSet (B i) := by
    cases i with
    | none => exact (MeasurableSet.iUnion hA).compl
    | some j => exact hA j
  have hdis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact disjoint_compl_left.mono_right (subset_iUnion A j)
    | some i =>
      cases j with
      | none => exact disjoint_compl_right.mono_left (subset_iUnion A i)
      | some j => exact hd i j (fun h => hij (congrArg some h))
  have hu : ⋃ i, B i = univ := by
    ext x
    simp [B, Option.exists, ← not_exists]
    exact (em (∃ i, x ∈ A i)).symm
  have hmap := sampleCounts_law ν r hB hdis hu
  have hind : iIndepFun (fun i x => sampleCounts B x i) (sampleLaw ν r) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i =>
      ((measurable_pi_apply i).comp (measurable_sampleCounts hB)).aemeasurable).mpr ?_
    change (sampleLaw ν r).map (sampleCounts B) =
      Measure.pi (fun i => (sampleLaw ν r).map fun x => sampleCounts B x i)
    simp_rw [sampleLaw_eval ν r hB hmap]
    exact hmap
  exact hind.precomp (Option.some_injective (Fin k))

private lemma sampleMeasure_counting (x : Samples M) {A : Set M} (hA : MeasurableSet A) :
    ∃ points : List M, (sampleMeasure x).restrict A = (points.map Measure.dirac).sum := by
  classical
  refine ⟨(List.ofFn x.2).filter fun a => a ∈ A, ?_⟩
  rw [sampleMeasure, ← Measure.sum_fintype, Measure.restrict_sum _ hA, Measure.sum_fintype]
  simp_rw [restrict_dirac' hA]
  rw [← List.sum_ofFn, List.ofFn_comp' x.2 (fun a => if a ∈ A then Measure.dirac a else 0)]
  generalize List.ofFn x.2 = l
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a ∈ A <;> simp [ha, ih]

private lemma poisson_zero : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_iff_singleton.mpr
  intro n
  cases n <;> simp [poissonMeasure_singleton]

/-- On one probability space, construct a finite-intensity Poisson random measure together with a
measurable finite-list witness. The list may contain repeated atoms and is almost surely empty
at zero intensity, as a consequence of the count law. -/
theorem exists_isPoissonRandomMeasure
    (η : Measure M) [IsFiniteMeasure η] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ξ : Ω → Measure M)
      (points : Ω → Σ k : ℕ, Fin k → M), Measurable points ∧
      IsPoissonRandomMeasure P ξ η ∧
      ∀ᵐ ω ∂P, ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i) := by
  classical
  by_cases hη : η = 0
  · subst η
    refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, inferInstance, fun _ => 0,
      fun _ => ⟨0, Fin.elim0⟩, measurable_const, ⟨measurable_const, ?_, ?_, ?_⟩, ?_⟩
    · exact fun _ _ _ => Filter.Eventually.of_forall fun _ => ⟨[], by simp⟩
    · intro A _ _
      simp [poisson_zero]
    · intro k _ _ _ _
      simp only [Measure.coe_zero, Pi.zero_apply, ENNReal.toNNReal_zero, Nat.floor_zero]
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro J S hS
      let E (i : Fin k) : Set PUnit := (fun _ => (0 : ℕ)) ⁻¹' S i
      have he (i) : E i = if (0 : ℕ) ∈ S i then univ else ∅ := by
        ext x
        by_cases hi : (0 : ℕ) ∈ S i <;> simp [E, hi]
      change Measure.dirac PUnit.unit (⋂ i ∈ J, E i) =
        ∏ i ∈ J, Measure.dirac PUnit.unit (E i)
      by_cases h : ∀ i ∈ J, (0 : ℕ) ∈ S i
      · have huniv (i) (hi : i ∈ J) : E i = univ := by rw [he, ite_eq_left (h i hi)]
        have hz : (⋂ i ∈ J, E i) = univ := by
          ext x
          simp only [mem_iInter, mem_univ, iff_true]
          intro i hi
          simp [huniv i hi]
        rw [hz, measure_univ, Finset.prod_congr rfl
          (fun i hi => show Measure.dirac PUnit.unit (E i) = (1 : ℝ≥0∞) by
            rw [huniv i hi, measure_univ])]
        simp
      · push Not at h
        obtain ⟨i, hi, hnot⟩ := h
        have hz : (⋂ j ∈ J, E j) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hx' := Set.mem_iInter.mp (Set.mem_iInter.mp hx i) hi
          simp [he, hnot] at hx'
        rw [hz, measure_empty]
        symm
        exact Finset.prod_eq_zero hi (by simp [he, hnot])
    · exact Filter.Eventually.of_forall fun _ => by simp
  let r := (η univ).toNNReal
  have hr : (r : ℝ≥0∞) = η univ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by
    rw [hr]
    exact mt Measure.measure_univ_eq_zero.mp hη
  let ν := (r : ℝ≥0∞)⁻¹ • η
  let _ : IsProbabilityMeasure ν := ⟨by
    change (r : ℝ≥0∞)⁻¹ * η univ = 1
    rw [← hr, ENNReal.inv_mul_cancel hr0 ENNReal.coe_ne_top]⟩
  have hrate (A : Set M) : r * (ν A).toNNReal = (η A).toNNReal := by
    apply ENNReal.coe_injective
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top ν A),
      ENNReal.coe_toNNReal (measure_ne_top η A)]
    exact ENNReal.mul_inv_cancel_left hr0 ENNReal.coe_ne_top
  let P := sampleLaw ν r
  let _ : IsProbabilityMeasure P := ⟨sampleLaw_univ ν r⟩
  have heval {A : Set M} (hA : MeasurableSet A) (x : Samples M) :
      ⌊ENNReal.toNNReal (sampleMeasure x A)⌋₊ = sampleCount A x.2 := by
    rw [eval_sampleMeasure hA, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  refine ⟨Samples M, inferInstance, P, inferInstance, sampleMeasure, id, measurable_id,
    ⟨measurable_sampleMeasure, ?_, ?_, ?_⟩, Filter.Eventually.of_forall fun _ => rfl⟩
  · intro A hA _
    exact Filter.Eventually.of_forall fun x => sampleMeasure_counting x hA
  · intro A hA _
    simp_rw [heval hA]
    rw [← hrate]
    exact sampleLaw_marginal ν r hA
  · intro k A hA _ hd
    simp_rw [fun i => heval (hA i)]
    exact sampleLaw_indep ν r A hA hd

end BGW.Probability
