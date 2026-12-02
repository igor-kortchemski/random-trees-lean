/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Tactic.Linter.Header
import Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
import Mathlib.Tactic.Linter.Style

public import BGW.Fragmentation.CodedTreeCuts
import Mathlib.Probability.Independence.InfinitePi

/-!
# Counting and independence lemmas for marked rains

These finite-count and threshold arguments adapt the corresponding proofs in
`SkeletonPoissonCuts` to the coherent slab construction.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace BGW.Fragmentation.MarkedPoissonCuts

open BGW.Probability

private lemma singleton_poisson_succ_aux (r : ℝ≥0) (n : ℕ) :
    (↑(n + 1) : ℝ≥0∞) * poissonMeasure r {n + 1} =
      (r : ℝ≥0∞) * poissonMeasure r {n} := by
  have hw (m : ℕ) :
      poissonMeasure r {m} = ENNReal.ofReal (Real.exp (-(r : ℝ))) *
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
private lemma lintegral_natCast_poisson (r : ℝ≥0) :
    ∫⁻ n, (n : ℝ≥0∞) ∂poissonMeasure r = (r : ℝ≥0∞) := by
  rw [poissonMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hterm (n : ℕ) : ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
      (n.factorial : ℝ)) * (n : ℝ≥0∞) = (n : ℝ≥0∞) * poissonMeasure r {n} := by
    rw [mul_comm, poissonMeasure_singleton]
  simp_rw [hterm]
  change (∑' n : ℕ, (n : ℝ≥0∞) * poissonMeasure r ({n} : Set ℕ)) = (r : ℝ≥0∞)
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  simp_rw [singleton_poisson_succ_aux]
  rw [ENNReal.tsum_mul_left]
  have hsum : (∑' n : ℕ, poissonMeasure r ({n} : Set ℕ)) = 1 := by
    rw [← measure_iUnion (fun _ _ hij => Set.disjoint_singleton.mpr hij)
      (fun _ => measurableSet_singleton _), Set.iUnion_of_singleton, measure_univ]
  rw [hsum, mul_one]
/-- Number of listed points in `A`, counting every repetition with its multiplicity. -/
noncomputable def listCount {M : Type*} (A : Set M) (points : List M) : ℕ := by
  classical
  exact (points.filter (fun x => decide (x ∈ A))).length
lemma list_dirac_mass {M : Type*} [MeasurableSpace M]
    (points : List M) {A : Set M} (hA : MeasurableSet A) :
    (points.map Measure.dirac).sum A = listCount A points := by
  classical
  induction points with
  | nil => simp [listCount]
  | cons a points ih =>
    by_cases ha : a ∈ A <;>
      simp [Measure.add_apply, Measure.dirac_apply' _ hA, ha, ih, listCount, Nat.cast_add, add_comm]
/-- Integer count on finite masses, with domain restricted to finite integers; infinite mass is
mapped to zero. -/
noncomputable def prmCount {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (A : Set M) : ℕ :=
  ⌊ENNReal.toNNReal (μ A)⌋₊
lemma ae_count_cast {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {ξ : Ω → Measure M} {A : Set M} (hA : MeasurableSet A)
    (hc : ∀ᵐ ω ∂P, ∃ L : List M, (ξ ω).restrict A = (L.map Measure.dirac).sum) :
    ∀ᵐ ω ∂P, (prmCount (ξ ω) A : ℝ≥0∞) = ξ ω A := by
  filter_upwards [hc] with ω hω
  obtain ⟨points, hpoints⟩ := hω
  have hmass := congrArg (fun μ : Measure M => μ A) hpoints
  rw [Measure.restrict_apply hA, Set.inter_self, list_dirac_mass _ hA] at hmass
  rw [prmCount, hmass]
  simp
lemma ae_natCount_cast {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) {A : Set M} (hA : MeasurableSet A)
    (hfin : η A < ⊤) : ∀ᵐ ω ∂P, (prmCount (ξ ω) A : ℝ≥0∞) = ξ ω A :=
  ae_count_cast hA (hξ.counting A hA hfin)
lemma lintegral_prm_mass {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) {A : Set M} (hA : MeasurableSet A)
    (hfin : η A < ⊤) :
    ∫⁻ ω, ξ ω A ∂P = ((η A).toNNReal : ℝ≥0∞) := by
  have hm : Measurable (fun ω => prmCount (ξ ω) A) :=
    Measurable.nat_floor ((Measure.measurable_coe hA).comp hξ.measurable).ennreal_toNNReal
  calc
    (∫⁻ ω, ξ ω A ∂P) = ∫⁻ ω, (prmCount (ξ ω) A : ℝ≥0∞) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_natCount_cast hξ hA hfin] with ω hω
      exact hω.symm
    _ = ∫⁻ n, (n : ℝ≥0∞) ∂P.map (fun ω => prmCount (ξ ω) A) := by
      rw [lintegral_map (measurable_from_nat : Measurable (fun n : ℕ => (n : ℝ≥0∞))) hm]
    _ = ∫⁻ n, (n : ℝ≥0∞) ∂poissonMeasure (η A).toNNReal := by
      rw [show P.map (fun ω => prmCount (ξ ω) A) =
        poissonMeasure (η A).toNNReal by exact hξ.poisson A hA hfin]
    _ = _ := by rw [lintegral_natCast_poisson, ENNReal.coe_toNNReal hfin.ne]

section FiniteLists

variable {M : Type*} [MeasurableSpace M]

lemma exists_list_dirac_sum_finset {ι : Type*} (s : Finset ι) (L : ι → List M) :
    ∃ points : List M, (points.map Measure.dirac).sum =
      ∑ i ∈ s, ((L i).map Measure.dirac).sum := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨[], by simp⟩
  | @insert a s ha ih =>
    obtain ⟨points, hpoints⟩ := ih
    refine ⟨L a ++ points, ?_⟩
    rw [Finset.sum_insert ha]
    simp [hpoints]

end FiniteLists

private lemma poissonMeasure_Iic_eq_sum (r : ℝ≥0) (q : ℕ) :
    poissonMeasure r (Iic q) = ∑ n ∈ Finset.range (q + 1), poissonMeasure r {n} := by
  have hset : Iic q = ⋃ n : Fin (q + 1), ({(n : ℕ)} : Set ℕ) := by
    ext n
    simp
  rw [hset, measure_iUnion]
  · rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun n => poissonMeasure r {n}) (q + 1)]
  · intro i j hij
    exact Set.disjoint_singleton.mpr (fun h => hij (Fin.ext h))
  · exact fun _ => measurableSet_singleton _
lemma tendsto_poissonMeasure_Iic (q : ℕ) (r : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => poissonMeasure r (Iic q)) (nhds r)
      (nhds (poissonMeasure r (Iic q))) := by
  simp_rw [poissonMeasure_Iic_eq_sum, poissonMeasure_singleton]
  apply tendsto_finsetSum
  intro n hn
  apply ENNReal.continuous_ofReal.continuousAt.comp
  fun_prop
section PrefixThresholdProduct
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
lemma measure_sum_range_Iic
    {k : ℕ} (f : ℕ → Fin k → W → ℕ)
    (hm : ∀ i j, Measurable (f i j))
    (hind : iIndepFun (fun (p : ℕ × Fin k) ω => f p.1 p.2 ω) μ)
    (J : Finset (Fin k)) (q : Fin k → ℕ) (n : ℕ) :
    μ (⋂ j ∈ J, (fun ω => ∑ i : Fin n, f i j ω) ⁻¹' Iic (q j)) =
      ∏ j ∈ J, μ ((fun ω => ∑ i : Fin n, f i j ω) ⁻¹' Iic (q j)) := by
  classical
  induction k generalizing n with
  | zero =>
    have hJ : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j => Fin.elim0 j
    subst J
    simp
  | succ k ih =>
    let F : Fin (k + 1) → W → ℕ := fun j ω => ∑ i : Fin n, f i j ω
    have ih' := ih (fun i j => f i j.succ) (fun i j => hm i j.succ)
      (hind.precomp (g := fun p : ℕ × Fin k => (p.1, p.2.succ)) (fun p r h => by
        cases p
        cases r
        simp_all))
    let S : Finset (ℕ × Fin (k + 1)) := Finset.range n ×ˢ {0}
    let T : Finset (ℕ × Fin (k + 1)) := Finset.range n ×ˢ (Finset.univ.erase 0)
    have hST : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro p hpS hpT
      have hp0 : p.2 = 0 := by simpa [S] using (Finset.mem_product.mp hpS).2
      have hpne : p.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hpT).2).1
      exact hpne hp0
    have hvec := hind.indepFun_finset S T hST (fun p => hm p.1 p.2)
    let g0 : (S → ℕ) → ℕ := fun v => ∑ i : Fin n,
      v ⟨(i, 0), by simp [S, i.isLt]⟩
    let gR : (T → ℕ) → Fin k → ℕ := fun v j => ∑ i : Fin n,
      v ⟨(i, j.succ), by simp [T, Fin.succ_ne_zero, i.isLt]⟩
    have hg0 : Measurable g0 := Finset.measurable_sum _ (fun i hi =>
      measurable_pi_apply (⟨(i, 0), by
        simp [S, i.isLt]⟩ : S))
    have hgR : Measurable gR := measurable_pi_iff.mpr fun j =>
      Finset.measurable_sum _ (fun i hi =>
        measurable_pi_apply (⟨(i, j.succ), by
          simp [T, Fin.succ_ne_zero, i.isLt]⟩ : T))
    have hhead : IndepFun (F 0) (fun ω (j : Fin k) => F j.succ ω) μ := by
      have hcomp := hvec.comp hg0 hgR
      exact hcomp
    by_cases h0 : 0 ∈ J
    · let K : Finset (Fin k) := J.preimage Fin.succ (Fin.succ_injective k).injOn
      have hK : K.image Fin.succ = J.erase 0 := by
        ext j
        constructor
        · intro hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, Finset.mem_preimage.mp hi⟩
        · intro hj
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          obtain ⟨i, rfl⟩ := (Fin.eq_zero_or_eq_succ j).resolve_left hj0
          exact Finset.mem_image.mpr ⟨i, Finset.mem_preimage.mpr
            (Finset.mem_erase.mp hj).2, rfl⟩
      have hJ : J = insert 0 (K.image Fin.succ) := by rw [hK, Finset.insert_erase h0]
      have hzero : 0 ∉ K.image Fin.succ := by simp
      have hrest := ih' K (fun j => q j.succ) n
      have hrestF : μ (⋂ j ∈ K, F j.succ ⁻¹' Iic (q j.succ)) =
          ∏ j ∈ K, μ (F j.succ ⁻¹' Iic (q j.succ)) := hrest
      have hset : (⋂ j ∈ K, F j.succ ⁻¹' Iic (q j.succ)) =
          (fun ω (j : Fin k) => F j.succ ω) ⁻¹' Set.pi (K : Set (Fin k))
            (fun j => Iic (q j.succ)) := by
        ext ω
        simp
      have hheadMeasure := hhead.measure_inter_preimage_eq_mul
        (Iic (q 0)) (Set.pi (K : Set (Fin k)) (fun j => Iic (q j.succ)))
        measurableSet_Iic (MeasurableSet.pi (Set.to_countable _) (fun j hj => measurableSet_Iic))
      rw [hJ, Finset.set_biInter_insert, Finset.prod_insert hzero,
        Finset.set_biInter_finset_image, Finset.prod_image (Fin.succ_injective k).injOn]
      change μ (F 0 ⁻¹' Iic (q 0) ∩ ⋂ j ∈ K, F j.succ ⁻¹' Iic (q j.succ)) = _
      rw [hset, hheadMeasure, ← hset, hrestF]
    · let K : Finset (Fin k) := J.preimage Fin.succ (Fin.succ_injective k).injOn
      have hK : K.image Fin.succ = J := by
        ext j
        constructor
        · intro hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_preimage.mp hi
        · intro hj
          have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
          obtain ⟨i, rfl⟩ := (Fin.eq_zero_or_eq_succ j).resolve_left hj0
          exact Finset.mem_image.mpr ⟨i, Finset.mem_preimage.mpr hj, rfl⟩
      rw [← hK, Finset.set_biInter_finset_image,
        Finset.prod_image (Fin.succ_injective k).injOn]
      exact ih' K (fun j => q j.succ) n
end PrefixThresholdProduct
lemma measure_threshold_limit {W ι : Type*} [MeasurableSpace W] {μ : Measure W}
    [IsFiniteMeasure μ] (J : Finset ι) (E : ι → Set W) (S : ℕ → ι → Set W)
    (hm : ∀ n j, MeasurableSet (S n j)) (ha : ∀ j, Antitone (fun n => S n j))
    (he : ∀ j, E j =ᵐ[μ] ⋂ n, S n j)
    (hj : (⋂ j ∈ J, E j) =ᵐ[μ] ⋂ n, ⋂ j ∈ J, S n j)
    (hp : ∀ n, μ (⋂ j ∈ J, S n j) = ∏ j ∈ J, μ (S n j)) :
    μ (⋂ j ∈ J, E j) = ∏ j ∈ J, μ (E j) := by
  have hsingle (U : ℕ → Set W) (hU : ∀ n, MeasurableSet (U n)) (hanti : Antitone U)
      (V : Set W) (hV : V =ᵐ[μ] ⋂ n, U n) :
      Tendsto (fun n => μ (U n)) atTop (nhds (μ V)) := by
    rw [measure_congr hV]
    exact tendsto_measure_iInter_atTop (fun n => (hU n).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
  have hleft := hsingle (fun n => ⋂ j ∈ J, S n j)
    (fun n => J.measurableSet_biInter fun j _ => hm n j)
    (fun _ _ hab _ hw => mem_iInter₂.mpr fun j hj' => ha j hab (mem_iInter₂.mp hw j hj')) _ hj
  have hright := ENNReal.tendsto_finsetProd_of_ne_top J
    (fun j _ => hsingle (fun n => S n j) (fun n => hm n j) (ha j) _ (he j))
    (fun j _ => measure_ne_top μ (E j))
  simp_rw [hp] at hleft
  exact tendsto_nhds_unique hleft hright
lemma indep_of_nat_thresholds {W ι : Type*} [MeasurableSpace W] {μ : Measure W}
    (F : ι → W → ℕ) (hm : ∀ j, Measurable (F j))
    (h : ∀ (J : Finset ι) (q : ι → ℕ), μ (⋂ j ∈ J, F j ⁻¹' Iic (q j)) =
      ∏ j ∈ J, μ (F j ⁻¹' Iic (q j))) : iIndepFun F μ := by
  classical
  rw [iIndepFun_iff_iIndep]
  let C (j : ι) : Set (Set W) := preimage (F j) '' range Iic
  refine iIndepSets.iIndep (fun j => (hm j).comap_le) C
    (fun j => isPiSystem_Iic.comap (F j)) (fun j => ?_) ?_
  · have hnat : Nat.instMeasurableSpace = borel ℕ := BorelSpace.measurable_eq
    rw [hnat, borel_eq_generateFrom_Iic, MeasurableSpace.comap_generateFrom]
  · rw [iIndepSets_iff]
    intro J E hE
    have hex (j : ι) : ∃ q : ℕ, j ∈ J → E j = F j ⁻¹' Iic q := by
      by_cases hj : j ∈ J
      · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hE j hj
        exact ⟨q, fun _ => hq.symm⟩
      · exact ⟨0, fun hj' => (hj hj').elim⟩
    choose q hq using hex
    rw [show (⋂ j ∈ J, E j) = ⋂ j ∈ J, F j ⁻¹' Iic (q j) by
      ext w; simp only [mem_iInter₂]; exact forall_congr' fun j => forall_congr' fun hj =>
        by rw [hq j hj], Finset.prod_congr rfl (fun j hj => congrArg μ (hq j hj))]
    exact h J q

end BGW.Fragmentation.MarkedPoissonCuts
