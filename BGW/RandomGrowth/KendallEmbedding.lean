/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.KendallConditionalPoisson
import all BGW.RandomGrowth.KendallEmbeddingAux
import all BGW.RandomGrowth.KendallEmbeddingAuxBirth

/-!
# Kendall's path embedding and stopped Yule reversal

The unit-rate Poisson process is represented by iid exponential-one gaps and the existing Yule
population counting function. Kendall's clock upgrades the Kendall cylinder identity to a
joint law for the terminal value and the whole time-changed path on `ℝ≥0`. The inverse time
change, with an independent exponential terminal value, reconstructs the Yule path law.

For stopped reversal, the same Poisson gaps and terminal value define the barred Yule process for
every `N`. Its `N`th jump is stopped and reversed with the left-continuous population where a local
weak crossing exists. The reversed jump times are the source times `σ_N(i)`, and the path is zero
after the final stopping time.

All definitions are totalized. Natural subtraction shifts the Poisson count and prevents
resurrection after extinction, while `yulePopulationLeft` uses the fallback `sInf ∅ = 0`. Process
interpretations require positive parameters and valid nonexplosive paths. Clock-derived values are
junk outside positive `lam,e` and nonnegative source times. At `lam ≤ 0`, the canonical Yule
holding law and its mapped process laws are zero, so their probability guarantees assume positive
rate.

Source: [Kortchemski2015], Proposition 1.4 and the subsequent coupling.
-/

@[expose] public section

namespace BGW.RandomGrowth

open MeasureTheory ProbabilityTheory
open BGW.Probability
open scoped ENNReal NNReal

noncomputable section

/-! ## Unit-rate Poisson paths and the Kendall process representation -/

/-- The canonical iid exponential-one gap law for a unit-rate Poisson process. -/
noncomputable def poissonGapLaw : ProbabilityMeasure (ℕ → ℝ) :=
  RealWalk.iidLaw ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩

/-- Independent unit-rate Poisson gaps and an independent exponential-one terminal value. -/
noncomputable def poissonYuleSourceLaw : Measure ((ℕ → ℝ) × ℝ) :=
  (poissonGapLaw : Measure (ℕ → ℝ)).prod (expMeasure 1)

/-- The combined Poisson-gap and terminal-value source is a probability measure. -/
theorem isProbabilityMeasure_poissonYuleSourceLaw :
    IsProbabilityMeasure poissonYuleSourceLaw := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  unfold poissonYuleSourceLaw
  infer_instance

/-- The unit-rate Poisson population encoded by the existing crossing count, shifted by one with
natural subtraction. Its process interpretation requires positive, nonexplosive gaps and
nonnegative time; the totalized raw count is zero when no crossing exists. -/
def poissonPopulation (π : ℕ → ℝ) (t : ℝ) : ℕ :=
  yulePopulation π t - 1

/-- Evaluation of the Poisson population is measurable. -/
theorem measurable_poissonPopulation (t : ℝ) :
    Measurable (fun π => poissonPopulation π t) := by
  exact (measurable_yulePopulation t).sub measurable_const

/-- The whole unit-rate Poisson path map is product-measurable. -/
theorem measurable_poissonPath :
    Measurable (fun π => fun t : ℝ≥0 => poissonPopulation π t) := by
  exact Measurable.of_eval fun t => measurable_poissonPopulation (t : ℝ)

/-- The product-measurable path law of a unit-rate Poisson process starting at zero. -/
noncomputable def poissonProcessLaw : Measure (ℝ≥0 → ℕ) :=
  (poissonGapLaw : Measure (ℕ → ℝ)).map
    (fun π => fun t : ℝ≥0 => poissonPopulation π t)

/-- The Poisson path law is a probability measure. -/
theorem isProbabilityMeasure_poissonProcessLaw :
    IsProbabilityMeasure poissonProcessLaw := by
  unfold poissonProcessLaw
  infer_instance

/-- Evaluation of a path at a finite vector of times is product-measurable. -/
theorem measurable_poissonProcessEval {k : ℕ} (t : Fin k → ℝ≥0) :
    Measurable (fun p : ℝ≥0 → ℕ => fun i => p (t i)) := by
  exact Measurable.of_eval fun _ => measurable_pi_apply _

/-- Positive strictly increasing evaluation times identify the Poisson arrival cylinders, including
the unique empty cylinder when `k = 0`. -/
theorem poissonProcessLaw_map_eval_eq_poissonCylinderLaw {k : ℕ}
    (t : Fin k → ℝ≥0) (htpos : ∀ i, 0 < t i) (htmono : StrictMono t) :
    poissonProcessLaw.map (fun p : ℝ≥0 → ℕ => fun i => p (t i)) =
      poissonCylinderLaw (fun i => (t i : ℝ)) := by
  classical
  have hlaw : (poissonGapLaw : Measure (ℕ → ℝ)) =
      KendallConditionalPoisson.iidExp := rfl
  have hgood : ∀ᵐ π ∂(poissonGapLaw : Measure (ℕ → ℝ)),
      (∀ i, 0 < π i) ∧ Filter.Tendsto (RealWalk.partialSum π) Filter.atTop Filter.atTop :=
    KendallEmbedding.ae_exp_goodGaps
  unfold poissonProcessLaw
  rw [Measure.map_map (measurable_poissonProcessEval t) measurable_poissonPath]
  have hcomp : ((fun p : ℝ≥0 → ℕ => fun i => p (t i)) ∘
      (fun π => fun u : ℝ≥0 => poissonPopulation π u)) =
      (fun π => fun i => poissonPopulation π (t i : ℝ)) := rfl
  rw [hcomp]
  apply Measure.ext_of_singleton
  intro q
  rw [Measure.map_apply (Measurable.of_eval fun i => measurable_poissonPopulation (t i : ℝ))
    (measurableSet_singleton q), poissonCylinderLaw_singleton]
  have hset : (fun π i => poissonPopulation π (t i : ℝ)) ⁻¹' {q} =
      {π | ∀ i, poissonPopulation π (t i : ℝ) = q i} := by
    ext π
    change (fun i => poissonPopulation π (t i : ℝ)) = q ↔ _
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [hset]
  by_cases hq : Monotone q
  · rw [ite_eq_left hq]
    have heq : {π | ∀ i, poissonPopulation π (t i : ℝ) = q i} =ᵐ[
        (poissonGapLaw : Measure (ℕ → ℝ))]
        {π | ∀ i, yulePopulation π (t i : ℝ) = q i + 1} := by
      filter_upwards [hgood] with π hπ
      apply propext
      apply forall_congr'
      intro i
      change yulePopulation π (t i : ℝ) - 1 = q i ↔ _
      have hone := KendallEmbedding.one_le_yulePopulation (t i).2 hπ.2
      exact tsub_eq_iff_eq_add_of_le hone
    rw [measure_congr heq, hlaw]
    simpa [poissonCylinderTimeGap, poissonCylinderCountGap] using
      KendallEmbedding.exp_yule_arrivalCylinder (fun i => (t i : ℝ)) q
        (fun i => (htpos i)) htmono hq
  · rw [ite_eq_right hq]
    refine (measure_congr (t := (∅ : Set (ℕ → ℝ))) ?_).trans measure_empty
    filter_upwards [hgood] with π hπ
    apply propext
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hval
    apply hq
    intro i j hij
    by_contra hle
    have hlt : q j < q i := Nat.lt_of_not_ge hle
    have hiY : yulePopulation π (t i : ℝ) = q i + 1 := by
      have hone := KendallEmbedding.one_le_yulePopulation (t i).2 hπ.2
      have hvali := hval i
      change yulePopulation π (t i : ℝ) - 1 = q i at hvali
      exact (tsub_eq_iff_eq_add_of_le hone).mp hvali
    have hjY : yulePopulation π (t j : ℝ) = q j + 1 := by
      have hone := KendallEmbedding.one_le_yulePopulation (t j).2 hπ.2
      have hvalj := hval j
      change yulePopulation π (t j : ℝ) - 1 = q j at hvalj
      exact (tsub_eq_iff_eq_add_of_le hone).mp hvalj
    have hi := (KendallEmbedding.yulePopulation_arrival_fiber hπ
      (t i : ℝ) (q i)).mp hiY
    have hj := (KendallEmbedding.yulePopulation_arrival_fiber hπ
      (t j : ℝ) (q j)).mp hjY
    have hJ : RealWalk.partialSum π (q j + 1) ≤ RealWalk.partialSum π (q i) :=
      (KendallEmbedding.strictMono_partialSum hπ.1).monotone (by omega)
    have htij : (t i : ℝ) ≤ (t j : ℝ) := by
      exact_mod_cast htmono.monotone hij
    exact (not_lt_of_ge htij) (hj.2.trans_le (hJ.trans hi.1))

/-- The unit-rate Poisson population at time zero has Dirac law at zero. -/
theorem poissonProcessLaw_map_eval_zero :
    poissonProcessLaw.map (fun p : ℝ≥0 → ℕ => p 0) = Measure.dirac 0 := by
  have hlaw : (poissonGapLaw : Measure (ℕ → ℝ)) =
      KendallConditionalPoisson.iidExp := rfl
  have hgood : ∀ᵐ π ∂(poissonGapLaw : Measure (ℕ → ℝ)),
      (∀ i, 0 < π i) ∧ Filter.Tendsto (RealWalk.partialSum π) Filter.atTop Filter.atTop := by
    rw [hlaw]
    exact KendallEmbedding.ae_exp_goodGaps
  unfold poissonProcessLaw
  rw [Measure.map_map (measurable_pi_apply 0) measurable_poissonPath]
  have hcomp : ((fun p : ℝ≥0 → ℕ => p 0) ∘
      (fun π => fun t : ℝ≥0 => poissonPopulation π t)) =
      (fun π => poissonPopulation π 0) := rfl
  rw [hcomp]
  have heq : (fun π => poissonPopulation π 0) =ᵐ[(poissonGapLaw : Measure (ℕ → ℝ))]
      (fun _ => 0) := by
    filter_upwards [hgood] with π hπ
    have hY : yulePopulation π 0 = 1 := by
      apply (yulePopulation_eq_iff
        (KendallEmbedding.strictMono_partialSum hπ.1).monotone (by omega)).2
      constructor
      · simp [RealWalk.partialSum]
      · simpa [RealWalk.partialSum] using hπ.1 0
    simp [poissonPopulation, hY]
  rw [Measure.map_congr heq]
  simp

/-- The inverse Kendall time change `P_{e * (exp (lam * t) - 1)} + 1`, using natural subtraction.
For `0 < lam`, `0 < e`, and a positive nonexplosive gap sequence this is the Yule population;
outside that domain the totalized value has no process interpretation. -/
def poissonTimeChangedYule (lam : ℝ) (π : ℕ → ℝ) (e : ℝ) (t : ℝ≥0) : ℕ :=
  poissonPopulation π (e * (Real.exp (lam * t) - 1)) + 1

/-- Each fixed-time inverse time change is measurable on the joint source. -/
theorem measurable_poissonTimeChangedYule (lam : ℝ) (t : ℝ≥0) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => poissonTimeChangedYule lam z.1 z.2 t) := by
  unfold poissonTimeChangedYule poissonPopulation
  exact ((KendallEmbedding.measurable_yulePopulation_comp Prod.fst
    (fun z => z.2 * (Real.exp (lam * (t : ℝ)) - 1))
    (fun n => (measurable_pi_apply n).comp measurable_fst) (by fun_prop)).sub
      measurable_const).add measurable_const

/-- The inverse time change is measurable as a whole path. -/
theorem measurable_poissonTimeChangedYulePath (lam : ℝ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ =>
      fun t : ℝ≥0 => poissonTimeChangedYule lam z.1 z.2 t) := by
  exact Measurable.of_eval fun t => measurable_poissonTimeChangedYule lam t

/-- The path law obtained by applying inverse Kendall time change to the independent source. -/
noncomputable def poissonTimeChangedYuleLaw (lam : ℝ) : Measure (ℝ≥0 → ℕ) :=
  poissonYuleSourceLaw.map (fun z =>
    fun t : ℝ≥0 => poissonTimeChangedYule lam z.1 z.2 t)

/-- The inverse-time-changed path law is a probability measure. -/
theorem isProbabilityMeasure_poissonTimeChangedYuleLaw (lam : ℝ) :
    IsProbabilityMeasure (poissonTimeChangedYuleLaw lam) := by
  let _ : IsProbabilityMeasure poissonYuleSourceLaw :=
    isProbabilityMeasure_poissonYuleSourceLaw
  unfold poissonTimeChangedYuleLaw
  infer_instance

/-- The product-measurable path law induced by the canonical Yule holding times. For `lam ≤ 0`
this law is zero because the holding law is zero. -/
noncomputable def yuleProcessLaw (lam : ℝ) : Measure (ℝ≥0 → ℕ) :=
  (yuleHoldingLaw lam).map (fun ω => fun t : ℝ≥0 => yulePopulation ω t)

/-- The canonical Yule holding times form a product-measurable path. -/
theorem measurable_yulePath :
    Measurable (fun ω : ℕ → ℝ => fun t : ℝ≥0 => yulePopulation ω t) := by
  exact Measurable.of_eval fun t => measurable_yulePopulation (t : ℝ)

/-- The canonical Yule process law is a probability measure at positive rate. -/
theorem isProbabilityMeasure_yuleProcessLaw (lam : ℝ) (hlam : 0 < lam) :
    IsProbabilityMeasure (yuleProcessLaw lam) := by
  let _ : IsProbabilityMeasure (yuleHoldingLaw lam) :=
    isProbabilityMeasure_yuleHoldingLaw lam hlam
  unfold yuleProcessLaw
  infer_instance

/-- The joint terminal-value and Kendall-time path is measurable. -/
theorem measurable_kendallTerminalPath (lam : ℝ) :
    Measurable (fun ω : ℕ → ℝ =>
      (yuleTerminalValue lam ω, fun t : ℝ≥0 =>
        kendallPopulation lam ω (yuleTerminalValue lam ω) t)) := by
  exact (measurable_yuleTerminalValue lam).prodMk
    (Measurable.of_eval fun t => (measurable_yuleTerminalValue lam).kendallPopulation lam (t : ℝ))

/-- Kendall's conditional theorem as a whole-path factorization. The terminal value is exponential
one and independent of the time-changed path, whose law is exactly `poissonProcessLaw`.
This upgrades [Kortchemski2015], Proposition 1.4 and the subsequent coupling. -/
theorem kendall_conditional_processLaw (lam : ℝ) (hlam : 0 < lam) :
    (yuleHoldingLaw lam).map (fun ω =>
        (yuleTerminalValue lam ω, fun t : ℝ≥0 =>
          kendallPopulation lam ω (yuleTerminalValue lam ω) t)) =
      (expMeasure 1).prod poissonProcessLaw := by
  let K : (ℕ → ℝ) → ℝ≥0 → ℕ := fun ω t =>
    kendallPopulation lam ω (yuleTerminalValue lam ω) t
  let H := yuleHoldingLaw lam
  let _ : IsProbabilityMeasure H := isProbabilityMeasure_yuleHoldingLaw lam hlam
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure poissonProcessLaw := isProbabilityMeasure_poissonProcessLaw
  change H.map (fun ω => (yuleTerminalValue lam ω, K ω)) =
    (expMeasure 1).prod poissonProcessLaw
  have hY0 : ∀ᵐ ω ∂H, K ω 0 = 0 := by
    filter_upwards [yule_strictMono_birthTimes lam hlam] with ω hω
    have hY : yulePopulation ω 0 = 1 := by
      apply (yulePopulation_eq_iff hω.monotone (by omega)).2
      refine ⟨by simp [RealWalk.partialSum], ?_⟩
      have hlt : (0 : ℝ) < RealWalk.partialSum ω 1 := by
        simpa [RealWalk.partialSum] using hω (Nat.lt_succ_self 0)
      exact hlt
    simp [K, kendallPopulation, kendallTime, hY]
  have hP0 : ∀ᵐ p ∂poissonProcessLaw, p 0 = 0 := by
    have hm : ∀ᵐ x ∂poissonProcessLaw.map (fun p : ℝ≥0 → ℕ => p 0), x = 0 := by
      rw [poissonProcessLaw_map_eval_zero]
      simp
    exact ae_of_ae_map (measurable_pi_apply (0 : ℝ≥0)).aemeasurable hm
  have hfin (I : Finset ℝ≥0) :
      H.map (fun ω => (yuleTerminalValue lam ω, I.restrict (K ω))) =
        (expMeasure 1).prod (poissonProcessLaw.map I.restrict) := by
    have hFI : Measurable (fun ω => (yuleTerminalValue lam ω, I.restrict (K ω))) :=
      (measurable_yuleTerminalValue lam).prodMk (Measurable.of_eval fun i =>
        (measurable_yuleTerminalValue lam).kendallPopulation lam (i : ℝ))
    apply KendallEmbedding.measure_ext_prod_singleton_right
    intro B hB q
    have hset : (fun ω => (yuleTerminalValue lam ω, I.restrict (K ω))) ⁻¹'
        (B ×ˢ {q}) = {ω | yuleTerminalValue lam ω ∈ B ∧ I.restrict (K ω) = q} := by
      ext ω
      simp
    rw [Measure.map_apply hFI (hB.prod (measurableSet_singleton q)), hset,
      Measure.prod_prod, Measure.map_apply (Finset.measurable_restrict I)
        (measurableSet_singleton q)]
    let t (i : Fin (I.erase 0).card) :
        ℝ := KendallEmbedding.eraseZeroTime I i
    let r := KendallEmbedding.eraseZeroRestrict I q
    have htposNN : ∀ i, 0 < KendallEmbedding.eraseZeroTime I i := by
      intro i
      exact pos_iff_ne_zero.mpr (Finset.ne_of_mem_erase
        ((I.erase 0).orderIsoOfFin rfl i).2)
    have htmonoNN : StrictMono (KendallEmbedding.eraseZeroTime I) := by
      intro i j hij
      exact ((I.erase 0).orderIsoOfFin rfl).strictMono hij
    have htpos : ∀ i, 0 < t i := by
      intro i
      exact_mod_cast htposNN i
    have htmono : StrictMono t := by
      intro i j hij
      exact_mod_cast htmonoNN hij
    have hqr : {p : Fin (I.erase 0).card → ℕ | ∀ i, p i = r i} = {r} := by
      ext p
      exact ⟨fun hp => funext hp, fun hp => congrFun hp⟩
    have hcylP : poissonProcessLaw
        {p | ∀ i, p (KendallEmbedding.eraseZeroTime I i) = r i} =
          poissonCylinderLaw t {r} := by
      rw [← poissonProcessLaw_map_eval_eq_poissonCylinderLaw
        (KendallEmbedding.eraseZeroTime I) htposNN htmonoNN]
      rw [Measure.map_apply (measurable_poissonProcessEval _) (measurableSet_singleton r)]
      congr 1
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => funext h, fun h i => congrFun h i⟩
    by_cases hz : 0 ∈ I
    · by_cases hq : q ⟨0, hz⟩ = 0
      · have hzero : ∀ hI : 0 ∈ I, q ⟨0, hI⟩ = 0 := by
          intro hI
          have hi : (⟨0, hI⟩ : I) = ⟨0, hz⟩ := Subtype.ext rfl
          simpa only [hi] using hq
        have hcond := yuleHoldingLaw_kendall_cylinder lam hlam t htpos htmono
          (fun i => r i + 1) (fun i => Nat.succ_le_succ (Nat.zero_le _)) B hB
        simp only [Nat.add_sub_cancel, hqr] at hcond
        change H {ω | yuleTerminalValue lam ω ∈ B ∧ ∀ i, K ω
          (KendallEmbedding.eraseZeroTime I i) = r i} =
            (expMeasure 1) B * poissonCylinderLaw t {r} at hcond
        have hsource : {ω | yuleTerminalValue lam ω ∈ B ∧ I.restrict (K ω) = q} =
            {ω | yuleTerminalValue lam ω ∈ B} ∩ I.restrict ∘ K ⁻¹' {q} := rfl
        rw [hsource, KendallEmbedding.measure_inter_source_restrict_singleton_of_zero
          K hY0 I q hzero]
        change H {ω | yuleTerminalValue lam ω ∈ B ∧ ∀ i, K ω
          (KendallEmbedding.eraseZeroTime I i) = r i} = _
        rw [hcond, KendallEmbedding.measure_restrict_singleton_of_zero hP0 I q hzero,
          hcylP]
      · have hnull : H {ω | yuleTerminalValue lam ω ∈ B ∧ I.restrict (K ω) = q} = 0 := by
          refine (measure_congr (t := (∅ : Set (ℕ → ℝ))) ?_).trans measure_empty
          filter_upwards [hY0] with ω hω
          apply propext
          simp only [Set.mem_empty_iff_false, iff_false]
          intro h
          exact hq ((congrFun h.2 ⟨0, hz⟩).symm.trans hω)
        rw [hnull, KendallEmbedding.measure_restrict_singleton_zero hP0 I hz q hq,
          mul_zero]
    · have hzero : ∀ hI : 0 ∈ I, q ⟨0, hI⟩ = 0 := fun hI => (hz hI).elim
      have hcond := yuleHoldingLaw_kendall_cylinder lam hlam t htpos htmono
        (fun i => r i + 1) (fun i => Nat.succ_le_succ (Nat.zero_le _)) B hB
      simp only [Nat.add_sub_cancel, hqr] at hcond
      change H {ω | yuleTerminalValue lam ω ∈ B ∧ ∀ i, K ω
        (KendallEmbedding.eraseZeroTime I i) = r i} =
          (expMeasure 1) B * poissonCylinderLaw t {r} at hcond
      have hsource : {ω | yuleTerminalValue lam ω ∈ B ∧ I.restrict (K ω) = q} =
          {ω | yuleTerminalValue lam ω ∈ B} ∩ I.restrict ∘ K ⁻¹' {q} := rfl
      rw [hsource, KendallEmbedding.measure_inter_source_restrict_singleton_of_zero
        K hY0 I q hzero]
      change H {ω | yuleTerminalValue lam ω ∈ B ∧ ∀ i, K ω
        (KendallEmbedding.eraseZeroTime I i) = r i} = _
      rw [hcond, KendallEmbedding.measure_restrict_singleton_of_zero hP0 I q hzero,
        hcylP]
  apply Measure.ext_of_generateFrom_of_iUnion
    (Set.image2 (· ×ˢ ·) {B : Set ℝ | MeasurableSet B}
      (measurableCylinders fun _ : ℝ≥0 => ℕ)) (fun _ => Set.univ)
    ((generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet
      generateFrom_measurableCylinders isCountablySpanning_measurableSet ⟨fun _ => Set.univ,
        fun _ => univ_mem_measurableCylinders _, by
          apply Set.iUnion_eq_univ_iff.mpr
          intro x
          exact ⟨0, Set.mem_univ x⟩⟩).symm)
    (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_measurableCylinders)
  · ext x
    constructor
    · intro hx
      trivial
    · intro hx
      exact Set.mem_iUnion.mpr ⟨0, hx⟩
  · intro n
    refine ⟨Set.univ, ?_, Set.univ, univ_mem_measurableCylinders _, Set.univ_prod_univ⟩
    change MeasurableSet (Set.univ : Set ℝ)
    exact MeasurableSet.univ
  · intro n
    exact measure_ne_top _ _
  · rintro _ ⟨B, hB, A, hA, rfl⟩
    change MeasurableSet B at hB
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders A).mp hA
    let R : ℝ × (ℝ≥0 → ℕ) → ℝ × (I → ℕ) := fun z => (z.1, I.restrict z.2)
    have hR : Measurable R := measurable_fst.prodMk
      ((Finset.measurable_restrict I).comp measurable_snd)
    have hreindex : (H.map (fun ω => (yuleTerminalValue lam ω, K ω))).map R =
        (expMeasure 1).prod (poissonProcessLaw.map I.restrict) := by
      rw [Measure.map_map hR (measurable_kendallTerminalPath lam)]
      exact hfin I
    have hrect : B ×ˢ cylinder I S = R ⁻¹' (B ×ˢ S) := by
      ext z
      rfl
    change (H.map (fun ω => (yuleTerminalValue lam ω, K ω))) (B ×ˢ cylinder I S) =
      ((expMeasure 1).prod poissonProcessLaw) (B ×ˢ cylinder I S)
    rw [hrect, ← Measure.map_apply hR (hB.prod hS), hreindex, Measure.prod_prod]
    rw [← hrect, Measure.prod_prod, Measure.map_apply (Finset.measurable_restrict I) hS]
    rfl

/-- [Kortchemski2015], Proposition 1.4 and the subsequent coupling: an independent exponential
terminal value and inverse Kendall time change reconstruct the Yule path law. -/
theorem poissonTimeChangedYuleLaw_eq_yuleProcessLaw (lam : ℝ) (hlam : 0 < lam) :
    poissonTimeChangedYuleLaw lam = yuleProcessLaw lam := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  let F : (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun ω => (yuleTerminalValue lam ω,
    fun n => yuleTerminalValue lam ω * (Real.exp (lam * RealWalk.partialSum ω n) - 1))
  let Φ : (ℕ → ℝ) × ℝ → ℝ × (ℕ → ℝ) := fun z => (z.2, RealWalk.partialSum z.1)
  let R := KendallEmbedding.inverseBirthPath lam
  have hF : Measurable F := (measurable_yuleTerminalValue lam).prodMk
    (Measurable.of_eval fun n => (measurable_yuleTerminalValue lam).mul
      (((RealWalk.measurable_partialSum n).const_mul lam).exp.sub_const 1))
  have hΦ : Measurable Φ := measurable_snd.prodMk
    ((Measurable.of_eval RealWalk.measurable_partialSum).comp measurable_fst)
  have hR : Measurable R := KendallEmbedding.measurable_inverseBirthPath lam
  have hjoint : (yuleHoldingLaw lam).map F = poissonYuleSourceLaw.map Φ :=
    KendallEmbedding.terminal_birth_source_eq lam hlam
  have hgood : ∀ᵐ z ∂poissonYuleSourceLaw,
      (∀ i, 0 < z.1 i) ∧ Filter.Tendsto (RealWalk.partialSum z.1)
        Filter.atTop Filter.atTop := by
    exact (measurePreserving_fst (μ := (poissonGapLaw : Measure (ℕ → ℝ)))
      (ν := expMeasure 1)).quasiMeasurePreserving.ae (by
        change ∀ᵐ π ∂(poissonGapLaw : Measure (ℕ → ℝ)),
          (∀ i, 0 < π i) ∧ Filter.Tendsto (RealWalk.partialSum π)
            Filter.atTop Filter.atTop
        rw [show (poissonGapLaw : Measure (ℕ → ℝ)) =
          KendallConditionalPoisson.iidExp from rfl]
        exact KendallEmbedding.ae_exp_goodGaps)
  have he : ∀ᵐ z ∂poissonYuleSourceLaw, 0 < z.2 :=
    (measurePreserving_snd (μ := (poissonGapLaw : Measure (ℕ → ℝ)))
      (ν := expMeasure 1)).quasiMeasurePreserving.ae KendallEmbedding.ae_exp_one_pos
  have hsource : ∀ᵐ z ∂poissonYuleSourceLaw,
      (fun t : ℝ≥0 => poissonTimeChangedYule lam z.1 z.2 t) = R (Φ z) := by
    filter_upwards [hgood, he] with z hz hez
    funext t
    have hu : 0 ≤ z.2 * (Real.exp (lam * (t : ℝ)) - 1) :=
      mul_nonneg hez.le (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le t.2)))
    change yulePopulation z.1 (z.2 * (Real.exp (lam * (t : ℝ)) - 1)) - 1 + 1 =
      yulePopulation z.1 (z.2 * (Real.exp (lam * (t : ℝ)) - 1))
    exact Nat.sub_add_cancel (KendallEmbedding.one_le_yulePopulation hu hz.2)
  have hE : ∀ᵐ ω ∂yuleHoldingLaw lam, 0 < yuleTerminalValue lam ω := by
    rw [← ae_map_iff (measurable_yuleTerminalValue lam).aemeasurable measurableSet_Ioi,
      yuleHoldingLaw_map_yuleTerminalValue lam hlam]
    exact KendallEmbedding.ae_exp_one_pos
  have hyule : ∀ᵐ ω ∂yuleHoldingLaw lam,
      R (F ω) = (fun t : ℝ≥0 => yulePopulation ω (t : ℝ)) := by
    filter_upwards [hE] with ω heω
    exact KendallEmbedding.inverseBirthPath_transformed lam hlam ω heω
  unfold poissonTimeChangedYuleLaw yuleProcessLaw
  calc
    _ = poissonYuleSourceLaw.map (R ∘ Φ) := Measure.map_congr hsource
    _ = (poissonYuleSourceLaw.map Φ).map R := (Measure.map_map hR hΦ).symm
    _ = ((yuleHoldingLaw lam).map F).map R := by rw [hjoint]
    _ = (yuleHoldingLaw lam).map (R ∘ F) := Measure.map_map hR hF
    _ = _ := Measure.map_congr hyule

/-- Almost surely, normalization of the inverse-time-changed path recovers the independently
sampled exponential terminal value `z.2`. -/
theorem ae_tendsto_poissonTimeChangedYule_terminal (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ z ∂poissonYuleSourceLaw,
      Filter.Tendsto
        (fun t : ℝ≥0 => Real.exp (-lam * (t : ℝ)) *
          (poissonTimeChangedYule lam z.1 z.2 t : ℝ))
        Filter.atTop (nhds z.2) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  let R := KendallEmbedding.inverseBirthPath lam
  let Φ : (ℕ → ℝ) × ℝ → ℝ × (ℕ → ℝ) := fun z => (z.2, RealWalk.partialSum z.1)
  have hlim : ∀ᵐ z ∂poissonYuleSourceLaw, Filter.Tendsto
      (fun t : ℝ≥0 => Real.exp (-lam * (t : ℝ)) * ((R (Φ z)) t : ℝ))
      Filter.atTop (nhds z.2) := by
    exact KendallEmbedding.ae_tendsto_inverseBirthPath_terminal lam hlam
  have hgood : ∀ᵐ z ∂poissonYuleSourceLaw,
      (∀ i, 0 < z.1 i) ∧ Filter.Tendsto (RealWalk.partialSum z.1)
        Filter.atTop Filter.atTop := by
    exact (measurePreserving_fst (μ := (poissonGapLaw : Measure (ℕ → ℝ)))
      (ν := expMeasure 1)).quasiMeasurePreserving.ae (by
        change ∀ᵐ π ∂(poissonGapLaw : Measure (ℕ → ℝ)),
          (∀ i, 0 < π i) ∧ Filter.Tendsto (RealWalk.partialSum π)
            Filter.atTop Filter.atTop
        rw [show (poissonGapLaw : Measure (ℕ → ℝ)) =
          KendallConditionalPoisson.iidExp from rfl]
        exact KendallEmbedding.ae_exp_goodGaps)
  have he : ∀ᵐ z ∂poissonYuleSourceLaw, 0 < z.2 :=
    (measurePreserving_snd (μ := (poissonGapLaw : Measure (ℕ → ℝ)))
      (ν := expMeasure 1)).quasiMeasurePreserving.ae KendallEmbedding.ae_exp_one_pos
  filter_upwards [hlim, hgood, he] with z hz hgz hez
  have hpath : (fun t : ℝ≥0 => poissonTimeChangedYule lam z.1 z.2 t) = R (Φ z) := by
    funext t
    have hu : 0 ≤ z.2 * (Real.exp (lam * (t : ℝ)) - 1) :=
      mul_nonneg hez.le (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le t.2)))
    change yulePopulation z.1 (z.2 * (Real.exp (lam * (t : ℝ)) - 1)) - 1 + 1 =
      yulePopulation z.1 (z.2 * (Real.exp (lam * (t : ℝ)) - 1))
    exact Nat.sub_add_cancel (KendallEmbedding.one_le_yulePopulation hu hgz.2)
  have hfun : (fun t : ℝ≥0 => Real.exp (-lam * (t : ℝ)) *
      (poissonTimeChangedYule lam z.1 z.2 t : ℝ)) =
      (fun t : ℝ≥0 => Real.exp (-lam * (t : ℝ)) * ((R (Φ z)) t : ℝ)) := by
    funext t
    rw [congrFun hpath t]
  rw [hfun]
  exact hz

/-! ## Left limits and reversal at the `N`th barred-Yule jump -/

/-- The weak-crossing population count. On a strictly increasing birth-time path with a local weak
crossing, this agrees with the left limit `Y_{t-}`. The no-crossing fallback is `sInf ∅ = 0`, and
the value is zero at every nonpositive time. -/
noncomputable def yulePopulationLeft (π : ℕ → ℝ) (t : ℝ) : ℕ :=
  sInf {n : ℕ | t ≤ RealWalk.partialSum π n}

/-- The weak-crossing count is measurable in the gap sequence. -/
theorem measurable_yulePopulationLeft (t : ℝ) :
    Measurable (fun π => yulePopulationLeft π t) := by
  exact KendallEmbedding.measurable_weakPopulation_comp id
    (fun _ => t) (fun n => measurable_pi_apply n) measurable_const

/-- The left population at a nonpositive time is zero, including at the left of time zero. -/
theorem yulePopulationLeft_nonpos (π : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    yulePopulationLeft π t = 0 := by
  apply Nat.sInf_eq_zero.mpr
  exact Or.inl (by simpa [RealWalk.partialSum] using ht)

/-- Under strict increase and one weak crossing at a positive time, the strict-crossing population
converges from the left to the weak-crossing population; global nonexplosion is not required. -/
theorem tendsto_yulePopulation_nhdsLT (π : ℕ → ℝ)
    (hπ : StrictMono (RealWalk.partialSum π)) {t : ℝ} (ht : 0 < t)
    (hcross : ∃ n, t ≤ RealWalk.partialSum π n) :
    Filter.Tendsto (yulePopulation π) (nhdsWithin t (Set.Iio t))
      (nhds (yulePopulationLeft π t)) := by
  let J := RealWalk.partialSum π
  let m := yulePopulationLeft π t
  have hne : {n : ℕ | t ≤ J n}.Nonempty := hcross
  have hm : t ≤ J m := Nat.sInf_mem hne
  have hmpos : 0 < m := by
    by_contra hnot
    have hm0 : m = 0 := by omega
    have ht0 : t ≤ 0 := by simpa [hm0, J, RealWalk.partialSum] using hm
    exact (not_le_of_gt ht) ht0
  have hprev : J (m - 1) < t := by
    have hnot : m - 1 ∉ {n : ℕ | t ≤ J n} :=
      Nat.notMem_of_lt_sInf (show m - 1 < m by omega)
    exact lt_of_not_ge hnot
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT hprev] with s hs
  have hpop : yulePopulation π s = m := by
    apply (yulePopulation_eq_iff hπ.monotone hmpos).2
    exact ⟨hs.1.le, hs.2.trans_le hm⟩
  exact hpop.symm

/-- The integer shift of the weak-crossing count. On a strictly increasing birth-time path with a
local weak crossing, this is the Poisson left limit. Casting before subtraction preserves `P_{0-} =
-1`, which natural subtraction would erase. -/
def poissonPopulationLeft (π : ℕ → ℝ) (t : ℝ) : ℤ :=
  (yulePopulationLeft π t : ℤ) - 1

/-- The source convention `P_{0-} = -1`, for every gap sequence. -/
theorem poissonPopulationLeft_zero (π : ℕ → ℝ) :
    poissonPopulationLeft π 0 = -1 := by
  simp [poissonPopulationLeft, yulePopulationLeft_nonpos]

/-- Adding one to the integer Poisson left limit returns the natural Yule left count. -/
theorem poissonPopulationLeft_add_one (π : ℕ → ℝ) (t : ℝ) :
    poissonPopulationLeft π t + 1 = (yulePopulationLeft π t : ℤ) := by
  simp [poissonPopulationLeft]

/-- The source time `σ_N(i)`: the gap between the `N`th and `(N-i)`th barred-Poisson jumps after
Kendall's clock. At `i = 0` this is zero; at `i = N` it is the full stopping time. Natural
subtraction saturates `i > N` to that same final time. The clock interpretation requires positive
`lam,e` and nonnegative birth times; all other inputs have totalized junk values. -/
def yuleReverseJumpTime (lam : ℝ) (π : ℕ → ℝ) (e : ℝ) (N i : ℕ) : ℝ :=
  kendallTime lam e (RealWalk.partialSum π N) -
    kendallTime lam e (RealWalk.partialSum π (N - i))

/-- The zeroth reversed jump occurs at time zero. -/
theorem yuleReverseJumpTime_zero (lam : ℝ) (π : ℕ → ℝ) (e : ℝ) (N : ℕ) :
    yuleReverseJumpTime lam π e N 0 = 0 := by
  simp [yuleReverseJumpTime]

/-- The last reversed jump occurs at the `N`th barred-Yule stopping time. -/
theorem yuleReverseJumpTime_last (lam : ℝ) (π : ℕ → ℝ) (e : ℝ) (N : ℕ) :
    yuleReverseJumpTime lam π e N N =
      kendallTime lam e (RealWalk.partialSum π N) := by
  simp [yuleReverseJumpTime, kendallTime, RealWalk.partialSum]

/-- Reversed jump times are nonnegative for positive parameters and increasing birth times. -/
theorem yuleReverseJumpTime_nonneg (lam e : ℝ) (hlam : 0 < lam) (he : 0 < e)
    (π : ℕ → ℝ) (hπ : Monotone (RealWalk.partialSum π)) {N i : ℕ} :
    0 ≤ yuleReverseJumpTime lam π e N i := by
  unfold yuleReverseJumpTime kendallTime
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_right _ hlam.le
  have hle := hπ (Nat.sub_le N i)
  have hnonneg : 0 ≤ RealWalk.partialSum π (N - i) := by
    simpa [RealWalk.partialSum] using hπ (Nat.zero_le (N - i))
  have hlarge : 0 ≤ RealWalk.partialSum π N := hnonneg.trans hle
  apply (Real.log_le_log_iff (by positivity) (by positivity)).2
  gcongr

/-- The barred Yule path reversed at its `N`th jump, extended by zero after the stopping time. The
same `π` and `e` are used for every `N`, and weak crossing implements every reversed
left limit. This process interpretation requires positive `lam,e` and a valid nonexplosive gap
path; outside that domain the totalized definition has no probabilistic meaning. -/
def yuleReverseStopped (lam : ℝ) (π : ℕ → ℝ) (e : ℝ) (N : ℕ) (t : ℝ≥0) : ℕ :=
  yulePopulationLeft π
    (e * (Real.exp (lam *
      (kendallTime lam e (RealWalk.partialSum π N) - t)) - 1))

/-- The stopped reversal is the integer Poisson left population plus one, unconditionally on all
totalized inputs. -/
theorem yuleReverseStopped_eq (lam e : ℝ) (π : ℕ → ℝ) (N : ℕ) (t : ℝ≥0) :
    (yuleReverseStopped lam π e N t : ℤ) =
      poissonPopulationLeft π
        (e * (Real.exp (lam *
          (kendallTime lam e (RealWalk.partialSum π N) - t)) - 1)) + 1 := by
  simp [yuleReverseStopped, poissonPopulationLeft]

/-- Each fixed-time stopped reversal is measurable on the joint source. -/
theorem measurable_yuleReverseStopped (lam : ℝ) (N : ℕ) (t : ℝ≥0) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => yuleReverseStopped lam z.1 z.2 N t) := by
  have hK : Measurable fun z : (ℕ → ℝ) × ℝ =>
      kendallTime lam z.2 (RealWalk.partialSum z.1 N) :=
    (measurable_kendallTime_joint lam).comp
      (measurable_snd.prodMk ((RealWalk.measurable_partialSum N).comp measurable_fst))
  exact KendallEmbedding.measurable_weakPopulation_comp Prod.fst
    (fun z => z.2 * (Real.exp (lam *
      (kendallTime lam z.2 (RealWalk.partialSum z.1 N) - (t : ℝ))) - 1))
    (fun n => (measurable_pi_apply n).comp measurable_fst) (by fun_prop)

/-- The stopped reversal is measurable as a whole path. -/
theorem measurable_yuleReverseStoppedPath (lam : ℝ) (N : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ =>
      fun t : ℝ≥0 => yuleReverseStopped lam z.1 z.2 N t) := by
  exact Measurable.of_eval fun t => measurable_yuleReverseStopped lam N t

/-- The law of the `N`th-jump stopped reversal on the common barred-Yule source. -/
noncomputable def yuleReverseStoppedLaw (lam : ℝ) (N : ℕ) : Measure (ℝ≥0 → ℕ) :=
  poissonYuleSourceLaw.map (fun z =>
    fun t : ℝ≥0 => yuleReverseStopped lam z.1 z.2 N t)

/-- The stopped-reversal path law is a probability measure. -/
theorem isProbabilityMeasure_yuleReverseStoppedLaw (lam : ℝ) (N : ℕ) :
    IsProbabilityMeasure (yuleReverseStoppedLaw lam N) := by
  let _ : IsProbabilityMeasure poissonYuleSourceLaw :=
    isProbabilityMeasure_poissonYuleSourceLaw
  unfold yuleReverseStoppedLaw
  infer_instance

/-- At source time `σ_N(i)`, the reversed path has the left-limit value `N - i`. The premise `_hi`
fixes the source index range where this natural subtraction is the population. In particular, for
`N = 1`, `i = 0` and `i = 1` give the required endpoint values one and zero. -/
@[nolint unusedArguments]
theorem yuleReverseStopped_at_jump (lam e : ℝ) (hlam : 0 < lam) (he : 0 < e)
    (π : ℕ → ℝ) (hπ : StrictMono (RealWalk.partialSum π)) {N i : ℕ} (_hi : i ≤ N) :
    yuleReverseStopped lam π e N
      ⟨yuleReverseJumpTime lam π e N i,
        yuleReverseJumpTime_nonneg lam e hlam he π hπ.monotone⟩ = N - i := by
  change yulePopulationLeft π (e * (Real.exp (lam *
    (kendallTime lam e (RealWalk.partialSum π N) -
      yuleReverseJumpTime lam π e N i)) - 1)) = N - i
  have htime : kendallTime lam e (RealWalk.partialSum π N) -
      yuleReverseJumpTime lam π e N i =
      kendallTime lam e (RealWalk.partialSum π (N - i)) := by
    unfold yuleReverseJumpTime
    ring
  rw [htime, KendallEmbedding.kendallTime_exp lam e
    (RealWalk.partialSum π (N - i)) hlam he]
  · unfold yulePopulationLeft
    exact KendallEmbedding.weakCrossing_sInf_eq hπ (N - i)
  · simpa [RealWalk.partialSum] using hπ.monotone (Nat.zero_le (N - i))

/-- After the `N`th barred-Yule jump the reversed path stays zero. -/
theorem yuleReverseStopped_beyond_stop (lam e : ℝ) (hlam : 0 < lam) (he : 0 < e)
    (π : ℕ → ℝ) (N : ℕ) {t : ℝ≥0}
    (ht : kendallTime lam e (RealWalk.partialSum π N) ≤ t) :
    yuleReverseStopped lam π e N t = 0 := by
  apply yulePopulationLeft_nonpos
  have htime : kendallTime lam e (RealWalk.partialSum π N) - (t : ℝ) ≤ 0 := sub_nonpos.mpr ht
  exact mul_nonpos_of_nonneg_of_nonpos he.le
    (sub_nonpos.mpr ((Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.le htime))))

/-- The first `N` gaps in reverse order; dummy unit gaps after `N` totalize the tail. This private
helper's `< N` and `≥ N` equations remain proof-local. -/
private def yuleReversedGaps (π : ℕ → ℝ) (N i : ℕ) : ℝ :=
  if i < N then π (N - 1 - i) else 1

/-- A pure-death count whose first `N` holding times have rates `lam * N, …, lam * 1` under the
positive-rate Yule holding law on valid nonexplosive gap paths. Natural subtraction prevents
resurrection after extinction, and the population is identically zero at `N = 0`. The body is not
exposed because its reversed-gap helper is private. -/
@[no_expose]
def yulePureDeathPopulation (π : ℕ → ℝ) (N : ℕ) (t : ℝ≥0) : ℕ :=
  N + 1 - yulePopulation (yuleReversedGaps π N) t

/-- Each fixed-time pure-death population is measurable. -/
theorem measurable_yulePureDeathPopulation (N : ℕ) (t : ℝ≥0) :
    Measurable (fun π => yulePureDeathPopulation π N t) := by
  apply Measurable.sub measurable_const
  exact (measurable_yulePopulation (t : ℝ)).comp (Measurable.of_eval fun i => by
    unfold yuleReversedGaps
    split_ifs <;> fun_prop)

/-- The pure-death population is measurable as a whole path. -/
theorem measurable_yulePureDeathPath (N : ℕ) :
    Measurable (fun π => fun t : ℝ≥0 => yulePureDeathPopulation π N t) := by
  exact Measurable.of_eval fun t => measurable_yulePureDeathPopulation N t

/-- The pure-death path law induced by reversing the first `N` canonical Yule holding times. It has
the stated process interpretation at positive rate and is the zero measure for `lam ≤ 0`. -/
noncomputable def yulePureDeathLaw (lam : ℝ) (N : ℕ) : Measure (ℝ≥0 → ℕ) :=
  (yuleHoldingLaw lam).map (fun π =>
    fun t : ℝ≥0 => yulePureDeathPopulation π N t)

/-- The pure-death path law is a probability measure at positive rate. -/
theorem isProbabilityMeasure_yulePureDeathLaw (lam : ℝ) (hlam : 0 < lam) (N : ℕ) :
    IsProbabilityMeasure (yulePureDeathLaw lam N) := by
  let _ : IsProbabilityMeasure (yuleHoldingLaw lam) :=
    isProbabilityMeasure_yuleHoldingLaw lam hlam
  unfold yulePureDeathLaw
  infer_instance

/-- Positivity of the first `N` original gaps gives initial pure-death population `N`; the premise
is vacuous at `N = 0`, when the first dummy gap is one. -/
theorem yulePureDeathPopulation_zero (π : ℕ → ℝ) (N : ℕ)
    (hπ : ∀ i < N, 0 < π i) :
    yulePureDeathPopulation π N 0 = N := by
  have hrev : ∀ i, 0 < yuleReversedGaps π N i := by
    intro i
    unfold yuleReversedGaps
    split_ifs with hi
    · exact hπ _ (by omega)
    · exact one_pos
  have hY : yulePopulation (yuleReversedGaps π N) 0 = 1 := by
    apply (yulePopulation_eq_iff (KendallEmbedding.strictMono_partialSum hrev).monotone
      (by omega)).2
    constructor
    · simp [RealWalk.partialSum]
    · simpa [RealWalk.partialSum] using hrev 0
  simp [yulePureDeathPopulation, hY]

/-- Under monotone original partial sums, the pure-death population is zero at and after the total
of the first `N` gaps, including equality at extinction. This fences off the dummy unit tail. -/
theorem yulePureDeathPopulation_eq_zero_of_ge (π : ℕ → ℝ) (N : ℕ)
    (hπ : Monotone (RealWalk.partialSum π)) {t : ℝ≥0}
    (ht : RealWalk.partialSum π N ≤ (t : ℝ)) :
    yulePureDeathPopulation π N t = 0 := by
  have hgap (j : ℕ) : 0 ≤ π j := by
    have hj := hπ (Nat.le_succ j)
    rw [RealWalk.partialSum, RealWalk.partialSum, Finset.sum_range_succ] at hj
    linarith
  have hrev : ∀ i, 0 ≤ yuleReversedGaps π N i := by
    intro i
    unfold yuleReversedGaps
    split_ifs with hi
    · exact hgap _
    · exact zero_le_one
  have hmono := KendallEmbedding.monotone_partialSum hrev
  have hsum : RealWalk.partialSum (yuleReversedGaps π N) N =
      RealWalk.partialSum π N := by
    unfold RealWalk.partialSum
    rw [← Finset.sum_range_reflect π N]
    apply Finset.sum_congr rfl
    intro i hi
    simp [yuleReversedGaps, Finset.mem_range.mp hi]
  have htail (m : ℕ) :
      RealWalk.blockSum (yuleReversedGaps π N) N m = (m : ℝ) := by
    unfold RealWalk.blockSum
    rw [show (∑ j ∈ Finset.range m, yuleReversedGaps π N (N + j)) =
        ∑ _j ∈ Finset.range m, (1 : ℝ) by
      apply Finset.sum_congr rfl
      intro j _
      rw [yuleReversedGaps, ite_eq_right]
      omega]
    simp
  have hdiv : Filter.Tendsto (RealWalk.partialSum (yuleReversedGaps π N))
      Filter.atTop Filter.atTop := by
    apply (Filter.tendsto_atTop_atTop_iff_of_monotone hmono).2
    intro B
    obtain ⟨m, hm⟩ := exists_nat_ge (B - RealWalk.partialSum π N)
    refine ⟨N + m, ?_⟩
    rw [RealWalk.partialSum_add, htail, hsum]
    linarith
  have hbound (n : ℕ) (hn : n ≤ N) :
      RealWalk.partialSum (yuleReversedGaps π N) n ≤ (t : ℝ) :=
    ((hmono hn).trans_eq hsum).trans ht
  have hY : N + 1 ≤ yulePopulation (yuleReversedGaps π N) (t : ℝ) := by
    by_contra hnot
    have hlt : yulePopulation (yuleReversedGaps π N) (t : ℝ) < N + 1 :=
      Nat.lt_of_not_ge hnot
    obtain ⟨n, hn⟩ := (hdiv.eventually_gt_atTop (t : ℝ)).exists
    have hmem := Nat.sInf_mem (show {n : ℕ |
      (t : ℝ) < RealWalk.partialSum (yuleReversedGaps π N) n}.Nonempty from ⟨n, hn⟩)
    exact (not_lt_of_ge (hbound _ (Nat.le_of_lt_succ hlt))) hmem
  exact Nat.sub_eq_zero_of_le hY

/-- The stopped reversed barred-Yule path has the law of the pure-death chain with successive rates
`lam * N, …, lam * 1`. This is the process-level form of the stopped reversal assertion in
[Kortchemski2015], Proposition 1.4 and the subsequent coupling. -/
theorem yule_reverseStopped_processLaw (lam : ℝ) (hlam : 0 < lam) (N : ℕ) :
    yuleReverseStoppedLaw lam N = yulePureDeathLaw lam N := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  let F : (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun ω => (yuleTerminalValue lam ω,
    fun n => yuleTerminalValue lam ω * (Real.exp (lam * RealWalk.partialSum ω n) - 1))
  let Φ : (ℕ → ℝ) × ℝ → ℝ × (ℕ → ℝ) := fun z => (z.2, RealWalk.partialSum z.1)
  let R := KendallEmbedding.reversedBirthPath lam N
  have hF : Measurable F := (measurable_yuleTerminalValue lam).prodMk
    (Measurable.of_eval fun n => (measurable_yuleTerminalValue lam).mul
      (((RealWalk.measurable_partialSum n).const_mul lam).exp.sub_const 1))
  have hΦ : Measurable Φ := measurable_snd.prodMk
    ((Measurable.of_eval RealWalk.measurable_partialSum).comp measurable_fst)
  have hR : Measurable R := KendallEmbedding.measurable_reversedBirthPath lam N
  have hjoint : (yuleHoldingLaw lam).map F = poissonYuleSourceLaw.map Φ :=
    KendallEmbedding.terminal_birth_source_eq lam hlam
  have hsource : ∀ᵐ z ∂poissonYuleSourceLaw,
      (fun t : ℝ≥0 => yuleReverseStopped lam z.1 z.2 N t) = R (Φ z) :=
    Filter.Eventually.of_forall fun z => rfl
  have hE : ∀ᵐ ω ∂yuleHoldingLaw lam, 0 < yuleTerminalValue lam ω := by
    rw [← ae_map_iff (measurable_yuleTerminalValue lam).aemeasurable measurableSet_Ioi,
      yuleHoldingLaw_map_yuleTerminalValue lam hlam]
    exact KendallEmbedding.ae_exp_one_pos
  have hyule : ∀ᵐ ω ∂yuleHoldingLaw lam,
      R (F ω) = (fun t : ℝ≥0 => yulePureDeathPopulation ω N t) := by
    filter_upwards [hE, yule_strictMono_birthTimes lam hlam] with ω heω hω
    calc
      R (F ω) = (fun t : ℝ≥0 => KendallEmbedding.weakPopulation ω
          (RealWalk.partialSum ω N - (t : ℝ))) :=
        KendallEmbedding.reversedBirthPath_transformed lam hlam ω hω heω N
      _ = (fun t : ℝ≥0 => N + 1 -
          yulePopulation (KendallEmbedding.reverseGaps ω N) t) := by
        funext t
        exact KendallEmbedding.weakPopulation_reverse hω N t
      _ = _ := rfl
  unfold yuleReverseStoppedLaw yulePureDeathLaw
  calc
    _ = poissonYuleSourceLaw.map (R ∘ Φ) := Measure.map_congr hsource
    _ = (poissonYuleSourceLaw.map Φ).map R := (Measure.map_map hR hΦ).symm
    _ = ((yuleHoldingLaw lam).map F).map R := by rw [hjoint]
    _ = (yuleHoldingLaw lam).map (R ∘ F) := Measure.map_map hR hF
    _ = _ := Measure.map_congr hyule

end

end BGW.RandomGrowth
