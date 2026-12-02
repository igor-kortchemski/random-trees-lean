/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryField
public import BGW.BranchingRandomWalk.CriticalUndershoot
public import BGW.BranchingRandomWalk.CriticalUndershootMapAux
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# First-negative line expectations (general block)

Generation many-to-one, exponential tilting, and the first-entrance decomposition identify the
Bochner expectation of a nonnegative weight summed on a first-negative line with an undershoot
expectation. The real totalized sum is handled through the extended-nonnegative sum's `toReal`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.NermanRatiosAux

open BGW.LocallyFinite BGW.BranchingRandomWalk

private theorem lintegral_pathIntensity_tilt_aux
    (R : Measure Reproduction) [IsProbabilityMeasure R] (t : ℝ)
    (ht : exponentialIntensity R t = 1) (n : ℕ) {F : (Fin n → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ y, F y ∂pathIntensity R n) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-t * ∑ i, y i)) * F y
        ∂Measure.pi (fun _ : Fin n => tiltedStepLaw R t) := by
  let ν := tiltedStepLaw R t
  let : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one R ht
  have hstep {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ y, f y ∂intensity R) =
        ∫⁻ y, ENNReal.ofReal (Real.exp (-t * y)) * f y ∂ν := by
    rw [show ν = weightedIntensity R t from
      tiltedStepLaw_of_exponentialIntensity_eq_one R ht, weightedIntensity,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    apply lintegral_congr
    intro y
    simp only [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  change _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-t * ∑ i, y i)) * F y
    ∂Measure.pi (fun _ : Fin n => ν)
  induction n with
  | zero =>
    rw [pathIntensity_zero, Measure.pi_of_empty (fun _ : Fin 0 => ν) Fin.elim0]
    simp
  | succ n ih =>
    have hpi : Measure.pi (fun _ : Fin (n + 1) => ν) =
        (ν.prod (Measure.pi fun _ : Fin n => ν)).map (fun p => Fin.cons p.1 p.2) := by
      have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm.map_eq
      simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using h.symm
    rw [pathIntensity_succ, hpi, lintegral_map hF (by fun_prop),
      lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop),
      lintegral_prod _ (by fun_prop), hstep (by fun_prop)]
    apply lintegral_congr
    intro y
    have hm : Measurable (fun z : Fin n → ℝ => F (Fin.cons y z)) := by fun_prop
    rw [ih hm, ← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr
    intro z
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, Fin.sum_cons]
    congr 3
    ring

private def inc (ω : ReproductionField) (n : ℕ) (u : Address) : Fin n → ℝ :=
  if h : u.length = n then fun i => increments ω u (Fin.cast h.symm i) else 0

private theorem inc_eq_incrementsOfMem (ω : ReproductionField) {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) : inc ω n u = incrementsOfMem ω hu := by
  have hn := ((mem_generation (tree ω) n u).mp hu).2
  simp only [inc, dite_eq_left hn]
  funext i
  rfl

private theorem measurable_inc (n : ℕ) (u : Address) :
    Measurable (fun ω : ReproductionField => inc ω n u) := by
  classical
  by_cases hu : u.length = n
  · simp only [inc, dite_eq_left hu]
    exact measurable_pi_iff.mpr fun i => measurable_increments u (Fin.cast hu.symm i)
  · simp only [inc, dite_eq_right hu]
    exact measurable_const

private def entrancePath {n : ℕ} (y : Fin n → ℝ) : Prop :=
  (∀ k : Fin n, 0 ≤ pathPositions 0 y k.castSucc) ∧ pathPositions 0 y (Fin.last n) < 0

private theorem measurableSet_entrancePath (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | entrancePath y} := by
  have hfirst : MeasurableSet {y : Fin n → ℝ |
      ∀ k : Fin n, 0 ≤ pathPositions 0 y k.castSucc} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const
      ((measurable_pi_apply k.castSucc).comp (measurable_pathPositions 0 n))
  have hlast : MeasurableSet {y : Fin n → ℝ | pathPositions 0 y (Fin.last n) < 0} :=
    measurableSet_lt ((measurable_pi_apply (Fin.last n)).comp
      (measurable_pathPositions 0 n)) measurable_const
  exact hfirst.inter hlast

private def pathTerm (f : ℝ → ℝ) {n : ℕ} (y : Fin n → ℝ) : ℝ≥0∞ :=
  {y | entrancePath y}.indicator
    (fun y => ENNReal.ofReal (f (pathPositions 0 y (Fin.last n)))) y

private theorem measurable_pathTerm (f : ℝ → ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (pathTerm f (n := n)) := by
  apply Measurable.indicator _ (measurableSet_entrancePath n)
  exact hf.ennreal_ofReal.comp ((measurable_pi_apply (Fin.last n)).comp
    (measurable_pathPositions 0 n))

/-- A first strict lower exit below `x`; `0` is the initial negative stopping line. -/
def rawLine (x : ℝ) (ω : ReproductionField) : Set Address :=
  {u | Present (tree ω) u ∧
    (∀ k < u.length, x ≤ position 0 ω (u.take k)) ∧ position 0 ω u < x}

private theorem rawLine_iff_entrancePath (ω : ReproductionField) (u : Address) :
    u ∈ rawLine 0 ω ↔ Present (tree ω) u ∧ entrancePath (increments ω u) := by
  have hlast : position 0 ω u = pathPositions 0 (increments ω u) (Fin.last u.length) := by
    simpa using position_take_eq_pathPositions 0 ω u (Fin.last u.length)
  constructor
  · rintro ⟨hpresent, hanc, hneg⟩
    refine ⟨hpresent, ?_, hlast ▸ hneg⟩
    intro k
    have hp := position_take_eq_pathPositions 0 ω u k.castSucc
    rw [← hp]
    exact hanc k.val k.isLt
  · rintro ⟨hpresent, hanc, hneg⟩
    refine ⟨hpresent, ?_, hlast.symm ▸ hneg⟩
    intro k hk
    have hp := position_take_eq_pathPositions 0 ω u (Fin.castSucc ⟨k, hk⟩)
    change position 0 ω (u.take k) = _ at hp
    rw [hp]
    exact hanc ⟨k, hk⟩

private theorem pathPosition_prefixVec (n : ℕ) (ξ : ℕ → ℝ) (k : Fin (n + 1)) :
    pathPositions 0 (BGW.Probability.RealWalk.prefixVec n ξ) k =
      walkPositions 0 ξ k.val := by
  induction k using Fin.induction with
  | zero => simp [pathPositions, walkPositions, BGW.Probability.RealWalk.partialSum]
  | succ k ih =>
    rw [pathPositions, Fin.partialSum_succ]
    simp only [Fin.val_succ]
    change 0 + (Fin.partialSum (BGW.Probability.RealWalk.prefixVec n ξ) k.castSucc +
      ξ k.val) = walkPositions 0 ξ (k.val + 1)
    change 0 + Fin.partialSum (BGW.Probability.RealWalk.prefixVec n ξ) k.castSucc =
      walkPositions 0 ξ k.val at ih
    rw [walkPositions_succ, ← add_assoc, ih]

private theorem entrancePath_prefixVec (n : ℕ) (ξ : ℕ → ℝ) :
    entrancePath (BGW.Probability.RealWalk.prefixVec (n + 1) ξ) ↔
      ξ ∈ criticalAuxEntrance 0 n := by
  rw [mem_criticalAuxEntrance_iff]
  constructor
  · rintro ⟨hanc, hneg⟩
    constructor
    · intro k hk
      have h := hanc ⟨k, Nat.lt_succ_of_le hk⟩
      rw [pathPosition_prefixVec] at h
      exact h
    · have h := hneg
      rw [pathPosition_prefixVec] at h
      exact h
  · rintro ⟨hanc, hneg⟩
    constructor
    · intro k
      rw [pathPosition_prefixVec]
      exact hanc k.val (Nat.le_of_lt_succ k.isLt)
    · rw [pathPosition_prefixVec]
      exact hneg

private theorem inc_length (ω : ReproductionField) (u : Address) :
    inc ω u.length u = increments ω u := by
  simp only [inc, dite_eq_left]
  rfl

private theorem position_eq_last_inc (ω : ReproductionField) (n : ℕ) (u : Address)
    (hu : u.length = n) : position 0 ω u = pathPositions 0 (inc ω n u) (Fin.last n) := by
  subst n
  rw [inc_length]
  simpa using position_take_eq_pathPositions 0 ω u (Fin.last u.length)

private def fieldGen (Line : ReproductionField → Set Address) (f : ℝ → ℝ) (n : ℕ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, {u | u ∈ Line ω ∧ u.length = n}.indicator
    (fun u => ENNReal.ofReal (f (position 0 ω u))) u

private theorem fieldGen_eq_generation (Line : ReproductionField → Set Address)
    (hLine : ∀ ω, Line ω = rawLine 0 ω) (f : ℝ → ℝ) (n : ℕ) (ω : ReproductionField) :
    fieldGen Line f n ω = (generation (tree ω) n).attach.sum
      (fun u => pathTerm f (incrementsOfMem ω u.property)) := by
  classical
  have hsets : {u | u ∈ Line ω ∧ u.length = n} =
      {u | u ∈ generation (tree ω) n ∧ entrancePath (inc ω n u)} := by
    ext u
    by_cases hu : u.length = n
    · subst n
      have hgen : u ∈ generation (tree ω) u.length ↔ Present (tree ω) u := by
        rw [mem_generation]
        simp
      simp only [Set.mem_ofPred_eq, hLine, rawLine_iff_entrancePath,
        inc_length, hgen, and_true]
    · have hnotgen : u ∉ generation (tree ω) n := by
        intro hg
        exact hu ((mem_generation (tree ω) n u).mp hg).2
      simp [hu, hnotgen]
  unfold fieldGen
  rw [hsets]
  calc
    _ = ∑ u ∈ generation (tree ω) n, pathTerm f (inc ω n u) := by
      rw [sum_eq_tsum_indicator]
      apply tsum_congr
      intro u
      by_cases hu : u ∈ generation (tree ω) n
      · by_cases he : entrancePath (inc ω n u)
        · have hmem : u ∈ {u | u ∈ generation (tree ω) n ∧ entrancePath (inc ω n u)} :=
            ⟨hu, he⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hu]
          unfold pathTerm
          rw [Set.indicator_of_mem (show inc ω n u ∈ {y | entrancePath y} from he)]
          exact congrArg (fun x => ENNReal.ofReal (f x))
            (position_eq_last_inc ω n u ((mem_generation (tree ω) n u).mp hu).2)
        · have hmem : u ∉ {u | u ∈ generation (tree ω) n ∧ entrancePath (inc ω n u)} :=
            fun h => he h.2
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hu]
          unfold pathTerm
          rw [Set.indicator_of_notMem (show inc ω n u ∉ {y | entrancePath y} from he)]
      · simp [Set.indicator, hu]
    _ = (generation (tree ω) n).attach.sum
        (fun u => pathTerm f (inc ω n u.val)) :=
      (Finset.sum_attach (generation (tree ω) n) (fun u => pathTerm f (inc ω n u))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [inc_eq_incrementsOfMem ω u.property]

private theorem measurableSet_fieldGen_index (Line : ReproductionField → Set Address)
    (hLine : ∀ ω, Line ω = rawLine 0 ω) (n : ℕ) (u : Address) :
    MeasurableSet {ω : ReproductionField | u ∈ Line ω ∧ u.length = n} := by
  have hp : MeasurableSet {ω : ReproductionField | Present (tree ω) u} :=
    (measurableSet_present u).preimage measurable_tree
  have ha : MeasurableSet {ω : ReproductionField |
      ∀ k < u.length, 0 ≤ position 0 ω (u.take k)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_position 0 (u.take k))
  have hn : MeasurableSet {ω : ReproductionField | position 0 ω u < 0} :=
    measurableSet_lt (measurable_position 0 u) measurable_const
  have hl : MeasurableSet {ω : ReproductionField | u.length = n} := by
    by_cases h : u.length = n <;> simp [h]
  convert hp.inter (ha.inter hn) |>.inter hl using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hLine, rawLine]

private theorem measurable_fieldGen (Line : ReproductionField → Set Address)
    (hLine : ∀ ω, Line ω = rawLine 0 ω) (f : ℝ → ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (fieldGen Line f n) := by
  apply Measurable.tsum
  intro u
  exact (hf.ennreal_ofReal.comp (measurable_position 0 u)).indicator
    (measurableSet_fieldGen_index Line hLine n u)

private def fieldTotal (Line : ReproductionField → Set Address) (f : ℝ → ℝ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, (Line ω).indicator (fun u => ENNReal.ofReal (f (position 0 ω u))) u

private theorem fieldTotal_eq_tsum_fieldGen (Line : ReproductionField → Set Address)
    (f : ℝ → ℝ) (ω : ReproductionField) :
    fieldTotal Line f ω = ∑' n, fieldGen Line f n ω := by
  unfold fieldTotal fieldGen
  rw [← ENNReal.tsum_fiberwise
    (fun u : Address => (Line ω).indicator
      (fun u => ENNReal.ofReal (f (position 0 ω u))) u) List.length]
  apply tsum_congr
  intro n
  rw [tsum_subtype (List.length ⁻¹' {n})]
  apply tsum_congr
  intro u
  by_cases hu : u.length = n
  · subst n
    by_cases hmem : u ∈ Line ω <;> simp [Set.indicator, hmem]
  · simp [Set.indicator, hu]

private def walkTerm (f : ℝ → ℝ) (t : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : ℝ≥0∞ :=
  match n with
  | 0 => 0
  | n + 1 => (criticalAuxEntrance 0 n).indicator (fun ξ => ENNReal.ofReal
      (f (walkPositions 0 ξ (n + 1)) * Real.exp (-t * walkPositions 0 ξ (n + 1)))) ξ

private theorem measurable_walkTerm (f : ℝ → ℝ) (hf : Measurable f) (t : ℝ) (n : ℕ) :
    Measurable (walkTerm f t n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    apply Measurable.indicator _ (measurableSet_criticalAuxEntrance 0 n)
    exact ((hf.comp (measurable_walkPositions 0 (n + 1))).mul
      (Real.measurable_exp.comp (measurable_const.mul
        (measurable_walkPositions 0 (n + 1))))).ennreal_ofReal

private theorem fieldGen_lintegral_eq_walkTerm
    (R : Measure Reproduction) [IsProbabilityMeasure R] (t : ℝ)
    (ht : exponentialIntensity R t = 1) (Line : ReproductionField → Set Address)
    (hLine : ∀ ω, Line ω = rawLine 0 ω) (f : ℝ → ℝ) (hf : Measurable f) (n : ℕ) :
    (∫⁻ ω, fieldGen Line f (n + 1) ω ∂fieldLaw R) =
      ∫⁻ ξ, walkTerm f t (n + 1) ξ
        ∂Measure.infinitePi (fun _ : ℕ => tiltedStepLaw R t) := by
  let _ : IsProbabilityMeasure (tiltedStepLaw R t) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one R ht
  simp_rw [fieldGen_eq_generation Line hLine]
  rw [
    lintegral_sum_generation R (n + 1) (measurable_pathTerm f hf (n + 1)),
    lintegral_pathIntensity_tilt_aux R t ht (n + 1) (measurable_pathTerm f hf (n + 1))]
  let νp : ProbabilityMeasure ℝ := ⟨tiltedStepLaw R t, inferInstance⟩
  have hmap : Measure.map (BGW.Probability.RealWalk.prefixVec (n + 1))
      (Measure.infinitePi fun _ : ℕ => tiltedStepLaw R t) =
        Measure.pi (fun _ : Fin (n + 1) => tiltedStepLaw R t) := by
    change Measure.map (BGW.Probability.RealWalk.prefixVec (n + 1))
      (Measure.infinitePi fun _ : ℕ => (νp : Measure ℝ)) =
        Measure.pi (fun _ => (νp : Measure ℝ))
    simpa only [BGW.Probability.RealWalk.coe_iidLaw] using
      BGW.Probability.RealWalk.iidLaw_map_prefix νp (n + 1)
  have hmeas : Measurable (fun y : Fin (n + 1) → ℝ =>
      ENNReal.ofReal (Real.exp (-t * ∑ i, y i)) * pathTerm f y) :=
    (Real.measurable_exp.ennreal_ofReal.comp (by fun_prop)).mul
      (measurable_pathTerm f hf (n + 1))
  calc
    _ = ∫⁻ y, (fun y : Fin (n + 1) → ℝ =>
        ENNReal.ofReal (Real.exp (-t * ∑ i, y i)) * pathTerm f y) y
        ∂Measure.map (BGW.Probability.RealWalk.prefixVec (n + 1))
          (Measure.infinitePi fun _ : ℕ => tiltedStepLaw R t) :=
      congrArg (fun μ => ∫⁻ y, (fun y : Fin (n + 1) → ℝ =>
        ENNReal.ofReal (Real.exp (-t * ∑ i, y i)) * pathTerm f y) y ∂μ) hmap.symm
    _ = _ := by
      rw [lintegral_map hmeas (BGW.Probability.RealWalk.measurable_prefixVec (n + 1))]
      apply lintegral_congr
      intro ξ
      have hp := pathPosition_prefixVec (n + 1) ξ (Fin.last (n + 1))
      by_cases he : entrancePath (BGW.Probability.RealWalk.prefixVec (n + 1) ξ)
      · have he' : ξ ∈ criticalAuxEntrance 0 n := (entrancePath_prefixVec n ξ).mp he
        simp only [walkTerm, pathTerm, Set.indicator_of_mem he']
        simp only [Set.indicator, Set.mem_ofPred_eq, he, ite_true]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), hp]
        congr 1
        rw [show (∑ i, BGW.Probability.RealWalk.prefixVec (n + 1) ξ i) =
          BGW.Probability.RealWalk.partialSum ξ (n + 1) from by
            simpa [BGW.Probability.RealWalk.partialSum, BGW.Probability.RealWalk.prefixVec] using
              (Fin.sum_univ_eq_sum_range (fun i => ξ i) (n + 1))]
        rw [show (↑(Fin.last (n + 1)) : ℕ) = n + 1 from rfl]
        rw [walkPositions]
        ring_nf
      · have he' : ξ ∉ criticalAuxEntrance 0 n := by
          simpa only [entrancePath_prefixVec] using he
        simp [pathTerm, walkTerm, he, he']

private theorem tsum_walkTerm (f : ℝ → ℝ) (hf0 : f 0 = 0) (t : ℝ) (ξ : ℕ → ℝ) :
    (∑' n, walkTerm f t n ξ) = ENNReal.ofReal
      (f (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp (t * firstNegativeUndershoot (walkPositions 0 ξ))) := by
  by_cases hτ : firstNegative (walkPositions 0 ξ) = ⊤
  · have hnone (n : ℕ) : ξ ∉ criticalAuxEntrance 0 n := by
      rw [mem_criticalAuxEntrance_iff_firstNegative]
      intro he
      rw [he] at hτ
      simp at hτ
    have hzero : ∀ n, walkTerm f t n ξ = 0 := by
      intro n
      cases n with
      | zero => rfl
      | succ n => simp [walkTerm, hnone]
    calc
      _ = 0 := ENNReal.tsum_eq_zero.mpr hzero
      _ = _ := by simp [firstNegativeUndershoot, hτ, hf0]
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hτ
    have hm0 : m ≠ 0 := by
      intro hm0
      subst m
      have heq : firstNegative (walkPositions 0 ξ) = ((0 : ℕ) : ℕ∞) := by simpa using hm.symm
      have hle := (MeasureTheory.hittingAfter_le_iff
        (u := fun k (_ : Unit) => walkPositions 0 ξ k)
        (s := Set.Iio (0 : ℝ)) (n := 0) (i := 0) (ω := ())).mp heq.le
      obtain ⟨j, ⟨_, hj0⟩, hj⟩ := hle
      have hjzero : j = 0 := by omega
      subst j
      change walkPositions 0 ξ 0 < 0 at hj
      simp only [walkPositions_zero] at hj
      exact lt_irrefl 0 hj
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hn : ξ ∈ criticalAuxEntrance 0 n :=
      (mem_criticalAuxEntrance_iff_firstNegative 0 n ξ).mpr hm.symm
    rw [tsum_eq_single (n + 1)]
    · have hU : firstNegativeUndershoot (walkPositions 0 ξ) =
          -walkPositions 0 ξ (n + 1) := by
        rw [firstNegativeUndershoot_of_ne_top hτ, ← hm]
        simp only [ENat.toNat_natCast]
      simp only [walkTerm, Set.indicator_of_mem hn, hU, neg_neg]
      congr 2
      ring_nf
    · intro k hk
      cases k with
      | zero => simp [walkTerm]
      | succ k =>
        have hnot : ξ ∉ criticalAuxEntrance 0 k := by
          intro hmem
          have heq := (mem_criticalAuxEntrance_iff_firstNegative 0 k ξ).mp hmem
          rw [← hm] at heq
          have hkn : n + 1 = k + 1 := by exact_mod_cast heq
          omega
        simp [walkTerm, hnot]

private theorem fieldGen_zero (Line : ReproductionField → Set Address)
    (hLine : ∀ ω, Line ω = rawLine 0 ω) (f : ℝ → ℝ) (ω : ReproductionField) :
    fieldGen Line f 0 ω = 0 := by
  unfold fieldGen
  apply ENNReal.tsum_eq_zero.mpr
  intro u
  by_cases hu : u ∈ Line ω ∧ u.length = 0
  · have hraw : u ∈ rawLine 0 ω := by rw [← hLine]; exact hu.1
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu.2
    subst u
    simp [rawLine] at hraw
  · exact @Set.indicator_of_notMem Address ℝ≥0∞ _ {u | u ∈ Line ω ∧ u.length = 0} u hu
      (fun u => ENNReal.ofReal (f (position 0 ω u)))

private theorem fieldTotal_lintegral
    (R : Measure Reproduction) [IsProbabilityMeasure R] (t : ℝ)
    (ht : exponentialIntensity R t = 1) (Line : ReproductionField → Set Address)
    (hLine : ∀ ω, Line ω = rawLine 0 ω) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : f 0 = 0) :
    (∫⁻ ω, fieldTotal Line f ω ∂fieldLaw R) = ∫⁻ ξ, ENNReal.ofReal
      (f (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp (t * firstNegativeUndershoot (walkPositions 0 ξ)))
      ∂Measure.infinitePi (fun _ : ℕ => tiltedStepLaw R t) := by
  calc
    _ = ∫⁻ ω, ∑' n, fieldGen Line f n ω ∂fieldLaw R := by
      apply lintegral_congr
      intro ω
      rw [fieldTotal_eq_tsum_fieldGen]
    _ = ∑' n, ∫⁻ ω, fieldGen Line f n ω ∂fieldLaw R :=
      lintegral_tsum fun n => (measurable_fieldGen Line hLine f hf n).aemeasurable
    _ = ∑' n, ∫⁻ ξ, walkTerm f t n ξ
        ∂Measure.infinitePi (fun _ : ℕ => tiltedStepLaw R t) := by
      apply tsum_congr
      intro n
      cases n with
      | zero => simp_rw [fieldGen_zero Line hLine]; simp [walkTerm]
      | succ n => exact fieldGen_lintegral_eq_walkTerm R t ht Line hLine f hf n
    _ = ∫⁻ ξ, ∑' n, walkTerm f t n ξ
        ∂Measure.infinitePi (fun _ : ℕ => tiltedStepLaw R t) :=
      (lintegral_tsum fun n => (measurable_walkTerm f hf t n).aemeasurable).symm
    _ = _ := lintegral_congr (tsum_walkTerm f hf0 t)

/-- A nonnegative measurable weight on a first-negative line has the Bochner expectation obtained
by tilting the walk and evaluating `f (-U) * exp (t * U)` at the strict undershoot. Integrability
of that undershoot weight gives integrability of the totalized real line sum. -/
theorem integral_firstNegativeLine_aux
    (R : Measure Reproduction) [IsProbabilityMeasure R] (t : ℝ)
    (ht : exponentialIntensity R t = 1) (Line : ReproductionField → Set Address)
    (hLine : ∀ ω, Line ω = {u | Present (tree ω) u ∧
      (∀ k < u.length, 0 ≤ position 0 ω (u.take k)) ∧ position 0 ω u < 0})
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : f 0 = 0) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun ξ : ℕ → ℝ =>
      f (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp (t * firstNegativeUndershoot (walkPositions 0 ξ)))
      (Measure.infinitePi fun _ : ℕ => tiltedStepLaw R t)) :
    Integrable (fun ω : ReproductionField => ∑' u : Address, (Line ω).indicator
      (fun u => f (position 0 ω u)) u) (fieldLaw R) ∧
    (∫ ω : ReproductionField, ∑' u : Address, (Line ω).indicator
      (fun u => f (position 0 ω u)) u ∂fieldLaw R) =
      ∫ ξ : ℕ → ℝ, f (-firstNegativeUndershoot (walkPositions 0 ξ)) *
        Real.exp (t * firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => tiltedStepLaw R t) := by
  let P := Measure.infinitePi (fun _ : ℕ => tiltedStepLaw R t)
  let g : (ℕ → ℝ) → ℝ := fun ξ => f (-firstNegativeUndershoot (walkPositions 0 ξ)) *
    Real.exp (t * firstNegativeUndershoot (walkPositions 0 ξ))
  have hraw : ∀ ω, Line ω = rawLine 0 ω := by
    intro ω
    exact hLine ω
  have hEval := fieldTotal_lintegral R t ht Line hraw f hf hf0
  have hEmeas : Measurable (fieldTotal Line f) := by
    rw [funext (fieldTotal_eq_tsum_fieldGen Line f)]
    exact Measurable.tsum (measurable_fieldGen Line hraw f hf)
  have hg_nonneg : 0 ≤ᵐ[P] g := by
    filter_upwards [] with ξ
    exact mul_nonneg (hf_nonneg _) (Real.exp_pos _).le
  have hJ : (∫⁻ ξ, ENNReal.ofReal (g ξ) ∂P) ≠ ⊤ := by
    have hh := (hasFiniteIntegral_iff_ofReal hg_nonneg).mp hint.hasFiniteIntegral
    exact hh.ne
  have hI : (∫⁻ ω, fieldTotal Line f ω ∂fieldLaw R) ≠ ⊤ := by
    rw [hEval]
    exact hJ
  have htop : ∀ᵐ ω ∂fieldLaw R, fieldTotal Line f ω < ⊤ := ae_lt_top hEmeas hI
  have hreal (ω : ReproductionField) : (fieldTotal Line f ω).toReal =
      ∑' u : Address, (Line ω).indicator (fun u => f (position 0 ω u)) u := by
    unfold fieldTotal
    rw [ENNReal.tsum_toReal_eq (fun u => by
      by_cases hu : u ∈ Line ω <;> simp [Set.indicator, hu])]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ Line ω <;>
      simp [Set.indicator, hu, ENNReal.toReal_ofReal (hf_nonneg _)]
  have hInt : Integrable (fun ω => (fieldTotal Line f ω).toReal) (fieldLaw R) :=
    integrable_toReal_of_lintegral_ne_top hEmeas.aemeasurable hI
  have hlineInt : Integrable (fun ω : ReproductionField => ∑' u : Address, (Line ω).indicator
      (fun u => f (position 0 ω u)) u) (fieldLaw R) :=
    hInt.congr (Filter.Eventually.of_forall fun ω => hreal ω)
  refine ⟨hlineInt, ?_⟩
  calc
    _ = ∫ ω, (fieldTotal Line f ω).toReal ∂fieldLaw R :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => (hreal ω).symm)
    _ = (∫⁻ ω, fieldTotal Line f ω ∂fieldLaw R).toReal :=
      integral_toReal hEmeas.aemeasurable htop
    _ = (∫⁻ ξ, ENNReal.ofReal (g ξ) ∂P).toReal := congrArg ENNReal.toReal hEval
    _ = ∫ ξ, g ξ ∂P := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hg_nonneg,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nonneg)]

end BGW.BranchingRandomWalk.NermanRatiosAux
