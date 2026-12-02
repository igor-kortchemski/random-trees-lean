/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.RandomWalk.LastLadder
import all BGW.Probability.RandomWalk.NegativeDriftPathTV
import all BGW.StableTrees.IndexOne.LadderTimes
import all BGW.StableTrees.IndexOne.MeanderTVSuffixAux
import BGW.StableTrees.Attraction.TailTransfer

/-!
# Three-block good-event estimates

The four error terms for the Cauchy three-block law are estimated using the exact last-ladder
law, uniform tail asymptotics, and the common-centering suffix bound.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open BGW.Analysis.RegularVariation
open scoped Topology ENNReal BigOperators

namespace BGW.StableTrees.IndexOne

open BGW.Probability.RandomWalk

private def goodEventAux (ν : Measure ℤ) (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) :
    Set (ℕ → ℤ) :=
  {ω | ω ∈ prefixEvent (n + 1) ∧ ∃! i : ℕ,
    i < x n ∧ i < n ∧ |truncCentering ν a n| ≤ (ω i : ℝ)}

private def largeBefore (k : ℕ) (b : ℝ) : Set (ℕ → ℤ) :=
  {ω | ∃ i < k, b ≤ (ω i : ℝ)}

private def suffixMinEvent (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) : Set (ℕ → ℤ) :=
  {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
    (walkPath ω k : ℝ) ≤ -|truncCentering ν a n| -
      Real.sqrt (a n * |truncCentering ν a n|)}

private theorem measurableSet_largeBefore (k : ℕ) (b : ℝ) :
    MeasurableSet (largeBefore k b) := by
  have heq : largeBefore k b = ⋃ i ∈ Finset.range k, {ω | b ≤ (ω i : ℝ)} := by
    ext
    simp [largeBefore]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_le measurable_const (by fun_prop)

private theorem measurableSet_suffixMinEvent (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (suffixMinEvent ν a n) := by
  have heq : suffixMinEvent ν a n = ⋃ k ∈ Finset.Icc 1 n,
      {ω | (walkPath ω k : ℝ) ≤ -|truncCentering ν a n| -
        Real.sqrt (a n * |truncCentering ν a n|)} := by
    ext ω
    simp [suffixMinEvent, and_assoc]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_le
    ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_walkPath _))
    measurable_const

private theorem measurableSet_goodEventAux (ν : Measure ℤ) (a : ℕ → ℝ)
    (x : ℕ → ℕ) (n : ℕ) : MeasurableSet (goodEventAux ν a x n) := by
  let L : ℕ → Set (ℕ → ℤ) := fun k =>
    {ω | |truncCentering ν a n| ≤ (ω k : ℝ)}
  have hL (k : ℕ) : MeasurableSet (L k) := measurableSet_le measurable_const (by fun_prop)
  have hunique : MeasurableSet {ω : ℕ → ℤ |
      ∃! k : ℕ, k < min (x n) n ∧ |truncCentering ν a n| ≤ (ω k : ℝ)} := by
    have heq : {ω : ℕ → ℤ |
        ∃! k : ℕ, k < min (x n) n ∧ |truncCentering ν a n| ≤ (ω k : ℝ)} =
        ⋃ k ∈ Finset.range (min (x n) n), L k ∩ ⋂ l ∈ Finset.range (min (x n) n),
          (L l)ᶜ ∪ {ω | l = k} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ExistsUnique, Set.mem_iUnion, Finset.mem_range,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_union, L]
      constructor
      · rintro ⟨w, ⟨hw, hPw⟩, huniq⟩
        refine ⟨w, hw, hPw, fun l hl => ?_⟩
        by_cases hPl : |truncCentering ν a n| ≤ (ω l : ℝ)
        · exact Or.inr (huniq l ⟨hl, hPl⟩)
        · exact Or.inl hPl
      · rintro ⟨w, hw, hPw, huniq⟩
        refine ⟨w, ⟨hw, hPw⟩, fun l hl => ?_⟩
        rcases huniq l hl.1 with hnl | hlw
        · exact (hnl hl.2).elim
        · exact hlw
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun k _ => (hL k).inter <|
      Finset.measurableSet_biInter _ fun l _ =>
        (hL l).compl.union (by by_cases h : l = k <;> simp [h])
  have heq : goodEventAux ν a x n = {ω : ℕ → ℤ |
      ω ∈ prefixEvent (n + 1) ∧ ∃! i : ℕ,
        i < min (x n) n ∧ |truncCentering ν a n| ≤ (ω i : ℝ)} := by
    ext ω
    simp only [goodEventAux, ExistsUnique, Set.mem_ofPred_eq, lt_min_iff, and_assoc]
  rw [heq]
  exact (measurableSet_prefixEvent (n + 1)).inter hunique

/-- The last-ladder mass as a real weight. The probability instance makes the infinite product a
probability law and its real mass a probability weight. -/
@[nolint unusedArguments]
private noncomputable def lastWeight (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n k : ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => ν).real {ω | lastWeakLadder n ω = k}

private noncomputable def threeBlockMixtureAux (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (n : ℕ) : Measure (ℕ → ℤ) :=
  Measure.sum fun k : Fin (n + 1) =>
    ENNReal.ofReal (lastWeight ν n k.1) •
      (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k.1).toMeasure

private noncomputable def entrancePartial (ν : Measure ℤ) (x : ℕ) : ℝ :=
  ∑ k ∈ Finset.range x, survivalTail ν (k + 1)

private theorem survivalTail_pos (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hreg : IsRegVaryAtTop (rightTail ν) (-1)) (n : ℕ) : 0 < survivalTail ν n := by
  rcases n with _ | n
  · simp [survivalTail]
  · have h := prefix_ne_zero ν hreg n
    rw [survivalTail_eq_measureReal_prefixEvent]
    exact lt_of_le_of_ne measureReal_nonneg (ENNReal.toReal_ne_zero.mpr
      ⟨h, measure_ne_top _ _⟩).symm

private theorem lastWeakLadder_mass_lt (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n x : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).real {ω | lastWeakLadder n ω < x} =
      ∑ k ∈ Finset.range x, lastWeight ν n k := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let E (j : ℕ) := {ω | lastWeakLadder n ω = j}
  have hmeas (j : ℕ) : MeasurableSet (E j) := by
    change MeasurableSet (lastWeakLadder n ⁻¹' {j})
    exact MeasurableSet.of_discrete.preimage (measurable_lastWeakLadder n)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range x)) E := by
    intro i _ j _ hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    intro ω hi hj
    exact hij (hi.symm.trans hj)
  have heq : (⋃ j ∈ Finset.range x, E j) = {ω | lastWeakLadder n ω < x} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, E, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, hlast⟩
      exact hlast ▸ hj
    · intro hlast
      exact ⟨lastWeakLadder n ω, hlast, rfl⟩
  rw [← heq, measureReal_biUnion_finset hdisj (fun j _ => hmeas j)]
  rfl

private theorem lastWeakLadder_mass_ge (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n x : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).real {ω | x ≤ lastWeakLadder n ω} =
      ∑ k ∈ Finset.Ico x (n + 1), lastWeight ν n k := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let E (j : ℕ) := {ω | lastWeakLadder n ω = j}
  have hmeas (j : ℕ) : MeasurableSet (E j) := by
    change MeasurableSet (lastWeakLadder n ⁻¹' {j})
    exact MeasurableSet.of_discrete.preimage (measurable_lastWeakLadder n)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico x (n + 1))) E := by
    intro i _ j _ hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    intro ω hi hj
    exact hij (hi.symm.trans hj)
  have heq : (⋃ j ∈ Finset.Ico x (n + 1), E j) = {ω | x ≤ lastWeakLadder n ω} := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_Ico, E, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, ⟨hj, hjn⟩, hlast⟩
      exact hlast ▸ hj
    · intro hlast
      exact ⟨lastWeakLadder n ω,
        ⟨hlast, Nat.lt_succ_of_le (lastWeakLadder_mem n ω).1⟩, rfl⟩
  rw [← heq, measureReal_biUnion_finset hdisj (fun j _ => hmeas j)]
  rfl

private def finitePrefixEvent (i : ℕ) : Set (Fin i → ℤ) :=
  {y | ∀ k ≤ i, 0 ≤ ∑ j ∈ Finset.range k, if h : j < i then y ⟨j, h⟩ else 0}

private theorem measurableSet_finitePrefixEvent (i : ℕ) :
    MeasurableSet (finitePrefixEvent i) := by
  have heq : finitePrefixEvent i = ⋂ k ∈ Finset.range (i + 1),
      {y : Fin i → ℤ |
        0 ≤ ∑ j ∈ Finset.range k, if h : j < i then y ⟨j, h⟩ else 0} := by
    ext
    simp [finitePrefixEvent]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun _ _ => measurableSet_le measurable_const (by fun_prop)

private theorem finitePrefixEvent_preimage (i : ℕ) :
    (fun ω : ℕ → ℤ => fun j : Fin i => ω j.1) ⁻¹' finitePrefixEvent i =
      prefixEvent (i + 1) := by
  ext ω
  simp only [Set.mem_preimage, finitePrefixEvent, Set.mem_ofPred_eq, prefixEvent,
    Nat.lt_succ_iff, walkPath]
  have heq (k : ℕ) (hk : k ≤ i) :
      (∑ j ∈ Finset.range k, if h : j < i then ω j else 0) =
        ∑ j ∈ Finset.range k, ω j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj |>.trans_le hk]
  constructor
  · intro h k hk
    rw [← heq k hk]
    exact h k hk
  · intro h k hk
    rw [heq k hk]
    exact h k hk

private theorem measureReal_prefix_inter_large (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (i : ℕ) (b : ℝ) :
    (Measure.infinitePi fun _ : ℕ => ν).real
      (prefixEvent (i + 1) ∩ {ω | b ≤ (ω i : ℝ)}) =
      survivalTail ν (i + 1) * rightTail ν b := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let p : (Set.Iio i → ℤ) → Fin i → ℤ := fun y j => y ⟨j.1, j.2⟩
  let q (y : ({i} : Set ℕ) → ℤ) : ℤ := y ⟨i, rfl⟩
  let A : (ℕ → ℤ) → Fin i → ℤ := fun ω j => ω j.1
  let X : (ℕ → ℤ) → ℤ := fun ω => ω i
  have hi := iIndepFun_infinitePi (X := fun _ : ℕ => fun z : ℤ => z)
    (P := fun _ : ℕ => ν) (fun _ => measurable_id)
  have hd : Disjoint (Set.Iio i) ({i} : Set ℕ) := by simp
  have hind := hi.indepFun_set (Set.Iio i) ({i} : Set ℕ) hd (fun _ => measurable_pi_apply _)
  have hp : Measurable p := by fun_prop
  have hq : Measurable q := by fun_prop
  have hind' : IndepFun A X μ := hind.comp hp hq
  have hA : A = (fun ω : ℕ → ℤ => fun j : Fin i => ω j.1) := rfl
  have hfactor := hind'.measure_inter_preimage_eq_mul (finitePrefixEvent i)
    {z : ℤ | b ≤ (z : ℝ)} (measurableSet_finitePrefixEvent i) MeasurableSet.of_discrete
  rw [hA, finitePrefixEvent_preimage] at hfactor
  have hX : X ⁻¹' {z : ℤ | b ≤ (z : ℝ)} = {ω | b ≤ (ω i : ℝ)} := rfl
  have hr := congrArg ENNReal.toReal hfactor
  rw [ENNReal.toReal_mul] at hr
  rw [hX] at hr
  change μ.real (prefixEvent (i + 1) ∩ {ω | b ≤ (ω i : ℝ)}) =
    μ.real (prefixEvent (i + 1)) * μ.real {ω | b ≤ (ω i : ℝ)} at hr
  rw [hr, ← survivalTail_eq_measureReal_prefixEvent]
  congr 1
  change μ.real ((fun ω : ℕ → ℤ => ω i) ⁻¹' {z : ℤ | b ≤ (z : ℝ)}) =
    rightTail ν b
  rw [← map_measureReal_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
    Measure.infinitePi_map_eval]
  rfl

private theorem unconditioned_prefix_large_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (k : ℕ) (b : ℝ) :
    (Measure.infinitePi fun _ : ℕ => ν).real (prefixEvent (k + 1) ∩ largeBefore k b) ≤
      rightTail ν b * entrancePartial ν k := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  have hinter : prefixEvent (k + 1) ∩ largeBefore k b =
      ⋃ i ∈ Finset.range k, prefixEvent (k + 1) ∩ {ω | b ≤ (ω i : ℝ)} := by
    ext
    simp [largeBefore]
  rw [hinter]
  calc
    _ ≤ ∑ i ∈ Finset.range k, μ.real (prefixEvent (k + 1) ∩ {ω | b ≤ (ω i : ℝ)}) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range k,
        μ.real (prefixEvent (i + 1) ∩ {ω | b ≤ (ω i : ℝ)}) := by
      apply Finset.sum_le_sum
      intro i hi
      apply measureReal_mono _ (measure_ne_top _ _)
      exact inter_subset_inter_left _ fun _ h j hj => h j (hj.trans_le
        (Nat.add_le_add_right (Nat.le_of_lt (Finset.mem_range.mp hi)) 1))
    _ = ∑ i ∈ Finset.range k, survivalTail ν (i + 1) * rightTail ν b := by
      exact Finset.sum_congr rfl fun i _ => measureReal_prefix_inter_large ν i b
    _ = rightTail ν b * entrancePartial ν k := by
      rw [entrancePartial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      ring

private theorem conditioned_prefix_large_le
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {a : ℕ → ℝ} (n k : ℕ) :
    (conditionedPathLaw ν (k + 1)).toMeasure.real
      (largeBefore k |truncCentering ν a n|) ≤
      rightTail ν |truncCentering ν a n| * entrancePartial ν k / survivalTail ν (k + 1) := by
  let b := |truncCentering ν a n|
  have hs : (Measure.infinitePi fun _ : ℕ => ν) (prefixEvent (k + 1)) ≠ 0 :=
    prefix_ne_zero ν hν.nonstrictTail_regVary k
  rw [conditionedPathLaw_toMeasure ν hs, measureReal_def,
    cond_apply' (measurableSet_largeBefore _ _)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, survivalTail_eq_measureReal_prefixEvent]
  change (survivalTail ν (k + 1))⁻¹ *
    (Measure.infinitePi fun _ : ℕ => ν).real (prefixEvent (k + 1) ∩ largeBefore k b) ≤ _
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (unconditioned_prefix_large_le ν k b)
    (survivalTail_pos ν hν.nonstrictTail_regVary (k + 1)).le

private theorem entrancePartial_mono (ν : Measure ℤ) : Monotone (entrancePartial ν) := by
  intro m n hmn
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro _ _ _
    exact measureReal_nonneg

private theorem conditioned_prefix_large_uniform
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {a : ℕ → ℝ} {x : ℕ → ℕ} (n k : ℕ) (hk : k < x n) :
    (conditionedPathLaw ν (k + 1)).toMeasure.real
      (largeBefore k |truncCentering ν a n|) ≤
      rightTail ν |truncCentering ν a n| * entrancePartial ν (x n) /
        survivalTail ν (x n) := by
  calc
    _ ≤ rightTail ν |truncCentering ν a n| * entrancePartial ν k /
        survivalTail ν (k + 1) := conditioned_prefix_large_le hν n k
    _ ≤ rightTail ν |truncCentering ν a n| * entrancePartial ν (x n) /
        survivalTail ν (x n) := by
      exact div_le_div₀ (mul_nonneg measureReal_nonneg (Finset.sum_nonneg
        fun _ _ => measureReal_nonneg))
        (mul_le_mul_of_nonneg_left
          (entrancePartial_mono ν hk.le) measureReal_nonneg)
        (survivalTail_pos ν hν.nonstrictTail_regVary (x n))
        (antitone_survivalTail ν hk)

private theorem cauchy_tail_ratio_centered_add_sqrt
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => rightTail ν
      (|truncCentering ν a n| + Real.sqrt (a n * |truncCentering ν a n|)) /
        rightTail ν |truncCentering ν a n|) atTop (𝓝 1) := by
  let b : ℕ → ℝ := fun n => |truncCentering ν a n|
  let η : ℕ → ℝ := fun n => Real.sqrt (a n * b n)
  let r : ℕ → ℝ := fun n => 1 + η n / b n
  have haTop := hν.tendsto_scale_atTop ha
  have hbTop := LadderTimesAux.absCenter_atTop hν hmean ha
  have hq := LadderTimesAux.a_div_absCenter hν hmean ha
  have hη : Tendsto (fun n => η n / b n) atTop (𝓝 0) := by
    have hs := hq.sqrt
    simp only [Real.sqrt_zero] at hs
    apply hs.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, hbTop.eventually_gt_atTop 0]
      with n ha0 hb0
    symm
    dsimp [η, b, LadderTimesAux.absCenter]
    have hb0' : 0 < |truncCentering ν a n| := hb0
    rw [Real.sqrt_div' (a n) hb0'.le, Real.sqrt_mul ha0.le]
    field_simp [hb0'.ne', Real.sqrt_ne_zero'.mpr hb0']
    rw [Real.sq_sqrt hb0'.le]
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hη
  have hslow := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto
    (scaledNonstrictTail_measurable ν) (scaledNonstrictTail_nonneg ν)
    (scaledNonstrictTail_slowlyVarying hν) one_pos hbTop hr
  have hlim := hslow.div hr one_ne_zero
  rw [div_one] at hlim
  apply hlim.congr'
  filter_upwards [hbTop.eventually_gt_atTop 0] with n hb0
  have hbne : b n ≠ 0 := hb0.ne'
  have hrne : r n ≠ 0 := by
    dsimp [r]
    positivity
  change scaledNonstrictTail ν (r n * b n) / scaledNonstrictTail ν (b n) / r n =
    rightTail ν (b n + η n) / rightTail ν (b n)
  have hform : b n + η n = r n * b n := by dsimp [r]; field_simp
  rw [hform]
  dsimp [scaledNonstrictTail]
  field_simp
  rfl

private theorem cauchy_centering_div_scale_atTop
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => |truncCentering ν a n| / a n) atTop atTop := by
  have hq := LadderTimesAux.a_div_absCenter hν hmean ha
  have hp : ∀ᶠ n : ℕ in atTop, 0 < a n / LadderTimesAux.absCenter ν a n := by
    filter_upwards [(hν.tendsto_scale_atTop ha).eventually_gt_atTop 0,
      (LadderTimesAux.absCenter_atTop hν hmean ha).eventually_gt_atTop 0]
      with n ha0 hb0
    exact div_pos ha0 hb0
  have hq' : Tendsto (fun n : ℕ => a n / LadderTimesAux.absCenter ν a n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hq, hp⟩
  have hinv := hq'.inv_tendsto_nhdsGT_zero
  change Tendsto (fun n : ℕ => (a n / LadderTimesAux.absCenter ν a n)⁻¹) atTop atTop at hinv
  simpa only [inv_div, LadderTimesAux.absCenter] using hinv

private theorem cauchy_nat_mul_centeredTail_zero
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν |truncCentering ν a n|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := 2 / ε
  have hc : 0 < c := by dsimp [c]; positivity
  have hr := (hν.nonstrictTail_regVary c hc).comp (hν.tendsto_scale_atTop ha)
  have hprod := ha.mul hr
  simp only [one_mul, Real.rpow_neg_one] at hprod
  have hba := cauchy_centering_div_scale_atTop hν hmean ha
  have hev := hprod.eventually_lt_const
    (show c⁻¹ < ε by dsimp [c]; field_simp; linarith)
  filter_upwards [hev,
    hba.eventually_ge_atTop c, (hν.tendsto_scale_atTop ha).eventually_gt_atTop 0]
    with n hn hbn ha0
  have hnonneg : 0 ≤ (n : ℝ) * rightTail ν |truncCentering ν a n| :=
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  calc
    (n : ℝ) * rightTail ν |truncCentering ν a n| ≤
        (n : ℝ) * rightTail ν (c * a n) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply measureReal_mono _ (measure_ne_top _ _)
      intro z hz
      exact (show c * a n ≤ |truncCentering ν a n| by
        exact (le_div_iff₀ ha0).1 hbn).trans hz
    _ = ((n : ℝ) * rightTail ν (a n)) * (rightTail ν (c * a n) / rightTail ν (a n)) := by
      have hta : rightTail ν (a n) ≠ 0 := (hν.nonstrict_tail_pos (a n)).ne'
      field_simp [hta]
    _ < ε := hn

private theorem tendsto_tailStepLaw_below_centered_add_sqrt
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (tailStepLaw ν |truncCentering ν a n|).toMeasure.real
      {z : ℤ | (z : ℝ) < |truncCentering ν a n| +
        Real.sqrt (a n * |truncCentering ν a n|)}) atTop (𝓝 0) := by
  have hratio := cauchy_tail_ratio_centered_add_sqrt hν hmean ha
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  simp only [sub_self] at hlim
  apply hlim.congr'
  filter_upwards [] with n
  let b := |truncCentering ν a n|
  let η := Real.sqrt (a n * b)
  let T := {z : ℤ | (z : ℝ) < b + η}
  have hb : ν {z : ℤ | b ≤ (z : ℝ)} ≠ 0 := tail_ne_zero ν hν.nonstrictTail_regVary b
  have hclosed : MeasurableSet {z : ℤ | b + η ≤ (z : ℝ)} := MeasurableSet.of_discrete
  have heq : T = {z : ℤ | b + η ≤ (z : ℝ)}ᶜ := by ext; simp [T]
  change 1 - rightTail ν (b + η) / rightTail ν b = (tailStepLaw ν b).toMeasure.real T
  rw [heq, measureReal_compl hclosed, probReal_univ,
    cond_real_tail_ratio ν hb (le_add_of_nonneg_right (Real.sqrt_nonneg _))]

private theorem iid_largeBefore_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) (b : ℝ) :
    (iidStepLaw ν).toMeasure.real (largeBefore n b) ≤ (n : ℝ) * rightTail ν b := by
  have heq : largeBefore n b = ⋃ i ∈ Finset.range n, {ω | b ≤ (ω i : ℝ)} := by
    ext
    simp [largeBefore]
  rw [heq]
  calc
    _ ≤ ∑ i ∈ Finset.range n, (iidStepLaw ν).toMeasure.real {ω | b ≤ (ω i : ℝ)} :=
      measureReal_biUnion_finset_le _ _
    _ = (n : ℝ) * rightTail ν b := by
      have heval (i : ℕ) : (iidStepLaw ν).toMeasure.real {ω | b ≤ (ω i : ℝ)} =
          rightTail ν b := by
        change (Measure.infinitePi fun _ : ℕ => ν).real
          ((fun ω : ℕ → ℤ => ω i) ⁻¹' {z : ℤ | b ≤ (z : ℝ)}) = _
        rw [← map_measureReal_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
          Measure.infinitePi_map_eval]
        rfl
      simp only [heval, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem tendsto_weighted_sum_ratio_range
    {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) {v : ℕ → ℕ → ℝ} {k : ℕ → ℕ}
    (hw : ∀ᶠ n : ℕ in atTop, 0 < v n 0)
    (huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      j < k n → |v n j / v n 0 - 1| < ε)
    (hqpos : ∀ᶠ n : ℕ in atTop, 0 < ∑ j ∈ Finset.range (k n), u j) :
    Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range (k n), u j * v n j) /
        (v n 0 * ∑ j ∈ Finset.range (k n), u j)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [huniform (ε / 2) (half_pos hε), hqpos, hw] with n hn hqn hwn
  let D := v n 0 * ∑ j ∈ Finset.range (k n), u j
  let A := ∑ j ∈ Finset.range (k n), u j * v n j
  have hD : 0 < D := mul_pos hwn hqn
  have hterm (j : ℕ) (hj : j < k n) : |v n j - v n 0| < (ε / 2) * v n 0 := by
    have hratio := hn j hj
    have hlt : |v n j - v n 0| / v n 0 < ε / 2 := by
      calc
        |v n j - v n 0| / v n 0 = |(v n j - v n 0) / v n 0| := by
          rw [abs_div, abs_of_pos hwn]
        _ = |v n j / v n 0 - 1| := by rw [div_sub_one hwn.ne']
        _ < ε / 2 := hratio
    exact (div_lt_iff₀ hwn).1 hlt
  have hdiff : |A - D| ≤ (ε / 2) * D := by
    have hsub : A - D = ∑ j ∈ Finset.range (k n), u j * (v n j - v n 0) := by
      dsimp [A, D]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsub]
    calc
      |∑ j ∈ Finset.range (k n), u j * (v n j - v n 0)| ≤
          ∑ j ∈ Finset.range (k n), |u j * (v n j - v n 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (k n), u j * |v n j - v n 0| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (hu j)]
      _ ≤ ∑ j ∈ Finset.range (k n), u j * ((ε / 2) * v n 0) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hterm j (Finset.mem_range.mp hj)).le (hu j)
      _ = (ε / 2) * D := by
        dsimp [D]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hone : A / D - 1 = (A - D) / D := by field_simp
  rw [Real.dist_eq, hone, abs_div, abs_of_pos hD]
  calc
    |A - D| / D ≤ ((ε / 2) * D) / D :=
      div_le_div_of_nonneg_right hdiff hD.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private theorem entrancePartial_mul_weakLadderTail_tendsto_one
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {x : ℕ → ℕ} (hx : Tendsto x atTop atTop)
    (hxo : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hxI : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | x n ≤ lastWeakLadder n ω}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => entrancePartial ν (x n) * weakLadderTail ν n) atTop (𝓝 1) := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let q (n : ℕ) := entrancePartial ν (x n)
  let w (n j : ℕ) := weakLadderTail ν (n - j)
  have hW := cauchy_firstLadder_tail_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have hw : ∀ᶠ n : ℕ in atTop, 0 < weakLadderTail ν n := by
    filter_upwards [hW.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with n hn
    by_contra hnon
    have hz : weakLadderTail ν n = 0 := le_antisymm (le_of_not_gt hnon) measureReal_nonneg
    rw [hz, zero_mul] at hn
    exact (lt_irrefl 0) hn
  have hqpos : ∀ᶠ n : ℕ in atTop, 0 < q n := by
    filter_upwards [hx.eventually_gt_atTop 0] with n hx0
    apply Finset.sum_pos' (fun _ _ => measureReal_nonneg)
    exact ⟨0, Finset.mem_range.mpr hx0, survivalTail_pos ν hν.nonstrictTail_regVary 1⟩
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      j < x n → |w n j / w n 0 - 1| < ε := by
    intro ε hε
    have hshift := cauchy_firstLadder_shift_ratio hν hmean hLpos hLmeas hLsv hLtail ha
      (x := fun n => (x n : ℝ)) hxo ε hε
    filter_upwards [hshift, hxo.eventually_lt_const zero_lt_one,
      eventually_gt_atTop (0 : ℕ), hw] with n hs hkn hn0 hwn j hj
    have hjn : j ≤ n := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
      have hkle : (x n : ℝ) ≤ n := ((div_lt_iff₀ hnpos).1 hkn).le.trans (by simp)
      have hj' : (j : ℝ) ≤ x n := by exact_mod_cast hj.le
      exact_mod_cast hj'.trans hkle
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [w, hwn.ne'] using hε
    · exact hs j hj0 (by exact_mod_cast hj.le) hjn
  have hmain := tendsto_weighted_sum_ratio_range (fun _ => measureReal_nonneg)
    (v := w) (u := fun k => survivalTail ν (k + 1)) (k := x)
    (by simpa only [w, Nat.sub_zero] using hw) hu hqpos
  have hmass : Tendsto (fun n : ℕ => μ.real {ω | lastWeakLadder n ω < x n}) atTop
      (𝓝 1) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hxI
    simp only [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [] with n
    have hm : MeasurableSet {ω | x n ≤ lastWeakLadder n ω} :=
      measurableSet_le measurable_const (measurable_lastWeakLadder n)
    rw [show {ω | lastWeakLadder n ω < x n} = {ω | x n ≤ lastWeakLadder n ω}ᶜ by
      ext; simp, measureReal_compl hm, probReal_univ]
  have hnum : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (x n),
      survivalTail ν (j + 1) * w n j) atTop (𝓝 1) := by
    apply hmass.congr'
    filter_upwards [hxo.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)]
      with n hkn hn0
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    have hxn : x n ≤ n := by
      have hle : (x n : ℝ) ≤ n := ((div_lt_iff₀ hnpos).1 hkn).le.trans (by simp)
      exact_mod_cast hle
    rw [lastWeakLadder_mass_lt]
    apply Finset.sum_congr rfl
    intro j hj
    exact lastWeakLadder_law ν ((Finset.mem_range.mp hj).le.trans hxn)
  have hfrac := hnum.div hmain one_ne_zero
  rw [div_one] at hfrac
  apply hfrac.congr'
  filter_upwards [hnum.eventually_const_lt (show (0 : ℝ) < 1 by norm_num), hqpos, hw]
    with n hn hqn hwn
  have hn0 : (∑ j ∈ Finset.range (x n), survivalTail ν (j + 1) * w n j) ≠ 0 := by
    intro hz
    have : (0 : ℝ) < 0 := by simpa only [hz, zero_div] using hn
    exact (lt_irrefl 0) this
  dsimp [q, w, entrancePartial] at *
  field_simp [hn0, hwn.ne', hqn.ne']

private theorem cauchy_prefix_error_tendsto_zero
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {x : ℕ → ℕ} (hx : Tendsto x atTop atTop)
    (hxo : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hxI : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | x n ≤ lastWeakLadder n ω}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => rightTail ν |truncCentering ν a n| *
      entrancePartial ν (x n) / survivalTail ν (x n)) atTop (𝓝 0) := by
  have hQ := entrancePartial_mul_weakLadderTail_tendsto_one hν hmean hLpos hLmeas hLsv
    hLtail ha hx hxo hxI
  have hbig := cauchy_bigJump_factor_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have hk : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn']
  have hshift : Tendsto (fun n : ℕ => survivalTail ν n / survivalTail ν (n + 1))
      atTop (𝓝 1) := by
    have h := (entrance_moving_ratio hν hmean hLpos hLmeas hLsv hLtail ha one_pos hk).inv₀
      one_ne_zero
    rw [inv_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [inv_div, Nat.sub_add_cancel hn]
  have hfactor := (hbig.mul hQ).mul hshift
  rw [one_mul] at hfactor
  have hentrance := cauchy_entrance_ratio_zero hν hmean hLpos hLmeas hLsv hLtail ha
    (x := fun n => (x n : ℝ)) hxo
  simp only [Nat.ceil_natCast] at hentrance
  have hzero := hfactor.mul hentrance
  simp only [one_mul] at hfactor hzero
  apply hzero.congr'
  filter_upwards [hQ.eventually_const_lt (show (0 : ℝ) < 1 by norm_num),
    (cauchy_firstLadder_tail_asymp hν hmean hLpos hLmeas hLsv hLtail ha).eventually_const_lt
      (show (0 : ℝ) < 1 by norm_num)] with n hQn hWn
  have hQ0 : entrancePartial ν (x n) * weakLadderTail ν n ≠ 0 := by
    intro hz
    rw [hz] at hQn
    exact (lt_irrefl 0) hQn
  have hW0 : weakLadderTail ν n ≠ 0 := by
    intro hz
    have : (0 : ℝ) < 0 := by simpa only [hz, zero_mul] using hWn
    exact (lt_irrefl 0) this
  field_simp [(survivalTail_pos ν hν.nonstrictTail_regVary _).ne', hQ0, hW0]

end BGW.StableTrees.IndexOne
