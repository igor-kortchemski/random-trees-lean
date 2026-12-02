/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxMoments

/-!
# Weighted upper-exit induction for critical `d`-ary fields

A weighted generation induction bounds the expected terminal weight on first strict upper exits of
a box. The argument is law-generic over deterministic litters and supports window finiteness and the
higher-moment estimates. It is adapted from `CriticalDaryOvershootMomentsAuxUpper`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.CriticalDaryOvershootMoments

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-- The weighted exit sum through depth `n`: `Σ_{k ≤ n} Σ_u w(V(u))` over the exits `u` of
generation `k` (every strict ancestor in `box`, the vertex in `exit`). -/
def weightedUpperExitCount (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ∑ u ∈ testedGeneration ω (ExitAt box exit x ω) k,
    w (position x ω u)

private theorem sum_testedGeneration_zero (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) :
    (∑ u ∈ testedGeneration ω (ExitAt box exit x ω) 0, w (position x ω u)) =
      if x ∈ exit then w x else 0 := by
  by_cases hx : x ∈ exit <;> simp [testedGeneration, generation, ExitAt,
    Finset.filter_singleton, hx]

private theorem sum_testedGeneration_succ (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) (k : ℕ) :
    (∑ u ∈ testedGeneration ω (ExitAt box exit x ω) (k + 1), w (position x ω u)) =
      if x ∈ box then ∑ j ∈ Finset.range (ω []).1,
        ∑ v ∈ testedGeneration (subfield ω (j + 1))
          (ExitAt box exit (x + (ω []).2 j) (subfield ω (j + 1))) k,
          w (position (x + (ω []).2 j) (subfield ω (j + 1)) v)
      else 0 := by
  have hset := eq_biUnion_image_cons ω k (testedGeneration ω (ExitAt box exit x ω) (k + 1))
    (fun j => testedGeneration (subfield ω (j + 1))
      (fun u => ExitAt box exit x ω ((j + 1) :: u)) k)
    (ExitAt box exit x ω) (fun j u => ExitAt box exit x ω ((j + 1) :: u))
    (fun u => by simp [testedGeneration]) (fun j u => by simp [testedGeneration])
    (fun j u => Iff.rfl)
  have hdisj : (↑(Finset.range (ω []).1) : Set ℕ).PairwiseDisjoint fun j =>
      (testedGeneration (subfield ω (j + 1))
        (fun u => ExitAt box exit x ω ((j + 1) :: u)) k).image (List.cons (j + 1)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w', _, he⟩ := Finset.mem_image.mp hv
    exact hij (by simpa using (List.cons.inj he).1.symm)
  rw [hset, Finset.sum_biUnion hdisj]
  by_cases hx : x ∈ box
  · rw [ite_eq_left hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2)]
    have hfilt : testedGeneration (subfield ω (j + 1))
        (fun u => ExitAt box exit x ω ((j + 1) :: u)) k =
        testedGeneration (subfield ω (j + 1))
          (ExitAt box exit (x + (ω []).2 j) (subfield ω (j + 1))) k := by
      unfold testedGeneration
      refine Finset.filter_congr fun v _ => ?_
      rw [exitAt_cons]
      simp [hx]
    rw [hfilt]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [position_cons]
    simp
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    simp only [testedGeneration, Finset.mem_filter] at hv
    exact absurd ((exitAt_cons box exit x ω (j + 1) v).mp hv.2).1 hx

/-- The weighted exit sum at depth zero. -/
private theorem weightedUpperExitCount_zero (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) :
    weightedUpperExitCount box exit w 0 x ω = if x ∈ exit then w x else 0 := by
  rw [weightedUpperExitCount, Finset.sum_range_one, sum_testedGeneration_zero]

/-- The root recursion of the weighted exit sum. -/
private theorem weightedUpperExitCount_succ (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (n : ℕ)
    (x : ℝ)
    (ω : ReproductionField) :
    weightedUpperExitCount box exit w (n + 1) x ω = (if x ∈ exit then w x else 0) +
      if x ∈ box then ∑ j ∈ Finset.range (ω []).1,
        weightedUpperExitCount box exit w n (x + (ω []).2 j) (subfield ω (j + 1)) else 0 := by
  unfold weightedUpperExitCount
  rw [Finset.sum_range_succ', sum_testedGeneration_zero, add_comm]
  simp_rw [sum_testedGeneration_succ]
  by_cases hb : x ∈ box
  · simp only [hb, ↓reduceIte]
    rw [Finset.sum_comm]
  · simp [hb]

/-- The root recursion for a root litter of size `d`, as a sum over `Fin d`. -/
private theorem weightedUpperExitCount_succ_of_count {box exit : Set ℝ} {w : ℝ → ℝ≥0∞}
    {n : ℕ} {x : ℝ}
    {ω : ReproductionField} {d : ℕ} (hω : (ω []).1 = d) :
    weightedUpperExitCount box exit w (n + 1) x ω =
      (if x ∈ exit then w x else 0) + if x ∈ box then
      ∑ i : Fin d, weightedUpperExitCount box exit w n
        (x + (ω []).2 i.val) (subfield ω (i.val + 1))
      else 0 := by
  rw [weightedUpperExitCount_succ, hω, Fin.sum_univ_eq_sum_range
    (fun j => weightedUpperExitCount box exit w n (x + (ω []).2 j) (subfield ω (j + 1)))]

/-- The weighted exit sums are monotone in the depth. -/
theorem weightedUpperExitCount_mono (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) :
    Monotone fun n => weightedUpperExitCount box exit w n x ω := by
  intro n m hnm
  unfold weightedUpperExitCount
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))

/-- The weighted exit sums increase to the full weighted exit sum. -/
theorem iSup_weightedUpperExitCount (box exit : Set ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ)
    (ω : ReproductionField) :
    (⨆ n, weightedUpperExitCount box exit w n x ω) =
      ∑' n, ∑ u ∈ testedGeneration ω (ExitAt box exit x ω) n, w (position x ω u) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun n => le_iSup
    (fun m => ∑ k ∈ Finset.range m,
      ∑ u ∈ testedGeneration ω (ExitAt box exit x ω) k, w (position x ω u)) (n + 1)) ?_
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp
  | succ n => exact le_iSup (fun n => weightedUpperExitCount box exit w n x ω) n

/-- The weighted exit sums are jointly measurable in the start and the field. -/
theorem measurable_weightedUpperExitCount {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField =>
      weightedUpperExitCount box exit w n p.1 p.2) := by
  unfold weightedUpperExitCount
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have hT := measurable_testedGeneration (fun p u => ExitAt box exit p.1 p.2 u)
    (measurableSet_exitAt hbox hexit) k
  have heq : (fun p : ℝ × ReproductionField =>
      ∑ u ∈ testedGeneration p.2 (ExitAt box exit p.1 p.2) k, w (position p.1 p.2 u)) =
      fun p => ∑' u : Address, (↑(testedGeneration p.2 (ExitAt box exit p.1 p.2) k) :
        Set Address).indicator (fun u => w (position p.1 p.2 u)) u := by
    funext p
    exact sum_eq_tsum_indicator _ _
  rw [heq]
  refine Measurable.tsum fun u => ?_
  have hmem : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ testedGeneration p.2 (ExitAt box exit p.1 p.2) k} :=
    (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage hT
  have hf : Measurable (fun p : ℝ × ReproductionField => w (position p.1 p.2 u)) :=
    hw.comp (measurable_position_joint u)
  have h2 : (fun p : ℝ × ReproductionField => (↑(testedGeneration p.2
      (ExitAt box exit p.1 p.2) k) : Set Address).indicator (fun u => w (position p.1 p.2 u)) u) =
      {p : ℝ × ReproductionField |
        u ∈ testedGeneration p.2 (ExitAt box exit p.1 p.2) k}.indicator
        (fun p => w (position p.1 p.2 u)) := by
    funext p
    by_cases hp : u ∈ testedGeneration p.2 (ExitAt box exit p.1 p.2) k
    · rw [Set.indicator_of_mem (by exact_mod_cast hp), Set.indicator_of_mem (by exact hp)]
    · rw [Set.indicator_of_notMem (by exact_mod_cast hp), Set.indicator_of_notMem (by exact hp)]
  rw [h2]
  exact hf.indicator hmem

/-! ## Mean recursions -/

/-- The mean of the weighted exit sum obeys the one-step recursion against the intensity. -/
private theorem lintegral_weightedUpperExitCount_succ {R : Measure Reproduction}
    [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, weightedUpperExitCount box exit w (n + 1) x ω ∂fieldLaw R) =
      (if x ∈ exit then w x else 0) + if x ∈ box then
        ∫⁻ u, (∫⁻ ω, weightedUpperExitCount box exit w n (x + u) ω ∂fieldLaw R)
          ∂intensity R else 0 := by
  have hm := measurable_weightedUpperExitCount hbox hexit hw n
  have hC : (fun ω => weightedUpperExitCount box exit w (n + 1) x ω) =ᵐ[fieldLaw R] fun ω =>
      (if x ∈ exit then w x else 0) + if x ∈ box then
        ∑ i : Fin d, weightedUpperExitCount box exit w n
        (x + (ω []).2 i.val) (subfield ω (i.val + 1))
        else 0 := by
    filter_upwards [ae_forall_count_eq R d hR] with ω hω
    exact weightedUpperExitCount_succ_of_count (hω [])
  rw [lintegral_congr_ae hC]
  have hG : Measurable (fun y : ℝ =>
    ∫⁻ ω, weightedUpperExitCount box exit w n y ω ∂fieldLaw R) :=
    hm.lintegral_prod_right'
  have hGx : Measurable (fun u : ℝ =>
      ∫⁻ ω, weightedUpperExitCount box exit w n (x + u) ω ∂fieldLaw R) :=
    hG.comp (measurable_const.add measurable_id)
  by_cases hb : x ∈ box
  · simp only [hb, ↓reduceIte]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_children_sum hR hm x, lintegral_root_sum hR hGx]
  · simp only [hb, ↓reduceIte, add_zero, lintegral_const, measure_univ, mul_one]

/-- A supersolution of the one-step intensity operator on the box that dominates the weight on the
exit set bounds the means of the weighted exit sums. -/
theorem lintegral_weightedUpperExitCount_le {R : Measure Reproduction}
    [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {F : ℝ → ℝ≥0∞} (hexitF : ∀ y ∈ exit, w y ≤ F y)
    (hstep : ∀ y ∈ box, (∫⁻ u, F (y + u) ∂intensity R) ≤ F y)
    (hboth : ∀ y ∈ box, y ∈ exit → w y + F y ≤ F y) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, weightedUpperExitCount box exit w n x ω ∂fieldLaw R) ≤ F x := by
  induction n generalizing x with
  | zero =>
    simp only [weightedUpperExitCount_zero, lintegral_const, measure_univ, mul_one]
    split_ifs with hx
    · exact hexitF x hx
    · exact zero_le
  | succ n ih =>
    rw [lintegral_weightedUpperExitCount_succ hR hbox hexit hw n x]
    have hint : (∫⁻ u, (∫⁻ ω, weightedUpperExitCount box exit w n (x + u) ω
      ∂fieldLaw R) ∂intensity R) ≤
        ∫⁻ u, F (x + u) ∂intensity R := lintegral_mono fun u => ih (x + u)
    by_cases hb : x ∈ box
    · by_cases he : x ∈ exit
      · simp only [hb, he, ↓reduceIte]
        exact (add_le_add le_rfl (hint.trans (hstep x hb))).trans (hboth x hb he)
      · simp only [hb, he, ↓reduceIte, zero_add]
        exact hint.trans (hstep x hb)
    · by_cases he : x ∈ exit
      · simp only [hb, he, ↓reduceIte, add_zero]
        exact hexitF x he
      · simp only [hb, he, ↓reduceIte, add_zero]
        exact zero_le

/-- The one-step bound passes to the full weighted upper-exit sum. -/
theorem weightedUpperExit_total_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {L x : ℝ} (W : ℝ → ℝ≥0∞) (hW : Measurable W)
    (hstep : ∀ z ∈ Icc 0 L, (∫⁻ u, W (z + u) ∂intensity R) ≤ W z) :
    (∫⁻ ω, ∑' n, ∑ u ∈ testedGeneration ω
      (ExitAt (Icc 0 L) (Ioi L) x ω) n, W (position x ω u) ∂fieldLaw R) ≤ W x := by
  have hm (n : ℕ) : Measurable (weightedUpperExitCount (Icc 0 L) (Ioi L) W n x) := by
    have hp : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using
      (measurable_weightedUpperExitCount measurableSet_Icc measurableSet_Ioi hW n).comp hp
  simp_rw [← iSup_weightedUpperExitCount]
  rw [lintegral_iSup hm (fun _ _ hnm ω => weightedUpperExitCount_mono _ _ _ _ _ hnm)]
  exact iSup_le fun n => by
    apply lintegral_weightedUpperExitCount_le hR measurableSet_Icc measurableSet_Ioi hW
      (fun _ _ => le_rfl) hstep
    intro y hybox hyexit
    exact (not_lt_of_ge hybox.2 hyexit).elim

end BGW.BranchingRandomWalk.CriticalDaryOvershootMoments
