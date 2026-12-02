/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMeasures
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMeasures
import all BGW.BranchingRandomWalk.CriticalProgenyMoments
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-!
# Measurability of critical reverse-window data

Nonkilled exit evaluations, active-litter sums and the assembled and retained critical d-ary window
data are measurable. The public window-ratio measurability is owned by
`CriticalBinaryReverseExitWindowFunctionals`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Addresses carry their discrete measurable structure for exit-address point measures. -/
local instance daryInverseSpineWindowMeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤

private theorem measurable_position_joint_window (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (u : Address) :
    Measurable (fun p : ℝ × ReproductionField => position p.1 p.2 u) := by
  induction u with
  | nil => exact measurable_fst
  | cons j u ih =>
    have hd : Measurable (fun p : ℝ × ReproductionField => (p.2 []).2 (j - 1)) :=
      (measurable_pi_apply (j - 1)).comp
        (measurable_snd.comp ((measurable_pi_apply []).comp measurable_snd))
    have hp : Measurable (fun p : ℝ × ReproductionField =>
        (p.1 + (p.2 []).2 (j - 1), subfield p.2 j)) :=
      (measurable_fst.add hd).prodMk ((measurable_subfield j).comp measurable_snd)
    simpa only [position_cons, Function.comp_def] using ih.comp hp

private theorem measurableSet_upperIic_nonkilled (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L : ℝ) (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField |
      (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u} := by
  have hset : {p : ℝ × ReproductionField |
      (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u} =
      (⋂ k : Fin u.length, {p | position p.1 p.2 (u.take k.val) ≤ L}) ∩
        {p | L < position p.1 p.2 u} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · rintro ⟨hanc, hend⟩
      exact ⟨fun k => hanc k k.isLt, hend⟩
    · rintro ⟨hanc, hend⟩
      exact ⟨fun k hk => hanc ⟨k, hk⟩, hend⟩
  rw [hset]
  exact (MeasurableSet.iInter fun k : Fin u.length =>
    measurableSet_le (measurable_position_joint_window _d₀ _hd₀ (u.take k.val))
      measurable_const).inter
      (measurableSet_lt measurable_const (measurable_position_joint_window _d₀ _hd₀ u))

private theorem measurable_nonkilledOvershoot (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L : ℝ) {A : Set ℝ} (hA :
  MeasurableSet A) :
    Measurable (fun p : ℝ × ReproductionField =>
      nonkilledHighBarrierOvershootMeasure L p.1 p.2 A) := by
  classical
  have hdirac (u : Address) : Measurable (fun p : ℝ × ReproductionField =>
      Measure.dirac (position p.1 p.2 u - L) A) := by
    simp only [Measure.dirac_apply' _ hA]
    exact (Measurable.indicator measurable_const hA).comp
      ((measurable_position_joint_window _d₀ _hd₀ u).sub_const L)
  have hmem (n : ℕ) (u : Address) : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ (generation (tree p.2) n).filter (fun u =>
        (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u)} := by
    have hgen : MeasurableSet {p : ℝ × ReproductionField |
        u ∈ generation (tree p.2) n} :=
      (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp (measurable_tree.comp measurable_snd))
    rw [show {p : ℝ × ReproductionField |
        u ∈ (generation (tree p.2) n).filter (fun u =>
          (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u)} =
        {p : ℝ × ReproductionField | u ∈ generation (tree p.2) n} ∩ {p |
          (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧
            L < position p.1 p.2 u} by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Set.mem_inter_iff]]
    exact hgen.inter (measurableSet_upperIic_nonkilled _d₀ _hd₀ L u)
  simp_rw [nonkilledHighBarrierOvershootMeasure_eq_sum]
  simp only [Measure.sum_apply _ hA, Measure.finsetSum_apply]
  convert Measurable.tsum (L := SummationFilter.unconditional _) fun n =>
    Measurable.tsum (L := SummationFilter.unconditional _) fun u =>
    (hdirac u).indicator (hmem n u) using 1
  funext p
  apply tsum_congr
  intro n
  exact sum_eq_tsum_indicator _ _

private theorem measurable_nonkilledOvershoot_measure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L : ℝ) :
    Measurable (fun p : ℝ × ReproductionField =>
      nonkilledHighBarrierOvershootMeasure L p.1 p.2) := by
  exact Measure.measurable_of_measurable_coe _ fun _ hA => measurable_nonkilledOvershoot _d₀ _hd₀ L
    hA


private theorem measurable_nonkilled_integral (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L : ℝ) (f : ℝ → ℝ) (hf :
  Measurable f) :
    Measurable (fun p : ℝ × ReproductionField =>
      ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure L p.1 p.2) :=
  Measure.measurable_lintegral (by fun_prop) |>.comp
    (measurable_nonkilledOvershoot_measure _d₀ _hd₀ L)

private theorem measurable_nonkilled_integral_window (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (kj : ℕ × ℕ) :
    Measurable (fun w : CriticalReverseWindowData =>
      ∫⁻ y, ENNReal.ofReal (f y)
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)) := by
  have hp : Measurable (fun w : CriticalReverseWindowData => (w.2.2 kj, w.2.1 kj)) :=
    ((measurable_pi_apply kj).comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_pi_apply kj).comp (measurable_fst.comp measurable_snd))
  exact (measurable_nonkilled_integral _d₀ _hd₀ L f hf).comp hp

private theorem measurableSet_reverseWindowOffSpineSibling (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (kj : ℕ × ℕ) :
    MeasurableSet {d : CriticalReverseWindowStoppedData |
      criticalReverseWindowOffSpineSibling d kj} := by
  by_cases hj : 1 ≤ kj.2
  · have hdir : Measurable (fun d : CriticalReverseWindowStoppedData => d.2.1 kj.1) :=
      (measurable_pi_apply kj.1).comp (measurable_fst.comp measurable_snd)
    have hobs : Measurable (fun d : CriticalReverseWindowStoppedData => d.2.2 kj.1) :=
      (measurable_pi_apply kj.1).comp (measurable_snd.comp measurable_snd)
    have hbool : Measurable (fun d : CriticalReverseWindowStoppedData =>
        (d.2.2 kj.1).2) := measurable_snd.comp hobs
    have hcount : Measurable (fun d : CriticalReverseWindowStoppedData =>
        (d.2.2 kj.1).1.1) := (measurable_fst.comp measurable_fst).comp hobs
    have hlt : MeasurableSet {d : CriticalReverseWindowStoppedData | kj.1 < d.1} :=
      measurableSet_lt measurable_const measurable_fst
    have hne : MeasurableSet {d : CriticalReverseWindowStoppedData |
        kj.2 ≠ d.2.1 kj.1} := by
      convert ((measurableSet_singleton kj.2).preimage hdir).compl using 1
      ext d
      simp [eq_comm]
    have hb : MeasurableSet {d : CriticalReverseWindowStoppedData | (d.2.2 kj.1).2} :=
      (measurableSet_singleton true).preimage hbool
    have hc : MeasurableSet {d : CriticalReverseWindowStoppedData |
        kj.2 ≤ (d.2.2 kj.1).1.1} := measurableSet_le measurable_const hcount
    have hset : {d : CriticalReverseWindowStoppedData |
        criticalReverseWindowOffSpineSibling d kj} =
        {d | kj.1 < d.1} ∩ {d | kj.2 ≠ d.2.1 kj.1} ∩
          ({d | (d.2.2 kj.1).2} ∩ {d | kj.2 ≤ (d.2.2 kj.1).1.1}) := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, criticalReverseWindowOffSpineSibling_iff,
        hj]
      tauto
    rw [hset]
    exact (hlt.inter hne).inter (hb.inter hc)
  · have hset : {d : CriticalReverseWindowStoppedData |
        criticalReverseWindowOffSpineSibling d kj} = ∅ := by
      ext d
      simp [criticalReverseWindowOffSpineSibling_iff, hj]
    rw [hset]
    exact MeasurableSet.empty

private theorem measurableSet_reverseWindowDataSibling (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (K : ℕ) (kj : ℕ ×
  ℕ)
  :
    MeasurableSet {d : CriticalReverseWindowStoppedData |
      criticalReverseWindowDataSibling K d kj} := by
  have hset : {d : CriticalReverseWindowStoppedData |
      criticalReverseWindowDataSibling K d kj} =
      {d | criticalReverseWindowOffSpineSibling d kj} ∩
        ({d | d.1 - K < kj.1 + 1} ∩ {d | kj.1 + 1 ≤ d.1}) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, criticalReverseWindowDataSibling_iff]
  rw [hset]
  have hl : MeasurableSet {d : CriticalReverseWindowStoppedData | d.1 - K < kj.1 + 1} :=
    measurableSet_lt (measurable_fst.sub measurable_const) measurable_const
  have hr : MeasurableSet {d : CriticalReverseWindowStoppedData | kj.1 + 1 ≤ d.1} :=
    measurableSet_le measurable_const measurable_fst
  exact (measurableSet_reverseWindowOffSpineSibling _d₀ _hd₀ kj).inter (hl.inter hr)



private theorem measurable_activeSum_excluding (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (g : ℝ → ℝ) (hg :
  Measurable
  g) :
    Measurable (fun p : Reproduction × ℕ => ∑ i : Fin p.1.1,
      if i.val + 1 ≠ p.2 then g (p.1.2 i) else 0) := by
  have hd (i : ℕ) : Measurable (fun p : Reproduction × ℕ => p.1.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have hA (i : ℕ) : MeasurableSet {p : Reproduction × ℕ |
      i < p.1.1 ∧ i + 1 ≠ p.2} := by
    have hi : MeasurableSet {p : Reproduction × ℕ | i < p.1.1} :=
      (MeasurableSet.of_discrete (s := {k : ℕ | i < k})).preimage
        (measurable_fst.comp measurable_fst)
    have hn : MeasurableSet {p : Reproduction × ℕ | i + 1 ≠ p.2} := by
      convert ((measurableSet_singleton (i + 1)).preimage measurable_snd).compl using 1
      ext p
      simp [eq_comm]
    exact hi.inter hn
  have hm : Measurable (fun p : Reproduction × ℕ => ∑' i : ℕ,
      {p : Reproduction × ℕ | i < p.1.1 ∧ i + 1 ≠ p.2}.indicator
        (fun p => g (p.1.2 i)) p) :=
    Measurable.tsum fun i => ((hg.comp (hd i)).indicator (hA i))
  have heq : (fun p : Reproduction × ℕ => ∑ i : Fin p.1.1,
      if i.val + 1 ≠ p.2 then g (p.1.2 i) else 0) = fun p => ∑' i : ℕ,
      {p : Reproduction × ℕ | i < p.1.1 ∧ i + 1 ≠ p.2}.indicator
        (fun p => g (p.1.2 i)) p := by
    funext p
    rw [tsum_eq_sum (s := Finset.range p.1.1)]
    · rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp [Set.indicator, i.isLt]
    · intro b hb
      simp only [Finset.mem_range, not_lt] at hb
      simp [Set.indicator, Nat.not_lt.mpr hb]
  rw [heq]
  exact hm

private theorem nonkilledGoodOvershoot_eq_sum (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ L x : ℝ) (ω :
  ReproductionField) :
    nonkilledTiltedHighBarrierGoodOvershootMeasure (sharedShiftCriticalTilt _d₀) κ L x ω =
      Measure.sum fun n : ℕ =>
        ∑ u ∈ (generation (tree ω) n).filter (fun u =>
          ((∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) ∧
          GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log κ /
            (sharedShiftCriticalTilt _d₀)) x ω u),
          Measure.dirac (position x ω u - L) := by
  classical
  unfold nonkilledTiltedHighBarrierGoodOvershootMeasure
    nonkilledTiltedHighBarrierGoodExitAddressMeasure
  rw [Measure.map_sum (measurable_of_countable _).aemeasurable]
  congr 1
  funext n
  rw [Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
  have hf :
      (generation (tree ω) n).filter (fun u => criticalFirstUpperExit L x ω u ∧
        GoodSiblingPath (sharedShiftCriticalTilt _d₀)
          (L + 2 * Real.log κ / (sharedShiftCriticalTilt _d₀)) x ω u) =
      (generation (tree ω) n).filter (fun u =>
        ((∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) ∧
        GoodSiblingPath (sharedShiftCriticalTilt _d₀)
          (L + 2 * Real.log κ / (sharedShiftCriticalTilt _d₀)) x ω u) := by
    apply Finset.filter_congr
    intro u hu
    have hp := (mem_generation (tree ω) n u).mp hu |>.1
    simp [criticalFirstUpperExit, hp]
  rw [hf]
  apply Finset.sum_congr rfl
  intro u hu
  exact Measure.map_dirac' (measurable_of_countable _) u

private theorem measurable_nonkilledGoodOvershoot (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ L : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    Measurable (fun p : ℝ × ReproductionField =>
      nonkilledTiltedHighBarrierGoodOvershootMeasure (sharedShiftCriticalTilt _d₀) κ L p.1 p.2 A) :=
        by
  classical
  have hdirac (u : Address) : Measurable (fun p : ℝ × ReproductionField =>
      Measure.dirac (position p.1 p.2 u - L) A) := by
    simp only [Measure.dirac_apply' _ hA]
    exact (Measurable.indicator measurable_const hA).comp
      ((measurable_position_joint_window _d₀ _hd₀ u).sub_const L)
  have hmem (n : ℕ) (u : Address) : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ (generation (tree p.2) n).filter (fun u =>
        ((∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u) ∧
        GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log κ / (sharedShiftCriticalTilt
          _d₀))
          p.1 p.2 u)} := by
    have hgen : MeasurableSet {p : ℝ × ReproductionField |
        u ∈ generation (tree p.2) n} :=
      (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp (measurable_tree.comp measurable_snd))
    rw [show {p : ℝ × ReproductionField |
        u ∈ (generation (tree p.2) n).filter (fun u =>
          ((∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧ L < position p.1 p.2 u) ∧
          GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log κ /
            (sharedShiftCriticalTilt _d₀))
            p.1 p.2 u)} =
        {p : ℝ × ReproductionField | u ∈ generation (tree p.2) n} ∩ {p |
          (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧
            L < position p.1 p.2 u} ∩
        {p | GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log κ /
          (sharedShiftCriticalTilt _d₀))
          p.1 p.2 u} by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Set.mem_inter_iff, and_assoc]]
    exact (hgen.inter (measurableSet_upperIic_nonkilled _d₀ _hd₀ L u)).inter
      (measurableSet_goodSiblingPath (sharedShiftCriticalTilt _d₀)
        (L + 2 * Real.log κ / (sharedShiftCriticalTilt _d₀)) u)
  simp_rw [nonkilledGoodOvershoot_eq_sum _d₀ _hd₀]
  simp only [Measure.sum_apply _ hA, Measure.finsetSum_apply]
  convert Measurable.tsum (L := SummationFilter.unconditional _) fun n =>
    Measurable.tsum (L := SummationFilter.unconditional _) fun u =>
    (hdirac u).indicator (hmem n u) using 1
  funext p
  apply tsum_congr
  intro n
  exact sum_eq_tsum_indicator _ _

private theorem measurable_nonkilledGoodOvershoot_measure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ L : ℝ) :
    Measurable (fun p : ℝ × ReproductionField =>
      nonkilledTiltedHighBarrierGoodOvershootMeasure (sharedShiftCriticalTilt _d₀) κ L p.1 p.2) :=
        by
  exact Measure.measurable_of_measurable_coe _ fun _ hA =>
    measurable_nonkilledGoodOvershoot _d₀ _hd₀ κ L hA

private theorem measurable_nonkilledGoodIntegral_window (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (κ L : ℝ) (f : ℝ
  →
  ℝ)
    (hf : Measurable f) (kj : ℕ × ℕ) :
    Measurable (fun w : CriticalReverseWindowData =>
      ∫⁻ y, ENNReal.ofReal (f y)
        ∂nonkilledTiltedHighBarrierGoodOvershootMeasure (sharedShiftCriticalTilt _d₀) κ L (w.2.2 kj)
          (w.2.1 kj)) := by
  have hp : Measurable (fun w : CriticalReverseWindowData => (w.2.2 kj, w.2.1 kj)) :=
    ((measurable_pi_apply kj).comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_pi_apply kj).comp (measurable_fst.comp measurable_snd))
  exact Measure.measurable_lintegral (by fun_prop) |>.comp
    (measurable_nonkilledGoodOvershoot_measure _d₀ _hd₀ κ L) |>.comp hp

private theorem measurable_pi_eval_comp (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {ι α β : Type} [Countable ι]
  [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace α] [MeasurableSpace β] {g : β → ι}
    (hg : Measurable g) {F : β → ι → α} (hF : ∀ i, Measurable fun b => F b i) :
    Measurable (fun b => F b (g b)) := by
  have hjoint : Measurable (fun p : ι × β => F p.2 p.1) :=
    measurable_from_prod_countable_right hF
  exact hjoint.comp (hg.prodMk measurable_id)

private theorem measurable_criticalReverseWindowAssemble_uncurry (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L : ℝ)
  (K
  : ℕ) :
    Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
      ((Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)) =>
      criticalReverseWindowAssemble L K q.1 q.2.1 q.2.2) := by
  classical
  let reverse (k : ℕ) (hk : k < K) : Fin K := ⟨K - (k + 1), by omega⟩
  let d : ((ℝ × (Fin K → ℝ)) ×
      ((Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField))) →
      CriticalReverseWindowStoppedData := fun q =>
    (K, fun k => if hk : k < K then (q.2.1 (reverse k hk)).2 else 0,
      fun k => if hk : k < K then ((q.2.1 (reverse k hk)).1, true)
        else ((0, fun _ => 0), false))
  have hd : Measurable d := by
    dsimp [d, reverse]
    fun_prop
  have hlt {q : (ℝ × (Fin K → ℝ)) ×
      ((Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField))} {kj : ℕ × ℕ}
      (h : criticalReverseWindowDataSibling K (d q) kj) : kj.1 < K :=
    ((criticalReverseWindowOffSpineSibling_iff _ _).mp
      ((criticalReverseWindowDataSibling_iff _ _ _).mp h).1).1
  have hfun : (fun q : (ℝ × (Fin K → ℝ)) ×
      ((Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)) =>
      criticalReverseWindowAssemble L K q.1 q.2.1 q.2.2) = fun q => (d q,
    (fun kj => if criticalReverseWindowDataSibling K (d q) kj then q.2.2 kj
      else criticalEmptyField,
      fun kj => if h : criticalReverseWindowDataSibling K (d q) kj then
        L - (q.1.2 (reverse kj.1 (hlt h)) - q.1.1) +
          (q.2.1 (reverse kj.1 (hlt h))).1.2 (kj.2 - 1)
      else 0)) := by
    funext q
    rw [criticalReverseWindowAssemble_def]
  rw [hfun]
  apply Measurable.prodMk hd
  apply Measurable.prodMk
  · exact Measurable.of_eval fun kj => Measurable.ite
      ((measurableSet_reverseWindowDataSibling _d₀ _hd₀ K kj).preimage hd)
      ((measurable_pi_apply kj).comp (measurable_snd.comp measurable_snd)) measurable_const
  · apply Measurable.of_eval
    intro kj
    let f : (d ⁻¹' {d | criticalReverseWindowDataSibling K d kj}) → ℝ := fun c =>
      L - (c.1.1.2 (reverse kj.1 (hlt c.2)) - c.1.1.1) +
        (c.1.2.1 (reverse kj.1 (hlt c.2))).1.2 (kj.2 - 1)
    have hf : Measurable f := by
      by_cases hkj : kj.1 < K
      · let j : Fin K := ⟨K - (kj.1 + 1), by omega⟩
        have hf_eq : f = fun c =>
            L - (c.1.1.2 j - c.1.1.1) + (c.1.2.1 j).1.2 (kj.2 - 1) := by
          funext c
          rfl
        rw [hf_eq]
        fun_prop
      · have hempty : d ⁻¹' {d | criticalReverseWindowDataSibling K d kj} = ∅ := by
          ext c
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          intro hc
          have hle := ((criticalReverseWindowDataSibling_iff _ _ _).mp hc).2.2
          dsimp [d] at hle
          omega
        exact @measurable_of_empty _ _ _ _ (by rw [hempty]; infer_instance) f
    let g : ((d ⁻¹' {d | criticalReverseWindowDataSibling K d kj})ᶜ : Set _) → ℝ :=
      fun _ => 0
    have hg : Measurable g := measurable_const
    simpa only [g, Set.mem_preimage, Set.mem_ofPred_eq] using Measurable.dite hf hg
      ((measurableSet_reverseWindowDataSibling _d₀ _hd₀ K kj).preimage hd)

private theorem measurable_criticalReverseWindowAssemble (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) :
    Measurable (fun p : (Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField) =>
      criticalReverseWindowAssemble L K z p.1 p.2) :=
  (measurable_criticalReverseWindowAssemble_uncurry _d₀ _hd₀ L K).comp
    (measurable_const.prodMk measurable_id)

private theorem measurable_criticalReverseWindowRetain_uncurry (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L : ℝ)
  (K :
  ℕ) :
    Measurable (fun p : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData =>
      criticalReverseWindowRetain L K p.1 p.2) := by
  classical
  have hlitters : Measurable (fun w : CriticalReverseWindowData =>
      fun i : Fin K => ((w.1.2.2 (w.1.1 - (i.val + 1))).1,
        w.1.2.1 (w.1.1 - (i.val + 1)))) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.prodMk
    · apply measurable_fst.comp
      apply measurable_pi_eval_comp _d₀ _hd₀ (g := fun w : CriticalReverseWindowData => w.1.1 -
        (i.val + 1))
        (by fun_prop)
      intro k
      exact (measurable_pi_apply k).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
    · apply measurable_pi_eval_comp _d₀ _hd₀ (g := fun w : CriticalReverseWindowData => w.1.1 -
      (i.val + 1))
        (by fun_prop)
      intro k
      exact (measurable_pi_apply k).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hfields : Measurable (fun w : CriticalReverseWindowData =>
      fun kj : ℕ × ℕ => w.2.1 (kj.1 + (w.1.1 - K), kj.2)) := by
    apply Measurable.of_eval
    intro kj
    apply measurable_pi_eval_comp _d₀ _hd₀
      (g := fun w : CriticalReverseWindowData => (kj.1 + (w.1.1 - K), kj.2)) (by fun_prop)
    intro ij
    exact (measurable_pi_apply ij).comp (measurable_fst.comp measurable_snd)
  simp only [criticalReverseWindowRetain_def]
  exact (measurable_criticalReverseWindowAssemble_uncurry _d₀ _hd₀ L K).comp
    (measurable_fst.prodMk ((hlitters.prodMk hfields).comp measurable_snd))

private theorem measurable_criticalReverseWindowRetain (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) :
    Measurable (criticalReverseWindowRetain L K z) :=
  (measurable_criticalReverseWindowRetain_uncurry _d₀ _hd₀ L K).comp
    (measurable_const.prodMk measurable_id)

