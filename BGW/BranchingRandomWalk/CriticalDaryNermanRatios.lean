/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxModel
public import BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.CriticalDaryLadderNerman
import all BGW.BranchingRandomWalk.CriticalDaryLadderNerman
import BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAuxBridge

import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAcceptance
import BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAuxLine
import BGW.BranchingRandomWalk.CriticalDaryNermanRatiosAuxMoments
import BGW.BranchingRandomWalk.CriticalDaryStoppedLine
import BGW.Probability.AdaptiveSampling
import BGW.Probability.KeyRenewal
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Nerman ratios on the critical `d`-ary descending ladder lines

For the critical deterministic `d`-ary shared-shift branching random walk started at zero,
first strict lower exits generate an addressed descending ladder-line branching process. Its
count, exponential and remainder characteristics regroup onto finite first strict descending
lines. In tilt-one coordinates, the exponential and remainder line averages have almost-sure
Nerman limits expressed through strict undershoots of the tilted walk.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open AddressedNermanRatio
open CriticalDaryProgenyEstimatesAux

/-! ## Critical `d`-ary tilt-one stopped lines -/

/-- The strict descending line in tilt-one time `s = sharedShiftCriticalTilt d * t`.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def criticalDaryTiltOneStoppedLine (d : ℕ) (s : ℝ) (ω : ReproductionField) : Set Address :=
  criticalStoppedLine (s / sharedShiftCriticalTilt d) ω

/-- The count of the critical `d`-ary strict descending line at tilt-one time `s`.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def criticalDaryTiltOneStoppedLineCount (d : ℕ) (s : ℝ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  criticalStoppedLineCount (s / sharedShiftCriticalTilt d) ω

private theorem criticalDaryTiltOneStoppedLineCount_eq_encard_aux (d : ℕ) (s : ℝ)
    (ω : ReproductionField) : criticalDaryTiltOneStoppedLineCount d s ω =
    (criticalDaryTiltOneStoppedLine d s ω).encard := by
  rw [criticalDaryTiltOneStoppedLineCount, criticalStoppedLineCount, ← tsum_subtype]
  exact ENNReal.tsum_set_one _

private theorem totalSurvivingProgeny_mono_dary_aux {t q : ℝ} (htq : t ≤ q)
    (ω : ReproductionField) : totalSurvivingProgeny t ω ≤ totalSurvivingProgeny q ω := by
  unfold totalSurvivingProgeny
  apply ENNReal.tsum_le_tsum
  intro n
  norm_cast
  apply Finset.card_le_card
  intro u hu
  rw [mem_survivingGeneration] at hu ⊢
  refine ⟨hu.1, fun k => ?_⟩
  have h := hu.2 k
  rw [position_eq_add_sum_increments] at h ⊢
  linarith

private theorem ae_dary_criticalField_aux (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), ∀ u, (ω u).1 = d := by
  rw [ae_all_iff]
  intro u
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by
      norm_num [offspringMean]
      exact_mod_cast (show 1 < d by omega)))
  have hu : (fieldLaw (sharedShiftCriticalDaryLaw d hd)).map (fun ω => ω u) =
      sharedShiftCriticalDaryLaw d hd := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw (sharedShiftCriticalDaryLaw d hd)).map (fun ω => (ω u).1) =
      Measure.dirac d := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu]
    exact CriticalDaryProgenyEstimatesAux.sharedShiftLaw_map_fst _ _ _
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

private theorem ae_totalSurvivingProgeny_ne_top_dary_aux (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      totalSurvivingProgeny x ω ≠ ⊤ := by
  by_cases hx : 0 ≤ x
  · have hm : 1 < (offspringMean (Measure.dirac d)).toReal := by
      norm_num [offspringMean]
      exact_mod_cast (show 1 < d by omega)
    have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
      simp [offspringMean]
    have hI : exponentialIntensity (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d) = 1 :=
      (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    have : IsProbabilityMeasure (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d)) := isProbabilityMeasure_tiltedStepLaw_of_eq_one _ hI
    have hwalk : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)),
        firstNegative (walkPositions x ξ) ≠ ⊤ := by
      simpa only [sharedShiftCriticalDaryLaw, hmean] using
        critical_firstNegative_ne_top_ae
          (Measure.dirac d) hm hx
    exact CriticalDaryProgenyEstimatesAux.ae_totalSurvivingProgeny_ne_top_of_tendsto _ x
      (CriticalDaryProgenyEstimatesAux.tendsto_lintegral_card_survivingGeneration _
        (sharedShiftCriticalTilt_pos (by
          rw [ENNReal.toReal_natCast]
          exact_mod_cast (show 1 < d by omega))).le hI hwalk)
  · exact Filter.Eventually.of_forall fun ω => by
      rw [totalSurvivingProgeny_eq_zero_of_neg (lt_of_not_ge hx)]
      exact ENNReal.zero_ne_top

/-- Almost surely, every tilt-one stopped line is finite and every line at nonnegative time is
nonempty. This common event supports all finite-line regroupings and both Nerman ratios. -/
theorem ae_criticalDaryTiltOneStoppedLineCount_finite_and_pos (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      (∀ s : ℝ, criticalDaryTiltOneStoppedLineCount d s ω ≠ ⊤) ∧
        ∀ s : ℝ, 0 ≤ s → 0 < criticalDaryTiltOneStoppedLineCount d s ω := by
  have hfin : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      ∀ n : ℕ, totalSurvivingProgeny n ω ≠ ⊤ := by
    rw [ae_all_iff]
    intro n
    exact ae_totalSurvivingProgeny_ne_top_dary_aux d hd n
  filter_upwards [ae_criticalDaryStoppedLine_finite d hd, hfin,
    ae_dary_criticalField_aux d hd] with ω hline hωfin hdary
  have hall (t : ℝ) : 0 < criticalStoppedLineCount t ω := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hZtop : totalSurvivingProgeny (n : ℝ) ω ≠ ⊤ := hωfin n
    have hZt : totalSurvivingProgeny t ω ≠ ⊤ :=
      ne_top_of_le_ne_top hZtop (totalSurvivingProgeny_mono_dary_aux hn ω)
    have hcount : criticalStoppedLineCount t ω =
        1 + ((d : ℝ≥0∞) - 1) * totalSurvivingProgeny t ω := by
      rw [criticalStoppedLineCount_eq_firstNegativeProgeny,
        firstNegativeProgeny_eq_one_add_mul (by omega) hdary hZt]
    rw [hcount]
    simp
  constructor
  · intro s
    rw [criticalDaryTiltOneStoppedLineCount_eq_encard_aux]
    have hne : (criticalDaryTiltOneStoppedLine d s ω).encard ≠ ⊤ :=
      Set.encard_ne_top_iff.mpr (hline (s / sharedShiftCriticalTilt d))
    exact_mod_cast hne
  · intro s _
    exact hall (s / sharedShiftCriticalTilt d)

/-! ## Critical `d`-ary global characteristic sums -/

open scoped Classical in
/-- The total raw count characteristic at tilt-one time `s`, without a death indicator. Its
outer real `tsum` is zero when nonsummable; finite-line regrouping gives the line count.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def criticalDaryLadderCountCharacteristicSum (d : ℕ) (s : ℝ)
    (ω : ReproductionField) : ℝ :=
  ∑' u : Address, (BranchingProcess.rawLadderTree ω).indicator (fun u =>
    criticalDaryLadderCountCharacteristic d ω u
      (s - criticalDaryLadderPosition d ω u)) u

open scoped Classical in
/-- The total raw exponential characteristic at tilt-one time `s`. Its outer real `tsum` is
zero when nonsummable; finite-line regrouping identifies it with the direct exponential sum.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def criticalDaryLadderExponentialCharacteristicSum (d : ℕ) (s : ℝ)
    (ω : ReproductionField) : ℝ :=
  ∑' u : Address, (BranchingProcess.rawLadderTree ω).indicator (fun u =>
    criticalDaryLadderExponentialCharacteristic d ω u
      (s - criticalDaryLadderPosition d ω u)) u

open scoped Classical in
/-- The total raw remainder characteristic at tilt-one time `s`. Its outer real `tsum` is zero
when nonsummable; finite-line regrouping identifies it with AHZ's direct remainder sum.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def criticalDaryLadderRemainderCharacteristicSum (d : ℕ) (s : ℝ)
    (ω : ReproductionField) : ℝ :=
  ∑' u : Address, (BranchingProcess.rawLadderTree ω).indicator (fun u =>
    criticalDaryLadderRemainderCharacteristic d ω u
      (s - criticalDaryLadderPosition d ω u)) u

/-! ## Critical `d`-ary tilt-one line sums and regrouping -/

open scoped Classical in
/-- The sum of `exp (V'(u) + s)` over the critical `d`-ary tilt-one stopped line. Mathlib's
real `tsum` convention makes a nonsummable family zero.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def criticalDaryTiltOneStoppedLineExponentialSum (d : ℕ) (s : ℝ)
    (ω : ReproductionField) : ℝ :=
  ∑' u : Address, (criticalDaryTiltOneStoppedLine d s ω).indicator (fun u =>
    Real.exp (sharedShiftCriticalTilt d * position 0 ω u + s)) u

open scoped Classical in
/-- AHZ's remainder `-Σ (V'(u) + s) * exp (V'(u) + s)` on the critical `d`-ary strict line.
A nonsummable direct real `tsum` reads zero.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def criticalDaryTiltOneStoppedLineRemainder (d : ℕ) (s : ℝ)
    (ω : ReproductionField) : ℝ :=
  -(∑' u : Address, (criticalDaryTiltOneStoppedLine d s ω).indicator (fun u =>
    (sharedShiftCriticalTilt d * position 0 ω u + s) *
      Real.exp (sharedShiftCriticalTilt d * position 0 ω u + s)) u)

private def daryLadderChildAux (ω : ReproductionField) (u v : Address) : Prop :=
  v ∈ BranchingProcess.ladderChildren ω u

private theorem present_take_aux {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j u ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [present_cons] at hu ⊢
      exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩
private theorem position_lt_of_mem_ladderTree_aux {ω : ReproductionField} {u : Address}
    (hu : u ∈ BranchingProcess.rawLadderTree ω) {k : ℕ} (hk : k < u.length) :
    position 0 ω u < position 0 ω (u.take k) := by
  simp only [BranchingProcess.rawLadderTree, Set.mem_iUnion] at hu
  obtain ⟨n, hn⟩ := hu
  induction n generalizing u with
  | zero =>
    simp at hn; subst u; simp at hk
  | succ n ih =>
    simp only [Set.mem_ofPred_eq] at hn
    obtain ⟨p, hp, hchild⟩ := hn
    have hfinal := hchild.2.2.2.2
    by_cases hkp : k < p.length
    · have hlt := ih hkp hp
      have htake : p.take k = u.take k := by
        rw [List.prefix_iff_eq_take.mp hchild.1, List.take_take, Nat.min_eq_left hkp.le]
      rw [htake] at hlt; exact hfinal.trans hlt
    · exact hfinal.trans_le (hchild.2.2.2.1 k (Nat.le_of_not_gt hkp) hk)
private theorem mem_ladderTree_of_child_aux {ω : ReproductionField} {u v : Address}
    (hu : u ∈ BranchingProcess.rawLadderTree ω) (hchild : daryLadderChildAux ω u v) :
    v ∈ BranchingProcess.rawLadderTree ω := by
  simp only [BranchingProcess.rawLadderTree, Set.mem_iUnion] at hu ⊢; obtain ⟨n, hn⟩ := hu
  exact ⟨n + 1, u, hn, hchild⟩
private theorem exists_ladder_parent_aux (ω : ReproductionField) (v : Address)
    (hpresent : Present (tree ω) v)
    (hrecord : ∀ k < v.length, position 0 ω v < position 0 ω (v.take k))
    (hv : v ≠ []) :
    ∃ k < v.length, v.take k ∈ BranchingProcess.rawLadderTree ω ∧
      daryLadderChildAux ω (v.take k) v ∧
      ∀ j < v.length, position 0 ω (v.take k) ≤ position 0 ω (v.take j) := by
  induction hn : v.length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    subst n
    have hne : (Finset.range v.length).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (by simpa using hv))⟩
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.range v.length)
      (fun k => position 0 ω (v.take k)) hne
    have hex : ∃ k, k < v.length ∧ ∀ j < v.length,
        position 0 ω (v.take k) ≤ position 0 ω (v.take j) := by
      refine ⟨m, Finset.mem_range.mp hm, ?_⟩
      intro j hj; exact hmin j (Finset.mem_range.mpr hj)
    let k := Nat.find hex; have hk := Nat.find_spec hex
    have hkrecord : ∀ j < k, position 0 ω (v.take k) < position 0 ω (v.take j) := by
      intro j hj
      have hjk : j < v.length := hj.trans hk.1
      refine lt_of_le_of_ne (hk.2 j hjk) ?_
      intro heq
      have hp : j < v.length ∧ ∀ l < v.length,
          position 0 ω (v.take j) ≤ position 0 ω (v.take l) := by
        refine ⟨hjk, fun l hl => ?_⟩
        rw [← heq]
        exact hk.2 l hl
      have := Nat.find_min' hex hp
      omega
    have hparentmem : v.take k ∈ BranchingProcess.rawLadderTree ω := by
      by_cases hnil : v.take k = []
      · rw [hnil, BranchingProcess.rawLadderTree]; refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        rfl
      · obtain ⟨l, hl, hmem, hchild, hminl⟩ := ih (v.take k).length
          (by simp only [List.length_take]; omega) (v.take k)
          (present_take_aux hpresent k) (by
            intro j hj
            simp only [List.length_take] at hj
            have hjk : j < k := by omega
            simpa [List.take_take, Nat.min_eq_left hjk.le] using hkrecord j hjk) hnil rfl
        exact mem_ladderTree_of_child_aux hmem hchild
    refine ⟨k, hk.1, hparentmem, ?_, hk.2⟩
    exact ⟨List.take_prefix k v, by simp only [List.length_take]; omega, hpresent,
      fun j hkj hj => hk.2 j hj, hrecord k hk.1⟩
section DaryRegroup

private theorem daryRegroup_tilt_pos_aux (d : ℕ) (hd : 2 ≤ d) :
    0 < sharedShiftCriticalTilt d := by
  apply sharedShiftCriticalTilt_pos
  norm_num [offspringMean]
  exact_mod_cast (show 1 < d by omega)

private def criticalLadderCrossing_aux (d : ℕ) (_hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField) (u v : Address) : Prop :=
  u ∈ BranchingProcess.rawLadderTree ω ∧ 0 ≤ s - criticalDaryLadderPosition d ω u ∧
    daryLadderChildAux ω u v ∧ s - criticalDaryLadderPosition d ω u <
      criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u
private theorem ladderPosition_le_iff_aux (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField) (u : Address) :
    criticalDaryLadderPosition d ω u ≤ s ↔
      -(s / sharedShiftCriticalTilt d) ≤ position 0 ω u := by
  have hrho := (daryRegroup_tilt_pos_aux d hd)
  have hdiv := mul_div_cancel₀ s hrho.ne'
  change -(sharedShiftCriticalTilt d * position 0 ω u) ≤ s ↔ _
  constructor <;> intro h <;> nlinarith
private theorem lt_ladderPosition_iff_aux (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField) (v : Address) :
    s < criticalDaryLadderPosition d ω v ↔
      position 0 ω v < -(s / sharedShiftCriticalTilt d) := by
  have hrho := (daryRegroup_tilt_pos_aux d hd)
  have hdiv := mul_div_cancel₀ s hrho.ne'
  change s < -(sharedShiftCriticalTilt d * position 0 ω v) ↔ _
  constructor <;> intro h <;> nlinarith
private theorem exists_crossing_iff_aux (d : ℕ) (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (ω : ReproductionField)
    (v : Address) : (∃ u, criticalLadderCrossing_aux d hd s ω u v) ↔
      v ∈ criticalDaryTiltOneStoppedLine d s ω := by
  constructor
  · rintro ⟨u, hu, hxu, hchild, hcross⟩
    have hupos : -(s / sharedShiftCriticalTilt d) ≤ position 0 ω u :=
      (ladderPosition_le_iff_aux d hd s ω u).mp (sub_nonneg.mp hxu)
    have hvneg : position 0 ω v < -(s / sharedShiftCriticalTilt d) :=
      (lt_ladderPosition_iff_aux d hd s ω v).mp (by
        rw [sub_lt_sub_iff_right] at hcross
        exact hcross)
    simp only [criticalDaryTiltOneStoppedLine, criticalStoppedLine, Set.mem_ofPred_eq]
    refine ⟨hchild.2.2.1, ?_, hvneg⟩
    intro k hk
    by_cases hku : k < u.length
    · have hlt := position_lt_of_mem_ladderTree_aux hu hku
      have htake : u.take k = v.take k := by
        rw [List.prefix_iff_eq_take.mp hchild.1, List.take_take, Nat.min_eq_left hku.le]
      rw [htake] at hlt
      exact hupos.trans hlt.le
    · exact hupos.trans (hchild.2.2.2.1 k (Nat.le_of_not_gt hku) hk)
  · intro hv; have hv' := hv
    simp only [criticalDaryTiltOneStoppedLine, criticalStoppedLine, Set.mem_ofPred_eq] at hv'
    have hrecord : ∀ k < v.length, position 0 ω v < position 0 ω (v.take k) :=
      fun k hk => hv'.2.2.trans_le (hv'.2.1 k hk)
    have hvne : v ≠ [] := by
      intro hnil
      subst v
      have hnonneg : 0 ≤ s / sharedShiftCriticalTilt d :=
        div_nonneg hs (daryRegroup_tilt_pos_aux d hd).le
      have := hv'.2.2
      simp only [position] at this
      linarith
    obtain ⟨k, hk, humem, hchild, hmin⟩ := exists_ladder_parent_aux ω v hv'.1 hrecord hvne
    refine ⟨v.take k, humem, ?_, hchild, ?_⟩
    · have hupos := hv'.2.1 k hk
      exact sub_nonneg.mpr ((ladderPosition_le_iff_aux d hd s ω (v.take k)).mpr hupos)
    · have hvlt := (lt_ladderPosition_iff_aux d hd s ω v).mpr hv'.2.2
      rw [sub_lt_sub_iff_right]; exact hvlt
private theorem crossing_unique_aux (d : ℕ) (hd : 2 ≤ d) {s : ℝ} {ω : ReproductionField}
    {u u' v : Address}
    (hu : criticalLadderCrossing_aux d hd s ω u v)
    (hu' : criticalLadderCrossing_aux d hd s ω u' v) :
    u = u' := by
  by_contra hne
  rcases List.prefix_or_prefix_of_prefix hu.2.2.1.1 hu'.2.2.1.1 with hprefix | hprefix
  · have hlen : u.length < u'.length := by
      exact lt_of_le_of_ne (List.IsPrefix.length_le hprefix) (by
        intro heq
        exact hne (hprefix.eq_of_length heq))
    have hstrict := position_lt_of_mem_ladderTree_aux hu'.1 hlen
    have htake : u'.take u.length = u := (List.prefix_iff_eq_take.mp hprefix).symm
    rw [htake] at hstrict
    have hle := hu.2.2.1.2.2.2.1 u'.length hlen.le hu'.2.2.1.2.1
    have hvtake : v.take u'.length = u' := (List.prefix_iff_eq_take.mp hu'.2.2.1.1).symm
    rw [hvtake] at hle
    exact (not_lt_of_ge hle) hstrict
  · have hlen : u'.length < u.length := by
      exact lt_of_le_of_ne (List.IsPrefix.length_le hprefix) (by
        intro heq
        exact hne (hprefix.eq_of_length heq).symm)
    have hstrict := position_lt_of_mem_ladderTree_aux hu.1 hlen
    have htake : u.take u'.length = u' := (List.prefix_iff_eq_take.mp hprefix).symm
    rw [htake] at hstrict
    have hle := hu'.2.2.1.2.2.2.1 u.length hlen.le hu.2.2.1.2.1
    have hvtake : v.take u.length = u := (List.prefix_iff_eq_take.mp hu.2.2.1.1).symm
    rw [hvtake] at hle
    exact (not_lt_of_ge hle) hstrict
open scoped Classical in
private def criticalLadderCrossingTerm_aux (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField)
    (F : Address → Address → ℝ) (u v : Address) : ℝ :=
  if criticalLadderCrossing_aux d hd s ω u v then F u v else 0
private theorem finite_prefix_pairs_aux (d : ℕ) (_hd : 2 ≤ d) (v : Address) :
    ((fun u => (u, v)) '' {u : Address | u <+: v}).Finite := by
  apply Set.Finite.image
  apply (Set.finite_range (fun k : Fin (v.length + 1) => v.take k)).subset
  intro u hu
  have hlen := List.IsPrefix.length_le hu
  refine ⟨⟨u.length, Nat.lt_succ_of_le hlen⟩, ?_⟩
  exact (List.prefix_iff_eq_take.mp hu).symm
private theorem finite_support_crossingTerm_aux (d : ℕ) (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (ω : ReproductionField) (F : Address → Address → ℝ)
    (hfin : (criticalDaryTiltOneStoppedLine d s ω).Finite) :
    (Function.support (Function.uncurry (criticalLadderCrossingTerm_aux d hd s ω F))).Finite := by
  let line := criticalDaryTiltOneStoppedLine d s ω
  have hCover : (⋃ v ∈ line, (fun u => (u, v)) '' {u : Address | u <+: v}).Finite :=
    hfin.biUnion (fun v _ => finite_prefix_pairs_aux d hd v)
  apply hCover.subset
  rintro ⟨u, v⟩ huv
  simp only [Function.uncurry, criticalLadderCrossingTerm_aux, Function.support,
    Set.mem_ofPred_eq] at huv
  by_cases hcross : criticalLadderCrossing_aux d hd s ω u v
  · have hv : v ∈ line := (exists_crossing_iff_aux d hd hs ω v).mp ⟨u, hcross⟩
    simp only [Set.mem_iUnion]
    exact ⟨v, hv, u, hcross.2.2.1.1, rfl⟩
  · simp [hcross] at huv
private theorem tsum_crossingTerm_aux (d : ℕ) (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (ω : ReproductionField)
    (F : Address → Address → ℝ) (D : Address → ℝ)
    (hweight : ∀ u v, F u v = D v) (v : Address) :
    (∑' u, criticalLadderCrossingTerm_aux d hd s ω F u v) =
      (criticalDaryTiltOneStoppedLine d s ω).indicator D v := by
  classical
  by_cases hv : v ∈ criticalDaryTiltOneStoppedLine d s ω
  · obtain ⟨u, hu⟩ := (exists_crossing_iff_aux d hd hs ω v).mpr hv
    rw [tsum_eq_single u]
    · simp [criticalLadderCrossingTerm_aux, hu, hweight u v, Set.indicator, hv]
    · intro w hw
      by_cases hwcross : criticalLadderCrossing_aux d hd s ω w v
      · exact (hw (crossing_unique_aux d hd hwcross hu)).elim
      · simp [criticalLadderCrossingTerm_aux, hwcross]
  · have hzero : ∀ u, criticalLadderCrossingTerm_aux d hd s ω F u v = 0 := by
      intro u
      by_cases hu : criticalLadderCrossing_aux d hd s ω u v
      · exact (hv ((exists_crossing_iff_aux d hd hs ω v).mp ⟨u, hu⟩)).elim
      · simp [criticalLadderCrossingTerm_aux, hu]
    simp [hzero, Set.indicator, hv]
private theorem regroup_tsum_aux (d : ℕ) (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (ω : ReproductionField)
    (F : Address → Address → ℝ) (D : Address → ℝ)
    (hweight : ∀ u v, F u v = D v) (hfin : (criticalDaryTiltOneStoppedLine d s ω).Finite) :
    (∑' u, ∑' v, criticalLadderCrossingTerm_aux d hd s ω F u v) =
      ∑' v, (criticalDaryTiltOneStoppedLine d s ω).indicator D v := by
  have hsummable : Summable (Function.uncurry (criticalLadderCrossingTerm_aux d hd s ω F)) :=
    summable_of_hasFiniteSupport (finite_support_crossingTerm_aux d hd hs ω F hfin)
  rw [← hsummable.tsum_comm]
  exact tsum_congr (tsum_crossingTerm_aux d hd hs ω F D hweight)
open scoped Classical in
private def weightedCharacteristic_aux (d : ℕ) (_hd : 2 ≤ d) (ω : ReproductionField)
    (F : Address → Address → ℝ)
    (u : Address) (x : ℝ) : ℝ := if 0 ≤ x then ∑' v : Address,
    {v | daryLadderChildAux ω u v ∧
      x < criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u}.indicator (F u) v
  else 0
private theorem weightedCharacteristic_flat_aux (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField)
    (F : Address → Address → ℝ) (u : Address) :
    (BranchingProcess.rawLadderTree ω).indicator (fun u =>
      weightedCharacteristic_aux d hd ω F u (s - criticalDaryLadderPosition d ω u)) u =
      ∑' v, criticalLadderCrossingTerm_aux d hd s ω F u v := by
  classical
  by_cases hu : u ∈ BranchingProcess.rawLadderTree ω
  · rw [Set.indicator_of_mem hu]
    by_cases hx : 0 ≤ s - criticalDaryLadderPosition d ω u
    · rw [weightedCharacteristic_aux]
      simp only [hx, ite_true]
      apply tsum_congr
      intro v
      by_cases hc : daryLadderChildAux ω u v ∧
          s - criticalDaryLadderPosition d ω u <
            criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u
      · have hcross : criticalLadderCrossing_aux d hd s ω u v := ⟨hu, hx, hc.1, hc.2⟩
        simp only [Set.indicator, Set.mem_ofPred_eq, criticalLadderCrossingTerm_aux,
          hc, hcross, and_true, ite_true]
      · have hncross : ¬criticalLadderCrossing_aux d hd s ω u v := by
          intro h; exact hc ⟨h.2.2.1, h.2.2.2⟩
        simp only [Set.indicator, Set.mem_ofPred_eq, criticalLadderCrossingTerm_aux,
          hc, hncross, ite_false]
    · simp [weightedCharacteristic_aux, criticalLadderCrossingTerm_aux,
        criticalLadderCrossing_aux, hu, hx]
  · simp [criticalLadderCrossingTerm_aux, criticalLadderCrossing_aux, Set.indicator, hu]
private theorem finite_line_of_count_ne_top_aux (d : ℕ) (_hd : 2 ≤ d) {s : ℝ}
    {ω : ReproductionField}
    (hfin : criticalDaryTiltOneStoppedLineCount d s ω ≠ ⊤) :
    (criticalDaryTiltOneStoppedLine d s ω).Finite := by
  rw [criticalDaryTiltOneStoppedLineCount_eq_encard_aux d] at hfin
  apply Set.encard_ne_top_iff.mp; exact_mod_cast hfin
end DaryRegroup

/-- Under a finite-line hypothesis, unique assignment to preceding ladder vertices regroups
Nerman's count denominator as AHZ's stopped-line count at nonnegative global time. -/
theorem criticalDaryLadderCountCharacteristicSum_eq (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField) (hs : 0 ≤ s)
    (hfin : criticalDaryTiltOneStoppedLineCount d s ω ≠ ⊤) :
    criticalDaryLadderCountCharacteristicSum d s ω =
      (criticalDaryTiltOneStoppedLineCount d s ω).toReal := by
  have hline := finite_line_of_count_ne_top_aux d hd hfin
  let F : Address → Address → ℝ := fun _ _ => 1
  calc
    criticalDaryLadderCountCharacteristicSum d s ω =
        ∑' u, (BranchingProcess.rawLadderTree ω).indicator (fun u =>
          weightedCharacteristic_aux d hd ω F u
            (s - criticalDaryLadderPosition d ω u)) u := by
      rfl
    _ = ∑' u, ∑' v, criticalLadderCrossingTerm_aux d hd s ω F u v :=
      tsum_congr (weightedCharacteristic_flat_aux d hd s ω F)
    _ = ∑' v, (criticalDaryTiltOneStoppedLine d s ω).indicator (fun _ => (1 : ℝ)) v :=
      regroup_tsum_aux d hd hs ω F (fun _ => 1) (fun _ _ => rfl) hline
    _ = (criticalDaryTiltOneStoppedLineCount d s ω).toReal := by
      rw [criticalDaryTiltOneStoppedLineCount_eq_encard_aux d]
      rw [← hline.coe_toFinset, Set.encard_coe_eq_coe_finsetCard, ← tsum_subtype]
      simp

/-- For a finite line at nonnegative time, regrouping by preceding ladder vertex identifies the
global exponential characteristic with AHZ's displayed numerator [AidekonHuZindy2013]. -/
theorem criticalDaryLadderExponentialCharacteristicSum_eq (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField) (hs : 0 ≤ s)
    (hfin : criticalDaryTiltOneStoppedLineCount d s ω ≠ ⊤) :
    criticalDaryLadderExponentialCharacteristicSum d s ω =
      criticalDaryTiltOneStoppedLineExponentialSum d s ω := by
  have hline := finite_line_of_count_ne_top_aux d hd hfin
  let F : Address → Address → ℝ := fun u v => Real.exp
    (s - criticalDaryLadderPosition d ω u -
      (criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u))
  let D : Address → ℝ := fun v => Real.exp (sharedShiftCriticalTilt d * position 0 ω v + s)
  have hweight : ∀ u v, F u v = D v := by
    intro u v
    simp only [F, D]
    congr 1
    have hu : criticalDaryLadderPosition d ω u =
        -(sharedShiftCriticalTilt d * position 0 ω u) := rfl
    have hv : criticalDaryLadderPosition d ω v =
        -(sharedShiftCriticalTilt d * position 0 ω v) := rfl
    rw [hu, hv]
    ring
  calc
    criticalDaryLadderExponentialCharacteristicSum d s ω =
        ∑' u, (BranchingProcess.rawLadderTree ω).indicator (fun u =>
          weightedCharacteristic_aux d hd ω F u
            (s - criticalDaryLadderPosition d ω u)) u := by
      rfl
    _ = ∑' u, ∑' v, criticalLadderCrossingTerm_aux d hd s ω F u v :=
      tsum_congr (weightedCharacteristic_flat_aux d hd s ω F)
    _ = ∑' v, (criticalDaryTiltOneStoppedLine d s ω).indicator D v :=
      regroup_tsum_aux d hd hs ω F D hweight hline
    _ = criticalDaryTiltOneStoppedLineExponentialSum d s ω := rfl

/-- For a finite line at nonnegative time, regrouping by preceding ladder vertex identifies the
global remainder characteristic with AHZ's `η_s`. Negative global time is excluded. -/
theorem criticalDaryLadderRemainderCharacteristicSum_eq (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (ω : ReproductionField) (hs : 0 ≤ s)
    (hfin : criticalDaryTiltOneStoppedLineCount d s ω ≠ ⊤) :
    criticalDaryLadderRemainderCharacteristicSum d s ω =
      criticalDaryTiltOneStoppedLineRemainder d s ω := by
  have hline := finite_line_of_count_ne_top_aux d hd hfin
  let F : Address → Address → ℝ := fun u v =>
    (criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u -
      (s - criticalDaryLadderPosition d ω u)) * Real.exp
        (s - criticalDaryLadderPosition d ω u -
          (criticalDaryLadderPosition d ω v - criticalDaryLadderPosition d ω u))
  let D : Address → ℝ := fun v => -((sharedShiftCriticalTilt d * position 0 ω v + s) *
    Real.exp (sharedShiftCriticalTilt d * position 0 ω v + s))
  have hweight : ∀ u v, F u v = D v := by
    intro u v
    simp only [F, D]
    change (-(sharedShiftCriticalTilt d * position 0 ω v) -
      -(sharedShiftCriticalTilt d * position 0 ω u) -
      (s - -(sharedShiftCriticalTilt d * position 0 ω u))) *
      Real.exp (s - -(sharedShiftCriticalTilt d * position 0 ω u) -
        (-(sharedShiftCriticalTilt d * position 0 ω v) -
          -(sharedShiftCriticalTilt d * position 0 ω u))) = _
    ring_nf
  calc
    criticalDaryLadderRemainderCharacteristicSum d s ω =
        ∑' u, (BranchingProcess.rawLadderTree ω).indicator (fun u =>
          weightedCharacteristic_aux d hd ω F u
            (s - criticalDaryLadderPosition d ω u)) u := by
      rfl
    _ = ∑' u, ∑' v, criticalLadderCrossingTerm_aux d hd s ω F u v :=
      tsum_congr (weightedCharacteristic_flat_aux d hd s ω F)
    _ = ∑' v, (criticalDaryTiltOneStoppedLine d s ω).indicator D v :=
      regroup_tsum_aux d hd hs ω F D hweight hline
    _ = -(∑' v, (criticalDaryTiltOneStoppedLine d s ω).indicator (fun v =>
        (sharedShiftCriticalTilt d * position 0 ω v + s) *
          Real.exp (sharedShiftCriticalTilt d * position 0 ω v + s)) v) := by
      rw [← tsum_neg]
      apply tsum_congr
      intro v
      by_cases hv : v ∈ criticalDaryTiltOneStoppedLine d s ω <;>
        simp [D, Set.indicator, hv]
    _ = criticalDaryTiltOneStoppedLineRemainder d s ω := rfl

/-- The real critical `d`-ary line average whose Nerman numerator is `rho * E[U]`. Empty or
infinite counts have `.toReal` zero, so the totalized denominator and quotient are zero.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def criticalDaryTiltOneStoppedLineExponentialAverage (d : ℕ) (s : ℝ)
    (ω : ReproductionField) : ℝ :=
  criticalDaryTiltOneStoppedLineExponentialSum d s ω /
    (criticalDaryTiltOneStoppedLineCount d s ω).toReal

/-- The critical `d`-ary remainder divided only by the stopped-line count, before its later
`1 / s` normalization. Empty or infinite counts give totalized quotient zero.
Law-free totalizations are meaningful for `2 ≤ d`: at `d = 1` the tilt is `0`
and `s / 0 = 0`; at `d = 0` the totalized tilt is `1`. -/
def criticalDaryTiltOneStoppedLineRemainderAverage (d : ℕ) (s : ℝ)
    (ω : ReproductionField) : ℝ :=
  criticalDaryTiltOneStoppedLineRemainder d s ω /
    (criticalDaryTiltOneStoppedLineCount d s ω).toReal

/-! ## Critical `d`-ary Nerman constants and their evaluations -/

/-- The Nerman numerator, using the strict undershoot under the critical `d`-ary tilted walk. -/
def criticalDaryNermanNumerator (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  sharedShiftCriticalTilt d *
    ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)

/-- The Nerman denominator, using the same strict undershoot and critical `d`-ary step law. -/
def criticalDaryNermanDenominator (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  (∫ ξ : ℕ → ℝ, Real.exp (sharedShiftCriticalTilt d *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) - 1

/-- The source-facing Nerman ratio `rho * E[U] / (E[exp (rho * U)] - 1)`. -/
def criticalDaryNermanRatioLimit (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  criticalDaryNermanNumerator d hd / criticalDaryNermanDenominator d hd

/-- The second strict-undershoot moment entering the Nerman remainder-average limit. -/
def criticalDaryNermanRemainderNumerator (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  (sharedShiftCriticalTilt d ^ 2 / 2) *
    ∫ ξ : ℕ → ℝ, (firstNegativeUndershoot (walkPositions 0 ξ)) ^ 2
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)

/-- The strict undershoot has an integrable second moment under the critical `d`-ary tilted walk.
This supports both the second-moment numerator and its initial-line mean. -/
theorem integrable_criticalDaryUndershoot_sq (d : ℕ) (hd : 2 ≤ d) :
    Integrable (fun ξ : ℕ → ℝ =>
      (firstNegativeUndershoot (walkPositions 0 ξ)) ^ 2)
      (Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
    (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hint : Integrable (fun x : ℝ => x ^ 2)
      (expMeasure (1 - sharedShiftCriticalTilt d)) :=
    CriticalDaryNermanRatiosAux.integrable_expMeasure_natPow _ ha 2
  rw [← criticalDaryStepLaw_map_undershoot d hd] at hint
  have hcomp := hint.comp_aemeasurable
    (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable
  simpa only [Function.comp_def] using hcomp

/-- The source-facing limit of the critical `d`-ary remainder divided by the line count. -/
def criticalDaryNermanRemainderRatioLimit (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  criticalDaryNermanRemainderNumerator d hd / criticalDaryNermanDenominator d hd

/-- Explicit value `rho/lambda` of the critical `d`-ary Nerman denominator. -/
theorem criticalDaryNermanDenominator_eq (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryNermanDenominator d hd =
      sharedShiftCriticalTilt d / sharedShiftCriticalRate d := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
    (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hρ : sharedShiftCriticalTilt d < 1 - sharedShiftCriticalTilt d := by
    rw [← (criticalDaryLaw_isCriticalLaw d hd).params.a_eq]
    exact (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_a
  have hdiff : (1 - sharedShiftCriticalTilt d) - sharedShiftCriticalTilt d =
      sharedShiftCriticalRate d := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  have hrate : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  have hmap := criticalDaryStepLaw_map_undershoot d hd
  have heq : (∫ ξ : ℕ → ℝ, Real.exp (sharedShiftCriticalTilt d *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) =
        ∫ x : ℝ, Real.exp (sharedShiftCriticalTilt d * x)
          ∂expMeasure (1 - sharedShiftCriticalTilt d) := by
    rw [← hmap]
    exact (integral_map
      (f := fun x : ℝ => Real.exp (sharedShiftCriticalTilt d * x))
      (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable
        (by fun_prop)).symm
  rw [criticalDaryNermanDenominator, heq,
    CriticalDaryNermanRatiosAux.integral_expMeasure_exp _ _ ha hρ, hdiff]
  field_simp [hrate.ne']
  nlinarith

/-- Explicit value `rho/(1-rho)` of the exponential-ratio numerator. -/
theorem criticalDaryNermanNumerator_eq (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryNermanNumerator d hd =
      sharedShiftCriticalTilt d / (1 - sharedShiftCriticalTilt d) := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
    (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hmap := criticalDaryStepLaw_map_undershoot d hd
  have heq : (∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) =
        ∫ x : ℝ, x ∂expMeasure (1 - sharedShiftCriticalTilt d) := by
    rw [← hmap]
    exact (integral_map (f := fun x : ℝ => x)
      (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable
        (by fun_prop)).symm
  have hmoment := CriticalDaryNermanRatiosAux.integral_expMeasure_natPow _ ha 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hmoment
  rw [criticalDaryNermanNumerator, heq, hmoment]
  ring

/-- Explicit value `(rho/(1-rho))^2` of the second-moment numerator. -/
theorem criticalDaryNermanRemainderNumerator_eq (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryNermanRemainderNumerator d hd =
      (sharedShiftCriticalTilt d / (1 - sharedShiftCriticalTilt d)) ^ 2 := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
    (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hmap := criticalDaryStepLaw_map_undershoot d hd
  have heq : (∫ ξ : ℕ → ℝ, (firstNegativeUndershoot (walkPositions 0 ξ)) ^ 2
      ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd)) =
        ∫ x : ℝ, x ^ 2 ∂expMeasure (1 - sharedShiftCriticalTilt d) := by
    rw [← hmap]
    exact (integral_map (f := fun x : ℝ => x ^ 2)
      (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable
        (by fun_prop)).symm
  rw [criticalDaryNermanRemainderNumerator, heq,
    CriticalDaryNermanRatiosAux.integral_expMeasure_natPow _ ha 2]
  norm_num [Nat.factorial]
  field_simp [ha.ne']

/-- Explicit value `lambda/(1-rho)` of the exponential-average limit. -/
theorem criticalDaryNermanRatioLimit_eq (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryNermanRatioLimit d hd =
      sharedShiftCriticalRate d / (1 - sharedShiftCriticalTilt d) := by
  rw [criticalDaryNermanRatioLimit, criticalDaryNermanNumerator_eq,
    criticalDaryNermanDenominator_eq]
  have hρ : 0 < sharedShiftCriticalTilt d := by
    apply sharedShiftCriticalTilt_pos
    norm_num [offspringMean]
    exact_mod_cast (show 1 < d by omega)
  have ha : 0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
    (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hrate : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  field_simp [hρ.ne', ha.ne', hrate.ne']

/-- Explicit value `rho/d` of the remainder-average limit. -/
theorem criticalDaryNermanRemainderRatioLimit_eq (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryNermanRemainderRatioLimit d hd = sharedShiftCriticalTilt d / (d : ℝ) := by
  rw [criticalDaryNermanRemainderRatioLimit,
    criticalDaryNermanRemainderNumerator_eq, criticalDaryNermanDenominator_eq]
  have hρ : 0 < sharedShiftCriticalTilt d := by
    apply sharedShiftCriticalTilt_pos
    norm_num [offspringMean]
    exact_mod_cast (show 1 < d by omega)
  have ha : 0 < 1 - sharedShiftCriticalTilt d := sub_pos.mpr
    (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hrate : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  field_simp [hρ.ne', ha.ne', hrate.ne', hd0]
  nlinarith [criticalDary_rate_mul_eq_laplaceRate_sq d]

/-- The exponentially weighted count characteristic has the Nerman denominator as its mean.
The sum is over AHZ's initial line and each weight is `1 - exp (V'(u))`. -/
theorem integral_criticalDaryStoppedLine_one_sub_exp (d : ℕ) (hd : 2 ≤ d) :
    (∫ ω : ReproductionField, ∑' u : Address,
      (criticalStoppedLine 0 ω).indicator (fun u =>
        1 - Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) = criticalDaryNermanDenominator d hd := by
  simpa only [criticalStoppedLine, NermanRatiosAux.rawLine, neg_zero,
    criticalDaryNermanDenominator] using
    CriticalDaryNermanRatiosAux.criticalDary_line_one_sub_exp_aux d hd

/-- The exponentially weighted overshoot characteristic has the Nerman numerator as its mean.
Its summand on AHZ's initial line is `-V'(u) * exp (V'(u))`. -/
theorem integral_criticalDaryStoppedLine_neg_tiltedPosition_mul_exp
    (d : ℕ) (hd : 2 ≤ d) :
    (∫ ω : ReproductionField, ∑' u : Address,
      (criticalStoppedLine 0 ω).indicator (fun u =>
        -(sharedShiftCriticalTilt d * position 0 ω u) *
          Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) = criticalDaryNermanNumerator d hd := by
  simpa only [criticalStoppedLine, NermanRatiosAux.rawLine, neg_zero,
    criticalDaryNermanNumerator] using
    CriticalDaryNermanRatiosAux.criticalDary_line_neg_tiltedPosition_mul_exp_aux d hd

/-- The weighted second-overshoot characteristic has mean `(rho^2/2) * E[U^2]`.
Its summand on AHZ's initial line is `(V'(u))^2/2 * exp (V'(u))`. -/
theorem integral_criticalDaryStoppedLine_sq_tiltedPosition_mul_exp
    (d : ℕ) (hd : 2 ≤ d) :
    (∫ ω : ReproductionField, ∑' u : Address,
      (criticalStoppedLine 0 ω).indicator (fun u =>
        (sharedShiftCriticalTilt d * position 0 ω u) ^ 2 / 2 *
          Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) =
        criticalDaryNermanRemainderNumerator d hd := by
  have h := CriticalDaryNermanRatiosAux.criticalDary_line_sq_tiltedPosition_mul_exp_aux d hd
    (integrable_criticalDaryUndershoot_sq d hd)
  simpa only [criticalStoppedLine, NermanRatiosAux.rawLine, neg_zero,
    criticalDaryNermanRemainderNumerator] using h

/-- The Nerman denominator is strictly positive for every critical `d`-ary tilted walk. This
records nondegeneracy explicitly rather than relying on division's junk value. -/
theorem criticalDaryNermanDenominator_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < criticalDaryNermanDenominator d hd := by
  rw [criticalDaryNermanDenominator_eq]
  have hρ : 0 < sharedShiftCriticalTilt d := by
    apply sharedShiftCriticalTilt_pos
    norm_num [offspringMean]
    exact_mod_cast (show 1 < d by omega)
  have hrate : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  positivity

/-! ## Critical `d`-ary almost-sure Nerman ratios -/

/-- [Nerman1981], Theorem 6.3, applied with `alpha = 1` and infinite lifetimes: in tilt-one
coordinates, almost surely on the critical `d`-ary field, the exponential line average tends to
`rho * E[U] / (E[exp (rho * U)] - 1)`. -/
theorem ae_tendsto_criticalDaryTiltOneStoppedLineExponentialAverage
    (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      Tendsto (fun s : ℝ => criticalDaryTiltOneStoppedLineExponentialAverage d s ω) atTop
        (𝓝 (criticalDaryNermanRatioLimit d hd)) := by
  let _ := isProbabilityMeasure_criticalDaryLadderModel_law d hd
  have hcount : (∫ ω : ReproductionField, ∑' u : Address,
      (NermanRatiosAux.rawLine 0 ω).indicator (fun u =>
        1 - Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) = criticalDaryNermanDenominator d hd := by
    simpa only [criticalStoppedLine, NermanRatiosAux.rawLine, neg_zero] using
      integral_criticalDaryStoppedLine_one_sub_exp d hd
  have hexp : (∫ ω : ReproductionField, ∑' u : Address,
      (NermanRatiosAux.rawLine 0 ω).indicator (fun u =>
        -(sharedShiftCriticalTilt d * position 0 ω u) *
          Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) = criticalDaryNermanNumerator d hd := by
    simpa only [criticalStoppedLine, NermanRatiosAux.rawLine, neg_zero] using
      integral_criticalDaryStoppedLine_neg_tiltedPosition_mul_exp d hd
  have hI : 0 < (criticalDaryLadderModel d hd).discountedExpectation
      (criticalDaryAddressedCountCharacteristic d hd) := by
    rw [CriticalDaryNermanRatiosAuxBridge.count_discountedExpectation_eq_line, hcount]
    exact criticalDaryNermanDenominator_pos d hd
  refine BranchingProcess.ae_regrouped_ratio_of_regular _ _ (fun ω _ => ω)
    (criticalDaryLadderModel d hd) rfl
    (criticalDaryLadderModel_hasReproductionIntensity d hd)
    (criticalDaryLadderModel_positiveBirths d hd) (criticalDaryLadderModel_nonLattice d hd)
    (criticalDaryLadderModel_malthusianOne d hd)
    (criticalDaryLadderModel_finiteExpectedLitter d hd)
    (criticalDaryLadderModel_positiveFiniteDiscountedMeanAge d hd) _ _
    (criticalDaryLadderModel_regularCharacteristic_exponential d hd)
    (criticalDaryLadderModel_regularCharacteristic_count d hd)
    (iIndepFun_criticalDaryLadderModel_count_exponential d hd) hI
    (ae_criticalDaryLadder_survival d hd) ?_
    (fun s ω f => criticalDaryLadderModel_exponentialSum_filler_invariant d hd ω f _ s)
    (fun s ω f => criticalDaryLadderModel_countSum_filler_invariant d hd ω f _ s) ?_
  · rw [CriticalDaryNermanRatiosAuxBridge.exponential_discountedExpectation_eq_line,
      CriticalDaryNermanRatiosAuxBridge.count_discountedExpectation_eq_line, hexp, hcount]
    rfl
  · filter_upwards [CriticalDaryLadderNermanAux.ae_daryLadderChildren_finite d hd,
      ae_criticalDaryTiltOneStoppedLineCount_finite_and_pos d hd] with ω hloc hline
    intro s hs
    have hloc' : ∀ a ∈ BranchingProcess.rawLadderTree ω, (BranchingProcess.ladderChildren ω a).Finite :=
      fun a _ => hloc a
    have he : (criticalDaryLadderModel d hd).characteristicSum
        (criticalDaryAddressedExponentialCharacteristic d hd) s (ω, fun _ => ω) =
          criticalDaryLadderExponentialCharacteristicSum d s ω :=
      CriticalDaryNermanRatiosAuxBridge.exponential_characteristicSum_eq_raw d hd s ω hloc'
    have hc : (criticalDaryLadderModel d hd).characteristicSum
        (criticalDaryAddressedCountCharacteristic d hd) s (ω, fun _ => ω) =
          criticalDaryLadderCountCharacteristicSum d s ω :=
      CriticalDaryNermanRatiosAuxBridge.count_characteristicSum_eq_raw d hd s ω hloc'
    exact ⟨he.trans (criticalDaryLadderExponentialCharacteristicSum_eq d hd s ω hs (hline.1 s)),
      hc.trans (criticalDaryLadderCountCharacteristicSum_eq d hd s ω hs (hline.1 s))⟩

/-- Nerman's second ratio: almost surely, the critical `d`-ary remainder divided by the stopped
line count tends to its second-moment numerator divided by the Nerman denominator. -/
theorem ae_tendsto_criticalDaryTiltOneStoppedLineRemainderAverage
    (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      Tendsto (fun s : ℝ => criticalDaryTiltOneStoppedLineRemainderAverage d s ω) atTop
        (𝓝 (criticalDaryNermanRemainderRatioLimit d hd)) := by
  let _ := isProbabilityMeasure_criticalDaryLadderModel_law d hd
  have hcount : (∫ ω : ReproductionField, ∑' u : Address,
      (NermanRatiosAux.rawLine 0 ω).indicator (fun u =>
        1 - Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) = criticalDaryNermanDenominator d hd := by
    simpa only [criticalStoppedLine, NermanRatiosAux.rawLine, neg_zero] using
      integral_criticalDaryStoppedLine_one_sub_exp d hd
  have hrem : (∫ ω : ReproductionField, ∑' u : Address,
      (NermanRatiosAux.rawLine 0 ω).indicator (fun u =>
        (sharedShiftCriticalTilt d * position 0 ω u) ^ 2 / 2 *
          Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u
      ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)) =
        criticalDaryNermanRemainderNumerator d hd := by
    simpa only [criticalStoppedLine, NermanRatiosAux.rawLine, neg_zero] using
      integral_criticalDaryStoppedLine_sq_tiltedPosition_mul_exp d hd
  have hI : 0 < (criticalDaryLadderModel d hd).discountedExpectation
      (criticalDaryAddressedCountCharacteristic d hd) := by
    rw [CriticalDaryNermanRatiosAuxBridge.count_discountedExpectation_eq_line, hcount]
    exact criticalDaryNermanDenominator_pos d hd
  refine BranchingProcess.ae_regrouped_ratio_of_regular _ _ (fun ω _ => ω)
    (criticalDaryLadderModel d hd) rfl
    (criticalDaryLadderModel_hasReproductionIntensity d hd)
    (criticalDaryLadderModel_positiveBirths d hd) (criticalDaryLadderModel_nonLattice d hd)
    (criticalDaryLadderModel_malthusianOne d hd)
    (criticalDaryLadderModel_finiteExpectedLitter d hd)
    (criticalDaryLadderModel_positiveFiniteDiscountedMeanAge d hd) _ _
    (criticalDaryLadderModel_regularCharacteristic_remainder d hd)
    (criticalDaryLadderModel_regularCharacteristic_count d hd)
    (iIndepFun_criticalDaryLadderModel_count_remainder d hd) hI
    (ae_criticalDaryLadder_survival d hd) ?_
    (fun s ω f => criticalDaryLadderModel_remainderSum_filler_invariant d hd ω f _ s)
    (fun s ω f => criticalDaryLadderModel_countSum_filler_invariant d hd ω f _ s) ?_
  · rw [CriticalDaryNermanRatiosAuxBridge.remainder_discountedExpectation_eq_line,
      CriticalDaryNermanRatiosAuxBridge.count_discountedExpectation_eq_line, hrem, hcount]
    rfl
  · filter_upwards [CriticalDaryLadderNermanAux.ae_daryLadderChildren_finite d hd,
      ae_criticalDaryTiltOneStoppedLineCount_finite_and_pos d hd] with ω hloc hline
    intro s hs
    have hloc' : ∀ a ∈ BranchingProcess.rawLadderTree ω, (BranchingProcess.ladderChildren ω a).Finite :=
      fun a _ => hloc a
    have hr : (criticalDaryLadderModel d hd).characteristicSum
        (criticalDaryAddressedRemainderCharacteristic d hd) s (ω, fun _ => ω) =
          criticalDaryLadderRemainderCharacteristicSum d s ω :=
      CriticalDaryNermanRatiosAuxBridge.remainder_characteristicSum_eq_raw d hd s ω hloc'
    have hc : (criticalDaryLadderModel d hd).characteristicSum
        (criticalDaryAddressedCountCharacteristic d hd) s (ω, fun _ => ω) =
          criticalDaryLadderCountCharacteristicSum d s ω :=
      CriticalDaryNermanRatiosAuxBridge.count_characteristicSum_eq_raw d hd s ω hloc'
    exact ⟨hr.trans (criticalDaryLadderRemainderCharacteristicSum_eq d hd s ω hs (hline.1 s)),
      hc.trans (criticalDaryLadderCountCharacteristicSum_eq d hd s ω hs (hline.1 s))⟩

/-- After the additional `1/s` normalization, the critical `d`-ary remainder divided by `s`
and the stopped-line count tends almost surely to zero. -/
theorem ae_tendsto_criticalDaryTiltOneStoppedLineRemainder_div
    (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      Tendsto (fun s : ℝ => criticalDaryTiltOneStoppedLineRemainder d s ω /
        (s * (criticalDaryTiltOneStoppedLineCount d s ω).toReal)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_criticalDaryTiltOneStoppedLineRemainderAverage d hd] with ω hω
  have hmul := hω.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [mul_zero] at hmul
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [criticalDaryTiltOneStoppedLineRemainderAverage, div_eq_mul_inv]
  field_simp [hs.ne']

end BGW.BranchingRandomWalk
