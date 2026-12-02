/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.BranchingRandomWalk.CriticalBinaryField
public import BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
import BGW.BranchingRandomWalk.AddressedNermanRatio
import BGW.BranchingRandomWalk.CriticalBinaryNermanRatiosAux
import BGW.BranchingRandomWalk.CriticalBinaryNermanRatiosAuxNerman
public import BGW.BranchingRandomWalk.CriticalUndershoot
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-!
# Nerman ratios on the critical binary descending ladder lines
For the critical binary shared-shift branching random walk started at zero, first strict lower
exits generate an addressed descending ladder-line branching process. Its count, exponential and
remainder characteristics regroup onto the first strict descending lines when those lines are
finite. In tilt-one coordinates, the exponential and remainder line averages have almost-sure
Nerman limits expressed through strict undershoots of the tilted walk. These are specializations
of [Nerman1981], Theorem 6.3, as applied by [AidekonHuZindy2013].
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite
/-! ## Tilt-one stopped lines -/
/-- The strict descending line in tilt-one time `s = criticalBinaryTilt * t`. -/
def criticalTiltOneStoppedLine (s : ℝ) (ω : ReproductionField) : Set Address :=
  criticalStoppedLine (s / criticalBinaryTilt) ω
/-- The count of `criticalTiltOneStoppedLine s`. -/
def criticalTiltOneStoppedLineCount (s : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  criticalStoppedLineCount (s / criticalBinaryTilt) ω
/-- The tilt-one stopped-line count is the extended cardinality of the stopped line. -/
theorem criticalTiltOneStoppedLineCount_eq_encard (s : ℝ)
    (ω : ReproductionField) : criticalTiltOneStoppedLineCount s ω =
    (criticalTiltOneStoppedLine s ω).encard := by
  rw [criticalTiltOneStoppedLineCount, criticalStoppedLineCount, ← tsum_subtype]
  exact ENNReal.tsum_set_one _
private theorem totalSurvivingProgeny_mono_aux {t q : ℝ} (htq : t ≤ q)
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
private theorem ae_binary_criticalField_aux : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
    ∀ u, (ω u).1 = 2 := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω u) =
      sharedShiftCriticalBinaryLaw := Measure.infinitePi_map_eval _ u
  have h : ((fieldLaw sharedShiftCriticalBinaryLaw).map fun ω => (ω u).1) =
      Measure.dirac 2 := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu,
      sharedShiftCriticalBinaryLaw_map_fst]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, h, ae_dirac_iff hs]
/-- Almost surely, every tilt-one stopped line is finite and every line at nonnegative time is
nonempty. This common event supports the finite-line regroupings and both Nerman ratios. -/
theorem ae_criticalTiltOneStoppedLineCount_finite_and_pos :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      (∀ s : ℝ, criticalTiltOneStoppedLineCount s ω ≠ ⊤) ∧
        ∀ s : ℝ, 0 ≤ s → 0 < criticalTiltOneStoppedLineCount s ω := by
  -- The finite-line event combines with the binary `Z + 1` identity to supply a
  -- positive denominator and the required Nerman ratios.
  have hfin : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∀ n : ℕ, totalSurvivingProgeny n ω ≠ ⊤ := by
    rw [ae_all_iff]
    intro n
    exact ae_totalSurvivingProgeny_ne_top n
  filter_upwards [ae_criticalStoppedLine_finite, hfin,
    ae_binary_criticalField_aux] with ω hline hωfin hbin
  have hall (t : ℝ) : 0 < criticalStoppedLineCount t ω := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hZtop : totalSurvivingProgeny (n : ℝ) ω ≠ ⊤ := hωfin n
    have hZt : totalSurvivingProgeny t ω ≠ ⊤ :=
      ne_top_of_le_ne_top hZtop (totalSurvivingProgeny_mono_aux hn ω)
    have hcount : criticalStoppedLineCount t ω = totalSurvivingProgeny t ω + 1 := by
      rw [criticalStoppedLineCount_eq_firstNegativeProgeny,
        firstNegativeProgeny_eq_totalSurvivingProgeny_add_one_of_binary hbin hZt]
    rw [hcount]
    simp
  constructor
  · intro s
    rw [criticalTiltOneStoppedLineCount_eq_encard]
    have hne : (criticalTiltOneStoppedLine s ω).encard ≠ ⊤ :=
      Set.encard_ne_top_iff.mpr (hline (s / criticalBinaryTilt))
    exact_mod_cast hne
  · intro s _
    exact hall (s / criticalBinaryTilt)
/-! ## The descending ladder-line branching process and its characteristics -/
/-- First strict lower-exit reproduction on the original tree: `v` descends strictly from `u`,
all vertices from `u` up to the strict ancestors of `v` stay at or above `u`'s position, and `v`
is strictly below it. This is one reproduction step of AHZ's ladder-line branching walk. -/
def criticalLadderChild (ω : ReproductionField) (u v : Address) : Prop :=
  u <+: v ∧ u.length < v.length ∧ Present (tree ω) v ∧
    (∀ k, u.length ≤ k → k < v.length →
      position 0 ω u ≤ position 0 ω (v.take k)) ∧
    position 0 ω v < position 0 ω u
/-- Ladder generations on the original address space, obtained by iterating
`criticalLadderChild` from the root. This is an addressed realization of AHZ's `𝓣_ξ`. -/
def criticalLadderGeneration (ω : ReproductionField) : ℕ → Set Address
  | 0 => {[]}
  | n + 1 => {v | ∃ u ∈ criticalLadderGeneration ω n, criticalLadderChild ω u v}
/-- The addressed descending ladder-line branching tree. -/
def criticalLadderTree (ω : ReproductionField) : Set Address :=
  ⋃ n : ℕ, criticalLadderGeneration ω n
/-- Tilt-one birth position `σ_u = -V'_ξ(u)` on `criticalLadderTree`. Elsewhere this reads the
project BRW API's totalized `position` at the supplied address and asserts no ladder membership. -/
def criticalLadderPosition (ω : ReproductionField) (u : Address) : ℝ :=
  -(criticalBinaryTilt * position 0 ω u)
open scoped Classical in
/-- Nerman's count characteristic `φ_u`. At negative local time it is zero; otherwise it
counts children crossing local time `x`. A nonsummable local real family has `tsum` zero. -/
def criticalLadderCountCharacteristic (ω : ReproductionField) (u : Address) (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑' v : Address,
    {v | criticalLadderChild ω u v ∧
      x < criticalLadderPosition ω v - criticalLadderPosition ω u}.indicator
        (fun _ => (1 : ℝ)) v
  else 0
open scoped Classical in
/-- Nerman's exponential characteristic `ψ_u`, with factor `exp (x - (σ_v - σ_u))` on
crossing children. Negative local time gives zero; so does a nonsummable local real `tsum`. -/
def criticalLadderExponentialCharacteristic (ω : ReproductionField) (u : Address)
    (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑' v : Address,
    {v | criticalLadderChild ω u v ∧
      x < criticalLadderPosition ω v - criticalLadderPosition ω u}.indicator
        (fun v => Real.exp (x -
          (criticalLadderPosition ω v - criticalLadderPosition ω u))) v
  else 0
open scoped Classical in
/-- The remainder characteristic giving AHZ's `η_s`, with weight
`(σ_v - σ_u - x) * exp (x - (σ_v - σ_u))` on crossing children. Negative local time gives zero;
a nonsummable local real family also has `tsum` zero. -/
def criticalLadderRemainderCharacteristic (ω : ReproductionField) (u : Address)
    (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑' v : Address,
    {v | criticalLadderChild ω u v ∧
      x < criticalLadderPosition ω v - criticalLadderPosition ω u}.indicator
        (fun v =>
          (criticalLadderPosition ω v - criticalLadderPosition ω u - x) *
            Real.exp (x -
              (criticalLadderPosition ω v - criticalLadderPosition ω u))) v
  else 0
/-- The first ladder generation is exactly the first strict descending line at zero. This
identifies AHZ's point process `ξ` with reproduction from the root in the addressed tree. -/
theorem criticalLadderGeneration_one (ω : ReproductionField) :
    criticalLadderGeneration ω 1 = criticalStoppedLine 0 ω := by
  ext v
  simp [criticalLadderGeneration, criticalLadderChild, criticalStoppedLine, position]
  intro hpresent hancestors hnegative
  by_contra hlength
  have hv : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hlength)
  subst v
  simp [position] at hnegative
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
    (hu : u ∈ criticalLadderTree ω) {k : ℕ} (hk : k < u.length) :
    position 0 ω u < position 0 ω (u.take k) := by
  simp only [criticalLadderTree, Set.mem_iUnion] at hu
  obtain ⟨n, hn⟩ := hu
  induction n generalizing u with
  | zero =>
    simp [criticalLadderGeneration] at hn; subst u; simp at hk
  | succ n ih =>
    simp only [criticalLadderGeneration, Set.mem_ofPred_eq] at hn
    obtain ⟨p, hp, hchild⟩ := hn
    have hfinal := hchild.2.2.2.2
    by_cases hkp : k < p.length
    · have hlt := ih hkp hp
      have htake : p.take k = u.take k := by
        rw [List.prefix_iff_eq_take.mp hchild.1, List.take_take, Nat.min_eq_left hkp.le]
      rw [htake] at hlt; exact hfinal.trans hlt
    · exact hfinal.trans_le (hchild.2.2.2.1 k (Nat.le_of_not_gt hkp) hk)
private theorem mem_ladderTree_of_child_aux {ω : ReproductionField} {u v : Address}
    (hu : u ∈ criticalLadderTree ω) (hchild : criticalLadderChild ω u v) :
    v ∈ criticalLadderTree ω := by
  simp only [criticalLadderTree, Set.mem_iUnion] at hu ⊢; obtain ⟨n, hn⟩ := hu
  exact ⟨n + 1, u, hn, hchild⟩
private theorem exists_ladder_parent_aux (ω : ReproductionField) (v : Address)
    (hpresent : Present (tree ω) v)
    (hrecord : ∀ k < v.length, position 0 ω v < position 0 ω (v.take k))
    (hv : v ≠ []) :
    ∃ k < v.length, v.take k ∈ criticalLadderTree ω ∧
      criticalLadderChild ω (v.take k) v ∧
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
    have hparentmem : v.take k ∈ criticalLadderTree ω := by
      by_cases hnil : v.take k = []
      · rw [hnil, criticalLadderTree]; refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        simp [criticalLadderGeneration]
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
private def criticalLadderCrossing_aux (s : ℝ) (ω : ReproductionField) (u v : Address) : Prop :=
  u ∈ criticalLadderTree ω ∧ 0 ≤ s - criticalLadderPosition ω u ∧
    criticalLadderChild ω u v ∧ s - criticalLadderPosition ω u <
      criticalLadderPosition ω v - criticalLadderPosition ω u
private theorem ladderPosition_le_iff_aux (s : ℝ) (ω : ReproductionField) (u : Address) :
    criticalLadderPosition ω u ≤ s ↔ -(s / criticalBinaryTilt) ≤ position 0 ω u := by
  have hrho := criticalBinaryTilt_pos
  have hdiv := mul_div_cancel₀ s hrho.ne'; simp only [criticalLadderPosition]
  constructor <;> intro h <;> nlinarith
private theorem lt_ladderPosition_iff_aux (s : ℝ) (ω : ReproductionField) (v : Address) :
    s < criticalLadderPosition ω v ↔ position 0 ω v < -(s / criticalBinaryTilt) := by
  have hrho := criticalBinaryTilt_pos
  have hdiv := mul_div_cancel₀ s hrho.ne'; simp only [criticalLadderPosition]
  constructor <;> intro h <;> nlinarith
private theorem exists_crossing_iff_aux {s : ℝ} (hs : 0 ≤ s) (ω : ReproductionField)
    (v : Address) : (∃ u, criticalLadderCrossing_aux s ω u v) ↔
      v ∈ criticalTiltOneStoppedLine s ω := by
  constructor
  · rintro ⟨u, hu, hxu, hchild, hcross⟩
    have hupos : -(s / criticalBinaryTilt) ≤ position 0 ω u :=
      (ladderPosition_le_iff_aux s ω u).mp (sub_nonneg.mp hxu)
    have hvneg : position 0 ω v < -(s / criticalBinaryTilt) :=
      (lt_ladderPosition_iff_aux s ω v).mp (by
        rw [sub_lt_sub_iff_right] at hcross
        exact hcross)
    simp only [criticalTiltOneStoppedLine, criticalStoppedLine, Set.mem_ofPred_eq]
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
    simp only [criticalTiltOneStoppedLine, criticalStoppedLine, Set.mem_ofPred_eq] at hv'
    have hrecord : ∀ k < v.length, position 0 ω v < position 0 ω (v.take k) :=
      fun k hk => hv'.2.2.trans_le (hv'.2.1 k hk)
    have hvne : v ≠ [] := by
      intro hnil
      subst v
      have hnonneg : 0 ≤ s / criticalBinaryTilt := div_nonneg hs criticalBinaryTilt_pos.le
      have := hv'.2.2
      simp only [position] at this
      linarith
    obtain ⟨k, hk, humem, hchild, hmin⟩ := exists_ladder_parent_aux ω v hv'.1 hrecord hvne
    refine ⟨v.take k, humem, ?_, hchild, ?_⟩
    · have hupos := hv'.2.1 k hk
      exact sub_nonneg.mpr ((ladderPosition_le_iff_aux s ω (v.take k)).mpr hupos)
    · have hvlt := (lt_ladderPosition_iff_aux s ω v).mpr hv'.2.2
      rw [sub_lt_sub_iff_right]; exact hvlt
private theorem crossing_unique_aux {s : ℝ} {ω : ReproductionField} {u u' v : Address}
    (hu : criticalLadderCrossing_aux s ω u v) (hu' : criticalLadderCrossing_aux s ω u' v) :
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
private def criticalLadderCrossingTerm_aux (s : ℝ) (ω : ReproductionField)
    (F : Address → Address → ℝ) (u v : Address) : ℝ :=
  if criticalLadderCrossing_aux s ω u v then F u v else 0
private theorem finite_prefix_pairs_aux (v : Address) :
    ((fun u => (u, v)) '' {u : Address | u <+: v}).Finite := by
  apply Set.Finite.image
  apply (Set.finite_range (fun k : Fin (v.length + 1) => v.take k)).subset
  intro u hu
  have hlen := List.IsPrefix.length_le hu
  refine ⟨⟨u.length, Nat.lt_succ_of_le hlen⟩, ?_⟩
  exact (List.prefix_iff_eq_take.mp hu).symm
private theorem finite_support_crossingTerm_aux {s : ℝ} (hs : 0 ≤ s)
    (ω : ReproductionField) (F : Address → Address → ℝ)
    (hfin : (criticalTiltOneStoppedLine s ω).Finite) :
    (Function.support (Function.uncurry (criticalLadderCrossingTerm_aux s ω F))).Finite := by
  let line := criticalTiltOneStoppedLine s ω
  have hCover : (⋃ v ∈ line, (fun u => (u, v)) '' {u : Address | u <+: v}).Finite :=
    hfin.biUnion (fun v _ => finite_prefix_pairs_aux v)
  apply hCover.subset
  rintro ⟨u, v⟩ huv
  simp only [Function.uncurry, criticalLadderCrossingTerm_aux, Function.support,
    Set.mem_ofPred_eq] at huv
  by_cases hcross : criticalLadderCrossing_aux s ω u v
  · have hv : v ∈ line := (exists_crossing_iff_aux hs ω v).mp ⟨u, hcross⟩
    simp only [Set.mem_iUnion]
    exact ⟨v, hv, u, hcross.2.2.1.1, rfl⟩
  · simp [hcross] at huv
private theorem tsum_crossingTerm_aux {s : ℝ} (hs : 0 ≤ s) (ω : ReproductionField)
    (F : Address → Address → ℝ) (D : Address → ℝ)
    (hweight : ∀ u v, F u v = D v) (v : Address) :
    (∑' u, criticalLadderCrossingTerm_aux s ω F u v) =
      (criticalTiltOneStoppedLine s ω).indicator D v := by
  classical
  by_cases hv : v ∈ criticalTiltOneStoppedLine s ω
  · obtain ⟨u, hu⟩ := (exists_crossing_iff_aux hs ω v).mpr hv
    rw [tsum_eq_single u]
    · simp [criticalLadderCrossingTerm_aux, hu, hweight u v, Set.indicator, hv]
    · intro w hw
      by_cases hwcross : criticalLadderCrossing_aux s ω w v
      · exact (hw (crossing_unique_aux hwcross hu)).elim
      · simp [criticalLadderCrossingTerm_aux, hwcross]
  · have hzero : ∀ u, criticalLadderCrossingTerm_aux s ω F u v = 0 := by
      intro u
      by_cases hu : criticalLadderCrossing_aux s ω u v
      · exact (hv ((exists_crossing_iff_aux hs ω v).mp ⟨u, hu⟩)).elim
      · simp [criticalLadderCrossingTerm_aux, hu]
    simp [hzero, Set.indicator, hv]
private theorem regroup_tsum_aux {s : ℝ} (hs : 0 ≤ s) (ω : ReproductionField)
    (F : Address → Address → ℝ) (D : Address → ℝ)
    (hweight : ∀ u v, F u v = D v) (hfin : (criticalTiltOneStoppedLine s ω).Finite) :
    (∑' u, ∑' v, criticalLadderCrossingTerm_aux s ω F u v) =
      ∑' v, (criticalTiltOneStoppedLine s ω).indicator D v := by
  have hsummable : Summable (Function.uncurry (criticalLadderCrossingTerm_aux s ω F)) :=
    summable_of_hasFiniteSupport (finite_support_crossingTerm_aux hs ω F hfin)
  rw [← hsummable.tsum_comm]
  exact tsum_congr (tsum_crossingTerm_aux hs ω F D hweight)
open scoped Classical in
private def weightedCharacteristic_aux (ω : ReproductionField) (F : Address → Address → ℝ)
    (u : Address) (x : ℝ) : ℝ := if 0 ≤ x then ∑' v : Address,
    {v | criticalLadderChild ω u v ∧
      x < criticalLadderPosition ω v - criticalLadderPosition ω u}.indicator (F u) v
  else 0
private theorem weightedCharacteristic_flat_aux (s : ℝ) (ω : ReproductionField)
    (F : Address → Address → ℝ) (u : Address) :
    (criticalLadderTree ω).indicator (fun u =>
      weightedCharacteristic_aux ω F u (s - criticalLadderPosition ω u)) u =
      ∑' v, criticalLadderCrossingTerm_aux s ω F u v := by
  classical
  by_cases hu : u ∈ criticalLadderTree ω
  · rw [Set.indicator_of_mem hu]
    by_cases hx : 0 ≤ s - criticalLadderPosition ω u
    · rw [weightedCharacteristic_aux]
      simp only [hx, ite_true]
      apply tsum_congr
      intro v
      by_cases hc : criticalLadderChild ω u v ∧
          s - criticalLadderPosition ω u <
            criticalLadderPosition ω v - criticalLadderPosition ω u
      · have hcross : criticalLadderCrossing_aux s ω u v := ⟨hu, hx, hc.1, hc.2⟩
        simp only [Set.indicator, Set.mem_ofPred_eq, criticalLadderCrossingTerm_aux,
          hc, hcross, and_true, ite_true]
      · have hncross : ¬criticalLadderCrossing_aux s ω u v := by
          intro h; exact hc ⟨h.2.2.1, h.2.2.2⟩
        simp only [Set.indicator, Set.mem_ofPred_eq, criticalLadderCrossingTerm_aux,
          hc, hncross, ite_false]
    · simp [weightedCharacteristic_aux, criticalLadderCrossingTerm_aux,
        criticalLadderCrossing_aux, hu, hx]
  · simp [criticalLadderCrossingTerm_aux, criticalLadderCrossing_aux, Set.indicator, hu]
private theorem finite_line_of_count_ne_top_aux {s : ℝ} {ω : ReproductionField}
    (hfin : criticalTiltOneStoppedLineCount s ω ≠ ⊤) :
    (criticalTiltOneStoppedLine s ω).Finite := by
  rw [criticalTiltOneStoppedLineCount_eq_encard] at hfin
  apply Set.encard_ne_top_iff.mp; exact_mod_cast hfin
/-! ## Nerman's global characteristic sums -/
open scoped Classical in
/-- The total count characteristic at tilt-one time `s`, with no death indicator. Its outer
real `tsum` is zero when nonsummable; finite-line regrouping gives its counting interpretation. -/
def criticalLadderCountCharacteristicSum (s : ℝ) (ω : ReproductionField) : ℝ :=
  ∑' u : Address, (criticalLadderTree ω).indicator (fun u =>
    criticalLadderCountCharacteristic ω u (s - criticalLadderPosition ω u)) u
open scoped Classical in
/-- The total exponential characteristic at tilt-one time `s`. Its outer real `tsum` is
zero when nonsummable; finite-line regrouping identifies it with the direct exponential sum. -/
def criticalLadderExponentialCharacteristicSum (s : ℝ) (ω : ReproductionField) : ℝ :=
  ∑' u : Address, (criticalLadderTree ω).indicator (fun u =>
    criticalLadderExponentialCharacteristic ω u (s - criticalLadderPosition ω u)) u
open scoped Classical in
/-- The total remainder characteristic at tilt-one time `s`. Its outer real `tsum` is zero
when nonsummable; finite-line regrouping identifies it with AHZ's direct remainder sum. -/
def criticalLadderRemainderCharacteristicSum (s : ℝ) (ω : ReproductionField) : ℝ :=
  ∑' u : Address, (criticalLadderTree ω).indicator (fun u =>
    criticalLadderRemainderCharacteristic ω u (s - criticalLadderPosition ω u)) u
/-! ## Tilt-one line sums and their expected characteristics -/
open scoped Classical in
/-- The sum of `exp (V'(u) + s)` over the tilt-one stopped line. Mathlib's direct real
`tsum` convention makes a nonsummable family zero. -/
def criticalTiltOneStoppedLineExponentialSum (s : ℝ) (ω : ReproductionField) : ℝ :=
  ∑' u : Address, (criticalTiltOneStoppedLine s ω).indicator (fun u =>
    Real.exp (criticalBinaryTilt * position 0 ω u + s)) u
open scoped Classical in
/-- AHZ's remainder `η_s = -Σ (V'(u) + s) * exp (V'(u) + s)` on the strict line. A
nonsummable direct real `tsum` reads zero. A finite nonempty line guarantees positivity. An
infinite comb with tooth positions `-2 - n` at `s = rho` also has a positive, summable
remainder. -/
def criticalTiltOneStoppedLineRemainder (s : ℝ) (ω : ReproductionField) : ℝ :=
  -(∑' u : Address, (criticalTiltOneStoppedLine s ω).indicator (fun u =>
    (criticalBinaryTilt * position 0 ω u + s) *
      Real.exp (criticalBinaryTilt * position 0 ω u + s)) u)
/-- Under a finite-line hypothesis, unique assignment to preceding ladder vertices regroups
Nerman's count denominator as AHZ's stopped-line count at nonnegative global time. -/
theorem criticalLadderCountCharacteristicSum_eq (s : ℝ) (ω : ReproductionField)
    (hs : 0 ≤ s)
    (hfin : criticalTiltOneStoppedLineCount s ω ≠ ⊤) :
    criticalLadderCountCharacteristicSum s ω =
      (criticalTiltOneStoppedLineCount s ω).toReal := by
  have hline := finite_line_of_count_ne_top_aux hfin
  let F : Address → Address → ℝ := fun _ _ => 1
  calc
    criticalLadderCountCharacteristicSum s ω =
        ∑' u, (criticalLadderTree ω).indicator (fun u =>
          weightedCharacteristic_aux ω F u (s - criticalLadderPosition ω u)) u := by rfl
    _ = ∑' u, ∑' v, criticalLadderCrossingTerm_aux s ω F u v :=
      tsum_congr (weightedCharacteristic_flat_aux s ω F)
    _ = ∑' v, (criticalTiltOneStoppedLine s ω).indicator (fun _ => (1 : ℝ)) v :=
      regroup_tsum_aux hs ω F (fun _ => 1) (fun _ _ => rfl) hline
    _ = (criticalTiltOneStoppedLineCount s ω).toReal := by
      rw [criticalTiltOneStoppedLineCount_eq_encard]
      rw [← hline.coe_toFinset, Set.encard_coe_eq_coe_finsetCard, ← tsum_subtype]
      simp
/-- For a finite line at nonnegative time, regrouping by preceding ladder vertex identifies
the global exponential characteristic with AHZ's displayed numerator [AidekonHuZindy2013]. -/
theorem criticalLadderExponentialCharacteristicSum_eq (s : ℝ) (ω : ReproductionField)
    (hs : 0 ≤ s)
    (hfin : criticalTiltOneStoppedLineCount s ω ≠ ⊤) :
    criticalLadderExponentialCharacteristicSum s ω =
      criticalTiltOneStoppedLineExponentialSum s ω := by
  have hline := finite_line_of_count_ne_top_aux hfin
  let F : Address → Address → ℝ := fun u v => Real.exp
    (s - criticalLadderPosition ω u -
      (criticalLadderPosition ω v - criticalLadderPosition ω u))
  let D : Address → ℝ := fun v => Real.exp (criticalBinaryTilt * position 0 ω v + s)
  have hweight : ∀ u v, F u v = D v := by
    intro u v
    simp only [F, D, criticalLadderPosition]
    congr 1
    ring
  calc
    criticalLadderExponentialCharacteristicSum s ω =
        ∑' u, (criticalLadderTree ω).indicator (fun u =>
          weightedCharacteristic_aux ω F u (s - criticalLadderPosition ω u)) u := by rfl
    _ = ∑' u, ∑' v, criticalLadderCrossingTerm_aux s ω F u v :=
      tsum_congr (weightedCharacteristic_flat_aux s ω F)
    _ = ∑' v, (criticalTiltOneStoppedLine s ω).indicator D v :=
      regroup_tsum_aux hs ω F D hweight hline
    _ = criticalTiltOneStoppedLineExponentialSum s ω := rfl
/-- For a finite line at nonnegative time, regrouping by preceding ladder vertex identifies
the global remainder characteristic with AHZ's `η_s`. Negative global time is outside this
regrouping because the original strict line is then the root singleton. -/
theorem criticalLadderRemainderCharacteristicSum_eq (s : ℝ) (ω : ReproductionField)
    (hs : 0 ≤ s)
    (hfin : criticalTiltOneStoppedLineCount s ω ≠ ⊤) :
    criticalLadderRemainderCharacteristicSum s ω =
      criticalTiltOneStoppedLineRemainder s ω := by
  have hline := finite_line_of_count_ne_top_aux hfin
  let F : Address → Address → ℝ := fun u v =>
    (criticalLadderPosition ω v - criticalLadderPosition ω u -
      (s - criticalLadderPosition ω u)) * Real.exp
        (s - criticalLadderPosition ω u -
          (criticalLadderPosition ω v - criticalLadderPosition ω u))
  let D : Address → ℝ := fun v => -((criticalBinaryTilt * position 0 ω v + s) *
    Real.exp (criticalBinaryTilt * position 0 ω v + s))
  have hweight : ∀ u v, F u v = D v := by
    intro u v
    simp only [F, D, criticalLadderPosition]
    ring_nf
  calc
    criticalLadderRemainderCharacteristicSum s ω =
        ∑' u, (criticalLadderTree ω).indicator (fun u =>
          weightedCharacteristic_aux ω F u (s - criticalLadderPosition ω u)) u := by rfl
    _ = ∑' u, ∑' v, criticalLadderCrossingTerm_aux s ω F u v :=
      tsum_congr (weightedCharacteristic_flat_aux s ω F)
    _ = ∑' v, (criticalTiltOneStoppedLine s ω).indicator D v :=
      regroup_tsum_aux hs ω F D hweight hline
    _ = -(∑' v, (criticalTiltOneStoppedLine s ω).indicator (fun v =>
        (criticalBinaryTilt * position 0 ω v + s) *
          Real.exp (criticalBinaryTilt * position 0 ω v + s)) v) := by
      rw [← tsum_neg]
      apply tsum_congr
      intro v
      by_cases hv : v ∈ criticalTiltOneStoppedLine s ω <;>
        simp [D, Set.indicator, hv]
    _ = criticalTiltOneStoppedLineRemainder s ω := rfl
/-- The real line average whose Nerman limit has numerator `ρ E[U]`. Empty or infinite
counts have `.toReal` zero, so the totalized denominator and quotient are then zero. -/
def criticalTiltOneStoppedLineExponentialAverage (s : ℝ) (ω : ReproductionField) : ℝ :=
  criticalTiltOneStoppedLineExponentialSum s ω /
    (criticalTiltOneStoppedLineCount s ω).toReal
/-- The remainder divided only by the stopped-line count, before `1 / s` normalization.
Empty or infinite counts give real denominator zero and totalized quotient zero. -/
def criticalTiltOneStoppedLineRemainderAverage (s : ℝ) (ω : ReproductionField) : ℝ :=
  criticalTiltOneStoppedLineRemainder s ω /
    (criticalTiltOneStoppedLineCount s ω).toReal
/-- The Nerman numerator, using the strict undershoot under the tilted walk. -/
def criticalNermanNumerator : ℝ :=
  criticalBinaryTilt *
    ∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
/-- The Nerman denominator, using the same strict undershoot and iid step law. -/
def criticalNermanDenominator : ℝ :=
  (∫ ξ : ℕ → ℝ, Real.exp (criticalBinaryTilt *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) - 1
/-- The source-facing Nerman ratio `ρ E[U] / (E[exp (ρ U)] - 1)`. -/
def criticalNermanRatioLimit : ℝ :=
  criticalNermanNumerator / criticalNermanDenominator
/-- The second-moment numerator in the Nerman limit of the remainder average. -/
def criticalNermanRemainderNumerator : ℝ :=
  (criticalBinaryTilt ^ 2 / 2) *
    ∫ ξ : ℕ → ℝ, (firstNegativeUndershoot (walkPositions 0 ξ)) ^ 2
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
private theorem integral_expMeasure_natPow (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂expMeasure a) = (n.factorial : ℝ) / a ^ n := by
  have hmeas : Measurable (gammaPDF 1 a) :=
    (measurable_gammaPDFReal 1 a).ennreal_ofReal
  have htop : ∀ᵐ x : ℝ ∂volume, gammaPDF 1 a x < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  rw [expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas htop]
  calc
    _ = ∫ x : ℝ in Set.Ici 0, (gammaPDF 1 a x).toReal • x ^ n := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxneg : x < 0 := lt_of_not_ge hx
      have hzero : gammaPDF 1 a x = 0 := gammaPDF_of_neg hxneg
      simp [hzero]
    _ = ∫ x : ℝ in Set.Ici 0, (a * Real.exp (-(a * x))) * x ^ n := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro x hx
      change (gammaPDF 1 a x).toReal • x ^ n = _
      rw [gammaPDF_of_nonneg hx]
      simp only [Real.Gamma_one, Real.rpow_one, div_one, sub_self, Real.rpow_zero, mul_one]
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ a * Real.exp (-(a * x)))]
      simp [mul_comm]
    _ = ∫ x : ℝ in Set.Ioi 0, (a * Real.exp (-(a * x))) * x ^ n := by
      exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
    _ = a * ∫ x : ℝ in Set.Ioi 0, x ^ n * Real.exp (-(a * x)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      ring
    _ = a * ((1 / a) ^ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1)) := by
      congr 1
      convert Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := (n : ℝ) + 1) (by positivity) ha using 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change x ^ n * Real.exp (-(a * x)) =
        x ^ ((n : ℝ) + 1 - 1) * Real.exp (-(a * x))
      rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_natCast]
    _ = (n.factorial : ℝ) / a ^ n := by
      have hfact : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
        simpa using Real.Gamma_nat_eq_factorial n
      rw [hfact, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      rw [one_div, pow_succ]
      have hmul : a * (a⁻¹ ^ n * a⁻¹) = a⁻¹ ^ n := by
        calc
          _ = (a * a⁻¹) * a⁻¹ ^ n := by ring
          _ = _ := by rw [mul_inv_cancel₀ ha.ne', one_mul]
      calc
        _ = (a * (a⁻¹ ^ n * a⁻¹)) * (n.factorial : ℝ) := by ring
        _ = a⁻¹ ^ n * (n.factorial : ℝ) := by rw [hmul]
        _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
private theorem integrable_expMeasure_natPow (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (expMeasure a) := by
  have hmeas : Measurable (gammaPDF 1 a) :=
    (measurable_gammaPDFReal 1 a).ennreal_ofReal
  have htop : ∀ᵐ x : ℝ ∂volume, gammaPDF 1 a x < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hpdf (x : ℝ) (hx : 0 ≤ x) : (gammaPDF 1 a x).toReal = a * Real.exp (-(a * x)) := by
    rw [gammaPDF_of_nonneg hx]
    simp only [Real.Gamma_one, Real.rpow_one, div_one, sub_self, Real.rpow_zero, mul_one]
    exact ENNReal.toReal_ofReal (by positivity)
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
    simp only [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_natCast] at h
    exact h
  have hscaled : IntegrableOn (fun x : ℝ => Real.exp (-(a * x)) * (a * x) ^ n)
      (Set.Ioi 0) := by
    have hbase' : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n)
        (Set.Ioi (a * 0)) := by simpa only [mul_zero] using hbase
    simpa only [mul_zero] using
      (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x) * x ^ n)
        0 ha).mpr hbase' 
  have hscaled' : IntegrableOn (fun x : ℝ =>
      (a * (a ^ n)⁻¹) * (Real.exp (-(a * x)) * (a * x) ^ n)) (Set.Ioi 0) :=
    hscaled.const_mul _
  have hpoint (x : ℝ) :
      (a * (a ^ n)⁻¹) * (Real.exp (-(a * x)) * (a * x) ^ n) =
        a * (Real.exp (-(a * x)) * x ^ n) := by
    rw [mul_pow]
    have hcancel : a * (a ^ n)⁻¹ * a ^ n = a := by
      field_simp [ha.ne', pow_ne_zero n ha.ne']
    calc
      _ = (a * (a ^ n)⁻¹ * a ^ n) * (Real.exp (-(a * x)) * x ^ n) := by ring
      _ = _ := by rw [hcancel]
  have hIoi : IntegrableOn (fun x : ℝ => a * (Real.exp (-(a * x)) * x ^ n))
      (Set.Ioi 0) := hscaled'.congr (ae_of_all _ fun x => hpoint x)
  have hIci : IntegrableOn (fun x : ℝ => a * (Real.exp (-(a * x)) * x ^ n))
      (Set.Ici 0) := hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hInd : Integrable ((Set.Ici 0).indicator
      (fun x : ℝ => a * (Real.exp (-(a * x)) * x ^ n))) :=
    (integrable_indicator_iff measurableSet_Ici).mpr hIci
  rw [expMeasure, gammaMeasure, integrable_withDensity_iff hmeas htop]
  apply hInd.congr
  filter_upwards [] with x
  by_cases hx : 0 ≤ x
  · simp [Set.indicator, hx, hpdf x hx]
    ring
  · have hxneg : x < 0 := lt_of_not_ge hx
    simp [Set.indicator, hx, gammaPDF_of_neg hxneg]
/-- The exponential moment of an exponential law below its rate. -/
private theorem integral_expMeasure_exp (a t : ℝ) (ha : 0 < a) (ht : t < a) :
    (∫ x : ℝ, Real.exp (t * x) ∂expMeasure a) = a / (a - t) := by
  have hmeas : Measurable (gammaPDF 1 a) :=
    (measurable_gammaPDFReal 1 a).ennreal_ofReal
  have htop : ∀ᵐ x : ℝ ∂volume, gammaPDF 1 a x < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hpdf (x : ℝ) (hx : 0 ≤ x) : (gammaPDF 1 a x).toReal = a * Real.exp (-(a * x)) := by
    rw [gammaPDF_of_nonneg hx]
    simp only [Real.Gamma_one, Real.rpow_one, div_one, sub_self, Real.rpow_zero, mul_one]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas htop]
  calc
    _ = ∫ x : ℝ in Set.Ici 0, (gammaPDF 1 a x).toReal • Real.exp (t * x) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxneg : x < 0 := lt_of_not_ge hx
      have hzero : gammaPDF 1 a x = 0 := gammaPDF_of_neg hxneg
      simp [hzero]
    _ = ∫ x : ℝ in Set.Ici 0, a * Real.exp (-((a - t) * x)) := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro x hx
      change (gammaPDF 1 a x).toReal • Real.exp (t * x) = _
      rw [hpdf x hx]
      simp only [smul_eq_mul]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ = ∫ x : ℝ in Set.Ioi 0, a * Real.exp (-((a - t) * x)) := by
      exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
    _ = a * ∫ x : ℝ in Set.Ioi 0, Real.exp (-((a - t) * x)) := by
      rw [integral_const_mul]
    _ = a / (a - t) := by
      have hInt := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := (1 : ℝ)) (by norm_num) (sub_pos.mpr ht)
      simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, mul_one,
        Real.rpow_one] at hInt
      rw [hInt]
      field_simp [ne_of_gt (sub_pos.mpr ht)]
/-- The strict undershoot has a Bochner-integrable second moment under the tilted critical
binary walk. This is required for the second-moment numerator and its initial-line mean. -/
theorem integrable_criticalUndershoot_sq :
    Integrable (fun ξ : ℕ → ℝ =>
      (firstNegativeUndershoot (walkPositions 0 ξ)) ^ 2)
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) := by
  have ha : 0 < 2 - Real.sqrt 2 := by
    have hs : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hmap :
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
        (fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)) =
          expMeasure (2 - Real.sqrt 2) := by
    rw [criticalBinaryStepLaw_map_undershoot, criticalBinaryRate_eq]
    ring_nf
  have hint : Integrable (fun x : ℝ => x ^ 2) (expMeasure (2 - Real.sqrt 2)) :=
    integrable_expMeasure_natPow _ ha 2
  rw [← hmap] at hint
  have hcomp := hint.comp_aemeasurable
    (measurable_firstNegativeUndershoot_walkPositions 0).aemeasurable
  simpa only [Function.comp_def] using hcomp
/-- Explicit critical binary value of the Nerman denominator. -/
theorem criticalNermanDenominator_eq :
    criticalNermanDenominator = 1 + Real.sqrt 2 := by
  have ha : 0 < 2 - Real.sqrt 2 := by
    have hs : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hrho : criticalBinaryTilt < 2 - Real.sqrt 2 := by
    rw [criticalBinaryTilt_eq]
    have hs : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hmap :
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
        (fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)) =
          expMeasure (2 - Real.sqrt 2) := by
    rw [criticalBinaryStepLaw_map_undershoot, criticalBinaryRate_eq]
    ring_nf
  have hmeas := measurable_firstNegativeUndershoot_walkPositions 0
  have heq : (∫ ξ : ℕ → ℝ, Real.exp (criticalBinaryTilt *
      firstNegativeUndershoot (walkPositions 0 ξ))
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) =
        ∫ x : ℝ, Real.exp (criticalBinaryTilt * x) ∂expMeasure (2 - Real.sqrt 2) := by
    rw [← hmap]
    exact (integral_map
      (f := fun x : ℝ => Real.exp (criticalBinaryTilt * x))
      hmeas.aemeasurable (by fun_prop)).symm
  rw [criticalNermanDenominator, heq, integral_expMeasure_exp _ _ ha hrho]
  rw [criticalBinaryTilt_eq]
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hsub : 2 - Real.sqrt 2 - (Real.sqrt 2 - 1) ≠ 0 := by nlinarith
  field_simp [ha.ne', hsub]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
/-- Explicit critical binary value of the exponential-ratio numerator. -/
theorem criticalNermanNumerator_eq :
    criticalNermanNumerator = Real.sqrt 2 / 2 := by
  have ha : 0 < 2 - Real.sqrt 2 := by
    have hs : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hmap :
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
        (fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)) =
          expMeasure (2 - Real.sqrt 2) := by
    rw [criticalBinaryStepLaw_map_undershoot, criticalBinaryRate_eq]
    ring_nf
  have hmeas := measurable_firstNegativeUndershoot_walkPositions 0
  have heq : (∫ ξ : ℕ → ℝ, firstNegativeUndershoot (walkPositions 0 ξ)
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) =
        ∫ x : ℝ, x ∂expMeasure (2 - Real.sqrt 2) := by
    rw [← hmap]
    exact (integral_map (f := fun x : ℝ => x)
      hmeas.aemeasurable (by fun_prop)).symm
  rw [criticalNermanNumerator, heq]
  have hmoment := integral_expMeasure_natPow (2 - Real.sqrt 2) ha 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hmoment
  rw [hmoment, criticalBinaryTilt_eq]
  field_simp [ha.ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
/-- Explicit critical binary value of the second-moment numerator. -/
theorem criticalNermanRemainderNumerator_eq :
    criticalNermanRemainderNumerator = 1 / 2 := by
  have ha : 0 < 2 - Real.sqrt 2 := by
    have hs : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hmap :
      (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
        (fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)) =
          expMeasure (2 - Real.sqrt 2) := by
    rw [criticalBinaryStepLaw_map_undershoot, criticalBinaryRate_eq]
    ring_nf
  have hmeas := measurable_firstNegativeUndershoot_walkPositions 0
  have hint : Integrable (fun x : ℝ => x ^ 2)
      ((Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).map
        (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ))) := by
    apply (integrable_map_measure (by fun_prop) hmeas.aemeasurable).mpr
    simpa only [Function.comp_def] using integrable_criticalUndershoot_sq
  have heq : (∫ ξ : ℕ → ℝ, (firstNegativeUndershoot (walkPositions 0 ξ)) ^ 2
      ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) =
        ∫ x : ℝ, x ^ 2 ∂expMeasure (2 - Real.sqrt 2) := by
    rw [← hmap]
    exact (integral_map (f := fun x : ℝ => x ^ 2)
      hmeas.aemeasurable hint.aestronglyMeasurable).symm
  rw [criticalNermanRemainderNumerator, heq, integral_expMeasure_natPow _ ha 2]
  rw [criticalBinaryTilt_eq]
  norm_num [Nat.factorial]
  have hs : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  field_simp [ha.ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
/-- Explicit critical binary value of the exponential-average limit. -/
theorem criticalNermanRatioLimit_eq :
    criticalNermanRatioLimit = (Real.sqrt 2 - 1) / Real.sqrt 2 := by
  rw [criticalNermanRatioLimit, criticalNermanNumerator_eq, criticalNermanDenominator_eq]
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hpos.ne', hsqrt]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
/-- The source-facing limit of the remainder divided by the line count. -/
def criticalNermanRemainderRatioLimit : ℝ :=
  criticalNermanRemainderNumerator / criticalNermanDenominator
/-- Explicit critical binary value of the remainder-average limit. -/
theorem criticalNermanRemainderRatioLimit_eq :
    criticalNermanRemainderRatioLimit = (Real.sqrt 2 - 1) / 2 := by
  rw [criticalNermanRemainderRatioLimit, criticalNermanRemainderNumerator_eq,
    criticalNermanDenominator_eq]
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  field_simp [hpos.ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
/-- The exponentially weighted count characteristic has the Nerman denominator as its mean.
The sum is over AHZ's initial line and each weight is `1 - exp (V'(u))`. -/
theorem integral_criticalStoppedLine_one_sub_exp :
    (∫ ω : ReproductionField, ∑' u : Address,
      (criticalStoppedLine 0 ω).indicator (fun u =>
        1 - Real.exp (criticalBinaryTilt * position 0 ω u)) u
      ∂fieldLaw sharedShiftCriticalBinaryLaw) = criticalNermanDenominator := by
  simpa only [criticalStoppedLine, NermanRatiosAux.rawLine, neg_zero, criticalNermanDenominator]
    using NermanRatiosAux.critical_line_one_sub_exp_aux
/-- The exponentially weighted overshoot characteristic has the Nerman numerator as its mean.
Its summand is `-V'(u) * exp (V'(u))` on AHZ's initial line. -/
theorem integral_criticalStoppedLine_neg_tiltedPosition_mul_exp :
    (∫ ω : ReproductionField, ∑' u : Address,
      (criticalStoppedLine 0 ω).indicator (fun u =>
        -(criticalBinaryTilt * position 0 ω u) *
          Real.exp (criticalBinaryTilt * position 0 ω u)) u
      ∂fieldLaw sharedShiftCriticalBinaryLaw) = criticalNermanNumerator := by
  simpa only [criticalStoppedLine, NermanRatiosAux.rawLine, neg_zero, criticalNermanNumerator]
    using NermanRatiosAux.critical_line_neg_tiltedPosition_mul_exp_aux
/-- The weighted second-overshoot characteristic has mean
`(ρ ^ 2 / 2) * E[U ^ 2]`. Its summand on the initial line is
`(V'(u)) ^ 2 / 2 * exp (V'(u))`. -/
theorem integral_criticalStoppedLine_sq_tiltedPosition_mul_exp :
    (∫ ω : ReproductionField, ∑' u : Address,
      (criticalStoppedLine 0 ω).indicator (fun u =>
        (criticalBinaryTilt * position 0 ω u) ^ 2 / 2 *
          Real.exp (criticalBinaryTilt * position 0 ω u)) u
      ∂fieldLaw sharedShiftCriticalBinaryLaw) = criticalNermanRemainderNumerator := by
  have h := NermanRatiosAux.critical_line_sq_tiltedPosition_mul_exp_aux
    integrable_criticalUndershoot_sq
  simpa only [criticalStoppedLine, NermanRatiosAux.rawLine, neg_zero,
    criticalNermanRemainderNumerator] using h
/-- The Nerman denominator is strictly positive for the critical binary tilted walk. This also
records the nondegeneracy needed in the final ratio, rather than relying on division's junk
value. -/
theorem criticalNermanDenominator_pos : 0 < criticalNermanDenominator := by
  rw [criticalNermanDenominator_eq]
  positivity
/-- [Nerman1981], Theorem 6.3, as applied by [AidekonHuZindy2013] with `α = 1` and
`λ_u = ∞`: in tilt-one coordinates, almost surely on the always-surviving critical binary field,
the line average of `exp (V' + s)` tends to `ρ E[U] / (E[exp (ρ U)] - 1)`. -/
theorem ae_tendsto_criticalTiltOneStoppedLineExponentialAverage :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun s : ℝ => criticalTiltOneStoppedLineExponentialAverage s ω) atTop
        (𝓝 criticalNermanRatioLimit) := by
  -- The addressed ladder at threshold zero regroups to exactly this tilt-one line average.
  rw [criticalNermanRatioLimit_eq]
  exact AddressedNermanRatio.ae_addressedCritical_exponential_ratio_bridge
/-- Nerman's second ratio [Nerman1981], as applied by [AidekonHuZindy2013]: the remainder
divided by the stopped-line count tends almost surely to its second-moment numerator divided by
`criticalNermanDenominator`. -/
theorem ae_tendsto_criticalTiltOneStoppedLineRemainderAverage :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun s : ℝ => criticalTiltOneStoppedLineRemainderAverage s ω) atTop
        (𝓝 criticalNermanRemainderRatioLimit) := by
  rw [criticalNermanRemainderRatioLimit_eq]
  filter_upwards [AddressedNermanRatio.ae_addressedCritical_remainder_ratio_bridge] with ω hω
  refine hω.congr fun s => ?_
  -- The supplier puts the sign inside each summand; `tsum_neg` moves it outside.
  have hneg (u : Address) :
      (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
        -(criticalBinaryTilt * position 0 ω u + s) *
          Real.exp (criticalBinaryTilt * position 0 ω u + s)) u =
        -((criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
          (criticalBinaryTilt * position 0 ω u + s) *
            Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) := by
    by_cases hu : u ∈ criticalStoppedLine (s / criticalBinaryTilt) ω
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      ring
    · simp [hu]
  simp only [criticalTiltOneStoppedLineRemainderAverage, criticalTiltOneStoppedLineRemainder,
    criticalTiltOneStoppedLine, criticalTiltOneStoppedLineCount, hneg, tsum_neg]
/-- Corollary of the remainder-average limit: after multiplying by `1 / s`, eventually for
positive real `s`, the remainder normalized by `s` and the line count tends almost surely to
zero. -/
theorem ae_tendsto_criticalTiltOneStoppedLineRemainder_div :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun s : ℝ => criticalTiltOneStoppedLineRemainder s ω /
        (s * (criticalTiltOneStoppedLineCount s ω).toReal)) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_criticalTiltOneStoppedLineRemainderAverage] with ω hω
  have hmul := hω.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [mul_zero] at hmul
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [criticalTiltOneStoppedLineRemainderAverage, div_eq_mul_inv]
  field_simp [hs.ne']
end BGW.BranchingRandomWalk
