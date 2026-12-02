/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.JumpEnumeration
public import BGW.StableTrees.StableJumpCompensation
public import BGW.Probability.PoissonCharacterizationLaw
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Finset.Sort
import BGW.StableTrees.LargeJumpAmplitudeAux
import BGW.StableTrees.LargeJumpAmplitudeProbAux
import BGW.StableTrees.LargeJumpAmplitudePoissonAux
import BGW.StableTrees.LargeJumpAmplitudeRestartAux
import BGW.StableTrees.LargeJumpAmplitudeMomentAux
import BGW.StableTrees.LargeJumpAmplitudeScaleAux
import BGW.StableTrees.LargeJumpAmplitudeTailAux
import BGW.StableTrees.StableFirstPassage
import BGW.StableTrees.StableStrongMarkov

/-!
# Large-jump partitions and inter-jump amplitudes of stable paths

For a local càdlàg path, the thresholded jump times are the times `s` whose signed jump
`physicalJumpSize f s` is strictly larger than `u`. On a finite horizon `T`, the ordered
partition starts at `0`, lists these times in `(0,T]`, and ends at `T`. Its blocks are
half-open, so the next large jump is excluded from the preceding amplitude. The infinite
sequence `largeJumpTime` uses `⊤` when no further thresholded jump exists.
These conventions describe large jumps for nonnegative cutoffs, and ordered raw jump times for
positive cutoffs.

Under the stable local law, thresholded jumps form a time-simple Lévy point measure. Their
count is Poisson, successive inter-jump amplitudes are iid and have a positive exponential
moment. The unclipped uniform estimate of [CurienKortchemski2014], `eq:vers1bis`, controls the
count and every raw inter-jump block. It implies the finite-horizon good-partition estimate,
which clips the terminal block. The clipped event's dyadic failure probabilities are summable.
-/



@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.Probability BGW.Probability.Stable

namespace BGW.StableTrees

/-- For `u ≥ 0`, the strictly positive jump times in `(0,T]` whose signed size is strictly
above `u`. For other cutoffs this is only the formal thresholded time set. -/
def largeJumpTimeSet (f : DLoc) (u : ℝ) (T : ℝ≥0) : Set ℝ≥0 :=
  {s | s ∈ Set.Ioc 0 T ∧ u < physicalJumpSize f s}

/-- Membership in the finite-horizon thresholded jump set is the strict signed-cutoff event.
-/
@[simp] theorem mem_largeJumpTimeSet (f : DLoc) (u : ℝ) (T : ℝ≥0) (s : ℝ≥0) :
    s ∈ largeJumpTimeSet f u T ↔ s ∈ Set.Ioc 0 T ∧ u < physicalJumpSize f s := by
  rfl

/-- For `u ≥ 0`, the number of strictly thresholded jumps in `(0,T]`; an infinite set has junk
count zero. For other cutoffs this is only the formal `Set.ncard`. -/
noncomputable def largeJumpCount (f : DLoc) (u : ℝ) (T : ℝ≥0) : ℕ :=
  (largeJumpTimeSet f u T).ncard

/-- At a nonnegative cutoff, the set count agrees with the natural-valued count of
`physicalJumpMeasure` on `(0,T]`. -/
theorem largeJumpCount_eq_natCount (f : DLoc) (u : ℝ) (T : ℝ≥0) (hu : 0 ≤ u) :
    largeJumpCount f u T =
      natCount (physicalJumpMeasure f) (Set.Ioc 0 T ×ˢ Set.Ioi u) := by
  simpa only [largeJumpCount, largeJumpTimeSet] using
    LargeJumpAmplitude.ncard_thresholdedJumps_eq_natCount f u T hu

/-- For `u > 0`, the first thresholded signed jump strictly after an extended time `q`, or `⊤`
if none exists. For `u ≤ 0`, this is only the formal infimum and can equal its left endpoint. -/
noncomputable def nextLargeJumpTime (f : DLoc) (u : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ s ∈ {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s}, (s : ℝ≥0∞)

private theorem nextLargeJumpTime_eq_min {u : ℝ} (hu : 0 < u) (f : DLoc)
    {q : ℝ≥0∞}
    (hne : {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s}.Nonempty) :
    ∃ r : ℝ≥0, nextLargeJumpTime f u q = r ∧
      q < (r : ℝ≥0∞) ∧ u < physicalJumpSize f r ∧
      ∀ s : ℝ≥0, q < (s : ℝ≥0∞) → u < physicalJumpSize f s → r ≤ s := by
  classical
  obtain ⟨t₀, ht₀⟩ := hne
  let A := {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s} ∩ Set.Iic t₀
  have hAfin : A.Finite := (finite_setOf_jump_gt_cadlag f.2 hu t₀).subset (by
    intro s hs
    refine ⟨hs.2, lt_of_lt_of_le hs.1.2 ?_⟩
    exact le_abs_self _)
  obtain ⟨r, hrA, hrmin⟩ := Set.exists_min_image A id hAfin ⟨t₀, ht₀, le_rfl⟩
  have hr_lower (s : ℝ≥0) (hs : q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s) : r ≤ s := by
    by_cases hst : s ≤ t₀
    · exact hrmin s ⟨hs, hst⟩
    · exact hrA.2.trans (not_le.mp hst).le
  refine ⟨r, ?_, hrA.1.1, hrA.1.2, fun s hqs hs => hr_lower s ⟨hqs, hs⟩⟩
  apply le_antisymm
  · exact iInf_le_of_le r (iInf_le_of_le hrA.1 le_rfl)
  · apply le_iInf
    intro s
    apply le_iInf
    intro hs
    exact_mod_cast hr_lower s hs

/-- At a positive cutoff, a finite next large-jump time is attained and strictly follows `q`. -/
theorem nextLargeJumpTime_attained {u : ℝ} (hu : 0 < u) (f : DLoc) (q : ℝ≥0∞)
    (hnext : nextLargeJumpTime f u q ≠ ⊤) :
    q < nextLargeJumpTime f u q ∧
      u < physicalJumpSize f (nextLargeJumpTime f u q).toNNReal := by
  have hq : q ≠ ⊤ := by
    rintro rfl
    apply hnext
    simp [nextLargeJumpTime]
  have hne : {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hnext (by simp [nextLargeJumpTime, h])
  obtain ⟨r, hr, hqr, hjr, -⟩ := nextLargeJumpTime_eq_min hu f hne
  rw [hr]
  simpa using And.intro hqr hjr

/-- Before the next large-jump time and strictly after `q`, no signed jump exceeds the cutoff.
This exclusion follows from the candidate set at every real cutoff. -/
theorem physicalJumpSize_le_of_lt_nextLargeJumpTime {u : ℝ}
    (f : DLoc) (q : ℝ≥0∞) {s : ℝ≥0} (hq : q < (s : ℝ≥0∞))
    (hs : (s : ℝ≥0∞) < nextLargeJumpTime f u q) : physicalJumpSize f s ≤ u := by
  apply le_of_not_gt
  intro hjump
  have hle : nextLargeJumpTime f u q ≤ (s : ℝ≥0∞) :=
    iInf_le_of_le s (iInf_le_of_le (show q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s from
      ⟨hq, hjump⟩) le_rfl)
  exact (not_le_of_gt hs) hle

/-- The next large-jump time is infinite exactly when no later time has a signed jump strictly
above the cutoff. This emptiness characterization holds at every real cutoff. -/
theorem nextLargeJumpTime_eq_top_iff {u : ℝ} (f : DLoc) (q : ℝ≥0∞) :
    nextLargeJumpTime f u q = ⊤ ↔
      ∀ s : ℝ≥0, q < (s : ℝ≥0∞) → physicalJumpSize f s ≤ u := by
  constructor
  · intro h s hqs
    apply le_of_not_gt
    intro hjump
    have hle : nextLargeJumpTime f u q ≤ (s : ℝ≥0∞) :=
      iInf_le_of_le s (iInf_le_of_le
        (show q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s from ⟨hqs, hjump⟩) le_rfl)
    rw [h] at hle
    exact (not_le_of_gt ENNReal.coe_lt_top) hle
  · intro h
    have hempty : {s : ℝ≥0 | q < (s : ℝ≥0∞) ∧ u < physicalJumpSize f s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hs => (not_lt_of_ge (h s hs.1)) hs.2
    simp [nextLargeJumpTime, hempty]

/-- For `u > 0`, the ordered raw boundaries start at zero and then enumerate the thresholded
jumps. Absent successors and all their successors are `⊤`; for other cutoffs this is only the
formal iterated infimum. -/
noncomputable def largeJumpTime (f : DLoc) (u : ℝ) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => nextLargeJumpTime f u (largeJumpTime f u n)

/-- For `u > 0`, the first strictly thresholded signed jump, or `⊤` if there is none. Since
physical time zero carries no jump, this is the first positive raw boundary. -/
noncomputable def firstLargeJumpTime (f : DLoc) (u : ℝ) : ℝ≥0∞ :=
  largeJumpTime f u 1

/-- The zero raw boundary is the origin. -/
@[simp] theorem largeJumpTime_zero (f : DLoc) (u : ℝ) : largeJumpTime f u 0 = 0 := by
  rfl

/-- Each successor raw boundary is the formal next-jump infimum after its predecessor. -/
theorem largeJumpTime_succ (f : DLoc) (u : ℝ) (n : ℕ) :
    largeJumpTime f u (n + 1) = nextLargeJumpTime f u (largeJumpTime f u n) := by
  rfl

/-- The first large-jump time is raw boundary one. -/
theorem firstLargeJumpTime_eq_largeJumpTime_one (f : DLoc) (u : ℝ) :
    firstLargeJumpTime f u = largeJumpTime f u 1 := by
  rfl

/-- Raw boundaries are increasing in the wide order, with `⊤` for exhausted sequences. -/
theorem monotone_largeJumpTime (f : DLoc) (u : ℝ) : Monotone (largeJumpTime f u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [largeJumpTime_succ, nextLargeJumpTime]
  apply le_iInf
  intro s
  apply le_iInf
  intro hs
  exact hs.1.le

/-- At a positive cutoff, a finite successor raw time carries a jump strictly above the cutoff. -/
theorem physicalJumpSize_largeJumpTime_succ {u : ℝ} (hu : 0 < u) (f : DLoc) (n : ℕ)
    (hfin : largeJumpTime f u (n + 1) ≠ ⊤) :
    u < physicalJumpSize f (largeJumpTime f u (n + 1)).toNNReal := by
  rw [largeJumpTime_succ] at hfin ⊢
  exact (nextLargeJumpTime_attained hu f _ hfin).2

/-- Strictly between successive raw boundaries, no signed jump exceeds the cutoff, at every real
cutoff. -/
theorem physicalJumpSize_le_of_between_largeJumpTime {u : ℝ}
    (f : DLoc) (n : ℕ) {s : ℝ≥0} (hleft : largeJumpTime f u n < (s : ℝ≥0∞))
    (hright : (s : ℝ≥0∞) < largeJumpTime f u (n + 1)) : physicalJumpSize f s ≤ u := by
  rw [largeJumpTime_succ] at hright
  exact physicalJumpSize_le_of_lt_nextLargeJumpTime f _ hleft hright

/-- The first thresholded time is a stopping time for every positive real cutoff. -/
theorem isStoppingTime_firstLargeJumpTime {u : ℝ} (hu : 0 < u) :
    IsStoppingTime DLoc.filtration (fun f => firstLargeJumpTime f u) := by
  exact LargeJumpAmplitude.isStoppingTime_signedNextJumpTime
    (isStoppingTime_const DLoc.filtration 0) hu

/-- Every ordered raw boundary is a stopping time for every positive real cutoff. -/
theorem isStoppingTime_largeJumpTime {u : ℝ} (hu : 0 < u) (n : ℕ) :
    IsStoppingTime DLoc.filtration (fun f => largeJumpTime f u n) := by
  induction n with
  | zero => exact isStoppingTime_const DLoc.filtration 0
  | succ n ih =>
      exact LargeJumpAmplitude.isStoppingTime_signedNextJumpTime ih hu

/-- Every ordered raw boundary is measurable for the ambient evaluation σ-algebra. -/
theorem measurable_largeJumpTime {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Measurable (fun f => largeJumpTime f u n) := by
  exact (isStoppingTime_largeJumpTime hu n).measurable'

/-- Every positive-cutoff finite-horizon thresholded jump set is finite, path by path. -/
theorem largeJumpTimeSet_finite {u : ℝ} (hu : 0 < u) (f : DLoc) (T : ℝ≥0) :
    (largeJumpTimeSet f u T).Finite := by
  apply (finite_setOf_jump_gt_cadlag f.2 hu T).subset
  intro s hs
  exact ⟨hs.1.2, lt_of_lt_of_le hs.2 (le_abs_self _)⟩

/-- On the stable range and at a positive cutoff, every fixed ordered raw jump time is almost
surely finite. -/
theorem ae_largeJumpTime_lt_top {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u)
    (n : ℕ) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), largeJumpTime f u n < ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstable := LargeJumpAmplitude.ae_exists_physicalJump_gt hθ hu
    have hE := LargeJumpAmplitude.measurableSet_exists_physicalJump_gt hu
    have hshift := LargeJumpAmplitude.ae_shiftAt hθ
      (isStoppingTime_largeJumpTime hu n) ih hE hstable
    filter_upwards [ih, hshift] with f hfin ⟨s, hs⟩
    rw [largeJumpTime_succ]
    have hle : nextLargeJumpTime f u (largeJumpTime f u n) ≤
        (((largeJumpTime f u n).toNNReal + s : ℝ≥0) : ℝ≥0∞) := by
      apply iInf_le_of_le ((largeJumpTime f u n).toNNReal + s)
      apply iInf_le_of_le ?_ le_rfl
      change largeJumpTime f u n <
          (((largeJumpTime f u n).toNNReal + s : ℝ≥0) : ℝ≥0∞) ∧
        u < physicalJumpSize f ((largeJumpTime f u n).toNNReal + s)
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal (ne_of_lt hfin)]
      have hs0 : 0 < s := by
        apply pos_iff_ne_zero.mpr
        rintro rfl
        exact zero_notMem_physicalJumpSet _
          ((mem_physicalJumpSet _ _).mpr (hu.trans hs))
      have hjump := physicalJumpSize_shift f (largeJumpTime f u n).toNNReal hs0
      change u < physicalJumpSize (DLoc.shiftAt (fun g => largeJumpTime g u n) f) s at hs
      rw [DLoc.shiftAt] at hs
      exact ⟨ENNReal.lt_add_right (ne_of_lt hfin) (ENNReal.coe_pos.mpr hs0).ne',
        hjump ▸ hs⟩
    exact hle.trans_lt ENNReal.coe_lt_top

/-- The ordered finite-horizon partition `(0,t₁,...,t_N,T)`. If the jump set is nonfinite,
its documented totalization is the constant zero partition. For `u > 0`, pathwise finiteness
makes this fallback unreachable. -/
noncomputable def largeJumpPartition (f : DLoc) (u : ℝ) (T : ℝ≥0) :
    Fin (largeJumpCount f u T + 2) → ℝ≥0 := by
  classical
  exact if h : (largeJumpTimeSet f u T).Finite then
    Fin.cases 0
      (Fin.lastCases T (fun i : Fin (largeJumpCount f u T) =>
        h.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ h).symm i))
  else fun _ => 0

/-- Every finite-horizon partition starts at zero, including the nonfinite fallback. -/
@[simp] theorem largeJumpPartition_zero (f : DLoc) (u : ℝ) (T : ℝ≥0) :
    largeJumpPartition f u T 0 = 0 := by
  classical
  rw [largeJumpPartition]
  split_ifs <;> rfl

/-- For a finite thresholded jump set, the terminal seam is exactly `T`. -/
@[simp] theorem largeJumpPartition_last (f : DLoc) (u : ℝ) (T : ℝ≥0)
    (hfin : (largeJumpTimeSet f u T).Finite) :
    largeJumpPartition f u T (Fin.last (largeJumpCount f u T + 1)) = T := by
  classical
  rw [largeJumpPartition]
  unfold largeJumpCount
  rw [dite_eq_left hfin]
  have hlast : Fin.last ((largeJumpTimeSet f u T).ncard + 1) =
      (Fin.last (largeJumpTimeSet f u T).ncard).succ := by rfl
  rw [hlast]
  rw [Fin.cases_succ, Fin.lastCases_last]

/-- Every interior finite-partition boundary is exactly one of the strictly thresholded jumps. -/
theorem largeJumpPartition_mem (f : DLoc) (u : ℝ) (T : ℝ≥0)
    (hfin : (largeJumpTimeSet f u T).Finite) (i : Fin (largeJumpCount f u T)) :
    largeJumpPartition f u T i.castSucc.succ ∈ largeJumpTimeSet f u T := by
  classical
  revert i
  unfold largeJumpCount
  intro i
  rw [largeJumpPartition]
  unfold largeJumpCount
  rw [dite_eq_left hfin]
  rw [Fin.cases_succ, Fin.lastCases_castSucc]
  exact (hfin.mem_toFinset).mp (Finset.orderEmbOfFin_mem _ _ i)

/-- Ordered finite-horizon boundaries are monotone; a jump at `T` may meet the terminal seam. -/
theorem monotone_largeJumpPartition (f : DLoc) (u : ℝ) (T : ℝ≥0) :
    Monotone (largeJumpPartition f u T) := by
  classical
  by_cases hfin : (largeJumpTimeSet f u T).Finite
  · let p : Fin (largeJumpCount f u T) → ℝ≥0 :=
      hfin.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hfin).symm
    have hp (i : Fin (largeJumpCount f u T)) :
        largeJumpPartition f u T i.castSucc.succ = p i := by
      revert i
      unfold largeJumpCount
      intro i
      rw [largeJumpPartition]
      unfold largeJumpCount
      rw [dite_eq_left hfin]
      rw [Fin.cases_succ, Fin.lastCases_castSucc]
    intro i j hij
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      induction i using Fin.lastCases with
      | last =>
        rw [show (Fin.last (largeJumpCount f u T)).succ =
          Fin.last (largeJumpCount f u T + 1) from rfl] at hij ⊢
        have hj : j = Fin.last (largeJumpCount f u T + 1) :=
          le_antisymm (Fin.le_last j) hij
        rw [hj]
      | cast i =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          induction j using Fin.lastCases with
          | last =>
            rw [show (Fin.last (largeJumpCount f u T)).succ =
              Fin.last (largeJumpCount f u T + 1) from rfl]
            rw [largeJumpPartition_last f u T hfin]
            exact (largeJumpPartition_mem f u T hfin i).1.2
          | cast j =>
            rw [hp i, hp j]
            apply (hfin.toFinset.orderEmbOfFin
              (Set.ncard_eq_toFinset_card _ hfin).symm).monotone
            have hij' : i.castSucc.succ.val ≤ j.castSucc.succ.val := hij
            change i.val + 1 ≤ j.val + 1 at hij'
            exact Nat.succ_le_succ_iff.mp hij'
  · intro i j _
    simp [largeJumpPartition, hfin]

private theorem largeJumpTime_eq_orderEmb {u : ℝ} (hu : 0 < u) (f : DLoc)
    (T : ℝ≥0) (hfin : (largeJumpTimeSet f u T).Finite)
    (i : Fin (largeJumpCount f u T)) :
    largeJumpTime f u (i.val + 1) =
      ((hfin.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hfin).symm i : ℝ≥0) :
        ℝ≥0∞) := by
  classical
  let S := largeJumpTimeSet f u T
  let N := largeJumpCount f u T
  let p : Fin N → ℝ≥0 :=
    hfin.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hfin).symm
  have hp_mem (i : Fin N) : p i ∈ S := (hfin.mem_toFinset).mp
    (Finset.orderEmbOfFin_mem _ _ i)
  have hp_range {s : ℝ≥0} (hs : s ∈ S) : ∃ i, p i = s := by
    have hs' : s ∈ hfin.toFinset := (hfin.mem_toFinset).mpr hs
    have hs'' : s ∈ (↑hfin.toFinset : Set ℝ≥0) := by simpa using hs'
    rw [← Finset.range_orderEmbOfFin] at hs''
    exact hs''
  have hp_strict : StrictMono p :=
    (hfin.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hfin).symm).strictMono
  have hp_mono : Monotone p := hp_strict.monotone
  have hranked : ∀ n : ℕ, (hn : n < N) →
      largeJumpTime f u (n + 1) = (p ⟨n, hn⟩ : ℝ≥0∞) := by
    intro n
    induction n with
    | zero =>
      intro hn
      let i₀ : Fin N := ⟨0, hn⟩
      let _ : NeZero N := ⟨Nat.ne_of_gt hn⟩
      have hne : {s : ℝ≥0 | (0 : ℝ≥0∞) < (s : ℝ≥0∞) ∧
          u < physicalJumpSize f s}.Nonempty := by
        exact ⟨p i₀, by exact_mod_cast (hp_mem i₀).1.1, (hp_mem i₀).2⟩
      obtain ⟨r, hr, hqr, hjr, hmin⟩ := nextLargeJumpTime_eq_min hu f hne
      have hrle : r ≤ p i₀ := hmin (p i₀)
        (by exact_mod_cast (hp_mem i₀).1.1) (hp_mem i₀).2
      have hrS : r ∈ S := by
        refine ⟨⟨?_, hrle.trans (hp_mem i₀).1.2⟩, hjr⟩
        have h0E : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := hqr
        exact ENNReal.coe_pos.mp h0E
      have hri : ∃ i, p i = r := hp_range hrS
      have hp_le : p i₀ ≤ r := by
        obtain ⟨i, hi⟩ := hri
        rw [← hi]
        exact hp_mono (Fin.zero_le i)
      change nextLargeJumpTime f u 0 = (p i₀ : ℝ≥0∞)
      rw [hr, le_antisymm hrle hp_le]
    | succ n ih =>
      intro hn
      have hn' : n < N := by omega
      have hprev := ih hn'
      let i : Fin N := ⟨n, hn'⟩
      let j : Fin N := ⟨n + 1, hn⟩
      have hij : i < j := by
        change n < n + 1
        omega
      have hnext : largeJumpTime f u (n + 1) < (p j : ℝ≥0∞) := by
        rw [hprev]
        exact_mod_cast hp_strict hij
      have hne : {s : ℝ≥0 | largeJumpTime f u (n + 1) < (s : ℝ≥0∞) ∧
          u < physicalJumpSize f s}.Nonempty :=
        ⟨p j, hnext, (hp_mem j).2⟩
      obtain ⟨r, hr, hqr, hjr, hmin⟩ := nextLargeJumpTime_eq_min hu f hne
      have hrle : r ≤ p j := hmin (p j) hnext (hp_mem j).2
      have hrS : r ∈ largeJumpTimeSet f u T := by
        refine ⟨⟨?_, hrle.trans (hp_mem j).1.2⟩, hjr⟩
        have h0E : (0 : ℝ≥0∞) < (r : ℝ≥0∞) :=
          (bot_le : (0 : ℝ≥0∞) ≤ largeJumpTime f u (n + 1)) |>.trans_lt hqr
        exact ENNReal.coe_pos.mp h0E
      change nextLargeJumpTime f u (largeJumpTime f u (n + 1)) = (p j : ℝ≥0∞)
      rw [hr]
      congr 1
      apply le_antisymm hrle
      obtain ⟨i', hi'⟩ := hp_range hrS
      rw [← hi']
      apply hp_mono
      have hltE : (p i : ℝ≥0∞) < (p i' : ℝ≥0∞) := by
        rw [hi', ← hprev]
        exact hqr
      have hlt : p i < p i' := by exact_mod_cast hltE
      have hii' : i < i' := hp_strict.lt_iff_lt.mp hlt
      change n + 1 ≤ i'.val
      exact hii'
  exact hranked i.val i.isLt

/-- A raw time is at most `T` exactly when its zero-based predecessor index is below the count
of thresholded jumps through `T`. -/
theorem largeJumpTime_succ_le_iff {u : ℝ} (hu : 0 < u) (f : DLoc) (T : ℝ≥0) (n : ℕ) :
    largeJumpTime f u (n + 1) ≤ (T : ℝ≥0∞) ↔ n < largeJumpCount f u T := by
  classical
  let S := largeJumpTimeSet f u T
  let N := largeJumpCount f u T
  have hfin : S.Finite := largeJumpTimeSet_finite hu f T
  let p : Fin N → ℝ≥0 :=
    hfin.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hfin).symm
  have hp_mem (i : Fin N) : p i ∈ S := (hfin.mem_toFinset).mp
    (Finset.orderEmbOfFin_mem _ _ i)
  have hp_range {s : ℝ≥0} (hs : s ∈ S) : ∃ i, p i = s := by
    have hs' : s ∈ (↑hfin.toFinset : Set ℝ≥0) := (hfin.mem_toFinset).mpr hs
    rw [← Finset.range_orderEmbOfFin] at hs'
    exact hs'
  have hp_strict : StrictMono p :=
    (hfin.toFinset.orderEmbOfFin (Set.ncard_eq_toFinset_card _ hfin).symm).strictMono
  have hranked (n : ℕ) (hn : n < N) :
      largeJumpTime f u (n + 1) = (p ⟨n, hn⟩ : ℝ≥0∞) :=
    largeJumpTime_eq_orderEmb hu f T hfin ⟨n, hn⟩
  constructor
  · intro hle
    induction n with
    | zero =>
      have hfin' : largeJumpTime f u 1 ≠ ⊤ :=
        ne_of_lt (hle.trans_lt ENNReal.coe_lt_top)
      have hatt := nextLargeJumpTime_attained hu f (largeJumpTime f u 0)
        (by rwa [← largeJumpTime_succ])
      have hmem : (largeJumpTime f u 1).toNNReal ∈ S := by
        refine ⟨⟨?_, ?_⟩, hatt.2⟩
        · have h0E : (0 : ℝ≥0∞) < ((largeJumpTime f u 1).toNNReal : ℝ≥0∞) :=
            by
              rw [ENNReal.coe_toNNReal hfin']
              exact (bot_le : (0 : ℝ≥0∞) ≤ largeJumpTime f u 0) |>.trans_lt
                (by simpa only [← largeJumpTime_succ] using hatt.1)
          exact ENNReal.coe_pos.mp h0E
        · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin']
          exact hle
      exact (Set.ncard_pos hfin).mpr ⟨_, hmem⟩
    | succ n ih =>
      have hprev_le : largeJumpTime f u (n + 1) ≤ (T : ℝ≥0∞) :=
        (monotone_largeJumpTime f u (Nat.le_succ (n + 1))) |>.trans hle
      have hn' : n < N := ih hprev_le
      have hfin' : largeJumpTime f u (n + 2) ≠ ⊤ :=
        ne_of_lt (hle.trans_lt ENNReal.coe_lt_top)
      have hatt := nextLargeJumpTime_attained hu f (largeJumpTime f u (n + 1))
        (by rwa [← largeJumpTime_succ])
      have hmem : (largeJumpTime f u (n + 2)).toNNReal ∈ S := by
        refine ⟨⟨?_, ?_⟩, hatt.2⟩
        · have h0E : (0 : ℝ≥0∞) < ((largeJumpTime f u (n + 2)).toNNReal : ℝ≥0∞) :=
            by
              rw [ENNReal.coe_toNNReal hfin']
              exact (bot_le : (0 : ℝ≥0∞) ≤ largeJumpTime f u (n + 1)) |>.trans_lt
                (by simpa only [← largeJumpTime_succ] using hatt.1)
          exact ENNReal.coe_pos.mp h0E
        · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin']
          exact hle
      obtain ⟨j, hj⟩ := hp_range hmem
      have hlt : (p ⟨n, hn'⟩ : ℝ≥0∞) < (p j : ℝ≥0∞) := by
        rw [← hranked n hn', hj, ENNReal.coe_toNNReal hfin']
        simpa only [← largeJumpTime_succ] using hatt.1
      have hij : (⟨n, hn'⟩ : Fin N) < j := hp_strict.lt_iff_lt.mp (by exact_mod_cast hlt)
      change n < j.val at hij
      change n + 1 < N
      omega
  · intro hn
    rw [hranked n hn]
    exact_mod_cast (hp_mem ⟨n, hn⟩).1.2

/-- Interior finite-partition boundaries agree with the ordered raw large-jump times. -/
theorem largeJumpPartition_interior_eq {u : ℝ} (hu : 0 < u) (f : DLoc) (T : ℝ≥0)
    (i : Fin (largeJumpCount f u T)) :
    (largeJumpPartition f u T i.castSucc.succ : ℝ≥0∞) =
      largeJumpTime f u ((i : ℕ) + 1) := by
  classical
  have hfin := largeJumpTimeSet_finite hu f T
  revert i
  unfold largeJumpCount
  intro i
  rw [largeJumpPartition]
  unfold largeJumpCount
  rw [dite_eq_left hfin]
  rw [Fin.cases_succ, Fin.lastCases_castSucc]
  exact (largeJumpTime_eq_orderEmb hu f T hfin i).symm

/-- The real diameter of a path image on the half-open interval `[a,b)`. Empty and reversed
intervals have diameter zero. The `Metric.diam` totalization gives zero on an unbounded image;
càdlàg paths have bounded images on these finite horizons. -/
noncomputable def intervalAmplitude (f : ℝ≥0 → ℝ) (a b : ℝ≥0) : ℝ :=
  Metric.diam (f '' Set.Ico a b)

/-- Empty and reversed half-open intervals have zero amplitude. -/
@[simp] theorem intervalAmplitude_of_le (f : ℝ≥0 → ℝ) {a b : ℝ≥0} (h : b ≤ a) :
    intervalAmplitude f a b = 0 := by
  simp [intervalAmplitude, Set.Ico_eq_empty (not_lt_of_ge h)]

/-- Half-open interval amplitude is nonnegative, including all totalized cases. -/
theorem intervalAmplitude_nonneg (f : ℝ≥0 → ℝ) (a b : ℝ≥0) :
    0 ≤ intervalAmplitude f a b := by
  exact Metric.diam_nonneg

/-- A local càdlàg path has bounded image on every finite half-open horizon. -/
theorem isBounded_image_Ico (f : DLoc) (a b : ℝ≥0) :
    Bornology.IsBounded (f.1 '' Set.Ico a b) := by
  apply Bornology.IsBounded.subset (BGW.Skorokhod.isBounded_range (DLoc.restrict b f))
  rintro y ⟨s, hs, rfl⟩
  exact ⟨⟨(s : ℝ), ⟨s.2, hs.2.le⟩⟩, rfl⟩

/-- Interval amplitude dominates every pairwise oscillation on the same half-open interval. -/
theorem abs_sub_le_intervalAmplitude (f : DLoc) {a b s t : ℝ≥0}
    (hs : s ∈ Set.Ico a b) (ht : t ∈ Set.Ico a b) :
    |f.1 s - f.1 t| ≤ intervalAmplitude f.1 a b := by
  simpa only [intervalAmplitude, Real.dist_eq] using
    Metric.dist_le_diam_of_mem (isBounded_image_Ico f a b) ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩

/-- The amplitude between raw boundaries `t_n` and `t_{n+1}`, with the `⊤`-to-zero junk
convention giving amplitude zero after exhaustion. -/
noncomputable def largeJumpAmplitude (f : DLoc) (u : ℝ) (n : ℕ) : ℝ :=
  intervalAmplitude f.1 (largeJumpTime f u n).toNNReal
    (largeJumpTime f u (n + 1)).toNNReal

/-- The amplitude of finite-partition block `i`, whose right endpoint is the next interior
jump or the terminal seam. -/
noncomputable def largeJumpBlockAmplitude (f : DLoc) (u : ℝ) (T : ℝ≥0)
    (i : Fin (largeJumpCount f u T + 1)) : ℝ :=
  intervalAmplitude f.1 (largeJumpPartition f u T i.castSucc)
    (largeJumpPartition f u T i.succ)

/-- Every nonterminal finite-partition block is the corresponding raw inter-jump block. -/
theorem largeJumpBlockAmplitude_castSucc {u : ℝ} (hu : 0 < u) (f : DLoc) (T : ℝ≥0)
    (i : Fin (largeJumpCount f u T)) :
    largeJumpBlockAmplitude f u T i.castSucc = largeJumpAmplitude f u (i : ℕ) := by
  classical
  have hPart (j : Fin (largeJumpCount f u T)) :
      largeJumpPartition f u T j.castSucc.succ =
        (largeJumpTime f u ((j : ℕ) + 1)).toNNReal := by
    rw [← largeJumpPartition_interior_eq hu f T j]
    simp
  have hN : 0 < largeJumpCount f u T := Nat.zero_lt_of_lt i.isLt
  let _ : NeZero (largeJumpCount f u T) := ⟨Nat.ne_of_gt hN⟩
  by_cases hi : (i : ℕ) = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst i
    rw [largeJumpBlockAmplitude, largeJumpAmplitude]
    rw [hPart 0]
    have hzero : (Fin.castSucc (0 : Fin (largeJumpCount f u T))).castSucc =
        (0 : Fin (largeJumpCount f u T + 2)) := Fin.ext rfl
    rw [hzero, largeJumpPartition_zero]
    simp [largeJumpTime_zero]
  · let j : Fin (largeJumpCount f u T) := ⟨(i : ℕ) - 1, by omega⟩
    have hleft : largeJumpPartition f u T i.castSucc.castSucc =
        largeJumpPartition f u T j.castSucc.succ := by
      congr 1
      apply Fin.ext
      dsimp [j]
      omega
    have hji : (j : ℕ) + 1 = (i : ℕ) := by
      dsimp [j]
      omega
    rw [largeJumpBlockAmplitude, largeJumpAmplitude]
    rw [hleft, hPart j, hPart i, hji]

/-- The terminal block runs from the last partition boundary before the seam to `T`. -/
theorem largeJumpBlockAmplitude_last {u : ℝ} (hu : 0 < u) (f : DLoc) (T : ℝ≥0) :
    largeJumpBlockAmplitude f u T (Fin.last _) =
      intervalAmplitude f.1
        (largeJumpPartition f u T (Fin.last (largeJumpCount f u T)).castSucc) T := by
  unfold largeJumpBlockAmplitude
  rw [show (Fin.last (largeJumpCount f u T)).succ =
    Fin.last (largeJumpCount f u T + 1) from rfl]
  rw [largeJumpPartition_last f u T (largeJumpTimeSet_finite hu f T)]

/-- Raw inter-large-jump amplitudes are measurable at every positive cutoff. -/
theorem measurable_largeJumpAmplitude {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Measurable (fun f => largeJumpAmplitude f u n) := by
  change Measurable (fun f => Metric.diam (f.1 ''
    Set.Ico (largeJumpTime f u n).toNNReal (largeJumpTime f u (n + 1)).toNNReal))
  exact LargeJumpAmplitude.measurable_intervalDiam _ _
    (measurable_largeJumpTime hu n).ennreal_toNNReal
    (measurable_largeJumpTime hu (n + 1)).ennreal_toNNReal

/-- The physical signed-jump point measure is a time-simple stationary Lévy point measure on
`1 < θ < 2`. This is the structural input to the Poisson characterization. -/
theorem isTimeSimpleLevy_physicalJumpMeasure {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    IsTimeSimpleLevy (stableLocalLaw θ : Measure DLoc) physicalJumpMeasure := by
  exact LargeJumpAmplitude.isTimeSimpleLevy_physical_aux hθ

/-- For `1 < θ < 2` and `0 < ε`, the real Poisson rate over unit time at cutoff `ε^(1/θ)`.
The rate is `levyConst θ / (θ * ε)` in the normalization of [CurienKortchemski2014]. At `ε = 0`,
Lean's division gives the totalized value zero. -/
noncomputable def largeJumpRate (θ ε : ℝ) : ℝ :=
  levyConst θ / (θ * ε)

/-- The thresholded count on `(0,T]` is exactly Poisson with rate `T * levyConst θ / (θ * ε)`
when the jump cutoff is `ε^(1/θ)`. -/
theorem largeJumpCount_poisson {θ ε : ℝ} (hθ : 1 < θ ∧ θ < 2) (hε : 0 < ε)
    (T : ℝ≥0) :
    (stableLocalLaw θ : Measure DLoc).map
        (fun f => largeJumpCount f (ε ^ (1 / θ)) T) =
      poissonMeasure (Real.toNNReal ((T : ℝ) * largeJumpRate θ ε)) := by
  have hu : 0 < ε ^ (1 / θ) := Real.rpow_pos_of_pos hε _
  rw [show (stableLocalLaw θ : Measure DLoc).map
      (fun f => largeJumpCount f (ε ^ (1 / θ)) T) =
    (stableLocalLaw θ : Measure DLoc).map (fun f => natCount (physicalJumpMeasure f)
      (Ioc 0 T ×ˢ Ioi (ε ^ (1 / θ)))) from Measure.map_congr
        (ae_of_all _ fun f => largeJumpCount_eq_natCount f _ T hu.le)]
  have hcount := LargeJumpAmplitude.map_natCount_physical hθ hu T
  rw [LargeJumpAmplitude.cutoff_rate hθ hε] at hcount
  simpa only [largeJumpRate] using hcount

/-- At `θ=3/2`, the unit-time Poisson rate is exactly `1/(2*√π*ε)`, including the totalized
zero value at `ε = 0`. -/
theorem largeJumpRate_three_halves (ε : ℝ) :
    largeJumpRate (3 / 2 : ℝ) ε = 1 / (2 * Real.sqrt Real.pi * ε) := by
  rw [largeJumpRate, BGW.Probability.Stable.levyConst_eq (by norm_num) (by norm_num)]
  rw [show 2 - (3 / 2 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  by_cases hε : ε = 0
  · subst ε
    simp
  · have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hpi, hε]
    ring

private theorem largeJumpTime_eq_restartTime (f : DLoc) (u : ℝ) (n : ℕ) :
    largeJumpTime f u n = LargeJumpAmplitude.restartTime f u n := by
  induction n with
  | zero => rw [largeJumpTime_zero, LargeJumpAmplitude.restartTime]
  | succ n ih =>
    rw [largeJumpTime_succ, LargeJumpAmplitude.restartTime, ← ih]
    unfold nextLargeJumpTime LargeJumpAmplitude.restartNextTime
    rfl

private theorem largeJumpAmplitude_eq_restartAmplitude :
    largeJumpAmplitude = LargeJumpAmplitude.restartAmplitude := by
  funext f u n
  rw [largeJumpAmplitude, intervalAmplitude, largeJumpTime_eq_restartTime,
    largeJumpTime_eq_restartTime]

/-- Successive raw inter-large-jump amplitudes are independent and have their common law:
full sequence independence and equality of every marginal with block zero. -/
theorem largeJumpAmplitude_iid {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2) (hu : 0 < u) :
    iIndepFun (fun (n : ℕ) (f : DLoc) => largeJumpAmplitude f u n)
        (stableLocalLaw θ : Measure DLoc) ∧
      ∀ n : ℕ, (stableLocalLaw θ : Measure DLoc).map
          (fun f => largeJumpAmplitude f u n) =
        (stableLocalLaw θ : Measure DLoc).map (fun f => largeJumpAmplitude f u 0) := by
  exact LargeJumpAmplitude.largeJumpAmplitude_iid_aux
    largeJumpAmplitude_eq_restartAmplitude hθ hu

/-- Every positive-cutoff initial inter-large-jump amplitude has a positive finite exponential
moment under the stable local law. -/
theorem exists_largeJumpAmplitude_expMoment {θ u : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hu : 0 < u) :
    ∃ lam : ℝ, 0 < lam ∧
      Integrable (fun f => Real.exp (lam * largeJumpAmplitude f u 0))
        (stableLocalLaw θ : Measure DLoc) := by
  rw [largeJumpAmplitude_eq_restartAmplitude]
  exact LargeJumpAmplitude.exists_restartAmplitude_expMoment hθ hu

/-- The unconditioned-process event of [CurienKortchemski2014], `eq:vers1bis`: count control
and the amplitude bound for every unclipped raw block with index at most the finite-horizon
large-jump count. -/
def largeJumpRawGood (f : DLoc) (θ ε η : ℝ) : Prop :=
  (largeJumpCount f (ε ^ (1 / θ)) 1 : ℝ) ≤ ε ^ (-1 - η) ∧
    ∀ n : ℕ, n ≤ largeJumpCount f (ε ^ (1 / θ)) 1 →
      largeJumpAmplitude f (ε ^ (1 / θ)) n ≤ ε ^ (1 / θ - η)

/-- The clipped finite-horizon good-partition event: count control and the amplitude bound for
every half-open block through the terminal seam. Its probabilistic meaning uses positive `ε`,
stable `θ` and `0 < η < 1/θ`. -/
def largeJumpPartitionGood (f : DLoc) (θ ε η : ℝ) : Prop :=
  (largeJumpCount f (ε ^ (1 / θ)) 1 : ℝ) ≤ ε ^ (-1 - η) ∧
    ∀ i : Fin (largeJumpCount f (ε ^ (1 / θ)) 1 + 1),
      largeJumpBlockAmplitude f (ε ^ (1 / θ)) 1 i ≤ ε ^ (1 / θ - η)

private noncomputable def partitionBoundary (u : ℝ) (T : ℝ≥0) (j : ℕ) (f : DLoc) :
    ℝ≥0 :=
  if j ≤ largeJumpCount f u T then (largeJumpTime f u j).toNNReal else T

private theorem largeJumpPartition_eq_boundary {u : ℝ} (hu : 0 < u) (f : DLoc)
    (T : ℝ≥0) (i : Fin (largeJumpCount f u T + 2)) :
    largeJumpPartition f u T i = partitionBoundary u T i.val f := by
  induction i using Fin.cases with
  | zero => simp [partitionBoundary]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [show (Fin.last (largeJumpCount f u T)).succ =
        Fin.last (largeJumpCount f u T + 1) from rfl]
      rw [largeJumpPartition_last f u T (largeJumpTimeSet_finite hu f T)]
      simp [partitionBoundary]
    | cast i =>
      have he := congrArg ENNReal.toNNReal (largeJumpPartition_interior_eq hu f T i)
      simpa [partitionBoundary, Nat.succ_le_of_lt i.isLt] using he

/-- The finite-horizon large-jump count is measurable at every nonnegative cutoff. -/
theorem measurable_largeJumpCount {u : ℝ} (hu : 0 ≤ u) (T : ℝ≥0) :
    Measurable (fun f => largeJumpCount f u T) := by
  simp_rw [fun f => largeJumpCount_eq_natCount f u T hu]
  exact measurable_natCount measurable_physicalJumpMeasure
    (measurableSet_Ioc.prod measurableSet_Ioi)

/-- If the first raw boundary after the unit horizon is finite, the unclipped raw good event
implies the clipped finite-horizon good event. -/
theorem largeJumpPartitionGood_of_rawGood {θ ε : ℝ} (hε : 0 < ε)
    (f : DLoc) {η : ℝ}
    (hfin : largeJumpTime f (ε ^ (1 / θ))
      (largeJumpCount f (ε ^ (1 / θ)) 1 + 1) ≠ ⊤)
    (hraw : largeJumpRawGood f θ ε η) :
    largeJumpPartitionGood f θ ε η := by
  classical
  have hu : 0 < ε ^ (1 / θ) := Real.rpow_pos_of_pos hε _
  let N := largeJumpCount f (ε ^ (1 / θ)) 1
  refine ⟨hraw.1, ?_⟩
  intro i
  induction i using Fin.lastCases with
  | cast i =>
    rw [largeJumpBlockAmplitude_castSucc hu f 1 i]
    exact hraw.2 i (Nat.le_of_lt i.isLt)
  | last =>
    rw [largeJumpBlockAmplitude_last hu f 1]
    have hnext : ((1 : ℝ≥0) : ℝ≥0∞) <
        largeJumpTime f (ε ^ (1 / θ)) (N + 1) := by
      apply lt_of_not_ge
      intro hle
      exact (lt_irrefl N) ((largeJumpTime_succ_le_iff hu f 1 N).mp hle)
    have hleft : largeJumpPartition f (ε ^ (1 / θ)) 1
        (Fin.last N).castSucc = (largeJumpTime f (ε ^ (1 / θ)) N).toNNReal := by
      rw [largeJumpPartition_eq_boundary hu]
      simp [partitionBoundary, N]
    have hsub : f.1 '' Set.Ico (largeJumpPartition f (ε ^ (1 / θ)) 1
        (Fin.last N).castSucc) 1 ⊆
        f.1 '' Set.Ico (largeJumpTime f (ε ^ (1 / θ)) N).toNNReal
          (largeJumpTime f (ε ^ (1 / θ)) (N + 1)).toNNReal := by
      rw [hleft]
      rintro y ⟨s, hs, rfl⟩
      refine ⟨s, ⟨hs.1, ?_⟩, rfl⟩
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin]
      have hs1 : (s : ℝ≥0∞) < ((1 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hs.2
      exact hs1.trans hnext
    exact (Metric.diam_mono hsub (isBounded_image_Ico f _ _)).trans (hraw.2 N le_rfl)

/-- Almost surely, finiteness of every raw boundary lets the unclipped raw good event imply the
clipped finite-horizon good event. -/
theorem ae_largeJumpPartitionGood_of_rawGood {θ ε η : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hε : 0 < ε) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      largeJumpRawGood f θ ε η → largeJumpPartitionGood f θ ε η := by
  have hscale : 0 < ε ^ (1 / θ) := Real.rpow_pos_of_pos hε _
  have hfinite : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      ∀ n : ℕ, largeJumpTime f (ε ^ (1 / θ)) n < ⊤ :=
    ae_all_iff.mpr fun n => ae_largeJumpTime_lt_top hθ hscale n
  filter_upwards [hfinite] with f hf
  exact fun hraw => largeJumpPartitionGood_of_rawGood hε f (ne_of_lt (hf _)) hraw

/-- At positive cutoff scale, the clipped good-partition event is measurable for the evaluation
σ-algebra. -/
theorem measurableSet_largeJumpPartitionGood (θ ε η : ℝ) (hε : 0 < ε) :
    MeasurableSet {f : DLoc | largeJumpPartitionGood f θ ε η} := by
  have hu : 0 < ε ^ (1 / θ) := Real.rpow_pos_of_pos hε _
  let u := ε ^ (1 / θ)
  let N : DLoc → ℕ := fun f => largeJumpCount f u 1
  have hN : Measurable N := measurable_largeJumpCount hu.le _
  have hb (j : ℕ) : Measurable (partitionBoundary u 1 j) :=
    Measurable.ite (measurableSet_le measurable_const hN)
      (measurable_largeJumpTime hu j).ennreal_toNNReal measurable_const
  have hset : {f : DLoc | largeJumpPartitionGood f θ ε η} =
      {f : DLoc | (N f : ℝ) ≤ ε ^ (-1 - η)} ∩
        ⋂ j : ℕ, ({f : DLoc | N f < j} ∪
          {f : DLoc | intervalAmplitude f.1 (partitionBoundary u 1 j f)
            (partitionBoundary u 1 (j + 1) f) ≤ ε ^ (1 / θ - η)}) := by
    ext f
    simp only [largeJumpPartitionGood, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h j
      by_cases hj : j ≤ N f
      · let i : Fin (N f + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
        right
        simpa only [largeJumpBlockAmplitude, largeJumpPartition_eq_boundary hu,
          Fin.val_castSucc, Fin.val_succ, i] using h i
      · exact Or.inl (lt_of_not_ge hj)
    · intro h i
      rw [largeJumpBlockAmplitude, largeJumpPartition_eq_boundary hu,
        largeJumpPartition_eq_boundary hu]
      exact (h i.val).resolve_left (not_lt_of_ge (Nat.le_of_lt_succ i.isLt))
  rw [hset]
  have hcast := (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp hN
  exact (measurableSet_le hcast measurable_const).inter
    (MeasurableSet.iInter fun j => (measurableSet_lt hN measurable_const).union
      (measurableSet_le
        (LargeJumpAmplitude.measurable_intervalDiam _ _ (hb j) (hb (j + 1))) measurable_const))

/-- The raw good-partition event is measurable for every positive error parameter. -/
theorem measurableSet_largeJumpRawGood (θ ε η : ℝ) (hε : 0 < ε) :
    MeasurableSet {f : DLoc | largeJumpRawGood f θ ε η} := by
  have hu : 0 < ε ^ (1 / θ) := Real.rpow_pos_of_pos hε _
  have hN := measurable_largeJumpCount hu.le 1
  simp only [largeJumpRawGood, ofPred_and, ofPred_forall, imp_iff_not_or, ofPred_or]
  have hcast := (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp hN
  exact (measurableSet_le hcast measurable_const).inter
    (MeasurableSet.iInter fun n =>
      (measurableSet_le measurable_const hN).compl.union
        (measurableSet_le (measurable_largeJumpAmplitude hu n) measurable_const))

private theorem measureReal_largeJumpCount_bad_le {θ η ε : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hε : 0 < ε) :
    (stableLocalLaw θ : Measure DLoc).real
      {f | ε ^ (-1 - η) < (largeJumpCount f (ε ^ (1 / θ)) 1 : ℝ)} ≤
        (levyConst θ / θ) * ε ^ η := by
  have hu := (Real.rpow_pos_of_pos hε (1 / θ)).le
  obtain ⟨hint, hmean⟩ := LargeJumpAmplitude.mean_natCount_physical hθ hε
  simp only [← largeJumpCount_eq_natCount _ _ _ hu] at hint hmean
  calc
    _ ≤ (∫ f, (largeJumpCount f (ε ^ (1 / θ)) 1 : ℝ)
        ∂(stableLocalLaw θ : Measure DLoc)) / ε ^ (-1 - η) :=
      LargeJumpAmplitude.measureReal_gt_le_mean_div (fun _ => Nat.cast_nonneg _) hint
        (Real.rpow_pos_of_pos hε _)
    _ = _ := by
      have hm : levyConst θ / (θ * ε) = (levyConst θ / θ) / ε := by rw [div_div]
      rw [hmean, hm]
      simp only [div_eq_mul_inv, mul_assoc]
      rw [← Real.rpow_neg hε.le, ← Real.rpow_neg_one ε, ← Real.rpow_add hε]
      exact congrArg (fun x : ℝ => levyConst θ * (θ⁻¹ * ε ^ x)) (by ring)

private theorem measureReal_largeJumpAmplitude_tail {θ η ε : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hε : 0 < ε) (n : ℕ) :
    (stableLocalLaw θ : Measure DLoc).real
      {f | ε ^ (1 / θ - η) < largeJumpAmplitude f (ε ^ (1 / θ)) n} =
    (stableLocalLaw θ : Measure DLoc).real
      {f | ε ^ (-η) < largeJumpAmplitude f 1 0} := by
  let P : Measure DLoc := stableLocalLaw θ
  let u := ε ^ (1 / θ)
  let B := Ioi (ε ^ (1 / θ - η))
  have hu : 0 < u := Real.rpow_pos_of_pos hε _
  calc
    _ = (P.map (fun f => largeJumpAmplitude f u n)).real B := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_largeJumpAmplitude hu n) measurableSet_Ioi]
      rfl
    _ = (P.map (fun f => largeJumpAmplitude f u 0)).real B := by
      rw [(largeJumpAmplitude_iid hθ hu).2 n]
    _ = _ := by
      rw [measureReal_def, Measure.map_apply (measurable_largeJumpAmplitude hu 0)
        measurableSet_Ioi, ← measureReal_def]
      change P.real {f | ε ^ (1 / θ - η) < largeJumpAmplitude f u 0} = _
      rw [largeJumpAmplitude_eq_restartAmplitude, sub_eq_add_neg, Real.rpow_add hε]
      exact LargeJumpAmplitude.measureReal_restartAmplitude_scale hθ hε

private theorem largeJumpRawGood_bad_bound {θ η : ℝ} (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (stableLocalLaw θ : Measure DLoc).real {f | ¬ largeJumpRawGood f θ ε η} ≤ C * ε ^ η := by
  obtain ⟨lam, hlam, hint⟩ := exists_largeJumpAmplitude_expMoment hθ one_pos
  exact LargeJumpAmplitude.count_amplitude_bad_bound
    (fun ε f => largeJumpCount f (ε ^ (1 / θ)) 1)
    (fun ε n f => largeJumpAmplitude f (ε ^ (1 / θ)) n)
    (fun f => largeJumpAmplitude f 1 0) hη
    (div_nonneg (levyConst_pos hθ.1 hθ.2).le (by linarith [hθ.1])) hlam hint
    (fun _ hε => measureReal_largeJumpCount_bad_le hθ hε)
    (fun _ hε n => measureReal_largeJumpAmplitude_tail hθ hε n)

/-- The unconditioned-process estimate of [CurienKortchemski2014], `eq:vers1bis`, with every
raw block through the next large jump after the unit horizon. Positivity `0 < η` suffices for
the probability estimate; `η < 1 / θ` keeps the amplitude threshold tending to zero
in the covering regime of [CurienKortchemski2014]. -/
theorem tendsto_largeJumpRawGood_stableLocalLaw {θ η : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1 / θ) :
    Tendsto
      (fun ε : ℝ => (stableLocalLaw θ : Measure DLoc).real
        {f | largeJumpRawGood f θ ε η})
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := largeJumpRawGood_bad_bound hθ hη.1
  exact LargeJumpAmplitude.tendsto_good_of_bad_bound
    (fun ε => {f | largeJumpRawGood f θ ε η}) hη.1
    (fun ε hε => measurableSet_largeJumpRawGood θ ε η hε) hC

/-- The finite-horizon `eq:vers1`-shaped estimate follows from the unclipped raw estimate by
`ae_largeJumpPartitionGood_of_rawGood`; its final block is clipped at time one. Positivity
`0 < η` suffices for the probability estimate; `η < 1 / θ` keeps the amplitude threshold tending
to zero in the covering regime of [CurienKortchemski2014]. -/
theorem tendsto_largeJumpPartition_good_stableLocalLaw {θ η : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1 / θ) :
    Tendsto
      (fun ε : ℝ => (stableLocalLaw θ : Measure DLoc).real
        {f | largeJumpPartitionGood f θ ε η})
      (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_largeJumpRawGood_stableLocalLaw hθ hη) tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hcomp : (stableLocalLaw θ : Measure DLoc) {f | largeJumpRawGood f θ ε η} ≤
        (stableLocalLaw θ : Measure DLoc) {f | largeJumpPartitionGood f θ ε η} :=
      measure_mono_ae (ae_largeJumpPartitionGood_of_rawGood hθ hε)
    exact ENNReal.toReal_mono (measure_ne_top _ _) hcomp
  · exact Eventually.of_forall fun _ => measureReal_le_one

/-- Dyadic failure probabilities for the clipped uniform good event are summable. This supplies
the Borel–Cantelli input required by any later a.e. dyadic covering eventuality. Positivity
`0 < η` suffices for the probability estimate; `η < 1 / θ` keeps the amplitude threshold tending
to zero in the covering regime of [CurienKortchemski2014]. -/
theorem summable_largeJumpPartition_bad_stableLocalLaw {θ η : ℝ}
    (hθ : 1 < θ ∧ θ < 2) (hη : 0 < η ∧ η < 1 / θ) :
    Summable (fun n : ℕ => (stableLocalLaw θ : Measure DLoc).real
      {f | ¬ largeJumpPartitionGood f θ ((2 : ℝ) ^ (-(n : ℝ))) η}) := by
  obtain ⟨C, _, hC⟩ := largeJumpRawGood_bad_bound hθ hη.1
  apply LargeJumpAmplitude.summable_dyadic_of_bad_bound
    (fun ε => {f | ¬ largeJumpPartitionGood f θ ε η}) hη.1 (C := C)
  intro ε hε hε₁
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans (hC ε hε hε₁)
  filter_upwards [ae_largeJumpPartitionGood_of_rawGood (η := η) hθ hε] with f hf
  exact mt hf

end BGW.StableTrees
