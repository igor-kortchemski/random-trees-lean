/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.NegativeDriftHittingTail

import BGW.Analysis.RegularVariation.GeneratingTauberianSeriesAux
import BGW.Probability.RandomWalk.WienerHopfAlgebraAux
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Wiener–Hopf identities for ladder times

The weak-ladder tail records paths whose positive-time partial sums stay negative. This module
gives the two generating identities for entrance and weak-ladder tails and their exact
coefficient convolution. The factorization splits the walk at its last maximum.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace BGW.Probability.RandomWalk

/-- The weak-ladder tail: the product-measure mass of `{W_k < 0 for every 1 ≤ k ≤ n}`. For a
probability law it is `P(T₁ > n)`, where `T₁ = inf {k ≥ 1 : W_k ≥ 0}` is the first weak
ascending ladder time (`T₁ = ∞` if the walk stays negative); it is one at `n = 0`. For a
non-probability law it is identically zero. -/
noncomputable def weakLadderTail (ν : Measure ℤ) (n : ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => ν).real {ω | ∀ k < n, walkPath ω (k + 1) < 0}

/-- The weak-ladder event is measurable. -/
theorem measurableSet_weakLadderTail (n : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | ∀ k < n, walkPath ω (k + 1) < 0} := by
  have h (k : ℕ) : MeasurableSet {ω : ℕ → ℤ | walkPath ω (k + 1) < 0} :=
    measurableSet_lt (measurable_walkPath (k + 1)) measurable_const
  have heq : {ω : ℕ → ℤ | ∀ k < n, walkPath ω (k + 1) < 0} =
      ⋂ k ∈ Finset.range n, {ω : ℕ → ℤ | walkPath ω (k + 1) < 0} := by
    ext ω
    simp
  rw [heq]
  exact (Finset.range n).measurableSet_biInter fun k _ => h k

/-- The first weak ladder time is positive: `P(T₁ > 0) = 1`. -/
@[simp] theorem weakLadderTail_zero (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    weakLadderTail ν 0 = 1 := by
  simp [weakLadderTail]

private theorem infinitePi_eq_zero_of_not_probability (ν : Measure ℤ)
    (hν : ¬IsProbabilityMeasure ν) : (Measure.infinitePi fun _ : ℕ => ν) = 0 := by
  classical
  rw [Measure.infinitePi]
  split_ifs with h
  · exact (hν (h 0)).elim
  · rfl

/-- The weak-ladder tail is antitone, for every step measure. -/
theorem antitone_weakLadderTail (ν : Measure ℤ) : Antitone (weakLadderTail ν) := by
  by_cases hν : IsProbabilityMeasure ν
  · let _ := hν
    intro m n hmn
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω k hk
    exact hω k (hk.trans_le hmn)
  · intro m n hmn
    rw [weakLadderTail, weakLadderTail, infinitePi_eq_zero_of_not_probability ν hν]
    simp

/-- The entrance survival tail is antitone, for every step measure. -/
theorem antitone_survivalTail (ν : Measure ℤ) : Antitone (survivalTail ν) := by
  by_cases hν : IsProbabilityMeasure ν
  · let _ := hν
    intro m n hmn
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω k hk
    exact hω k (hk.trans_le hmn)
  · intro m n hmn
    rw [survivalTail, survivalTail, infinitePi_eq_zero_of_not_probability ν hν]
    simp

private def reversePrefix (j : ℕ) (ω : ℕ → ℤ) (i : ℕ) : ℤ :=
  ω (if i < j then j - 1 - i else i)

private def shiftPrefix (j : ℕ) (ω : ℕ → ℤ) (i : ℕ) : ℤ :=
  ω (j + i)

private theorem walkPath_shiftPrefix (ω : ℕ → ℤ) (j k : ℕ) :
    walkPath (shiftPrefix j ω) k = walkPath ω (j + k) - walkPath ω j := by
  simp [walkPath, shiftPrefix, Finset.sum_range_add]

private theorem walkPath_reversePrefix (ω : ℕ → ℤ) {j k : ℕ} (hk : k ≤ j) :
    walkPath (reversePrefix j ω) k = walkPath ω j - walkPath ω (j - k) := by
  have hj : j - k + k = j := Nat.sub_add_cancel hk
  have hs : walkPath ω j = walkPath ω (j - k) + walkPath (shiftPrefix (j - k) ω) k := by
    rw [walkPath_shiftPrefix, hj, add_sub_cancel]
  rw [hs, add_sub_cancel_left]
  unfold walkPath
  rw [← Finset.sum_range_reflect (fun i => shiftPrefix (j - k) ω i)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [reversePrefix, shiftPrefix, ite_eq_left (show i < j by omega)]
  congr 1
  omega

private def lastMaximumEvent (n j : ℕ) : Set (ℕ → ℤ) :=
  {ω | (∀ k ≤ j, walkPath ω k ≤ walkPath ω j) ∧
    ∀ k ≤ n, j < k → walkPath ω k < walkPath ω j}

private def entranceEvent (j : ℕ) : Set (ℕ → ℤ) :=
  {ω | ∀ k < j + 1, 0 ≤ walkPath ω k}

private def negativeEvent (k : ℕ) : Set (ℕ → ℤ) :=
  {ω | ∀ i < k, walkPath ω (i + 1) < 0}

private theorem lastMaximumEvent_eq {n j : ℕ} (hj : j ≤ n) :
    lastMaximumEvent n j =
      reversePrefix j ⁻¹' entranceEvent j ∩ shiftPrefix j ⁻¹' negativeEvent (n - j) := by
  ext ω
  change ( (∀ k ≤ j, walkPath ω k ≤ walkPath ω j) ∧
    (∀ k ≤ n, j < k → walkPath ω k < walkPath ω j)) ↔
    (∀ k < j + 1, 0 ≤ walkPath (reversePrefix j ω) k) ∧
    (∀ k < n - j, walkPath (shiftPrefix j ω) (k + 1) < 0)
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · intro k hk
      rw [walkPath_reversePrefix ω (by omega : k ≤ j), sub_nonneg]
      exact hl _ (by omega)
    · intro k hk
      rw [walkPath_shiftPrefix, sub_neg]
      exact hr _ (by omega) (by omega)
  · rintro ⟨hl, hr⟩
    constructor
    · intro k hk
      have h := hl (j - k) (by omega)
      rwa [walkPath_reversePrefix ω (by omega : j - k ≤ j),
        Nat.sub_sub_self hk, sub_nonneg] at h
    · intro k hk hjk
      have h := hr (k - j - 1) (by omega)
      rw [walkPath_shiftPrefix, sub_neg] at h
      rwa [show j + (k - j - 1 + 1) = k by omega] at h

private theorem measurable_reversePrefix (j : ℕ) : Measurable (reversePrefix j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem measurable_shiftPrefix (j : ℕ) : Measurable (shiftPrefix j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem map_reversePrefix (ν : Measure ℤ) [IsProbabilityMeasure ν] (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (reversePrefix j) =
      Measure.infinitePi fun _ : ℕ => ν := by
  have hrev : Function.Injective (fun i => if i < j then j - 1 - i else i) := by
    intro i k hik
    dsimp at hik
    split_ifs at hik <;> omega
  exact Measure.map_infinitePi_infinitePi_of_inj hrev

private theorem map_shiftPrefix (ν : Measure ℤ) [IsProbabilityMeasure ν] (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (shiftPrefix j) =
      Measure.infinitePi fun _ : ℕ => ν :=
  Measure.map_infinitePi_infinitePi_of_inj (add_right_injective j)

private theorem prefixEndpoint_inter (ν : Measure ℤ) [IsProbabilityMeasure ν] (j k : ℕ)
    (S T : Set ℤ) :
    let μ := Measure.infinitePi fun _ : ℕ => ν
    μ ((reversePrefix j ⁻¹' ((fun ω => walkPath ω j) ⁻¹' S ∩ entranceEvent j)) ∩
      (shiftPrefix j ⁻¹' ((fun ω => walkPath ω k) ⁻¹' T ∩ negativeEvent k))) =
      μ ((fun ω => walkPath ω j) ⁻¹' S ∩ entranceEvent j) *
        μ ((fun ω => walkPath ω k) ⁻¹' T ∩ negativeEvent k) := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let E := (fun ω => walkPath ω j) ⁻¹' S ∩ entranceEvent j
  let N := (fun ω => walkPath ω k) ⁻¹' T ∩ negativeEvent k
  change μ (reversePrefix j ⁻¹' E ∩ shiftPrefix j ⁻¹' N) = μ E * μ N
  let left (ω : ℕ → ℤ) (i : Set.Iio j) := ω i
  let right (ω : ℕ → ℤ) (i : Set.Ici j) := ω i
  let rev (a : Set.Iio j → ℤ) (i : ℕ) :=
    if hi : i < j then a ⟨j - 1 - i, by show j - 1 - i < j; omega⟩ else 0
  let shift (a : Set.Ici j → ℤ) (i : ℕ) := a ⟨j + i, by simp⟩
  have hcoords : iIndepFun (fun i (ω : ℕ → ℤ) => ω i) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ z => z) (by fun_prop)
  have hind : IndepFun left right μ :=
    hcoords.indepFun_set _ _ (Set.Iio_disjoint_Ici le_rfl) (by fun_prop)
  have hmE : MeasurableSet E :=
    (MeasurableSet.of_discrete.preimage (measurable_walkPath j)).inter
      (measurableSet_survivalTail (j + 1))
  have hmN : MeasurableSet N :=
    (MeasurableSet.of_discrete.preimage (measurable_walkPath k)).inter
      (measurableSet_weakLadderTail k)
  have hmrev : Measurable rev := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < j
    · simpa [rev, hi] using
        (measurable_pi_apply (⟨j - 1 - i, by show j - 1 - i < j; omega⟩ : Set.Iio j))
    · simp [rev, hi]
  have hmshift : Measurable shift := Measurable.of_eval fun _ => measurable_pi_apply _
  have hleft : left ⁻¹' (rev ⁻¹' E) = reversePrefix j ⁻¹' E := by
    ext ω
    have heq (l : ℕ) (hl : l ≤ j) :
        walkPath (rev (left ω)) l = walkPath (reversePrefix j ω) l := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp [rev, left, reversePrefix, show i < j by omega]
    change (walkPath (rev (left ω)) j ∈ S ∧
      (∀ l < j + 1, 0 ≤ walkPath (rev (left ω)) l)) ↔
      walkPath (reversePrefix j ω) j ∈ S ∧
        (∀ l < j + 1, 0 ≤ walkPath (reversePrefix j ω) l)
    rw [heq j le_rfl]
    exact and_congr_right fun _ => forall_congr' fun l => forall_congr' fun hl =>
      Iff.of_eq (congrArg (0 ≤ ·) (heq l (by omega)))
  have hright : right ⁻¹' (shift ⁻¹' N) = shiftPrefix j ⁻¹' N := rfl
  have hmul := hind.measure_inter_preimage_eq_mul _ _ (hmrev hmE) (hmshift hmN)
  rw [hleft, hright, ← Measure.map_apply (measurable_reversePrefix j) hmE,
    ← Measure.map_apply (measurable_shiftPrefix j) hmN] at hmul
  rw [show μ.map (reversePrefix j) = μ from map_reversePrefix ν j,
    show μ.map (shiftPrefix j) = μ from map_shiftPrefix ν j] at hmul
  exact hmul

private theorem measure_lastMaximumEvent (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {n j : ℕ} (hj : j ≤ n) :
    (Measure.infinitePi fun _ : ℕ => ν).real (lastMaximumEvent n j) =
      survivalTail ν (j + 1) * weakLadderTail ν (n - j) := by
  have h := prefixEndpoint_inter ν j (n - j) univ univ
  simp only [Set.preimage_univ, Set.univ_inter] at h
  rw [lastMaximumEvent_eq hj, measureReal_def, h, ENNReal.toReal_mul]
  rfl

private theorem exists_lastMaximum (ω : ℕ → ℤ) (n : ℕ) :
    ∃ j ∈ Finset.range (n + 1), ω ∈ lastMaximumEvent n j := by
  let I := Finset.range (n + 1)
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image (walkPath ω) ⟨0, by simp [I]⟩
  let J := I.filter (fun k => walkPath ω k = walkPath ω i)
  have hJ : J.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  let j := J.max' hJ
  have hj := Finset.mem_filter.mp (Finset.max'_mem J hJ)
  refine ⟨j, hj.1, ?_, ?_⟩
  · intro k hk
    rw [hj.2]
    exact hmax k (Finset.mem_range.mpr (hk.trans_lt (Finset.mem_range.mp hj.1)))
  · intro k hk hjk
    rw [hj.2]
    have hki : k ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    refine lt_of_le_of_ne (hmax k hki) fun heq => ?_
    exact (not_le_of_gt hjk) (Finset.le_max' J k (Finset.mem_filter.mpr ⟨hki, heq⟩))

private theorem pairwiseDisjoint_lastMaximumEvent (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (n + 1))) (lastMaximumEvent n) := by
  intro i hi j hj hij
  change Disjoint (lastMaximumEvent n i) (lastMaximumEvent n j)
  rw [Set.disjoint_left]
  intro ω hωi hωj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hωj.1 i h.le))
      (hωi.2 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h)
  · exact (not_lt_of_ge (hωi.1 j h.le))
      (hωj.2 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h)

private theorem measurableSet_lastMaximumEvent {n j : ℕ} (hj : j ≤ n) :
    MeasurableSet (lastMaximumEvent n j) := by
  rw [lastMaximumEvent_eq hj]
  exact ((measurableSet_survivalTail (j + 1)).preimage
    (Measurable.of_eval fun _ => measurable_pi_apply _)).inter
    ((measurableSet_weakLadderTail (n - j)).preimage
      (Measurable.of_eval fun _ => measurable_pi_apply _))

private theorem iUnion_lastMaximumEvent (n : ℕ) :
    (⋃ j ∈ Finset.range (n + 1), lastMaximumEvent n j) = Set.univ := by
  refine Set.eq_univ_of_forall fun ω => ?_
  obtain ⟨j, hj, hω⟩ := exists_lastMaximum ω n
  exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, hω⟩⟩

/-- **Exact Wiener–Hopf product.** For every `n`, `∑_{i + j = n} P(ζ > i) P(T₁ > j) = 1`: the
last weak ladder time at or before `n` (that of `W₀, …, W_n`) equals `i` with probability
`P(ζ > i) P(T₁ > n - i)` for `0 ≤ i ≤ n`
([KortchemskiRichier2020Condensation], `lem:In`). Summed against `sⁿ` this is
`(∑ P(ζ > n) sⁿ) (∑ P(T₁ > n) sⁿ) = (1 - s)⁻¹`. It holds for every probability law,
including the no-hit (`δ₋₁`) and immediate-hit (`δ₊₁`) cases. -/
theorem wienerHopf_product (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, survivalTail ν (p.1 + 1) * weakLadderTail ν p.2 = 1 := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  have hmeas (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      MeasurableSet (lastMaximumEvent n j) :=
    measurableSet_lastMaximumEvent (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hsum := measureReal_biUnion_finset (μ := μ) (pairwiseDisjoint_lastMaximumEvent n) hmeas
  rw [iUnion_lastMaximumEvent, probReal_univ] at hsum
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hsum]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact (measure_lastMaximumEvent ν (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm

private noncomputable def endpointLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) (E : Set (ℕ → ℤ)) : FiniteMeasure ℤ :=
  ⟨((Measure.infinitePi fun _ : ℕ => ν).restrict E).map (fun ω => walkPath ω n), by
    infer_instance⟩

private theorem endpointLaw_apply (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) (E : Set (ℕ → ℤ)) (S : Set ℤ) :
    (endpointLaw ν n E : Measure ℤ) S =
      (Measure.infinitePi fun _ : ℕ => ν) ((fun ω => walkPath ω n) ⁻¹' S ∩ E) := by
  change ((Measure.infinitePi fun _ : ℕ => ν).restrict E).map (fun ω => walkPath ω n) S = _
  rw [Measure.map_apply (measurable_walkPath n) MeasurableSet.of_discrete,
    Measure.restrict_apply (MeasurableSet.of_discrete.preimage (measurable_walkPath n))]

private theorem endpointLaw_zero (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    (endpointLaw ν 0 univ : Measure ℤ) = Measure.dirac 0 := by
  simp [endpointLaw, walkPath_zero, Measure.map_const]

private theorem endpointLaw_succ (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (endpointLaw ν (n + 1) univ : Measure ℤ) = (endpointLaw ν n univ : Measure ℤ) ∗ ν := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  have hcoords : iIndepFun (fun i (ω : ℕ → ℤ) => ω i) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ z => z) (by fun_prop)
  have hind : IndepFun (fun ω : ℕ → ℤ => walkPath ω n) (fun ω => ω n) μ := by
    have h := hcoords.indepFun_finsetSum_of_notMem (fun _ => measurable_pi_apply _)
      (Finset.notMem_range_self (n := n))
    have he : (∑ j ∈ Finset.range n, fun ω : ℕ → ℤ => ω j) =
        fun ω => walkPath ω n := by
      funext ω
      simp only [Finset.sum_apply, walkPath]
    rwa [he] at h
  have hs := hind.map_add_eq_map_conv_map (measurable_walkPath n) (measurable_pi_apply n)
  simpa [endpointLaw, walkPath_succ, Pi.add_def, μ, Measure.infinitePi_map_eval] using hs

private theorem endpointLaw_lastMaximum (ν : Measure ℤ) [IsProbabilityMeasure ν] {j n : ℕ}
    (hj : j ≤ n) :
    (endpointLaw ν n (lastMaximumEvent n j) : Measure ℤ) =
      (endpointLaw ν j (entranceEvent j) : Measure ℤ) ∗
        (endpointLaw ν (n - j) (negativeEvent (n - j)) : Measure ℤ) := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let F (ω : ℕ → ℤ) :=
    (walkPath (reversePrefix j ω) j, walkPath (shiftPrefix j ω) (n - j))
  have hF : Measurable F :=
    ((measurable_walkPath j).comp (measurable_reversePrefix j)).prodMk
      ((measurable_walkPath (n - j)).comp (measurable_shiftPrefix j))
  have hp : ((endpointLaw ν j (entranceEvent j) : Measure ℤ).prod
      (endpointLaw ν (n - j) (negativeEvent (n - j)) : Measure ℤ)) =
      (μ.restrict (lastMaximumEvent n j)).map F := by
    apply Measure.prod_eq
    intro S T hS hT
    rw [Measure.map_apply hF (hS.prod hT), Measure.restrict_apply (hF (hS.prod hT)),
      lastMaximumEvent_eq hj, endpointLaw_apply, endpointLaw_apply]
    have hE : (F ⁻¹' (S ×ˢ T)) ∩
        (reversePrefix j ⁻¹' entranceEvent j ∩ shiftPrefix j ⁻¹' negativeEvent (n - j)) =
        reversePrefix j ⁻¹' ((fun ω => walkPath ω j) ⁻¹' S ∩ entranceEvent j) ∩
          shiftPrefix j ⁻¹'
            ((fun ω => walkPath ω (n - j)) ⁻¹' T ∩ negativeEvent (n - j)) := by
      ext ω
      change (_ ∧ _) ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
      tauto
    rw [hE]
    exact prefixEndpoint_inter ν j (n - j) S T
  rw [Measure.conv, hp, Measure.map_map (by fun_prop) hF, endpointLaw]
  change (μ.restrict (lastMaximumEvent n j)).map (fun ω => walkPath ω n) =
    (μ.restrict (lastMaximumEvent n j)).map ((fun x => x.1 + x.2) ∘ F)
  congr 1
  funext ω
  simp [F, walkPath_reversePrefix ω (le_refl j), walkPath_shiftPrefix,
    Nat.add_sub_of_le hj, walkPath_zero]

private theorem endpointLaw_factor (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (endpointLaw ν n univ : Measure ℤ) = ∑ p ∈ Finset.antidiagonal n,
      (endpointLaw ν p.1 (entranceEvent p.1) : Measure ℤ) ∗
        (endpointLaw ν p.2 (negativeEvent p.2) : Measure ℤ) := by
  ext S hS
  rw [Measure.finsetSum_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    endpointLaw_apply, inter_univ]
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let f (j : ℕ) := (fun ω => walkPath ω n) ⁻¹' S ∩ lastMaximumEvent n j
  have hpair : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) f := by
    intro i hi j hj hij
    exact (pairwiseDisjoint_lastMaximumEvent n hi hj hij).mono inter_subset_right
      inter_subset_right
  have hmeas (j : ℕ) (hj : j ∈ Finset.range (n + 1)) : MeasurableSet (f j) :=
    (hS.preimage (measurable_walkPath n)).inter
      (measurableSet_lastMaximumEvent (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hu : (⋃ j ∈ Finset.range (n + 1), f j) = (fun ω => walkPath ω n) ⁻¹' S := by
    simp only [f, ← inter_iUnion, iUnion_lastMaximumEvent, inter_univ]
  rw [← hu, measure_biUnion_finset hpair hmeas]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← endpointLaw_lastMaximum ν (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
    endpointLaw_apply]

private theorem entrance_recurrence (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    ((n : ℝ) + 1) * survivalTail ν (n + 2) =
      ∑ p ∈ Finset.antidiagonal n, survivalTail ν (p.1 + 1) * sumTail ν (p.2 + 1) := by
  have h := WienerHopfTauberian.entrance_coefficients
    (a := fun n => endpointLaw ν n (entranceEvent n))
    (b := fun n => endpointLaw ν n (negativeEvent n))
    (r := fun n => endpointLaw ν n univ) (μ := ⟨ν, inferInstance⟩)
  have hE0 : entranceEvent 0 = univ := by
    ext ω
    simp [entranceEvent, walkPath_zero]
  have hN0 : negativeEvent 0 = univ := by
    ext ω
    simp [negativeEvent]
  have hA (n : ℕ) : (endpointLaw ν n (entranceEvent n) : Measure ℤ) (Iio 0) = 0 := by
    rw [endpointLaw_apply]
    have he : (fun ω => walkPath ω n) ⁻¹' Iio 0 ∩ entranceEvent n = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω h => ?_
      exact (not_lt_of_ge (h.2 n (Nat.lt_succ_self n))) h.1
    rw [he, measure_empty]
  have hB (n : ℕ) :
      (endpointLaw ν (n + 1) (negativeEvent (n + 1)) : Measure ℤ) (Ici 0) = 0 := by
    rw [endpointLaw_apply]
    have he : (fun ω => walkPath ω (n + 1)) ⁻¹' Ici 0 ∩ negativeEvent (n + 1) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω h => ?_
      exact (not_lt_of_ge h.1) (h.2 n (Nat.lt_succ_self n))
    rw [he, measure_empty]
  have hmain := h (by rw [hE0]; exact endpointLaw_zero ν)
    (by rw [hN0]; exact endpointLaw_zero ν) hA hB (endpointLaw_succ ν)
    (endpointLaw_factor ν) n
  have hsurv (n : ℕ) :
      (endpointLaw ν n (entranceEvent n) : Measure ℤ).real univ = survivalTail ν (n + 1) := by
    rw [measureReal_def, endpointLaw_apply, preimage_univ, univ_inter]
    rfl
  have hsum (n : ℕ) : (endpointLaw ν n univ : Measure ℤ).real (Ici 0) = sumTail ν n := by
    rw [measureReal_def, endpointLaw_apply, inter_univ, sumTail_eq_infinitePi]
    rfl
  simpa only [hsurv, hsum, Nat.add_assoc] using hmain

private theorem bounded_series {a : ℕ → ℝ} (ha : ∀ n, ‖a n‖ ≤ 1) {s : ℝ}
    (hs : ‖s‖ < 1) : Summable (fun n => a n * s ^ n) := by
  apply Summable.of_norm_bounded
    (summable_geometric_of_norm_lt_one (show ‖‖s‖‖ < 1 by simpa))
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (ha n)

private theorem survivalTail_bound (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    ‖survivalTail ν (n + 1)‖ ≤ 1 := by
  rw [survivalTail, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private theorem sumTail_bound (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    ‖sumTail ν (n + 1)‖ ≤ 1 := by
  rw [sumTail_eq_infinitePi, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private theorem tsum_mul_coefficients {a b : ℕ → ℝ} (ha : ∀ n, ‖a n‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1) {s : ℝ} (hs : ‖s‖ < 1) :
    (∑' n, a n * s ^ n) * (∑' n, b n * s ^ n) =
      ∑' n, (∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) * s ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (bounded_series ha hs).norm (bounded_series hb hs).norm]
  apply tsum_congr
  intro n
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

/-- **Wiener–Hopf identity for the entrance time.** For `0 ≤ s < 1`,
`∑ₙ P(ζ > n) sⁿ = exp (∑_{k ≥ 1} P(W_k ≥ 0) sᵏ / k)`, where `ζ` is the first time
`k ≥ 1` with `W_k < 0`. See [Feller1971], Chapter XII.7, Theorem 4. -/
theorem entranceGenerating_eq_exp (ν : Measure ℤ) [IsProbabilityMeasure ν] {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ => survivalTail ν (n + 1) * s ^ n)
      (Real.exp (∑' k : ℕ, sumTail ν (k + 1) / ((k : ℝ) + 1) * s ^ (k + 1))) := by
  let a (n : ℕ) := survivalTail ν (n + 1)
  let c (n : ℕ) := sumTail ν (n + 1)
  let P (t : ℝ) := ∑' n : ℕ, a n * t ^ n
  let G (t : ℝ) := ∑' n : ℕ, c n / ((n : ℝ) + 1) * t ^ (n + 1)
  let F (t : ℝ) := P t * Real.exp (-G t)
  have ha : ∀ n, ‖a n‖ ≤ 1 := survivalTail_bound ν
  have hc : ∀ n, ‖c n‖ ≤ 1 := sumTail_bound ν
  have hclin (n : ℕ) : ‖c n‖ ≤ 1 * ((n : ℝ) + 1) := (hc n).trans (by simp)
  have hP (t : ℝ) (ht : |t| < 1) : HasDerivAt P (P t * ∑' n : ℕ, c n * t ^ n) t := by
    have he : (∑' n : ℕ, (((n : ℝ) + 1) * a (n + 1)) * t ^ n) =
        P t * ∑' n : ℕ, c n * t ^ n := by
      rw [show P t = ∑' n : ℕ, a n * t ^ n by rfl, tsum_mul_coefficients ha hc ht]
      apply tsum_congr
      intro n
      rw [show ((n : ℝ) + 1) * a (n + 1) =
          ∑ p ∈ Finset.antidiagonal n, a p.1 * c p.2 from entrance_recurrence ν n]
    rw [← he]
    exact BGW.Analysis.RegularVariation.WienerHopfTauberian.hasDerivAt_coefficients ha ht
  have hF (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F 0 t := by
    have h := (hP t (abs_lt.mpr ht)).mul
      ((BGW.Analysis.RegularVariation.WienerHopfTauberian.hasDerivAt_logCoefficients
        hclin (abs_lt.mpr ht)).neg.exp)
    convert h using 1
    ring
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hconst : F s = F 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun t ht => (hF t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hF t ht).deriv) hs' (by norm_num)
  have hF0 : F 0 = 1 := by simp [F, P, G, a, zero_pow_eq, tsum_ite_eq]
  have hEq : P s = Real.exp (G s) := by
    have h := congrArg (fun v => v * Real.exp (G s)) (hconst.trans hF0)
    simpa [F, mul_assoc, ← Real.exp_add] using h
  exact hEq ▸ (bounded_series ha (abs_lt.mpr hs')).hasSum

/-- **Wiener–Hopf identity for the first weak ladder time.** For `0 ≤ s < 1`,
`∑ₙ P(T₁ > n) sⁿ = (1 - s)⁻¹ exp (-∑_{k ≥ 1} P(W_k ≥ 0) sᵏ / k)`, equivalently
`1 - E[s^{T₁}; T₁ < ∞] = exp (-∑_{k ≥ 1} P(W_k ≥ 0) sᵏ / k)`.
See [Feller1971], Chapter XII.7, Theorem 1. -/
theorem weakLadderGenerating_eq (ν : Measure ℤ) [IsProbabilityMeasure ν] {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ => weakLadderTail ν n * s ^ n)
      ((1 - s)⁻¹ *
        Real.exp (-∑' k : ℕ, sumTail ν (k + 1) / ((k : ℝ) + 1) * s ^ (k + 1))) := by
  let a (n : ℕ) := survivalTail ν (n + 1)
  let b (n : ℕ) := weakLadderTail ν n
  have ha : ∀ n, ‖a n‖ ≤ 1 := survivalTail_bound ν
  have hb (n : ℕ) : ‖b n‖ ≤ 1 := by
    change ‖weakLadderTail ν n‖ ≤ 1
    rw [weakLadderTail, Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hnorm : ‖s‖ < 1 := by simpa [Real.norm_of_nonneg hs.1] using hs.2
  have hprod := tsum_mul_coefficients ha hb hnorm
  simp only [a, b, wienerHopf_product ν, one_mul] at hprod
  rw [(hasSum_geometric_of_lt_one hs.1 hs.2).tsum_eq,
    (entranceGenerating_eq_exp ν hs).tsum_eq] at hprod
  let L := ∑' k : ℕ, sumTail ν (k + 1) / ((k : ℝ) + 1) * s ^ (k + 1)
  have hEq : (∑' n : ℕ, b n * s ^ n) = (1 - s)⁻¹ * Real.exp (-L) := by
    change Real.exp L * (∑' n : ℕ, b n * s ^ n) = _ at hprod
    apply (mul_left_cancel₀ (Real.exp_ne_zero L))
    rw [hprod, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact hEq ▸ (bounded_series hb hnorm).hasSum

end BGW.Probability.RandomWalk
