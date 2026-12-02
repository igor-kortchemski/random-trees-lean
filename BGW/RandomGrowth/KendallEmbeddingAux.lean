/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.KendallConditionalPoisson
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
Private finite-dimensional and deterministic tools for Kendall's path embedding.
-/

@[expose] public section

namespace BGW.RandomGrowth.KendallEmbedding

open MeasureTheory ProbabilityTheory Filter
open BGW.Probability
open scoped ENNReal NNReal Topology

/-- Jointly varying gap sources and times preserve population measurability. -/
private theorem measurable_yulePopulation_comp {α : Type*} [MeasurableSpace α]
    (ω : α → ℕ → ℝ) (u : α → ℝ) (hω : ∀ n, Measurable fun a => ω a n)
    (hu : Measurable u) :
    Measurable fun a => yulePopulation (ω a) (u a) := by
  have hJ (n : ℕ) : Measurable fun a => RealWalk.partialSum (ω a) n := by
    unfold RealWalk.partialSum
    exact Finset.measurable_sum _ fun i _ => hω i
  have hcross (n : ℕ) : MeasurableSet {a | u a < RealWalk.partialSum (ω a) n} :=
    measurableSet_lt hu (hJ n)
  apply measurable_to_countable'
  intro k
  change MeasurableSet {a | yulePopulation (ω a) (u a) = k}
  cases k with
  | zero =>
      have heq : {a | yulePopulation (ω a) (u a) = 0} =
          {a | u a < RealWalk.partialSum (ω a) 0} ∪
            ⋂ n, {a | RealWalk.partialSum (ω a) n ≤ u a} := by
        ext a
        simp [yulePopulation, Set.eq_empty_iff_forall_notMem, not_lt]
      rw [heq]
      exact (hcross 0).union (MeasurableSet.iInter fun n =>
        measurableSet_le (hJ n) hu)
  | succ k =>
      have heq : {a | yulePopulation (ω a) (u a) = k + 1} =
          {a | u a < RealWalk.partialSum (ω a) (k + 1)} ∩
            ⋂ j : Fin (k + 1), {a | RealWalk.partialSum (ω a) j ≤ u a} := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        change sInf {n : ℕ | u a < RealWalk.partialSum (ω a) n} = k + 1 ↔ _
        constructor
        · intro h
          have hne : {n : ℕ | u a < RealWalk.partialSum (ω a) n}.Nonempty :=
            Nat.nonempty_of_sInf_eq_succ h
          refine ⟨?_, ?_⟩
          · rw [← h]
            exact Nat.sInf_mem hne
          · intro j
            apply not_lt.mp
            change (j : ℕ) ∉ {n : ℕ | u a < RealWalk.partialSum (ω a) n}
            apply Nat.notMem_of_lt_sInf
            simpa [h] using j.isLt
        · rintro ⟨hk, hbefore⟩
          apply le_antisymm (Nat.sInf_le hk)
          by_contra hnot
          have hlt : sInf {n : ℕ | u a < RealWalk.partialSum (ω a) n} < k + 1 :=
            Nat.lt_of_not_ge hnot
          have hmem := Nat.sInf_mem
            (show {n : ℕ | u a < RealWalk.partialSum (ω a) n}.Nonempty from ⟨k + 1, hk⟩)
          exact (not_lt_of_ge (hbefore ⟨sInf {n | u a < RealWalk.partialSum (ω a) n},
            hlt⟩)) hmem
      rw [heq]
      exact (hcross (k + 1)).inter (MeasurableSet.iInter fun j =>
        measurableSet_le (hJ j) hu)


/-- Weak-crossing population fibers are jointly measurable. -/
private theorem measurable_weakPopulation_comp {α : Type*} [MeasurableSpace α]
    (ω : α → ℕ → ℝ) (u : α → ℝ) (hω : ∀ n, Measurable fun a => ω a n)
    (hu : Measurable u) :
    Measurable fun a => sInf {n : ℕ | u a ≤ RealWalk.partialSum (ω a) n} := by
  have hJ (n : ℕ) : Measurable fun a => RealWalk.partialSum (ω a) n := by
    unfold RealWalk.partialSum
    exact Finset.measurable_sum _ fun i _ => hω i
  have hcross (n : ℕ) : MeasurableSet {a | u a ≤ RealWalk.partialSum (ω a) n} :=
    measurableSet_le hu (hJ n)
  apply measurable_to_countable'
  intro k
  change MeasurableSet {a | sInf {n : ℕ | u a ≤ RealWalk.partialSum (ω a) n} = k}
  cases k with
  | zero =>
      have heq : {a | sInf {n : ℕ | u a ≤ RealWalk.partialSum (ω a) n} = 0} =
          {a | u a ≤ RealWalk.partialSum (ω a) 0} ∪
            ⋂ n, {a | RealWalk.partialSum (ω a) n < u a} := by
        ext a
        simp [Set.eq_empty_iff_forall_notMem, not_le]
      rw [heq]
      exact (hcross 0).union (MeasurableSet.iInter fun n =>
        measurableSet_lt (hJ n) hu)
  | succ k =>
      have heq : {a | sInf {n : ℕ | u a ≤ RealWalk.partialSum (ω a) n} = k + 1} =
          {a | u a ≤ RealWalk.partialSum (ω a) (k + 1)} ∩
            ⋂ j : Fin (k + 1), {a | RealWalk.partialSum (ω a) j < u a} := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · intro h
          have hne : {n : ℕ | u a ≤ RealWalk.partialSum (ω a) n}.Nonempty :=
            Nat.nonempty_of_sInf_eq_succ h
          refine ⟨?_, ?_⟩
          · rw [← h]
            exact Nat.sInf_mem hne
          · intro j
            apply not_le.mp
            change (j : ℕ) ∉ {n : ℕ | u a ≤ RealWalk.partialSum (ω a) n}
            apply Nat.notMem_of_lt_sInf
            simpa [h] using j.isLt
        · rintro ⟨hk, hbefore⟩
          apply le_antisymm (Nat.sInf_le hk)
          by_contra hnot
          have hlt : sInf {n : ℕ | u a ≤ RealWalk.partialSum (ω a) n} < k + 1 :=
            Nat.lt_of_not_ge hnot
          have hmem := Nat.sInf_mem
            (show {n : ℕ | u a ≤ RealWalk.partialSum (ω a) n}.Nonempty from ⟨k + 1, hk⟩)
          exact (not_lt_of_ge hmem) (hbefore ⟨sInf {n | u a ≤ RealWalk.partialSum (ω a) n},
            hlt⟩)
      rw [heq]
      exact (hcross (k + 1)).inter (MeasurableSet.iInter fun j =>
        measurableSet_lt (hJ j) hu)


/-- The strictly positive times of a finite time set, in increasing order. -/
private noncomputable def eraseZeroTime (I : Finset ℝ≥0) : Fin (I.erase 0).card → ℝ≥0 :=
  fun i => ((I.erase 0).orderIsoOfFin rfl i : ℝ≥0)

/-- The count vector on the strictly positive part of a finite time set. -/
private noncomputable def eraseZeroRestrict (I : Finset ℝ≥0) (q : I → ℕ) :
    Fin (I.erase 0).card → ℕ :=
  fun i => q ⟨eraseZeroTime I i, Finset.mem_of_mem_erase
    ((I.erase 0).orderIsoOfFin rfl i).2⟩

/-- An inconsistent value at zero forces a finite restriction singleton to be null. -/
private theorem measure_restrict_singleton_zero {μ : Measure (ℝ≥0 → ℕ)}
    (hμ : ∀ᵐ p ∂μ, p 0 = 0) (I : Finset ℝ≥0) (hI : 0 ∈ I) (q : I → ℕ)
    (hq : q ⟨0, hI⟩ ≠ 0) : μ (I.restrict ⁻¹' {q}) = 0 := by
  refine (measure_congr (t := (∅ : Set (ℝ≥0 → ℕ))) ?_).trans measure_empty
  filter_upwards [hμ] with p hp
  apply propext
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have hqi := congrFun h ⟨0, hI⟩
  exact hq (hqi.symm.trans hp)

/-- After removing a specified zero coordinate with zero count, a finite restriction singleton is
almost surely the corresponding strictly positive evaluation event. -/
private theorem measure_restrict_singleton_of_zero
    {μ : Measure (ℝ≥0 → ℕ)}
    (hμ : ∀ᵐ p ∂μ, p 0 = 0) (I : Finset ℝ≥0) (q : I → ℕ)
    (hq : ∀ hI : 0 ∈ I, q ⟨0, hI⟩ = 0) :
    μ (I.restrict ⁻¹' {q}) = μ {p | ∀ i, p (eraseZeroTime I i) =
      eraseZeroRestrict I q i} := by
  apply measure_congr
  filter_upwards [hμ] with p hp
  apply propext
  constructor
  · intro h i
    have hi := congrFun h ⟨eraseZeroTime I i, Finset.mem_of_mem_erase
      ((I.erase 0).orderIsoOfFin rfl i).2⟩
    exact hi
  · intro h
    funext i
    by_cases hi : (i : ℝ≥0) = 0
    · have hI : 0 ∈ I := hi ▸ i.2
      have hqi : q i = 0 := by
        have hi' : i = ⟨0, hI⟩ := by
          apply Subtype.ext
          exact hi
        rw [hi']
        exact hq hI
      rw [hqi, ← hp]
      exact congrArg p hi
    · let j : ↥(I.erase 0) := ⟨(i : ℝ≥0), Finset.mem_erase.mpr ⟨hi, i.2⟩⟩
      let k : Fin (I.erase 0).card := ((I.erase 0).orderIsoOfFin rfl).symm j
      have hki' : ((I.erase 0).orderIsoOfFin rfl) k = j := by
        dsimp [k]
        exact OrderIso.apply_symm_apply _ _
      have hki : eraseZeroTime I k = (i : ℝ≥0) := congrArg Subtype.val hki'
      have hval := h k
      rw [hki] at hval
      have hqi : (⟨eraseZeroTime I k, Finset.mem_of_mem_erase
          ((I.erase 0).orderIsoOfFin rfl k).2⟩ : I) = i := by
        apply Subtype.ext
        exact hki
      exact hval.trans (congrArg q hqi)

/-- The zero-compatible restriction identity on a mapped source, intersected with a source event. -/
private theorem measure_inter_source_restrict_singleton_of_zero {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (K : α → ℝ≥0 → ℕ)
    (hμ : ∀ᵐ a ∂μ, K a 0 = 0) (I : Finset ℝ≥0) (q : I → ℕ)
    (hq : ∀ hI : 0 ∈ I, q ⟨0, hI⟩ = 0) (A : Set α) :
    μ (A ∩ (I.restrict ∘ K) ⁻¹' {q}) = μ (A ∩
      {a | ∀ i, K a (eraseZeroTime I i) = eraseZeroRestrict I q i}) := by
  apply measure_congr
  filter_upwards [hμ] with a ha
  apply propext
  apply and_congr_right'
  constructor
  · intro h i
    exact congrFun h ⟨eraseZeroTime I i, Finset.mem_of_mem_erase
      ((I.erase 0).orderIsoOfFin rfl i).2⟩
  · intro h
    funext i
    by_cases hi : (i : ℝ≥0) = 0
    · have hI : 0 ∈ I := hi ▸ i.2
      have hqi : q i = 0 := by
        have hi' : i = ⟨0, hI⟩ := by
          apply Subtype.ext
          exact hi
        rw [hi']
        exact hq hI
      rw [hqi, ← ha]
      exact congrArg (K a) hi
    · let j : ↥(I.erase 0) := ⟨(i : ℝ≥0), Finset.mem_erase.mpr ⟨hi, i.2⟩⟩
      let k : Fin (I.erase 0).card := ((I.erase 0).orderIsoOfFin rfl).symm j
      have hki' : ((I.erase 0).orderIsoOfFin rfl) k = j := by
        dsimp [k]
        exact OrderIso.apply_symm_apply _ _
      have hki : eraseZeroTime I k = (i : ℝ≥0) := congrArg Subtype.val hki'
      have hval := h k
      rw [hki] at hval
      have hqi : (⟨eraseZeroTime I k, Finset.mem_of_mem_erase
          ((I.erase 0).orderIsoOfFin rfl k).2⟩ : I) = i := by
        apply Subtype.ext
        exact hki
      exact hval.trans (congrArg q hqi)

/-- Measures on a product with countable second factor are determined by rectangles whose second
component is a singleton. -/
private theorem measure_ext_prod_singleton_right {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (μ ν : Measure (α × β)) [IsFiniteMeasure μ]
    (h : ∀ (B : Set α), MeasurableSet B → ∀ b : β, μ (B ×ˢ {b}) = ν (B ×ˢ {b})) :
    μ = ν := by
  apply Measure.ext_prod
  intro B S hB _
  have hset : B ×ˢ S = ⋃ b : S, B ×ˢ ({(b : β)} : Set β) := by
    ext x
    simp only [Set.mem_prod, Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    constructor
    · rintro ⟨hxB, hxS⟩
      exact ⟨x.2, hxS, hxB, rfl⟩
    · rintro ⟨b, hbS, hxB, rfl⟩
      exact ⟨hxB, hbS⟩
  have hd : Pairwise (Function.onFun Disjoint
      (fun b : S => B ×ˢ ({(b : β)} : Set β))) := by
    intro b c hbc
    apply Set.disjoint_left.mpr
    rintro x ⟨_, hxb⟩ ⟨_, hxc⟩
    apply hbc
    apply Subtype.ext
    exact hxb.symm.trans hxc
  have hm (b : S) : MeasurableSet (B ×ˢ ({(b : β)} : Set β)) :=
    hB.prod (measurableSet_singleton _)
  calc
    μ (B ×ˢ S) = ∑' b : S, μ (B ×ˢ ({(b : β)} : Set β)) := by
      rw [hset, measure_iUnion hd hm]
    _ = ∑' b : S, ν (B ×ˢ ({(b : β)} : Set β)) := by
      apply tsum_congr
      intro b
      exact h B hB b
    _ = ν (B ×ˢ S) := by rw [hset, measure_iUnion hd hm]

/-- Kendall's exponential clock is inverse to the logarithmic clock on valid inputs. -/
private theorem kendallTime_exp (lam e t : ℝ) (hlam : 0 < lam) (he : 0 < e) (ht : 0 ≤ t) :
    e * (Real.exp (lam * kendallTime lam e t) - 1) = t := by
  unfold kendallTime
  rw [mul_div_cancel₀ _ hlam.ne', Real.exp_log (by positivity), add_sub_cancel_left,
    mul_div_cancel₀ _ he.ne']

/-- Strict increase identifies the first weak crossing at any birth time. -/
private theorem weakCrossing_sInf_eq {A : ℕ → ℝ} (hA : StrictMono A) (m : ℕ) :
    sInf {n : ℕ | A m ≤ A n} = m := by
  apply le_antisymm (Nat.sInf_le (show A m ≤ A m from le_rfl))
  by_contra hnot
  have hlt : sInf {n : ℕ | A m ≤ A n} < m := Nat.lt_of_not_ge hnot
  have hmem := Nat.sInf_mem (show {n : ℕ | A m ≤ A n}.Nonempty from
    ⟨m, by change A m ≤ A m; exact le_rfl⟩)
  exact (not_le_of_gt (hA hlt)) hmem

/-- Positive gaps make the birth times strictly increasing. -/
private theorem strictMono_partialSum {π : ℕ → ℝ} (hπ : ∀ i, 0 < π i) :
    StrictMono (RealWalk.partialSum π) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [RealWalk.partialSum, RealWalk.partialSum, Finset.sum_range_succ]
  linarith [hπ n]

/-- Nonnegative gaps make the birth times monotone. -/
private theorem monotone_partialSum {π : ℕ → ℝ} (hπ : ∀ i, 0 ≤ π i) :
    Monotone (RealWalk.partialSum π) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [RealWalk.partialSum, RealWalk.partialSum, Finset.sum_range_succ]
  linarith [hπ n]

end BGW.RandomGrowth.KendallEmbedding
