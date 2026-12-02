/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkStrongMarkov
public import BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal

/-!
# Fibre-wise exchange of the first and last marked entries

Fixed coordinate transpositions identify the stopped-bridge fibres after exchanging their first
and last marked entries.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkMainAuxExchange

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.GeneralA
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
open BGW.StableTrees.LeafConditioning.Vervaat
open BGW.StableTrees.LeafConditioning.Vervaat.Cyclic
open scoped ENNReal NNReal Topology

noncomputable section

/-- A fixed transposition of walk coordinates. -/
private def swapWalk (a b : ℕ) (ω : ℕ → ℕ) : ℕ → ℕ :=
  MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℕ) (Equiv.swap a b) ω

private theorem swapWalk_apply_same (a b i : ℕ) (hi : i ≠ a) (hi' : i ≠ b)
    (ω : ℕ → ℕ) :
    swapWalk a b ω i = ω i := by
  have he : Equiv.swap a b i = i := Equiv.swap_apply_of_ne_of_ne hi hi'
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => ℕ)
    (Equiv.swap a b) ω i
  simpa only [swapWalk, he] using h

private theorem swapWalk_apply_left (a b : ℕ) (ω : ℕ → ℕ) :
    swapWalk a b ω a = ω b := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => ℕ)
    (Equiv.swap a b) ω b
  simpa only [swapWalk, Equiv.swap_apply_right] using h

private theorem swapWalk_apply_right (a b : ℕ) (ω : ℕ → ℕ) :
    swapWalk a b ω b = ω a := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => ℕ)
    (Equiv.swap a b) ω a
  simpa only [swapWalk, Equiv.swap_apply_left] using h

private theorem swapWalk_swap (a b : ℕ) (ω : ℕ → ℕ) :
    swapWalk a b (swapWalk a b ω) = ω := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [swapWalk_apply_left, swapWalk_apply_right]
  by_cases hi' : i = b
  · subst i
    simp [swapWalk_apply_left, swapWalk_apply_right]
  · rw [swapWalk_apply_same _ _ _ hi hi', swapWalk_apply_same _ _ _ hi hi']

private theorem measurable_swapWalk (a b : ℕ) : Measurable (swapWalk a b) := by
  exact (MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℕ) (Equiv.swap a b)).measurable

private theorem map_swapWalk (μ : PMF ℕ) (a b : ℕ) :
    (iidWalk μ).map (swapWalk a b) = iidWalk μ := by
  change (Measure.infinitePi (fun _ : ℕ => μ.toMeasure)).map
    (MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℕ) (Equiv.swap a b)) =
      Measure.infinitePi (fun _ : ℕ => μ.toMeasure)
  exact
    (Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ => ℕ)
      (μ := fun _ : ℕ => μ.toMeasure) (Equiv.swap a b))

private theorem walkACount_swapWalk (A : Set ℕ) {a b : ℕ} (ω : ℕ → ℕ)
    (ha : ω a ∈ A) (hb : ω b ∈ A) (k : ℕ) :
    walkACount A (swapWalk a b ω) k = walkACount A ω k := by
  classical
  unfold walkACount
  congr 1
  apply Finset.filter_congr
  intro i hi
  by_cases hia : i = a
  · subst i
    simp [swapWalk_apply_left, ha, hb]
  by_cases hib : i = b
  · subst i
    simp [swapWalk_apply_right, ha, hb]
  · simp [swapWalk_apply_same _ _ _ hia hib]

private theorem walkSum_swapWalk {l a b : ℕ} (ha : a < l) (hb : b < l) (ω : ℕ → ℕ) :
    walkSum (swapWalk a b ω) l = walkSum ω l := by
  let σ : Equiv.Perm (Fin l) := Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩
  let f : Fin l → ℤ := fun i => (ω (i : ℕ) : ℤ) - 1
  have hpoint (i : Fin l) :
      ((swapWalk a b ω (i : ℕ) : ℤ) - 1) = f (σ i) := by
    by_cases hia : (i : ℕ) = a
    · have hi : i = ⟨a, ha⟩ := Fin.ext hia
      subst i
      simp only [σ, Equiv.swap_apply_left, f]
      rw [swapWalk_apply_left]
    · by_cases hib : (i : ℕ) = b
      · have hi : i = ⟨b, hb⟩ := Fin.ext hib
        subst i
        simp only [σ, Equiv.swap_apply_right, f]
        rw [swapWalk_apply_right]
      · have hs : Equiv.swap a b (i : ℕ) = (i : ℕ) :=
          Equiv.swap_apply_of_ne_of_ne hia hib
        have hia' : i ≠ (⟨a, ha⟩ : Fin l) := fun h => hia (congrArg Fin.val h)
        have hib' : i ≠ (⟨b, hb⟩ : Fin l) := fun h => hib (congrArg Fin.val h)
        have hσ : σ i = i := by
          simpa only [σ] using Equiv.swap_apply_of_ne_of_ne hia' hib'
        simp only [hσ, f]
        rw [swapWalk_apply_same _ _ _ hia hib]
  calc
    walkSum (swapWalk a b ω) l =
        ∑ i : Fin l, ((swapWalk a b ω (i : ℕ) : ℤ) - 1) := by
      unfold walkSum
      exact (Fin.sum_univ_eq_sum_range (fun i => ((swapWalk a b ω i : ℤ) - 1)) l).symm
    _ = ∑ i : Fin l, f (σ i) := Finset.sum_congr rfl (fun i _ => hpoint i)
    _ = ∑ i : Fin l, f i := (Equiv.sum_comp σ f)
    _ = walkSum ω l := by
      unfold f walkSum
      exact Fin.sum_univ_eq_sum_range (fun i => ((ω i : ℤ) - 1)) l

private theorem exists_first_hit {A : Set ℕ} {ω : ℕ → ℕ} {m : ℕ}
    (hm : 0 < walkACount A ω m) :
    ∃ f, 1 ≤ f ∧ f ≤ m ∧ IsAMarkTime A 1 ω f := by
  classical
  have hcard : 0 < ((Finset.range m).filter (fun i => ω i ∈ A)).card := by
    simpa only [walkACount] using hm
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  let j := Nat.find (show ∃ i, ω i ∈ A from ⟨i, hi.2⟩)
  have hj : j ≤ i := Nat.find_le hi.2
  have hjm : j < m := lt_of_le_of_lt hj hi.1
  have hcount : walkACount A ω j = 0 := by
    rw [walkACount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq hmark
    exact Nat.find_min (show ∃ i, ω i ∈ A from ⟨i, hi.2⟩)
      (Finset.mem_range.1 hq) hmark
  have hhit : IsAMarkTime A 1 ω (j + 1) := by
    apply (last_mark_iff A 0 ω j).2
    exact ⟨hcount, Nat.find_spec (show ∃ i, ω i ∈ A from ⟨i, hi.2⟩)⟩
  exact ⟨j + 1, by omega, by omega, hhit⟩

private theorem fibre_nth_hit {A : Set ℕ} {n l : ℕ} {ω : ℕ → ℕ}
    (hω : ω ∈ bridgeAtAMark A n) (hl : aMarkTime A n ω = l) :
    IsAMarkTime A n ω l ∧ walkSum ω l = -1 := by
  obtain ⟨T, hT, hs⟩ := hω
  have hTl : T = l := by
    rw [← aMarkTime_eq hT, ← hl]
  subst T
  exact ⟨hT, hs⟩

/-- The stopped bridge at the prescribed last time, with its prescribed first marked time. -/
private def markFibre (A : Set ℕ) (n f l : ℕ) : Set (ℕ → ℕ) :=
  {ω | IsAMarkTime A n ω l ∧ walkSum ω l = -1 ∧
    aMarkTime A 1 ω = f ∧ aMarkTime A n ω = l}

private theorem fibre_subset_bridge {A : Set ℕ} {n f l : ℕ} {ω : ℕ → ℕ}
    (hω : ω ∈ markFibre A n f l) : ω ∈ bridgeAtAMark A n :=
  ⟨l, hω.1, hω.2.1⟩

private theorem first_hit_of_fibre {A : Set ℕ} {n f l : ℕ} (hn : 1 ≤ n)
    {ω : ℕ → ℕ} (hω : ω ∈ markFibre A n f l) :
    1 ≤ f ∧ f ≤ l ∧ IsAMarkTime A 1 ω f := by
  have hcount : 0 < walkACount A ω l := by
    rw [hω.1.1]
    omega
  obtain ⟨T, hT1, hTl, hT⟩ := exists_first_hit hcount
  have hf : f = T := by
    rw [← aMarkTime_eq hT, ← hω.2.2.1]
  subst f
  refine ⟨hT1, hTl, hT⟩

private theorem last_value_mem {A : Set ℕ} {n l : ℕ} {ω : ℕ → ℕ}
    (hl : IsAMarkTime A n ω l) (hl0 : 1 ≤ l) : ω (l - 1) ∈ A := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have hzero := hl.2 0 (by omega)
      simp [walkACount] at hzero
    · exact h
  have h := (last_mark_iff A (n - 1) ω m).1 (by
    simpa only [Nat.sub_add_cancel hn] using hl)
  exact h.2

private theorem swapWalk_mem_markFibre {A : Set ℕ} {n f l : ℕ} (hn : 1 ≤ n)
    (hf : f ≤ l) {ω : ℕ → ℕ} (hω : ω ∈ markFibre A n f l) :
    swapWalk (f - 1) (l - 1) ω ∈ markFibre A n f l := by
  have hh := first_hit_of_fibre hn hω
  have hf0 : 1 ≤ f := hh.1
  have hl0 : 1 ≤ l := hf0.trans hf
  have hfirst : IsAMarkTime A 1 ω f := hh.2.2
  have hfa : ω (f - 1) ∈ A := last_value_mem hfirst hf0
  have hla : ω (l - 1) ∈ A := last_value_mem hω.1 hl0
  have hcounts (k : ℕ) (hk : k ≤ l) :
      walkACount A (swapWalk (f - 1) (l - 1) ω) k = walkACount A ω k :=
    walkACount_swapWalk A ω hfa hla k
  have hlast : IsAMarkTime A n (swapWalk (f - 1) (l - 1) ω) l := by
    refine ⟨?_, fun q hq => ?_⟩
    · rw [hcounts l le_rfl, hω.1.1]
    · rw [hcounts q hq.le]
      exact hω.1.2 q hq
  have hfirst' : IsAMarkTime A 1 (swapWalk (f - 1) (l - 1) ω) f := by
    refine ⟨?_, fun q hq => ?_⟩
    · rw [hcounts f hf, hfirst.1]
    · rw [hcounts q (hq.le.trans hf)]
      exact hfirst.2 q hq
  have hsum : walkSum (swapWalk (f - 1) (l - 1) ω) l = -1 := by
    rw [walkSum_swapWalk (by omega) (by omega), hω.2.1]
  exact ⟨hlast, hsum, aMarkTime_eq hfirst', aMarkTime_eq hlast⟩

private theorem swapWalk_mem_markFibre_iff {A : Set ℕ} {n f l : ℕ} (hn : 1 ≤ n)
    (hf : f ≤ l) (ω : ℕ → ℕ) :
    ω ∈ markFibre A n f l ↔
      swapWalk (f - 1) (l - 1) ω ∈ markFibre A n f l := by
  refine ⟨swapWalk_mem_markFibre hn hf, fun hω => ?_⟩
  have h := swapWalk_mem_markFibre hn hf hω
  simpa only [swapWalk_swap] using h

/-- The original first-mark and exchanged last-mark events over one valid fibre. -/
private def fibreFirst (A : Set ℕ) (n f l : ℕ) (S : Set (ℕ × ℕ)) : Set (ℕ → ℕ) :=
  markFibre A n f l ∩ {ω | (l, ω (f - 1)) ∈ S}

/-- The original last-mark event over one valid fibre. -/
private def fibreLast (A : Set ℕ) (n f l : ℕ) (S : Set (ℕ × ℕ)) : Set (ℕ → ℕ) :=
  markFibre A n f l ∩ {ω | (l, ω (l - 1)) ∈ S}

private theorem measurableSet_isAMarkTime (A : Set ℕ) (n l : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | IsAMarkTime A n ω l} := by
  have he : {ω : ℕ → ℕ | IsAMarkTime A n ω l} =
      {ω | walkACount A ω l = n} ∩ ⋂ q ∈ Finset.range l,
        {ω | walkACount A ω q < n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, IsAMarkTime, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_range]
  rw [he]
  exact (measurable_walkACount A l (measurableSet_singleton n)).inter
    (Finset.measurableSet_biInter _ fun q _ =>
      measurable_walkACount A q (MeasurableSet.of_discrete (s := Set.Iio n)))

private theorem measurableSet_markFibre (A : Set ℕ) (n f l : ℕ) :
    MeasurableSet (markFibre A n f l) := by
  change MeasurableSet ({ω : ℕ → ℕ | IsAMarkTime A n ω l} ∩
    ({ω | walkSum ω l = -1} ∩
      ({ω | aMarkTime A 1 ω = f} ∩ {ω | aMarkTime A n ω = l})))
  exact (measurableSet_isAMarkTime A n l).inter
    ((measurable_walkSum l (measurableSet_singleton _)).inter
      ((measurable_aMarkTime A 1 (measurableSet_singleton f)).inter
        (measurable_aMarkTime A n (measurableSet_singleton l))))

private theorem measurableSet_fibreLast (A : Set ℕ) (n f l : ℕ) (S : Set (ℕ × ℕ)) :
    MeasurableSet (fibreLast A n f l S) := by
  apply (measurableSet_markFibre A n f l).inter
  exact ((measurable_const.prodMk (measurable_pi_apply (l - 1)))
    (Set.to_countable S).measurableSet)

private theorem fibre_measure_exchange (μ : PMF ℕ) (A : Set ℕ) {n f l : ℕ}
    (hn : 1 ≤ n) (hf : f ≤ l) (S : Set (ℕ × ℕ)) :
    iidWalk μ (fibreLast A n f l S) = iidWalk μ (fibreFirst A n f l S) := by
  have hm := map_swapWalk μ (f - 1) (l - 1)
  calc
    iidWalk μ (fibreLast A n f l S) =
        (iidWalk μ).map (swapWalk (f - 1) (l - 1)) (fibreLast A n f l S) :=
      congrArg (fun ν : Measure (ℕ → ℕ) => ν (fibreLast A n f l S)) hm.symm
    _ = iidWalk μ (swapWalk (f - 1) (l - 1) ⁻¹' fibreLast A n f l S) :=
      Measure.map_apply (measurable_swapWalk _ _) (measurableSet_fibreLast A n f l S)
    _ = iidWalk μ (fibreFirst A n f l S) := by
      apply congrArg (fun U : Set (ℕ → ℕ) => iidWalk μ U)
      ext ω
      have hfib := swapWalk_mem_markFibre_iff (A := A) (n := n) (f := f) (l := l) hn hf ω
      constructor
      · intro hω
        have hlast : swapWalk (f - 1) (l - 1) ω (l - 1) = ω (f - 1) :=
          swapWalk_apply_right _ _ ω
        exact ⟨hfib.2 hω.1, by simpa only [Set.mem_ofPred_eq, hlast] using hω.2⟩
      · intro hω
        have hlast : swapWalk (f - 1) (l - 1) ω (l - 1) = ω (f - 1) :=
          swapWalk_apply_right _ _ ω
        exact ⟨hfib.1 hω.1, by simpa only [Set.mem_ofPred_eq, hlast] using hω.2⟩

private theorem empty_fibre_of_invalid {A : Set ℕ} {n f l : ℕ} (hn : 1 ≤ n)
    (hvalid : ¬ (1 ≤ f ∧ f ≤ l)) (S : Set (ℕ × ℕ)) :
    fibreLast A n f l S = ∅ ∧ fibreFirst A n f l S = ∅ := by
  have he : markFibre A n f l = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hω
    exact hvalid ⟨(first_hit_of_fibre hn hω).1, (first_hit_of_fibre hn hω).2.1⟩
  simp [fibreLast, fibreFirst, he]

private theorem uncond_bridge_exchange (μ : PMF ℕ) (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n)
    (S : Set (ℕ × ℕ)) :
    iidWalk μ (bridgeAtAMark A n ∩
      {ω | (aMarkTime A n ω, ω (aMarkTime A n ω - 1)) ∈ S}) =
    iidWalk μ (bridgeAtAMark A n ∩
      {ω | (aMarkTime A n ω, ω (aMarkTime A 1 ω - 1)) ∈ S}) := by
  let FL : ℕ × ℕ → Set (ℕ → ℕ) := fun p => fibreLast A n p.1 p.2 S
  let FF : ℕ × ℕ → Set (ℕ → ℕ) := fun p => fibreFirst A n p.1 p.2 S
  have hvalid (p : ℕ × ℕ) : 1 ≤ p.1 ∧ p.1 ≤ p.2 ∨
      (FL p = ∅ ∧ FF p = ∅) := by
    by_cases h : 1 ≤ p.1 ∧ p.1 ≤ p.2
    · exact Or.inl h
    · exact Or.inr (empty_fibre_of_invalid hn h S)
  have h_rw (p : ℕ × ℕ) : iidWalk μ (FL p) = iidWalk μ (FF p) := by
    rcases hvalid p with h | ⟨hL, hF⟩
    · exact fibre_measure_exchange μ A hn h.2 S
    · rw [hL, hF]
  have hdisjL : Pairwise (Function.onFun Disjoint FL) := by
    rintro ⟨f, l⟩ ⟨f', l'⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω hω hω'
    apply hne
    have hf : f = f' := hω.1.2.2.1.symm.trans hω'.1.2.2.1
    have hl : l = l' := hω.1.2.2.2.symm.trans hω'.1.2.2.2
    exact Prod.ext hf hl
  have hdisjF : Pairwise (Function.onFun Disjoint FF) := by
    rintro ⟨f, l⟩ ⟨f', l'⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω hω hω'
    apply hne
    have hf : f = f' := hω.1.2.2.1.symm.trans hω'.1.2.2.1
    have hl : l = l' := hω.1.2.2.2.symm.trans hω'.1.2.2.2
    exact Prod.ext hf hl
  have hmeasL : ∀ p, MeasurableSet (FL p) := fun p =>
    measurableSet_fibreLast A n p.1 p.2 S
  have hmeasF : ∀ p, MeasurableSet (FF p) := fun p => by
    dsimp only [FF, fibreFirst]
    exact (measurableSet_markFibre A n p.1 p.2).inter
      ((measurable_const.prodMk (measurable_pi_apply (p.1 - 1)))
        (Set.to_countable S).measurableSet)
  have hunionL : (⋃ p, FL p) = bridgeAtAMark A n ∩
      {ω | (aMarkTime A n ω, ω (aMarkTime A n ω - 1)) ∈ S} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨⟨f, l⟩, hω⟩ := Set.mem_iUnion.mp hω
      change ω ∈ fibreLast A n f l S at hω
      exact ⟨fibre_subset_bridge hω.1, by
        simpa only [hω.1.2.2.2, Set.mem_ofPred_eq] using hω.2⟩
    · rintro ⟨hbridge, hS⟩
      obtain ⟨hl, hs⟩ := fibre_nth_hit hbridge rfl
      obtain ⟨f, -, -, hf⟩ := exists_first_hit (show 0 < walkACount A ω
        (aMarkTime A n ω) by
          rw [hl.1]
          omega)
      have hfeq : aMarkTime A 1 ω = f := aMarkTime_eq hf
      apply Set.mem_iUnion.mpr ⟨(f, aMarkTime A n ω), ?_⟩
      exact ⟨⟨hl, hs, hfeq, rfl⟩, by simpa only [hfeq, Set.mem_ofPred_eq] using hS⟩
  have hunionF : (⋃ p, FF p) = bridgeAtAMark A n ∩
      {ω | (aMarkTime A n ω, ω (aMarkTime A 1 ω - 1)) ∈ S} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨⟨f, l⟩, hω⟩ := Set.mem_iUnion.mp hω
      change ω ∈ fibreFirst A n f l S at hω
      exact ⟨fibre_subset_bridge hω.1, by
        simpa only [hω.1.2.2.2, hω.1.2.2.1, Set.mem_ofPred_eq] using hω.2⟩
    · rintro ⟨hbridge, hS⟩
      obtain ⟨hl, hs⟩ := fibre_nth_hit hbridge rfl
      obtain ⟨f, -, -, hf⟩ := exists_first_hit (show 0 < walkACount A ω
        (aMarkTime A n ω) by
          rw [hl.1]
          omega)
      have hfeq : aMarkTime A 1 ω = f := aMarkTime_eq hf
      apply Set.mem_iUnion.mpr ⟨(f, aMarkTime A n ω), ?_⟩
      exact ⟨⟨hl, hs, hfeq, rfl⟩, by simpa only [hfeq, Set.mem_ofPred_eq] using hS⟩
  calc iidWalk μ (bridgeAtAMark A n ∩
        {ω | (aMarkTime A n ω, ω (aMarkTime A n ω - 1)) ∈ S})
      = iidWalk μ (⋃ p, FL p) := by rw [hunionL]
    _ = ∑' p, iidWalk μ (FL p) := measure_iUnion hdisjL hmeasL
    _ = ∑' p, iidWalk μ (FF p) := tsum_congr h_rw
    _ = iidWalk μ (⋃ p, FF p) := (measure_iUnion hdisjF hmeasF).symm
    _ = iidWalk μ (bridgeAtAMark A n ∩
        {ω | (aMarkTime A n ω, ω (aMarkTime A 1 ω - 1)) ∈ S}) := by rw [hunionF]

/-- Exact exchange on the normalized stopped-bridge law. -/
private theorem bridge_mark_exchange {μ : PMF ℕ} {A : Set ℕ} {n : ℕ} (S : Set (ℕ × ℕ)) :
    (aBridgeLaw μ A n : Measure (ℕ → ℕ))
      {ω | (aMarkTime A n ω, ω (aMarkTime A n ω - 1)) ∈ S} =
    (aBridgeLaw μ A n : Measure (ℕ → ℕ))
      {ω | (aMarkTime A n ω, ω (aMarkTime A 1 ω - 1)) ∈ S} := by
  by_cases hn : 1 ≤ n
  · by_cases hadm : ZetaAAdmissible μ A n
    · rw [coe_aBridgeLaw hn hadm, cond_apply (measurableSet_bridgeAtAMark A n),
        cond_apply (measurableSet_bridgeAtAMark A n), uncond_bridge_exchange μ A hn S]
    · have hzero : iidWalk μ (bridgeAtAMark A n) = 0 := by
        by_contra hne
        exact hadm ((bridgeAtAMark_ne_zero_iff μ A hn).1 hne)
      have hne : ¬ iidWalk μ (bridgeAtAMark A n) ≠ 0 := not_not_intro hzero
      have he : aBridgeLaw μ A n =
        (⟨Measure.dirac (fun _ => 0), inferInstance⟩ : ProbabilityMeasure (ℕ → ℕ)) := by
        unfold aBridgeLaw
        exact dite_eq_right hne
      have he' := congrArg (fun P : ProbabilityMeasure (ℕ → ℕ) => P.toMeasure) he
      let E₁ := {ω : ℕ → ℕ |
        (aMarkTime A n ω, ω (aMarkTime A n ω - 1)) ∈ S}
      let E₂ := {ω : ℕ → ℕ |
        (aMarkTime A n ω, ω (aMarkTime A 1 ω - 1)) ∈ S}
      calc
        (aBridgeLaw μ A n).toMeasure E₁ =
            (Measure.dirac (fun _ => 0) : Measure (ℕ → ℕ)) E₁ :=
          congrArg (fun ν : Measure (ℕ → ℕ) => ν E₁) he'
        _ = (Measure.dirac (fun _ => 0) : Measure (ℕ → ℕ)) E₂ := by
          apply measure_congr
          filter_upwards [ae_eq_dirac' (f := id) measurable_id] with ω hω
          change ω = (fun _ : ℕ => 0) at hω
          subst ω
          rfl
        _ = (aBridgeLaw μ A n).toMeasure E₂ :=
          (congrArg (fun ν : Measure (ℕ → ℕ) => ν E₂) he').symm
  · have hn0 : n = 0 := by omega
    subst n
    have hzero : iidWalk μ (bridgeAtAMark A 0) = 0 := by
      have he : bridgeAtAMark A 0 = ∅ := by
        ext ω
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, hs⟩
        have hk0 : k = 0 := by
          by_contra hk0
          have := hk.2 0 (Nat.pos_of_ne_zero hk0)
          omega
        subst k
        simp [walkSum] at hs
      rw [he, measure_empty]
    have hne : ¬ iidWalk μ (bridgeAtAMark A 0) ≠ 0 := not_not_intro hzero
    have he : aBridgeLaw μ A 0 =
      (⟨Measure.dirac (fun _ => 0), inferInstance⟩ : ProbabilityMeasure (ℕ → ℕ)) := by
      unfold aBridgeLaw
      exact dite_eq_right hne
    have he' := congrArg (fun P : ProbabilityMeasure (ℕ → ℕ) => P.toMeasure) he
    let E₁ := {ω : ℕ → ℕ |
      (aMarkTime A 0 ω, ω (aMarkTime A 0 ω - 1)) ∈ S}
    let E₂ := {ω : ℕ → ℕ |
      (aMarkTime A 0 ω, ω (aMarkTime A 1 ω - 1)) ∈ S}
    calc
      (aBridgeLaw μ A 0).toMeasure E₁ =
          (Measure.dirac (fun _ => 0) : Measure (ℕ → ℕ)) E₁ :=
        congrArg (fun ν : Measure (ℕ → ℕ) => ν E₁) he'
      _ = (Measure.dirac (fun _ => 0) : Measure (ℕ → ℕ)) E₂ := by
        apply measure_congr
        filter_upwards [ae_eq_dirac' (f := id) measurable_id] with ω hω
        change ω = (fun _ : ℕ => 0) at hω
        subst ω
        rfl
      _ = (aBridgeLaw μ A 0).toMeasure E₂ :=
        (congrArg (fun ν : Measure (ℕ → ℕ) => ν E₂) he').symm

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkMainAuxExchange
