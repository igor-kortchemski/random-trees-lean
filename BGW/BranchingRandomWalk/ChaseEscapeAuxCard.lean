/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.RandomStartProgenyTail
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Private address and survival helpers for chase--escape

These proof-only lemmas identify binary presence, source-clock positions, and extended cardinals.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeAuxCard

open Filter MeasureTheory ProbabilityTheory Function
open BGW.LocallyFinite
open scoped BigOperators ENNReal NNReal Topology

/-- Append one child to a branching-walk position. -/
private theorem position_append_singleton (x : ℝ)
    (ω : ReproductionField) (u : Address) (j : ℕ) :
    position x ω (u ++ [j]) = position x ω u + (ω u).2 (j - 1) := by
  induction u generalizing x ω with
  | nil => simp [position]
  | cons i u ih =>
    simp only [List.cons_append, position_cons]
    rw [ih]
    rfl

/-- Partition an extended address cardinal by generation, including infinite cardinals. -/
private theorem encard_eq_tsum_length (S : Set Address) :
    ENat.toENNReal S.encard =
      ∑' n : ℕ, ENat.toENNReal {u ∈ S | u.length = n}.encard := by
  rw [← ENNReal.tsum_set_one S, ← ENNReal.tsum_fiberwise
    (fun _ : S => (1 : ℝ≥0∞)) (fun u : S => u.1.length)]
  apply tsum_congr
  intro n
  let e : ((fun u : S => u.1.length) ⁻¹' {n} : Set S) ≃
      {u : Address // u ∈ S ∧ u.length = n} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := by rintro ⟨⟨u, hu⟩, hn⟩; rfl
      right_inv := by rintro ⟨u, hu, hn⟩; rfl }
  rw [← ENNReal.tsum_set_one {u : Address | u ∈ S ∧ u.length = n}]
  rw [ENNReal.tsum_set_one, ENNReal.tsum_set_one]
  exact congrArg ENat.toENNReal (Set.encard_congr e)

private theorem encard_survivingSet (x : ℝ) (ω : ReproductionField) :
    ENat.toENNReal {v | ∃ n, v ∈ survivingGeneration x ω n}.encard =
      totalSurvivingProgeny x ω := by
  rw [encard_eq_tsum_length]
  unfold totalSurvivingProgeny
  apply tsum_congr
  intro n
  have hset : {u | (u ∈ {v | ∃ n, v ∈ survivingGeneration x ω n}) ∧
      u.length = n} = (↑(survivingGeneration x ω n) : Set Address) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe,
      mem_survivingGeneration, mem_generation]
    constructor
    · rintro ⟨⟨m, ⟨hp, hm⟩, hs⟩, hn⟩
      have hmn : m = n := hm.symm.trans hn
      subst m
      exact ⟨⟨hp, hn⟩, hs⟩
    · rintro ⟨⟨hp, hn⟩, hs⟩
      exact ⟨⟨n, ⟨hp, hn⟩, hs⟩, hn⟩
  rw [hset]
  simp

private theorem survivingSet_empty_of_neg {x : ℝ} (hx : x < 0) (ω : ReproductionField) :
    {v | ∃ n, v ∈ survivingGeneration x ω n} = ∅ := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨n, hv⟩
  have hs := ((mem_survivingGeneration x ω n v).mp hv).2
  have h0 := hs ⟨0, by simp⟩
  exact (not_le_of_gt hx) (by simpa using h0)

private theorem mem_of_prefix_of_dropLast {A : Finset Address}
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) {a b : Address} (ha : a ∈ A)
    (hb : b <+: a) : b ∈ A := by
  obtain ⟨t, rfl⟩ := hb
  induction t using List.reverseRecOn with
  | nil => simpa using ha
  | append_singleton t j ih =>
    apply ih
    have hd := hclosed (b ++ t ++ [j]) (by simpa only [List.append_assoc] using ha)
    simpa using hd

private theorem encard_union_append_images (A B : Finset Address)
    (S : ↥B → Set Address)
    (hA : ∀ a ∈ A, ∀ (b : ↥B) (v : Address), b.1 ++ v ≠ a)
    (hB : ∀ (b b' : ↥B) (v v' : Address), b.1 ++ v = b'.1 ++ v' → b = b') :
    ENat.toENNReal ((A : Set Address) ∪ ⋃ b : ↥B, (fun v => b.1 ++ v) '' S b).encard =
      (A.card : ℝ≥0∞) + ∑ b : ↥B, ENat.toENNReal (S b).encard := by
  have hbi : Pairwise (Disjoint on fun b : ↥B => (fun v => b.1 ++ v) '' S b) := by
    intro b b' hne
    apply Set.disjoint_left.2
    rintro w ⟨v, hv, rfl⟩ ⟨v', hv', heq⟩
    exact hne (hB b b' v v' heq.symm)
  have hAB : Disjoint (A : Set Address) (⋃ b : ↥B, (fun v => b.1 ++ v) '' S b) := by
    apply Set.disjoint_left.2
    intro a ha
    simp only [Set.mem_iUnion] at *
    rintro ⟨b, v, hv, heq⟩
    exact hA a ha b v heq
  let F : ENat →+ ℝ≥0∞ :=
    { toFun := ENat.toENNReal
      map_zero' := by simp
      map_add' := ENat.toENNReal_add }
  rw [Set.encard_union_eq hAB, Set.encard_iUnion_of_finite hbi,
    finsum_eq_sum_of_fintype, ENat.toENNReal_add, Set.encard_coe_eq_coe_finsetCard]
  congr 1
  change F (∑ i, ((fun v => i.1 ++ v) '' S i).encard) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [(List.append_right_injective b.1).encard_image]
  rfl

private theorem ae_snd_ne_exp_fst {δ : Type*} [MeasurableSpace δ] (μ : Measure δ)
    (f : δ → ℝ) (hf : Measurable f) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ p ∂μ.prod (expMeasure r), p.2 ≠ f p.1 := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  apply (Measure.ae_prod_iff_ae_ae (by measurability : MeasurableSet
    {p : δ × ℝ | p.2 ≠ f p.1})).2
  filter_upwards [] with x
  rw [ae_iff]
  simp
  change (volume.withDensity (exponentialPDF r)) {f x} = 0
  exact measure_singleton _

end BGW.BranchingRandomWalk.ChaseEscapeAuxCard

namespace BGW.BranchingRandomWalk

open Filter MeasureTheory ProbabilityTheory
open BGW.LocallyFinite
open scoped BigOperators ENNReal

private def binaryTree : Tree := prune (fun _ => 2)

private theorem present_binaryTree (u : Address) :
    Present binaryTree u ↔ ∀ j ∈ u, j = 1 ∨ j = 2 := by
  induction u with
  | nil => simp [Present]
  | cons j u ih =>
    by_cases hj : 1 ≤ j ∧ j ≤ 2
    · have hj' : j = 1 ∨ j = 2 := by omega
      simp [binaryTree, Present, child_prune, hj, hj']
      simpa [binaryTree] using ih
    · have hj' : ¬(j = 1 ∨ j = 2) := by omega
      simp [binaryTree, Present, child_prune, hj, hj']
      intro h₁ h₂
      exact (hj ⟨h₁, h₂⟩).elim


private theorem mem_binaryGeneration (u : Address) (n : ℕ) :
    u ∈ generation binaryTree n ↔
      (∀ j ∈ u, j = 1 ∨ j = 2) ∧ u.length = n := by
  rw [mem_generation, present_binaryTree]

private theorem mem_survivingSet_clock_general (x : ℝ) (E I : Address → ℝ) (v : Address) :
    (∃ n, v ∈ survivingGeneration x (fun w : Address =>
      (2, fun j => E w - I (w ++ [j + 1]))) n) ↔
      (∀ j ∈ v, j = 1 ∨ j = 2) ∧
        SurvivesAt x (fun w : Address => (2, fun j => E w - I (w ++ [j + 1]))) v := by
  constructor
  · rintro ⟨n, hn⟩
    have h := (mem_survivingGeneration _ _ _ _).mp hn
    have hg := (mem_binaryGeneration v n).mp h.1
    exact ⟨hg.1, h.2⟩
  · rintro ⟨hv, hs⟩
    refine ⟨v.length, (mem_survivingGeneration _ _ _ _).mpr ⟨(mem_binaryGeneration _ _).mpr
      ⟨hv, rfl⟩, hs⟩⟩

private theorem position_clock_general (x : ℝ) (E I : Address → ℝ) (u : Address)
    (hu : ∀ j ∈ u, 0 < j) :
    position x (fun v : Address =>
      (2, fun j => E v - I (v ++ [j + 1]))) u =
      x + (∑ k ∈ Finset.range u.length, E (u.take k)) -
        ∑ k ∈ Finset.range u.length, I (u.take (k + 1)) := by
  induction u using List.reverseRecOn with
  | nil => simp [position]
  | append_singleton v j ih =>
    have hj : 0 < j := hu j (by simp)
    have hvpos : ∀ i ∈ v, 0 < i := fun i hi => hu i (by simp [hi])
    rw [ChaseEscapeAuxCard.position_append_singleton, ih hvpos]
    simp only [List.length_append, List.length_singleton, Finset.sum_range_succ]
    have hv : (v ++ [j]).take v.length = v := by simp
    have hvj : (v ++ [j]).take (v.length + 1) = v ++ [j] := by simp
    have hpre (k : ℕ) (hk : k ≤ v.length) : (v ++ [j]).take k = v.take k := by
      apply List.take_append_of_le_length hk
    simp only [Nat.sub_add_cancel hj]
    have hEsum : (∑ k ∈ Finset.range v.length, E ((v ++ [j]).take k)) =
        ∑ k ∈ Finset.range v.length, E (v.take k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hpre k (Nat.le_of_lt (Finset.mem_range.mp hk))]
    have hIsum : (∑ k ∈ Finset.range v.length, I ((v ++ [j]).take (k + 1))) =
        ∑ k ∈ Finset.range v.length, I (v.take (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hpre (k + 1) (Finset.mem_range.mp hk)]
    rw [hEsum, hIsum, hv, hvj]
    ring

private theorem sum_take_take (F : Address → ℝ) (u : Address) (m : ℕ) :
    (∑ k ∈ Finset.range m, F ((u.take m).take k)) =
      ∑ k ∈ Finset.range m, F (u.take k) := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt (Finset.mem_range.mp hk))]

private theorem sum_take_take_succ (F : Address → ℝ) (u : Address) (m : ℕ) :
    (∑ k ∈ Finset.range m, F ((u.take m).take (k + 1))) =
      ∑ k ∈ Finset.range m, F (u.take (k + 1)) := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [List.take_take, Nat.min_eq_left (Finset.mem_range.mp hk)]

private theorem survivesAt_clock_general (x : ℝ) (E I : Address → ℝ) (u : Address)
    (hu : ∀ j ∈ u, 0 < j) :
    SurvivesAt x (fun v : Address =>
      (2, fun j => E v - I (v ++ [j + 1]))) u ↔
        ∀ m : ℕ, m ≤ u.length →
          (∑ k ∈ Finset.range m, I (u.take (k + 1))) ≤
            x + ∑ k ∈ Finset.range m, E (u.take k) := by
  unfold SurvivesAt
  constructor
  · intro h m hm
    have hp := h ⟨m, by omega⟩
    rw [position_clock_general _ _ _ _ (fun j hj =>
      hu j (List.take_subset m u hj))] at hp
    simp only [List.length_take, Nat.min_eq_left hm] at hp
    rw [sum_take_take, sum_take_take_succ] at hp
    linarith
  · intro h k
    have hk : k.val ≤ u.length := Nat.le_of_lt_succ k.isLt
    have hp := h k.val hk
    rw [position_clock_general _ _ _ _ (fun j hj =>
      hu j (List.take_subset k.val u hj))]
    simp only [List.length_take, Nat.min_eq_left hk]
    rw [sum_take_take, sum_take_take_succ]
    linarith


private theorem measurableSet_survivingSet_clock_general {Ω : Type*} [MeasurableSpace Ω]
    (x : Ω → ℝ) (E I : Ω → Address → ℝ) (hx : Measurable x)
    (hE : ∀ u, Measurable fun ω => E ω u)
    (hI : ∀ u, Measurable fun ω => I ω u) (v : Address) :
    MeasurableSet {ω | ∃ n, v ∈ survivingGeneration (x ω)
      (fun w : Address => (2, fun j => E ω w - I ω (w ++ [j + 1]))) n} := by
  by_cases hv : ∀ j ∈ v, j = 1 ∨ j = 2
  · rw [show {ω | ∃ n, v ∈ survivingGeneration (x ω)
        (fun w : Address => (2, fun j => E ω w - I ω (w ++ [j + 1]))) n} =
        {ω | SurvivesAt (x ω)
          (fun w : Address => (2, fun j => E ω w - I ω (w ++ [j + 1]))) v} by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_survivingSet_clock_general]
      exact and_iff_right hv]
    have hpos : ∀ j ∈ v, 0 < j := fun j hj => by have := hv j hj; omega
    rw [show {ω | SurvivesAt (x ω)
        (fun w : Address => (2, fun j => E ω w - I ω (w ++ [j + 1]))) v} =
        ⋂ m : ℕ, {ω | m ≤ v.length →
          (∑ k ∈ Finset.range m, I ω (v.take (k + 1))) ≤
            x ω + ∑ k ∈ Finset.range m, E ω (v.take k)} by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact survivesAt_clock_general (x ω) (E ω) (I ω) v hpos]
    exact MeasurableSet.iInter fun m => by
      by_cases hm : m ≤ v.length
      · simp only [hm, forall_true_left]
        exact measurableSet_le (Finset.measurable_sum _ fun k _ => hI _)
          (hx.add (Finset.measurable_sum _ fun k _ => hE _))
      · simp [hm]
  · rw [show {ω | ∃ n, v ∈ survivingGeneration (x ω)
        (fun w : Address => (2, fun j => E ω w - I ω (w ++ [j + 1]))) n} = ∅ by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_survivingSet_clock_general,
        Set.mem_empty_iff_false, iff_false]
      exact fun h => hv h.1]
    exact MeasurableSet.empty


private theorem measurableSet_survivingSet_clock_general_congr {Ω : Type*}
    [MeasurableSpace Ω] (x : Ω → ℝ) (E I : Ω → Address → ℝ)
    (ω : Ω → ReproductionField)
    (hω : ∀ c, ω c = fun w : Address =>
      (2, fun j => E c w - I c (w ++ [j + 1])))
    (hx : Measurable x) (hE : ∀ u, Measurable fun c => E c u)
    (hI : ∀ u, Measurable fun c => I c u) (v : Address) :
    MeasurableSet {c | ∃ n, v ∈ survivingGeneration (x c) (ω c) n} := by
  rw [show {c | ∃ n, v ∈ survivingGeneration (x c) (ω c) n} =
      {c | ∃ n, v ∈ survivingGeneration (x c) (fun w : Address =>
        (2, fun j => E c w - I c (w ++ [j + 1]))) n} by
    ext c
    simp only [Set.mem_ofPred_eq]
    rw [hω c]]
  exact measurableSet_survivingSet_clock_general x E I hx hE hI v

private theorem position_shift_singleton (c : Address → ℝ × ℝ) (j : ℕ) (hj : 0 < j)
    (v : Address) (hv : ∀ k ∈ v, 0 < k) :
    position ((c []).1 - (c [j]).2) (fun w : Address =>
      (2, fun k => (c ([j] ++ w)).1 - (c ([j] ++ (w ++ [k + 1]))).2)) v =
        position 0 (fun w : Address => (2, fun k => (c w).1 - (c (w ++ [k + 1])).2))
          ([j] ++ v) := by
  induction v using List.reverseRecOn with
  | nil => simp [position, Nat.sub_add_cancel hj]
  | append_singleton w k ih =>
    have hk : 0 < k := hv k (by simp)
    have hw : ∀ i ∈ w, 0 < i := fun i hi => hv i (by simp [hi])
    simp only [← List.append_assoc] at ih ⊢
    rw [ChaseEscapeAuxCard.position_append_singleton,
      ChaseEscapeAuxCard.position_append_singleton, ih hw]

private theorem survivesAt_singleton_append (c : Address → ℝ × ℝ) (j : ℕ) (hj : 0 < j)
    (v : Address) (hv : ∀ k ∈ v, k = 1 ∨ k = 2) :
    SurvivesAt 0 (fun w : Address => (2, fun k => (c w).1 - (c (w ++ [k + 1])).2))
        ([j] ++ v) ↔
      SurvivesAt ((c []).1 - (c [j]).2) (fun w : Address =>
        (2, fun k => (c ([j] ++ w)).1 - (c ([j] ++ (w ++ [k + 1]))).2)) v := by
  have hvpos : ∀ k ∈ v, 0 < k := fun k hk => by have := hv k hk; omega
  have htake (l : ℕ) : ([j] ++ v).take (1 + l) = [j] ++ v.take l := by
    rw [show 1 + l = [j].length + l by simp, List.take_length_add_append]
  constructor
  · intro h k
    have hk : 1 + k.val < ([j] ++ v).length + 1 := by simp; omega
    have hp := h ⟨1 + k.val, hk⟩
    have hvpre : ∀ i ∈ v.take k.val, 0 < i := fun i hi =>
      hvpos i (List.take_subset k.val v hi)
    rwa [htake k.val, ← position_shift_singleton c j hj (v.take k.val) hvpre] at hp
  · intro h k
    by_cases hk0 : k.val = 0
    · have hk : k = 0 := Fin.ext hk0
      subst k
      simp
    · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hle : l ≤ v.length := by
        have hkl := k.isLt
        simp only [List.length_append, List.length_singleton] at hkl
        omega
      have hp := h ⟨l, by simp; omega⟩
      have hvpre : ∀ i ∈ v.take l, 0 < i := fun i hi =>
        hvpos i (List.take_subset l v hi)
      rw [hl, Nat.succ_eq_add_one, Nat.add_comm l 1, htake l,
        ← position_shift_singleton c j hj (v.take l) hvpre]
      exact hp


end BGW.BranchingRandomWalk
