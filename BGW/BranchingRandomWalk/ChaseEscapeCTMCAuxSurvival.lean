/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.ChaseEscapeCTMCAux
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxLaw

/-!
# Private survival decomposition for chase--escape

Source-clock survival below a first boundary vertex is survival of the shifted reproduction
field. The module also establishes the associated list and gauge identities.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxSurvival

open BGW.LocallyFinite
open scoped BigOperators Classical NNReal

private def boundary (A : Finset Address) : Finset Address :=
  (A.biUnion fun u => {u ++ [1], u ++ [2]}) \ A

private def recoveryBefore (u : Address) (c : Address → ℝ) : ℝ :=
  ∑ k : Fin u.length, c (u.take k.val)

private theorem infection_boundary {A : Finset Address} {a : Address} {j : ℕ}
    (ha : a ∈ A) (hb : a ++ [j] ∉ A) (c : Address → ℝ × ℝ) :
    chaseEscapeInfectionTime A c (a ++ [j]) = (c (a ++ [j])).2 := by
  have hinit (u : Address) (hu : u ∈ A) : chaseEscapeInfectionTime A c u = 0 := by
    induction u using List.reverseRecOn with
    | nil => simp [chaseEscapeInfectionTime]
    | append_singleton v k ih =>
      simp only [chaseEscapeInfectionTime, List.reverseRecOn_concat, hu, ite_true]
  let F : Address → ℕ → ℝ → ℝ := fun v j ih =>
    if v ++ [j] ∈ A then 0 else ih + (c (v ++ [j])).2
  have hrec : List.reverseRecOn (a ++ [j]) (0 : ℝ) F =
      F a j (List.reverseRecOn a (0 : ℝ) F) := List.reverseRecOn_concat j a (0 : ℝ) F
  have h0 := hinit a ha
  unfold chaseEscapeInfectionTime at h0
  change List.reverseRecOn a (0 : ℝ) F = (0 : ℝ) at h0
  change List.reverseRecOn (a ++ [j]) (0 : ℝ) F = (c (a ++ [j])).2
  calc
    _ = F a j (List.reverseRecOn a (0 : ℝ) F) := hrec
    _ = _ := by simp [F, hb, h0]

private theorem recoveryBefore_append_singleton (u : Address) (j : ℕ) (c : Address → ℝ) :
    recoveryBefore (u ++ [j]) c = recoveryBefore u c + c u := by
  unfold recoveryBefore
  rw [List.length_append, List.length_singleton, Fin.sum_univ_castSucc]
  simp [List.take_append_of_le_length, Nat.le_of_lt]

private theorem position_add_infection_boundary {A : Finset Address} {a : Address} {j : ℕ}
    (ha : a ∈ A) (hb : a ++ [j] ∉ A)
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (c : Address → ℝ × ℝ) (v : Address)
    (hv : ∀ k ∈ v, 0 < k) :
    position (recoveryBefore (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
        (fun w => chaseEscapeReproductionField c ((a ++ [j]) ++ w)) v +
      chaseEscapeInfectionTime A c ((a ++ [j]) ++ v) =
        recoveryBefore ((a ++ [j]) ++ v) (fun u => (c u).1) := by
  induction v using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil, position_nil, infection_boundary ha hb]
    ring
  | append_singleton w k ih =>
    have hk : 0 < k := hv k (by simp)
    have hw : ∀ i ∈ w, 0 < i := fun i hi => hv i (by simp [hi])
    have hnot : (a ++ [j]) ++ (w ++ [k]) ∉ A := by
      intro hmem
      exact hb (ChaseEscapeCTMCAuxLaw.mem_of_prefix_of_dropLast hclosed hmem
        ⟨w ++ [k], rfl⟩)
    have haddr : (a ++ [j]) ++ (w ++ [k]) = ((a ++ [j]) ++ w) ++ [k] := by
      simp only [List.append_assoc]
    have hnot' : ((a ++ [j]) ++ w) ++ [k] ∉ A := by rwa [← haddr]
    have hI : chaseEscapeInfectionTime A c ((a ++ [j]) ++ (w ++ [k])) =
        chaseEscapeInfectionTime A c ((a ++ [j]) ++ w) +
          (c ((a ++ [j]) ++ (w ++ [k]))).2 := by
      simp only [chaseEscapeInfectionTime, haddr]
      rw [List.reverseRecOn_concat]
      simp only [hnot', ite_false]
    rw [ChaseEscapeCTMCAux.position_append_singleton, hI, haddr]
    rw [recoveryBefore_append_singleton ((a ++ [j]) ++ w) k (fun u => (c u).1)]
    simp only [chaseEscapeReproductionField, Nat.sub_add_cancel hk] at ih ⊢
    linarith [ih hw]

private theorem gate_boundary_append {A : Finset Address} {a : Address} {j : ℕ}
    (ha : a ∈ A) (hb : a ++ [j] ∉ A)
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (c : Address → ℝ × ℝ) (v : Address)
    (hv : ∀ k ∈ v, 0 < k) :
    chaseEscapeSurvivalGate A 0 c ((a ++ [j]) ++ v) ↔
      0 ≤ position (recoveryBefore (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
        (fun w => chaseEscapeReproductionField c ((a ++ [j]) ++ w)) v := by
  have hnot : (a ++ [j]) ++ v ∉ A := by
    intro hmem
    exact hb (ChaseEscapeCTMCAuxLaw.mem_of_prefix_of_dropLast hclosed hmem ⟨v, rfl⟩)
  simp only [chaseEscapeSurvivalGate, hnot, false_or, zero_add]
  change chaseEscapeInfectionTime A c ((a ++ [j]) ++ v) ≤
    recoveryBefore ((a ++ [j]) ++ v) (fun u => (c u).1) ↔ _
  have h := position_add_infection_boundary ha hb hclosed c v hv
  constructor <;> intro hg <;> linarith

private theorem take_boundary_prefix_mem {A : Finset Address} {a b : Address} {j : ℕ}
    (ha : a ∈ A) (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (k : ℕ)
    (hk : k < (a ++ [j]).length) : ((a ++ [j]) ++ b).take k ∈ A := by
  have hka : k ≤ a.length := by simp at hk; omega
  rw [List.take_append_of_le_length (by
      simp only [List.length_append, List.length_singleton]
      omega), List.take_append_of_le_length hka]
  exact ChaseEscapeCTMCAuxLaw.mem_of_prefix_of_dropLast hclosed ha (List.take_prefix k a)

private theorem survives_boundary_append {A : Finset Address} {a : Address} {j : ℕ}
    (ha : a ∈ A) (hb : a ++ [j] ∉ A)
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (c : Address → ℝ × ℝ) (v : Address)
    (hpresent : Present chaseEscapeBinaryTree ((a ++ [j]) ++ v)) :
    chaseEscapeSurvives chaseEscapeBinaryTree A 0 c ((a ++ [j]) ++ v) ↔
      SurvivesAt (recoveryBefore (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
        (fun w => chaseEscapeReproductionField c ((a ++ [j]) ++ w)) v := by
  have hpos : ∀ k ∈ (a ++ [j]) ++ v, 0 < k := by
    intro k hk
    have hk' := (present_chaseEscapeBinaryTree _).mp hpresent k hk
    omega
  have hsuffix (l : ℕ) :
      chaseEscapeSurvivalGate A 0 c ((a ++ [j]) ++ v.take l) ↔
        0 ≤ position (recoveryBefore (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
          (fun w => chaseEscapeReproductionField c ((a ++ [j]) ++ w)) (v.take l) := by
    apply gate_boundary_append ha hb hclosed
    intro k hk
    exact hpos k (List.mem_append_right _ (List.take_subset l v hk))
  have hforward (hg : ∀ k ∈ Finset.range (((a ++ [j]) ++ v).length + 1),
      chaseEscapeSurvivalGate A 0 c (((a ++ [j]) ++ v).take k)) :
      SurvivesAt (recoveryBefore (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
        (fun w => chaseEscapeReproductionField c ((a ++ [j]) ++ w)) v := by
    intro l
    apply (hsuffix l.val).mp
    have hk : (a ++ [j]).length + l.val < ((a ++ [j]) ++ v).length + 1 := by
      simp only [List.length_append]
      omega
    have hgate := hg ((a ++ [j]).length + l.val) (Finset.mem_range.mpr hk)
    rwa [List.take_length_add_append] at hgate
  have hbackward
      (hs : SurvivesAt (recoveryBefore (a ++ [j]) (fun u => (c u).1) - (c (a ++ [j])).2)
        (fun w => chaseEscapeReproductionField c ((a ++ [j]) ++ w)) v) :
      ∀ k ∈ Finset.range (((a ++ [j]) ++ v).length + 1),
        chaseEscapeSurvivalGate A 0 c (((a ++ [j]) ++ v).take k) := by
    intro k hk
    by_cases hkb : k < (a ++ [j]).length
    · exact Or.inl (take_boundary_prefix_mem ha hclosed k hkb)
    · have hkl : k ≤ ((a ++ [j]) ++ v).length :=
        Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have heq : k = (a ++ [j]).length + (k - (a ++ [j]).length) := by omega
      rw [heq, List.take_length_add_append]
      apply (hsuffix (k - (a ++ [j]).length)).mpr
      exact hs ⟨k - (a ++ [j]).length, by
        simp only [List.length_append, List.length_singleton] at hkl hkb ⊢
        omega⟩
  rw [chaseEscapeSurvives]
  constructor
  · exact fun h => hforward h.2
  · intro h
    exact ⟨hpresent, hbackward h⟩


private theorem surviving_eq_boundary_branches {A : Finset Address}
    (hroot : [] ∈ A) (hbin : ∀ u ∈ A, IsBinaryAddress u)
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (c : Address → ℝ × ℝ) :
    {u | chaseEscapeSurvives chaseEscapeBinaryTree A 0 c u} =
      (A : Set Address) ∪ ⋃ b ∈ boundary A,
        {w | ∃ v, w = b ++ v ∧ ∃ n, v ∈ survivingGeneration
          (recoveryBefore b (fun u => (c u).1) - (c b).2)
          (fun v => chaseEscapeReproductionField c (b ++ v)) n} := by
  ext u
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_iUnion,
    Set.mem_ofPred_eq]
  constructor
  · intro hu
    by_cases huA : u ∈ A
    · exact Or.inl huA
    · right
      let P := fun k => u.take k ∉ A
      have hP : ∃ k, P k := ⟨u.length, by simpa [P] using huA⟩
      let k := Nat.find hP
      have hk : u.take k ∉ A := Nat.find_spec hP
      have hk0 : k ≠ 0 := by
        intro hk0
        simp [hk0, hroot] at hk
      have hkl : k ≤ u.length := Nat.find_le (by simpa [P] using huA)
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have ha : u.take i ∈ A := by
        have hmin := Nat.find_min hP (show i < k by omega)
        simpa [P] using hmin
      have hb : u.take k = u.take i ++ [u[i]] := by
        rw [hi]
        exact List.take_succ_eq_append_getElem (by omega)
      have hji : u[i] = 1 ∨ u[i] = 2 :=
        (present_chaseEscapeBinaryTree u).mp hu.1 u[i] (List.getElem_mem (by omega))
      have hbmem : u.take i ++ [u[i]] ∈ boundary A := by
        apply Finset.mem_sdiff.mpr
        refine ⟨?_, by rwa [← hb]⟩
        rw [Finset.mem_biUnion]
        refine ⟨u.take i, ha, ?_⟩
        rcases hji with hji | hji <;> simp [hji]
      have hueq : (u.take i ++ [u[i]]) ++ u.drop k = u := by
        rw [← hb]
        exact List.take_append_drop k u
      have hpresent : Present chaseEscapeBinaryTree
          ((u.take i ++ [u[i]]) ++ u.drop k) := by simpa only [hueq] using hu.1
      have hs := (survives_boundary_append ha (by rwa [← hb]) hclosed c
        (u.drop k) hpresent).mp (by simpa only [hueq] using hu)
      refine ⟨u.take i ++ [u[i]], hbmem, u.drop k, hueq.symm, (u.drop k).length, ?_⟩
      apply (mem_survivingGeneration _ _ _ _).mpr
      refine ⟨?_, hs⟩
      apply (mem_generation _ _ _).mpr
      refine ⟨?_, rfl⟩
      change Present chaseEscapeBinaryTree (u.drop k)
      apply (present_chaseEscapeBinaryTree _).mpr
      intro j hj
      exact (present_chaseEscapeBinaryTree u).mp hu.1 j (List.drop_subset k u hj)
  · rintro (hu | ⟨b, hb, v, rfl, n, hv⟩)
    · refine ⟨(present_chaseEscapeBinaryTree u).mpr (hbin u hu), ?_⟩
      intro k hk
      exact Or.inl (ChaseEscapeCTMCAuxLaw.mem_of_prefix_of_dropLast hclosed hu
        (List.take_prefix k u))
    · rcases Finset.mem_sdiff.mp hb with ⟨hbgen, hbA⟩
      rcases Finset.mem_biUnion.mp hbgen with ⟨a, ha, hbj⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbj
      rcases hbj with rfl | rfl <;>
        have hv' := (mem_survivingGeneration _ _ _ _).mp hv
      · have hpre : Present chaseEscapeBinaryTree ((a ++ [1]) ++ v) := by
          apply (present_chaseEscapeBinaryTree _).mpr
          intro j hj
          rw [List.mem_append] at hj
          rcases hj with hj | hj
          · rw [List.mem_append] at hj
            rcases hj with hj | hj
            · exact hbin a ha j hj
            · simp at hj
              omega
          · have hp := ((mem_generation _ _ _).mp hv'.1).1
            change Present chaseEscapeBinaryTree v at hp
            exact (present_chaseEscapeBinaryTree v).mp hp j hj
        exact (survives_boundary_append ha hbA hclosed c v hpre).mpr hv'.2
      · have hpre : Present chaseEscapeBinaryTree ((a ++ [2]) ++ v) := by
          apply (present_chaseEscapeBinaryTree _).mpr
          intro j hj
          rw [List.mem_append] at hj
          rcases hj with hj | hj
          · rw [List.mem_append] at hj
            rcases hj with hj | hj
            · exact hbin a ha j hj
            · simp at hj
              omega
          · have hp := ((mem_generation _ _ _).mp hv'.1).1
            change Present chaseEscapeBinaryTree v at hp
            exact (present_chaseEscapeBinaryTree v).mp hp j hj
        exact (survives_boundary_append ha hbA hclosed c v hpre).mpr hv'.2


private theorem boundary_dropLast {A : Finset Address} (b : ↥(boundary A)) :
    b.1.dropLast ∈ A := by
  have hb := (Finset.mem_sdiff.mp b.2).1
  simp only [boundary, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hb
  obtain ⟨a, ha, hb⟩ := hb
  rcases hb with hb | hb <;> rw [hb] <;> simpa using ha

private theorem boundary_append_ne {A : Finset Address}
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) {a : Address} (ha : a ∈ A)
    (b : ↥(boundary A)) (v : Address) : b.1 ++ v ≠ a := by
  intro heq
  have hbA : b.1 ∈ A := ChaseEscapeCTMCAuxLaw.mem_of_prefix_of_dropLast
    hclosed ha ⟨v, heq⟩
  exact (Finset.mem_sdiff.mp b.2).2 hbA

private theorem boundary_append_inj {A : Finset Address}
    (hclosed : ∀ u ∈ A, u.dropLast ∈ A) (b b' : ↥(boundary A)) (v v' : Address)
    (heq : b.1 ++ v = b'.1 ++ v') : b = b' := by
  have key (b b' : ↥(boundary A)) (hp : b.1 <+: b'.1) : b = b' := by
    by_contra hne
    obtain ⟨w, hw⟩ := hp
    have hwne : w ≠ [] := by
      intro hw0
      apply hne
      apply Subtype.ext
      simpa [hw0] using hw
    have hpdrop : b.1 <+: b'.1.dropLast := by
      refine ⟨w.dropLast, ?_⟩
      rw [← hw]
      simp [hwne]
    have hbA := ChaseEscapeCTMCAuxLaw.mem_of_prefix_of_dropLast
      hclosed (boundary_dropLast b') hpdrop
    exact (Finset.mem_sdiff.mp b.2).2 hbA
  rcases le_total b.1.length b'.1.length with hlen | hlen
  · apply key b b'
    rw [List.prefix_iff_eq_take]
    have ht := congrArg (List.take b.1.length) heq
    simpa [List.take_append, hlen] using ht
  · symm
    apply key b' b
    rw [List.prefix_iff_eq_take]
    have ht := congrArg (List.take b'.1.length) heq.symm
    simpa [List.take_append, hlen] using ht


private theorem measurable_everInfected {σ : Type*} [MeasurableSpace σ]
    [MeasurableSingletonClass σ] (i r : σ) :
    Measurable (fun X : ℝ≥0 → Address → σ =>
      {u | ∃ n : ℕ, X n u = i ∨ X n u = r}) := by
  apply Measurable.of_eval
  intro u
  apply measurableSet_setOfPred.mp
  change MeasurableSet {X : ℝ≥0 → Address → σ | ∃ n : ℕ, X n u = i ∨ X n u = r}
  rw [show {X : ℝ≥0 → Address → σ | ∃ n : ℕ, X n u = i ∨ X n u = r} =
    ⋃ n : ℕ, {X : ℝ≥0 → Address → σ | X n u = i ∨ X n u = r} by ext X; simp]
  exact MeasurableSet.iUnion fun n => by
    have hm : Measurable (fun X : ℝ≥0 → Address → σ => X n u) := by fun_prop
    exact (hm (measurableSet_singleton i)).union (hm (measurableSet_singleton r))

private theorem sampled_eq_survival {σ : Type*} (s i r : σ) (hsi : s ≠ i) (hsr : s ≠ r)
    (S : Set Address) (I R : Address → ℝ) (Y : ℝ≥0 → Address → σ)
    (hY : ∀ t u, Y t u = if u ∈ S then if (t : ℝ) < R u then
      if I u ≤ (t : ℝ) then i else s else r else s) :
    {u | ∃ n : ℕ, Y n u = i ∨ Y n u = r} = S := by
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    by_contra hu
    rw [hY, ite_eq_right hu] at hn
    rcases hn with hn | hn
    · exact hsi hn
    · exact hsr hn
  · intro hu
    obtain ⟨n, hn⟩ := exists_nat_ge (R u)
    refine ⟨n, Or.inr ?_⟩
    have hn' : ¬(((n : ℝ≥0) : ℝ) < R u) := by
      exact not_lt.mpr (by exact_mod_cast hn)
    rw [hY, ite_eq_left hu, ite_eq_right hn']


end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxSurvival
