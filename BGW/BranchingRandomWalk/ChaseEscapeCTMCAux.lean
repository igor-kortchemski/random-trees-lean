/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscape
public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Finite-cylinder helpers for the chase--escape CTMC

This internal module contains generic product-measure lemmas for finite-cylinder constructions
in the chase--escape CTMC.
-/

@[expose] public section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAux

open MeasureTheory
open BGW.LocallyFinite
open scoped BigOperators ENNReal

variable {ι γ : Type*} [MeasurableSpace γ]

/-- Restrict a function on an arbitrary product index to a finite index set. -/
def finiteCylinderRestrict (F : Finset ι) (x : ι → γ) : ↥F → γ := fun i => x i.1

/-- The finite-restriction map is product-measurable. -/
theorem measurable_finiteCylinderRestrict (F : Finset ι) :
    Measurable (finiteCylinderRestrict (γ := γ) F) := by
  exact Measurable.of_eval fun i => measurable_pi_apply i.1

/-- Two probability measures on a product are equal if all their finite-coordinate restrictions
are equal. -/
theorem measure_ext_of_map_finiteCylinderRestrict {μ ν : Measure (ι → γ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ F : Finset ι, μ.map (finiteCylinderRestrict F) =
      ν.map (finiteCylinderRestrict F)) : μ = ν := by
  classical
  let C : Set (Set (ι → γ)) := {B | ∃ (F : Finset ι) (S : Set (↥F → γ)),
    MeasurableSet S ∧ finiteCylinderRestrict F ⁻¹' S = B}
  have hpi : IsPiSystem C := by
    rintro _ ⟨F, S, hS, rfl⟩ _ ⟨G, T, hT, rfl⟩ _
    let f : (↥(F ∪ G) → γ) → ↥F → γ := fun x i =>
      x ⟨i.1, Finset.mem_union_left G i.2⟩
    let g : (↥(F ∪ G) → γ) → ↥G → γ := fun x i =>
      x ⟨i.1, Finset.mem_union_right F i.2⟩
    have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply _
    have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply _
    refine ⟨F ∪ G, f ⁻¹' S ∩ g ⁻¹' T, (hf hS).inter (hg hT), ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, finiteCylinderRestrict, f, g]
    exact Iff.rfl
  apply MeasureTheory.ext_of_generate_finite C
  · apply le_antisymm
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      apply MeasurableSpace.generateFrom_mono
      rintro B ⟨i, A, hA, rfl⟩
      refine ⟨{i}, (fun f : ↥({i} : Finset ι) → γ => f ⟨i, by simp⟩) ⁻¹' A,
        (measurable_pi_apply _) hA, ?_⟩
      rfl
    · apply MeasurableSpace.generateFrom_le
      rintro B ⟨F, S, hS, rfl⟩
      exact measurable_finiteCylinderRestrict F hS
  · exact hpi
  · intro B hB
    obtain ⟨F, S, hS, rfl⟩ := hB
    rw [← Measure.map_apply (measurable_finiteCylinderRestrict F) hS,
      ← Measure.map_apply (measurable_finiteCylinderRestrict F) hS, h F]
  · simp

/-- Append one child to a branching-walk position. -/
theorem position_append_singleton (x : ℝ)
    (ω : ReproductionField) (u : Address) (j : ℕ) :
    position x ω (u ++ [j]) = position x ω u + (ω u).2 (j - 1) := by
  induction u generalizing x ω with
  | nil => simp [position]
  | cons i u ih =>
    simp only [List.cons_append, position_cons]
    rw [ih]
    rfl
/-- Partition an extended address cardinal by generation, including infinite cardinals. -/
theorem encard_eq_tsum_length (S : Set Address) :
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
end BGW.BranchingRandomWalk.ChaseEscapeCTMCAux

namespace BGW.BranchingRandomWalk

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
open BGW.LocallyFinite

/-- Accumulated recovery time at `u`: root delay plus every unit clock from the root through `u`.
Absent vertices may also be evaluated; `chaseEscapeClockPath` always returns `S` there. -/
def chaseEscapeRecoveryTime (x : ℝ) (c : Address → ℝ × ℝ) (u : Address) : ℝ :=
  x + ∑ k : Fin (u.length + 1), (c (u.take k.val)).1
/-- Infection clocks accumulate since the last ancestor belonging to the initially infected set.
Initially infected vertices therefore have infection time zero. -/
def chaseEscapeInfectionTime (A : Finset Address)
    (c : Address → ℝ × ℝ) (u : Address) : ℝ :=
  List.reverseRecOn u 0 fun v j ih =>
    if v ++ [j] ∈ A then 0 else ih + (c (v ++ [j])).2
/-- The weak source gate at one address.  Initially infected addresses pass automatically; at every
other address the accumulated infection time is at most the sum through its parent, excluding
the clock at `u` itself which is included in `chaseEscapeRecoveryTime`. -/
def chaseEscapeSurvivalGate (A : Finset Address) (x : ℝ) (c : Address → ℝ × ℝ)
    (u : Address) : Prop :=
  u ∈ A ∨ chaseEscapeInfectionTime A c u ≤
    x + ∑ k : Fin u.length, (c (u.take k.val)).1
/-- Every ancestor, including `u` itself, satisfies the weak gate. -/
def chaseEscapeSurvives (T : Tree) (A : Finset Address) (x : ℝ)
    (c : Address → ℝ × ℝ) (u : Address) : Prop :=
  Present T u ∧ ∀ k ∈ Finset.range (u.length + 1),
    chaseEscapeSurvivalGate A x c (u.take k)
/-- The infinite binary locally finite plane tree. -/
def chaseEscapeBinaryTree : Tree :=
  prune (fun _ => 2)
/-- Presence in the pruned binary tree is exactly the binary-address predicate. -/
theorem present_chaseEscapeBinaryTree (u : Address) :
    Present chaseEscapeBinaryTree u ↔ IsBinaryAddress u := by
  induction u with
  | nil => simp [Present, IsBinaryAddress]
  | cons j u ih =>
    by_cases hj : 1 ≤ j ∧ j ≤ 2
    · have hj' : j = 1 ∨ j = 2 := by omega
      simp [chaseEscapeBinaryTree, Present, child_prune, hj, hj', IsBinaryAddress]
      simpa [chaseEscapeBinaryTree, IsBinaryAddress] using ih
    · have hj' : ¬(j = 1 ∨ j = 2) := by omega
      simp [chaseEscapeBinaryTree, Present, child_prune, hj, hj', IsBinaryAddress]
      intro h₁ h₂
      exact (hj ⟨h₁, h₂⟩).elim
private theorem chaseEscapePosition_add_infection (c : Address → ℝ × ℝ) (u : Address)
    (hu : ∀ j ∈ u, 0 < j) :
    position 0 (chaseEscapeReproductionField c) u + chaseEscapeInfectionTime {[]} c u =
      if u = [] then 0 else ∑ k : Fin u.length, (c (u.take k.val)).1 := by
  induction u using List.reverseRecOn with
  | nil => simp [position, chaseEscapeInfectionTime]
  | append_singleton v j ih =>
    have hj : 0 < j := hu j (by simp)
    have hv : ∀ i ∈ v, 0 < i := fun i hi => hu i (by simp [hi])
    have hI : chaseEscapeInfectionTime {[]} c (v ++ [j]) =
        chaseEscapeInfectionTime {[]} c v + (c (v ++ [j])).2 := by
      simp [chaseEscapeInfectionTime]
    have hsum : (∑ k : Fin (v ++ [j]).length, (c ((v ++ [j]).take k.val)).1) =
        (∑ k : Fin v.length, (c (v.take k.val)).1) + (c v).1 := by
      rw [List.length_append, List.length_singleton, Fin.sum_univ_castSucc]
      simp [List.take_append_of_le_length, Nat.le_of_lt]
    rw [ChaseEscapeCTMCAux.position_append_singleton, hI, hsum, ite_eq_right (by simp)]
    cases v with
    | nil => simp [position, chaseEscapeInfectionTime, chaseEscapeReproductionField,
        Nat.sub_add_cancel hj]
    | cons i v =>
      rw [ite_eq_right (by simp)] at ih
      simp only [chaseEscapeReproductionField, Nat.sub_add_cancel hj]
      linarith [ih hv]
private theorem chaseEscapeGate_iff_position (c : Address → ℝ × ℝ) (u : Address)
    (hu : ∀ j ∈ u, 0 < j) :
    chaseEscapeSurvivalGate {[]} 0 c u ↔
      0 ≤ position 0 (chaseEscapeReproductionField c) u := by
  by_cases h : u = []
  · subst u
    simp [chaseEscapeSurvivalGate, chaseEscapeInfectionTime, position]
  · have hp := chaseEscapePosition_add_infection c u hu
    rw [ite_eq_right h] at hp
    simp only [chaseEscapeSurvivalGate, Finset.mem_singleton, h, false_or]
    constructor <;> intro hgate <;> linarith
private theorem chaseEscapeBinary_survives_iff (c : Address → ℝ × ℝ) (u : Address) :
    chaseEscapeSurvives chaseEscapeBinaryTree {[]} 0 c u ↔
      Present chaseEscapeBinaryTree u ∧
        SurvivesAt 0 (chaseEscapeReproductionField c) u := by
  unfold chaseEscapeSurvives SurvivesAt
  apply and_congr_right
  intro h
  have hbin := (present_chaseEscapeBinaryTree u).mp h
  have hpos : ∀ j ∈ u, 0 < j := fun j hj => by
    have := hbin j hj
    omega
  constructor
  · intro hs k
    apply (chaseEscapeGate_iff_position c (u.take k.val) (fun j hj =>
      hpos j (List.take_subset k.val u hj))).mp
    exact hs k.val (Finset.mem_range.mpr k.isLt)
  · intro hs k hk
    apply (chaseEscapeGate_iff_position c (u.take k) (fun j hj =>
      hpos j (List.take_subset k u hj))).mpr
    exact hs ⟨k, Finset.mem_range.mp hk⟩

private def clockScalar (c : Address → ℝ × ℝ) (p : Address × Fin 2) : ℝ :=
  ![(c p.1).1, (c p.1).2] p.2

private theorem clockScalar_measurable : Measurable clockScalar := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have h : Measurable (fun c : Address → ℝ × ℝ =>
      (fun u => ![(c u).1, (c u).2])) := by
    exact Measurable.of_eval fun u => e.symm.measurable.comp (measurable_pi_apply u)
  exact (MeasurableEquiv.curry Address (Fin 2) ℝ).symm.measurable.comp h

private theorem clockScalar_law (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map clockScalar =
      Measure.infinitePi fun p : Address × Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) p.2 := by
  let _ : ∀ j : Fin 2, IsProbabilityMeasure (![η, ξ] j) := fun j => by
    fin_cases j <;> simp <;> infer_instance
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hfin : (η.prod ξ).map e.symm = Measure.pi ![η, ξ] := by
    have hp := measurePreserving_finTwoArrow_vec η ξ
    rw [← hp.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp only [Function.comp_def, e.symm_apply_apply]
    exact Measure.map_id
  have hsplit :
      (Measure.infinitePi fun _ : Address => η.prod ξ).map
          (fun c u => ![(c u).1, (c u).2]) =
        Measure.infinitePi fun _ : Address => Measure.pi ![η, ξ] := by
    change (Measure.infinitePi fun _ : Address => η.prod ξ).map
      (fun c u => e.symm (c u)) = _
    rw [Measure.infinitePi_map_pi]
    · congr 1
      funext u
      exact hfin
    · intro u
      exact e.symm.measurable
  have hflat : Measurable (fun c : Address → ℝ × ℝ =>
      (fun u => ![(c u).1, (c u).2])) := by
    exact Measurable.of_eval fun u => e.symm.measurable.comp (measurable_pi_apply u)
  calc
    (Measure.infinitePi fun _ : Address => η.prod ξ).map clockScalar =
        ((Measure.infinitePi fun _ : Address => η.prod ξ).map
          (fun c u => ![(c u).1, (c u).2])).map
            (MeasurableEquiv.curry Address (Fin 2) ℝ).symm := by
      rw [Measure.map_map (MeasurableEquiv.curry Address (Fin 2) ℝ).symm.measurable hflat]
      rfl
    _ = (Measure.infinitePi fun _ : Address => Measure.pi ![η, ξ]).map
        (MeasurableEquiv.curry Address (Fin 2) ℝ).symm := by rw [hsplit]
    _ = Measure.infinitePi fun p : Address × Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) p.2 := by
      have hinner (u : Address) : Measure.pi (![η, ξ] : Fin 2 → Measure ℝ) =
          Measure.infinitePi (fun j : Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) j) :=
        (Measure.infinitePi_eq_pi
          (μ := fun j : Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) j)).symm
      rw [show (fun _ : Address => Measure.pi (![η, ξ] : Fin 2 → Measure ℝ)) =
        (fun _ : Address => Measure.infinitePi
          (fun j : Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) j)) from funext hinner]
      exact Measure.infinitePi_map_curry_symm
        (fun _ : Address => fun j : Fin 2 => (![η, ξ] : Fin 2 → Measure ℝ) j)

private theorem infinitePi_sum_map_prod {ι κ X : Type*} [MeasurableSpace X]
    (η ξ : Measure X) [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun s : ι ⊕ κ => Sum.elim (fun _ => η) (fun _ => ξ) s).map
        (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ => X) =
      (Measure.infinitePi fun _ : ι => η).prod (Measure.infinitePi fun _ : κ => ξ) := by
  let μ : ι ⊕ κ → Measure X := Sum.elim (fun _ => η) (fun _ => ξ)
  let N : Measure (ι ⊕ κ → X) := Measure.infinitePi μ
  let _ : ∀ s : ι ⊕ κ, IsProbabilityMeasure (μ s) := fun s => by
    cases s <;> simp [μ] <;> infer_instance
  let _ : IsProbabilityMeasure N := by
    dsimp [N]
    infer_instance
  let L : (ι ⊕ κ → X) → (ι → X) := fun x i => x (Sum.inl i)
  let R : (ι ⊕ κ → X) → (κ → X) := fun x j => x (Sum.inr j)
  have hi : iIndepFun (fun (s : ι ⊕ κ) (x : ι ⊕ κ → X) => x s) N :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hdis : Disjoint (Set.range (Sum.inl : ι → ι ⊕ κ))
      (Set.range (Sum.inr : κ → ι ⊕ κ)) := Set.isCompl_range_inl_range_inr.disjoint
  have hs := hi.indepFun_set _ _ hdis (fun _ => measurable_pi_apply _)
  let gL : ((i : Set.range (Sum.inl : ι → ι ⊕ κ)) → X) → (ι → X) :=
    fun x i => x ⟨Sum.inl i, Set.mem_range_self i⟩
  let gR : ((j : Set.range (Sum.inr : κ → ι ⊕ κ)) → X) → (κ → X) :=
    fun x j => x ⟨Sum.inr j, Set.mem_range_self j⟩
  have hgL : Measurable gL := Measurable.of_eval fun i => measurable_pi_apply _
  have hgR : Measurable gR := Measurable.of_eval fun j => measurable_pi_apply _
  have hLR : IndepFun L R N := by
    exact hs.comp hgL hgR
  have hLm : Measurable L := Measurable.of_eval fun i => measurable_pi_apply _
  have hRm : Measurable R := Measurable.of_eval fun j => measurable_pi_apply _
  have hL : N.map L = Measure.infinitePi fun _ : ι => η := by
    exact Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective
  have hR : N.map R = Measure.infinitePi fun _ : κ => ξ := by
    exact Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective
  have H := hLR.map_prod_eq_prod_map_map hLm.aemeasurable hRm.aemeasurable
  rw [hL, hR] at H
  exact H

private theorem clockBlock_law {ι : Type*} {κ : ι → Type*}
    (coord : (u : ι) → κ u → Address × Fin 2)
    (hinj : Function.Injective fun q : (u : ι) × κ u => coord q.1 q.2)
    (η ξ : Measure ℝ) [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c u j => clockScalar c (coord u j)) =
      Measure.infinitePi fun u => Measure.infinitePi fun j : κ u =>
        (![η, ξ] : Fin 2 → Measure ℝ) (coord u j).2 := by
  let _ : ∀ j : Fin 2, IsProbabilityMeasure (![η, ξ] j) := fun j => by
    fin_cases j <;> simp <;> infer_instance
  let e := MeasurableEquiv.piCurry (fun u : ι => fun _ : κ u => ℝ)
  let r : ((Address × Fin 2 → ℝ) → ((u : ι) × κ u → ℝ)) :=
    fun c p => c (coord p.1 p.2)
  have hr : Measurable r := by
    apply Measurable.of_eval
    intro p
    exact measurable_pi_apply (coord p.1 p.2)
  have hcomp : (fun c u j => clockScalar c (coord u j)) = e ∘ r ∘ clockScalar := rfl
  calc
    (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c u j => clockScalar c (coord u j)) =
        (((Measure.infinitePi fun _ : Address => η.prod ξ).map clockScalar).map r).map e := by
      rw [hcomp, ← Measure.map_map e.measurable (hr.comp clockScalar_measurable),
        ← Measure.map_map hr clockScalar_measurable]
    _ = ((Measure.infinitePi fun p : Address × Fin 2 =>
        (![η, ξ] : Fin 2 → Measure ℝ) p.2).map r).map e := by rw [clockScalar_law η ξ]
    _ = (Measure.infinitePi fun p : (u : ι) × κ u =>
        (![η, ξ] : Fin 2 → Measure ℝ) (coord p.1 p.2).2).map e := by
      rw [Measure.map_infinitePi_infinitePi_of_inj hinj]
    _ = Measure.infinitePi fun u => Measure.infinitePi fun j : κ u =>
        (![η, ξ] : Fin 2 → Measure ℝ) (coord u j).2 :=
      Measure.infinitePi_map_piCurry
        (μ := fun u j => (![η, ξ] : Fin 2 → Measure ℝ) (coord u j).2)

private def chaseEscapeClockCoordinate (u : Address) (j : Unit ⊕ ℕ) : Address × Fin 2 :=
  match j with
  | Sum.inl _ => (u, 0)
  | Sum.inr k => (u ++ [k + 1], 1)

private theorem chaseEscapeClockCoordinate_injective :
    Function.Injective fun q : (_u : Address) × (Unit ⊕ ℕ) =>
      chaseEscapeClockCoordinate q.1 q.2 := by
  rintro ⟨u, j⟩ ⟨v, k⟩ h
  cases j with
  | inl a =>
    cases k with
    | inl b =>
      have huv : u = v := congrArg Prod.fst h
      cases huv
      rfl
    | inr b =>
      have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd h
      norm_num at h01
  | inr a =>
    cases k with
    | inl b =>
      have h10 : (1 : Fin 2) = 0 := congrArg Prod.snd h
      norm_num at h10
    | inr b =>
      have haddr : u ++ [a + 1] = v ++ [b + 1] := congrArg Prod.fst h
      have hlen : u.length = v.length := by
        have hh := congrArg List.length haddr
        simpa using hh
      obtain ⟨huv, hab⟩ := List.append_inj haddr hlen
      have hab' : a = b := by simpa using hab
      subst b
      cases huv
      rfl

private theorem chaseEscape_sharedShift_drop_dirac (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    sharedShiftLaw (Measure.dirac 2) η ξ =
      (η.prod (Measure.infinitePi fun _ : ℕ => ξ)).map
        (fun p => (2, fun j => p.1 - p.2 j)) := by
  let N : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => ξ
  let H₀ : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun j => p.1.2 - p.2 j)
  let H₁ : (ℝ × (ℕ → ℝ)) → Reproduction := fun p => (2, fun j => p.1 - p.2 j)
  change (((Measure.dirac 2).prod η).prod N).map H₀ = (η.prod N).map H₁
  calc
    (((Measure.dirac 2).prod η).prod N).map H₀ =
        (((η.map (Prod.mk 2)).prod N)).map H₀ := by rw [Measure.dirac_prod]
    _ = (((η.map (Prod.mk 2)).prod (N.map id))).map H₀ := by rw [Measure.map_id]
    _ = (((η.prod N).map (Prod.map (Prod.mk 2) id))).map H₀ := by
      rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    _ = (η.prod N).map H₁ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl

private theorem chaseEscapeClockBlock_sharedShiftLaw (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun j : Unit ⊕ ℕ =>
        Sum.elim (fun _ => η) (fun _ => ξ) j).map
        (fun f => (2, fun j => f (Sum.inl ()) - f (Sum.inr j))) =
      sharedShiftLaw (Measure.dirac 2) η ξ := by
  let E : Measure (Unit → ℝ) := Measure.infinitePi fun _ : Unit => η
  let N : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => ξ
  let e : (Unit → ℝ) → ℝ := fun f => f ()
  let S := MeasurableEquiv.sumPiEquivProdPi fun _ : Unit ⊕ ℕ => ℝ
  let H : ((Unit → ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (2, fun j => p.1 () - p.2 j)
  have he : Measurable e := measurable_pi_apply ()
  have hE : E.map e = η := by
    exact (measurePreserving_eval_infinitePi (fun _ : Unit => η) ()).map_eq
  have hprod : (E.prod N).map (Prod.map e id) = η.prod N := by
    have hp := Measure.map_prod_map E N he measurable_id
    rw [hE, Measure.map_id] at hp
    exact hp.symm
  rw [chaseEscape_sharedShift_drop_dirac η ξ]
  calc
    (Measure.infinitePi fun j : Unit ⊕ ℕ =>
        Sum.elim (fun _ => η) (fun _ => ξ) j).map
        (fun f => (2, fun j => f (Sum.inl ()) - f (Sum.inr j))) =
        ((Measure.infinitePi fun j : Unit ⊕ ℕ =>
          Sum.elim (fun _ => η) (fun _ => ξ) j).map S).map H := by
      rw [Measure.map_map (by fun_prop) S.measurable]
      rfl
    _ = (E.prod N).map H := by rw [infinitePi_sum_map_prod η ξ]
    _ = ((E.prod N).map (Prod.map e id)).map
        (fun p => (2, fun j => p.1 - p.2 j)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = (η.prod N).map (fun p => (2, fun j => p.1 - p.2 j)) := by rw [hprod]

private theorem chaseEscapeReproductionLaw (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c u => (2, fun j => (c u).1 - (c (u ++ [j + 1])).2)) =
      fieldLaw (sharedShiftLaw (Measure.dirac 2) η ξ) := by
  let _ : ∀ j : Unit ⊕ ℕ, IsProbabilityMeasure (Sum.elim (fun _ => η) (fun _ => ξ) j) :=
    fun j => by cases j <;> simp <;> infer_instance
  have hblock := clockBlock_law chaseEscapeClockCoordinate
    chaseEscapeClockCoordinate_injective η ξ
  have hblock' :
      (Measure.infinitePi fun _ : Address => η.prod ξ).map
          (fun c u j => clockScalar c (chaseEscapeClockCoordinate u j)) =
        Measure.infinitePi fun _ : Address => Measure.infinitePi fun j : Unit ⊕ ℕ =>
          Sum.elim (fun _ => η) (fun _ => ξ) j := by
    rw [hblock]
    congr 1
    funext u
    congr 1
    funext j
    cases j <;> rfl
  have hsrc : Measurable (fun c : Address → ℝ × ℝ =>
      (fun u j => clockScalar c (chaseEscapeClockCoordinate u j))) := by
    apply Measurable.of_eval
    intro u
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply (chaseEscapeClockCoordinate u j)).comp clockScalar_measurable
  calc
    (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c u => (2, fun j => (c u).1 - (c (u ++ [j + 1])).2)) =
        ((Measure.infinitePi fun _ : Address => η.prod ξ).map
          (fun c u j => clockScalar c (chaseEscapeClockCoordinate u j))).map
            (fun b u => (2, fun j => b u (Sum.inl ()) - b u (Sum.inr j))) := by
      rw [Measure.map_map (by fun_prop) hsrc]
      rfl
    _ = (Measure.infinitePi fun _ : Address => Measure.infinitePi fun j : Unit ⊕ ℕ =>
        Sum.elim (fun _ => η) (fun _ => ξ) j).map
          (fun b u => (2, fun j => b u (Sum.inl ()) - b u (Sum.inr j))) := by
      rw [hblock']
    _ = Measure.infinitePi fun _ : Address =>
        (Measure.infinitePi fun j : Unit ⊕ ℕ =>
          Sum.elim (fun _ => η) (fun _ => ξ) j).map
            (fun f => (2, fun j => f (Sum.inl ()) - f (Sum.inr j))) := by
      let H : (Unit ⊕ ℕ → ℝ) → Reproduction :=
        fun f => (2, fun j => f (Sum.inl ()) - f (Sum.inr j))
      change (Measure.infinitePi fun _ : Address => Measure.infinitePi fun j : Unit ⊕ ℕ =>
        Sum.elim (fun _ => η) (fun _ => ξ) j).map (fun b u => H (b u)) = _
      exact Measure.infinitePi_map_pi
        (fun _ : Address => Measure.infinitePi fun j : Unit ⊕ ℕ =>
          Sum.elim (fun _ => η) (fun _ => ξ) j)
        (fun u => by dsimp [H]; fun_prop)
    _ = Measure.infinitePi fun _ : Address => sharedShiftLaw (Measure.dirac 2) η ξ := by
      congr 1
      funext u
      exact chaseEscapeClockBlock_sharedShiftLaw η ξ
    _ = fieldLaw (sharedShiftLaw (Measure.dirac 2) η ξ) := rfl

private theorem measurable_totalSurvivingProgeny_at (x : ℝ) :
    Measurable (totalSurvivingProgeny x) := by
  unfold totalSurvivingProgeny
  apply Measurable.tsum
  intro n
  exact (measurable_of_countable fun s : Finset Address => (s.card : ℝ≥0∞)).comp
    (measurable_survivingGeneration x n)

end BGW.BranchingRandomWalk
