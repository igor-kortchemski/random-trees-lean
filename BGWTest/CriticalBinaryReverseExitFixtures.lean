/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryReverseExit
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowDefinitions

/-!
# Concrete test fixtures for critical binary reverse exits

These test-only fixtures complete the reverse-exit examples with concrete
computations. They need the bodies of definitions that the ordinary-import consumer
`BGWTest/CriticalBinaryReverseExitNarrow.lean` cannot unfold, so this file uses the following
test-only `import all` edges:

* `BGW.BranchingRandomWalk.CriticalBinarySpinalChange`, for the body of `criticalEmptyField`;
* `BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits`, for the exit-address measures,
  `criticalOffSpineStart`, `criticalWindowSibling`, `criticalSiblingHasReturningExit`,
  `criticalNoReturningExitEvent` and `criticalStoppedMarkedPosition`;
* `BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowDefinitions`, for the reverse-window
  predicates, the selected increments, the masses `A`, `B`, `D` and the two ratios.

The positive-mass walk fixtures (the nonconstant reverse test at `x = 0`, `L = 2`, `K = 1` and the
negative second step before the exit at time three) need no hidden body; they are in the
ordinary-import consumer `BGWTest/CriticalBinaryReverseExitNarrow.lean`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.ReverseExitFixtures

open BGW.BranchingRandomWalk BGW.LocallyFinite

/-- The discrete address structure used by the exit-address measures. -/
local instance : MeasurableSpace (List ℕ) := ⊤

/-! ## Numerical facts about the critical tilt -/

private theorem rho_eq : criticalBinaryTilt = Real.sqrt 2 - 1 := by
  norm_num [criticalBinaryTilt, sharedShiftCriticalTilt]
  ring

private theorem rho_bounds : 0.4 < criticalBinaryTilt ∧ criticalBinaryTilt < 0.5 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  rw [rho_eq]
  constructor <;> nlinarith

private theorem rho_pos : 0 < criticalBinaryTilt := by linarith [rho_bounds.1]

private theorem exp_half_lt_two : Real.exp (1 / 2) < 2 :=
  calc Real.exp (1 / 2) < 1 / (1 - 1 / 2) :=
        Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    _ = 2 := by norm_num

/-! ## Hand-built fields -/

/-- The empty reproduction field. -/
private def leafF : ReproductionField := fun _ => (0, fun _ => 0)

/-- A vertex with reproduction `r` and descendant field `kids j` below child `j`. -/
private def node (r : Reproduction) (kids : ℕ → ReproductionField) : ReproductionField
  | [] => r
  | j :: u => kids j u

@[simp] private theorem node_nil (r : Reproduction) (kids : ℕ → ReproductionField) :
    node r kids [] = r := rfl

@[simp] private theorem subfield_node (r : Reproduction) (kids : ℕ → ReproductionField)
    (j : ℕ) : subfield (node r kids) j = kids j := rfl

@[simp] private theorem node_cons (r : Reproduction) (kids : ℕ → ReproductionField) (j : ℕ)
    (u : Address) : node r kids (j :: u) = kids j u := rfl

@[simp] private theorem leafF_apply (u : Address) : leafF u = (0, fun _ => 0) := rfl

@[simp] private theorem subfield_leafF (j : ℕ) : subfield leafF j = leafF := rfl

private theorem emptyField_eq : criticalEmptyField = leafF := rfl

@[simp] private theorem generation_zero' (T : Tree) : generation T 0 = {[]} := rfl

private theorem generation_tree_succ (ω : ReproductionField) (n : ℕ) :
    generation (tree ω) (n + 1) = (Finset.range (ω []).1).biUnion
      (fun j => (generation (tree (subfield ω (j + 1))) n).image (List.cons (j + 1))) := by
  rw [generation, degree_tree]
  exact Finset.biUnion_congr rfl fun j hj => by
    rw [child_tree_eq ω ⟨by omega, Finset.mem_range.mp hj⟩]

private theorem forall_lt_one {P : ℕ → Prop} : (∀ k < 1, P k) ↔ P 0 :=
  ⟨fun h => h 0 (by norm_num), fun h k hk => by interval_cases k; exact h⟩

private theorem forall_lt_two {P : ℕ → Prop} : (∀ k < 2, P k) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by norm_num), h 1 (by norm_num)⟩, fun h k hk => by
    interval_cases k
    exacts [h.1, h.2]⟩

private theorem forall_le_one {P : ℕ → Prop} : (∀ k ≤ 1, P k) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by norm_num), h 1 le_rfl⟩, fun h k hk => by
    interval_cases k
    exacts [h.1, h.2]⟩

/-- The sibling sum of a litter `r` excluding child `c`, as a sum over `range r.1`. -/
private theorem goodSum_eq (ρ : ℝ) (r : Reproduction) (c : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin r.1 => (i : ℕ) + 1 ≠ c),
        (1 + Real.exp (ρ * active r i)) =
      ∑ i ∈ Finset.range r.1, if i + 1 ≠ c then 1 + Real.exp (ρ * r.2 i) else 0 := by
  rw [Finset.sum_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if i + 1 ≠ c then 1 + Real.exp (ρ * r.2 i) else 0) r.1

/-- A point-measure sum supported by one generation and one address. -/
private theorem sum_dirac_single (F : ℕ → Finset Address) (u0 : Address) (n0 : ℕ)
    (h0 : F n0 = {u0}) (h : ∀ n, n ≠ n0 → F n = ∅) :
    Measure.sum (fun n => ∑ u ∈ F n, Measure.dirac u) = Measure.dirac u0 := by
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_eq_single n0 fun n hn => by simp [h n hn], h0,
    Finset.sum_singleton]

private theorem sum_dirac_empty (F : ℕ → Finset Address) (h : ∀ n, F n = ∅) :
    Measure.sum (fun n => ∑ u ∈ F n, Measure.dirac u) = 0 := by
  ext s hs
  simp [h]

private theorem map_dirac_append (v u : Address) :
    (Measure.dirac u).map (fun w => v ++ w) = Measure.dirac (v ++ u) :=
  Measure.map_dirac' measurable_from_top u

/-- The empty field has a root Dirac exactly above the barrier. -/
private theorem leafF_generation (n : ℕ) : generation (tree leafF) (n + 1) = ∅ := by
  simp [generation_tree_succ]

open scoped Classical in
private theorem leafF_exit (L y : ℝ) :
    highBarrierExitAddressMeasure L y leafF = if L < y then Measure.dirac [] else 0 := by
  unfold highBarrierExitAddressMeasure
  split_ifs with hy
  · refine sum_dirac_single _ [] 0 (by simp [Finset.filter_singleton, hy]) fun n hn => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [leafF_generation]
  · refine sum_dirac_empty _ fun n => ?_
    cases n with
    | zero => simp [Finset.filter_singleton, hy]
    | succ n => simp [leafF_generation]

open scoped Classical in
private theorem leafF_nonkilled_exit (L y : ℝ) :
    nonkilledHighBarrierExitAddressMeasure L y leafF =
      if L < y then Measure.dirac [] else 0 := by
  unfold nonkilledHighBarrierExitAddressMeasure
  split_ifs with hy
  · refine sum_dirac_single _ [] 0 (by simp [Finset.filter_singleton, hy]) fun n hn => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [leafF_generation]
  · refine sum_dirac_empty _ fun n => ?_
    cases n with
    | zero => simp [Finset.filter_singleton, hy]
    | succ n => simp [leafF_generation]

/-! ## A retained sibling at spine depth one -/

/-- The children of the depth-one spine vertex: the sibling field `sib` below child `2`. -/
private def depthOneKids (sib : ReproductionField) : ℕ → ReproductionField
  | 2 => sib
  | _ => leafF

/-- The spine vertex at depth one: marked child `1` at displacement `2`, child `2` at `0`. -/
private def depthOne (sib : ReproductionField) : ReproductionField :=
  node (2, fun i => if i = 0 then 2 else 0) (depthOneKids sib)

/-- The children of the root: the depth-one spine vertex below the marked child `1`. -/
private def rootKids (sib : ReproductionField) : ℕ → ReproductionField
  | 1 => depthOne sib
  | _ => leafF

/-- The marked field whose spine is `[] → [1] → [1,1]`, at positions `0, 0, 2`, with the
sibling field `sib` attached at child `2` of the depth-one spine vertex. -/
private def spineField (sib : ReproductionField) : CriticalMarkedField :=
  (node (2, fun _ => 0) (rootKids sib), fun _ => 1)

private theorem upperTime_eq {L : ℝ} {m : CriticalMarkedField} {t : ℕ}
    (hhit : L < criticalMarkedPosition 0 m t)
    (hbefore : ∀ n < t, criticalMarkedPosition 0 m n ≤ L) :
    criticalUpperSpineTime L 0 m = t := by
  let E : Set ℕ := {n | L < criticalMarkedPosition 0 m n}
  have ht : t ∈ E := hhit
  change sInf E = t
  exact le_antisymm (Nat.sInf_le ht)
    (le_of_not_gt fun hlt => not_lt_of_ge (hbefore _ hlt) (Nat.sInf_mem ⟨t, ht⟩))

private theorem spine_time (sib : ReproductionField) :
    criticalUpperSpineTime 1 0 (spineField sib) = 2 := by
  refine upperTime_eq ?_ fun n hn => ?_
  · norm_num [criticalMarkedPosition, spineField, rootKids, depthOne]
  · interval_cases n <;> norm_num [criticalMarkedPosition, spineField, rootKids, depthOne]

/-- Exactly the index `(1,2)` is a retained active sibling for `L = 1`, `K = 1`. -/
private theorem spine_window (sib : ReproductionField) (kj : ℕ × ℕ) :
    criticalWindowSibling 1 0 1 (spineField sib) kj ↔ kj = (1, 2) := by
  obtain ⟨k, j⟩ := kj
  unfold criticalWindowSibling criticalOffSpineSibling criticalStoppedSpineData
  simp only [spine_time]
  constructor
  · rintro ⟨⟨hk, hj1, hjne, hmatch⟩, hw1, hw2⟩
    have hk1 : k = 1 := by omega
    subst hk1
    simp [spineField, rootKids, depthOne, restrictActive_count] at hjne hmatch
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨⟩
    norm_num [spineField, rootKids, depthOne, restrictActive_count]

private theorem spine_active (sib : ReproductionField) :
    criticalOffSpineSibling (criticalStoppedSpineData 1 0 (spineField sib)) (1, 2) :=
  ((spine_window sib (1, 2)).mpr rfl).1

private theorem spine_fields (sib : ReproductionField) :
    criticalOffSpineFields 1 0 (spineField sib) (1, 2) = sib := by
  rw [criticalOffSpineFields, ite_eq_left (spine_active sib)]
  simp [spineField, rootKids, depthOne, depthOneKids]

private theorem spine_start (sib : ReproductionField) :
    criticalOffSpineStart 0 (spineField sib) (1, 2) = 0 := by
  simp [criticalOffSpineStart, spineField, rootKids, depthOne]

private theorem spine_prefix (sib : ReproductionField) :
    criticalSpineAddress (spineField sib).2 1 ++ [2] = [1, 2] := by
  simp [spineField]

/-- The sibling test along a two-edge address, edge by edge. -/
private theorem goodSiblingPath_two (ρ L x : ℝ) (ω : ReproductionField) (a b : ℕ) :
    GoodSiblingPath ρ L x ω [a, b] ↔
      (∑ i ∈ Finset.univ.filter (fun i : Fin (ω []).1 => (i : ℕ) + 1 ≠ a),
          (1 + Real.exp (ρ * active (ω []) i))) ≤ Real.exp (ρ * (L - x) / 2) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin (ω [a]).1 => (i : ℕ) + 1 ≠ b),
          (1 + Real.exp (ρ * active (ω [a]) i))) ≤
        Real.exp (ρ * (L - position x ω [a]) / 2) := by
  unfold GoodSiblingPath
  exact Fin.forall_fin_two

/-- The incoming global sibling test of child `(1,2)` at sibling parameter `κ > 0`. -/
private theorem spine_incoming_good_iff (sib : ReproductionField) {κ : ℝ} (hκ : 0 < κ) :
    GoodSiblingPath criticalBinaryTilt (1 + 2 * Real.log κ / criticalBinaryTilt) 0
        (spineField sib).1 (criticalSpineAddress (spineField sib).2 1 ++ [2]) ↔
      2 ≤ κ * Real.exp (criticalBinaryTilt / 2) ∧
        1 + Real.exp (criticalBinaryTilt * 2) ≤ κ * Real.exp (criticalBinaryTilt / 2) := by
  have hρ := rho_pos
  have hb : Real.exp (criticalBinaryTilt * (1 + 2 * Real.log κ / criticalBinaryTilt) / 2) =
      κ * Real.exp (criticalBinaryTilt / 2) := by
    rw [show criticalBinaryTilt * (1 + 2 * Real.log κ / criticalBinaryTilt) / 2 =
      Real.log κ + criticalBinaryTilt / 2 by field_simp; ring, Real.exp_add, Real.exp_log hκ]
  rw [spine_prefix, goodSiblingPath_two, goodSum_eq, goodSum_eq]
  simp [spineField, rootKids, depthOne, Finset.sum_range_succ, hb]
  norm_num


/-! ## The selected increments of a two-step reverse window -/

/-- The selected increments are the successive differences of the reverse partial sums. With the
positive-mass fixture `negative_second_step` of `CriticalBinaryReverseExitNarrow`, where the second
reverse partial sum minus the first is the negative step `ξ₁`, the second selected increment is
negative before the first strict exit at time three. -/
private theorem selected_increments_two (z : ℝ × (Fin 2 → ℝ)) :
    criticalReverseWindowIncrement 2 z 0 = z.2 0 ∧
      criticalReverseWindowIncrement 2 z 1 = z.2 1 - z.2 0 := by
  constructor <;> simp [criticalReverseWindowIncrement]

/-! ## The returning-field fixture -/

/-- A sibling field that first steps to `-1` and then exits above `1` at `2`. -/
private def retSib : ReproductionField :=
  node (1, fun _ => -1) fun _ => node (1, fun _ => 3) fun _ => leafF

private theorem retSib_gen1 : generation (tree retSib) 1 = {[1]} := by
  simp [generation_tree_succ, retSib]

private theorem retSib_gen2 : generation (tree retSib) 2 = {[1, 1]} := by
  simp [generation_tree_succ, retSib]

private theorem retSib_gen (n : ℕ) : generation (tree retSib) (n + 3) = ∅ := by
  simp [generation_tree_succ, retSib]

open scoped Classical in
private theorem retSib_killed (P : Address → Prop) :
    Measure.sum (fun n => ∑ u ∈ (generation (tree retSib) n).filter (fun u =>
      ((∀ k < u.length, position 0 retSib (u.take k) ∈ Set.Icc 0 1) ∧
        1 < position 0 retSib u) ∧ P u), Measure.dirac u) = 0 := by
  refine sum_dirac_empty _ fun n => ?_
  rcases n with _ | _ | _ | n
  · norm_num
  · rw [retSib_gen1]
    norm_num [retSib]
  · rw [retSib_gen2]
    norm_num [retSib, forall_lt_two, forall_le_one]
  · simp [retSib_gen]

open scoped Classical in
private theorem retSib_nonkilled (P : Address → Prop) (hP : P [1, 1]) :
    Measure.sum (fun n => ∑ u ∈ (generation (tree retSib) n).filter (fun u =>
      ((∀ k < u.length, position 0 retSib (u.take k) ≤ 1) ∧
        1 < position 0 retSib u) ∧ P u), Measure.dirac u) = Measure.dirac [1, 1] := by
  refine sum_dirac_single _ [1, 1] 2 ?_ fun n hn => ?_
  · rw [retSib_gen2]
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h => h.1, ?_⟩
    rintro rfl
    refine ⟨rfl, ⟨fun k hk => ?_, by norm_num [retSib]⟩, hP⟩
    have hk' : k < 2 := hk
    interval_cases k <;> norm_num [retSib]
  · rcases n with _ | _ | _ | n
    · norm_num
    · rw [retSib_gen1, Finset.filter_eq_empty_iff]
      intro u hu
      rw [Finset.mem_singleton] at hu
      subst hu
      norm_num [retSib]
    · exact absurd rfl hn
    · simp [retSib_gen]

private theorem retSib_good (κ : ℝ) :
    GoodSiblingPath criticalBinaryTilt (1 + 2 * Real.log κ / criticalBinaryTilt) 0 retSib
      [1, 1] := by
  rw [goodSiblingPath_two]
  simp [retSib]
  exact ⟨(Real.exp_pos _).le, (Real.exp_pos _).le⟩

/-- The retained child `(1,2)` of the returning field has a returning exit. -/
private theorem ret_returning :
    criticalWindowSibling 1 0 1 (spineField retSib) (1, 2) ∧
      criticalSiblingHasReturningExit 1 0 (spineField retSib) (1, 2) ∧
      spineField retSib ∉ criticalNoReturningExitEvent 1 0 1 := by
  have hw := (spine_window retSib (1, 2)).mpr rfl
  have hr : criticalSiblingHasReturningExit 1 0 (spineField retSib) (1, 2) := by
    unfold criticalSiblingHasReturningExit
    rw [spine_fields, spine_start]
    refine ⟨2, [1, 1], by simp [retSib_gen2], fun k hk => ?_, by norm_num [retSib], 1,
      by norm_num, by norm_num [retSib]⟩
    have hk' : k < 2 := hk
    interval_cases k <;> norm_num [retSib]
  exact ⟨hw, hr, fun h => h.2 (1, 2) hw hr⟩

/-- Full exit addresses differ at the returning sibling: the killed measure is empty and the
nonkilled one is the Dirac mass at the returning exit `[1,2,1,1]`. -/
private theorem ret_full :
    criticalGlobalKilledExitAddressMeasure 1 0 (spineField retSib) (1, 2) = 0 ∧
      criticalGlobalNonkilledExitAddressMeasure 1 0 (spineField retSib) (1, 2) =
        Measure.dirac [1, 2, 1, 1] := by
  unfold criticalGlobalKilledExitAddressMeasure criticalGlobalNonkilledExitAddressMeasure
    highBarrierExitAddressMeasure nonkilledHighBarrierExitAddressMeasure
  rw [spine_fields, spine_start]
  have hk := retSib_killed (fun _ => True)
  have hn := retSib_nonkilled (fun _ => True) trivial
  simp only [and_true] at hk hn
  rw [hk, hn, map_dirac_append]
  exact ⟨Measure.map_zero _, by simp [spineField]⟩

/-- The returning field fails the full and unit-good window event at `L = 1`, `K = 1`. -/
private theorem ret_not_window : spineField retSib ∉ criticalNonkilledWindowEvent 1 0 1 := by
  intro h
  have h1 := congrArg (fun μ : Measure Address => μ Set.univ)
    (congrArg Prod.fst (h.2 (1, 2) ret_returning.1))
  simp only [ret_full.1, ret_full.2] at h1
  simp at h1

private theorem exp_half_rho_lt_two : Real.exp (criticalBinaryTilt / 2) < 2 :=
  lt_trans (Real.exp_lt_exp.mpr (by linarith [rho_bounds.2])) exp_half_lt_two

/-- At `κ = 1` the incoming edge of `(1,2)` fails, so both global-good measures vanish, although
the local suffix `[1,1]` is good and the local good nonkilled measure is its Dirac mass. -/
private theorem ret_good_one :
    ¬GoodSiblingPath criticalBinaryTilt (1 + 2 * Real.log 1 / criticalBinaryTilt) 0
        (spineField retSib).1 [1, 2] ∧
      GoodSiblingPath criticalBinaryTilt (1 + 2 * Real.log 1 / criticalBinaryTilt) 0 retSib
        [1, 1] ∧
      nonkilledHighBarrierGoodExitAddressMeasure 1 1 0 retSib = Measure.dirac [1, 1] ∧
      criticalGlobalGoodKilledExitAddressMeasure 1 1 0 (spineField retSib) (1, 2) = 0 ∧
      criticalGlobalGoodNonkilledExitAddressMeasure 1 1 0 (spineField retSib) (1, 2) = 0 := by
  have hbad : ¬GoodSiblingPath criticalBinaryTilt (1 + 2 * Real.log 1 / criticalBinaryTilt) 0
      (spineField retSib).1 (criticalSpineAddress (spineField retSib).2 1 ++ [2]) := by
    rw [spine_incoming_good_iff retSib one_pos]
    rintro ⟨h, -⟩
    linarith [exp_half_rho_lt_two]
  refine ⟨by rwa [spine_prefix] at hbad, retSib_good 1, ?_, ?_, ?_⟩
  · unfold nonkilledHighBarrierGoodExitAddressMeasure
    exact retSib_nonkilled (GoodSiblingPath criticalBinaryTilt
      (1 + 2 * Real.log 1 / criticalBinaryTilt) 0 retSib) (retSib_good 1)
  · rw [criticalGlobalGoodKilledExitAddressMeasure_eq_prefix 1 1 0 le_rfl]
    split_ifs with h
    · exact absurd h hbad
    · rfl
  · rw [criticalGlobalGoodNonkilledExitAddressMeasure_eq_prefix 1 1 0 le_rfl]
    split_ifs with h
    · exact absurd h hbad
    · rfl

/-- At `κ = 10` the incoming edge passes: the global-good killed measure is empty, while the
global-good nonkilled measure is the Dirac mass at the returning exit. -/
private theorem ret_good_ten :
    GoodSiblingPath criticalBinaryTilt (1 + 2 * Real.log 10 / criticalBinaryTilt) 0
        (spineField retSib).1 [1, 2] ∧
      criticalGlobalGoodKilledExitAddressMeasure 10 1 0 (spineField retSib) (1, 2) = 0 ∧
      criticalGlobalGoodNonkilledExitAddressMeasure 10 1 0 (spineField retSib) (1, 2) =
        Measure.dirac [1, 2, 1, 1] := by
  have hgood : GoodSiblingPath criticalBinaryTilt (1 + 2 * Real.log 10 / criticalBinaryTilt) 0
      (spineField retSib).1 (criticalSpineAddress (spineField retSib).2 1 ++ [2]) := by
    rw [spine_incoming_good_iff retSib (by norm_num)]
    have h1 : 1 ≤ Real.exp (criticalBinaryTilt / 2) := Real.one_le_exp (by linarith [rho_pos])
    have h2 : Real.exp (criticalBinaryTilt * 2) < 4 := by
      have he : Real.exp 1 < 4 := by
        have : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [exp_half_lt_two, Real.exp_pos (1 / 2)]
      exact lt_trans (Real.exp_lt_exp.mpr (by linarith [rho_bounds.2])) he
    constructor <;> linarith
  refine ⟨by rwa [spine_prefix] at hgood, ?_, ?_⟩
  · rw [criticalGlobalGoodKilledExitAddressMeasure_eq_prefix 10 1 0 (by norm_num)]
    split_ifs with h
    · unfold highBarrierGoodExitAddressMeasure
      rw [spine_fields, spine_start, retSib_killed]
      exact Measure.map_zero _
    · exact absurd hgood h
  · rw [criticalGlobalGoodNonkilledExitAddressMeasure_eq_prefix 10 1 0 (by norm_num)]
    split_ifs with h
    · unfold nonkilledHighBarrierGoodExitAddressMeasure
      rw [spine_fields, spine_start, retSib_nonkilled _ (retSib_good 10), map_dirac_append]
      simp [spineField]
    · exact absurd hgood h

/-! ## A concrete no-returning field -/

/-- A sibling field that exits directly above `1` at `3` without going below zero. -/
private def noRetSib : ReproductionField := node (1, fun _ => 3) fun _ => leafF

private theorem noRetSib_gen1 : generation (tree noRetSib) 1 = {[1]} := by
  simp [generation_tree_succ, noRetSib]

private theorem noRetSib_gen (n : ℕ) : generation (tree noRetSib) (n + 2) = ∅ := by
  simp [generation_tree_succ, noRetSib]

/-- The no-returning field lies in the no-returning event with the retained index `(1,2)`. -/
private theorem noRet_mem :
    spineField noRetSib ∈ criticalNoReturningExitEvent 1 0 1 ∧
      criticalWindowSibling 1 0 1 (spineField noRetSib) (1, 2) := by
  refine ⟨⟨by rw [spine_time]; norm_num, fun kj hkj => ?_⟩, (spine_window _ _).mpr rfl⟩
  rw [(spine_window _ kj).mp hkj]
  unfold criticalSiblingHasReturningExit
  rw [spine_fields, spine_start]
  rintro ⟨n, u, hu, -, -, k, hk, hneg⟩
  rcases n with _ | _ | n
  · simp at hu
    subst hu
    simp at hk
  · rw [noRetSib_gen1, Finset.mem_singleton] at hu
    subst hu
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    norm_num at hneg
  · simp [noRetSib_gen] at hu

open scoped Classical in
private theorem noRetSib_exit :
    Measure.sum (fun n => ∑ u ∈ (generation (tree noRetSib) n).filter (fun u =>
      (∀ k < u.length, position 0 noRetSib (u.take k) ∈ Set.Icc 0 1) ∧
        1 < position 0 noRetSib u), Measure.dirac u) = Measure.dirac [1] := by
  refine sum_dirac_single _ [1] 1 ?_ fun n hn => ?_
  · rw [noRetSib_gen1]
    norm_num [noRetSib, forall_lt_one, Finset.filter_singleton]
  · rcases n with _ | _ | n
    · norm_num
    · exact absurd rfl hn
    · simp [noRetSib_gen]

/-- The no-returning hypotheses give full equality and good equality for every `κ ≥ 1`, and
membership in the window event; the common full measure is the Dirac mass at `[1,2,1]`. -/
private theorem noRet_equalities :
    criticalGlobalKilledExitAddressMeasure 1 0 (spineField noRetSib) (1, 2) =
        criticalGlobalNonkilledExitAddressMeasure 1 0 (spineField noRetSib) (1, 2) ∧
      (∀ κ : ℝ, 1 ≤ κ →
        criticalGlobalGoodKilledExitAddressMeasure κ 1 0 (spineField noRetSib) (1, 2) =
          criticalGlobalGoodNonkilledExitAddressMeasure κ 1 0 (spineField noRetSib) (1, 2)) ∧
      spineField noRetSib ∈ criticalNonkilledWindowEvent 1 0 1 ∧
      criticalGlobalKilledExitAddressMeasure 1 0 (spineField noRetSib) (1, 2) =
        Measure.dirac [1, 2, 1] := by
  refine ⟨criticalSiblingExitAddressMeasure_eq_of_noReturning noRet_mem.1 noRet_mem.2,
    fun κ hκ => criticalGlobalGoodExitAddressMeasure_eq_of_noReturning hκ noRet_mem.1
      noRet_mem.2,
    criticalNoReturningExitEvent_subset_nonkilledWindowEvent 1 0 1 noRet_mem.1, ?_⟩
  unfold criticalGlobalKilledExitAddressMeasure highBarrierExitAddressMeasure
  rw [spine_fields, spine_start]
  rw [noRetSib_exit, map_dirac_append]
  simp [spineField]

/-! ## Inactive coordinates and the root-Dirac convention -/

/-- Child `3` of the root is absent: the coordinate is inactive, carries the empty field and
starts at `0`, below `L = 1`, so both exit-address measures vanish. -/
private theorem inactive_below :
    ¬criticalOffSpineSibling (criticalStoppedSpineData 1 0 (spineField noRetSib)) (0, 3) ∧
      criticalOffSpineFields 1 0 (spineField noRetSib) (0, 3) = criticalEmptyField ∧
      criticalOffSpineStart 0 (spineField noRetSib) (0, 3) = 0 ∧
      criticalGlobalKilledExitAddressMeasure 1 0 (spineField noRetSib) (0, 3) = 0 ∧
      criticalGlobalNonkilledExitAddressMeasure 1 0 (spineField noRetSib) (0, 3) = 0 := by
  have hn : ¬criticalOffSpineSibling (criticalStoppedSpineData 1 0 (spineField noRetSib))
      (0, 3) := by
    unfold criticalOffSpineSibling criticalStoppedSpineData
    simp only [spine_time]
    norm_num [spineField, restrictActive_count]
  have hf : criticalOffSpineFields 1 0 (spineField noRetSib) (0, 3) = criticalEmptyField := by
    simp [criticalOffSpineFields, hn]
  have hs : criticalOffSpineStart 0 (spineField noRetSib) (0, 3) = 0 := by
    simp [criticalOffSpineStart, spineField]
  refine ⟨hn, hf, hs, ?_, ?_⟩
  · unfold criticalGlobalKilledExitAddressMeasure
    rw [hf, hs, emptyField_eq, leafF_exit]
    norm_num
  · unfold criticalGlobalNonkilledExitAddressMeasure
    rw [hf, hs, emptyField_eq, leafF_nonkilled_exit]
    norm_num

/-- The marked child `(1,1)` is not a sibling: the coordinate is inactive and carries the empty
field, but its totalized start `2` lies above `L = 1`, so even the empty field has a root Dirac
at the global address `[1,1]`. -/
private theorem inactive_above :
    ¬criticalOffSpineSibling (criticalStoppedSpineData 1 0 (spineField noRetSib)) (1, 1) ∧
      criticalOffSpineFields 1 0 (spineField noRetSib) (1, 1) = criticalEmptyField ∧
      criticalOffSpineStart 0 (spineField noRetSib) (1, 1) = 2 ∧
      criticalGlobalKilledExitAddressMeasure 1 0 (spineField noRetSib) (1, 1) =
        Measure.dirac [1, 1] ∧
      criticalGlobalNonkilledExitAddressMeasure 1 0 (spineField noRetSib) (1, 1) =
        Measure.dirac [1, 1] := by
  have hn : ¬criticalOffSpineSibling (criticalStoppedSpineData 1 0 (spineField noRetSib))
      (1, 1) := by
    unfold criticalOffSpineSibling criticalStoppedSpineData
    simp only [spine_time]
    norm_num [spineField]
  have hf : criticalOffSpineFields 1 0 (spineField noRetSib) (1, 1) = criticalEmptyField := by
    simp [criticalOffSpineFields, hn]
  have hs : criticalOffSpineStart 0 (spineField noRetSib) (1, 1) = 2 := by
    norm_num [criticalOffSpineStart, spineField, rootKids, depthOne]
  refine ⟨hn, hf, hs, ?_, ?_⟩
  · unfold criticalGlobalKilledExitAddressMeasure
    rw [hf, hs, emptyField_eq, leafF_exit, ite_eq_left (by norm_num : (1 : ℝ) < 2),
      map_dirac_append]
    simp [spineField]
  · unfold criticalGlobalNonkilledExitAddressMeasure
    rw [hf, hs, emptyField_eq, leafF_nonkilled_exit, ite_eq_left (by norm_num : (1 : ℝ) < 2),
      map_dirac_append]
    simp [spineField]

/-! ## Empty and one-child litters, absent marked edges and presence guards -/

/-- An empty root litter whose junk displacement would send the absent marked child to `5`. -/
private def absField : CriticalMarkedField :=
  (node (0, fun i => if i = 0 then 5 else 7) fun _ => leafF, fun _ => 1)

/-- A one-child root litter: the marked child is present at `5`; coordinate `1` is junk. -/
private def oneField : CriticalMarkedField :=
  (node (1, fun i => if i = 0 then 5 else 7) fun _ => leafF, fun _ => 1)

private theorem abs_time : criticalUpperSpineTime 1 0 absField = 1 :=
  upperTime_eq (by norm_num [criticalMarkedPosition, absField]) fun n hn => by
    interval_cases n
    norm_num [criticalMarkedPosition, absField]

private theorem one_time : criticalUpperSpineTime 1 0 oneField = 1 :=
  upperTime_eq (by norm_num [criticalMarkedPosition, oneField]) fun n hn => by
    interval_cases n
    norm_num [criticalMarkedPosition, oneField]

/-- The absent marked edge: the totalized marked position reads the junk coordinate `5`, the
stopped litter is `restrictActive` of the empty litter, there is no sibling, and without the
presence guard the stopped reconstruction `0` differs from the marked position. -/
private theorem absent_marked_edge :
    ¬Present (tree absField.1) (criticalSpineAddress absField.2 1) ∧
      criticalMarkedPosition 0 absField 1 = 5 ∧
      (criticalStoppedSpineData 1 0 absField).2.2 0 = Sum.inl (0, fun _ => 0) ∧
      (∀ kj, ¬criticalOffSpineSibling (criticalStoppedSpineData 1 0 absField) kj) ∧
      criticalStoppedMarkedPosition 0 (criticalStoppedSpineData 1 0 absField) 1 ≠
        criticalMarkedPosition 0 absField 1 := by
  have hr : restrictActive (absField.1 []) = (0, fun _ => 0) := by
    simp [absField, restrictActive, ofActive]
  refine ⟨?_, ?_, ?_, fun kj hkj => ?_, ?_⟩
  · simp [absField, degree_tree]
  · norm_num [criticalMarkedPosition, absField]
  · simp [criticalStoppedSpineData, abs_time, hr]
  · obtain ⟨k, j⟩ := kj
    unfold criticalOffSpineSibling criticalStoppedSpineData at hkj
    simp only [abs_time] at hkj
    obtain ⟨hk, hj, -, hle⟩ := hkj
    have hk0 : k = 0 := by omega
    subst hk0
    simp [hr] at hle
    omega
  · simp only [criticalStoppedMarkedPosition, criticalStoppedSpineData, abs_time,
      criticalSpineAddress_zero, hr]
    norm_num [criticalMarkedPosition, absField]

/-- The one-child litter: the marked child is present, `restrictActive` drops the junk
coordinate, there is no sibling, and the guarded reconstruction recovers the position `5`. -/
private theorem one_child_litter :
    Present (tree oneField.1) (criticalSpineAddress oneField.2 1) ∧
      (criticalStoppedSpineData 1 0 oneField).2.2 0 =
        Sum.inl (1, fun i => if i = 0 then 5 else 0) ∧
      (∀ kj, ¬criticalOffSpineSibling (criticalStoppedSpineData 1 0 oneField) kj) ∧
      criticalStoppedMarkedPosition 0 (criticalStoppedSpineData 1 0 oneField) 1 = 5 := by
  have hr : restrictActive (oneField.1 []) = (1, fun i => if i = 0 then 5 else 0) := by
    simp only [oneField, node_nil, restrictActive, ofActive, active]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  have hpres : ∀ k ≤ 1, Present (tree oneField.1) (criticalSpineAddress oneField.2 k) := by
    intro k hk
    interval_cases k <;> simp [oneField, degree_tree]
  refine ⟨hpres 1 le_rfl, ?_, fun kj hkj => ?_, ?_⟩
  · simp [criticalStoppedSpineData, one_time, hr]
  · obtain ⟨k, j⟩ := kj
    unfold criticalOffSpineSibling criticalStoppedSpineData at hkj
    simp only [one_time] at hkj
    obtain ⟨hk, hj, hne, hle⟩ := hkj
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [criticalSpineAddress_zero, hr, ite_true, zero_lt_one] at hle
    simp [oneField] at hne
    omega
  · rw [criticalStoppedMarkedPosition_eq oneField (by rw [one_time]) hpres]
    norm_num [criticalMarkedPosition, oneField]

/-- In the product coding, an inactive stopped coordinate carries the activity bit `false`,
and a litter with this bit has no sibling even when its count is positive. -/
private theorem inactive_bit :
    criticalEncodeObservedReproduction (Sum.inr ()) = ((0, fun _ => 0), false) ∧
      ¬criticalReverseWindowOffSpineSibling (1, fun _ => 1, fun _ => ((2, fun _ => 0), false))
        (0, 2) := by
  refine ⟨rfl, ?_⟩
  simp [criticalReverseWindowOffSpineSibling]

/-! ## Window-local goodness -/

/-- Stopped data with exit time two and marked child `1`; the litter `r0` sits at the edge
before the retained window `K = 1`, and the retained edge has a single child. -/
private def wlLitters (r0 : Reproduction) : ℕ → Reproduction × Bool
  | 0 => (r0, true)
  | _ + 1 => ((1, fun _ => 0), true)

private def wlData (r0 : Reproduction) : CriticalReverseWindowStoppedData :=
  (2, fun _ => 1, wlLitters r0)

/-- A bad early litter with two siblings at displacement `10`, and a harmless one. -/
private def badLitter : Reproduction := (3, fun _ => 10)
private def goodLitter : Reproduction := (1, fun _ => 0)

private def wlWindow (r0 : Reproduction) : CriticalReverseWindowData :=
  (wlData r0, (fun _ => leafF, fun _ => 0))

private theorem leafF_good_nonkilled (κ : ℝ) :
    nonkilledHighBarrierGoodExitAddressMeasure κ 1 0 leafF = 0 := by
  unfold nonkilledHighBarrierGoodExitAddressMeasure
  refine sum_dirac_empty _ fun n => ?_
  cases n with
  | zero => norm_num
  | succ n => simp [leafF_generation]

private theorem wl_rootGood (r0 : Reproduction) :
    criticalReverseWindowRootGood 1 1 (1, fun _ => 0) (wlData r0) := by
  unfold criticalReverseWindowRootGood criticalReverseWindowGoodFrom
  intro j _
  fin_cases j
  simp [criticalReverseWindowGoodEdge, wlData, wlLitters]
  positivity

private theorem wl_noSibling (r0 : Reproduction) (kj : ℕ × ℕ) :
    ¬criticalReverseWindowDataSibling 1 (wlData r0) kj := by
  obtain ⟨k, j⟩ := kj
  rintro ⟨⟨hk, hj1, hjne, -, hjle⟩, hw1, -⟩
  have hk1 : k = 1 := by simp [wlData] at hk hw1; omega
  subst hk1
  simp [wlData, wlLitters] at hjne hjle
  omega

/-- The bad litter before the window leaves the window-local good numerator unchanged: with
the bad or the harmless early litter it equals the full numerator `ofReal 1`. Once the window
`K = 2` contains the bad edge, the marked atom fails and the good numerator vanishes. -/
private theorem window_local_numerator :
    criticalReverseWindowRootGood 1 1 (1, fun _ => 0) (wlData badLitter) ∧
      ¬criticalReverseWindowRootGood 1 2 (1, fun _ => 0) (wlData badLitter) ∧
      criticalReverseWindowNumeratorMass (some 1) 1 1 (fun _ => 1) (1, fun _ => 0)
          (wlWindow badLitter) = ENNReal.ofReal 1 ∧
      criticalReverseWindowNumeratorMass (some 1) 1 1 (fun _ => 1) (1, fun _ => 0)
          (wlWindow goodLitter) = ENNReal.ofReal 1 ∧
      criticalReverseWindowNumeratorMass none 1 1 (fun _ => 1) (1, fun _ => 0)
          (wlWindow badLitter) = ENNReal.ofReal 1 ∧
      criticalReverseWindowNumeratorMass (some 1) 1 2 (fun _ => 1) (1, fun _ => 0)
          (wlWindow badLitter) = 0 := by
  have hbad : ¬criticalReverseWindowRootGood 1 2 (1, fun _ => 0) (wlData badLitter) := by
    unfold criticalReverseWindowRootGood criticalReverseWindowGoodFrom
    intro h
    have h1 := h 1 (Nat.zero_le _)
    simp only [criticalReverseWindowGoodEdge] at h1
    rw [goodSum_eq] at h1
    simp [wlData, wlLitters, badLitter, Finset.sum_range_succ] at h1
    have he : Real.exp (-criticalBinaryTilt / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [rho_pos])
    nlinarith [Real.exp_pos (criticalBinaryTilt * 10)]
  have hnum (r0 : Reproduction) (κ : Option ℝ) (hκ : κ = none ∨ κ = some 1) :
      criticalReverseWindowNumeratorMass κ 1 1 (fun _ => 1) (1, fun _ => 0) (wlWindow r0) =
        ENNReal.ofReal 1 := by
    unfold criticalReverseWindowNumeratorMass
    rcases hκ with rfl | rfl
    · simp [wlWindow, wl_noSibling]
    · simp [wlWindow, wl_noSibling, wl_rootGood]
  refine ⟨wl_rootGood _, hbad, hnum _ _ (Or.inr rfl), hnum _ _ (Or.inr rfl),
    hnum _ _ (Or.inl rfl), ?_⟩
  unfold criticalReverseWindowNumeratorMass
  rw [ENNReal.tsum_eq_zero.mpr fun kj => ?_]
  · simp [wlWindow, hbad]
  · dsimp only
    split_ifs <;> simp [wlWindow, nonkilledHighBarrierGoodOvershootMeasure, leafF_good_nonkilled]

/-! ## Goodness at a sibling's birth edge -/

/-- One retained edge: the marked child `1` at displacement `10`, the sibling `2` at `0`. -/
private def sbData : CriticalReverseWindowStoppedData :=
  (1, fun _ => 1, fun _ => ((2, fun i => if i = 0 then 10 else 0), true))

/-- Excluding the marked child passes (the root test sees only the sibling at `0`), while
excluding the sibling child fails (the sibling test sees the marked child at `10`). -/
private theorem sibling_birth_edge :
    criticalReverseWindowDataSibling 1 sbData (0, 2) ∧
      criticalReverseWindowRootGood 2 1 (9, fun _ => 10) sbData ∧
      ¬criticalReverseWindowSiblingGood 2 1 (9, fun _ => 10) sbData (0, 2) := by
  have hρ := rho_bounds
  have hb : Real.exp (Real.log 2 + criticalBinaryTilt * (10 - 9) / 2) =
      2 * Real.exp (criticalBinaryTilt / 2) := by
    rw [Real.exp_add, Real.exp_log two_pos]
    norm_num
  refine ⟨by simp [criticalReverseWindowDataSibling, criticalReverseWindowOffSpineSibling,
    sbData], ?_, ?_⟩
  · unfold criticalReverseWindowRootGood criticalReverseWindowGoodFrom
    intro j _
    fin_cases j
    dsimp only [criticalReverseWindowGoodEdge, sbData, active]
    rw [hb, Finset.sum_filter]
    simp [Fin.sum_univ_two]
    linarith [Real.one_le_exp (by linarith : 0 ≤ criticalBinaryTilt / 2)]
  · rintro ⟨h, -⟩
    have h0 := h 0 rfl
    dsimp only [criticalReverseWindowGoodEdge, sbData, active] at h0
    rw [hb, Finset.sum_filter] at h0
    simp [Fin.sum_univ_two] at h0
    have h10 : 1 + criticalBinaryTilt * 10 ≤ Real.exp (criticalBinaryTilt * 10) := by
      linarith [Real.add_one_le_exp (criticalBinaryTilt * 10)]
    linarith [exp_half_rho_lt_two]

/-! ## The ratio fixture with no sibling exit atoms -/

/-- One retained sibling `(0,2)` whose empty field starts at `1/2`, below `L = 1`. -/
private def ratioWindow : CriticalReverseWindowData :=
  ((1, fun _ => 1, fun _ => ((2, fun _ => 0), true)), (fun _ => leafF, fun _ => 1 / 2))

private theorem ratio_noAtoms (kj : ℕ × ℕ) :
    nonkilledHighBarrierOvershootMeasure 1 (ratioWindow.2.2 kj) (ratioWindow.2.1 kj) = 0 := by
  change nonkilledHighBarrierOvershootMeasure 1 (1 / 2) leafF = 0
  rw [nonkilledHighBarrierOvershootMeasure, leafF_nonkilled_exit]
  norm_num

/-- For `f = 0`, overshoot `1` and `L = 1`: `A = 1`, `B = D = exp ρ > 0`, the source domain
holds, and the two ratios are `1/(2 exp ρ)` and `1/exp ρ`. -/
private theorem ratio_values :
    criticalReverseWindowDataSibling 1 ratioWindow.1 (0, 2) ∧
      nonkilledHighBarrierOvershootMeasure 1 (ratioWindow.2.2 (0, 2))
        (ratioWindow.2.1 (0, 2)) = 0 ∧
      criticalReverseWindowNumerator none 1 1 0 (1, fun _ => 0) ratioWindow = 1 ∧
      criticalReverseWindowDenominator 1 1 (1, fun _ => 0) ratioWindow =
        Real.exp criticalBinaryTilt ∧
      criticalReverseWindowCorrection 1 1 (1, fun _ => 0) ratioWindow =
        Real.exp criticalBinaryTilt ∧
      0 < criticalReverseWindowCorrection 1 1 (1, fun _ => 0) ratioWindow ∧
      criticalReverseWindowDataOK none 1 1 0 (1, fun _ => 0) ratioWindow ∧
      criticalFiniteWindowRatio none 1 1 0 (1, fun _ => 0) ratioWindow =
        1 / (2 * Real.exp criticalBinaryTilt) ∧
      criticalInfiniteWindowRatio none 1 1 0 (1, fun _ => 0) ratioWindow =
        1 / Real.exp criticalBinaryTilt := by
  have hN : criticalReverseWindowNumeratorMass none 1 1 0 (1, fun _ => 0) ratioWindow = 0 := by
    unfold criticalReverseWindowNumeratorMass
    simp [ratio_noAtoms]
  have hB : criticalReverseWindowDenominatorMass 1 1 (1, fun _ => 0) ratioWindow =
      ENNReal.ofReal (Real.exp criticalBinaryTilt) := by
    unfold criticalReverseWindowDenominatorMass
    simp [ratio_noAtoms]
  have hD : criticalReverseWindowCorrectionMass 1 1 (1, fun _ => 0) ratioWindow =
      ENNReal.ofReal (Real.exp criticalBinaryTilt) := by
    unfold criticalReverseWindowCorrectionMass
    simp [ratio_noAtoms]
  have hA : criticalReverseWindowNumerator none 1 1 0 (1, fun _ => 0) ratioWindow = 1 := by
    simp [criticalReverseWindowNumerator, hN]
  have hBr : criticalReverseWindowDenominator 1 1 (1, fun _ => 0) ratioWindow =
      Real.exp criticalBinaryTilt := by
    rw [criticalReverseWindowDenominator, hB, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hDr : criticalReverseWindowCorrection 1 1 (1, fun _ => 0) ratioWindow =
      Real.exp criticalBinaryTilt := by
    rw [criticalReverseWindowCorrection, hD, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hok : criticalReverseWindowDataOK none 1 1 0 (1, fun _ => 0) ratioWindow :=
    ⟨one_pos, one_pos, fun _ => le_rfl, by rw [hN]; exact ENNReal.zero_ne_top,
      by rw [hB]; exact ENNReal.ofReal_ne_top⟩
  refine ⟨by simp [criticalReverseWindowDataSibling, criticalReverseWindowOffSpineSibling,
      ratioWindow], ratio_noAtoms _, hA, hBr, hDr, hDr ▸ Real.exp_pos _, hok, ?_, ?_⟩
  · rw [criticalFiniteWindowRatio, ite_eq_left hok, hA, hBr, hDr]
    ring
  · rw [criticalInfiniteWindowRatio, ite_eq_left hok, hA, hBr]

/-- The two error bounds applied to the concrete data, with the actual error `1/(2 exp ρ)`. -/
private theorem ratio_error_bounds :
    criticalReverseWindowCorrection 1 1 (1, fun _ => 0) ratioWindow ≤
        (criticalReverseWindowDenominator 1 1 (1, fun _ => 0) ratioWindow) ^ 2 /
          criticalBinaryTilt ∧
      Real.exp criticalBinaryTilt ≤ Real.exp criticalBinaryTilt ^ 2 / criticalBinaryTilt ∧
      |criticalFiniteWindowRatio none 1 1 0 (1, fun _ => 0) ratioWindow -
          criticalInfiniteWindowRatio none 1 1 0 (1, fun _ => 0) ratioWindow| ≤
        1 / (criticalBinaryTilt * 1) ∧
      |criticalFiniteWindowRatio none 1 1 0 (1, fun _ => 0) ratioWindow -
          criticalInfiniteWindowRatio none 1 1 0 (1, fun _ => 0) ratioWindow| =
        1 / (2 * Real.exp criticalBinaryTilt) := by
  obtain ⟨-, -, -, hBr, hDr, -, hok, hfin, hinf⟩ := ratio_values
  have hD := criticalReverseWindowCorrection_le 1 1 (1, fun _ => 0) ratioWindow hok
  have he := Real.exp_pos criticalBinaryTilt
  refine ⟨hD, by rwa [hBr, hDr] at hD,
    criticalReverseWindowRatioError_le none 1 one_pos 1 0 (1, fun _ => 0) ratioWindow hok, ?_⟩
  rw [hfin, hinf]
  rw [show 1 / (2 * Real.exp criticalBinaryTilt) - 1 / Real.exp criticalBinaryTilt =
    -(1 / (2 * Real.exp criticalBinaryTilt)) by field_simp; ring, abs_neg,
    abs_of_pos (by positivity)]

end BGW.BranchingRandomWalk.ReverseExitFixtures
