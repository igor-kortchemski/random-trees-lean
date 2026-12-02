/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatio

/-!
# Narrow addressed-reproduction interface checks

These ordinary-import checks cover the public equations, finite-support interface, concrete
birth and stopped-line fixtures, independence and intensity identities, the three regroupings,
the ratio bridges and the joint critical test event. Checks using private readdressing or
conditioning data remain beside that scaffolding in the source modules.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.Narrow

open BGW.LocallyFinite

variable {Ω : Type*} [MeasurableSpace Ω]


/-! ## Concrete public birth and stopped-line fixtures -/

private def zeroField : ReproductionField := fun _ => (0, fun _ => 0)

private def equalAgeField : ReproductionField := fun u =>
  if u = [] then (2, fun _ => 1) else (0, fun _ => 0)

private noncomputable def zeroModel : AddressedReproduction Unit :=
  ⟨0, fun u _ => zeroField u, 0⟩

private noncomputable def equalAgeModel : AddressedReproduction Unit :=
  ⟨0, fun u _ => equalAgeField u, 0⟩

private theorem present_zeroField_iff (u : Address) :
    Present (tree zeroField) u ↔ u = [] := by
  cases u with
  | nil => simp
  | cons j u =>
    constructor
    · intro hu
      have hj0 := hu.1
      have hj := hu.2.1
      rw [degree_tree] at hj
      simp [zeroField] at hj
      omega
    · intro h
      simp at h

private theorem present_equalAgeField_iff (u : Address) :
    Present (tree equalAgeField) u ↔ u = [] ∨ u = [1] ∨ u = [2] := by
  constructor
  · intro hu
    cases u with
    | nil => exact Or.inl rfl
    | cons j u =>
      have hj : j = 1 ∨ j = 2 := by
        have hj0 := hu.1
        have hj2 := hu.2.1
        rw [degree_tree] at hj2
        change j ≤ 2 at hj2
        omega
      have hp := hu.2.2
      have hsub : subfield equalAgeField j = zeroField := by
        funext v
        cases v <;> simp [subfield, equalAgeField, zeroField]
      rw [child_tree_eq equalAgeField (by
        rcases hj with rfl | rfl <;> norm_num [degree_tree, equalAgeField]),
        hsub, present_zeroField_iff] at hp
      subst u
      rcases hj with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · simp
    · refine ⟨by norm_num, ?_, by simp⟩
      norm_num [degree_tree, equalAgeField]
    · refine ⟨by norm_num, ?_, by simp⟩
      norm_num [degree_tree, equalAgeField]

/-- A root-only tree has exactly its root among births at time zero. -/
example : zeroModel.totalBirths 0 () = 1 := by
  let A := {u : Address | Present (zeroModel.tree ()) u ∧ zeroModel.birthTime () u ≤ 0}
  have hA : A = {[]} := by
    ext u
    change (Present (zeroModel.tree ()) u ∧ zeroModel.birthTime () u ≤ 0) ↔ u = []
    rw [zeroModel.tree_eq]
    constructor
    · exact fun hu => (present_zeroField_iff u).mp hu.1
    · rintro rfl
      exact ⟨(present_zeroField_iff []).mpr rfl, by rw [zeroModel.birthTime_eq]; norm_num⟩
  have hcount : zeroModel.totalBirths 0 () = (A.encard : ℝ≥0∞) := by
    rw [zeroModel.totalBirths_eq, ← tsum_subtype]
    exact ENNReal.tsum_set_one _
  rw [hcount, hA]
  simp

/-- Birth times distinguish the two children and the sole grandchild in an asymmetric tree. -/
example :
    let r : ReproductionField := fun u =>
      if u = [] then (2, fun i => if i = 0 then 1 else 2)
      else if u = [1] then (1, fun _ => 3) else (0, fun _ => 0)
    let M : AddressedReproduction Unit := ⟨0, fun u _ => r u, 0⟩
    position 0 r [] = 0 ∧ position 0 r [1] = 1 ∧
      position 0 r [2] = 2 ∧ position 0 r [1, 1] = 4 ∧
      M.birthTime () [] = 0 ∧ M.birthTime () [1] = 1 ∧
      M.birthTime () [2] = 2 ∧ M.birthTime () [1, 1] = 4 := by
  intro r M
  refine ⟨by norm_num [position, subfield, r], by norm_num [position, subfield, r],
    by norm_num [position, subfield, r], by norm_num [position, subfield, r], ?_, ?_, ?_, ?_⟩ <;>
    rw [M.birthTime_eq] <;> norm_num [position, subfield, r, M]

/-- The root and both simultaneous children are counted at their common birth time. -/
example : equalAgeModel.totalBirths 1 () = 3 := by
  let A := {u : Address | Present (equalAgeModel.tree ()) u ∧ equalAgeModel.birthTime () u ≤ 1}
  have hb0 : equalAgeModel.birthTime () [] = 0 := by
    rw [equalAgeModel.birthTime_eq]
    rfl
  have hb1 : equalAgeModel.birthTime () [1] = 1 := by
    rw [equalAgeModel.birthTime_eq]
    norm_num [position, subfield, equalAgeModel, equalAgeField]
  have hb2 : equalAgeModel.birthTime () [2] = 1 := by
    rw [equalAgeModel.birthTime_eq]
    norm_num [position, subfield, equalAgeModel, equalAgeField]
  have hA : A = {[], [1], [2]} := by
    ext u
    change (Present (equalAgeModel.tree ()) u ∧ equalAgeModel.birthTime () u ≤ 1) ↔
      u = [] ∨ u = [1] ∨ u = [2]
    rw [equalAgeModel.tree_eq]
    constructor
    · intro hu
      rcases (present_equalAgeField_iff u).mp hu.1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨(present_equalAgeField_iff []).mpr (Or.inl rfl), by rw [hb0]; norm_num⟩
      · exact ⟨(present_equalAgeField_iff [1]).mpr (Or.inr (Or.inl rfl)), by rw [hb1]⟩
      · exact ⟨(present_equalAgeField_iff [2]).mpr (Or.inr (Or.inr rfl)), by rw [hb2]⟩
  have hcount : equalAgeModel.totalBirths 1 () = (A.encard : ℝ≥0∞) := by
    rw [equalAgeModel.totalBirths_eq, ← tsum_subtype]
    exact ENNReal.tsum_set_one _
  rw [hcount, hA]
  norm_num [Set.encard_insert_of_notMem]

private def singleChildField : ReproductionField := fun u =>
  if u = [] then (1, fun _ => -2) else (0, fun _ => 0)

private theorem present_singleChildField_iff (u : Address) :
    Present (tree singleChildField) u ↔ u = [] ∨ u = [1] := by
  constructor
  · intro hu
    cases u with
    | nil => exact Or.inl rfl
    | cons j u =>
      have hj : j = 1 := by
        have hj0 := hu.1
        have hj1 := hu.2.1
        rw [degree_tree] at hj1
        change j ≤ 1 at hj1
        omega
      subst j
      have hp := hu.2.2
      have hsub : subfield singleChildField 1 = zeroField := by
        funext v
        cases v <;> simp [subfield, singleChildField, zeroField]
      rw [child_tree_eq singleChildField (by norm_num [degree_tree, singleChildField]),
        hsub, present_zeroField_iff] at hp
      exact Or.inr (by rw [hp])
  · rintro (rfl | rfl)
    · simp
    · refine ⟨by norm_num, ?_, by simp⟩
      norm_num [degree_tree, singleChildField]

/-- A single strict first-descent child is the singleton target line. -/
example : criticalStoppedLine 0 singleChildField = {[1]} := by
  ext u
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hu
    rcases (present_singleChildField_iff u).mp hu.1 with rfl | rfl
    · exfalso
      norm_num [criticalStoppedLine] at hu
    · rfl
  · rintro rfl
    refine ⟨(present_singleChildField_iff [1]).mpr (Or.inr rfl), ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst k
      norm_num
    · norm_num [position, singleChildField]

private def infiniteCombField : ReproductionField :=
  fun _ => (2, fun i => if i = 0 then 0 else -2)

private def combTooth : ℕ → Address
  | 0 => [2]
  | n + 1 => 1 :: combTooth n

private theorem combTooth_length (n : ℕ) : (combTooth n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [combTooth, ih]

private theorem combTooth_present (n : ℕ) : Present (tree infiniteCombField) (combTooth n) := by
  induction n with
  | zero =>
      refine ⟨by norm_num, ?_, by simp⟩
      norm_num [degree_tree, infiniteCombField]
  | succ n ih =>
      rw [combTooth, present_cons]
      refine ⟨by norm_num, ?_, ?_⟩
      · norm_num [degree_tree, infiniteCombField]
      · rw [child_tree_eq infiniteCombField (by norm_num [degree_tree, infiniteCombField])]
        exact ih

private theorem combTooth_position (n : ℕ) : position 0 infiniteCombField (combTooth n) = -2 := by
  induction n with
  | zero => norm_num [combTooth, position, infiniteCombField]
  | succ n ih =>
      rw [combTooth, position_cons]
      change position (0 + (infiniteCombField []).2 (1 - 1)) infiniteCombField (combTooth n) = -2
      simpa [infiniteCombField] using ih

private theorem combTooth_prefix_position (n : ℕ) (k : ℕ) (hk : k < (combTooth n).length) :
    position 0 infiniteCombField ((combTooth n).take k) = 0 := by
  induction n generalizing k with
  | zero =>
      have hk0 : k = 0 := by simpa [combTooth] using hk
      subst k
      simp
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          have hk' : k < (combTooth n).length := by simpa [combTooth] using hk
          rw [combTooth, List.take_succ_cons, position_cons]
          change position (0 + (infiniteCombField []).2 (1 - 1)) infiniteCombField
            ((combTooth n).take k) = 0
          simpa [infiniteCombField] using ih k hk'

private theorem combTooth_mem (n : ℕ) : combTooth n ∈ criticalStoppedLine 0 infiniteCombField := by
  refine ⟨combTooth_present n, ?_, ?_⟩
  · intro k hk
    rw [combTooth_prefix_position n k hk]
    norm_num
  · rw [combTooth_position]
    norm_num

private theorem comb_line_infinite : (criticalStoppedLine 0 infiniteCombField).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := combTooth) _ combTooth_mem
  intro a b hab
  have hlen := congrArg List.length hab
  rw [combTooth_length, combTooth_length] at hlen
  omega

/-- The comb has infinitely many strict first descents from its root spine. -/
example : criticalStoppedLineCount 0 infiniteCombField = ⊤ := by
  have hcount : criticalStoppedLineCount 0 infiniteCombField =
      (criticalStoppedLine 0 infiniteCombField).encard := by
    rw [criticalStoppedLineCount, ← tsum_subtype]
    exact ENNReal.tsum_set_one _
  rw [hcount, ENat.toENNReal_eq_top, Set.encard_eq_top_iff]
  exact comb_line_infinite

private def deepCombField : ReproductionField := fun u =>
  if u = List.replicate u.length 1 then
    (2, fun i => if i = 0 then 0 else if u = [] then -3 else -2)
  else (0, fun _ => 0)

private theorem narrow_present_snoc (T : Tree) (u : Address) (j : ℕ) :
    Present T (u ++ [j]) ↔ Present T u ∧ 1 ≤ j ∧ j ≤ T.val u := by
  induction u generalizing T with
  | nil => simp [present_cons, degree]
  | cons i u ih =>
    simp only [List.cons_append, present_cons, ih (child T i), child_offspring]
    tauto

private theorem narrow_count_eq_degree (ω : ReproductionField) {u : Address}
    (hu : Present (tree ω) u) : (tree ω).val u = (ω u).1 := by
  induction u generalizing ω with
  | nil => rfl
  | cons j u ih =>
    have hj : 1 ≤ j ∧ j ≤ (ω []).1 := ⟨hu.1, by simpa only [degree_tree] using hu.2.1⟩
    rw [← child_offspring, child_tree_eq ω hj]
    exact ih _ (by simpa only [← child_tree_eq ω hj] using hu.2.2)

private theorem narrow_position_snoc (x : ℝ) (ω : ReproductionField) (u : Address) (j : ℕ) :
    position x ω (u ++ [j]) = position x ω u + (ω u).2 (j - 1) := by
  induction u generalizing x ω with
  | nil => simp [position]
  | cons i u ih =>
    simp only [List.cons_append, position_cons]
    rw [ih]
    rfl

private theorem deepComb_spine_succ (n : ℕ) :
    List.replicate (n + 1) 1 = List.replicate n 1 ++ [1] := by
  exact List.replicate_add n 1 1

private theorem deepComb_tooth_eq (n : ℕ) :
    combTooth n = List.replicate n 1 ++ [2] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [combTooth, List.replicate_succ, ih]

private theorem deepComb_spine_present (n : ℕ) :
    Present (tree deepCombField) (List.replicate n 1) := by
  induction n with
  | zero => exact present_nil _
  | succ n ih =>
      rw [deepComb_spine_succ, narrow_present_snoc]
      have hval : (tree deepCombField).val (List.replicate n 1) = 2 := by
        rw [narrow_count_eq_degree deepCombField ih]
        norm_num [deepCombField]
      exact ⟨ih, by norm_num, by rw [hval]; norm_num⟩

private theorem deepComb_tooth_present (n : ℕ) : Present (tree deepCombField) (combTooth n) := by
  rw [deepComb_tooth_eq, narrow_present_snoc]
  have hval : (tree deepCombField).val (List.replicate n 1) = 2 := by
    rw [narrow_count_eq_degree deepCombField (deepComb_spine_present n)]
    norm_num [deepCombField]
  exact ⟨deepComb_spine_present n, by norm_num, by rw [hval]⟩

private theorem deepComb_spine_position (n : ℕ) :
    position 0 deepCombField (List.replicate n 1) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [deepComb_spine_succ, narrow_position_snoc, ih]
      norm_num [deepCombField]

private theorem deepComb_tooth_position_succ (n : ℕ) :
    position 0 deepCombField (combTooth (n + 1)) = -2 := by
  rw [deepComb_tooth_eq, narrow_position_snoc, deepComb_spine_position]
  norm_num [deepCombField, List.replicate_succ]

private theorem deepComb_prefix_position (n k : ℕ) (hk : k < (combTooth n).length) :
    position 0 deepCombField ((combTooth n).take k) = 0 := by
  have hkn : k ≤ n := by rw [combTooth_length] at hk; omega
  have hk' : k ≤ (List.replicate n 1).length := by simpa using hkn
  have htake : (combTooth n).take k = List.replicate k 1 := by
    rw [deepComb_tooth_eq, List.take_append_of_le_length hk']
    simp [List.take_replicate, Nat.min_eq_left hkn]
  rw [htake, deepComb_spine_position]

private theorem deepComb_tooth_mem_zero (n : ℕ) :
    combTooth n ∈ criticalStoppedLine 0 deepCombField := by
  refine ⟨deepComb_tooth_present n, ?_, ?_⟩
  · intro k hk
    rw [deepComb_prefix_position n k hk]
    norm_num
  · cases n with
    | zero => norm_num [combTooth, position, deepCombField]
    | succ n => rw [deepComb_tooth_position_succ]; norm_num

private theorem present_deepCombField (u : Address) (hu : Present (tree deepCombField) u) :
    (∃ n, u = List.replicate n 1) ∨ (∃ n, u = combTooth n) := by
  induction u using List.reverseRecOn with
  | nil => exact Or.inl ⟨0, rfl⟩
  | append_singleton u j ih =>
      obtain ⟨hp, hj0, hjn⟩ := (narrow_present_snoc _ _ _).mp hu
      rcases ih hp with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have hj2 : j ≤ 2 := by
          rw [narrow_count_eq_degree deepCombField hp] at hjn
          simpa [deepCombField] using hjn
        have hj : j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl
        · exact Or.inl ⟨n + 1, (deepComb_spine_succ n).symm⟩
        · exact Or.inr ⟨n, (deepComb_tooth_eq n).symm⟩
      · have hne : combTooth n ≠ List.replicate (combTooth n).length 1 := by
          intro h
          have hm : (2 : ℕ) ∈ combTooth n := by rw [deepComb_tooth_eq]; simp
          rw [h] at hm
          simp at hm
        have hzero : (deepCombField (combTooth n)).1 = 0 := by simp [deepCombField, hne]
        rw [narrow_count_eq_degree deepCombField hp, hzero] at hjn
        omega

/-- The deeper comb has infinitely many first descents at zero. -/
example : criticalStoppedLineCount 0 deepCombField = ⊤ := by
  have hinf : (criticalStoppedLine 0 deepCombField).Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := combTooth) _ deepComb_tooth_mem_zero
    intro a b hab
    have hlen := congrArg List.length hab
    rw [combTooth_length, combTooth_length] at hlen
    omega
  have hcount : criticalStoppedLineCount 0 deepCombField =
      (criticalStoppedLine 0 deepCombField).encard := by
    rw [criticalStoppedLineCount, ← tsum_subtype]
    exact ENNReal.tsum_set_one _
  rw [hcount, ENat.toENNReal_eq_top, Set.encard_eq_top_iff]
  exact hinf

/-- At position threshold `-5/2`, only the root's terminal `-3` tooth is a first descent. -/
example : criticalStoppedLine (5 / 2 : ℝ) deepCombField = {[2]} := by
  ext u
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hu
    rcases present_deepCombField u hu.1 with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exfalso
      have hp := hu.2.2
      rw [deepComb_spine_position] at hp
      norm_num at hp
    · cases n with
      | zero => rfl
      | succ n =>
          exfalso
          have hp := hu.2.2
          rw [deepComb_tooth_position_succ] at hp
          norm_num at hp
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · simpa [combTooth] using deepComb_tooth_present 0
    · intro k hk
      have hk0 : k = 0 := by simpa [combTooth] using hk
      subst k
      norm_num
    · norm_num [position, deepCombField]

example (r : Reproduction) :
    AddressedReproduction.litterMeasure r = ∑ i : Fin r.1, Measure.dirac (active r i) := by
  exact AddressedReproduction.litterMeasure_eq r

example (M : AddressedReproduction Ω) (ω : Ω) :
    M.tree ω = _root_.BGW.BranchingRandomWalk.tree (fun u => M.reproduction u ω) := by
  exact M.tree_eq ω

example (M : AddressedReproduction Ω) (ω : Ω) (u : Address) :
    M.birthTime ω u =
      _root_.BGW.BranchingRandomWalk.position 0 (fun v => M.reproduction v ω) u := by
  exact M.birthTime_eq ω u

example (M : AddressedReproduction Ω) (t : ℝ) (ω : Ω) :
    M.totalBirths t ω = ∑' u : Address,
      {u : Address | Present (M.tree ω) u ∧ M.birthTime ω u ≤ t}.indicator
        (fun _ => (1 : ℝ≥0∞)) u := by
  exact M.totalBirths_eq t ω

/-- The unit-age one-child chain survives although every finite-time birth count is finite. -/
example :
    let M : AddressedReproduction Unit :=
      ⟨0, fun _ _ => (1, fun _ => 1), 0⟩
    () ∈ M.survival ∧ ∀ t : ℝ, M.totalBirths t () ≠ ⊤ := by
  classical
  let M : AddressedReproduction Unit := ⟨0, fun _ _ => (1, fun _ => 1), 0⟩
  change () ∈ M.survival ∧ ∀ t : ℝ, M.totalBirths t () ≠ ⊤
  have hdegree : (M.tree ()).val [] = 1 := by
    rw [M.tree_eq]
    rfl
  have hchild : child (M.tree ()) 1 = M.tree () := by
    have hj : 1 ≤ (1 : ℕ) ∧ 1 ≤ (M.reproduction [] ()).1 := by simp [M]
    rw [M.tree_eq, child_tree_eq _ hj]
    exact congrArg _root_.BGW.BranchingRandomWalk.tree rfl
  have hpresent (k : ℕ) : Present (M.tree ()) (List.replicate k 1) := by
    induction k with
    | zero => exact present_nil _
    | succ k ih =>
      rw [List.replicate_succ, present_cons]
      exact ⟨le_rfl, by simp [degree, hdegree], by rwa [hchild]⟩
  have hrepresented (u : Address) : Present (M.tree ()) u →
      ∃ k : ℕ, u = List.replicate k 1 := by
    induction u with
    | nil => exact fun _ => ⟨0, rfl⟩
    | cons j u ih =>
      intro hu
      have hj : j = 1 := by
        have hj0 := hu.1
        have hj1 := hu.2.1
        change j ≤ (M.tree ()).val [] at hj1
        rw [hdegree] at hj1
        omega
      subst j
      have hp : Present (M.tree ()) u := by
        have hp' := hu.2.2
        rwa [hchild] at hp'
      obtain ⟨k, hk⟩ := ih hp
      exact ⟨k + 1, by simp [List.replicate_succ, hk]⟩
  have hpos (k : ℕ) (x : ℝ) :
      _root_.BGW.BranchingRandomWalk.position x (fun u => M.reproduction u ())
        (List.replicate k 1) = x + k := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, position]
      change _root_.BGW.BranchingRandomWalk.position (x + 1)
        (fun u => M.reproduction u ()) (List.replicate k 1) = x + (k + 1 : ℕ)
      rw [ih (x + 1)]
      push_cast
      ring
  have hbirth (k : ℕ) : M.birthTime () (List.replicate k 1) = k := by
    rw [M.birthTime_eq]
    simpa using hpos k 0
  have hcount (t : ℝ) : M.totalBirths t () =
      ({u : Address | Present (M.tree ()) u ∧ M.birthTime () u ≤ t}.encard : ℝ≥0∞) := by
    rw [M.totalBirths_eq, ← tsum_subtype]
    exact ENNReal.tsum_set_one _
  constructor
  · rw [AddressedReproduction.mem_survival]
    apply ENNReal.tendsto_nhds_top
    intro n
    filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht
    let f : Fin (n + 1) → Address := fun k => List.replicate k 1
    have hinj : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      simpa [f] using congrArg List.length hab
    let A : Set Address := {u | Present (M.tree ()) u ∧ M.birthTime () u ≤ t}
    have hfA : Set.range f ⊆ A := by
      rintro u ⟨k, rfl⟩
      refine ⟨hpresent k, ?_⟩
      change M.birthTime () (List.replicate k.val 1) ≤ t
      rw [hbirth]
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)).trans ht
    calc
      (n : ℝ≥0∞) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
      _ = (Set.range f).encard := by simp [hinj.encard_range]
      _ ≤ A.encard := by exact_mod_cast Set.encard_le_encard hfA
      _ = M.totalBirths t () := (hcount t).symm
  · intro t
    obtain ⟨n : ℕ, htn : t ≤ (n : ℝ)⟩ := exists_nat_ge t
    let A : Set Address := {u | Present (M.tree ()) u ∧ M.birthTime () u ≤ t}
    let B : Set Address := {u | Present (M.tree ()) u ∧ M.birthTime () u ≤ (n : ℝ)}
    let C : Set Address := ↑((Finset.range (n + 1)).image (fun k => List.replicate k 1))
    have hB : B = C := by
      ext u
      change (Present (M.tree ()) u ∧ M.birthTime () u ≤ (n : ℝ)) ↔ u ∈ C
      constructor
      · intro hu
        obtain ⟨k, rfl⟩ := hrepresented u hu.1
        have hk : k ≤ n := by
          have hkt := hu.2
          rw [hbirth] at hkt
          exact_mod_cast hkt
        simp only [C, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
        exact ⟨k, Nat.lt_succ_of_le hk, rfl⟩
      · intro hu
        simp only [C, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        refine ⟨hpresent k, ?_⟩
        rw [hbirth]
        exact_mod_cast Nat.le_of_lt_succ hk
    have hAB : A ⊆ B := by
      intro u hu
      exact ⟨hu.1, hu.2.trans htn⟩
    have hA : A.Finite := by
      apply Set.Finite.subset _ hAB
      rw [hB]
      exact Finset.finite_toSet _
    rw [hcount t]
    exact ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr hA)

/-- The finite tree consisting only of its root does not survive. -/
example :
    let M : AddressedReproduction Unit := ⟨0, fun _ _ => (0, fun _ => 0), 0⟩
    () ∉ M.survival := by
  classical
  let M : AddressedReproduction Unit := ⟨0, fun _ _ => (0, fun _ => 0), 0⟩
  change () ∉ M.survival
  intro hsurvival
  rw [AddressedReproduction.mem_survival] at hsurvival
  obtain ⟨t, ht⟩ := ((ENNReal.tendsto_nhds_top_iff_nat.mp hsurvival) 2).exists
  have hle : M.totalBirths t () ≤ 1 := by
    rw [M.totalBirths_eq]
    calc
      _ ≤ ∑' u : Address, ({[]} : Set Address).indicator (fun _ => (1 : ℝ≥0∞)) u := by
        apply ENNReal.tsum_le_tsum
        intro u
        rcases u with _ | ⟨j, u⟩
        · by_cases hb : M.birthTime () [] ≤ t <;> simp [Set.indicator, hb]
        · have hnp : ¬Present (M.tree ()) (j :: u) := by
            intro hp
            rw [M.tree_eq, present_cons] at hp
            have hj : j ≤ 0 := by simpa only [degree_tree] using hp.2.1
            omega
          simp [Set.indicator, hnp]
      _ = 1 := by simp [Set.indicator]
  exact (not_lt_of_ge hle) ((by norm_num : (1 : ℝ≥0∞) < 2).trans ht)

example (M : AddressedReproduction Ω) (χ : AddressedReproduction.Characteristic Ω) :
    M.discountedExpectation χ =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (∫ ω, χ ω [] t ∂M.law) := by
  exact M.discountedExpectation_eq χ

open scoped Classical in
example (M : AddressedReproduction Ω) (χ : AddressedReproduction.Characteristic Ω)
    (t : ℝ) (ω : Ω) :
    M.characteristicSum χ t ω =
      ∑' u : Address, if Present (M.tree ω) u then χ ω u (t - M.birthTime ω u) else 0 := by
  exact M.characteristicSum_eq χ t ω

example (M : AddressedReproduction Ω) (bound : ℝ → ℝ≥0∞)
    (hpos : M.PositiveBirths)
    (hmeas : ∀ n : ℕ, AEMeasurable (M.totalBirths (n : ℝ)) M.law)
    (hbound : ∀ t : ℝ, 0 ≤ t → (∫⁻ ω, M.totalBirths t ω ∂M.law) ≤ bound t)
    (hfinite : ∀ t : ℝ, 0 ≤ t → bound t ≠ ⊤) :
    ∀ᵐ ω ∂M.law, ∀ t : ℝ, M.totalBirths t ω ≠ ⊤ := by
  exact ae_totalBirths_ne_top_of_bound M bound hpos hmeas hbound hfinite

example (M : AddressedReproduction Ω) (χ : AddressedReproduction.Characteristic Ω)
    (t : ℝ) (ω : Ω) (hzero : ∀ u s, s < 0 → χ ω u s = 0)
    (hbirths : M.totalBirths t ω ≠ ⊤) :
    {u : Address | Present (M.tree ω) u ∧ χ ω u (t - M.birthTime ω u) ≠ 0}.Finite := by
  exact finite_characteristic_support M χ t ω hzero hbirths

/-! ## Complete public interface test -/

example
    {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law]
    (hintensity : M.HasReproductionIntensity) (hpos : M.PositiveBirths)
    (hnonlattice : M.NonLattice) (hmalthusian : M.MalthusianOne)
    (hlitter : M.intensity Set.univ ≠ ⊤) (hmean : M.PositiveFiniteDiscountedMeanAge)
    (φ ψ : AddressedReproduction.Characteristic Ω) (hφ : M.RegularCharacteristic φ)
    (hψ : M.RegularCharacteristic ψ)
    (hjoint : iIndepFun (fun u ω => (M.reproduction u ω, φ ω u, ψ ω u)) M.law)
    (hI : 0 < M.discountedExpectation ψ) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => M.characteristicSum φ t ω / M.characteristicSum ψ t ω)
        atTop (𝓝 (M.discountedExpectation φ / M.discountedExpectation ψ))  := by
  apply @ae_tendsto_characteristicSum_div_on_survival <;> assumption

example
    {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law]
    (hintensity : M.HasReproductionIntensity) (hpos : M.PositiveBirths)
    (hnonlattice : M.NonLattice) (hmalthusian : M.MalthusianOne)
    (hlitter : M.intensity Set.univ ≠ ⊤) (hmean : M.PositiveFiniteDiscountedMeanAge)
    (ψ : AddressedReproduction.Characteristic Ω) (hψ : M.RegularCharacteristic ψ)
    (hI : 0 < M.discountedExpectation ψ) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      ∀ᶠ t : ℝ in atTop, 0 < M.characteristicSum ψ t ω  := by
  apply @eventually_characteristicSum_pos_on_survival <;> assumption

example (ω : CriticalLadderSample)
    (u : Address) (t : ℝ) : 0 ≤ criticalAddressedCountCharacteristic ω u t  := by
  apply @criticalAddressedCountCharacteristic_nonneg

example (ω : CriticalLadderSample)
    (u : Address) {t : ℝ} (ht : t < 0) : criticalAddressedCountCharacteristic ω u t = 0  := by
  apply @criticalAddressedCountCharacteristic_eq_zero_of_neg; assumption

example (u : Address) :
    Measurable (fun p : CriticalLadderSample × ℝ =>
      criticalAddressedCountCharacteristic p.1 u p.2)  := by
  apply @measurable_criticalAddressedCountCharacteristic

example (ω : CriticalLadderSample)
    (u : Address) (t : ℝ) : 0 ≤ criticalAddressedExponentialCharacteristic ω u t  := by
  apply @criticalAddressedExponentialCharacteristic_nonneg

example (ω : CriticalLadderSample)
    (u : Address) {t : ℝ} (ht : t < 0) :
    criticalAddressedExponentialCharacteristic ω u t = 0  := by
  apply @criticalAddressedExponentialCharacteristic_eq_zero_of_neg; assumption

example (u : Address) :
    Measurable (fun p : CriticalLadderSample × ℝ =>
      criticalAddressedExponentialCharacteristic p.1 u p.2)  := by
  apply @measurable_criticalAddressedExponentialCharacteristic

example (ω : CriticalLadderSample)
    (u : Address) (t : ℝ) : 0 ≤ criticalAddressedRemainderCharacteristic ω u t  := by
  apply @criticalAddressedRemainderCharacteristic_nonneg

example (ω : CriticalLadderSample)
    (u : Address) {t : ℝ} (ht : t < 0) :
    criticalAddressedRemainderCharacteristic ω u t = 0  := by
  apply @criticalAddressedRemainderCharacteristic_eq_zero_of_neg; assumption

example (u : Address) :
    Measurable (fun p : CriticalLadderSample × ℝ =>
      criticalAddressedRemainderCharacteristic p.1 u p.2)  := by
  apply @measurable_criticalAddressedRemainderCharacteristic

example :
    IsProbabilityMeasure criticalLadderModel.law  := by
  apply @isProbabilityMeasure_criticalLadderModel_law

example :
    criticalLadderSampleLaw.map Prod.fst = fieldLaw sharedShiftCriticalBinaryLaw  := by
  apply @criticalLadderSampleLaw_map_fst

example
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    criticalLadderModel.totalBirths t (ω, f) =
      criticalLadderModel.totalBirths t (ω, g)  := by
  apply @criticalLadderModel_totalBirths_filler_invariant

example
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    criticalLadderModel.characteristicSum criticalAddressedCountCharacteristic t (ω, f) =
      criticalLadderModel.characteristicSum criticalAddressedCountCharacteristic t (ω, g)  := by
  apply @criticalLadderModel_countSum_filler_invariant

example
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    criticalLadderModel.characteristicSum criticalAddressedExponentialCharacteristic t (ω, f) =
      criticalLadderModel.characteristicSum
        criticalAddressedExponentialCharacteristic t (ω, g)  := by
  apply @criticalLadderModel_exponentialSum_filler_invariant

example
    (ω : ReproductionField) (f g : Address → ReproductionField) (t : ℝ) :
    criticalLadderModel.characteristicSum criticalAddressedRemainderCharacteristic t (ω, f) =
      criticalLadderModel.characteristicSum
        criticalAddressedRemainderCharacteristic t (ω, g)  := by
  apply @criticalLadderModel_remainderSum_filler_invariant

example
    (ω : ReproductionField) (f g : Address → ReproductionField) :
    (ω, f) ∈ criticalLadderModel.survival ↔ (ω, g) ∈ criticalLadderModel.survival  := by
  apply @criticalLadderModel_survival_filler_invariant

example (u : Address) :
    Measurable (criticalLadderModel.reproduction u)  := by
  apply @measurable_criticalLadderModel_reproduction

example :
    iIndepFun criticalLadderModel.reproduction criticalLadderModel.law  := by
  apply @iIndepFun_criticalLadderModel_reproduction

example :
    iIndepFun (fun u ω =>
      (criticalLadderModel.reproduction u ω, criticalAddressedCountCharacteristic ω u,
        criticalAddressedExponentialCharacteristic ω u)) criticalLadderModel.law  := by
  apply @iIndepFun_criticalLadderModel_count_exponential

example :
    iIndepFun (fun u ω =>
      (criticalLadderModel.reproduction u ω, criticalAddressedCountCharacteristic ω u,
        criticalAddressedRemainderCharacteristic ω u)) criticalLadderModel.law  := by
  apply @iIndepFun_criticalLadderModel_count_remainder

example (u : Address) :
    criticalLadderModel.law.map (criticalLadderModel.reproduction u) =
      criticalLadderModel.law.map (criticalLadderModel.reproduction [])  := by
  apply @sameLaw_criticalLadderModel_reproduction

example :
    criticalLadderModel.HasReproductionIntensity  := by
  apply @criticalLadderModel_hasReproductionIntensity

example : criticalLadderModel.PositiveBirths  := by
  apply @criticalLadderModel_positiveBirths

example : criticalLadderModel.NonLattice  := by
  apply @criticalLadderModel_nonLattice

example :
    criticalLadderModel.intensity Set.univ ≠ ⊤  := by
  apply @criticalLadderModel_finiteExpectedLitter

example : criticalLadderModel.MalthusianOne  := by
  apply @criticalLadderModel_malthusianOne

example :
    criticalLadderModel.PositiveFiniteDiscountedMeanAge  := by
  apply @criticalLadderModel_positiveFiniteDiscountedMeanAge

example :
    criticalLadderModel.RegularCharacteristic criticalAddressedCountCharacteristic  := by
  apply @criticalLadderModel_regularCharacteristic_count

example :
    criticalLadderModel.RegularCharacteristic criticalAddressedExponentialCharacteristic  := by
  apply @criticalLadderModel_regularCharacteristic_exponential

example :
    criticalLadderModel.RegularCharacteristic criticalAddressedRemainderCharacteristic  := by
  apply @criticalLadderModel_regularCharacteristic_remainder

example :
    ∀ᵐ ω ∂criticalLadderModel.law, ∀ t : ℝ,
      criticalLadderModel.totalBirths t ω ≠ ⊤  := by
  apply @ae_criticalLadder_finite_births

example :
    ∀ᵐ ω ∂criticalLadderModel.law, ω ∈ criticalLadderModel.survival  := by
  apply @ae_criticalLadder_survival

example :
    0 < criticalLadderModel.discountedExpectation criticalAddressedCountCharacteristic  := by
  apply @addressedCritical_count_discountedExpectation_pos

example :
    criticalLadderModel.discountedExpectation criticalAddressedCountCharacteristic =
      1 + Real.sqrt 2  := by
  apply @addressedCritical_count_discountedExpectation_eq

example :
    criticalLadderModel.discountedExpectation criticalAddressedExponentialCharacteristic =
      Real.sqrt 2 / 2  := by
  apply @addressedCritical_exponential_discountedExpectation_eq

example :
    criticalLadderModel.discountedExpectation criticalAddressedRemainderCharacteristic =
      1 / 2  := by
  apply @addressedCritical_remainder_discountedExpectation_eq

example :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun s : ℝ =>
        (∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
          Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) /
          (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / Real.sqrt 2))  := by
  apply @ae_addressedCritical_exponential_ratio_bridge

example :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun s : ℝ =>
        (∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
          -(criticalBinaryTilt * position 0 ω u + s) *
            Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) /
          (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / 2))  := by
  apply @ae_addressedCritical_remainder_ratio_bridge

example :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      let child : Address → Address → Prop := fun u v =>
        u <+: v ∧ u.length < v.length ∧ Present (tree ω) v ∧
          (∀ k, u.length ≤ k → k < v.length →
            position 0 ω u ≤ position 0 ω (v.take k)) ∧
          position 0 ω v < position 0 ω u
      let generation : ℕ → Set Address := fun n => Nat.rec {[]}
        (fun _ previous => {v | ∃ u ∈ previous, child u v}) n
      let finiteLocal : Prop :=
        ∀ u ∈ ⋃ n : ℕ, generation n, {v : Address | child u v}.Finite
      let sample : CriticalLadderSample := (ω, fun _ => ω)
      finiteLocal ∧
      sample ∈ criticalLadderModel.survival ∧
      (∀ t : ℝ, criticalLadderModel.totalBirths t sample ≠ ⊤) ∧
      (∀ s : ℝ, 0 ≤ s → (criticalStoppedLine (s / criticalBinaryTilt) ω).Finite ∧
        0 < criticalStoppedLineCount (s / criticalBinaryTilt) ω) ∧
      (∀ s : ℝ, 0 ≤ s →
        criticalLadderModel.characteristicSum criticalAddressedCountCharacteristic s sample =
          (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) ∧
      (∀ s : ℝ, 0 ≤ s →
        criticalLadderModel.characteristicSum criticalAddressedExponentialCharacteristic
            s sample =
          ∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
            Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) ∧
      (∀ s : ℝ, 0 ≤ s →
        criticalLadderModel.characteristicSum criticalAddressedRemainderCharacteristic
            s sample =
          ∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
            -(criticalBinaryTilt * position 0 ω u + s) *
              Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) ∧
      Tendsto (fun s : ℝ =>
        (∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
          Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) /
          (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / Real.sqrt 2)) ∧
      Tendsto (fun s : ℝ =>
        (∑' u : Address, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator (fun u =>
          -(criticalBinaryTilt * position 0 ω u + s) *
            Real.exp (criticalBinaryTilt * position 0 ω u + s)) u) /
          (criticalStoppedLineCount (s / criticalBinaryTilt) ω).toReal) atTop
        (𝓝 ((Real.sqrt 2 - 1) / 2))  := by
  apply @ae_addressedCritical_joint_acceptance_bridge

end BGW.BranchingRandomWalk.AddressedNermanRatio.Narrow
