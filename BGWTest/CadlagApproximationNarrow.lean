/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.CadlagApproximation
import BGWTest.CadlagFixture
import Mathlib.Tactic.IntervalCases

/-!
# Narrow consumer for càdlàg approximation of laminations

Checks of `PS8E_CadlagApproximation` on the shared `CadlagFixture`; the
`run_cmd` below checks that the import closure avoids the leaf-conditioning layer,
`BrownianMotion` and `KolmogorovExtension4`.
-/

open Lean Elab Command in
run_cmd do
  for m in (← getEnv).allImportedModuleNames do
    if (`BGW.StableTrees.LeafConditioning).isPrefixOf m ||
        (`BrownianMotion).isPrefixOf m || (`KolmogorovExtension4).isPrefixOf m then
      throwError "Unexpected import in the càdlàg approximation consumer: {m}"

open Set Filter Topology
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

private def third : unitInterval := ⟨1 / 3, by norm_num⟩

private def twoThirds : unitInterval := ⟨2 / 3, by norm_num⟩

private def triangleRelation : Set (unitInterval × unitInterval) :=
  {(0, twoThirds), (twoThirds, 0), (0, third), (third, 0),
    (third, twoThirds), (twoThirds, third)}

private theorem triangle_leafTimes :
    excursionLeafTime [1, -1, -1] 0 = 0 ∧
    excursionLeafTime [1, -1, -1] 1 = 0 ∧
    excursionLeafTime [1, -1, -1] 2 = third ∧
    excursionLeafTime [1, -1, -1] 3 = twoThirds := by
  repeat' apply And.intro
  all_goals apply Subtype.ext
  all_goals norm_num [coe_excursionLeafTime, excursionLeafCount, third, twoThirds, List.count]

private theorem triangle_successors :
    IsLevelSuccessor [1, -1, -1] 0 3 ∧
    IsLevelSuccessor [1, -1, -1] 1 2 ∧
    IsLevelSuccessor [1, -1, -1] 2 3 := by
  repeat' apply And.intro
  all_goals first | omega | decide

private theorem triangle_relation_eq :
    walkChordRelation [1, -1, -1] = triangleRelation := by
  ext p
  rcases triangle_leafTimes with ⟨h0, h1, h2, h3⟩
  constructor
  · rintro ⟨l, m, hlm, hm, hsucc, heq | heq⟩ <;> subst p
    all_goals
      have hm' : m ≤ 3 := hm
      have hl' : l ≤ 2 := by omega
      have hsum := hsucc.2.1
      interval_cases l <;> interval_cases m <;>
        norm_num at hlm hsum <;>
        simp [triangleRelation, h0, h1, h2, h3]
  · intro h
    rcases triangle_successors with ⟨hs03, hs12, hs23⟩
    simp only [triangleRelation, mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 3, by decide, by decide, hs03, Or.inl (by simp [h0, h3])⟩
    · exact ⟨0, 3, by decide, by decide, hs03, Or.inr (by simp [h0, h3])⟩
    · exact ⟨1, 2, by decide, by decide, hs12, Or.inl (by simp [h1, h2])⟩
    · exact ⟨1, 2, by decide, by decide, hs12, Or.inr (by simp [h1, h2])⟩
    · exact ⟨2, 3, by decide, by decide, hs23, Or.inl (by simp [h2, h3])⟩
    · exact ⟨2, 3, by decide, by decide, hs23, Or.inr (by simp [h2, h3])⟩

example : (twoThirds, (0 : unitInterval)) ∈ walkChordRelation [1, -1, -1] := by
  rw [triangle_relation_eq]
  simp [triangleRelation]

private theorem triangle_no_diagonal {s t : unitInterval}
    (h : (s, t) ∈ walkChordRelation [1, -1, -1]) : s ≠ t := by
  rw [triangle_relation_eq] at h
  simp only [triangleRelation, mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h | h | h | h
  all_goals
    injection h with h₁ h₂
    subst s
    subst t
    intro h
    have heq := congrArg Subtype.val h
    norm_num [third, twoThirds] at heq

example : ((0 : unitInterval), (0 : unitInterval)) ∉ walkChordRelation [1, -1, -1] :=
  fun h => triangle_no_diagonal h rfl

private theorem triangle_raw :
    ⋃ p ∈ walkChordRelation [1, -1, -1], chord p.1 p.2 =
      chord 0 third ∪ chord third twoThirds ∪ chord twoThirds 0 := by
  rw [triangle_relation_eq]
  have swap (s t : unitInterval) : chord s t = chord t s := by
    unfold chord
    rw [segment_symm]
  ext z
  simp only [mem_iUnion, triangleRelation, mem_insert_iff, mem_singleton_iff,
    exists_prop, mem_union]
  constructor
  · rintro ⟨p, hp, hz⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ((swap _ _) ▸ hz)
    · exact Or.inr hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inl ((swap _ _) ▸ hz))
    · exact Or.inl (Or.inr hz)
    · exact Or.inl (Or.inr ((swap _ _) ▸ hz))
  · rintro ((hz | hz) | hz)
    · exact ⟨(0, third), Or.inr (Or.inr (Or.inl rfl)), hz⟩
    · exact ⟨(third, twoThirds), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hz⟩
    · exact ⟨(twoThirds, 0), Or.inr (Or.inl rfl), hz⟩

example :
    (walkCompacts [1, -1, -1] : Set ClosedDisk) =
      chord 0 third ∪ chord third twoThirds ∪ chord twoThirds 0 := by
  rw [coe_walkCompacts, codedSet, triangle_raw, union_eq_right]
  have h0 : boundaryPoint 0 ∈ chord 0 third := left_mem_segment ℝ _ _
  intro z hz
  have h : z = boundaryPoint 0 := by
    apply Subtype.ext
    simpa [chord] using hz
  exact Or.inl (Or.inl (h.symm ▸ h0))

private def approachingZero (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 2), by
    have hpos : 0 < (n : ℝ) + 2 := by positivity
    exact ⟨by positivity, (div_le_one hpos).mpr
      (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])⟩⟩

private theorem approachingZero_tendsto :
    Tendsto approachingZero atTop (𝓝 (0 : unitInterval)) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)

private def abstractTarget : Set (unitInterval × unitInterval) :=
  {((0 : unitInterval), third), (0, 0)}

private def abstractSource (n : ℕ) : Set (unitInterval × unitInterval) :=
  {((0 : unitInterval), third), (0, approachingZero n)}

example : Tendsto (fun n => codedCompactsOfRelation (abstractSource n)) atTop
    (𝓝 (codedCompactsOfRelation abstractTarget)) := by
  apply tendsto_codedCompactsOfRelation
  · intro p hp ε hε
    rcases (show p = (0, third) ∨ p = (0, 0) by simpa [abstractTarget] using hp) with rfl | rfl
    · exact Eventually.of_forall fun n => ⟨(0, third), by simp [abstractSource], by simpa⟩
    · have h := Metric.tendsto_nhds.mp approachingZero_tendsto ε hε
      filter_upwards [h] with n hn
      exact ⟨(0, approachingZero n), by simp [abstractSource],
        max_lt (by simpa) (by rwa [dist_comm])⟩
  · rintro p ⟨φ, hφ, q, hq, hp⟩
    have hs : ∃ᶠ n in atTop, q n = (0, third) ∨ q n = (0, approachingZero (φ n)) :=
      Frequently.of_forall fun n => by simpa [abstractSource] using hq n
    rcases frequently_or_distrib.mp hs with h | h
    · obtain ⟨ψ, hψ, hqψ⟩ := extraction_of_frequently_atTop h
      have hc : Tendsto (q ∘ ψ) atTop (𝓝 ((0 : unitInterval), third)) :=
        tendsto_const_nhds.congr fun n => (hqψ n).symm
      rw [tendsto_nhds_unique (hp.comp hψ.tendsto_atTop) hc]
      simp [abstractTarget]
    · obtain ⟨ψ, hψ, hqψ⟩ := extraction_of_frequently_atTop h
      have hc : Tendsto (q ∘ ψ) atTop (𝓝 ((0 : unitInterval), (0 : unitInterval))) :=
        (tendsto_const_nhds.prodMk_nhds
          (approachingZero_tendsto.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))).congr
          fun n => (hqψ n).symm
      rw [tendsto_nhds_unique (hp.comp hψ.tendsto_atTop) hc]
      simp [abstractTarget]

-- Conditional wrapper check. The concrete examples exercise the inclusions without H0.
example (Z : D 1 ℝ) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z))
    (hclock : UniformLeafClock x)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z) :
    Tendsto (fun n => walkCompacts (x n)) atTop (𝓝 (cadlagCompacts Z)) := by
  refine tendsto_codedCompactsOfRelation _ _ ?_
    (limitRelation_walkChordRelation_subset Z x B hx hB hwalk hclock
      hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal)
  refine (approximatesRelation_walkChordRelation_jump Z x B hx hB hwalk hclock
    hZ1 hZpos hjump hbefore hlocal).mono_of_subset_closure ?_
  rw [closure_jumpCadlagChordRelation Z hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal]

/-- Concatenate blocks indexed from zero, in their index order. -/
private def blocks (f : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => blocks f n ++ f n

/-- A word made of fixed-width blocks has length equal to width times block count. -/
private theorem blocks_length {f : ℕ → List ℤ} {d : ℕ} (h : ∀ j, (f j).length = d) (n : ℕ) :
    (blocks f n).length = d * n := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => simp [blocks, ih, h, Nat.mul_succ]

/-- A prefix ending in a block consists of full blocks and a prefix of the last block. -/
private theorem take_blocks {f : ℕ → List ℤ} {d : ℕ} (h : ∀ j, (f j).length = d)
    {q n r : ℕ} (hq : q < n) (hr : r ≤ d) :
    (blocks f n).take (d * q + r) = blocks f q ++ (f q).take r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases heq : q = n
    · subst q
      rw [blocks, ← blocks_length h n, List.take_length_add_append]
    · have hqn : q < n := by omega
      rw [blocks, List.take_append_of_le_length, ih hqn]
      rw [blocks_length h]
      calc
        d * q + r ≤ d * q + d := Nat.add_le_add_left hr _
        _ = d * (q + 1) := (Nat.mul_succ _ _).symm
        _ ≤ d * n := Nat.mul_le_mul_left _ hqn

/-- The return from the first upward jump belongs to the jump chord relation. -/
private theorem firstJump_mem :
    (acceptanceOneFifth, acceptanceFortySevenFiftieths) ∈
      jumpCadlagChordRelation acceptanceCadlag := by
  refine Or.inr (Or.inl ⟨?_, isFirstReturn_acceptanceCadlag_oneFifth⟩)
  rw [pathJump, jump_acceptanceCadlag_oneFifth]
  norm_num

/-- The reversed return from the first jump also belongs to the jump chord relation. -/
private theorem firstJump_rev_mem :
    (acceptanceFortySevenFiftieths, acceptanceOneFifth) ∈
      jumpCadlagChordRelation acceptanceCadlag := by
  refine Or.inr (Or.inr ⟨?_, isFirstReturn_acceptanceCadlag_oneFifth⟩)
  rw [pathJump, jump_acceptanceCadlag_oneFifth]
  norm_num

private def jumpBlockInitial (k j : ℕ) : ℤ :=
  if j < 2 * k then 65 else if j < 5 * k then 30 else if j < 7 * k then 65 else 0

private def jumpBlockFinal (k j : ℕ) : ℤ :=
  if j + 1 = 2 * k then 90 * k
  else if j + 1 = 7 * k then 60 * k
  else if j + 1 = 10 * k then -1 else 0

private def jumpBlock (k j : ℕ) : List ℤ :=
  jumpBlockInitial k j :: (List.replicate 50 (-1) ++ [jumpBlockFinal k j])

/-- A tree word sampling the two-jump path on a ten-part grid refined by `n + 1`. -/
private def jumpWord (n : ℕ) : List ℤ := blocks (jumpBlock (n + 1)) (10 * (n + 1))

private def jumpHeight (k j : ℕ) : ℤ :=
  if j < 2 * k then 15 * j
  else if j < 5 * k then 160 * k - 20 * j
  else if j < 7 * k then 15 * j - 15 * k
  else 500 * k - 50 * j

private theorem jumpWord_length (n : ℕ) : (jumpWord n).length = 520 * (n + 1) := by
  rw [jumpWord, blocks_length (d := 52) (fun _ => rfl)]
  omega

private theorem jumpBlocks_sum (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ 10 * k) :
    (blocks (jumpBlock k) j).sum = jumpHeight k j - if j = 10 * k then 1 else 0 := by
  induction j with
  | zero =>
    simp [blocks, jumpHeight, show 0 < 2 * k by omega, show 0 ≠ 10 * k by omega]
  | succ j ih =>
    rw [blocks, List.sum_append, ih (by omega)]
    simp only [jumpBlock, List.sum_cons, List.sum_append, List.sum_replicate_int, List.sum_nil,
      add_zero, jumpBlockInitial, jumpBlockFinal, jumpHeight]
    rw [ite_eq_right (show j ≠ 10 * k by omega)]
    split_ifs <;> omega

private theorem jumpBlocks_count (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ 10 * k) :
    (blocks (jumpBlock k) j).count (-1) = 50 * j + if j = 10 * k then 1 else 0 := by
  induction j with
  | zero => simp [blocks, show 0 ≠ 10 * k by omega]
  | succ j ih =>
    simp only [blocks, List.count_append, ih (by omega), jumpBlock, List.count_cons,
      List.count_replicate_self, List.count_nil, jumpBlockInitial, jumpBlockFinal]
    split_ifs <;> simp_all <;> omega

private theorem jump_blockPrefix {k i : ℕ} (hi : i < 520 * k) :
    (blocks (jumpBlock k) (10 * k)).take i =
      blocks (jumpBlock k) (i / 52) ++ (jumpBlock k (i / 52)).take (i % 52) := by
  have h := take_blocks (f := jumpBlock k) (d := 52) (fun _ => rfl)
    (q := i / 52) (n := 10 * k) (by omega) (r := i % 52) (by omega)
  rwa [show 52 * (i / 52) + i % 52 = i by omega] at h

private theorem jump_localSum (k j r : ℕ) (hr : r < 52) :
    ((jumpBlock k j).take r).sum =
      if r = 0 then 0 else jumpBlockInitial k j - (min (r - 1) 50 : ℕ) := by
  cases r with
  | zero => rfl
  | succ r =>
    have hr' : r ≤ (List.replicate 50 (-1 : ℤ)).length := by simp; omega
    rw [jumpBlock, List.take_succ_cons, List.sum_cons, List.take_append_of_le_length hr',
      List.take_replicate, List.sum_replicate_int]
    simp [sub_eq_add_neg]

private theorem jumpWord_tree (n : ℕ) : IsTreeExcursion (jumpWord n) := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · unfold jumpWord
    generalize 10 * (n + 1) = j
    induction j with
    | zero => simp [blocks]
    | succ j ih =>
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ih z hz
      · simp only [jumpBlock, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
          List.mem_replicate] at hz
        rcases hz with rfl | ⟨_, rfl⟩ | rfl
        · unfold jumpBlockInitial
          split_ifs <;> omega
        · exact le_rfl
        · unfold jumpBlockFinal
          split_ifs <;> omega
  · rw [jumpWord, jumpBlocks_sum _ (by omega) _ le_rfl, jumpHeight]
    split_ifs <;> omega
  · rw [jumpWord_length] at hi
    rw [jumpWord, jump_blockPrefix hi, List.sum_append,
      jumpBlocks_sum _ (by omega) _ (by omega), ite_eq_right (by omega),
      jump_localSum _ _ _ (by omega)]
    have hmin : min (i % 52 - 1) 50 ≤ 50 := min_le_right _ _
    unfold jumpHeight jumpBlockInitial
    split_ifs <;> omega

private theorem jump_gridBounds (n : ℕ) (t : unitInterval) :
    let i := ⌊((jumpWord n).length : ℝ) * (t : ℝ)⌋₊
    ((i / 52 : ℕ) : ℝ) ≤ 10 * (n + 1 : ℝ) * (t : ℝ) ∧
      10 * (n + 1 : ℝ) * (t : ℝ) < ((i / 52 : ℕ) : ℝ) + 1 := by
  let i := ⌊((jumpWord n).length : ℝ) * (t : ℝ)⌋₊
  change ((i / 52 : ℕ) : ℝ) ≤ 10 * (n + 1 : ℝ) * (t : ℝ) ∧
    10 * (n + 1 : ℝ) * (t : ℝ) < ((i / 52 : ℕ) : ℝ) + 1
  have hlo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (jumpWord n).length) t.property.1)
  have hhi := Nat.lt_floor_add_one ((jumpWord n).length * (t : ℝ))
  have h₁ : (52 : ℝ) * ((i / 52 : ℕ) : ℝ) ≤ i := by
    exact_mod_cast (show 52 * (i / 52) ≤ i by omega)
  have h₂ : (i : ℝ) ≤ 52 * ((i / 52 : ℕ) : ℝ) + 51 := by
    exact_mod_cast (show i ≤ 52 * (i / 52) + 51 by omega)
  change (i : ℝ) ≤ _ at hlo
  change _ < (i : ℝ) + 1 at hhi
  rw [jumpWord_length] at hlo hhi
  push_cast at hlo hhi
  exact ⟨by linarith, by linarith⟩

private theorem jumpHeightNear (k j : ℕ) (hk : 0 < k) (t : unitInterval)
    (h₁ : (j : ℝ) ≤ 10 * (k : ℝ) * (t : ℝ))
    (h₂ : 10 * (k : ℝ) * (t : ℝ) < (j : ℝ) + 1) :
    |(jumpHeight k j : ℝ) - 60 * (k : ℝ) * acceptanceCadlag t| ≤ 50 := by
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlt (a : ℕ) (ha : j < a * k) : (t : ℝ) < (a : ℝ) / 10 := by
    have haj : (j : ℝ) + 1 ≤ a * (k : ℝ) := by exact_mod_cast (show j + 1 ≤ a * k from ha)
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hkR.le]
  have hge (a : ℕ) (ha : a * k ≤ j) : (a : ℝ) / 10 ≤ (t : ℝ) := by
    have haj : (a : ℝ) * k ≤ j := by exact_mod_cast ha
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left h hkR]
  change |(jumpHeight k j : ℝ) - 60 * (k : ℝ) * acceptancePath t| ≤ 50
  unfold acceptancePath jumpHeight
  by_cases hj₂ : j < 2 * k
  · have ht := hlt 2 hj₂
    simp only [hj₂, show (t : ℝ) < 1 / 5 by norm_num at ht ⊢; linarith, ↓reduceIte]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have ht₂ : ¬ (t : ℝ) < 1 / 5 := by have := hge 2 (by omega); norm_num at *; linarith
    by_cases hj₅ : j < 5 * k
    · have ht₅ : (t : ℝ) ≤ 1 / 2 := by have := hlt 5 hj₅; norm_num at *; linarith
      simp only [hj₂, hj₅, ht₂, ht₅, ↓reduceIte]
      push_cast
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have ht₅ : (1 : ℝ) / 2 ≤ t := by have := hge 5 (by omega); norm_num at *; linarith
      by_cases hj₇ : j < 7 * k
      · have ht₇ : (t : ℝ) < 7 / 10 := by have := hlt 7 hj₇; norm_num at *; linarith
        simp only [hj₂, hj₅, hj₇, ht₂, ht₇, ↓reduceIte]
        split_ifs with h
        · have hEq := le_antisymm h ht₅
          rw [hEq] at h₁ h₂
          rw [hEq]
          push_cast
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · push_cast
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have ht₇ : (7 : ℝ) / 10 ≤ t := by have := hge 7 (by omega); norm_num at *; linarith
        simp only [hj₂, hj₅, hj₇, ht₂, show ¬ (t : ℝ) ≤ 1 / 2 by linarith, not_lt.mpr ht₇,
          ↓reduceIte]
        push_cast
        exact abs_le.mpr ⟨by linarith, by linarith⟩

private def jumpScale (n : ℕ) : ℝ := 60 * (n + 1)

private theorem jumpScale_pos (n : ℕ) : 0 < jumpScale n := by unfold jumpScale; positivity

private theorem jumpWord_count (n : ℕ) : (jumpWord n).count (-1) = 500 * (n + 1) + 1 := by
  rw [jumpWord, jumpBlocks_count _ (by omega) _ le_rfl, ite_eq_left rfl]
  omega

private theorem jump_index_le (n : ℕ) (t : unitInterval) :
    ⌊((jumpWord n).length : ℝ) * (t : ℝ)⌋₊ ≤ (jumpWord n).length :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg _))

private theorem jump_prefix_error (n i : ℕ) (hi : i ≤ (jumpWord n).length) :
    |((jumpWord n).take i).sum - jumpHeight (n + 1) (i / 52)| ≤ 65 := by
  rcases hi.lt_or_eq with hil | hie
  · rw [jumpWord_length] at hil
    rw [jumpWord, jump_blockPrefix hil, List.sum_append, jumpBlocks_sum _ (by omega) _ (by omega),
      ite_eq_right (by omega), sub_zero, add_sub_cancel_left, jump_localSum _ _ _ (by omega)]
    unfold jumpBlockInitial
    split_ifs <;> apply abs_le.mpr <;> omega
  · rw [hie, List.take_length, jumpWord_length, show 520 * (n + 1) / 52 = 10 * (n + 1) by omega]
    rw [(jumpWord_tree n).2.1, jumpHeight]
    split_ifs <;> apply abs_le.mpr <;> omega

private theorem tendsto_jumpWalk :
    Tendsto (fun n => stepPath (jumpWord n) (jumpScale n)) atTop (𝓝 acceptanceCadlag) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n : ℕ => 115 / (n + 1 : ℝ)) (fun _ => dist_nonneg) ?_ ?_
  · intro n
    apply (dist_le_iSup_dist _ _).trans
    apply ciSup_le
    intro t
    let i := ⌊((jumpWord n).length : ℝ) * (t : ℝ)⌋₊
    let p : ℝ := ((jumpWord n).take i).sum
    let h : ℝ := jumpHeight (n + 1) (i / 52)
    have hp : |p - h| ≤ 65 := by
      dsimp only [p, h]
      exact_mod_cast jump_prefix_error n i (jump_index_le n t)
    have ha := (jump_gridBounds n t).1
    have hb := (jump_gridBounds n t).2
    have hh : |h - jumpScale n * acceptanceCadlag t| ≤ 50 := by
      unfold jumpScale
      simpa only [Nat.cast_add, Nat.cast_one] using jumpHeightNear (n + 1) (i / 52) (by omega)
        t (by simpa only [Nat.cast_add, Nat.cast_one] using ha)
        (by simpa only [Nat.cast_add, Nat.cast_one] using hb)
    change |p / jumpScale n - acceptanceCadlag t| ≤ 115 / (n + 1 : ℝ)
    have hp' : |p - jumpScale n * acceptanceCadlag t| ≤ 115 := by
      calc
        _ ≤ |p - h| + |h - jumpScale n * acceptanceCadlag t| := abs_sub_le p h _
        _ ≤ 65 + 50 := add_le_add hp hh
        _ = 115 := by norm_num
    have hdiff : p / jumpScale n - acceptanceCadlag t =
        (p - jumpScale n * acceptanceCadlag t) / jumpScale n := by
      rw [sub_div, mul_div_cancel_left₀ _ (jumpScale_pos n).ne']
    rw [hdiff, abs_div, abs_of_pos (jumpScale_pos n)]
    have hden : (n + 1 : ℝ) ≤ jumpScale n := by
      unfold jumpScale
      linarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    exact (div_le_div_of_nonneg_right hp' (jumpScale_pos n).le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
  · simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (115 : ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem jumpClock : UniformLeafClock jumpWord := by
  refine squeeze_zero (g := fun n : ℕ => 54 / (n + 1 : ℝ))
    (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) ?_ ?_
  · intro n
    apply ciSup_le
    intro t
    let i := ⌊((jumpWord n).length : ℝ) * (t : ℝ)⌋₊
    let q := i / 52
    have hcount : 50 * q ≤ excursionLeafCount (jumpWord n) i ∧
        excursionLeafCount (jumpWord n) i ≤ 50 * q + 52 := by
      rcases (jump_index_le n t).lt_or_eq with hi | hi
      · change i < (jumpWord n).length at hi
        rw [jumpWord_length] at hi
        rw [excursionLeafCount, jumpWord, jump_blockPrefix hi, List.count_append,
          jumpBlocks_count _ (by omega) _ (by omega), ite_eq_right (by omega)]
        have ha := List.count_le_length (a := (-1 : ℤ)) (l := (jumpBlock (n + 1) q).take (i % 52))
        have hb := List.length_take_le (i % 52) (jumpBlock (n + 1) q)
        have hc : i % 52 < 52 := Nat.mod_lt _ (by decide)
        dsimp only [q] at ha hb ⊢
        omega
      · change i = (jumpWord n).length at hi
        rw [excursionLeafCount, hi, List.take_length, jumpWord_count]
        have hq : q = 10 * (n + 1) := by dsimp [q]; rw [hi, jumpWord_length]; omega
        omega
    have hlo : (50 : ℝ) * q ≤ (excursionLeafCount (jumpWord n) i : ℝ) := by
      exact_mod_cast hcount.1
    have hhi : (excursionLeafCount (jumpWord n) i : ℝ) ≤ 50 * q + 52 := by
      exact_mod_cast hcount.2
    have hgrid := jump_gridBounds n t
    rw [coe_excursionLeafTime, jumpWord_count]
    push_cast
    let den : ℝ := 500 * (n + 1 : ℝ) + 1 + 1
    have hd : 0 < den := by dsimp [den]; positivity
    let u := (excursionLeafCount (jumpWord n) i : ℝ)
    change |u / den - (t : ℝ)| ≤ 54 / (n + 1 : ℝ)
    have heq : u / den - (t : ℝ) = (u - (t : ℝ) * den) / den := by
      rw [sub_div, mul_div_cancel_right₀ _ hd.ne']
    rw [heq, abs_div, abs_of_pos hd]
    have h : |u - (t : ℝ) * den| ≤ 54 := abs_le.mpr
      ⟨by dsimp [u, den]; linarith [hgrid.2, t.property.2],
        by dsimp [u, den]; linarith [hgrid.1, t.property.1]⟩
    have hden : (n + 1 : ℝ) ≤ den := by
      dsimp [den]
      linarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    exact (div_le_div_of_nonneg_right h hd.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
  · simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (54 : ℝ)).comp (tendsto_add_atTop_nat 1)

/-- The explicitly sampled two-jump excursion has its first jump chord approximated. -/
private theorem firstJump_approximated (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ q ∈ walkChordRelation (jumpWord n),
      dist (acceptanceOneFifth, acceptanceFortySevenFiftieths) q < ε :=
  approximatesRelation_walkChordRelation_jump acceptanceCadlag jumpWord jumpScale
    jumpWord_tree jumpScale_pos tendsto_jumpWalk jumpClock
    acceptanceCadlag_one acceptanceCadlag_pos leftLim_le_acceptanceCadlag
    dropsBeforePositiveJump_acceptanceCadlag jumpsBeforeLocalMinimum_acceptanceCadlag
    _ firstJump_mem ε hε

example : (acceptanceOneFifth, acceptanceFortySevenFiftieths) ∈
    cadlagChordRelation acceptanceCadlag :=
  jumpCadlagChordRelation_subset _ firstJump_mem

example : (acceptanceFortySevenFiftieths, acceptanceOneFifth) ∈
    jumpCadlagChordRelation acceptanceCadlag :=
  firstJump_rev_mem

example : (acceptanceFortySevenFiftieths, acceptanceOneFifth) ∈
    cadlagChordRelation acceptanceCadlag :=
  jumpCadlagChordRelation_subset _ firstJump_rev_mem

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ q ∈ walkChordRelation (jumpWord n),
      dist (acceptanceOneFifth, acceptanceFortySevenFiftieths) q < ε :=
  firstJump_approximated ε hε

private def tentBlock (k j : ℕ) : List ℤ := [if j < k then 3 else 1, -1, -1]

private def tentWord (n : ℕ) : List ℤ := blocks (tentBlock (n + 1)) (2 * (n + 1)) ++ [-1]

private theorem tentWord_length (n : ℕ) : (tentWord n).length = 6 * (n + 1) + 1 := by
  simp [tentWord, blocks_length (f := tentBlock (n + 1)) (d := 3) (fun _ => rfl)]
  omega

private theorem tentBlock_sum (k : ℕ) {j : ℕ} (hj : j ≤ 2 * k) :
    (blocks (tentBlock k) j).sum = (k : ℤ) - |(j : ℤ) - k| := by
  induction j with
  | zero => simp [blocks, abs_of_nonpos (show -(k : ℤ) ≤ 0 by omega)]
  | succ j ih =>
    have h := ih (by omega)
    simp only [blocks, List.sum_append, h, tentBlock, List.sum_cons, List.sum_nil]
    split_ifs with h
    · rw [abs_of_nonpos (by omega : ((j + 1 : ℕ) : ℤ) - k ≤ 0),
        abs_of_nonpos (by omega : (j : ℤ) - k ≤ 0)]
      omega
    · rw [abs_of_nonneg (by omega : 0 ≤ ((j + 1 : ℕ) : ℤ) - k),
        abs_of_nonneg (by omega : 0 ≤ (j : ℤ) - k)]
      omega

private theorem tentBlocks_terminal_sum (k : ℕ) : (blocks (tentBlock k) (2 * k)).sum = 0 := by
  rw [tentBlock_sum k le_rfl]
  have h : ((2 * k : ℕ) : ℤ) - (k : ℤ) = k := by push_cast; ring
  rw [h, abs_of_nonneg (Int.natCast_nonneg k), sub_self]

private theorem tentBlocks_count (k j : ℕ) :
    (blocks (tentBlock k) j).count (-1) = 2 * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [blocks, List.count_append, ih, tentBlock]
    split_ifs <;> simp [List.count] <;> omega

private theorem tent_prefix (n i : ℕ) (hi : i < (tentWord n).length) :
    let k := n + 1
    let j := i / 3
    let r := i % 3
    (tentWord n).take i =
      blocks (tentBlock k) j ++ (tentBlock k j).take r := by
  rw [tentWord_length] at hi
  dsimp only
  have hlen := blocks_length (f := tentBlock (n + 1)) (d := 3) (fun _ => rfl) (2 * (n + 1))
  rw [tentWord, List.take_append_of_le_length (by omega)]
  rcases Nat.lt_or_eq_of_le (show i / 3 ≤ 2 * (n + 1) by omega) with hj | hj
  · have h := take_blocks (f := tentBlock (n + 1)) (d := 3) (fun _ => rfl) hj
      (r := i % 3) (by omega)
    rwa [show 3 * (i / 3) + i % 3 = i by omega] at h
  · have hi' : i = 6 * (n + 1) := by omega
    have hr : i % 3 = 0 := by omega
    rw [hj, hr, List.take_zero, List.append_nil, List.take_of_length_le (by omega)]

private theorem tent_last_prefix (n : ℕ) :
    (tentWord n).take (6 * (n + 1)) = blocks (tentBlock (n + 1)) (2 * (n + 1)) := by
  unfold tentWord
  rw [show 6 * (n + 1) = (blocks (tentBlock (n + 1)) (2 * (n + 1))).length by
    rw [blocks_length (d := 3) (fun _ => rfl)]; omega,
    List.take_append_length]

private theorem tentWord_tree (n : ℕ) : IsTreeExcursion (tentWord n) := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · intro z hz
    change z ∈ blocks (tentBlock (n + 1)) (2 * (n + 1)) ++ [-1] at hz
    have h (j : ℕ) : ∀ z ∈ blocks (tentBlock (n + 1)) j, -1 ≤ z := by
      induction j with
      | zero => simp [blocks]
      | succ j ih =>
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact ih z hz
        · simp only [tentBlock, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> (try split_ifs) <;> omega
    rcases List.mem_append.mp hz with hz | hz
    · exact h _ _ hz
    · have hz' : z = -1 := by simpa using hz
      omega
  · simp [tentWord, tentBlocks_terminal_sum]
  · have h := tent_prefix n i hi
    dsimp only at h
    rw [tentWord_length] at hi
    rw [h, List.sum_append, tentBlock_sum _ (by omega)]
    have hr : i % 3 < 3 := Nat.mod_lt _ (by decide)
    have hnonneg : 0 ≤ (↑(n + 1) : ℤ) - |(↑(i / 3) : ℤ) - ↑(n + 1)| := by
      apply sub_nonneg.mpr
      exact abs_le.mpr ⟨by omega, by omega⟩
    interval_cases i % 3 <;>
      simp only [tentBlock, List.take_zero, List.take_succ_cons, List.sum_nil, List.sum_cons] <;>
      (try split_ifs) <;> omega

private def tentFunction (t : unitInterval) : ℝ := 1 - |2 * (t : ℝ) - 1|

private theorem continuous_tentFunction : Continuous tentFunction := by
  unfold tentFunction
  fun_prop

private def tent : D 1 ℝ :=
  ⟨tentFunction, continuous_tentFunction.isCadlag⟩

private theorem tent_leftLim (t : unitInterval) : Function.leftLim tent t = tent t :=
  continuous_tentFunction.continuousAt.continuousWithinAt.leftLim_eq

private theorem tent_no_localMin {t : unitInterval} (ht : 0 < t) (ht' : t < 1) :
    ¬ IsLocalMin tent t := by
  intro hm
  by_cases h : (t : ℝ) ≤ 1 / 2
  · obtain ⟨a, ha, ha'⟩ := (nhdsLT_basis_of_exists_lt ⟨0, ht⟩).mem_iff.mp
      (hm.filter_mono nhdsWithin_le_nhds)
    obtain ⟨r, har, hrt⟩ := exists_between ha
    have hb : (r : ℝ) < t := hrt
    have hval := ha' (show r ∈ Ioo a t from ⟨har, hrt⟩)
    change tentFunction t ≤ tentFunction r at hval
    unfold tentFunction at hval
    rw [abs_of_nonpos (by linarith : 2 * (t : ℝ) - 1 ≤ 0),
      abs_of_nonpos (by linarith : 2 * (r : ℝ) - 1 ≤ 0)] at hval
    linarith
  · obtain ⟨a, ha, ha'⟩ := (nhdsGT_basis_of_exists_gt ⟨1, ht'⟩).mem_iff.mp
      (hm.filter_mono nhdsWithin_le_nhds)
    obtain ⟨r, htr, hra⟩ := exists_between ha
    have hb : (t : ℝ) < r := htr
    have hval := ha' (show r ∈ Ioo t a from ⟨htr, hra⟩)
    change tentFunction t ≤ tentFunction r at hval
    unfold tentFunction at hval
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (t : ℝ) - 1),
      abs_of_nonneg (by linarith : 0 ≤ 2 * (r : ℝ) - 1)] at hval
    linarith

private theorem tent_minima : DistinctIntervalMinima tent := by
  intro s t _ a b ha hZa _ _
  exfalso
  apply tent_no_localMin (bot_le.trans_lt ha.1) (ha.2.trans_le le_top)
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with r hr
  rw [hZa]
  exact cadlagWindowInf_le _ ⟨hr.1.le, hr.2.le⟩

private theorem tent_pos (t : unitInterval) (ht : 0 < t) (ht' : t < 1) : 0 < tent t := by
  change 0 < 1 - |2 * (t : ℝ) - 1|
  have hl : 0 < (t : ℝ) := ht
  have hr : (t : ℝ) < 1 := ht'
  exact sub_pos.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)

private theorem abs_blockIndex (n : ℕ) (t : unitInterval) :
    let i := ⌊((tentWord n).length : ℝ) * (t : ℝ)⌋₊
    |((i / 3 : ℕ) : ℝ) - 2 * (n + 1 : ℝ) * (t : ℝ)| ≤ 2 := by
  let i := ⌊((tentWord n).length : ℝ) * (t : ℝ)⌋₊
  change |((i / 3 : ℕ) : ℝ) - 2 * (n + 1 : ℝ) * (t : ℝ)| ≤ 2
  have hfloor₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (tentWord n).length) t.property.1)
  have hfloor₂ := Nat.lt_floor_add_one ((tentWord n).length * (t : ℝ))
  have h₁ : (3 : ℝ) * ((i / 3 : ℕ) : ℝ) ≤ i := by exact_mod_cast (show 3 * (i / 3) ≤ i by omega)
  have h₂ : (i : ℝ) ≤ 3 * ((i / 3 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show i ≤ 3 * (i / 3) + 2 by omega)
  change (i : ℝ) ≤ _ at hfloor₁
  change _ < (i : ℝ) + 1 at hfloor₂
  rw [tentWord_length] at hfloor₁ hfloor₂
  push_cast at hfloor₁ hfloor₂
  exact abs_le.mpr ⟨by nlinarith [t.property.1], by nlinarith [t.property.2]⟩

private theorem tendsto_tentWalk :
    Tendsto (fun n : ℕ => stepPath (tentWord n) (n + 1)) atTop (𝓝 tent) := by
  have hbound (n : ℕ) (t : unitInterval) :
      dist (stepPath (tentWord n) (n + 1) t) (tent t) ≤ 5 / (n + 1 : ℝ) := by
    let i := ⌊((tentWord n).length : ℝ) * (t : ℝ)⌋₊
    let j := i / 3
    have hi : i ≤ (tentWord n).length := Nat.floor_le_of_le
      (by simpa using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg _))
    have hj : j ≤ 2 * (n + 1) := by rw [tentWord_length] at hi; omega
    have hprefix : |(tentWord n |>.take i |>.sum) - (blocks (tentBlock (n + 1)) j).sum| ≤ 3 := by
      rcases hi.lt_or_eq with hil | hie
      · have h := tent_prefix n i hil
        dsimp only at h
        rw [h, List.sum_append, add_sub_cancel_left]
        have hr : i % 3 < 3 := Nat.mod_lt _ (by decide)
        interval_cases i % 3 <;> simp [tentBlock] <;> split_ifs <;> norm_num
      · have hj' : j = 2 * (n + 1) := by rw [tentWord_length] at hie; dsimp [j]; omega
        rw [hj', hie, List.take_length, tentWord, List.sum_append, add_sub_cancel_left]
        decide
    have hreal : |((tentWord n |>.take i |>.sum) : ℝ) -
        ((n + 1 : ℝ) - |(j : ℝ) - (n + 1 : ℝ)|)| ≤ 3 := by
      rw [tentBlock_sum _ hj] at hprefix
      exact_mod_cast hprefix
    have hgrid : |((n + 1 : ℝ) - |(j : ℝ) - (n + 1 : ℝ)|) -
        (n + 1 : ℝ) * tent t| ≤ 2 := by
      change |_ - (n + 1 : ℝ) * (1 - |2 * (t : ℝ) - 1|)| ≤ 2
      have hk : 0 ≤ (n + 1 : ℝ) := by positivity
      have hmul : (n + 1 : ℝ) * |2 * (t : ℝ) - 1| =
          |(n + 1 : ℝ) * (2 * (t : ℝ) - 1)| := by rw [abs_mul, abs_of_nonneg hk]
      rw [mul_sub, mul_one, hmul]
      have heq : (n + 1 : ℝ) * (2 * (t : ℝ) - 1) =
          2 * (n + 1 : ℝ) * (t : ℝ) - (n + 1 : ℝ) := by ring
      rw [heq]
      rw [show ∀ a b k : ℝ, (k - a) - (k - b) = b - a by intros; ring]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
        rw [show ((2 * (n + 1 : ℝ) * (t : ℝ) - (n + 1 : ℝ)) -
            ((j : ℝ) - (n + 1 : ℝ))) = 2 * (n + 1 : ℝ) * (t : ℝ) - (j : ℝ) by ring,
          abs_sub_comm]
        exact abs_blockIndex n t)
    rw [Real.dist_eq]
    change |((tentWord n |>.take i |>.sum) : ℝ) / (n + 1) - tent t| ≤ _
    have hpos : 0 < (n + 1 : ℝ) := by positivity
    have hdiff : ((tentWord n |>.take i |>.sum) : ℝ) / (n + 1) - tent t =
        (((tentWord n |>.take i |>.sum) : ℝ) - (n + 1 : ℝ) * tent t) / (n + 1) := by
      rw [sub_div, mul_div_cancel_left₀ (tent t) hpos.ne']
    rw [hdiff, abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos]
    calc
      _ ≤ |((tentWord n |>.take i |>.sum) : ℝ) - ((n + 1 : ℝ) - |(j : ℝ) - (n + 1 : ℝ)|)| +
          |((n + 1 : ℝ) - |(j : ℝ) - (n + 1 : ℝ)|) - (n + 1 : ℝ) * tent t| :=
        abs_sub_le _ _ _
      _ ≤ 3 + 2 := add_le_add hreal hgrid
      _ = 5 := by norm_num
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n : ℕ => 5 / (n + 1 : ℝ)) (fun _ => dist_nonneg) ?_ ?_
  · intro n
    exact (dist_le_iSup_dist _ _).trans (ciSup_le (hbound n))
  · simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem tentWord_count (n : ℕ) : (tentWord n).count (-1) = 4 * (n + 1) + 1 := by
  simp [tentWord, tentBlocks_count]
  omega

private theorem tentClock : UniformLeafClock tentWord := by
  unfold UniformLeafClock
  refine squeeze_zero (g := fun n : ℕ => 8 / (n + 1 : ℝ))
    (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) ?_ ?_
  · intro n
    apply ciSup_le
    intro t
    let i := ⌊((tentWord n).length : ℝ) * (t : ℝ)⌋₊
    let j := i / 3
    have hi : i ≤ (tentWord n).length := Nat.floor_le_of_le
      (by simpa using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg _))
    have hl : 2 * j ≤ excursionLeafCount (tentWord n) i ∧
        excursionLeafCount (tentWord n) i ≤ 2 * j + 2 := by
      unfold excursionLeafCount
      rcases hi.lt_or_eq with hil | hie
      · have h := tent_prefix n i hil
        dsimp only at h
        rw [h, List.count_append, tentBlocks_count]
        have hcnt := List.count_le_length (a := (-1 : ℤ)) (l := (tentBlock (n + 1) j).take (i % 3))
        have hlen := List.length_take_le (i % 3) (tentBlock (n + 1) j)
        have hr : i % 3 < 3 := Nat.mod_lt _ (by decide)
        dsimp only [j] at hcnt hlen ⊢
        omega
      · have hj : j = 2 * (n + 1) := by rw [tentWord_length] at hie; dsimp [j]; omega
        rw [hj, hie, List.take_length, tentWord_count]
        omega
    have hlo : (2 : ℝ) * j ≤ (excursionLeafCount (tentWord n) i : ℝ) := by exact_mod_cast hl.1
    have hhi : (excursionLeafCount (tentWord n) i : ℝ) ≤ 2 * j + 2 := by exact_mod_cast hl.2
    have hg := abs_le.mp (abs_blockIndex n t)
    rw [coe_excursionLeafTime, tentWord_count]
    push_cast
    let den : ℝ := 4 * (n + 1 : ℝ) + 1 + 1
    let u := (excursionLeafCount (tentWord n) i : ℝ)
    change |u / den - (t : ℝ)| ≤ 8 / (n + 1 : ℝ)
    have hden : 0 < den := by dsimp [den]; positivity
    have hdiff : u / den - (t : ℝ) = (u - (t : ℝ) * den) / den := by
      rw [sub_div, mul_div_cancel_right₀ _ hden.ne']
    rw [hdiff, abs_div, abs_of_pos hden]
    have hub : |u - (t : ℝ) * den| ≤ 8 := by
      dsimp [u, den]
      exact abs_le.mpr ⟨by nlinarith [hg.1, t.property.2], by nlinarith [hg.2, t.property.1]⟩
    have hscale : (n + 1 : ℝ) ≤ den := by
      dsimp [den]
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact (div_le_div_of_nonneg_right hub hden.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hscale)
  · simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem tent_lastTime (n : ℕ) :
    (excursionLeafTime (tentWord n) (6 * (n + 1)) : ℝ) =
      4 * (n + 1 : ℝ) / (4 * (n + 1 : ℝ) + 2) := by
  rw [coe_excursionLeafTime, excursionLeafCount, tent_last_prefix, tentBlocks_count, tentWord_count]
  push_cast
  ring

private theorem tent_endTime (n : ℕ) :
    (excursionLeafTime (tentWord n) (tentWord n).length : ℝ) =
      (4 * (n + 1 : ℝ) + 1) / (4 * (n + 1 : ℝ) + 2) := by
  rw [coe_excursionLeafTime, excursionLeafCount, List.take_length, tentWord_count]
  push_cast
  ring

private theorem tent_limitTimes :
    Tendsto (fun n => excursionLeafTime (tentWord n) (6 * (n + 1))) atTop
        (𝓝 (1 : unitInterval)) ∧
      Tendsto (fun n => excursionLeafTime (tentWord n) (tentWord n).length) atTop
        (𝓝 (1 : unitInterval)) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ => 4 * (n + 1 : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 (hcast.const_mul_atTop (by norm_num))
  have ht (c : ℝ) : Tendsto (fun n : ℕ => 1 - c / (4 * (n + 1 : ℝ) + 2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := c)).div_atTop hden)
  constructor
  · apply tendsto_subtype_rng.mpr
    apply (ht 2).congr
    intro n
    rw [tent_lastTime]
    field_simp
    ring
  · apply tendsto_subtype_rng.mpr
    apply (ht 1).congr
    intro n
    rw [tent_endTime]
    field_simp
    ring

private theorem tent_limitPairs :
    ((1 : unitInterval), (1 : unitInterval)) ∈
      limitRelation (fun n => walkChordRelation (tentWord n)) ∧
    ((0 : unitInterval), (1 : unitInterval)) ∈
      limitRelation (fun n => walkChordRelation (tentWord n)) := by
  constructor
  · refine ⟨id, strictMono_id, fun n => (excursionLeafTime (tentWord n) (6 * (n + 1)),
      excursionLeafTime (tentWord n) (tentWord n).length), ?_,
      tent_limitTimes.1.prodMk_nhds tent_limitTimes.2⟩
    intro n
    change (_, _) ∈ walkChordRelation (tentWord n)
    refine ⟨6 * (n + 1), (tentWord n).length, by rw [tentWord_length]; omega,
      le_rfl, ?_, Or.inl rfl⟩
    refine ⟨by rw [tentWord_length]; omega, ?_, ?_⟩
    · rw [List.take_length, (tentWord_tree n).2.1, tent_last_prefix,
        tentBlocks_terminal_sum, zero_sub]
    · intro j hj hj'
      rw [tentWord_length] at hj'
      have : j = 6 * (n + 1) := by omega
      subst j
      omega
  · refine ⟨id, strictMono_id, fun n => (0, excursionLeafTime (tentWord n) (tentWord n).length),
      ?_, tendsto_const_nhds.prodMk_nhds tent_limitTimes.2⟩
    intro n
    change (_, _) ∈ walkChordRelation (tentWord n)
    refine ⟨0, (tentWord n).length, by rw [tentWord_length]; omega, le_rfl, ?_, Or.inl ?_⟩
    · refine ⟨Nat.zero_le _, by simp [(tentWord_tree n).2.1], fun j _ hj => ?_⟩
      have h := (tentWord_tree n).2.2 j hj
      simp
      omega
    · apply Prod.ext
      · change (0 : unitInterval) = excursionLeafTime (tentWord n) 0
        apply Subtype.ext
        simp [coe_excursionLeafTime, excursionLeafCount]
      · rfl

private theorem tent_dropsAfter : DropsAfterPositiveJump tent := by
  intro t _ _ h
  rw [tent_leftLim, sub_self] at h
  exact ((lt_irrefl _) h).elim

private theorem tent_dropsBefore : DropsBeforePositiveJump tent := by
  intro t _ _ h
  rw [tent_leftLim, sub_self] at h
  exact ((lt_irrefl _) h).elim

private theorem tent_jumpsBefore : JumpsBeforeLocalMinimum tent :=
  fun _ ht ht' hm => (tent_no_localMin ht ht' hm).elim

example : ((1 : unitInterval), (1 : unitInterval)) ∈ cadlagChordRelation tent ∧
    ((0 : unitInterval), (1 : unitInterval)) ∈ cadlagChordRelation tent := by
  have h := limitRelation_walkChordRelation_subset tent tentWord (fun n => n + 1)
    tentWord_tree (fun _ => by positivity) tendsto_tentWalk tentClock
    (by norm_num [tent, tentFunction]) (by norm_num [tent, tentFunction]) tent_pos
    (fun t => (tent_leftLim t).le) tent_minima tent_dropsAfter tent_dropsBefore tent_jumpsBefore
  exact ⟨h tent_limitPairs.1, h tent_limitPairs.2⟩

private theorem tent_jump_relation :
    jumpCadlagChordRelation tent = {p | p.1 = p.2} := by
  ext p
  constructor
  · rintro (h | ⟨hj, _⟩ | ⟨hj, _⟩)
    · exact h
    all_goals
      rw [pathJump, tent_leftLim, sub_self] at hj
      exact (lt_irrefl _ hj).elim
  · exact Or.inl

example : ApproximatesRelation {p | p.1 = p.2} (fun n => walkChordRelation (tentWord n)) := by
  have h := approximatesRelation_walkChordRelation_jump tent tentWord (fun n => n + 1)
    tentWord_tree (fun _ => by positivity) tendsto_tentWalk tentClock
    (by norm_num [tent, tentFunction]) tent_pos
    (fun t => (tent_leftLim t).le) tent_dropsBefore tent_jumpsBefore
  rwa [tent_jump_relation] at h

end

end BGW.Laminations
