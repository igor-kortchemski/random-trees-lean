/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Looptrees.CodingConvergenceAux
public import BGW.Looptrees.DiscreteComparison
public import BGW.Looptrees.ExcursionQuotient
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Coordinate matching for deterministic looptree convergence

This module derives the normalization and spectral properties of a Skorokhod
limit of normalized Łukasiewicz paths, matches the discrete and continuous
coding distances, and transfers the resulting convergence to the discrete
looptrees and their quotients.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open BGW.Skorokhod

namespace BGW.Looptrees

open BGW.PlaneTree
open BGW.Looptrees.AncestorMatchingAux
open BGW.MetricMeasure GromovHausdorff

private theorem threshold_sum_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (c : unitInterval → ℝ) (S : Finset unitInterval)
    (k : unitInterval → ι) (η : ℝ) (hinj : Set.InjOn k (S : Set unitInterval))
    (hS : ∀ r ∈ S, η < c r) (hmatch : ∀ l, η < d l ↔ ∃ r ∈ S, k r = l ∧ η < c r) :
    (∑ l : ι, if d l ≤ η then d l else 0) =
      (∑ l : ι, d l) - ∑ r ∈ S, d (k r) := by
  let D := Finset.univ.filter fun l => η < d l
  have hD : D = S.image k := by
    ext l
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [hmatch l]
    constructor
    · rintro ⟨r, hr, hkl, hc⟩
      exact ⟨r, hr, hkl⟩
    · rintro ⟨r, hr, hkl⟩
      exact ⟨r, hr, hkl, hS r hr⟩
  have hsumimage : (∑ l ∈ D, d l) = ∑ r ∈ S, d (k r) := by
    rw [hD, Finset.sum_image]
    exact fun r hr q hq heq => hinj hr hq heq
  calc
    (∑ l : ι, if d l ≤ η then d l else 0) =
        ∑ l ∈ Finset.univ.filter (fun l => ¬η < d l), d l := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      simp only [not_lt]
    _ = (∑ l : ι, d l) - ∑ l ∈ D, d l := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ) (p := fun l => η < d l) d
      dsimp only [D]
      linarith
    _ = (∑ l : ι, d l) - ∑ r ∈ S, d (k r) := by rw [hsumimage]

private theorem tsum_threshold_eq_sub {c : unitInterval → ℝ} {total η : ℝ}
    (hsum : HasSum c total) (S : Finset unitInterval)
    (hS : ∀ r ∈ S, η < c r) (hnotS : ∀ r ∉ S, c r ≤ η) :
    (∑' r : unitInterval, if c r ≤ η then c r else 0) =
      total - ∑ r ∈ S, c r := by
  have hdecomp := hsum.summable.sum_add_tsum_subtype_compl S
  have hcomp : (∑' r : {r // r ∉ S}, c r) =
      ∑' r : unitInterval, if c r ≤ η then c r else 0 := by
    change (∑' r : ↥((S : Set unitInterval)ᶜ), c r) = _
    rw [tsum_subtype]
    apply tsum_congr
    intro r
    by_cases hr : r ∈ S
    · simp [Set.indicator, hr, not_le_of_gt (hS r hr)]
    · simp [Set.indicator, hr, hnotS r hr]
  rw [hsum.tsum_eq, hcomp] at hdecomp
  linarith

/-- Removing the matched selected terms from exact conservation gives
the small-coordinate residual on either side. [CurienKortchemski2014] l. 1102–1119.
This is a derived convergence, never an assumption of C. -/
theorem small_coordinate_remainder (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion) (hex : ExcursionExhaustion e.1)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1))
    (hheight : Tendsto (fun n => ((τ n).treeHeight : ℝ) / B n) atTop (𝓝 0))
    (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ)
    (j : (n : ℕ) → Fin (τ n).size) (t : unitInterval) (left : Bool)
    (hend : EndpointApproaches τ B e.1 σ j t left)
    (η : ℝ) (hη : 0 < η) (havoid : ∀ r, endpointCoord e.1 left r t ≠ η) :
    Tendsto (fun n => ∑ k : Fin (τ n).size,
      if discreteTotalCoord (τ n) (B n) k (j n) ≤ η then
        discreteTotalCoord (τ n) (B n) k (j n) else 0) atTop
      (𝓝 (∑' r : unitInterval, if endpointCoord e.1 left r t ≤ η then
        endpointCoord e.1 left r t else 0)) := by
  have hBtop := norming_tendsto_atTop τ B hB e hpath
  obtain ⟨S, k, hS, hmatch, hcoords⟩ := selected_ancestor_matching τ B hB hBtop e σ
    halign j j t t left left hend hend η hη (fun r => ⟨havoid r, havoid r⟩)
  have hSpos : ∀ r ∈ S, η < endpointCoord e.1 left r t := by
    intro r hr
    have hr' : r ∈ (S : Set unitInterval) := hr
    rw [hS] at hr'
    exact hr'.elim id id
  have hnotS : ∀ r ∉ S, endpointCoord e.1 left r t ≤ η := by
    intro r hr
    by_contra hle
    have hlt : η < endpointCoord e.1 left r t := lt_of_not_ge hle
    apply hr
    have : r ∈ (S : Set unitInterval) := by
      rw [hS]
      exact Or.inl hlt
    exact this
  have hheightj : Tendsto (fun n => ((τ n).height (j n) : ℝ) / B n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (hB n).le)
      (fun n => ?_) hheight
    apply (div_le_div_iff_of_pos_right (hB n)).mpr
    exact_mod_cast Finset.le_sup (f := (τ n).height) (Finset.mem_univ (j n))
  have htotal : Tendsto (fun n => ∑ k : Fin (τ n).size,
      discreteTotalCoord (τ n) (B n) k (j n)) atTop (𝓝 (endpointValue e.1 left t)) := by
    simpa only [sum_discreteTotalCoord, zero_add] using hheightj.add hend.2
  have hselected : Tendsto (fun n => ∑ r ∈ S,
      discreteTotalCoord (τ n) (B n) (k n r) (j n)) atTop
      (𝓝 (∑ r ∈ S, endpointCoord e.1 left r t)) := by
    exact tendsto_finsetSum S fun r hr => (hcoords r hr).1
  have hlim := htotal.sub hselected
  have hcontinuous : (∑' r : unitInterval, if endpointCoord e.1 left r t ≤ η then
        endpointCoord e.1 left r t else 0) =
      endpointValue e.1 left t - ∑ r ∈ S, endpointCoord e.1 left r t :=
    tsum_threshold_eq_sub (endpointCoord_hasSum e hex left t) S hSpos hnotS
  rw [hcontinuous]
  apply hlim.congr'
  filter_upwards [hmatch] with n hn
  exact (threshold_sum_eq_sub _ _ S (k n) η hn.1 hSpos fun l => by
    simpa only [discreteSelected, Finset.mem_filter, Finset.mem_univ, true_and] using
      (hn.2.2 l).1).symm

private theorem discrete_coord_nonneg' (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (k j : Fin τ.size) : 0 ≤ discreteTotalCoord τ B k j :=
  div_nonneg (Nat.cast_nonneg _) hB.le

private theorem discrete_coord_le_circumference (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (k j : Fin τ.size) : discreteTotalCoord τ B k j ≤
      ((childCount τ (τ.dfsEquiv k).1 : ℝ) + 1) / B := by
  have hle : discreteTotalCoord τ B k j ≤ (childCount τ (τ.dfsEquiv k).1 : ℝ) / B := by
    by_cases hp : (τ.dfsEquiv k).1 <+: (τ.dfsEquiv j).1 ∧ k ≠ j
    · have haddr : (τ.dfsEquiv k).1 ≠ (τ.dfsEquiv j).1 := fun h =>
        hp.2 (τ.dfsEquiv.injective (Subtype.ext h))
      have hq := ancestorCoord_mem_Icc τ (τ.dfsEquiv j).2 hp.1 haddr
      exact (div_le_div_iff_of_pos_right hB).mpr (by exact_mod_cast hq.2)
    · have hz : ancestorCoord τ (τ.dfsEquiv k).1 (τ.dfsEquiv j).1 = 0 := by
        rw [ancestorCoord]
        split
        · next hh =>
          apply (hp ⟨hh.1, fun h => hh.2 ?_⟩).elim
          exact congrArg (fun z => (τ.dfsEquiv z).1) h
        · rfl
      simp only [discreteTotalCoord, hz, Nat.cast_zero, zero_div]
      exact div_nonneg (Nat.cast_nonneg _) hB.le
  apply hle.trans
  apply (div_le_div_iff_of_pos_right hB).mpr
  have hc : (0 : ℝ) ≤ childCount τ (τ.dfsEquiv k).1 := Nat.cast_nonneg _
  linarith

private theorem discrete_coord_mem (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (k j : Fin τ.size) : discreteTotalCoord τ B k j ∈
      Icc 0 (((childCount τ (τ.dfsEquiv k).1 : ℝ) + 1) / B) :=
  ⟨discrete_coord_nonneg' τ B hB k j, discrete_coord_le_circumference τ B hB k j⟩

private theorem endpointCoord_mem (e : LoopExcursion) (a : Bool)
    (r t : unitInterval) : endpointCoord e.1 a r t ∈ Icc 0 (excursionJump e.1 r) :=
  ⟨endpointCoord_nonneg e a r t,
    (endpointCoord_le_raw e a r t).trans (excursionTotalCoord_spec e.1 e.2 r t).1.2⟩

private theorem loopCircleDist_abs_le_add (L a b : ℝ) (hL : 0 ≤ L)
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) : |loopCircleDist L a b| ≤ a + b := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hz : loopCircleDist L 0 0 = 0 := loopCircleDist_laws L hL 0 0 0 h0 h0 h0 |>.2.1
  have h := mixed_term_error_le L a b hL ha hb
  calc
    |loopCircleDist L a b| ≤ |loopCircleDist L a b - loopCircleDist L a 0| +
        |loopCircleDist L a 0| := by
      simpa only [sub_add_cancel] using abs_add_le
        (loopCircleDist L a b - loopCircleDist L a 0) (loopCircleDist L a 0)
    _ ≤ b + |loopCircleDist L a 0| := add_le_add_left h.1 _
    _ = b + |loopCircleDist L a 0 - loopCircleDist L 0 0| := by rw [hz, sub_zero]
    _ ≤ b + a := by linarith [(mixed_term_error_le L a 0 hL ha h0).2]
    _ = a + b := add_comm _ _

private theorem loopCircleDist_zero_left (L b : ℝ) (_hL : 0 ≤ L) (hb : b ∈ Icc 0 L) :
    loopCircleDist L 0 b = loopCircleDist L L b := by
  simp only [loopCircleDist, zero_sub, abs_neg, abs_of_nonneg hb.1,
    abs_of_nonneg (sub_nonneg.mpr hb.2)]
  rw [min_comm]
  congr 1
  ring

private theorem loopCircleDist_zero_right (L a : ℝ) (hL : 0 ≤ L) (ha : a ∈ Icc 0 L) :
    loopCircleDist L a 0 = loopCircleDist L a L := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hLM : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  calc
    loopCircleDist L a 0 = loopCircleDist L 0 a :=
      (loopCircleDist_laws L hL a 0 a ha h0 ha).2.2.1
    _ = loopCircleDist L L a := loopCircleDist_zero_left L a hL ha
    _ = loopCircleDist L a L := (loopCircleDist_laws L hL L a L hLM ha hLM).2.2.1

private theorem endpoint_loopTerm_eq (e : LoopExcursion) (s t : unitInterval)
    (a b : Bool) (r : unitInterval) :
    loopCircleDist (excursionJump e.1 r) (endpointCoord e.1 a r s)
      (endpointCoord e.1 b r t) = excursionLoopTerm e.1 s t r := by
  have hL : 0 ≤ excursionJump e.1 r := (excursionJump_nonneg e.1 e.2).1 r
  have hself : excursionTotalCoord e.1 r r = excursionJump e.1 r :=
    (excursionTotalCoord_spec e.1 e.2 r r).2.2.2
  by_cases ha : a = true ∧ r = s
  · rcases ha with ⟨rfl, rfl⟩
    by_cases hb : b = true ∧ r = t
    · rcases hb with ⟨rfl, rfl⟩
      simp [endpointCoord, excursionLoopTerm, loopCircleDist]
    · simp only [endpointCoord, true_and, ↓reduceIte, hb, excursionLoopTerm, hself]
      exact loopCircleDist_zero_left _ _ hL (excursionTotalCoord_spec e.1 e.2 r t).1
  by_cases hb : b = true ∧ r = t
  · rcases hb with ⟨rfl, rfl⟩
    simp only [endpointCoord, true_and, ↓reduceIte, ha, excursionLoopTerm, hself]
    exact loopCircleDist_zero_right _ _ hL (excursionTotalCoord_spec e.1 e.2 r s).1
  simp [endpointCoord, ha, hb, excursionLoopTerm]

private theorem tendsto_loopCircleDist {ι : Type*} {l : Filter ι}
    {L A B : ι → ℝ} {L₀ A₀ B₀ : ℝ}
    (hL : Tendsto L l (𝓝 L₀)) (hA : Tendsto A l (𝓝 A₀))
    (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun n => loopCircleDist (L n) (A n) (B n)) l
      (𝓝 (loopCircleDist L₀ A₀ B₀)) := by
  exact (hA.sub hB).abs.min (hL.sub (hA.sub hB).abs)

private theorem continuum_tail_bound (e : LoopExcursion) (hex : ExcursionExhaustion e.1)
    (s t : unitInterval) (a b : Bool) (S : Finset unitInterval) (η : ℝ)
    (hnotS : ∀ r ∉ S, endpointCoord e.1 a r s ≤ η ∧ endpointCoord e.1 b r t ≤ η) :
    (∑' r : {r // r ∉ S}, excursionLoopTerm e.1 s t r) ≤
      (∑' r : unitInterval, if endpointCoord e.1 a r s ≤ η then
        endpointCoord e.1 a r s else 0) +
      ∑' r : unitInterval, if endpointCoord e.1 b r t ≤ η then
        endpointCoord e.1 b r t else 0 := by
  let A := fun r => if endpointCoord e.1 a r s ≤ η then endpointCoord e.1 a r s else 0
  let C := fun r => if endpointCoord e.1 b r t ≤ η then endpointCoord e.1 b r t else 0
  let T := fun r => if r ∈ S then 0 else excursionLoopTerm e.1 s t r
  have hA : Summable A := (endpointCoord_hasSum e hex a s).summable.of_nonneg_of_le
    (fun r => by dsimp [A]; split <;> simp [endpointCoord_nonneg e a r s])
    (fun r => by dsimp [A]; split <;> simp [endpointCoord_nonneg e a r s])
  have hC : Summable C := (endpointCoord_hasSum e hex b t).summable.of_nonneg_of_le
    (fun r => by dsimp [C]; split <;> simp [endpointCoord_nonneg e b r t])
    (fun r => by dsimp [C]; split <;> simp [endpointCoord_nonneg e b r t])
  have hT : Summable T := (summable_excursionLoopTerm e.1 e.2 s t).of_nonneg_of_le
    (fun r => by
      dsimp [T]
      split
      · exact le_rfl
      · exact (loopCircleDist_laws _ (excursionJump_nonneg e.1 e.2 |>.1 r) _ _ _
          (excursionTotalCoord_spec e.1 e.2 r s).1
          (excursionTotalCoord_spec e.1 e.2 r t).1
          (excursionTotalCoord_spec e.1 e.2 r t).1).1)
    (fun r => by
      by_cases hr : r ∈ S
      · simp only [T, hr, ↓reduceIte]
        exact (loopCircleDist_laws _ (excursionJump_nonneg e.1 e.2 |>.1 r) _ _ _
          (excursionTotalCoord_spec e.1 e.2 r s).1
          (excursionTotalCoord_spec e.1 e.2 r t).1
          (excursionTotalCoord_spec e.1 e.2 r t).1).1
      · simp [T, hr])
  have hpoint : ∀ r, T r ≤ A r + C r := by
    intro r
    by_cases hr : r ∈ S
    · have hnA : 0 ≤ A r := by dsimp [A]; split <;> simp [endpointCoord_nonneg e a r s]
      have hnC : 0 ≤ C r := by dsimp [C]; split <;> simp [endpointCoord_nonneg e b r t]
      simp only [T, hr, ↓reduceIte]
      exact add_nonneg hnA hnC
    · have hrawA : A r = endpointCoord e.1 a r s := by simp [A, (hnotS r hr).1]
      have hrawC : C r = endpointCoord e.1 b r t := by simp [C, (hnotS r hr).2]
      have hbound := loopCircleDist_abs_le_add (excursionJump e.1 r)
        (endpointCoord e.1 a r s) (endpointCoord e.1 b r t)
        (excursionJump_nonneg e.1 e.2 |>.1 r) (endpointCoord_mem e a r s)
        (endpointCoord_mem e b r t)
      rw [endpoint_loopTerm_eq e s t a b r] at hbound
      simp only [T, hr, ↓reduceIte, hrawA, hrawC]
      exact (le_abs_self _).trans hbound
  calc
    (∑' r : {r // r ∉ S}, excursionLoopTerm e.1 s t r) = ∑' r : unitInterval, T r := by
      change (∑' r : ↥((S : Set unitInterval)ᶜ), excursionLoopTerm e.1 s t r) = _
      rw [tsum_subtype]
      apply tsum_congr
      intro r
      by_cases hr : r ∈ S <;> simp [T, Set.indicator, hr]
    _ ≤ ∑' r : unitInterval, (A r + C r) := hT.tsum_le_tsum hpoint (hA.add hC)
    _ = (∑' r : unitInterval, A r) + ∑' r : unitInterval, C r := hA.tsum_add hC
    _ = _ := rfl

/-- General moving pair, with independent value branches; no ancestry
premise on either pair. [CurienKortchemski2014] l. 1070–1075,1110–1119; blueprint §5(5).
The limit ignores the branches: a left endpoint at `r = s` changes the coordinate
from `Δ_s` to `0`, and `loopCircleDist L L y = loopCircleDist L 0 y` on that circle. -/
theorem moving_pair_dist_tendsto (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion) (hex : ExcursionExhaustion e.1)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1))
    (hheight : Tendsto (fun n => ((τ n).treeHeight : ℝ) / B n) atTop (𝓝 0))
    (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ)
    (i j : (n : ℕ) → Fin (τ n).size) (s t : unitInterval) (a b : Bool)
    (hi : EndpointApproaches τ B e.1 σ i s a)
    (hj : EndpointApproaches τ B e.1 σ j t b) :
    Tendsto (fun n => dist (⟨(τ n).dfsEquiv (i n)⟩ : LoopPrimePoint (τ n))
      ⟨(τ n).dfsEquiv (j n)⟩ / B n) atTop (𝓝 (excursionLoopDist e.1 s t)) := by
  have hBtop := norming_tendsto_atTop τ B hB e hpath
  refine Metric.tendsto_atTop.2 fun ε hε => eventually_atTop.1 ?_
  obtain ⟨η, hη, hηε, havoid, -, -, hRA, hRB⟩ :=
    exists_coordinate_threshold e hex s t a b (ε / 8) (by positivity)
  obtain ⟨S, k, hS, hmatch, hcoords⟩ := selected_ancestor_matching τ B hB hBtop e σ
    halign i j s t a b hi hj η hη havoid
  have hSpos : ∀ r ∈ S, η < endpointCoord e.1 a r s ∨
      η < endpointCoord e.1 b r t := by
    intro r hr
    have hr' : r ∈ (S : Set unitInterval) := hr
    rwa [hS] at hr'
  have hnotS : ∀ r ∉ S, endpointCoord e.1 a r s ≤ η ∧ endpointCoord e.1 b r t ≤ η := by
    intro r hr
    constructor <;> by_contra hn
    · exact hr (show r ∈ S from by
        have : r ∈ (S : Set unitInterval) := by rw [hS]; exact Or.inl (lt_of_not_ge hn)
        exact this)
    · exact hr (show r ∈ S from by
        have : r ∈ (S : Set unitInterval) := by rw [hS]; exact Or.inr (lt_of_not_ge hn)
        exact this)
  have hjnz : ∀ r ∈ S, pathJump e.1 r ≠ 0 := by
    intro r hr
    have hpos := (hSpos r hr).elim (fun h => h.trans_le
      ((endpointCoord_le_raw e a r s).trans
        (excursionTotalCoord_spec e.1 e.2 r s).1.2))
      (fun h => h.trans_le
        ((endpointCoord_le_raw e b r t).trans (excursionTotalCoord_spec e.1 e.2 r t).1.2))
    have hjp : 0 < excursionJump e.1 r := hη.trans hpos
    simpa only [pathJump, excursionJump] using hjp.ne'
  have hjm := finite_jump_matching halign S hjnz
  have hinv : Tendsto (fun n => 2 / B n) atTop (𝓝 0) := by
    have hi0 : Tendsto (fun n => (B n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hBtop
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hi0
  have hterm : ∀ r ∈ S, Tendsto (fun n => loopCircleDist
      (((childCount (τ n) ((τ n).dfsEquiv (k n r)).1 : ℝ) + 1) / B n)
      (discreteTotalCoord (τ n) (B n) (k n r) (i n))
      (discreteTotalCoord (τ n) (B n) (k n r) (j n))) atTop
      (𝓝 (loopCircleDist (excursionJump e.1 r) (endpointCoord e.1 a r s)
        (endpointCoord e.1 b r t))) := by
    intro r hr
    apply tendsto_loopCircleDist _ (hcoords r hr).1 (hcoords r hr).2
    have hp : Tendsto (fun n => pathJump (stepPath (τ n).increments (B n)) (σ n r) +
        2 / B n) atTop (𝓝 (excursionJump e.1 r)) := by
      simpa only [pathJump, excursionJump, add_zero] using (hjm.2.1 r hr).2.2.2.add hinv
    apply hp.congr'
    filter_upwards [hmatch] with n hn
    rw [← hn.2.1 r hr, ← discrete_circumference_offset]
  have hselected : Tendsto (fun n => ∑ r ∈ S, loopCircleDist
      (((childCount (τ n) ((τ n).dfsEquiv (k n r)).1 : ℝ) + 1) / B n)
      (discreteTotalCoord (τ n) (B n) (k n r) (i n))
      (discreteTotalCoord (τ n) (B n) (k n r) (j n))) atTop
      (𝓝 (∑ r ∈ S, excursionLoopTerm e.1 s t r)) := by
    simpa only [endpoint_loopTerm_eq] using tendsto_finsetSum S hterm
  have hselected_zero : Tendsto (fun n =>
      |(∑ r ∈ S, loopCircleDist (((childCount (τ n) ((τ n).dfsEquiv (k n r)).1 : ℝ) + 1) /
          B n) (discreteTotalCoord (τ n) (B n) (k n r) (i n))
        (discreteTotalCoord (τ n) (B n) (k n r) (j n))) -
        ∑ r ∈ S, excursionLoopTerm e.1 s t r|) atTop (𝓝 0) := by
    have hz := hselected.sub (tendsto_const_nhds (x := ∑ r ∈ S, excursionLoopTerm e.1 s t r))
    simpa only [sub_self, abs_zero] using hz.abs
  have hsmallA := small_coordinate_remainder τ B hB e hex hpath hheight σ halign
    i s a hi η hη fun r => (havoid r).1
  have hsmallB := small_coordinate_remainder τ B hB e hex hpath hheight σ halign
    j t b hj η hη fun r => (havoid r).2
  let RA := ∑' r : unitInterval, if endpointCoord e.1 a r s ≤ η then
    endpointCoord e.1 a r s else 0
  let RB := ∑' r : unitInterval, if endpointCoord e.1 b r t ≤ η then
    endpointCoord e.1 b r t else 0
  have hcontdecomp := (summable_excursionLoopTerm e.1 e.2 s t).sum_add_tsum_subtype_compl S
  have hcontle : excursionLoopDist e.1 s t - ∑ r ∈ S, excursionLoopTerm e.1 s t r ≤
      RA + RB := by
    rw [show excursionLoopDist e.1 s t = ∑' r, excursionLoopTerm e.1 s t r from rfl]
    have h := continuum_tail_bound e hex s t a b S η hnotS
    dsimp only [RA, RB]
    linarith
  have hcontnonneg : 0 ≤ excursionLoopDist e.1 s t -
      ∑ r ∈ S, excursionLoopTerm e.1 s t r := by
    rw [show excursionLoopDist e.1 s t = ∑' r, excursionLoopTerm e.1 s t r from rfl]
    have hn : 0 ≤ ∑' r : {r // r ∉ S}, excursionLoopTerm e.1 s t r := by
      apply tsum_nonneg
      intro r
      exact (loopCircleDist_laws _ (excursionJump_nonneg e.1 e.2 |>.1 r) _ _ _
        (excursionTotalCoord_spec e.1 e.2 r s).1 (excursionTotalCoord_spec e.1 e.2 r t).1
        (excursionTotalCoord_spec e.1 e.2 r t).1).1
    linarith
  have hbound : ∀ᶠ n in atTop, ∀ D : ℝ, D = ∑ l : Fin (τ n).size, loopCircleDist
      (((childCount (τ n) ((τ n).dfsEquiv l).1 : ℝ) + 1) / B n)
      (discreteTotalCoord (τ n) (B n) l (i n))
      (discreteTotalCoord (τ n) (B n) l (j n)) →
      |D - excursionLoopDist e.1 s t| ≤
        (∑ l : Fin (τ n).size, if discreteTotalCoord (τ n) (B n) l (i n) ≤ η then
          discreteTotalCoord (τ n) (B n) l (i n) else 0) +
        (∑ l : Fin (τ n).size, if discreteTotalCoord (τ n) (B n) l (j n) ≤ η then
          discreteTotalCoord (τ n) (B n) l (j n) else 0) + (RA + RB) +
        |(∑ r ∈ S, loopCircleDist (((childCount (τ n) ((τ n).dfsEquiv (k n r)).1 : ℝ) + 1) /
          B n) (discreteTotalCoord (τ n) (B n) (k n r) (i n))
          (discreteTotalCoord (τ n) (B n) (k n r) (j n))) -
          ∑ r ∈ S, excursionLoopTerm e.1 s t r| := by
    filter_upwards [hmatch] with n hm
    intro D hDval
    subst D
    let A := fun l : Fin (τ n).size => discreteTotalCoord (τ n) (B n) l (i n)
    let C := fun l : Fin (τ n).size => discreteTotalCoord (τ n) (B n) l (j n)
    let L := fun l : Fin (τ n).size =>
      ((childCount (τ n) ((τ n).dfsEquiv l).1 : ℝ) + 1) / B n
    let T := fun l : Fin (τ n).size => loopCircleDist (L l) (A l) (C l)
    let SA := fun l : Fin (τ n).size => if A l ≤ η then A l else 0
    let SC := fun l : Fin (τ n).size => if C l ≤ η then C l else 0
    let K := Finset.univ.filter (fun l : Fin (τ n).size => η < A l ∨ η < C l)
    have hAiff : ∀ l, η < A l ↔ ∃ r ∈ S, k n r = l ∧ η < endpointCoord e.1 a r s := by
      intro l
      simpa only [A, discreteSelected, Finset.mem_filter, Finset.mem_univ, true_and] using
        (hm.2.2 l).1
    have hCiff : ∀ l, η < C l ↔ ∃ r ∈ S, k n r = l ∧ η < endpointCoord e.1 b r t := by
      intro l
      simpa only [C, discreteSelected, Finset.mem_filter, Finset.mem_univ, true_and] using
        (hm.2.2 l).2
    have hK : K = S.image (k n) := by
      ext l
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro (ha | hc)
        · obtain ⟨r, hr, hkl, -⟩ := (hAiff l).mp ha
          exact ⟨r, hr, hkl⟩
        · obtain ⟨r, hr, hkl, -⟩ := (hCiff l).mp hc
          exact ⟨r, hr, hkl⟩
      · rintro ⟨r, hr, hkl⟩
        rcases hSpos r hr with ha | hc
        · exact Or.inl ((hAiff l).mpr ⟨r, hr, hkl, ha⟩)
        · exact Or.inr ((hCiff l).mpr ⟨r, hr, hkl, hc⟩)
    have hsumK : (∑ l ∈ K, T l) = ∑ r ∈ S, T (k n r) := by
      rw [hK, Finset.sum_image]
      exact fun r hr q hq heq => hm.1 hr hq heq
    have hnonneg : ∀ l, 0 ≤ T l := by
      intro l
      exact (loopCircleDist_laws (L l) (div_nonneg (by positivity) (hB n).le) _ _ _
        (discrete_coord_mem (τ n) (B n) (hB n) l (i n))
        (discrete_coord_mem (τ n) (B n) (hB n) l (j n))
        (discrete_coord_mem (τ n) (B n) (hB n) l (j n))).1
    have htail : (∑ l, T l) - ∑ r ∈ S, T (k n r) ≤ (∑ l, SA l) + ∑ l, SC l := by
      calc
        (∑ l, T l) - ∑ r ∈ S, T (k n r) =
            ∑ l ∈ Finset.univ.filter (fun l => ¬(η < A l ∨ η < C l)), T l := by
          have hs := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun l => η < A l ∨ η < C l) T
          change (∑ l, T l) - ∑ r ∈ S, T (k n r) = _
          rw [← hsumK]
          dsimp only [K] at *
          linarith
        _ ≤ ∑ l ∈ Finset.univ.filter (fun l => ¬(η < A l ∨ η < C l)), (SA l + SC l) := by
          apply Finset.sum_le_sum
          intro l hl
          have hl' : ¬(η < A l ∨ η < C l) := (Finset.mem_filter.mp hl).2
          push Not at hl'
          have ha : A l ≤ η := hl'.1
          have hc : C l ≤ η := hl'.2
          have hb := loopCircleDist_abs_le_add (L l) (A l) (C l)
            (div_nonneg (by positivity) (hB n).le) (discrete_coord_mem (τ n) (B n) (hB n) l (i n))
            (discrete_coord_mem (τ n) (B n) (hB n) l (j n))
          simp only [SA, SC, ha, hc, ↓reduceIte]
          exact (le_abs_self _).trans hb
        _ ≤ ∑ l : Fin (τ n).size, (SA l + SC l) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro l _ _
          have hnA : 0 ≤ SA l := by
            dsimp [SA, A]
            split
            · exact discrete_coord_nonneg' (τ n) (B n) (hB n) l (i n)
            · exact le_rfl
          have hnC : 0 ≤ SC l := by
            dsimp [SC, C]
            split
            · exact discrete_coord_nonneg' (τ n) (B n) (hB n) l (j n)
            · exact le_rfl
          exact add_nonneg hnA hnC
        _ = (∑ l, SA l) + ∑ l, SC l := Finset.sum_add_distrib
    have htailnonneg : 0 ≤ (∑ l, T l) - ∑ r ∈ S, T (k n r) := by
      have hs := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun l => η < A l ∨ η < C l) T
      have hn : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l => ¬(η < A l ∨ η < C l)), T l :=
        Finset.sum_nonneg fun l _ => hnonneg l
      rw [← hsumK]
      dsimp only [K] at *
      linarith
    calc
      |(∑ l, T l) - excursionLoopDist e.1 s t| =
          |((∑ l, T l) - ∑ r ∈ S, T (k n r)) -
            (excursionLoopDist e.1 s t - ∑ r ∈ S, excursionLoopTerm e.1 s t r) +
            ((∑ r ∈ S, T (k n r)) - ∑ r ∈ S, excursionLoopTerm e.1 s t r)| := by
              congr 1
              ring
      _ ≤ |((∑ l, T l) - ∑ r ∈ S, T (k n r)) -
            (excursionLoopDist e.1 s t - ∑ r ∈ S, excursionLoopTerm e.1 s t r)| +
            |(∑ r ∈ S, T (k n r)) - ∑ r ∈ S, excursionLoopTerm e.1 s t r| := abs_add_le _ _
      _ ≤ |(∑ l, T l) - ∑ r ∈ S, T (k n r)| +
            |excursionLoopDist e.1 s t - ∑ r ∈ S, excursionLoopTerm e.1 s t r| +
            |(∑ r ∈ S, T (k n r)) - ∑ r ∈ S, excursionLoopTerm e.1 s t r| := by
              linarith [abs_sub ((∑ l, T l) - ∑ r ∈ S, T (k n r))
                (excursionLoopDist e.1 s t - ∑ r ∈ S, excursionLoopTerm e.1 s t r)]
      _ = ((∑ l, T l) - ∑ r ∈ S, T (k n r)) +
            (excursionLoopDist e.1 s t - ∑ r ∈ S, excursionLoopTerm e.1 s t r) +
            |(∑ r ∈ S, T (k n r)) - ∑ r ∈ S, excursionLoopTerm e.1 s t r| := by
              rw [abs_of_nonneg htailnonneg, abs_of_nonneg hcontnonneg]
      _ ≤ (∑ l, SA l) + (∑ l, SC l) + (RA + RB) +
            |(∑ r ∈ S, T (k n r)) - ∑ r ∈ S, excursionLoopTerm e.1 s t r| := by linarith
      _ = _ := rfl
  have hU := ((hsmallA.add hsmallB).add (tendsto_const_nhds (x := RA + RB))).add hselected_zero
  have hUlt : RA + RB + (RA + RB) + 0 < ε := by
    dsimp only [RA, RB]
    linarith
  filter_upwards [hU.eventually (Iio_mem_nhds hUlt), hbound] with n hUn hn
  rw [dist_loopPrime_eq_coordinate_sum _ _ (hB n), Real.dist_eq]
  exact (hn _ rfl).trans_lt hUn


end BGW.Looptrees
