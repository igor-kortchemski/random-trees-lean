/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionCoding
public import BGW.Skorokhod.JumpMatching
public import BGW.Looptrees.CodedDist
public import BGW.Looptrees.DiscreteCoding
public import BGW.Tree.Height
public import BGW.Skorokhod.VervaatStep
public import BGW.Looptrees.AncestorMatchingAux
public import BGW.Looptrees.AncestorMatchingAux2
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Ancestor matching for discrete looptrees

Discrete ancestral coordinates are identified with cycle coordinates and aligned jumps are
matched to ancestral coordinates of a limiting loop excursion.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open BGW.Skorokhod

namespace BGW.Looptrees
open BGW.PlaneTree
open BGW.Looptrees.AncestorMatchingAux

/-- Scaled discrete coordinates are nonnegative. -/
private theorem discreteTotalCoord_nonneg (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (k j : Fin τ.size) : 0 ≤ discreteTotalCoord τ B k j :=
  div_nonneg (Nat.cast_nonneg _) hB.le

private theorem discreteTotalCoord_eq_max (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (k j : Fin τ.size) : discreteTotalCoord τ B k j =
      max ((lukasiewiczCoord τ k j : ℝ) / B) 0 := by
  by_cases hp : (τ.dfsEquiv k).1 <+: (τ.dfsEquiv j).1 ∧ k ≠ j
  · have hc := lukasiewiczCoord_eq_ancestorCoord τ k j hp.1 hp.2
    have hc' : (ancestorCoord τ (τ.dfsEquiv k).1 (τ.dfsEquiv j).1 : ℝ) =
        (lukasiewiczCoord τ k j : ℝ) := by exact_mod_cast hc.symm
    rw [discreteTotalCoord, hc']
    have hn : 0 ≤ (lukasiewiczCoord τ k j : ℝ) := by
      rw [← hc']
      exact Nat.cast_nonneg _
    exact (max_eq_left (div_nonneg hn hB.le)).symm
  · have hc : ancestorCoord τ (τ.dfsEquiv k).1 (τ.dfsEquiv j).1 = 0 := by
      rw [ancestorCoord]
      split
      · next hh =>
        apply (hp ⟨hh.1, fun h => hh.2 ?_⟩).elim
        exact congrArg (fun z => (τ.dfsEquiv z).1) h
      · rfl
    rw [discreteTotalCoord, hc, Nat.cast_zero, zero_div]
    apply (max_eq_right ?_).symm
    by_cases hkj : k < j
    · have hnp : ¬ (τ.dfsEquiv k).1 <+: (τ.dfsEquiv j).1 := fun h => hp ⟨h, hkj.ne⟩
      have hrec := (isPrefix_iff_lukasiewicz_recordMin
        (getElem?_vertices_dfsEquiv τ k) (getElem?_vertices_dfsEquiv τ j) hkj.le).not.mp hnp
      push Not at hrec
      obtain ⟨l, hkl, hlj, hl⟩ := hrec
      have hkl' : k < l := lt_of_le_of_ne hkl (fun h => by
        subst l
        exact (not_le_of_gt hl) le_rfl)
      have hinf := Finset.inf'_le τ.lukasiewicz
        (Finset.mem_Ioc.mpr ⟨hkl', hlj⟩)
      have hraw : lukasiewiczCoord τ k j ≤ 0 := by
        unfold lukasiewiczCoord
        split
        · omega
        · next h => exact (h hkj).elim
      have hraw' : (lukasiewiczCoord τ k j : ℝ) ≤ 0 := by exact_mod_cast hraw
      exact div_nonpos_iff.mpr (Or.inr ⟨hraw', hB.le⟩)
    · have hkj' : ¬ k.val < j.val := hkj
      simp [lukasiewiczCoord, hkj']

private def natTime (τ : PlaneTree) (l : ℕ) (hl : l ≤ τ.size) : unitInterval :=
  ⟨(l : ℝ) / τ.size, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr τ.size_pos)).2 (Nat.cast_le.mpr hl)⟩

private theorem stepPath_natTime (τ : PlaneTree) (B : ℝ) {l : ℕ} (hl : l ≤ τ.size) :
    stepPath τ.increments B (natTime τ l hl) = (τ.lukasiewicz l : ℝ) / B := by
  change ((τ.increments.take
    ⌊(τ.increments.length : ℝ) * ((l : ℝ) / τ.size)⌋₊).sum : ℝ) / B = _
  rw [length_increments, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr τ.size_pos.ne'),
    Nat.floor_natCast]
  rfl

private theorem stepInf_eq_finset_inf (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (k j : Fin τ.size) (hkj : k < j) :
    sInf (stepPath τ.increments B '' Icc (vertexJumpTime τ k) (vertexTime τ j)) =
      (((Finset.Ioc k.val j.val).inf' (Finset.nonempty_Ioc.2 hkj)
        τ.lukasiewicz : ℤ) : ℝ) / B := by
  let S := Finset.Ioc k.val j.val
  let W := τ.lukasiewicz
  have htime : vertexJumpTime τ k ≤ vertexTime τ j := by
    change ((k : ℝ) + 1) / τ.size ≤ (j : ℝ) / τ.size
    apply (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr τ.size_pos)).mpr
    exact_mod_cast (show k.val + 1 ≤ j.val by omega)
  have hb : BddBelow (stepPath τ.increments B ''
      Icc (vertexJumpTime τ k) (vertexTime τ j)) := by
    apply (isBounded_range (stepPath τ.increments B)).bddBelow.mono
    exact Set.image_subset_range _ _
  have hval (s : unitInterval)
      (hs : s ∈ Icc (vertexJumpTime τ k) (vertexTime τ j)) :
      ⌊(τ.size : ℝ) * (s : ℝ)⌋₊ ∈ S := by
    have hlo : k.val + 1 ≤ ⌊(τ.size : ℝ) * (s : ℝ)⌋₊ := by
      apply Nat.le_floor
      have hs1 : ((k : ℝ) + 1) / τ.size ≤ (s : ℝ) := hs.1
      calc
        ((k.val + 1 : ℕ) : ℝ) = τ.size * (((k : ℝ) + 1) / τ.size) := by
          have hN : (τ.size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr τ.size_pos.ne'
          push_cast
          field_simp [hN]
        _ ≤ τ.size * (s : ℝ) := mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg _)

    have hhi : ⌊(τ.size : ℝ) * (s : ℝ)⌋₊ ≤ j.val := by
      have hs2 : (s : ℝ) ≤ (j : ℝ) / τ.size := hs.2
      have hh := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hs2
        (show 0 ≤ (τ.size : ℝ) from Nat.cast_nonneg _))
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr τ.size_pos.ne'), Nat.floor_natCast] at hh
      exact hh
    exact Finset.mem_Ioc.mpr ⟨hlo, hhi⟩
  apply le_antisymm
  · obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image S W
      ⟨k.val + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    have heq : S.inf' (Finset.nonempty_Ioc.2 hkj) W = W l :=
      le_antisymm (Finset.inf'_le W hl) (Finset.le_inf' _ _ hmin)
    have hlj : l ≤ τ.size := (Finset.mem_Ioc.mp hl).2.trans j.isLt.le
    apply csInf_le hb
    refine ⟨natTime τ l hlj, ?_, ?_⟩
    · constructor
      · change ((k : ℝ) + 1) / τ.size ≤ (l : ℝ) / τ.size
        apply (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr τ.size_pos)).mpr
        exact_mod_cast (Finset.mem_Ioc.mp hl).1
      · change (l : ℝ) / τ.size ≤ (j : ℝ) / τ.size
        apply (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr τ.size_pos)).mpr
        exact_mod_cast (Finset.mem_Ioc.mp hl).2
    · rw [stepPath_natTime, heq]
  · apply le_csInf ((nonempty_Icc.mpr htime).image _)
    rintro y ⟨s, hs, rfl⟩
    have hmem := hval s hs
    change ((S.inf' (Finset.nonempty_Ioc.2 hkj) W : ℤ) : ℝ) / B ≤
      ((τ.increments.take ⌊(τ.increments.length : ℝ) * (s : ℝ)⌋₊).sum : ℝ) / B
    rw [length_increments]
    apply (div_le_div_iff_of_pos_right hB).mpr
    exact_mod_cast Finset.inf'_le W hmem

private theorem vertexTime_injective (τ : PlaneTree) : Function.Injective (vertexTime τ) := by
  intro i j h
  apply Fin.ext
  have h' : (i : ℝ) / τ.size = (j : ℝ) / τ.size := congrArg Subtype.val h
  have := (div_left_inj' (Nat.cast_ne_zero.mpr τ.size_pos.ne')).mp h'
  exact_mod_cast this

private theorem vertexJumpTime_injective (τ : PlaneTree) :
    Function.Injective (vertexJumpTime τ) := by
  intro i j h
  apply Fin.ext
  have h' : ((i : ℝ) + 1) / τ.size = ((j : ℝ) + 1) / τ.size := congrArg Subtype.val h
  have := (div_left_inj' (Nat.cast_ne_zero.mpr τ.size_pos.ne')).mp h'
  have : (i : ℝ) = (j : ℝ) := by linarith
  exact_mod_cast this

private theorem index_lt_of_aligned (τ : PlaneTree) (σ : TimeChange 1)
    (k j : Fin τ.size) (r q : unitInterval) (hq : q = σ.symm (vertexTime τ j))
    (hm : vertexJumpTime τ k = σ r) (hrq : r < q) : k < j := by
  have ht : vertexJumpTime τ k < vertexTime τ j := by
    rw [hm, ← σ.apply_symm_apply (vertexTime τ j), ← hq]
    exact σ.strictMono hrq
  have ht' : ((k : ℝ) + 1) / τ.size < (j : ℝ) / τ.size := ht
  have ht'' := (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr τ.size_pos)).mp ht'
  have : k.val + 1 < j.val := by exact_mod_cast ht''
  omega

private theorem index_le_of_aligned (τ : PlaneTree) (σ : TimeChange 1)
    (k j : Fin τ.size) (r q : unitInterval) (hq : q = σ.symm (vertexTime τ j))
    (hm : vertexJumpTime τ k = σ r) (hrq : q < r) : j ≤ k := by
  have ht : vertexTime τ j < vertexJumpTime τ k := by
    rw [hm, ← σ.apply_symm_apply (vertexTime τ j), ← hq]
    exact σ.strictMono hrq
  have ht' : (j : ℝ) / τ.size < ((k : ℝ) + 1) / τ.size := ht
  have ht'' := (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr τ.size_pos)).mp ht'
  have : j.val < k.val + 1 := by exact_mod_cast ht''
  omega

private theorem aligned_endpoint_tendsto (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (f : D 1 ℝ) (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) f σ)
    (j : (n : ℕ) → Fin (τ n).size) (q : ℕ → unitInterval) (y : ℝ)
    (hqdef : ∀ n, q n = (σ n).symm (vertexTime (τ n) (j n)))
    (hfq : Tendsto (fun n => f (q n)) atTop (𝓝 y)) :
    Tendsto (fun n => ((τ n).lukasiewicz (j n) : ℝ) / B n) atTop (𝓝 y) := by
  have hzero : Tendsto (fun n =>
      |stepPath (τ n).increments (B n) (σ n (q n)) - f (q n)|) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) halign.2
    have hb : BddAbove (Set.range fun t : unitInterval =>
        |stepPath (τ n).increments (B n) (σ n t) - f t|) := by
      simpa only [Real.dist_eq, abs_sub_comm] using
        bddAbove_range_dist f (stepPath (τ n).increments (B n)) (σ n)
    exact le_ciSup_of_le hb (q n) le_rfl
  have hdiff : Tendsto (fun n =>
      stepPath (τ n).increments (B n) (σ n (q n)) - f (q n)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq, sub_zero] using hzero
  have heq : ∀ n, stepPath (τ n).increments (B n) (σ n (q n)) =
      ((τ n).lukasiewicz (j n) : ℝ) / B n := by
    intro n
    rw [hqdef n, (σ n).apply_symm_apply]
    exact stepPath_natTime _ _ (j n).isLt.le
  simp_rw [← heq]
  simpa only [sub_add_cancel, zero_add] using hdiff.add hfq

private theorem eventually_aligned_ge_of_right (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (e : LoopExcursion) (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ)
    (j : (n : ℕ) → Fin (τ n).size) (r : unitInterval)
    (hend : EndpointApproaches τ B e.1 σ j r false)
    (hr : 0 < excursionJump e.1 r) :
    ∀ᶠ n in atTop, r ≤ (σ n).symm (vertexTime (τ n) (j n)) := by
  let q := fun n => (σ n).symm (vertexTime (τ n) (j n))
  by_contra hnot
  change ¬ ∀ᶠ n in atTop, r ≤ q n at hnot
  have hfreq : ∃ᶠ n in atTop, q n < r := by
    simpa only [not_le] using Filter.not_eventually.mp hnot
  obtain ⟨φ, hφ, hlt⟩ := extraction_of_frequently_atTop hfreq
  have hq : Tendsto (q ∘ φ) atTop (𝓝[<] r) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hend.1.comp hφ.tendsto_atTop, Eventually.of_forall hlt⟩
  have hfq := (isCadlag e.1).tendsto_nhdsLT_leftLim r |>.comp hq
  have halignφ : JumpAligned (fun n => stepPath (τ (φ n)).increments (B (φ n)))
      e.1 (fun n => σ (φ n)) :=
    ⟨halign.1.comp hφ.tendsto_atTop, halign.2.comp hφ.tendsto_atTop⟩
  have hleft := aligned_endpoint_tendsto (fun n => τ (φ n)) (fun n => B (φ n)) e.1
    (fun n => σ (φ n)) halignφ (fun n => j (φ n)) (q ∘ φ)
    (Function.leftLim e.1 r) (fun n => rfl) hfq
  have hright := hend.2.comp hφ.tendsto_atTop
  simp only [endpointValue, Bool.false_eq_true, ↓reduceIte] at hright
  have heq := tendsto_nhds_unique hright hleft
  have hne : e.1 r ≠ Function.leftLim e.1 r := by
    intro h
    rw [excursionJump, h, sub_self] at hr
    exact lt_irrefl 0 hr
  exact hne heq

/-- Ingredients (b,d): a matched positive jump has convergent TOTAL
coordinates at moving endpoints, on either value branch; a strict positive
margin forces strict discrete ancestry. [CurienKortchemski2014] l. 1082–1095,1113–1119.
Off ancestry only the total coordinate has this claim. -/
theorem matched_ancestor_coordinates (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (hBtop : Tendsto B atTop atTop) (e : LoopExcursion)
    (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ)
    (j k : (n : ℕ) → Fin (τ n).size) (t r : unitInterval) (left : Bool)
    (hend : EndpointApproaches τ B e.1 σ j t left)
    (hr : 0 < excursionJump e.1 r)
    (hmatch : ∀ᶠ n in atTop, vertexJumpTime (τ n) (k n) = σ n r) :
    Tendsto (fun n => discreteTotalCoord (τ n) (B n) (k n) (j n)) atTop
      (𝓝 (endpointCoord e.1 left r t)) ∧
    (∀ η : ℝ, 0 < η → η < endpointCoord e.1 left r t →
      ∀ᶠ n in atTop,
        ((τ n).dfsEquiv (k n)).val <+: ((τ n).dfsEquiv (j n)).val ∧
        k n ≠ j n ∧ η < discreteTotalCoord (τ n) (B n) (k n) (j n)) := by
  have hjump : pathJump e.1 r ≠ 0 := by simpa only [pathJump, excursionJump] using hr.ne'
  obtain ⟨_, hm, _⟩ := finite_jump_matching halign {r} (by simpa using hjump)
  have hmr := hm r (Finset.mem_singleton_self r)
  have _hval := hmr.2.1
  have hleft := hmr.2.2.1
  have hinv : Tendsto (fun n => 1 / B n) atTop (𝓝 0) :=
    by simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
  let q := fun n => (σ n).symm (vertexTime (τ n) (j n))
  have hraw_of_order {c : ℝ} (hc : Tendsto (fun n =>
      sInf ((fun s => stepPath (τ n).increments (B n) (σ n s)) '' Icc r (q n))) atTop
      (𝓝 c)) (hord : ∀ᶠ n in atTop, k n < j n) :
      Tendsto (fun n => (lukasiewiczCoord (τ n) (k n) (j n) : ℝ) / B n) atTop
        (𝓝 (c - Function.leftLim e.1 r + 0)) := by
    have hcongr : ∀ᶠ n in atTop, (lukasiewiczCoord (τ n) (k n) (j n) : ℝ) / B n =
        sInf ((fun s => stepPath (τ n).increments (B n) (σ n s)) '' Icc r (q n)) -
          Function.leftLim (stepPath (τ n).increments (B n)) (σ n r) + 1 / B n := by
      filter_upwards [hord, hmatch] with n hn hm
      have hTime : (σ n).symm (vertexJumpTime (τ n) (k n)) = r := by
        rw [hm, (σ n).symm_apply_apply]
      rw [← hTime]
      have hσq : σ n (q n) = vertexTime (τ n) (j n) := (σ n).apply_symm_apply _
      have himage : (fun s => stepPath (τ n).increments (B n) (σ n s)) ''
          Icc ((σ n).symm (vertexJumpTime (τ n) (k n))) (q n) =
          stepPath (τ n).increments (B n) ''
            Icc (vertexJumpTime (τ n) (k n)) (vertexTime (τ n) (j n)) := by
        rw [← Set.image_image, OrderIso.image_Icc, (σ n).apply_symm_apply, hσq]
      rw [himage, (σ n).apply_symm_apply]
      rw [stepInf_eq_finset_inf _ _ (hB n) _ _ hn, leftLim_stepPath_vertexJumpTime]
      unfold lukasiewiczCoord
      split
      · push_cast
        ring
      · next h => exact (h hn).elim
    have hlim := hc.sub hleft |>.add hinv
    exact hlim.congr' (hcongr.mono fun _ h => h.symm)
  have hmain : Tendsto (fun n => discreteTotalCoord (τ n) (B n) (k n) (j n)) atTop
      (𝓝 (endpointCoord e.1 left r t)) := by
    rcases lt_trichotomy r t with hrt | rfl | htr
    · have hrq : ∀ᶠ n in atTop, r < q n := hend.1.eventually (Ioi_mem_nhds hrt)
      have hord : ∀ᶠ n in atTop, k n < j n := by
        filter_upwards [hrq, hmatch] with n hn hm
        exact index_lt_of_aligned (τ n) (σ n) (k n) (j n) r (q n) rfl hm hn
      have hrq' := hrq.mono fun _ => le_of_lt
      have hinf := aligned_intervalInf_tendsto _ e.1 e.2 σ halign q r t hend.1 hrq'
      have hraw := hraw_of_order hinf hord
      have hmax := hraw.max (tendsto_const_nhds (x := (0 : ℝ)))
      have hdisc := hmax.congr' (Eventually.of_forall fun n =>
        (discreteTotalCoord_eq_max (τ n) (B n) (hB n) (k n) (j n)).symm)
      convert hdisc using 1
      simp [endpointCoord, excursionTotalCoord, excursionAncestorCoord, hrt.le, hrt.ne]
    · cases left
      · have hrq : ∀ᶠ n in atTop, r ≤ q n :=
          eventually_aligned_ge_of_right τ B e σ halign j r hend hr
        have hord : ∀ᶠ n in atTop, k n < j n := by
          filter_upwards [hrq, hmatch] with n hn hm
          have ht : vertexJumpTime (τ n) (k n) ≤ vertexTime (τ n) (j n) := by
            rw [hm, ← (σ n).apply_symm_apply (vertexTime (τ n) (j n))]
            exact (σ n).monotone hn
          have ht' : ((k n : ℝ) + 1) / (τ n).size ≤ (j n : ℝ) / (τ n).size := ht
          have ht'' := (div_le_div_iff_of_pos_right
            (Nat.cast_pos.mpr (τ n).size_pos)).mp ht'
          have : (k n).val + 1 ≤ (j n).val := by exact_mod_cast ht''
          omega
        have hinf := aligned_intervalInf_tendsto _ e.1 e.2 σ halign q r r hend.1 hrq
        rw [excursionInf_self_aux] at hinf
        have hraw := hraw_of_order hinf hord
        have hmax := hraw.max (tendsto_const_nhds (x := (0 : ℝ)))
        have hdisc := hmax.congr' (Eventually.of_forall fun n =>
          (discreteTotalCoord_eq_max (τ n) (B n) (hB n) (k n) (j n)).symm)
        convert hdisc using 1
        simp [endpointCoord, excursionTotalCoord, excursionAncestorCoord,
          excursionInf_self_aux]
      · have hX : Tendsto (fun n =>
          (((τ n).lukasiewicz (j n) : ℝ) / B n -
            Function.leftLim (stepPath (τ n).increments (B n)) (σ n r)) + 1 / B n)
            atTop (𝓝 0) := by
          simpa only [endpointValue, ↓reduceIte, sub_self, zero_add] using
            (hend.2.sub hleft).add hinv
        have hmax := hX.max_left
        have hupper : ∀ᶠ n in atTop, discreteTotalCoord (τ n) (B n) (k n) (j n) ≤
            max ((((τ n).lukasiewicz (j n) : ℝ) / B n -
              Function.leftLim (stepPath (τ n).increments (B n)) (σ n r)) + 1 / B n) 0 := by
          filter_upwards [hmatch] with n hm
          rw [discreteTotalCoord_eq_max _ _ (hB n)]
          by_cases hn : k n < j n
          · have hraw : (lukasiewiczCoord (τ n) (k n) (j n) : ℝ) / B n ≤
                (((τ n).lukasiewicz (j n) : ℝ) / B n -
                  Function.leftLim (stepPath (τ n).increments (B n)) (σ n r)) + 1 / B n := by
              rw [← hm, leftLim_stepPath_vertexJumpTime]
              have hmin := Finset.inf'_le (τ n).lukasiewicz
                (Finset.mem_Ioc.mpr ⟨hn, le_rfl⟩)
              have hdiv := (div_le_div_iff_of_pos_right (hB n)).mpr
                (show (((Finset.Ioc (k n).val (j n).val).inf'
                  (Finset.nonempty_Ioc.2 hn) (τ n).lukasiewicz : ℤ) : ℝ) -
                    ((τ n).lukasiewicz (k n) : ℝ) ≤
                  ((τ n).lukasiewicz (j n) : ℝ) - ((τ n).lukasiewicz (k n) : ℝ) by
                    exact sub_le_sub_right (by exact_mod_cast hmin) _)
              unfold lukasiewiczCoord
              split
              · push_cast
                simp only [sub_div] at hdiv
                rw [add_div, sub_div]
                linarith
              · next h => exact (h hn).elim
            exact max_le_max hraw le_rfl
          · simp [lukasiewiczCoord, hn]
        have hz := squeeze_zero' (Eventually.of_forall fun n =>
          discreteTotalCoord_nonneg _ _ (hB n) _ _) hupper hmax
        simpa [endpointCoord] using hz
    · have hrq : ∀ᶠ n in atTop, q n < r := hend.1.eventually (Iio_mem_nhds htr)
      have hzero : ∀ᶠ n in atTop, discreteTotalCoord (τ n) (B n) (k n) (j n) = 0 := by
        filter_upwards [hrq, hmatch] with n hn hm
        have hle := index_le_of_aligned (τ n) (σ n) (k n) (j n) r (q n) rfl hm hn
        have hnot : ¬ k n < j n := not_lt_of_ge hle
        rw [discreteTotalCoord_eq_max _ _ (hB n)]
        simp [lukasiewiczCoord, hnot]
      have hz : Tendsto (fun n => discreteTotalCoord (τ n) (B n) (k n) (j n)) atTop
          (𝓝 0) := tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm)
      simpa [endpointCoord, excursionTotalCoord, htr.le, (not_le_of_gt htr)] using hz
  refine ⟨hmain, fun η hη hlt => ?_⟩
  filter_upwards [hmain.eventually (Ioi_mem_nhds hlt)] with n hn
  have hpos : 0 < discreteTotalCoord (τ n) (B n) (k n) (j n) := hη.trans hn
  have hp : ((τ n).dfsEquiv (k n)).val <+: ((τ n).dfsEquiv (j n)).val ∧
      k n ≠ j n := by
    by_contra hnot
    rw [discreteTotalCoord] at hpos
    have hc : ancestorCoord (τ n) ((τ n).dfsEquiv (k n)).val
        ((τ n).dfsEquiv (j n)).val = 0 := by
      rw [ancestorCoord]
      split
      · next hh =>
        apply (hnot ⟨hh.1, fun h => hh.2 ?_⟩).elim
        exact congrArg (fun z => (τ n).dfsEquiv z |>.val) h
      · rfl
    simp [hc] at hpos
  exact ⟨hp.1, hp.2, hn⟩

private theorem eventually_matched_of_coordinate_limit (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (hBtop : Tendsto B atTop atTop) (e : LoopExcursion)
    (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ)
    (j k : (n : ℕ) → Fin (τ n).size) (t r : unitInterval) (left : Bool)
    (hend : EndpointApproaches τ B e.1 σ j t left)
    (hk : Tendsto (fun n => (σ n).symm (vertexJumpTime (τ n) (k n))) atTop (𝓝 r))
    (x : ℝ) (hx : 0 < x)
    (hc : Tendsto (fun n => discreteTotalCoord (τ n) (B n) (k n) (j n)) atTop (𝓝 x)) :
    0 < excursionJump e.1 r ∧
      ∀ᶠ n in atTop, vertexJumpTime (τ n) (k n) = σ n r := by
  have _hend := hend
  have hinv : Tendsto (fun n => 1 / B n) atTop (𝓝 0) :=
    by simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
  have hlarge : ∀ᶠ n in atTop, x / 4 ≤
      |pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) (k n))| := by
    filter_upwards [hc.eventually (Ioi_mem_nhds (show x / 2 < x by linarith)),
      hinv.eventually (Iio_mem_nhds (show 0 < x / 4 by positivity))] with n hn hinvn
    have hpos : 0 < discreteTotalCoord (τ n) (B n) (k n) (j n) :=
      (half_pos hx).trans hn
    have hp : ((τ n).dfsEquiv (k n)).val <+: ((τ n).dfsEquiv (j n)).val ∧
        ((τ n).dfsEquiv (k n)).val ≠ ((τ n).dfsEquiv (j n)).val := by
      by_contra hnot
      rw [discreteTotalCoord] at hpos
      have hzero : ancestorCoord (τ n) ((τ n).dfsEquiv (k n)).val
          ((τ n).dfsEquiv (j n)).val = 0 := by
        rw [ancestorCoord]
        split
        · next hh => exact (hnot hh).elim
        · rfl
      simp [hzero] at hpos
    have hmem := ancestorCoord_mem_Icc (τ n) ((τ n).dfsEquiv (j n)).2 hp.1 hp.2
    have hoff := discrete_circumference_offset (τ n) (B n) (k n)
    let q := ancestorCoord (τ n) ((τ n).dfsEquiv (k n)).val ((τ n).dfsEquiv (j n)).val
    let c := childCount (τ n) ((τ n).dfsEquiv (k n)).val
    have hqc : q ≤ c := hmem.2
    have h1q : 1 ≤ q := hmem.1
    have h1c : 1 ≤ c := h1q.trans hqc
    have hpath : pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) (k n)) =
        (c : ℝ) / B n - 1 / B n := by
      dsimp only [c]
      calc
        pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) (k n)) =
            ((c : ℝ) + 1) / B n - 2 / B n := by linarith
        _ = (c : ℝ) / B n - 1 / B n := by ring
    have hnonneg : 0 ≤ pathJump (stepPath (τ n).increments (B n))
        (vertexJumpTime (τ n) (k n)) := by
      rw [hpath]
      have h1c' : (1 : ℝ) ≤ c := by exact_mod_cast h1c
      have hscale : 1 / B n ≤ (c : ℝ) / B n :=
        (div_le_div_iff_of_pos_right (hB n)).mpr h1c'
      linarith
    rw [abs_of_nonneg hnonneg, hpath]
    have hscale : (q : ℝ) / B n ≤ (c : ℝ) / B n :=
      (div_le_div_iff_of_pos_right (hB n)).mpr (by exact_mod_cast hqc)
    change x / 4 ≤ (c : ℝ) / B n - 1 / B n
    change x / 2 < (q : ℝ) / B n at hn
    linarith
  have hk' : Tendsto (fun n => vertexJumpTime (τ n) (k n)) atTop (𝓝 r) := by
    apply tendsto_subtype_rng.mpr
    have hkR := tendsto_subtype_rng.mp hk
    have hzero : Tendsto (fun n => |(vertexJumpTime (τ n) (k n) : ℝ) -
        ((σ n).symm (vertexJumpTime (τ n) (k n)) : ℝ)|) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) halign.1
      rw [← TimeChange.iSup_abs_sub_symm]
      have hb : BddAbove (Set.range fun q : unitInterval =>
          |((σ n).symm q : ℝ) - (q : ℝ)|) := by
        refine ⟨1, fun x hx => ?_⟩
        obtain ⟨q, rfl⟩ := hx
        exact TimeChange.abs_sub_le (σ n).symm zero_le_one q
      have hh := le_ciSup_of_le hb (vertexJumpTime (τ n) (k n)) le_rfl
      simpa only [abs_sub_comm] using hh
    have hdiff : Tendsto (fun n => (vertexJumpTime (τ n) (k n) : ℝ) -
        ((σ n).symm (vertexJumpTime (τ n) (k n)) : ℝ)) atTop (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq, sub_zero] using hzero
    simpa only [sub_add_cancel, zero_add] using hdiff.add hkR
  obtain ⟨hne, hm⟩ := macroscopic_jump_eventually_matched halign
    (fun n => vertexJumpTime (τ n) (k n)) r (x / 4) (by positivity) hk' hlarge
  have hr : 0 < excursionJump e.1 r := by
    apply lt_of_le_of_ne (excursionJump_nonneg e.1 e.2 |>.1 r)
    simpa only [pathJump, excursionJump] using Ne.symm hne
  exact ⟨hr, hm⟩

/-- Ingredient (b), closed conditions for arbitrary moving positive
coordinates, not just a preselected family: the limiting jump is an ancestor,
and its coordinate has the indicated value. Ingredient (c) prevents merging.
[CurienKortchemski2014] l. 1082–1095, blueprint §5(3b,c); endpoint side is explicit. -/
theorem ancestor_closed_conditions (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (hBtop : Tendsto B atTop atTop) (e : LoopExcursion)
    (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ)
    (j k : (n : ℕ) → Fin (τ n).size) (t r : unitInterval) (left : Bool)
    (hend : EndpointApproaches τ B e.1 σ j t left)
    (hk : Tendsto (fun n => (σ n).symm (vertexJumpTime (τ n) (k n))) atTop (𝓝 r))
    (x : ℝ) (hx : 0 < x)
    (hc : Tendsto (fun n => discreteTotalCoord (τ n) (B n) (k n) (j n))
      atTop (𝓝 x)) :
    excursionAncestor e.1 r t ∧ x = endpointCoord e.1 left r t := by
  obtain ⟨hr, hm⟩ := eventually_matched_of_coordinate_limit τ B hB hBtop e σ halign
    j k t r left hend hk x hx hc
  have hconv := (matched_ancestor_coordinates τ B hB hBtop e σ halign j k t r left hend
    hr hm).1
  have hxcoord : x = endpointCoord e.1 left r t := tendsto_nhds_unique hc hconv
  refine ⟨?_, hxcoord⟩
  by_contra hanc
  have hraw : excursionTotalCoord e.1 r t = 0 :=
    (excursionTotalCoord_spec e.1 e.2 r t).2.2.1 hanc
  by_cases hdiag : left = true ∧ r = t
  · simp [endpointCoord, hdiag] at hxcoord
    exact (ne_of_gt hx) hxcoord
  · simp only [endpointCoord, hdiag, hraw, ↓reduceIte] at hxcoord
    exact (ne_of_gt hx) hxcoord

private theorem exists_pathJump_bound (f : D 1 ℝ) : ∃ C : ℝ, ∀ t, |pathJump f t| ≤ C := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨2 * C, fun t => ?_⟩
  have hleft : dist (Function.leftLim f t) (f 0) ≤ C := by
    apply Metric.isClosed_closedBall.mem_of_mapClusterPt (mapClusterPt_leftLim f t)
    exact Eventually.of_forall fun s => hC s 0
  have ht : dist (f t) (f 0) ≤ C := hC t 0
  rw [pathJump, ← Real.dist_eq, dist_eq_norm]
  calc
    ‖f t - Function.leftLim f t‖ = dist (f t) (Function.leftLim f t) := (dist_eq_norm _ _).symm
    _ ≤ dist (f t) (f 0) + dist (Function.leftLim f t) (f 0) := by
      simpa [dist_comm] using dist_triangle (f t) (f 0) (Function.leftLim f t)
    _ ≤ 2 * C := by linarith

private theorem discrete_coord_le_jump (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (k j : Fin τ.size) : discreteTotalCoord τ B k j ≤
      pathJump (stepPath τ.increments B) (vertexJumpTime τ k) + 1 / B := by
  have hoff := discrete_circumference_offset τ B k
  have hpath : pathJump (stepPath τ.increments B) (vertexJumpTime τ k) + 1 / B =
      (childCount τ (τ.dfsEquiv k).1 : ℝ) / B := by
    have hp0 : pathJump (stepPath τ.increments B) (vertexJumpTime τ k) =
        ((childCount τ (τ.dfsEquiv k).1 : ℝ) + 1) / B - 2 / B := by linarith
    rw [hp0]
    ring
  rw [hpath]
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

private theorem leftLim_stepPath_ceil (x : List ℤ) (B : ℝ) {t : unitInterval}
    (ht : t ≠ 0) : Function.leftLim (stepPath x B) t =
      ((x.take (⌈(x.length : ℝ) * (t : ℝ)⌉ - 1).toNat).sum : ℝ) / B := by
  by_cases hx : x.length = 0
  · have hxnil : x = [] := List.length_eq_zero_iff.mp hx
    subst x
    have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
    have hnebot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    apply leftLim_eq_of_tendsto (h := hnebot)
    simp [stepPath]
  have ht0 : (0 : unitInterval) < t := bot_lt_iff_ne_bot.mpr ht
  have hnebot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  apply leftLim_eq_of_tendsto (h := hnebot)
  have hm : Tendsto (fun s : unitInterval => (x.length : ℝ) * (s : ℝ)) (𝓝[<] t)
      (𝓝[<] ((x.length : ℝ) * (t : ℝ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx))
  have hfloor := (tendsto_floor_left_pure_ceil_sub_one
    ((x.length : ℝ) * (t : ℝ))).comp hm
  have hlim := (tendsto_pure_nhds
    (fun z : ℤ => ((x.take z.toNat).sum : ℝ) / B)
    (⌈(x.length : ℝ) * (t : ℝ)⌉ - 1)).comp hfloor
  change Tendsto (fun s : unitInterval =>
    ((x.take ⌊(x.length : ℝ) * (s : ℝ)⌋₊).sum : ℝ) / B) (𝓝[<] t)
    (𝓝 (((x.take (⌈(x.length : ℝ) * (t : ℝ)⌉ - 1).toNat).sum : ℝ) / B))
  simpa only [Function.comp_def, Int.floor_toNat] using hlim

private theorem find_vertexJumpTime (τ : PlaneTree) (B : ℝ) (t : unitInterval)
    (hj : pathJump (stepPath τ.increments B) t ≠ 0) :
    ∃ i : Fin τ.size, vertexJumpTime τ i = t := by
  have ht : t ≠ 0 := by
    intro h
    subst t
    apply hj
    simp only [pathJump, leftLim_at_zero, sub_self]
  by_cases hz : (τ.size : ℝ) * (t : ℝ) ∈ Set.range (fun q : ℤ => (q : ℝ))
  · obtain ⟨q, hq⟩ := hz
    change (q : ℝ) = (τ.size : ℝ) * (t : ℝ) at hq
    have hqnonneg : 0 ≤ q := by
      have hzreal : 0 ≤ (q : ℝ) := by
        rw [hq]
        exact mul_nonneg (Nat.cast_nonneg _) t.2.1
      exact_mod_cast hzreal
    have hqposZ : 0 < q := by
      apply lt_of_le_of_ne hqnonneg
      intro heq
      apply ht
      apply Subtype.ext
      have hs : (τ.size : ℝ) * (t : ℝ) = 0 := by rw [← hq, ← heq]; norm_num
      exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr τ.size_pos.ne')
    have hqpos : 0 < q.toNat := by omega
    have hqle : q.toNat ≤ τ.size := by
      have hf := Nat.floor_le (show 0 ≤ (τ.size : ℝ) * (t : ℝ) from
        mul_nonneg (Nat.cast_nonneg _) t.2.1)
      have hfloor : ⌊(τ.size : ℝ) * (t : ℝ)⌋₊ = q.toNat := by
        rw [← hq]
        apply (Nat.floor_eq_iff (by positivity : 0 ≤ (q : ℝ))).mpr
        have hqnat' : (q.toNat : ℝ) = (q : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hqnonneg)
        rw [hqnat']
        exact ⟨le_rfl, by norm_num⟩
      rw [hfloor] at hf
      have htmax : (τ.size : ℝ) * (t : ℝ) ≤ τ.size := by
        nlinarith [mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg (α := ℝ) τ.size)]
      exact_mod_cast hf.trans htmax
    let i : Fin τ.size := ⟨q.toNat - 1, by omega⟩
    refine ⟨i, ?_⟩
    apply Subtype.ext
    change ((q.toNat - 1 : ℕ) + 1 : ℝ) / τ.size = (t : ℝ)
    have hsucc : q.toNat - 1 + 1 = q.toNat := by omega
    have hsucc' : ((q.toNat - 1 : ℕ) : ℝ) + 1 = (q.toNat : ℝ) := by
      exact_mod_cast hsucc
    rw [hsucc']
    apply (div_eq_iff (Nat.cast_ne_zero.mpr τ.size_pos.ne')).mpr
    have hqnat : (q.toNat : ℝ) = (q : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hqnonneg)
    rw [hqnat, hq]
    ring
  · exfalso
    apply hj
    have hc := (Int.ceil_eq_floor_add_one_iff_notMem
      ((τ.size : ℝ) * (t : ℝ))).mpr hz
    rw [← length_increments τ] at hc
    rw [pathJump, leftLim_stepPath_ceil _ _ ht]
    change ((τ.increments.take ⌊(τ.increments.length : ℝ) * (t : ℝ)⌋₊).sum : ℝ) / B -
      ((τ.increments.take
        (⌈(τ.increments.length : ℝ) * (t : ℝ)⌉ - 1).toNat).sum : ℝ) / B = 0
    rw [hc]
    simp only [add_sub_cancel_right, Int.floor_toNat, sub_self]

/-- Finite selected terms match exactly, including the union for two
unrelated endpoints. Ingredients (a)–(d), [CurienKortchemski2014] l. 1082–1095,1113–1119;
blueprint §5(3). Injectivity prevents merging, exact image excludes extra terms. -/
theorem selected_ancestor_matching (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (hBtop : Tendsto B atTop atTop) (e : LoopExcursion)
    (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ)
    (i j : (n : ℕ) → Fin (τ n).size) (s t : unitInterval) (a b : Bool)
    (hi : EndpointApproaches τ B e.1 σ i s a)
    (hj : EndpointApproaches τ B e.1 σ j t b)
    (η : ℝ) (hη : 0 < η)
    (havoid : ∀ r, endpointCoord e.1 a r s ≠ η ∧ endpointCoord e.1 b r t ≠ η) :
    ∃ (S : Finset unitInterval) (k : (n : ℕ) → unitInterval → Fin (τ n).size),
      (S : Set unitInterval) = selectedCoordinates e.1 a s η ∪
        selectedCoordinates e.1 b t η ∧
      (∀ᶠ n in atTop, Set.InjOn (k n) (S : Set unitInterval) ∧
        (∀ r ∈ S, vertexJumpTime (τ n) (k n r) = σ n r) ∧
        (∀ l : Fin (τ n).size,
          (l ∈ discreteSelected (τ n) (B n) (i n) η ↔
            ∃ r ∈ S, k n r = l ∧ η < endpointCoord e.1 a r s) ∧
          (l ∈ discreteSelected (τ n) (B n) (j n) η ↔
            ∃ r ∈ S, k n r = l ∧ η < endpointCoord e.1 b r t))) ∧
      (∀ r ∈ S,
        Tendsto (fun n => discreteTotalCoord (τ n) (B n) (k n r) (i n)) atTop
          (𝓝 (endpointCoord e.1 a r s)) ∧
        Tendsto (fun n => discreteTotalCoord (τ n) (B n) (k n r) (j n)) atTop
          (𝓝 (endpointCoord e.1 b r t))) := by
  have hfa : (selectedCoordinates e.1 a s η).Finite := by
    apply (finite_gt_of_summable _ (summable_excursionTotalCoord e.1 e.2 s) hη).subset
    intro r hr
    change η < endpointCoord e.1 a r s at hr
    by_cases hd : a = true ∧ r = s
    · exact ((not_lt_of_ge hη.le) (by simpa [endpointCoord, hd] using hr)).elim
    · simpa [endpointCoord, hd] using hr
  have hfb : (selectedCoordinates e.1 b t η).Finite := by
    apply (finite_gt_of_summable _ (summable_excursionTotalCoord e.1 e.2 t) hη).subset
    intro r hr
    change η < endpointCoord e.1 b r t at hr
    by_cases hd : b = true ∧ r = t
    · exact ((not_lt_of_ge hη.le) (by simpa [endpointCoord, hd] using hr)).elim
    · simpa [endpointCoord, hd] using hr
  let S := hfa.toFinset ∪ hfb.toFinset
  have hSset : (S : Set unitInterval) = selectedCoordinates e.1 a s η ∪
      selectedCoordinates e.1 b t η := by
    ext r
    simp [S]
  have hjump (r : unitInterval) (hr : r ∈ S) : 0 < excursionJump e.1 r := by
    change r ∈ (S : Set unitInterval) at hr
    rw [hSset] at hr
    have hcoord : η < endpointCoord e.1 a r s ∨ η < endpointCoord e.1 b r t := hr
    have hpos := hcoord.elim (fun h => h.trans_le ((endpointCoord_le_raw e a r s).trans
      (excursionTotalCoord_spec e.1 e.2 r s).1.2)) (fun h =>
      h.trans_le ((endpointCoord_le_raw e b r t).trans
        (excursionTotalCoord_spec e.1 e.2 r t).1.2))
    exact hη.trans hpos
  have hjnz : ∀ r ∈ S, pathJump e.1 r ≠ 0 := fun r hr => by
    simpa only [pathJump, excursionJump] using (hjump r hr).ne'
  obtain ⟨hinj, hm, hnz⟩ := finite_jump_matching halign S hjnz
  let k : (n : ℕ) → unitInterval → Fin (τ n).size := fun n r =>
    if h : ∃ l : Fin (τ n).size, vertexJumpTime (τ n) l = σ n r then h.choose else
      ⟨0, (τ n).size_pos⟩
  have hkmatch : ∀ᶠ n in atTop, ∀ r ∈ S, vertexJumpTime (τ n) (k n r) = σ n r := by
    rw [eventually_all_finset]
    intro r hr
    filter_upwards [hnz] with n hn
    have hex := find_vertexJumpTime (τ n) (B n) (σ n r) (hn r hr)
    simp only [k, hex, dite_true]
    exact hex.choose_spec
  have hcoords_a (r : unitInterval) (hr : r ∈ S) :=
    matched_ancestor_coordinates τ B hB hBtop e σ halign i (fun n => k n r)
      s r a hi (hjump r hr) (hkmatch.mono fun _ h => h r hr)
  have hcoords_b (r : unitInterval) (hr : r ∈ S) :=
    matched_ancestor_coordinates τ B hB hBtop e σ halign j (fun n => k n r)
      t r b hj (hjump r hr) (hkmatch.mono fun _ h => h r hr)
  have hcoordlim : ∀ r ∈ S,
      Tendsto (fun n => discreteTotalCoord (τ n) (B n) (k n r) (i n)) atTop
        (𝓝 (endpointCoord e.1 a r s)) ∧
      Tendsto (fun n => discreteTotalCoord (τ n) (B n) (k n r) (j n)) atTop
        (𝓝 (endpointCoord e.1 b r t)) := by
    intro r hr
    exact ⟨(hcoords_a r hr).1, (hcoords_b r hr).1⟩
  have hfor_a : ∀ᶠ n in atTop, ∀ r ∈ S, η < endpointCoord e.1 a r s →
      η < discreteTotalCoord (τ n) (B n) (k n r) (i n) := by
    rw [eventually_all_finset]
    intro r hr
    by_cases hlt : η < endpointCoord e.1 a r s
    · exact (hcoords_a r hr).2 η hη hlt |>.mono fun _ h _ => h.2.2
    · exact Eventually.of_forall fun _ h => (hlt h).elim
  have hfor_b : ∀ᶠ n in atTop, ∀ r ∈ S, η < endpointCoord e.1 b r t →
      η < discreteTotalCoord (τ n) (B n) (k n r) (j n) := by
    rw [eventually_all_finset]
    intro r hr
    by_cases hlt : η < endpointCoord e.1 b r t
    · exact (hcoords_b r hr).2 η hη hlt |>.mono fun _ h _ => h.2.2
    · exact Eventually.of_forall fun _ h => (hlt h).elim
  have hinv : Tendsto (fun n => 1 / B n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
  obtain ⟨C, hC⟩ := exists_pathJump_bound e.1
  have hbound : ∀ᶠ n in atTop, ∀ l : Fin (τ n).size,
      discreteTotalCoord (τ n) (B n) l (i n) ∈ Icc 0 (C + 3) := by
    filter_upwards [halign.2.eventually (Iio_mem_nhds zero_lt_one),
      hinv.eventually (Iio_mem_nhds zero_lt_one)] with n hn hinvn l
    have hle := discrete_coord_le_jump (τ n) (B n) (hB n) l (i n)
    have hnonneg := discreteTotalCoord_nonneg (τ n) (B n) (hB n) l (i n)
    refine ⟨hnonneg, ?_⟩
    have hjumpbdd := aligned_pathJump_abs_sub_le (stepPath (τ n).increments (B n))
      e.1 (σ n) ((σ n).symm (vertexJumpTime (τ n) l))
    rw [(σ n).apply_symm_apply] at hjumpbdd
    have htri : |pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) l)| ≤
        |pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) l) -
          pathJump e.1 ((σ n).symm (vertexJumpTime (τ n) l))| +
            |pathJump e.1 ((σ n).symm (vertexJumpTime (τ n) l))| := by
      simpa only [sub_add_cancel] using abs_add_le
        (pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) l) -
          pathJump e.1 ((σ n).symm (vertexJumpTime (τ n) l)))
        (pathJump e.1 ((σ n).symm (vertexJumpTime (τ n) l)))
    have hc := hC ((σ n).symm (vertexJumpTime (τ n) l))
    have hpos : 0 ≤ pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) l) +
        1 / B n := le_trans hnonneg hle
    linarith [le_abs_self (pathJump (stepPath (τ n).increments (B n))
      (vertexJumpTime (τ n) l))]
  have hboundj : ∀ᶠ n in atTop, ∀ l : Fin (τ n).size,
      discreteTotalCoord (τ n) (B n) l (j n) ∈ Icc 0 (C + 3) := by
    filter_upwards [halign.2.eventually (Iio_mem_nhds zero_lt_one),
      hinv.eventually (Iio_mem_nhds zero_lt_one)] with n hn hinvn l
    have hle := discrete_coord_le_jump (τ n) (B n) (hB n) l (j n)
    have hnonneg := discreteTotalCoord_nonneg (τ n) (B n) (hB n) l (j n)
    refine ⟨hnonneg, ?_⟩
    have hjumpbdd := aligned_pathJump_abs_sub_le (stepPath (τ n).increments (B n))
      e.1 (σ n) ((σ n).symm (vertexJumpTime (τ n) l))
    rw [(σ n).apply_symm_apply] at hjumpbdd
    have htri : |pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) l)| ≤
        |pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) l) -
          pathJump e.1 ((σ n).symm (vertexJumpTime (τ n) l))| +
            |pathJump e.1 ((σ n).symm (vertexJumpTime (τ n) l))| := by
      simpa only [sub_add_cancel] using abs_add_le
        (pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) l) -
          pathJump e.1 ((σ n).symm (vertexJumpTime (τ n) l)))
        (pathJump e.1 ((σ n).symm (vertexJumpTime (τ n) l)))
    have hc := hC ((σ n).symm (vertexJumpTime (τ n) l))
    have hpos : 0 ≤ pathJump (stepPath (τ n).increments (B n)) (vertexJumpTime (τ n) l) +
        1 / B n := le_trans hnonneg hle
    linarith [le_abs_self (pathJump (stepPath (τ n).increments (B n))
      (vertexJumpTime (τ n) l))]
  have hnoextra (j' : (n : ℕ) → Fin (τ n).size) (t' : unitInterval) (b' : Bool)
    (hend : EndpointApproaches τ B e.1 σ j' t' b')
    (hbnd : ∀ᶠ n in atTop, ∀ l : Fin (τ n).size,
      discreteTotalCoord (τ n) (B n) l (j' n) ∈ Icc 0 (C + 3))
    (hmem : ∀ r, η < endpointCoord e.1 b' r t' → r ∈ S)
    (havoid' : ∀ r, endpointCoord e.1 b' r t' ≠ η) :
      ∀ᶠ n in atTop, ∀ l : Fin (τ n).size, l ∈ discreteSelected (τ n) (B n) (j' n) η →
        ∃ r ∈ S, k n r = l ∧ η < endpointCoord e.1 b' r t' := by
    by_contra hnot
    have hfreq := Filter.not_eventually.mp hnot
    push Not at hfreq
    obtain ⟨φ, hφ, hextra⟩ := extraction_of_frequently_atTop hfreq
    let l : (n : ℕ) → Fin (τ (φ n)).size := fun n => (hextra n).choose
    have hl (n : ℕ) := (hextra n).choose_spec
    let q := fun n => (σ (φ n)).symm (vertexJumpTime (τ (φ n)) (l n))
    obtain ⟨r, ψ, hψ, hqr⟩ := CompactSpace.tendsto_subseq q
    let z := fun n => discreteTotalCoord (τ (φ (ψ n))) (B (φ (ψ n)))
      (l (ψ n)) (j' (φ (ψ n)))
    have hzfreq : ∃ᶠ n in atTop, z n ∈ Icc 0 (C + 3) := by
      apply (hψ.tendsto_atTop.eventually (hφ.tendsto_atTop.eventually hbnd)).frequently.mono
      intro n hn
      exact hn (l (ψ n))
    obtain ⟨x, hxIcc, χ, hχ, hx⟩ := isCompact_Icc.tendsto_subseq' hzfreq
    let θ := φ ∘ ψ ∘ χ
    have hθ : StrictMono θ := hφ.comp (hψ.comp hχ)
    have hθtop := hθ.tendsto_atTop
    have hθalign : JumpAligned (fun n => stepPath (τ (θ n)).increments (B (θ n)))
        e.1 (fun n => σ (θ n)) := ⟨halign.1.comp hθtop, halign.2.comp hθtop⟩
    have hθend : EndpointApproaches (fun n => τ (θ n)) (fun n => B (θ n)) e.1
        (fun n => σ (θ n)) (fun n => j' (θ n)) t' b' :=
      ⟨hend.1.comp hθtop, hend.2.comp hθtop⟩
    have hθk : Tendsto (fun n => (σ (θ n)).symm (vertexJumpTime (τ (θ n))
        (l (ψ (χ n))))) atTop (𝓝 r) := by
      change Tendsto (q ∘ ψ ∘ χ) atTop (𝓝 r)
      exact hqr.comp hχ.tendsto_atTop
    have hθc : Tendsto (fun n => discreteTotalCoord (τ (θ n)) (B (θ n))
        (l (ψ (χ n))) (j' (θ n))) atTop (𝓝 x) := by
      change Tendsto (z ∘ χ) atTop (𝓝 x)
      exact hx
    have hxη : η ≤ x := by
      apply ge_of_tendsto hx
      apply Eventually.of_forall
      intro n
      exact ((Finset.mem_filter.mp (hl (ψ (χ n))).1).2).le
    have hxpos : 0 < x := hη.trans_le hxη
    obtain ⟨hr, hm⟩ := eventually_matched_of_coordinate_limit (fun n => τ (θ n))
      (fun n => B (θ n)) (fun n => hB (θ n)) (hBtop.comp hθtop) e (fun n => σ (θ n)) hθalign
      (fun n => j' (θ n)) (fun n => l (ψ (χ n))) t' r b' hθend hθk x hxpos hθc
    have hcl := ancestor_closed_conditions (fun n => τ (θ n)) (fun n => B (θ n))
      (fun n => hB (θ n)) (hBtop.comp hθtop) e (fun n => σ (θ n)) hθalign (fun n => j' (θ n))
      (fun n => l (ψ (χ n))) t' r b' hθend hθk x hxpos hθc
    have hxne : x ≠ η := by
      intro heq
      apply havoid' r
      exact hcl.2.symm.trans heq
    have hηx : η < x := lt_of_le_of_ne hxη (Ne.symm hxne)
    have hrS : r ∈ S := hmem r (by rw [← hcl.2]; exact hηx)
    obtain ⟨n, hn, hgn⟩ := (hm.and (hθtop.eventually hkmatch)).exists
    have hkl : k (θ n) r = l (ψ (χ n)) := by
      apply vertexJumpTime_injective (τ (θ n))
      exact (hgn r hrS).trans hn.symm
    have hle := (hl (ψ (χ n))).2 r hrS hkl
    rw [← hcl.2] at hle
    exact (not_le_of_gt hηx) hle

  refine ⟨S, k, hSset, ?_, hcoordlim⟩
  · filter_upwards [hkmatch, hfor_a, hfor_b,
      hnoextra i s a hi hbound (fun r hr => by
        apply Finset.mem_union_left
        exact hfa.mem_toFinset.mpr hr) (fun r => (havoid r).1),
      hnoextra j t b hj hboundj (fun r hr => by
        apply Finset.mem_union_right
        exact hfb.mem_toFinset.mpr hr) (fun r => (havoid r).2)] with n hm hfa' hfb' hea heb
    refine ⟨?_, hm, fun l => ⟨?_, ?_⟩⟩
    · intro r hr q hq heq
      apply hinj n hr hq
      rw [← hm r hr, ← hm q hq, heq]
    · constructor
      · exact hea l
      · rintro ⟨r, hr, hkl, hlt⟩
        rw [discreteSelected, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa only [hkl] using hfa' r hr hlt⟩
    · constructor
      · exact heb l
      · rintro ⟨r, hr, hkl, hlt⟩
        rw [discreteSelected, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa only [hkl] using hfb' r hr hlt⟩

/-- Mixed terms: replacing a small coordinate by zero costs at most
that coordinate, for either endpoint. [CurienKortchemski2014] l. 1100–1105; blueprint §5(4).
The whole term δ(a,b) need not be ≤b. -/
theorem mixed_term_error_le (L a b : ℝ) (hL : 0 ≤ L)
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    |loopCircleDist L a b - loopCircleDist L a 0| ≤ b ∧
    |loopCircleDist L a b - loopCircleDist L 0 b| ≤ a := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  constructor
  · simpa [abs_of_nonneg hb.1] using abs_loopCircleDist_sub_le L a b 0 hL ha hb h0
  · have h := abs_loopCircleDist_sub_le L b a 0 hL hb ha h0
    rw [(loopCircleDist_laws L hL b a 0 hb ha h0).2.2.1,
      (loopCircleDist_laws L hL b 0 0 hb h0 h0).2.2.1] at h
    simpa [abs_of_nonneg ha.1] using h

end BGW.Looptrees
