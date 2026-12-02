/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxTree
public import BGW.BranchingRandomWalk.CriticalBinaryStoppedLine

/-!
# Regrouping the addressed ladder characteristics

Each vertex of the stopped line crosses the threshold from a unique preceding
ladder vertex. A finite line lets us exchange the two sums over these crossings.
-/

public section

noncomputable section

open BGW.LocallyFinite

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- The original vertices reached by iteration of strict lower exits. -/
@[expose] def rawLadderTree (ω : ReproductionField) : Set Address :=
  ⋃ n : ℕ, Nat.rec ({[]} : Set Address)
    (fun _ prev => {v | ∃ a ∈ prev, v ∈ ladderChildren ω a}) n

/-- Any sequence obeying the strict-exit recursion gives the same raw ladder tree. -/
theorem rawLadderTree_eq_of_generations (ω : ReproductionField) (g : ℕ → Set Address)
    (h0 : g 0 = {[]}) (hs : ∀ n, g (n + 1) = {v | ∃ u ∈ g n, v ∈ ladderChildren ω u}) :
    (⋃ n, g n) = rawLadderTree ω := by
  have hg : g = fun n => Nat.rec ({[]} : Set Address)
      (fun _ prev => {v | ∃ a ∈ prev, v ∈ ladderChildren ω a}) n := by
    funext n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hs n, ih]
  rw [hg]
  rfl

/-- Local finiteness is preserved by identifying two enumerations of the ladder generations. -/
theorem rawLadderTree_localFinite (ω : ReproductionField) (g : ℕ → Set Address)
    (h0 : g 0 = {[]}) (hs : ∀ n, g (n + 1) = {v | ∃ u ∈ g n, v ∈ ladderChildren ω u})
    (h : ∀ a ∈ ⋃ n, g n, (ladderChildren ω a).Finite) :
    ∀ a ∈ rawLadderTree ω, (ladderChildren ω a).Finite := by
  rwa [rawLadderTree_eq_of_generations ω g h0 hs] at h

/-- Tilt-one time at an original vertex. -/
@[expose] def ladderTime (ω : ReproductionField) (u : Address) : ℝ :=
  -(criticalBinaryTilt * position 0 ω u)

private theorem present_take {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j u ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [present_cons] at hu ⊢
      exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩
private theorem mem_ladderTree_of_child {ω : ReproductionField} {u v : Address}
    (hu : u ∈ rawLadderTree ω) (hchild : v ∈ ladderChildren ω u) :
    v ∈ rawLadderTree ω := by
  simp only [rawLadderTree, Set.mem_iUnion] at hu ⊢; obtain ⟨n, hn⟩ := hu
  exact ⟨n + 1, u, hn, hchild⟩
private theorem exists_ladder_parent (ω : ReproductionField) (v : Address)
    (hpresent : Present (tree ω) v)
    (hrecord : ∀ k < v.length, position 0 ω v < position 0 ω (v.take k))
    (hv : v ≠ []) :
    ∃ k < v.length, v.take k ∈ rawLadderTree ω ∧
      v ∈ ladderChildren ω (v.take k) ∧
      ∀ j < v.length, position 0 ω (v.take k) ≤ position 0 ω (v.take j) := by
  classical
  induction hn : v.length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    subst n
    have hne : (Finset.range v.length).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (by simpa using hv))⟩
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.range v.length)
      (fun k => position 0 ω (v.take k)) hne
    have hex : ∃ k, k < v.length ∧ ∀ j < v.length,
        position 0 ω (v.take k) ≤ position 0 ω (v.take j) := by
      refine ⟨m, Finset.mem_range.mp hm, ?_⟩
      intro j hj; exact hmin j (Finset.mem_range.mpr hj)
    let k := Nat.find hex; have hk := Nat.find_spec hex
    have hkrecord : ∀ j < k, position 0 ω (v.take k) < position 0 ω (v.take j) := by
      intro j hj
      have hjk : j < v.length := hj.trans hk.1
      refine lt_of_le_of_ne (hk.2 j hjk) ?_
      intro heq
      have hp : j < v.length ∧ ∀ l < v.length,
          position 0 ω (v.take j) ≤ position 0 ω (v.take l) := by
        refine ⟨hjk, fun l hl => ?_⟩
        rw [← heq]
        exact hk.2 l hl
      have := Nat.find_min' hex hp
      omega
    have hparentmem : v.take k ∈ rawLadderTree ω := by
      by_cases hnil : v.take k = []
      · rw [hnil, rawLadderTree]; refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        rfl
      · obtain ⟨l, hl, hmem, hchild, hminl⟩ := ih (v.take k).length
          (by simp only [List.length_take]; omega) (v.take k)
          (present_take hpresent k) (by
            intro j hj
            simp only [List.length_take] at hj
            have hjk : j < k := by omega
            simpa [List.take_take, Nat.min_eq_left hjk.le] using hkrecord j hjk) hnil rfl
        exact mem_ladderTree_of_child hmem hchild
    refine ⟨k, hk.1, hparentmem, ?_, hk.2⟩
    exact ⟨List.take_prefix k v, by simp only [List.length_take]; omega, hpresent,
      fun j hkj hj => hk.2 j hj, hrecord k hk.1⟩
private def criticalLadderCrossing (s : ℝ) (ω : ReproductionField) (u v : Address) : Prop :=
  u ∈ rawLadderTree ω ∧ 0 ≤ s - ladderTime ω u ∧
    v ∈ ladderChildren ω u ∧ s - ladderTime ω u < ladderAge u v ω
private theorem criticalBinaryTilt_pos : 0 < criticalBinaryTilt :=
  sharedShiftCriticalTilt_pos (by norm_num)
private theorem ladderPosition_le_iff (s : ℝ) (ω : ReproductionField) (u : Address) :
    ladderTime ω u ≤ s ↔ -(s / criticalBinaryTilt) ≤ position 0 ω u := by
  have hrho := criticalBinaryTilt_pos
  have hdiv := mul_div_cancel₀ s hrho.ne'; simp only [ladderTime]
  constructor <;> intro h <;> nlinarith
private theorem lt_ladderPosition_iff (s : ℝ) (ω : ReproductionField) (v : Address) :
    s < ladderTime ω v ↔ position 0 ω v < -(s / criticalBinaryTilt) := by
  have hrho := criticalBinaryTilt_pos
  have hdiv := mul_div_cancel₀ s hrho.ne'; simp only [ladderTime]
  constructor <;> intro h <;> nlinarith
private theorem exists_crossing_iff {s : ℝ} (hs : 0 ≤ s) (ω : ReproductionField)
    (v : Address) : (∃ u, criticalLadderCrossing s ω u v) ↔
      v ∈ criticalStoppedLine (s / criticalBinaryTilt) ω := by
  constructor
  · rintro ⟨u, hu, hxu, hchild, hcross⟩
    have hupos : -(s / criticalBinaryTilt) ≤ position 0 ω u :=
      (ladderPosition_le_iff s ω u).mp (sub_nonneg.mp hxu)
    have hvneg : position 0 ω v < -(s / criticalBinaryTilt) :=
      (lt_ladderPosition_iff s ω v).mp (by
        change s - ladderTime ω u < ladderTime ω v - ladderTime ω u at hcross
        rw [sub_lt_sub_iff_right] at hcross
        exact hcross)
    simp only [criticalStoppedLine, Set.mem_ofPred_eq]
    refine ⟨hchild.2.2.1, ?_, hvneg⟩
    intro k hk
    by_cases hku : k < u.length
    · have hlt := strictRecord_of_mem_ladder ω u hu k hku
      have htake : u.take k = v.take k := by
        rw [List.prefix_iff_eq_take.mp hchild.1, List.take_take, Nat.min_eq_left hku.le]
      rw [htake] at hlt
      exact hupos.trans hlt.le
    · exact hupos.trans (hchild.2.2.2.1 k (Nat.le_of_not_gt hku) hk)
  · intro hv; have hv' := hv
    simp only [criticalStoppedLine, Set.mem_ofPred_eq] at hv'
    have hrecord : ∀ k < v.length, position 0 ω v < position 0 ω (v.take k) :=
      fun k hk => hv'.2.2.trans_le (hv'.2.1 k hk)
    have hvne : v ≠ [] := by
      intro hnil
      subst v
      have hnonneg : 0 ≤ s / criticalBinaryTilt := div_nonneg hs criticalBinaryTilt_pos.le
      have := hv'.2.2
      simp only [position] at this
      linarith
    obtain ⟨k, hk, humem, hchild, hmin⟩ := exists_ladder_parent ω v hv'.1 hrecord hvne
    refine ⟨v.take k, humem, ?_, hchild, ?_⟩
    · have hupos := hv'.2.1 k hk
      exact sub_nonneg.mpr ((ladderPosition_le_iff s ω (v.take k)).mpr hupos)
    · have hvlt := (lt_ladderPosition_iff s ω v).mpr hv'.2.2
      change s - ladderTime ω (v.take k) <
        ladderTime ω v - ladderTime ω (v.take k)
      rwa [sub_lt_sub_iff_right]
private theorem crossing_unique {s : ℝ} {ω : ReproductionField} {u u' v : Address}
    (hu : criticalLadderCrossing s ω u v) (hu' : criticalLadderCrossing s ω u' v) :
    u = u' := by
  obtain ⟨hu, _, huv, _⟩ := hu
  obtain ⟨hu', _, hu'v, _⟩ := hu'
  exact strictRecord_parent_unique (position 0 ω) huv.1 hu'v.1 huv.2.1 hu'v.2.1
    (strictRecord_of_mem_ladder ω u hu) (strictRecord_of_mem_ladder ω u' hu')
    huv.2.2.2.1 hu'v.2.2.2.1

open scoped Classical in
private def criticalLadderCrossingTerm (s : ℝ) (ω : ReproductionField)
    (F : Address → Address → ℝ) (u v : Address) : ℝ :=
  if criticalLadderCrossing s ω u v then F u v else 0
private theorem finite_prefix_pairs (v : Address) :
    ((fun u => (u, v)) '' {u : Address | u <+: v}).Finite := by
  apply Set.Finite.image
  apply (Set.finite_range (fun k : Fin (v.length + 1) => v.take k)).subset
  intro u hu
  have hlen := List.IsPrefix.length_le hu
  refine ⟨⟨u.length, Nat.lt_succ_of_le hlen⟩, ?_⟩
  exact (List.prefix_iff_eq_take.mp hu).symm
private theorem finite_support_crossingTerm {s : ℝ} (hs : 0 ≤ s)
    (ω : ReproductionField) (F : Address → Address → ℝ)
    (hfin : (criticalStoppedLine (s / criticalBinaryTilt) ω).Finite) :
    (Function.support (Function.uncurry (criticalLadderCrossingTerm s ω F))).Finite := by
  let line := criticalStoppedLine (s / criticalBinaryTilt) ω
  have hCover : (⋃ v ∈ line, (fun u => (u, v)) '' {u : Address | u <+: v}).Finite :=
    hfin.biUnion (fun v _ => finite_prefix_pairs v)
  apply hCover.subset
  rintro ⟨u, v⟩ huv
  simp only [Function.uncurry, criticalLadderCrossingTerm, Function.support,
    Set.mem_ofPred_eq] at huv
  by_cases hcross : criticalLadderCrossing s ω u v
  · have hv : v ∈ line := (exists_crossing_iff hs ω v).mp ⟨u, hcross⟩
    simp only [Set.mem_iUnion]
    exact ⟨v, hv, u, hcross.2.2.1.1, rfl⟩
  · simp [hcross] at huv
private theorem tsum_crossingTerm {s : ℝ} (hs : 0 ≤ s) (ω : ReproductionField)
    (F : Address → Address → ℝ) (D : Address → ℝ)
    (hweight : ∀ u v, F u v = D v) (v : Address) :
    (∑' u, criticalLadderCrossingTerm s ω F u v) =
      (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator D v := by
  classical
  by_cases hv : v ∈ criticalStoppedLine (s / criticalBinaryTilt) ω
  · obtain ⟨u, hu⟩ := (exists_crossing_iff hs ω v).mpr hv
    rw [tsum_eq_single u]
    · simp [criticalLadderCrossingTerm, hu, hweight u v, Set.indicator, hv]
    · intro w hw
      by_cases hwcross : criticalLadderCrossing s ω w v
      · exact (hw (crossing_unique hwcross hu)).elim
      · simp [criticalLadderCrossingTerm, hwcross]
  · have hzero : ∀ u, criticalLadderCrossingTerm s ω F u v = 0 := by
      intro u
      by_cases hu : criticalLadderCrossing s ω u v
      · exact (hv ((exists_crossing_iff hs ω v).mp ⟨u, hu⟩)).elim
      · simp [criticalLadderCrossingTerm, hu]
    simp [hzero, Set.indicator, hv]
private theorem regroup_tsum {s : ℝ} (hs : 0 ≤ s) (ω : ReproductionField)
    (F : Address → Address → ℝ) (D : Address → ℝ)
    (hweight : ∀ u v, F u v = D v)
    (hfin : (criticalStoppedLine (s / criticalBinaryTilt) ω).Finite) :
    (∑' u, ∑' v, criticalLadderCrossingTerm s ω F u v) =
      ∑' v, (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator D v := by
  have hsummable : Summable (Function.uncurry (criticalLadderCrossingTerm s ω F)) :=
    summable_of_hasFiniteSupport (finite_support_crossingTerm hs ω F hfin)
  rw [← hsummable.tsum_comm]
  exact tsum_congr (tsum_crossingTerm hs ω F D hweight)
open scoped Classical in
/-- A sum over the children that cross a local age, with a weight on the signed age difference.
The real `tsum` defaults to zero for a nonsummable family. -/
@[expose] def weightedCrossing (ω : ReproductionField) (K : ℝ → ℝ) (u : Address)
    (x : ℝ) : ℝ :=
  if 0 ≤ x then ∑' v : Address,
    {v | v ∈ ladderChildren ω u ∧ x < ladderAge u v ω}.indicator (fun v =>
      K (x - ladderAge u v ω)) v
  else 0

/-- A characteristic on the readdressed tree regroups onto the original stopped line
once each present address is identified with its original ladder vertex. -/
theorem addressed_regrouping {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) (p : Ω) (ω : ReproductionField)
    (a : Address → Address) (s : ℝ) (hs : 0 ≤ s)
    (hfin : (criticalStoppedLine (s / criticalBinaryTilt) ω).Finite)
    (hbij : Set.BijOn a {u | Present (M.tree p) u} (rawLadderTree ω))
    (hb : ∀ u, Present (M.tree p) u → M.birthTime p u = ladderTime ω (a u))
    (K : ℝ → ℝ)
    (hc : ∀ u, Present (M.tree p) u → χ p u = weightedCrossing ω K (a u)) :
    M.characteristicSum χ s p = ∑' v : Address,
      (criticalStoppedLine (s / criticalBinaryTilt) ω).indicator
        (fun v => K (s - ladderTime ω v)) v := by
  classical
  let F (u : Address) := weightedCrossing ω K u (s - ladderTime ω u)
  let e := Equiv.ofBijective _ hbij.bijective
  rw [M.characteristicSum_eq]
  change (∑' u : Address, {v | Present (M.tree p) v}.indicator
    (fun v => χ p v (s - M.birthTime p v)) u) = _
  rw [← tsum_subtype]
  calc
    _ = ∑' u : {u | Present (M.tree p) u}, F (e u) := by
      apply tsum_congr
      intro u
      change χ p u (s - M.birthTime p u) = F (a u)
      rw [hc u u.property, hb u u.property]
    _ = ∑' v : rawLadderTree ω, F v := e.tsum_eq (fun v : rawLadderTree ω => F v)
    _ = _ := by
      rw [tsum_subtype (s := rawLadderTree ω)]
      let D (v : Address) := K (s - ladderTime ω v)
      rw [← regroup_tsum hs ω (fun _ => D) D (fun _ _ => rfl) hfin]
      apply tsum_congr
      intro u
      by_cases hu : u ∈ rawLadderTree ω
      · rw [Set.indicator_of_mem hu]
        by_cases hx : 0 ≤ s - ladderTime ω u
        · simp only [F, weightedCrossing, ite_eq_left hx]
          apply tsum_congr
          intro v
          have he : (s - ladderTime ω u) - ladderAge u v ω = s - ladderTime ω v := by
            unfold ladderAge ladderTime
            ring
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, he, criticalLadderCrossingTerm,
            criticalLadderCrossing, hu, hx, true_and, D]
        · simp only [F, weightedCrossing, ite_eq_right hx, criticalLadderCrossingTerm,
            criticalLadderCrossing, hx, false_and, and_false, ite_false, tsum_zero]
      · simp [criticalLadderCrossingTerm, criticalLadderCrossing, hu]

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
