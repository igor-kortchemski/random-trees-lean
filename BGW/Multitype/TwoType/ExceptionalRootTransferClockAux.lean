/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferPathAux

import all BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootPathAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferCondLawAux

/-!
# White-child clocks of the dominant graft

In black depth-first order the white-child counts of a black-rooted tree are the root degree
followed by the counts of its black grafts. The selected graft is therefore a contiguous block of
the full clock, and comparing prefixes through the clipped affine window map bounds the full
clock error by the selected clock error plus the remainder sizes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- White-child counts of the even-depth vertices in depth-first order. -/
private def clockList (t : BGW.PlaneTree) : List ℤ :=
  (evenDepthAddresses t).map fun u => (childDegreeAt t u : ℤ)

/-- White-child counts of the odd-depth vertices in depth-first order. -/
private def oddClockList (t : BGW.PlaneTree) : List ℤ :=
  (oddDepthAddresses t).map fun u => (childDegreeAt t u : ℤ)

private theorem childDegreeAt_cons (ts : List BGW.PlaneTree) (i : ℕ) (u : List ℕ) :
    (childDegreeAt (.node ts) (i :: u) : ℤ) = (childDegreeAt (ts.getD i .leaf) u : ℤ) := by
  simp only [childDegreeAt, BGW.PlaneTree.fringe?_node_cons, List.getD_eq_getElem?_getD]
  cases h : ts[i]? with
  | some s => simp
  | none => cases u <;> simp [BGW.PlaneTree.leaf]

private theorem mapIdx_child_blocks (ts : List BGW.PlaneTree) (r : ℕ) :
    (ts.mapIdx fun i s => (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2).map
      (fun u => (childDegreeAt (ts.getD i .leaf) u : ℤ))).flatten =
      (ts.map fun s => (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2).map
        (fun u => (childDegreeAt s u : ℤ))).flatten := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.map_cons]
      congr 1

private theorem oddClockList_node (ts : List BGW.PlaneTree) :
    oddClockList (.node ts) = (ts.map clockList).flatten := by
  simp only [oddClockList, oddDepthAddresses, BGW.PlaneTree.vertices_node, List.filter_cons,
    List.length_nil, Nat.zero_mod, decide_eq_true_eq]
  rw [ite_eq_right (by decide)]
  have hb := blackIncrements_even_blocks ts
    (fun u => (childDegreeAt (.node ts) u : ℤ))
    (fun i u => (childDegreeAt (ts.getD i .leaf) u : ℤ))
    1 (by decide) id (fun i u => childDegreeAt_cons ts i u)
  simp only [id_eq] at hb
  rw [mapIdx_child_blocks ts 1] at hb
  rw [hb]
  norm_num only [Nat.add_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  rfl

private theorem clockList_node (ts : List BGW.PlaneTree) :
    clockList (.node ts) = (ts.length : ℤ) :: (ts.map oddClockList).flatten := by
  simp only [clockList, evenDepthAddresses, BGW.PlaneTree.vertices_node, List.filter_cons,
    List.length_nil, Nat.zero_mod, decide_true, ite_true, List.map_cons]
  have hb := blackIncrements_even_blocks ts
    (fun u => (childDegreeAt (.node ts) u : ℤ))
    (fun i u => (childDegreeAt (ts.getD i .leaf) u : ℤ))
    0 (by decide) id (fun i u => childDegreeAt_cons ts i u)
  simp only [id_eq, Nat.zero_add, Nat.one_mod] at hb
  rw [mapIdx_child_blocks ts 0] at hb
  rw [hb]
  congr 1
  simp [childDegreeAt]

private theorem clockList_eq_grafts (t : BGW.PlaneTree) :
    clockList t = ((rootGraftData t).whiteDegree : ℤ) ::
      ((rootGraftData t).grafts.map fun g => clockList g.tree).flatten := by
  cases t with
  | node ts =>
    rw [clockList_node]
    simp only [rootGraftData, RootGraftData.whiteDegree, rootGrafts,
      BGW.PlaneTree.children_node, List.length_map, List.flatMap_def, List.map_flatten,
      List.map_map, Function.comp_def]
    congr 1
    rw [List.flatten_flatten, List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro u _
    cases u with
    | node bs => simp [oddClockList_node]

private theorem clockList_sum_length (t : BGW.PlaneTree) :
    (clockList t).sum = ((parityDegrees t).2.length : ℤ) ∧
      (oddClockList t).sum + 1 = ((parityDegrees t).1.length : ℤ) := by
  induction t with
  | node ts ih =>
    have hodd : ∀ ss : List BGW.PlaneTree, (∀ s ∈ ss, (oddClockList s).sum + 1 =
        ((parityDegrees s).1.length : ℤ)) →
        ((ss.map oddClockList).flatten).sum + ss.length =
          ((ss.map fun s => (parityDegrees s).1.length).sum : ℤ) := by
      intro ss hss
      induction ss with
      | nil => simp
      | cons s ss ihs =>
          have h1 := hss s List.mem_cons_self
          have h2 := ihs fun x hx => hss x (List.mem_cons_of_mem _ hx)
          simp only [List.map_cons, List.flatten_cons, List.sum_append, List.length_cons,
            List.sum_cons] at h2 ⊢
          push_cast at h2 ⊢
          linarith
    have heven : ∀ ss : List BGW.PlaneTree, (∀ s ∈ ss, (clockList s).sum =
        ((parityDegrees s).2.length : ℤ)) →
        ((ss.map clockList).flatten).sum =
          ((ss.map fun s => (parityDegrees s).2.length).sum : ℤ) := by
      intro ss hss
      induction ss with
      | nil => simp
      | cons s ss ihs =>
          have h1 := hss s List.mem_cons_self
          have h2 := ihs fun x hx => hss x (List.mem_cons_of_mem _ hx)
          simp only [List.map_cons, List.flatten_cons, List.sum_append, List.sum_cons] at h2 ⊢
          push_cast at h2 ⊢
          linarith
    constructor
    · rw [clockList_node, List.sum_cons, add_comm, hodd ts fun s hs => (ih s hs).2]
      simp [parityDegrees_node, List.length_flatten, List.map_map, Function.comp_def]
    · rw [oddClockList_node, heven ts fun s hs => (ih s hs).1]
      simp [parityDegrees_node, List.length_flatten, List.map_map, Function.comp_def]

private theorem clockList_length (t : BGW.PlaneTree) :
    (clockList t).length = (parityDegrees t).1.length := by
  simp only [clockList, List.length_map]
  exact (length_filter_vertices t).1

private theorem clockList_nonneg (t : BGW.PlaneTree) : ∀ x ∈ clockList t, 0 ≤ x := by
  intro x hx
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
  positivity

private theorem clockLists_flatten {l : List TwoTypeTree} (hl : ∀ x ∈ l, x.rootType = .even) :
    ((l.map fun x => clockList x.tree).flatten).length = (l.map fun x => count x .even).sum ∧
      ((l.map fun x => clockList x.tree).flatten).sum =
        (((l.map fun x => count x .odd).sum : ℕ) : ℤ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
      have hx : x = ⟨x.tree, .even⟩ := TwoTypeTree.ext rfl (hl x List.mem_cons_self)
      obtain ⟨ih1, ih2⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      have hcount : ∀ c, count x c = count ⟨x.tree, .even⟩ c := fun c => by rw [← hx]
      have h1 : (clockList x.tree).length = count x .even :=
        (clockList_length x.tree).trans (hcount .even).symm
      have h2 : (clockList x.tree).sum = (count x .odd : ℤ) := by
        rw [hcount .odd]
        exact (clockList_sum_length x.tree).1
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_append,
        List.sum_cons, ih1, ih2, h1, h2]
      exact ⟨trivial, by norm_cast⟩

private theorem sum_take_le_sum {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) (n : ℕ) :
    (l.take n).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop n l]
  rw [List.sum_append]
  have : 0 ≤ (l.drop n).sum := List.sum_nonneg fun x hx => h x (List.mem_of_mem_drop hx)
  linarith

private theorem sum_take_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) (n : ℕ) :
    0 ≤ (l.take n).sum :=
  List.sum_nonneg fun x hx => h x (List.mem_of_mem_take hx)

private theorem stepPath_apply' (x : List ℤ) (B : ℝ) (s : Set.Icc (0 : ℝ) 1) :
    BGW.Skorokhod.stepPath x B s = ((x.take ⌊(x.length : ℝ) * s⌋₊).sum : ℝ) / B := rfl

private theorem clock_abs_le_one {x : List ℤ} (hx : ∀ y ∈ x, 0 ≤ y) {B : ℕ}
    (hB : x.sum = (B : ℤ)) (u : Set.Icc (0 : ℝ) 1) :
    |BGW.Skorokhod.stepPath x B u - (u : ℝ)| ≤ 1 := by
  rw [stepPath_apply']
  have h0 : (0 : ℝ) ≤ ((x.take ⌊(x.length : ℝ) * u⌋₊).sum : ℝ) := by
    exact_mod_cast sum_take_nonneg hx _
  have h1 : ((x.take ⌊(x.length : ℝ) * u⌋₊).sum : ℝ) ≤ B := by
    have := sum_take_le_sum hx ⌊(x.length : ℝ) * u⌋₊
    rw [hB] at this
    exact_mod_cast this
  have hv0 : 0 ≤ ((x.take ⌊(x.length : ℝ) * u⌋₊).sum : ℝ) / B := div_nonneg h0 (by positivity)
  have hv1 : ((x.take ⌊(x.length : ℝ) * u⌋₊).sum : ℝ) / B ≤ 1 := by
    rcases Nat.eq_zero_or_pos B with hB0 | hBpos
    · simp [hB0]
    · rw [div_le_one (by exact_mod_cast hBpos)]
      exact h1
  rw [abs_le]
  constructor <;> linarith [u.2.1, u.2.2]

private theorem window_left (kk M N st V : ℝ) (hM : 0 < M) (hN : 0 < N)
    (hkM : kk ≤ M) (hNM : N - M = 1 + V) (hst : 0 ≤ st) (hV : 0 ≤ V) :
    kk / M - (st + kk) / N ≤ (1 + V) / N := by
  rw [div_sub_div _ _ hM.ne' hN.ne', div_le_div_iff₀ (mul_pos hM hN) hN]
  have hN' : N = M + (1 + V) := by linarith
  have h1 : kk * N - M * (st + kk) ≤ (1 + V) * M := by
    rw [hN']
    nlinarith [mul_le_mul_of_nonneg_right hkM (by linarith : (0 : ℝ) ≤ 1 + V),
      mul_nonneg hM.le hst]
  nlinarith [mul_le_mul_of_nonneg_right h1 hN.le]

private theorem window_right (kk M N st V : ℝ) (hM : 0 < M) (hN : 0 < N) (hk0 : 0 ≤ kk)
    (hNM : N - M = 1 + V) (hstV : st ≤ 1 + V) (hV : 0 ≤ V) :
    (st + kk + 1) / N - (kk + 1) / M ≤ (1 + V) / N := by
  rw [div_sub_div _ _ hN.ne' hM.ne', div_le_div_iff₀ (mul_pos hN hM) hN]
  have hN' : N = M + (1 + V) := by linarith
  have h1 : (st + kk + 1) * M - N * (kk + 1) ≤ (1 + V) * M := by
    rw [hN']
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ kk + 1) (by linarith : (0 : ℝ) ≤ 1 + V),
      mul_le_mul_of_nonneg_right hstV hM.le]
  nlinarith [mul_le_mul_of_nonneg_right h1 hN.le]

private theorem clock_diff_le (a P S A' A : ℝ) (hA : 0 < A) (ha : 0 ≤ a) (hP : 0 ≤ P)
    (hS0 : 0 ≤ S) (hSA : S ≤ A') (hA'A : A' ≤ A) (U : ℝ) (hPU : P ≤ U)
    (hAU : A = a + U + A') :
    |(a + P + S) / A - S / A'| ≤ (a + U) / A := by
  have h3 : (a + P + S) / A = (a + P) / A + S / A := by rw [add_div]
  have h4 : 0 ≤ (a + P) / A := div_nonneg (by linarith) hA.le
  have h2 : (a + P) / A ≤ (a + U) / A := div_le_div_of_nonneg_right (by linarith) hA.le
  rcases eq_or_lt_of_le (le_trans hS0 hSA) with hA'0 | hA'pos
  · have hS : S = 0 := le_antisymm (by rw [hA'0]; exact hSA) hS0
    subst hS
    rw [← hA'0, div_zero, sub_zero, add_zero, abs_of_nonneg h4]
    exact h2
  · have key : S / A' - S / A ≤ (a + U) / A := by
      rw [div_sub_div _ _ hA'pos.ne' hA.ne', div_le_div_iff₀ (mul_pos hA'pos hA) hA]
      have hU0 : 0 ≤ a + U := by linarith
      have e : (S * A - A' * S) * A = S * (a + U) * A := by rw [hAU]; ring
      rw [e]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hSA) hU0) hA.le]
    have h1 : S / A ≤ S / A' := div_le_div_of_nonneg_left hS0 hA'pos hA'A
    rw [abs_le]
    constructor <;> linarith

/-- For a nonempty selected block, compare prefixes by clipping the affine window map to
`[0,1]`. This map can reach time one early, so the clock comparison includes the full terminal
jump of the selected graft. The clock of each tree uses its own white total. -/
theorem dominantGraft_clockError_le {N A : ℕ} (t : CountCell .even N A)
    (hb : 0 < (rootGraftData t.1.tree).graftCount) :
    let d := rootGraftData t.1.tree
    whiteChildPrefixClockError t.1.tree A ≤
      dominantWhiteChildPrefixClockError d (A - d.whiteDegree - (nonDominantCounts d).1) +
        (1 + ((nonDominantCounts d).2 : ℝ)) / N +
        (d.whiteDegree + ((nonDominantCounts d).1 : ℝ)) / A := by
  dsimp only
  have hcl0 := clockList_eq_grafts t.1.tree
  have hcount_e := count_even_rootGraftData t.1.tree
  have hcount_o := count_odd_rootGraftData t.1.tree
  have hblack : ∀ x ∈ (rootGraftData t.1.tree).grafts, x.rootType = .even := by
    intro x hx
    obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rfl
  have hreal : (rootGraftData t.1.tree).whiteDegrees.sum =
      (rootGraftData t.1.tree).grafts.length := by
    change (t.1.tree.children.map fun u => u.children.length).sum = (rootGrafts t.1.tree).length
    simp only [rootGrafts, List.length_flatMap, List.length_map]
  have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
  rw [htroot, t.2.2.1] at hcount_e
  rw [htroot, t.2.2.2] at hcount_o
  generalize rootGraftData t.1.tree = d at hb hcl0 hcount_e hcount_o hblack hreal ⊢
  obtain ⟨k, hk⟩ : ∃ k, dominantGraft d = some k := by
    cases hdom : dominantGraft d with
    | none =>
        have hnil := (dominantGraft_eq_none_iff d).1 hdom
        simp [RootGraftData.graftCount, hnil] at hb
    | some k => exact ⟨k, rfl⟩
  have hkL : k.1 < d.grafts.length := k.isLt
  obtain ⟨pre, hpre⟩ : ∃ l, l = d.grafts.take k.1 := ⟨_, rfl⟩
  obtain ⟨post, hpost⟩ : ∃ l, l = d.grafts.drop (k.1 + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ x, x = d.grafts[k.1] := ⟨_, rfl⟩
  have hsplit : d.grafts = pre ++ g :: post := by
    rw [hpre, hg, hpost, List.getElem_cons_drop hkL, List.take_append_drop]
  have hpre_black : ∀ x ∈ pre, x.rootType = .even := fun x hx =>
    hblack x (by rw [hsplit]; exact List.mem_append_left _ hx)
  have hpost_black : ∀ x ∈ post, x.rootType = .even := fun x hx =>
    hblack x (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hg_black : g.rootType = .even :=
    hblack g (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self)
  obtain ⟨hpre_len, hpre_sum⟩ := clockLists_flatten hpre_black
  obtain ⟨hpost_len, hpost_sum⟩ := clockLists_flatten hpost_black
  have hgx : g = ⟨g.tree, .even⟩ := TwoTypeTree.ext rfl hg_black
  have hgcount : ∀ c, count g c = count ⟨g.tree, .even⟩ c := fun c => by rw [← hgx]
  have hg_len : (clockList g.tree).length = count g .even :=
    (clockList_length g.tree).trans (hgcount .even).symm
  have hg_sum : (clockList g.tree).sum = (count g .odd : ℤ) := by
    rw [hgcount .odd]
    exact (clockList_sum_length g.tree).1
  have hM1 : 1 ≤ count g .even := by
    have := one_le_count_rootType g
    rwa [hg_black] at this
  -- names for the counts
  set a := d.whiteDegree with ha
  set Pb := (pre.map fun x => count x .even).sum with hPb
  set Qb := (post.map fun x => count x .even).sum with hQb
  set Pw := (pre.map fun x => count x .odd).sum with hPw
  set Qw := (post.map fun x => count x .odd).sum with hQw
  set M := count g .even with hMdef
  set A' := count g .odd with hA'def
  have hN : N = 1 + Pb + M + Qb := by
    rw [hcount_e]
    change 1 + (d.grafts.map fun x => count x .even).sum = _
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have hA : A = a + Pw + A' + Qw := by
    rw [hcount_o]
    change d.whiteDegree + (d.grafts.map fun x => count x .odd).sum = _
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have hnd : nonDominantCounts d = (Pw + Qw, Pb + Qb) := by
    rw [nonDominantCounts_of_dominantGraft hk, List.eraseIdx_eq_take_drop_succ, ← hpre,
      ← hpost]
    simp only [List.map_append, List.sum_append, hPw, hQw, hPb, hQb]
  have hE : dominantWhiteChildPrefixClockError d (A - a - (nonDominantCounts d).1) =
      ⨆ u, |BGW.Skorokhod.stepPath (clockList g.tree) (A' : ℕ) u - (u : ℝ)| := by
    have hT : dominantGraftTreeOrLeaf d = g := by
      simp [dominantGraftTreeOrLeaf, dominantGraftTree, hk, hg]
    have hA' : A - a - (nonDominantCounts d).1 = A' := by
      rw [hnd]
      simp only
      omega
    rw [hA', dominantWhiteChildPrefixClockError, hT]
    rfl
  rw [hE, hnd]
  simp only
  -- the full clock list and its three blocks
  have hcl : clockList t.1.tree = ((a : ℤ) :: (pre.map fun x => clockList x.tree).flatten) ++
      clockList g.tree ++ (post.map fun x => clockList x.tree).flatten := by
    rw [hcl0, hsplit]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.cons_append, List.append_assoc]
  set X : List ℤ := (a : ℤ) :: (pre.map fun x => clockList x.tree).flatten with hX
  set Y : List ℤ := clockList g.tree with hY
  set Z : List ℤ := (post.map fun x => clockList x.tree).flatten with hZ
  have hXlen : X.length = 1 + Pb := by
    rw [hX, List.length_cons, hpre_len]
    omega
  have hXsum : X.sum = ((a + Pw : ℕ) : ℤ) := by
    rw [hX, List.sum_cons, hpre_sum]
    norm_cast
  have hflat_nonneg : ∀ l : List TwoTypeTree,
      ∀ y ∈ (l.map fun x => clockList x.tree).flatten, 0 ≤ y := by
    intro l y hy
    obtain ⟨c, hc, hyc⟩ := List.mem_flatten.mp hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
    exact clockList_nonneg x.tree y hyc
  have hXnn : ∀ y ∈ X, 0 ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · positivity
    · exact hflat_nonneg pre y hy
  have hYnn : ∀ y ∈ Y, 0 ≤ y := clockList_nonneg g.tree
  have hZnn : ∀ y ∈ Z, 0 ≤ y := hflat_nonneg post
  have hlenT : ((clockList t.1.tree).length : ℝ) = N := by
    rw [hcl, List.length_append, List.length_append, hXlen, hg_len, hpost_len, hN]
  -- positivity facts
  have hNpos : (0 : ℝ) < N := by
    rw [hN]
    positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hapos : 1 ≤ a := by
    by_contra h0
    have hnil : d.whiteDegrees = [] := List.eq_nil_of_length_eq_zero (by
      change d.whiteDegree = 0
      omega)
    have hlen := hreal
    rw [hnil, hsplit] at hlen
    simp at hlen
  have hApos : (0 : ℝ) < A := by
    have : 1 ≤ A := by omega
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  have hNR : (N : ℝ) = 1 + Pb + M + Qb := by rw [hN]; push_cast; ring
  have hAR : (A : ℝ) = a + Pw + A' + Qw := by rw [hA]; push_cast; ring
  have hYsum : Y.sum = ((A' : ℕ) : ℤ) := hg_sum
  have hbdd : BddAbove (Set.range fun u : Set.Icc (0 : ℝ) 1 =>
      |BGW.Skorokhod.stepPath Y (A' : ℕ) u - (u : ℝ)|) :=
    ⟨1, by rintro _ ⟨u, rfl⟩; exact clock_abs_le_one hYnn hYsum u⟩
  have hE0 : 0 ≤ ⨆ u : Set.Icc (0 : ℝ) 1, |BGW.Skorokhod.stepPath Y (A' : ℕ) u - (u : ℝ)| :=
    Real.iSup_nonneg fun u => abs_nonneg _
  change (⨆ s : Set.Icc (0 : ℝ) 1,
    |BGW.Skorokhod.stepPath (clockList t.1.tree) (A : ℕ) s - (s : ℝ)|) ≤ _
  apply ciSup_le
  intro s
  rw [stepPath_apply', hlenT, hcl]
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊(N : ℝ) * s⌋₊ := ⟨_, rfl⟩
  rw [← hn]
  have hn1 : (n : ℝ) ≤ N * s := by rw [hn]; exact Nat.floor_le (by positivity)
  have hn2 : (N : ℝ) * s < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  have hTV : 0 ≤ ((1 : ℝ) + ((Pb + Qb : ℕ) : ℝ)) / N := by positivity
  have hTU : 0 ≤ ((a : ℝ) + ((Pw + Qw : ℕ) : ℝ)) / A := by positivity
  have hXYlen : (X ++ Y).length = 1 + Pb + M := by
    rw [List.length_append, hXlen, hg_len]
  simp only [Nat.cast_add] at hTV hTU ⊢
  rcases lt_or_ge n (1 + Pb) with hc1 | hc23
  · have htake : (X ++ Y ++ Z).take n = X.take n := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega)]
    have hS0 : (0 : ℝ) ≤ (((X ++ Y ++ Z).take n).sum : ℝ) := by
      rw [htake]
      exact_mod_cast sum_take_nonneg hXnn n
    have hS1 : (((X ++ Y ++ Z).take n).sum : ℝ) ≤ a + Pw := by
      have := sum_take_le_sum hXnn n
      rw [hXsum, ← htake] at this
      exact_mod_cast this
    have hH0 : (0 : ℝ) ≤ (((X ++ Y ++ Z).take n).sum : ℝ) / A := div_nonneg hS0 hApos.le
    have hH1 : (((X ++ Y ++ Z).take n).sum : ℝ) / A ≤ ((a : ℝ) + (Pw + Qw)) / A := by
      apply div_le_div_of_nonneg_right _ hApos.le
      have : (0 : ℝ) ≤ Qw := Nat.cast_nonneg _
      linarith only [this, hS1]
    have hsle : (s : ℝ) ≤ (1 + (Pb + Qb)) / N := by
      rw [le_div_iff₀ hNpos]
      have h1 : n + 1 ≤ 1 + Pb := hc1
      have h2 : (n : ℝ) + 1 ≤ 1 + Pb := by exact_mod_cast h1
      have h3 : (0 : ℝ) ≤ Qb := Nat.cast_nonneg _
      linarith only [hn2, h2, h3]
    rw [abs_le]
    constructor <;> linarith only [hH0, hH1, hs0, hsle, hE0, hTV, hTU]
  rcases lt_or_ge n (1 + Pb + M) with hc2 | hc3
  · -- the selected block
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = n - (1 + Pb) := ⟨_, rfl⟩
    have hkkM : kk < M := by omega
    have htake : (X ++ Y ++ Z).take n = X ++ Y.take kk := by
      rw [List.take_append_of_le_length (by omega), List.take_append,
        List.take_of_length_le (by omega), hXlen, hkk]
    have hSY0 : (0 : ℝ) ≤ ((Y.take kk).sum : ℝ) := by exact_mod_cast sum_take_nonneg hYnn kk
    have hSY1 : ((Y.take kk).sum : ℝ) ≤ A' := by
      have := sum_take_le_sum hYnn kk
      rw [hYsum] at this
      exact_mod_cast this
    have hS : (((X ++ Y ++ Z).take n).sum : ℝ) = a + Pw + ((Y.take kk).sum : ℝ) := by
      rw [htake, List.sum_append, hXsum]
      push_cast
      ring
    have hkkR : (kk : ℝ) = n - (1 + Pb) := by
      rw [hkk, Nat.cast_sub (by omega)]
      push_cast
      ring
    apply le_of_forall_pos_le_add
    intro η hη
    have hη' : 0 < min η (1 / (2 * M)) := lt_min hη (div_pos one_pos (by linarith only [hMpos]))
    set η' := min η (1 / (2 * M)) with hη'def
    have hη'le : η' ≤ η := min_le_left _ _
    have hη'M : η' ≤ 1 / (2 * M) := min_le_right _ _
    have hstep : (kk : ℝ) / M ≤ (kk + 1) / M - η' := by
      have e : ((kk : ℝ) + 1) / M = kk / M + 1 / M := by rw [add_div]
      have h2 : 1 / (2 * (M : ℝ)) ≤ 1 / M :=
        one_div_le_one_div_of_le hMpos (by linarith only [hMpos])
      linarith only [e, h2, hη'M]
    set u0 := max ((kk : ℝ) / M) (min (s : ℝ) ((kk + 1) / M - η')) with hu0
    have hu0_lo : (kk : ℝ) / M ≤ u0 := le_max_left _ _
    have hu0_hi : u0 ≤ (kk + 1) / M - η' := max_le hstep (min_le_right _ _)
    have hkk1 : (kk : ℝ) + 1 ≤ M := by exact_mod_cast hkkM
    have hu0_0 : 0 ≤ u0 := le_trans (div_nonneg (Nat.cast_nonneg _) hMpos.le) hu0_lo
    have hu0_1 : u0 ≤ 1 := by
      have : ((kk : ℝ) + 1) / M ≤ 1 := (div_le_one hMpos).mpr hkk1
      linarith only [hu0_hi, this, hη']
    let u : Set.Icc (0 : ℝ) 1 := ⟨u0, hu0_0, hu0_1⟩
    have hfloor : ⌊(Y.length : ℝ) * u⌋₊ = kk := by
      rw [hg_len]
      apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hu0_0)).mpr
      constructor
      · have h1 := (div_le_iff₀ hMpos).mp hu0_lo
        change (kk : ℝ) ≤ M * u0
        linarith only [h1]
      · have h1 : (u0 + η') * M ≤ kk + 1 := (le_div_iff₀ hMpos).mp (by linarith only [hu0_hi])
        have h2 : 0 < (M : ℝ) * η' := mul_pos hMpos hη'
        change (M : ℝ) * u0 < kk + 1
        linarith only [h1, h2]
    have hHg : BGW.Skorokhod.stepPath Y (A' : ℕ) u = ((Y.take kk).sum : ℝ) / A' := by
      rw [stepPath_apply', hfloor]
    have hEu : |((Y.take kk).sum : ℝ) / A' - u0| ≤
        ⨆ u : Set.Icc (0 : ℝ) 1, |BGW.Skorokhod.stepPath Y (A' : ℕ) u - (u : ℝ)| := by
      have := le_ciSup hbdd u
      rwa [hHg] at this
    have hdiff : |((a : ℝ) + Pw + ((Y.take kk).sum : ℝ)) / A - ((Y.take kk).sum : ℝ) / A'| ≤
        ((a : ℝ) + (Pw + Qw)) / A := by
      have := clock_diff_le a Pw ((Y.take kk).sum : ℝ) A' A hApos (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) hSY0 hSY1
        (by rw [hAR]; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
          (Nat.cast_nonneg Pw : (0 : ℝ) ≤ Pw), (Nat.cast_nonneg Qw : (0 : ℝ) ≤ Qw)]) (Pw + Qw)
        (by have : (0 : ℝ) ≤ Qw := Nat.cast_nonneg _; linarith only [this]) (by rw [hAR]; ring)
      exact this
    have hsn : (n : ℝ) / N ≤ s := by
      rw [div_le_iff₀ hNpos]
      linarith only [hn1]
    have hsn' : (s : ℝ) < (n + 1) / N := by
      rw [lt_div_iff₀ hNpos]
      linarith only [hn2]
    have hNM : (N : ℝ) - M = 1 + (Pb + Qb) := by rw [hNR]; ring
    have hleft := window_left kk M N (1 + Pb) (Pb + Qb) hMpos hNpos
      (by linarith only [hkk1]) hNM (by positivity) (by positivity)
    have hright := window_right kk M N (1 + Pb) (Pb + Qb) hMpos hNpos (Nat.cast_nonneg _) hNM
      (by have : (0 : ℝ) ≤ Qb := Nat.cast_nonneg _; linarith only [this]) (by positivity)
    have hn_eq : (n : ℝ) = 1 + Pb + kk := by rw [hkkR]; ring
    have hus1 : u0 - s ≤ (1 + (Pb + Qb)) / N := by
      rcases le_total ((kk : ℝ) / M) s with h | h
      · have : u0 ≤ s := max_le h (min_le_left _ _)
        linarith only [this, hTV]
      · have : u0 = (kk : ℝ) / M := by
          rw [hu0]
          exact max_eq_left (le_trans (min_le_left _ _) h)
        rw [this]
        have hnN : (n : ℝ) / N = (1 + Pb + kk) / N := by rw [hn_eq]
        linarith only [hsn, hnN, hleft]
    have hus2 : (s : ℝ) - u0 ≤ (1 + (Pb + Qb)) / N + η' := by
      rcases le_total (s : ℝ) ((kk + 1) / M - η') with h | h
      · have : s ≤ u0 := le_trans (le_of_eq (min_eq_left h).symm) (le_max_right _ _)
        linarith only [this, hTV, hη']
      · have hb2 : (kk + 1) / M - η' ≤ u0 :=
          le_trans (le_of_eq (min_eq_right h).symm) (le_max_right _ _)
        have hnN2 : ((n : ℝ) + 1) / N = (1 + Pb + kk + 1) / N := by rw [hn_eq]
        linarith only [hb2, hsn', hnN2, hright]
    rw [hS]
    have habs := abs_sub_le (((a : ℝ) + Pw + ((Y.take kk).sum : ℝ)) / A)
      (((Y.take kk).sum : ℝ) / A') s
    have habs2 := abs_sub_le (((Y.take kk).sum : ℝ) / A') u0 s
    have habs3 : |u0 - (s : ℝ)| ≤ (1 + (Pb + Qb)) / N + η' := by
      rw [abs_le]
      constructor <;> linarith only [hus1, hus2, hη']
    linarith only [habs, habs2, hdiff, hEu, habs3, hη'le]
  · -- after the selected block
    have htake : ((X ++ Y ++ Z).take n).sum = X.sum + Y.sum + (Z.take (n - (1 + Pb + M))).sum := by
      rw [List.take_append, List.take_of_length_le (by omega), hXYlen, List.sum_append,
        List.sum_append]
    have hZ0 : (0 : ℝ) ≤ ((Z.take (n - (1 + Pb + M))).sum : ℝ) := by
      exact_mod_cast sum_take_nonneg hZnn _
    have hZ1 : ((Z.take (n - (1 + Pb + M))).sum : ℝ) ≤ Qw := by
      have := sum_take_le_sum hZnn (n - (1 + Pb + M))
      rw [hpost_sum] at this
      exact_mod_cast this
    have hS : (((X ++ Y ++ Z).take n).sum : ℝ) =
        a + Pw + A' + ((Z.take (n - (1 + Pb + M))).sum : ℝ) := by
      rw [htake, hXsum, hYsum]
      push_cast
      ring
    have hH1 : (((X ++ Y ++ Z).take n).sum : ℝ) / A ≤ 1 := by
      rw [div_le_one hApos, hS, hAR]
      linarith only [hZ1]
    have hH0 : 1 - ((Pw : ℝ) + Qw) / A ≤ (((X ++ Y ++ Z).take n).sum : ℝ) / A := by
      rw [show (1 : ℝ) - ((Pw : ℝ) + Qw) / A = (A - (Pw + Qw)) / A by
        rw [sub_div, div_self hApos.ne']]
      apply div_le_div_of_nonneg_right _ hApos.le
      rw [hS, hAR]
      have : (0 : ℝ) ≤ Pw := Nat.cast_nonneg _
      linarith only [this, hZ0]
    have hsge : 1 - ((Pb : ℝ) + Qb) / N ≤ s := by
      rw [show (1 : ℝ) - ((Pb : ℝ) + Qb) / N = (N - (Pb + Qb)) / N by
        rw [sub_div, div_self hNpos.ne'], div_le_iff₀ hNpos]
      have h1 : ((1 + Pb + M : ℕ) : ℝ) ≤ n := by exact_mod_cast hc3
      push_cast at h1
      have : (0 : ℝ) ≤ Pb := Nat.cast_nonneg _
      linarith only [h1, hn1, hNR, this]
    have hTV' : ((Pb : ℝ) + Qb) / N ≤ (1 + (Pb + Qb)) / N :=
      div_le_div_of_nonneg_right (by linarith only []) hNpos.le
    have hTU' : ((Pw : ℝ) + Qw) / A ≤ (a + (Pw + Qw)) / A :=
      div_le_div_of_nonneg_right (by have : (0 : ℝ) ≤ a := Nat.cast_nonneg _; linarith only [this])
        hApos.le
    rw [abs_le]
    constructor <;> linarith only [hH1, hH0, hsge, hs1, hTV', hTU', hE0]

end BGW.Multitype.TwoType
