/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux7
public import BGW.Tree.DFS

/-!
# Recovering a dissection from its ordered tree

The width of a span is the number of leaves below it. Ordered widths determine the cut
coordinates of every child, and hence the edges of the original dissection.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree

variable {n : ℕ} {D E : PolygonDissection n}

/-- Coordinates of the breakpoints are the cumulative widths of consecutive children. -/
private theorem kids_prefix_width (P : Span D) (hP : 1 < width P) :
    (∀ (i : ℕ) (hi : i < (kids P).length),
      (lo (kids P)[i]).val = (lo P).val + (((kids P).take i).map width).sum) ∧
    ((kids P).map width).sum = width P := by
  obtain ⟨b, hb, hzero, hlast, hstep⟩ := kids_chain P hP
  have hprefix (i : ℕ) (hle : i ≤ (kids P).length) :
      (b ⟨i, Nat.lt_succ_of_le hle⟩).val = (lo P).val + (((kids P).take i).map width).sum := by
    induction i with
    | zero => simpa using congrArg Fin.val hzero
    | succ i ih =>
      have hil : i < (kids P).length := by omega
      have h := hstep ⟨i,hil⟩
      have hlo : lo (kids P)[i] = b ⟨i,Nat.lt_succ_of_le (Nat.le_of_lt hil)⟩ :=
        congrArg Prod.fst h
      have hhi : hi (kids P)[i] = b ⟨i+1,Nat.lt_succ_of_le hle⟩ :=
        congrArg Prod.snd h
      have hlt : lo (kids P)[i] < hi (kids P)[i] := (kids P)[i].2.1
      rw [List.take_succ_eq_append_getElem hil, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, width, hlo, hhi]
      have h := ih (Nat.le_of_lt hil)
      rw [hlo, hhi] at hlt
      have hlt' := Fin.lt_def.mp hlt
      omega
  constructor
  · intro i hi
    have h := hstep ⟨i,hi⟩
    exact (congrArg (Fin.val ∘ Prod.fst) h).trans (hprefix i (Nat.le_of_lt hi))
  · have h := hprefix (kids P).length le_rfl
    change (b (Fin.last (kids P).length)).val = _ at h
    rw [hlast, List.take_length] at h
    have hlt : (lo P).val < (hi P).val := P.2.1
    change _ = (hi P).val - (lo P).val
    omega

/-- The number of leaf vertices of a span tree is its interval width. -/
theorem leaves_spanTree (P : Span D) : (spanTree P).degrees.count 0 = width P := by
  induction h : width P using Nat.strong_induction_on generalizing P with
  | h w ih =>
    rw [← h]
    have hpos := span_width_pos P
    by_cases hu : width P = 1
    · have htree : spanTree P = leaf := by
        apply BGW.PlaneTree.ext
        simp [children_spanTree, kids_eq_nil_of_width_eq_one hu]
      rw [htree, hu, leaf, degrees_node]
      decide
    · have hn : 1 < width P := by omega
      have hk := two_le_kids_length P hn
      rw [← node_children (spanTree P), children_spanTree, degrees_node, List.length_map]
      rw [List.count_cons_of_ne (show (kids P).length ≠ 0 by omega), List.count_flatten]
      simp only [List.map_map, Function.comp_def]
      rw [← (kids_prefix_width P hn).2]
      apply congrArg List.sum
      apply List.map_congr_left
      intro Q hQ
      exact ih (width Q) (h ▸ kid_width_lt hQ) Q rfl

private theorem width_eq_of_spanTree_eq {P : Span D} {Q : Span E}
    (h : spanTree P = spanTree Q) : width P = width Q := by
  simpa only [leaves_spanTree] using congrArg (fun t : BGW.PlaneTree => t.degrees.count 0) h

private theorem lo_eq_of_parent_tree_eq {P : Span D} {Q : Span E} {i : ℕ}
    (hi : i < (kids P).length) (hj : i < (kids Q).length)
    (hlo : lo P = lo Q) (h : (kids P).map spanTree = (kids Q).map spanTree) :
    lo (kids P)[i] = lo (kids Q)[i] := by
  have hP := width_one_lt_of_mem_kids (List.getElem_mem hi)
  have hQ := width_one_lt_of_mem_kids (List.getElem_mem hj)
  apply Fin.ext
  rw [(kids_prefix_width P hP).1 i hi, (kids_prefix_width Q hQ).1 i hj, hlo]
  have he : ((kids P).map width) = ((kids Q).map width) := by
    simpa only [List.map_map, Function.comp_def, leaves_spanTree] using
      congrArg (List.map (fun t : BGW.PlaneTree => t.degrees.count 0)) h
  rw [List.map_take, List.map_take, he]

private theorem spanAt_coordinates_eq (a : List ℕ) (P : Span D) (Q : Span E)
    (hlo : lo P = lo Q) (h : spanTree P = spanTree Q) :
    (spanAt P a).map Subtype.val = (spanAt Q a).map Subtype.val := by
  induction a generalizing P Q with
  | nil =>
    change some P.1 = some Q.1
    apply congrArg some
    apply Prod.ext hlo
    change hi P = hi Q
    have hw := width_eq_of_spanTree_eq h
    have hP : (lo P).val < (hi P).val := P.2.1
    have hQ : (lo Q).val < (hi Q).val := Q.2.1
    have hl := congrArg Fin.val hlo
    unfold width at hw
    apply Fin.ext
    omega
  | cons i a ih =>
    have hc : (kids P).map spanTree = (kids Q).map spanTree := by
      simpa only [children_spanTree] using congrArg BGW.PlaneTree.children h
    have hget := congrArg (fun l : List BGW.PlaneTree => l[i]?) hc
    simp only [List.getElem?_map] at hget
    cases hp : (kids P)[i]? with
    | none =>
      have hq : (kids Q)[i]? = none := by simpa [hp] using hget.symm
      simp [spanAt, hp, hq]
    | some R =>
      cases hq : (kids Q)[i]? with
      | none => simp [hp,hq] at hget
      | some S =>
        have he : spanTree R = spanTree S := by simpa [hp,hq] using hget
        obtain ⟨hi, hr⟩ := List.getElem?_eq_some_iff.mp hp
        obtain ⟨hj, hs⟩ := List.getElem?_eq_some_iff.mp hq
        have hl : lo R = lo S := by
          rw [← hr, ← hs]
          exact lo_eq_of_parent_tree_eq hi hj hlo hc
        simpa [spanAt, hp, hq] using ih R S hl he

private theorem subset_diagonals_of_spanTree_eq (hn : 2 ≤ n)
    (h : spanTree (top hn D) = spanTree (top hn E)) : D.diagonals ⊆ E.diagonals := by
  intro e
  refine Sym2.inductionOn e (fun a b he => ?_)
  have hd : (a,b) ∈ darts D := mem_darts.mpr (Or.inl he)
  obtain ⟨P, hp⟩ := span_of_dart hn (a,b) hd
  have hed : s(a,b) = spanEdge P := by
    change s(((a,b) : Dart n).1, ((a,b) : Dart n).2) = spanEdge P
    rcases hp with h | h
    · rw [h]
      rfl
    · rw [h]
      exact Sym2.eq_swap
  have hdP : spanEdge P ∈ D.diagonals := hed ▸ he
  obtain ⟨u, hu, _⟩ := existsUnique_spanAt (top hn D) P (span_inside_top hn D P)
  have hc := spanAt_coordinates_eq u (top hn D) (top hn E) rfl h
  rw [hu, Option.map_some] at hc
  obtain ⟨Q, hQ, hpq⟩ := Option.map_eq_some_iff.mp hc.symm
  have hw : width Q = width P := by
    have h₁ := congrArg Prod.fst hpq
    have h₂ := congrArg Prod.snd hpq
    exact congrArg₂ (fun a b : Fin (n+1) => b.val - a.val) h₁ h₂
  have hpd := (span_diagonal_iff hn D P).mp hdP
  have hqtop : Q ≠ top hn E := by
    intro htop
    have ht : P.1 = (top hn D).1 := hpq.symm.trans (congrArg Subtype.val htop)
    exact hpd.2 (Subtype.ext ht)
  have hqD := (span_diagonal_iff hn E Q).mpr ⟨hw.symm ▸ hpd.1,hqtop⟩
  have hEdge : spanEdge Q = spanEdge P := congrArg
    (fun p : Fin (n+1) × Fin (n+1) => s(cutVertex p.1,cutVertex p.2)) hpq
  change spanEdge Q ∈ E.diagonals at hqD
  rwa [hEdge, ← hed] at hqD

/-- Taking the interval tree of a dissection is injective. -/
theorem spanTree_top_injective (hn : 2 ≤ n) :
    Function.Injective (fun D : PolygonDissection n => spanTree (top hn D)) := by
  intro D E h
  exact PolygonDissection.ext (Finset.Subset.antisymm
    (subset_diagonals_of_spanTree_eq hn h) (subset_diagonals_of_spanTree_eq hn h.symm))

end BGW.Combinatorics.Dissection.Internal
