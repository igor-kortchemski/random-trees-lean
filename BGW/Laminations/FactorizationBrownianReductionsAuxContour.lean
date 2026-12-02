/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductionsAuxCoding

/-!
# Contour decomposition at a vertex

The full vertex contour is a rearrangement of the vertex list in which each vertex is repeated
once more than its number of children. At a vertex `v` with fringe subtree `s`, the contour splits
as a prefix, the relabelled contour of `s`, and a suffix. The prefix, together with the visits of
proper ancestors of `v` in the suffix, is the repeated list of the vertices that precede `v` in
depth-first order. All statements are implementation support for the [FerayKortchemski2018] corner
identities.
-/

@[expose] public section

open BGW BGW.Combinatorics

namespace BGW.Laminations.LongCycleFactorization.AuxContour

open BGW.Laminations.LongCycleFactorization.AuxCoding

/-- Each address of `l` repeated once more than its value under `d`. -/
def repl (d : List ℕ → ℕ) (l : List (List ℕ)) : List (List ℕ) :=
  l.flatMap fun u => List.replicate (d u + 1) u

private theorem repl_nil (d : List ℕ → ℕ) : repl d [] = [] := rfl

private theorem repl_cons (d : List ℕ → ℕ) (u : List ℕ) (l : List (List ℕ)) :
    repl d (u :: l) = List.replicate (d u + 1) u ++ repl d l := rfl

private theorem repl_append (d : List ℕ → ℕ) (l₁ l₂ : List (List ℕ)) :
    repl d (l₁ ++ l₂) = repl d l₁ ++ repl d l₂ := by
  simp [repl]

/-- Repetition commutes with prefixing a first index. -/
private theorem repl_map_cons (l : List (List ℕ)) (k : ℕ) (d d' : List ℕ → ℕ)
    (h : ∀ u, d (k :: u) = d' u) :
    repl d (l.map fun u => k :: u) = (repl d' l).map (List.cons k) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
      simp only [List.map_cons, repl_cons, List.map_append, List.map_replicate, h, ih]

/-- Counting a predicate in a repeated list. -/
theorem countP_repl (d : List ℕ → ℕ) (p : List ℕ → Bool) (l : List (List ℕ)) :
    (repl d l).countP p = ((l.filter p).map fun u => d u + 1).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
      rw [repl_cons, List.countP_append, ih, List.countP_replicate]
      by_cases hp : p u <;> simp [hp, Nat.add_comm]

/-- Sum of successors. -/
theorem sum_map_add_one (d : List ℕ → ℕ) (l : List (List ℕ)) :
    (l.map fun u => d u + 1).sum = l.length + (l.map d).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega

private theorem count_replicate_nil (n : ℕ) (a : List ℕ) :
    (List.replicate n ([] : List ℕ)).count a = n * ([[]] : List (List ℕ)).count a := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.count_cons, ih]
      simp only [List.count_cons, List.count_nil]
      ring

/-- The contour blocks of a forest are a rearrangement of the repeated vertex blocks, with one
extra root visit per block. -/
private theorem blocks_perm (L : List PlaneTree) (g : ℕ → ℕ) (d : List ℕ → ℕ)
    (hd : ∀ i (hi : i < L.length) u, d (g i :: u) = fringeRootDegree L[i] u)
    (hL : ∀ s ∈ L, s.vertexContour.Perm (repl (fringeRootDegree s) s.vertices)) :
    ((L.mapIdx fun i s => s.vertexContour.map (List.cons (g i)) ++ [[]]).flatten).Perm
      (List.replicate L.length [] ++
        repl d ((L.mapIdx fun i s => s.vertices.map fun u => g i :: u).flatten)) := by
  induction L generalizing g with
  | nil => simp [repl_nil]
  | cons s L ih =>
      have h0 : ∀ u, d (g 0 :: u) = fringeRootDegree s u := fun u => hd 0 (by simp) u
      have ih' := ih (fun i => g (i + 1))
        (fun i hi u => hd (i + 1) (by simpa using hi) u)
        (fun r hr => hL r (List.mem_cons_of_mem _ hr))
      have hs := (hL s List.mem_cons_self).map (List.cons (g 0))
      rw [← repl_map_cons _ _ _ _ h0] at hs
      simp only [List.mapIdx_cons, List.flatten_cons, List.length_cons, repl_append]
      rw [List.perm_iff_count]
      intro a
      have e1 := hs.count_eq a
      have e2 := ih'.count_eq a
      simp only [List.count_append] at e1 e2 ⊢
      simp only [count_replicate_nil] at e1 e2 ⊢
      linarith

/-- The full contour is a rearrangement of the repeated vertex list. -/
private theorem contour_perm (t : PlaneTree) :
    t.vertexContour.Perm (repl (fringeRootDegree t) t.vertices) := by
  induction t with
  | node ts ih =>
      have hb := blocks_perm ts (fun i => i) (fringeRootDegree (.node ts))
        (fun i hi u => by
          rw [fringeRootDegree_cons]
          simp [List.getD_eq_getElem?_getD, hi]) ih
      beta_reduce at hb
      have hroot : fringeRootDegree (.node ts) [] = ts.length := by simp [fringeRootDegree]
      rw [PlaneTree.vertexContour_node, PlaneTree.vertices_node, repl_cons, hroot]
      rw [List.perm_iff_count]
      intro a
      have e := hb.count_eq a
      simp only [List.count_append, List.count_cons] at e ⊢
      simp only [count_replicate_nil] at e ⊢
      simp only [List.count_cons, List.count_nil] at e ⊢
      linarith

/-- Strict-prefix filter used for ancestor visits. -/
def strictPrefix (v : List ℕ) (u : List ℕ) : Bool :=
  decide (u.length < v.length ∧ u <+: v)

/-- Blocks headed by indices different from `j` contribute only their root returns to the
strict-prefix filter of `j :: v'`, and never contain an address headed by `j`. -/
private theorem blocks_filter_other (L : List PlaneTree) (g : ℕ → ℕ) (j : ℕ) (v' : List ℕ)
    (hg : ∀ i < L.length, g i ≠ j) :
    ((L.mapIdx fun i c => c.vertexContour.map (List.cons (g i)) ++ [[]]).flatten).filter
        (strictPrefix (j :: v')) = List.replicate L.length [] ∧
      ∀ y, (j :: y) ∉
        (L.mapIdx fun i c => c.vertexContour.map (List.cons (g i)) ++ [[]]).flatten := by
  induction L generalizing g with
  | nil => simp
  | cons c L ih =>
      have hg0 : g 0 ≠ j := hg 0 (by simp)
      have ih' := ih (fun i => g (i + 1)) (fun i hi => hg (i + 1) (by simpa using hi))
      simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append, List.length_cons,
        List.replicate_succ]
      constructor
      · rw [ih'.1]
        have hnil :
            (c.vertexContour.map (List.cons (g 0))).filter (strictPrefix (j :: v')) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
          simp [strictPrefix, hg0]
        rw [hnil]
        simp [strictPrefix]
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨w, _, hw⟩ := List.mem_map.mp hy
            exact hg0 (List.cons.inj hw).1
          · simp at hy
        · exact ih'.2 y hy

/-- Filtering a relabelled block by strict prefixes of a relabelled address. -/
private theorem filter_map_cons (l : List (List ℕ)) (j : ℕ) (v' : List ℕ) :
    (l.map (List.cons j)).filter (strictPrefix (j :: v')) =
      (l.filter (strictPrefix v')).map (List.cons j) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro u _
  simp [strictPrefix]

/-- Vertex blocks are contained in contour blocks. -/
private theorem mem_blocks_contour (L : List PlaneTree) (g : ℕ → ℕ) {x : List ℕ}
    (hx : x ∈ (L.mapIdx fun i c => c.vertices.map fun u => g i :: u).flatten) :
    x ∈ (L.mapIdx fun i c => c.vertexContour.map (List.cons (g i)) ++ [[]]).flatten := by
  induction L generalizing g with
  | nil => simp at hx
  | cons c L ih =>
      simp only [List.mapIdx_cons, List.flatten_cons] at hx ⊢
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        have hwc : w ∈ c.vertexContour :=
          (PlaneTree.mem_vertexContour_iff c w).mpr ((PlaneTree.mem_vertices_iff c w).mp hw)
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hwc))
      · exact List.mem_append_right _ (ih (fun i => g (i + 1)) hx)

private theorem mapIdx_split {β : Type*} (ts : List PlaneTree) {j : ℕ} (hj : j < ts.length)
    (f : ℕ → PlaneTree → β) :
    ts.mapIdx f = (ts.take j).mapIdx f ++
      f j ts[j] :: (ts.drop (j + 1)).mapIdx (fun i => f (i + (j + 1))) := by
  conv_lhs => rw [← List.take_append_drop j ts, List.drop_eq_getElem_cons hj]
  rw [List.mapIdx_append, List.mapIdx_cons]
  simp only [List.length_take, Nat.min_eq_left hj.le, Nat.zero_add]
  congr 2
  congr 1
  funext i
  congr 1
  omega

/-- Assembly of the contour decomposition at a relabelled address from the decomposition in the
child subtree. -/
private theorem split_assemble {T s sj : PlaneTree} {j m : ℕ} {v' : List ℕ}
    {preC postC preV postV A' B' V' W' : List (List ℕ)}
    (hcontour : T.vertexContour =
      [] :: (preC ++ (sj.vertexContour.map (List.cons j) ++ [[]]) ++ postC))
    (hvertices : T.vertices = [] :: (preV ++ sj.vertices.map (fun u => j :: u) ++ postV))
    (hroot : fringeRootDegree T [] = j + 1 + m)
    (hdeg : ∀ u, fringeRootDegree T (j :: u) = fringeRootDegree sj u)
    (hpreN : ∀ y, (j :: y) ∉ preC)
    (hpostF : postC.filter (strictPrefix (j :: v')) = List.replicate m [])
    (hpostN : ∀ y, (j :: y) ∉ postC)
    (hb : preC.Perm (List.replicate j [] ++ repl (fringeRootDegree T) preV))
    (hmem : ∀ x ∈ preV, x ∈ preC)
    (hC : sj.vertexContour = A' ++ s.vertexContour.map (fun u => v' ++ u) ++ B')
    (hV : sj.vertices = V' ++ v' :: W') (hA : v' ∉ A') (hB : v' ∉ B')
    (hP : (A' ++ B'.filter (strictPrefix v')).Perm (repl (fringeRootDegree sj) V'))
    (hsub : ∀ u ∈ V', u ∈ A') :
    ∃ A B V W : List (List ℕ),
      T.vertexContour = A ++ s.vertexContour.map (fun u => (j :: v') ++ u) ++ B ∧
      T.vertices = V ++ (j :: v') :: W ∧ (j :: v') ∉ A ∧ (j :: v') ∉ B ∧
      (A ++ B.filter (strictPrefix (j :: v'))).Perm (repl (fringeRootDegree T) V) ∧
      ∀ u ∈ V, u ∈ A := by
  refine ⟨[] :: preC ++ A'.map (List.cons j), B'.map (List.cons j) ++ [[]] ++ postC,
    [] :: preV ++ V'.map (fun u => j :: u), W'.map (fun u => j :: u) ++ postV,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcontour, hC]
    simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  · rw [hvertices, hV]
    simp [List.map_append, List.append_assoc]
  · intro hmem'
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hmem'
    rcases hmem' with h | h | h
    · exact List.cons_ne_nil _ _ h
    · exact hpreN v' h
    · obtain ⟨w, hw, hwv⟩ := List.mem_map.mp h
      exact hA ((List.cons.inj hwv).2 ▸ hw)
  · intro hmem'
    simp only [List.mem_append] at hmem'
    rcases hmem' with (h | h) | h
    · obtain ⟨w, hw, hwv⟩ := List.mem_map.mp h
      exact hB ((List.cons.inj hwv).2 ▸ hw)
    · simp at h
    · exact hpostN v' h
  · have hP' := hP.map (List.cons j)
    rw [List.map_append, ← filter_map_cons, ← repl_map_cons _ _ _ _ hdeg] at hP'
    have e3 : ([[]] : List (List ℕ)).filter (strictPrefix (j :: v')) = [[]] := by
      simp [strictPrefix]
    simp only [List.filter_append, hpostF, e3, List.cons_append, repl_cons, hroot,
      repl_append]
    rw [List.perm_iff_count]
    intro a
    have e1 := hb.count_eq a
    have e2 := hP'.count_eq a
    simp only [List.count_append, List.count_cons] at e1 e2 ⊢
    simp only [count_replicate_nil] at e1 e2 ⊢
    simp only [List.count_cons, List.count_nil] at e1 e2 ⊢
    linarith
  · intro u hu
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | h | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hmem _ h))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem (hsub w hw)))

/-- Contour decomposition at a vertex. -/
theorem contour_split (t : PlaneTree) : ∀ (v : List ℕ) (s : PlaneTree), t.fringe? v = some s →
    ∃ A B V W : List (List ℕ),
      t.vertexContour = A ++ s.vertexContour.map (fun u => v ++ u) ++ B ∧
      t.vertices = V ++ v :: W ∧ v ∉ A ∧ v ∉ B ∧
      (A ++ B.filter (strictPrefix v)).Perm (repl (fringeRootDegree t) V) ∧
      ∀ u ∈ V, u ∈ A := by
  induction t with
  | node ts ih =>
      intro v s hs
      cases v with
      | nil =>
          simp only [PlaneTree.fringe?_nil, Option.some.injEq] at hs
          subst hs
          refine ⟨[], [], [], ((PlaneTree.node ts).vertices).tail, ?_, ?_, by simp, by simp,
            by simp [repl_nil], by simp⟩
          · simp
          · simp [PlaneTree.vertices_node]
      | cons j v' =>
          rw [PlaneTree.fringe?_node_cons] at hs
          cases hj : ts[j]? with
          | none => simp [hj] at hs
          | some sj =>
              rw [hj, Option.bind_some] at hs
              obtain ⟨hjlt, hsj⟩ := List.getElem?_eq_some_iff.mp hj
              obtain ⟨A', B', V', W', hC, hV, hA, hB, hP, hsub⟩ :=
                ih sj (hsj ▸ List.getElem_mem hjlt) v' s hs
              have hpre := blocks_filter_other (ts.take j) (fun k => k) j v'
                (fun i hi => by simp only [List.length_take] at hi; omega)
              have hpost := blocks_filter_other (ts.drop (j + 1)) (fun k => k + (j + 1)) j v'
                (fun i _ => by omega)
              beta_reduce at hpre hpost
              have hb := blocks_perm (ts.take j) (fun k => k) (fringeRootDegree (.node ts))
                (fun i hi u => by
                  rw [fringeRootDegree_cons]
                  simp only [List.length_take] at hi
                  simp [List.getD_eq_getElem?_getD, show i < ts.length by omega,
                    List.getElem_take])
                (fun r _ => contour_perm r)
              simp only [List.length_take, Nat.min_eq_left hjlt.le, List.length_drop] at hb hpost
              have hdeg : ∀ u, fringeRootDegree (.node ts) (j :: u) = fringeRootDegree sj u := by
                intro u
                rw [fringeRootDegree_cons]
                simp [List.getD_eq_getElem?_getD, hj]
              have hroot : fringeRootDegree (.node ts) [] = j + 1 + (ts.length - (j + 1)) := by
                simp only [fringeRootDegree, PlaneTree.fringe?_nil, Option.elim_some,
                  PlaneTree.rootDegree_node]
                omega
              refine split_assemble (preV := ((ts.take j).mapIdx fun i c =>
                  c.vertices.map fun u => i :: u).flatten)
                (postV := ((ts.drop (j + 1)).mapIdx fun i c =>
                  c.vertices.map fun u => (i + (j + 1)) :: u).flatten)
                ?_ ?_ hroot hdeg hpre.2 hpost.1 hpost.2 hb
                (fun x hx => mem_blocks_contour (ts.take j) (fun k => k) hx) hC hV hA hB hP hsub
              · rw [PlaneTree.vertexContour_node, mapIdx_split ts hjlt]
                simp only [List.flatten_append, List.flatten_cons, hsj, List.append_assoc]
              · rw [PlaneTree.vertices_node, mapIdx_split ts hjlt]
                simp only [List.flatten_append, List.flatten_cons, hsj, List.append_assoc]

end BGW.Laminations.LongCycleFactorization.AuxContour
