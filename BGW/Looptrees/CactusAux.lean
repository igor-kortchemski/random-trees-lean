/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Geometry
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.SplitIfs

/-! Private address transport lemmas for the cactus comparison. The collapse operations are
supplied by the caller through their node equations. -/

open BGW.PlaneTree

namespace BGW.Looptrees

/-- Recursive even/odd address maps for the direct JS collapse. The natural-number component is
the source root degree. Both address maps use `[]` as the fallback for a failed child lookup.
An even step appends this fallback to the accumulated prefix, retaining that prefix. -/
private def jsAddressData : PlaneTree →
    ℕ × ((List ℕ → List ℕ) × (List ℕ → List ℕ)) :=
  PlaneTree.fold fun rs =>
    (rs.length,
      (fun u =>
        match u with
        | [] => rs.map (fun r => r.1)
        | i :: u =>
            (rs.take i).map (fun r => r.1) ++
              (match rs[i]? with
              | some r => r.2.2 u
              | none => []),
       fun u =>
        match u with
        | [] => []
        | i :: u =>
            match rs[i]? with
            | some r => i :: r.2.1 u
            | none => []))

/-- The even component of the recursive JS address map, on addresses without a validity
bundle. -/
private def jsEvenAddress (t : PlaneTree) (u : List ℕ) : List ℕ := (jsAddressData t).2.1 u

private def jsOddAddress (t : PlaneTree) (u : List ℕ) : List ℕ :=
  (jsAddressData t).2.2 u

private theorem jsAddressData_rootDegree (t : PlaneTree) :
    (jsAddressData t).1 = t.rootDegree := by
  cases t with
  | node ts => simp [jsAddressData, PlaneTree.rootDegree]

private theorem map_jsAddressData_rootDegree (ts : List PlaneTree) :
    (ts.map jsAddressData).map (fun r => r.1) = ts.map PlaneTree.rootDegree := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  exact jsAddressData_rootDegree a

private theorem jsEvenAddress_node_nil (ts : List PlaneTree) :
    jsEvenAddress (PlaneTree.node ts) [] = ts.map PlaneTree.rootDegree := by
  rw [jsEvenAddress, jsAddressData, PlaneTree.fold_node]
  dsimp only
  exact map_jsAddressData_rootDegree ts

private theorem jsEvenAddress_node_cons (ts : List PlaneTree) (i : ℕ) (u : List ℕ) :
    jsEvenAddress (PlaneTree.node ts) (i :: u) =
      (ts.take i).map PlaneTree.rootDegree ++
        (match ts[i]? with
        | some s => jsOddAddress s u
        | none => []) := by
  rw [jsEvenAddress, jsAddressData, PlaneTree.fold_node]
  dsimp only
  change ((ts.map jsAddressData).take i).map (fun r => r.1) ++
    (match (ts.map jsAddressData)[i]? with
    | some r => r.2.2 u
    | none => []) = _
  have hpre : ((ts.map jsAddressData).take i).map (fun r => r.1) =
      (ts.take i).map PlaneTree.rootDegree := by
    rw [← List.map_take]
    exact map_jsAddressData_rootDegree _
  rw [List.getElem?_map]
  cases hsi : ts[i]? with
  | none =>
    simp only [Option.map_none]
    simpa only [List.append_nil] using congrArg (fun l => l ++ []) hpre
  | some s =>
    simp only [Option.map_some]
    change _ ++ (jsAddressData s).2.2 u = _ ++ jsOddAddress s u
    rw [hpre]
    rfl

private theorem jsOddAddress_node_nil (ts : List PlaneTree) :
    jsOddAddress (PlaneTree.node ts) [] = [] := by
  rw [jsOddAddress, jsAddressData, PlaneTree.fold_node]

private theorem jsOddAddress_nil (t : PlaneTree) : jsOddAddress t [] = [] := by
  cases t with
  | node ts => exact jsOddAddress_node_nil ts

private theorem jsOddAddress_node_cons (ts : List PlaneTree) (i : ℕ) (u : List ℕ) :
    jsOddAddress (PlaneTree.node ts) (i :: u) =
      match ts[i]? with
      | some s => i :: jsEvenAddress s u
      | none => [] := by
  rw [jsOddAddress, jsAddressData, PlaneTree.fold_node]
  dsimp only
  rw [List.getElem?_map]
  cases ts[i]? <;> rfl

private def jsInvLift : List ℕ → List ℕ
  | [] => []
  | i :: u => (i + 1) :: u

private def jsEvenInvChain : List (ℕ × ((List ℕ → List ℕ) × (List ℕ → List ℕ))) →
    List ℕ → List ℕ
  | [], _ => []
  | _ :: _, [] => [0]
  | r :: rs, i :: u =>
    if i < r.1 then 0 :: r.2.2 (i :: u)
    else if i = r.1 then
      match rs with
      | [] => []
      | _ => jsInvLift (jsEvenInvChain rs u)
    else []

private def jsInvData : PlaneTree →
    ℕ × ((List ℕ → List ℕ) × (List ℕ → List ℕ)) :=
  PlaneTree.fold fun rs =>
    (rs.length,
      (fun u => jsEvenInvChain rs u,
       fun u =>
        match u with
        | [] => []
        | i :: u =>
            match rs[i]? with
            | some r => i :: r.2.1 u
            | none => []))

private theorem rootDegree_jsInvData (t : PlaneTree) :
    (jsInvData t).1 = t.rootDegree := by
  cases t with
  | node ts => simp [jsInvData, PlaneTree.rootDegree]

private def jsEvenInv (t : PlaneTree) (u : List ℕ) : List ℕ := (jsInvData t).2.1 u
private def jsOddInv (t : PlaneTree) (u : List ℕ) : List ℕ := (jsInvData t).2.2 u

private theorem jsAddress_fringe (t : PlaneTree) (u : List ℕ) (s : PlaneTree)
    (hs : t.fringe? u = some s) :
    (∃ p, ∀ v, jsEvenAddress t (u ++ v) = p ++
        if Even u.length then jsEvenAddress s v else jsOddAddress s v) ∧
      (∃ p, ∀ v, jsOddAddress t (u ++ v) = p ++
        if Even u.length then jsOddAddress s v else jsEvenAddress s v) := by
  induction u generalizing t with
  | nil =>
    simp only [PlaneTree.fringe?_nil, Option.some.injEq] at hs
    subst t
    exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | cons i u ih =>
    cases t with
    | node ts =>
      rw [PlaneTree.fringe?_node_cons] at hs
      cases hi : ts[i]? with
      | none => simp [hi] at hs
      | some r =>
        simp only [hi, Option.bind_some] at hs
        obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := ih r hs
        constructor
        · refine ⟨(ts.take i).map PlaneTree.rootDegree ++ q, fun v => ?_⟩
          rw [List.cons_append, jsEvenAddress_node_cons, hi]
          by_cases hu : Even u.length <;>
            simp [hq, List.append_assoc, List.length_cons, Nat.even_add_one, hu]
        · refine ⟨i :: p, fun v => ?_⟩
          rw [List.cons_append, jsOddAddress_node_cons, hi]
          by_cases hu : Even u.length <;> simp [hp, List.length_cons, Nat.even_add_one, hu]

private theorem jsEvenAddress_emptyChild_zero (t : PlaneTree) (w : t.Vertex)
    (hw : Even w.1.length) (h : ((t.fringe? w.1).map PlaneTree.rootDegree).getD 0 = 0) :
    jsEvenAddress t (w.1 ++ [0]) = jsEvenAddress t w.1 := by
  obtain ⟨s, hs⟩ := w.2
  obtain ⟨p, hp⟩ := (jsAddress_fringe t w.1 s hs).1
  have hbase := hp []
  simp only [List.append_nil, hw, ↓reduceIte] at hbase
  rw [hp, ite_eq_left hw, hbase]
  cases s with
  | node ts =>
    have ht : ts = [] := by
      simpa [hs, PlaneTree.rootDegree] using h
    subst ts
    rw [jsEvenAddress_node_nil, jsEvenAddress_node_cons]
    rfl

/-- At a white root, a zero-indexed descent either starts the chain or stays at its leaf. -/
private theorem jsEvenAddress_zero (t : PlaneTree) : jsEvenAddress t [0] = [] := by
  cases t with
  | node ts =>
    rw [jsEvenAddress_node_cons]
    cases ts[0]? <;> simp [jsOddAddress_nil]

private theorem jsEvenAddress_blackChild_zero (t : PlaneTree) (b : t.Vertex)
    (hb : Odd b.1.length) (i : ℕ) (hi : t.IsVertex (b.1 ++ [i])) :
    jsEvenAddress t ((b.1 ++ [i]) ++ [0]) = jsEvenAddress t b.1 ++ [i] := by
  obtain ⟨s, hs⟩ := b.2
  obtain ⟨p, hp⟩ := (jsAddress_fringe t b.1 s hs).1
  rw [List.append_assoc, hp]
  calc
    _ = p ++ [i] := by
      simp only [Nat.not_even_iff_odd.mpr hb, ↓reduceIte]
      have hlt := (isVertex_append_singleton_iff hs i).mp hi
      cases s with
      | node ts =>
        have hit : i < ts.length := by simpa [PlaneTree.rootDegree] using hlt
        rw [show [i] ++ [0] = i :: [0] from rfl, jsOddAddress_node_cons,
          List.getElem?_eq_getElem hit]
        simp only [jsEvenAddress_zero]
    _ = _ := by
      have hbase := hp []
      simp [Nat.not_even_iff_odd.mpr hb, jsOddAddress_nil] at hbase
      rw [hbase]

open scoped Classical in
private theorem jsEvenAddress_whiteStep (t : PlaneTree) (w : t.Vertex)
    (hw : Even w.1.length) (i : ℕ) (hi : t.IsVertex (w.1 ++ [i])) :
    jsEvenAddress t (w.1 ++ [i]) ++
        [((t.fringe? (w.1 ++ [i])).map PlaneTree.rootDegree).getD 0] =
      if t.IsVertex (w.1 ++ [i + 1]) then jsEvenAddress t (w.1 ++ [i + 1])
      else jsEvenAddress t w.1 := by
  classical
  obtain ⟨s, hs⟩ := w.2
  obtain ⟨p, hp⟩ := (jsAddress_fringe t w.1 s hs).1
  have hbase := hp []
  simp only [List.append_nil, hw, ↓reduceIte] at hbase
  rw [hp, hbase, fringe?_append, hs]
  simp only [hw, ↓reduceIte, Option.bind_some]
  have hlt := (isVertex_append_singleton_iff hs i).mp hi
  cases s with
  | node ts =>
    have hit : i < ts.length := by simpa [PlaneTree.rootDegree] using hlt
    rw [jsEvenAddress_node_cons, PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem hit]
    simp only [jsOddAddress_nil, List.append_nil, Option.bind_some, PlaneTree.fringe?_nil,
      Option.map_some, Option.getD_some]
    rw [List.append_assoc, ← List.map_singleton, ← List.map_append,
      ← List.take_succ_eq_append_getElem hit]
    by_cases hn : t.IsVertex (w.1 ++ [i + 1])
    · have hj : i + 1 < ts.length := by
        simpa [PlaneTree.rootDegree] using (isVertex_append_singleton_iff hs _).mp hn
      rw [ite_eq_left hn, hp, ite_eq_left hw, jsEvenAddress_node_cons, List.getElem?_eq_getElem hj]
      simp only [jsOddAddress_nil, List.append_nil]
    · have hl : ts.length ≤ i + 1 := by
        by_contra! hlt'
        exact hn ((isVertex_append_singleton_iff hs _).mpr (by
          simpa [PlaneTree.rootDegree] using hlt'))
      rw [ite_eq_right hn, jsEvenAddress_node_nil, List.take_of_length_le hl]

section Collapse

variable {appendLastChild : PlaneTree → PlaneTree → PlaneTree}
variable {jsChain : List PlaneTree → PlaneTree}
variable {jsCollapseEven jsCollapseOdd : PlaneTree → PlaneTree}
variable (appendLastChild_eq : ∀ s c, appendLastChild s c = PlaneTree.node (s.children ++ [c]))
variable (jsChain_nil : jsChain [] = PlaneTree.leaf)
variable (jsChain_cons : ∀ s ss, jsChain (s :: ss) = appendLastChild s (jsChain ss))
variable (jsCollapseEven_node : ∀ ts,
  jsCollapseEven (PlaneTree.node ts) = jsChain (ts.map jsCollapseOdd))
variable (jsCollapseOdd_node : ∀ ts,
  jsCollapseOdd (PlaneTree.node ts) = PlaneTree.node (ts.map jsCollapseEven))

include appendLastChild_eq in
private theorem fringe?_jsChain_last (s c : PlaneTree) (u : List ℕ) :
    (appendLastChild s c).fringe? (s.rootDegree :: u) = c.fringe? u := by
  simp [appendLastChild_eq, PlaneTree.rootDegree]

include appendLastChild_eq jsChain_cons in
private theorem isVertex_jsChain_cons {s : PlaneTree} {ss : List PlaneTree}
    {u : List ℕ} (h : (jsChain (s :: ss)).IsVertex u) :
    u = [] ∨ ∃ i v, u = i :: v ∧
      ((i < s.rootDegree ∧ s.IsVertex (i :: v)) ∨
        (i = s.rootDegree ∧ (jsChain ss).IsVertex v)) := by
  cases u with
  | nil => exact Or.inl rfl
  | cons i u =>
    obtain ⟨r, hr⟩ := h
    by_cases hi : i < s.rootDegree
    · refine Or.inr ⟨i, u, rfl, Or.inl ⟨hi, r, ?_⟩⟩
      rw [jsChain_cons, appendLastChild_eq, PlaneTree.fringe?_node_cons,
        List.getElem?_append_left (by simpa [PlaneTree.rootDegree] using hi)] at hr
      exact hr
    · by_cases heq : i = s.rootDegree
      · refine Or.inr ⟨i, u, rfl, Or.inr ⟨heq, r, ?_⟩⟩
        rw [jsChain_cons, heq, fringe?_jsChain_last appendLastChild_eq] at hr
        exact hr
      · have hlen : (s.children ++ [jsChain ss]).length ≤ i := by
          simp only [List.length_append, List.length_singleton]
          have hi' : s.rootDegree < i := by omega
          change s.rootDegree + 1 ≤ i
          omega
        simp [jsChain_cons, appendLastChild_eq, List.getElem?_eq_none_iff.mpr hlen] at hr

private def jsInvEvenProp (jsCollapseEven : PlaneTree → PlaneTree) (t : PlaneTree) : Prop :=
  ∀ u : List ℕ, (jsCollapseEven t).IsVertex u →
    t.IsVertex (jsEvenInv t u) ∧ jsEvenAddress t (jsEvenInv t u) = u

private def jsInvOddProp (jsCollapseOdd : PlaneTree → PlaneTree) (t : PlaneTree) : Prop :=
  ∀ u : List ℕ, (jsCollapseOdd t).IsVertex u →
    t.IsVertex (jsOddInv t u) ∧ jsOddAddress t (jsOddInv t u) = u

include jsCollapseOdd_node in
private theorem rootDegree_jsCollapseOdd (t : PlaneTree) :
    (jsCollapseOdd t).rootDegree = t.rootDegree := by
  cases t with
  | node ts => simp [jsCollapseOdd_node, PlaneTree.rootDegree]


include appendLastChild_eq jsChain_nil jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
private theorem jsInv_pair (t : PlaneTree) :
    jsInvEvenProp jsCollapseEven t ∧ jsInvOddProp jsCollapseOdd t := by
  induction t with
  | node ts ih =>
    have evenNode : ∀ ts : List PlaneTree,
        (∀ s ∈ ts, jsInvEvenProp jsCollapseEven s ∧ jsInvOddProp jsCollapseOdd s) →
          jsInvEvenProp jsCollapseEven (PlaneTree.node ts) := by
      intro rs hrs
      induction rs with
      | nil =>
        intro u hu
        have hu0 : u = [] := by
          cases u with
          | nil => rfl
          | cons i u =>
            simp [jsCollapseEven_node, jsChain_nil, PlaneTree.IsVertex, PlaneTree.leaf] at hu
        subst u
        exact ⟨(by exact ⟨_, rfl⟩), jsEvenAddress_node_nil []⟩
      | cons s ss ihss =>
        intro u hu
        rw [jsCollapseEven_node, List.map_cons] at hu
        rcases isVertex_jsChain_cons appendLastChild_eq jsChain_cons hu with rfl |
          ⟨i, u, rfl, h | h⟩
        · have hinv : jsEvenInv (PlaneTree.node (s :: ss)) [] = [0] := by
            simp [jsEvenInv, jsInvData, jsEvenInvChain]
          refine ⟨?_, ?_⟩
          · rw [hinv]
            exact ⟨s, by rw [PlaneTree.fringe?_node_cons]; rfl⟩
          · rw [hinv, jsEvenAddress_node_cons]
            simp [jsOddAddress_nil]
        · have hi : i < s.rootDegree := by
            rw [← rootDegree_jsCollapseOdd jsCollapseOdd_node]
            exact h.1
          have hs := (hrs s (by simp)).2 (i :: u) h.2
          have hinv : jsEvenInv (PlaneTree.node (s :: ss)) (i :: u) =
              0 :: jsOddInv s (i :: u) := by
            simp only [jsEvenInv, jsInvData, PlaneTree.fold_node, List.map_cons,
              jsEvenInvChain]
            split_ifs with hlt
            · rfl
            · exact (hlt ((rootDegree_jsInvData s) ▸ hi)).elim
            · exact (hlt ((rootDegree_jsInvData s) ▸ hi)).elim
          rw [hinv]
          refine ⟨?_, ?_⟩
          · obtain ⟨r, hr⟩ := hs.1
            refine ⟨r, ?_⟩
            simpa only [PlaneTree.fringe?_node_cons, List.getElem?_cons_zero,
              Option.bind_some] using hr
          · rw [jsEvenAddress_node_cons]
            simpa only [List.take_zero, List.map_nil, List.nil_append,
              List.getElem?_cons_zero] using hs.2
        · have htail : jsInvEvenProp jsCollapseEven (PlaneTree.node ss) := ihss (fun r hr =>
            hrs r (by simp [hr]))
          have hu' : (jsCollapseEven (PlaneTree.node ss)).IsVertex u := by
            rw [jsCollapseEven_node]
            exact h.2
          have hs := htail u hu'
          have heq : i = (jsInvData s).1 := by
            calc
              i = (jsCollapseOdd s).rootDegree := h.1
              _ = s.rootDegree := rootDegree_jsCollapseOdd jsCollapseOdd_node s
              _ = (jsInvData s).1 := (rootDegree_jsInvData s).symm
          have hi : i = s.rootDegree := by
            rw [← rootDegree_jsInvData]
            exact heq
          have hinv : jsEvenInv (PlaneTree.node (s :: ss)) (i :: u) =
              jsInvLift (jsEvenInv (PlaneTree.node ss) u) := by
            simp only [jsEvenInv, jsInvData, PlaneTree.fold_node, List.map_cons,
              jsEvenInvChain]
            split_ifs with hlt heq'
            · have hlt' : i < s.rootDegree := by
                rw [← rootDegree_jsInvData]
                exact hlt
              omega
            · cases ss with
              | nil => simp [jsEvenInvChain, jsInvLift]
              | cons r rs => simp [jsInvLift]
            · exact (heq' heq).elim
          rw [hinv]
          cases w : jsEvenInv (PlaneTree.node ss) u with
          | nil =>
            rw [w] at hs
            rw [jsInvLift, jsEvenAddress_node_nil]
            refine ⟨(by exact ⟨_, rfl⟩), ?_⟩
            rw [← hs.2, jsEvenAddress_node_nil, List.map_cons, hi]
          | cons j v =>
            rw [w] at hs
            rw [jsInvLift]
            obtain ⟨r, hr⟩ := hs.1
            refine ⟨?_, ?_⟩
            · refine ⟨r, ?_⟩
              simpa only [PlaneTree.fringe?_node_cons, List.getElem?_cons_succ] using hr
            · rw [jsEvenAddress_node_cons]
              rw [jsEvenAddress_node_cons] at hs
              rw [← hs.2, hi]
              simp only [List.take_succ_cons, List.map_cons, List.getElem?_cons_succ,
                List.cons_append]
    constructor
    · exact evenNode ts ih
    · intro u hu
      cases u with
      | nil =>
        have hinv : jsOddInv (PlaneTree.node ts) [] = [] := by
          simp [jsOddInv, jsInvData]
        rw [hinv]
        exact ⟨(by exact ⟨_, rfl⟩), jsOddAddress_node_nil ts⟩
      | cons i u =>
        obtain ⟨r, hr⟩ := hu
        rw [jsCollapseOdd_node, PlaneTree.fringe?_node_cons, List.getElem?_map] at hr
        cases hsi : ts[i]? with
        | none => simp [hsi] at hr
        | some s =>
          simp only [hsi, Option.map_some, Option.bind_some] at hr
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hsi
          have hmem : s ∈ ts := by
            rw [← hget]
            exact List.getElem_mem hi
          have hs := (ih s hmem).1 u ⟨r, hr⟩
          have hinv : jsOddInv (PlaneTree.node ts) (i :: u) =
              i :: jsEvenInv s u := by
            simp only [jsOddInv, jsInvData, PlaneTree.fold_node]
            simp only [List.getElem?_map, hsi, Option.map_some]
            change i :: jsEvenInv s u = _
            rfl
          rw [hinv]
          refine ⟨?_, ?_⟩
          · obtain ⟨q, hq⟩ := hs.1
            refine ⟨q, ?_⟩
            simpa only [PlaneTree.fringe?_node_cons, hsi, Option.bind_some] using hq
          · rw [jsOddAddress_node_cons, hsi]
            exact congrArg (i :: ·) hs.2

include appendLastChild_eq jsChain_nil jsChain_cons in
private theorem fringe?_jsChain_rootDegrees (ts : List PlaneTree) :
    (jsChain ts).fringe? (ts.map PlaneTree.rootDegree) = some PlaneTree.leaf := by
  induction ts with
  | nil => rw [List.map_nil, jsChain_nil, PlaneTree.fringe?_nil]
  | cons s ts ih =>
    rw [List.map_cons, jsChain_cons, fringe?_jsChain_last appendLastChild_eq]
    exact ih

include appendLastChild_eq jsChain_cons in
private theorem fringe?_jsChain_take (ts : List PlaneTree) :
    ∀ i : ℕ, ∀ hi : i < ts.length,
      (jsChain ts).fringe? ((ts.take i).map PlaneTree.rootDegree) =
        some (appendLastChild ts[i] (jsChain (ts.drop (i + 1)))) := by
  intro i
  induction i generalizing ts with
  | zero =>
    intro hi
    cases ts with
    | nil => simp at hi
    | cons s ts => simp [jsChain_cons]
  | succ i ih =>
    intro hi
    cases ts with
    | nil => simp at hi
    | cons s ts =>
      simp only [List.take_succ_cons, List.map_cons, jsChain_cons,
        fringe?_jsChain_last appendLastChild_eq]
      exact ih ts (by simpa using hi)

private def jsLeafEvenProp (jsCollapseEven : PlaneTree → PlaneTree) (t : PlaneTree) : Prop :=
  ∀ u : List ℕ, t.IsVertex u →
    ((jsCollapseEven t).IsLeaf (jsEvenAddress t u) ↔ Even u.length)

private def jsLeafOddProp (appendLastChild : PlaneTree → PlaneTree → PlaneTree)
    (jsCollapseOdd : PlaneTree → PlaneTree) (t : PlaneTree) : Prop :=
  ∀ (c : PlaneTree) (u : List ℕ), t.IsVertex u →
    ((appendLastChild (jsCollapseOdd t) c).IsLeaf (jsOddAddress t u) ↔ Odd u.length)

include appendLastChild_eq jsChain_nil jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
private theorem jsLeaf_pair (t : PlaneTree) :
    jsLeafEvenProp jsCollapseEven t ∧ jsLeafOddProp appendLastChild jsCollapseOdd t := by
  induction t with
  | node ts ih =>
    constructor
    · intro u hu
      cases u with
      | nil =>
        rw [jsCollapseEven_node, jsEvenAddress_node_nil]
        have hmap : (ts.map jsCollapseOdd).map PlaneTree.rootDegree =
            ts.map PlaneTree.rootDegree := by
          simp [List.map_map, Function.comp_def, rootDegree_jsCollapseOdd jsCollapseOdd_node]
        change (jsChain (ts.map jsCollapseOdd)).fringe? _ = some PlaneTree.leaf ↔ _
        rw [← hmap, fringe?_jsChain_rootDegrees appendLastChild_eq jsChain_nil jsChain_cons]
        simp
      | cons i u =>
        obtain ⟨r, hr⟩ := hu
        rw [PlaneTree.fringe?_node_cons] at hr
        cases hsi : ts[i]? with
        | none => simp [hsi] at hr
        | some s =>
          simp only [hsi, Option.bind_some] at hr
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hsi
          have hmem : s ∈ ts := by
            rw [← hget]
            exact List.getElem_mem hi
          rw [jsCollapseEven_node, jsEvenAddress_node_cons, hsi]
          have hmap : ((ts.map jsCollapseOdd).take i).map PlaneTree.rootDegree =
              (ts.take i).map PlaneTree.rootDegree := by
            simp only [List.map_take, List.map_map, Function.comp_def]
            apply congrArg (List.take i)
            apply List.map_congr_left
            intro a ha
            exact rootDegree_jsCollapseOdd jsCollapseOdd_node a
          change (jsChain (ts.map jsCollapseOdd)).fringe? (_ ++ _) = _ ↔ _
          rw [PlaneTree.fringe?_append, ← hmap,
            fringe?_jsChain_take appendLastChild_eq jsChain_cons _ _ (by simpa using hi)]
          have hc : (ts.map jsCollapseOdd)[i]'(by simpa using hi) = jsCollapseOdd s := by
            rw [List.getElem_map, hget]
          simp only [hc, Option.bind_some]
          simpa only [PlaneTree.IsLeaf, List.length_cons, Nat.even_add_one,
            Nat.not_even_iff_odd] using (ih s hmem).2 _ u ⟨r, hr⟩
    · intro c u hu
      cases u with
      | nil =>
        rw [jsOddAddress_nil]
        simp [PlaneTree.IsLeaf, appendLastChild_eq, PlaneTree.leaf,
          PlaneTree.node_inj]
      | cons i u =>
        obtain ⟨r, hr⟩ := hu
        rw [PlaneTree.fringe?_node_cons] at hr
        cases hsi : ts[i]? with
        | none => simp [hsi] at hr
        | some s =>
          simp only [hsi, Option.bind_some] at hr
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hsi
          have hmem : s ∈ ts := by
            rw [← hget]
            exact List.getElem_mem hi
          rw [jsOddAddress_node_cons, hsi, jsCollapseOdd_node]
          change (appendLastChild (PlaneTree.node _) c).fringe? _ = _ ↔ _
          rw [appendLastChild_eq, PlaneTree.fringe?_node_cons,
            PlaneTree.children_node, List.getElem?_append_left (by simpa using hi),
            List.getElem?_map, hsi]
          simp only [Option.map_some, Option.bind_some]
          simpa only [PlaneTree.IsLeaf, List.length_cons, Nat.odd_add_one,
            Nat.not_odd_iff_even] using (ih s hmem).1 u ⟨r, hr⟩

include appendLastChild_eq jsChain_nil jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
/-- A transported source address is a JS leaf exactly when its source depth is even. -/
private theorem isLeaf_jsEvenAddress_iff (t : PlaneTree) (v : {u : List ℕ // t.IsVertex u}) :
    (jsCollapseEven t).IsLeaf (jsEvenAddress t v.1) ↔ Even v.1.length := by
  exact (jsLeaf_pair appendLastChild_eq jsChain_nil jsChain_cons
    jsCollapseEven_node jsCollapseOdd_node t).1 v.1 v.property

include appendLastChild_eq jsChain_nil jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
/-- Every valid JS address has a valid source preimage under the explicit even address map. -/
private theorem exists_vertex_jsEvenAddress (t : PlaneTree)
    (w : {u : List ℕ // (jsCollapseEven t).IsVertex u}) :
    ∃ v : {u : List ℕ // t.IsVertex u}, jsEvenAddress t v.1 = w.1 := by
  have h := (jsInv_pair appendLastChild_eq jsChain_nil jsChain_cons
    jsCollapseEven_node jsCollapseOdd_node t).1 w.1 w.property
  exact ⟨⟨jsEvenInv t w.1, h.1⟩, h.2⟩

include appendLastChild_eq in
private theorem isVertex_appendLastChild_left (s c : PlaneTree) {u : List ℕ}
    (h : s.IsVertex u) : (appendLastChild s c).IsVertex u := by
  cases u with
  | nil => exact PlaneTree.isVertex_nil _
  | cons i u =>
    obtain ⟨r, hr⟩ := h
    rw [PlaneTree.fringe?_cons] at hr
    cases hi : s.children[i]? with
    | none => simp [hi] at hr
    | some si =>
      have hil : i < s.children.length := by
        by_contra hn
        have hn' : s.children.length ≤ i := by omega
        rw [List.getElem?_eq_none_iff.mpr hn'] at hi
        simp at hi
      simp only [hi, Option.bind_some] at hr
      refine ⟨r, ?_⟩
      simpa only [appendLastChild_eq, PlaneTree.fringe?_node_cons,
        List.getElem?_append_left hil, hi, Option.bind_some] using hr


include appendLastChild_eq jsChain_nil jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
private theorem isVertex_jsAddress_pair (t : PlaneTree) :
    (∀ v : t.Vertex, (jsCollapseEven t).IsVertex (jsEvenAddress t v.1)) ∧
      ∀ u : List ℕ, t.IsVertex u → (jsCollapseOdd t).IsVertex (jsOddAddress t u) := by
  induction t with
  | node ts ih =>
    constructor
    · rintro ⟨u, hu⟩
      cases u with
      | nil =>
        refine ⟨PlaneTree.leaf, ?_⟩
        rw [jsEvenAddress_node_nil, jsCollapseEven_node]
        have hmap : (ts.map jsCollapseOdd).map PlaneTree.rootDegree =
            ts.map PlaneTree.rootDegree := by
          simp [List.map_map, Function.comp_def, rootDegree_jsCollapseOdd jsCollapseOdd_node]
        rw [← hmap]
        exact fringe?_jsChain_rootDegrees appendLastChild_eq jsChain_nil jsChain_cons _
      | cons i u =>
        have hu' : (PlaneTree.node ts).IsVertex ([i] ++ u) := by simpa using hu
        obtain ⟨s, hs, hsu⟩ := (PlaneTree.isVertex_append_iff _ _ _).mp hu'
        have hsi : ts[i]? = some s := by
          simpa [PlaneTree.fringe?_node_cons] using hs
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hsi
        have hvalid : s.IsVertex u := hsu
        have hmem : s ∈ ts := by
          rw [← hget]
          exact List.getElem_mem hi
        rw [jsEvenAddress_node_cons, hsi, jsCollapseEven_node]
        apply (PlaneTree.isVertex_append_iff _ _ _).mpr
        have hmap : ((ts.map jsCollapseOdd).take i).map PlaneTree.rootDegree =
            (ts.take i).map PlaneTree.rootDegree := by
          simp only [List.map_take]
          apply congrArg (List.take i)
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro r hr
          exact rootDegree_jsCollapseOdd jsCollapseOdd_node r
        refine ⟨appendLastChild (jsCollapseOdd s)
          (jsChain ((ts.map jsCollapseOdd).drop (i + 1))), ?_, ?_⟩
        · rw [← hmap]
          have hc : (ts.map jsCollapseOdd)[i]'(by simpa using hi) = jsCollapseOdd s := by
            rw [List.getElem_map, hget]
          simpa only [hc] using
            fringe?_jsChain_take appendLastChild_eq jsChain_cons (ts.map jsCollapseOdd) i
              (by simpa using hi)
        · apply isVertex_appendLastChild_left appendLastChild_eq
          exact (ih s hmem).2 u hvalid
    · intro u hu
      cases u with
      | nil => exact PlaneTree.isVertex_nil _
      | cons i u =>
        have hu' : (PlaneTree.node ts).IsVertex ([i] ++ u) := by simpa using hu
        obtain ⟨s, hs, hsu⟩ := (PlaneTree.isVertex_append_iff _ _ _).mp hu'
        have hsi : ts[i]? = some s := by
          simpa [PlaneTree.fringe?_node_cons] using hs
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hsi
        have hmem : s ∈ ts := by
          rw [← hget]
          exact List.getElem_mem hi
        obtain ⟨r, hr⟩ := (ih s hmem).1 ⟨u, hsu⟩
        refine ⟨r, ?_⟩
        rw [jsCollapseOdd_node]
        rw [jsOddAddress_node_cons, hsi]
        simp only [PlaneTree.fringe?_node_cons, List.getElem?_map, hsi, Option.map_some,
          Option.bind_some]
        exact hr

include appendLastChild_eq jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
private theorem jsFringe_odd (t : PlaneTree) (u : List ℕ) (s : PlaneTree)
    (hs : t.fringe? u = some s) :
    (Odd u.length → ∃ c, (jsCollapseEven t).fringe? (jsEvenAddress t u) =
      some (appendLastChild (jsCollapseOdd s) c)) ∧
    (Even u.length → ∀ c, ∃ d, (appendLastChild (jsCollapseOdd t) c).fringe?
      (jsOddAddress t u) = some (appendLastChild (jsCollapseOdd s) d)) := by
  induction u generalizing t with
  | nil =>
    simp only [PlaneTree.fringe?_nil, Option.some.injEq] at hs
    subst t
    exact ⟨by simp, fun _ c => ⟨c, by rw [jsOddAddress_nil, PlaneTree.fringe?_nil]⟩⟩
  | cons i u ih =>
    cases t with
    | node ts =>
      rw [PlaneTree.fringe?_node_cons] at hs
      cases hi : ts[i]? with
      | none => simp [hi] at hs
      | some r =>
        simp only [hi, Option.bind_some] at hs
        obtain ⟨hil, hget⟩ := List.getElem?_eq_some_iff.mp hi
        constructor
        · intro hodd
          have he : Even u.length := by
            simpa only [List.length_cons, Nat.odd_add_one, Nat.not_odd_iff_even] using hodd
          rw [jsEvenAddress_node_cons, hi, jsCollapseEven_node, PlaneTree.fringe?_append]
          have hmap : ((ts.map jsCollapseOdd).take i).map PlaneTree.rootDegree =
              (ts.take i).map PlaneTree.rootDegree := by
            simp only [List.map_take, List.map_map, Function.comp_def]
            apply congrArg (List.take i)
            exact List.map_congr_left fun a _ => rootDegree_jsCollapseOdd jsCollapseOdd_node a
          rw [← hmap, fringe?_jsChain_take appendLastChild_eq jsChain_cons _ _
            (by simpa using hil)]
          simp only [List.getElem_map, hget, Option.bind_some]
          exact (ih r hs).2 he _
        · intro he c
          have hodd : Odd u.length := by
            simpa only [List.length_cons, Nat.even_add_one, Nat.not_even_iff_odd] using he
          rw [jsOddAddress_node_cons, hi, jsCollapseOdd_node, appendLastChild_eq,
            PlaneTree.fringe?_node_cons, PlaneTree.children_node,
            List.getElem?_append_left (by simpa using hil), List.getElem?_map, hi]
          simp only [Option.map_some, Option.bind_some]
          exact (ih r hs).1 hodd

include appendLastChild_eq jsChain_cons jsCollapseEven_node jsCollapseOdd_node in
private theorem rootDegree_fringe_jsEvenAddress_of_odd (t : PlaneTree)
    (b : t.Vertex) (hb : Odd b.1.length) :
    ((jsCollapseEven t).fringe? (jsEvenAddress t b.1)).map PlaneTree.rootDegree =
      ((t.fringe? b.1).map fun s => s.rootDegree + 1) := by
  obtain ⟨s, hs⟩ := b.2
  obtain ⟨c, hc⟩ :=
    (jsFringe_odd appendLastChild_eq jsChain_cons jsCollapseEven_node jsCollapseOdd_node
      t b.1 s hs).1 hb
  rw [hc, hs, appendLastChild_eq]
  simp only [Option.map_some, PlaneTree.rootDegree, PlaneTree.children_node,
    List.length_append, List.length_singleton]
  exact congrArg (fun n => some (n + 1)) (rootDegree_jsCollapseOdd jsCollapseOdd_node s)

end Collapse

end BGW.Looptrees
