/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferCornerAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferCornerAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootAux

/-!
# Corner transport through white-tree reduction

Even-depth addresses map to the reduced tree by grouping white grandchildren across black
siblings. Same-parity corner returns in the original tree are dominated by all ancestor returns
on the corresponding reduced branch.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- Blocks of reduced white grandchildren below the children of `t`. -/
private def reductionBlocks (t : BGW.PlaneTree) : List (List BGW.PlaneTree) :=
  t.children.map fun g => g.children.map reduceEvenDepth

/-- Reduced address of an even-depth vertex, defined by pairs of original child indices. -/
private def reducedAddress (t : BGW.PlaneTree) : List ℕ → List ℕ
  | [] => []
  | i :: j :: u => flattenOffset (reductionBlocks t) i j ::
      reducedAddress ((t.children.getD i .leaf).children.getD j .leaf) u
  | _ => []

private theorem sameParityVisits_reduceEvenDepth :
    ∀ (u : List ℕ), u.length % 2 = 0 → ∀ (q s : BGW.PlaneTree),
      q.fringe? u = some s → ∀ (k : ℕ), k < s.children.length →
      reducedAddress q u ∈ (reduceEvenDepth q).vertexContour ∧
      sameParityVisits q.vertexContour (u ++ [k]) ≤
        allAncestorVisits (reduceEvenDepth q) (reducedAddress q u) := by
  intro u
  induction u using List.twoStepInduction with
  | nil =>
      intro hu q s hs k hk
      cases q with
      | node ts =>
        simp only [BGW.PlaneTree.fringe?_nil, Option.some.injEq] at hs
        subst s
        have hroot : ([] : List ℕ) ∈ (reduceEvenDepth (.node ts)).vertexContour :=
          (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr ⟨_, BGW.PlaneTree.fringe?_nil _⟩
        refine ⟨hroot, ?_⟩
        have hk' : k < ts.length := by simpa using hk
        have hmem : ([] : List ℕ) ∈ ts[k].vertexContour :=
          (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr ⟨_, BGW.PlaneTree.fringe?_nil _⟩
        have hmem' : ([] : List ℕ) ∈ (.node ts : BGW.PlaneTree).children[k].vertexContour := by
          simpa using hmem
        rw [List.nil_append, reducedAddress, allAncestorVisits_nil,
          sameParityVisits_cons (.node ts) k hk [] hmem', sameParityVisits_nil]
        simp
  | singleton i => intro hu; simp at hu
  | cons_cons i j u' ih _ =>
      intro hu q s hs k hk
      cases q with
      | node ts =>
        rw [BGW.PlaneTree.fringe?_node_cons] at hs
        by_cases hi : i < ts.length
        · rw [List.getElem?_eq_getElem hi, Option.bind_some,
            BGW.PlaneTree.fringe?_cons] at hs
          by_cases hj : j < ts[i].children.length
          · rw [List.getElem?_eq_getElem hj, Option.bind_some] at hs
            have hu' : u'.length % 2 = 0 := by
              simp only [List.length_cons] at hu
              omega
            have hrec := ih hu' ts[i].children[j] s hs k hk
            let L := reductionBlocks (.node ts)
            let I := flattenOffset L i j
            let tail := reducedAddress ts[i].children[j] u'
            have hiL : i < L.length := by simpa [L, reductionBlocks] using hi
            have hjL : j < L[i].length := by simpa [L, reductionBlocks] using hj
            have hI := flattenOffset_lt L i hiL j hjL
            have hget? : L.flatten[I]? = some (reduceEvenDepth ts[i].children[j]) := by
              simpa only [I, L, reductionBlocks, List.getElem_map,
                BGW.PlaneTree.children_node] using getElem?_flattenOffset L i hiL j hjL
            have hget : L.flatten[I]'hI.1 = reduceEvenDepth ts[i].children[j] := by
              rw [List.getElem?_eq_getElem hI.1] at hget?
              exact Option.some.inj hget?
            have hR : reduceEvenDepth (.node ts) = .node L.flatten := by
              have hL : L.flatten = (reduceEvenDepth (.node ts)).children := by
                simpa [L, reductionBlocks] using (reduceEvenDepth_children ts).symm
              rw [hL]
              exact (BGW.PlaneTree.node_children _).symm
            have haddr : reducedAddress (.node ts) (i :: j :: u') = I :: tail := by
              simp [reducedAddress, I, tail, L, reductionBlocks, BGW.PlaneTree.children_node,
                List.getD_eq_getElem?_getD, hi, hj]
            have htail : tail ∈ L.flatten[I].vertexContour := by
              rw [hget]
              exact hrec.1
            constructor
            · rw [haddr, hR, BGW.PlaneTree.mem_vertexContour_iff]
              obtain ⟨r, hr⟩ := (BGW.PlaneTree.mem_vertexContour_iff _ _).mp htail
              refine ⟨r, ?_⟩
              rw [BGW.PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem hI.1,
                Option.bind_some]
              exact hr
            · have hs0 : ts[i].children[j].fringe? (u' ++ [k]) =
                  some s.children[k] := by
                rw [BGW.PlaneTree.fringe?_append, hs, Option.bind_some]
                simp [hk]
              have hsj : ts[i].fringe? (j :: (u' ++ [k])) = some s.children[k] := by
                rw [BGW.PlaneTree.fringe?_cons, List.getElem?_eq_getElem hj,
                  Option.bind_some, hs0]
              have hvj : j :: (u' ++ [k]) ∈ ts[i].vertexContour :=
                (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr ⟨_, hsj⟩
              have hvu : u' ++ [k] ∈ ts[i].children[j].vertexContour :=
                (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr ⟨_, hs0⟩
              have hi' : i < (.node ts : BGW.PlaneTree).children.length := by simpa using hi
              have hvj' : j :: (u' ++ [k]) ∈
                  (.node ts : BGW.PlaneTree).children[i].vertexContour := by simpa using hvj
              have hq := sameParityVisits_cons (.node ts) i hi' _ hvj'
              have hg := sameParityVisits_cons ts[i] j hj _ hvu
              have hg' : sameParityVisits (.node ts : BGW.PlaneTree).children[i].vertexContour
                  (j :: (u' ++ [k])) = sameParityVisits ts[i].children[j].vertexContour
                    (u' ++ [k]) + (if (j :: (u' ++ [k])).length % 2 = 0 then
                      ts[i].children.length - j else 0) := by simpa using hg
              have hparq : (i :: j :: (u' ++ [k])).length % 2 ≠ 0 := by
                simp only [List.length_cons, List.length_append, List.length_nil]
                omega
              have hparg : (j :: (u' ++ [k])).length % 2 = 0 := by
                simp only [List.length_cons, List.length_append, List.length_nil]
                omega
              have hI' : I < (.node L.flatten : BGW.PlaneTree).children.length := by
                simpa using hI.1
              have htail' : tail ∈
                  (.node L.flatten : BGW.PlaneTree).children[I].vertexContour := by
                simpa using htail
              have hqr := allAncestorVisits_cons (.node L.flatten) I hI' tail htail'
              change sameParityVisits (.node ts : BGW.PlaneTree).vertexContour
                  (i :: j :: (u' ++ [k])) ≤ _
              rw [hq, hg']
              simp only [hparq, ite_false, add_zero, hparg, ite_true]
              rw [haddr, hR, hqr]
              simp only [BGW.PlaneTree.children_node, hget]
              have hgap := hI.2
              have hgap' : ts[i].children.length - j ≤ L.flatten.length - I := by
                simpa only [L, reductionBlocks, List.getElem_map, List.length_map,
                  BGW.PlaneTree.children_node, I] using hgap
              exact Nat.add_le_add hrec.2 hgap'
          · rw [List.getElem?_eq_none (by simpa using hj)] at hs
            simp at hs
        · rw [List.getElem?_eq_none (by simpa using hi)] at hs
          simp at hs

private theorem sameParityVisits_le_reduced (q : BGW.PlaneTree) (v : List ℕ)
    (hv : v ∈ q.vertexContour) (hpar : v.length % 2 = 1) :
    sameParityVisits q.vertexContour v ≤
      lukasiewiczMaximum (reduceEvenDepth q) + (reduceEvenDepth q).treeHeight := by
  obtain ⟨u, k, rfl⟩ := (List.eq_nil_or_concat' v).resolve_left (by
    intro hnil
    subst v
    simp at hpar)
  have hv' := hv
  rw [BGW.PlaneTree.mem_vertexContour_iff] at hv'
  obtain ⟨r, hr⟩ := hv'
  have huvert : q.IsVertex u :=
    BGW.PlaneTree.IsVertex.prefix (v := [k]) ⟨r, hr⟩
  obtain ⟨s, hs⟩ := huvert
  have hr' := hr
  rw [BGW.PlaneTree.fringe?_append, hs, Option.bind_some, BGW.PlaneTree.fringe?_cons] at hr'
  simp only [BGW.PlaneTree.fringe?_nil] at hr'
  have hk : k < s.children.length := by
    by_contra hk
    rw [show s.children[k]? = none from List.getElem?_eq_none (by simpa using hk)] at hr'
    simp at hr'
  have hu : u.length % 2 = 0 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hpar
    omega
  have hred := sameParityVisits_reduceEvenDepth u hu q s hs k hk
  exact hred.2.trans (allAncestorVisits_le_maximum_add_height _ _ hred.1)

/-- Deterministic Step 1 corner comparison. After rerooting and reduction, the black right-corner
maximum is controlled by root degree, reduced height and the reduced-white Łukasiewicz maximum.
The exceptional first-child correction is retained explicitly. -/
theorem blackRightCornerMax_le_reducedHeight_add_lukasiewicz {N A : ℕ}
    (t : CountCell .even N A) :
    countCellBlackRightCornerMax t ≤
      (rootGraftData t.1.tree).whiteDegree +
        (reducedWhiteSubtree t.1.tree).treeHeight +
        lukasiewiczMaximum (reducedWhiteSubtree t.1.tree) := by
  apply countCellMax_le
  intro v hv
  rcases evenDepth_cases hv with rfl | ⟨i, j, w, rfl, hi, hj, hw⟩
  · rw [blackCornersRightOf_root]
    exact Nat.zero_le _
  rw [blackCornersRightOf_graft hi hj hw]
  have hwg := (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr
    ((mem_evenDepth_iff _ _).mp hw).1
  have hwpar := ((mem_evenDepth_iff _ _).mp hw).2
  have hvis : sameParityVisits t.1.tree.children[i].children[j].vertexContour w =
      blackCornersRightOf t.1.tree.children[i].children[j] w := by
    rw [sameParityVisits_eq, blackCornersRightOf_eq, hwpar]
  have hne : t.1.tree.children ≠ [] := by
    intro he
    rw [he] at hi
    simp at hi
  obtain ⟨first, rest, hc⟩ := List.exists_cons_of_ne_nil hne
  have hq : rerootFirstWhiteCorner t.1.tree =
      .node (first.children ++ [.node rest]) := by
    simp [hc, rerootFirstWhiteCorner]
  have hwhite : (rootGraftData t.1.tree).whiteDegree = rest.length + 1 := by
    simp [hc, rootGraftData, RootGraftData.whiteDegree]
  rw [hwhite]
  cases i with
  | zero =>
    simp only [hc, List.getElem_cons_zero, List.length_cons,
      Nat.sub_zero] at hj hwg hvis ⊢
    have hjb : j < first.children.length := by simpa [hc] using hj
    have hmap : j :: w ∈ (rerootFirstWhiteCorner t.1.tree).vertexContour := by
      obtain ⟨s, hs⟩ := (BGW.PlaneTree.mem_vertexContour_iff _ _).mp hwg
      apply (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr ⟨s, ?_⟩
      rw [hq, BGW.PlaneTree.fringe?_node_cons, List.getElem?_append_left hjb,
        List.getElem?_eq_getElem hjb, Option.bind_some]
      exact hs
    have hpar : (j :: w).length % 2 = 1 := by
      simp only [List.length_cons]
      omega
    have hbound := sameParityVisits_le_reduced
      (rerootFirstWhiteCorner t.1.tree) (j :: w) hmap hpar
    have hjb' : j < (rerootFirstWhiteCorner t.1.tree).children.length := by
      rw [hq]
      simp only [BGW.PlaneTree.children_node, List.length_append, List.length_cons,
        List.length_nil]
      omega
    have hwg'' : w ∈ (rerootFirstWhiteCorner t.1.tree).children[j].vertexContour := by
      simp only [hq, BGW.PlaneTree.children_node]
      simpa [hjb] using hwg
    have hrec := sameParityVisits_cons (rerootFirstWhiteCorner t.1.tree) j hjb' w hwg''
    simp only [hq, BGW.PlaneTree.children_node, List.getElem_append, hjb] at hrec
    have hqpar : (j :: w).length % 2 ≠ 0 := by omega
    simp only [hqpar, ite_false, add_zero, dite_true] at hrec
    rw [hvis] at hrec
    rw [hq, hrec] at hbound
    have hbound' : blackCornersRightOf first.children[j] w ≤
        lukasiewiczMaximum (reducedWhiteSubtree t.1.tree) +
          (reducedWhiteSubtree t.1.tree).treeHeight := by
      simpa only [reducedWhiteSubtree, hq] using hbound
    omega
  | succ r =>
    have hr : r < rest.length := by simpa [hc] using hi
    have hjb : j < rest[r].children.length := by simpa [hc] using hj
    have hwg' : w ∈ rest[r].children[j].vertexContour := by
      simpa [hc] using hwg
    have hvis' : sameParityVisits rest[r].children[j].vertexContour w =
        blackCornersRightOf rest[r].children[j] w := by
      simpa [hc] using hvis
    obtain ⟨s, hs⟩ := (BGW.PlaneTree.mem_vertexContour_iff _ _).mp hwg'
    have hsj : rest[r].fringe? (j :: w) = some s := by
      rw [BGW.PlaneTree.fringe?_cons, List.getElem?_eq_getElem hjb, Option.bind_some, hs]
    have hsold : (BGW.PlaneTree.node rest).fringe? (r :: j :: w) = some s := by
      rw [BGW.PlaneTree.fringe?_node_cons, List.getElem?_eq_getElem hr, Option.bind_some, hsj]
    have hmap : first.children.length :: r :: j :: w ∈
        (rerootFirstWhiteCorner t.1.tree).vertexContour := by
      apply (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr ⟨s, ?_⟩
      simp [hq, BGW.PlaneTree.fringe?_cons, hr, hjb, hs]
    have hpar : (first.children.length :: r :: j :: w).length % 2 = 1 := by
      simp only [List.length_cons]
      omega
    have hbound := sameParityVisits_le_reduced (rerootFirstWhiteCorner t.1.tree)
      (first.children.length :: r :: j :: w) hmap hpar
    have hlast : first.children.length <
        (rerootFirstWhiteCorner t.1.tree).children.length := by
      rw [hq]
      simp only [BGW.PlaneTree.children_node, List.length_append, List.length_cons,
        List.length_nil]
      omega
    have hvold : r :: j :: w ∈ (rerootFirstWhiteCorner t.1.tree).children[
        first.children.length].vertexContour := by
      simp only [hq, BGW.PlaneTree.children_node]
      apply (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr ⟨s, ?_⟩
      simp only [List.getElem_append, Nat.lt_irrefl, Nat.sub_self, List.getElem_cons_zero]
      exact hsold
    have h1 := sameParityVisits_cons (rerootFirstWhiteCorner t.1.tree)
      first.children.length hlast (r :: j :: w) hvold
    simp only [hq, BGW.PlaneTree.children_node, List.length_append, List.length_cons,
      List.length_nil, List.getElem_append,
      Nat.lt_irrefl, Nat.sub_self, List.getElem_cons_zero, dite_false] at h1
    have hr' : r < (.node rest : BGW.PlaneTree).children.length := by simpa using hr
    have hvr : j :: w ∈ ((BGW.PlaneTree.node rest).children[r]'hr').vertexContour := by
      apply (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr ⟨s, ?_⟩
      simpa using hsj
    have h2 := sameParityVisits_cons (.node rest) r hr' (j :: w) hvr
    have h3 := sameParityVisits_cons rest[r] j hjb w hwg'
    simp only [BGW.PlaneTree.children_node] at h2
    have hp1 : (r :: j :: w).length % 2 = 0 := by
      simp only [List.length_cons]
      omega
    have hp2 : (first.children.length :: r :: j :: w).length % 2 ≠ 0 := by omega
    have hp3 : (j :: w).length % 2 ≠ 0 := by
      simp only [List.length_cons]
      omega
    rw [h2, h3, hvis'] at h1
    rw [hq, h1] at hbound
    have hp2' : (w.length + 1 + 1 + 1) % 2 ≠ 0 := by omega
    simp only [hp2', hp1, hp3, ite_false, ite_true, add_zero] at hbound
    have hbound' : blackCornersRightOf rest[r].children[j] w + (rest.length - r) ≤
        lukasiewiczMaximum (reducedWhiteSubtree t.1.tree) +
          (reducedWhiteSubtree t.1.tree).treeHeight := by
      simpa only [reducedWhiteSubtree, hq] using hbound
    simp only [hc, List.getElem_cons_succ, List.length_cons]
    omega

end BGW.Multitype.TwoType
