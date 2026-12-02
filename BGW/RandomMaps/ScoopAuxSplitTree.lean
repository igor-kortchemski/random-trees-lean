/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitBase
public import BGW.Looptrees.Cactus
public import Mathlib.SetTheory.Cardinal.Finite
import all BGW.RandomMaps.ScoopAuxSplitTreeFacts
import all BGW.RandomMaps.ScoopAuxSplitIso
import all BGW.RandomMaps.ScoopAuxSplitEulerSplit
import all BGW.RandomMaps.ScoopAuxSplitWalk

/-!
# The scoop component tree

The external contour determines a plane tree whose white vertices are exterior vertices
and whose black vertices are the simple components.
-/

public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees
open BGW.Multitype.TwoType (jsCollapseEven)

namespace BGW.RandomMaps

namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

/-- Contour labels: even positions are exterior corners, odd positions components. -/
private def contourLabel (j : ℕ) : OrbitClass R.rotation.vertex ⊕ R.Component :=
  if j % 2 = 0 then Sum.inl (orbit R.rotation.vertex (R.externalWalk (j / 2)).1)
  else Sum.inr (R.walkComponent (j / 2))

/-- The closed contour without its final return to the root. -/
private def scoopContour : List (OrbitClass R.rotation.vertex ⊕ R.Component) :=
  (List.range (2 * R.perimeter)).map R.contourLabel

private theorem incidence_walk_support {v : R.IncidenceVertex}
    (p : R.incidenceGraph.Walk v v) (hp : p.darts = List.ofFn R.contourDart) :
    p.support.dropLast.map (Sum.map Subtype.val id) = R.scoopContour := by
  rw [← SimpleGraph.Walk.map_fst_darts, hp, List.map_map]
  apply List.ext_getElem
  · simp [scoopContour]
  · intro j hj hk
    simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, R.contourDart_fst]
    unfold scoopContour at hk ⊢
    simp only [List.getElem_map, List.getElem_range, contourLabel]
    split_ifs
    · change Sum.inl (orbit R.rotation.vertex
        (R.externalIndexEquiv ⟨j / 2, by simp at hj; omega⟩).1) = _
      rw [R.externalIndexEquiv_apply]
    · change Sum.inr (orbit R.scoopPerm (R.externalIndexEquiv
        ⟨j / 2, by simp at hj; omega⟩)) = _
      rw [R.externalIndexEquiv_apply, R.walkComponent_eq]

open scoped Classical in
/-- Depth-first outdegrees read from a closed contour: at a first occurrence, the root has as
many children as occurrences and any other vertex one fewer. -/
private def contourDegrees {β : Type*} (l : List β) : List ℕ :=
  l.zipIdx.filterMap fun x =>
    if x.1 ∈ l.take x.2 then none else some (l.count x.1 - if x.2 = 0 then 0 else 1)

private theorem visitDegrees_zipIdx {V : Type*} [DecidableEq V] (f : V → ℕ)
    (pre xs : List V) :
    (xs.zipIdx pre.length).filterMap
        (fun x => if x.1 ∈ (pre ++ xs).take x.2 then none else some (f x.1)) =
      visitDegrees f pre xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons a xs ih =>
    have hlen : (pre ++ [a]).length = pre.length + 1 := by simp
    have happ : (pre ++ [a]) ++ xs = pre ++ a :: xs := by simp
    have hseen : visitDegrees f (pre ++ [a]) xs = visitDegrees f (a :: pre) xs :=
      visitDegrees_congr (by
        simp only [List.mem_cons, List.mem_append]
        tauto) (by simp)
    rw [List.zipIdx_cons, List.filterMap_cons, List.take_append_length]
    have htail : (xs.zipIdx (pre.length + 1)).filterMap
        (fun x => if x.1 ∈ (pre ++ a :: xs).take x.2 then none else some (f x.1)) =
        visitDegrees f (a :: pre) xs := by
      rw [← hlen, ← happ, ih, hseen]
    rw [htail]
    by_cases ha : a ∈ pre <;> simp [visitDegrees, ha]

open scoped Classical in
private theorem contourDegrees_of_closed_support {V : Type*}
    (r : V) (xs : List V) :
    contourDegrees (r :: xs) = closedVisitDegrees ((r :: xs) ++ [r]) := by
  let f : V → ℕ := fun a => (r :: xs).count a - 1
  let g : V → ℕ := fun a => ((r :: xs) ++ [r]).count a - 1
  have hzip := visitDegrees_zipIdx f [r] xs
  change (xs.zipIdx 1).filterMap
      (fun x => if x.1 ∈ (r :: xs).take x.2 then none else some (f x.1)) =
      visitDegrees f [r] xs at hzip
  have htail : (xs.zipIdx 1).filterMap (fun x =>
      if x.1 ∈ (r :: xs).take x.2 then none
      else some ((r :: xs).count x.1 - if x.2 = 0 then 0 else 1)) =
      visitDegrees f [r] xs := by
    rw [← hzip]
    apply List.filterMap_congr
    rintro ⟨a, i⟩ hi
    have hi' := (List.mem_zipIdx hi).1
    have hn : i ≠ 0 := by omega
    simp [hn, f]
  have hread : visitDegrees g [r] (xs ++ [r]) = visitDegrees f [r] xs := by
    rw [visitDegrees_append]
    have hr : r ∈ xs ++ [r] := by simp
    simp only [visitDegrees, ite_eq_left hr, List.append_nil]
    apply visitDegrees_congr (by simp)
    intro a _ ha
    have hne : a ≠ r := by simpa using ha
    simp [g, f, List.count_append, Ne.symm hne]
  unfold contourDegrees closedVisitDegrees
  simp only [List.zipIdx_cons, List.filterMap_cons, List.take_zero, List.not_mem_nil, ite_false,
    List.cons_append, visitDegrees]
  rw [htail]
  change _ :: visitDegrees f [r] xs = g r :: visitDegrees g [r] (xs ++ [r])
  rw [hread]
  simp [g, List.count_append]

private theorem decode_closed_tree_walk {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : V} (p : G.Walk r r)
    (hp : 0 < p.length) (hn : p.darts.Nodup)
    (hs : ∀ d : G.Dart, d ∈ p.darts) :
    ∃ (t : PlaneTree) (label : List ℕ → V),
      (∀ ⦃u v : List ℕ⦄, t.IsVertex u → t.IsVertex v → label u = label v → u = v) ∧
      t.vertexContour.map label = p.support ∧
      PlaneTree.ofDegrees? (contourDegrees p.support.dropLast) = some t := by
  obtain ⟨t, f, hi, hc, hd⟩ := realize_closed_tree_walk hG.isAcyclic p hn
  refine ⟨t, f, hi, hc, PlaneTree.ofDegrees?_eq_some_iff.mpr ?_⟩
  have hnil : ¬p.Nil := by
    intro hz
    have he := hz.length_eq_zero
    omega
  have hroot : r ∈ p.support.dropLast := by
    rw [← SimpleGraph.Walk.map_fst_darts]
    cases p with
    | nil => exact (hnil SimpleGraph.Walk.Nil.nil).elim
    | cons h q => exact List.mem_map.mpr ⟨⟨(_, _), h⟩, hs _, rfl⟩
  rw [hd]
  have hlast := p.support_dropLast_concat hnil
  rw [p.support_dropLast hnil] at hlast
  cases hxs : p.support.dropLast with
  | nil => simp [hxs] at hroot
  | cons x xs =>
    have hhead : p.support.dropLast.head? = some r := by
      rw [← p.support_dropLast hnil]
      exact (List.head_eq_iff_head?_eq_some p.dropLast.support_ne_nil).mp
        p.dropLast.head_support
    have hx : x = r := by simpa [hxs] using hhead
    subst x
    rw [← hlast, hxs, contourDegrees_of_closed_support]

/-- The tree of components `Tree(T)` in [CurienKortchemski2015]: white (even-depth) vertices
are exterior vertices,
black (odd-depth) vertices are components, rooted at the corner at the target of the root dart.
Its contour is the external walk, so the root-edge component is the first child of the root.
The decoder's `getD PlaneTree.leaf` fallback is unreachable: `size_scoopTree` and
`perimeter_pos` rule it out. -/
def scoopTree : PlaneTree :=
  (PlaneTree.ofDegrees? (contourDegrees R.scoopContour)).getD PlaneTree.leaf

private theorem contourDegrees_map_injective {β γ : Type*} (e : β → γ)
    (he : Function.Injective e) (l : List β) :
    contourDegrees (l.map e) = contourDegrees l := by
  classical
  unfold contourDegrees
  rw [← List.map_zipIdx, List.filterMap_map]
  apply List.filterMap_congr
  rintro ⟨a, i⟩ _
  have hmem : e a ∈ (l.take i).map e ↔ a ∈ l.take i := by
    constructor
    · intro h
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp h
      exact (he hba) ▸ hb
    · exact List.mem_map_of_mem
  simp only [Function.comp_apply, Prod.map_apply, id_eq, ← List.map_take, hmem,
    List.count_map_of_injective _ _ he]

private theorem contourDegrees_map_equiv {β γ : Type*} (e : β ≃ γ) (l : List β) :
    contourDegrees (l.map e) = contourDegrees l :=
  contourDegrees_map_injective e e.injective l

private theorem vertex_iterate_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S)
    (k : ℕ) (d : Fin (2 * m)) :
    h.choose ((R.rotation.vertex.symm ^ k) d) =
      (S.rotation.vertex.symm ^ k) (h.choose d) := by
  have hs : ∀ x, h.choose (R.rotation.vertex.symm x) =
      S.rotation.vertex.symm (h.choose x) := by
    intro x
    apply S.rotation.vertex.injective
    have hσ := h.choose_spec.2.1 (R.rotation.vertex.symm x)
    rw [← hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hs, ih]

private theorem externalWalk_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S)
    (i : ℕ) : h.choose (R.externalWalk i).1 = (S.externalWalk i).1 := by
  have hα := h.choose_spec.1
  have hσ := h.choose_spec.2.1
  have hr := h.choose_spec.2.2
  have hφ : ∀ d, h.choose (R.rotation.facePerm d) =
      S.rotation.facePerm (h.choose d) := by
    intro d
    simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply, hα, hσ]
  induction i with
  | zero =>
    exact (hα R.rootDart).trans (congrArg S.rotation.edge hr)
  | succ i ih =>
    have ih' : h.choose ((R.rotation.facePerm ^ i) (R.rotation.edge R.rootDart)) =
        (S.rotation.facePerm ^ i) (S.rotation.edge S.rootDart) := by
      rw [← R.externalWalk_apply, ← S.externalWalk_apply]
      exact ih
    rw [R.externalWalk_apply, S.externalWalk_apply, pow_succ', pow_succ',
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hφ, ih']

private theorem scoopFacePerm_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S)
    (d : Fin (2 * m)) : h.choose (R.scoopFacePerm d) = S.scoopFacePerm (h.choose d) := by
  have hα := h.choose_spec.1
  have hσ := h.choose_spec.2.1
  have hr := h.choose_spec.2.2
  have hφ : ∀ x, h.choose (R.rotation.facePerm x) =
      S.rotation.facePerm (h.choose x) := by
    intro x
    simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply, hα, hσ]
  by_cases hd : R.IsExternal d
  · have hdS : S.IsExternal (h.choose d) := (isExternal_of_data hα hσ hr d).mp hd
    obtain ⟨k, hk, hPk, he, hmin⟩ := R.scoopFacePerm_apply_of_isExternal hd
    obtain ⟨l, hl, hPl, heS, hminS⟩ := S.scoopFacePerm_apply_of_isExternal hdS
    have hPkS : S.IsExternal ((S.rotation.vertex.symm ^ k)
        (S.rotation.facePerm (h.choose d))) := by
      rw [← hφ, ← R.vertex_iterate_iso h]
      exact (isExternal_of_data hα hσ hr _).mp hPk
    have hkl : k = l := by
      by_contra hne
      rcases Nat.lt_or_ge k l with hlt | hge
      · exact hminS k hk hlt hPkS
      · have hlt : l < k := Nat.lt_of_le_of_ne hge (Ne.symm hne)
        apply hmin l hl hlt
        apply (isExternal_of_data hα hσ hr _).mpr
        have hmap : h.choose ((R.rotation.vertex.symm ^ l) (R.rotation.facePerm d)) =
            (S.rotation.vertex.symm ^ l) (S.rotation.facePerm (h.choose d)) := by
          rw [R.vertex_iterate_iso, hφ]
        rwa [hmap]
    have hmap : h.choose ((R.rotation.vertex.symm ^ k) (R.rotation.facePerm d)) =
        (S.rotation.vertex.symm ^ k) (S.rotation.facePerm (h.choose d)) := by
      rw [R.vertex_iterate_iso, hφ]
    calc
      h.choose (R.scoopFacePerm d) = h.choose
          ((R.rotation.vertex.symm ^ k) (R.rotation.facePerm d)) := congrArg h.choose he
      _ = (S.rotation.vertex.symm ^ k) (S.rotation.facePerm (h.choose d)) := hmap
      _ = S.scoopFacePerm (h.choose d) := by rw [hkl, heS]
  · have hdS : ¬ S.IsExternal (h.choose d) :=
      fun hext => hd ((isExternal_of_data hα hσ hr d).mpr hext)
    rw [R.scoopFacePerm_apply_of_not_isExternal hd,
      S.scoopFacePerm_apply_of_not_isExternal hdS, hφ]

private def scoopPermEquivOf {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.ExternalDart ≃ S.ExternalDart :=
  externalDartEquivOf h

private theorem scoopPerm_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S)
    (d : R.ExternalDart) : (R.scoopPermEquivOf h) (R.scoopPerm d) =
      S.scoopPerm (R.scoopPermEquivOf h d) := by
  apply Subtype.ext
  exact R.scoopFacePerm_iso h d.1

private def componentEquivOfIso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.Component ≃ S.Component :=
  orbitEquivOf (R.scoopPermEquivOf h) (R.scoopPerm_iso h)

private def vertexOrbitEquivOfIso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    OrbitClass R.rotation.vertex ≃ OrbitClass S.rotation.vertex :=
  orbitEquivOf h.choose h.choose_spec.2.1

private theorem contourLabel_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S)
    (j : ℕ) : Sum.map (R.vertexOrbitEquivOfIso h) (R.componentEquivOfIso h)
      (R.contourLabel j) = S.contourLabel j := by
  unfold contourLabel
  split_ifs with hj
  · have hv := R.externalWalk_iso h (j / 2)
    change Sum.inl (orbit S.rotation.vertex (h.choose (R.externalWalk (j / 2)).1)) = _
    rw [hv]
  · change Sum.inr (orbitMap (R.scoopPermEquivOf h) (R.scoopPerm_iso h)
      (orbit R.scoopPerm (R.externalWalk (j / 2)))) = _
    change Sum.inr (orbit S.scoopPerm
      ((R.scoopPermEquivOf h) (R.externalWalk (j / 2)))) = _
    rw [show (R.scoopPermEquivOf h) (R.externalWalk (j / 2)) =
      S.externalWalk (j / 2) by
        apply Subtype.ext
        exact R.externalWalk_iso h (j / 2)]
    rfl

private theorem scoopTree_eq_of_iso_aux {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.scoopTree = S.scoopTree := by
  classical
  let e := Equiv.sumCongr (R.vertexOrbitEquivOfIso h) (R.componentEquivOfIso h)
  have hc : R.scoopContour.map e = S.scoopContour := by
    unfold scoopContour
    rw [← perimeter_iso_aux h, List.map_map]
    apply List.map_congr_left
    intro j hj
    exact R.contourLabel_iso h j
  have hd := congrArg contourDegrees hc
  rw [contourDegrees_map_equiv e] at hd
  unfold scoopTree
  rw [hd]

private def whiteToExterior (w : WhiteVertex R.scoopTree) : R.ExteriorVertex :=
  ⟨orbit R.rotation.vertex
      (R.externalWalk ((PlaneTree.vertexContour R.scoopTree).idxOf w.1.1 / 2)).1,
    ⟨_, (R.externalWalk _).2, rfl⟩⟩

private def blackToComponent (b : BlackVertex R.scoopTree) : R.Component :=
  R.walkComponent ((PlaneTree.vertexContour R.scoopTree).idxOf b.1.1 / 2)

private theorem exists_scoopTreeLabel :
    ∃ label : List ℕ → R.IncidenceVertex,
      (∀ ⦃u v : List ℕ⦄, R.scoopTree.IsVertex u → R.scoopTree.IsVertex v →
        label u = label v → u = v) ∧
      R.scoopTree.vertexContour.length = 2 * R.perimeter + 1 ∧
      ∀ (j : Fin (2 * R.perimeter)) (u : List ℕ),
        R.scoopTree.vertexContour[(j : ℕ)]? = some u → label u = (R.contourDart j).fst := by
  classical
  obtain ⟨v, p, hp, hn, hs, hpos⟩ := R.incidence_walk
  obtain ⟨t, f, hi, hf, hd⟩ := decode_closed_tree_walk
    R.incidence_isTree_bijective.1 p hpos hn hs
  have hinj : Function.Injective
      (Sum.map (Subtype.val : R.ExteriorVertex → _) (id : R.Component → R.Component)) :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  have ht : R.scoopTree = t := by
    unfold scoopTree
    rw [← R.incidence_walk_support p hp, contourDegrees_map_injective _ hinj, hd]
    rfl
  rw [ht]
  have hlen : t.vertexContour.length = 2 * R.perimeter + 1 := by
    have h := congrArg List.length hf
    simpa [SimpleGraph.Walk.length_support, ← SimpleGraph.Walk.length_darts, hp] using h
  refine ⟨f, hi, hlen, ?_⟩
  intro j u hu
  have h : (t.vertexContour.map f).dropLast =
      List.ofFn (fun j => (R.contourDart j).fst) := by
    rw [hf, ← SimpleGraph.Walk.map_fst_darts, hp, List.map_ofFn]
    rfl
  have he := congrArg (fun l : List R.IncidenceVertex => l[(j : ℕ)]?) h
  have hj : (j : ℕ) < (t.vertexContour.map f).length - 1 := by
    simp [hlen, j.isLt]
  rw [List.getElem?_dropLast, ite_eq_left hj, List.getElem?_map, hu] at he
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at he
  exact Option.some.inj he

private def scoopTreeLabel : List ℕ → R.IncidenceVertex :=
  R.exists_scoopTreeLabel.choose

private theorem scoopTreeLabel_inj {u v : List ℕ}
    (hu : R.scoopTree.IsVertex u) (hv : R.scoopTree.IsVertex v)
    (he : R.scoopTreeLabel u = R.scoopTreeLabel v) : u = v :=
  R.exists_scoopTreeLabel.choose_spec.1 hu hv he

private theorem length_scoopTreeContour :
    R.scoopTree.vertexContour.length = 2 * R.perimeter + 1 :=
  R.exists_scoopTreeLabel.choose_spec.2.1

private theorem scoopTreeLabel_at (j : Fin (2 * R.perimeter)) {u : List ℕ}
    (hu : R.scoopTree.vertexContour[(j : ℕ)]? = some u) :
    R.scoopTreeLabel u = (R.contourDart j).fst :=
  R.exists_scoopTreeLabel.choose_spec.2.2 j u hu

private theorem getElem?_scoopTreeContour_first {u : List ℕ} (hu : R.scoopTree.IsVertex u) :
    R.scoopTree.vertexContour[R.scoopTree.vertexContour.idxOf u]? = some u := by
  have h := List.idxOf_lt_length_of_mem ((mem_vertexContour_iff _ _).mpr hu)
  rw [List.getElem?_eq_getElem h, List.getElem_idxOf h]

private theorem scoopTreeContour_first_lt {u : List ℕ} (hu : R.scoopTree.IsVertex u) :
    R.scoopTree.vertexContour.idxOf u < 2 * R.perimeter := by
  have hi := R.getElem?_scoopTreeContour_first hu
  have hidx := (List.getElem?_eq_some_iff.mp hi).1
  rw [R.length_scoopTreeContour] at hidx
  by_contra! h
  have heq : R.scoopTree.vertexContour.idxOf u = 2 * R.perimeter := by omega
  have hlast := getLast?_vertexContour R.scoopTree
  rw [List.getLast?_eq_getElem?, R.length_scoopTreeContour, Nat.add_sub_cancel] at hlast
  rw [heq, hlast] at hi
  have hu' : u = [] := (Option.some.inj hi).symm
  subst u
  have hz := head?_vertexContour R.scoopTree
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hz
  have hzero : R.scoopTree.vertexContour.idxOf [] = 0 := by simp [hl]
  have := R.perimeter_pos
  omega

private theorem scoopTreeLabel_at_first {u : List ℕ} (hu : R.scoopTree.IsVertex u) :
    R.scoopTreeLabel u =
      if u.length % 2 = 0 then Sum.inl (R.exteriorAt
        ⟨R.scoopTree.vertexContour.idxOf u / 2, by
          have := R.scoopTreeContour_first_lt hu; omega⟩)
      else Sum.inr (R.componentAt ⟨R.scoopTree.vertexContour.idxOf u / 2, by
        have := R.scoopTreeContour_first_lt hu; omega⟩) := by
  have hp := idxOf_vertexContour_add_length R.scoopTree u hu
  have he : R.scoopTree.vertexContour.idxOf u % 2 = 0 ↔ u.length % 2 = 0 := by omega
  have h := R.scoopTreeLabel_at ⟨_, R.scoopTreeContour_first_lt hu⟩
    (R.getElem?_scoopTreeContour_first hu)
  rw [R.contourDart_fst] at h
  simpa only [he] using h

private theorem scoopTreeLabel_white (w : WhiteVertex R.scoopTree) :
    R.scoopTreeLabel w.1.1 = Sum.inl (R.whiteToExterior w) := by
  have he : w.1.1.length % 2 = 0 := by
    obtain ⟨k, hk⟩ := w.2
    omega
  rw [R.scoopTreeLabel_at_first w.1.2, ite_eq_left he]
  congr 1
  apply Subtype.ext
  exact congrArg (fun d : R.ExternalDart => orbit R.rotation.vertex d.1)
    (R.externalIndexEquiv_apply _)

private theorem scoopTreeLabel_black (b : BlackVertex R.scoopTree) :
    R.scoopTreeLabel b.1.1 = Sum.inr (R.blackToComponent b) := by
  have he : b.1.1.length % 2 ≠ 0 := by
    obtain ⟨k, hk⟩ := b.2
    omega
  rw [R.scoopTreeLabel_at_first b.1.2, ite_eq_right he]
  congr 1
  change orbit R.scoopPerm (R.externalIndexEquiv _) = R.walkComponent _
  rw [R.externalIndexEquiv_apply, R.walkComponent_eq]

private theorem scoopTreeContour_even_aux (i : Fin R.perimeter) :
    ∃ w : WhiteVertex R.scoopTree, R.scoopTree.vertexContour[2 * (i : ℕ)]? = some w.1.1 ∧
      R.whiteToExterior w = R.exteriorAt i := by
  let c := R.scoopTree.vertexContour
  have hj : 2 * (i : ℕ) < 2 * R.perimeter := by omega
  have hc : 2 * (i : ℕ) < c.length := by
    change 2 * (i : ℕ) < R.scoopTree.vertexContour.length
    rw [R.length_scoopTreeContour]
    omega
  let u := c[2 * (i : ℕ)]'hc
  have hu : R.scoopTree.IsVertex u :=
    (mem_vertexContour_iff _ _).mp (List.getElem_mem hc)
  have hget : c[2 * (i : ℕ)]? = some u := List.getElem?_eq_getElem hc
  have hl := R.scoopTreeLabel_at ⟨_, hj⟩ hget
  rw [R.contourDart_fst] at hl
  have hl' : R.scoopTreeLabel u = Sum.inl (R.exteriorAt i) := by
    simpa using hl
  have hpar : u.length % 2 = 0 := by
    have ha := R.scoopTreeLabel_at_first hu
    rw [hl'] at ha
    split at ha
    · assumption
    · cases ha
  let w : WhiteVertex R.scoopTree := ⟨⟨u, hu⟩, ⟨u.length / 2, by
    change u.length = u.length / 2 + u.length / 2
    omega⟩⟩
  exact ⟨w, hget, Sum.inl.inj ((R.scoopTreeLabel_white w).symm.trans hl')⟩

private theorem scoopTreeContour_odd_aux (i : Fin R.perimeter) :
    ∃ b : BlackVertex R.scoopTree,
      R.scoopTree.vertexContour[2 * (i : ℕ) + 1]? = some b.1.1 ∧
      R.blackToComponent b = R.componentAt i := by
  let c := R.scoopTree.vertexContour
  have hj : 2 * (i : ℕ) + 1 < 2 * R.perimeter := by omega
  have hc : 2 * (i : ℕ) + 1 < c.length := by
    change 2 * (i : ℕ) + 1 < R.scoopTree.vertexContour.length
    rw [R.length_scoopTreeContour]
    omega
  let u := c[2 * (i : ℕ) + 1]'hc
  have hu : R.scoopTree.IsVertex u :=
    (mem_vertexContour_iff _ _).mp (List.getElem_mem hc)
  have hget : c[2 * (i : ℕ) + 1]? = some u := List.getElem?_eq_getElem hc
  have hl := R.scoopTreeLabel_at ⟨_, hj⟩ hget
  rw [R.contourDart_fst] at hl
  have hl' : R.scoopTreeLabel u = Sum.inr (R.componentAt i) := by
    have hi : (⟨(2 * (i : ℕ) + 1) / 2, by omega⟩ : Fin R.perimeter) = i :=
      Fin.ext (by dsimp; omega)
    simpa only [show (2 * (i : ℕ) + 1) % 2 ≠ 0 by omega, ite_false, hi] using hl
  have hpar : u.length % 2 ≠ 0 := by
    have ha := R.scoopTreeLabel_at_first hu
    rw [hl'] at ha
    split at ha
    · cases ha
    · assumption
  let b : BlackVertex R.scoopTree := ⟨⟨u, hu⟩, ⟨u.length / 2, by
    change u.length = 2 * (u.length / 2) + 1
    omega⟩⟩
  exact ⟨b, hget, Sum.inr.inj ((R.scoopTreeLabel_black b).symm.trans hl')⟩

private theorem whiteToExterior_bijective : Function.Bijective R.whiteToExterior := by
  constructor
  · intro w w' hw
    have he := (R.scoopTreeLabel_white w).trans
      ((congrArg Sum.inl hw).trans (R.scoopTreeLabel_white w').symm)
    exact Subtype.ext (Subtype.ext (R.scoopTreeLabel_inj w.1.2 w'.1.2 he))
  · intro x
    obtain ⟨i, hi⟩ := R.exteriorAt_surjective x
    obtain ⟨w, _, hw⟩ := R.scoopTreeContour_even_aux i
    exact ⟨w, hw.trans hi⟩

private theorem blackToComponent_bijective : Function.Bijective R.blackToComponent := by
  constructor
  · intro b b' hb
    have he := (R.scoopTreeLabel_black b).trans
      ((congrArg Sum.inr hb).trans (R.scoopTreeLabel_black b').symm)
    exact Subtype.ext (Subtype.ext (R.scoopTreeLabel_inj b.1.2 b'.1.2 he))
  · intro c
    obtain ⟨i, hi⟩ := R.componentAt_surjective c
    obtain ⟨b, _, hb⟩ := R.scoopTreeContour_odd_aux i
    exact ⟨b, hb.trans hi⟩

/-- White vertices of the tree are the exterior vertices, read at their first contour
visit. -/
def exteriorEquiv : WhiteVertex R.scoopTree ≃ R.ExteriorVertex :=
  Equiv.ofBijective _ R.whiteToExterior_bijective

/-- Black vertices of the tree are the components, read at their first contour visit. -/
def componentEquiv : BlackVertex R.scoopTree ≃ R.Component :=
  Equiv.ofBijective _ R.blackToComponent_bijective

/-- Even contour positions identify the origins of the external-walk darts. -/
theorem scoopTree_contour_even (i : Fin R.perimeter) :
    ∃ w : WhiteVertex R.scoopTree,
      (PlaneTree.vertexContour R.scoopTree)[2 * (i : ℕ)]? = some w.1.1 ∧
      (R.exteriorEquiv w).1 =
        orbit R.rotation.vertex (R.externalWalk i).1 := by
  obtain ⟨w, hw, he⟩ := R.scoopTreeContour_even_aux i
  refine ⟨w, hw, ?_⟩
  change (R.whiteToExterior w).1 = _
  rw [he]
  exact congrArg (fun d : R.ExternalDart => orbit R.rotation.vertex d.1)
    (R.externalIndexEquiv_apply i)

/-- Odd contour positions identify the components of the external-walk darts. -/
theorem scoopTree_contour_odd (i : Fin R.perimeter) :
    ∃ b : BlackVertex R.scoopTree,
      (PlaneTree.vertexContour R.scoopTree)[2 * (i : ℕ) + 1]? = some b.1.1 ∧
      R.componentEquiv b = R.walkComponent i := by
  obtain ⟨b, hb, he⟩ := R.scoopTreeContour_odd_aux i
  refine ⟨b, hb, ?_⟩
  change R.blackToComponent b = _
  rw [he]
  change orbit R.scoopPerm (R.externalIndexEquiv i) = _
  rw [R.externalIndexEquiv_apply, R.walkComponent_eq]

/-- **Target-root corner.** The root of the tree is the target of the root dart. -/
theorem exteriorEquiv_rootWhiteVertex :
    (R.exteriorEquiv (⟨⟨[], isVertex_nil R.scoopTree⟩, ⟨0, rfl⟩⟩ :
      WhiteVertex R.scoopTree)).1 =
      orbit R.rotation.vertex (R.rotation.edge R.rootDart) := by
  change orbit R.rotation.vertex (R.externalWalk (R.scoopTree.vertexContour.idxOf [] / 2)).1 =
    orbit R.rotation.vertex (R.rotation.edge R.rootDart)
  have hidx : R.scoopTree.vertexContour.idxOf [] = 0 :=
    (List.idxOf_eq_zero_iff_eq_nil_or_head_eq []).mpr
      (Or.inr (head?_vertexContour R.scoopTree))
  rw [hidx, Nat.zero_div, R.externalWalk_apply, pow_zero, Equiv.Perm.one_apply]

/-- The root of the tree has a first child. -/
theorem isVertex_zero_scoopTree : R.scoopTree.IsVertex [0] := by
  obtain ⟨b, hb, _⟩ := R.scoopTree_contour_odd ⟨0, R.perimeter_pos⟩
  apply (isVertex_singleton_iff _ _).mpr
  by_contra! h
  have hn : R.scoopTree.children = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have ht : R.scoopTree = leaf := by rw [← node_children R.scoopTree, hn, leaf]
  simp [ht] at hb

/-- **First child.** The first child of the root is the root-edge component. -/
theorem componentEquiv_firstChild :
    R.componentEquiv ⟨⟨[0], R.isVertex_zero_scoopTree⟩, ⟨0, rfl⟩⟩ =
      R.rootComponent := by
  change R.walkComponent (R.scoopTree.vertexContour.idxOf [0] / 2) = R.rootComponent
  have hidx : R.scoopTree.vertexContour.idxOf [0] = 1 := by
    have hpos := (isVertex_singleton_iff R.scoopTree 0).mp R.isVertex_zero_scoopTree
    cases hc : R.scoopTree.children with
    | nil => simp [rootDegree, hc] at hpos
    | cons t ts =>
      have ht : R.scoopTree = node (t :: ts) := by rw [← hc, node_children]
      rw [ht, vertexContour_node, List.mapIdx_cons, List.flatten_cons]
      have hhead := head?_vertexContour t
      cases hv : t.vertexContour with
      | nil => simp [hv] at hhead
      | cons a as =>
        simp only [hv, List.head?_cons, Option.some.injEq] at hhead
        subst a
        rw [List.map_cons, List.cons_append, List.cons_append,
          List.idxOf_cons_ne _ (by simp), List.idxOf_cons_self]
  rw [hidx]
  rfl

private theorem child_vertexContour_block (ts : List PlaneTree) (i : ℕ) {s : PlaneTree}
    (hi : ts[i]? = some s) :
    ∃ (pre post : List (List ℕ)),
      (node ts).vertexContour = pre ++ s.vertexContour.map (List.cons i) ++ post ∧
      pre.getLast? = some [] ∧ ∀ u ∈ pre, u.head? ≠ some i := by
  induction ts generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    rw [prependChild_contour]
    cases i with
    | zero =>
      have ht : t = s := by simpa using hi
      subst t
      exact ⟨[[]], (node ts).vertexContour.map shiftChild, rfl, rfl, by simp⟩
    | succ i =>
      obtain ⟨pre, post, h, hlast, hhead⟩ := ih i (by simpa using hi)
      refine ⟨[] :: (t.vertexContour.map (List.cons 0) ++ pre.map shiftChild),
        post.map shiftChild, ?_, ?_, ?_⟩
      · simp [h, List.map_map, Function.comp_def, shiftChild, List.append_assoc]
      · have hl : (pre.map shiftChild).getLast? = some [] := by
          rw [List.getLast?_map, hlast]
          rfl
        rw [← List.cons_append, List.getLast?_append, hl]
        rfl
      · intro u hu
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hu
        rcases hu with rfl | ⟨v, _, rfl⟩ | ⟨v, hv, rfl⟩
        · simp
        · simp
        · cases v with
          | nil => simp [shiftChild]
          | cons k v =>
            have hne : k ≠ i := by simpa using hhead (k :: v) hv
            simpa [shiftChild] using hne

private theorem fringe_vertexContour_block {t s : PlaneTree} (u : List ℕ)
    (hu : t.fringe? u = some s) :
    ∃ (pre post : List (List ℕ)),
      t.vertexContour = pre ++ s.vertexContour.map (u ++ ·) ++ post ∧
      u ∉ pre ∧ (u = [] → pre = []) ∧
      (u ≠ [] → pre.getLast? = some u.dropLast) := by
  induction u generalizing t with
  | nil =>
    have ht : t = s := by simpa using hu
    subst t
    exact ⟨[], [], by simp, by simp, fun _ => rfl, by simp⟩
  | cons i u ih =>
    cases t with
    | node ts =>
      rw [fringe?_node_cons, Option.bind_eq_some_iff] at hu
      obtain ⟨sub, hsub, hs⟩ := hu
      obtain ⟨pre, post, hc, hlast, hhead⟩ := child_vertexContour_block ts i hsub
      obtain ⟨pre', post', hc', hn, he, hl⟩ := ih hs
      refine ⟨pre ++ pre'.map (List.cons i), post'.map (List.cons i) ++ post, ?_, ?_,
        by simp, ?_⟩
      · simp [hc, hc', List.map_map, Function.comp_def, List.append_assoc]
      · rw [List.mem_append]
        intro hm
        rcases hm with hm | hm
        · exact hhead _ hm rfl
        · obtain ⟨v, hv, heq⟩ := List.mem_map.mp hm
          exact hn ((List.cons.inj heq).2 ▸ hv)
      · intro _
        by_cases hz : u = []
        · subst u
          simp [he rfl, hlast]
        · rw [List.getLast?_append, List.getLast?_map, hl hz]
          simp [List.dropLast_cons_of_ne_nil hz]

private theorem first_parent_corner {t s : PlaneTree} {u : List ℕ}
    (hu : t.fringe? u = some s) (hn : u ≠ []) :
    ∃ k, t.vertexContour.idxOf u = k + 1 ∧
      t.vertexContour[k]? = some u.dropLast ∧ t.vertexContour[k + 1]? = some u := by
  obtain ⟨pre, post, hc, hnot, _, hl⟩ := fringe_vertexContour_block u hu
  have hpre := hl hn
  obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.mp hpre
  have hs : ∃ tail, s.vertexContour = [] :: tail :=
    List.head?_eq_some_iff.mp (head?_vertexContour s)
  obtain ⟨tail, ht⟩ := hs
  have hco : t.vertexContour = a ++ u.dropLast :: u :: (tail.map (u ++ ·) ++ post) := by
    simp [hc, ha, ht, List.append_assoc]
  have hna : u ∉ a ++ [u.dropLast] := ha ▸ hnot
  refine ⟨a.length, ?_, ?_, ?_⟩
  · have hh : t.vertexContour = (a ++ [u.dropLast]) ++ u :: (tail.map (u ++ ·) ++ post) := by
      simp [hco]
    rw [hh, List.idxOf_append_of_notMem hna]
    simp
  · simp [hco]
  · rw [hco, List.getElem?_append_right (by omega)]
    simp

private theorem child_corner_infix {t s : PlaneTree} {u : List ℕ}
    (hu : t.fringe? u = some s) (hn : u ≠ []) (j : ℕ) (hj : j < s.children.length) :
    ∃ a z, t.vertexContour = a ++
      (if j = 0 then u.dropLast else u ++ [j - 1]) :: u :: (u ++ [j]) :: z := by
  obtain ⟨pre, post, htt, _, _, hp⟩ := fringe_vertexContour_block u hu
  let ts := s.children
  let blocks := ts.mapIdx fun i c => c.vertexContour.map (fun v => u ++ i :: v) ++ [u]
  have hlen : blocks.length = ts.length := by simp [blocks]
  have hc : s.vertexContour.map (u ++ ·) = u :: blocks.flatten := by
    conv_lhs => rw [← node_children s, vertexContour_node]
    simp only [List.map_cons, List.append_nil, List.map_flatten]
    congr 2
    apply List.ext_getElem (by simp [blocks, ts])
    intro i hi hi'
    simp [blocks, ts, List.map_map, Function.comp_def]
  have hblock (i : ℕ) (hi : i < blocks.length) :
      (∃ rest, blocks[i] = (u ++ [i]) :: rest) ∧
        (∃ before, blocks[i] = before ++ [u ++ [i], u]) := by
    have hi' : i < ts.length := by simpa [hlen] using hi
    obtain ⟨rest, hre⟩ := List.head?_eq_some_iff.mp (head?_vertexContour ts[i])
    have hl := getLast?_vertexContour ts[i]
    obtain ⟨before, hb⟩ := List.getLast?_eq_some_iff.mp hl
    constructor
    · exact ⟨rest.map (fun v => u ++ i :: v) ++ [u], by simp [blocks, hre]⟩
    · exact ⟨before.map (fun v => u ++ i :: v), by simp [blocks, hb, List.append_assoc]⟩
  have hj' : j < blocks.length := by simpa [hlen] using hj
  obtain ⟨tail, htail⟩ := (hblock j hj').1
  rw [hc] at htt
  cases j with
  | zero =>
    obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.mp (hp hn)
    have hall := List.drop_eq_getElem_cons hj'
    simp only [List.drop_zero] at hall
    refine ⟨a, tail ++ (blocks.drop 1).flatten ++ post, ?_⟩
    rw [htt, ha]
    conv_lhs => rw [hall]
    simp [htail, List.append_assoc]
  | succ j =>
    have hj₀ : j < blocks.length := by omega
    obtain ⟨before, hbefore⟩ := (hblock j hj₀).2
    have hsplit : blocks = blocks.take j ++ blocks[j] :: blocks[j+1] :: blocks.drop (j+2) := by
      conv_lhs => rw [← List.take_append_drop j blocks]
      rw [List.drop_eq_getElem_cons hj₀, List.drop_eq_getElem_cons hj']
    refine ⟨pre ++ u :: (blocks.take j).flatten ++ before,
      tail ++ (blocks.drop (j+2)).flatten ++ post, ?_⟩
    rw [htt]
    conv_lhs => rw [hsplit]
    simp [hbefore, htail, List.append_assoc]

private theorem scoopTreeContour_index_lt {n : ℕ} {u : List ℕ}
    (hu : R.scoopTree.vertexContour[n]? = some u) (hne : u ≠ []) :
    n < 2 * R.perimeter := by
  have h := (List.getElem?_eq_some_iff.mp hu).1
  rw [R.length_scoopTreeContour] at h
  by_contra! hge
  have he : n = 2 * R.perimeter := by omega
  have hl := getLast?_vertexContour R.scoopTree
  rw [List.getLast?_eq_getElem?, R.length_scoopTreeContour, Nat.add_sub_cancel] at hl
  rw [he, hl] at hu
  exact hne (Option.some.inj hu).symm

private theorem scoopTreeContour_incoming {k : ℕ}
    {w : WhiteVertex R.scoopTree} {b : BlackVertex R.scoopTree}
    (hw : R.scoopTree.vertexContour[k]? = some w.1.1)
    (hb : R.scoopTree.vertexContour[k + 1]? = some b.1.1) :
    ∃ i : Fin R.perimeter, k = 2 * (i : ℕ) ∧
      (R.exteriorEquiv w).1 = orbit R.rotation.vertex (R.externalWalk i).1 ∧
      R.componentEquiv b = R.walkComponent i := by
  have hne : b.1.1 ≠ [] := by
    intro h
    obtain ⟨n, hn⟩ := b.2
    simp [h] at hn
  have hk := R.scoopTreeContour_index_lt hb hne
  have hl := R.scoopTreeLabel_at ⟨k + 1, hk⟩ hb
  rw [R.contourDart_fst, R.scoopTreeLabel_black b] at hl
  have hpar : (k + 1) % 2 ≠ 0 := by
    intro he
    simp only [he, ite_true] at hl
    cases hl
  let i : Fin R.perimeter := ⟨k / 2, by omega⟩
  have he : k = 2 * (i : ℕ) := by change k = 2 * (k / 2); omega
  obtain ⟨w', hw', hwhite⟩ := R.scoopTree_contour_even i
  obtain ⟨b', hb', hblack⟩ := R.scoopTree_contour_odd i
  have hew : w = w' := by
    apply Subtype.ext
    apply Subtype.ext
    rw [he, hw'] at hw
    exact (Option.some.inj hw).symm
  have heb : b = b' := by
    apply Subtype.ext
    apply Subtype.ext
    rw [he, hb'] at hb
    exact (Option.some.inj hb).symm
  exact ⟨i, he, hew ▸ hwhite, heb ▸ hblack⟩

private theorem externalDart_eq_of_incidence (d e : R.ExternalDart)
    (hw : orbit R.rotation.vertex d.1 = orbit R.rotation.vertex e.1)
    (hb : orbit R.scoopPerm d = orbit R.scoopPerm e) : d = e := by
  obtain ⟨i, rfl⟩ := R.externalIndexEquiv.surjective d
  obtain ⟨j, rfl⟩ := R.externalIndexEquiv.surjective e
  apply congrArg R.externalIndexEquiv
  apply R.forwardDart_injective
  apply SimpleGraph.Dart.ext
  exact Prod.ext (congrArg Sum.inl (Subtype.ext hw)) (congrArg Sum.inr hb)

private theorem blackCycle_address (b : BlackVertex R.scoopTree) (j : ℕ)
    (hj : j < (blackCycle R.scoopTree b).length) :
    ((blackCycle R.scoopTree b)[j]'hj).1.1 =
      if j = 0 then b.1.1.dropLast else b.1.1 ++ [j - 1] := by
  cases j with
  | zero => rfl
  | succ j =>
    have hj' : j < childCount R.scoopTree b.1.1 := by rw [length_blackCycle] at hj; omega
    rw [blackCycle_get_succ R.scoopTree b ⟨j, hj'⟩]
    rfl

private theorem scoopTree_first_incoming (b : BlackVertex R.scoopTree) :
    (R.exteriorEquiv (blackParent R.scoopTree b)).1 =
      orbit R.rotation.vertex (R.firstDart (R.componentEquiv b)).1 := by
  obtain ⟨s, hs⟩ := b.1.2
  have hne : b.1.1 ≠ [] := by
    intro h
    obtain ⟨n, hn⟩ := b.2
    simp [h] at hn
  obtain ⟨k, hk, hw, hb⟩ := first_parent_corner hs hne
  obtain ⟨i, hi, he, hc⟩ := R.scoopTreeContour_incoming (w := blackParent _ b) hw hb
  obtain ⟨l, hl, hcomp, hfirst, hmin⟩ := R.firstDart_eq_externalWalk (R.componentEquiv b)
  obtain ⟨b', hget, hc'⟩ := R.scoopTree_contour_odd ⟨l, hl⟩
  have hbb : b' = b := R.componentEquiv.injective (hc'.trans hcomp)
  subst b'
  have hle : (i : ℕ) ≤ l := by
    by_contra! hlt
    have hidx : 2 * l + 1 < R.scoopTree.vertexContour.idxOf b.1.1 := by omega
    have hnot := List.not_of_lt_findIdx (p := fun u => u == b.1.1) hidx
    have hv := (List.getElem?_eq_some_iff.mp hget).2
    simp [hv] at hnot
  have hil : (i : ℕ) = l := by
    apply Nat.le_antisymm hle
    by_contra! hlt
    exact hmin i hlt hc.symm
  simpa [hfirst, hil] using he

/-- **Cycle compatibility.** Around a black vertex, the `j`th entry of its cycle (the parent
for `j = 0`, then the children in order) is the origin of the `j`th `scoopPerm` iterate of the
component's first dart. -/
theorem exteriorEquiv_blackCycle (b : BlackVertex R.scoopTree)
    (j : Fin (childCount R.scoopTree b.1.1 + 1)) :
    (R.exteriorEquiv ((blackCycle R.scoopTree b)[(j : ℕ)]'(by
        rw [length_blackCycle]; exact j.isLt))).1 =
      orbit R.rotation.vertex ((R.scoopPerm ^ (j : ℕ)) (R.firstDart (R.componentEquiv b))).1 := by
  obtain ⟨s, hs⟩ := b.1.2
  have hdeg : childCount R.scoopTree b.1.1 = s.children.length := by
    simp [childCount, hs, rootDegree]
  have hne : b.1.1 ≠ [] := by
    intro h
    obtain ⟨n, hn⟩ := b.2
    simp [h] at hn
  let d := R.firstDart (R.componentEquiv b)
  have hcomp (k : ℕ) : orbit R.scoopPerm ((R.scoopPerm ^ k) d) = R.componentEquiv b := by
    rw [← R.orbit_firstDart (R.componentEquiv b)]
    apply Quotient.sound (s := Equiv.Perm.SameCycle.setoid R.scoopPerm)
    exact ((Equiv.Perm.SameCycle.refl R.scoopPerm d).pow_right (n := k)).symm
  have hiter (k : ℕ) (hk : k < childCount R.scoopTree b.1.1 + 1) :
      (R.exteriorEquiv ((blackCycle R.scoopTree b)[k]'(by rw [length_blackCycle]; exact hk))).1 =
        orbit R.rotation.vertex ((R.scoopPerm ^ k) d).1 := by
    induction k with
    | zero =>
      simpa [d, blackCycle_get_zero] using R.scoopTree_first_incoming b
    | succ k ih =>
      have hlt : k < s.children.length := by omega
      let w := (blackCycle R.scoopTree b)[k]'(by rw [length_blackCycle]; omega)
      let w' := (blackCycle R.scoopTree b)[k+1]'(by rw [length_blackCycle]; exact hk)
      have hwaddr := blackCycle_address R b k (by rw [length_blackCycle]; omega)
      have hwaddr' := blackCycle_address R b (k+1) (by rw [length_blackCycle]; exact hk)
      obtain ⟨a, z, hz⟩ := child_corner_infix hs hne k hlt
      have hw : R.scoopTree.vertexContour[a.length]? = some w.1.1 := by
        simp [hz, w, hwaddr]
      have hb : R.scoopTree.vertexContour[a.length + 1]? = some b.1.1 := by
        rw [hz, List.getElem?_append_right (by omega)]
        simp
      have hw' : R.scoopTree.vertexContour[a.length + 2]? = some w'.1.1 := by
        rw [hz, List.getElem?_append_right (by omega)]
        simp [w', hwaddr']
      obtain ⟨i, hi, he, hc⟩ := R.scoopTreeContour_incoming hw hb
      have hnw : w'.1.1 ≠ [] := by simp [w', hwaddr']
      have hbound := R.scoopTreeContour_index_lt hw' hnw
      let i' : Fin R.perimeter := ⟨(i : ℕ) + 1, by omega⟩
      obtain ⟨x, hget, hnext⟩ := R.scoopTree_contour_even i'
      have hidx : a.length + 2 = 2 * (i' : ℕ) := by
        change a.length + 2 = 2 * ((i : ℕ) + 1)
        omega
      have hwx : w' = x := by
        apply Subtype.ext
        apply Subtype.ext
        rw [hidx, hget] at hw'
        exact (Option.some.inj hw').symm
      have hcur : R.externalWalk i = (R.scoopPerm ^ k) d :=
        R.externalDart_eq_of_incidence _ _
          (he.symm.trans (ih (by omega)))
          ((R.walkComponent_eq i).symm.trans (hc.symm.trans (hcomp k).symm))
      change (R.exteriorEquiv w').1 = _
      calc
        _ = orbit R.rotation.vertex (R.externalWalk i').1 := hwx ▸ hnext
        _ = orbit R.rotation.vertex (R.scoopPerm (R.externalWalk i)).1 :=
          R.orbit_vertex_externalWalk_succ i
        _ = _ := by rw [hcur, pow_succ', Equiv.Perm.mul_apply]
  exact hiter j j.isLt

/-- The tree of components is an isomorphism invariant. -/
theorem scoopTree_eq_of_iso {S : RawBoundaryMap m} (h : RawBoundaryMapIso R S) :
    R.scoopTree = S.scoopTree := by
  exact R.scoopTree_eq_of_iso_aux h

/-! ### Counts ([CurienKortchemski2015, §2.3], :341 and :356--361) -/

/-- `eq:bn`: `|t| = #∂T + 1`. -/
theorem size_scoopTree : R.scoopTree.size = R.perimeter + 1 := by
  let _ : Finite (WhiteVertex R.scoopTree) :=
    Finite.of_injective (fun w : WhiteVertex R.scoopTree => w.1) Subtype.val_injective
  let _ : Finite (BlackVertex R.scoopTree) :=
    Finite.of_injective (fun b : BlackVertex R.scoopTree => b.1) Subtype.val_injective
  have h := Nat.card_congr (BGW.RandomMaps.whiteBlackEquiv R.scoopTree)
  rw [Nat.card_sum, Nat.card_congr R.exteriorEquiv, Nat.card_congr R.componentEquiv] at h
  have hsize : Nat.card R.scoopTree.Vertex = R.scoopTree.size := by
    rw [Nat.card_eq_fintype_card, BGW.ContinuumTrees.FiniteTree.card_vertex]
  rw [hsize] at h
  have hle := R.natCard_component_add_exterior_le
  have hge := R.perimeter_add_one_le_natCard_component_add_exterior
  omega

/-- The tree of components has at least two vertices. -/
theorem two_le_size_scoopTree : 2 ≤ R.scoopTree.size := by
  rw [R.size_scoopTree]
  have := R.perimeter_pos
  omega

/-- `eq:nombreexpo`: `#∘(t) = #ℰ(T)`. -/
theorem natCard_whiteVertex_scoopTree :
    Nat.card (WhiteVertex R.scoopTree) = Nat.card R.ExteriorVertex := by
  exact Nat.card_congr R.exteriorEquiv

/-- Black vertices count the simple components. -/
theorem natCard_blackVertex_scoopTree :
    Nat.card (BlackVertex R.scoopTree) = Nat.card R.Component := by
  exact Nat.card_congr R.componentEquiv

/-- [CurienKortchemski2015, §2.3] :341: `#∂T - #ℰ(T) + 1` simple components, stated without
subtraction. -/
theorem natCard_component_add_natCard_exteriorVertex :
    Nat.card R.Component + Nat.card R.ExteriorVertex = R.perimeter + 1 := by
  exact le_antisymm R.natCard_component_add_exterior_le
    R.perimeter_add_one_le_natCard_component_add_exterior

/-- `eq:sumdegblack`: `Σ_• deg u = #∂T`, the degree of a black vertex being `k_u + 1`. -/
theorem finsum_childCount_add_one_blackVertex :
    ∑ᶠ b : BlackVertex R.scoopTree, (childCount R.scoopTree b.1.1 + 1) = R.perimeter := by
  calc
    _ = R.scoopTree.size - 1 := finsum_one_add_childCount_blackVertex_aux R.scoopTree
    _ = R.perimeter := by
      have hs := R.size_scoopTree
      omega

end RawBoundaryMap

/-! ### Tree-only facts -/

/-- `eq:sumwhite`, valid for every plane tree: `Σ_∘ (1 + k_u) = |t|`. -/
theorem finsum_one_add_childCount_whiteVertex (t : PlaneTree) :
    ∑ᶠ w : WhiteVertex t, (1 + childCount t w.1.1) = t.size := by
  exact finsum_one_add_childCount_whiteVertex_aux t

end BGW.RandomMaps

end
