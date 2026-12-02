/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.ExplorationCore
import all BGW.Spine.ExplorationCore
import all BGW.Spine.ExplorationFiniteCycleAux

/-!
# Finite-cycle and locality helpers for greedy exploration

Finite-tree cycle arguments, finite determination, and exclusive infinite labelling for the
raw Find/OFind interface. This module keeps the main exploration module below the line limit.
-/

@[expose] public section

noncomputable section

open Filter Set
open BGW BGW.LocallyFinite
open scoped Topology

namespace BGW.Spine

private abbrev PresentVertices (x : EdgeMarkedTree ℝ) := {u : Address // Present x.1 u}

private def findPresent (x : EdgeMarkedTree ℝ) : PresentVertices x → PresentVertices x :=
  fun u => ⟨findStep x u.1, findStep_present x u.2⟩

private def ofindPresent (x : EdgeMarkedTree ℝ) : PresentVertices x → PresentVertices x :=
  fun u => ⟨ofindStep x u.1, ofindStep_present x u.2⟩

private def findOfindEquiv (x : EdgeMarkedTree ℝ)
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) :
    Equiv.Perm (PresentVertices x) where
  toFun := findPresent x
  invFun := ofindPresent x
  left_inv u := Subtype.ext (ofindStep_findStep_of_finite x hfin hdistinct u.2)
  right_inv u := Subtype.ext (findStep_ofindStep_of_finite x hfin hdistinct u.2)

private theorem findPresent_injective (x : EdgeMarkedTree ℝ)
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) :
    Function.Injective (findPresent x) :=
  (findOfindEquiv x hfin hdistinct).injective

private theorem findStep_injective (x : EdgeMarkedTree ℝ)
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x)
    {u v : Address} (hu : Present x.1 u) (hv : Present x.1 v)
    (h : findStep x u = findStep x v) : u = v := by
  have heq : findPresent x ⟨u, hu⟩ = findPresent x ⟨v, hv⟩ := Subtype.ext h
  exact congrArg Subtype.val (findPresent_injective x hfin hdistinct heq)

private theorem ofindStep_injective (x : EdgeMarkedTree ℝ)
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x)
    {u v : Address} (hu : Present x.1 u) (hv : Present x.1 v)
    (h : ofindStep x u = ofindStep x v) : u = v := by
  rw [← findStep_ofindStep_of_finite x hfin hdistinct hu,
    ← findStep_ofindStep_of_finite x hfin hdistinct hv, h]

private theorem findStep_iterate_present (x : EdgeMarkedTree ℝ) (i : ℕ)
    {u : Address} (hu : Present x.1 u) : Present x.1 ((findStep x)^[i] u) := by
  induction i generalizing u with
  | zero => exact hu
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih (findStep_present x hu)

private theorem ofindStep_iterate_present (x : EdgeMarkedTree ℝ) (i : ℕ)
    {u : Address} (hu : Present x.1 u) : Present x.1 ((ofindStep x)^[i] u) := by
  induction i generalizing u with
  | zero => exact hu
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih (ofindStep_present x hu)

/-- On a finite, genuinely distinctly labelled tree, the forward root orbit meets every vertex
exactly once. This is the Dénes single-cycle theorem. -/
theorem findStep_iterate_unique_of_finite (x : EdgeMarkedTree ℝ)
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) {u : Address}
    (hu : Present x.1 u) : ∃! i : Fin (vertexCount x.1),
      (findStep x)^[i.1] [] = u := by
  exact finite_findStep_iterate_unique hfin hdistinct hu

/-- On a finite, genuinely distinctly labelled tree, the forward root orbit has period exactly
its number of vertices at the root. -/
theorem findStep_iterate_card_eq_root (x : EdgeMarkedTree ℝ)
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) :
    (findStep x)^[vertexCount x.1] [] = [] := by
  exact finite_findStep_card_eq_root hfin hdistinct

/-- Standalone `OFind_{N-1}` makes `N` reverse steps, returning to the root with label `1-N`.
This is the printed subtraction, not an `N-2` relabelling. -/
theorem ofindLabel_card_sub_one_root (x : EdgeMarkedTree ℝ)
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) :
    ofindLabel (vertexCount x.1 - 1) x [] = some (1 - (vertexCount x.1 : ℤ)) := by
  exact finite_ofindLabel_card_sub_one_root hfin hdistinct

private theorem present_truncate_of_present_of_length_le {T : Tree} {r : ℕ} {u : Address}
    (hu : Present T u) (hr : u.length ≤ r) :
    Present (truncate r T).toLocallyFinite u := by
  obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hu
  rw [PlaneTree.present_toLocallyFinite]
  exact (pointed_isVertex_truncate_iff T r v).mpr ⟨hu, by
    simpa [PlaneTree.positiveAddress] using hr⟩

private theorem present_of_present_truncate {T : Tree} {r : ℕ} {u : Address}
    (hu : Present (truncate r T).toLocallyFinite u) : Present T u := by
  obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hu
  exact ((pointed_isVertex_truncate_iff T r v).mp
    ((PlaneTree.present_toLocallyFinite (truncate r T) v).mp hu)).1

private theorem length_le_of_present_truncate {T : Tree} {r : ℕ} {u : Address}
    (hu : Present (truncate r T).toLocallyFinite u) : u.length ≤ r := by
  obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hu
  have hlen := ((pointed_isVertex_truncate_iff T r v).mp
    ((PlaneTree.present_toLocallyFinite (truncate r T) v).mp hu)).2
  simpa [PlaneTree.positiveAddress] using hlen

private theorem present_iff_of_truncate_eq {x y : Tree} {r : ℕ}
    (hxy : truncate r x = truncate r y) {u : Address} (hr : u.length ≤ r) :
    Present x u ↔ Present y u := by
  constructor <;> intro hu
  · apply present_of_present_truncate (r := r)
    rw [← hxy]
    exact present_truncate_of_present_of_length_le hu hr
  · apply present_of_present_truncate (r := r)
    rw [hxy]
    exact present_truncate_of_present_of_length_le hu hr

private def SamePresentWithin (r : ℕ) (x y : Tree) : Prop :=
  ∀ u, u.length ≤ r → (Present x u ↔ Present y u)

private theorem samePresentWithin_of_truncate_eq {x y : Tree} {r : ℕ}
    (h : truncate r y = truncate r x) : SamePresentWithin r x y :=
  fun u hu => (present_iff_of_truncate_eq h (u := u) hu).symm

private theorem samePresentWithin_mono {x y : Tree} {r R : ℕ}
    (h : SamePresentWithin R x y) (hr : r ≤ R) : SamePresentWithin r x y :=
  fun u hu => h u (hu.trans hr)

private noncomputable def truncAddresses (r : ℕ) (x : EdgeMarkedTree ℝ) : Finset Address :=
  (PlaneTree.finiteVertices_toLocallyFinite (truncate r x.1)).toFinset.filter (fun u => u ≠ [])

private theorem mem_truncAddresses {r : ℕ} {x : EdgeMarkedTree ℝ} {u : Address} :
    u ∈ truncAddresses r x ↔ u ≠ [] ∧ Present (truncate r x.1).toLocallyFinite u := by
  classical
  unfold truncAddresses
  rw [Finset.mem_filter]
  let hfin := PlaneTree.finiteVertices_toLocallyFinite (truncate r x.1)
  change (u ∈ hfin.toFinset ∧ u ≠ []) ↔ _
  rw [hfin.mem_toFinset]
  tauto

private theorem mem_truncAddresses_of_present {x : EdgeMarkedTree ℝ} {r : ℕ} {u : Address}
    (hne : u ≠ []) (hu : Present x.1 u) (hr : u.length ≤ r) : u ∈ truncAddresses r x :=
  mem_truncAddresses.mpr ⟨hne, present_truncate_of_present_of_length_le hu hr⟩

private theorem truncAddresses_mono {x : EdgeMarkedTree ℝ} {r R : ℕ} (hr : r ≤ R) :
    truncAddresses r x ⊆ truncAddresses R x := by
  intro u hu
  obtain ⟨hne, hp⟩ := mem_truncAddresses.mp hu
  have hraw := present_of_present_truncate hp
  have hlen := length_le_of_present_truncate hp
  exact mem_truncAddresses_of_present hne hraw (hlen.trans hr)

private theorem sameOrderOn_mono {x y : EdgeMarkedTree ℝ} {r s : Finset Address}
    (hsub : r ⊆ s) (h : SameOrderOn s x.2 y.2) : SameOrderOn r x.2 y.2 :=
  fun u hu v hv => h u (hsub hu) v (hsub hv)

private def edgeAddress (u v : Address) : Address :=
  if u ≠ [] ∧ v = u.dropLast then u else v

private theorem edgeAddress_ne_nil {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : edgeAddress u v ≠ [] := by
  unfold edgeAddress
  split_ifs with hh
  · exact hh.1
  · rcases h.2.2 with huv | hvu
    · exact (hh ⟨huv.1, huv.2.symm⟩).elim
    · exact hvu.1

private theorem edgeAddress_eq_left {u v : Address} (h : u ≠ [] ∧ v = u.dropLast) :
    edgeAddress u v = u := ite_eq_left h

private theorem edgeAddress_eq_right {u v : Address} (h : ¬(u ≠ [] ∧ v = u.dropLast)) :
    edgeAddress u v = v := ite_eq_right h

private theorem edgeLabel_eq_edgeAddress {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : edgeLabel x u v = x.2 (edgeAddress u v) := by
  by_cases huv : u ≠ [] ∧ v = u.dropLast
  · rw [edgeAddress_eq_left huv]
    exact edgeLabel_eq_mark_left h huv.1 huv.2
  · rw [edgeAddress_eq_right huv]
    rcases h.2.2 with huv' | hvu
    · exact (huv ⟨huv'.1, huv'.2.symm⟩).elim
    · exact edgeLabel_eq_mark_right h hvu.1 hvu.2.symm

private theorem length_edgeAddress_le {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : (edgeAddress u v).length ≤ u.length + 1 := by
  rcases h.2.2 with huv | hvu
  · rw [edgeAddress_eq_left ⟨huv.1, huv.2.symm⟩]
    omega
  · rw [edgeAddress_eq_right (by
      intro huv'
      have hl := congrArg List.length huv'.2
      have hp := congrArg List.length hvu.2
      simp only [List.length_dropLast] at hl hp
      have hu0 : 0 < u.length := List.length_pos_iff.mpr huv'.1
      have hv0 : 0 < v.length := List.length_pos_iff.mpr hvu.1
      omega)]
    have hl := congrArg List.length hvu.2
    simp only [List.length_dropLast] at hl
    have hv0 : 0 < v.length := List.length_pos_iff.mpr hvu.1
    omega

private def BoundMatch (s : Finset Address) (x y : EdgeMarkedTree ℝ) :
    Option ℝ → Option ℝ → Prop
  | none, none => True
  | some a, some b => ∃ u ∈ s, a = x.2 u ∧ b = y.2 u
  | _, _ => False

private theorem boundMatch_none {s : Finset Address} {x y : EdgeMarkedTree ℝ} :
    BoundMatch s x y none none := trivial

private theorem boundMatch_some {s : Finset Address} {x y : EdgeMarkedTree ℝ} {a b : ℝ}
    {u : Address} (hu : u ∈ s) (ha : a = x.2 u) (hb : b = y.2 u) :
    BoundMatch s x y (some a) (some b) := ⟨u, hu, ha, hb⟩

private theorem boundMatch_mono {s t : Finset Address} {x y : EdgeMarkedTree ℝ}
    (hst : s ⊆ t) {a b : Option ℝ} (h : BoundMatch s x y a b) : BoundMatch t x y a b := by
  cases a <;> cases b <;> simp_all [BoundMatch]
  obtain ⟨u, hu, ha, hb⟩ := h
  exact ⟨u, hst hu, ha, hb⟩

private theorem adjacent_iff_of_samePresentWithin {x y : EdgeMarkedTree ℝ} {r : ℕ}
    (hp : SamePresentWithin r x.1 y.1) {u v : Address}
    (hu : u.length + 1 ≤ r) (hv : v.length + 1 ≤ r) :
    TreeAdjacent x.1 u v ↔ TreeAdjacent y.1 u v := by
  have hu' : u.length ≤ r := by omega
  have hv' : v.length ≤ r := by omega
  unfold TreeAdjacent
  rw [hp u hu', hp v hv']

private theorem not_left_parent_of_right_parent {u v : Address}
    (h : v ≠ [] ∧ v.dropLast = u) : ¬(u ≠ [] ∧ v = u.dropLast) := by
  rintro ⟨hu, huv⟩
  have h1 := congrArg List.length huv
  have h2 := congrArg List.length h.2
  have hu0 : 0 < u.length := List.length_pos_iff.mpr hu
  have hv0 : 0 < v.length := List.length_pos_iff.mpr h.1
  simp only [List.length_dropLast] at h1 h2
  omega

private theorem edgeAddress_present {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : Present x.1 (edgeAddress u v) := by
  rcases h.2.2 with huv | hvu
  · rw [edgeAddress_eq_left ⟨huv.1, huv.2.symm⟩]
    exact h.1
  · rw [edgeAddress_eq_right (not_left_parent_of_right_parent hvu)]
    exact h.2.1

private theorem mem_edgeAddress {x : EdgeMarkedTree ℝ} {r : ℕ} {u v : Address}
    (h : TreeAdjacent x.1 u v) (hr : u.length + 2 ≤ r) :
    edgeAddress u v ∈ truncAddresses r x := by
  apply mem_truncAddresses_of_present (edgeAddress_ne_nil h) (edgeAddress_present h)
  have hl := length_edgeAddress_le h
  omega

private theorem mem_edgeAddress_left_of_right {x y : EdgeMarkedTree ℝ} {r : ℕ}
    (hp : SamePresentWithin r x.1 y.1) {u v : Address}
    (hy : TreeAdjacent y.1 u v) (hr : u.length + 2 ≤ r) :
    edgeAddress u v ∈ truncAddresses r x := by
  apply mem_truncAddresses_of_present (edgeAddress_ne_nil hy)
  · exact (hp _ (by have := length_edgeAddress_le hy; omega)).mpr (edgeAddress_present hy)
  · have := length_edgeAddress_le hy
    omega

private theorem length_right_le_of_adjacent {T : Tree} {u v : Address}
    (h : TreeAdjacent T u v) : v.length ≤ u.length + 1 := by
  rcases h.2.2 with huv | hvu
  · have hl := congrArg List.length huv.2
    simp only [List.length_dropLast] at hl
    have hu0 : 0 < u.length := List.length_pos_iff.mpr huv.1
    omega
  · have hl := congrArg List.length hvu.2
    simp only [List.length_dropLast] at hl
    have hv0 : 0 < v.length := List.length_pos_iff.mpr hvu.1
    omega

private theorem eligible_congr {inc : Bool} {x y : EdgeMarkedTree ℝ} {r : ℕ} {u : Address}
    (hr : u.length + 2 ≤ r) (hp : SamePresentWithin r x.1 y.1)
    (horder : SameOrderOn (truncAddresses r x) x.2 y.2)
    {a b : Option ℝ} (hb : BoundMatch (truncAddresses r x) x y a b) :
    ∀ z, explorationEligible inc x a u z ↔ explorationEligible inc y b u z := by
  intro z
  have hzlen (T : Tree) (hz : TreeAdjacent T u z) : z.length + 1 ≤ r := by
    have hl := length_right_le_of_adjacent hz
    omega
  constructor <;> intro hz
  · have hadj := (adjacent_iff_of_samePresentWithin hp (by omega) (hzlen x.1 hz.1)).mp hz.1
    refine ⟨hadj, ?_⟩
    have hxmem := mem_edgeAddress hz.1 hr
    intro c hc
    cases a with
    | none =>
      cases b with
      | none => cases hc
      | some b => exact (show False from hb).elim
    | some a =>
      cases b with
      | none => exact (show False from hb).elim
      | some b =>
        obtain ⟨w, hw, rfl, rfl⟩ := hb
        injection hc with hc
        subst c
        have hlt := hz.2 (x.2 w) rfl
        rw [edgeLabel_eq_edgeAddress hz.1] at hlt
        have hxy' := horder w hw (edgeAddress u z) hxmem
        rw [edgeLabel_eq_edgeAddress hadj]
        cases inc with
        | false => exact (horder (edgeAddress u z) hxmem w hw).mp hlt
        | true => exact hxy'.mp hlt
  · have hadj := (adjacent_iff_of_samePresentWithin hp (by omega) (hzlen y.1 hz.1)).mpr hz.1
    refine ⟨hadj, ?_⟩
    have hxmem := mem_edgeAddress_left_of_right hp hz.1 hr
    intro c hc
    cases a with
    | none =>
      cases b with
      | none => cases hc
      | some b => exact (show False from hb).elim
    | some a =>
      cases b with
      | none => exact (show False from hb).elim
      | some b =>
        obtain ⟨w, hw, rfl, rfl⟩ := hb
        injection hc with hc
        subst c
        have hlt := hz.2 (y.2 w) rfl
        rw [edgeLabel_eq_edgeAddress hz.1] at hlt
        have hxy' := horder w hw (edgeAddress u z) hxmem
        rw [edgeLabel_eq_edgeAddress hadj]
        cases inc with
        | false => exact (horder (edgeAddress u z) hxmem w hw).mpr hlt
        | true => exact hxy'.mpr hlt

private theorem le_congr_of_sameOrderOn {x y : EdgeMarkedTree ℝ} {s : Finset Address}
    (horder : SameOrderOn s x.2 y.2) {u v : Address} (hu : u ∈ s) (hv : v ∈ s) :
    x.2 u ≤ x.2 v ↔ y.2 u ≤ y.2 v := by
  simpa only [not_lt] using not_congr (horder v hv u hu)

private theorem candidate_congr {inc : Bool} {x y : EdgeMarkedTree ℝ} {r : ℕ}
    {u : Address} (hr : u.length + 2 ≤ r) (hp : SamePresentWithin r x.1 y.1)
    (horder : SameOrderOn (truncAddresses r x) x.2 y.2)
    {a b : Option ℝ} (hb : BoundMatch (truncAddresses r x) x y a b) :
    ∀ z, explorationCandidate inc x a u z ↔ explorationCandidate inc y b u z := by
  intro z
  have he := eligible_congr (inc := inc) hr hp horder hb
  constructor <;> intro hz
  · refine ⟨(he z).mp hz.1, fun w hw => ?_⟩
    have hxw := (he w).mpr hw
    have hle := hz.2 w hxw
    have hez := mem_edgeAddress hz.1.1 hr
    have hew := mem_edgeAddress hxw.1 hr
    rw [edgeLabel_eq_edgeAddress hz.1.1, edgeLabel_eq_edgeAddress hxw.1] at hle
    rw [edgeLabel_eq_edgeAddress ((adjacent_iff_of_samePresentWithin hp (by omega)
      (by have := length_right_le_of_adjacent hz.1.1; omega)).mp hz.1.1),
      edgeLabel_eq_edgeAddress ((adjacent_iff_of_samePresentWithin hp (by omega)
      (by have := length_right_le_of_adjacent hxw.1; omega)).mp hxw.1)]
    have hle' := (le_congr_of_sameOrderOn horder hez hew)
    cases inc with
    | false => exact (le_congr_of_sameOrderOn horder hew hez).mp hle
    | true => exact hle'.mp hle
  · refine ⟨(he z).mpr hz.1, fun w hw => ?_⟩
    have hyw := (he w).mp hw
    have hle := hz.2 w hyw
    have hez := mem_edgeAddress_left_of_right hp hz.1.1 hr
    have hew := mem_edgeAddress_left_of_right hp hyw.1 hr
    have hzz : TreeAdjacent x.1 u z :=
      (adjacent_iff_of_samePresentWithin hp (by omega)
        (by have := length_right_le_of_adjacent hz.1.1; omega)).mpr hz.1.1
    have hww : TreeAdjacent x.1 u w :=
      (adjacent_iff_of_samePresentWithin hp (by omega)
        (by have := length_right_le_of_adjacent hyw.1; omega)).mpr hyw.1
    rw [edgeLabel_eq_edgeAddress hz.1.1, edgeLabel_eq_edgeAddress hyw.1] at hle
    rw [edgeLabel_eq_edgeAddress hzz, edgeLabel_eq_edgeAddress hww]
    have hle' := (le_congr_of_sameOrderOn horder hez hew)
    cases inc with
    | false => exact (le_congr_of_sameOrderOn horder hew hez).mpr hle
    | true => exact hle'.mpr hle

private theorem transition_congr {inc : Bool} {x y : EdgeMarkedTree ℝ} {r : ℕ}
    {a b : Option ℝ} {u w : Address} {c : Option ℝ}
    (hr : u.length + 2 ≤ r) (hp : SamePresentWithin r x.1 y.1)
    (horder : SameOrderOn (truncAddresses r x) x.2 y.2)
    (hb : BoundMatch (truncAddresses r x) x y a b)
    (h : explorationTransition inc x (a, u) (c, w)) :
    ∃ d : Option ℝ, explorationTransition inc y (b, u) (d, w) ∧
      BoundMatch (truncAddresses r x) x y c d := by
  have hc := candidate_congr (inc := inc) hr hp horder hb
  change (∃! z, explorationCandidate inc x a u z) ∧ explorationCandidate inc x a u w ∧
    c = some (edgeLabel x u w) at h
  have hyunique : ∃! z, explorationCandidate inc y b u z := by
    refine ⟨w, (hc w).mp h.2.1, fun z hz => h.1.unique ((hc z).mpr hz) h.2.1⟩
  cases c with
  | none => cases h.2.2
  | some l =>
    have hl : l = edgeLabel x u w := Option.some.inj h.2.2
    subst l
    refine ⟨some (edgeLabel y u w), ⟨hyunique, (hc w).mp h.2.1, rfl⟩, ?_⟩
    apply boundMatch_some (mem_edgeAddress h.2.1.1.1 hr)
    · exact edgeLabel_eq_edgeAddress h.2.1.1.1
    · have hyadj := (adjacent_iff_of_samePresentWithin hp (by omega)
        (by have := length_right_le_of_adjacent h.2.1.1.1; omega)).mp h.2.1.1.1
      exact edgeLabel_eq_edgeAddress hyadj

private theorem noTransition_congr {inc : Bool} {x y : EdgeMarkedTree ℝ} {r : ℕ}
    {a b : Option ℝ} {u : Address}
    (hr : u.length + 2 ≤ r) (hp : SamePresentWithin r x.1 y.1)
    (horder : SameOrderOn (truncAddresses r x) x.2 y.2)
    (hb : BoundMatch (truncAddresses r x) x y a b)
    (hstop : ∀ t, ¬explorationTransition inc x (a, u) t) :
    ∀ t, ¬explorationTransition inc y (b, u) t := by
  rintro ⟨d, w⟩ hy
  have hc := candidate_congr (inc := inc) hr hp horder hb
  apply hstop (some (edgeLabel x u w), w)
  have hxunique : ∃! z, explorationCandidate inc x a u z := by
    refine ⟨w, (hc w).mpr hy.2.1, fun z hz => hy.1.unique ((hc z).mp hz) hy.2.1⟩
  exact ⟨hxunique, (hc w).mpr hy.2.1, rfl⟩

private theorem explorationChain_determined {inc : Bool} {x : EdgeMarkedTree ℝ}
    {v : Address} {s : Option ℝ × Address}
    (hchain : Relation.ReflTransGen (explorationTransition inc x) (none, v) s) :
    ∃ r : ℕ, s.2.length + 2 ≤ r ∧
      ∀ (y : EdgeMarkedTree ℝ), SamePresentWithin r x.1 y.1 →
        SameOrderOn (truncAddresses r x) x.2 y.2 →
        ∃ d : Option ℝ, BoundMatch (truncAddresses r x) x y s.1 d ∧
          Relation.ReflTransGen (explorationTransition inc y) (none, v) (d, s.2) := by
  induction hchain with
  | refl =>
    refine ⟨v.length + 2, le_rfl, fun y hp horder => ⟨none, boundMatch_none,
      Relation.ReflTransGen.refl⟩⟩
  | @tail a t hchain hstep ih =>
    obtain ⟨r, hr, ih⟩ := ih
    let R := max r (t.2.length + 2)
    refine ⟨R, le_max_right _ _, fun y hp horder => ?_⟩
    have hp' := samePresentWithin_mono hp (le_max_left _ _)
    have horder' := sameOrderOn_mono (truncAddresses_mono (le_max_left _ _)) horder
    obtain ⟨d, hm, hc⟩ := ih y hp' horder'
    obtain ⟨e, he, hme⟩ := transition_congr (le_trans hr (le_max_left _ _)) hp horder
      (boundMatch_mono (truncAddresses_mono (le_max_left _ _)) hm) hstep
    exact ⟨e, hme, hc.tail he⟩

private theorem exists_maximal_explorationChain {inc : Bool} {x : EdgeMarkedTree ℝ}
    {v : Address}
    (hno : ¬∃ q : ℕ → Option ℝ × Address,
      ∀ n, explorationTransition inc x (q n) (q (n + 1))) :
    ∃ s, Relation.ReflTransGen (explorationTransition inc x) (none, v) s ∧
      ∀ t, ¬explorationTransition inc x s t := by
  classical
  by_contra! hnone
  have hstep : ∀ s, Relation.ReflTransGen (explorationTransition inc x) (none, v) s →
      ∃ t, explorationTransition inc x s t := by
    intro s hs
    exact hnone s hs
  let R := {s : Option ℝ × Address //
    Relation.ReflTransGen (explorationTransition inc x) (none, v) s}
  let root : R := ⟨(none, v), Relation.ReflTransGen.refl⟩
  let next : R → R := fun s => ⟨(hstep s.1 s.2).choose,
    Relation.ReflTransGen.tail s.2 (hstep s.1 s.2).choose_spec⟩
  let q : ℕ → R := fun n => Nat.rec root (fun _ s => next s) n
  apply hno
  refine ⟨fun n => (q n).1, fun n => ?_⟩
  change explorationTransition inc x (q n).1 (next (q n)).1
  exact (hstep (q n).1 (q n).2).choose_spec

private theorem no_infinite_findChain (x : EdgeMarkedTree ℝ)
    (hI : NoInfiniteIncreasingPath x) :
    ¬∃ q : ℕ → Option ℝ × Address,
      ∀ n, explorationTransition true x (q n) (q (n + 1)) := by
  rintro ⟨q, hq⟩
  let p : ℕ → Address := fun n => (q n).2
  have hadj (n : ℕ) : TreeAdjacent x.1 (p n) (p (n + 1)) := (hq n).2.1.1.1
  have hlabel (n : ℕ) : edgeLabel x (p n) (p (n + 1)) <
      edgeLabel x (p (n + 1)) (p (n + 2)) := by
    exact (hq (n + 1)).2.1.1.2 (edgeLabel x (p n) (p (n + 1))) (hq n).2.2
  have hp : Function.Injective p := injective_of_treeAdjacent_of_injective_edgeLabel hadj
    (strictMono_nat_of_lt_succ hlabel).injective
  exact hI ⟨p, hp, fun n => ⟨hadj n, hlabel n⟩⟩

private theorem no_infinite_ofindChain (x : EdgeMarkedTree ℝ)
    (hD : NoInfiniteDecreasingPath x) :
    ¬∃ q : ℕ → Option ℝ × Address,
      ∀ n, explorationTransition false x (q n) (q (n + 1)) := by
  rintro ⟨q, hq⟩
  let p : ℕ → Address := fun n => (q n).2
  have hadj (n : ℕ) : TreeAdjacent x.1 (p n) (p (n + 1)) := (hq n).2.1.1.1
  have hlabel (n : ℕ) : edgeLabel x (p (n + 1)) (p (n + 2)) <
      edgeLabel x (p n) (p (n + 1)) := by
    exact (hq (n + 1)).2.1.1.2 (edgeLabel x (p n) (p (n + 1))) (hq n).2.2
  have hp : Function.Injective p := injective_of_treeAdjacent_of_injective_edgeLabel hadj
    (strictAnti_nat_of_succ_lt hlabel).injective
  exact hD ⟨p, hp, fun n => ⟨hadj n, hlabel n⟩⟩

private def explorationStep (inc : Bool) (x : EdgeMarkedTree ℝ) (v : Address) : Address :=
  open scoped Classical in
  if h : ∃! w, explorationReaches inc x v w then Classical.choose h else v

private def LocallyDetermined {β : Type*} (obs : EdgeMarkedTree ℝ → β)
    (x : EdgeMarkedTree ℝ) (r : ℕ) : Prop :=
  ∀ y, SamePresentWithin r x.1 y.1 → SameOrderOn (truncAddresses r x) x.2 y.2 →
    obs y = obs x

private theorem locallyDetermined_mono {β : Type*} {obs : EdgeMarkedTree ℝ → β}
    {x : EdgeMarkedTree ℝ} {r R : ℕ} (hr : r ≤ R)
    (h : LocallyDetermined obs x r) : LocallyDetermined obs x R := by
  intro y hp horder
  exact h y (samePresentWithin_mono hp hr)
    (sameOrderOn_mono (truncAddresses_mono hr) horder)

private theorem determinedWithin_of_locallyDetermined {β : Type*}
    {obs : EdgeMarkedTree ℝ → β} {x : EdgeMarkedTree ℝ} {r : ℕ}
    (h : LocallyDetermined obs x r) : DeterminedWithin obs x r (truncAddresses r x) := by
  refine ⟨fun u hu => mem_truncAddresses.mp hu, fun y hy horder => ?_⟩
  exact h y (samePresentWithin_of_truncate_eq hy) horder

private theorem explorationTransition_rightUnique {inc : Bool} {x : EdgeMarkedTree ℝ}
    {s t u : Option ℝ × Address} (hst : explorationTransition inc x s t)
    (hsu : explorationTransition inc x s u) : t = u := by
  have haddr : t.2 = u.2 := hst.1.unique hst.2.1 hsu.2.1
  cases t with
  | mk tb tv =>
    cases u with
    | mk ub uv =>
      dsimp only at haddr
      subst uv
      have hb : tb = ub := hst.2.2.trans hsu.2.2.symm
      subst ub
      rfl

private theorem explorationChain_terminal_eq {inc : Bool} {x : EdgeMarkedTree ℝ}
    {v : Address} {s t : Option ℝ × Address}
    (hs : Relation.ReflTransGen (explorationTransition inc x) (none, v) s)
    (ht : Relation.ReflTransGen (explorationTransition inc x) (none, v) t)
    (hss : ∀ u, ¬explorationTransition inc x s u)
    (htt : ∀ u, ¬explorationTransition inc x t u) : s = t := by
  exact terminal_eq_of_reflTransGen (r := explorationTransition inc x)
    (fun hst hsu => explorationTransition_rightUnique (inc := inc) (x := x) hst hsu)
    hs ht hss htt

private theorem reach_present_of_chain {inc : Bool} {x : EdgeMarkedTree ℝ}
    {v : Address} {s : Option ℝ × Address}
    (hchain : Relation.ReflTransGen (explorationTransition inc x) (none, v) s)
    (hv : Present x.1 v) : Present x.1 s.2 := by
  rcases hchain.cases_tail with heq | ⟨a, hchain, hlast⟩
  · cases heq
    exact hv
  · exact hlast.2.1.1.1.2.1


private theorem reach_present_of_chain_of_zero {inc : Bool} {x : EdgeMarkedTree ℝ}
    {v : Address} {s : Option ℝ × Address}
    (hchain : Relation.ReflTransGen (explorationTransition inc x) (none, v) s)
    (hp : Present x.1 s.2) : Present x.1 v := by
  rcases hchain.cases_head with heq | ⟨a, hfirst, hrest⟩
  · cases heq
    exact hp
  · exact hfirst.2.1.1.1.1

private theorem noTransition_of_noEligible {inc : Bool} {x : EdgeMarkedTree ℝ}
    {s : Option ℝ × Address} (h : ∀ z, ¬explorationEligible inc x s.1 s.2 z) :
    ∀ t, ¬explorationTransition inc x s t := by
  intro t ht
  exact h t.2 ht.2.1.1

private theorem existsUnique_reaches_of_maximal {inc : Bool} {x : EdgeMarkedTree ℝ}
    {v : Address} {s : Option ℝ × Address}
    (hchain : Relation.ReflTransGen (explorationTransition inc x) (none, v) s)
    (hstop : ∀ t, ¬explorationTransition inc x s t)
    (hp : Present x.1 s.2) (hterm : ∀ z, ¬explorationEligible inc x s.1 s.2 z) :
    ∃! w, explorationReaches inc x v w := by
  refine ⟨s.2, ⟨s.1, hchain, hp, hterm⟩, fun w hw => ?_⟩
  obtain ⟨b, hc, hpw, htw⟩ := hw
  have heq := explorationChain_terminal_eq hchain hc hstop
    (noTransition_of_noEligible htw)
  cases heq
  rfl

private theorem no_unique_reaches_of_maximal_of_eligible {inc : Bool}
    {x : EdgeMarkedTree ℝ} {v : Address} {s : Option ℝ × Address}
    (hchain : Relation.ReflTransGen (explorationTransition inc x) (none, v) s)
    (hstop : ∀ t, ¬explorationTransition inc x s t)
    (helig : ∃ z, explorationEligible inc x s.1 s.2 z) :
    ¬∃! w, explorationReaches inc x v w := by
  rintro ⟨w, hw, huniq⟩
  obtain ⟨b, hc, hp, ht⟩ := hw
  have heq := explorationChain_terminal_eq hchain hc hstop
    (noTransition_of_noEligible ht)
  cases heq
  obtain ⟨z, hz⟩ := helig
  exact ht z hz

private theorem locallyDetermined_explorationStep {inc : Bool} {x : EdgeMarkedTree ℝ}
    {v : Address}
    (hno : ¬∃ q : ℕ → Option ℝ × Address,
      ∀ n, explorationTransition inc x (q n) (q (n + 1))) :
    ∃ r, LocallyDetermined (fun y => explorationStep inc y v) x r := by
  classical
  obtain ⟨s, hchain, hstop⟩ := exists_maximal_explorationChain (inc := inc) (v := v) hno
  obtain ⟨r, hr, hc⟩ := explorationChain_determined hchain
  refine ⟨r, fun y hp horder => ?_⟩
  obtain ⟨d, hm, hcy⟩ := hc y hp horder
  have he := eligible_congr (inc := inc) hr hp horder hm
  have hstopy := noTransition_congr hr hp horder hm hstop
  by_cases helig : ∃ z, explorationEligible inc x s.1 s.2 z
  · have hx := no_unique_reaches_of_maximal_of_eligible hchain hstop helig
    have heligy : ∃ z, explorationEligible inc y d s.2 z := by
      obtain ⟨z, hz⟩ := helig
      exact ⟨z, (he z).mp hz⟩
    have hy := no_unique_reaches_of_maximal_of_eligible hcy hstopy heligy
    simp only [explorationStep, dite_eq_right hx, dite_eq_right hy]
  · have hterm : ∀ z, ¬explorationEligible inc x s.1 s.2 z := by
      intro z hz
      exact helig ⟨z, hz⟩
    have htermy : ∀ z, ¬explorationEligible inc y d s.2 z := by
      intro z hz
      exact hterm z ((he z).mpr hz)
    by_cases hpresent : Present x.1 s.2
    · have hpresenty : Present y.1 s.2 := (hp s.2 (by omega)).mp hpresent
      have hx := existsUnique_reaches_of_maximal hchain hstop hpresent hterm
      have hy := existsUnique_reaches_of_maximal hcy hstopy hpresenty htermy
      simp only [explorationStep, dite_eq_left hx, dite_eq_left hy]
      have hrx : explorationReaches inc x v s.2 := ⟨s.1, hchain, hpresent, hterm⟩
      have hry : explorationReaches inc y v s.2 := ⟨d, hcy, hpresenty, htermy⟩
      exact ((Classical.choose_spec hy).2 s.2 hry).symm.trans
        ((Classical.choose_spec hx).2 s.2 hrx)
    · have hpresenty : ¬Present y.1 s.2 := by
        intro hy
        exact hpresent ((hp s.2 (by omega)).mpr hy)
      have hx : ¬∃! w, explorationReaches inc x v w := by
        rintro ⟨w, hw, huniq⟩
        obtain ⟨b, hc, hpw, ht⟩ := hw
        have heq := explorationChain_terminal_eq hchain hc hstop
          (noTransition_of_noEligible ht)
        cases heq
        exact hpresent hpw
      have hy : ¬∃! w, explorationReaches inc y v w := by
        rintro ⟨w, hw, huniq⟩
        obtain ⟨b, hc, hpw, ht⟩ := hw
        have heq := explorationChain_terminal_eq hcy hc hstopy
          (noTransition_of_noEligible ht)
        cases heq
        exact hpresenty hpw
      simp only [explorationStep, dite_eq_right hx, dite_eq_right hy]

private theorem explorationStep_true (x : EdgeMarkedTree ℝ) (v : Address) :
    explorationStep true x v = findStep x v := rfl

private theorem explorationStep_false (x : EdgeMarkedTree ℝ) (v : Address) :
    explorationStep false x v = ofindStep x v := rfl

/-- A terminating Find observation is determined by a finite truncation and finite observed
label set, through the existing `DeterminedWithin` interface. -/
theorem exists_determinedWithin_findStep (x : EdgeMarkedTree ℝ)
    (hI : NoInfiniteIncreasingPath x) (v : Address) :
    ∃ r s, DeterminedWithin (fun y => findStep y v) x r s := by
  obtain ⟨r, hr⟩ := locallyDetermined_explorationStep (inc := true) (v := v)
    (no_infinite_findChain x hI)
  refine ⟨r, truncAddresses r x, ?_⟩
  change DeterminedWithin (fun y => explorationStep true y v) x r (truncAddresses r x)
  exact determinedWithin_of_locallyDetermined hr

/-- The corresponding finite determination of an OFind observation. -/
private theorem exists_determinedWithin_ofindStep (x : EdgeMarkedTree ℝ)
    (hD : NoInfiniteDecreasingPath x) (v : Address) :
    ∃ r s, DeterminedWithin (fun y => ofindStep y v) x r s := by
  obtain ⟨r, hr⟩ := locallyDetermined_explorationStep (inc := false) (v := v)
    (no_infinite_ofindChain x hD)
  refine ⟨r, truncAddresses r x, ?_⟩
  change DeterminedWithin (fun y => explorationStep false y v) x r (truncAddresses r x)
  exact determinedWithin_of_locallyDetermined hr

private theorem locallyDetermined_iterated {inc : Bool} {x : EdgeMarkedTree ℝ}
    (hno : ¬∃ q : ℕ → Option ℝ × Address,
      ∀ n, explorationTransition inc x (q n) (q (n + 1))) (i : ℕ) (v : Address) :
    ∃ r, LocallyDetermined (fun y => (explorationStep inc y)^[i] v) x r := by
  induction i generalizing v with
  | zero => exact ⟨0, fun y hp horder => rfl⟩
  | succ i ih =>
    obtain ⟨r₀, h₀⟩ := locallyDetermined_explorationStep (inc := inc) (v := v) hno
    obtain ⟨r₁, h₁⟩ := ih (explorationStep inc x v)
    refine ⟨max r₀ r₁, fun y hp horder => ?_⟩
    have h₀' := locallyDetermined_mono (le_max_left _ _) h₀ y hp horder
    have h₁' := locallyDetermined_mono (le_max_right _ _) h₁ y hp horder
    change (explorationStep inc y)^[i + 1] v = (explorationStep inc x)^[i + 1] v
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h₀']
    exact h₁'

private theorem locallyDetermined_iterates {inc : Bool} {x : EdgeMarkedTree ℝ}
    (hno : ¬∃ q : ℕ → Option ℝ × Address,
      ∀ n, explorationTransition inc x (q n) (q (n + 1))) (k : ℕ) :
    ∃ r, ∀ y, SamePresentWithin r x.1 y.1 →
      SameOrderOn (truncAddresses r x) x.2 y.2 → ∀ i, i < k →
        (explorationStep inc y)^[i] [] = (explorationStep inc x)^[i] [] := by
  induction k with
  | zero => exact ⟨0, fun y hp horder i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨r₀, h₀⟩ := ih
    obtain ⟨r₁, h₁⟩ := locallyDetermined_iterated (inc := inc) hno k []
    refine ⟨max r₀ r₁, fun y hp horder i hi => ?_⟩
    by_cases hik : i < k
    · exact h₀ y (samePresentWithin_mono hp (le_max_left _ _))
        (sameOrderOn_mono (truncAddresses_mono (le_max_left _ _)) horder) i hik
    · have heq : i = k := by omega
      subst i
      exact locallyDetermined_mono (le_max_right _ _) h₁ y hp horder

/-- Every finite composite label observation is determined by a finite truncation and finite
observed label set. -/
theorem exists_determinedWithin_findOFindLabel (x : EdgeMarkedTree ℝ)
    (hI : NoInfiniteIncreasingPath x) (hD : NoInfiniteDecreasingPath x) (k k' : ℕ)
    (u : Address) : ∃ r s, DeterminedWithin (fun y => findOFindLabel k k' y u) x r s := by
  obtain ⟨r₀, h₀⟩ := locallyDetermined_iterates (inc := true)
    (no_infinite_findChain x hI) k
  obtain ⟨r₁, h₁⟩ := locallyDetermined_iterates (inc := false)
    (no_infinite_ofindChain x hD) (k' + 2)
  let R := max r₀ r₁
  refine ⟨R, truncAddresses R x, determinedWithin_of_locallyDetermined (fun y hp horder => ?_)⟩
  have hf := h₀ y (samePresentWithin_mono hp (le_max_left _ _))
    (sameOrderOn_mono (truncAddresses_mono (le_max_left _ _)) horder)
  have ho := h₁ y (samePresentWithin_mono hp (le_max_right _ _))
    (sameOrderOn_mono (truncAddresses_mono (le_max_right _ _)) horder)
  unfold findOFindLabel
  apply congrArg₂ (· <|> ·)
  · change ((List.range k).find? (fun i => (explorationStep true y)^[i] [] = u)).map
      (fun i => (i : ℤ) + 1) = ((List.range k).find?
        (fun i => (explorationStep true x)^[i] [] = u)).map (fun i => (i : ℤ) + 1)
    apply congrArg (fun o : Option ℕ => o.map (fun i => (i : ℤ) + 1))
    apply List.find?_congr
    intro i hi
    rw [hf i (List.mem_range.mp hi)]
  · change ((List.range (k' + 1)).find?
      (fun i => (explorationStep false y)^[i + 1] [] = u)).map (fun i => -(i : ℤ)) =
      ((List.range (k' + 1)).find? (fun i => (explorationStep false x)^[i + 1] [] = u)).map
        (fun i => -(i : ℤ))
    apply congrArg (fun o : Option ℕ => o.map (fun i => -(i : ℤ)))
    apply List.find?_congr
    intro i hi
    have hi' : i + 1 < k' + 2 := by
      have hik := List.mem_range.mp hi
      omega
    rw [ho (i + 1) hi']

end BGW.Spine

end
