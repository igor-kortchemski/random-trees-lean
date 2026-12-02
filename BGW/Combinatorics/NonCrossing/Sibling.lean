/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Basic
public import BGW.Tree.Vertices
public import BGW.Tree.DFS
import BGW.Tree.Height
import BGW.Tree.Fringe

/-!
# Sibling partitions of plane trees

The labels are the nonroot vertices in DFS order. Blocks collect vertices with the same
parent. Fringe intervals establish that these blocks do not cross.
-/

@[expose] public section

namespace BGW.Combinatorics

open PlaneTree

/-- The sibling partition of a plane tree `t` on the labels `Fin n`. When `t.size = n + 1`, with
`u(0), u(1), …, u(n)` the vertices of `t` in depth-first order, labels `a` and `b` are in the same
block exactly when `u(a + 1)` and `u(b + 1)` have the same parent: this is the paper's `P∘(t)`
([KortchemskiMarzouk2015NonCrossing] l. 796). For other sizes the value is a junk partition (labels
    without a vertex form one
block); it is only used at size `n + 1`. -/
noncomputable def siblingPartition (t : PlaneTree) (n : ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  @Finpartition.ofSetoid (Fin n) _ _
    (Setoid.ker fun a : Fin n => (t.vertices[a.1 + 1]?).map List.dropLast)
    (fun _ _ => inferInstanceAs (Decidable (_ = _)))

private theorem mem_sibling_part {n : ℕ} (t : PlaneTree) (a b : Fin n) :
    b ∈ (siblingPartition t n).part a ↔
      (t.vertices[a.1 + 1]?).map List.dropLast =
        (t.vertices[b.1 + 1]?).map List.dropLast := by
  let : DecidableRel (Setoid.ker fun a : Fin n =>
      (t.vertices[a.1 + 1]?).map List.dropLast).r := fun _ _ =>
    inferInstanceAs (Decidable (_ = _))
  exact Finpartition.mem_part_ofSetoid_iff_rel

private theorem lookup_vertex {t : PlaneTree} {i : ℕ} {u : List ℕ}
    (hi : t.vertices[i]? = some u) : t.IsVertex u :=
  (mem_vertices_iff t u).mp (List.mem_of_getElem? hi)

private theorem prefix_index_le {t : PlaneTree} {i j : ℕ} {u v : List ℕ}
    (hi : t.vertices[i]? = some u) (hj : t.vertices[j]? = some v)
    (huv : u <+: v) : i ≤ j := by
  obtain ⟨s, hs⟩ := lookup_vertex hi
  exact ((isPrefix_iff_dfs_in_fringe hi hj hs).mp huv).1

private theorem prefix_between {t : PlaneTree} {i j k : ℕ} {u v w p : List ℕ}
    (hi : t.vertices[i]? = some u) (hj : t.vertices[j]? = some v)
    (hk : t.vertices[k]? = some w) (hij : i ≤ j) (hjk : j ≤ k)
    (hpu : p <+: u) (hpw : p <+: w) : p <+: v := by
  obtain ⟨rest, hrest⟩ := hpu
  have hp : t.IsVertex p := IsVertex.prefix (hrest ▸ lookup_vertex hi)
  obtain ⟨l, hl⟩ := List.getElem?_of_mem ((mem_vertices_iff t p).mpr hp)
  obtain ⟨s, hs⟩ := hp
  have hu := (isPrefix_iff_dfs_in_fringe hl hi hs).mp ⟨rest, hrest⟩
  have hw := (isPrefix_iff_dfs_in_fringe hl hk hs).mp hpw
  exact (isPrefix_iff_dfs_in_fringe hl hj hs).mpr ⟨by omega, by omega⟩

private theorem nonroot_ne_nil {t : PlaneTree} {i : ℕ} {u : List ℕ}
    (hi : t.vertices[i]? = some u) (hi0 : 0 < i) : u ≠ [] := by
  intro hu
  have hzero : t.vertices[0]? = some [] := by cases t; simp
  have heq := (nodup_vertices t).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hi).1 (hi.trans (hu ▸ hzero).symm)
  omega

private theorem prefix_dropLast_of_lt {u v : List ℕ} (h : u <+: v)
    (hlen : u.length < v.length) : u <+: v.dropLast := by
  have hv : v ≠ [] := by intro hv; simp [hv] at hlen
  rw [← List.dropLast_append_getLast hv] at h
  exact (List.isPrefix_append_of_length (by simp; omega)).mp h

private theorem prefix_parent_of_before {t : PlaneTree} {i j : ℕ} {u v : List ℕ}
    (hi : t.vertices[i]? = some u) (hj : t.vertices[j]? = some v)
    (hij : i < j) (hp : u <+: v) : u <+: v.dropLast := by
  apply prefix_dropLast_of_lt hp
  have hlen := hp.length_le
  by_contra hn
  have heq : u = v := hp.eq_of_length (by omega)
  have hji := prefix_index_le hj hi (heq ▸ List.prefix_refl u)
  omega

private theorem parent_index {t : PlaneTree} {i : ℕ} {u : List ℕ}
    (hi : t.vertices[i]? = some u) (hi0 : 0 < i) :
    ∃ j, t.vertices[j]? = some u.dropLast ∧ j < i := by
  have hp : t.IsVertex u.dropLast := by
    obtain ⟨r, hr⟩ := u.dropLast_prefix
    exact IsVertex.prefix (hr ▸ lookup_vertex hi)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ((mem_vertices_iff t _).mpr hp)
  refine ⟨j, hj, ?_⟩
  have hle := prefix_index_le hj hi u.dropLast_prefix
  have hne : j ≠ i := by
    intro h
    have heq : u.dropLast = u := Option.some.inj (hj.symm.trans (h ▸ hi))
    have hlen := congrArg List.length heq
    have hn := nonroot_ne_nil hi hi0
    have hpos : 0 < u.length := List.length_pos_iff.mpr hn
    simp only [List.length_dropLast] at hlen
    omega
  omega

private theorem sibling_lookup {n : ℕ} {t : PlaneTree} (ht : t.size = n + 1)
    (a : Fin n) : ∃ u, t.vertices[a.1 + 1]? = some u := by
  exact ⟨_, List.getElem?_eq_some_iff.mpr
    ⟨by simp only [length_vertices]; omega, rfl⟩⟩

/-- The sibling partition of a tree with `n + 1` vertices is non-crossing
    ([KortchemskiMarzouk2015NonCrossing] l. 799). -/
theorem isNonCrossing_siblingPartition {n : ℕ} (t : PlaneTree) (ht : t.size = n + 1) :
    IsNonCrossing (siblingPartition t n) := by
  classical
  intro B hB C hC a b c d hab hbc hcd ha hc hb hd
  have hBa := (siblingPartition t n).part_eq_of_mem hB ha
  have hCb := (siblingPartition t n).part_eq_of_mem hC hb
  have hac := (mem_sibling_part t a c).mp (hBa ▸ hc)
  have hbd := (mem_sibling_part t b d).mp (hCb ▸ hd)
  obtain ⟨u, hu⟩ := sibling_lookup ht a
  obtain ⟨v, hv⟩ := sibling_lookup ht b
  obtain ⟨w, hw⟩ := sibling_lookup ht c
  obtain ⟨z, hz⟩ := sibling_lookup ht d
  have hp : u.dropLast = w.dropLast := by simpa [hu, hw] using hac
  have hq : v.dropLast = z.dropLast := by simpa [hv, hz] using hbd
  have hpv : u.dropLast <+: v := prefix_between hu hv hw
    (by have := hab; simp only [Fin.lt_def] at this; omega)
    (by have := hbc; simp only [Fin.lt_def] at this; omega)
    u.dropLast_prefix (hp ▸ w.dropLast_prefix)
  have hqw : v.dropLast <+: w := prefix_between hv hw hz
    (by have := hbc; simp only [Fin.lt_def] at this; omega)
    (by have := hcd; simp only [Fin.lt_def] at this; omega)
    v.dropLast_prefix (hq ▸ z.dropLast_prefix)
  obtain ⟨i, hi, hia⟩ := parent_index hu (by omega)
  obtain ⟨j, hj, hjb⟩ := parent_index hv (by omega)
  have hpq : u.dropLast <+: v.dropLast :=
    prefix_parent_of_before hi hv (by have := hab; simp only [Fin.lt_def] at this; omega) hpv
  have hqp : v.dropLast <+: u.dropLast := by
    rw [hp]
    exact prefix_parent_of_before hj hw
      (by have := hbc; simp only [Fin.lt_def] at this; omega) hqw
  have heq : u.dropLast = v.dropLast := hpq.eq_of_length_le hqp.length_le
  have hmem : b ∈ (siblingPartition t n).part a :=
    (mem_sibling_part t a b).mpr (by simp [hu, hv, heq])
  exact (siblingPartition t n).eq_of_mem_parts hB hC (hBa ▸ hmem) hb

private theorem first_child_vertices {s : PlaneTree} (h : 0 < s.rootDegree) :
    s.vertices[1]? = some [0] := by
  cases s with
  | node ts =>
    cases ts with
    | nil => simp at h
    | cons r rs =>
      cases r
      simp [vertices_node, List.mapIdx_cons]

private theorem first_child_lookup {t s : PlaneTree} {p : List ℕ} {i : ℕ}
    (hi : t.vertices[i]? = some p) (hs : t.fringe? p = some s)
    (h : 0 < s.rootDegree) : t.vertices[i + 1]? = some (p ++ [0]) := by
  have hp := vertices_fringe_prefix hi hs
  have hc := first_child_vertices h
  have hlen : 1 < (s.vertices.map (fun v => p ++ v)).length := by
    simp only [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hc).1
  obtain ⟨rest, hrest⟩ := hp
  have heq := List.getElem?_append_left (l₂ := rest) hlen
  rw [hrest] at heq
  simpa [List.getElem?_drop, List.getElem?_map, hc] using heq

private theorem degree_lookup {t s : PlaneTree} {p : List ℕ} {i : ℕ}
    (hi : t.vertices[i]? = some p) (hs : t.fringe? p = some s) :
    t.degrees[i]? = some s.rootDegree := by
  have h := congrArg (fun l => l[i]?) (map_fringe?_vertices_rootDegree t)
  simp only [List.getElem?_map, hi, Option.map_some, hs] at h
  cases hd : t.degrees[i]? <;> simp_all

private theorem child_label_exists {n : ℕ} {t s : PlaneTree} (ht : t.size = n + 1)
    {p : List ℕ} {i : ℕ} (hi : t.vertices[i]? = some p)
    (hs : t.fringe? p = some s) (k : Fin s.rootDegree) :
    ∃ b : Fin n, t.vertices[b.1 + 1]? = some (p ++ [k.1]) := by
  have hv := (isVertex_append_singleton_iff hs k.1).mpr k.2
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ((mem_vertices_iff t _).mpr hv)
  have hij := prefix_index_le hi hj (List.prefix_append _ _)
  have hne : j ≠ i := by
    intro heq
    have he : p = p ++ [k.1] := Option.some.inj (hi.symm.trans (heq ▸ hj))
    have := congrArg List.length he
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hjlt := (List.getElem?_eq_some_iff.mp hj).1
  simp only [length_vertices] at hjlt
  refine ⟨⟨j - 1, by omega⟩, ?_⟩
  simpa only [show j - 1 + 1 = j by omega] using hj

private noncomputable def childLabel {n : ℕ} {t s : PlaneTree} (ht : t.size = n + 1)
    {p : List ℕ} {i : ℕ} (hi : t.vertices[i]? = some p)
    (hs : t.fringe? p = some s) (k : Fin s.rootDegree) : Fin n :=
  Classical.choose (child_label_exists ht hi hs k)

private theorem childLabel_lookup {n : ℕ} {t s : PlaneTree} (ht : t.size = n + 1)
    {p : List ℕ} {i : ℕ} (hi : t.vertices[i]? = some p)
    (hs : t.fringe? p = some s) (k : Fin s.rootDegree) :
    t.vertices[(childLabel ht hi hs k).1 + 1]? = some (p ++ [k.1]) :=
  Classical.choose_spec (child_label_exists ht hi hs k)

private theorem card_sibling_part {n : ℕ} {t s : PlaneTree} (ht : t.size = n + 1)
    {p v : List ℕ} {i : ℕ} (hi : t.vertices[i]? = some p)
    (hs : t.fringe? p = some s) (a : Fin n) (ha : t.vertices[a.1 + 1]? = some v)
    (hv : v.dropLast = p) : ((siblingPartition t n).part a).card = s.rootDegree := by
  classical
  symm
  calc
    s.rootDegree = (Finset.univ : Finset (Fin s.rootDegree)).card := by simp
    _ = ((siblingPartition t n).part a).card := by
      apply Finset.card_bij (fun k _ => childLabel ht hi hs k)
      · intro k _
        apply (mem_sibling_part t a _).mpr
        simp [ha, childLabel_lookup ht hi hs k, hv]
      · intro k _ l _ heq
        have hlookup := (childLabel_lookup ht hi hs k).symm.trans
          (heq ▸ childLabel_lookup ht hi hs l)
        have haddr := Option.some.inj hlookup
        have hk := congrArg List.getLast? haddr
        exact Fin.ext (by simpa using hk)
      · intro b hb
        obtain ⟨w, hw⟩ := sibling_lookup ht b
        have hwp : w.dropLast = p := by
          have hrel := (mem_sibling_part t a b).mp hb
          simpa [ha, hw, hv] using hrel.symm
        have hn := nonroot_ne_nil hw (by omega)
        let k := w.getLast hn
        have he : p ++ [k] = w := by
          simpa only [hwp] using List.dropLast_append_getLast hn
        have hk : k < s.rootDegree :=
          (isVertex_append_singleton_iff hs k).mp (he ▸ lookup_vertex hw)
        refine ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        have hc := childLabel_lookup ht hi hs ⟨k, hk⟩
        rw [he] at hc
        have heq := (nodup_vertices t).eq_of_getElem?_eq
          (List.getElem?_eq_some_iff.mp hc).1 (hc.trans hw.symm)
        omega

private theorem parent_before {t : PlaneTree} {i j : ℕ} {p v : List ℕ}
    (hi : t.vertices[i]? = some p) (hj : t.vertices[j]? = some v)
    (hj0 : 0 < j) (hv : v.dropLast = p) : i < j := by
  obtain ⟨k, hk, hkj⟩ := parent_index hj hj0
  have hik : i = k := (nodup_vertices t).eq_of_getElem?_eq
    (List.getElem?_eq_some_iff.mp hi).1 (hi.trans (hv ▸ hk).symm)
  omega

private theorem minimum_iff_parent_previous {n : ℕ} {t : PlaneTree}
    (ht : t.size = n + 1) (a : Fin n) {u v : List ℕ}
    (hi : t.vertices[a.1]? = some u) (ha : t.vertices[a.1 + 1]? = some v) :
    (∀ b ∈ (siblingPartition t n).part a, a ≤ b) ↔ v.dropLast = u := by
  constructor
  · intro hmin
    obtain ⟨j, hj, hja⟩ := parent_index ha (by omega)
    obtain ⟨s, hs⟩ := lookup_vertex hj
    have hn := nonroot_ne_nil ha (by omega)
    have hv : v.dropLast ++ [v.getLast hn] = v := List.dropLast_append_getLast hn
    have hk : v.getLast hn < s.rootDegree :=
      (isVertex_append_singleton_iff hs _).mp (by rw [hv]; exact lookup_vertex ha)
    have hc := first_child_lookup hj hs (by omega)
    let b : Fin n := ⟨j, by omega⟩
    have hb : b ∈ (siblingPartition t n).part a := by
      apply (mem_sibling_part t a b).mpr
      simp [b, ha, hc]
    have hab := hmin b hb
    have heq : j = a.1 := by have := hab; simp only [Fin.le_def, b] at this; omega
    have hj' : t.vertices[a.1]? = some v.dropLast := by simpa [heq] using hj
    exact Option.some.inj (hj'.symm.trans hi)
  · intro hv b hb
    obtain ⟨w, hw⟩ := sibling_lookup ht b
    have hwp : w.dropLast = u := by
      have hrel := (mem_sibling_part t a b).mp hb
      simpa [ha, hw, hv] using hrel.symm
    have hbefore := parent_before hi hw (by omega) hwp
    show a.1 ≤ b.1
    omega

private theorem degree_zero_of_parent_ne_previous {t s : PlaneTree} {i : ℕ}
    {u v : List ℕ} (hi : t.vertices[i]? = some u)
    (hv : t.vertices[i + 1]? = some v) (hs : t.fringe? u = some s)
    (hne : v.dropLast ≠ u) : s.rootDegree = 0 := by
  by_contra h
  have hc := first_child_lookup hi hs (by omega)
  have he : v = u ++ [0] := Option.some.inj (hv.symm.trans hc)
  exact hne (by simp [he])

/-- The block-minimum word of the sibling partition of a tree with `n + 1` vertices is its
outdegree sequence. -/
theorem blockWord_siblingPartition {n : ℕ} (t : PlaneTree) (ht : t.size = n + 1) :
    blockWord (siblingPartition t n) = t.degrees := by
  apply List.ext_getElem (by simp [blockWord, ht])
  intro i hi hd
  have hil : i < n + 1 := by simpa only [length_degrees, ht] using hd
  obtain ⟨u, hu⟩ : ∃ u, t.vertices[i]? = some u :=
    ⟨_, List.getElem?_eq_some_iff.mpr ⟨by simpa [ht] using hil, rfl⟩⟩
  obtain ⟨s, hs⟩ := lookup_vertex hu
  have hdegree := degree_lookup hu hs
  have hdegree' : t.degrees[i] = s.rootDegree := by
    simpa only [List.getElem?_eq_getElem hd, Option.some.injEq] using hdegree
  rw [hdegree']
  by_cases hin : i < n
  · let a : Fin n := ⟨i, hin⟩
    obtain ⟨v, hv⟩ := sibling_lookup ht a
    have hmin := minimum_iff_parent_previous ht a hu hv
    simp only [blockWord, List.getElem_append, List.length_ofFn, hin, ↓reduceDIte,
      List.getElem_ofFn]
    by_cases hp : v.dropLast = u
    · rw [ite_eq_left (hmin.mpr hp)]
      exact card_sibling_part ht hu hs a hv hp
    · rw [ite_eq_right (fun h => hp (hmin.mp h))]
      exact (degree_zero_of_parent_ne_previous hu hv hs hp).symm
  · have heq : i = n := by omega
    subst i
    have hzero : s.rootDegree = 0 := by
      by_contra h
      have hc := first_child_lookup hu hs (by omega)
      have hb := (List.getElem?_eq_some_iff.mp hc).1
      simp only [length_vertices, ht] at hb
      omega
    simp [blockWord, hzero]

end BGW.Combinatorics
