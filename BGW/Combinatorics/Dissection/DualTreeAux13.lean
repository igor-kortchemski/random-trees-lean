/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux12

/-!
# Inverting the interval-tree construction

Containment of the recovered intervals is prefix ancestry. Consequently the reconstructed
dissection has precisely the original ordered children at every vertex.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree

variable {n : ℕ} {t : BGW.PlaneTree}

/-- Extract the location and fringe subtree of a certified vertex address. -/
def vertexLocation (u : t.Vertex) : ℕ × BGW.PlaneTree :=
  (locate t 0 u.1).get (by
    obtain ⟨s,hs⟩ := u.2
    rw [← locate_map_tree t 0 u.1] at hs
    simpa only [Option.isSome_map] using Option.isSome_of_eq_some hs)

/-- A certified vertex's location is the result of the address lookup. -/
theorem locate_vertexLocation (u : t.Vertex) :
    locate t 0 u.1 = some (vertexLocation u) :=
  (Option.some_get _).symm

/-- A vertex supplies a span of the dissection built from the leaf intervals. -/
def leafSpan (hn : leafNumber t = n) (u : t.Vertex) : Span (fromLeafIntervals t hn) := by
  let z := vertexLocation u
  have hp := leafNumber_pos z.2
  have hloc : locate t 0 u.1 = some (z.1,z.2) := locate_vertexLocation u
  have hb := (locate_bounds hloc).2
  have hv₁ := val_cutIndex (n := n) (i := z.1) (by omega)
  have hv₂ := val_cutIndex (n := n) (i := z.1 + leafNumber z.2) (by omega)
  have hlt : cutIndex n z.1 < cutIndex n (z.1 + leafNumber z.2) := by
    rw [Fin.lt_def, hv₁, hv₂]
    omega
  refine ⟨⟨cutIndex n z.1,cutIndex n (z.1 + leafNumber z.2)⟩, hlt, ?_⟩
  apply (isEdge_of_leafPair_iff hn hlt).mpr
  rw [hv₁,hv₂]
  exact (mem_leafPairs t _).mpr ⟨u.1,z.2,locate_vertexLocation u,rfl⟩

private theorem leafSpan_endpoints (hn : leafNumber t = n) (u : t.Vertex) :
    ((lo (leafSpan hn u)).val, (hi (leafSpan hn u)).val) =
      ((vertexLocation u).1, (vertexLocation u).1 + leafNumber (vertexLocation u).2) := by
  let z := vertexLocation u
  have hloc : locate t 0 u.1 = some (z.1,z.2) := locate_vertexLocation u
  have hb := (locate_bounds hloc).2
  simp only [Nat.zero_add, hn] at hb
  have hleft : z.1 ≤ n := (Nat.le_add_right z.1 (leafNumber z.2)).trans hb
  exact Prod.ext (val_cutIndex hleft) (val_cutIndex hb)

private theorem leafSpan_inside_iff (hn : leafNumber t = n) (ht : UnaryFree t)
    (u v : t.Vertex) : inside (leafSpan hn v) (leafSpan hn u) ↔ u.1 <+: v.1 := by
  have hlu : (lo (leafSpan hn u)).val = (vertexLocation u).1 :=
    congrArg Prod.fst (leafSpan_endpoints hn u)
  have hhu : (hi (leafSpan hn u)).val = (vertexLocation u).1 + leafNumber (vertexLocation u).2 :=
    congrArg Prod.snd (leafSpan_endpoints hn u)
  have hlv : (lo (leafSpan hn v)).val = (vertexLocation v).1 :=
    congrArg Prod.fst (leafSpan_endpoints hn v)
  have hhv : (hi (leafSpan hn v)).val = (vertexLocation v).1 + leafNumber (vertexLocation v).2 :=
    congrArg Prod.snd (leafSpan_endpoints hn v)
  have hu : locate t 0 u.1 = some ((vertexLocation u).1,(vertexLocation u).2) :=
    locate_vertexLocation u
  have hv : locate t 0 v.1 = some ((vertexLocation v).1,(vertexLocation v).2) :=
    locate_vertexLocation v
  simp only [inside, Fin.le_def, hlu, hhu, hlv, hhv]
  exact locate_inside_iff ht hu hv

private theorem leafSpan_bijective (hn : leafNumber t = n) (ht : UnaryFree t) :
    Function.Bijective (leafSpan hn) := by
  constructor
  · intro u v he
    apply Subtype.ext
    have h₁ : u.1 <+: v.1 := (leafSpan_inside_iff hn ht u v).mp
      ⟨le_of_eq (congrArg lo he), le_of_eq (congrArg hi he.symm)⟩
    have h₂ : v.1 <+: u.1 := (leafSpan_inside_iff hn ht v u).mp
      ⟨le_of_eq (congrArg lo he.symm), le_of_eq (congrArg hi he)⟩
    exact h₁.eq_of_length_le h₂.length_le
  · intro P
    have hmem := (isEdge_of_leafPair_iff hn P.2.1).mp P.2.2
    obtain ⟨a,r,ha,hr⟩ := (mem_leafPairs t _).mp hmem
    let u : t.Vertex := ⟨a,r,by rw [← locate_map_tree t 0 a, ha]; rfl⟩
    have hz : vertexLocation u = ((lo P).val,r) :=
      Option.some.inj ((locate_vertexLocation u).symm.trans ha)
    refine ⟨u, Subtype.ext ?_⟩
    have hcoords := leafSpan_endpoints hn u
    rw [hz] at hcoords
    exact Prod.ext (Fin.ext (congrArg Prod.fst hcoords))
      (Fin.ext ((congrArg Prod.snd hcoords).trans hr.symm))

private theorem leafSpan_child_iff (hn : leafNumber t = n) (ht : UnaryFree t) (u v : t.Vertex) :
    leafSpan hn v ∈ kids (leafSpan hn u) ↔ ∃ i : ℕ, v.1 = u.1 ++ [i] := by
  rw [mem_kids]
  constructor
  · rintro ⟨hne, hin, hmax⟩
    obtain ⟨a,ha⟩ := (leafSpan_inside_iff hn ht u v).mp hin
    cases a with
    | nil => exact (hne (congrArg (leafSpan hn) (Subtype.ext (by simpa using ha.symm)))).elim
    | cons i a =>
      have hp : t.IsVertex (u.1 ++ [i]) := by
        have hv : t.IsVertex ((u.1 ++ [i]) ++ a) := by
          rw [List.append_assoc, List.singleton_append, ha]
          exact v.2
        exact hv.prefix
      let w : t.Vertex := ⟨u.1 ++ [i],hp⟩
      have hw : inside (leafSpan hn w) (leafSpan hn u) :=
        (leafSpan_inside_iff hn ht u w).mpr (List.prefix_append _ _)
      have hv : inside (leafSpan hn v) (leafSpan hn w) :=
        (leafSpan_inside_iff hn ht w v).mpr
          ⟨a, by simpa only [w, List.append_assoc, List.singleton_append] using ha⟩
      rcases hmax _ hw hv with he | he
      · exact ⟨i, congrArg Subtype.val ((leafSpan_bijective hn ht).1 he).symm⟩
      · have hlen := congrArg (fun z : t.Vertex => z.1.length)
          ((leafSpan_bijective hn ht).1 he)
        simp [w] at hlen
  · rintro ⟨i, hi⟩
    refine ⟨?_, (leafSpan_inside_iff hn ht u v).mpr ⟨[i],hi.symm⟩, ?_⟩
    · intro he
      have hlen := congrArg List.length hi
      rw [(leafSpan_bijective hn ht).1 he] at hlen
      simp at hlen
    · intro P hP hQ
      obtain ⟨w,rfl⟩ := (leafSpan_bijective hn ht).2 P
      have huw := (leafSpan_inside_iff hn ht u w).mp hP
      have hwv := (leafSpan_inside_iff hn ht w v).mp hQ
      have h₁ := huw.length_le
      have h₂ := hwv.length_le
      have hlen : v.1.length = u.1.length + 1 := by simp [hi]
      by_cases he : w.1.length = u.1.length
      · exact Or.inr (congrArg (leafSpan hn) (Subtype.ext (huw.eq_of_length he.symm).symm))
      · exact Or.inl (congrArg (leafSpan hn) (Subtype.ext (hwv.eq_of_length (by omega))))

private theorem leafSpan_child_lt_left (hn : leafNumber t = n) (u v w : t.Vertex)
    {i j : ℕ} (hi : v.1 = u.1 ++ [i]) (hj : w.1 = u.1 ++ [j]) (hij : i < j) :
    lo (leafSpan hn v) < lo (leafSpan hn w) := by
  let z := vertexLocation u
  have hva := locate_vertexLocation v
  have hwa := locate_vertexLocation w
  rw [hi, locate_append, locate_vertexLocation u, Option.bind_some] at hva
  rw [hj, locate_append, locate_vertexLocation u, Option.bind_some] at hwa
  obtain ⟨r,hr,hvr⟩ := Option.bind_eq_some_iff.mp hva
  obtain ⟨s,hs,hws⟩ := Option.bind_eq_some_iff.mp hwa
  have hl := congrArg Prod.fst (Option.some.inj hvr)
  have hm := congrArg Prod.fst (Option.some.inj hws)
  have hpos := leafNumber_pos r
  have hb : precedingLeaves z.2 i + leafNumber r ≤ precedingLeaves z.2 j :=
    child_interval_before hr hij
  have hlv : (lo (leafSpan hn v)).val = (vertexLocation v).1 :=
    congrArg Prod.fst (leafSpan_endpoints hn v)
  have hlw : (lo (leafSpan hn w)).val = (vertexLocation w).1 :=
    congrArg Prod.fst (leafSpan_endpoints hn w)
  change z.1 + precedingLeaves z.2 i = (vertexLocation v).1 at hl
  change z.1 + precedingLeaves z.2 j = (vertexLocation w).1 at hm
  rw [Fin.lt_def, hlv, hlw, ← hl, ← hm]
  omega

/-- A unary-free tree is recovered by the span-tree construction on its leaf intervals. -/
theorem spanTree_fromLeafIntervals (hn : 2 ≤ n) (hleaves : leafNumber t = n)
    (ht : UnaryFree t) : t = spanTree (top hn (fromLeafIntervals t hleaves)) := by
  let D := fromLeafIntervals t hleaves
  let e : t.Vertex ≃ Span D := Equiv.ofBijective _ (leafSpan_bijective hleaves ht)
  have hroot : e ⟨[], isVertex_nil _⟩ = top hn D := by
    have he : vertexLocation (t := t) ⟨[],isVertex_nil t⟩ = (0,t) := rfl
    have hc := leafSpan_endpoints hleaves (t := t) ⟨[],isVertex_nil t⟩
    rw [he, hleaves] at hc
    have hright := congrArg Prod.snd hc
    simp only [Nat.zero_add] at hright
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst hc)) (Fin.ext hright))
  have hadj (u v : t.Vertex) : t.vertexGraph.Adj u v ↔ e v ∈ kids (e u) ∨ e u ∈ kids (e v) := by
    change _ ↔ leafSpan hleaves v ∈ kids (leafSpan hleaves u) ∨
      leafSpan hleaves u ∈ kids (leafSpan hleaves v)
    rw [leafSpan_child_iff hleaves ht, leafSpan_child_iff hleaves ht]
    exact ⟨fun h => ((vertexGraph_adj_iff _ _ _).mp h).2, fun h => by
      rcases h with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact adj_of_child_address hi
      · exact (adj_of_child_address hi).symm⟩
  apply eq_spanTree_of_ordered_label hn e hroot hadj
  intro u v w i j r s hi hj hv hw
  have hP := width_one_lt_of_mem_kids (List.get_mem (kids (e u)) r)
  obtain ⟨b,hb,_,_,hstep⟩ := kids_chain (e u) hP
  have hmono : StrictMono (fun k : Fin (kids (e u)).length => lo ((kids (e u)).get k)) := by
    intro a b' h
    change lo ((kids (e u)).get a) < lo ((kids (e u)).get b')
    rw [show lo ((kids (e u)).get a) = b a.castSucc from congrArg Prod.fst (hstep a),
      show lo ((kids (e u)).get b') = b b'.castSucc from congrArg Prod.fst (hstep b')]
    exact hb h
  constructor
  · intro h
    have hleft : lo (e v) < lo (e w) := leafSpan_child_lt_left hleaves u v w hi hj h
    exact hmono.lt_iff_lt.mp (by rwa [← hv, ← hw])
  · intro h
    have hleft := hmono h
    change lo ((kids (e u)).get r) < lo ((kids (e u)).get s) at hleft
    rw [← hv, ← hw] at hleft
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact hlt
    · have he' : v = w := Subtype.ext (hi.trans (he ▸ hj.symm))
      exact (lt_irrefl _ (he' ▸ hleft)).elim
    · exact (lt_asymm hleft (leafSpan_child_lt_left hleaves u w v hj hi hgt)).elim

end BGW.Combinatorics.Dissection.Internal
