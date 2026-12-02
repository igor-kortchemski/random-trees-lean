/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux11

/-!
# The dissection drawn from the leaf intervals of a tree

Each subtree contributes a pair of consecutive-block endpoints. The unit blocks and the full
block give the polygon sides. All other blocks give the noncrossing diagonals.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

open BGW.PlaneTree

variable {n : ℕ}

/-- The endpoint pairs of all fringe intervals in leaf order. -/
def leafPairs (t : BGW.PlaneTree) : Finset (ℕ × ℕ) :=
  (t.vertices.filterMap fun a => (locate t 0 a).map fun z => (z.1,z.1 + leafNumber z.2)).toFinset

/-- An endpoint pair comes from a fringe subtree at an address. -/
theorem mem_leafPairs (t : BGW.PlaneTree) (p : ℕ × ℕ) :
    p ∈ leafPairs t ↔ ∃ a r, locate t 0 a = some (p.1,r) ∧ p.2 = p.1 + leafNumber r := by
  rw [leafPairs, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨a, _, h⟩
    obtain ⟨⟨x,r⟩, hx, hp⟩ := Option.map_eq_some_iff.mp h
    cases hp
    exact ⟨a,r,hx,rfl⟩
  · rintro ⟨a, r, h, hr⟩
    refine ⟨a, (mem_vertices_iff t a).mpr ⟨r, ?_⟩, ?_⟩
    · rw [← locate_map_tree t 0 a, h]
      rfl
    · rw [h, Option.map_some, ← hr]

private theorem leafPair_bounds {t : BGW.PlaneTree} {p : ℕ × ℕ} (h : p ∈ leafPairs t) :
    p.1 < p.2 ∧ p.2 ≤ leafNumber t := by
  obtain ⟨a,r,ha,hp⟩ := (mem_leafPairs _ _).mp h
  have hpos := leafNumber_pos r
  have hb := locate_bounds ha
  omega

private theorem exists_child_at_leaf (ts : List BGW.PlaneTree) (k : ℕ)
    (hk : k < (ts.map leafNumber).sum) :
    ∃ i s, ts[i]? = some s ∧ ((ts.take i).map leafNumber).sum ≤ k ∧
      k < ((ts.take i).map leafNumber).sum + leafNumber s := by
  induction ts generalizing k with
  | nil => simp at hk
  | cons s ts ih =>
    by_cases hs : k < leafNumber s
    · exact ⟨0,s,rfl,by simp,by simpa using hs⟩
    · have h := hk
      simp only [List.map_cons, List.sum_cons] at h
      obtain ⟨i,r,hr,hi,hj⟩ := ih (k - leafNumber s) (by omega)
      refine ⟨i+1,r,by simpa using hr,?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

private theorem locate_leaf_at (t : BGW.PlaneTree) (l k : ℕ) (hk : k < leafNumber t) :
    ∃ a, locate t l a = some (l+k, leaf) := by
  induction t generalizing l k with
  | node ts ih =>
    cases ts with
    | nil =>
      have hw : leafNumber leaf = 1 := by decide
      change k < leafNumber leaf at hk
      rw [hw] at hk
      have he : k = 0 := by omega
      exact ⟨[], by simp [he, locate, leaf]⟩
    | cons s ss =>
      let t := node (s :: ss)
      have hpos : 0 < t.rootDegree := by simp [t]
      change k < leafNumber t at hk
      rw [leafNumber_eq_sum_children hpos] at hk
      obtain ⟨i,r,hr,hi,hj⟩ := exists_child_at_leaf t.children k hk
      have hn : k - precedingLeaves t i < leafNumber r := by
        change precedingLeaves t i ≤ k at hi
        change k < precedingLeaves t i + leafNumber r at hj
        omega
      obtain ⟨a,ha⟩ := ih r (by simpa [t] using List.mem_of_getElem? hr)
        (l + precedingLeaves t i) (k - precedingLeaves t i) hn
      refine ⟨i :: a, ?_⟩
      change locate t l (i :: a) = _
      rw [locate, hr, Option.bind_some, ha]
      have h : l + precedingLeaves t i + (k - precedingLeaves t i) = l + k := by
        change precedingLeaves t i ≤ k at hi
        omega
      rw [h]

/-- Every one-step interval is the leaf interval of a vertex. -/
theorem unit_mem_leafPairs {t : BGW.PlaneTree} {k : ℕ} (hk : k < leafNumber t) :
    (k,k+1) ∈ leafPairs t := by
  obtain ⟨a, ha⟩ := locate_leaf_at t 0 k hk
  exact (mem_leafPairs t (k,k+1)).mpr ⟨a,leaf,by simpa using ha,rfl⟩

/-- The root supplies the interval of all leaves. -/
theorem root_mem_leafPairs (t : BGW.PlaneTree) : (0, leafNumber t) ∈ leafPairs t := by
  exact (mem_leafPairs t _).mpr ⟨[],t,rfl,by simp⟩

private theorem leafPairs_compatible {t : BGW.PlaneTree} {p q : ℕ × ℕ}
    (hp : p ∈ leafPairs t) (hq : q ∈ leafPairs t) :
    (p.1 ≤ q.1 ∧ q.2 ≤ p.2) ∨ (q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ p.2 ≤ q.1 ∨ q.2 ≤ p.1 := by
  obtain ⟨a,r,ha,hr⟩ := (mem_leafPairs _ _).mp hp
  obtain ⟨b,s,hb,hs⟩ := (mem_leafPairs _ _).mp hq
  rw [hr, hs]
  rcases locate_compare ha hb with hab | hba | h | h
  · obtain ⟨c,rfl⟩ := hab
    rw [locate_append, ha, Option.bind_some] at hb
    exact Or.inl (locate_bounds hb)
  · obtain ⟨c,rfl⟩ := hba
    rw [locate_append, hb, Option.bind_some] at ha
    exact Or.inr (Or.inl (locate_bounds ha))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Convert a bounded natural coordinate to a finite cut coordinate. -/
def cutIndex (n : ℕ) (i : ℕ) : Fin (n+1) := ⟨i % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- The conversion leaves a bounded coordinate unchanged. -/
theorem val_cutIndex {i : ℕ} (h : i ≤ n) : (cutIndex n i).val = i :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

/-- The polygon edge with the given cut-coordinate endpoints. -/
def leafChord (n : ℕ) (p : ℕ × ℕ) : Sym2 (Fin (n+1)) :=
  s(cutVertex (cutIndex n p.1),cutVertex (cutIndex n p.2))

private theorem boundary_of_cut_iff {a b : Fin (n+1)} (hab : a < b) :
    IsBoundary s(cutVertex a,cutVertex b) ↔
      b.val = a.val+1 ∨ (a.val = 0 ∧ b.val = n) := by
  constructor
  · rintro ⟨i, h⟩
    rw [boundarySide, Sym2.eq_iff] at h
    rcases h with ⟨rfl,h⟩ | ⟨h₁,h₂⟩
    · left
      have he : b = a+1 := by
        apply add_right_cancel (b := (1 : Fin (n+1)))
        simpa only [cutVertex, add_assoc] using h
      have hn : 0 < n := by omega
      have hv := congrArg Fin.val he
      simp only [Fin.val_add, Fin.val_one'] at hv
      rwa [Nat.mod_eq_of_lt (show 1 < n+1 by omega),
        Nat.mod_eq_of_lt (show a.val+1 < n+1 by omega)] at hv
    · right
      have he : a = b+1 := by
        apply add_right_cancel (b := (1 : Fin (n+1)))
        have h : cutVertex a = cutVertex b+1 := h₁.trans (congrArg (·+1) h₂.symm)
        simpa only [cutVertex, add_assoc] using h
      have hn : 0 < n := by omega
      have hv := congrArg Fin.val he
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n+1 by omega)] at hv
      have hb : b.val = n := by
        by_contra hb
        rw [Nat.mod_eq_of_lt (show b.val+1 < n+1 by omega)] at hv
        omega
      rw [hb, Nat.mod_self] at hv
      exact ⟨hv,hb⟩
  · rintro (h | ⟨ha,hb⟩)
    · have hn : 0 < n := by omega
      have he : b = a+1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one']
        rwa [Nat.mod_eq_of_lt (show 1 < n+1 by omega),
          Nat.mod_eq_of_lt (show a.val+1 < n+1 by omega)]
      refine ⟨cutVertex a, ?_⟩
      simp [boundarySide, he, cutVertex, add_assoc]
    · have ha' : a = 0 := Fin.ext ha
      have hb' : b = Fin.last n := Fin.ext hb
      exact ⟨0, by simp [ha',hb',cutVertex,boundarySide,Sym2.eq_swap]⟩

private theorem leafChord_diagonal {p : ℕ × ℕ} (hb : p.2 ≤ n)
    (hp : p.1 + 1 < p.2) (ht : p ≠ (0,n)) : IsDiagonal (leafChord n p) := by
  have hv₁ := val_cutIndex (n := n) (i := p.1) (show p.1 ≤ n by omega)
  have hv₂ := val_cutIndex (n := n) (i := p.2) hb
  have hlt : cutIndex n p.1 < cutIndex n p.2 := by
    rw [Fin.lt_def, hv₁, hv₂]
    omega
  constructor
  · rw [leafChord, Sym2.mk_isDiag_iff]
    exact fun h => (ne_of_lt hlt) (cutVertex_injective n h)
  · rw [leafChord, boundary_of_cut_iff hlt, hv₁, hv₂]
    rintro (h | ⟨h₁,h₂⟩)
    · omega
    · exact ht (Prod.ext h₁ h₂)

private theorem cross_translate {e f : Sym2 (Fin (n+1))} (c : Fin (n+1)) (h : Cross e f) :
    Cross (Sym2.map (·+c) e) (Sym2.map (·+c) f) := by
  obtain ⟨a,b,d,g,rfl,rfl,hab,hdg⟩ := h
  exact ⟨a+c,b+c,d+c,g+c,rfl,rfl,
    by simpa only [CyclicBetween, add_sub_add_right_eq_sub] using hab,
    by simpa only [CyclicBetween, add_sub_add_right_eq_sub] using hdg⟩

private theorem cross_cut_iff {a b c d : Fin (n+1)} :
    Cross s(cutVertex a,cutVertex b) s(cutVertex c,cutVertex d) ↔ Cross s(a,b) s(c,d) := by
  constructor
  · intro h
    simpa [cutVertex, Sym2.map_mk] using cross_translate (-1) h
  · exact cross_translate 1

private theorem leafChords_noncrossing {t : BGW.PlaneTree} (hn : leafNumber t = n)
    {p q : ℕ × ℕ} (hp : p ∈ leafPairs t) (hq : q ∈ leafPairs t) :
    ¬Cross (leafChord n p) (leafChord n q) := by
  have hp' := leafPair_bounds hp
  have hq' := leafPair_bounds hq
  have hp₁ := val_cutIndex (n := n) (i := p.1) (by omega)
  have hp₂ := val_cutIndex (n := n) (i := p.2) (by omega)
  have hq₁ := val_cutIndex (n := n) (i := q.1) (by omega)
  have hq₂ := val_cutIndex (n := n) (i := q.2) (by omega)
  have hcomp := leafPairs_compatible hp hq
  rw [leafChord, leafChord, cross_cut_iff, cross_iff_strictlyAlternating]
  rintro ⟨a,b,c,d,⟨hab,hbc,hcd⟩,h⟩
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rw [Sym2.eq_iff] at h₁ h₂ <;>
    rcases h₁ with ⟨ha,hc⟩ | ⟨ha,hc⟩ <;> rcases h₂ with ⟨hb,hd⟩ | ⟨hb,hd⟩ <;>
    simp only [Fin.lt_def, ← ha, ← hb, ← hc, ← hd, hp₁, hp₂, hq₁, hq₂] at hab hbc hcd <;>
    omega

/-- Draw the proper nonunit leaf intervals as chords. -/
def fromLeafIntervals (t : BGW.PlaneTree) (hn : leafNumber t = n) :
    PolygonDissection n where
  diagonals := ((leafPairs t).filter fun p => p.1+1 < p.2 ∧ p ≠ (0,n)).image (leafChord n)
  isDiagonal := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hp,hw,ht⟩ := Finset.mem_filter.mp hp
    exact leafChord_diagonal ((leafPair_bounds hp).2.trans_eq hn) hw ht
  noncrossing := by
    intro e he f hf
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
    exact leafChords_noncrossing hn (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1

private theorem leafChord_eq_of_ordered {a b c d : Fin (n+1)} (hab : a < b) (hcd : c < d)
    (h : s(cutVertex a,cutVertex b) = s(cutVertex c,cutVertex d)) : a = c ∧ b = d := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨cutVertex_injective n ha, cutVertex_injective n hb⟩
  · have he₁ := cutVertex_injective n ha
    have he₂ := cutVertex_injective n hb
    rw [he₁,he₂] at hab
    exact (lt_asymm hab hcd).elim

/-- A tree's leaf pairs are exactly the edge intervals of its reconstructed polygon. -/
theorem isEdge_of_leafPair_iff {t : BGW.PlaneTree} (hn : leafNumber t = n)
    {a b : Fin (n+1)} (hab : a < b) :
    IsEdge (fromLeafIntervals t hn) s(cutVertex a,cutVertex b) ↔ (a.val,b.val) ∈ leafPairs t := by
  have ha : cutIndex n a.val = a := Fin.ext (val_cutIndex (Nat.le_of_lt_succ a.2))
  have hb : cutIndex n b.val = b := Fin.ext (val_cutIndex (Nat.le_of_lt_succ b.2))
  rw [IsEdge, boundary_of_cut_iff hab]
  constructor
  · rintro ((h | ⟨h₁,h₂⟩) | hd)
    · have ht := unit_mem_leafPairs (t := t) (k := a.val) (by omega)
      rwa [← h] at ht
    · simpa [h₁,h₂,hn] using root_mem_leafPairs t
    · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hd
      have hm := (Finset.mem_filter.mp hp).1
      have hp' := leafPair_bounds hm
      have hv₁ := val_cutIndex (n := n) (i := p.1) (by omega)
      have hv₂ := val_cutIndex (n := n) (i := p.2) (by omega)
      have hlt : cutIndex n p.1 < cutIndex n p.2 := by simpa [Fin.lt_def, hv₁, hv₂] using hp'.1
      obtain ⟨h₁,h₂⟩ := leafChord_eq_of_ordered hlt hab he
      have h₁' : p.1 = a.val := hv₁.symm.trans (congrArg Fin.val h₁)
      have h₂' : p.2 = b.val := hv₂.symm.trans (congrArg Fin.val h₂)
      simpa only [← h₁', ← h₂', Prod.eta] using hm
  · intro h
    by_cases hb' : b.val = a.val+1
    · exact Or.inl (Or.inl hb')
    by_cases ht : (a.val,b.val) = (0,n)
    · exact Or.inl (Or.inr (Prod.mk.inj ht))
    · apply Or.inr
      refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨h, by omega, ht⟩, ?_⟩
      simp [leafChord, ha, hb]

end BGW.Combinatorics.Dissection.Internal
