/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.FringeWalk
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Data.List.Infix

/-!
# Recovering a plane tree from its leaf intervals

Each contiguous tree word contributes the interval of leaves it contains. In a tree without
unary vertices these intervals determine the ordered children and their subtrees.
-/

open Set BGW PlaneTree

namespace BGW.Laminations.ConditionedDissection

/-- The leaf intervals of contiguous tree words in an increment word. -/
@[expose] public def leafIntervals (w : List ℤ) : Set (ℕ × ℕ) :=
  {p | ∃ (u : List ℤ) (s : PlaneTree) (v : List ℤ),
    w = u ++ s.increments ++ v ∧ p = (u.count (-1), u.count (-1) + s.increments.count (-1))}

private theorem leafCount_pos (t : PlaneTree) : 0 < t.increments.count (-1) := by
  by_contra! h
  have hn : (-1 : ℤ) ∉ t.increments := fun hm => (List.count_pos_iff.mpr hm).not_ge h
  have sum_nonneg (l : List ℤ) (h : ∀ a ∈ l, 0 ≤ a) : 0 ≤ l.sum := by
    induction l with
    | nil => simp
    | cons a as ih =>
      exact add_nonneg (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
  have hs : 0 ≤ t.increments.sum := by
    apply sum_nonneg
    intro a ha
    have hle := t.neg_one_le_increment ha
    have hne : a ≠ -1 := fun he => hn (he ▸ ha)
    omega
  rw [t.sum_increments] at hs
  omega

public theorem interval_bounds {w : List ℤ} {p : ℕ × ℕ} (hp : p ∈ leafIntervals w) :
    p.1 < p.2 ∧ p.2 ≤ w.count (-1) := by
  obtain ⟨u, s, v, rfl, rfl⟩ := hp
  have hpos := leafCount_pos s
  simp only [List.count_append]
  omega

private theorem increments_eq_of_prefix {s t : PlaneTree} (h : s.increments <+: t.increments) :
    s.increments = t.increments := by
  have hle := h.length_le
  by_cases hlt : s.increments.length < t.increments.length
  · have hs := t.sum_take_increments_nonneg hlt
    rw [← List.prefix_iff_eq_take.mp h, s.sum_increments] at hs
    omega
  · have heq : s.increments.length = t.increments.length := by omega
    rw [List.prefix_iff_eq_take.mp h, heq, List.take_length]

private theorem block_eq_fringe {t s : PlaneTree} {u v r : List ℤ}
    (h : t.increments ++ r = u ++ s.increments ++ v) (hu : u.length < t.increments.length) :
    ∃ z, t.increments = u ++ s.increments ++ z := by
  have hidx : u.length < t.vertices.length := by simpa using hu
  obtain ⟨f, hf⟩ := (t.mem_vertices_iff _).mp (List.getElem_mem hidx)
  have hfp := PlaneTree.increments_fringe_prefix (List.getElem?_eq_getElem hidx) hf
  have hsp : s.increments <+: t.increments.drop u.length ++ r := by
    rw [← List.drop_append_of_le_length hu.le, h, List.append_assoc, List.drop_left]
    exact List.prefix_append _ _
  have hfbig : f.increments <+: t.increments.drop u.length ++ r :=
    hfp.trans (List.prefix_append _ _)
  have hs : s.increments = f.increments := by
    rcases le_total s.increments.length f.increments.length with hle | hle
    · apply increments_eq_of_prefix
      rw [List.prefix_iff_eq_take.mp hfbig, List.prefix_iff_eq_take.mp hsp]
      exact List.take_isPrefix_take.mpr (Or.inl hle)
    · symm
      apply increments_eq_of_prefix
      rw [List.prefix_iff_eq_take.mp hsp, List.prefix_iff_eq_take.mp hfbig]
      exact List.take_isPrefix_take.mpr (Or.inl hle)
  have hu' : u = t.increments.take u.length := by
    have hup : u <+: t.increments ++ r :=
      ⟨s.increments ++ v, by simpa [List.append_assoc] using h.symm⟩
    exact (List.prefix_iff_eq_take.mp hup).trans (List.take_append_of_le_length hu.le)
  obtain ⟨z, hz⟩ := hs.symm ▸ hfp
  refine ⟨z, ?_⟩
  calc
    t.increments = t.increments.take u.length ++ t.increments.drop u.length :=
      (List.take_append_drop _ _).symm
    _ = u ++ s.increments ++ z := by rw [← hz, ← hu', List.append_assoc]

private def shift (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (k + p.1, k + p.2)

private theorem leafIntervals_append (t : PlaneTree) (w : List ℤ) :
    leafIntervals (t.increments ++ w) =
      leafIntervals t.increments ∪ shift (t.increments.count (-1)) '' leafIntervals w := by
  ext p
  constructor
  · rintro ⟨u, s, v, h, rfl⟩
    by_cases hu : u.length < t.increments.length
    · obtain ⟨z, hz⟩ := block_eq_fringe h hu
      exact Or.inl ⟨u, s, z, hz, rfl⟩
    · have hup : t.increments <+: u := by
        apply List.isPrefix_append_of_length (l₃ := s.increments ++ v) (by omega) |>.mp
        rw [← List.append_assoc, ← h]
        exact List.prefix_append _ _
      obtain ⟨u', rfl⟩ := hup
      have hw : w = u' ++ s.increments ++ v := by
        apply List.append_cancel_left (as := t.increments)
        simpa only [List.append_assoc] using h
      refine Or.inr ⟨_, ⟨u', s, v, hw, rfl⟩, ?_⟩
      simp [shift, add_assoc]
  · rintro (⟨u, s, v, h, rfl⟩ | ⟨q, ⟨u, s, v, h, rfl⟩, rfl⟩)
    · exact ⟨u, s, v ++ w, by rw [h, List.append_assoc], rfl⟩
    · exact ⟨t.increments ++ u, s, v, by rw [h]; simp only [List.append_assoc],
        by simp [shift, add_assoc]⟩

private theorem leafIntervals_node_cons (t : PlaneTree) (ts : List PlaneTree) :
    leafIntervals (node (t :: ts)).increments =
      insert (0, (node (t :: ts)).increments.count (-1))
        (leafIntervals (((t :: ts).map increments).flatten)) := by
  ext p
  constructor
  · rintro ⟨u, s, v, h, rfl⟩
    cases u with
    | nil =>
      have hs : s.increments = (node (t :: ts)).increments :=
        increments_eq_of_prefix ⟨v, by simpa using h.symm⟩
      exact Or.inl (by simp [hs])
    | cons a u =>
      rw [increments_node] at h
      simp only [List.cons_append, List.cons.injEq] at h
      have ha : a ≠ -1 := by
        have hh := h.1
        simp only [List.length_cons, Int.natCast_add] at hh
        omega
      exact Or.inr ⟨u, s, v, h.2, by simp [ha]⟩
  · rintro (rfl | ⟨u, s, v, h, rfl⟩)
    · exact ⟨[], node (t :: ts), [], by simp, by simp⟩
    · let a : ℤ := ((t :: ts).length : ℤ) - 1
      have ha : a ≠ -1 := by simp [a]
      exact ⟨a :: u, s, v, by rw [increments_node, h]; rfl, by simp [ha]⟩

private def forestWord (ts : List PlaneTree) : List ℤ := (ts.map increments).flatten

private theorem count_node_cons (t : PlaneTree) (ts : List PlaneTree) :
    (node (t :: ts)).increments.count (-1) = (forestWord (t :: ts)).count (-1) := by
  have h : ((t :: ts).length : ℤ) - 1 ≠ -1 := by simp
  simp only [increments_node, List.count_cons, beq_iff_eq, h, ite_false,
    Nat.add_zero, forestWord]

public theorem root_interval (s : PlaneTree) :
    (0, s.increments.count (-1)) ∈ leafIntervals s.increments :=
  ⟨[], s, [], by simp, by simp⟩

private theorem no_full_span_forest {t s : PlaneTree} {ts : List PlaneTree} :
    (0, (forestWord (t :: s :: ts)).count (-1)) ∉ leafIntervals (forestWord (t :: s :: ts)) := by
  intro h
  change (0, (t.increments ++ (s.increments ++ forestWord ts)).count (-1)) ∈
    leafIntervals (t.increments ++ (s.increments ++ forestWord ts)) at h
  rw [leafIntervals_append] at h
  rcases h with h | ⟨q, _, hq⟩
  · have hb := (interval_bounds h).2
    have hpos := leafCount_pos s
    simp only [List.count_append] at hb
    omega
  · have hpos := leafCount_pos t
    have he := congrArg Prod.fst hq
    change t.increments.count (-1) + q.1 = 0 at he
    omega

private theorem first_width_le {s : PlaneTree} {ss : List PlaneTree} {b : ℕ}
    (h : (0, b) ∈ leafIntervals (forestWord (s :: ss))) :
    b ≤ s.increments.count (-1) := by
  change (0, b) ∈ leafIntervals (s.increments ++ forestWord ss) at h
  rw [leafIntervals_append] at h
  rcases h with h | ⟨q, _, hq⟩
  · exact (interval_bounds h).2
  · have hpos := leafCount_pos s
    have he := congrArg Prod.fst hq
    change s.increments.count (-1) + q.1 = 0 at he
    omega

private theorem split_forest_intervals {t s : PlaneTree} {ts ss : List PlaneTree}
    (h : leafIntervals (forestWord (t :: ts)) = leafIntervals (forestWord (s :: ss))) :
    t.increments.count (-1) = s.increments.count (-1) ∧
      leafIntervals t.increments = leafIntervals s.increments ∧
      leafIntervals (forestWord ts) = leafIntervals (forestWord ss) := by
  have hwidth : t.increments.count (-1) = s.increments.count (-1) := by
    apply le_antisymm
    · apply first_width_le (ss := ss)
      rw [← h]
      change _ ∈ leafIntervals (t.increments ++ forestWord ts)
      rw [leafIntervals_append]
      exact Or.inl (root_interval t)
    · apply first_width_le (ss := ts)
      rw [h]
      change _ ∈ leafIntervals (s.increments ++ forestWord ss)
      rw [leafIntervals_append]
      exact Or.inl (root_interval s)
  change leafIntervals (t.increments ++ forestWord ts) =
    leafIntervals (s.increments ++ forestWord ss) at h
  rw [leafIntervals_append, leafIntervals_append, hwidth] at h
  refine ⟨hwidth, ?_, ?_⟩
  · have transport {x y u v : List ℤ} {k : ℕ}
        (hx : x.count (-1) = k)
        (he : leafIntervals x ∪ shift k '' leafIntervals u =
          leafIntervals y ∪ shift k '' leafIntervals v) :
        leafIntervals x ⊆ leafIntervals y := by
      intro p hp
      have hmem : p ∈ leafIntervals y ∪ shift k '' leafIntervals v := he ▸ Or.inl hp
      rcases hmem with hm | ⟨q, _, hq⟩
      · exact hm
      · have hb := interval_bounds hp
        have hcoord := congrArg Prod.fst hq
        change k + q.1 = p.1 at hcoord
        omega
    exact Set.Subset.antisymm (transport hwidth h) (transport rfl h.symm)
  · have transport {x y u v : List ℤ} {k : ℕ}
        (hy : y.count (-1) = k)
        (he : leafIntervals x ∪ shift k '' leafIntervals u =
          leafIntervals y ∪ shift k '' leafIntervals v) :
        leafIntervals u ⊆ leafIntervals v := by
      intro p hp
      have hmem : shift k p ∈ leafIntervals y ∪ shift k '' leafIntervals v :=
        he ▸ Or.inr ⟨p, hp, rfl⟩
      rcases hmem with hm | ⟨q, hq, heq⟩
      · have hb := interval_bounds hm
        change k + p.1 < k + p.2 ∧ k + p.2 ≤ y.count (-1) at hb
        omega
      · have hqp : q = p := by
          apply Prod.ext
          · have hf := congrArg Prod.fst heq
            change k + q.1 = k + p.1 at hf
            omega
          · have hs := congrArg Prod.snd heq
            change k + q.2 = k + p.2 at hs
            omega
        exact hqp ▸ hq
    exact Set.Subset.antisymm (transport rfl h) (transport hwidth h.symm)

private theorem forest_eq_of_intervals (ts ss : List PlaneTree)
    (ht : 0 ∉ forestWord ts) (hs : 0 ∉ forestWord ss)
    (he : leafIntervals (forestWord ts) = leafIntervals (forestWord ss)) : ts = ss := by
  generalize hn : (forestWord ts).length = n
  induction n using Nat.strong_induction_on generalizing ts ss with
  | h n ih =>
    have empty {f : List PlaneTree} (he : leafIntervals (forestWord f) = leafIntervals []) :
        f = [] := by
      cases f with
      | nil => rfl
      | cons t ts =>
        have hm : (0, t.increments.count (-1)) ∈ leafIntervals (forestWord (t :: ts)) := by
          change _ ∈ leafIntervals (t.increments ++ forestWord ts)
          rw [leafIntervals_append]
          exact Or.inl (root_interval t)
        have hb := (interval_bounds (he ▸ hm)).2
        have hpos := leafCount_pos t
        simp only [List.count_nil] at hb
        omega
    cases ts with
    | nil => exact (empty he.symm).symm
    | cons t ts =>
      cases ss with
      | nil => exact empty he
      | cons s ss =>
        have ht' : 0 ∉ t.increments ∧ 0 ∉ forestWord ts := by
          simpa [forestWord] using ht
        have hs' : 0 ∉ s.increments ∧ 0 ∉ forestWord ss := by
          simpa [forestWord] using hs
        obtain ⟨hw, hhead, htail⟩ := split_forest_intervals he
        have hlen : t.increments.length + (forestWord ts).length = n := by
          simpa only [forestWord, List.map_cons, List.flatten_cons, List.length_append] using hn
        have hpos : 0 < t.increments.length := by simpa using t.size_pos
        congr 1
        · cases t with
          | node cs =>
            cases s with
            | node ds =>
              have noUnary {xs : List PlaneTree} (h : 0 ∉ (node xs).increments) :
                  xs = [] ∨ ∃ a b ys, xs = a :: b :: ys := by
                cases xs with
                | nil => exact Or.inl rfl
                | cons a xs =>
                  cases xs with
                  | nil => simp [increments_node] at h
                  | cons b ys => exact Or.inr ⟨a, b, ys, rfl⟩
              rcases noUnary ht'.1 with rfl | ⟨a, b, cs, rfl⟩ <;>
                rcases noUnary hs'.1 with rfl | ⟨c, d, ds, rfl⟩
              · rfl
              · have hc := leafCount_pos c
                have hd := leafCount_pos d
                rw [show (node []).increments.count (-1) = 1 by decide, count_node_cons] at hw
                simp only [forestWord, List.map_cons, List.flatten_cons, List.count_append] at hw
                omega
              · have ha := leafCount_pos a
                have hb := leafCount_pos b
                rw [count_node_cons, show (node []).increments.count (-1) = 1 by decide] at hw
                simp only [forestWord, List.map_cons, List.flatten_cons, List.count_append] at hw
                omega
              · rw [leafIntervals_node_cons, leafIntervals_node_cons, hw] at hhead
                have hchildren : leafIntervals (forestWord (a :: b :: cs)) =
                    leafIntervals (forestWord (c :: d :: ds)) := by
                  have hn₁ : (0, (node (c :: d :: ds)).increments.count (-1)) ∉
                      leafIntervals (forestWord (a :: b :: cs)) := by
                    rw [← hw, count_node_cons]
                    exact no_full_span_forest
                  have hn₂ : (0, (node (c :: d :: ds)).increments.count (-1)) ∉
                      leafIntervals (forestWord (c :: d :: ds)) := by
                    rw [count_node_cons]
                    exact no_full_span_forest
                  ext p
                  by_cases hp : p = (0, (node (c :: d :: ds)).increments.count (-1))
                  · rw [hp]
                    exact iff_of_false hn₁ hn₂
                  · have hh := Set.ext_iff.mp hhead p
                    simpa only [forestWord, Set.mem_insert_iff, hp, false_or] using hh
                have hl : (forestWord (a :: b :: cs)).length + 1 =
                    (node (a :: b :: cs)).increments.length := by simp [forestWord]
                congr 1
                have hno (xs : List PlaneTree) (h : 0 ∉ (node xs).increments) :
                    0 ∉ forestWord xs := by
                  intro hm
                  exact h (by rw [increments_node]; exact List.mem_cons_of_mem _ hm)
                exact ih _ (by omega) _ _ (hno _ ht'.1) (hno _ hs'.1) hchildren rfl
        · exact ih _ (by omega) _ _ ht'.2 hs'.2 htail rfl

/-- A plane tree without unary vertices is determined by its leaf intervals. -/
public theorem tree_eq_of_leafIntervals {t s : PlaneTree}
    (ht : 0 ∉ t.increments) (hs : 0 ∉ s.increments)
    (he : leafIntervals t.increments = leafIntervals s.increments) : t = s := by
  have h := forest_eq_of_intervals [t] [s] (by simpa [forestWord] using ht)
    (by simpa [forestWord] using hs) (by simpa [forestWord] using he)
  exact List.cons.inj h |>.1

private def restrict (P : Set (ℕ × ℕ)) (a b : ℕ) : Set (ℕ × ℕ) :=
  {p | p ∈ P ∧ a ≤ p.1 ∧ p.2 ≤ b}

private theorem forest_append (ts ss : List PlaneTree) :
    forestWord (ts ++ ss) = forestWord ts ++ forestWord ss := by
  rw [forestWord, List.map_append, List.flatten_append]
  rfl

private theorem leafIntervals_forest_append (ts : List PlaneTree) (w : List ℤ) :
    leafIntervals (forestWord ts ++ w) =
      leafIntervals (forestWord ts) ∪ shift ((forestWord ts).count (-1)) '' leafIntervals w := by
  induction ts with
  | nil =>
    have hnil : leafIntervals [] = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hb := interval_bounds hp
      simp only [List.count_nil] at hb
      omega
    have hz : shift 0 = id := by
      funext p
      exact Prod.ext (by simp [shift]) (by simp [shift])
    simp [forestWord, hnil, hz]
  | cons t ts ih =>
    change leafIntervals ((t.increments ++ forestWord ts) ++ w) = _
    rw [List.append_assoc, leafIntervals_append, ih]
    change _ = leafIntervals (t.increments ++ forestWord ts) ∪
      shift ((t.increments ++ forestWord ts).count (-1)) '' leafIntervals w
    rw [leafIntervals_append, Set.image_union, Set.image_image, ← Set.union_assoc,
      List.count_append]
    congr 2
    funext p
    simp only [shift, add_assoc]

private theorem noUnary_node (ts : List PlaneTree) (hsize : 2 ≤ ts.length)
    (hno : 0 ∉ forestWord ts) : 0 ∉ (node ts).increments := by
  rw [increments_node, List.mem_cons]
  exact fun h => h.elim (by omega) hno

private theorem exists_forest_of_intervals (P : Set (ℕ × ℕ)) (a b : ℕ) (hab : a ≤ b)
    (hpos : ∀ p ∈ P, p.1 < p.2)
    (hunit : ∀ i, a ≤ i → i < b → (i, i + 1) ∈ P)
    (hcross : ∀ x y z w : ℕ, x < y → y < z → z < w → (x, z) ∈ P → (y, w) ∉ P) :
    ∃ ts : List PlaneTree, 0 ∉ forestWord ts ∧ (forestWord ts).count (-1) = b - a ∧
      shift a '' leafIntervals (forestWord ts) = restrict P a b := by
  classical
  generalize hn : b - a = n
  induction n using Nat.strong_induction_on generalizing a b P with
  | h n ih =>
    have combine (Q : Set (ℕ × ℕ)) (hQ : Q ⊆ P)
        (hq : ∀ i, a ≤ i → i < b → (i, i + 1) ∈ Q)
        (hab' : a < b) (hroot : (a, b) ∉ Q) :
        ∃ ts : List PlaneTree, 0 ∉ forestWord ts ∧ (forestWord ts).count (-1) = b - a ∧
          shift a '' leafIntervals (forestWord ts) = restrict Q a b ∧ 2 ≤ ts.length := by
      let c := Nat.findGreatest (fun k => (a, k) ∈ Q) b
      have hcb := Nat.findGreatest_le (P := fun k => (a, k) ∈ Q) b
      have hqc : (a, c) ∈ Q := Nat.findGreatest_spec (P := fun k => (a, k) ∈ Q)
        (by omega : a + 1 ≤ b) (hq a le_rfl hab')
      have hac : a < c := hpos _ (hQ hqc)
      have hc : c < b := lt_of_le_of_ne hcb (fun he => hroot (he ▸ hqc))
      have hsep : restrict Q a b = restrict Q a c ∪ restrict Q c b := by
        ext p
        obtain ⟨x, y⟩ := p
        change ((x, y) ∈ Q ∧ a ≤ x ∧ y ≤ b) ↔
          ((x, y) ∈ Q ∧ a ≤ x ∧ y ≤ c) ∨ ((x, y) ∈ Q ∧ c ≤ x ∧ y ≤ b)
        constructor
        · rintro ⟨hm, hx, hy⟩
          by_cases hxy : y ≤ c
          · exact Or.inl ⟨hm, hx, hxy⟩
          by_cases hxc : c ≤ x
          · exact Or.inr ⟨hm, hxc, hy⟩
          by_cases hax : a = x
          · subst x
            exact (hxy (Nat.le_findGreatest hy hm)).elim
          exact (hcross a x c y (by omega) (by omega) (by omega) (hQ hqc) (hQ hm)).elim
        · rintro (⟨hm, hx, hy⟩ | ⟨hm, hx, hy⟩) <;> exact ⟨hm, by omega, by omega⟩
      have hp (p : ℕ × ℕ) (hp : p ∈ Q) : p.1 < p.2 := hpos p (hQ hp)
      have hncr (x y z w : ℕ) (hxy : x < y) (hyz : y < z) (hzw : z < w)
          (he : (x, z) ∈ Q) (hf : (y, w) ∈ Q) : False :=
        hcross x y z w hxy hyz hzw (hQ he) (hQ hf)
      obtain ⟨ts, ht, hst, hts⟩ := ih (c - a) (by omega) Q a c hac.le hp
        (fun i hi hj => hq i hi (by omega)) hncr rfl
      obtain ⟨ss, hs, hss, hse⟩ := ih (b - c) (by omega) Q c b hc.le hp
        (fun i hi hj => hq i (by omega) hj) hncr rfl
      have htn : ts ≠ [] := by
        rintro rfl
        simp [forestWord] at hst
        omega
      have hsn : ss ≠ [] := by
        rintro rfl
        simp [forestWord] at hss
        omega
      refine ⟨ts ++ ss, ?_, ?_, ?_, ?_⟩
      · rw [forest_append, List.mem_append]
        exact not_or.mpr ⟨ht, hs⟩
      · rw [forest_append, List.count_append, hst, hss]
        omega
      · rw [forest_append, leafIntervals_forest_append, Set.image_union, Set.image_image,
          hts, hst, hsep, ← hse]
        have he : (fun p => shift a (shift (c - a) p)) = shift c := by
          funext p
          have hc' : a + (c - a) = c := by omega
          simp only [shift, ← add_assoc, hc']
        rw [he]
      · have hl := List.length_pos_iff.mpr htn
        have hr := List.length_pos_iff.mpr hsn
        simp only [List.length_append]
        omega
    rw [← hn]
    rcases eq_or_lt_of_le hab with rfl | hab'
    · refine ⟨[], by simp [forestWord], by simp [forestWord], ?_⟩
      ext p
      constructor
      · rintro ⟨q, hq, _⟩
        have hb := interval_bounds hq
        change q.1 < q.2 ∧ q.2 ≤ 0 at hb
        omega
      · intro hp
        have hp' := hpos _ hp.1
        have hl := hp.2.1
        have hr := hp.2.2
        omega
    · by_cases hroot : (a, b) ∈ P
      · by_cases hu : b = a + 1
        · refine ⟨[PlaneTree.leaf], by decide, by change 1 = b - a; omega, ?_⟩
          ext p
          change p ∈ shift a '' leafIntervals PlaneTree.leaf.increments ↔
            p ∈ restrict P a b
          constructor
          · rintro ⟨q, hq, rfl⟩
            have ⟨hql, hqr⟩ := interval_bounds hq
            change q.2 ≤ 1 at hqr
            have he : q = (0, 1) := Prod.ext (by omega) (by omega)
            rw [he]
            exact ⟨by simpa [shift, hu] using hroot, by simp [shift], by simp [shift, hu]⟩
          · intro hp
            have hb := hpos _ hp.1
            have hl := hp.2.1
            have hr := hp.2.2
            have he : p = (a, b) := Prod.ext (by omega) (by omega)
            exact ⟨(0, 1), root_interval PlaneTree.leaf, by rw [he]; simp [shift, hu]⟩
        · let Q := P \ {(a, b)}
          have hq (i : ℕ) (hi : a ≤ i) (hj : i < b) : (i, i + 1) ∈ Q := by
            refine ⟨hunit i hi hj, ?_⟩
            intro he
            have he' := Set.mem_singleton_iff.mp he
            have he₁ := congrArg Prod.fst he'
            have he₂ := congrArg Prod.snd he'
            exact hu (by simp_all)
          obtain ⟨ts, ht, hc, he, hsize⟩ := combine Q Set.sdiff_subset hq hab' (by simp [Q])
          have hcons : ∃ t ss, ts = t :: ss := by
            cases ts with
            | nil => simp at hsize
            | cons t ss => exact ⟨t, ss, rfl⟩
          obtain ⟨t, ss, rfl⟩ := hcons
          refine ⟨[node (t :: ss)], ?_, ?_, ?_⟩
          · change 0 ∉ (node (t :: ss)).increments ++ []
            simpa only [List.append_nil] using noUnary_node _ hsize ht
          · change ((node (t :: ss)).increments ++ []).count (-1) = b - a
            simpa only [List.append_nil, count_node_cons] using hc
          · change shift a '' leafIntervals ((node (t :: ss)).increments ++ []) = _
            rw [List.append_nil, leafIntervals_node_cons, Set.image_insert_eq, count_node_cons, hc]
            change insert (shift a (0, b - a))
              (shift a '' leafIntervals (forestWord (t :: ss))) = _
            rw [he]
            have hshift : shift a (0, b - a) = (a, b) := Prod.ext (by simp [shift])
              (by change a + (b - a) = b; omega)
            rw [hshift]
            ext p
            change p = (a, b) ∨ (p ∈ P ∧ p ≠ (a, b)) ∧ a ≤ p.1 ∧ p.2 ≤ b ↔
              p ∈ P ∧ a ≤ p.1 ∧ p.2 ≤ b
            constructor
            · rintro (rfl | ⟨⟨hp, _⟩, hl, hr⟩)
              · exact ⟨hroot, le_rfl, le_rfl⟩
              · exact ⟨hp, hl, hr⟩
            · intro hp
              by_cases h : p = (a, b)
              · exact Or.inl h
              · exact Or.inr ⟨⟨hp.1, h⟩, hp.2⟩
      · obtain ⟨ts, hno, hcount, he, _⟩ := combine P Subset.rfl hunit hab' hroot
        exact ⟨ts, hno, hcount, he⟩

/-- An alternating-free interval family with all unit intervals and its full span is realized by
the leaf intervals of a tree without unary vertices. -/
public theorem exists_tree_of_leafIntervals (P : Set (ℕ × ℕ)) {n : ℕ} (hn : 0 < n)
    (hpos : ∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ n)
    (hunit : ∀ i < n, (i, i + 1) ∈ P) (hroot : (0, n) ∈ P)
    (hcross : ∀ x y z w : ℕ, x < y → y < z → z < w → (x, z) ∈ P → (y, w) ∉ P) :
    ∃ t : PlaneTree, 0 ∉ t.increments ∧ t.increments.count (-1) = n ∧
      leafIntervals t.increments = P := by
  obtain ⟨ts, hno, hcount, he⟩ := exists_forest_of_intervals P 0 n (by omega)
    (fun p hp => (hpos p hp).1) (fun i _ hi => hunit i hi) hcross
  have hre : restrict P 0 n = P := by
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_le _, (hpos p h).2⟩⟩
  have hshift : shift 0 = id := by
    funext p
    exact Prod.ext (by simp [shift]) (by simp [shift])
  rw [hre, hshift, Set.image_id] at he
  rw [Nat.sub_zero] at hcount
  cases ts with
  | nil =>
    change 0 = n at hcount
    omega
  | cons t ts =>
    cases ts with
    | nil => exact ⟨t, by simpa [forestWord] using hno, by simpa [forestWord] using hcount,
        by simpa [forestWord] using he⟩
    | cons s ts =>
      exact (no_full_span_forest (t := t) (s := s) (ts := ts)
        (by rw [hcount, he]; exact hroot)).elim

/-- Each individual leaf contributes its unit interval. -/
public theorem unit_interval {w : List ℤ} {i : ℕ} (hi : i < w.count (-1)) :
    (i, i + 1) ∈ leafIntervals w := by
  have occurrence (w : List ℤ) (i : ℕ) (hi : i < w.count (-1)) :
      ∃ u v, w = u ++ [-1] ++ v ∧ u.count (-1) = i := by
    induction w generalizing i with
    | nil => simp at hi
    | cons k w ih =>
      by_cases hk : k = -1
      · subst k
        cases i with
        | zero => exact ⟨[], w, rfl, rfl⟩
        | succ i =>
          rw [List.count_cons_self] at hi
          obtain ⟨u, v, h, he⟩ := ih i (by omega)
          exact ⟨-1 :: u, v, by rw [List.cons_append, List.cons_append, ← h],
            by rw [List.count_cons_self, he]⟩
      · rw [List.count_cons_of_ne hk] at hi
        obtain ⟨u, v, h, he⟩ := ih i hi
        exact ⟨k :: u, v, by rw [List.cons_append, List.cons_append, ← h],
          by rw [List.count_cons_of_ne hk, he]⟩
  obtain ⟨u, v, h, he⟩ := occurrence w i hi
  exact ⟨u, PlaneTree.leaf, v, h, by rw [he]; rfl⟩

private def Within (p q : ℕ × ℕ) : Prop := p.1 ≤ q.1 ∧ q.2 ≤ p.2

private def maxima (P : Set (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  {p | p ∈ P ∧ ∀ q ∈ P, Within q p → q = p}

/-- Maximal proper edge intervals contained in the given parent interval. -/
public def intervalChildren (P : Set (ℕ × ℕ)) (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  maxima {q | q ∈ P ∧ q ≠ p ∧ Within p q}

/-- Membership characterizes a proper subinterval with no intermediate edge interval. -/
public theorem mem_intervalChildren_iff {P : Set (ℕ × ℕ)} {p q : ℕ × ℕ} :
    q ∈ intervalChildren P p ↔ q ∈ P ∧ q ≠ p ∧ p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧
      ∀ r ∈ P, r ≠ p → p.1 ≤ r.1 → r.2 ≤ p.2 →
        r.1 ≤ q.1 → q.2 ≤ r.2 → r = q := by
  constructor
  · rintro ⟨⟨h, hn, hl, hr⟩, hm⟩
    refine ⟨h, hn, hl, hr, ?_⟩
    intro r hp hne h₁ h₂ h₃ h₄
    exact hm r ⟨hp, hne, h₁, h₂⟩ ⟨h₃, h₄⟩
  · rintro ⟨h, hn, hl, hr, hm⟩
    exact ⟨⟨h, hn, hl, hr⟩, fun r ⟨hp, hne, h₁, h₂⟩ ⟨h₃, h₄⟩ =>
      hm r hp hne h₁ h₂ h₃ h₄⟩

private theorem finite_leafIntervals (w : List ℤ) : (leafIntervals w).Finite := by
  let f (p : Fin (w.count (-1) + 1) × Fin (w.count (-1) + 1)) : ℕ × ℕ :=
    (p.1.val, p.2.val)
  apply (Set.finite_range f).subset
  intro p hp
  have ⟨hl, hr⟩ := interval_bounds hp
  exact ⟨(⟨p.1, by omega⟩, ⟨p.2, by omega⟩), Prod.eta _⟩

private theorem shift_injective (c : ℕ) : Function.Injective (shift c) := by
  intro p q h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    exact Nat.add_left_cancel he
  · have he := congrArg Prod.snd h
    exact Nat.add_left_cancel he

private theorem within_shift {c : ℕ} {p q : ℕ × ℕ} :
    Within (shift c p) (shift c q) ↔ Within p q := by
  simp only [Within, shift, Nat.add_le_add_iff_left]

private theorem maxima_union {P Q : Set (ℕ × ℕ)}
    (hsep : ∀ p ∈ P, ∀ q ∈ Q, ¬Within p q ∧ ¬Within q p) :
    maxima (P ∪ Q) = maxima P ∪ maxima Q := by
  ext x
  constructor
  · intro hx
    rcases hx.1 with hp | hq
    · exact Or.inl ⟨hp, fun p h hm => hx.2 p (Or.inl h) hm⟩
    · exact Or.inr ⟨hq, fun q h hm => hx.2 q (Or.inr h) hm⟩
  · rintro (⟨hp, hmax⟩ | ⟨hq, hmax⟩)
    · refine ⟨Or.inl hp, ?_⟩
      rintro y (h | h) hw
      · exact hmax y h hw
      · exact ((hsep x hp y h).2 hw).elim
    · refine ⟨Or.inr hq, ?_⟩
      rintro y (h | h) hw
      · exact ((hsep y h x hq).1 hw).elim
      · exact hmax y h hw

private theorem maxima_shift (P : Set (ℕ × ℕ)) (c : ℕ) :
    maxima (shift c '' P) = shift c '' maxima P := by
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hmax⟩
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    intro z hz hw
    exact shift_injective c (hmax _ ⟨z, hz, rfl⟩ (within_shift.mpr hw))
  · rintro ⟨q, ⟨hq, hqmax⟩, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ hw
    exact congrArg (shift c) (hqmax p hp (within_shift.mp hw))

private theorem children_shift (P : Set (ℕ × ℕ)) (c : ℕ) (p : ℕ × ℕ) :
    intervalChildren (shift c '' P) (shift c p) = shift c '' intervalChildren P p := by
  unfold intervalChildren
  rw [← maxima_shift]
  congr 1
  ext q
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hne, hw⟩
    exact ⟨x, ⟨hx, fun h => hne (congrArg (shift c) h), within_shift.mp hw⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hne, hw⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, fun h => hne (shift_injective c h), within_shift.mpr hw⟩

private theorem children_union {P Q : Set (ℕ × ℕ)} {p : ℕ × ℕ}
    (hsep : ∀ q ∈ Q, ¬Within p q) :
    intervalChildren (P ∪ Q) p = intervalChildren P p := by
  unfold intervalChildren
  congr 1
  ext x
  exact ⟨fun ⟨hx, hn, hw⟩ => ⟨hx.resolve_right (fun h => hsep x h hw), hn, hw⟩,
    fun ⟨hx, hn, hw⟩ => ⟨Or.inl hx, hn, hw⟩⟩

private theorem intervals_separated (t : PlaneTree) (w : List ℤ) :
    ∀ p ∈ leafIntervals t.increments,
      ∀ q ∈ shift (t.increments.count (-1)) '' leafIntervals w,
        ¬Within p q ∧ ¬Within q p := by
  rintro p hp _ ⟨q, hq, rfl⟩
  obtain ⟨hp1, hp2⟩ := interval_bounds hp
  obtain ⟨hq1, _⟩ := interval_bounds hq
  simp only [Within, shift, not_and]
  constructor <;> intro h <;> omega

private theorem maxima_tree (t : PlaneTree) :
    maxima (leafIntervals t.increments) = {(0, t.increments.count (-1))} := by
  ext p
  constructor
  · intro hp
    exact Set.mem_singleton_iff.mpr (hp.2 _ (root_interval t)
      ⟨Nat.zero_le _, (interval_bounds hp.1).2⟩).symm
  · rintro rfl
    refine ⟨root_interval t, fun q hq hw => ?_⟩
    have hl := hw.1
    have hr := hw.2
    have hb := (interval_bounds hq).2
    exact Prod.ext (by omega) (by omega)

private theorem maxima_forest_count (ts : List PlaneTree) :
    (maxima (leafIntervals (forestWord ts))).ncard = ts.length := by
  induction ts with
  | nil =>
    have hempty : maxima (leafIntervals (forestWord [])) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hb := interval_bounds hp.1
      change p.1 < p.2 ∧ p.2 ≤ 0 at hb
      omega
    simp [hempty]
  | cons t ts ih =>
    change (maxima (leafIntervals (t.increments ++ forestWord ts))).ncard = _
    rw [leafIntervals_append, maxima_union (intervals_separated t _),
        maxima_tree, maxima_shift, Set.ncard_union_eq ?_ ?_ ?_, Set.ncard_singleton,
        Set.ncard_image_of_injective _ (shift_injective _), ih]
    · simp [Nat.add_comm]
    · apply Set.disjoint_left.mpr
      intro p hp hq
      have hpm : p ∈ leafIntervals t.increments :=
        (Set.mem_singleton_iff.mp hp).symm ▸ root_interval t
      exact (intervals_separated t _ p hpm p
        (Set.image_mono (fun _ h => h.1) hq)).1 ⟨le_rfl, le_rfl⟩
    · exact Set.finite_singleton _
    · exact (finite_leafIntervals _ |>.subset fun _ h => h.1).image _

private def intervalDegreeFibre (P : Set (ℕ × ℕ)) (k : ℕ) : Set (ℕ × ℕ) :=
  {p | p ∈ P ∧ (intervalChildren P p).ncard = k}

private theorem intervalDegreeFibre_forest_count (ts : List PlaneTree) (k : ℕ)
    (ih : ∀ t ∈ ts, (intervalDegreeFibre (leafIntervals t.increments) k).ncard =
      (t.degrees.count k)) :
    (intervalDegreeFibre (leafIntervals (forestWord ts)) k).ncard =
      (((ts.map degrees).flatten).count k) := by
  induction ts with
  | nil =>
    have hempty : intervalDegreeFibre (leafIntervals (forestWord [])) k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hb := interval_bounds hp.1
      change p.1 < p.2 ∧ p.2 ≤ 0 at hb
      omega
    simp [hempty]
  | cons t ts ihl =>
    let c := t.increments.count (-1)
    let P := leafIntervals t.increments
    let Q := leafIntervals (forestWord ts)
    have hsep := intervals_separated t (forestWord ts)
    have he : intervalDegreeFibre (P ∪ shift c '' Q) k =
        intervalDegreeFibre P k ∪ shift c '' intervalDegreeFibre Q k := by
      ext p
      have hP (hp : p ∈ P) :
          intervalChildren (P ∪ shift c '' Q) p = intervalChildren P p :=
        children_union (fun q hq => (hsep p hp q hq).1)
      have hQ (q : ℕ × ℕ) (hq : q ∈ Q) :
          (intervalChildren (P ∪ shift c '' Q) (shift c q)).ncard =
            (intervalChildren Q q).ncard := by
        rw [Set.union_comm, children_union
          (fun r hr => (hsep r hr (shift c q) ⟨q, hq, rfl⟩).2),
          children_shift, Set.ncard_image_of_injective _ (shift_injective _)]
      constructor
      · rintro ⟨(hp | ⟨q, hq, rfl⟩), hcount⟩
        · exact Or.inl ⟨hp, (congrArg Set.ncard (hP hp)).symm.trans hcount⟩
        · exact Or.inr ⟨q, ⟨hq, (hQ q hq).symm.trans hcount⟩, rfl⟩
      · rintro (⟨hp, hk⟩ | ⟨q, ⟨hq, hk⟩, rfl⟩)
        · exact ⟨Or.inl hp, (congrArg Set.ncard (hP hp)).trans hk⟩
        · exact ⟨Or.inr ⟨q, hq, rfl⟩, (hQ q hq).trans hk⟩
    change (intervalDegreeFibre (leafIntervals (t.increments ++ forestWord ts)) k).ncard = _
    rw [leafIntervals_append]
    change (intervalDegreeFibre (P ∪ shift c '' Q) k).ncard = _
    rw [he, Set.ncard_union_eq ?_ ?_ ?_, Set.ncard_image_of_injective _ (shift_injective _),
      ih t (by simp), ihl (fun s hs => ih s (List.mem_cons_of_mem _ hs))]
    · simp
    · apply Set.disjoint_left.mpr
      rintro p hp ⟨q, hq, rfl⟩
      exact (hsep _ hp.1 _ ⟨q, hq.1, rfl⟩).1 ⟨le_rfl, le_rfl⟩
    · exact (finite_leafIntervals _).subset fun _ h => h.1
    · exact ((finite_leafIntervals _).subset (fun _ h => h.1)).image _

/-- The number of spans with a given number of children recovers the corresponding
degree count of the plane tree. -/
public theorem intervalDegreeFibre_tree_count (t : PlaneTree) (k : ℕ)
    (ht : 0 ∉ t.increments) :
    {p | p ∈ leafIntervals t.increments ∧
      (intervalChildren (leafIntervals t.increments) p).ncard = k}.ncard =
        t.degrees.count k := by
  change (intervalDegreeFibre (leafIntervals t.increments) k).ncard = _
  induction t with
  | node ts ih =>
    cases ts with
    | nil =>
      have he : leafIntervals (node []).increments = {(0, 1)} := by
        ext p
        constructor
        · intro hp
          obtain ⟨hl, hr⟩ := interval_bounds hp
          change p.2 ≤ 1 at hr
          exact Set.mem_singleton_iff.mpr (Prod.ext (by omega) (by omega))
        · rintro rfl
          exact root_interval (node [])
      have hc : intervalChildren {(0, 1)} (0, 1) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hp.1.2.1 (Set.mem_singleton_iff.mp hp.1.1)
      rw [he]
      by_cases hk : k = 0
      · subst k
        have hf : intervalDegreeFibre {(0, 1)} 0 = {(0, 1)} := by
          ext p
          constructor
          · exact fun h => h.1
          · rintro rfl
            exact ⟨Set.mem_singleton _, by rw [hc, Set.ncard_empty]⟩
        simp [hf]
      · have hf : intervalDegreeFibre {(0, 1)} k = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro p ⟨hp, hcard⟩
          rw [Set.mem_singleton_iff.mp hp, hc, Set.ncard_empty] at hcard
          exact hk hcard.symm
        rw [hf, Set.ncard_empty]
        change 0 = [0].count k
        rw [List.count_cons_of_ne (Ne.symm hk), List.count_nil]
    | cons a ts =>
      cases ts with
      | nil => simp at ht
      | cons b ts =>
        let cs := a :: b :: ts
        let r := (0, (forestWord cs).count (-1))
        let P := leafIntervals (forestWord cs)
        have hr : r ∉ P := no_full_span_forest
        have he : leafIntervals (node cs).increments = insert r P := by
          rw [show cs = a :: b :: ts by rfl, leafIntervals_node_cons, count_node_cons]
          rfl
        have hchild (p : ℕ × ℕ) (hp : p ∈ P) :
            intervalChildren (insert r P) p = intervalChildren P p := by
          rw [← Set.union_singleton, children_union]
          rintro q (rfl : q = r) hw
          have hb := interval_bounds hp
          exact hr (show r ∈ P from (show p = r from Prod.ext (by
            have hw' : p.1 ≤ 0 := hw.1
            change p.1 = 0
            omega) (by exact le_antisymm hb.2 hw.2)) ▸ hp)
        have hroot : intervalChildren (insert r P) r = maxima P := by
          unfold intervalChildren
          congr 1
          ext q
          exact ⟨fun ⟨h, hn, _⟩ => (Set.mem_insert_iff.mp h).resolve_left hn,
            fun h => ⟨Set.mem_insert_of_mem _ h, fun heq => hr (heq ▸ h),
              Nat.zero_le _, (interval_bounds h).2⟩⟩
        rw [he]
        have hcount : (maxima P).ncard = cs.length := maxima_forest_count cs
        have hs : intervalDegreeFibre (insert r P) k =
            (if k = cs.length then {r} else ∅) ∪ intervalDegreeFibre P k := by
          ext q
          by_cases hqr : q = r
          · subst q
            simp only [intervalDegreeFibre, Set.mem_ofPred_eq, Set.mem_insert_iff, true_or,
              true_and, hroot, hcount]
            by_cases hk : k = cs.length <;> simp [hk, hr, eq_comm]
          · by_cases hk : k = cs.length <;>
              simp only [hk, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff, hqr,
                Set.mem_empty_iff_false, false_or, intervalDegreeFibre, Set.mem_ofPred_eq,
                Set.mem_insert_iff]
            all_goals
              by_cases hp : q ∈ P <;> simp [hp, hchild q]
        rw [hs, Set.ncard_union_eq ?_ ?_ ?_, intervalDegreeFibre_forest_count cs k]
        · rw [degrees_node]
          change _ = (cs.length :: (cs.map degrees).flatten).count k
          by_cases hk : k = cs.length
          · subst k
            rw [ite_eq_left rfl, Set.ncard_singleton, List.count_cons_self, Nat.add_comm]
          · rw [ite_eq_right hk, Set.ncard_empty, zero_add, List.count_cons_of_ne (Ne.symm hk)]
        · intro t hm
          apply ih t hm
          intro h
          apply ht
          rw [increments_node]
          exact List.mem_cons_of_mem _ (List.mem_flatten.mpr
            ⟨t.increments, List.mem_map.mpr ⟨t, hm, rfl⟩, h⟩)
        · split_ifs
          · exact Set.disjoint_left.mpr (by rintro p rfl h; exact hr h.1)
          · simp
        · split_ifs <;> simp
        · exact (finite_leafIntervals _).subset fun _ h => h.1

end BGW.Laminations.ConditionedDissection
