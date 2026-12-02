/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.FiniteExploration
public import BGW.Spine.OneEnded
public import BGW.Spine.PointedShape
import all BGW.Spine.ExplorationAux
import all BGW.Spine.PointedShapeAux

/-!
# Greedy Find and OFind exploration

Raw greedy exploration, finite and infinite labels, finite-tree orbit properties, locality,
and transport along rooted marked isomorphisms.
-/

@[expose] public section

noncomputable section

open Filter Set
open BGW BGW.LocallyFinite
open scoped Topology

namespace BGW.Spine
/-! ## Raw exploration -/
/-- The child-side real label of a genuinely adjacent ordered pair, with junk value zero
otherwise. Syntactic parent/child shape alone is insufficient: both endpoints must be present. -/
def edgeLabel (x : EdgeMarkedTree ℝ) (u v : Address) : ℝ :=
  open scoped Classical in
  if TreeAdjacent x.1 u v then
    if u ≠ [] ∧ v = u.dropLast then x.2 u else x.2 v
  else 0
/-- Eligibility by genuine adjacency and the optional preceding-label bound. -/
private def explorationEligible (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (bound : Option ℝ) (v w : Address) : Prop :=
  TreeAdjacent x.1 v w ∧
    ∀ r, bound = some r →
      if increasing then r < edgeLabel x v w else edgeLabel x v w < r
/-- An eligible edge attaining the greedy extremum. -/
private def explorationCandidate (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (bound : Option ℝ) (v w : Address) : Prop :=
  explorationEligible increasing x bound v w ∧
    ∀ z, explorationEligible increasing x bound v z →
      if increasing then edgeLabel x v w ≤ edgeLabel x v z
        else edgeLabel x v z ≤ edgeLabel x v w
/-- One transition of the relational greedy automaton, permitted only at a unique eligible
extremum on `(previous label, current vertex)`. -/
private def explorationTransition (increasing : Bool) (x : EdgeMarkedTree ℝ) :
    Option ℝ × Address → Option ℝ × Address → Prop :=
  fun s t => (∃! w, explorationCandidate increasing x s.1 s.2 w) ∧
      explorationCandidate increasing x s.1 s.2 t.2 ∧
    t.1 = some (edgeLabel x s.2 t.2)
/-- Reachability by a finite chain of unique greedy transitions, including zero-step termination
at a present vertex with no eligible edge. -/
private def explorationReaches (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (v w : Address) : Prop :=
  ∃ b : Option ℝ,
    Relation.ReflTransGen (explorationTransition increasing x) (none, v) (b, w) ∧
    Present x.1 w ∧
    ∀ z, ¬explorationEligible increasing x b w z
/-- A finite strictly increasing greedy Find chain from `v` ends at `w`. -/
@[no_expose]
def FindReaches (x : EdgeMarkedTree ℝ) (v w : Address) : Prop :=
  explorationReaches true x v w
/-- A finite strictly decreasing greedy OFind chain from `v` ends at `w`. -/
@[no_expose]
def OFindReaches (x : EdgeMarkedTree ℝ) (v w : Address) : Prop :=
  explorationReaches false x v w
/-- Public characterization of Find reachability by unique greedy transitions and terminality. -/
theorem findReaches_iff (x : EdgeMarkedTree ℝ) (v w : Address) :
    FindReaches x v w ↔
      let eligible : Option ℝ → Address → Address → Prop := fun b u z =>
        TreeAdjacent x.1 u z ∧ ∀ r, b = some r → r < edgeLabel x u z
      let candidate : Option ℝ → Address → Address → Prop := fun b u z =>
        eligible b u z ∧ ∀ y, eligible b u y → edgeLabel x u z ≤ edgeLabel x u y
      ∃ b : Option ℝ,
        Relation.ReflTransGen
          (fun s t : Option ℝ × Address =>
            (∃! z, candidate s.1 s.2 z) ∧ candidate s.1 s.2 t.2 ∧
              t.1 = some (edgeLabel x s.2 t.2))
          (none, v) (b, w) ∧
        Present x.1 w ∧ ∀ z, ¬eligible b w z := by
  rfl
/-- Public characterization of OFind reachability by unique greedy transitions and terminality. -/
theorem ofindReaches_iff (x : EdgeMarkedTree ℝ) (v w : Address) :
    OFindReaches x v w ↔
      let eligible : Option ℝ → Address → Address → Prop := fun b u z =>
        TreeAdjacent x.1 u z ∧ ∀ r, b = some r → edgeLabel x u z < r
      let candidate : Option ℝ → Address → Address → Prop := fun b u z =>
        eligible b u z ∧ ∀ y, eligible b u y → edgeLabel x u y ≤ edgeLabel x u z
      ∃ b : Option ℝ,
        Relation.ReflTransGen
          (fun s t : Option ℝ × Address =>
            (∃! z, candidate s.1 s.2 z) ∧ candidate s.1 s.2 t.2 ∧
              t.1 = some (edgeLabel x s.2 t.2))
          (none, v) (b, w) ∧
        Present x.1 w ∧ ∀ z, ¬eligible b w z := by
  rfl
/-- The uniquely determined terminal of a Find chain; ambiguity and nontermination are junk and
leave `v` unchanged. -/
@[no_expose]
def findStep (x : EdgeMarkedTree ℝ) (v : Address) : Address :=
  open scoped Classical in
  if h : ∃! w, FindReaches x v w then Classical.choose h else v
/-- The uniquely determined terminal of an OFind chain; ambiguity and nontermination are junk
and leave `v` unchanged. -/
@[no_expose]
def ofindStep (x : EdgeMarkedTree ℝ) (v : Address) : Address :=
  open scoped Classical in
  if h : ∃! w, OFindReaches x v w then Classical.choose h else v
/-- The classical Find choice satisfies its unique-reachability premise. -/
theorem findStep_spec {x : EdgeMarkedTree ℝ} {v : Address}
    (h : ∃! w, FindReaches x v w) : FindReaches x v (findStep x v) := by
  simp only [findStep, h, dite_true]
  exact (Classical.choose_spec h).1
/-- A reachable endpoint is the classical Find choice when that endpoint is unique. -/
theorem findStep_eq {x : EdgeMarkedTree ℝ} {v w : Address}
    (h : ∃! w, FindReaches x v w) (hw : FindReaches x v w) : findStep x v = w := by
  exact h.unique (findStep_spec h) hw
/-- Find stays at its input when there is no unique reachable endpoint. -/
theorem findStep_eq_self {x : EdgeMarkedTree ℝ} {v : Address}
    (h : ¬∃! w, FindReaches x v w) : findStep x v = v := by
  simp only [findStep, h, dite_false]
/-- The classical OFind choice satisfies its unique-reachability premise. -/
theorem ofindStep_spec {x : EdgeMarkedTree ℝ} {v : Address}
    (h : ∃! w, OFindReaches x v w) : OFindReaches x v (ofindStep x v) := by
  simp only [ofindStep, h, dite_true]
  exact (Classical.choose_spec h).1
/-- A reachable endpoint is the classical OFind choice when that endpoint is unique. -/
theorem ofindStep_eq {x : EdgeMarkedTree ℝ} {v w : Address}
    (h : ∃! w, OFindReaches x v w) (hw : OFindReaches x v w) : ofindStep x v = w := by
  exact h.unique (ofindStep_spec h) hw
/-- OFind stays at its input when there is no unique reachable endpoint. -/
theorem ofindStep_eq_self {x : EdgeMarkedTree ℝ} {v : Address}
    (h : ¬∃! w, OFindReaches x v w) : ofindStep x v = v := by
  simp only [ofindStep, h, dite_false]
/-- Property (I): no injective infinite path has strictly increasing successive edge labels.
-/
def NoInfiniteIncreasingPath (x : EdgeMarkedTree ℝ) : Prop :=
  ¬∃ p : ℕ → Address, Function.Injective p ∧ ∀ n,
    TreeAdjacent x.1 (p n) (p (n + 1)) ∧
      edgeLabel x (p n) (p (n + 1)) < edgeLabel x (p (n + 1)) (p (n + 2))
/-- Property (D): no injective infinite path has strictly decreasing successive edge labels.
-/
def NoInfiniteDecreasingPath (x : EdgeMarkedTree ℝ) : Prop :=
  ¬∃ p : ℕ → Address, Function.Injective p ∧ ∀ n,
    TreeAdjacent x.1 (p n) (p (n + 1)) ∧
      edgeLabel x (p (n + 1)) (p (n + 2)) < edgeLabel x (p n) (p (n + 1))
private theorem treeAdjacent_comm {T : Tree} {u v : Address}
    (h : TreeAdjacent T u v) : TreeAdjacent T v u := by
  obtain ⟨hu, hv, huv⟩ := h
  exact ⟨hv, hu, huv.symm⟩
private theorem edgeLabel_eq_mark_left {x : EdgeMarkedTree ℝ} {u v : Address}
    (hadj : TreeAdjacent x.1 u v) (hu : u ≠ []) (h : v = u.dropLast) :
    edgeLabel x u v = x.2 u := by
  rw [edgeLabel, ite_eq_left hadj, ite_eq_left ⟨hu, h⟩]
private theorem edgeLabel_eq_mark_right {x : EdgeMarkedTree ℝ} {u v : Address}
    (hadj : TreeAdjacent x.1 u v) (hv : v ≠ []) (h : u = v.dropLast) :
    edgeLabel x u v = x.2 v := by
  rw [edgeLabel, ite_eq_left hadj, ite_eq_right]
  rintro ⟨-, heq⟩
  have hlen := congrArg List.length heq
  have hlen' := congrArg List.length h
  simp only [List.length_dropLast] at hlen hlen'
  have hpos : 0 < v.length := List.length_pos_iff.mpr hv
  omega
private theorem edgeLabel_comm {x : EdgeMarkedTree ℝ} {u v : Address}
    (h : TreeAdjacent x.1 u v) : edgeLabel x u v = edgeLabel x v u := by
  have hs := treeAdjacent_comm h
  rcases h.2.2 with huv | hvu
  · rw [edgeLabel_eq_mark_left h huv.1 huv.2.symm,
      edgeLabel_eq_mark_right hs huv.1 huv.2.symm]
  · rw [edgeLabel_eq_mark_right h hvu.1 hvu.2.symm,
      edgeLabel_eq_mark_left hs hvu.1 hvu.2.symm]
private theorem injective_of_treeAdjacent_of_injective_edgeLabel {x : EdgeMarkedTree ℝ}
    {p : ℕ → Address} (hadj : ∀ n, TreeAdjacent x.1 (p n) (p (n + 1)))
    (hstep : Function.Injective (fun n => edgeLabel x (p n) (p (n + 1)))) :
    Function.Injective p := by
  exact injective_of_treeAdjacent_of_injective_label (fun h => edgeLabel_comm h) hadj hstep
private theorem exists_explorationCandidate {increasing : Bool} {x : EdgeMarkedTree ℝ}
    {b : Option ℝ} {v : Address} (h : ∃ z, explorationEligible increasing x b v z) :
    ∃ w, explorationCandidate increasing x b v w := by
  classical
  have hfin : {z | explorationEligible increasing x b v z}.Finite :=
    (finite_treeAdjacents x.1 v).subset fun z hz => hz.1
  obtain ⟨z, hz⟩ := h
  have hs : hfin.toFinset.Nonempty := ⟨z, hfin.mem_toFinset.mpr hz⟩
  cases increasing
  · obtain ⟨w, hw, hmin⟩ := hfin.toFinset.exists_max_image (edgeLabel x v) hs
    refine ⟨w, hfin.mem_toFinset.mp hw, fun z hz => ?_⟩
    exact hmin z (hfin.mem_toFinset.mpr hz)
  · obtain ⟨w, hw, hmin⟩ := hfin.toFinset.exists_min_image (edgeLabel x v) hs
    refine ⟨w, hfin.mem_toFinset.mp hw, fun z hz => ?_⟩
    exact hmin z (hfin.mem_toFinset.mpr hz)
private theorem eq_of_edgeLabel_eq_left {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {u v w : Address}
    (hu : TreeAdjacent x.1 u v) (hw : TreeAdjacent x.1 u w)
    (h : edgeLabel x u v = edgeLabel x u w) : v = w := by
  by_cases hvw : v = w
  · exact hvw
  exfalso
  rcases hu.2.2 with huv | hvv
  · rcases hw.2.2 with huw | hww
    · exact hvw (huv.2.symm.trans huw.2)
    · have huwne : u ≠ w := by
        intro heq
        subst w
        exact hvw (huv.2.symm.trans hww.2)
      apply hdistinct u w huv.1 hww.1 hu.1 hw.2.1 huwne
      rw [edgeLabel_eq_mark_left hu huv.1 huv.2.symm,
        edgeLabel_eq_mark_right hw hww.1 hww.2.symm] at h
      exact h
  · rcases hw.2.2 with huw | hww
    · have hvune : v ≠ u := by
        intro heq
        subst v
        exact hvw (hvv.2.symm.trans huw.2)
      apply hdistinct v u hvv.1 huw.1 hu.2.1 hu.1 hvune
      rw [edgeLabel_eq_mark_right hu hvv.1 hvv.2.symm,
        edgeLabel_eq_mark_left hw huw.1 huw.2.symm] at h
      exact h
    · apply hdistinct v w hvv.1 hww.1 hu.2.1 hw.2.1 hvw
      rw [edgeLabel_eq_mark_right hu hvv.1 hvv.2.symm,
        edgeLabel_eq_mark_right hw hww.1 hww.2.symm] at h
      exact h
private theorem explorationCandidate_eq_of_genuineLabelsDistinct {increasing : Bool}
    {x : EdgeMarkedTree ℝ} (hdistinct : GenuineLabelsDistinct x) {b : Option ℝ}
    {v w z : Address} (hw : explorationCandidate increasing x b v w)
    (hz : explorationCandidate increasing x b v z) : w = z := by
  apply eq_of_edgeLabel_eq_left hdistinct hw.1.1 hz.1.1
  cases increasing
  · exact le_antisymm (hz.2 w hw.1) (hw.2 z hz.1)
  · exact le_antisymm (hw.2 z hz.1) (hz.2 w hw.1)
private theorem explorationTransition_of_eligible {increasing : Bool}
    {x : EdgeMarkedTree ℝ} (hdistinct : GenuineLabelsDistinct x) {s : Option ℝ × Address}
    (h : ∃ z, explorationEligible increasing x s.1 s.2 z) :
    ∃ t, explorationTransition increasing x s t := by
  obtain ⟨w, hw⟩ := exists_explorationCandidate h
  refine ⟨(some (edgeLabel x s.2 w), w), ⟨⟨w, hw, ?_⟩, hw, rfl⟩⟩
  intro z hz
  exact explorationCandidate_eq_of_genuineLabelsDistinct hdistinct hz hw
/-- Termination of every Find step under (I). -/
theorem exists_findReaches_of_noInfiniteIncreasingPath (x : EdgeMarkedTree ℝ)
    (hI : NoInfiniteIncreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {v : Address} (hv : Present x.1 v) :
    ∃ w, FindReaches x v w := by
  classical
  by_contra! hnone
  have hstep : ∀ s, Relation.ReflTransGen (explorationTransition true x) (none, v) s →
      ∃ t, explorationTransition true x s t := by
    intro s hs
    by_cases helig : ∃ z, explorationEligible true x s.1 s.2 z
    · exact explorationTransition_of_eligible hdistinct helig
    · exfalso
      apply hnone s.2
      refine ⟨s.1, hs, ?_, fun z hz => helig ⟨z, hz⟩⟩
      rcases hs.cases_tail with heq | ⟨t, _, hlast⟩
      · cases heq
        exact hv
      · exact hlast.2.1.1.1.2.1
  let R := {s : Option ℝ × Address //
    Relation.ReflTransGen (explorationTransition true x) (none, v) s}
  let root : R := ⟨(none, v), Relation.ReflTransGen.refl⟩
  let next : R → R := fun s => ⟨(hstep s.1 s.2).choose,
    Relation.ReflTransGen.tail s.2 (hstep s.1 s.2).choose_spec⟩
  let q : ℕ → R := fun n => Nat.rec root (fun _ s => next s) n
  have hq (n : ℕ) : explorationTransition true x (q n).1 (q (n + 1)).1 := by
    change explorationTransition true x (q n).1 (next (q n)).1
    exact (hstep (q n).1 (q n).2).choose_spec
  let p : ℕ → Address := fun n => (q n).1.2
  have hadj (n : ℕ) : TreeAdjacent x.1 (p n) (p (n + 1)) := (hq n).2.1.1.1
  have hlabel (n : ℕ) : edgeLabel x (p n) (p (n + 1)) <
      edgeLabel x (p (n + 1)) (p (n + 2)) := by
    have hb := (hq (n + 1)).2.1.1.2 (edgeLabel x (p n) (p (n + 1))) (hq n).2.2
    exact hb
  have hp : Function.Injective p := injective_of_treeAdjacent_of_injective_edgeLabel hadj
    (strictMono_nat_of_lt_succ hlabel).injective
  exact hI ⟨p, hp, fun n => ⟨hadj n, hlabel n⟩⟩
/-- Termination of every OFind step under (D). -/
theorem exists_ofindReaches_of_noInfiniteDecreasingPath (x : EdgeMarkedTree ℝ)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {v : Address} (hv : Present x.1 v) :
    ∃ w, OFindReaches x v w := by
  classical
  by_contra! hnone
  have hstep : ∀ s, Relation.ReflTransGen (explorationTransition false x) (none, v) s →
      ∃ t, explorationTransition false x s t := by
    intro s hs
    by_cases helig : ∃ z, explorationEligible false x s.1 s.2 z
    · exact explorationTransition_of_eligible hdistinct helig
    · exfalso
      apply hnone s.2
      refine ⟨s.1, hs, ?_, fun z hz => helig ⟨z, hz⟩⟩
      rcases hs.cases_tail with heq | ⟨t, _, hlast⟩
      · cases heq
        exact hv
      · exact hlast.2.1.1.1.2.1
  let R := {s : Option ℝ × Address //
    Relation.ReflTransGen (explorationTransition false x) (none, v) s}
  let root : R := ⟨(none, v), Relation.ReflTransGen.refl⟩
  let next : R → R := fun s => ⟨(hstep s.1 s.2).choose,
    Relation.ReflTransGen.tail s.2 (hstep s.1 s.2).choose_spec⟩
  let q : ℕ → R := fun n => Nat.rec root (fun _ s => next s) n
  have hq (n : ℕ) : explorationTransition false x (q n).1 (q (n + 1)).1 := by
    change explorationTransition false x (q n).1 (next (q n)).1
    exact (hstep (q n).1 (q n).2).choose_spec
  let p : ℕ → Address := fun n => (q n).1.2
  have hadj (n : ℕ) : TreeAdjacent x.1 (p n) (p (n + 1)) := (hq n).2.1.1.1
  have hlabel (n : ℕ) : edgeLabel x (p (n + 1)) (p (n + 2)) <
      edgeLabel x (p n) (p (n + 1)) := by
    have hb := (hq (n + 1)).2.1.1.2 (edgeLabel x (p n) (p (n + 1))) (hq n).2.2
    exact hb
  have hp : Function.Injective p := injective_of_treeAdjacent_of_injective_edgeLabel hadj
    (strictAnti_nat_of_succ_lt hlabel).injective
  exact hD ⟨p, hp, fun n => ⟨hadj n, hlabel n⟩⟩
private theorem terminal_eq_of_reflTransGen {α : Type*} {r : α → α → Prop}
    (hdet : ∀ {a b c}, r a b → r a c → b = c) {a b c : α}
    (hab : Relation.ReflTransGen r a b) (hac : Relation.ReflTransGen r a c)
    (hb : ∀ t, ¬r b t) (hc : ∀ t, ¬r c t) : b = c := by
  induction hab using Relation.ReflTransGen.head_induction_on generalizing c with
  | refl =>
      rcases hac.cases_head with heq | ⟨d, had, _⟩
      · exact heq
      · exact (hb d had).elim
  | @head a d had hdb ih =>
      rcases hac.cases_head with heq | ⟨e, hae, hec⟩
      · subst c
        exact (hc d had).elim
      · have hde : d = e := hdet had hae
        subst e
        exact ih hec hc
private theorem explorationTransition_deterministic {increasing : Bool}
    {x : EdgeMarkedTree ℝ} (hdistinct : GenuineLabelsDistinct x)
    {s t u : Option ℝ × Address} (ht : explorationTransition increasing x s t)
    (hu : explorationTransition increasing x s u) : t = u := by
  have heq : t.2 = u.2 :=
    explorationCandidate_eq_of_genuineLabelsDistinct hdistinct ht.2.1 hu.2.1
  apply Prod.ext
  · rw [ht.2.2, hu.2.2, heq]
  · exact heq
private theorem existsUnique_findReaches_of_genuineLabelsDistinct
    {x : EdgeMarkedTree ℝ} {v : Address} (hdistinct : GenuineLabelsDistinct x)
    (h : ∃ w, FindReaches x v w) : ∃! w, FindReaches x v w := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, hw, fun z hz => ?_⟩
  obtain ⟨b, hb, _, hbterm⟩ := hw
  obtain ⟨c, hc, _, hcterm⟩ := hz
  have hbnext : ∀ t, ¬explorationTransition true x (b, w) t := by
    intro t ht
    exact hbterm t.2 ht.2.1.1
  have hcnext : ∀ t, ¬explorationTransition true x (c, z) t := by
    intro t ht
    exact hcterm t.2 ht.2.1.1
  have heq := terminal_eq_of_reflTransGen (r := explorationTransition true x)
    (fun ht hu => explorationTransition_deterministic hdistinct ht hu) hb hc hbnext hcnext
  exact (congrArg Prod.snd heq).symm
/-- Genuine-label distinctness makes an existing OFind terminal unique. -/
private theorem existsUnique_ofindReaches_of_genuineLabelsDistinct
    {x : EdgeMarkedTree ℝ} {v : Address} (hdistinct : GenuineLabelsDistinct x)
    (h : ∃ w, OFindReaches x v w) : ∃! w, OFindReaches x v w := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, hw, fun z hz => ?_⟩
  obtain ⟨b, hb, _, hbterm⟩ := hw
  obtain ⟨c, hc, _, hcterm⟩ := hz
  have hbnext : ∀ t, ¬explorationTransition false x (b, w) t := by
    intro t ht
    exact hbterm t.2 ht.2.1.1
  have hcnext : ∀ t, ¬explorationTransition false x (c, z) t := by
    intro t ht
    exact hcterm t.2 ht.2.1.1
  have heq := terminal_eq_of_reflTransGen (r := explorationTransition false x)
    (fun ht hu => explorationTransition_deterministic hdistinct ht hu) hb hc hbnext hcnext
  exact (congrArg Prod.snd heq).symm
private theorem ofind_initial_transition {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {a : Option ℝ} {u v : Address} {l : ℝ}
    (hnext : explorationTransition true x (a, u) (some l, v))
    (hterm : ∀ z, ¬explorationEligible true x (some l) v z) :
    explorationTransition false x (none, v) (some l, u) := by
  have huv : TreeAdjacent x.1 u v := hnext.2.1.1.1
  have hl : l = edgeLabel x u v := Option.some.inj hnext.2.2
  have hl' : l = edgeLabel x v u := hl.trans (edgeLabel_comm huv)
  have hcand : explorationCandidate false x none v u := by
    refine ⟨⟨treeAdjacent_comm huv, by
        intro r hr
        simp at hr⟩, ?_⟩
    intro z hz
    change edgeLabel x v z ≤ edgeLabel x v u
    by_contra hlt
    have hlv : l < edgeLabel x v z := by
      rw [hl']
      exact lt_of_not_ge hlt
    exact hterm z ⟨hz.1, by
      intro r hr
      injection hr with hr
      subst r
      exact hlv⟩
  refine ⟨⟨u, hcand, fun z hz =>
      explorationCandidate_eq_of_genuineLabelsDistinct hdistinct hz hcand⟩,
    hcand, ?_⟩
  change some l = some (edgeLabel x v u)
  rw [← hl']
private theorem ofind_reverse_transition {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {a : Option ℝ} {u v w : Address} {l m : ℝ}
    (hprev : explorationTransition true x (a, u) (some l, v))
    (hnext : explorationTransition true x (some l, v) (some m, w)) :
    explorationTransition false x (some m, v) (some l, u) := by
  have huv : TreeAdjacent x.1 u v := hprev.2.1.1.1
  have hl : l = edgeLabel x u v := Option.some.inj hprev.2.2
  have hl' : l = edgeLabel x v u := hl.trans (edgeLabel_comm huv)
  have hm : m = edgeLabel x v w := Option.some.inj hnext.2.2
  have hcand : explorationCandidate false x (some m) v u := by
    refine ⟨⟨treeAdjacent_comm huv, ?_⟩, ?_⟩
    · intro r hr
      injection hr with hr
      subst r
      change edgeLabel x v u < m
      rw [← hl', hm]
      exact hnext.2.1.1.2 l rfl
    · intro z hz
      change edgeLabel x v z ≤ edgeLabel x v u
      have hzlt : edgeLabel x v z < m := by
        simpa using hz.2 m rfl
      by_contra hlt
      have hlv : l < edgeLabel x v z := by
        rw [hl']
        exact lt_of_not_ge hlt
      have helig : explorationEligible true x (some l) v z :=
        ⟨hz.1, by
          intro r hr
          injection hr with hr
          subst r
          exact hlv⟩
      have hle := hnext.2.1.2 z helig
      change edgeLabel x v w ≤ edgeLabel x v z at hle
      rw [← hm] at hle
      exact (not_lt_of_ge hle) hzlt
  refine ⟨⟨u, hcand, fun z hz =>
      explorationCandidate_eq_of_genuineLabelsDistinct hdistinct hz hcand⟩,
    hcand, ?_⟩
  change some l = some (edgeLabel x v u)
  rw [← hl']
private theorem ofind_reverse_chain {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {v : Address} {s : Option ℝ × Address}
    {w : Address} {l : ℝ} (hchain : Relation.ReflTransGen (explorationTransition true x)
      (none, v) s) (hnext : explorationTransition true x s (some l, w)) :
    ∃ b, Relation.ReflTransGen (explorationTransition false x)
      (some l, s.2) (b, v) ∧ ∀ z, ¬explorationEligible false x b v z := by
  induction hchain generalizing l w with
  | refl =>
      refine ⟨some l, Relation.ReflTransGen.refl, ?_⟩
      intro z hz
      have helig : explorationEligible true x none v z :=
        ⟨hz.1, by
        intro r hr
        simp at hr⟩
      have hle := hnext.2.1.2 z helig
      change edgeLabel x v w ≤ edgeLabel x v z at hle
      have hlt : edgeLabel x v z < l := by simpa using hz.2 l rfl
      have hl : l = edgeLabel x v w := Option.some.inj hnext.2.2
      rw [← hl] at hle
      exact (not_lt_of_ge hle) hlt
  | @tail s t hchain hlast ih =>
      rcases t with ⟨a, u⟩
      rcases a with _ | l'
      · have hnone : (none : Option ℝ) = some (edgeLabel x s.2 u) := hlast.2.2
        cases hnone
      · have hreverse := ofind_reverse_transition hdistinct hlast hnext
        obtain ⟨b, hback, hterm⟩ := ih hlast
        exact ⟨b, Relation.ReflTransGen.head hreverse hback, hterm⟩
private theorem ofindReaches_of_findReaches {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {v w : Address} (h : FindReaches x v w) :
    OFindReaches x w v := by
  obtain ⟨b, hchain, hv, hterm⟩ := h
  have hv0 : Present x.1 v := by
    rcases hchain.cases_head with heq | ⟨s, hfirst, _⟩
    · injection heq with _ hw
      simpa only [← hw] using hv
    · exact hfirst.2.1.1.1.1
  rcases hchain.cases_tail with heq | ⟨s, hprefix, hlast⟩
  · injection heq with hb hw
    subst b
    subst w
    refine ⟨none, Relation.ReflTransGen.refl, hv0, ?_⟩
    intro z hz
    exact hterm z ⟨hz.1, by
        intro r hr
        simp at hr⟩
  · rcases s with ⟨a, u⟩
    rcases b with _ | l
    · have hnone : (none : Option ℝ) = some (edgeLabel x u w) := hlast.2.2
      cases hnone
    · have hfirst := ofind_initial_transition hdistinct hlast hterm
      obtain ⟨b, hback, hterm'⟩ := ofind_reverse_chain hdistinct hprefix hlast
      exact ⟨b, Relation.ReflTransGen.head hfirst hback, hv0, hterm'⟩
private theorem find_initial_transition {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {a : Option ℝ} {u v : Address} {l : ℝ}
    (hnext : explorationTransition false x (a, u) (some l, v))
    (hterm : ∀ z, ¬explorationEligible false x (some l) v z) :
    explorationTransition true x (none, v) (some l, u) := by
  have huv : TreeAdjacent x.1 u v := hnext.2.1.1.1
  have hl : l = edgeLabel x u v := Option.some.inj hnext.2.2
  have hl' : l = edgeLabel x v u := hl.trans (edgeLabel_comm huv)
  have hcand : explorationCandidate true x none v u := by
    refine ⟨⟨treeAdjacent_comm huv, by
        intro r hr
        simp at hr⟩, ?_⟩
    intro z hz
    change edgeLabel x v u ≤ edgeLabel x v z
    by_contra hlt
    have hzl : edgeLabel x v z < l := by
      rw [hl']
      exact lt_of_not_ge hlt
    exact hterm z ⟨hz.1, by
      intro r hr
      injection hr with hr
      subst r
      exact hzl⟩
  refine ⟨⟨u, hcand, fun z hz =>
      explorationCandidate_eq_of_genuineLabelsDistinct hdistinct hz hcand⟩,
    hcand, ?_⟩
  change some l = some (edgeLabel x v u)
  rw [← hl']
private theorem find_reverse_transition {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {a : Option ℝ} {u v w : Address} {l m : ℝ}
    (hprev : explorationTransition false x (a, u) (some l, v))
    (hnext : explorationTransition false x (some l, v) (some m, w)) :
    explorationTransition true x (some m, v) (some l, u) := by
  have huv : TreeAdjacent x.1 u v := hprev.2.1.1.1
  have hl : l = edgeLabel x u v := Option.some.inj hprev.2.2
  have hl' : l = edgeLabel x v u := hl.trans (edgeLabel_comm huv)
  have hm : m = edgeLabel x v w := Option.some.inj hnext.2.2
  have hcand : explorationCandidate true x (some m) v u := by
    refine ⟨⟨treeAdjacent_comm huv, ?_⟩, ?_⟩
    · intro r hr
      injection hr with hr
      subst r
      change m < edgeLabel x v u
      rw [← hl', hm]
      exact hnext.2.1.1.2 l rfl
    · intro z hz
      change edgeLabel x v u ≤ edgeLabel x v z
      have hzmt : m < edgeLabel x v z := by
        simpa using hz.2 m rfl
      by_contra hlt
      have hzl : edgeLabel x v z < l := by
        rw [hl']
        exact lt_of_not_ge hlt
      have helig : explorationEligible false x (some l) v z :=
        ⟨hz.1, by
          intro r hr
          injection hr with hr
          subst r
          exact hzl⟩
      have hle := hnext.2.1.2 z helig
      change edgeLabel x v z ≤ edgeLabel x v w at hle
      rw [← hm] at hle
      exact (not_lt_of_ge hle) hzmt
  refine ⟨⟨u, hcand, fun z hz =>
      explorationCandidate_eq_of_genuineLabelsDistinct hdistinct hz hcand⟩,
    hcand, ?_⟩
  change some l = some (edgeLabel x v u)
  rw [← hl']
private theorem find_reverse_chain {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {v : Address} {s : Option ℝ × Address}
    {w : Address} {l : ℝ} (hchain : Relation.ReflTransGen (explorationTransition false x)
      (none, v) s) (hnext : explorationTransition false x s (some l, w)) :
    ∃ b, Relation.ReflTransGen (explorationTransition true x)
      (some l, s.2) (b, v) ∧ ∀ z, ¬explorationEligible true x b v z := by
  induction hchain generalizing l w with
  | refl =>
      refine ⟨some l, Relation.ReflTransGen.refl, ?_⟩
      intro z hz
      have helig : explorationEligible false x none v z :=
        ⟨hz.1, by
        intro r hr
        simp at hr⟩
      have hle := hnext.2.1.2 z helig
      change edgeLabel x v z ≤ edgeLabel x v w at hle
      have hlt : l < edgeLabel x v z := by simpa using hz.2 l rfl
      have hl : l = edgeLabel x v w := Option.some.inj hnext.2.2
      rw [← hl] at hle
      exact (not_lt_of_ge hle) hlt
  | @tail s t hchain hlast ih =>
      rcases t with ⟨a, u⟩
      rcases a with _ | l'
      · have hnone : (none : Option ℝ) = some (edgeLabel x s.2 u) := hlast.2.2
        cases hnone
      · have hreverse := find_reverse_transition hdistinct hlast hnext
        obtain ⟨b, hback, hterm⟩ := ih hlast
        exact ⟨b, Relation.ReflTransGen.head hreverse hback, hterm⟩
private theorem findReaches_of_ofindReaches {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) {v w : Address} (h : OFindReaches x v w) :
    FindReaches x w v := by
  obtain ⟨b, hchain, hv, hterm⟩ := h
  have hv0 : Present x.1 v := by
    rcases hchain.cases_head with heq | ⟨s, hfirst, _⟩
    · injection heq with _ hw
      simpa only [← hw] using hv
    · exact hfirst.2.1.1.1.1
  rcases hchain.cases_tail with heq | ⟨s, hprefix, hlast⟩
  · injection heq with hb hw
    subst b
    subst w
    refine ⟨none, Relation.ReflTransGen.refl, hv0, ?_⟩
    intro z hz
    exact hterm z ⟨hz.1, by
        intro r hr
        simp at hr⟩
  · rcases s with ⟨a, u⟩
    rcases b with _ | l
    · have hnone : (none : Option ℝ) = some (edgeLabel x u w) := hlast.2.2
      cases hnone
    · have hfirst := find_initial_transition hdistinct hlast hterm
      obtain ⟨b, hback, hterm'⟩ := find_reverse_chain hdistinct hprefix hlast
      exact ⟨b, Relation.ReflTransGen.head hfirst hback, hv0, hterm'⟩
/-- A terminating Find step is reversed by OFind when genuine labels are globally distinct. -/
theorem ofindStep_findStep {x : EdgeMarkedTree ℝ} {v : Address}
    (hdistinct : GenuineLabelsDistinct x) (h : ∃ w, FindReaches x v w) :
    ofindStep x (findStep x v) = v := by
  have hu := existsUnique_findReaches_of_genuineLabelsDistinct hdistinct h
  have hf := findStep_spec hu
  apply ofindStep_eq (existsUnique_ofindReaches_of_genuineLabelsDistinct hdistinct
    ⟨v, ofindReaches_of_findReaches hdistinct hf⟩)
  exact ofindReaches_of_findReaches hdistinct hf
/-- A terminating OFind step is reversed by Find when genuine labels are globally distinct. -/
theorem findStep_ofindStep {x : EdgeMarkedTree ℝ} {v : Address}
    (hdistinct : GenuineLabelsDistinct x) (h : ∃ w, OFindReaches x v w) :
    findStep x (ofindStep x v) = v := by
  have hu := existsUnique_ofindReaches_of_genuineLabelsDistinct hdistinct h
  have hf := ofindStep_spec hu
  apply findStep_eq (existsUnique_findReaches_of_genuineLabelsDistinct hdistinct
    ⟨v, findReaches_of_ofindReaches hdistinct hf⟩)
  exact findReaches_of_ofindReaches hdistinct hf
/-- A Find step, including its junk case, stays on a present vertex. -/
theorem findStep_present (x : EdgeMarkedTree ℝ) {v : Address} (hv : Present x.1 v) :
    Present x.1 (findStep x v) := by
  by_cases h : ∃! w, FindReaches x v w
  · obtain ⟨b, _, hw, _⟩ := findStep_spec h
    exact hw
  · rw [findStep_eq_self h]
    exact hv
/-- An OFind step, including its junk case, stays on a present vertex. -/
theorem ofindStep_present (x : EdgeMarkedTree ℝ) {v : Address} (hv : Present x.1 v) :
    Present x.1 (ofindStep x v) := by
  by_cases h : ∃! w, OFindReaches x v w
  · obtain ⟨b, _, hw, _⟩ := ofindStep_spec h
    exact hw
  · rw [ofindStep_eq_self h]
    exact hv
/-- The first `k` forward iterates assign `1,…,k`, taking the first visit to each address. -/
def findLabel (k : ℕ) (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  open scoped Classical in
  ((List.range k).find? (fun i => (findStep x)^[i] [] = u)).map (fun i => i + 1)
/-- The next `k+1` reverse iterates assign `0,…,-k`, taking the first visit to each address.
-/
def ofindLabel (k : ℕ) (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  open scoped Classical in
  ((List.range (k + 1)).find? (fun i => (ofindStep x)^[i + 1] [] = u)).map
    (fun i => -(i : ℤ))
/-- Unbounded forward exploration assigns `i+1` at its first visit at iteration `i`. -/
def findLabelInfty (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  open scoped Classical in
  if h : ∃ i, (findStep x)^[i] [] = u then some (Nat.find h + 1) else none
/-- Unbounded reverse exploration assigns `-i` at its first visit at iteration `i+1`. -/
def ofindLabelInfty (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  open scoped Classical in
  if h : ∃ i, (ofindStep x)^[i + 1] [] = u then some (-(Nat.find h : ℤ)) else none
/-- Compose finite Find and OFind labels, with Find taking precedence on every overlap. -/
def findOFindLabel (k k' : ℕ) (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  findLabel k x u <|> ofindLabel k' x u
/-- Compose infinite Find and OFind labels, with Find taking precedence on every overlap. -/
def findOFindLabelInfty (x : EdgeMarkedTree ℝ) (u : Address) : Option ℤ :=
  findLabelInfty x u <|> ofindLabelInfty x u
/-- Number of present addresses in a tree, with `Set.ncard = 0` on an infinite carrier. -/
def vertexCount (T : Tree) : ℕ :=
  {u : Address | Present T u}.ncard
private theorem noInfiniteIncreasingPath_of_finite {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) : NoInfiniteIncreasingPath x := by
  rintro ⟨p,hp,hpath⟩
  exact (Set.infinite_of_injective_forall_mem hp (fun n => (hpath n).1.1)) hfin
private theorem noInfiniteDecreasingPath_of_finite {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) : NoInfiniteDecreasingPath x := by
  rintro ⟨p,hp,hpath⟩
  exact (Set.infinite_of_injective_forall_mem hp (fun n => (hpath n).1.1)) hfin
/-- Finite distinct labels make Find and OFind mutually inverse on every present vertex. -/
theorem ofindStep_findStep_of_finite (x : EdgeMarkedTree ℝ)
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) {v : Address}
    (hv : Present x.1 v) : ofindStep x (findStep x v) = v := by
  apply ofindStep_findStep hdistinct
  exact exists_findReaches_of_noInfiniteIncreasingPath x
    (noInfiniteIncreasingPath_of_finite hfin) hdistinct hv
/-- Finite distinct labels make OFind and Find mutually inverse on every present vertex. -/
theorem findStep_ofindStep_of_finite (x : EdgeMarkedTree ℝ)
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) {v : Address}
    (hv : Present x.1 v) : findStep x (ofindStep x v) = v := by
  apply findStep_ofindStep hdistinct
  exact exists_ofindReaches_of_noInfiniteDecreasingPath x
    (noInfiniteDecreasingPath_of_finite hfin) hdistinct hv
section
variable {x y : EdgeMarkedTree ℝ}
variable {f : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u}}
variable (hf : IsRootedTreeIso f)
variable (hmarks : ∀ (u : Address) (hu : Present x.1 u), u ≠ [] →
    x.2 u = y.2 (f ⟨u, hu⟩).1)
include hf hmarks
omit hmarks in
private theorem isRootedTreeIso_symm
 : IsRootedTreeIso f.symm := by
  refine ⟨?_, fun u v => ?_⟩
  · rw [← hf.1]
    exact f.symm_apply_apply _
  · simpa only [f.apply_symm_apply] using (hf.2 (f.symm u) (f.symm v)).symm
private theorem hmarks_symm
 (v : Address) (hv : Present y.1 v) (hne : v ≠ []) :
    y.2 v = x.2 (f.symm ⟨v, hv⟩).1 := by
  let u := f.symm ⟨v, hv⟩
  have hune : u.1 ≠ [] := by
    have hlen := pointed_rootedIso_length f.symm (isRootedTreeIso_symm hf).1
      (isRootedTreeIso_symm hf).2 v hv
    apply List.ne_nil_of_length_pos
    rw [hlen]
    exact List.length_pos_iff.mpr hne
  have h := hmarks u.1 u.2 hune
  simpa only [u, f.apply_symm_apply] using h.symm
omit hmarks in
private theorem treeAdjacent_map
 {u v : Address} (hu : Present x.1 u) (hv : Present x.1 v)
    (h : TreeAdjacent x.1 u v) : TreeAdjacent y.1 (f ⟨u, hu⟩).1 (f ⟨v, hv⟩).1 :=
  (hf.2 ⟨u, hu⟩ ⟨v, hv⟩).mp h
private theorem edgeLabel_map
 {u v : Address} (h : TreeAdjacent x.1 u v) :
    edgeLabel x u v = edgeLabel y (f ⟨u, h.1⟩).1 (f ⟨v, h.2.1⟩).1 := by
  have hmap := treeAdjacent_map hf h.1 h.2.1 h
  have hu := pointed_rootedIso_length f hf.1 hf.2 u h.1
  have hv := pointed_rootedIso_length f hf.1 hf.2 v h.2.1
  rcases h.2.2 with huv | hvu
  · have hne : (f ⟨u, h.1⟩).1 ≠ [] := by
      rw [← List.length_pos_iff, hu]
      exact List.length_pos_iff.mpr huv.1
    have hchild : (f ⟨v, h.2.1⟩).1 = (f ⟨u, h.1⟩).1.dropLast := by
      rcases hmap.2.2 with hm | hm
      · exact hm.2.symm
      · exfalso
        have hlen := congrArg List.length huv.2
        have hlen' := congrArg List.length hm.2
        simp only [List.length_dropLast] at hlen hlen'
        have hpos : 0 < u.length := List.length_pos_iff.mpr huv.1
        have hpos' : 0 < (f ⟨v, h.2.1⟩).1.length :=
          List.length_pos_iff.mpr hm.1
        omega
    rw [edgeLabel_eq_mark_left h huv.1 huv.2.symm,
      edgeLabel_eq_mark_left hmap hne hchild, hmarks u h.1 huv.1]
  · have hne : (f ⟨v, h.2.1⟩).1 ≠ [] := by
      rw [← List.length_pos_iff, hv]
      exact List.length_pos_iff.mpr hvu.1
    have hchild : (f ⟨u, h.1⟩).1 = (f ⟨v, h.2.1⟩).1.dropLast := by
      rcases hmap.2.2 with hm | hm
      · exfalso
        have hlen := congrArg List.length hvu.2
        have hlen' := congrArg List.length hm.2
        simp only [List.length_dropLast] at hlen hlen'
        have hpos : 0 < v.length := List.length_pos_iff.mpr hvu.1
        have hpos' : 0 < (f ⟨u, h.1⟩).1.length :=
          List.length_pos_iff.mpr hm.1
        omega
      · exact hm.2.symm
    rw [edgeLabel_eq_mark_right h hvu.1 hvu.2.symm,
      edgeLabel_eq_mark_right hmap hne hchild, hmarks v h.2.1 hvu.1]
private theorem explorationEligible_map {inc : Bool}
 {b : Option ℝ} {u v : Address}
    (h : explorationEligible inc x b u v) :
    explorationEligible inc y b (f ⟨u, h.1.1⟩).1 (f ⟨v, h.1.2.1⟩).1 := by
  refine ⟨treeAdjacent_map hf h.1.1 h.1.2.1 h.1, fun r hr => ?_⟩
  rw [← edgeLabel_map hf hmarks h.1]
  exact h.2 r hr
private theorem explorationCandidate_map {inc : Bool}
 {b : Option ℝ} {u v : Address}
    (h : explorationCandidate inc x b u v) :
    explorationCandidate inc y b (f ⟨u, h.1.1.1⟩).1 (f ⟨v, h.1.1.2.1⟩).1 := by
  refine ⟨explorationEligible_map hf hmarks h.1, fun z hz => ?_⟩
  let z' := f.symm ⟨z, hz.1.2.1⟩
  have hpre : TreeAdjacent x.1 u z'.1 := by
    apply (hf.2 ⟨u, h.1.1.1⟩ z').mpr
    simpa only [z', f.apply_symm_apply] using hz.1
  have hz' : explorationEligible inc x b u z'.1 := by
    refine ⟨hpre, fun r hr => ?_⟩
    have hlt := hz.2 r hr
    have heq := edgeLabel_map hf hmarks hpre
    have hmem : (f z').1 = z := by simp only [z', f.apply_symm_apply]
    rw [hmem] at heq
    rw [← heq] at hlt
    exact hlt
  have hle := h.2 z'.1 hz'
  rw [edgeLabel_map hf hmarks h.1.1, edgeLabel_map hf hmarks hpre] at hle
  simpa only [z', f.apply_symm_apply] using hle
private theorem explorationTransition_map {inc : Bool}
 {s t : Option ℝ × Address} (hs : Present x.1 s.2)
    (h : explorationTransition inc x s t) :
    explorationTransition inc y (s.1, f ⟨s.2, hs⟩)
      (t.1, f ⟨t.2, h.2.1.1.1.2.1⟩) := by
  let hs' : {u // Present x.1 u} := ⟨s.2, hs⟩
  let ht' : {u // Present x.1 u} := ⟨t.2, h.2.1.1.1.2.1⟩
  have hc := explorationCandidate_map hf hmarks h.2.1
  change explorationCandidate inc y s.1 (f hs').1 (f ht').1 at hc
  refine ⟨⟨(f ht').1, hc, fun z hz => ?_⟩, hc, ?_⟩
  · let z' := f.symm ⟨z, hz.1.1.2.1⟩
    have hz' := explorationCandidate_map (isRootedTreeIso_symm hf)
      (hmarks_symm hf hmarks) hz
    have heq : t.2 = z'.1 := h.1.unique h.2.1 (by simpa only [hs', z',
      f.symm_apply_apply] using hz')
    have hz'z : (f z').1 = z := by simp only [z', f.apply_symm_apply]
    calc
      z = (f z').1 := hz'z.symm
      _ = (f ht').1 := congrArg (fun a => (f a).1) (Subtype.ext heq.symm)
  · exact h.2.2.trans (congrArg some (edgeLabel_map hf hmarks h.2.1.1.1))
private theorem explorationChain_map {inc : Bool}
 {s t : Option ℝ × Address}
    (h : Relation.ReflTransGen (explorationTransition inc x) s t)
    (hs : Present x.1 s.2) : ∃ ht : Present x.1 t.2,
      Relation.ReflTransGen (explorationTransition inc y) (s.1, f ⟨s.2, hs⟩)
        (t.1, f ⟨t.2, ht⟩) := by
  induction h with
  | refl => exact ⟨hs, Relation.ReflTransGen.refl⟩
  | @tail a b hab hstep ih =>
    obtain ⟨ha, hc⟩ := ih
    refine ⟨hstep.2.1.1.1.2.1, hc.tail ?_⟩
    exact explorationTransition_map hf hmarks ha hstep
private theorem explorationReaches_map {inc : Bool}
 {v : Address} (hv : Present x.1 v) {b : Address}
    {bound : Option ℝ} (hchain : Relation.ReflTransGen (explorationTransition inc x)
      (none, v) (bound, b)) (hb : Present x.1 b)
    (hterm : ∀ z, ¬explorationEligible inc x bound b z) :
    explorationReaches inc y (f ⟨v, hv⟩).1 (f ⟨b, hb⟩).1 := by
  obtain ⟨hb', hc⟩ := explorationChain_map hf hmarks hchain hv
  refine ⟨bound, hc, (f ⟨b, hb'⟩).2, fun z hz => ?_⟩
  have hz' := explorationEligible_map (isRootedTreeIso_symm hf)
    (hmarks_symm hf hmarks) hz
  exact hterm (f.symm ⟨z, hz.1.2.1⟩).1 (by simpa only [f.symm_apply_apply] using hz')
private theorem findReaches_map
 {v w : Address} (hv : Present x.1 v)
    (h : FindReaches x v w) : FindReaches y (f ⟨v, hv⟩).1
      (f ⟨w, by obtain ⟨bound, _, hw, _⟩ := h; exact hw⟩).1 := by
  obtain ⟨bound, hc, hw, ht⟩ := h
  exact explorationReaches_map hf hmarks hv hc hw ht
private theorem existsUnique_findReaches_map
 {v : Address} (hv : Present x.1 v)
    (h : ∃! w, FindReaches x v w) : ∃! z, FindReaches y (f ⟨v, hv⟩).1 z := by
  obtain ⟨w, hw, huniq⟩ := h
  refine ⟨(f ⟨w, (by obtain ⟨b, hc, hp, ht⟩ := hw; exact hp)⟩).1,
    findReaches_map hf hmarks hv hw, fun z hz => ?_⟩
  have hzback := findReaches_map (isRootedTreeIso_symm hf)
    (hmarks_symm hf hmarks) (f ⟨v, hv⟩).2 hz
  have hzback' : FindReaches x v (f.symm ⟨z, (by
      obtain ⟨bound, _, hp, _⟩ := hz
      exact hp)⟩).1 := by
    simpa only [f.symm_apply_apply] using hzback
  have heq := huniq _ hzback'
  have heq' : f.symm ⟨z, (by
      obtain ⟨bound, _, hp, _⟩ := hz
      exact hp)⟩ = (⟨w, (by obtain ⟨bound, _, hp, _⟩ := hw; exact hp)⟩ :
      {u // Present x.1 u}) := Subtype.ext heq
  have heq'' := congrArg (fun a => (f a).1) heq'
  simpa only [f.apply_symm_apply] using heq''
end
/-- A client-supplied rooted marked graph equivalence transports Find on present addresses. -/
theorem findStep_map_iso {x y : EdgeMarkedTree ℝ}
    {f : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u}}
    (hf : IsRootedTreeIso f)
    (hmarks : ∀ (u : Address) (hu : Present x.1 u), u ≠ [] →
      x.2 u = y.2 (f ⟨u, hu⟩).1)
    (u : Address) (hu : Present x.1 u) :
    findStep y (f ⟨u, hu⟩).1 = (f ⟨findStep x u, findStep_present x hu⟩).1 := by
  by_cases h : ∃! w, FindReaches x u w
  · have hy := existsUnique_findReaches_map hf hmarks hu h
    exact findStep_eq hy (findReaches_map hf hmarks hu (findStep_spec h))
  · have hy : ¬∃! z, FindReaches y (f ⟨u, hu⟩).1 z := by
      intro hy
      apply h
      simpa only [f.symm_apply_apply] using existsUnique_findReaches_map
        (isRootedTreeIso_symm hf) (hmarks_symm hf hmarks) (f ⟨u, hu⟩).2 hy
    rw [findStep_eq_self hy]
    simp only [findStep_eq_self h]
section
variable {x y : EdgeMarkedTree ℝ}
variable {f : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u}}
variable (hf : IsRootedTreeIso f)
variable (hmarks : ∀ (u : Address) (hu : Present x.1 u), u ≠ [] →
    x.2 u = y.2 (f ⟨u, hu⟩).1)
include hf hmarks
private theorem ofindReaches_map
 {v w : Address} (hv : Present x.1 v)
    (h : OFindReaches x v w) : OFindReaches y (f ⟨v, hv⟩).1
      (f ⟨w, by obtain ⟨bound, _, hp, _⟩ := h; exact hp⟩).1 := by
  obtain ⟨bound, hc, hp, ht⟩ := h
  exact explorationReaches_map hf hmarks hv hc hp ht
private theorem existsUnique_ofindReaches_map
 {v : Address} (hv : Present x.1 v)
    (h : ∃! z, OFindReaches x v z) : ∃! z, OFindReaches y (f ⟨v, hv⟩).1 z := by
  obtain ⟨w, hw, huniq⟩ := h
  refine ⟨(f ⟨w, (by obtain ⟨bound, _, hp, _⟩ := hw; exact hp)⟩).1,
    ofindReaches_map hf hmarks hv hw, fun z hz => ?_⟩
  have hzback := ofindReaches_map (isRootedTreeIso_symm hf)
    (hmarks_symm hf hmarks) (f ⟨v, hv⟩).2 hz
  have hzback' : OFindReaches x v (f.symm ⟨z, (by
      obtain ⟨bound, _, hp, _⟩ := hz; exact hp)⟩).1 := by
    simpa only [f.symm_apply_apply] using hzback
  have heq := huniq _ hzback'
  have heq' : f.symm ⟨z, (by obtain ⟨bound, _, hp, _⟩ := hz; exact hp)⟩ =
      (⟨w, (by obtain ⟨bound, _, hp, _⟩ := hw; exact hp)⟩ :
        {u // Present x.1 u}) := Subtype.ext heq
  have heq'' := congrArg (fun a => (f a).1) heq'
  simpa only [f.apply_symm_apply] using heq''
private theorem ofindStep_map
 (u : Address) (hu : Present x.1 u) :
    ofindStep y (f ⟨u, hu⟩).1 = (f ⟨ofindStep x u, ofindStep_present x hu⟩).1 := by
  by_cases h : ∃! z, OFindReaches x u z
  · have hy := existsUnique_ofindReaches_map hf hmarks hu h
    exact ofindStep_eq hy (ofindReaches_map hf hmarks hu (ofindStep_spec h))
  · have hy : ¬∃! z, OFindReaches y (f ⟨u, hu⟩).1 z := by
      intro hy
      apply h
      simpa only [f.symm_apply_apply] using existsUnique_ofindReaches_map
        (isRootedTreeIso_symm hf) (hmarks_symm hf hmarks) (f ⟨u, hu⟩).2 hy
    rw [ofindStep_eq_self hy]
    simp only [ofindStep_eq_self h]
private theorem findIterate_map
 (i : ℕ) (u : Address) (hu : Present x.1 u) :
    ∃ hu' : Present x.1 ((findStep x)^[i] u),
      (findStep y)^[i] (f ⟨u, hu⟩).1 = (f ⟨(findStep x)^[i] u, hu'⟩).1 := by
  induction i generalizing u with
  | zero => exact ⟨hu, rfl⟩
  | succ i ih =>
    obtain ⟨hi, hiter⟩ := ih (findStep x u) (findStep_present x hu)
    refine ⟨hi, ?_⟩
    rw [Function.iterate_succ_apply, findStep_map_iso hf hmarks u hu]
    exact hiter
private theorem ofindIterate_map
 (i : ℕ) (u : Address) (hu : Present x.1 u) :
    ∃ hu' : Present x.1 ((ofindStep x)^[i] u),
      (ofindStep y)^[i] (f ⟨u, hu⟩).1 = (f ⟨(ofindStep x)^[i] u, hu'⟩).1 := by
  induction i generalizing u with
  | zero => exact ⟨hu, rfl⟩
  | succ i ih =>
    obtain ⟨hi, hiter⟩ := ih (ofindStep x u) (ofindStep_present x hu)
    refine ⟨hi, ?_⟩
    rw [Function.iterate_succ_apply, ofindStep_map hf hmarks u hu]
    exact hiter
end
/-- A client-supplied rooted marked graph equivalence transports every finite composite label. -/
theorem findOFindLabel_map_iso {x y : EdgeMarkedTree ℝ}
    {f : {u : Address // Present x.1 u} ≃ {u : Address // Present y.1 u}}
    (hf : IsRootedTreeIso f)
    (hmarks : ∀ (u : Address) (hu : Present x.1 u), u ≠ [] →
      x.2 u = y.2 (f ⟨u, hu⟩).1)
    (k k' : ℕ) (u : Address) (hu : Present x.1 u) :
    findOFindLabel k k' x u = findOFindLabel k k' y (f ⟨u, hu⟩).1 := by
  have hroot : (f ⟨[], present_nil x.1⟩).1 = [] := congrArg Subtype.val hf.1
  have hfLabel : findLabel k x u = findLabel k y (f ⟨u, hu⟩).1 := by
    unfold findLabel
    apply congrArg (fun o : Option ℕ => o.map (fun i => (i : ℤ) + 1))
    apply List.find?_congr
    intro i _
    obtain ⟨hi', hiter⟩ := findIterate_map hf hmarks i [] (present_nil x.1)
    rw [hroot] at hiter
    by_cases heq : (findStep x)^[i] [] = u
    · have heq' : (findStep y)^[i] [] = (f ⟨u, hu⟩).1 := by
        exact hiter.trans (congrArg (fun a => (f a).1) (Subtype.ext heq))
      simp only [heq, heq', decide_true]
    · have heq' : (findStep y)^[i] [] ≠ (f ⟨u, hu⟩).1 := by
        intro hy
        apply heq
        rw [hiter] at hy
        exact congrArg Subtype.val (f.injective (Subtype.ext hy))
      simp only [heq, heq', decide_false]
  have hoLabel : ofindLabel k' x u = ofindLabel k' y (f ⟨u, hu⟩).1 := by
    unfold ofindLabel
    apply congrArg (fun o : Option ℕ => o.map (fun i => -(i : ℤ)))
    apply List.find?_congr
    intro i _
    obtain ⟨hi', hiter⟩ := ofindIterate_map hf hmarks (i + 1) [] (present_nil x.1)
    rw [hroot] at hiter
    by_cases heq : (ofindStep x)^[i + 1] [] = u
    · have heq' : (ofindStep y)^[i + 1] [] = (f ⟨u, hu⟩).1 := by
        exact hiter.trans (congrArg (fun a => (f a).1) (Subtype.ext heq))
      simp only [heq, heq', decide_true]
    · have heq' : (ofindStep y)^[i + 1] [] ≠ (f ⟨u, hu⟩).1 := by
        intro hy
        apply heq
        rw [hiter] at hy
        exact congrArg Subtype.val (f.injective (Subtype.ext hy))
      simp only [heq, heq', decide_false]
  exact congrArg₂ (· <|> ·) hfLabel hoLabel
end BGW.Spine
end
