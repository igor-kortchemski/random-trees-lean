/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxClock
import BGW.Fragmentation.CayleyCutComparisonAuxPrefixDeadline
import BGW.Fragmentation.CayleyCutComparisonAuxPrefixReplay
import BGW.Fragmentation.CayleyCutComparisonAuxGraph
import BGW.Fragmentation.CayleyCutComparisonAuxHistoryFirst

/-! Replay of the live Cayley clock trajectory from a clocked recursive history. -/

@[expose] public section

namespace BGW.Fragmentation

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance BGW.Probability
open CayleyCutComparisonAux

noncomputable section

/-- The original edge removed at a recorded detached block. -/
private def FirstCallHistory.cutEdge {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (h : FirstCallHistory s) (j : Fin s.q) : Sym2 (Fin n) :=
  s((h.blocks.detachedRoot j).1, (h.attachment j).1)
/-- Membership in the current pivot component before detached block `j` is cut. -/
private abbrev OrderedBlockShape.InSuffix {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (j : Fin (s.q + 1)) (u : Fin n) : Prop :=
  ∃ ℓ : Fin (s.q + 1), j ≤ ℓ ∧ u ∈ (s.blocks ℓ).vertices

/-- A live call is specified by its current vertices and their inherited target order. -/
private abbrev LiveCall (n : ℕ) := Finset (Fin n) × List (Fin n)
/-- A state records every live call and the preceding winner with its pre-jump call. -/
private structure CayleyClockState (n : ℕ) where
  live : List (LiveCall n)
  last : Option (LiveCall n × CayleyClockLabel n)

private instance (n : ℕ) : MeasurableSpace (CayleyClockState n) := ⊤

private instance (n : ℕ) : DiscreteMeasurableSpace (CayleyClockState n) := ⟨fun _ => trivial⟩
/-- Tie-breaking order on the finite clock labels. -/
local instance (n : ℕ) : LinearOrder (CayleyClockLabel n) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
/-- An original edge within the live component or the active stop of its pivot. -/
private def liveCallUses {n : ℕ} (tree : LabelledTree n) (call : LiveCall n) :
    CayleyClockLabel n → Prop
  | .inl edge => edge ∈ tree.1.edgeSet ∧ ∀ v ∈ edge, v ∈ call.1
  | .inr pivot => call.2.head? = some pivot

open scoped Classical in
/-- Delete the winning edge in its live component and continue on the pivot side. Activate the
detached call exactly when its filtered target list is nonempty. -/
private def splitLiveCall {n : ℕ} (tree : LabelledTree n) (call : LiveCall n)
    (edge : Sym2 (Fin n)) : List (LiveCall n) :=
  match call.2.head? with
  | none => []
  | some pivot =>
    let graph := (tree.1.induce (call.1 : Set (Fin n))).spanningCoe.deleteEdges {edge}
    let stay := call.1.filter fun v => graph.Reachable pivot v
    let detached := call.1 \ stay
    let stayTargets := call.2.filter fun v => v ∈ stay
    let detachedTargets := call.2.filter fun v => v ∈ detached
    if detachedTargets.isEmpty then [(stay, stayTargets)]
    else [(stay, stayTargets), (detached, detachedTargets)]

open scoped Classical in
/-- At each global jump, only the winner's component changes. A stop retires that component.
When two sides continue, both retain their edge clocks and the pivot side retains its stop. -/
private def cayleyClockSpec {n : ℕ} (tree : LabelledTree n)
    (lam : ℝ) (hlam : 0 < lam) :
    CompetingClockSpec (CayleyClockState n) (CayleyClockLabel n) where
  rate := fun _ => lam
  rate_pos := fun _ => hlam
  active := fun state => Finset.univ.filter fun label =>
    ∃ call ∈ state.live, liveCallUses tree call label
  next := fun state label =>
    match state.live.find? (fun call => decide (liveCallUses tree call label)) with
    | none => state
    | some call =>
      let remaining := state.live.erase call
      let continuing := match label with
        | .inl edge => splitLiveCall tree call edge
        | .inr _ => []
      ⟨remaining ++ continuing, some (call, label)⟩
/-- The full input block starts the first call if there is at least one target. -/
private def initialCayleyClockState {n k : ℕ} (targets : Fin k → Fin n) : CayleyClockState n :=
  let marks := canonicalTargets targets
  ⟨if marks.isEmpty then [] else [(Finset.univ, marks)], none⟩

section

/-- Decidable equality for Cayley clock labels, inherited from their local linear order. -/
local instance (n : ℕ) : DecidableEq (CayleyClockLabel n) :=
  (inferInstance : LinearOrder (CayleyClockLabel n)).toDecidableEq

private def LiveCall.WellFormed {n : ℕ} (tree : LabelledTree n) (call : LiveCall n) : Prop :=
  (∀ a ∈ call.2, a ∈ call.1) ∧ (tree.1.induce (call.1 : Set (Fin n))).Preconnected ∧
    call.2 ≠ []

private abbrev disjointCalls {n : ℕ} (a b : LiveCall n) := Disjoint a.1 b.1

private theorem splitLiveCall_facts {n : ℕ} {tree : LabelledTree n} {call : LiveCall n}
    (hc : call.WellFormed tree) {edge : Sym2 (Fin n)}
    (he : liveCallUses tree call (.inl edge)) :
    let split := splitLiveCall tree call edge
    split.Pairwise disjointCalls ∧ ∀ child ∈ split,
      child.WellFormed tree ∧ child.1 ⊆ call.1 ∧ ¬liveCallUses tree child (.inl edge) ∧
        ∀ x, call.2.head? = some x → x ∈ child.1 → child.2.head? = some x := by
  classical
  rcases call with ⟨V, marks⟩
  cases marks with
  | nil => simp [splitLiveCall]
  | cons x marks =>
    induction edge using Sym2.ind with
    | h u v =>
      let H := (tree.1.induce (V : Set (Fin n))).spanningCoe.deleteEdges {s(u, v)}
      let stay := V.filter (H.Reachable x)
      let gone := V \ stay
      let left : LiveCall n := (stay, (x :: marks).filter fun a => a ∈ stay)
      let right : LiveCall n := (gone, (x :: marks).filter fun a => a ∈ gone)
      have hstay : (stay : Set (Fin n)) = {a ∈ (V : Set (Fin n)) | H.Reachable x a} := by
        ext a
        simp [stay]
      have hgone : (gone : Set (Fin n)) = (V : Set (Fin n)) \ stay := by
        ext a
        simp [gone]
      obtain ⟨hedge, hends⟩ := he
      have hb := SimpleGraph.isAcyclic_iff_forall_isBridge.mp tree.property.isAcyclic hedge
      have hs := CayleyCutComparisonAux.cut_side_properties
        (hc.1 x (by simp)) (hends u (by simp)) (hends v (by simp)) hc.2.1 hb
      let S : Set (Fin n) := {a ∈ (V : Set (Fin n)) | H.Reachable x a}
      let D : Set (Fin n) := (V : Set (Fin n)) \ S
      change (u ∈ S ∧ v ∈ D ∨ v ∈ S ∧ u ∈ D) ∧
        (tree.1.induce S).Preconnected ∧ (tree.1.induce D).Preconnected at hs
      have hD : (gone : Set (Fin n)) = D := hgone.trans (congrArg (_ \ ·) hstay)
      have hS : (stay : Set (Fin n)) = S := hstay
      rw [← hD, ← hS] at hs
      have hd : Disjoint stay gone := Finset.disjoint_sdiff
      have hx : x ∈ stay := Finset.mem_filter.mpr ⟨hc.1 x (by simp), .rfl⟩
      have hfLeft : left.WellFormed tree ∧ left.1 ⊆ V ∧
          ¬liveCallUses tree left (.inl s(u, v)) ∧
            ∀ a, (x :: marks).head? = some a → a ∈ left.1 → left.2.head? = some a := by
        refine ⟨⟨fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2, hs.2.1,
          by simp [left, hx]⟩,
          Finset.filter_subset _ _, ?_, ?_⟩
        · intro h
          rcases hs.1 with hsep | hsep
          · exact Finset.disjoint_left.mp hd (h.2 v (by simp)) hsep.2
          · exact Finset.disjoint_left.mp hd (h.2 u (by simp)) hsep.2
        · intro a ha _
          have heq : a = x := by simpa [eq_comm] using ha
          subst a
          simp [left, hx]
      have hfRight (hn : right.2.isEmpty = false) :
          right.WellFormed tree ∧ right.1 ⊆ V ∧
          ¬liveCallUses tree right (.inl s(u, v)) ∧
            ∀ a, (x :: marks).head? = some a → a ∈ right.1 → right.2.head? = some a := by
        refine ⟨⟨fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2, hs.2.2,
          fun he => by simp [he] at hn⟩,
          Finset.sdiff_subset, ?_, ?_⟩
        · intro h
          rcases hs.1 with hsep | hsep
          · exact Finset.disjoint_left.mp hd hsep.1 (h.2 u (by simp))
          · exact Finset.disjoint_left.mp hd hsep.1 (h.2 v (by simp))
        · intro a ha hmem
          have heq : a = x := by simpa [eq_comm] using ha
          subst a
          exact (Finset.disjoint_left.mp hd hx hmem).elim
      change (splitLiveCall tree (V, x :: marks) s(u, v)).Pairwise disjointCalls ∧ _
      rw [show splitLiveCall tree (V, x :: marks) s(u, v) =
        (if right.2.isEmpty then [left] else [left, right]) from rfl]
      split
      · simpa only [List.pairwise_singleton, List.mem_singleton, forall_eq, true_and] using hfLeft
      · rename_i hn
        refine ⟨List.pairwise_pair.mpr hd, ?_⟩
        intro child hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact hfLeft
        · exact hfRight (Bool.eq_false_of_not_eq_true hn)

private theorem disjoint_of_mem_calls {n : ℕ} {l : List (LiveCall n)}
    (hl : l.Pairwise disjointCalls) {a b : LiveCall n} (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) : Disjoint a.1 b.1 := by
  have hp := hl.imp (S := fun u v => u = v ∨ disjointCalls u v) Or.inr
  have hflip := hp.imp (S := fun u v => v = u ∨ disjointCalls v u)
    (fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
  have h := List.Pairwise.forall_of_forall_of_flip
    (R := fun u v : LiveCall n => u = v ∨ disjointCalls u v)
    (fun _ _ => Or.inl rfl) hp hflip ha hb
  exact h.resolve_left hne

private structure CayleyClockInvariant {n : ℕ} (tree : LabelledTree n)
    (state : CayleyClockState n) (used : Finset (CayleyClockLabel n)) : Prop where
  disjoint : state.live.Pairwise disjointCalls
  wellFormed : ∀ call ∈ state.live, call.WellFormed tree
  usedStop : ∀ call ∈ state.live, ∀ x ∈ call.1, Sum.inr x ∈ used → call.2.head? = some x
  activeUsed : ∀ call ∈ state.live, ∀ l, liveCallUses tree call l → l ∈ used

private theorem active_cayleyClockSpec {n : ℕ} {tree : LabelledTree n} {lam : ℝ} {hlam}
    {state : CayleyClockState n} {l : CayleyClockLabel n} :
    l ∈ (cayleyClockSpec tree lam hlam).active state ↔
      ∃ call ∈ state.live, liveCallUses tree call l := by
  simp [cayleyClockSpec]

private theorem mem_of_call_head {n : ℕ} {d : LiveCall n} {x : Fin n}
    (hh : d.2.head? = some x) : x ∈ d.2 :=
  List.mem_of_mem_head? (by rw [hh]; simp)

private theorem cayleyClockInvariant_step {n : ℕ} {tree : LabelledTree n} {lam : ℝ}
    {hlam : 0 < lam} {state : CayleyClockState n} {used : Finset (CayleyClockLabel n)}
    (h : CayleyClockInvariant tree state used)
    (w : ↥((cayleyClockSpec tree lam hlam).active state)) :
    let S := cayleyClockSpec tree lam hlam
    let next := S.next state w
    CayleyClockInvariant tree next (used ∪ S.active next) ∧
      S.active next ⊆ (S.active state).erase w ∪ (used ∪ S.active state)ᶜ := by
  classical
  let S := cayleyClockSpec tree lam hlam
  let next := S.next state w
  let test (call : LiveCall n) := decide (liveCallUses tree call w)
  have he : ∃ call ∈ state.live, liveCallUses tree call w :=
    active_cayleyClockSpec.mp w.property
  obtain ⟨old, hfind⟩ : ∃ old, state.live.find? test = some old := by
    rcases hf : state.live.find? test with _ | old
    · obtain ⟨c, hc, hw⟩ := he
      exact ((List.find?_eq_none.mp hf) c hc (by simpa [test] using hw)).elim
    · exact ⟨old, rfl⟩
  have hm := List.mem_of_find?_eq_some hfind
  have hw : liveCallUses tree old w := of_decide_eq_true (List.find?_some (p := test) hfind)
  let rest := state.live.erase old
  let split := match w.val with
    | .inl edge => splitLiveCall tree old edge
    | .inr _ => []
  have hnext : next.live = rest ++ split := by
    change (match state.live.find? test with | none => state | some old' => _).live = _
    rw [hfind]
  have hsplit : split.Pairwise disjointCalls ∧ ∀ child ∈ split,
      child.WellFormed tree ∧ child.1 ⊆ old.1 ∧ ¬liveCallUses tree child w ∧
        ∀ x, old.2.head? = some x → x ∈ child.1 → child.2.head? = some x := by
    cases hv : w.val with
    | inl edge =>
      simpa only [split, hv] using splitLiveCall_facts (h.wellFormed old hm) (hv ▸ hw)
    | inr x => simp [split, hv]
  have hnodup : state.live.Nodup := by
    apply h.disjoint.imp_of_mem
    intro a b ha _ hd heq
    subst b
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h.wellFormed a ha).2.2
    exact Finset.disjoint_left.mp hd ((h.wellFormed a ha).1 x hx)
      ((h.wellFormed a ha).1 x hx)
  have hrest (c : LiveCall n) (hc : c ∈ rest) : Disjoint c.1 old.1 :=
    disjoint_of_mem_calls h.disjoint (List.mem_of_mem_erase hc) hm
      (fun heq => hnodup.not_mem_erase (heq ▸ hc))
  have hd : next.live.Pairwise disjointCalls := by
    rw [hnext, List.pairwise_append]
    exact ⟨h.disjoint.erase _, hsplit.1, fun c hc d hd =>
      (hrest c hc).mono_right (hsplit.2 d hd).2.1⟩
  have hform : ∀ c ∈ next.live, c.WellFormed tree := by
    rw [hnext]
    intro c hc
    exact (List.mem_append.mp hc).elim
      (fun hc => h.wellFormed c (List.mem_of_mem_erase hc)) (fun hc => (hsplit.2 c hc).1)
  have hparent : ∀ c ∈ next.live, ∃ d ∈ state.live, c.1 ⊆ d.1 ∧
      ∀ x, d.2.head? = some x → x ∈ c.1 → c.2.head? = some x := by
    rw [hnext]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ⟨c, List.mem_of_mem_erase hc, Finset.Subset.rfl, fun _ h _ => h⟩
    · exact ⟨old, hm, (hsplit.2 c hc).2.1, (hsplit.2 c hc).2.2.2⟩
  have hwGone (c : LiveCall n) (hc : c ∈ next.live) : ¬liveCallUses tree c w := by
    rw [hnext] at hc
    rcases List.mem_append.mp hc with hc | hc
    · intro hwc
      cases wv : w.val with
      | inl e =>
        induction e using Sym2.ind with
        | h u v =>
          rw [wv] at hw hwc
          exact Finset.disjoint_left.mp (hrest c hc) (hwc.2 u (by simp)) (hw.2 u (by simp))
      | inr x =>
        rw [wv] at hw hwc
        exact Finset.disjoint_left.mp (hrest c hc)
          ((h.wellFormed c (List.mem_of_mem_erase hc)).1 x (mem_of_call_head hwc))
          ((h.wellFormed old hm).1 x (mem_of_call_head hw))
    · exact (hsplit.2 c hc).2.2.1
  refine ⟨⟨hd, hform, ?_, ?_⟩, ?_⟩
  · intro c hc x hx hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨d, hdm, hsub, hhead⟩ := hparent c hc
      exact hhead x (h.usedStop d hdm x (hsub hx) hu) hx
    · obtain ⟨d, hdm, hhead⟩ := active_cayleyClockSpec.mp hu
      by_cases he : c = d
      · exact he.symm ▸ hhead
      · exact (Finset.disjoint_left.mp (disjoint_of_mem_calls hd hc hdm he) hx
          ((hform d hdm).1 x (mem_of_call_head hhead))).elim
  · exact fun c hc l hl => Finset.mem_union_right _ (active_cayleyClockSpec.mpr ⟨c, hc, hl⟩)
  · intro l hl
    obtain ⟨c, hc, hcl⟩ := active_cayleyClockSpec.mp hl
    obtain ⟨d, hdm, hsub, _⟩ := hparent c hc
    have hne : l ≠ w := fun he => hwGone c hc (he ▸ hcl)
    by_cases hold : l ∈ used
    · apply Finset.mem_union_left
      refine Finset.mem_erase.mpr ⟨hne, active_cayleyClockSpec.mpr ⟨d, hdm, ?_⟩⟩
      cases l with
      | inl e => exact ⟨hcl.1, fun v hv => hsub (hcl.2 v hv)⟩
      | inr x => exact h.usedStop d hdm x (hsub ((hform c hc).1 x
          (mem_of_call_head hcl))) hold
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr (fun hm =>
        (Finset.mem_union.mp hm).elim hold (fun hl =>
          let ⟨c, hc, hcl⟩ := active_cayleyClockSpec.mp hl
          hold (h.activeUsed c hc _ hcl))))

/-- Any newly activated stop belongs to a pivot that has never been active before. Continuing
edges were active before the cut and no retired edge or stop is ever reactivated. -/
private theorem cayleyClockSpec_fresh {n k : ℕ} (tree : LabelledTree n)
    (targets : Fin k → Fin n) (lam : ℝ) (hlam : 0 < lam) :
    (cayleyClockSpec tree lam hlam).Fresh (initialCayleyClockState targets) := by
  classical
  let S := cayleyClockSpec tree lam hlam
  let init := initialCayleyClockState targets
  apply S.fresh_of_invariant init (CayleyClockInvariant tree)
  · refine ⟨?_, ?_, ?_, fun c hc l hl => active_cayleyClockSpec.mpr ⟨c, hc, hl⟩⟩
    · change (if (canonicalTargets targets).isEmpty then [] else [_]).Pairwise _
      split <;> simp
    · intro c hc
      change c ∈ (if (canonicalTargets targets).isEmpty then [] else [_]) at hc
      split at hc
      · simp at hc
      · rename_i hne
        simp only [List.mem_singleton] at hc
        subst c
        refine ⟨fun _ _ => Finset.mem_univ _, ?_, fun he => hne (List.isEmpty_iff.mpr he)⟩
        let embed : tree.val →g (tree.val.induce (Finset.univ : Finset (Fin n))) :=
          ⟨fun a => ⟨a, Finset.mem_univ a⟩, fun h => h⟩
        intro u v
        exact (tree.property.connected u.val v.val).map embed
    · intro c hc x _ hu
      obtain ⟨d, hd, hx⟩ := active_cayleyClockSpec.mp hu
      change c ∈ (if (canonicalTargets targets).isEmpty then [] else [_]) at hc
      change d ∈ (if (canonicalTargets targets).isEmpty then [] else [_]) at hd
      split at hc
      · simp at hc
      · rename_i hne
        simp [hne] at hc hd
        exact (hc.trans hd.symm).symm ▸ hx
  · exact fun _ _ h w => (cayleyClockInvariant_step h w).1
  · exact fun _ _ h w => (cayleyClockInvariant_step h w).2

end

open scoped Classical in
/-- The history records each event's absolute time, pre-jump live call and winner. Events from
different calls may interleave, so this traversal keeps an unordered list of records. -/
private def recordedClockEvents {n : ℕ} (edgeClock : Sym2 (Fin n) → ℝ)
    (stopClock : Fin n → ℝ) :
    RawCallHistory n → ℝ → List (ℝ × (LiveCall n × CayleyClockLabel n)) :=
  RawCallHistory.rec (motive_1 := fun _ => ℝ → List (ℝ × (LiveCall n × CayleyClockLabel n)))
    (motive_2 := fun _ => Option (ℝ → List (ℝ × (LiveCall n × CayleyClockLabel n))))
    (fun V targets x s first _ child_events activation =>
      let marks := targets.map Subtype.val
      let liveCall (j : Fin (s.q + 1)) : LiveCall n :=
        (V.filter (s.InSuffix j), marks.filter (s.InSuffix j))
      ((List.finRange s.q).map fun j =>
        (edgeClock (first.cutEdge j), (liveCall j.castSucc, .inl (first.cutEdge j)))) ++
      [(activation + stopClock x.1, (liveCall (Fin.last s.q), .inr x.1))] ++
      (List.finRange s.q).flatMap (fun j =>
        ((child_events j).map (fun events => events (edgeClock (first.cutEdge j)))).getD []))
    Option.none (fun _ events => some events)

open scoped Classical in
private def suffixCall {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (marks : List V) (j : Fin (s.q + 1)) : LiveCall n :=
  (V.filter (s.InSuffix j), (marks.map Subtype.val).filter (s.InSuffix j))

open scoped Classical in
private def detachedCall {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (marks : List V) (j : Fin s.q) : LiveCall n :=
  let D := (s.blocks j.castSucc).vertices
  (D, (marks.map Subtype.val).filter fun v => v ∈ D)

private theorem subset_suffixCall {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {i j : Fin (s.q + 1)} (h : i ≤ j) {v : Fin n}
    (hv : s.InSuffix j v) : s.InSuffix i v :=
  hv.imp fun _ hl => ⟨h.trans hl.1, hl.2⟩

private theorem mem_suffixCall {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {j : Fin (s.q + 1)} {v : Fin n} {marks : List V} :
    v ∈ (suffixCall s marks j).1 ↔ s.InSuffix j v := by
  classical
  unfold suffixCall
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨(s.cover _).mpr
    (h.imp fun _ hl => hl.2), h⟩⟩

private theorem before_after_call_split {n : ℕ} (tree : LabelledTree n)
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hg : f.input.val = tree.val.comap Subtype.val) (hf : f.Valid)
    (marks : List V) (hm : marks.head? = some x) (j : Fin s.q) :
    splitLiveCall tree (suffixCall s marks j.castSucc)
        s((f.blocks.detachedRoot j).val, (f.attachment j).val) =
      let d := detachedCall s marks j
      if d.2.isEmpty then [suffixCall s marks j.succ] else [suffixCall s marks j.succ, d] := by
  classical
  let before := suffixCall s marks j.castSucc
  let after := suffixCall s marks j.succ
  let detached := detachedCall s marks j
  let e := s((f.blocks.detachedRoot j).val, (f.attachment j).val)
  let H := (tree.val.induce (before.1 : Set (Fin n))).spanningCoe.deleteEdges {e}
  have hroot : s.InSuffix j.castSucc x.val := ⟨_, Fin.le_last _, s.terminal_mem⟩
  have hh : before.2.head? = some x.val := by
    cases marks with
    | nil => cases hm
    | cons y ys =>
      have hy : y = x := Option.some.inj hm
      subst y
      simp [before, suffixCall, hroot]
  obtain ⟨hS, hD⟩ := CayleyCutComparisonAux.historySuffix_split hg hf j
  change before.1.filter (fun v => H.Reachable x.val v) = after.1 at hS
  change before.1 \ after.1 = detached.1 at hD
  have hstay : before.2.filter (fun v => v ∈ after.1) = after.2 := by
    simp only [before, after, suffixCall, List.filter_filter]
    apply List.filter_congr
    intro v _
    have h := mem_suffixCall (s := s) (j := j.succ) (v := v) (marks := marks)
    change v ∈ V.filter (s.InSuffix j.succ) ↔ _ at h
    by_cases hv : s.InSuffix j.succ v
    · simp [hv, h, subset_suffixCall (i := j.castSucc) (Nat.le_succ j.val) hv]
    · simp [hv, h]
  have hgone : before.2.filter (fun v => v ∈ detached.1) = detached.2 := by
    simp only [before, detached, suffixCall, detachedCall, List.filter_filter]
    apply List.filter_congr
    intro v _
    by_cases hv : v ∈ (s.blocks j.castSucc).vertices
    · have hp : s.InSuffix j.castSucc v := ⟨_, le_rfl, hv⟩
      simp [hp, hv]
    · simp [hv]
  change splitLiveCall tree before e = _
  unfold splitLiveCall
  rw [hh]
  change (if (before.2.filter fun v => v ∈ before.1 \ before.1.filter
      (fun z => H.Reachable x.val z)).isEmpty then _ else _) = _
  rw [hS, hD, hstay, hgone]


private theorem suffixCall_head {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {marks : List V} (hm : marks.head? = some x)
    (j : Fin (s.q + 1)) : (suffixCall s marks j).2.head? = some x.val := by
  have hx : s.InSuffix j x.val := ⟨_, Fin.le_last _, s.terminal_mem⟩
  cases marks with
  | nil => cases hm
  | cons y ys =>
    have hy : y = x := Option.some.inj hm
    subst y
    simp [suffixCall, hx]

private theorem suffixCall_zero {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (marks : List V) :
    suffixCall s marks 0 = (V, marks.map Subtype.val) := by
  classical
  have h (u : Fin n) (hu : u ∈ V) : s.InSuffix 0 u := by
    obtain ⟨j, hj⟩ := (s.cover u).mp hu
    exact ⟨j, Fin.zero_le _, hj⟩
  apply Prod.ext
  · exact Finset.filter_eq_self.mpr h
  · apply List.filter_eq_self.mpr
    intro u hu
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
    simp [h _ v.property]

private theorem cutWins_suffixCall {n : ℕ} (tree : LabelledTree n)
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hg : f.input.val = tree.val.comap Subtype.val) (hf : f.Valid)
    {marks : List V} (hm : marks.head? = some x)
    (ξ : CayleyClockLabel n → ℝ) (start : Option (Sym2 (Fin n)))
    (hc : f.ClockedBy (fun e => ξ (.inl e)) (fun v => ξ (.inr v))
      (start.elim 0 (fun e => ξ (.inl e)))) (j : Fin s.q) :
    let call := suffixCall s marks j.castSucc
    let win : CayleyClockLabel n := .inl (f.cutEdge j)
    liveCallUses tree call win ∧
      ∀ l, liveCallUses tree call l → l ≠ win →
        replayDeadline ξ start win < replayDeadline ξ start l := by
  classical
  have hclock := (f.clockedBy_iff _ _ _).mp hc
  refine ⟨?_, ?_⟩
  · let w := f.blocks.detachedRoot j
    let y := f.attachment j
    have hadj := hf.2.2.1 j
    rw [hg] at hadj
    refine ⟨(SimpleGraph.mem_edgeSet (G := tree.val)).mpr hadj, ?_⟩
    intro v hv
    change v ∈ s(w.val, y.val) at hv
    rcases (Sym2.mem_iff.mp hv) with rfl | rfl
    · exact mem_suffixCall.mpr ⟨_, le_rfl, w.property⟩
    · obtain ⟨l, hl, hy⟩ := hf.2.1 j
      exact mem_suffixCall.mpr ⟨l, (show j.castSucc ≤ j.succ from Nat.le_succ _).trans hl, hy⟩
  · intro l hl hne
    cases l with
    | inr y =>
      have hy : y = x.val := Option.some.inj (hl.symm.trans (suffixCall_head hm j.castSucc))
      subst y
      exact hclock.2.1 j
    | inl edge =>
      induction edge using Sym2.ind with
      | h u v =>
        let a : V := ⟨u, (Finset.mem_filter.mp (hl.2 u (by simp))).1⟩
        let b : V := ⟨v, (Finset.mem_filter.mp (hl.2 v (by simp))).1⟩
        have hadj : f.input.val.Adj a b := by
          rw [hg]
          exact (SimpleGraph.mem_edgeSet (G := tree.val)).mp hl.1
        exact hclock.2.2.1 j a b hadj (mem_suffixCall.mp (hl.2 u (by simp)))
          (mem_suffixCall.mp (hl.2 v (by simp))) (fun he => hne (congrArg Sum.inl he.symm))

private theorem stopWins_suffixCall {n : ℕ} (tree : LabelledTree n)
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hg : f.input.val = tree.val.comap Subtype.val) {marks : List V} (hm : marks.head? = some x)
    (ξ : CayleyClockLabel n → ℝ) (start : Option (Sym2 (Fin n)))
    (hc : f.ClockedBy (fun e => ξ (.inl e)) (fun v => ξ (.inr v))
      (start.elim 0 (fun e => ξ (.inl e)))) :
    let call := suffixCall s marks (Fin.last s.q)
    let win : CayleyClockLabel n := .inr x.val
    liveCallUses tree call win ∧
      ∀ l, liveCallUses tree call l → l ≠ win →
        replayDeadline ξ start win < replayDeadline ξ start l := by
  classical
  have hclock := (f.clockedBy_iff _ _ _).mp hc
  have hterm (u : Fin n) (hu : u ∈ (suffixCall s marks (Fin.last s.q)).1) :
      u ∈ (s.blocks (Fin.last s.q)).vertices := by
    obtain ⟨j, hj, hm⟩ := mem_suffixCall.mp hu
    rwa [le_antisymm (Fin.le_last j) hj] at hm
  refine ⟨suffixCall_head hm _, ?_⟩
  intro l hl hne
  cases l with
  | inr y =>
    exact (hne (congrArg Sum.inr
      (Option.some.inj (hl.symm.trans (suffixCall_head hm _))))).elim
  | inl edge =>
    induction edge using Sym2.ind with
    | h u v =>
      let a : V := ⟨u, (Finset.mem_filter.mp (hl.2 u (by simp))).1⟩
      let b : V := ⟨v, (Finset.mem_filter.mp (hl.2 v (by simp))).1⟩
      have hadj : f.input.val.Adj a b := by
        rw [hg]
        exact (SimpleGraph.mem_edgeSet (G := tree.val)).mp hl.1
      exact hclock.2.2.2 a b hadj (hterm u (hl.2 u (by simp))) (hterm v (hl.2 v (by simp)))

private abbrev ClockOrigin (n : ℕ) := Option (Sym2 (Fin n))

private abbrev CayleyPending (n : ℕ) :=
  PendingCall (LiveCall n) (ClockOrigin n) (CayleyClockLabel n)

private def replacementCalls {n : ℕ} (tree : LabelledTree n) (c : LiveCall n) :
    CayleyClockLabel n → List (LiveCall n)
  | .inl e => splitLiveCall tree c e
  | .inr _ => []

private abbrev IsCayleyScheduled {n : ℕ} (tree : LabelledTree n) (ξ : CayleyClockLabel n → ℝ) :=
  ClockSchedule (liveCallUses tree) (replacementCalls tree) (replayDeadline ξ) ξ

private def pendingHistory {n : ℕ} (ξ : CayleyClockLabel n → ℝ)
    (h : RawCallHistory n) (start : ClockOrigin n) : CayleyPending n :=
  ⟨(h.vertices, h.targets), start, recordedClockEvents (fun e => ξ (.inl e))
    (fun x => ξ (.inr x)) h (start.elim 0 (fun e => ξ (.inl e)))⟩

private theorem input_graph_of_heq {n : ℕ} {G : SimpleGraph (Fin n)}
    {U V : Finset (Fin n)} (h : U = V) {u : CayleyTreeOn U} {v : CayleyTreeOn V}
    (huv : HEq u v) (hv : v.val = G.comap Subtype.val) : u.val = G.comap Subtype.val := by
  subst V
  rwa [eq_of_heq huv]

private theorem childInput_eq {n : ℕ} (tree : LabelledTree n) {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (f : FirstCallHistory s)
    (hg : f.input.val = tree.val.comap Subtype.val) (hf : f.Valid) (j : Fin s.q) :
    (f.blocks.trees j.castSucc).val = tree.val.comap Subtype.val := by
  ext u v
  let p : V := ⟨u.val, (s.cover _).mpr ⟨_, u.property⟩⟩
  let q : V := ⟨v.val, (s.cover _).mpr ⟨_, v.property⟩⟩
  have hh := hf.1 j.castSucc p q u.property v.property
  rwa [hg] at hh

private theorem recordedClockEvents_mk {n : ℕ} (ξ : CayleyClockLabel n → ℝ)
    {V : Finset (Fin n)} {x : V} (marks : List V) (s : OrderedBlockShape V x)
    (f : FirstCallHistory s) (children : Fin s.q → Option (RawCallHistory n))
    (start : ClockOrigin n) :
    (pendingHistory ξ (.mk V marks x s f children) start).events =
      ((List.finRange s.q).map fun j =>
        (ξ (.inl (f.cutEdge j)), (suffixCall s marks j.castSucc, .inl (f.cutEdge j)))) ++
      [(replayDeadline ξ start (.inr x.val), (suffixCall s marks (Fin.last s.q), .inr x.val))] ++
      (List.finRange s.q).flatMap (fun j =>
        ((children j).map
          (fun h => (pendingHistory ξ h (some (f.cutEdge j))).events)).getD []) := by
  change _ ++ _ ++ (List.finRange s.q).flatMap _ = _ ++ _ ++ (List.finRange s.q).flatMap _
  congr 2
  funext j
  dsimp only
  cases children j <;> rfl

private theorem targets_ne_nil_of_valid {n : ℕ} (h : RawCallHistory n) (hv : h.Valid) :
    h.targets ≠ [] := by
  rcases h with ⟨V, marks, x, s, f, children⟩
  rw [RawCallHistory.valid_mk] at hv
  cases marks with
  | nil => cases hv.1
  | cons y ys =>
    change y.val :: ys.map Subtype.val ≠ []
    exact List.cons_ne_nil _ _

private theorem history_isScheduled {n : ℕ} (tree : LabelledTree n) (ξ : CayleyClockLabel n → ℝ)
    (h : RawCallHistory n) (start : ClockOrigin n) (hv : h.Valid)
    (hg : h.inputTree.val = tree.val.comap Subtype.val)
    (hc : h.ClockedBy (fun e => ξ (.inl e)) (fun v => ξ (.inr v))
      (start.elim 0 (fun e => ξ (.inl e)))) :
    IsCayleyScheduled tree ξ (pendingHistory ξ h start) := by
  classical
  let P (h : RawCallHistory n) := ∀ start : ClockOrigin n, h.Valid →
    h.inputTree.val = tree.val.comap Subtype.val →
    h.ClockedBy (fun e => ξ (.inl e)) (fun v => ξ (.inr v)) (start.elim 0 (fun e => ξ (.inl e))) →
    IsCayleyScheduled tree ξ (pendingHistory ξ h start)
  refine RawCallHistory.rec (motive_1 := P) (motive_2 := fun c => c.elim True P)
    ?_ trivial (fun _ ih => ih) h start hv hg hc
  intro V marks x s f children ih origin valid graph clocked
  change f.input.val = tree.val.comap Subtype.val at graph
  rw [RawCallHistory.valid_mk] at valid
  rw [RawCallHistory.clockedBy_mk] at clocked
  let detached (j : Fin s.q) := (children j).map fun child =>
    pendingHistory ξ child (some (f.cutEdge j))
  have hdetached (j : Fin s.q) :
      (detached j).toList.map PendingCall.call =
        (if (detachedCall s marks j).2.isEmpty then [] else [detachedCall s marks j]) ∧
      ∀ b ∈ (detached j).toList, b.call = detachedCall s marks j ∧
        b.origin = some (f.cutEdge j) ∧ IsCayleyScheduled tree ξ b := by
    have hvchild := valid.2.2 j
    have hcchild := clocked.2 j
    have ihchild := ih j
    cases he : children j with
    | none =>
      simp only [he] at hvchild
      have hnil : (detachedCall s marks j).2 = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro u hu
        have hu' := List.mem_filter.mp hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu'.1
        exact hvchild v hv (of_decide_eq_true hu'.2)
      simp [detached, he, hnil]
    | some child =>
      simp only [he, Option.elim_some] at hvchild hcchild ihchild
      let b := pendingHistory ξ child (some (f.cutEdge j))
      have hb : b.call = detachedCall s marks j := Prod.ext hvchild.1 hvchild.2.1
      have hs := ihchild (some (f.cutEdge j)) hvchild.2.2.2
        (input_graph_of_heq hvchild.1 hvchild.2.2.1
          (childInput_eq tree f graph valid.2.1 j)) hcchild
      have hne : (detachedCall s marks j).2.isEmpty = false := by
        rw [← hb]
        exact Bool.eq_false_of_not_eq_true (fun hn =>
          targets_ne_nil_of_valid child hvchild.2.2.2 (List.isEmpty_iff.mp hn))
      have hd : detached j = some b := by simp [detached, he, b]
      simp only [hd, Option.toList_some, List.map_cons, List.map_nil, hb, hne, Bool.false_eq_true,
        ite_false, List.mem_singleton, forall_eq]
      exact ⟨trivial, trivial, rfl, hs⟩
  let cut (j : Fin s.q) : ReplayEvent (LiveCall n) (CayleyClockLabel n) :=
    (ξ (.inl (f.cutEdge j)), (suffixCall s marks j.castSucc, .inl (f.cutEdge j)))
  let stop : ReplayEvent (LiveCall n) (CayleyClockLabel n) :=
    (replayDeadline ξ origin (.inr x.val), (suffixCall s marks (Fin.last s.q), .inr x.val))
  let childEvents (j : Fin s.q) := ((detached j).map PendingCall.events).getD []
  let pending (j : Fin (s.q + 1)) : CayleyPending n :=
    let indices := (List.finRange s.q).drop j.val
    ⟨suffixCall s marks j, origin, indices.map cut ++ [stop] ++ indices.flatMap childEvents⟩
  have htrail (j : Fin (s.q + 1)) : IsCayleyScheduled tree ξ (pending j) := by
    induction j using Fin.reverseInduction with
    | last =>
      obtain ⟨hw, hstrict⟩ := stopWins_suffixCall tree graph valid.1 ξ origin clocked.1
      apply ClockSchedule.step (pending (Fin.last s.q)) (Sum.inr x.val) [] hw hstrict
      · rfl
      · simp
      · simp
      · simp
      · simp [pending, stop, List.drop_eq_nil_of_le]
    | cast j hj =>
      let w : CayleyClockLabel n := .inl (f.cutEdge j)
      let stay := pending j.succ
      let gone := (detached j).toList
      let before := suffixCall s marks j.castSucc
      let after := suffixCall s marks j.succ
      let d := detachedCall s marks j
      obtain ⟨hw, hstrict⟩ := cutWins_suffixCall tree graph valid.2.1 valid.1 ξ origin clocked.1 j
      obtain ⟨hdcalls, hd⟩ := hdetached j
      have hds : d.1 ⊆ before.1 := fun v hv =>
        mem_suffixCall.mpr ⟨j.castSucc, le_rfl, hv⟩
      have hdx : x.val ∉ d.1 := by
        exact fun hx => Finset.disjoint_left.mp (s.disjoint (by
          intro h
          have he := congrArg Fin.val h
          exact Nat.ne_of_lt j.isLt he)) hx s.terminal_mem
      have hdStop {y : Fin n} (hy : liveCallUses tree d (.inr y)) :
          ¬liveCallUses tree before (.inr y) := by
        have hmem : y ∈ d.1 := of_decide_eq_true
          (List.mem_filter.mp (mem_of_call_head hy)).2
        intro hy'
        have he : y = x.val :=
          Option.some.inj (hy'.symm.trans (suffixCall_head valid.1 j.castSucc))
        exact hdx (he ▸ hmem)
      have hkeep (l : CayleyClockLabel n) (hl : liveCallUses tree after l) :
          liveCallUses tree before l := by
        cases l with
        | inl e =>
          exact ⟨hl.1, fun v hv => mem_suffixCall.mpr
            (subset_suffixCall (Nat.le_succ j.val) (mem_suffixCall.mp (hl.2 v hv)))⟩
        | inr y =>
          exact (suffixCall_head valid.1 j.castSucc).trans
            ((suffixCall_head valid.1 j.succ).symm.trans hl)
      apply ClockSchedule.step (pending j.castSucc) w (stay :: gone) hw hstrict
      · change suffixCall s marks j.succ :: (detached j).toList.map PendingCall.call =
          splitLiveCall tree (suffixCall s marks j.castSucc)
            s((f.blocks.detachedRoot j).val, (f.attachment j).val)
        rw [before_after_call_split tree graph valid.2.1 marks valid.1 j, hdcalls]
        dsimp only
        split <;> rfl
      · intro b hb l hl hold
        rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · obtain ⟨hbCall, _, _⟩ := hd b hb
          cases l with
          | inl e => rfl
          | inr y =>
            rw [hbCall] at hl
            exact (hdStop hl hold).elim
      · intro b hb l hl hold
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (hold (hkeep l hl)).elim
        · obtain ⟨hbCall, hbOrigin, _⟩ := hd b hb
          cases l with
          | inl e =>
            rw [hbCall] at hl
            exact (hold ⟨hl.1, fun v hv => hds (hl.2 v hv)⟩).elim
          | inr y =>
            change replayDeadline ξ b.origin (.inr y) = ξ w + ξ (.inr y)
            rw [hbOrigin]
            rfl
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hj
        · exact (hd b hb).2.2
      · have hdrop : (List.finRange s.q).drop j.val =
            j :: (List.finRange s.q).drop (j.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp)]
          simp
        have hgEvents : gone.flatMap PendingCall.events = childEvents j := by
          change (detached j).toList.flatMap PendingCall.events = _
          rcases he : detached j with _ | b <;> simp [childEvents, he]
        let rest := (List.finRange s.q).drop (j.val + 1)
        change (((List.finRange s.q).drop j.val).map cut ++ [stop] ++
          ((List.finRange s.q).drop j.val).flatMap childEvents).Perm
          (cut j :: ((rest.map cut ++ [stop] ++ rest.flatMap childEvents) ++
            gone.flatMap PendingCall.events))
        rw [hdrop, hgEvents]
        simp only [List.map_cons, List.cons_append, List.flatMap_cons, List.append_assoc,
          List.perm_cons]
        simpa only [List.nil_append] using
          ((List.perm_append_comm (l₁ := childEvents j) (l₂ := rest.flatMap childEvents)).cons
            stop).append_left (rest.map cut)
  have hz : pending 0 = pendingHistory ξ (.mk V marks x s f children) origin := by
    have hcall := suffixCall_zero s marks
    have he := recordedClockEvents_mk ξ marks s f children origin
    change (⟨suffixCall s marks 0, origin, _⟩ : CayleyPending n) =
      ⟨(V, marks.map Subtype.val), origin, (pendingHistory ξ (.mk V marks x s f children)
        origin).events⟩
    rw [hcall, he]
    simp [cut, stop, childEvents, detached, Option.map_map, Function.comp_def]
  exact hz ▸ htrail 0

private theorem liveCallUses_disjoint {n : ℕ} {tree : LabelledTree n} {a b : LiveCall n}
    (ha : a.WellFormed tree) (hb : b.WellFormed tree) (hd : disjointCalls a b)
    (l : CayleyClockLabel n) (hal : liveCallUses tree a l) (hbl : liveCallUses tree b l) :
    False := by
  cases l with
  | inl e =>
    induction e using Sym2.ind with
    | h u v => exact Finset.disjoint_left.mp hd (hal.2 u (by simp)) (hbl.2 u (by simp))
  | inr x =>
    exact Finset.disjoint_left.mp hd (ha.1 x (mem_of_call_head hal)) (hb.1 x (mem_of_call_head hbl))

private theorem cayleyClockInvariant_separate {n : ℕ} {tree : LabelledTree n}
    {state : CayleyClockState n} {used : Finset (CayleyClockLabel n)}
    (h : CayleyClockInvariant tree state used) :
    state.live.Pairwise (fun a b => ∀ l, liveCallUses tree a l → ¬liveCallUses tree b l) :=
  h.disjoint.imp_of_mem fun {a b} ha hb hd => liveCallUses_disjoint (h.wellFormed a ha)
    (h.wellFormed b hb) hd

open scoped Classical in
private theorem cayleyClockSpec_next_eq {n : ℕ} {tree : LabelledTree n} {lam : ℝ} {hlam}
    {state : CayleyClockState n} {used : Finset (CayleyClockLabel n)}
    (h : CayleyClockInvariant tree state used)
    {c : LiveCall n} (hc : c ∈ state.live) {w : CayleyClockLabel n}
    (hw : liveCallUses tree c w) :
    let next := (cayleyClockSpec tree lam hlam).next state w
    next.live = state.live.erase c ++ replacementCalls tree c w ∧
      next.last = some (c, w) := by
  classical
  let test (d : LiveCall n) := decide (liveCallUses tree d w)
  have he : state.live.find? test = some c := by
    rcases hf : state.live.find? test with _ | d
    · exact ((List.find?_eq_none.mp hf) c hc (by simpa [test] using hw)).elim
    · have hdm := List.mem_of_find?_eq_some hf
      have hdw := of_decide_eq_true (List.find?_some (p := test) hf)
      have hd : d = c := by
        by_contra hne
        exact liveCallUses_disjoint (h.wellFormed d hdm) (h.wellFormed c hc)
          (disjoint_of_mem_calls h.disjoint hdm hc hne) w hdw hw
      rw [hd]
  have hn : (cayleyClockSpec tree lam hlam).next state w =
      ⟨state.live.erase c ++ replacementCalls tree c w, some (c, w)⟩ := by
    change (match state.live.find? test with | none => state | some d => _) = _
    rw [he]
    rfl
  change ((cayleyClockSpec tree lam hlam).next state w).live = _ ∧ _
  rw [hn]
  exact ⟨rfl, rfl⟩

/-- The live-component trajectory gives exactly the recorded cuts and stops in chronological
order, with the same pre-jump components and absolute times. It then absorbs. -/
private theorem cayleyClockPrefix_matches_history {n k : ℕ} (μ : Measure (CommonClockRun n k))
    (targets : Fin k → Fin n) {lam : ℝ} (hlam : 0 < lam) (hμ : CommonClockLaw μ targets lam) :
    ∀ᵐ run ∂μ,
      let S := cayleyClockSpec run.input lam hlam
      let initial := initialCayleyClockState run.targets
      let events := recordedClockEvents run.edgeClock run.stopClock run.history 0
      let observed := competingClockPrefix S initial run.clocks events.length
      ∃ order : Fin events.length ≃ Fin events.length,
        (∀ j, (observed j).2.last = some (events[order j]).2 ∧
          (∑ i : Fin events.length, if i ≤ j then (observed i).1 else 0) =
            (events[order j]).1) ∧
        S.active (competingClockTrajectory S initial run.clocks events.length).2 = ∅ := by
  classical
  filter_upwards [hμ.2.2, ae_replayDeadline_ne hμ hlam] with run valid ht
  obtain ⟨_, _, hv, hV, hm, hg, hc⟩ := valid
  let S := cayleyClockSpec run.input lam hlam
  let init := initialCayleyClockState run.targets
  let p := pendingHistory run.clocks run.history none
  have hedge : (fun e => run.clocks (.inl e)) = run.edgeClock := rfl
  have hstop : (fun x => run.clocks (.inr x)) = run.stopClock := rfl
  have hne : (canonicalTargets run.targets).isEmpty = false := by
    rw [← hm]
    exact Bool.eq_false_of_not_eq_true (fun h =>
      targets_ne_nil_of_valid _ hv (List.isEmpty_iff.mp h))
  have hlive : init.live = [p.call] := by
    change (if (canonicalTargets run.targets).isEmpty then [] else [_]) =
      [(run.history.vertices, run.history.targets)]
    simp [hne, hV, hm]
  have hinit : CayleyClockInvariant run.input init (S.active init) := by
    constructor
    · simp [hlive]
    · intro c hm'
      rw [hlive, List.mem_singleton] at hm'
      subst c
      have he : p.call = (Finset.univ, canonicalTargets run.targets) := Prod.ext hV hm
      rw [he]
      refine ⟨fun _ _ => Finset.mem_univ _, ?_,
        fun he => Bool.false_ne_true (hne.symm.trans (List.isEmpty_iff.mpr he))⟩
      let embed : run.input.val →g (run.input.val.induce (Finset.univ : Finset (Fin n))) :=
        ⟨fun a => ⟨a, Finset.mem_univ a⟩, fun h => h⟩
      intro u v
      exact (run.input.property.connected u.val v.val).map embed
    · intro c hcm x _ hu
      obtain ⟨d, hdm, hx⟩ := active_cayleyClockSpec.mp hu
      rw [hlive, List.mem_singleton] at hcm hdm
      exact (hcm.trans hdm.symm).symm ▸ hx
    · exact fun c hcm l hl => active_cayleyClockSpec.mpr ⟨c, hcm, hl⟩
  have hs : IsCayleyScheduled run.input run.clocks p :=
    history_isScheduled run.input run.clocks run.history none hv hg (by rwa [hedge, hstop])
  have replay := ClockSchedule.replay S init run.clocks
    (cayleyClockSpec_fresh run.input run.targets lam hlam) CayleyClockState.live
    CayleyClockState.last (liveCallUses run.input) (replacementCalls run.input) (replayDeadline _)
    (CayleyClockInvariant run.input) (fun _ _ => active_cayleyClockSpec)
    (fun _ _ => cayleyClockInvariant_separate) (fun _ _ h w => cayleyClockInvariant_step h w)
    (fun _ _ h _ hc w hw => cayleyClockSpec_next_eq (hlam := hlam) h hc hw) ht p hlive
    (fun l _ => by cases l <;> simp [p, pendingHistory, replayDeadline]) hinit hs
  exact replay

end

end BGW.Fragmentation
