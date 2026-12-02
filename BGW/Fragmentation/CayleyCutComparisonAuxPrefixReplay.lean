/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompetingClocks
import Mathlib.Logic.Equiv.Fin.Basic

/-! Replay a forest of scheduled per-call races in the global competing-clock trajectory. -/

@[expose] public section

namespace BGW.Fragmentation.CayleyCutComparisonAux
open BGW.Probability
open scoped BigOperators

/-- An absolute event time, its call, and the winning clock label. -/
abbrev ReplayEvent (Call Label : Type*) := ℝ × (Call × Label)

/-- A live call with its clock origin and its outstanding events. -/
structure PendingCall (Call Origin Label : Type*) where
  /-- The state of the call. -/ call : Call
  /-- The origin used to compute its deadlines. -/ origin : Origin
  /-- All outstanding events in this call and its future descendants. -/
  events : List (ReplayEvent Call Label)

/-- Each call supplies a strict local winner, the newly scheduled calls, and their deadlines. -/
inductive ClockSchedule {C A L : Type*} (uses : C → L → Prop)
    (replace : C → L → List C) (deadline : A → L → ℝ) (ξ : L → ℝ) :
    PendingCall C A L → Prop
  | step (p : PendingCall C A L) (w : L) (next : List (PendingCall C A L))
      (wins : uses p.call w)
      (strict : ∀ l, uses p.call l → l ≠ w → deadline p.origin w < deadline p.origin l)
      (calls : next.map PendingCall.call = replace p.call w)
      (retains : ∀ q ∈ next, ∀ l, uses q.call l → uses p.call l →
        deadline q.origin l = deadline p.origin l)
      (starts : ∀ q ∈ next, ∀ l, uses q.call l → ¬uses p.call l →
        deadline q.origin l = deadline p.origin w + ξ l)
      (scheduled : ∀ q ∈ next, ClockSchedule uses replace deadline ξ q)
      (events : p.events.Perm ((deadline p.origin w, (p.call, w)) ::
        next.flatMap PendingCall.events)) :
      ClockSchedule uses replace deadline ξ p

section
variable {C A L State : Type*} [Fintype L] [LinearOrder L] [BEq C] [LawfulBEq C]

omit [Fintype L] [LinearOrder L] in
private theorem erase_map_at {p : PendingCall C A L} {front back : List (PendingCall C A L)}
    (hp : p.call ∉ front.map PendingCall.call) :
    ((front ++ p :: back).map PendingCall.call).erase p.call =
      (front ++ back).map PendingCall.call := by
  simp [List.erase_append_right, hp]

private theorem absTime_sum {n : ℕ} (hold absolute : ℕ → ℝ) (hzero : absolute 0 = 0)
    (hhold : ∀ i < n, hold (i + 1) = absolute (i + 1) - absolute i) (j : Fin n) :
    (∑ i : Fin n, if i ≤ j then hold (i.val + 1) else 0) = absolute (j.val + 1) := by
  let f (i : ℕ) := if i ≤ j.val then hold (i + 1) else 0
  change (∑ i : Fin n, f i.val) = _
  rw [Fin.sum_univ_eq_sum_range, show (∑ i ∈ Finset.range n, f i) =
    ∑ i ∈ Finset.range (j.val + 1), hold (i + 1) by
      unfold f
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega]
  rw [Finset.sum_congr rfl (fun i hi => hhold i (lt_of_lt_of_le (Finset.mem_range.mp hi) j.isLt)),
    Finset.sum_range_sub, hzero, sub_zero]

private theorem indexEquiv_of_perm {B : Type*} {l r : List B} (h : l.Perm r) :
    ∃ order : Fin l.length ≃ Fin r.length, ∀ j, r.get (order j) = l.get j := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun j => Fin.elim0 j⟩
  | @cons a l r h ih =>
    obtain ⟨e, he⟩ := ih
    let E := (finSuccEquiv l.length).trans
      ((Equiv.optionCongr e).trans (finSuccEquiv r.length).symm)
    refine ⟨E, fun j => Fin.cases ?_ (fun i => ?_) j⟩
    · simp [E]
    · simpa [E] using he i
  | swap a b l =>
    let e : Equiv.Perm (Fin (l.length + 2)) := Equiv.swap 0 1
    refine ⟨e, fun j => Fin.cases ?_ (fun i => ?_) j⟩
    · simp [e]
    · refine Fin.cases ?_ (fun k => ?_) i
      · simp [e]
      · have h0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
        have h1 : k.succ.succ ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
        rw [show e k.succ.succ = k.succ.succ from Equiv.swap_apply_of_ne_of_ne h0 h1]
        rfl
  | trans _ _ ih ih' =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := ih'
    exact ⟨e.trans e', fun j => (he' (e j)).trans (he j)⟩

/-- Replay the scheduled calls using the absolute deadlines of their live clocks. -/
theorem ClockSchedule.replay
    (S : CompetingClockSpec State L) (init : State) (ξ : L → ℝ) (fresh : S.Fresh init)
    (live : State → List C) (last : State → Option (C × L))
    (uses : C → L → Prop) (replace : C → L → List C) (deadline : A → L → ℝ)
    (Inv : State → Finset L → Prop)
    (active : ∀ s l, l ∈ S.active s ↔ ∃ c ∈ live s, uses c l)
    (separate : ∀ s u, Inv s u → (live s).Pairwise (fun a b => ∀ l, uses a l → ¬uses b l))
    (advance : ∀ s u, Inv s u → ∀ w : S.active s,
      Inv (S.next s w) (u ∪ S.active (S.next s w)) ∧
        S.active (S.next s w) ⊆ (S.active s).erase w ∪ (u ∪ S.active s)ᶜ)
    (update : ∀ s u, Inv s u → ∀ c ∈ live s, ∀ w, uses c w →
      live (S.next s w) = (live s).erase c ++ replace c w ∧
        last (S.next s w) = some (c, w))
    (noTies : ∀ a b l l', l ≠ l' → deadline a l ≠ deadline b l')
    (p : PendingCall C A L) (initialLive : live init = [p.call])
    (initialTime : ∀ l, uses p.call l → deadline p.origin l = ξ l)
    (initialInv : Inv init (S.active init))
    (initialSchedule : ClockSchedule uses replace deadline ξ p) :
    ∃ order : Fin p.events.length ≃ Fin p.events.length,
      (∀ j, last (competingClockPrefix S init ξ p.events.length j).2 = some (p.events[order j]).2 ∧
        (∑ i : Fin p.events.length, if i ≤ j then
          (competingClockPrefix S init ξ p.events.length i).1 else 0) = (p.events[order j]).1) ∧
      S.active (competingClockTrajectory S init ξ p.events.length).2 = ∅ := by
  classical
  let Z := competingClockTrajectory S init ξ
  let R := competingClockResidual S init ξ
  let P := PendingCall C A L
  let E := ReplayEvent C L
  let events (ps : List P) := ps.flatMap PendingCall.events
  let absolute (start : ℝ) (chron : List E) (i : ℕ) :=
    ((start :: chron.map Prod.fst)[i]?).getD 0
  have absolute_zero (t : ℝ) (chron : List E) : absolute t chron 0 = t := rfl
  have absolute_succ (t : ℝ) (a : E) (chron : List E) (i : ℕ) :
      absolute t (a :: chron) (i + 1) = absolute a.1 chron i := rfl
  have absolute_event (t : ℝ) (chron : List E) (j : Fin chron.length) :
      absolute t chron (j.val + 1) = chron[j].1 := by
    simp [absolute, j.isLt]
  have run (N : ℕ) (ps : List P) (size : (events ps).length = N)
      (m : ℕ) (t : ℝ) (used : Finset L)
      (layout : live (Z m).2 = ps.map PendingCall.call)
      (inv : Inv (Z m).2 used)
      (coverage : ∀ i ≤ m, S.active (Z i).2 ⊆ used)
      (unused : ∀ l ∉ used, R m l = ξ l)
      (residual : ∀ q ∈ ps, ∀ l, uses q.call l → R m l = deadline q.origin l - t)
      (schedules : ∀ q ∈ ps, ClockSchedule uses replace deadline ξ q) :
      ∃ chron : List E, chron.Perm (events ps) ∧
        (∀ j : Fin chron.length, last (Z (m + j.val + 1)).2 = some chron[j].2 ∧
          (Z (m + j.val + 1)).1 =
            chron[j].1 - absolute t chron j.val) ∧
        S.active (Z (m + N)).2 = ∅ := by
    induction N generalizing ps m t used with
    | zero =>
      have hnil : ps = [] := by
        cases ps with
        | nil => rfl
        | cons q qs =>
          have hpos : 0 < q.events.length := by
            cases schedules q (by simp) with
            | step _ w next _ _ _ _ _ _ he => simp [he.length_eq]
          change (q.events ++ events qs).length = 0 at size
          simp only [List.length_append] at size
          omega
      refine ⟨[], by simp [events, hnil], fun j => Fin.elim0 j, ?_⟩
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨c, hc, _⟩ := (active _ _).mp (by simpa using hl)
      simp [layout, hnil] at hc
    | succ N ih =>
      let s := (Z m).2
      have ha : (S.active s).Nonempty := by
        cases ps with
        | nil => simp [events] at size
        | cons q qs =>
          cases schedules q (by simp) with
          | step _ w _ hw _ _ _ _ _ _ =>
            exact ⟨w, (active _ _).mpr ⟨q.call, by simp [s, layout], hw⟩⟩
      obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (S.active s) (R m) ha
      obtain ⟨c, hc, hcw⟩ := (active _ _).mp hw
      rw [show live s = ps.map PendingCall.call from layout, List.mem_map] at hc
      obtain ⟨q, hq, rfl⟩ := hc
      cases schedules q hq with
      | step _ winner next hwin hstrict hcalls hretain hstart hsched hev =>
        have hwinner : w = winner := by
          by_contra hn
          have hv : winner ∈ S.active s :=
            (active _ _).mpr ⟨q.call, layout.symm ▸ List.mem_map_of_mem hq, hwin⟩
          have hlt := hstrict w hcw hn
          have hle := hmin winner hv
          rw [residual q hq winner hwin, residual q hq w hcw] at hle
          linarith
        subst winner
        let w' : S.active s := ⟨w, hw⟩
        let finish := deadline q.origin w
        have hWins : (fun l : S.active s => R m l) ∈ clockWins w' := by
          intro l hl
          obtain ⟨c, hc, hcl⟩ := (active _ _).mp l.property
          rw [show live s = ps.map PendingCall.call from layout, List.mem_map] at hc
          obtain ⟨b, hb, rfl⟩ := hc
          have hle := hmin l.val l.property
          change R m w < R m l.val
          rw [residual q hq w hcw, residual b hb l.val hcl] at hle ⊢
          have hne := noTies q.origin b.origin w l.val
            (fun he => hl (Subtype.ext he.symm))
          exact lt_of_le_of_ne hle fun he => hne (by linarith)
        obtain ⟨hstep, hres⟩ := competingClockResidual_succ_of_clockWins S init fresh ξ m w' hWins
        let s' := S.next s w
        change ∀ l, R (m + 1) l =
          if l ∈ S.active s ∧ l ∈ S.active s' then R m l - R m w
          else if l ∈ S.active s' ∨ l ∉ S.active init ∪ Finset.univ.biUnion
            (fun i : Fin (m + 1) => S.active (competingClockPrefix S init ξ (m + 1) i).2)
          then R m l else 0 at hres
        have hstep' : Z (m + 1) = (finish - t, s') := by
          change Z (m + 1) = (R m w, s') at hstep
          rwa [residual q hq w hcw] at hstep
        obtain ⟨front, back, rfl⟩ := List.append_of_mem hq
        let rest := front ++ back
        let ps' := rest ++ next
        have hqcall : q.call ∈ live s := layout.symm ▸ List.mem_map_of_mem hq
        obtain ⟨hlive, hlast⟩ := update s used inv q.call hqcall w hcw
        have hsep := separate s used inv
        rw [show live s = (front ++ q :: back).map PendingCall.call from layout,
          List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at hsep
        have hfront : q.call ∉ front.map PendingCall.call :=
          fun hh => hsep.2.2 _ hh _ (by simp) _ hcw hcw
        have hlive' : live s' = ps'.map PendingCall.call := by
          rw [hlive, show live s = (front ++ q :: back).map PendingCall.call from layout,
            erase_map_at hfront, ← hcalls]
          simp [ps', rest]
        obtain ⟨hinv', hnew⟩ := advance s used inv w'
        let used' := used ∪ S.active s'
        have hcov' (i : ℕ) (hi : i ≤ m + 1) : S.active (Z i).2 ⊆ used' := by
          by_cases h : i ≤ m
          · exact (coverage i h).trans Finset.subset_union_left
          · have he : i = m + 1 := by omega
            rw [he, hstep']
            exact Finset.subset_union_right
        have hu' (l : L) (hl : l ∉ used') : R (m + 1) l = ξ l := by
          have hbefore : l ∉ S.active s := fun h =>
            hl (Finset.mem_union_left _ (coverage m le_rfl h))
          have hafter : l ∉ S.active s' := fun h => hl (Finset.mem_union_right _ h)
          have hprefix : l ∉ S.active init ∪ Finset.univ.biUnion (fun i : Fin (m + 1) =>
              S.active (competingClockPrefix S init ξ (m + 1) i).2) := by
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
              competingClockPrefix_apply, not_or, not_exists]
            exact ⟨fun h => hl (hcov' 0 (Nat.zero_le _)
              (by simpa only [Z, competingClockTrajectory_zero] using h)),
              fun i h => hl (hcov' _ i.isLt h)⟩
          rw [hres]
          simpa only [hbefore, hafter, hprefix, false_and, false_or, not_false_eq_true,
            ite_false, ite_true] using unused l (fun h => hl (Finset.mem_union_left _ h))
        have hres' (b : P) (hb : b ∈ ps') (l : L) (hl : uses b.call l) :
            R (m + 1) l = deadline b.origin l - finish := by
          have hbactive : l ∈ S.active s' :=
            (active _ _).mpr ⟨b.call, hlive'.symm ▸ List.mem_map_of_mem hb, hl⟩
          rw [hres]
          rcases List.mem_append.mp hb with hb | hb
          · have hold : b ∈ front ++ q :: back := by
              rcases List.mem_append.mp hb with hb | hb
              · exact List.mem_append_left _ hb
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
            have hlold : l ∈ S.active s :=
              (active _ _).mpr ⟨b.call, layout.symm ▸ List.mem_map_of_mem hold, hl⟩
            simp only [hlold, hbactive, and_self, ite_true]
            rw [residual b hold l hl, residual q hq w hcw]
            ring
          · by_cases hold : uses q.call l
            · have hlold : l ∈ S.active s := (active _ _).mpr ⟨q.call, hqcall, hold⟩
              simp only [hlold, hbactive, and_self, ite_true]
              rw [hretain b hb l hl hold, residual q hq l hold, residual q hq w hcw]
              ring
            · have hlold : l ∉ S.active s := by
                intro h
                obtain ⟨a, ha, hal⟩ := (active _ _).mp h
                rw [show live s = (front ++ q :: back).map PendingCall.call from layout,
                  List.map_append, List.map_cons, List.mem_append, List.mem_cons] at ha
                have hrest : a ∈ rest.map PendingCall.call := by
                  rw [show rest = front ++ back from rfl, List.map_append]
                  rcases ha with ha | he | ha
                  · exact List.mem_append_left _ ha
                  · exact (hold (he ▸ hal)).elim
                  · exact List.mem_append_right _ ha
                have hsep' := separate s' used' hinv'
                rw [hlive', List.map_append, List.pairwise_append] at hsep'
                exact hsep'.2.2 a hrest b.call (List.mem_map_of_mem hb) l hal hl
              have hn : l ∉ used := by
                rcases Finset.mem_union.mp (hnew hbactive) with h | h
                · exact (hlold (Finset.mem_erase.mp h).2).elim
                · exact fun hu => Finset.mem_compl.mp h (Finset.mem_union_left _ hu)
              simp only [hlold, hbactive, false_and, true_or, ite_false, ite_true]
              rw [unused l hn, hstart b hb l hl hold]
              ring
        have hscheduled' (b : P) (hb : b ∈ ps') : ClockSchedule uses replace deadline ξ b := by
          rcases List.mem_append.mp hb with hb | hb
          · apply schedules b
            rcases List.mem_append.mp hb with hb | hb
            · exact List.mem_append_left _ hb
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
          · exact hsched b hb
        have hperm : ((finish, (q.call, w)) :: events ps').Perm (events (front ++ q :: back)) := by
          let a := (finish, (q.call, w))
          let F := events front
          let B := events back
          let K := events next
          change (a :: events (rest ++ next)).Perm (events (front ++ q :: back))
          simp only [rest, events, List.flatMap_append, List.flatMap_cons]
          change (a :: ((F ++ B) ++ K)).Perm (F ++ (q.events ++ B))
          rw [List.append_assoc]
          exact ((List.perm_append_comm.append_left F).cons a).trans
            (List.perm_middle (a := a) (l₁ := F) (l₂ := K ++ B)).symm |>.trans
              ((hev.symm.append_right B).append_left F)
        have hsize : (events ps').length = N := by
          have he := hperm.length_eq
          simp only [List.length_cons, size] at he
          omega
        obtain ⟨chron, hcperm, hcstep, hdone⟩ :=
          ih ps' hsize (m + 1) finish used' (by rwa [hstep']) (by rwa [hstep'])
            hcov' hu' hres' hscheduled'
        refine ⟨(finish, (q.call, w)) :: chron, (hcperm.cons _).trans hperm, ?_, ?_⟩
        · intro j
          refine Fin.cases ?_ (fun i => ?_) j
          · have hl : last s' = some (q.call, w) := hlast
            simp [hstep', hl, absolute_zero]
          · have hh := hcstep i
            have he : m + (i.succ : Fin (chron.length + 1)).val + 1 = m + 1 + i.val + 1 := by
              simp only [Fin.val_succ]
              omega
            rw [he]
            change _ = some chron[i].2 ∧
              _ = chron[i].1 - absolute t ((finish, (q.call, w)) :: chron) (i.val + 1)
            exact ⟨hh.1, (absolute_succ t _ chron i.val).symm ▸ hh.2⟩
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdone
  have h0 : ∀ l ∉ S.active init, R 0 l = ξ l := by
    simp [R, competingClockResidual_zero]
  obtain ⟨chron, hperm, hstep, habs⟩ := run p.events.length [p] (by simp [events]) 0 0
    (S.active init) (by simpa [Z, competingClockTrajectory_zero] using initialLive)
    (by simpa only [Z, competingClockTrajectory_zero] using initialInv)
    (fun i hi => by
      have : i = 0 := by omega
      subst i
      change S.active (competingClockTrajectory S init ξ 0).2 ⊆ _
      rw [competingClockTrajectory_zero]) h0
    (by simpa [R, competingClockResidual_zero, eq_comm] using initialTime)
    (by simpa using initialSchedule)
  have hevents : events [p] = p.events := by simp [events]
  rw [hevents] at hperm
  obtain ⟨e, he⟩ := indexEquiv_of_perm hperm
  let f := (finCongr hperm.length_eq.symm).trans e
  refine ⟨f, fun j => ⟨?_, ?_⟩, by simpa using habs⟩
  · let j' := Fin.cast hperm.length_eq.symm j
    have hh : last (Z (0 + j'.val + 1)).2 = some (chron.get j').2 := (hstep j').1
    rw [competingClockPrefix_apply]
    change last (Z (j.val + 1)).2 = some (p.events.get (f j)).2
    rw [show p.events.get (f j) = chron.get j' from he j']
    exact (by simpa only [Nat.zero_add, j', Fin.val_cast] using hh)
  · have ht (i : ℕ) (hi : i < p.events.length) :
        (Z (i + 1)).1 = absolute 0 chron (i + 1) - absolute 0 chron i := by
      have hi' : i < chron.length := hperm.length_eq.symm ▸ hi
      rw [absolute_event 0 chron ⟨i, hi'⟩]
      simpa only [Nat.zero_add] using (hstep ⟨i, hi'⟩).2
    simp only [competingClockPrefix_apply]
    rw [absTime_sum (fun i => (Z i).1) (absolute 0 chron) (absolute_zero _ _) ht]
    change absolute 0 chron (j.val + 1) = (p.events[f j]).1
    rw [show p.events[f j] = chron[Fin.cast hperm.length_eq.symm j] from he _]
    exact absolute_event 0 chron (Fin.cast hperm.length_eq.symm j)

end

end BGW.Fragmentation.CayleyCutComparisonAux
