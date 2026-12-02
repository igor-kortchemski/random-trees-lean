/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.AddressedNermanRatioAuxCharacteristicGrid
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxConstruction
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRealTime
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxGrowth
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxMarkedMean
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxOldCharacteristic
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRenewal
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxTree
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxWeightRow
import Mathlib.Data.List.Lex
import Mathlib.Probability.StrongLaw

/-!
# Chronological reads for Nerman's birth-order law

The exploration schedules births using only the previously revealed litters. On extinction
it continues along a fixed address enumeration, skipping every address already read.
-/

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private local instance : MeasurableSpace Address := ⊤
private local instance : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private abbrev BirthQueue := Finset Address × Finset Address × (Address → ℝ)

private abbrev BirthQueue.read (s : BirthQueue) := s.1
private abbrev BirthQueue.pending (s : BirthQueue) := s.2.1
private abbrev BirthQueue.time (s : BirthQueue) := s.2.2

private def initialQueue : BirthQueue := (∅, {[]}, fun _ => 0)

private def birthKey (s : BirthQueue) (u : Address) : ℝ ×ₗ (ℕ ×ₗ Address) :=
  toLex (s.time u, toLex (u.length, u))

private theorem birthKey_injective (s : BirthQueue) : Function.Injective (birthKey s) :=
  fun _ _ h => congrArg (fun k => (ofLex (ofLex k).2).2) h

private def IsFirstBirth (s : BirthQueue) (u : Address) : Prop :=
  u ∈ s.pending ∧ ∀ v ∈ s.pending, birthKey s u ≤ birthKey s v

private theorem exists_firstBirth (s : BirthQueue) (h : s.pending.Nonempty) :
    ∃ u, IsFirstBirth s u := by
  let S := s.pending.image (birthKey s)
  have hS : S.Nonempty := h.image _
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (S.min'_mem hS)
  refine ⟨u, hu, fun v hv => ?_⟩
  rw [he]
  exact S.min'_le _ (Finset.mem_image_of_mem _ hv)

private def enumeratedAddress (n : ℕ) : Address := (Encodable.decode (α := Address) n).getD []

private theorem exists_unusedIndex (A : Finset Address) : ∃ n, enumeratedAddress n ∉ A := by
  obtain ⟨u, hu⟩ := A.exists_notMem
  exact ⟨Encodable.encode u, by simpa [enumeratedAddress] using hu⟩

private def firstUnused (A : Finset Address) : Address :=
  enumeratedAddress (Nat.find (exists_unusedIndex A))

private theorem firstUnused_notMem (A : Finset Address) : firstUnused A ∉ A :=
  Nat.find_spec (exists_unusedIndex A)

private def nextBirthRead (s : BirthQueue) : Address :=
  if h : s.pending.Nonempty then (exists_firstBirth s h).choose else firstUnused s.read

private theorem nextBirthRead_first {s : BirthQueue} (h : s.pending.Nonempty) :
    IsFirstBirth s (nextBirthRead s) := by
  rw [nextBirthRead, dite_eq_left h]
  exact (exists_firstBirth s h).choose_spec

private theorem nextBirthRead_eq_iff {s : BirthQueue} (h : s.pending.Nonempty) (u : Address) :
    nextBirthRead s = u ↔ IsFirstBirth s u := by
  refine ⟨fun e => e ▸ nextBirthRead_first h, fun hu => ?_⟩
  have hn := nextBirthRead_first h
  exact birthKey_injective s (le_antisymm (hn.2 u hu.1) (hu.2 _ hn.1))

private def childAddresses (u : Address) (count : ℕ) : Finset Address :=
  (Finset.range count).image fun i => u ++ [i + 1]

private theorem mem_childAddresses {u v : Address} {count : ℕ} :
    v ∈ childAddresses u count ↔ ∃ i < count, u ++ [i + 1] = v := by
  simp only [childAddresses, Finset.mem_image, Finset.mem_range]

private def queueChildren (s : BirthQueue) (r : Reproduction) : Finset Address :=
  if s.pending.Nonempty then childAddresses (nextBirthRead s) r.1 else ∅

private def advanceBirthQueue (s : BirthQueue) (r : Reproduction) : BirthQueue :=
  let u := nextBirthRead s
  let read := insert u s.read
  let children := queueChildren s r
  (read, (s.pending ∪ children) \ read, fun v =>
    if v ∈ children then s.time u + r.2 (v.getLastD 0 - 1) else s.time v)

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

private def birthQueue (ω : Ω) : ℕ → BirthQueue
  | 0 => initialQueue
  | n + 1 =>
    let s := birthQueue ω n
    advanceBirthQueue s (M.reproduction (nextBirthRead s) ω)

private def birthRead (n : ℕ) (ω : Ω) : Address := nextBirthRead (birthQueue M ω n)

private def readLitter (n : ℕ) (ω : Ω) : Reproduction := M.reproduction (birthRead M n ω) ω

private def Ready (A : Finset Address) (u : Address) : Prop :=
  u = [] ∨ ∃ p j, u = p ++ [j] ∧ p ∈ A

private theorem ready_insert {A : Finset Address} {u v : Address} :
    Ready (insert u A) v ↔ Ready A v ∨ ∃ j, v = u ++ [j] := by
  simp only [Ready, Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨p, j, rfl, rfl | hp⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl (Or.inr ⟨p, j, rfl, hp⟩)
  · rintro ((rfl | ⟨p, j, rfl, hp⟩) | ⟨j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, j, rfl, Or.inr hp⟩
    · exact Or.inr ⟨u, j, rfl, Or.inl rfl⟩

private def QueueCorrect (ω : Ω) (s : BirthQueue) : Prop :=
  (∀ u, u ∈ s.pending ↔ u ∉ s.read ∧ Present (M.tree ω) u ∧ Ready s.read u) ∧
    ∀ u ∈ s.pending, s.time u = M.birthTime ω u

private theorem initialQueue_correct (ω : Ω) : QueueCorrect M ω initialQueue := by
  constructor
  · intro u
    change u ∈ ({[]} : Finset Address) ↔ u ∉ (∅ : Finset Address) ∧
      Present (M.tree ω) u ∧ Ready ∅ u
    constructor
    · intro hu
      obtain rfl := Finset.mem_singleton.mp hu
      exact ⟨Finset.notMem_empty _, present_nil _, Or.inl rfl⟩
    · intro hu
      rcases hu.2.2 with h | ⟨p, _, _, hp⟩
      · exact Finset.mem_singleton.mpr h
      · exact (Finset.notMem_empty p hp).elim
  · intro u hu
    have h : u = [] := Finset.mem_singleton.mp hu
    simp [h, initialQueue, M.birthTime_eq, position]

private theorem mem_children_iff (ω : Ω) {u v : Address} (hu : Present (M.tree ω) u) :
    v ∈ childAddresses u (M.reproduction u ω).1 ↔
      Present (M.tree ω) v ∧ ∃ j, v = u ++ [j] := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_childAddresses.mp h
    refine ⟨(present_snoc _ _ _).mpr ⟨hu, by omega, ?_⟩, i + 1, rfl⟩
    rw [M.tree_eq, count_eq_degree _ (M.tree_eq ω ▸ hu)]
    omega
  · rintro ⟨hv, j, rfl⟩
    obtain ⟨_, hj, hc⟩ := (present_snoc _ _ _).mp hv
    rw [M.tree_eq, count_eq_degree _ (M.tree_eq ω ▸ hu)] at hc
    exact mem_childAddresses.mpr ⟨j - 1, by omega, by rw [Nat.sub_add_cancel hj]⟩

private theorem birthTime_child (ω : Ω) (u : Address) (j : ℕ) :
    M.birthTime ω (u ++ [j]) = M.birthTime ω u + (M.reproduction u ω).2 (j - 1) := by
  simp only [M.birthTime_eq, position_snoc]

private theorem all_read_of_empty {ω : Ω} {s : BirthQueue} (hs : QueueCorrect M ω s)
    (h : ¬ s.pending.Nonempty) {u : Address} (hu : Present (M.tree ω) u) : u ∈ s.read := by
  induction u using List.reverseRecOn with
  | nil =>
    by_contra hn
    exact h ⟨[], (hs.1 _).mpr ⟨hn, hu, Or.inl rfl⟩⟩
  | append_singleton v j ih =>
    by_contra hn
    exact h ⟨_, (hs.1 _).mpr ⟨hn, hu, Or.inr ⟨v, j, rfl, ih ((present_snoc _ _ _).mp hu).1⟩⟩⟩

private theorem advanceBirthQueue_correct {ω : Ω} {s : BirthQueue}
    (hs : QueueCorrect M ω s) :
    QueueCorrect M ω (advanceBirthQueue s (M.reproduction (nextBirthRead s) ω)) := by
  by_cases h : s.pending.Nonempty
  · let u := nextBirthRead s
    have hu := (nextBirthRead_first h).1
    have hp := ((hs.1 u).mp hu).2.1
    constructor
    · intro v
      change v ∈ (s.pending ∪ queueChildren s (M.reproduction u ω)) \ insert u s.read ↔ _
      rw [Finset.mem_sdiff, Finset.mem_union, queueChildren, ite_eq_left h, hs.1,
        mem_children_iff M ω hp]
      change _ ↔ v ∉ insert u s.read ∧ Present (M.tree ω) v ∧ Ready (insert u s.read) v
      rw [ready_insert]
      have hread : v ∉ insert u s.read → v ∉ s.read :=
        fun hn hr => hn (Finset.mem_insert_of_mem hr)
      tauto
    · intro v hv
      change v ∈ (s.pending ∪ queueChildren s (M.reproduction u ω)) \ insert u s.read at hv
      change (if v ∈ queueChildren s (M.reproduction u ω) then
        s.time u + (M.reproduction u ω).2 (v.getLastD 0 - 1) else s.time v) = _
      by_cases hc : v ∈ queueChildren s (M.reproduction u ω)
      · rw [ite_eq_left hc, queueChildren, ite_eq_left h] at *
        obtain ⟨i, _, rfl⟩ := mem_childAddresses.mp hc
        rw [birthTime_child, hs.2 u hu]
        simp [u]
      · rw [ite_eq_right hc]
        exact hs.2 v ((Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1).resolve_right hc)
  · have hempty : s.pending = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    constructor
    · intro v
      change v ∈ (s.pending ∪ queueChildren s _) \ insert (nextBirthRead s) s.read ↔
        v ∉ insert (nextBirthRead s) s.read ∧ Present (M.tree ω) v ∧ _
      rw [queueChildren, ite_eq_right h, hempty]
      simp only [Finset.empty_union, Finset.empty_sdiff, Finset.notMem_empty, false_iff,
        not_and]
      exact fun hn hp _ => hn (Finset.mem_insert_of_mem (all_read_of_empty M hs h hp))
    · intro v hv
      change v ∈ (s.pending ∪ queueChildren s _) \ insert (nextBirthRead s) s.read at hv
      rw [queueChildren, ite_eq_right h, hempty, Finset.empty_union, Finset.empty_sdiff] at hv
      exact (Finset.notMem_empty v hv).elim

private theorem birthQueue_correct (ω : Ω) (n : ℕ) : QueueCorrect M ω (birthQueue M ω n) := by
  induction n with
  | zero => exact initialQueue_correct M ω
  | succ n ih => exact advanceBirthQueue_correct M ih

private theorem birthRead_fresh (n : ℕ) (ω : Ω) : birthRead M n ω ∉ (birthQueue M ω n).read := by
  let s := birthQueue M ω n
  by_cases h : s.pending.Nonempty
  · exact ((birthQueue_correct M ω n).1 _ |>.mp (nextBirthRead_first h).1).1
  · change nextBirthRead s ∉ s.read
    rw [nextBirthRead, dite_eq_right h]
    exact firstUnused_notMem _

private theorem birthQueue_read_eq (ω : Ω) (n : ℕ) :
    (birthQueue M ω n).read = (Finset.range n).image (fun i => birthRead M i ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change insert (birthRead M n ω) (birthQueue M ω n).read = _
    rw [Finset.range_add_one, Finset.image_insert, ih]

private theorem birthRead_injective (ω : Ω) : Function.Injective (fun n => birthRead M n ω) := by
  have hlt (i j : ℕ) (h : i < j) : birthRead M i ω ≠ birthRead M j ω := by
    intro heq
    apply birthRead_fresh M j ω
    rw [birthQueue_read_eq, ← heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hlt i j hij h).elim
  · exact hij
  · exact (hlt j i hji h.symm).elim

private theorem measurable_queuePending : Measurable (fun s : BirthQueue => s.pending) :=
  measurable_fst.comp measurable_snd

private theorem measurableSet_queueNonempty :
    MeasurableSet {s : BirthQueue | s.pending.Nonempty} :=
  measurable_queuePending (Set.to_countable {s : Finset Address | s.Nonempty}).measurableSet

private theorem measurable_queueTime (u : Address) : Measurable (fun s : BirthQueue => s.time u) :=
  (measurable_pi_apply u).comp (measurable_snd.comp measurable_snd)

private theorem measurableSet_isFirstBirth (u : Address) :
    MeasurableSet {s : BirthQueue | IsFirstBirth s u} := by
  have hm (v : Address) : MeasurableSet {s : BirthQueue | v ∈ s.pending} :=
    measurable_queuePending (measurableSet_mem_finset v)
  have hle (v : Address) : MeasurableSet {s : BirthQueue | birthKey s u ≤ birthKey s v} := by
    rw [show {s : BirthQueue | birthKey s u ≤ birthKey s v} =
      {s : BirthQueue | s.time u < s.time v} ∪
        ({s : BirthQueue | s.time u = s.time v} ∩
          {s : BirthQueue | toLex (u.length, u) ≤ toLex (v.length, v)}) from
      Set.ext fun _ => Prod.Lex.le_iff]
    refine (measurableSet_lt (measurable_queueTime u) (measurable_queueTime v)).union
      ((measurableSet_eq_fun (measurable_queueTime u) (measurable_queueTime v)).inter ?_)
    by_cases h : toLex (u.length, u) ≤ toLex (v.length, v) <;> simp [h]
  change MeasurableSet {s : BirthQueue |
    u ∈ s.pending ∧ ∀ v : Address, v ∈ s.pending → birthKey s u ≤ birthKey s v}
  simp only [Set.ofPred_and, Set.ofPred_forall, imp_iff_not_or, Set.ofPred_or]
  exact (hm u).inter (.iInter fun v => (hm v).compl.union (hle v))

private theorem measurable_nextBirthRead : Measurable nextBirthRead := by
  apply measurable_to_countable'
  intro u
  have hf : Measurable (fun s : BirthQueue => firstUnused s.read) :=
    (measurable_of_countable firstUnused).comp measurable_fst
  rw [show nextBirthRead ⁻¹' {u} =
    {s : BirthQueue | IsFirstBirth s u} ∪
      ({s : BirthQueue | s.pending.Nonempty}ᶜ ∩ {s : BirthQueue | firstUnused s.read = u}) by
    ext s
    by_cases h : s.pending.Nonempty
    · simp [h, nextBirthRead_eq_iff h u]
    · have hn : ¬ IsFirstBirth s u := fun hu => h ⟨u, hu.1⟩
      simp [h, hn, nextBirthRead]]
  exact (measurableSet_isFirstBirth u).union
    (measurableSet_queueNonempty.compl.inter (hf (measurableSet_singleton _)))

private theorem measurable_lookup {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {a : α → ι} (ha : Measurable a) {f : ι → α → β} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (a x) x) := by
  intro U hU
  rw [show (fun x => f (a x) x) ⁻¹' U = ⋃ i, (a ⁻¹' {i}) ∩ (f i ⁻¹' U) by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨a x, rfl, h⟩, fun ⟨_, he, h⟩ => he ▸ h⟩]
  exact .iUnion fun i => (ha (measurableSet_singleton i)).inter (hf i hU)

private theorem measurable_insertRead {α : Type*} [MeasurableSpace α]
    {s : α → BirthQueue} (hs : Measurable s) :
    Measurable (fun x => insert (nextBirthRead (s x)) (s x).read) := by
  have hread : Measurable (fun x => (s x).read) := measurable_fst.comp hs
  exact measurable_lookup (measurable_nextBirthRead.comp hs) fun u =>
    (measurable_of_countable (fun A : Finset Address => insert u A)).comp hread

private theorem measurable_queueChildren {α : Type*} [MeasurableSpace α]
    {s : α → BirthQueue} (hs : Measurable s) {r : α → Reproduction} (hr : Measurable r) :
    Measurable (fun x => queueChildren (s x) (r x)) := by
  have hcount : Measurable (fun x => (r x).1) := measurable_fst.comp hr
  have hchildren : Measurable (fun x => childAddresses (nextBirthRead (s x)) (r x).1) :=
    measurable_lookup (measurable_nextBirthRead.comp hs) fun u =>
      (measurable_from_nat (f := childAddresses u)).comp hcount
  unfold queueChildren
  exact Measurable.ite (hs measurableSet_queueNonempty) hchildren measurable_const

private theorem measurable_updateTimes {α : Type*} [MeasurableSpace α]
    {s : α → BirthQueue} (hs : Measurable s) {r : α → Reproduction} (hr : Measurable r)
    {children : α → Finset Address} (hchildren : Measurable children) :
    Measurable (fun (x : α) (v : Address) => if v ∈ children x then
      (s x).time (nextBirthRead (s x)) + (r x).2 (v.getLastD 0 - 1) else (s x).time v) := by
  apply Measurable.of_eval
  intro v
  have ht (u : Address) : Measurable (fun x => (s x).time u) := (measurable_queueTime u).comp hs
  have ha : Measurable (fun x => (r x).2 (v.getLastD 0 - 1)) :=
    (measurable_pi_apply _).comp (measurable_snd.comp hr)
  have hnextTime : Measurable (fun x => (s x).time (nextBirthRead (s x))) :=
    measurable_lookup (measurable_nextBirthRead.comp hs) ht
  exact Measurable.ite (hchildren (measurableSet_mem_finset v)) (hnextTime.add ha) (ht v)

private theorem measurable_advanceBirthQueue {α : Type*} [MeasurableSpace α]
    {s : α → BirthQueue} (hs : Measurable s) {r : α → Reproduction} (hr : Measurable r) :
    Measurable (fun x => advanceBirthQueue (s x) (r x)) := by
  have hread := measurable_insertRead hs
  have hchildren := measurable_queueChildren hs hr
  have hnextPending := ((measurable_queuePending.comp hs).union_finset hchildren).sdiff_finset hread
  have htimes := measurable_updateTimes hs hr hchildren
  unfold advanceBirthQueue
  exact .prodMk hread (.prodMk hnextPending htimes)

private def replayBirthQueue : (n : ℕ) → (Fin n → Reproduction) → BirthQueue
  | 0, _ => initialQueue
  | n + 1, r =>
    advanceBirthQueue (replayBirthQueue n fun i => r i.castSucc) (r (Fin.last n))

private theorem measurable_replayBirthQueue (n : ℕ) : Measurable (replayBirthQueue n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hprefix : Measurable (fun (r : Fin (n + 1) → Reproduction) (i : Fin n) => r i.castSucc) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    exact measurable_advanceBirthQueue (ih.comp hprefix) (measurable_pi_apply (Fin.last n))

private theorem replayBirthQueue_eq (ω : Ω) (n : ℕ) :
    replayBirthQueue n (fun i => readLitter M i ω) = birthQueue M ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advanceBirthQueue (replayBirthQueue n (fun i => readLitter M i ω))
      (readLitter M n ω) = _
    rw [ih]
    rfl

private theorem birthRead_measurable_from_history (n : ℕ) :
    ∃ f : (Fin n → Reproduction) → Address, Measurable f ∧
      ∀ ω, birthRead M n ω = f (fun i => readLitter M i ω) :=
  ⟨nextBirthRead ∘ replayBirthQueue n,
    measurable_nextBirthRead.comp (measurable_replayBirthQueue n),
    fun ω => congrArg nextBirthRead (replayBirthQueue_eq M ω n).symm⟩

private theorem measurable_readLitter (hm : ∀ u, Measurable (M.reproduction u)) (n : ℕ) :
    Measurable (readLitter M n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨f, hf, he⟩ := birthRead_measurable_from_history M n
    have hhist : Measurable (fun (ω : Ω) (i : Fin n) => readLitter M i ω) :=
      Measurable.of_eval fun i => ih i i.isLt
    have hread : Measurable (birthRead M n) := by
      rw [funext he]
      exact hf.comp hhist
    exact measurable_lookup hread hm

private theorem pending_by_of_unread (ω : Ω) (t : ℝ) {s : BirthQueue}
    (hs : QueueCorrect M ω s)
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i)
    {u : Address} (hu : u ∈ bornBy M t ω) (hunread : u ∉ s.read) :
    ∃ v ∈ s.pending, s.time v ≤ t := by
  induction u using List.reverseRecOn with
  | nil =>
    have h := (hs.1 []).mpr ⟨hunread, hu.1, Or.inl rfl⟩
    exact ⟨[], h, (hs.2 [] h).trans_le hu.2⟩
  | append_singleton p j ih =>
    by_cases hp : p ∈ s.read
    · have h := (hs.1 _).mpr ⟨hunread, hu.1, Or.inr ⟨p, j, rfl, hp⟩⟩
      exact ⟨_, h, (hs.2 _ h).trans_le hu.2⟩
    · obtain ⟨hpp, hj, hcount⟩ := (present_snoc _ _ _).mp hu.1
      rw [M.tree_eq, count_eq_degree _ (M.tree_eq ω ▸ hpp)] at hcount
      have hlt : M.birthTime ω p < M.birthTime ω (p ++ [j]) := by
        rw [birthTime_child]
        exact lt_add_of_pos_right _ (hpos _ _ (by omega))
      exact ih ⟨hpp, hlt.le.trans hu.2⟩ hp

private theorem next_mem_bornBy_of_unread (ω : Ω) (t : ℝ) (n : ℕ)
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i)
    {u : Address} (hu : u ∈ bornBy M t ω) (hunread : u ∉ (birthQueue M ω n).read) :
    birthRead M n ω ∈ bornBy M t ω := by
  let s := birthQueue M ω n
  have hs := birthQueue_correct M ω n
  obtain ⟨v, hv, ht⟩ := pending_by_of_unread M ω t hs hpos hu hunread
  have hmin := nextBirthRead_first (s := s) ⟨v, hv⟩
  have hle := Prod.Lex.monotone_fst _ _ (hmin.2 v hv)
  exact ⟨((hs.1 _).mp hmin.1).2.1, (hs.2 _ hmin.1).symm.trans_le (hle.trans ht)⟩

private theorem birthQueue_card_read (ω : Ω) (n : ℕ) : (birthQueue M ω n).read.card = n := by
  rw [birthQueue_read_eq, Finset.card_image_of_injective _ (birthRead_injective M ω),
    Finset.card_range]

/-- The completed prefix includes every birth at the cut, with ties counted separately. -/
private theorem bornBy_eq_read_prefix (ω : Ω) (t : ℝ)
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i)
    (hfin : M.totalBirths t ω ≠ ⊤) :
    ((birthQueue M ω (bornBy M t ω).ncard).read : Set Address) = bornBy M t ω := by
  let B := bornBy M t ω
  have hB := finite_bornBy M t ω hfin
  have hcard : hB.toFinset.card = B.ncard := (Set.ncard_eq_toFinset_card _ hB).symm
  have hsub (n : ℕ) (hn : n ≤ B.ncard) : (birthQueue M ω n).read ⊆ hB.toFinset := by
    induction n with
    | zero => exact Finset.empty_subset _
    | succ n ih =>
      change insert (birthRead M n ω) (birthQueue M ω n).read ⊆ _
      refine Finset.insert_subset_iff.mpr ⟨hB.mem_toFinset.mpr ?_, ih (Nat.le_of_succ_le hn)⟩
      obtain ⟨u, hu, hnot⟩ : ∃ u ∈ B, u ∉ (birthQueue M ω n).read := by
        by_contra! h
        have hc := Finset.card_le_card (s := hB.toFinset) (t := (birthQueue M ω n).read)
          (fun u hu => h u (hB.mem_toFinset.mp hu))
        rw [hcard, birthQueue_card_read] at hc
        omega
      exact next_mem_bornBy_of_unread M ω t n hpos hu hnot
  have he := Finset.eq_of_subset_of_card_le (hsub _ le_rfl) (by
    rw [hcard, birthQueue_card_read])
  exact (congrArg (fun A : Finset Address => (A : Set Address)) he).trans hB.coe_toFinset

private theorem sum_read_prefix (ω : Ω) (t : ℝ)
    (hpos : ∀ (u : Address) (i : ℕ), i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i)
    (hfin : M.totalBirths t ω ≠ ⊤) (f : Address → ℝ) :
    (∑ i ∈ Finset.range (bornBy M t ω).ncard, f (birthRead M i ω)) =
      ∑' u : bornBy M t ω, f u := by
  let n := (bornBy M t ω).ncard
  have he := bornBy_eq_read_prefix M ω t hpos hfin
  calc
    _ = ∑ u ∈ (birthQueue M ω n).read, f u := by
      rw [birthQueue_read_eq, Finset.sum_image (birthRead_injective M ω).injOn]
    _ = ∑' u : ((birthQueue M ω n).read : Set Address), f u :=
      (Finset.tsum_subtype _ _).symm
    _ = _ := by rw [he]

private theorem litterMeasure_Iic_eq_card (r : Reproduction) (b : ℝ) :
    AddressedReproduction.litterMeasure r (Set.Iic b) = ((youngLitter r b).card : ℝ≥0∞) := by
  rw [AddressedReproduction.litterMeasure_eq, Measure.finsetSum_apply, youngLitter,
    Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one, Measure.dirac_apply' _ measurableSet_Iic, active, Set.indicator,
    Set.mem_Iic]
  exact Fin.sum_univ_eq_sum_range (fun i => if r.2 i ≤ b then (1 : ℝ≥0∞) else 0) r.1

private theorem shortAgeCount_eq_toReal (r : Reproduction) (b : ℝ) :
    ((youngLitter r b).card : ℝ) = (AddressedReproduction.litterMeasure r (Set.Iic b)).toReal := by
  simp [litterMeasure_Iic_eq_card]

private theorem measurable_shortAgeCount (b : ℝ) :
    Measurable (fun r : Reproduction => ((youngLitter r b).card : ℝ)) := by
  simp_rw [shortAgeCount_eq_toReal]
  exact (measurable_litterMeasure_apply measurableSet_Iic).ennreal_toReal

/-- The intensity of the closed age interval is the root-law mean of its count. -/
private theorem rootLaw_shortAgeCount (b : ℝ) (hroot : Measurable (M.reproduction []))
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤) :
    let L := M.law.map (M.reproduction [])
    Integrable (fun r => ((youngLitter r b).card : ℝ)) L ∧
      (∫ r, ((youngLitter r b).card : ℝ) ∂L) = (M.intensity (Set.Iic b)).toReal := by
  intro L
  let f (r : Reproduction) := AddressedReproduction.litterMeasure r (Set.Iic b)
  have hf : Measurable f := measurable_litterMeasure_apply measurableSet_Iic
  have hmean : ∫⁻ r, f r ∂L = M.intensity (Set.Iic b) :=
    (lintegral_map hf hroot).trans
      (((hasReproductionIntensity_iff M).mp hint (Set.Iic b) measurableSet_Iic).symm)
  have hfinite : M.intensity (Set.Iic b) ≠ ⊤ :=
    ne_top_of_le_ne_top hlitter (measure_mono (Set.subset_univ _))
  have hpointwise : ∀ᵐ r ∂L, f r < ⊤ := ae_of_all _ fun r => by
    simp [f, litterMeasure_Iic_eq_card]
  simp_rw [shortAgeCount_eq_toReal]
  exact ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable (hmean.symm ▸ hfinite),
    (integral_toReal hf.aemeasurable hpointwise).trans (congrArg ENNReal.toReal hmean)⟩

/-- The empirical mean through each real time converges by substitution of the chronological
prefix length into the strong law. -/
private theorem ae_birthOrder_integrable_average_of_adaptiveSampling
    (count : Reproduction → ℝ) (hc : Measurable count)
    (hi : Integrable count (M.law.map (M.reproduction [])))
    (hmeas : ∀ u, Measurable (M.reproduction u))
    (hpos : M.PositiveBirths) (hfin : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (hsampling : iIndepFun (readLitter M) M.law ∧
      ∀ n, M.law.map (readLitter M n) = M.law.map (M.reproduction [])) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ =>
        (∑' u : bornBy M t ω, count (M.reproduction u ω)) /
          (bornBy M t ω).ncard) atTop (𝓝 (∫ r, count r ∂(M.law.map (M.reproduction [])))) := by
  let L := M.law.map (M.reproduction [])
  let X (n : ℕ) : Ω → ℝ := count ∘ readLitter M n
  have hd (n : ℕ) : IdentDistrib (X n) count M.law L := by
    have hr : IdentDistrib (readLitter M n) id M.law L :=
      ⟨(measurable_readLitter M hmeas n).aemeasurable, measurable_id.aemeasurable, by
        rw [Measure.map_id]
        exact hsampling.2 n⟩
    exact hr.comp hc
  have h := strong_law_ae_real X ((hd 0).integrable_iff.mpr hi)
    (fun _ _ hij => (hsampling.1.indepFun hij).comp hc hc)
    (fun n => (hd n).trans (hd 0).symm)
  rw [(hd 0).integral_eq] at h
  filter_upwards [h, (positiveBirths_iff M).mp hpos, hfin] with ω hω hposω hfinω
  intro hsurv
  refine (hω.comp (tendsto_ncard_bornBy M ω hsurv hfinω)).congr fun t => ?_
  change (∑ i ∈ Finset.range (bornBy M t ω).ncard,
    count (M.reproduction (birthRead M i ω) ω)) / _ = _
  rw [sum_read_prefix M ω _ hposω (hfinω _)
    (fun u => count (M.reproduction u ω))]

/-- The empirical mean through each real time converges by substitution of the chronological
prefix length into the strong law. -/
private theorem ae_birthOrder_average_real_of_adaptiveSampling
    (b : ℝ) (hmeas : ∀ u, Measurable (M.reproduction u))
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hpos : M.PositiveBirths) (hfin : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (hsampling : iIndepFun (readLitter M) M.law ∧
      ∀ n, M.law.map (readLitter M n) = M.law.map (M.reproduction [])) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ =>
        (∑' u : bornBy M t ω, ((youngLitter (M.reproduction u ω) b).card : ℝ)) /
          (bornBy M t ω).ncard) atTop (𝓝 (M.intensity (Set.Iic b)).toReal) := by
  obtain ⟨hi, hmean⟩ := rootLaw_shortAgeCount M b (hmeas []) hint hlitter
  have h := ae_birthOrder_integrable_average_of_adaptiveSampling M
    (fun r => (youngLitter r b).card) (measurable_shortAgeCount b) hi hmeas hpos hfin hsampling
  rw [hmean] at h
  exact h

/-- The input to near-frontier row growth, conditional on the adaptive-sampling law
for the chronological litter reads under the original measure. -/
private theorem ae_birthOrder_average_of_adaptiveSampling
    (b : ℝ) (hb : 0 < b) (hmeas : ∀ u, Measurable (M.reproduction u))
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hpos : M.PositiveBirths) (hfin : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (hsampling : iIndepFun (readLitter M) M.law ∧
      ∀ n, M.law.map (readLitter M n) = M.law.map (M.reproduction [])) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ =>
        (∑' u : bornBy M ((k : ℝ) * b) ω, ((youngLitter (M.reproduction u ω) b).card : ℝ)) /
          (bornBy M ((k : ℝ) * b) ω).ncard) atTop (𝓝 (M.intensity (Set.Iic b)).toReal) := by
  have hgrid : Tendsto (fun k : ℕ => (k : ℝ) * b) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hb).2 tendsto_natCast_atTop_atTop
  filter_upwards [ae_birthOrder_average_real_of_adaptiveSampling M b hmeas hint hlitter
    hpos hfin hsampling] with ω hω hsurv
  exact (hω hsurv).comp hgrid

/-- Nerman's (6.22): the discounted number of births is eventually bounded by the
coming-generation weight, with a deterministic bound from the short-age litter mean. -/
private theorem ae_discounted_birth_count_le_weight_of_adaptiveSampling
    (b : ℝ) (hmeas : ∀ u, Measurable (M.reproduction u))
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (hpos : M.PositiveBirths) (hfin : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (hsampling : iIndepFun (readLitter M) M.law ∧
      ∀ n, M.law.map (readLitter M n) = M.law.map (M.reproduction [])) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      ∀ᶠ t : ℝ in atTop, Real.exp (-t) * (bornBy M t ω).ncard ≤
        (Real.exp b / (((M.intensity (Set.Iic b)).toReal - 1) / 2)) *
          comingGenerationWeight M t ω := by
  exact ae_discounted_birth_count_le_weight_of_average M b hm hfin
    (ae_birthOrder_average_real_of_adaptiveSampling M b hmeas hint hlitter hpos hfin hsampling)

private theorem integrable_litterCount (hmeas : Measurable (M.reproduction []))
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤) :
    Integrable (fun r : Reproduction => (r.1 : ℝ)) (M.law.map (M.reproduction [])) := by
  let L := M.law.map (M.reproduction [])
  let f (r : Reproduction) : ℝ≥0∞ := (r.1 : ℝ≥0∞)
  have hf : Measurable f :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp measurable_fst
  have he (r : Reproduction) : AddressedReproduction.litterMeasure r Set.univ = f r := by
    rw [AddressedReproduction.litterMeasure_eq, Measure.finsetSum_apply]
    simp [f]
  have hmean := (hasReproductionIntensity_iff M).mp hint Set.univ MeasurableSet.univ
  simp_rw [he] at hmean
  rw [← lintegral_map hf hmeas] at hmean
  have hfin : (∫⁻ r, f r ∂L) ≠ ⊤ := hmean ▸ hlitter
  simpa [f] using integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin

/-- With a finite mean litter size, the mass of the far frontier is bounded relative to
the current weight by an exponentially decreasing function of the horizon. -/
private theorem ae_farGenerationWeight_le_of_adaptiveSampling
    (b : ℝ) (hmeas : ∀ u, Measurable (M.reproduction u))
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (hpos : M.PositiveBirths) (hfin : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (hsampling : iIndepFun (readLitter M) M.law ∧
      ∀ n, M.law.map (readLitter M n) = M.law.map (M.reproduction [])) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, farGenerationWeight M t a ω ≤
        C * Real.exp (-a) * comingGenerationWeight M t ω := by
  let K := Real.exp b / (((M.intensity (Set.Iic b)).toReal - 1) / 2)
  let count (r : Reproduction) : ℝ := r.1
  let m := ∫ r, count r ∂(M.law.map (M.reproduction []))
  have hm₀ : 0 ≤ m := integral_nonneg fun _ => Nat.cast_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨(m + 1) * K, by positivity, ?_⟩
  have hi : Integrable count (M.law.map (M.reproduction [])) :=
    integrable_litterCount M (hmeas []) hint hlitter
  have hc : Measurable count := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
  have havg := ae_birthOrder_integrable_average_of_adaptiveSampling M count hc hi hmeas
    hpos hfin hsampling
  have hw := ae_discounted_birth_count_le_weight_of_adaptiveSampling M b hmeas hint hlitter hm
    hpos hfin hsampling
  filter_upwards [havg, hw, hfin] with ω hω hwω hfω hsurv
  have hlim := (hω hsurv).eventually (Iio_mem_nhds (lt_add_of_pos_right m zero_lt_one))
  filter_upwards [hlim, hwω hsurv, eventually_ge_atTop (0 : ℝ)] with t ht htw htime
  intro a
  let T : ℝ := (bornBy M t ω).ncard
  let S := ∑' u : bornBy M t ω, count (M.reproduction u ω)
  have hT : 0 < T := by
    have hp : ([] : Address) ∈ bornBy M t ω :=
      ⟨by simp, by simpa [M.birthTime_eq] using htime⟩
    dsimp [T]
    exact_mod_cast (Set.ncard_pos (finite_bornBy M t ω (hfω t))).mpr ⟨_, hp⟩
  change S / T < m + 1 at ht
  have hS : S ≤ (m + 1) * T := ((div_lt_iff₀ hT).mp ht).le
  have he : Real.exp (-(t + a)) = Real.exp (-a) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    farGenerationWeight M t a ω ≤ Real.exp (-(t + a)) * S :=
      farGenerationWeight_le M t a ω (hfω t)
    _ ≤ Real.exp (-(t + a)) * ((m + 1) * T) :=
      mul_le_mul_of_nonneg_left hS (Real.exp_nonneg _)
    _ = (m + 1) * Real.exp (-a) * (Real.exp (-t) * T) := by rw [he]; ring
    _ ≤ (m + 1) * Real.exp (-a) * (K * comingGenerationWeight M t ω) :=
      mul_le_mul_of_nonneg_left htw (by positivity)
    _ = ((m + 1) * K) * Real.exp (-a) * comingGenerationWeight M t ω := by ring

/-- The chronological litter law supplies Nerman's row-growth condition on every
nonnegatively shifted grid of mesh `b`. -/
private theorem ae_shifted_near_row_growth_of_adaptiveSampling
    (b : ℝ) (hb : 0 < b) (a : ℝ) (ha : 0 ≤ a)
    (hmeas : ∀ u, Measurable (M.reproduction u))
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (hpos : M.PositiveBirths) (hfin : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (hsampling : iIndepFun (readLitter M) M.law ∧
      ∀ n, M.law.map (readLitter M n) = M.law.map (M.reproduction [])) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      let N := fun k : ℕ => (nearGeneration M (a + (k : ℝ) * b) b ω).ncard
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, 0 < N k ∧
        ∑ j ∈ Finset.range (k + 1), (N j : ℝ) ≤ C * N k := by
  have hmul : Tendsto (fun k : ℕ => (k : ℝ) * b) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hb).2 tendsto_natCast_atTop_atTop
  have hgrid : Tendsto (fun k : ℕ => a + (k : ℝ) * b) atTop atTop := by
    refine tendsto_atTop.2 fun r => ((tendsto_atTop.1 hmul) (r - a)).mono ?_
    intro k hk
    linarith
  filter_upwards [ae_birthOrder_average_real_of_adaptiveSampling M b hmeas hint hlitter
    hpos hfin hsampling, hfin] with ω hω hf hsurv
  exact near_row_growth_of_youngLitter_average_shifted M b hb a ha ω hf hm
    ((hω hsurv).comp hgrid)

/-- Nerman's (6.11) for a shift up to the birth horizon, conditional only on the
chronological adaptive-sampling law in addition to the reproduction hypotheses. -/
private theorem ae_weight_shift_div_of_adaptiveSampling
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hpos : M.PositiveBirths) (hmalth : M.MalthusianOne)
    (b : ℝ) (hb : 0 < b) (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (a : ℝ) (ha : 0 ≤ a) (s : ℝ) (hs : 0 ≤ s) (hsb : s ≤ b)
    (hsampling : iIndepFun (readLitter M) M.law ∧
      ∀ n, M.law.map (readLitter M n) = M.law.map (M.reproduction [])) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => comingGenerationWeight M (a + (k : ℝ) * b + s) ω /
        comingGenerationWeight M (a + (k : ℝ) * b) ω) atTop (𝓝 1) := by
  let _ := hsampling.1.isProbabilityMeasure
  obtain ⟨hmeas, _, _⟩ := reproduction_laws_of_regular M χ hχ
  have hfin := ae_finite_births_of_regular M hint hpos hmalth χ hχ
  have hg := ae_shifted_near_row_growth_of_adaptiveSampling M b hb a ha hmeas hint hlitter hm
    hpos hfin hsampling
  have hrow := ae_weightRowError_div_tendsto M χ hχ hint hpos hmalth hlitter b hb a s hs hsb hg
  filter_upwards [hg, hrow, (positiveBirths_iff M).mp hpos, hfin] with ω hgω hrowω hp hf hsurv
  obtain ⟨_, _, hN⟩ := hgω hsurv
  exact tendsto_comingGenerationWeight_shift_div_of_row_error M ω hsurv
    (fun k => a + (k : ℝ) * b) (fun _ => by positivity) hs hp hf (hN.mono fun _ h => h.1)
    (hrowω hsurv)

/-- Iterating the short-shift ratio gives the ratio for every fixed nonnegative shift. -/
private theorem ae_weight_fixed_shift_div_of_adaptiveSampling
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hpos : M.PositiveBirths) (hmalth : M.MalthusianOne)
    (b : ℝ) (hb : 0 < b) (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (a : ℝ) (ha : 0 ≤ a) (s : ℝ) (hs : 0 ≤ s)
    (hsampling : iIndepFun (readLitter M) M.law ∧
      ∀ n, M.law.map (readLitter M n) = M.law.map (M.reproduction [])) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => comingGenerationWeight M (a + (k : ℝ) * b + s) ω /
        comingGenerationWeight M (a + (k : ℝ) * b) ω) atTop (𝓝 1) := by
  let _ := hsampling.1.isProbabilityMeasure
  obtain ⟨n, hn⟩ := exists_nat_gt (s / b)
  have hn₀ : 0 < (n : ℝ) := (div_nonneg hs hb.le).trans_lt hn
  let d := s / (n : ℝ)
  have hd : 0 ≤ d := div_nonneg hs hn₀.le
  have hdb : d ≤ b := (div_le_iff₀ hn₀).mpr
    (by simpa only [mul_comm] using ((div_lt_iff₀ hb).mp hn).le)
  have hnd : (n : ℝ) * d = s := by
    rw [mul_comm]
    exact div_mul_cancel₀ s hn₀.ne'
  have hfin := ae_finite_births_of_regular M hint hpos hmalth χ hχ
  have hstep (m : ℕ) :
      ∀ᵐ ω ∂M.law, ω ∈ M.survival →
        Tendsto (fun k : ℕ => comingGenerationWeight M (a + (k : ℝ) * b + (m : ℝ) * d) ω /
          comingGenerationWeight M (a + (k : ℝ) * b) ω) atTop (𝓝 1) := by
    induction m with
    | zero =>
      filter_upwards [hfin] with ω hf hsurv
      refine tendsto_const_nhds.congr fun k => ?_
      have hy := comingGenerationWeight_pos M (a + (k : ℝ) * b) ω
        (by positivity) hsurv (hf _)
      simp [hy.ne']
    | succ m ih =>
      have hl := ae_weight_shift_div_of_adaptiveSampling M χ hχ hint hlitter hpos hmalth
        b hb hm (a + (m : ℝ) * d) (by positivity) d hd hdb hsampling
      filter_upwards [hl, ih, hfin] with ω hlω ihω hf hsurv
      have hlim := (hlω hsurv).mul (ihω hsurv)
      rw [mul_one] at hlim
      refine hlim.congr fun k => ?_
      have h₁ : a + (m : ℝ) * d + (k : ℝ) * b = a + (k : ℝ) * b + (m : ℝ) * d := by
        ring
      have h₂ : a + (m : ℝ) * d + (k : ℝ) * b + d =
          a + (k : ℝ) * b + ((m + 1 : ℕ) : ℝ) * d := by push_cast; ring
      have hY := comingGenerationWeight_pos M (a + (k : ℝ) * b + (m : ℝ) * d) ω
        (by positivity) hsurv (hf _)
      change (comingGenerationWeight M (a + (m : ℝ) * d + (k : ℝ) * b + d) ω /
        comingGenerationWeight M (a + (m : ℝ) * d + (k : ℝ) * b) ω) *
        (comingGenerationWeight M (a + (k : ℝ) * b + (m : ℝ) * d) ω /
          comingGenerationWeight M (a + (k : ℝ) * b) ω) =
        comingGenerationWeight M (a + (k : ℝ) * b + ((m + 1 : ℕ) : ℝ) * d) ω /
          comingGenerationWeight M (a + (k : ℝ) * b) ω
      rw [h₂, h₁, div_mul_div_cancel₀ hY.ne']
  simpa only [hnd] using hstep n

/-- Nerman's shifted-grid ratio on every integer subdivision of the sampling mesh. -/
private theorem ae_weight_shift_div_subdivision_of_adaptiveSampling
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hpos : M.PositiveBirths) (hmalth : M.MalthusianOne)
    (b : ℝ) (hb : 0 < b) (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 ≤ a) (s : ℝ) (hs : 0 ≤ s)
    (hsampling : iIndepFun (readLitter M) M.law ∧
      ∀ j, M.law.map (readLitter M j) = M.law.map (M.reproduction [])) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => comingGenerationWeight M (a + (k : ℝ) * (b / n) + s) ω /
        comingGenerationWeight M (a + (k : ℝ) * (b / n)) ω) atTop (𝓝 1) := by
  refine ae_grid_limit_of_residues M.law M.survival
    (fun t ω => comingGenerationWeight M (t + s) ω / comingGenerationWeight M t ω)
    1 b n hn a fun r => ?_
  exact ae_weight_fixed_shift_div_of_adaptiveSampling M χ hχ hint hlitter hpos hmalth b hb hm
    (a + (r.val : ℝ) * (b / n)) (by positivity) s hs hsampling

private def readMarked (χ : AddressedReproduction.Characteristic Ω) (n : ℕ) (ω : Ω) :
    Reproduction × (ℝ → ℝ) :=
  (readLitter M n ω, χ ω (birthRead M n ω))

private theorem measurable_readMarked (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) (n : ℕ) : Measurable (readMarked M χ n) := by
  have hmark := ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1
  have hm (u : Address) := measurable_fst.comp (hmark u)
  obtain ⟨f, hf, he⟩ := birthRead_measurable_from_history M n
  have hread : Measurable (birthRead M n) := by
    rw [funext he]
    exact hf.comp (Measurable.of_eval fun i => measurable_readLitter M hm i)
  exact measurable_lookup hread hmark

private theorem ae_markAverage_of_adaptiveSampling
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (V : (ℝ → ℝ) → ℝ) (hV : Measurable V) (hi : Integrable (fun ω => V (χ ω [])) M.law)
    (hpos : M.PositiveBirths) (hfin : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (hmarked : iIndepFun (readMarked M χ) M.law ∧ ∀ n, M.law.map (readMarked M χ n) =
      M.law.map (fun ω => (M.reproduction [] ω, χ ω []))) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => (∑' u : bornBy M t ω, V (χ ω u)) / (bornBy M t ω).ncard)
        atTop (𝓝 (∫ ω, V (χ ω []) ∂M.law)) := by
  let X (n : ℕ) (ω : Ω) := V (readMarked M χ n ω).2
  let R (ω : Ω) := (M.reproduction [] ω, χ ω [])
  have hR : Measurable R := ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1 []
  have hd (n : ℕ) : IdentDistrib (X n) (fun ω => V (χ ω [])) M.law M.law := by
    have hm : IdentDistrib (readMarked M χ n) R M.law M.law :=
      ⟨(measurable_readMarked M χ hχ n).aemeasurable, hR.aemeasurable, hmarked.2 n⟩
    exact hm.comp (hV.comp measurable_snd)
  have h := strong_law_ae_real X ((hd 0).integrable_iff.mpr hi)
    (fun _ _ hij => (hmarked.1.indepFun hij).comp (hV.comp measurable_snd) (hV.comp measurable_snd))
    (fun n => (hd n).trans (hd 0).symm)
  rw [(hd 0).integral_eq] at h
  filter_upwards [h, (positiveBirths_iff M).mp hpos, hfin] with ω hω hp hf hsurv
  refine (hω.comp (tendsto_ncard_bornBy M ω hsurv hf)).congr fun t => ?_
  change (∑ i ∈ Finset.range (bornBy M t ω).ncard, V (χ ω (birthRead M i ω))) / _ = _
  rw [sum_read_prefix M ω t hp (hf t) (fun u => V (χ ω u))]

/-- The old-characteristic bound when the chronological sampling law is supplied for the
joint litter and characteristic marks. The constant is independent of the cutoff. -/
private theorem ae_oldCharacteristic_le_of_markedAdaptiveSampling
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hpos : M.PositiveBirths) (hmalth : M.MalthusianOne)
    (b : ℝ) (hb : 0 < b) (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 ≤ a)
    (hmarked : iIndepFun (readMarked M χ) M.law ∧ ∀ j, M.law.map (readMarked M χ j) =
      M.law.map (fun ω => (M.reproduction [] ω, χ ω []))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᵐ ω ∂M.law, ω ∈ M.survival →
        ∀ᶠ k : ℕ in atTop,
          let t := a + (k : ℝ) * (b / n) + A
          Real.exp (-t) * M.characteristicSum (oldCharacteristic χ A) t ω /
            comingGenerationWeight M t ω ≤ C * Real.exp (-A) := by
  let _ := hmarked.1.isProbabilityMeasure
  have hroot := ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1 []
  have hsampling : iIndepFun (readLitter M) M.law ∧
      ∀ j, M.law.map (readLitter M j) = M.law.map (M.reproduction []) := by
    refine ⟨hmarked.1.comp (fun _ => Prod.fst) (fun _ => measurable_fst), fun j => ?_⟩
    have h := congrArg (fun P : Measure (Reproduction × (ℝ → ℝ)) => P.map Prod.fst) (hmarked.2 j)
    rw [Measure.map_map measurable_fst (measurable_readMarked M χ hχ j),
      Measure.map_map measurable_fst hroot] at h
    exact h
  obtain ⟨V, hVm, hV, hVi, hχV⟩ := exists_measurable_markEnvelope M χ hχ
  let K := Real.exp b / (((M.intensity (Set.Iic b)).toReal - 1) / 2)
  obtain ⟨hmeas, _, _⟩ := reproduction_laws_of_regular M χ hχ
  have hfin := ae_finite_births_of_regular M hint hpos hmalth χ hχ
  exact ae_oldCharacteristic_le_of_markAverage M χ V hV hχV K (by dsimp [K]; positivity)
    a (b / n) ha (div_pos hb (by exact_mod_cast hn)) hfin
    (ae_discounted_birth_count_le_weight_of_adaptiveSampling M b hmeas hint hlitter hm
      hpos hfin hsampling)
    (ae_markAverage_of_adaptiveSampling M χ hχ V hVm hVi hpos hfin hmarked)
    (fun A hA => ae_weight_shift_div_subdivision_of_adaptiveSampling M χ hχ hint hlitter hpos
      hmalth b hb hm n hn a ha A hA hsampling)

private abbrev LitterSampling : Prop :=
  iIndepFun (readLitter M) M.law ∧
    ∀ n, M.law.map (readLitter M n) = M.law.map (M.reproduction [])

private abbrev MarkedSampling (χ : AddressedReproduction.Characteristic Ω) : Prop :=
  iIndepFun (readMarked M χ) M.law ∧
    ∀ n, M.law.map (readMarked M χ n) = M.law.map (fun ω => (M.reproduction [] ω, χ ω []))

private theorem MarkedSampling.map {χ : AddressedReproduction.Characteristic Ω}
    (hχ : M.RegularCharacteristic χ) (h : MarkedSampling M χ)
    (H : (ℝ → ℝ) → ℝ → ℝ) (hm : Measurable H) :
    MarkedSampling M (fun ω u => H (χ ω u)) := by
  let f (p : Reproduction × (ℝ → ℝ)) := (p.1, H p.2)
  have hf : Measurable f := measurable_fst.prodMk (hm.comp measurable_snd)
  refine ⟨h.1.comp (fun _ => f) (fun _ => hf), fun n => ?_⟩
  have he := congrArg (fun P : Measure (Reproduction × (ℝ → ℝ)) => P.map f) (h.2 n)
  rw [Measure.map_map hf (measurable_readMarked M χ hχ n),
    Measure.map_map hf (((regularCharacteristic_iff M χ).mp hχ).2.2.2.1 [])] at he
  exact he

private theorem ae_characteristicRow_of_adaptiveSampling
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hp : M.PositiveBirths) (hone : M.MalthusianOne)
    (b : ℝ) (hb : 0 < b) (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 ≤ a) (L : ℝ) (hL : 0 ≤ L)
    (hsampling : LitterSampling M) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => nearDaughterCharacteristicError M χ (a + (k : ℝ) * (b / n)) L b ω /
        (nearGeneration M (a + (k : ℝ) * (b / n)) b ω).ncard) atTop (𝓝 0) := by
  let _ := hsampling.1.isProbabilityMeasure
  obtain ⟨hmeas, _, _⟩ := reproduction_laws_of_regular M χ hχ
  have hfin := ae_finite_births_of_regular M hint hp hone χ hχ
  apply ae_grid_limit_of_residues M.law M.survival
    (fun t ω => nearDaughterCharacteristicError M χ t L b ω / (nearGeneration M t b ω).ncard)
    0 b n hn a
  intro r
  have hshift : 0 ≤ a + (r.val : ℝ) * (b / n) := by positivity
  exact ae_characteristicRowError_div_tendsto M χ hχ hint hp hone b hb _ L hL
    (ae_shifted_near_row_growth_of_adaptiveSampling M b hb _ hshift hmeas hint hlitter hm hp
      hfin hsampling)

/-- The centered daughter row for the age cutoff, on each subdivided grid. -/
private theorem ae_cutoffCharacteristicRow_of_adaptiveSampling
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hp : M.PositiveBirths) (hone : M.MalthusianOne)
    (b : ℝ) (hb : 0 < b) (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 ≤ a) (A L : ℝ) (hA : 0 ≤ A) (hL : A < L)
    (hsampling : LitterSampling M) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ =>
        let t := a + (k : ℝ) * (b / n)
        nearDaughterCharacteristicError M (fun ξ u => cutoffMark A (χ ξ u)) t L b ω /
          (nearGeneration M t b ω).ncard) atTop (𝓝 0) :=
  ae_characteristicRow_of_adaptiveSampling M _ (regular_cutoffMark M χ hχ A)
    hint hlitter hp hone b hb hm n hn a ha L (hA.trans hL.le) hsampling

private theorem ae_characteristicGrid_of_adaptiveSampling
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hp : M.PositiveBirths) (hone : M.MalthusianOne) (hnl : M.NonLattice)
    (hmean : M.PositiveFiniteDiscountedMeanAge)
    (b : ℝ) (hb : 0 < b) (hm : 1 < (M.intensity (Set.Iic b)).toReal)
    (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 ≤ a)
    (hsampling : LitterSampling M) (hmarked : MarkedSampling M χ) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => Real.exp (-(a + (k : ℝ) * (b / n))) *
        M.characteristicSum χ (a + (k : ℝ) * (b / n)) ω /
          comingGenerationWeight M (a + (k : ℝ) * (b / n)) ω)
        atTop (𝓝 ((∫ u, Real.exp (-u) * u ∂M.intensity)⁻¹ * M.discountedExpectation χ)) := by
  let _ := hsampling.1.isProbabilityMeasure
  let d := b / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < d := div_pos hb hn'
  obtain ⟨hmeas, _, _⟩ := reproduction_laws_of_regular M χ hχ
  have hfin := ae_finite_births_of_regular M hint hp hone χ hχ
  obtain ⟨K, _, hK⟩ :=
    ae_farGenerationWeight_le_of_adaptiveSampling M b hmeas hint hlitter hm hp hfin hsampling
  obtain ⟨C, _, hC⟩ := ae_oldCharacteristic_le_of_markedAdaptiveSampling M χ hχ
    hint hlitter hp hone b hb hm n hn a ha hmarked
  let j (q : ℕ) := (q + 1) * n
  have hj : Tendsto j atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun q hq =>
      hq.trans ((Nat.le_succ q).trans (Nat.le_mul_of_pos_right _ hn))
  refine ae_characteristicGrid_of_rows M χ hχ hint hp hone a d ha hd j hj _
    (tendsto_discounted_characteristicMean M hint hp hnl hone hmean χ hχ) K C hK
    (fun q => hC _ (by positivity)) (fun q => ?_) (fun q => ?_)
  · exact ae_weight_shift_div_subdivision_of_adaptiveSampling M χ hχ hint hlitter hp hone
      b hb hm n hn a ha _ (by positivity) hsampling
  · let L := 2 * ((j q : ℝ) * d)
    have hL : L = ((2 * (q + 1) : ℕ) : ℝ) * b := by
      dsimp [L, j, d]; push_cast; field_simp
    have hLb : b ≤ L := by rw [hL]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have hLi : 1 < (M.intensity (Set.Iic L)).toReal := hm.trans_le
      (ENNReal.toReal_mono (ne_top_of_le_ne_top hlitter (measure_mono (Set.subset_univ _)))
        (measure_mono (Set.Iic_subset_Iic.mpr hLb)))
    have hSize : 0 < 2 * j q := by dsimp [j]; positivity
    have hMesh : L / (↑(2 * j q) : ℝ) = d := by
      rw [div_eq_iff_mul_eq (by exact_mod_cast hSize.ne')]
      dsimp [L]; push_cast; ring
    have h := ae_characteristicRow_of_adaptiveSampling M χ hχ hint hlitter hp hone
      L (hb.trans_le hLb) hLi (2 * j q) hSize a ha L (hb.le.trans hLb) hsampling
    rwa [hMesh] at h

/-- The real-time ratio, conditional on the chronological sampling laws. -/
private theorem ae_tendsto_characteristicSum_div_on_survival_of_adaptiveSampling
    [IsProbabilityMeasure M.law] (hint : M.HasReproductionIntensity) (hp : M.PositiveBirths)
    (hnl : M.NonLattice) (hone : M.MalthusianOne) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hmean : M.PositiveFiniteDiscountedMeanAge)
    (φ ψ : AddressedReproduction.Characteristic Ω) (hφ : M.RegularCharacteristic φ)
    (hψ : M.RegularCharacteristic ψ) (hI : 0 < M.discountedExpectation ψ)
    (hsampling : LitterSampling M) (hφSampling : MarkedSampling M φ)
    (hψSampling : MarkedSampling M ψ) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => M.characteristicSum φ t ω / M.characteristicSum ψ t ω)
        atTop (𝓝 (M.discountedExpectation φ / M.discountedExpectation ψ)) := by
  obtain ⟨b, hb, hm⟩ := exists_supercritical_birth_window M hint hp hone hlitter
  let d (n : ℕ) := b / (↑(n + 1 : ℕ) : ℝ)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd₀ : Tendsto d atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat b).comp (tendsto_add_atTop_nat 1)
  refine ae_realTime_ratio_of_grids M φ ψ hφ hψ hI
    (ae_finite_births_of_regular M hint hp hone φ hφ) d hd hd₀
    (inv_pos.mpr (tilted_meanAge_pos M hint hp hmean)) ?_ (fun n => ?_)
  · rintro χ (rfl | rfl) H hH hReg n
    · simpa only [zero_add] using ae_characteristicGrid_of_adaptiveSampling M _ hReg hint
        hlitter hp hone hnl hmean b hb hm (n + 1) (Nat.succ_pos _) 0 le_rfl hsampling
        (MarkedSampling.map M hφ hφSampling H hH)
    · simpa only [zero_add] using ae_characteristicGrid_of_adaptiveSampling M _ hReg hint
        hlitter hp hone hnl hmean b hb hm (n + 1) (Nat.succ_pos _) 0 le_rfl hsampling
        (MarkedSampling.map M hψ hψSampling H hH)
  · have h := ae_weight_shift_div_subdivision_of_adaptiveSampling M φ hφ hint hlitter hp hone
      b hb hm (n + 1) (Nat.succ_pos _) 0 le_rfl (d n) (hd n).le hsampling
    filter_upwards [h] with ω hw hsurv
    refine (hw hsurv).congr fun k => ?_
    simp only [zero_add, d, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
