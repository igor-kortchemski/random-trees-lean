/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.Construction
public import BGW.LocallyFinite.Normalization
import Mathlib.Data.List.GetD

/-!
# One-endedness of the size-biased spinal tree

Rays use one-based child indices; simultaneous finiteness of off-ray subtrees gives uniqueness.
The explicit spinal construction yields almost-sure one-endedness in the covered regimes.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set BGW BGW.LocallyFinite
open scoped ENNReal BigOperators

namespace BGW.Spine

/-- The length-`n` address of a sequence of one-based child indices. -/
def rayAddress (r : ℕ → ℕ) : ℕ → Address
  | 0 => []
  | n + 1 => rayAddress r n ++ [r n]
/-- A ray all of whose finite prefixes are vertices of `T`. -/
def IsInfiniteRay (T : Tree) (r : ℕ → ℕ) : Prop :=
  ∀ n, Present T (rayAddress r n)
/-- Reroot at an arbitrary address; absent addresses canonically become `leaf`. -/
def subtree (T : Tree) (u : Address) : Tree :=
  ⟨fun v => T.val (u ++ v), fun v j hj => by
    simpa only [List.append_assoc] using T.property (u ++ v) j hj⟩
/-- Rerooting at the empty address changes nothing. -/
@[simp] theorem subtree_nil (T : Tree) : subtree T [] = T := by
  rfl
/-- A one-child address gives the existing `child` operation. -/
@[simp] theorem subtree_singleton (T : Tree) (j : ℕ) : subtree T [j] = child T j := by
  rfl
private theorem subtree_cons (T : Tree) (j : ℕ) (u : Address) :
    subtree T (j :: u) = subtree (child T j) u := by
  apply Subtype.ext
  rfl
private theorem subtree_append (T : Tree) (u v : Address) :
    subtree T (u ++ v) = subtree (subtree T u) v := by
  apply Subtype.ext
  funext w
  simp only [subtree, List.append_assoc]
private theorem rayAddress_length (r : ℕ → ℕ) (n : ℕ) :
    (rayAddress r n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rayAddress, ih]
private theorem rayAddress_congr {r s : ℕ → ℕ} {n : ℕ}
    (h : ∀ m, m < n → r m = s m) : rayAddress r n = rayAddress s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rayAddress]
    rw [h n (Nat.lt_succ_self n)]
    congr 1
    exact ih fun m hm => h m (Nat.lt_succ_of_lt hm)
private theorem rayAddress_add (r : ℕ → ℕ) (m n : ℕ) :
    rayAddress r (m + n) = rayAddress r m ++ rayAddress (fun k => r (m + k)) n := by
  induction n with
  | zero => simp [rayAddress]
  | succ n ih =>
    rw [Nat.add_succ, rayAddress, rayAddress, ih, List.append_assoc]
private theorem present_append (T : Tree) (u v : Address) :
    Present T (u ++ v) ↔ Present T u ∧ Present (subtree T u) v := by
  induction u generalizing T with
  | nil => simp
  | cons j u ih =>
    simp only [List.cons_append, present_cons]
    rw [ih, subtree_cons]
    simp only [and_assoc]
/-- Presence descends through an already present rerooting address. -/
private theorem present_append_subtree {T : Tree} {u : Address} (hu : Present T u) (v : Address) :
    Present T (u ++ v) ↔ Present (subtree T u) v := by
  rw [present_append]
  simp [hu]
private theorem subtree_eq_leaf_of_not_present {T : Tree} {u : Address}
    (hu : ¬Present T u) : subtree T u = leaf := by
  apply Subtype.ext
  funext v
  exact not_present_offspring_zero T (u ++ v) (fun h => hu ((present_append T u v).mp h).1)
/-- Every subtree immediately leaving the displayed ray is finite, simultaneously at all depths. -/
def OffSpineFinite (T : Tree) (r : ℕ → ℕ) : Prop :=
  ∀ n j, j ≠ r n → FiniteVertices (subtree T (rayAddress r n ++ [j]))
/-- Existence and uniqueness of an infinite ray; finite trees do not qualify vacuously. -/
def OneEnded (T : Tree) : Prop :=
  ∃! r : ℕ → ℕ, IsInfiniteRay T r
/-- The observable child-index sequence of a constructed spine. -/
def spineRay (x : ℕ → SpineStep) : ℕ → ℕ :=
  fun n => (x n).1.2
/-- An off-spine subtree addressed through the observable ray of a joint tree/spine point. -/
def offSpineSubtree (z : Tree × (ℕ → ℕ)) (n j : ℕ) : Tree :=
  subtree z.1 (rayAddress z.2 n ++ [j])
/-- The generic ray and the constructed-spine address have the same prefixes. -/
@[simp] theorem rayAddress_spineRay (x : ℕ → SpineStep) (n : ℕ) :
    rayAddress (spineRay x) n = spineAddress x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rayAddress, spineAddress, spineRay, ih]
/-- Every explicitly constructed spine is an infinite ray of its tree. -/
theorem isInfiniteRay_spineRay (x : ℕ → SpineStep) (f : Offspring) :
    IsInfiniteRay (spinalTree x f) (spineRay x) := by
  intro n
  rw [rayAddress_spineRay]
  exact present_spineAddress x f n
private theorem finiteVertices_leaf : FiniteVertices leaf := by
  have he : {u : Address | Present leaf u} = {[]} := by
    ext u
    change Present leaf u ↔ u = []
    cases u with
    | nil => simp
    | cons j u =>
      constructor
      · intro hu
        simp only [Present, degree_leaf] at hu
        omega
      · intro h
        simp at h
  change {u : Address | Present leaf u}.Finite
  rw [he]
  exact Set.finite_singleton []
/-- In a locally finite tree, some infinite ray exists exactly when infinitely many vertices are
present. The forward direction is immediate; the reverse is the classical Kőnig infinity lemma
for this ordered, locally finite carrier. -/
theorem exists_infiniteRay_iff_not_finiteVertices (T : Tree) :
    (∃ r, IsInfiniteRay T r) ↔ ¬FiniteVertices T := by
  classical
  constructor
  · rintro ⟨r, hr⟩ hfin
    have hinj : Function.Injective (rayAddress r) := by
      intro m n h
      have hl := congrArg List.length h
      simpa only [rayAddress_length] using hl
    exact (Set.infinite_of_injective_forall_mem hinj fun n => hr n) hfin
  · intro hT
    have hnext : ∀ S : {S : Tree // ¬FiniteVertices S},
        ∃ j, 1 ≤ j ∧ j ≤ degree S.1 ∧ ¬FiniteVertices (child S.1 j) := by
      intro S
      by_contra h
      push Not at h
      exact S.2 ((finiteVertices_iff_children S.1).mpr fun j h1 h2 => h j h1 h2)
    let next (S : {S : Tree // ¬FiniteVertices S}) : {S : Tree // ¬FiniteVertices S} :=
      ⟨child S.1 (hnext S).choose, (hnext S).choose_spec.2.2⟩
    let Ts : ℕ → {S : Tree // ¬FiniteVertices S} :=
      fun n => Nat.rec ⟨T, hT⟩ (fun _ S => next S) n
    let r : ℕ → ℕ := fun n => (hnext (Ts n)).choose
    have hvalid (n : ℕ) : 1 ≤ r n ∧ r n ≤ degree (Ts n).1 :=
      ⟨(hnext (Ts n)).choose_spec.1, (hnext (Ts n)).choose_spec.2.1⟩
    have hTs (n : ℕ) : (Ts (n + 1)).1 = child (Ts n).1 (r n) := rfl
    have hsubtree (n : ℕ) : subtree T (rayAddress r n) = (Ts n).1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [rayAddress, subtree_append, ih, subtree_singleton, hTs]
    have hpresent (n : ℕ) : Present T (rayAddress r n) := by
      induction n with
      | zero => trivial
      | succ n ih =>
        apply (present_append T (rayAddress r n) [r n]).mpr
        refine ⟨ih, ?_⟩
        rw [hsubtree]
        exact ⟨(hvalid n).1, (hvalid n).2, trivial⟩
    exact ⟨r, hpresent⟩
/-- Address rerooting is measurable, including at absent addresses. -/
theorem measurable_subtree (u : Address) :
    Measurable (fun T : Tree => subtree T u) := by
  apply Measurable.subtype_mk
  exact Measurable.of_eval fun v => (continuous_offspring (u ++ v)).measurable
section

/-- The discrete measurable structure on finite addresses, local to this section's proofs. -/
local instance : MeasurableSpace Address := ⊤

private theorem measurable_rayAddress (n : ℕ) :
    Measurable (fun r : ℕ → ℕ => rayAddress r n) := by
  apply measurable_to_countable'
  intro u
  induction n generalizing u with
  | zero => cases u <;> simp [rayAddress]
  | succ n ih =>
    cases u using List.reverseRecOn with
    | nil =>
      have he : (fun r : ℕ → ℕ => rayAddress r (n + 1)) ⁻¹' {[]} = ∅ := by
        ext r
        simp [rayAddress]
      rw [he]
      exact MeasurableSet.empty
    | append_singleton v j =>
      have he : (fun r : ℕ → ℕ => rayAddress r (n + 1)) ⁻¹' {v ++ [j]} =
          {r | rayAddress r n = v} ∩ {r | r n = j} := by
        ext r
        simp [rayAddress]
      rw [he]
      apply (ih v).inter
      have hm : Measurable (fun r : ℕ → ℕ => r n) := measurable_pi_apply n
      exact hm (measurableSet_singleton j)

private theorem measurableSet_present (u : Address) :
    MeasurableSet {T : Tree | Present T u} := by
  induction u with
  | nil => simp
  | cons j u ih =>
    have hd : MeasurableSet {T : Tree | j ≤ degree T} :=
      measurableSet_le measurable_const continuous_degree.measurable
    have hc : MeasurableSet {T : Tree | Present (child T j) u} :=
      ih.preimage (continuous_child j).measurable
    have he : {T : Tree | Present T (j :: u)} =
        {T : Tree | 1 ≤ j} ∩ {T : Tree | j ≤ degree T} ∩
          {T : Tree | Present (child T j) u} := by
      ext T
      simp [and_assoc]
    rw [he]
    exact (MeasurableSet.const _).inter hd |>.inter hc
/-- The event that a tree and a sequence form an infinite ray is jointly measurable. -/
theorem measurableSet_isInfiniteRay_pair :
    MeasurableSet {z : Tree × (ℕ → ℕ) | IsInfiniteRay z.1 z.2} := by
  have he : {z : Tree × (ℕ → ℕ) | IsInfiniteRay z.1 z.2} =
      ⋂ n, ⋂ u : Address, {z | rayAddress z.2 n = u → Present z.1 u} := by
    ext z
    simp only [IsInfiniteRay, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h n u hu
      exact hu ▸ h n
    · intro h n
      exact h n (rayAddress z.2 n) rfl
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun u => ?_
  have ha : MeasurableSet {z : Tree × (ℕ → ℕ) | rayAddress z.2 n = u} :=
    (measurable_rayAddress n).comp measurable_snd (measurableSet_singleton u)
  have hp : MeasurableSet {z : Tree × (ℕ → ℕ) | Present z.1 u} :=
    (measurableSet_present u).preimage measurable_fst
  exact ha.imp hp
private theorem measurable_subtree_var :
    Measurable (fun z : Tree × Address => subtree z.1 z.2) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro v
  apply measurable_to_countable'
  intro k
  have he : (fun z : Tree × Address => z.1.val (z.2 ++ v)) ⁻¹' {k} =
      ⋃ u : Address, {z | z.2 = u} ∩ {z | z.1.val (u ++ v) = k} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨z.2, rfl, h⟩
    · rintro ⟨u, rfl, h⟩
      exact h
  rw [he]
  refine MeasurableSet.iUnion fun u => ?_
  exact (measurable_snd (measurableSet_singleton u)).inter
    ((continuous_offspring (u ++ v)).measurable.comp measurable_fst
      (measurableSet_singleton k))
/-- The observable off-spine subtree map is measurable on the joint tree/ray space. -/
theorem measurable_offSpineSubtree (n j : ℕ) :
    Measurable (fun z : Tree × (ℕ → ℕ) => offSpineSubtree z n j) := by
  have ha : Measurable (fun z : Tree × (ℕ → ℕ) => rayAddress z.2 n ++ [j]) := by
    apply measurable_to_countable'
    intro u
    cases u using List.reverseRecOn with
    | nil =>
      have he : (fun z : Tree × (ℕ → ℕ) => rayAddress z.2 n ++ [j]) ⁻¹'
          {[]} = ∅ := by
        ext z
        simp
      rw [he]
      exact MeasurableSet.empty
    | append_singleton v k =>
      have he : (fun z : Tree × (ℕ → ℕ) => rayAddress z.2 n ++ [j]) ⁻¹'
          {v ++ [k]} =
          {z | rayAddress z.2 n = v} ∩ {z | j = k} := by
        ext z
        simp
      rw [he]
      exact (((measurable_rayAddress n).comp measurable_snd)
        (measurableSet_singleton v)).inter (MeasurableSet.const _)
  exact measurable_subtree_var.comp (measurable_fst.prodMk ha)

end

/-- Simultaneous finiteness of all off-spine subtrees is a measurable joint event. -/
theorem measurableSet_offSpineFinite :
    MeasurableSet {z : Tree × (ℕ → ℕ) | OffSpineFinite z.1 z.2} := by
  have he : {z : Tree × (ℕ → ℕ) | OffSpineFinite z.1 z.2} =
      ⋂ n, ⋂ j, {z | j = z.2 n ∨ FiniteVertices (offSpineSubtree z n j)} := by
    ext z
    simp only [OffSpineFinite, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h n j
      by_cases hj : j = z.2 n
      · exact Or.inl hj
      · exact Or.inr (h n j hj)
    · intro h n j hj
      exact (h n j).resolve_left hj
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun j => ?_
  have hj : MeasurableSet {z : Tree × (ℕ → ℕ) | j = z.2 n} :=
    ((measurable_pi_apply n).comp measurable_snd) (measurableSet_singleton j)
  exact hj.union (measurableSet_finiteVertices.preimage (measurable_offSpineSubtree n j))
private theorem unique_infiniteRay_of_offSpineFinite {T : Tree} {r : ℕ → ℕ}
    (hfin : OffSpineFinite T r) (s : ℕ → ℕ)
    (hs : IsInfiniteRay T s) : s = r := by
  classical
  by_contra hsr
  have hd : ∃ n, s n ≠ r n := Function.ne_iff.mp hsr
  let n := Nat.find hd
  have hn : s n ≠ r n := Nat.find_spec hd
  have hmin : ∀ m, m < n → s m = r m := by
    intro m hm
    by_contra hne
    have hle := Nat.find_le (p := fun k => s k ≠ r k) (h := hd) hne
    exact (Nat.not_le_of_lt hm) hle
  have hprefix : rayAddress s n = rayAddress r n :=
    rayAddress_congr hmin
  have htail : IsInfiniteRay (subtree T (rayAddress r n ++ [s n]))
      (fun m => s (n + 1 + m)) := by
    intro m
    have hp := hs (n + 1 + m)
    have hnext : rayAddress s (n + 1) = rayAddress r n ++ [s n] := by
      rw [rayAddress, hprefix]
    rw [rayAddress_add, hnext] at hp
    exact ((present_append T (rayAddress r n ++ [s n])
      (rayAddress (fun m => s (n + 1 + m)) m)).mp hp).2
  exact (exists_infiniteRay_iff_not_finiteVertices _).mp ⟨fun m => s (n + 1 + m), htail⟩
    (hfin n (s n) hn)
/-- A displayed infinite ray with all off-ray subtrees finite is the unique infinite ray. -/
theorem oneEnded_of_offSpineFinite {T : Tree} {r : ℕ → ℕ}
    (hr : IsInfiniteRay T r) (hfin : OffSpineFinite T r) :
    OneEnded T :=
  ⟨r, hr, unique_infiniteRay_of_offSpineFinite hfin⟩
private def prependRay (u : Address) (s : ℕ → ℕ) : ℕ → ℕ :=
  fun n => u.getD n (s (n - u.length))
private theorem rayAddress_eq_ofFn (r : ℕ → ℕ) (n : ℕ) :
    rayAddress r n = List.ofFn (fun i : Fin n => r i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rayAddress, ih, List.ofFn_succ']
    simp only [Fin.val_castSucc, Fin.val_last, List.concat_eq_append]
private theorem rayAddress_prependRay_length (u : Address) (s : ℕ → ℕ) :
    rayAddress (prependRay u s) u.length = u := by
  rw [rayAddress_eq_ofFn]
  rw [show (fun i : Fin u.length => prependRay u s i) = u.get from
    funext fun i => by simp [prependRay]]
  exact List.ofFn_get u
private theorem rayAddress_prependRay_add (u : Address) (s : ℕ → ℕ) (n : ℕ) :
    rayAddress (prependRay u s) (u.length + n) = u ++ rayAddress s n := by
  rw [rayAddress_add, rayAddress_prependRay_length]
  congr 1
  apply rayAddress_congr
  intro m hm
  simp [prependRay]
private theorem isInfiniteRay_prependRay {T : Tree} {u : Address} (hu : Present T u)
    {s : ℕ → ℕ} (hs : IsInfiniteRay (subtree T u) s) :
    IsInfiniteRay T (prependRay u s) := by
  intro n
  rcases le_total n u.length with hn | hn
  · have h := hu
    rw [← rayAddress_prependRay_length u s, show u.length = n + (u.length - n) by
      omega, rayAddress_add] at h
    exact ((present_append T (rayAddress (prependRay u s) n)
      (rayAddress (fun k => prependRay u s (n + k)) (u.length - n))).mp h).1
  · have hn' : n = u.length + (n - u.length) := by omega
    rw [hn', rayAddress_prependRay_add]
    exact (present_append_subtree hu _).mpr (hs (n - u.length))
private theorem isInfiniteRay_tail {T : Tree} {r : ℕ → ℕ}
    (hr : IsInfiniteRay T r) (n : ℕ) :
    IsInfiniteRay (subtree T (rayAddress r n ++ [r n])) (fun m => r (n + 1 + m)) := by
  intro m
  have hp := hr (n + 1 + m)
  rw [rayAddress_add, rayAddress] at hp
  exact ((present_append T (rayAddress r n ++ [r n])
    (rayAddress (fun m => r (n + 1 + m)) m)).mp hp).2
private theorem oneEnded_iff (T : Tree) :
    OneEnded T ↔ ¬FiniteVertices T ∧ ¬∃ u j k, j ≠ k ∧ Present T (u ++ [j]) ∧
      Present T (u ++ [k]) ∧ ¬FiniteVertices (subtree T (u ++ [j])) ∧
      ¬FiniteVertices (subtree T (u ++ [k])) := by
  constructor
  · rintro ⟨r, hr, hu⟩
    refine ⟨(exists_infiniteRay_iff_not_finiteVertices T).mp ⟨r, hr⟩, ?_⟩
    rintro ⟨u, j, k, hjk, hj, hk, hij, hik⟩
    obtain ⟨s, hs⟩ := (exists_infiniteRay_iff_not_finiteVertices _).mpr hij
    obtain ⟨t, ht⟩ := (exists_infiniteRay_iff_not_finiteVertices _).mpr hik
    have hs' := isInfiniteRay_prependRay hj hs
    have ht' := isInfiniteRay_prependRay hk ht
    have heq := hu _ hs'
    have heq' := hu _ ht'
    have hidx : u.length < (u ++ [j]).length := by simp
    have hidx' : u.length < (u ++ [k]).length := by simp
    have hv := congrFun (heq.trans heq'.symm) u.length
    simp only [prependRay] at hv
    rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ hidx'] at hv
    exact hjk (by simpa using hv)
  · rintro ⟨hT, htwo⟩
    obtain ⟨r, hr⟩ := (exists_infiniteRay_iff_not_finiteVertices T).mpr hT
    apply oneEnded_of_offSpineFinite hr
    intro n j hj
    by_contra hfin
    have hjpresent : Present T (rayAddress r n ++ [j]) := by
      by_contra hnot
      have hl := subtree_eq_leaf_of_not_present hnot
      rw [hl] at hfin
      exact hfin finiteVertices_leaf
    apply htwo
    refine ⟨rayAddress r n, r n, j, hj.symm, ?_, hjpresent, ?_, hfin⟩
    · change Present T (rayAddress r (n + 1))
      exact hr (n + 1)
    · exact (exists_infiniteRay_iff_not_finiteVertices _).mp
        ⟨fun m => r (n + 1 + m), isInfiniteRay_tail hr n⟩
/-- One-endedness is measurable for the `Tree` σ-algebra. For the proof, two distinct rays
give a present vertex with two distinct child subtrees having infinitely many vertices;
reversibly, such a pair yields two rays by `exists_infiniteRay_iff_not_finiteVertices`.
This is a countable event. -/
theorem measurableSet_oneEnded :
    MeasurableSet {T : Tree | OneEnded T} := by
  have he : {T : Tree | OneEnded T} = {T | ¬FiniteVertices T} ∩
      {T | ¬∃ u j k, j ≠ k ∧ Present T (u ++ [j]) ∧ Present T (u ++ [k]) ∧
        ¬FiniteVertices (subtree T (u ++ [j])) ∧
        ¬FiniteVertices (subtree T (u ++ [k]))} := by
    ext T
    exact oneEnded_iff T
  rw [he]
  apply measurableSet_finiteVertices.compl.inter
  have ht : {T : Tree | ¬∃ u j k, j ≠ k ∧ Present T (u ++ [j]) ∧
      Present T (u ++ [k]) ∧ ¬FiniteVertices (subtree T (u ++ [j])) ∧
      ¬FiniteVertices (subtree T (u ++ [k]))} =
      (⋃ u : Address, ⋃ j, ⋃ k, {T | j ≠ k} ∩ {T | Present T (u ++ [j])} ∩
        {T | Present T (u ++ [k])} ∩ {T | ¬FiniteVertices (subtree T (u ++ [j]))} ∩
        {T | ¬FiniteVertices (subtree T (u ++ [k]))})ᶜ := by
    ext T
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      not_exists, and_assoc]
  rw [ht]
  apply MeasurableSet.compl
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun k => ?_
  exact ((((MeasurableSet.const _).inter (measurableSet_present _)).inter
    (measurableSet_present _)).inter
      (measurableSet_finiteVertices.compl.preimage (measurable_subtree _))).inter
    (measurableSet_finiteVertices.compl.preimage (measurable_subtree _))
private theorem rayAddress_cons (r : ℕ → ℕ) (n : ℕ) :
    rayAddress r (n + 1) = r 0 :: rayAddress (fun m => r (m + 1)) n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change rayAddress r (n + 1) ++ [r (n + 1)] = _
    rw [ih]
    rfl
private theorem measurableSet_ray_prefix (n : ℕ) (r : ℕ → ℕ) :
    MeasurableSet {s : ℕ → ℕ | ∀ k ≤ n, s k = r k} := by
  have he : {s : ℕ → ℕ | ∀ k ≤ n, s k = r k} =
      ⋂ k, {s | n < k ∨ s k = r k} := by
    ext s
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h k
      by_cases hk : k ≤ n
      · exact Or.inr (h k hk)
      · exact Or.inl (by omega)
    · intro h k hk
      exact (h k).resolve_left (by omega)
  rw [he]
  exact MeasurableSet.iInter fun k => (MeasurableSet.const _).union
    ((measurable_pi_apply k) (measurableSet_singleton _))
private def offSpineCylinder (n j : ℕ) (r : ℕ → ℕ) : Set (Tree × (ℕ → ℕ)) :=
  {z | (∀ k ≤ n, z.2 k = r k) ∧ j ≠ r n ∧
    Present z.1 (rayAddress r n ++ [j])}
private theorem measurableSet_offSpineCylinder (n j : ℕ) (r : ℕ → ℕ) :
    MeasurableSet (offSpineCylinder n j r) := by
  unfold offSpineCylinder
  have hp : MeasurableSet {z : Tree × (ℕ → ℕ) | ∀ k ≤ n, z.2 k = r k} :=
    (measurableSet_ray_prefix n r).preimage measurable_snd
  rw [show {z : Tree × (ℕ → ℕ) | (∀ k ≤ n, z.2 k = r k) ∧ j ≠ r n ∧
      Present z.1 (rayAddress r n ++ [j])} =
      {z | ∀ k ≤ n, z.2 k = r k} ∩ {z | j ≠ r n} ∩
        {z | Present z.1 (rayAddress r n ++ [j])} by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto]
  exact (hp.inter (MeasurableSet.const _)).inter
    ((measurableSet_present _).preimage measurable_fst)
private theorem measure_eq_tsum_joint_degree (ν : Measure (Tree × (ℕ → ℕ)))
    {P : Set (Tree × (ℕ → ℕ))} (hP : MeasurableSet P) :
    ν P = ∑' k, ν (P ∩ {z | degree z.1 = k}) := by
  have hd : ∀ k, MeasurableSet {z : Tree × (ℕ → ℕ) | degree z.1 = k} :=
    fun k => (continuous_degree.measurable.comp measurable_fst) (measurableSet_singleton k)
  have hu : P = ⋃ k, P ∩ {z | degree z.1 = k} := by
    ext z
    simp
  calc
    ν P = ν (⋃ k, P ∩ {z | degree z.1 = k}) := congrArg ν hu
    _ = ∑' k, ν (P ∩ {z | degree z.1 = k}) := by
      apply measure_iUnion
      · exact fun i j hij => Set.disjoint_left.mpr fun z hzi hzj => by
          have hi : degree z.1 = i := hzi.2
          have hj : degree z.1 = j := hzj.2
          exact hij (hi.symm.trans hj)
      · exact fun k => hP.inter (hd k)
private theorem measurable_joint_pair :
    Measurable (fun z : (ℕ → SpineStep) × Offspring =>
      (spinalTree z.1 z.2, fun n => (z.1 n).1.2)) := by
  apply Measurable.prodMk
  · exact measurable_spinalTree
  · exact Measurable.of_eval fun n => measurable_snd.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_fst))
private theorem jointLaw_invalid_root (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) {k r : ℕ}
    (hr : ¬(1 ≤ r ∧ r ≤ k)) :
    jointLaw μ hm0 hmfin {z | degree z.1 = k ∧ z.2 0 = r} = 0 := by
  have hd : MeasurableSet {z : Tree × (ℕ → ℕ) | degree z.1 = k} :=
    (continuous_degree.measurable.comp measurable_fst) (measurableSet_singleton k)
  have hm : Measurable (fun z : Tree × (ℕ → ℕ) => z.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  have hray : MeasurableSet {z : Tree × (ℕ → ℕ) | z.2 0 = r} :=
    hm (measurableSet_singleton r)
  have hs : MeasurableSet {z : Tree × (ℕ → ℕ) | degree z.1 = k ∧ z.2 0 = r} :=
    hd.inter hray
  rw [jointLaw, Measure.map_apply measurable_joint_pair hs]
  have he : (fun z : (ℕ → SpineStep) × Offspring =>
      (spinalTree z.1 z.2, fun n => (z.1 n).1.2)) ⁻¹'
        {z : Tree × (ℕ → ℕ) | degree z.1 = k ∧ z.2 0 = r} = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hd, hr0⟩
    apply hr
    rw [← hr0, ← hd]
    have hdeg : degree (spinalTree z.1 z.2) = (z.1 0).1.1 := by
      change degree (prune (spinalField z.1 z.2)) = _
      rw [degree_prune]
      rfl
    rw [hdeg]
    exact (z.1 0).2
  rw [he]
  exact measure_empty
private theorem prod_offSpine_children (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {k : ℕ} (i jj : Fin k) (hji : jj ≠ i) (A : Set Tree) :
    ∏ a ∈ Finset.univ.erase i, bienaymeLaw μ (if a = jj then A else Set.univ) =
      bienaymeLaw μ A := by
  classical
  have hmem : jj ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  rw [Finset.prod_eq_single jj]
  · simp
  · intro a ha haj
    simp [haj]
  · intro h
    exact (h hmem).elim
private theorem jointLaw_offSpineCylinder_inter (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (n j : ℕ) (r : ℕ → ℕ) (A : Set Tree) (hA : MeasurableSet A) :
    jointLaw μ hm0 hmfin
      (offSpineCylinder n j r ∩ {z | offSpineSubtree z n j ∈ A}) =
      jointLaw μ hm0 hmfin (offSpineCylinder n j r) * bienaymeLaw μ A := by
  let ν := jointLaw μ hm0 hmfin
  have hC : MeasurableSet (offSpineCylinder n j r) := measurableSet_offSpineCylinder n j r
  have hPA : MeasurableSet (offSpineCylinder n j r ∩
      {z | offSpineSubtree z n j ∈ A}) :=
    hC.inter (hA.preimage (measurable_offSpineSubtree n j))
  induction n generalizing r A with
  | zero =>
    rw [measure_eq_tsum_joint_degree ν hPA]
    have hterm (k : ℕ) : ν ((offSpineCylinder 0 j r ∩
        {z | offSpineSubtree z 0 j ∈ A}) ∩ {z | degree z.1 = k}) =
        ν (offSpineCylinder 0 j r ∩ {z | degree z.1 = k}) * bienaymeLaw μ A := by
      by_cases hr : 1 ≤ r 0 ∧ r 0 ≤ k
      · by_cases hj : (1 ≤ j ∧ j ≤ k) ∧ j ≠ r 0
        · let i : Fin k := ⟨r 0 - 1, by omega⟩
          let jj : Fin k := ⟨j - 1, by omega⟩
          have hji : jj ≠ i := by
            intro h
            have := congrArg Fin.val h
            simp only [jj, i] at this
            omega
          have hi : i.val + 1 = r 0 := by simp [i, Nat.sub_add_cancel hr.1]
          have hroot (B : Set Tree) (hB : MeasurableSet B) :
              ν ((offSpineCylinder 0 j r ∩ {z | offSpineSubtree z 0 j ∈ B}) ∩
                {z | degree z.1 = k}) = μ {k} / offspringMean μ * bienaymeLaw μ B := by
            let E : Fin k → Set Tree := fun a => if a = jj then B else Set.univ
            have hE : ∀ a, MeasurableSet (E a) := by
              intro a
              by_cases ha : a = jj <;> simp [E, ha, hB]
            have he : (offSpineCylinder 0 j r ∩ {z | offSpineSubtree z 0 j ∈ B}) ∩
                {z | degree z.1 = k} =
                {z | degree z.1 = k ∧ z.2 0 = i.val + 1 ∧
                  (∀ a, child z.1 (a.val + 1) ∈ E a) ∧
                    (fun n => z.2 (n + 1)) ∈ Set.univ} := by
              ext z
              constructor
              · rintro ⟨⟨⟨hp, hjn, hpres⟩, hoff⟩, hd⟩
                have hp0 : z.2 0 = r 0 := by simpa using hp
                change Present z.1 [j] at hpres
                change child z.1 j ∈ B at hoff
                refine ⟨hd, hp0.trans hi.symm, ?_, Set.mem_univ _⟩
                intro a
                by_cases ha : a = jj
                · subst a
                  simpa [E, jj, Nat.sub_add_cancel hj.1.1] using hoff
                · simp [E, ha]
              · rintro ⟨hd, hp0, hc, hu⟩
                have hoff : child z.1 j ∈ B := by
                  have h := hc jj
                  simpa [E, jj, Nat.sub_add_cancel hj.1.1] using h
                refine ⟨⟨⟨?_, hj.2, ?_⟩, hoff⟩, hd⟩
                · intro q hq
                  have hq0 : q = 0 := by omega
                  subst q
                  exact hp0.trans hi
                · exact ⟨hj.1.1, by simpa [hd] using hj.1.2, trivial⟩
            rw [he, jointLaw_root μ hm0 hmfin i E hE Set.univ MeasurableSet.univ]
            have hEi : E i = Set.univ := by simp [E, Ne.symm hji]
            rw [hEi, prod_offSpine_children μ i jj hji]
            simp
          have hU := hroot Set.univ MeasurableSet.univ
          simp only [Set.mem_univ, Set.ofPred_true, Set.inter_univ, measure_univ, mul_one] at hU
          rw [hroot A hA, hU]
        · have he : offSpineCylinder 0 j r ∩ {z | degree z.1 = k} = ∅ := by
            ext z
            simp only [Set.mem_inter_iff, offSpineCylinder, Set.mem_ofPred_eq,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨hp, hjn, hpres⟩, hd⟩
            apply hj
            exact ⟨⟨hpres.1, by simpa [hd] using hpres.2.1⟩, hjn⟩
          have hC0 : ν (offSpineCylinder 0 j r ∩ {z | degree z.1 = k}) = 0 := by
            rw [he]
            exact measure_empty
          have hA0 : ν ((offSpineCylinder 0 j r ∩
              {z | offSpineSubtree z 0 j ∈ A}) ∩ {z | degree z.1 = k}) = 0 := by
            apply measure_mono_null _ hC0
            intro z hz
            exact ⟨hz.1.1, hz.2⟩
          rw [hA0, hC0, zero_mul]
      · have hz (P : Set (Tree × (ℕ → ℕ)))
          (hP : P ⊆ {z | degree z.1 = k ∧ z.2 0 = r 0}) : ν P = 0 :=
          measure_mono_null hP (jointLaw_invalid_root μ hm0 hmfin hr)
        have hzA : ν ((offSpineCylinder 0 j r ∩
            {z | offSpineSubtree z 0 j ∈ A}) ∩ {z | degree z.1 = k}) = 0 := by
          apply hz
          rintro z ⟨⟨⟨hp, hjn, hpres⟩, hoff⟩, hd⟩
          exact ⟨hd, by simpa using hp 0 (Nat.zero_le 0)⟩
        have hzC : ν (offSpineCylinder 0 j r ∩ {z | degree z.1 = k}) = 0 := by
          apply hz
          rintro z ⟨⟨hp, hjn, hpres⟩, hd⟩
          exact ⟨hd, by simpa using hp 0 (Nat.zero_le 0)⟩
        rw [hzA, hzC, zero_mul]
    simp_rw [hterm]
    rw [measure_eq_tsum_joint_degree ν hC, ← ENNReal.tsum_mul_right]
  | succ n ih =>
    rw [measure_eq_tsum_joint_degree ν hPA]
    have hterm (k : ℕ) : ν ((offSpineCylinder (n + 1) j r ∩
        {z | offSpineSubtree z (n + 1) j ∈ A}) ∩ {z | degree z.1 = k}) =
        ν (offSpineCylinder (n + 1) j r ∩ {z | degree z.1 = k}) * bienaymeLaw μ A := by
      by_cases hr : 1 ≤ r 0 ∧ r 0 ≤ k
      · let i : Fin k := ⟨r 0 - 1, by omega⟩
        let rt : ℕ → ℕ := fun q => r (q + 1)
        have hroot (B : Set Tree) (hB : MeasurableSet B) :
            ν ((offSpineCylinder (n + 1) j r ∩
              {z | offSpineSubtree z (n + 1) j ∈ B}) ∩ {z | degree z.1 = k}) =
              μ {k} / offspringMean μ *
                (ν (offSpineCylinder n j rt) * bienaymeLaw μ B) := by
          let V : Set Tree := {T | Present T (rayAddress rt n ++ [j]) ∧
            subtree T (rayAddress rt n ++ [j]) ∈ B}
          let E : Fin k → Set Tree := fun a => if a = i then V else Set.univ
          let S : Set (ℕ → ℕ) := {s | (∀ q ≤ n, s q = rt q) ∧ j ≠ rt n}
          have hV : MeasurableSet V :=
            (measurableSet_present _).inter (hB.preimage (measurable_subtree _))
          have hE : ∀ a, MeasurableSet (E a) := by
            intro a
            by_cases ha : a = i <;> simp [E, ha, hV]
          have hS : MeasurableSet S :=
            (measurableSet_ray_prefix n rt).inter (MeasurableSet.const _)
          have he : (offSpineCylinder (n + 1) j r ∩
              {z | offSpineSubtree z (n + 1) j ∈ B}) ∩ {z | degree z.1 = k} =
              {z | degree z.1 = k ∧ z.2 0 = i.val + 1 ∧
                (∀ a, child z.1 (a.val + 1) ∈ E a) ∧
                  (fun q => z.2 (q + 1)) ∈ S} := by
            ext z
            constructor
            · rintro ⟨⟨⟨hp, hjn, hpres⟩, hoff⟩, hd⟩
              have hp0 : z.2 0 = r 0 := hp 0 (Nat.zero_le _)
              rw [rayAddress_cons] at hpres
              change offSpineSubtree z (n + 1) j ∈ B at hoff
              unfold offSpineSubtree at hoff
              rw [rayAddress_cons] at hoff
              have haddr : rayAddress (fun m => z.2 (m + 1)) n = rayAddress rt n :=
                rayAddress_congr fun m hm => hp (m + 1) (by omega)
              rw [hp0, haddr, List.cons_append, subtree_cons] at hoff
              have hchild : Present (child z.1 (r 0)) (rayAddress rt n ++ [j]) := hpres.2.2
              have hi : i.val + 1 = r 0 := by simp [i, Nat.sub_add_cancel hr.1]
              refine ⟨hd, hp0.trans hi.symm, ?_, ?_⟩
              · intro a
                by_cases ha : a = i
                · subst a
                  rw [hi]
                  simp only [E, ite_eq_left rfl]
                  exact ⟨hchild, hoff⟩
                · simp [E, ha]
              · refine ⟨?_, hjn⟩
                intro q hq
                exact hp (q + 1) (by omega)
            · rintro ⟨hd, hp0, hc, htail⟩
              have hi : i.val + 1 = r 0 := by simp [i, Nat.sub_add_cancel hr.1]
              have hcV : child z.1 (r 0) ∈ V := by
                have h := hc i
                simp only [E, ite_eq_left rfl] at h
                rwa [hi] at h
              have hoff : offSpineSubtree z (n + 1) j ∈ B := by
                unfold offSpineSubtree
                have haddr : rayAddress (fun m => z.2 (m + 1)) n = rayAddress rt n :=
                  rayAddress_congr fun m hm => htail.1 m (Nat.le_of_lt hm)
                rw [rayAddress_cons, hp0.trans hi, haddr, List.cons_append, subtree_cons]
                exact hcV.2
              refine ⟨⟨⟨?_, htail.2, ?_⟩, hoff⟩, hd⟩
              · intro q hq
                cases q with
                | zero => exact hp0.trans hi
                | succ q => exact htail.1 q (by omega)
              · rw [rayAddress_cons]
                exact ⟨hr.1, by simpa [hd] using hr.2, hcV.1⟩
          rw [he, jointLaw_root μ hm0 hmfin i E hE S hS]
          have hEi : E i = V := by simp [E]
          have hVS : V ×ˢ S = offSpineCylinder n j rt ∩
              {z | offSpineSubtree z n j ∈ B} := by
            ext z
            constructor
            · rintro ⟨hVz, hSz⟩
              change Present z.1 (rayAddress rt n ++ [j]) ∧
                subtree z.1 (rayAddress rt n ++ [j]) ∈ B at hVz
              have ha : rayAddress z.2 n = rayAddress rt n :=
                rayAddress_congr fun m hm => hSz.1 m (Nat.le_of_lt hm)
              exact ⟨⟨hSz.1, hSz.2, hVz.1⟩, by
                change subtree z.1 (rayAddress z.2 n ++ [j]) ∈ B
                rw [ha]
                exact hVz.2⟩
            · rintro ⟨⟨hpre, hjn, hpres⟩, hoff⟩
              have ha : rayAddress z.2 n = rayAddress rt n :=
                rayAddress_congr fun m hm => hpre m (Nat.le_of_lt hm)
              refine ⟨⟨hpres, ?_⟩, hpre, hjn⟩
              change subtree z.1 (rayAddress z.2 n ++ [j]) ∈ B at hoff
              rwa [ha] at hoff
          rw [hEi, hVS, ih rt B hB (measurableSet_offSpineCylinder n j rt)
            ((measurableSet_offSpineCylinder n j rt).inter
              (hB.preimage (measurable_offSpineSubtree n j)))]
          have hprod : ∏ a ∈ Finset.univ.erase i, bienaymeLaw μ (E a) = 1 := by
            apply Finset.prod_eq_one
            intro a ha
            have hai : a ≠ i := (Finset.mem_erase.mp ha).1
            simp [E, hai]
          rw [hprod]
          simp only [mul_one, ν]
        have hU := hroot Set.univ MeasurableSet.univ
        simp only [Set.mem_univ, Set.ofPred_true, Set.inter_univ, measure_univ, mul_one] at hU
        rw [hroot A hA, hU]
        ac_rfl
      · have hz (P : Set (Tree × (ℕ → ℕ)))
          (hP : P ⊆ {z | degree z.1 = k ∧ z.2 0 = r 0}) : ν P = 0 :=
          measure_mono_null hP (jointLaw_invalid_root μ hm0 hmfin hr)
        have hzA : ν ((offSpineCylinder (n + 1) j r ∩
            {z | offSpineSubtree z (n + 1) j ∈ A}) ∩ {z | degree z.1 = k}) = 0 := by
          apply hz
          rintro z ⟨⟨⟨hp, hjn, hpres⟩, hoff⟩, hd⟩
          exact ⟨hd, hp 0 (Nat.zero_le _)⟩
        have hzC : ν (offSpineCylinder (n + 1) j r ∩ {z | degree z.1 = k}) = 0 := by
          apply hz
          rintro z ⟨⟨hp, hjn, hpres⟩, hd⟩
          exact ⟨hd, hp 0 (Nat.zero_le _)⟩
        rw [hzA, hzC, zero_mul]
    simp_rw [hterm]
    rw [measure_eq_tsum_joint_degree ν hC, ← ENNReal.tsum_mul_right]
/-- Let `C` be the set where `z.2` agrees with `r` on indices `0..n`, `j ≠ r n`, and the
off-spine vertex `rayAddress r n ++ [j]` is present. The law of `offSpineSubtree · n j`
restricted to `C` equals `jointLaw … C • bienaymeLaw μ`. The multiplier is the mass of `C`
itself, not of the bare prefix cylinder. No nonzero-mass hypothesis is needed in this multiplied
form. -/
theorem jointLaw_offSpineSubtree_restrict (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (n j : ℕ) (r : ℕ → ℕ) :
    ((jointLaw μ hm0 hmfin).restrict
        {z | (∀ k ≤ n, z.2 k = r k) ∧ j ≠ r n ∧
          Present z.1 (rayAddress r n ++ [j])}).map
      (fun z => offSpineSubtree z n j) =
      jointLaw μ hm0 hmfin
        {z | (∀ k ≤ n, z.2 k = r k) ∧ j ≠ r n ∧
          Present z.1 (rayAddress r n ++ [j])} • bienaymeLaw μ := by
  ext A hA
  rw [Measure.map_apply (measurable_offSpineSubtree n j) hA,
    Measure.restrict_apply (hA.preimage (measurable_offSpineSubtree n j)), Measure.smul_apply]
  change jointLaw μ hm0 hmfin
    ({z | offSpineSubtree z n j ∈ A} ∩ offSpineCylinder n j r) =
      jointLaw μ hm0 hmfin (offSpineCylinder n j r) * bienaymeLaw μ A
  rw [Set.inter_comm]
  exact jointLaw_offSpineCylinder_inter μ hm0 hmfin n j r A hA
private theorem rayAddress_getD (r : ℕ → ℕ) {n k : ℕ} (hk : k < n) :
    (rayAddress r n).getD k 0 = r k := by
  rw [rayAddress_eq_ofFn]
  simp [hk]
/-- For `offspringMean μ ≤ 1` and `μ {1} ≠ 1`, all off-spine subtrees are simultaneously
finite almost surely under the constructed joint law. Countably many ray prefixes reduce this to
the preceding restricted-law formula and `ae_finiteVertices_bienaymeLaw`. -/
theorem ae_offSpineFinite_jointLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm : offspringMean μ ≤ 1) (hne : μ {1} ≠ 1) :
    ∀ᵐ z ∂jointLaw μ hm0 hmfin, OffSpineFinite z.1 z.2 := by
  let ν := jointLaw μ hm0 hmfin
  have hb : bienaymeLaw μ {T | ¬FiniteVertices T} = 0 :=
    ae_iff.mp (ae_finiteVertices_bienaymeLaw μ hm hne)
  have hfixed (n j : ℕ) (r : ℕ → ℕ) : ∀ᵐ z ∂ν,
      z ∈ offSpineCylinder n j r → FiniteVertices (offSpineSubtree z n j) := by
    have h := congrArg (fun ρ : Measure Tree => ρ {T | ¬FiniteVertices T})
      (jointLaw_offSpineSubtree_restrict μ hm0 hmfin n j r)
    have hFc : {T : Tree | ¬FiniteVertices T} = {T | FiniteVertices T}ᶜ := rfl
    rw [hFc] at h hb
    rw [Measure.map_apply (measurable_offSpineSubtree n j)
      measurableSet_finiteVertices.compl,
      Measure.restrict_apply (measurableSet_finiteVertices.compl.preimage
        (measurable_offSpineSubtree n j)), Measure.smul_apply, hb, smul_zero] at h
    rw [ae_iff]
    simp only [not_imp]
    rw [show {a : Tree × (ℕ → ℕ) | a ∈ offSpineCylinder n j r ∧
        ¬FiniteVertices (offSpineSubtree a n j)} =
        {z | offSpineSubtree z n j ∈ {T | ¬FiniteVertices T}} ∩
          offSpineCylinder n j r by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto]
    rw [← hFc] at h
    change ν ({z | offSpineSubtree z n j ∈ {T | ¬FiniteVertices T}} ∩
      offSpineCylinder n j r) = 0 at h
    exact h
  have one (n j : ℕ) (v : Address) : ∀ᵐ z ∂ν,
      rayAddress z.2 (n + 1) = v → j = z.2 n ∨ FiniteVertices (offSpineSubtree z n j) := by
    let r : ℕ → ℕ := fun k => v.getD k 0
    filter_upwards [hfixed n j r] with z hz hv
    have hpre : ∀ k ≤ n, z.2 k = r k := by
      intro k hk
      have h := congrArg (fun u : Address => u.getD k 0) hv
      rw [rayAddress_getD z.2 (by omega : k < n + 1)] at h
      exact h
    have haddr : rayAddress z.2 n = rayAddress r n :=
      rayAddress_congr fun k hk => hpre k (Nat.le_of_lt hk)
    have hrn : z.2 n = r n := by
      have h := congrArg (fun u : Address => u.getD n 0) hv
      simpa only [r, rayAddress_getD z.2 (Nat.lt_succ_self n)] using h
    by_cases hj : j = z.2 n
    · exact Or.inl hj
    · refine Or.inr ?_
      change FiniteVertices (subtree z.1 (rayAddress z.2 n ++ [j]))
      rw [haddr]
      by_cases hp : Present z.1 (rayAddress r n ++ [j])
      · have hh := hz ⟨hpre, fun h => hj (h.trans hrn.symm), hp⟩
        change FiniteVertices (subtree z.1 (rayAddress z.2 n ++ [j])) at hh
        rwa [haddr] at hh
      · rw [subtree_eq_leaf_of_not_present hp]
        exact finiteVertices_leaf
  change ∀ᵐ z ∂ν, ∀ n j, j ≠ z.2 n →
    FiniteVertices (subtree z.1 (rayAddress z.2 n ++ [j]))
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro j
  have hv := ae_all_iff.2 (one n j)
  filter_upwards [hv] with z hz hj
  exact (hz (rayAddress z.2 (n + 1)) rfl).resolve_left hj
/-- The constructed joint spine is almost surely an infinite ray of its tree. -/
theorem ae_isInfiniteRay_jointLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    ∀ᵐ z ∂jointLaw μ hm0 hmfin, IsInfiniteRay z.1 z.2 := by
  rw [jointLaw, ae_map_iff measurable_joint_pair.aemeasurable measurableSet_isInfiniteRay_pair]
  exact Filter.Eventually.of_forall fun z => isInfiniteRay_spineRay z.1 z.2
/-- Under the nondegenerate hypotheses, the constructed joint spine is almost surely the unique
infinite ray. -/
theorem ae_unique_infiniteRay_jointLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm : offspringMean μ ≤ 1) (hne : μ {1} ≠ 1) :
    ∀ᵐ z ∂jointLaw μ hm0 hmfin, ∀ r', IsInfiniteRay z.1 r' → r' = z.2 := by
  filter_upwards [ae_offSpineFinite_jointLaw μ hm0 hmfin hm hne,
    ae_isInfiniteRay_jointLaw μ hm0 hmfin] with z hz hr
  exact unique_infiniteRay_of_offSpineFinite hz
/-- For `0 < m ≤ 1` and `μ {1} ≠ 1`, the tree marginal
`treeLaw μ hm0 hmfin = (jointLaw μ hm0 hmfin).map Prod.fst` (the size-biased tree) has almost
surely exactly one infinite ray. No survival-conditioning interpretation is made. -/
theorem ae_oneEnded_treeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm : offspringMean μ ≤ 1) (hne : μ {1} ≠ 1) :
    ∀ᵐ T ∂treeLaw μ hm0 hmfin, OneEnded T := by
  rw [treeLaw, ae_map_iff measurable_fst.aemeasurable measurableSet_oneEnded]
  filter_upwards [ae_offSpineFinite_jointLaw μ hm0 hmfin hm hne,
    ae_isInfiniteRay_jointLaw μ hm0 hmfin] with z hz hr
  exact oneEnded_of_offSpineFinite hr hz
/-- The deterministic unary exception: under `δ₁`, all off-spine subtrees are simultaneously
finite almost surely. This is proved directly and does not invoke `hne : μ {1} ≠ 1`. -/
theorem ae_offSpineFinite_jointLaw_diracOne
    (hm0 : offspringMean (Measure.dirac 1) ≠ 0)
    (hmfin : offspringMean (Measure.dirac 1) ≠ ⊤) :
    ∀ᵐ z ∂jointLaw (Measure.dirac 1) hm0 hmfin, OffSpineFinite z.1 z.2 := by
  let p : SpineStep := ⟨(1, 1), by omega⟩
  have hmean : offspringMean (Measure.dirac 1) = 1 := by simp [offspringMean]
  have hp : spineStepLaw (Measure.dirac 1) hm0 hmfin = PMF.pure p := by
    ext q
    by_cases hq : q = p
    · subst q
      simp [p, hmean]
    · have hdeg : q.1.1 ≠ 1 := by
        intro hd
        apply hq
        apply Subtype.ext
        apply Prod.ext
        · exact hd
        · have hlo := q.2.1
          have hhi := q.2.2
          simp only [hd] at hhi
          change q.1.2 = 1
          omega
      simp [hmean, hdeg, PMF.pure_apply, hq]
  let X := Measure.infinitePi
    (fun _ : ℕ => (spineStepLaw (Measure.dirac 1) hm0 hmfin).toMeasure)
  have hX : X = Measure.dirac (fun _ => p) := by
    change (Measure.infinitePi
      (fun _ : ℕ => (spineStepLaw (Measure.dirac 1) hm0 hmfin).toMeasure)) = _
    rw [show (fun _ : ℕ => (spineStepLaw (Measure.dirac 1) hm0 hmfin).toMeasure) =
      fun _ => Measure.dirac p by
        funext i
        rw [hp, PMF.toMeasure_pure]]
    exact Measure.infinitePi_dirac (fun _ : ℕ => p)
  have hoff (f : Offspring) : OffSpineFinite (spinalTree (fun _ => p) f) (fun _ => 1) := by
    intro n j hj
    let u := spineAddress (fun _ => p) n
    have hu : rayAddress (fun _ => 1) n = u := by
      change rayAddress (spineRay (fun _ => p)) n = spineAddress (fun _ => p) n
      exact rayAddress_spineRay (fun _ => p) n
    rw [hu]
    by_cases hpres : Present (spinalTree (fun _ => p) f) (u ++ [j])
    · have hlen : (spineAddress (fun _ => p) n).length = n := by
        rw [← rayAddress_spineRay, rayAddress_length]
      have hval : (spinalTree (fun _ => p) f).val u = 1 := by
        rw [spinalTree, prune_val_of_present (present_spineAddress _ _ n)]
        simp [spinalField, hlen, p]
      have hs := ((present_append (spinalTree (fun _ => p) f) u [j]).mp hpres).2
      have hdeg : degree (subtree (spinalTree (fun _ => p) f) u) = 1 := by
        change (spinalTree (fun _ => p) f).val (u ++ []) = 1
        simpa using hval
      change 1 ≤ j ∧ j ≤ degree (subtree (spinalTree (fun _ => p) f) u) ∧ True at hs
      rw [hdeg] at hs
      change j ≠ 1 at hj
      have hjs : j = 1 := by omega
      exact (hj hjs).elim
    · rw [subtree_eq_leaf_of_not_present hpres]
      exact finiteVertices_leaf
  change ∀ᵐ z ∂(X.prod (offspringFieldLaw (Measure.dirac 1))).map
    (fun z => (spinalTree z.1 z.2, fun n => (z.1 n).1.2)),
      OffSpineFinite z.1 z.2
  rw [hX, Measure.dirac_prod,
    Measure.map_map measurable_joint_pair measurable_prodMk_left,
    ae_map_iff ((measurable_joint_pair.comp measurable_prodMk_left).aemeasurable)
      measurableSet_offSpineFinite]
  exact Filter.Eventually.of_forall hoff
/-- The unary tree marginal `treeLaw μ hm0 hmfin = (jointLaw μ hm0 hmfin).map Prod.fst` is
one-ended almost surely, separately from the nondegenerate `m ≤ 1` theorem. -/
theorem ae_oneEnded_treeLaw_diracOne
    (hm0 : offspringMean (Measure.dirac 1) ≠ 0)
    (hmfin : offspringMean (Measure.dirac 1) ≠ ⊤) :
    ∀ᵐ T ∂treeLaw (Measure.dirac 1) hm0 hmfin, OneEnded T := by
  rw [treeLaw, ae_map_iff measurable_fst.aemeasurable measurableSet_oneEnded]
  filter_upwards [ae_offSpineFinite_jointLaw_diracOne hm0 hmfin,
    ae_isInfiniteRay_jointLaw (Measure.dirac 1) hm0 hmfin] with z hz hr
  exact oneEnded_of_offSpineFinite hr hz
end BGW.Spine
