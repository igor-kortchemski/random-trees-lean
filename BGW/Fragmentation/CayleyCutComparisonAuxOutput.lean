/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxDiscrete
import BGW.Fragmentation.CayleyCutComparisonAuxGraph
import BGW.Fragmentation.CayleyCutComparisonAuxOutputGraph

/-!
# The recursive cutting output is a uniform rooted Cayley tree

For a block `V`, a target list and a rooted tree `b` on `V`, the valid histories whose output is
`b` carry total process weight `1 / |V|`. The proof recovers the ordered rooted blocks of the first
call from the output (`IsChainDecomp.unique`), sums out the old attachments of the first call, and
closes the induction on the block size through the detached children. Repeated targets are
handled by the first-occurrence target list, so the joint law holds for every target list.
-/

@[expose] public section

namespace BGW.Fragmentation

open BGW.Combinatorics CayleyCutComparisonAux
open scoped BigOperators ENNReal NNReal Classical

noncomputable section

variable {n : ℕ}

/-- Total process weight of the valid histories on a block with given targets and output. -/
private def outputWeight (V : Finset (Fin n)) (L : List (Fin n)) (b : RawRootedOutput n) :
    ℝ≥0∞ :=
  ∑' h : RawCallHistory n,
    if h.Valid ∧ h.vertices = V ∧ h.targets = L ∧ rawOutput h = b then rawProcessWeight h else 0

/-- The rooted output blocks of a first call with given detached children. -/
private def outBlocks {V : Finset (Fin n)} {x : V} (s : OrderedBlockShape V x)
    (a : BlockAssignment s) (c : Fin s.q → Option (RawCallHistory n)) :
    Fin (s.q + 1) → RawRootedOutput n :=
  Fin.lastCases ⟨(a.trees (Fin.last s.q)).1.spanningCoe, x.1⟩
    (fun j => ((c j).map rawOutput).getD
      ⟨(a.trees j.castSucc).1.spanningCoe, (a.detachedRoot j).1⟩)

/-- The assembled output of a first call with given detached children. -/
private def assembled {V : Finset (Fin n)} {x : V} (s : OrderedBlockShape V x)
    (a : BlockAssignment s) (c : Fin s.q → Option (RawCallHistory n)) : RawRootedOutput n where
  graph := SimpleGraph.fromRel fun u v =>
    (∃ j, (outBlocks s a c j).graph.Adj u v) ∨
      ∃ j : Fin s.q, u = (outBlocks s a c j.castSucc).root ∧ v = (outBlocks s a c j.succ).root
  root := (outBlocks s a c 0).root

/-- The validity condition on one detached child. -/
private def childCond (B : Finset (Fin n)) (noT : Prop) (Lj : List (Fin n))
    (t : CayleyTreeOn B) : Option (RawCallHistory n) → Prop
  | none => noT
  | some child => child.vertices = B ∧ child.targets = Lj ∧ HEq child.inputTree t ∧ child.Valid

/-- The validity conditions on all detached children. -/
private def ChildOK {V : Finset (Fin n)} {x : V} (tg : List V) (s : OrderedBlockShape V x)
    (a : BlockAssignment s) (c : Fin s.q → Option (RawCallHistory n)) : Prop :=
  ∀ j : Fin s.q, childCond (s.blocks j.castSucc).vertices
    (∀ t ∈ tg, t.1 ∉ (s.blocks j.castSucc).vertices)
    ((tg.map Subtype.val).filter (fun t => t ∈ (s.blocks j.castSucc).vertices))
    (a.trees j.castSucc) (c j)

/-- The children mass of a fixed shape and block assignment. -/
private def shapeMass (b : RawRootedOutput n) {V : Finset (Fin n)} {x : V} (tg : List V)
    (s : OrderedBlockShape V x) (a : BlockAssignment s) : ℝ≥0∞ :=
  ∑' c : Fin s.q → Option (RawCallHistory n),
    if ChildOK tg s a c ∧ assembled s a c = b then
      ∏ j : Fin s.q, ((c j).map rawProcessWeight).getD 1 else 0

/-- One detached-block factor of the children mass. -/
private def kTerm (B : Finset (Fin n)) (noT : Prop) (Lj : List (Fin n)) (out : RawRootedOutput n)
    (y : CayleyTreeOn B × B × Option (RawCallHistory n)) : ℝ≥0∞ :=
  if childCond B noT Lj y.1 y.2.2 ∧
      (y.2.2.map rawOutput).getD ⟨y.1.1.spanningCoe, y.2.1.1⟩ = out then
    (y.2.2.map rawProcessWeight).getD 1 else 0

/-- The ordered block shape of a chain decomposition. -/
private abbrev shapeOf {V : Finset (Fin n)} (x : V) {G : SimpleGraph (Fin n)} {r : Fin n}
    {q : ℕ} {B : Fin (q + 1) → Finset (Fin n)} {p : Fin (q + 1) → Fin n}
    {H : Fin (q + 1) → SimpleGraph (Fin n)} (D : IsChainDecomp V G r x.1 q B p H) :
    OrderedBlockShape V x where
  q := q
  blocks j := ⟨B j, ⟨p j, D.mem j⟩⟩
  disjoint := D.disjoint
  cover := D.cover
  terminal_mem := by
    have h := D.mem (Fin.last q)
    rw [D.last] at h
    exact h

private theorem tsum_pi_fin_prod : ∀ (q : ℕ) (β : Fin q → Type) (f : ∀ j, β j → ℝ≥0∞),
    ∑' g : (∀ j, β j), ∏ j, f j (g j) = ∏ j, ∑' y, f j y
  | 0, β, f => by
    rw [tsum_eq_single (fun j => j.elim0)]
    · simp
    · intro g hg
      exact absurd (funext fun j => j.elim0) hg
  | q + 1, β, f => by
    rw [← (Fin.consEquiv β).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left]
    rw [tsum_pi_fin_prod q (fun i => β i.succ) (fun i => f i.succ), ENNReal.tsum_mul_right]

private theorem tsum_ite_const (P : Prop) {α : Type*} (f : α → ℝ≥0∞) :
    ∑' y, (if P then f y else 0) = if P then ∑' y, f y else 0 := by
  by_cases h : P <;> simp [h]

private theorem targets_ne_nil_of_valid {h : RawCallHistory n} (hh : h.Valid) :
    h.targets ≠ [] := by
  cases h with
  | mk V tg x s f c =>
    rw [RawCallHistory.valid_mk] at hh
    change tg.map Subtype.val ≠ []
    intro he
    rw [List.map_eq_nil_iff] at he
    simp [he] at hh

private theorem cayleyBlock_ext : ∀ {b b' : CayleyBlock n}, b.vertices = b'.vertices → b = b'
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

private theorem shape_ext {V : Finset (Fin n)} {x : V} {s s' : OrderedBlockShape V x}
    (hq : s.q = s'.q)
    (hb : ∀ (j : Fin (s.q + 1)) (j' : Fin (s'.q + 1)), j.val = j'.val →
      (s.blocks j).vertices = (s'.blocks j').vertices) : s = s' := by
  obtain ⟨q, B, _, _, _⟩ := s
  obtain ⟨q', B', _, _, _⟩ := s'
  change q = q' at hq
  subst hq
  have hB : B = B' := funext fun j => cayleyBlock_ext (hb j j rfl)
  subst hB
  rfl

/-- Summing out the old attachments and the input of a first call. -/
private theorem firstCall_fiber {V : Finset (Fin n)} {x : V} (s : OrderedBlockShape V x)
    (Φ : BlockAssignment s → ℝ≥0∞) :
    ∑' f : FirstCallHistory s, (if f.Valid then firstCallWeight s * Φ f.blocks else 0) =
      (V.card : ℝ≥0∞)⁻¹ * ∑' a, Φ a := by
  have hmass (a : BlockAssignment s) :
      ∑' f : FirstCallHistory s, (if a = f.blocks ∧ f.Valid then firstCallWeight s else 0) =
        (V.card : ℝ≥0∞)⁻¹ := by
    have h := CayleyCutComparisonAux.firstCall_assignmentMass a
    let K := (Nat.card (CayleyTreeOn V) : ℝ≥0∞)⁻¹
    have hK0 : K ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    let _ := CayleyCutComparisonAux.nonempty_blockTree V ⟨x.1, x.2⟩
    have hKt : K ≠ ⊤ := ENNReal.inv_ne_top.mpr
      (by exact_mod_cast (Nat.card_pos (α := CayleyTreeOn V)).ne')
    have h' : ∑' f : FirstCallHistory s, (if f.blocks = a then firstCallHistoryMass f else 0) =
        K * ∑' f : FirstCallHistory s,
          (if a = f.blocks ∧ f.Valid then firstCallWeight s else 0) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun f => ?_
      unfold firstCallHistoryMass
      by_cases h1 : f.blocks = a
      · subst h1
        by_cases h2 : f.Valid <;> simp [h2, K]
      · have h1' : ¬ a = f.blocks := fun e => h1 e.symm
        simp [h1, h1']
    rw [h'] at h
    exact (ENNReal.mul_right_inj hK0 hKt).mp h
  calc ∑' f : FirstCallHistory s, (if f.Valid then firstCallWeight s * Φ f.blocks else 0)
      = ∑' f : FirstCallHistory s, ∑' a,
          (if a = f.blocks ∧ f.Valid then firstCallWeight s * Φ a else 0) := by
        refine tsum_congr fun f => ?_
        rw [tsum_eq_single f.blocks]
        · by_cases h : f.Valid <;> simp [h]
        · intro a ha
          simp [ha]
    _ = ∑' a, ∑' f : FirstCallHistory s,
          (if a = f.blocks ∧ f.Valid then firstCallWeight s * Φ a else 0) := ENNReal.tsum_comm
    _ = ∑' a, Φ a * (V.card : ℝ≥0∞)⁻¹ := by
        refine tsum_congr fun a => ?_
        rw [← hmass a, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun f => ?_
        by_cases h : a = f.blocks ∧ f.Valid <;> simp [h, mul_comm]
    _ = _ := by rw [ENNReal.tsum_mul_right, mul_comm]

/-- Reindex the histories on `V` with first-call pivot `xV` by their first call. -/
private theorem outputWeight_eq_shapes {V : Finset (Fin n)} {xV : V} {tg : List V}
    (hhead : tg.head? = some xV) (b : RawRootedOutput n) :
    outputWeight V (tg.map Subtype.val) b =
      (V.card : ℝ≥0∞)⁻¹ * ∑' s : OrderedBlockShape V xV, ∑' a, shapeMass b tg s a := by
  let g : (Σ s : OrderedBlockShape V xV,
      FirstCallHistory s × (Fin s.q → Option (RawCallHistory n))) → RawCallHistory n :=
    fun z => .mk V tg xV z.1 z.2.1 z.2.2
  have hg : Function.Injective g := by
    rintro ⟨s, f, c⟩ ⟨s', f', c'⟩ h
    obtain ⟨-, -, -, hs, hf, hc⟩ := RawCallHistory.mk.inj h
    obtain rfl := eq_of_heq hs
    obtain rfl := eq_of_heq hf
    obtain rfl := eq_of_heq hc
    rfl
  let F : RawCallHistory n → ℝ≥0∞ := fun h =>
    if h.Valid ∧ h.vertices = V ∧ h.targets = tg.map Subtype.val ∧ rawOutput h = b then
      rawProcessWeight h else 0
  have hsupp : Function.support F ⊆ Set.range g := by
    intro h hh
    have hc : h.Valid ∧ h.vertices = V ∧ h.targets = tg.map Subtype.val ∧ rawOutput h = b := by
      by_contra hc
      exact hh (by simp only [F]; exact ite_eq_right hc)
    obtain ⟨hv, hV, ht, -⟩ := hc
    cases h with
    | mk V' tg' x' s f c =>
      change V' = V at hV
      subst hV
      change tg'.map Subtype.val = tg.map Subtype.val at ht
      obtain rfl := List.map_injective_iff.mpr Subtype.val_injective ht
      rw [RawCallHistory.valid_mk] at hv
      obtain rfl : x' = xV := Option.some_injective _ (hv.1.symm.trans hhead)
      exact ⟨⟨s, f, c⟩, rfl⟩
  unfold outputWeight
  change ∑' h, F h = _
  rw [← hg.tsum_eq hsupp, ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [ENNReal.tsum_prod', ← firstCall_fiber s (shapeMass b tg s)]
  refine tsum_congr fun f => ?_
  have hpt (c : Fin s.q → Option (RawCallHistory n)) : F (g ⟨s, (f, c)⟩) =
      if f.Valid then firstCallWeight s *
        (if ChildOK tg s f.blocks c ∧ assembled s f.blocks c = b then
          ∏ j : Fin s.q, ((c j).map rawProcessWeight).getD 1 else 0) else 0 := by
    have e3 : rawOutput (.mk V tg xV s f c) = assembled s f.blocks c := by
      rw [rawOutput_mk]
      rfl
    have e4 : (RawCallHistory.mk V tg xV s f c).Valid ↔ f.Valid ∧ ChildOK tg s f.blocks c := by
      rw [RawCallHistory.valid_mk]
      refine ⟨fun h => ⟨h.2.1, fun j => ?_⟩, fun h => ⟨hhead, h.1, fun j => ?_⟩⟩
      · have hj := h.2.2 j
        revert hj
        cases c j <;> exact id
      · have hj := h.2 j
        revert hj
        cases c j <;> exact id
    have hcond : ((RawCallHistory.mk V tg xV s f c).Valid ∧
        (RawCallHistory.mk V tg xV s f c).vertices = V ∧
        (RawCallHistory.mk V tg xV s f c).targets = tg.map Subtype.val ∧
        rawOutput (RawCallHistory.mk V tg xV s f c) = b) ↔
        (f.Valid ∧ ChildOK tg s f.blocks c ∧ assembled s f.blocks c = b) := by
      rw [e4, e3]
      exact ⟨fun ⟨⟨h1, h2⟩, _, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, rfl, rfl, h3⟩⟩
    change (if _ then rawProcessWeight (RawCallHistory.mk V tg xV s f c) else 0) = _
    by_cases hc : f.Valid ∧ ChildOK tg s f.blocks c ∧ assembled s f.blocks c = b
    · rw [ite_eq_left (hcond.mpr hc), rawProcessWeight_mk, ite_eq_left hc.1, ite_eq_left hc.2]
    · rw [ite_eq_right (fun h => hc (hcond.mp h))]
      by_cases h1 : f.Valid
      · rw [ite_eq_left h1, ite_eq_right (fun h2 => hc ⟨h1, h2⟩), mul_zero]
      · rw [ite_eq_right h1]
  rw [tsum_congr hpt, tsum_ite_const, ENNReal.tsum_mul_left]
  rfl

private theorem outBlocks_data {V : Finset (Fin n)} {x : V} {tg : List V}
    {s : OrderedBlockShape V x} {a : BlockAssignment s} {c : Fin s.q → Option (RawCallHistory n)}
    (hok : ChildOK tg s a c) (j : Fin (s.q + 1)) :
    (outBlocks s a c j).root ∈ (s.blocks j).vertices ∧
      (outBlocks s a c j).graph.support ⊆ ((s.blocks j).vertices : Set (Fin n)) ∧
      ((outBlocks s a c j).graph.induce ((s.blocks j).vertices : Set (Fin n))).IsTree := by
  induction j using Fin.lastCases with
  | last =>
    simp only [outBlocks, Fin.lastCases_last]
    obtain ⟨h1, h2, h3⟩ := spanningBlockData _ (a.trees (Fin.last s.q)).1
      (a.trees (Fin.last s.q)).2 ⟨x.1, s.terminal_mem⟩
    exact ⟨h2, h3, h1⟩
  | cast j =>
    have hj := hok j
    simp only [outBlocks, Fin.lastCases_castSucc]
    cases hc : c j with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      obtain ⟨h1, h2, h3⟩ := spanningBlockData _ (a.trees j.castSucc).1 (a.trees j.castSucc).2
        (a.detachedRoot j)
      exact ⟨h2, h3, h1⟩
    | some ch =>
      rw [hc] at hj
      obtain ⟨hv, -, -, hval⟩ := hj
      simp only [Option.map_some, Option.getD_some]
      obtain ⟨ht, hroot⟩ := rawOutput_isTree ch hval
      rw [← hv]
      refine ⟨hroot, fun u hu => ?_, ht⟩
      obtain ⟨w, hw⟩ := (SimpleGraph.mem_support (G := (rawOutput ch).graph)).mp hu
      exact (rawOutput_adj_mem hval hw).1

private theorem isChainDecomp_of_ok {V : Finset (Fin n)} {x : V} {tg : List V}
    {s : OrderedBlockShape V x} {a : BlockAssignment s} {c : Fin s.q → Option (RawCallHistory n)}
    (hok : ChildOK tg s a c) :
    IsChainDecomp V (assembled s a c).graph (assembled s a c).root x.1 s.q
      (fun j => (s.blocks j).vertices) (fun j => (outBlocks s a c j).root)
      (fun j => (outBlocks s a c j).graph) where
  disjoint := s.disjoint
  cover := s.cover
  mem j := (outBlocks_data hok j).1
  support j := (outBlocks_data hok j).2.1
  tree j := (outBlocks_data hok j).2.2
  first := rfl
  last := by simp [outBlocks]
  graph := rfl

private theorem shape_eq_of_ok {V : Finset (Fin n)} {x : V} {tg : List V}
    {b : RawRootedOutput n} {q : ℕ} {B : Fin (q + 1) → Finset (Fin n)} {p : Fin (q + 1) → Fin n}
    {H : Fin (q + 1) → SimpleGraph (Fin n)} (D : IsChainDecomp V b.graph b.root x.1 q B p H)
    {s : OrderedBlockShape V x} {a : BlockAssignment s}
    {c : Fin s.q → Option (RawCallHistory n)} (hok : ChildOK tg s a c)
    (hb : assembled s a c = b) : s = shapeOf x D := by
  have D' := isChainDecomp_of_ok hok
  rw [hb] at D'
  obtain ⟨hq, hB⟩ := D'.unique D
  exact shape_ext hq fun j j' h => (hB j j' h).1

private theorem tsum_tree_eq {B : Finset (Fin n)} {Hj : SimpleGraph (Fin n)}
    (hs : Hj.support ⊆ (B : Set (Fin n))) (ht : (Hj.induce (B : Set (Fin n))).IsTree)
    (F : CayleyTreeOn B → ℝ≥0∞) :
    ∑' t : CayleyTreeOn B, (if t.1.spanningCoe = Hj then F t else 0) =
      F ⟨Hj.induce (B : Set (Fin n)), ht⟩ := by
  rw [tsum_eq_single ⟨Hj.induce (B : Set (Fin n)), ht⟩]
  · rw [ite_eq_left ((Hj.spanningCoe_induce_eq_self _).mpr hs)]
  · intro t htne
    rw [ite_eq_right]
    intro h
    apply htne
    apply Subtype.ext
    change t.1 = Hj.induce (B : Set (Fin n))
    calc t.1 = t.1.spanningCoe.induce (B : Set (Fin n)) := SimpleGraph.induce_spanningCoe.symm
      _ = Hj.induce (B : Set (Fin n)) := by rw [h]

private theorem kTerm_sum_noT {B : Finset (Fin n)} {noT : Prop} {Lj : List (Fin n)}
    {Hj : SimpleGraph (Fin n)} {pj : Fin n} (hs : Hj.support ⊆ (B : Set (Fin n)))
    (ht : (Hj.induce (B : Set (Fin n))).IsTree) (hp : pj ∈ B) (hnoT : noT) (hLj : Lj = []) :
    ∑' y, kTerm B noT Lj ⟨Hj, pj⟩ y = 1 := by
  have hz (t : CayleyTreeOn B) (ρ : B) :
      ∑' o, kTerm B noT Lj ⟨Hj, pj⟩ (t, ρ, o) =
        if t.1.spanningCoe = Hj then (if ρ.1 = pj then 1 else 0) else 0 := by
    rw [tsum_eq_single none]
    · by_cases h1 : t.1.spanningCoe = Hj <;> by_cases h2 : ρ.1 = pj <;>
        simp [kTerm, childCond, hnoT, h1, h2]
    · intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some ch =>
        unfold kTerm
        rw [ite_eq_right]
        rintro ⟨⟨-, htg, -, hval⟩, -⟩
        exact targets_ne_nil_of_valid hval (htg.trans hLj)
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod', hz, tsum_ite_const]
  rw [tsum_tree_eq hs ht]
  rw [tsum_eq_single ⟨pj, hp⟩]
  · simp
  · intro ρ hρ
    rw [ite_eq_right]
    exact fun h => hρ (Subtype.ext h)

private theorem kTerm_sum_T {B : Finset (Fin n)} {noT : Prop} {Lj : List (Fin n)}
    {out : RawRootedOutput n} (hnoT : ¬ noT) (hw : outputWeight B Lj out = (B.card : ℝ≥0∞)⁻¹)
    (hB : B.Nonempty) : ∑' y, kTerm B noT Lj out y = 1 := by
  have hsome (t : CayleyTreeOn B) (ρ : B) :
      ∑' o, kTerm B noT Lj out (t, ρ, o) = ∑' ch, kTerm B noT Lj out (t, ρ, some ch) := by
    refine ((Option.some_injective _).tsum_eq (f := fun o => kTerm B noT Lj out (t, ρ, o))
      ?_).symm
    intro o ho
    cases o with
    | none =>
      exact absurd (by simp [kTerm, childCond, hnoT]) ho
    | some ch => exact ⟨ch, rfl⟩
  have hheq (ch : RawCallHistory n) (hv : ch.vertices = B) :
      ∑' t : CayleyTreeOn B, (if HEq ch.inputTree t then (1 : ℝ≥0∞) else 0) = 1 := by
    cases ch with
    | mk V tg x s f c =>
      change V = B at hv
      subst hv
      change ∑' t, (if HEq f.input t then (1 : ℝ≥0∞) else 0) = 1
      rw [tsum_eq_single f.input]
      · simp
      · intro t ht
        rw [ite_eq_right]
        intro h
        exact ht (eq_of_heq h).symm
  have hch (ρ : B) (ch : RawCallHistory n) :
      ∑' t, kTerm B noT Lj out (t, ρ, some ch) =
        if ch.Valid ∧ ch.vertices = B ∧ ch.targets = Lj ∧ rawOutput ch = out then
          rawProcessWeight ch else 0 := by
    by_cases hc : ch.Valid ∧ ch.vertices = B ∧ ch.targets = Lj ∧ rawOutput ch = out
    · rw [ite_eq_left hc]
      calc ∑' t, kTerm B noT Lj out (t, ρ, some ch)
          = ∑' t : CayleyTreeOn B,
              (if HEq ch.inputTree t then (1 : ℝ≥0∞) else 0) * rawProcessWeight ch := by
            refine tsum_congr fun t => ?_
            by_cases ht : HEq ch.inputTree t <;> simp [kTerm, childCond, hc, ht]
        _ = rawProcessWeight ch := by rw [ENNReal.tsum_mul_right, hheq ch hc.2.1, one_mul]
    · rw [ite_eq_right hc]
      refine ENNReal.tsum_eq_zero.mpr fun t => ?_
      unfold kTerm
      rw [ite_eq_right]
      rintro ⟨⟨h1, h2, -, h4⟩, h5⟩
      exact hc ⟨h4, h1, h2, h5⟩
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod', hsome]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_comm (α := CayleyTreeOn B), hch]
  change ∑' _ : B, outputWeight B Lj out = 1
  rw [hw, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hB.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- An equivalence separating the coordinates of the terminal block from the detached ones. -/
private def assignEquiv {V : Finset (Fin n)} {x : V} (s : OrderedBlockShape V x) :
    BlockAssignment s × (Fin s.q → Option (RawCallHistory n)) ≃
      CayleyTreeOn (s.blocks (Fin.last s.q)).vertices × ((j : Fin s.q) →
        CayleyTreeOn (s.blocks j.castSucc).vertices × (s.blocks j.castSucc).vertices ×
          Option (RawCallHistory n)) where
  toFun ac := (ac.1.trees (Fin.last s.q), fun j => (ac.1.trees j.castSucc, ac.1.detachedRoot j,
    ac.2 j))
  invFun y := (⟨fun j => Fin.lastCases (motive := fun j => CayleyTreeOn (s.blocks j).vertices)
    y.1 (fun j => (y.2 j).1) j, fun j => (y.2 j).2.1⟩, fun j => (y.2 j).2.2)
  left_inv ac := by
    obtain ⟨⟨t, ρ⟩, c⟩ := ac
    simp only [Prod.mk.injEq, BlockAssignment.mk.injEq, and_true]
    funext j
    induction j using Fin.lastCases <;> simp
  right_inv y := by
    obtain ⟨t, g⟩ := y
    simp

private theorem shapeMass_sum {V : Finset (Fin n)} {xV : V} {tg : List V}
    {b : RawRootedOutput n} (s : OrderedBlockShape V xV) {p : Fin (s.q + 1) → Fin n}
    {H : Fin (s.q + 1) → SimpleGraph (Fin n)}
    (D : IsChainDecomp V b.graph b.root xV.1 s.q (fun j => (s.blocks j).vertices) p H)
    (hfac : ∀ j : Fin s.q, ∑' y, kTerm (s.blocks j.castSucc).vertices
        (∀ t ∈ tg, t.1 ∉ (s.blocks j.castSucc).vertices)
        ((tg.map Subtype.val).filter (fun t => t ∈ (s.blocks j.castSucc).vertices))
        ⟨H j.castSucc, p j.castSucc⟩ y = 1) :
    ∑' a, shapeMass b tg s a = 1 := by
  let K (j : Fin s.q) := kTerm (s.blocks j.castSucc).vertices
    (∀ t ∈ tg, t.1 ∉ (s.blocks j.castSucc).vertices)
    ((tg.map Subtype.val).filter (fun t => t ∈ (s.blocks j.castSucc).vertices))
    ⟨H j.castSucc, p j.castSucc⟩
  have key (a : BlockAssignment s) (c : Fin s.q → Option (RawCallHistory n)) :
      (ChildOK tg s a c ∧ assembled s a c = b) ↔
        ((a.trees (Fin.last s.q)).1.spanningCoe = H (Fin.last s.q) ∧ ∀ j : Fin s.q,
          childCond (s.blocks j.castSucc).vertices
            (∀ t ∈ tg, t.1 ∉ (s.blocks j.castSucc).vertices)
            ((tg.map Subtype.val).filter (fun t => t ∈ (s.blocks j.castSucc).vertices))
            (a.trees j.castSucc) (c j) ∧
          ((c j).map rawOutput).getD
              ⟨(a.trees j.castSucc).1.spanningCoe, (a.detachedRoot j).1⟩ =
            ⟨H j.castSucc, p j.castSucc⟩) := by
    constructor
    · rintro ⟨hok, hasm⟩
      have D' := isChainDecomp_of_ok hok
      rw [hasm] at D'
      obtain ⟨-, hu⟩ := D'.unique D
      have hO (j : Fin (s.q + 1)) : outBlocks s a c j = ⟨H j, p j⟩ := by
        have hp : (outBlocks s a c j).root = p j := (hu j j rfl).2.1
        have hH : (outBlocks s a c j).graph = H j := (hu j j rfl).2.2
        cases ho : outBlocks s a c j with
        | mk G r =>
          rw [ho] at hp hH
          change r = p j at hp
          change G = H j at hH
          subst hp
          subst hH
          rfl
      refine ⟨?_, fun j => ⟨hok j, ?_⟩⟩
      · have h := congrArg RawRootedOutput.graph (hO (Fin.last s.q))
        simpa [outBlocks] using h
      · have h := hO j.castSucc
        simpa [outBlocks] using h
    · rintro ⟨hT, hK⟩
      refine ⟨fun j => (hK j).1, ?_⟩
      have hO : outBlocks s a c = fun j => (⟨H j, p j⟩ : RawRootedOutput n) := by
        funext j
        induction j using Fin.lastCases with
        | last =>
          simp only [outBlocks, Fin.lastCases_last]
          rw [hT, D.last]
        | cast j =>
          simp only [outBlocks, Fin.lastCases_castSucc]
          exact (hK j).2
      simp only [assembled, hO]
      rw [D.first]
      exact (congrArg (fun G => (⟨G, b.root⟩ : RawRootedOutput n)) D.graph).symm
  have hpt (a : BlockAssignment s) (c : Fin s.q → Option (RawCallHistory n)) :
      (if ChildOK tg s a c ∧ assembled s a c = b then
        ∏ j : Fin s.q, ((c j).map rawProcessWeight).getD 1 else 0) =
      (if (a.trees (Fin.last s.q)).1.spanningCoe = H (Fin.last s.q) then 1 else 0) *
        ∏ j : Fin s.q, K j (a.trees j.castSucc, a.detachedRoot j, c j) := by
    simp only [K, kTerm]
    rw [Fintype.prod_ite_zero]
    by_cases h : ChildOK tg s a c ∧ assembled s a c = b
    · obtain ⟨hT, hK⟩ := (key a c).mp h
      rw [ite_eq_left h, ite_eq_left hT, ite_eq_left hK, one_mul]
    · rw [ite_eq_right h]
      by_cases hT : (a.trees (Fin.last s.q)).1.spanningCoe = H (Fin.last s.q)
      · rw [ite_eq_left hT, ite_eq_right (fun hK => h ((key a c).mpr ⟨hT, hK⟩)), mul_zero]
      · rw [ite_eq_right hT, zero_mul]
  have hT : ∑' t : CayleyTreeOn (s.blocks (Fin.last s.q)).vertices,
      (if t.1.spanningCoe = H (Fin.last s.q) then (1 : ℝ≥0∞) else 0) = 1 :=
    tsum_tree_eq (D.support _) (D.tree _) (fun _ => 1)
  calc ∑' a, shapeMass b tg s a
      = ∑' ac : BlockAssignment s × (Fin s.q → Option (RawCallHistory n)),
          (if (ac.1.trees (Fin.last s.q)).1.spanningCoe = H (Fin.last s.q) then 1 else 0) *
            ∏ j : Fin s.q, K j (ac.1.trees j.castSucc, ac.1.detachedRoot j, ac.2 j) := by
        rw [ENNReal.tsum_prod']
        exact tsum_congr fun a => tsum_congr fun c => hpt a c
    _ = ∑' y : CayleyTreeOn (s.blocks (Fin.last s.q)).vertices × ((j : Fin s.q) →
          CayleyTreeOn (s.blocks j.castSucc).vertices × (s.blocks j.castSucc).vertices ×
            Option (RawCallHistory n)),
          (if y.1.1.spanningCoe = H (Fin.last s.q) then 1 else 0) *
            ∏ j : Fin s.q, K j (y.2 j) := by
        rw [← (assignEquiv s).symm.tsum_eq]
        refine tsum_congr fun y => ?_
        obtain ⟨t, g⟩ := y
        simp [assignEquiv]
    _ = (∑' t : CayleyTreeOn (s.blocks (Fin.last s.q)).vertices,
          if t.1.spanningCoe = H (Fin.last s.q) then (1 : ℝ≥0∞) else 0) *
            ∏ j : Fin s.q, ∑' y, K j y := by
        rw [ENNReal.tsum_prod', ← tsum_pi_fin_prod, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun t => ?_
        exact ENNReal.tsum_mul_left (a := if t.1.spanningCoe = H (Fin.last s.q) then 1 else 0)
          (f := fun g : ((j : Fin s.q) → CayleyTreeOn (s.blocks j.castSucc).vertices ×
            (s.blocks j.castSucc).vertices × Option (RawCallHistory n)) =>
              ∏ j : Fin s.q, K j (g j))
    _ = 1 := by rw [hT, Finset.prod_eq_one fun j _ => hfac j, one_mul]

/-- One detached factor, using the induction hypothesis on the smaller block. -/
private theorem blockFactor {V : Finset (Fin n)}
    (ih : ∀ W : Finset (Fin n), W.card < V.card → ∀ (L : List (Fin n)) (b : RawRootedOutput n),
      L ≠ [] → (∀ t ∈ L, t ∈ W) → TreeOn W b.graph → b.root ∈ W →
        outputWeight W L b = (W.card : ℝ≥0∞)⁻¹)
    {tg : List V} {Bj : Finset (Fin n)} {Hj : SimpleGraph (Fin n)} {pj : Fin n}
    (hsub : Bj ⊆ V) (hne : Bj ≠ V) (hs : Hj.support ⊆ (Bj : Set (Fin n)))
    (ht : (Hj.induce (Bj : Set (Fin n))).IsTree) (hp : pj ∈ Bj) :
    ∑' y, kTerm Bj (∀ t ∈ tg, t.1 ∉ Bj) ((tg.map Subtype.val).filter (fun t => t ∈ Bj))
      ⟨Hj, pj⟩ y = 1 := by
  by_cases hnoT : ∀ t ∈ tg, t.1 ∉ Bj
  · refine kTerm_sum_noT hs ht hp hnoT ?_
    rw [List.filter_eq_nil_iff]
    intro t ht'
    obtain ⟨t', ht'', rfl⟩ := List.mem_map.mp ht'
    simpa using hnoT t' ht''
  · refine kTerm_sum_T hnoT ?_ ⟨pj, hp⟩
    obtain ⟨t, htg, htB⟩ : ∃ t ∈ tg, t.1 ∈ Bj := by
      by_contra hc
      exact hnoT fun t ht h => hc ⟨t, ht, h⟩
    refine ih Bj (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)) _ _ ?_ ?_
      ⟨ht, hs⟩ hp
    · refine List.ne_nil_of_mem (a := t.1) ?_
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem htg, by simpa using htB⟩
    · intro u hu
      simpa using (List.mem_filter.mp hu).2

private theorem outputWeight_step {V : Finset (Fin n)}
    (ih : ∀ W : Finset (Fin n), W.card < V.card → ∀ (L : List (Fin n)) (b : RawRootedOutput n),
      L ≠ [] → (∀ t ∈ L, t ∈ W) → TreeOn W b.graph → b.root ∈ W →
        outputWeight W L b = (W.card : ℝ≥0∞)⁻¹)
    {L : List (Fin n)} {b : RawRootedOutput n} (hL : L ≠ []) (hLV : ∀ t ∈ L, t ∈ V)
    (hb : TreeOn V b.graph) (hr : b.root ∈ V) :
    outputWeight V L b = (V.card : ℝ≥0∞)⁻¹ := by
  obtain ⟨x0, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  have hx0 : x0 ∈ V := hLV x0 (by simp)
  let xV : V := ⟨x0, hx0⟩
  let tg : List V := (x0 :: L').pmap Subtype.mk hLV
  have htg : tg.map Subtype.val = x0 :: L' := by simp [tg, List.map_pmap]
  have hhead : tg.head? = some xV := rfl
  obtain ⟨q, B, p, H, D⟩ := exists_chainDecomp V b.graph b.root x0 hb hr hx0
  rw [← htg, outputWeight_eq_shapes hhead b]
  have hshape : ∑' s : OrderedBlockShape V xV, ∑' a, shapeMass b tg s a =
      ∑' a, shapeMass b tg (shapeOf xV D) a := by
    rw [tsum_eq_single (shapeOf xV D)]
    intro s hs
    refine ENNReal.tsum_eq_zero.mpr fun a => ENNReal.tsum_eq_zero.mpr fun c => ite_eq_right ?_
    rintro ⟨hok, hasm⟩
    exact hs (shape_eq_of_ok D hok hasm)
  rw [hshape, shapeMass_sum (shapeOf xV D) D, mul_one]
  intro j
  refine blockFactor ih (fun a ha => (D.cover a).mpr ⟨_, ha⟩) ?_ (D.support _) (D.tree _)
    (D.mem _)
  intro he
  have hm : p (Fin.last q) ∈ B j.castSucc := by
    have : p (Fin.last q) ∈ V := (D.cover _).mpr ⟨_, D.mem _⟩
    change p (Fin.last q) ∈ ((shapeOf xV D).blocks j.castSucc).vertices
    rw [he]
    exact this
  exact (Fin.castSucc_lt_last j).ne' (D.eq_of_mem (D.mem _) hm)

private theorem outputWeight_eq : ∀ (N : ℕ) (V : Finset (Fin n)), V.card ≤ N →
    ∀ (L : List (Fin n)) (b : RawRootedOutput n), L ≠ [] → (∀ t ∈ L, t ∈ V) →
      TreeOn V b.graph → b.root ∈ V → outputWeight V L b = (V.card : ℝ≥0∞)⁻¹ := by
  intro N
  induction N with
  | zero =>
    intro V hV L b _ _ _ hr
    rw [Nat.le_zero, Finset.card_eq_zero] at hV
    simp [hV] at hr
  | succ N ih =>
    intro V hV L b hL hLV hb hr
    exact outputWeight_step (fun W hW => ih W (by omega)) hL hLV hb hr

/-- The joint output law for an arbitrary list of at least one target. -/
private theorem rawOutputMass_eq_fresh_general {k : ℕ} (hk : 1 ≤ k) (targets : Fin k → Fin n)
    (o : RawRootedOutput n × Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) :
    rawOutputMass targets o = freshOutputMass targets o := by
  obtain ⟨b, M⟩ := o
  have hL : canonicalTargets targets ≠ [] := by
    have hm : targets ⟨0, hk⟩ ∈ canonicalTargets targets := by simp [canonicalTargets]
    exact List.ne_nil_of_mem hm
  let e : (Finset.univ : Finset (Fin n)) ≃ Fin n := Equiv.subtypeUnivEquiv Finset.mem_univ
  have htree (G : SimpleGraph (Fin n)) :
      (G.comap (fun v : (Finset.univ : Finset (Fin n)) => v.1)).IsTree ↔ G.IsTree :=
    SimpleGraph.Iso.isTree_iff
      (⟨e, Iff.rfl⟩ : G.comap (fun v : (Finset.univ : Finset (Fin n)) => v.1) ≃g G)
  have hcard : Nat.card (CayleyTreeOn (Finset.univ : Finset (Fin n))) =
      Nat.card (LabelledTree n) :=
    Nat.card_congr (e.simpleGraph.subtypeEquiv fun G =>
      (SimpleGraph.Iso.isTree_iff (⟨e.symm, Iff.rfl⟩ : G.comap e.symm ≃g G)).symm)
  by_cases hM : markedDistanceMatrix b.graph b.root targets = M
  · subst hM
    have hobs (a : RawRootedOutput n) :
        (a, markedDistanceMatrix a.graph a.root targets) =
          (b, markedDistanceMatrix b.graph b.root targets) ↔ a = b :=
      ⟨congrArg Prod.fst, fun h => h ▸ rfl⟩
    have hraw : rawOutputMass targets (b, markedDistanceMatrix b.graph b.root targets) =
        (Nat.card (CayleyTreeOn (Finset.univ : Finset (Fin n))) : ℝ≥0∞)⁻¹ *
          outputWeight Finset.univ (canonicalTargets targets) b := by
      unfold rawOutputMass outputWeight
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun h => ?_
      have hro : rawMarkedOutput targets h = (b, markedDistanceMatrix b.graph b.root targets) ↔
          rawOutput h = b := hobs (rawOutput h)
      by_cases hc : h.vertices = Finset.univ ∧ h.targets = canonicalTargets targets ∧
          rawOutput h = b
      · rw [ite_eq_left ⟨hc.1, hc.2.1, hro.mpr hc.2.2⟩]
        unfold rawHistoryMass
        by_cases hv : h.Valid
        · rw [ite_eq_left hv, ite_eq_left ⟨hv, hc⟩, hc.1]
        · rw [ite_eq_right hv, ite_eq_right (fun h' => hv h'.1), mul_zero]
      · rw [ite_eq_right (fun h' => hc ⟨h'.1, h'.2.1, hro.mp h'.2.2⟩),
          ite_eq_right (fun h' => hc h'.2), mul_zero]
    by_cases hT : b.graph.IsTree
    · have hTV : TreeOn (Finset.univ : Finset (Fin n)) b.graph :=
        ⟨(htree b.graph).mpr hT, fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)⟩
      rw [hraw, outputWeight_eq _ _ le_rfl _ b hL (fun t _ => Finset.mem_univ t) hTV
        (Finset.mem_univ _)]
      unfold freshOutputMass
      rw [tsum_eq_single (⟨b.graph, hT⟩, b.root)]
      · rw [ite_eq_left rfl, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
          hcard, Finset.card_univ, Fintype.card_fin, Nat.cast_mul,
          ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
            (Or.inl (ENNReal.natCast_ne_top _))]
      · intro z hz
        rw [ite_eq_right]
        intro h
        apply hz
        have h1 := congrArg Prod.fst h
        obtain ⟨⟨G, hG⟩, r⟩ := z
        cases h1
        rfl
    · have h0 : outputWeight Finset.univ (canonicalTargets targets) b = 0 := by
        unfold outputWeight
        refine ENNReal.tsum_eq_zero.mpr fun h => ite_eq_right ?_
        rintro ⟨hv, hV, -, ho⟩
        have := (rawOutput_isTree h hv).1
        rw [ho, hV] at this
        exact hT ((htree b.graph).mp this)
      rw [hraw, h0, mul_zero]
      unfold freshOutputMass
      refine (ENNReal.tsum_eq_zero.mpr fun z => ite_eq_right ?_).symm
      intro h
      have h1 : (⟨z.1.1, z.2⟩ : RawRootedOutput n) = b := congrArg Prod.fst h
      apply hT
      rw [← h1]
      exact z.1.2
  · have h1 : rawOutputMass targets (b, M) = 0 := by
      refine ENNReal.tsum_eq_zero.mpr fun h => ite_eq_right ?_
      rintro ⟨-, -, he⟩
      apply hM
      have e1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      change rawOutput h = b at e1
      change markedDistanceMatrix (rawOutput h).graph (rawOutput h).root targets = M at e2
      rw [← e1]
      exact e2
    have h2 : freshOutputMass targets (b, M) = 0 := by
      refine ENNReal.tsum_eq_zero.mpr fun z => ite_eq_right ?_
      intro he
      apply hM
      have e1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      change (⟨z.1.1, z.2⟩ : RawRootedOutput n) = b at e1
      change markedDistanceMatrix z.1.1 z.2 targets = M at e2
      rw [← e1]
      exact e2
    rw [h1, h2]

/-- Joint law for distinct ordered targets. The positive-size binder records the Cayley domain,
and injectivity records the distinct-target interface of the finite comparison. -/
@[nolint unusedArguments]
theorem rawOutputMass_eq_freshOutputMass {n k : ℕ} (_hn : 1 ≤ n) (hk : 1 ≤ k)
    (targets : Fin k → Fin n) (_htargets : Function.Injective targets)
    (o : RawRootedOutput n × Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) :
    rawOutputMass targets o = freshOutputMass targets o :=
  rawOutputMass_eq_fresh_general hk targets o

/-- Joint law for a fixed list of targets, allowing repeats. For targets sampled independently of
the input and clocks, the conditional identity can be averaged over the sampled list.
The positive-size binder records the Cayley domain. -/
@[nolint unusedArguments]
theorem rawOutputMass_eq_freshOutputMass_with_replacement {n k : ℕ} (_hn : 1 ≤ n) (hk : 1 ≤ k)
    (targets : Fin k → Fin n)
    (o : RawRootedOutput n × Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) :
    rawOutputMass targets o = freshOutputMass targets o :=
  rawOutputMass_eq_fresh_general hk targets o

/-- The original root may be prepended even when it equals another mark. The size binder
records the Cayley domain and the mark-count binder retains the inherited corollary's domain. -/
@[nolint unusedArguments]
theorem rawOutputMass_eq_freshOutputMass_with_input_root {n k : ℕ} (_hn : 1 ≤ n) (_hk : 1 ≤ k)
    (inputRoot : Fin n) (targets : Fin k → Fin n)
    (o : RawRootedOutput n × Matrix (Fin (k + 2)) (Fin (k + 2)) ℕ) :
    rawOutputMass (Fin.cons inputRoot targets) o =
      freshOutputMass (Fin.cons inputRoot targets) o :=
  rawOutputMass_eq_fresh_general (Nat.succ_pos k) (Fin.cons inputRoot targets) o

end

end BGW.Fragmentation
