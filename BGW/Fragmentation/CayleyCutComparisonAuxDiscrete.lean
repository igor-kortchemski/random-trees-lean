/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.CayleyPairDistance
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import BGW.Fragmentation.CayleyCutComparisonAuxGraph
import BGW.Fragmentation.CayleyCutComparisonAuxMass
import Mathlib.Data.W.Basic

/-! The finite recursive cutting history, its weights, and its marked output. -/

@[expose] public section

namespace BGW.Fragmentation

open MeasureTheory BGW.Combinatorics
open scoped BigOperators ENNReal NNReal

noncomputable section

/-- Trees on a finite block of ambient labels. -/
abbrev CayleyTreeOn {n : ℕ} (V : Finset (Fin n)) :=
  {G : SimpleGraph V // G.IsTree}

/-- A nonempty block of labels. -/
structure CayleyBlock (n : ℕ) where
  /-- Labels in the block. -/ vertices : Finset (Fin n)
  nonempty : vertices.Nonempty

/-- Ordered detached blocks followed by the terminal block containing `x`. -/
structure OrderedBlockShape {n : ℕ} (V : Finset (Fin n)) (x : V) where
  /-- Number of detached blocks. -/ q : ℕ
  /-- Detached blocks in cut order, then the terminal block. -/ blocks : Fin (q + 1) → CayleyBlock n
  disjoint : Pairwise fun i j => Disjoint (blocks i).vertices (blocks j).vertices
  cover : ∀ v : Fin n, v ∈ V ↔ ∃ j, v ∈ (blocks j).vertices
  terminal_mem : x.1 ∈ (blocks (Fin.last q)).vertices

/-- Trees assigned to the blocks and the detached roots. The terminal root is `x`. -/
structure BlockAssignment {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) where
  /-- Internal trees. -/ trees : (j : Fin (s.q + 1)) → CayleyTreeOn (s.blocks j).vertices
  /-- Detached cut endpoint. -/ detachedRoot : (j : Fin s.q) → (s.blocks j.castSucc).vertices

/-- A first-call input, its rooted blocks and its old attachment vertices. -/
structure FirstCallHistory {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) where
  /-- Tree at call activation. -/ input : CayleyTreeOn V
  /-- Assigned block trees and endpoints. -/ blocks : BlockAssignment s
  /-- Old cut endpoints in the retained suffix. -/ attachment : Fin s.q → V

/-- The number of vertices in the suffix beginning at `j`. -/
def suffixSize {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (j : Fin (s.q + 1)) : ℕ :=
  ∑ ℓ : Fin (s.q + 1), if j ≤ ℓ then (s.blocks ℓ).vertices.card else 0

/-- The product of inverse suffix sizes, including the terminal stop. -/
def firstCallWeight {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) : ℝ≥0∞ :=
  ∏ j : Fin (s.q + 1), (suffixSize s j : ℝ≥0∞)⁻¹

/-- The attachment of each detached block lies in its strict suffix. The input edges are
exactly the block edges and the displayed cut edges, so reversing those cuts reconstructs the
input and the cut order. -/
def FirstCallHistory.Valid {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (h : FirstCallHistory s) : Prop :=
  let blockVertex (j : Fin (s.q + 1)) (v : (s.blocks j).vertices) : V :=
    ⟨v.1, (s.cover v.1).mpr ⟨j, v.2⟩⟩
  (∀ (j : Fin (s.q + 1)) (u v : V)
      (hu : u.1 ∈ (s.blocks j).vertices) (hv : v.1 ∈ (s.blocks j).vertices),
      (h.blocks.trees j).1.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ ↔ h.input.1.Adj u v) ∧
  (∀ j : Fin s.q, ∃ ℓ : Fin (s.q + 1), j.succ ≤ ℓ ∧
      (h.attachment j).1 ∈ (s.blocks ℓ).vertices) ∧
  (∀ j : Fin s.q, h.input.1.Adj
      (blockVertex j.castSucc (h.blocks.detachedRoot j)) (h.attachment j)) ∧
  ∀ u v : V, h.input.1.Adj u v →
    (∃ (j : Fin (s.q + 1)) (hu : u.1 ∈ (s.blocks j).vertices)
      (hv : v.1 ∈ (s.blocks j).vertices),
        (h.blocks.trees j).1.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
    ∃ j : Fin s.q,
      (u = blockVertex j.castSucc (h.blocks.detachedRoot j) ∧ v = h.attachment j) ∨
      (v = blockVertex j.castSucc (h.blocks.detachedRoot j) ∧ u = h.attachment j)

open scoped Classical in
/-- The mass of a first-call history under a uniform unrooted input. -/
def firstCallHistoryMass {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (h : FirstCallHistory s) : ℝ≥0∞ :=
  if h.Valid then
    (Nat.card (CayleyTreeOn V) : ℝ≥0∞)⁻¹ * firstCallWeight s
  else 0

private theorem suffixSize_pos {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (j : Fin (s.q + 1)) : 0 < suffixSize s j := by
  unfold suffixSize
  refine lt_of_lt_of_le (Finset.card_pos.mpr (s.blocks j).nonempty) ?_
  simpa using Finset.single_le_sum (f := fun l => if j ≤ l then (s.blocks l).vertices.card else 0)
    (fun l _ => Nat.zero_le _) (Finset.mem_univ j)

/-- Weighted inverse multiplicity is the reciprocal block size. -/
theorem inverse_suffixWeight {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) :
    (∏ j : Fin (s.q),
        (suffixSize s j.succ : ℝ≥0∞)) * firstCallWeight s = (V.card : ℝ≥0∞)⁻¹ := by
  classical
  have hcover : Finset.univ.biUnion (fun j => (s.blocks j).vertices) = V := by
    ext v
    simpa using (s.cover v).symm
  have hsize : suffixSize s 0 = V.card := by
    calc
      suffixSize s 0 = ∑ i, (s.blocks i).vertices.card := by simp [suffixSize]
      _ = (Finset.univ.biUnion (fun i => (s.blocks i).vertices)).card :=
        (Finset.card_biUnion (fun i _ j _ hij => s.disjoint hij)).symm
      _ = V.card := congrArg Finset.card hcover
  rw [firstCallWeight, Fin.prod_univ_succ, hsize, mul_left_comm, ← Finset.prod_mul_distrib]
  simp [ENNReal.mul_inv_cancel, (suffixSize_pos s _).ne']

private abbrev SuffixAttachments {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) :=
  {a : Fin s.q → V // ∀ j, ∃ l : Fin (s.q + 1), j.succ ≤ l ∧
    (a j).1 ∈ (s.blocks l).vertices}

private def reverseFirstCall {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (a : BlockAssignment s) (b : SuffixAttachments s) :
    {h : FirstCallHistory s // h.Valid} := by
  let B (j : Fin (s.q + 1)) := (s.blocks j).vertices
  let H (j : Fin (s.q + 1)) := (a.trees j).1.spanningCoe
  let u (j : Fin s.q) := (a.detachedRoot j).val
  let v (j : Fin s.q) := (b.val j).val
  let G := SimpleGraph.fromRel fun p r => (∃ j, (H j).Adj p r) ∨ ∃ j, p = u j ∧ r = v j
  let r (j : Fin (s.q + 1)) : B j := Fin.lastCases ⟨x.val, s.terminal_mem⟩
    a.detachedRoot j
  have hdata (j : Fin (s.q + 1)) :=
    CayleyCutComparisonAux.spanningBlockData (B j) (a.trees j).1 (a.trees j).2 (r j)
  have hs (j : Fin (s.q + 1)) : (H j).support ⊆ (B j : Set (Fin n)) := (hdata j).2.2
  have hu (j : Fin s.q) : u j ∈ B j.castSucc := (a.detachedRoot j).property
  have hne (j : Fin s.q) : u j ≠ v j := by
    obtain ⟨l, hl, hmem⟩ := b.property j
    intro he
    have hidx : j.castSucc = l := by
      by_contra h
      exact Finset.disjoint_left.mp (s.disjoint h) (hu j) (he ▸ hmem)
    rw [← hidx] at hl
    have hbad : j.val + 1 ≤ j.val := hl
    omega
  have htree : (G.comap (fun z : V => z.val)).IsTree :=
    CayleyCutComparisonAux.orderedAssembly_isTreeOn V B H u v x.val s.cover s.disjoint
      hs (fun j => (hdata j).1) hu b.property s.terminal_mem
  refine ⟨⟨⟨G.comap Subtype.val, htree⟩, a, b.val⟩, ?_⟩
  refine ⟨?_, b.property, ?_, ?_⟩
  · intro j p r hp hr
    change (a.trees j).1.Adj ⟨p.val, hp⟩ ⟨r.val, hr⟩ ↔ G.Adj p.val r.val
    rw [CayleyCutComparisonAux.orderedAssembly_adj_block B H u v s.disjoint hs hu
      b.property hp hr]
    change _ ↔ ((H j).induce (B j : Set (Fin n))).Adj ⟨p.val, hp⟩ ⟨r.val, hr⟩
    rw [show H j = (a.trees j).1.spanningCoe from rfl, SimpleGraph.induce_spanningCoe]
  · intro j
    change G.Adj (u j) (v j)
    exact (CayleyCutComparisonAux.orderedAssembly_adj H u v hne _ _).mpr
      (Or.inr ⟨j, Or.inl ⟨rfl, rfl⟩⟩)
  · intro p r hadj
    rcases (CayleyCutComparisonAux.orderedAssembly_adj H u v hne p.val r.val).mp hadj with
      ⟨j, hj⟩ | ⟨j, (⟨hp, hr⟩ | ⟨hr, hp⟩)⟩
    · obtain ⟨p', r', h, hp, hr⟩ := (SimpleGraph.map_adj _ _ _ _).mp hj
      exact Or.inl ⟨j, hp ▸ p'.property, hr ▸ r'.property, by
        have ep : (⟨p.val, hp ▸ p'.property⟩ : B j) = p' := Subtype.ext hp.symm
        have er : (⟨r.val, hr ▸ r'.property⟩ : B j) = r' := Subtype.ext hr.symm
        rwa [ep, er]⟩
    · exact Or.inr ⟨j, Or.inl ⟨Subtype.ext hp, Subtype.ext hr⟩⟩
    · exact Or.inr ⟨j, Or.inr ⟨Subtype.ext hr, Subtype.ext hp⟩⟩

private theorem eq_of_firstCallCoordinates {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (h f : {h : FirstCallHistory s // h.Valid})
    (hb : h.val.blocks = f.val.blocks) (ha : h.val.attachment = f.val.attachment) : h = f := by
  obtain ⟨⟨G, a, b⟩, hg⟩ := h
  obtain ⟨⟨G', a', b'⟩, hg'⟩ := f
  change a = a' at hb
  change b = b' at ha
  subst a' b'
  have compare (U W : CayleyTreeOn V) (hu : (FirstCallHistory.mk U a b).Valid)
      (hw : (FirstCallHistory.mk W a b).Valid) : U.val ≤ W.val := by
    intro p r h
    rcases hu.2.2.2 p r h with ⟨j, hp, hr, h⟩ | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact (hw.1 j p r hp hr).mp h
    · exact hw.2.2.1 j
    · exact (hw.2.2.1 j).symm
  have e : G = G' := Subtype.ext (le_antisymm (compare G G' hg hg') (compare G' G hg' hg))
  subst G'
  rfl

private def validFirstCallEquiv {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) :
    {h : FirstCallHistory s // h.Valid} ≃ BlockAssignment s × SuffixAttachments s where
  toFun := fun h => ⟨h.val.blocks, ⟨h.val.attachment, h.property.2.1⟩⟩
  invFun := fun ab => reverseFirstCall ab.1 ab.2
  left_inv := fun _ => eq_of_firstCallCoordinates _ _ rfl rfl
  right_inv := fun _ => rfl

open scoped Classical in
private theorem firstCall_masses {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) :
    (0 < (∑' h : FirstCallHistory s, firstCallHistoryMass h) ∧
      (∑' h : FirstCallHistory s, firstCallHistoryMass h) < ∞) ∧
      ∀ a : BlockAssignment s,
        (∑' h : FirstCallHistory s, if h.blocks = a then firstCallHistoryMass h else 0) /
          (∑' h : FirstCallHistory s, firstCallHistoryMass h) =
        (Nat.card (BlockAssignment s) : ℝ≥0∞)⁻¹ := by
  let _ := CayleyCutComparisonAux.nonempty_blockTree V ⟨x.val, x.property⟩
  let _ : Nonempty (BlockAssignment s) :=
    ⟨⟨fun j => Classical.choice (CayleyCutComparisonAux.nonempty_blockTree _ (s.blocks j).nonempty),
      fun j => ⟨(s.blocks j.castSucc).nonempty.choose,
        (s.blocks j.castSucc).nonempty.choose_spec⟩⟩⟩
  let _ : Nonempty (SuffixAttachments s) :=
    ⟨⟨fun _ => x, fun j => ⟨Fin.last s.q, Fin.le_last _, s.terminal_mem⟩⟩⟩
  let _ : Finite (BlockAssignment s) := Finite.of_injective
    (fun a : BlockAssignment s => (a.trees, a.detachedRoot)) (by
      rintro ⟨t, r⟩ ⟨t', r'⟩ h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rfl)
  let r := (Nat.card (CayleyTreeOn V) : ℝ≥0∞)⁻¹ * firstCallWeight s
  have hr : 0 < r := ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _),
    CanonicallyOrderedAdd.prod_pos.mpr fun _ _ => ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)⟩
  have hr' : r < ∞ := ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (by exact_mod_cast (Nat.card_pos (α := CayleyTreeOn V))))
    (ENNReal.prod_lt_top fun j _ => ENNReal.inv_lt_top.mpr (by exact_mod_cast suffixSize_pos s j))
  exact CayleyCutComparisonAux.uniformFiberMass FirstCallHistory.blocks (validFirstCallEquiv s)
    (fun _ => rfl) hr hr'

/-- Every ordered block shape has strictly positive, finite first-call mass. -/
theorem firstCallHistoryMass_total {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) :
    0 < (∑' h : FirstCallHistory s, firstCallHistoryMass h) ∧
      (∑' h : FirstCallHistory s, firstCallHistoryMass h) < ∞ := by
  exact (firstCall_masses s).1

open scoped Classical in
/-- Conditional on ordered blocks, detached trees and roots are independent uniform rooted
Cayley trees and the terminal tree is independently uniform with root fixed at `x`. The latter
root is a type index of `BlockAssignment`. -/
theorem firstCall_conditional_blockAssignment {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (a : BlockAssignment s) :
    (∑' h : FirstCallHistory s, if h.blocks = a then firstCallHistoryMass h else 0) /
        (∑' h : FirstCallHistory s, firstCallHistoryMass h) =
      (Nat.card (BlockAssignment s) : ℝ≥0∞)⁻¹ := by
  exact (firstCall_masses s).2 a

private theorem card_suffixAttachments {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) :
    Nat.card (SuffixAttachments s) = ∏ j : Fin s.q, suffixSize s j.succ := by
  classical
  let B (j : Fin s.q) :=
    (Finset.univ.filter fun l : Fin (s.q + 1) => j.succ ≤ l).biUnion
      fun l => (s.blocks l).vertices
  have hm (j : Fin s.q) (v : Fin n) :
      v ∈ B j ↔ ∃ l : Fin (s.q + 1), j.succ ≤ l ∧ v ∈ (s.blocks l).vertices := by
    simp [B]
  let e : SuffixAttachments s ≃ ((j : Fin s.q) → B j) :=
    { toFun := fun a j => ⟨(a.val j).val, (hm j _).mpr (a.property j)⟩
      invFun := fun a =>
        ⟨fun j => ⟨(a j).val, by
          obtain ⟨l, _, hl⟩ := (hm j _).mp (a j).property
          exact (s.cover _).mpr ⟨l, hl⟩⟩, fun j => (hm j _).mp (a j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  change ((Finset.univ.filter fun l : Fin (s.q + 1) => j.succ ≤ l).biUnion
    fun l => (s.blocks l).vertices).card = _
  rw [Finset.card_biUnion (fun i _ l _ h => s.disjoint h), suffixSize]
  exact Finset.sum_filter ..

open scoped Classical in
/-- Summing over the old attachments of a fixed assignment cancels the later suffix factors. -/
theorem CayleyCutComparisonAux.firstCall_assignmentMass {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (a : BlockAssignment s) :
    (∑' h : FirstCallHistory s, if h.blocks = a then firstCallHistoryMass h else 0) =
      (Nat.card (CayleyTreeOn V) : ℝ≥0∞)⁻¹ * (V.card : ℝ≥0∞)⁻¹ := by
  classical
  let S : Set (FirstCallHistory s) := {h | h.Valid ∧ h.blocks = a}
  let e : S ≃ SuffixAttachments s :=
    { toFun := fun h => ⟨h.val.attachment, h.property.1.2.1⟩
      invFun := fun b => ⟨(reverseFirstCall a b).val, (reverseFirstCall a b).property, rfl⟩
      left_inv := fun h => by
        apply Subtype.ext
        exact congrArg (fun f : {h : FirstCallHistory s // h.Valid} => f.val)
          (eq_of_firstCallCoordinates (reverseFirstCall a ⟨h.val.attachment, h.property.1.2.1⟩)
            ⟨h.val, h.property.1⟩ h.property.2.symm rfl)
      right_inv := fun _ => rfl }
  let w := (Nat.card (CayleyTreeOn V) : ℝ≥0∞)⁻¹ * firstCallWeight s
  calc
    _ = ∑' h : FirstCallHistory s, S.indicator (fun _ => w) h := by
      apply tsum_congr
      intro h
      by_cases hv : h.Valid <;> by_cases ha : h.blocks = a <;>
        simp [S, Set.indicator, firstCallHistoryMass, hv, ha, w]
    _ = ∑' _ : S, w := (tsum_subtype S (fun _ => w)).symm
    _ = ∑' _ : SuffixAttachments s, w := e.tsum_eq (fun _ : SuffixAttachments s => w)
    _ = _ := by
      let _ := Fintype.ofFinite (SuffixAttachments s)
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ← Nat.card_eq_fintype_card, card_suffixAttachments, Nat.cast_prod]
      dsimp only [w]
      rw [mul_left_comm, inverse_suffixWeight]

/-- A recursive history stores one first call and, for each detached block, either its transformed
child history or no child when the block is target-free. -/
inductive RawCallHistory (n : ℕ) where
  | mk (V : Finset (Fin n)) (targets : List V) (x : V)
      (s : OrderedBlockShape V x) (first : FirstCallHistory s)
      (children : Fin s.q → Option (RawCallHistory n)) : RawCallHistory n
private abbrev HistoryNode (n : ℕ) :=
  Σ (V : Finset (Fin n)) (_ : List V) (x : V) (s : OrderedBlockShape V x), FirstCallHistory s

private abbrev HistoryChildren {n : ℕ} : Option (HistoryNode n) → Type
  | none => Empty
  | some node => Fin node.2.2.2.1.q

private def encodeHistory {n : ℕ} (h : Option (RawCallHistory n)) :
    WType (@HistoryChildren n) :=
  RawCallHistory.rec_1 (motive_1 := fun _ => WType (@HistoryChildren n))
    (motive_2 := fun _ => WType (@HistoryChildren n))
    (fun V marks x s first _ children => .mk (some ⟨V, marks, x, s, first⟩) children)
    (.mk none Empty.elim) (fun _ encoded => encoded) h

private def decodeHistory {n : ℕ} : WType (@HistoryChildren n) → Option (RawCallHistory n) :=
  WType.rec (fun node _ children => match node with
    | none => none
    | some ⟨V, marks, x, s, first⟩ => some (.mk V marks x s first children))

private theorem decodeHistory_encodeHistory {n : ℕ} (h : Option (RawCallHistory n)) :
    decodeHistory (encodeHistory h) = h := by
  refine RawCallHistory.rec_1 (motive_1 := fun r => decodeHistory (encodeHistory (some r)) = some r)
    (motive_2 := fun r => decodeHistory (encodeHistory r) = r) ?_ rfl (fun _ ih => ih) h
  intro V marks x s first children ih
  change some (RawCallHistory.mk V marks x s first
    (fun j => decodeHistory (encodeHistory (children j)))) = _
  rw [show (fun j => decodeHistory (encodeHistory (children j))) = children from funext ih]

/-- Recursive histories on a fixed label set have a countable carrier. -/
theorem CayleyCutComparisonAux.countable_rawCallHistory (n : ℕ) : Countable (RawCallHistory n) := by
  classical
  let : Finite (CayleyBlock n) := Finite.of_injective CayleyBlock.vertices (by
    rintro ⟨v, _⟩ ⟨w, _⟩ h
    cases h
    rfl)
  let {V : Finset (Fin n)} {x : V} : Countable (OrderedBlockShape V x) :=
    Function.Injective.countable (f := fun s =>
      (⟨s.q, s.blocks⟩ : Σ q : ℕ, Fin (q + 1) → CayleyBlock n)) (by
        rintro ⟨q, b, _, _, _⟩ ⟨r, c, _, _, _⟩ h
        cases h
        rfl)
  let {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} :
      Finite (BlockAssignment s) := Finite.of_injective (fun b => (b.trees, b.detachedRoot)) (by
    rintro ⟨b, r⟩ ⟨b', r'⟩ h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rfl)
  let {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} :
      Finite (FirstCallHistory s) :=
    Finite.of_injective (fun h => (h.input, h.blocks, h.attachment)) (by
      rintro ⟨G, b, a⟩ ⟨G', b', a'⟩ h
      rcases Prod.mk.inj h with ⟨rfl, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rfl)
  let : Encodable (Option (HistoryNode n)) := Encodable.ofCountable _
  let (a : Option (HistoryNode n)) : Fintype (HistoryChildren a) := by
    cases a <;> infer_instance
  let (a : Option (HistoryNode n)) : Encodable (HistoryChildren a) := by
    cases a <;> infer_instance
  exact ((Function.LeftInverse.injective decodeHistory_encodeHistory).comp
    (Option.some_injective _)).countable

/-- Recursive histories carry the discrete σ-algebra. -/
instance instMeasurableSpaceRawCallHistory (n : ℕ) : MeasurableSpace (RawCallHistory n) := ⊤
/-- All sets of recursive histories are measurable. -/
instance instDiscreteMeasurableSpaceRawCallHistory (n : ℕ) :
    DiscreteMeasurableSpace (RawCallHistory n) := ⟨fun _ => trivial⟩
/-- The block on which a recursive history runs. -/
def RawCallHistory.vertices {n : ℕ} (h : RawCallHistory n) : Finset (Fin n) :=
  match h with
  | .mk V _ _ _ _ _ => V
/-- The inherited ordered targets of a recursive history, as ambient labels. -/
def RawCallHistory.targets {n : ℕ} (h : RawCallHistory n) : List (Fin n) :=
  match h with
  | .mk _ targets _ _ _ _ => targets.map Subtype.val
/-- The input tree of the first call of a recursive history. -/
def RawCallHistory.inputTree {n : ℕ} (h : RawCallHistory n) : CayleyTreeOn h.vertices :=
  match h with
  | .mk _ _ _ _ first _ => first.input
/-- Validity of all first calls, inherited target orders and recursive inputs. A child exists
precisely on a detached block containing a target and uses that block's recorded tree. -/
def RawCallHistory.Valid {n : ℕ} : RawCallHistory n → Prop :=
  RawCallHistory.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Option Prop)
    (fun _ targets x s first children children_valid =>
      targets.head? = some x ∧ first.Valid ∧ ∀ j : Fin s.q,
        match children j, children_valid j with
        | none, _ => ∀ t ∈ targets, t.1 ∉ (s.blocks j.castSucc).vertices
        | some child, some child_valid =>
            child.vertices = (s.blocks j.castSucc).vertices ∧
            child.targets = (targets.map Subtype.val).filter
              (fun t => t ∈ (s.blocks j.castSucc).vertices) ∧
            HEq child.inputTree (first.blocks.trees j.castSucc) ∧ child_valid
        | _, _ => False)
    Option.none (fun _ valid => some valid)
/-- Validity for an explicit first call and its list of detached children. -/
@[simp] theorem RawCallHistory.valid_mk {n : ℕ} {V : Finset (Fin n)} {x : V}
    (targets : List V) (s : OrderedBlockShape V x) (first : FirstCallHistory s)
    (children : Fin s.q → Option (RawCallHistory n)) :
    (RawCallHistory.mk V targets x s first children).Valid ↔
      targets.head? = some x ∧ first.Valid ∧ ∀ j : Fin s.q,
        match children j with
        | none => ∀ t ∈ targets, t.1 ∉ (s.blocks j.castSucc).vertices
        | some child =>
            child.vertices = (s.blocks j.castSucc).vertices ∧
            child.targets = (targets.map Subtype.val).filter
              (fun t => t ∈ (s.blocks j.castSucc).vertices) ∧
            HEq child.inputTree (first.blocks.trees j.castSucc) ∧ child.Valid := by
  change (_ ∧ _ ∧ _) ↔ _
  refine and_congr_right (fun _ => and_congr_right (fun _ => forall_congr' fun j => ?_))
  dsimp only
  cases children j <;> rfl
/-- A graph and its output root, without yet bundling the proved tree property. -/
structure RawRootedOutput (n : ℕ) where
  /-- Assembled graph. -/ graph : SimpleGraph (Fin n)
  /-- First block root. -/ root : Fin n
/-- Rooted outputs carry the discrete σ-algebra. -/
instance instMeasurableSpaceRawRootedOutput (n : ℕ) : MeasurableSpace (RawRootedOutput n) := ⊤
/-- All sets of rooted outputs are measurable. -/
instance instDiscreteMeasurableSpaceRawRootedOutput (n : ℕ) :
    DiscreteMeasurableSpace (RawRootedOutput n) := ⟨fun _ => trivial⟩
/-- Join transformed blocks by the chain of their output roots. The terminal root is `x`. -/
private def assembleRawOutput {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (first : FirstCallHistory s)
    (outputs : Fin s.q → Option (RawRootedOutput n)) : RawRootedOutput n :=
  let block : Fin (s.q + 1) → RawRootedOutput n :=
    Fin.lastCases ⟨(first.blocks.trees (Fin.last s.q)).1.spanningCoe, x.1⟩
      (fun j => (outputs j).getD ⟨(first.blocks.trees j.castSucc).1.spanningCoe,
        (first.blocks.detachedRoot j).1⟩)
  { graph := SimpleGraph.fromRel fun u v =>
      (∃ j, (block j).graph.Adj u v) ∨
      ∃ j : Fin s.q, u = (block j.castSucc).root ∧ v = (block j.succ).root
    root := (block 0).root }
/-- Assemble recursive output blocks, joining every block at its output root. Outside valid
histories the same assembly is defined, with no tree or root-support guarantee. -/
@[no_expose]
def rawOutput {n : ℕ} : RawCallHistory n → RawRootedOutput n :=
  RawCallHistory.rec (motive_1 := fun _ => RawRootedOutput n)
    (motive_2 := fun _ => Option (RawRootedOutput n))
    (fun _ _ _ s first _ outputs => assembleRawOutput s first outputs)
    Option.none (fun _ output => some output)
/-- Output assembly for an explicit first call. A child supplies its whole rooted output. -/
@[simp] theorem rawOutput_mk {n : ℕ} {V : Finset (Fin n)} {x : V}
    (targets : List V) (s : OrderedBlockShape V x) (first : FirstCallHistory s)
    (children : Fin s.q → Option (RawCallHistory n)) :
    rawOutput (.mk V targets x s first children) =
      let block : Fin (s.q + 1) → RawRootedOutput n :=
        Fin.lastCases ⟨(first.blocks.trees (Fin.last s.q)).1.spanningCoe, x.1⟩
          (fun j => ((children j).map rawOutput).getD
            ⟨(first.blocks.trees j.castSucc).1.spanningCoe, (first.blocks.detachedRoot j).1⟩)
      { graph := SimpleGraph.fromRel fun u v =>
          (∃ j, (block j).graph.Adj u v) ∨
          ∃ j : Fin s.q, u = (block j.castSucc).root ∧ v = (block j.succ).root
        root := (block 0).root } := by
  change assembleRawOutput s first _ =
    assembleRawOutput s first (fun j => (children j).map rawOutput)
  congr 1
  funext j
  cases children j <;> rfl

private theorem rawOutput_spec {n : ℕ} :
    ∀ h : RawCallHistory n, h.Valid →
      (((rawOutput h).graph.comap (fun v : h.vertices => v.1)).IsTree ∧
        (rawOutput h).root ∈ h.vertices) ∧
      (rawOutput h).graph.support ⊆ (h.vertices : Set (Fin n)) := by
  let P (h : RawCallHistory n) := h.Valid →
    (((rawOutput h).graph.comap (fun v : h.vertices => v.1)).IsTree ∧
      (rawOutput h).root ∈ h.vertices) ∧
    (rawOutput h).graph.support ⊆ (h.vertices : Set (Fin n))
  change ∀ h, P h
  refine RawCallHistory.rec (motive_1 := P)
    (motive_2 := fun o => ∀ h : RawCallHistory n, o = some h → P h) ?_ ?_ ?_
  · intro V targets x s first children ih hh
    change (RawCallHistory.mk V targets x s first children).Valid at hh
    rw [RawCallHistory.valid_mk] at hh
    let block : Fin (s.q + 1) → RawRootedOutput n :=
      Fin.lastCases ⟨(first.blocks.trees (Fin.last s.q)).1.spanningCoe, x.1⟩
        (fun j => ((children j).map rawOutput).getD
          ⟨(first.blocks.trees j.castSucc).1.spanningCoe, (first.blocks.detachedRoot j).1⟩)
    let G := SimpleGraph.fromRel fun u v =>
      (∃ j, (block j).graph.Adj u v) ∨
      ∃ j : Fin s.q, u = (block j.castSucc).root ∧ v = (block j.succ).root
    have hdata (j : Fin (s.q + 1)) :
        ((block j).graph.induce ((s.blocks j).vertices : Set (Fin n))).IsTree ∧
        (block j).root ∈ (s.blocks j).vertices ∧
        (block j).graph.support ⊆ ((s.blocks j).vertices : Set (Fin n)) := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [block, Fin.lastCases_last]
        exact CayleyCutComparisonAux.spanningBlockData _ (first.blocks.trees _).1
          (first.blocks.trees _).2 ⟨x.val, s.terminal_mem⟩
      · have hv := hh.2.2 i
        simp only [block, Fin.lastCases_castSucc]
        cases hi : children i with
        | none =>
          simp only [Option.map_none, Option.getD_none]
          exact CayleyCutComparisonAux.spanningBlockData _ (first.blocks.trees _).1
            (first.blocks.trees _).2 (first.blocks.detachedRoot i)
        | some h =>
          rw [hi] at hv
          change h.vertices = (s.blocks i.castSucc).vertices ∧ _ ∧ _ ∧ h.Valid at hv
          rcases ih i h hi hv.2.2.2 with ⟨⟨ht, hr⟩, hs⟩
          simp only [Option.map_some, Option.getD_some]
          rw [← hv.1]
          exact ⟨ht, hr, hs⟩
    have hm (j : Fin (s.q + 1)) : (block j).root ∈ V :=
      (s.cover _).mpr ⟨j, (hdata j).2.1⟩
    have hs (j : Fin (s.q + 1)) :
        (block j).graph.support ⊆ ((s.blocks j).vertices : Set (Fin n)) :=
      (hdata j).2.2
    have hb (j : Fin (s.q + 1)) (u v : Fin n) (h : (block j).graph.Adj u v) : u ∈ V :=
      (s.cover u).mpr ⟨j, hs j h.mem_support_left⟩
    have he (u v : Fin n) (h : G.Adj u v) : u ∈ V := by
      rcases (SimpleGraph.fromRel_adj _ _ _).mp h with
        ⟨_, (⟨j, hj⟩ | ⟨j, rfl, _⟩) | (⟨j, hj⟩ | ⟨j, _, rfl⟩)⟩
      · exact hb j u v hj
      · exact hm j.castSucc
      · exact hb j u v hj.symm
      · exact hm j.succ
    have ht : (G.comap (fun v : V => v.1)).IsTree :=
      CayleyCutComparisonAux.orderedAssembly_isTreeOn V (fun j => (s.blocks j).vertices)
        (fun j => (block j).graph) (fun j => (block j.castSucc).root)
        (fun j => (block j.succ).root) (block (Fin.last s.q)).root s.cover s.disjoint
        hs (fun j => (hdata j).1) (fun j => (hdata j.castSucc).2.1)
        (fun j => ⟨j.succ, le_rfl, (hdata j.succ).2.1⟩) (hdata (Fin.last s.q)).2.1
    change (((rawOutput (.mk V targets x s first children)).graph.comap
      (fun v : V => v.1)).IsTree ∧ (rawOutput (.mk V targets x s first children)).root ∈ V) ∧
      (rawOutput (.mk V targets x s first children)).graph.support ⊆ (V : Set (Fin n))
    rw [rawOutput_mk]
    exact ⟨⟨ht, hm 0⟩, fun u hu => let ⟨v, h⟩ := G.mem_support.mp hu; he u v h⟩
  · intro h hh
    cases hh
  · intro h ih child hh
    cases hh
    exact ih

/-- The output graph is a tree on its history's block and its root lies in that block. -/
theorem rawOutput_isTree {n : ℕ} (h : RawCallHistory n) (hh : h.Valid) :
    ((rawOutput h).graph.comap (fun v : h.vertices => v.1)).IsTree ∧
      (rawOutput h).root ∈ h.vertices := by
  exact (rawOutput_spec h hh).1

/-- Every output edge of a valid history stays in the history's block. -/
theorem rawOutput_adj_mem {n : ℕ} {h : RawCallHistory n} (hh : h.Valid) {u v : Fin n}
    (hadj : (rawOutput h).graph.Adj u v) : u ∈ h.vertices ∧ v ∈ h.vertices := by
  exact ⟨(rawOutput_spec h hh).2 hadj.mem_support_left,
    (rawOutput_spec h hh).2 hadj.mem_support_right⟩

/-- The graph-distance matrix on root and targets. Mathlib gives distance zero to disconnected
vertices. The rooted law uses the matrix on a connected output. -/
def markedDistanceMatrix {n k : ℕ} (G : SimpleGraph (Fin n))
    (root : Fin n) (targets : Fin k → Fin n) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ :=
  let points : Fin (k + 1) → Fin n := Fin.cons root targets
  fun i j => G.dist (points i) (points j)

/-- Root, output graph and marked matrix as one joint observation. Repeated targets automatically
repeat matrix rows and columns. Their first occurrences drive the recursion. -/
def rawMarkedOutput {n k : ℕ} (targets : Fin k → Fin n) (h : RawCallHistory n) :
    RawRootedOutput n × Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ :=
  let o := rawOutput h
  (o, markedDistanceMatrix o.graph o.root targets)

/-- The recursion's target list, retaining first occurrences in their original order. -/
def canonicalTargets {n k : ℕ} (targets : Fin k → Fin n) : List (Fin n) :=
  (List.ofFn targets).eraseDups

/-- The product of all first-call weights in a recursive history. -/
def rawProcessWeight {n : ℕ} : RawCallHistory n → ℝ≥0∞ :=
  RawCallHistory.rec (motive_1 := fun _ => ℝ≥0∞)
    (motive_2 := fun _ => Option ℝ≥0∞)
    (fun _ _ _ s _first _ weights =>
      firstCallWeight s * ∏ j : Fin s.q, (weights j).elim 1 id)
    Option.none (fun _ weight => some weight)

/-- Process weight for an explicit first call, with factor one for each absent child. -/
@[simp] theorem rawProcessWeight_mk {n : ℕ} {V : Finset (Fin n)} {x : V}
    (targets : List V) (s : OrderedBlockShape V x) (first : FirstCallHistory s)
    (children : Fin s.q → Option (RawCallHistory n)) :
    rawProcessWeight (.mk V targets x s first children) =
      firstCallWeight s * ∏ j : Fin s.q, ((children j).map rawProcessWeight).getD 1 := by
  change _ * (∏ j, _) = _ * (∏ j, _)
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  dsimp only
  cases children j <;> rfl

open scoped Classical in
/-- The mass of a recursive history under a uniform unrooted input on its ambient block. -/
def rawHistoryMass {n : ℕ} (h : RawCallHistory n) : ℝ≥0∞ :=
  if h.Valid then
    (Nat.card (CayleyTreeOn h.vertices) : ℝ≥0∞)⁻¹ * rawProcessWeight h
  else 0

open scoped Classical in
/-- Mass of a joint output atom, summed over all full-size inputs and histories with the indicated
first-occurrence target list. For an empty target list the raw mass is zero. -/
def rawOutputMass {n k : ℕ} (targets : Fin k → Fin n)
    (o : RawRootedOutput n × Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) : ℝ≥0∞ :=
  ∑' h : RawCallHistory n,
    if h.vertices = Finset.univ ∧ h.targets = canonicalTargets targets ∧
        rawMarkedOutput targets h = o then rawHistoryMass h else 0

open scoped Classical in
/-- The same observation from a fresh uniform Cayley tree and independent uniform root. -/
def freshOutputMass {n k : ℕ} (targets : Fin k → Fin n)
    (o : RawRootedOutput n × Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) : ℝ≥0∞ :=
  ∑' z : LabelledTree n × Fin n,
    if (⟨z.1.1, z.2⟩, markedDistanceMatrix z.1.1 z.2 targets) = o then
      (Nat.card (LabelledTree n × Fin n) : ℝ≥0∞)⁻¹ else 0

end

end BGW.Fragmentation
