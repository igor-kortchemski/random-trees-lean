/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
public import BGW.Spine.CondensationTree
public import BGW.Spine.Construction
public import BGW.Spine.FiniteGeneration
public import BGW.Spine.SizeBias
public import BGW.Spine.OneEnded
public import Mathlib.Data.ENat.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Topology.Instances.ENat
import BGW.Spine.CondensationDepthAuxCore
public import BGW.Spine.CondensationDepthAuxDFS
import all BGW.Spine.CondensationDepthAuxDFS
import BGW.Spine.CondensationDepthAuxProbability
import Mathlib.Data.List.Infix

/-!
# Maximum-degree depth through the condensation tree

The first depth-first maximum of a large non-generic conditioned Bienaymé tree is identified with
the terminal vertex of its condensation spine. The limiting depth has zero-based geometric atoms.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal
open BGW
open BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)

namespace BGW.Spine

/-- Discrete measurable structure used for address-valued DFS measurability proofs. -/
local instance : MeasurableSpace Address := ⊤

open CondensationDepthAux

/-- A present infinite-degree vertex, the terminal vertex on a condensation spine. -/
def IsTerminalSpineVertex (T : Extended.Tree) (u : Address) : Prop :=
  Extended.Present T u ∧ T.val u = ⊤

/-- Select the unique terminal spine vertex; return the root if absent or nonunique. -/
def terminalSpineVertex (T : Extended.Tree) : Address := by
  classical
  exact if h : ∃! u, IsTerminalSpineVertex T u then Classical.choose h.exists else []

/-- Zero-based depth of the selected terminal spine vertex. Depth zero is both a genuine terminal
root and the root-selector fallback when no unique terminal vertex exists. Under
`∃! u, IsTerminalSpineVertex T u`, it is the selected unique terminal's depth. -/
def terminalSpineDepth (T : Extended.Tree) : ℕ := (terminalSpineVertex T).length

/-- Constructed terminal address is indeed the present infinite-degree vertex. -/
theorem isTerminalSpineVertex_condensationTree (z : CondensationInput) :
    IsTerminalSpineVertex (condensationTree z) (condensationSpineAddress z z.depth) := by
  constructor
  · exact present_condensationSpineAddress z z.depth le_rfl
  · have h := degree_condensationSpineAddress z z.depth le_rfl
    simpa [Extended.degree] using h

/-- The terminal selector returns the constructed terminal spine address. -/
theorem terminalSpineVertex_condensationTree (z : CondensationInput) :
    terminalSpineVertex (condensationTree z) = condensationSpineAddress z z.depth := by
  classical
  have hunique : ∃! u, IsTerminalSpineVertex (condensationTree z) u :=
    ⟨condensationSpineAddress z z.depth, isTerminalSpineVertex_condensationTree z,
      fun u hu => eq_condensation_terminal_of_isTerminal z u hu⟩
  simp only [terminalSpineVertex, hunique, dite_true]
  exact eq_condensation_terminal_of_isTerminal z _ (Classical.choose_spec hunique.exists)

/-- The constructed terminal depth is exactly the input's zero-based spine depth. -/
theorem terminalSpineDepth_condensationTree (z : CondensationInput) :
    terminalSpineDepth (condensationTree z) = z.depth := by
  rw [terminalSpineDepth, terminalSpineVertex_condensationTree,
    length_condensationSpineAddress]


private theorem measurable_extendedOffspring (u : Address) :
    Measurable (fun T : Extended.Tree => T.val u) :=
  (measurable_pi_apply u).comp measurable_subtype_coe

private theorem measurableSet_extendedPresent (u : Address) :
    MeasurableSet {T : Extended.Tree | Extended.Present T u} := by
  induction u with
  | nil => simp
  | cons j u ih =>
      have hc : Measurable (fun T : Extended.Tree => Extended.child T j) :=
        Measurable.subtype_mk (Measurable.of_eval fun v =>
          measurable_extendedOffspring (j :: v))
      have hj : MeasurableSet {T : Extended.Tree | 1 ≤ j ∧ (j : ℕ∞) ≤ T.val []} :=
        ((Set.to_countable {d : ℕ∞ | 1 ≤ j ∧ (j : ℕ∞) ≤ d}).measurableSet).preimage
          (measurable_extendedOffspring [])
      rw [show {T : Extended.Tree | Extended.Present T (j :: u)} =
          {T : Extended.Tree | 1 ≤ j ∧ (j : ℕ∞) ≤ T.val []} ∩
            (fun T : Extended.Tree => Extended.child T j) ⁻¹'
              {T : Extended.Tree | Extended.Present T u} by
        ext T
        change Extended.Present T (j :: u) ↔ _
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
        simpa only [Extended.degree, and_assoc] using Extended.present_cons T j u]
      exact hj.inter (ih.preimage hc)

private theorem measurableSet_isTerminalSpineVertex (u : Address) :
    MeasurableSet {T : Extended.Tree | IsTerminalSpineVertex T u} := by
  exact (measurableSet_extendedPresent u).inter
    ((measurableSet_singleton (⊤ : ℕ∞)).preimage
      (measurable_extendedOffspring u))

private theorem measurableSet_existsUnique_terminalSpineVertex :
    MeasurableSet {T : Extended.Tree | ∃! u, IsTerminalSpineVertex T u} := by
  have hset : {T : Extended.Tree | ∃! u, IsTerminalSpineVertex T u} =
      ⋃ u, {T : Extended.Tree | IsTerminalSpineVertex T u} ∩
        ⋂ v, {T : Extended.Tree | IsTerminalSpineVertex T v → v = u} := by
    ext T
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨u, hu, huniq⟩
      exact ⟨u, hu, fun v hv => huniq v hv⟩
    · rintro ⟨u, hu, huniq⟩
      exact ⟨u, hu, huniq⟩
  rw [hset]
  apply MeasurableSet.iUnion
  intro u
  apply (measurableSet_isTerminalSpineVertex u).inter
  apply MeasurableSet.iInter
  intro v
  by_cases hv : v = u
  · subst v
    have hsetv : {T : Extended.Tree | IsTerminalSpineVertex T u → u = u} = Set.univ := by
      ext T
      simp
    rw [hsetv]
    exact MeasurableSet.univ
  · have hsetv : {T : Extended.Tree | IsTerminalSpineVertex T v → v = u} =
        {T : Extended.Tree | IsTerminalSpineVertex T v}ᶜ := by
      ext T
      simp [hv]
    rw [hsetv]
    exact (measurableSet_isTerminalSpineVertex v).compl

private theorem measurableSet_terminalSpineDepth_eq_aux (i : ℕ) :
    MeasurableSet {T : Extended.Tree | terminalSpineDepth T = i} := by
  classical
  let U : Set Extended.Tree := {T | ∃! u, IsTerminalSpineVertex T u}
  have hset : {T : Extended.Tree | terminalSpineDepth T = i} =
      (U ∩ ⋃ u : Address, {T | u.length = i ∧ IsTerminalSpineVertex T u}) ∪
        (Uᶜ ∩ if i = 0 then Set.univ else ∅) := by
    ext T
    by_cases hT : ∃! u, IsTerminalSpineVertex T u
    · have hchoose : IsTerminalSpineVertex T (Classical.choose hT.exists) :=
        Classical.choose_spec hT.exists
      have hvertex : terminalSpineVertex T = Classical.choose hT.exists := by
        simp only [terminalSpineVertex, hT, dite_true]
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, U, hT,
        true_and, Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
      rw [terminalSpineDepth, hvertex]
      constructor
      · intro hi
        exact ⟨Classical.choose hT.exists, hi, hchoose⟩
      · rintro ⟨u, hlen, hu⟩
        rw [← hT.unique hu hchoose]
        exact hlen
    · have hvertex : terminalSpineVertex T = [] := by
        simp only [terminalSpineVertex, hT, dite_false]
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, U, hT,
        false_and, Set.mem_compl_iff, not_false_eq_true, true_and, false_or]
      rw [terminalSpineDepth, hvertex, List.length_nil]
      by_cases hi : i = 0 <;> simp [hi, eq_comm]
  rw [hset]
  apply MeasurableSet.union
  · apply measurableSet_existsUnique_terminalSpineVertex.inter
    apply MeasurableSet.iUnion
    intro u
    exact (MeasurableSet.const (u.length = i)).inter (measurableSet_isTerminalSpineVertex u)
  · apply measurableSet_existsUnique_terminalSpineVertex.compl.inter
    split_ifs <;> simp

/-- Terminal-depth fibers are measurable, supplying the preimage required by `Measure.map`. -/
theorem measurableSet_terminalSpineDepth_eq (i : ℕ) :
    MeasurableSet {T : Extended.Tree | terminalSpineDepth T = i} := by
  exact measurableSet_terminalSpineDepth_eq_aux i

private theorem measurable_dfsNext_ascend (v : Address) :
    Measurable (fun T : Extended.Tree => dfsNext.ascend T v) := by
  induction v with
  | nil => simp [dfsNext.ascend]
  | cons j v ih =>
      have hs : MeasurableSet {T : Extended.Tree |
          ((j + 1 : ℕ) : ℕ∞) ≤ T.val v.reverse} :=
        ((Set.to_countable {d : ℕ∞ | ((j + 1 : ℕ) : ℕ∞) ≤ d}).measurableSet).preimage
          (measurable_extendedOffspring v.reverse)
      simpa only [dfsNext.ascend] using
        Measurable.ite hs (measurable_const : Measurable
          (fun _ : Extended.Tree => v.reverse ++ [j + 1])) ih

private theorem measurable_dfsNext (u : Address) :
    Measurable (fun T : Extended.Tree => dfsNext T u) := by
  have hs : MeasurableSet {T : Extended.Tree | T.val u ≠ 0} :=
    ((measurableSet_singleton (0 : ℕ∞)).preimage
      (measurable_extendedOffspring u)).compl
  simpa only [dfsNext] using
    Measurable.ite hs measurable_const (measurable_dfsNext_ascend u.reverse)

private theorem measurable_dfsAddress (k : ℕ) :
    Measurable (fun T : Extended.Tree => dfsAddress T k) := by
  classical
  induction k using Nat.twoStepInduction with
  | zero => simp [dfsAddress]
  | one => simpa only [dfsAddress] using measurable_dfsNext []
  | more k ih0 ih1 =>
      have hnext : Measurable (fun p : Extended.Tree × Address => dfsNext p.1 p.2) :=
        measurable_from_prod_countable_left fun u => measurable_dfsNext u
      have hcomp : Measurable (fun T : Extended.Tree => dfsNext T (dfsAddress T (k + 1))) :=
        hnext.comp (measurable_id.prodMk ih1)
      have ht : Measurable (fun T : Extended.Tree =>
          if dfsAddress T (k + 1) = [] then [] else dfsNext T (dfsAddress T (k + 1))) :=
        Measurable.ite ((measurableSet_singleton ([] : Address)).preimage ih1)
          measurable_const hcomp
      simpa only [dfsAddress] using ht


/-- Finite bounded event: the first DFS maximum occurs by `K` at depth `i`. -/
def boundedFirstMaxDepthEvent (K i : ℕ) : Set PlaneTree :=
  {t | firstMaxIndex t.degrees ≤ K ∧ PlaneTree.maxDegreeDepth t = i}

/-- Bounded event: an infinite-degree DFS vertex occurs by `K` at depth `i`. This uses only
the bounded window; global existence and uniqueness of the terminal vertex are not required. -/
def boundedTerminalDepthEvent (K i : ℕ) : Set Extended.Tree :=
  {T | ∃ k ≤ K, T.val (dfsAddress T k) = ⊤ ∧ (dfsAddress T k).length = i}

private theorem measurable_dfsAddress_eval (k : ℕ) :
    Measurable (fun T : Extended.Tree => T.val (dfsAddress T k)) := by
  have heval : Measurable (fun p : Extended.Tree × Address => p.1.val p.2) :=
    measurable_from_prod_countable_left fun u => measurable_extendedOffspring u
  exact heval.comp (measurable_id.prodMk (measurable_dfsAddress k))

/-- The bounded terminal event depends on finitely many offspring coordinates. -/
theorem measurableSet_boundedTerminalDepthEvent (K i : ℕ) :
    MeasurableSet (boundedTerminalDepthEvent K i) := by
  have hset : boundedTerminalDepthEvent K i = ⋃ k ∈ Finset.range (K + 1),
      {T : Extended.Tree | T.val (dfsAddress T k) = ⊤ ∧ (dfsAddress T k).length = i} := by
    ext T
    simp [boundedTerminalDepthEvent, and_left_comm]
  rw [hset]
  apply MeasurableSet.biUnion (Finset.range (K + 1)).countable_toSet
  intro k hk
  exact ((measurableSet_singleton (⊤ : ℕ∞)).preimage (measurable_dfsAddress_eval k)).inter
    ((MeasurableSet.of_discrete : MeasurableSet {u : Address | u.length = i}).preimage
      (measurable_dfsAddress k))

private theorem extended_present_append_depth (T : Extended.Tree) (u v : Address) :
    Extended.Present T (u ++ v) ↔
      Extended.Present T u ∧ Extended.Present (Extended.subtree T u) v := by
  induction u generalizing T with
  | nil => simp only [List.nil_append, Extended.present_nil, true_and]; rfl
  | cons j u ih =>
      rw [List.cons_append, Extended.present_cons, Extended.present_cons, ih]
      simp only [and_assoc]
      rfl

private theorem extended_present_append_single_depth (T : Extended.Tree) (u : Address) (j : ℕ) :
    Extended.Present T (u ++ [j]) ↔ Extended.Present T u ∧ 1 ≤ j ∧
      (j : ℕ∞) ≤ Extended.degree (Extended.subtree T u) := by
  rw [extended_present_append_depth, Extended.present_cons]
  simp

private theorem present_dfsNext_ascend (T : Extended.Tree) :
    ∀ v : Address, Extended.Present T v.reverse →
      Extended.Present T (dfsNext.ascend T v)
  | [] => by simp [dfsNext.ascend]
  | j :: v => by
      intro hp
      have hparent : Extended.Present T v.reverse := by
        have hp' : Extended.Present T (v.reverse ++ [j]) := by simpa using hp
        exact ((extended_present_append_single_depth T v.reverse j).mp hp').1
      rw [dfsNext.ascend]
      split_ifs with hj
      · apply (extended_present_append_single_depth T v.reverse (j + 1)).mpr
        exact ⟨hparent, by omega, by simpa [Extended.degree] using hj⟩
      · exact present_dfsNext_ascend T v hparent

private theorem present_dfsNext (T : Extended.Tree) (u : Address)
    (hu : Extended.Present T u) : Extended.Present T (dfsNext T u) := by
  rw [dfsNext]
  split_ifs with h
  · apply (extended_present_append_single_depth T u 1).mpr
    refine ⟨hu, le_rfl, ?_⟩
    change (1 : ℕ∞) ≤ T.val (u ++ [])
    simpa using (Order.one_le_iff_ne_zero.mpr h)
  · apply present_dfsNext_ascend
    simpa using hu

private theorem present_dfsAddress (T : Extended.Tree) (k : ℕ) :
    Extended.Present T (dfsAddress T k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [dfsAddress]
  | one => simpa only [dfsAddress] using present_dfsNext T [] (Extended.present_nil T)
  | more k ih0 ih1 =>
      rw [dfsAddress]
      split_ifs with h
      · exact Extended.present_nil T
      · exact present_dfsNext T _ ih1

private theorem dfsAddress_eq_of_firstDfsIndexOf_eq_some {T : Extended.Tree} {u : Address}
    {k : ℕ} (hk : firstDfsIndexOf T u = some k) : dfsAddress T k = u := by
  classical
  by_cases h : ∃ j, dfsAddress T j = u
  · simp only [firstDfsIndexOf, h, dite_true, Option.some.injEq] at hk
    subst k
    exact Nat.find_spec h
  · simp [firstDfsIndexOf, h] at hk

/-- On a constructed tree, the bounded infinite-degree event is precisely the bounded visit
of the terminal spine vertex at the input depth. -/
theorem mem_boundedTerminalDepthEvent_condensationTree (z : CondensationInput) (K i : ℕ) :
    condensationTree z ∈ boundedTerminalDepthEvent K i ↔
      (∃ k ≤ K, firstDfsIndexOf (condensationTree z)
        (condensationSpineAddress z z.depth) = some k) ∧ z.depth = i := by
  classical
  constructor
  · rintro ⟨k, hk, htop, hlen⟩
    have hterminal : IsTerminalSpineVertex (condensationTree z)
        (dfsAddress (condensationTree z) k) :=
      ⟨present_dfsAddress _ _, htop⟩
    have haddr : dfsAddress (condensationTree z) k = condensationSpineAddress z z.depth :=
      eq_condensation_terminal_of_isTerminal z _ hterminal
    let h : ∃ j, dfsAddress (condensationTree z) j = condensationSpineAddress z z.depth :=
      ⟨k, haddr⟩
    have hsome : firstDfsIndexOf (condensationTree z) (condensationSpineAddress z z.depth) =
        some (Nat.find h) := by simp [firstDfsIndexOf, h]
    refine ⟨⟨Nat.find h, (Nat.find_le haddr).trans hk, hsome⟩, ?_⟩
    rw [← length_condensationSpineAddress z z.depth, ← haddr]
    exact hlen
  · rintro ⟨⟨k, hk, hfirst⟩, rfl⟩
    have hj := dfsAddress_eq_of_firstDfsIndexOf_eq_some hfirst
    have htop : (condensationTree z).val (dfsAddress (condensationTree z) k) = ⊤ := by
      rw [hj]
      exact (isTerminalSpineVertex_condensationTree z).2
    have hlen : (dfsAddress (condensationTree z) k).length = z.depth := by
      rw [hj, length_condensationSpineAddress]
    exact ⟨k, hk, htop, hlen⟩

/-- The terminal depth of the condensation tree has the zero-based geometric atoms. Its proof uses
`measurableSet_terminalSpineDepth_eq` to identify the `Measure.map` preimage mass. -/
theorem condensationTerminalSpineDepthLaw_apply (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1) (i : ℕ) :
    (condensationLaw μ hm0 hmfin m hm hm1).real
      {T | terminalSpineDepth T = i} = (1 - m) * m ^ i := by
  rw [measureReal_def, condensationLaw_apply μ hm0 hmfin m hm hm1 _
    (measurableSet_terminalSpineDepth_eq i)]
  have hpre : (fun z : ℕ × (ℕ → SpineStep) × (ℕ → ℕ → LocallyFinite.Tree) ×
      (ℕ → LocallyFinite.Tree) => condensationTree ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩) ⁻¹'
      {T | terminalSpineDepth T = i} = Prod.fst ⁻¹' {i} := by
    ext z
    simp [terminalSpineDepth_condensationTree]
  rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton i),
    condensationInputLaw, Measure.map_fst_prod]
  simp only [measure_univ, one_smul, spineDepthLaw_apply]
  exact ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hm1.le) (pow_nonneg hm i))


private def dfsReadSet (T : Extended.Tree) (J : ℕ) : Finset Address :=
  (Finset.range (J + 1)).biUnion fun k =>
    insert (dfsAddress T k) (dfsAddress T k).inits.toFinset

private theorem dfsReadSet_prefix_closed {T : Extended.Tree} {J : ℕ} {u v : Address}
    (hu : u ∈ dfsReadSet T J) (hv : v <+: u) : v ∈ dfsReadSet T J := by
  classical
  rcases Finset.mem_biUnion.mp hu with ⟨k, hk, hu⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨k, hk, ?_⟩
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact Finset.mem_insert.mpr (Or.inr (List.mem_toFinset.mpr ((List.mem_inits _ _).mpr hv)))
  · apply Finset.mem_insert.mpr
    right
    apply List.mem_toFinset.mpr
    apply (List.mem_inits _ _).mpr
    exact hv.trans ((List.mem_inits _ _).mp (List.mem_toFinset.mp hu))

private theorem dfsReadSet_self {T : Extended.Tree} {J : ℕ} (k : ℕ) (hk : k ≤ J) :
    dfsAddress T k ∈ dfsReadSet T J := by
  classical
  apply Finset.mem_biUnion.mpr
  exact ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_insert_self _ _⟩

private def dfsCap (T : Extended.Tree) (B : ℕ) (u : Address) : ℕ :=
  if T.val u = ⊤ then B else (T.val u).toNat

private theorem capped_exact_of_ne_top (T S : Extended.Tree) (A : Finset Address) (B : ℕ)
    {u : Address} (hu : u ∈ A) (hfin : T.val u ≠ ⊤)
    (hc : S ∈ Extended.cappedCylinder A T.val (dfsCap T B)) : S.val u = T.val u := by
  have hm := hc u hu
  have hright : min (T.val u) ((dfsCap T B u : ℕ∞) + 1) = T.val u := by
    simp only [dfsCap, hfin, ite_false, ENat.natCast_toNat hfin]
    apply min_eq_left
    exact le_add_of_nonneg_right (by positivity)
  rw [hright] at hm
  rcases le_total (S.val u) ((dfsCap T B u : ℕ∞) + 1) with hle | hle
  · rw [min_eq_left hle] at hm
    exact hm
  · rw [min_eq_right hle] at hm
    have hlt : T.val u < (dfsCap T B u : ℕ∞) + 1 := by
      simp only [dfsCap, hfin, ite_false, ENat.natCast_toNat hfin]
      exact (ENat.lt_add_one_iff' hfin).mpr le_rfl
    rw [hm] at hlt
    exact (lt_irrefl _ hlt).elim

private theorem capped_gt_of_top (T S : Extended.Tree) (A : Finset Address) (B : ℕ)
    {u : Address} (hu : u ∈ A) (htop : T.val u = ⊤)
    (hc : S ∈ Extended.cappedCylinder A T.val (dfsCap T B)) : (B : ℕ∞) < S.val u := by
  have hm := hc u hu
  simp only [dfsCap, htop, ite_true, min_eq_right le_top] at hm
  by_contra hn
  have hle : S.val u ≤ (B : ℕ∞) := le_of_not_gt hn
  have hle' : S.val u ≤ (B : ℕ∞) + 1 := hle.trans (by exact_mod_cast Nat.le_succ B)
  rw [min_eq_left hle'] at hm
  rw [hm] at hle
  have : (B + 1 : ℕ) ≤ B := by exact_mod_cast hle
  omega

private theorem dfsNext_ascend_congr (T S : Extended.Tree) (A : Finset Address) (B : ℕ)
    (hc : S ∈ Extended.cappedCylinder A T.val (dfsCap T B))
    (hclosed : ∀ {u v : Address}, u ∈ A → v <+: u → v ∈ A)
    (hB : ∀ u ∈ A, ∀ j ∈ u, (j : ℕ∞) ≤ (B : ℕ∞)) : ∀ u : Address, u ∈ A →
      dfsNext.ascend T u.reverse = dfsNext.ascend S u.reverse := by
  intro u hu
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton v j ih =>
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        dfsNext.ascend, dfsNext.ascend]
      simp only [List.reverse_reverse]
      have hv : v ∈ A := hclosed hu (v.prefix_append [j])
      have hbranch :
          (((j + 1 : ℕ) : ℕ∞) ≤ T.val v) ↔ (((j + 1 : ℕ) : ℕ∞) ≤ S.val v) := by
        by_cases ht : T.val v = ⊤
        · have hgt := capped_gt_of_top T S A B hv ht hc
          have hj := hB (v ++ [j]) hu j (by simp)
          constructor
          · intro _
            have hlt : (j : ℕ∞) < S.val v := hj.trans_lt hgt
            cases hSv : S.val v using ENat.recTopCoe with
            | top => exact le_top
            | coe n =>
                rw [hSv] at hlt
                have hjn : j < n := by exact_mod_cast hlt
                exact_mod_cast Nat.succ_le_of_lt hjn
          · intro _
            rw [ht]
            exact le_top
        · rw [capped_exact_of_ne_top T S A B hv ht hc]
      by_cases h : ((j + 1 : ℕ) : ℕ∞) ≤ T.val v
      · have hS : ((j + 1 : ℕ) : ℕ∞) ≤ S.val v := hbranch.mp h
        simp only [h, hS, ite_true]
      · have hS : ¬((j + 1 : ℕ) : ℕ∞) ≤ S.val v := fun hs => h (hbranch.mpr hs)
        simp only [h, hS, ite_false]
        exact ih hv

private theorem dfsNext_congr (T S : Extended.Tree) (A : Finset Address) (B : ℕ)
    (hc : S ∈ Extended.cappedCylinder A T.val (dfsCap T B))
    (hclosed : ∀ {u v : Address}, u ∈ A → v <+: u → v ∈ A)
    (hB : ∀ u ∈ A, ∀ j ∈ u, (j : ℕ∞) ≤ (B : ℕ∞))
    (u : Address) (hu : u ∈ A) : dfsNext T u = dfsNext S u := by
  by_cases ht : T.val u = ⊤
  · unfold dfsNext
    have hs0 : 0 < S.val u :=
      (show (0 : ℕ∞) ≤ (B : ℕ∞) by positivity).trans_lt
        (capped_gt_of_top T S A B hu ht hc)
    simp [ht, ne_of_gt hs0]
  · unfold dfsNext
    rw [capped_exact_of_ne_top T S A B hu ht hc]
    split_ifs with h
    · rfl
    · exact dfsNext_ascend_congr T S A B hc hclosed hB u hu

private theorem dfsAddress_congr (T S : Extended.Tree) (J : ℕ) (B : ℕ)
    (hc : S ∈ Extended.cappedCylinder (dfsReadSet T J) T.val (dfsCap T B))
    (hB : ∀ u ∈ dfsReadSet T J, ∀ j ∈ u, (j : ℕ∞) ≤ (B : ℕ∞)) :
    ∀ k ≤ J, dfsAddress S k = dfsAddress T k := by
  intro k hk
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one =>
      change dfsNext S [] = dfsNext T []
      exact (dfsNext_congr T S _ B hc (fun hu hv => dfsReadSet_prefix_closed hu hv) hB
        [] (dfsReadSet_self (T := T) 0 (Nat.zero_le J))).symm
  | more k ih0 ih1 =>
      simp only [dfsAddress]
      rw [ih1 (by omega)]
      split_ifs with h
      · rfl
      · exact (dfsNext_congr T S _ B hc (fun hu hv => dfsReadSet_prefix_closed hu hv) hB
          (dfsAddress T (k + 1)) (dfsReadSet_self (T := T) (k + 1) (by omega))).symm

private theorem list_le_sum {u : List ℕ} {j : ℕ} (hj : j ∈ u) : j ≤ u.sum := by
  induction u with
  | nil => simp at hj
  | cons a u ih =>
      rcases List.mem_cons.mp hj with rfl | hj
      · simp
      · exact (ih hj).trans (by simp)

private theorem dfsAddress_bound_sum (T : Extended.Tree) (J : ℕ) :
    let A := dfsReadSet T J
    let B := (Finset.range (J + 1)).sup (fun k => (T.val (dfsAddress T k)).toNat) + A.sum List.sum
    ∀ u ∈ A, ∀ j ∈ u, (j : ℕ∞) ≤ (B : ℕ∞) := by
  intro A B u hu j hj
  have hju : j ≤ u.sum := list_le_sum hj
  have huA : u.sum ≤ A.sum List.sum :=
    Finset.single_le_sum (fun (v : Address) _ => Nat.zero_le v.sum) hu
  have huB : A.sum List.sum ≤ B := by dsimp [B]; omega
  exact_mod_cast hju.trans (huA.trans huB)

private theorem exists_cappedCylinder_identify_condensationMaximum
    (z : CondensationInput) (J : ℕ) :
    ∃ (A : Finset Address) (a : Address → ℕ∞) (C : Address → ℕ) (M : ℕ),
      condensationTree z ∈ Extended.cappedCylinder A a C ∧
      (∀ t : PlaneTree, Extended.ofPlaneTree t ∈ Extended.cappedCylinder A a C →
        (∀ k ≤ J, dfsAddress (Extended.ofPlaneTree t) k = dfsAddress (condensationTree z) k) ∧
        (∀ k ≤ J, (condensationTree z).val (dfsAddress (condensationTree z) k) ≠ ⊤ →
          (Extended.ofPlaneTree t).val (dfsAddress (condensationTree z) k) =
            (condensationTree z).val (dfsAddress (condensationTree z) k))) ∧
      (∀ k ≤ J, (condensationTree z).val (dfsAddress (condensationTree z) k) ≠ ⊤ →
        (condensationTree z).val (dfsAddress (condensationTree z) k) ≤ (M : ℕ∞)) ∧
      (∀ t : PlaneTree, Extended.ofPlaneTree t ∈ Extended.cappedCylinder A a C →
        firstMaxIndex t.degrees ≤ J → M < PlaneTree.maxDegree t →
        PlaneTree.positiveAddress (PlaneTree.maxDegreeVertex t) =
          condensationSpineAddress z z.depth) := by
  classical
  let T := condensationTree z
  let A := dfsReadSet T J
  let M := (Finset.range (J + 1)).sup (fun k => (T.val (dfsAddress T k)).toNat)
  let B := M + A.sum List.sum
  refine ⟨A, T.val, dfsCap T B, M, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rfl
  · intro t ht
    have haddr := dfsAddress_congr T (Extended.ofPlaneTree t) J B ht (dfsAddress_bound_sum T J)
    refine ⟨haddr, ?_⟩
    intro k hk hfin
    exact capped_exact_of_ne_top T _ A B (dfsReadSet_self (T := T) k hk) hfin ht
  · intro k hk hfin
    rw [← ENat.natCast_toNat hfin]
    exact_mod_cast Finset.le_sup (f := fun k => (T.val (dfsAddress T k)).toNat)
      (Finset.mem_range.mpr (by omega : k < J + 1))
  · intro t ht hfirst hmax
    let r := firstMaxIndex t.degrees
    have hr : r < t.size := by
      have hm := PlaneTree.maxDegreeVertex_eq_getElem?_firstMaxIndex t
      have h := (List.getElem?_eq_some_iff.mp hm).1
      simpa only [PlaneTree.length_vertices, r] using h
    have hm := PlaneTree.maxDegreeVertex_eq_getElem?_firstMaxIndex t
    have hget : t.vertices[r]'(by simpa only [PlaneTree.length_vertices] using hr) =
        PlaneTree.maxDegreeVertex t := (List.getElem?_eq_some_iff.mp hm).2
    have haddr := dfsAddress_congr T (Extended.ofPlaneTree t) J B ht (dfsAddress_bound_sum T J)
    have hvisit : dfsAddress (Extended.ofPlaneTree t) r = dfsAddress T r := haddr r hfirst
    rw [dfsAddress_ofPlaneTree t hr, hget] at hvisit
    by_cases htop : T.val (dfsAddress T r) = ⊤
    · rw [hvisit]
      exact eq_condensation_terminal_of_isTerminal z _
        ⟨present_dfsAddress _ _, htop⟩
    · exfalso
      have hfin := capped_exact_of_ne_top T _ A B (dfsReadSet_self (T := T) r hfirst) htop ht
      have hb : T.val (dfsAddress T r) ≤ (M : ℕ∞) := by
        rw [← ENat.natCast_toNat htop]
        exact_mod_cast Finset.le_sup (f := fun k => (T.val (dfsAddress T k)).toNat)
          (Finset.mem_range.mpr (by omega : r < J + 1))
      have hval : (Extended.ofPlaneTree t).val (dfsAddress T r) = (t.maxDegree : ℕ∞) := by
        rw [← hvisit]
        change (Extended.ofTree t.toLocallyFinite).val _ = _
        rw [Extended.ofTree_offspring]
        change ((t.offspringAt
          (PlaneTree.positiveAddress (PlaneTree.maxDegreeVertex t)) : ℕ) : ℕ∞) = _
        rw [PlaneTree.offspringAt_positiveAddress]
        exact congrArg (fun d : ℕ => (d : ℕ∞)) (PlaneTree.degreeAt_maxDegreeVertex t)
      rw [← hfin, hval] at hb
      have hmax' : (M : ℕ∞) < (t.maxDegree : ℕ∞) := by exact_mod_cast hmax
      exact (not_le_of_gt hmax' hb).elim

namespace CondensationDepth

/-- DFS starts at the root. -/
@[simp] theorem dfsAddress_zero (T : Extended.Tree) : dfsAddress T 0 = [] := by
  rw [dfsAddress]

/-- DFS takes the first child of a visited vertex with positive degree. -/
theorem dfsAddress_succ_child (T : Extended.Tree) (k : ℕ)
    (hvisit : k = 0 ∨ dfsAddress T k ≠ []) (hdeg : T.val (dfsAddress T k) ≠ 0) :
    dfsAddress T (k + 1) = dfsAddress T k ++ [1] := by
  cases k with
  | zero =>
    change dfsNext T [] = [] ++ [1]
    rw [dfsAddress_zero] at hdeg
    rw [dfsNext, ite_eq_left hdeg]
  | succ k =>
    rw [show dfsAddress T (k + 1 + 1) =
      if dfsAddress T (k + 1) = [] then [] else dfsNext T (dfsAddress T (k + 1)) by rfl,
      ite_eq_right (hvisit.resolve_left (Nat.succ_ne_zero k)), dfsNext, ite_eq_left hdeg]

/-- DFS proceeds to the next sibling when the current vertex is a leaf and that sibling exists. -/
theorem dfsAddress_succ_sibling (T : Extended.Tree) (k : ℕ) (u : Address) (j : ℕ)
    (hvisit : dfsAddress T k = u ++ [j]) (hdeg : T.val (u ++ [j]) = 0)
    (hsibling : ((j + 1 : ℕ) : ℕ∞) ≤ T.val u) :
    dfsAddress T (k + 1) = u ++ [j + 1] := by
  cases k with
  | zero => simp at hvisit
  | succ k =>
    rw [show dfsAddress T (k + 1 + 1) =
      if dfsAddress T (k + 1) = [] then [] else dfsNext T (dfsAddress T (k + 1)) by rfl,
      hvisit]
    have hne : u ++ [j] ≠ [] := by simp
    have hrev : (u ++ [j]).reverse = j :: u.reverse := by simp
    rw [ite_eq_right hne, dfsNext, ite_eq_right (by simp [hdeg]), hrev, dfsNext.ascend,
      List.reverse_reverse, ite_eq_left hsibling]

/-- The first visit specifies the address at that index and excludes every earlier visit. -/
theorem firstDfsIndexOf_eq_some_iff (T : Extended.Tree) (u : Address) (k : ℕ) :
    firstDfsIndexOf T u = some k ↔
      dfsAddress T k = u ∧ ∀ j < k, dfsAddress T j ≠ u := by
  classical
  by_cases h : ∃ j, dfsAddress T j = u
  · simp only [firstDfsIndexOf, h, dite_true, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩
    · rintro ⟨hk, hprev⟩
      exact le_antisymm (Nat.find_min' h hk)
        (le_of_not_gt fun hj => hprev _ hj (Nat.find_spec h))
  · simp only [firstDfsIndexOf, h, dite_false, reduceCtorEq, false_iff]
    exact fun hk => h ⟨k, hk.1⟩

/-- An address that never occurs in the DFS enumeration has no first index. -/
theorem firstDfsIndexOf_eq_none_iff (T : Extended.Tree) (u : Address) :
    firstDfsIndexOf T u = none ↔ ∀ k, dfsAddress T k ≠ u := by
  classical
  by_cases h : ∃ j, dfsAddress T j = u <;> simp [firstDfsIndexOf, h, ← not_exists]

/-- A condensation tree has exactly one present vertex of infinite degree. -/
theorem existsUnique_isTerminalSpineVertex_condensationTree (z : CondensationInput) :
    ∃! u, IsTerminalSpineVertex (condensationTree z) u :=
  ⟨condensationSpineAddress z z.depth, isTerminalSpineVertex_condensationTree z,
    fun u hu => eq_condensation_terminal_of_isTerminal z u hu⟩

end CondensationDepth

open CondensationDepth CondensationDepthAuxProbability

/-- A finite union of identifying cylinders covers any prescribed mass below the limit event.
The index and degree tails bound the loss in transferring the union to finite trees. -/
private theorem eventually_lt_conditioned_mass (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L)
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm1 : (offspringMean μ).toReal < 1) (K : ℕ) (W : PlaneTree → Prop)
    (B : Set Extended.Tree) (hB : MeasurableSet B)
    (hcompare : ∀ (J : ℕ) (z : CondensationInput) (t : PlaneTree),
      firstMaxIndex t.degrees ≤ J →
      PlaneTree.positiveAddress (PlaneTree.maxDegreeVertex t) =
        condensationSpineAddress z z.depth →
      (∀ k ≤ J, dfsAddress (Extended.ofPlaneTree t) k = dfsAddress (condensationTree z) k) →
      (W t ↔ condensationTree z ∈ B))
    {a : ℝ} (ha : a < (condensationLawOfMean μ hm0 hmfin hm1).real B) :
    ∀ᶠ n : ℕ in atTop, a < ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent W) := by
  classical
  let Q := condensationLawOfMean μ hm0 hmfin hm1
  let P (n : ℕ) := sizeConditionedExtendedLaw μ n
  let R (n : ℕ) := (bienaymeLaw μ)[|sizeEvent n]
  let ε := (Q.real B - a) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ha' : a + 2 * ε < Q.real B := by dsimp [ε]; linarith
  let _ : IsProbabilityMeasure Q :=
    condensationLaw_probability μ hm0 hmfin _ ENNReal.toReal_nonneg hm1
  let _ (n : ℕ) : IsFiniteMeasure (P n) := by unfold P sizeConditionedExtendedLaw; infer_instance
  obtain ⟨J, _, hJ⟩ := eventually_first_index_tail_lt hθ K hε
  let _ : SecondCountableTopology Extended.Tree :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let I := {z : CondensationInput // condensationTree z ∈ B}
  have hex (z : I) := exists_cappedCylinder_identify_condensationMaximum z.val J
  choose A v C M hmem hdfs _ hid using hex
  let U (z : I) := Extended.cappedCylinder (A z) (v z) (C z)
  obtain ⟨S, hS⟩ : ∃ S : Finset I, a + 2 * ε < Q.real (⋃ z ∈ S, U z) := by
    apply exists_finset_biUnion_real_gt Q U (fun z => isOpen_cappedCylinder ..)
    apply ha'.trans_le
    have hU : MeasurableSet (⋃ z, U z) := by
      obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable U
        (fun z => isOpen_cappedCylinder ..)
      rw [← hT]
      exact MeasurableSet.biUnion hTc (fun z _ => measurableSet_cappedCylinder ..)
    apply ENNReal.toReal_mono (measure_ne_top Q _)
    rw [condensationLaw_apply μ hm0 hmfin _ _ hm1 _ hB,
      condensationLaw_apply μ hm0 hmfin _ _ hm1 _ hU]
    apply measure_mono
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩, hz⟩, hmem _⟩
  let V := ⋃ z ∈ S, U z
  have hV : MeasurableSet V :=
    MeasurableSet.biUnion S.countable_toSet (fun z _ => measurableSet_cappedCylinder ..)
  have hconv : Tendsto (fun n => (P n).real V) atTop (𝓝 (Q.real V)) := by
    have hV' : V = ⋃ s ∈ S.image U, s := by
      simp only [V, ← Finset.mem_coe, Finset.coe_image, Set.biUnion_image]
    rw [hV']
    refine tendsto_biUnion_cappedCylinder P Q ?_ (S.image U) ?_
    · intro A a C
      let E := Extended.cappedCylinder A a C
      simpa only [measureReal_def] using
        (ENNReal.tendsto_toReal_iff
          (fun n => measure_ne_top (P n) E) (measure_ne_top Q E)).mpr
          (sizeConditioned_cappedCylinder_tendsto μ hθ hm0 hmfin hm1 A a C)
    · intro s hs
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨A z, v z, C z, rfl⟩
  let D := S.sup M
  have hsmall := small_max_mass_tendsto hθ D
  filter_upwards [hconv.eventually (eventually_gt_nhds hS), hJ,
    hsmall.eventually (eventually_lt_nhds hε)] with n hn hnJ hnD
  have hle : (P n).real V ≤
      (R n).real (finiteTreeEvent W) +
      ((R n).real (finiteTreeEvent fun t => J < firstMaxIndex t.degrees) +
        (R n).real (finiteTreeEvent fun t => t.maxDegree ≤ D)) := by
    have hae : Extended.ofTree ⁻¹' V ≤ᵐ[R n]
        finiteTreeEvent W ∪ (finiteTreeEvent (fun t => J < firstMaxIndex t.degrees) ∪
          finiteTreeEvent (fun t => t.maxDegree ≤ D)) := by
      filter_upwards [ae_cond_finite μ n] with T hT
      obtain ⟨t, rfl⟩ := hT
      intro ht
      by_cases hindex : firstMaxIndex t.degrees ≤ J
      · by_cases hdeg : D < t.maxDegree
        · obtain ⟨z, hz, htU⟩ := Set.mem_iUnion₂.mp ht
          have hzdeg : M z < t.maxDegree :=
            (Finset.le_sup (f := M) hz).trans_lt hdeg
          have hw := (hcompare J z.val t hindex (hid z t htU hindex hzdeg)
            (hdfs z t htU).1).mpr z.property
          exact Or.inl ⟨t, rfl, hw⟩
        · exact Or.inr (Or.inr ⟨t, rfl, le_of_not_gt hdeg⟩)
      · exact Or.inr (Or.inl ⟨t, rfl, lt_of_not_ge hindex⟩)
    rw [measureReal_def, show P n = (R n).map Extended.ofTree by rfl,
      Measure.map_apply Extended.measurable_ofTree hV]
    apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)).trans
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
  linarith

/-- Apply the same lower bound to the complementary event to obtain convergence. -/
private theorem conditioned_mass_tendsto (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L)
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm1 : (offspringMean μ).toReal < 1) (K : ℕ) (W : PlaneTree → Prop)
    (B : Set Extended.Tree) (hB : MeasurableSet B)
    (hcompare : ∀ (J : ℕ) (z : CondensationInput) (t : PlaneTree),
      firstMaxIndex t.degrees ≤ J →
      PlaneTree.positiveAddress (PlaneTree.maxDegreeVertex t) =
        condensationSpineAddress z z.depth →
      (∀ k ≤ J, dfsAddress (Extended.ofPlaneTree t) k = dfsAddress (condensationTree z) k) →
      (W t ↔ condensationTree z ∈ B)) :
    Tendsto (fun n => ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent W)) atTop
      (𝓝 ((condensationLawOfMean μ hm0 hmfin hm1).real B)) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha =>
    eventually_lt_conditioned_mass μ hθ hm0 hmfin hm1 K W B hB hcompare ha, ?_⟩
  intro b hb
  let Q := condensationLawOfMean μ hm0 hmfin hm1
  let _ : IsProbabilityMeasure Q :=
    condensationLaw_probability μ hm0 hmfin _ ENNReal.toReal_nonneg hm1
  have hb' : 1 - b < Q.real Bᶜ := by rw [measureReal_compl hB, probReal_univ]; linarith
  have hc := eventually_lt_conditioned_mass μ hθ hm0 hmfin hm1 K
    (fun t => ¬W t) Bᶜ hB.compl
    (fun J z t hJ haddr hdfs => not_congr (hcompare J z t hJ haddr hdfs)) hb'
  let E := finiteTreeEvent W
  let F := finiteTreeEvent fun t => ¬W t
  have hd : Disjoint E F := by
    rw [Set.disjoint_left]
    rintro T ⟨t, rfl, ht⟩ hF
    exact (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff
      (fun t => ¬W t) t).mp hF ht
  filter_upwards [hc] with n hn
  have hle := cond_mass_le_one μ n (E ∪ F)
  rw [measureReal_union hd (BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _)]
    at hle
  change 1 - b < ((bienaymeLaw μ)[|sizeEvent n]).real F at hn
  change ((bienaymeLaw μ)[|sizeEvent n]).real E < b
  linarith

/-- On every bounded DFS window, the first finite maximum transfers to the terminal spine
vertex, jointly with its depth. Use this address identification at a comparison cutoff supplied
by tightness of the first-maximum index. -/
theorem sizeConditioned_boundedFirstMaxDepth_tendsto (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L)
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm1 : (offspringMean μ).toReal < 1) (K i : ℕ) :
    Tendsto
      (fun n => ((bienaymeLaw μ)[|sizeEvent n]).real
        (finiteTreeEvent (boundedFirstMaxDepthEvent K i))) atTop
      (𝓝 ((condensationLawOfMean μ hm0 hmfin hm1).real
        (boundedTerminalDepthEvent K i))) := by
  apply conditioned_mass_tendsto μ hθ hm0 hmfin hm1 K _ _
    (measurableSet_boundedTerminalDepthEvent K i)
  intro J z t hJ haddr hdfs
  let r := firstMaxIndex t.degrees
  have hr := (firstDfsIndexOf_eq_some_iff _ _ r).mp
    (firstDfsIndexOf_ofPlaneTree_maxDegreeVertex t)
  have hs : firstDfsIndexOf (condensationTree z) (condensationSpineAddress z z.depth) =
      some r := by
    apply (firstDfsIndexOf_eq_some_iff _ _ r).mpr
    refine ⟨(hdfs r hJ).symm.trans (hr.1.trans haddr), ?_⟩
    intro k hk he
    exact hr.2 k hk ((hdfs k (hk.le.trans hJ)).trans (he.trans haddr.symm))
  have hdepth : PlaneTree.maxDegreeDepth t = z.depth := by
    simpa [PlaneTree.maxDegreeDepth, PlaneTree.positiveAddress,
      length_condensationSpineAddress] using
      congrArg List.length haddr
  change (r ≤ K ∧ t.maxDegreeDepth = i) ↔ condensationTree z ∈ boundedTerminalDepthEvent K i
  rw [mem_boundedTerminalDepthEvent_condensationTree, hdepth]
  simp only [hs, Option.some.injEq]
  constructor
  · rintro ⟨hk, hi⟩
    exact ⟨⟨r, hk, rfl⟩, hi⟩
  · rintro ⟨⟨k, hk, rfl⟩, hi⟩
    exact ⟨hk, hi⟩

/-- Under `(H_θ)`, the depth of the first DFS maximum-degree vertex converges to the zero-based
geometric law with success parameter `1 - m`, where `m = (offspringMean μ).toReal`, including depth
zero. -/
theorem nongeneric_maxDegreeDepth_limit (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L) (i : ℕ) :
    Tendsto
      (fun n => ((bienaymeLaw μ)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => PlaneTree.maxDegreeDepth t = i)) atTop
      (𝓝 ((1 - (offspringMean μ).toReal) * (offspringMean μ).toReal ^ i)) := by
  have hm := CondensationDepthAuxProbability.mean_eq_toReal μ
  have hmpos := hm ▸ hθ.mean_pos
  have hm0 : offspringMean μ ≠ 0 := fun h => by simp [h] at hmpos
  have hmfin : offspringMean μ ≠ ⊤ := fun h => by simp [h] at hmpos
  have hm1 : (offspringMean μ).toReal < 1 := hm ▸ hθ.mean_lt_one
  rw [← condensationTerminalSpineDepthLaw_apply μ hm0 hmfin _ ENNReal.toReal_nonneg hm1 i]
  apply conditioned_mass_tendsto μ hθ hm0 hmfin hm1 0 _ _
    (measurableSet_terminalSpineDepth_eq i)
  intro _ z t _ haddr _
  have hdepth : PlaneTree.maxDegreeDepth t = z.depth := by
    simpa [PlaneTree.maxDegreeDepth, PlaneTree.positiveAddress,
      length_condensationSpineAddress] using
      congrArg List.length haddr
  simp [terminalSpineDepth_condensationTree, hdepth]

end BGW.Spine
