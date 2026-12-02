/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.RemyGlu
public import BGW.RandomGrowth.PlanePreferential
public import BGW.StableTrees.MarchalChainTwo
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.NormNum

/-!
# Coupling of Rémy's glued trees with planted looptrees

Rémy's algorithm is Marchal's chain at `α = 2`. A multigraph isomorphism from the glued
Rémy tree to the planted looptree matches tree edges with corners. It extends through one
step of both growth processes, so the observed simplified graphs have the same joint law
at every finite horizon ([CurienDuquesneKortchemskiManolescu2015], Proposition `prop:coupling`).
-/

@[expose] public section

namespace BGW.RandomGrowth

open BGW.Looptrees BGW.StableTrees
open scoped ENNReal

variable {n : ℕ}

/-- `(φ, ψ)` is a multigraph isomorphism from `Glu(T)` to the planted looptree of `t`: `φ`
matches points, `ψ` matches tree edges with corners, and each tree edge has the ends of its
corner, loops and parallel edges included. -/
def IsRemyLoopIso (T : Marchal.LTree n) (t : PlaneTree)
    (φ : RemyGluPoint T ≃ LoopPrimePoint t) (ψ : T.G.edgeSet ≃ PlaneCorner t) :
    Prop :=
  ∀ e : T.G.edgeSet, planeCornerEnds t (ψ e) = (remyGluEnds T e).map fun a => (φ a).val.1

/-- The seeds match: every tree with leaves `A_0, A_1` glues to the planted looptree of the
one-vertex seed. -/
theorem isRemyLoopIso_one (T : Marchal.LTree 1) :
    ∃ φ ψ, IsRemyLoopIso T PlaneTree.leaf φ ψ := by
  classical
  let : Fintype (RemyGluPoint T) := Fintype.ofFinite _
  have hm : T.m = 2 := by
    have hlo := Fintype.card_le_of_injective T.labels T.labels.injective
    have hhi := T.m_le_two_mul
    simp only [Fintype.card_fin] at hlo
    omega
  have hc : Fintype.card (LoopPrimePoint PlaneTree.leaf) = 1 := by simp [card_loopPrimePoint]
  have hφ : Fintype.card (RemyGluPoint T) = Fintype.card (LoopPrimePoint PlaneTree.leaf) := by
    rw [← Nat.card_eq_fintype_card, card_remyGluPoint, hm, hc]
  have hψ : Fintype.card T.G.edgeSet = Fintype.card (PlaneCorner PlaneTree.leaf) := by
    have he := T.tree.card_edgeFinset
    simp only [SimpleGraph.edgeFinset_card, Fintype.card_fin, hm] at he
    simp only [card_planeCorner, PlaneTree.size_leaf]
    omega
  let φ := Fintype.equivOfCardEq hφ
  let ψ := Fintype.equivOfCardEq hψ
  have hs : Subsingleton (LoopPrimePoint PlaneTree.leaf) :=
    Fintype.card_le_one_iff_subsingleton.mp hc.le
  let p : LoopPrimePoint PlaneTree.leaf := ⟨⟨[], PlaneTree.isVertex_nil _⟩⟩
  refine ⟨φ, ψ, fun e => ?_⟩
  have hcorner : (ψ e).1.1 = [] := by
    exact congrArg (fun x : LoopPrimePoint PlaneTree.leaf => x.val.1)
      (hs.allEq ⟨(ψ e).1⟩ p)
  have hd : childCount PlaneTree.leaf (ψ e).1.1 = 0 :=
    (congrArg (childCount PlaneTree.leaf) hcorner).trans rfl
  have hzero : ((ψ e).2 : ℕ) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.lt_succ_iff.mp ((ψ e).2.isLt.trans_le (Nat.succ_le_succ hd.le))
  have hconst : (fun a => (φ a).val.1) = fun _ => ([] : List ℕ) :=
    funext fun a => congrArg (fun x : LoopPrimePoint PlaneTree.leaf => x.val.1) (hs.allEq (φ a) p)
  rw [hconst]
  induction (remyGluEnds T e) using Sym2.ind with
  | _ x y =>
    simp [planeCornerEnds, hcorner, hzero, cycleVertex]
    rfl

/-- The relation passes to labelled-isomorphic trees. -/
theorem IsRemyLoopIso.congr {T T' : Marchal.LTree n} {t : PlaneTree}
    {φ : RemyGluPoint T ≃ LoopPrimePoint t} {ψ : T.G.edgeSet ≃ PlaneCorner t}
    (h : IsRemyLoopIso T t φ ψ) (hT : T ≈ T') : ∃ φ' ψ', IsRemyLoopIso T' t φ' ψ' := by
  obtain ⟨⟨f, hf⟩⟩ := hT
  obtain ⟨η, hη⟩ := Looptrees.RemyGlu.exists_pointCongr f hf
  let ε : T.G.edgeSet ≃ T'.G.edgeSet :=
    { toFun := fun e => ⟨e.val.map f, (f.map_mem_edgeSet_iff).mpr e.property⟩
      invFun := fun e => ⟨e.val.map f.symm, (f.symm.map_mem_edgeSet_iff).mpr e.property⟩
      left_inv := by
        intro e
        apply Subtype.ext
        change (e.val.map f).map f.symm = e.val
        have he : (⇑f.symm) ∘ (⇑f) = id := funext f.symm_apply_apply
        rw [Sym2.map_map, he, Sym2.map_id, id_eq]
      right_inv := by
        intro e
        apply Subtype.ext
        change (e.val.map f.symm).map f = e.val
        have he : (⇑f) ∘ (⇑f.symm) = id := funext f.apply_symm_apply
        rw [Sym2.map_map, he, Sym2.map_id, id_eq] }
  refine ⟨η.symm.trans φ, ε.symm.trans ψ, fun e => ?_⟩
  obtain ⟨d, rfl⟩ := ε.surjective e
  change planeCornerEnds t (ψ (ε.symm (ε d))) = _
  rw [ε.symm_apply_apply, h d]
  obtain ⟨d, _⟩ := d
  induction d using Sym2.ind with
  | _ x y =>
    change s((φ (toRemyGlu T x)).val.1, (φ (toRemyGlu T y)).val.1) =
      s((φ (η.symm (toRemyGlu T' (f x)))).val.1,
        (φ (η.symm (toRemyGlu T' (f y)))).val.1)
    rw [← hη x, ← hη y, η.symm_apply_apply, η.symm_apply_apply]

private theorem constant_on_glued {T : Marchal.LTree n} {β : Type}
    {f : Fin T.m → β} (h : ∀ i, f (T.labels i.succ) = f (remyProjection T i))
    (x y : Fin T.m) (hxy : Relation.EqvGen (remyGluRel T) x y) : f x = f y := by
  induction hxy with
  | rel _ _ hr =>
    obtain ⟨i, rfl, rfl⟩ := hr
    exact h i
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private noncomputable def graftPointEquiv (T : Marchal.LTree n) (e : T.G.edgeSet) :
    Option (RemyGluPoint T) ≃ RemyGluPoint (Marchal.graft T (.inl e)) := by
  let S := Marchal.graft T (.inl e)
  let f : RemyGluPoint T → RemyGluPoint S := Quotient.lift
    (fun x => toRemyGlu S (Marchal.edgeOld x)) (constant_on_glued (T := T) (fun i => by
      have h := toRemyGlu_labels_succ S i.castSucc
      rw [remyProjection_graft_castSucc] at h
      change toRemyGlu S (S.labels i.succ.castSucc) = _ at h
      rw [Marchal.graft_labels_old T (.inl e)] at h
      exact h))
  let g : Fin S.m → Option (RemyGluPoint T) :=
    Fin.lastCases none (Fin.lastCases none (some ∘ toRemyGlu T))
  have g_old (x : Fin T.m) : g (Marchal.edgeOld x) = some (toRemyGlu T x) := by
    change g x.castSucc.castSucc = _
    simp [g]
  have g_mid : g (Marchal.edgeMidpoint T.m) = none := by
    change g (Fin.last T.m).castSucc = _
    simp [g]
  have g_leaf : g (Marchal.edgeNewLeaf T.m) = none := by
    change g (Fin.last (T.m + 1)) = _
    simp [g]
  let inv : RemyGluPoint S → Option (RemyGluPoint T) :=
    Quotient.lift g (constant_on_glued (T := S) (by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [remyProjection_graft_last]
        change g (S.labels (Fin.last (n + 1))) = _
        rw [Marchal.graft_labels_last T (.inl e)]
        exact g_leaf.trans g_mid.symm
      · rw [remyProjection_graft_castSucc]
        change g (S.labels j.succ.castSucc) = _
        rw [Marchal.graft_labels_old T (.inl e), g_old, g_old, toRemyGlu_labels_succ]))
  refine ⟨fun o => o.elim (toRemyGlu S (Marchal.edgeMidpoint T.m)) f, inv, ?_, ?_⟩
  · intro o
    cases o with
    | none => exact g_mid
    | some a =>
      obtain ⟨x, rfl⟩ := toRemyGlu_surjective T a
      exact g_old x
  · intro a
    obtain ⟨x, rfl⟩ := toRemyGlu_surjective S a
    change (g x).elim (toRemyGlu S (Marchal.edgeMidpoint T.m)) f = toRemyGlu S x
    refine Fin.lastCases ?_ (fun y => ?_) x
    · change (g (Marchal.edgeNewLeaf T.m)).elim _ _ = _
      rw [g_leaf]
      have h := toRemyGlu_labels_succ S (Fin.last n)
      rw [remyProjection_graft_last] at h
      change toRemyGlu S (S.labels (Fin.last (n + 1))) = _ at h
      rw [Marchal.graft_labels_last T (.inl e)] at h
      exact h.symm
    · refine Fin.lastCases ?_ (fun z => ?_) y
      · change (g (Marchal.edgeMidpoint T.m)).elim _ _ = _
        rw [g_mid]
        rfl
      · change (g (Marchal.edgeOld z)).elim _ _ = _
        rw [g_old]
        rfl

private theorem edgeOld_injective {m : ℕ} :
    Function.Injective (Marchal.edgeOld (m := m)) :=
  fun _ _ h => Fin.ext (congrArg (fun v : Fin (m + 2) => v.val) h)

private theorem old_ne_mid {m : ℕ} (x : Fin m) :
    Marchal.edgeOld x ≠ Marchal.edgeMidpoint m := by
  intro h
  have hv : x.val = m := congrArg Fin.val h
  omega

private theorem old_ne_leaf {m : ℕ} (x : Fin m) :
    Marchal.edgeOld x ≠ Marchal.edgeNewLeaf m := by
  intro h
  have hv : x.val = m + 1 := congrArg Fin.val h
  omega

private def survivingEdge (T : Marchal.LTree n) (e : T.G.edgeSet)
    (d : {d : T.G.edgeSet // d ≠ e}) : (Marchal.graft T (.inl e)).G.edgeSet :=
  ⟨d.val.val.map Marchal.edgeOld, by
    obtain ⟨⟨d, hd⟩, hne⟩ := d
    induction d using Sym2.ind with
    | _ x y =>
      exact (Marchal.graftGraph_inl_adj_old_old T.G e x y).mpr
        ⟨hd, fun he => hne (Subtype.ext he)⟩⟩

private def splitEdge (T : Marchal.LTree n) (e : T.G.edgeSet) {x y : Fin T.m}
    (he : e.val = s(x, y)) : Option Bool → (Marchal.graft T (.inl e)).G.edgeSet
  | none => ⟨s(Marchal.edgeMidpoint T.m, Marchal.edgeNewLeaf T.m),
      Marchal.graftGraph_inl_adj_mid_new T.G e⟩
  | some false => ⟨s(Marchal.edgeOld x, Marchal.edgeMidpoint T.m),
      (Marchal.graftGraph_inl_adj_old_mid T.G e x).mpr (by rw [he]; exact Sym2.mem_mk_left x y)⟩
  | some true => ⟨s(Marchal.edgeMidpoint T.m, Marchal.edgeOld y),
      (Marchal.graftGraph_inl_adj_mid_old T.G e y).mpr
        (by rw [he]; exact Sym2.mem_mk_right x y)⟩

open scoped Classical in
private theorem card_edges (T : Marchal.LTree n) :
    Fintype.card T.G.edgeSet + 1 = T.m := by
  simpa only [SimpleGraph.edgeFinset_card, Fintype.card_fin] using
    T.tree.card_edgeFinset

private noncomputable def graftEdgeEquiv (T : Marchal.LTree n) (e : T.G.edgeSet) {x y : Fin T.m}
    (he : e.val = s(x, y)) :
    ({d : T.G.edgeSet // d ≠ e} ⊕ Option Bool) ≃ (Marchal.graft T (.inl e)).G.edgeSet := by
  classical
  let f := Sum.elim (survivingEdge T e) (splitEdge T e he)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · have hmem (d : {d : T.G.edgeSet // d ≠ e}) :
        Marchal.edgeMidpoint T.m ∉ (survivingEdge T e d).val := by
      change Marchal.edgeMidpoint T.m ∉ d.val.val.map Marchal.edgeOld
      induction d.val.val using Sym2.ind with
      | _ a b => simp [Sym2.mem_iff, Ne.symm, old_ne_mid]
    have hnew (b : Option Bool) : Marchal.edgeMidpoint T.m ∈ (splitEdge T e he b).val := by
      cases b with
      | none => exact Sym2.mem_mk_left _ _
      | some b => cases b
                  · exact Sym2.mem_mk_right _ _
                  · exact Sym2.mem_mk_left _ _
    have hne : x ≠ y := (T.G.mem_edgeSet.mp (he ▸ e.property)).ne
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have h := congrArg Subtype.val hab
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Sym2.map.injective edgeOld_injective h)))
      | inr b =>
        have h : survivingEdge T e a = splitEdge T e he b := hab
        exact (hmem a (h ▸ hnew b)).elim
    | inr a =>
      cases b with
      | inl b =>
        have h : splitEdge T e he a = survivingEdge T e b := hab
        exact (hmem b (h ▸ hnew a)).elim
      | inr b =>
        have h : (splitEdge T e he a).val = (splitEdge T e he b).val :=
          congrArg Subtype.val hab
        let neighbor : Option Bool → Fin (T.m + 2)
          | none => Marchal.edgeNewLeaf T.m
          | some false => Marchal.edgeOld x
          | some true => Marchal.edgeOld y
        have heq (c : Option Bool) : (splitEdge T e he c).val =
            s(Marchal.edgeMidpoint T.m, neighbor c) := by
          rcases c with _ | (_ | _)
          · rfl
          · exact Sym2.eq_swap
          · rfl
        have hs := (heq a).symm.trans (h.trans (heq b))
        have hh : neighbor a = neighbor b := by
          rcases Sym2.eq_iff.mp hs with hab | hab
          · exact hab.2
          · exact hab.2.trans hab.1
        rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> first
        | rfl
        | exact (old_ne_leaf x hh).elim
        | exact (old_ne_leaf x hh.symm).elim
        | exact (old_ne_leaf y hh).elim
        | exact (old_ne_leaf y hh.symm).elim
        | exact (hne (edgeOld_injective hh)).elim
        | exact (hne (edgeOld_injective hh.symm)).elim
  · rw [Fintype.card_sum, Fintype.card_subtype_compl (fun d => d = e)]
    have h1 : Fintype.card {d : T.G.edgeSet // d = e} = 1 := by
      have : Unique {d : T.G.edgeSet // d = e} :=
        ⟨⟨e, rfl⟩, fun d => Subtype.ext d.property⟩
      exact Fintype.card_unique
    simp only [h1, Fintype.card_option, Fintype.card_bool]
    have hT := card_edges T
    have hS := card_edges (Marchal.graft T (.inl e))
    change Fintype.card (Marchal.graft T (.inl e)).G.edgeSet + 1 = T.m + 2 at hS
    have hn : 0 < Fintype.card T.G.edgeSet := Fintype.card_pos_iff.mpr ⟨e⟩
    omega

/-- Coherent one-step transport ([CurienDuquesneKortchemskiManolescu2015], Figure
`fig:coupling`): splitting the tree edge `e` and grafting in its corner `ψ e = ⟨u, j⟩` give
related trees, through a pair `(φ', ψ')` that extends `(φ, ψ)`. The new glued class
`{mid, A_{n+1}}` goes to the new looptree point, at address `u ++ [j]`. The class of an old
vertex goes to the point of its old
class, at the address shifted by the insertion (`shiftAddress u j`). An old edge other
than `e` (the old edges that survive the split) goes to its old corner, at the shifted vertex
(`shiftAddress u j`), with its index raised by one when the corner lies at `u` after `j`. The
ends equation then sends the two halves of `e` to `⟨u, j⟩, ⟨u, j + 1⟩` and the new pendant
edge to the new leaf's corner. When the selected glued edge is a loop, its two halves match the
two new root-cycle corners as an unordered pair at the insertion vertex. -/
theorem IsRemyLoopIso.graft {T : Marchal.LTree n} {t : PlaneTree}
    {φ : RemyGluPoint T ≃ LoopPrimePoint t} {ψ : T.G.edgeSet ≃ PlaneCorner t}
    (h : IsRemyLoopIso T t φ ψ) (e : T.G.edgeSet) :
    ∃ φ' ψ', IsRemyLoopIso (Marchal.graft T (.inl e)) (planeGraft t (ψ e)) φ' ψ' ∧
      (φ' (toRemyGlu (Marchal.graft T (.inl e)) (Marchal.edgeMidpoint T.m))).val.1 =
        (ψ e).1.1 ++ [((ψ e).2 : ℕ)] ∧
      (∀ x : Fin T.m,
        (φ' (toRemyGlu (Marchal.graft T (.inl e)) (Marchal.edgeOld x))).val.1 =
          shiftAddress (ψ e).1.1 (ψ e).2 (φ (toRemyGlu T x)).val.1) ∧
      ∀ (e' : T.G.edgeSet) (e'' : (Marchal.graft T (.inl e)).G.edgeSet),
        e''.1 = Sym2.map (Marchal.edgeOld (m := T.m)) e'.1 →
          (ψ' e'').1.1 = shiftAddress (ψ e).1.1 (ψ e).2 (ψ e').1.1 ∧
            ((ψ' e'').2 : ℕ) =
              if (ψ e').1.1 = (ψ e).1.1 ∧
                ((ψ e).2 : ℕ) < (ψ e').2 then ((ψ e').2 : ℕ) + 1
              else ((ψ e').2 : ℕ) := by
  classical
  let c := ψ e
  let S := Marchal.graft T (.inl e)
  let p := graftPointEquiv T e
  let q := PlanePreferential.pointGraftEquiv t c
  let φ' : RemyGluPoint S ≃ LoopPrimePoint (planeGraft t c) :=
    p.symm.trans ((Equiv.optionCongr φ).trans q)
  have hmid : (φ' (toRemyGlu S (Marchal.edgeMidpoint T.m))).val.1 =
      c.1.1 ++ [c.2.val] := by
    change (q (Equiv.optionCongr φ (p.symm (p none)))).val.1 = _
    rw [p.symm_apply_apply]
    exact PlanePreferential.pointGraftEquiv_address t c none
  have hold (x : Fin T.m) : (φ' (toRemyGlu S (Marchal.edgeOld x))).val.1 =
      shiftAddress c.1.1 c.2 (φ (toRemyGlu T x)).val.1 := by
    change (q (Equiv.optionCongr φ (p.symm (p (some (toRemyGlu T x)))))).val.1 = _
    rw [p.symm_apply_apply]
    exact PlanePreferential.pointGraftEquiv_address t c (some (φ (toRemyGlu T x)))
  have hleaf : (φ' (toRemyGlu S (Marchal.edgeNewLeaf T.m))).val.1 = c.1.1 ++ [c.2.val] := by
    have he := toRemyGlu_labels_succ S (Fin.last n)
    rw [remyProjection_graft_last] at he
    change toRemyGlu S (S.labels (Fin.last (n + 1))) = _ at he
    rw [Marchal.graft_labels_last T (.inl e)] at he
    exact (congrArg (fun z => (φ' z).val.1) he).trans hmid
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : Fin T.m, e.val = s(x, y) ∧
      (φ (toRemyGlu T x)).val.1 = cycleVertex c.1.1 c.2 ∧
      (φ (toRemyGlu T y)).val.1 =
        cycleVertex c.1.1 ((c.2 + 1) % (childCount t c.1.1 + 1)) := by
    let a := e.val.out.1
    let b := e.val.out.2
    have he : e.val = s(a, b) := (Sym2.mk_fst_out_snd_out _).symm
    have hh := h e
    change planeCornerEnds t c = (e.val.map (toRemyGlu T)).map _ at hh
    rw [he, Sym2.map_mk, Sym2.map_mk, planeCornerEnds, Sym2.eq_iff] at hh
    rcases hh with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨a, b, he, ha.symm, hb.symm⟩
    · exact ⟨b, a, he.trans Sym2.eq_swap, ha.symm, hb.symm⟩
  let f := graftEdgeEquiv T e hxy
  let g := PlanePreferential.cornerGraftEquiv t c
  let ε : {d : T.G.edgeSet // d ≠ e} ≃ {d : PlaneCorner t // d ≠ c} :=
    { toFun := fun d => ⟨ψ d.val, ψ.injective.ne d.property⟩
      invFun := fun d => ⟨ψ.symm d.val, fun he => d.property (ψ.symm_apply_eq.mp he)⟩
      left_inv := fun d => Subtype.ext (ψ.symm_apply_apply d.val)
      right_inv := fun d => Subtype.ext (ψ.apply_symm_apply d.val) }
  let ψ' := f.symm.trans ((Equiv.sumCongr ε (Equiv.refl _)).trans g)
  have himage (d : {d : T.G.edgeSet // d ≠ e} ⊕ Option Bool) :
      ψ' (f d) = g (Equiv.sumCongr ε (Equiv.refl _) d) := by
    change g (Equiv.sumCongr ε (Equiv.refl _) (f.symm (f d))) = _
    rw [f.symm_apply_apply]
  refine ⟨φ', ψ', ?_, hmid, hold, ?_⟩
  · intro d
    obtain ⟨d, rfl⟩ := f.surjective d
    rw [himage]
    rcases d with d | (_ | (_ | _))
    · change planeCornerEnds (planeGraft t c) (g (.inl (ε d))) = _
      rw [PlanePreferential.cornerGraftEquiv_old_ends, show (ε d).val = ψ d.val from rfl, h d.val]
      change ((d.val.val.map (toRemyGlu T)).map (fun a => (φ a).val.1)).map
        (shiftAddress c.1.1 c.2) =
          ((d.val.val.map Marchal.edgeOld).map (toRemyGlu S)).map _
      generalize d.val.val = ed
      induction ed using Sym2.ind with
      | _ a b =>
        change s(shiftAddress c.1.1 c.2 (φ (toRemyGlu T a)).val.1,
          shiftAddress c.1.1 c.2 (φ (toRemyGlu T b)).val.1) =
            s((φ' (toRemyGlu S (Marchal.edgeOld a))).val.1,
              (φ' (toRemyGlu S (Marchal.edgeOld b))).val.1)
        rw [hold a, hold b]
    · change planeCornerEnds (planeGraft t c) (g (.inr none)) =
        s((φ' (toRemyGlu S (Marchal.edgeMidpoint T.m))).val.1,
          (φ' (toRemyGlu S (Marchal.edgeNewLeaf T.m))).val.1)
      rw [PlanePreferential.cornerGraftEquiv_leaf_ends, hmid, hleaf]
    · change planeCornerEnds (planeGraft t c) (g (.inr (some false))) =
        s((φ' (toRemyGlu S (Marchal.edgeOld x))).val.1,
          (φ' (toRemyGlu S (Marchal.edgeMidpoint T.m))).val.1)
      rw [PlanePreferential.cornerGraftEquiv_first_ends, hold, hmid, hx]
    · change planeCornerEnds (planeGraft t c) (g (.inr (some true))) =
        s((φ' (toRemyGlu S (Marchal.edgeMidpoint T.m))).val.1,
          (φ' (toRemyGlu S (Marchal.edgeOld y))).val.1)
      rw [PlanePreferential.cornerGraftEquiv_second_ends, hold, hmid, hy]
  · intro d d' hd'
    have hne : d ≠ e := by
      intro he
      subst d
      have hmem := d'.property
      rw [hd', hxy, Sym2.map_mk] at hmem
      exact ((Marchal.graftGraph_inl_adj_old_old T.G e x y).mp hmem).2 hxy.symm
    have he : d' = f (.inl ⟨d, hne⟩) := Subtype.ext hd'
    rw [he, himage]
    exact Prod.mk.inj (PlanePreferential.cornerGraftEquiv_old t c (ε ⟨d, hne⟩))

/-- A multigraph isomorphism is an isomorphism of the simplified graphs. -/
theorem IsRemyLoopIso.adj_iff {T : Marchal.LTree n} {t : PlaneTree}
    {φ : RemyGluPoint T ≃ LoopPrimePoint t} {ψ : T.G.edgeSet ≃ PlaneCorner t}
    (h : IsRemyLoopIso T t φ ψ) (a b : RemyGluPoint T) :
    (loopPrimeGraph t).Adj (φ a) (φ b) ↔ (remyGluGraph T).Adj a b := by
  rw [loopPrimeGraph_adj_iff_planeCorner, remyGluGraph_adj_iff_ends]
  have hinj : Function.Injective (fun z : RemyGluPoint T => (φ z).val.1) :=
    fun _ _ he => φ.injective (LoopPrimePoint.ext (Subtype.ext he))
  constructor
  · rintro ⟨hne, c, hc⟩
    obtain ⟨e, rfl⟩ := ψ.surjective c
    rw [h e] at hc
    exact ⟨fun he => hne (congrArg φ he), e, Sym2.map.injective hinj hc⟩
  · rintro ⟨hne, e, he⟩
    exact ⟨φ.injective.ne hne, ψ e, by rw [h e, he, Sym2.map_mk]⟩

/-- A multigraph isomorphism is an isometry of the graph metrics. -/
theorem IsRemyLoopIso.isometry {T : Marchal.LTree n} {t : PlaneTree}
    {φ : RemyGluPoint T ≃ LoopPrimePoint t} {ψ : T.G.edgeSet ≃ PlaneCorner t}
    (h : IsRemyLoopIso T t φ ψ) : Isometry φ := by
  let f : remyGluGraph T ≃g loopPrimeGraph t :=
    ⟨φ, fun {a b} => h.adj_iff a b⟩
  have dist_le_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
      (hG : G.Connected) (g : G ≃g H) (a b : V) :
      H.dist (g a) (g b) ≤ G.dist a b := by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    simpa [← hp] using SimpleGraph.dist_le (p.map g.toHom)
  apply Isometry.of_dist_eq
  intro a b
  rw [dist_loopPrime_eq, dist_remyGlu_eq]
  congr 1
  change (loopPrimeGraph t).dist (f a) (f b) = _
  apply le_antisymm (dist_le_map (remyGluGraph_connected T) f a b)
  simpa using dist_le_map (loopPrimeGraph_connected t) f.symm (f a) (f b)

/-- The observed planted looptree is the isomorphism class of `Loop′(t)`, the looptree of `t`
completed at its half-edge as in [CurienDuquesneKortchemskiManolescu2015]
(`Looptrees.toPlant`, `Looptrees.dist_loopPrime_plant`). -/
noncomputable def plantedLoopClass (t : PlaneTree) : GraphIsoClass :=
  graphIsoClass (loopPrimeGraph t)

/-- Related pairs have the same observation. -/
theorem IsRemyLoopIso.plantedLoopClass_eq {T : Marchal.LTree n} {t : PlaneTree}
    {φ : RemyGluPoint T ≃ LoopPrimePoint t} {ψ : T.G.edgeSet ≃ PlaneCorner t}
    (h : IsRemyLoopIso T t φ ψ) :
      plantedLoopClass t = remyGluClass (⟦T⟧ : Marchal.State n) := by
  rw [plantedLoopClass, remyGluClass_mk, graphIsoClass_eq_iff]
  let f : remyGluGraph T ≃g loopPrimeGraph t :=
    ⟨φ, fun {a b} => h.adj_iff a b⟩
  exact ⟨f.symm⟩

open scoped Classical in
private theorem card_of_loop_equivs {T : Marchal.LTree n} {t : PlaneTree}
    (φ : RemyGluPoint T ≃ LoopPrimePoint t) (ψ : T.G.edgeSet ≃ PlaneCorner t) :
    T.m = 2 * n ∧ t.size = n := by
  have hv := Nat.card_congr φ
  rw [card_remyGluPoint, Nat.card_eq_fintype_card, card_loopPrimePoint] at hv
  have he := Fintype.card_congr ψ
  rw [card_planeCorner] at he
  have ht := PlaneTree.size_pos t
  have hm := card_edges T
  have hlo := Fintype.card_le_of_injective T.labels T.labels.injective
  simp only [Fintype.card_fin] at hlo
  omega

open scoped Classical in
private theorem binary_of_vertex_count {T : Marchal.LTree n} (hm : T.m = 2 * n) :
    ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3 := by
  let L := {v : Fin T.m // T.G.degree v = 1}
  let I := {v : Fin T.m // T.G.degree v ≠ 1}
  let eL : Fin (n + 1) ≃ L :=
    Equiv.ofBijective (fun i => ⟨T.labels i, (T.leaf _).mpr ⟨i, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact T.labels.injective (congrArg Subtype.val h)
      · intro v
        obtain ⟨i, hi⟩ := (T.leaf v.val).mp v.property
        exact ⟨i, Subtype.ext hi⟩)
  have hL : Fintype.card L = n + 1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr eL).symm
  have hV : Fintype.card L + Fintype.card I = T.m := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_id, Fintype.card_fin] using
      Fintype.sum_subtype_add_sum_subtype (fun v : Fin T.m => T.G.degree v = 1)
        (fun _ => (1 : ℕ))
  have hLeaf : (∑ v : L, T.G.degree v.val) = n + 1 := by
    calc
      _ = ∑ _v : L, (1 : ℕ) := Finset.sum_congr rfl (fun v _ => v.property)
      _ = _ := by simp [hL]
  have hSum := Fintype.sum_subtype_add_sum_subtype
    (fun v : Fin T.m => T.G.degree v = 1) (fun v => T.G.degree v)
  rw [T.G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card] at hSum
  change (∑ v : L, T.G.degree v.val) + (∑ v : I, T.G.degree v.val) = _ at hSum
  rw [hLeaf] at hSum
  have hedges := card_edges T
  intro v
  by_cases hv : T.G.degree v = 1
  · exact Or.inl hv
  · refine Or.inr (le_antisymm ?_ (T.branch v hv))
    by_contra! h
    have hlt : (∑ _u : I, 3) < ∑ u : I, T.G.degree u.val :=
      Finset.sum_lt_sum (fun u _ => T.branch u.val u.property)
        ⟨⟨v, hv⟩, Finset.mem_univ _, h⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hlt
    omega

private noncomputable def cornerChoice (t : PlaneTree) : PMF (PlaneCorner t) :=
  PMF.ofFintype (fun _ => (Fintype.card (PlaneCorner t) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

open scoped Classical in
private theorem remyStep_map_corner {k : ℕ} (T : Marchal.LTree (k + 1)) (t : PlaneTree)
    (ψ : T.G.edgeSet ≃ PlaneCorner t)
    (hb : ∀ v, T.G.degree v = 1 ∨ T.G.degree v = 3) (ht : t.size = k + 1) :
    (cornerChoice t).map (fun c => (⟦Marchal.graft T (.inl (ψ.symm c))⟧ :
      Marchal.State (k + 2))) =
      Marchal.step (α := 2) one_lt_two le_rfl k ⟦T⟧ := by
  classical
  have hden : ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * 2 - 1) =
      (Fintype.card (PlaneCorner t) : ℝ≥0∞) := by
    rw [card_planeCorner, ht, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show ((k + 1 : ℕ) : ℝ) * 2 - 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring]
    exact ENNReal.ofReal_natCast _
  ext a : 1
  change ((cornerChoice t).map _) a = Marchal.stepRep one_lt_two le_rfl T a
  unfold cornerChoice Marchal.stepRep
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_sum_type]
  simp only [PMF.ofFintype_apply, Marchal.selectionPMF_apply,
    Marchal.selectionWeight_two_binary T hb, ENNReal.ofReal_one, ENNReal.ofReal_zero,
    hden, one_mul, div_eq_mul_inv, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
  exact Fintype.sum_equiv ψ.symm _ _ (fun _ => rfl)

/-- One step of the coupling: from related trees, the observed looptree after a uniform corner
graft and the observed glued tree after Rémy's step (Marchal's step at `α = 2`) have the same
law. `T` is binary: `IsRemyLoopIso` matches `m - (k + 1)` points with `|t|` and `m - 1` edges
with `2 |t| - 1` corners, so `m = 2 (k + 1)`, and a degree count gives degrees one and
three. -/
theorem loopGlu_step_eq {k : ℕ} {T : Marchal.LTree (k + 1)} {t : PlaneTree}
    {φ : RemyGluPoint T ≃ LoopPrimePoint t} {ψ : T.G.edgeSet ≃ PlaneCorner t}
    (h : IsRemyLoopIso T t φ ψ) :
    (planeStep t).map plantedLoopClass =
      (Marchal.step (α := 2) one_lt_two le_rfl k (⟦T⟧ : Marchal.State (k + 1))).map
        remyGluClass := by
  have hc := card_of_loop_equivs φ ψ
  change ((cornerChoice t).map (planeGraft t)).map plantedLoopClass = _
  rw [PMF.map_comp, ← remyStep_map_corner T t ψ (binary_of_vertex_count hc.1) hc.2,
    PMF.map_comp]
  congr 1
  funext c
  have hg := h.graft (ψ.symm c)
  rw [ψ.apply_symm_apply] at hg
  obtain ⟨φ', ψ', h', _⟩ := hg
  exact h'.plantedLoopClass_eq

/-- The joint law of Rémy's trees `(B_1, …, B_{k+1})`: Marchal's chain at `α = 2` from the edge
`A_0A_1`, with time `i` in `State (i + 1)`. -/
noncomputable def remyHistoryLaw :
    (k : ℕ) → PMF ((i : Fin (k + 1)) → Marchal.State ((i : ℕ) + 1))
  | 0 => PMF.pure (Fin.cons (α := fun i : Fin 1 => Marchal.State ((i : ℕ) + 1))
      Marchal.startState fun i => i.elim0)
  | k + 1 => (remyHistoryLaw k).bind fun h =>
      (Marchal.step (α := 2) one_lt_two le_rfl k (h (Fin.last k))).map
        (Fin.snoc (α := fun i : Fin (k + 2) => Marchal.State ((i : ℕ) + 1)) h)

/-- Markov factorization of the Rémy history atoms. -/
theorem remyHistoryLaw_succ_apply (k : ℕ)
    (h : (i : Fin (k + 2)) → Marchal.State ((i : ℕ) + 1)) :
    remyHistoryLaw (k + 1) h =
      remyHistoryLaw k (Fin.init h) *
        Marchal.step (α := 2) one_lt_two le_rfl k (h (Fin.last k).castSucc)
          (h (Fin.last (k + 1))) := by
  let g₀ : (i : Fin (k + 1)) → Marchal.State ((i : ℕ) + 1) := Fin.init h
  rw [remyHistoryLaw, PMF.bind_apply, tsum_eq_single g₀]
  · rw [PMF.map_apply, tsum_eq_single (h (Fin.last (k + 1)))]
    · have he : h = Fin.snoc
          (α := fun i : Fin (k + 2) => Marchal.State ((i : ℕ) + 1)) g₀
          (h (Fin.last (k + 1))) := (Fin.snoc_init_self h).symm
      rw [ite_eq_left he]
      rfl
    · intro s hs
      have hne : h ≠ Fin.snoc
          (α := fun i : Fin (k + 2) => Marchal.State ((i : ℕ) + 1)) g₀ s := by
        intro heq
        apply hs
        have he := congrArg (fun f => f (Fin.last (k + 1))) heq
        simpa using he.symm
      rw [ite_eq_right hne]
  · intro g hg
    have hne : ∀ s, h ≠ Fin.snoc (α := fun i : Fin (k + 2) => Marchal.State ((i : ℕ) + 1))
        g s := by
      intro s heq
      apply hg
      have hi := congrArg Fin.init heq
      simpa using hi.symm
    have hz : (Marchal.step (α := 2) one_lt_two le_rfl k (g (Fin.last k))).map
        (Fin.snoc (α := fun i : Fin (k + 2) => Marchal.State ((i : ℕ) + 1)) g) h = 0 := by
      rw [PMF.map_apply]
      simp [hne]
    rw [hz, mul_zero]

/-- Rémy histories are consistent under removal of the last time. -/
theorem remyHistoryLaw_map_init (k : ℕ) :
    (remyHistoryLaw (k + 1)).map
        (Fin.init (α := fun i : Fin (k + 2) => Marchal.State ((i : ℕ) + 1))) =
      remyHistoryLaw k := by
  rw [remyHistoryLaw, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Fin.init_snoc]
  change (remyHistoryLaw k).bind (fun h =>
    (Marchal.step (α := 2) one_lt_two le_rfl k (h (Fin.last k))).map
      (Function.const _ h)) = _
  simp only [PMF.map_const]
  exact PMF.bind_pure _

/-- The last coordinate of a Rémy history has Marchal's law at `α = 2`. -/
theorem remyHistoryLaw_map_last (k : ℕ) :
    (remyHistoryLaw k).map (fun h => h (Fin.last k)) =
      Marchal.law (α := 2) one_lt_two le_rfl k := by
  induction k with
  | zero => rw [remyHistoryLaw, Marchal.law, PMF.pure_map]; rfl
  | succ k ih =>
    rw [remyHistoryLaw, Marchal.law, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, Fin.snoc_last]
    change (remyHistoryLaw k).bind (fun h =>
      (Marchal.step (α := 2) one_lt_two le_rfl k (h (Fin.last k))).map id) = _
    simp only [PMF.map_id]
    simpa only [Function.comp_def] using
      (PMF.bind_map (remyHistoryLaw k) (fun h => h (Fin.last k))
        (Marchal.step (α := 2) one_lt_two le_rfl k)).symm.trans
          (congrArg (PMF.bind · (Marchal.step (α := 2) one_lt_two le_rfl k)) ih)

private structure MatchedTree (n : ℕ) where
  tree : Marchal.LTree n
  plane : PlaneTree
  points : RemyGluPoint tree ≃ LoopPrimePoint plane
  corners : tree.G.edgeSet ≃ PlaneCorner plane
  iso : IsRemyLoopIso tree plane points corners

private noncomputable def MatchedTree.ofExists (T : Marchal.LTree n) (t : PlaneTree)
    (h : ∃ φ ψ, IsRemyLoopIso T t φ ψ) : MatchedTree n :=
  ⟨T, t, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

private noncomputable def matchSeed : MatchedTree 1 :=
  MatchedTree.ofExists (Quotient.out Marchal.startState) PlaneTree.leaf (isRemyLoopIso_one _)

private noncomputable def graftMatched {k : ℕ} (p : MatchedTree (k + 1))
    (c : PlaneCorner p.plane) : MatchedTree (k + 2) := by
  let e := p.corners.symm c
  have h := p.iso.graft e
  rw [show p.corners e = c from p.corners.apply_symm_apply c] at h
  exact MatchedTree.ofExists (Marchal.graft p.tree (.inl e)) (planeGraft p.plane c)
    (by obtain ⟨φ, ψ, h, _⟩ := h; exact ⟨φ, ψ, h⟩)

private noncomputable def jointHistory :
    (k : ℕ) → PMF ((i : Fin (k + 1)) → MatchedTree ((i : ℕ) + 1))
  | 0 => PMF.pure (Fin.cons (α := fun i : Fin 1 => MatchedTree ((i : ℕ) + 1))
      matchSeed (fun i => i.elim0))
  | k + 1 => (jointHistory k).bind fun h =>
      (cornerChoice (h (Fin.last k)).plane).map fun c =>
        Fin.snoc (α := fun i : Fin (k + 2) => MatchedTree ((i : ℕ) + 1)) h
          (graftMatched (h (Fin.last k)) c)

private theorem jointHistory_map_plane (k : ℕ) :
    (jointHistory k).map (fun h i => (h i).plane) = planeHistoryLaw k := by
  induction k with
  | zero =>
    rw [jointHistory, planeHistoryLaw, PMF.pure_map]
    congr 1
    funext i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    rfl
  | succ k ih =>
    rw [jointHistory, planeHistoryLaw, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1
    funext h
    change ((cornerChoice (h (Fin.last k)).plane).map _).map _ =
      (((cornerChoice (h (Fin.last k)).plane).map
        (planeGraft (h (Fin.last k)).plane)).map _)
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext c i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.snoc_last]
      rfl
    · simp only [Function.comp_apply, Fin.snoc_castSucc]

private theorem jointHistory_map_remy (k : ℕ) :
    (jointHistory k).map (fun h (i : Fin (k + 1)) =>
      (⟦(h i).tree⟧ : Marchal.State ((i : ℕ) + 1))) =
      remyHistoryLaw k := by
  induction k with
  | zero =>
    rw [jointHistory, remyHistoryLaw, PMF.pure_map]
    congr 1
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact Quotient.out_eq _
  | succ k ih =>
    rw [jointHistory, remyHistoryLaw, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1
    funext h
    let p : MatchedTree (k + 1) := h (Fin.last k)
    have hc := card_of_loop_equivs p.points p.corners
    have hs := remyStep_map_corner (k := k) p.tree p.plane p.corners
      (binary_of_vertex_count hc.1) hc.2
    change ((cornerChoice p.plane).map _).map _ =
      (Marchal.step one_lt_two le_rfl k ⟦p.tree⟧).map _
    rw [← hs, PMF.map_comp, PMF.map_comp]
    congr 1
    funext c i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.snoc_last]
      rfl
    · simp only [Function.comp_apply, Fin.snoc_castSucc]
      rfl

/-- [CurienDuquesneKortchemskiManolescu2015], Proposition `prop:coupling`, for every finite
horizon: the planted looptrees `Loop(T_1), …, Loop(T_{k+1})` and the glued Rémy trees
`Glu(B_1), …, Glu(B_{k+1})` have the same joint law, as simplified graphs up to isomorphism. -/
theorem loopGlu_historyLaw_eq (k : ℕ) :
    (planeHistoryLaw k).map (fun h i => plantedLoopClass (h i)) =
      (remyHistoryLaw k).map (fun h i => remyGluClass (h i)) := by
  rw [← jointHistory_map_plane, ← jointHistory_map_remy, PMF.map_comp, PMF.map_comp]
  congr 1
  funext h i
  exact (h i).iso.plantedLoopClass_eq

/-- One-time form of the coupling: `Loop(T_{k+1})` and `Glu(B_{k+1})` have the same law. -/
theorem loopGlu_law_eq (k : ℕ) :
    (planeLaw k).map plantedLoopClass =
      (Marchal.law (α := 2) one_lt_two le_rfl k).map remyGluClass := by
  rw [← planeHistoryLaw_map_last k, ← remyHistoryLaw_map_last k, PMF.map_comp, PMF.map_comp]
  have h := congrArg (fun p : PMF (Fin (k + 1) → GraphIsoClass) =>
    p.map (fun z => z (Fin.last k))) (loopGlu_historyLaw_eq k)
  simpa only [PMF.map_comp, Function.comp_def] using h

end BGW.RandomGrowth
