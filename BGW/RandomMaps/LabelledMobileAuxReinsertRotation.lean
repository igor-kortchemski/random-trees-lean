/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxRecoveredTurns
import all BGW.RandomMaps.LabelledMobileAuxRotationRecovery
import all BGW.RandomMaps.LabelledMobileAuxForwardContour
import all BGW.RandomMaps.LabelledMobileAuxForwardFaces
import all BGW.RandomMaps.LabelledMobileAuxForward
import all BGW.RandomMaps.LabelledMobileAuxContourEnumeration
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence
import all BGW.RandomMaps.LabelledMobileAuxReinsertion
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxTurns
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# The reinserted vertex rotation

Dart relabelling identifies descents and the two incidence orders. The distance
labels then give the equality of the original and reinserted rotations.
-/

open BGW.Multitype.TwoType (jsExpandEven)

noncomputable section
namespace BGW.RandomMaps

private theorem selectedTurn_map {D E : Type*} (e : D ≃ E) (q : Equiv.Perm D) (p : Equiv.Perm E)
    (h : ∀ x, e (q x) = p (e x)) (keep : D → Bool) (keep' : E → Bool)
    (hk : ∀ x, keep x = keep' (e x)) (a b : D) (ht : SelectedTurn q keep a b) :
    SelectedTurn p keep' (e a) (e b) := by
  obtain ⟨middle, hc, hm⟩ := ht
  refine ⟨middle.map e, ?_, ?_⟩
  · have he : (a :: middle ++ [b]).map e = e a :: middle.map e ++ [e b] := by
      simp
    rw [← he, List.isChain_map]
    exact hc.imp (fun x y hxy => (h x).symm.trans (congrArg e hxy))
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hk y).symm.trans (hm y hy)

private theorem reinsert_rotation_vertex {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (R : RawOrientedPointedMap (n - 1)) (ε : Bool)
    (hTree : rawExpandedMobile R = jsExpandEven T.1.tree)
    (c : ℤ)
    (hSource : ∀ i : Fin (n - 1), rawDistance (bdgjsRawMap hn T ε) (sourceDart i) =
      rawDistance R (rawContourDescentEquiv R i).1 + c) :
    let S := bdgjsRawMap hn T ε
    let p := pairedRelabel R (rawContourDescentEquiv R)
    ∀ d, p (S.rotation.vertex d) = R.rotation.vertex (p d) := by
  let S := bdgjsRawMap hn T ε
  let e := rawContourDescentEquiv R
  let p := pairedRelabel R e
  let α := R.rotation.edge
  let σ := R.rotation.vertex
  let τ := (p.symm.trans S.rotation.vertex).trans p
  let sel := isDescent R
  let z := rawDistance R
  have hα (x) : p (S.rotation.edge x) = α (p x) := pairedRelabel_edge R e x
  have hτ (x) : p (S.rotation.vertex x) = τ (p x) := by
    change _ = p (S.rotation.vertex (p.symm (p x)))
    rw [Equiv.symm_apply_apply]
  have hface (x) : p (facePerm S.rotation x) = (α.trans τ) (p x) := by
    change p (S.rotation.vertex (S.rotation.edge x)) = τ (α (p x))
    rw [hτ, hα]
  have hface' (x) : p ((facePerm S.rotation).symm x) = (α.trans τ).symm (p x) := by
    apply (α.trans τ).injective
    rw [Equiv.apply_symm_apply, ← hface, Equiv.apply_symm_apply]
  have hs (x) : isDescent S x = sel (p x) := by
    obtain ⟨i, rfl | rfl⟩ := source_or_target x
    · rw [pairedRelabel_source, rawForward_isDescent_source hn T ε]
      exact (e i).2.symm
    · rw [pairedRelabel_target, rawForward_isDescent_target hn T ε]
      change false = isDescent R (R.rotation.edge (e i).1)
      rw [isDescent_edge, (e i).2]
      rfl
  have hdist (x) : rawDistance S x = z (p x) + c := by
    obtain ⟨i, rfl | rfl⟩ := source_or_target x
    · rw [pairedRelabel_source]
      exact hSource i
    · have hs : rawDistance S (sourceDart i) = z (e i).1 + c := hSource i
      have ha : rawDistance S (sourceDart i) =
          rawDistance S (S.rotation.edge (sourceDart i)) + 1 :=
        of_decide_eq_true (rawForward_isDescent_source hn T ε i)
      have hb : z (e i).1 = z (α (e i).1) + 1 := of_decide_eq_true (e i).2
      rw [pairedRelabel_target]
      rw [show S.rotation.edge (sourceDart i) = targetDart i from paired_source i] at ha
      change rawDistance S (targetDart i) = z (α (e i).1) + c
      omega
  have hdist_vertex {m : ℕ} (M : RawOrientedPointedMap m) (x : Fin (2 * m)) :
      rawDistance M (M.rotation.vertex x) = rawDistance M x := by
    have h := rawDistance_symm_vertex M (M.rotation.vertex x)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  have hdistτ (x) : z (τ x) = z x := by
    obtain ⟨d, rfl⟩ := p.surjective x
    have ha := hdist (S.rotation.vertex d)
    have hb := hdist d
    rw [hτ] at ha
    have hc := hdist_vertex S d
    omega
  have hstep (d) : z (α d) = z d + (if sel d then -1 else 1) := by
    rcases mapDistance_step R d with hd | hd
    · have h : sel d = true := decide_eq_true hd
      rw [h]
      change z (α d) = z d + -1
      change z d = z (α d) + 1 at hd
      omega
    · have he : z (α d) = z d + 1 := hd
      have h : sel d = false := decide_eq_false (by change z d ≠ z (α d) + 1; omega)
      rw [h]
      exact he
  have hwhite (d) (hd : sel d = true) : ∃ b, sel b = true ∧
      SelectedTurn σ sel d b ∧ SelectedTurn τ sel d b := by
    obtain ⟨i, hi⟩ := e.surjective ⟨d, hd⟩
    have hd' : (e i).1 = d := congrArg Subtype.val hi
    let j := whiteVisitPerm T i
    have hR := recoveredWhiteTurn T R hTree i
    have hS := forwardWhiteTurn hn T ε i
    have hS' := selectedTurn_map p S.rotation.vertex τ hτ (isDescent S) sel hs
      (sourceDart i) (sourceDart j) hS
    rw [pairedRelabel_source, pairedRelabel_source, hd'] at hS'
    change SelectedTurn σ sel (e i).1 (e j).1 at hR
    rw [hd'] at hR
    exact ⟨(e j).1, (e j).2, hR, hS'⟩
  have hblack (d) (hd : sel d = false) : ∃ b, sel b = false ∧
      SelectedTurn (α.trans σ).symm (fun x => !sel x) d b ∧
      SelectedTurn (α.trans τ).symm (fun x => !sel x) d b := by
    have hd' : sel (α d) = true := by
      change isDescent R (R.rotation.edge d) = _
      rw [isDescent_edge]
      change (!sel d) = true
      rw [hd]
      rfl
    obtain ⟨i, hi⟩ := e.surjective ⟨α d, hd'⟩
    have hd'' : α (e i).1 = d := by
      rw [show (e i).1 = α d from congrArg Subtype.val hi, R.rotation.edge_involutive]
    let j := (blackVisitPerm T).symm i
    have hR := recoveredBlackTurn T R hTree i
    have hS := forwardBlackTurn hn T ε i
    have hS' := selectedTurn_map p (facePerm S.rotation).symm (α.trans τ).symm hface'
      (fun x => !isDescent S x) (fun x => !sel x) (fun x => congrArg Bool.not (hs x))
      (S.rotation.edge (sourceDart i)) (S.rotation.edge (sourceDart j)) hS
    rw [hα, hα, pairedRelabel_source, pairedRelabel_source, hd''] at hS'
    change SelectedTurn (α.trans σ).symm (fun x => !sel x) (α (e i).1) (α (e j).1) at hR
    rw [hd''] at hR
    refine ⟨α (e j).1, ?_, hR, hS'⟩
    change isDescent R (R.rotation.edge (e j).1) = false
    rw [isDescent_edge, (e j).2]
    rfl
  have he := rotation_eq_of_common_returns α σ τ R.rotation.edge_involutive z sel
    (fun x => by change 0 ≤ rawDistance R x; unfold rawDistance; positivity)
    (hdist_vertex R) hdistτ hstep hwhite hblack
  change ∀ d, p (S.rotation.vertex d) = σ (p d)
  intro d
  rw [hτ, he]

end BGW.RandomMaps
