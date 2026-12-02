/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence
import all BGW.RandomMaps.LabelledMobileAuxInverseTree
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Relabelling the paired darts for reinsertion

An enumeration of the descents determines the relabelling of all darts. The edge
involutions commute with it, and the signed root is determined by the first descent.
-/

noncomputable section
namespace BGW.RandomMaps

private def pairedRelabelDart {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (d : Fin (2 * m)) : Fin (2 * m) :=
  let a := (e ⟨d.1 / 2, by have := d.2; omega⟩).1
  if d.1 % 2 = 0 then a else R.rotation.edge a

private theorem pairedRelabelDart_source {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (i : Fin m) :
    pairedRelabelDart R e (sourceDart i) = (e i).1 := by
  simp [pairedRelabelDart, sourceDart]

private theorem pairedRelabelDart_target {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (i : Fin m) :
    pairedRelabelDart R e (targetDart i) = R.rotation.edge (e i).1 := by
  have hi : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin m) = i := by
    apply Fin.ext
    change (2 * i.1 + 1) / 2 = i.1
    omega
  simp [pairedRelabelDart, targetDart, hi]

private theorem pairedRelabelDart_bijective {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) : Function.Bijective (pairedRelabelDart R e) := by
  have hs := pairedRelabelDart_source R e
  have ht := pairedRelabelDart_target R e
  constructor
  · intro a b hab
    obtain ⟨i, rfl | rfl⟩ := source_or_target a <;>
      obtain ⟨j, rfl | rfl⟩ := source_or_target b
    · rw [hs, hs] at hab
      exact congrArg sourceDart (e.injective (Subtype.ext hab))
    · rw [hs, ht] at hab
      have h := congrArg (isDescent R) hab
      rw [(e i).2, isDescent_edge, (e j).2] at h
      cases h
    · rw [ht, hs] at hab
      have h := congrArg (isDescent R) hab
      rw [isDescent_edge, (e i).2, (e j).2] at h
      cases h
    · rw [ht, ht] at hab
      exact congrArg targetDart (e.injective (Subtype.ext (R.rotation.edge.injective hab)))
  · intro d
    cases h : isDescent R d with
    | true =>
      obtain ⟨i, hi⟩ := e.surjective ⟨d, h⟩
      exact ⟨sourceDart i, (hs i).trans (congrArg Subtype.val hi)⟩
    | false =>
      have h' : isDescent R (R.rotation.edge d) = true := by
        rw [isDescent_edge, h]
        rfl
      obtain ⟨i, hi⟩ := e.surjective ⟨R.rotation.edge d, h'⟩
      refine ⟨targetDart i, (ht i).trans ?_⟩
      rw [show (e i).1 = R.rotation.edge d from congrArg Subtype.val hi,
        R.rotation.edge_involutive]

private def pairedRelabel {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) : Equiv.Perm (Fin (2 * m)) :=
  Equiv.ofBijective (pairedRelabelDart R e) (pairedRelabelDart_bijective R e)

private theorem pairedRelabel_source {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (i : Fin m) : pairedRelabel R e (sourceDart i) = (e i).1 :=
  pairedRelabelDart_source R e i

private theorem pairedRelabel_target {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (i : Fin m) :
    pairedRelabel R e (targetDart i) = R.rotation.edge (e i).1 :=
  pairedRelabelDart_target R e i

private theorem pairedRelabel_edge {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (d : Fin (2 * m)) :
    pairedRelabel R e (pairedDartPerm m d) = R.rotation.edge (pairedRelabel R e d) := by
  obtain ⟨i, rfl | rfl⟩ := source_or_target d
  · rw [paired_source, pairedRelabel_target, pairedRelabel_source]
  · rw [paired_target, pairedRelabel_target, pairedRelabel_source, R.rotation.edge_involutive]

private theorem pairedRelabel_root {m : ℕ} (R : RawOrientedPointedMap m)
    (e : Fin m ≃ DescendingDart R) (i : Fin m) (h : (e i).1 = rawRootSource R) :
    pairedRelabel R e (if rawRootSign R then sourceDart i else targetDart i) = R.rootDart := by
  cases hs : rawRootSign R with
  | true => rw [ite_eq_left (by decide), pairedRelabel_source, h, rawRootSource, ite_eq_left hs]
  | false =>
    rw [ite_eq_right (by decide), pairedRelabel_target, h, rawRootSource,
      ite_eq_right (by simp [hs]), R.rotation.edge_involutive]

private theorem minimal_descending_target {m : ℕ} (R : RawOrientedPointedMap m)
    (d : DescendingDart R) (h : ∀ e : DescendingDart R, rawDistance R d.1 ≤ rawDistance R e.1) :
    orbit R.rotation.vertex (R.rotation.edge d.1) = R.point := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep R.point
  change orbit R.rotation.vertex p = R.point at hp
  have hz : rawDistance R p = 0 := by simp [rawDistance, hp]
  have hn : 0 ≤ rawDistance R (R.rotation.edge p) := by unfold rawDistance; positivity
  have he : rawDistance R (R.rotation.edge p) = 1 := by
    have hstep := mapDistance_step R p
    omega
  have hdes : isDescent R (R.rotation.edge p) = true := by
    unfold isDescent
    rw [R.rotation.edge_involutive, hz, he]
    decide
  have hle := h ⟨R.rotation.edge p, hdes⟩
  change rawDistance R d.1 ≤ rawDistance R (R.rotation.edge p) at hle
  have hstep : rawDistance R d.1 = rawDistance R (R.rotation.edge d.1) + 1 :=
    of_decide_eq_true d.2
  have hnonneg : 0 ≤ rawDistance R (R.rotation.edge d.1) := by unfold rawDistance; positivity
  have hzero : rawDistance R (R.rotation.edge d.1) = 0 := by omega
  apply (mapSimpleGraph_connected R.rotation).dist_eq_zero_iff.mp
  change ((mapSimpleGraph R.rotation).dist (orbit R.rotation.vertex (R.rotation.edge d.1))
    R.point : ℤ) = 0 at hzero
  exact_mod_cast hzero

end BGW.RandomMaps
