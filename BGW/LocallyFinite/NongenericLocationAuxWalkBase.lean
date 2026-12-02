/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RealWalk
public import BGW.LocallyFinite.ForestWalkLaw
import Mathlib.Data.Fin.Rev
import Mathlib.Probability.Independence.Basic

/-!
# Finite offspring walks and coordinate transport

A coordinate-reindexing theorem for finite products, the block decomposition, and elementary
arithmetic for reversed excursion prefixes.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Probability.RealWalk

noncomputable section

private theorem measurePreserving_reindex {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m n : ℕ} (f : Fin m → Fin n)
    (hf : Function.Injective f) :
    MeasurePreserving (fun ω (j : Fin m) => ω (f j))
      (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin m => μ) := by
  have hX : iIndepFun (fun i (ω : Fin n → α) => ω i) (Measure.pi fun _ : Fin n => μ) := by
    simpa only [id_eq] using
      (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ : Fin n => id)
        (fun _ => measurable_id.aemeasurable))
  have hY := hX.precomp hf
  have hmap := hY.map_fun_eq_pi_map (fun j => (measurable_pi_apply (f j)).aemeasurable)
  refine ⟨measurable_pi_iff.mpr fun j => measurable_pi_apply (f j), ?_⟩
  rw [hmap]
  congr 1
  funext j
  simp only [Measure.pi_map_eval, measure_univ, Finset.prod_const_one, one_smul]

private def natBlock (p q : ℕ) :
    ((Fin p → ℕ) × (Fin q → ℕ)) ≃ᵐ (Fin (p + q) → ℕ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℕ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (p + q) => ℕ) finSumFinEquiv)

private theorem measurePreserving_natBlock (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p q : ℕ) : MeasurePreserving (natBlock p q)
      ((Measure.pi fun _ : Fin p => μ).prod (Measure.pi fun _ : Fin q => μ))
      (Measure.pi fun _ : Fin (p + q) => μ) :=
  (measurePreserving_piCongrLeft (α := fun _ : Fin (p + q) => ℕ)
    (μ := fun _ : Fin (p + q) => μ) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin p ⊕ Fin q => μ))

private theorem natBlock_left {p q : ℕ} (w : (Fin p → ℕ) × (Fin q → ℕ)) (i : Fin p) :
    natBlock p q w (Fin.castAdd q i) = w.1 i := by
  rw [← finSumFinEquiv_apply_left]
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin (p + q) => ℕ) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℕ)).symm w) (Sum.inl i)

private theorem natBlock_right {p q : ℕ} (w : (Fin p → ℕ) × (Fin q → ℕ)) (i : Fin q) :
    natBlock p q w (Fin.natAdd p i) = w.2 i := by
  rw [← finSumFinEquiv_apply_right]
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin (p + q) => ℕ) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℕ)).symm w) (Sum.inr i)

private theorem step_take_reverse (ds : List ℕ) (k : ℕ) :
    (((ds.reverse.map fun d : ℕ => (d : ℤ) - 1)).take k).sum =
      (ds.map (fun d : ℕ => (d : ℤ) - 1)).sum -
        ((ds.map (fun d : ℕ => (d : ℤ) - 1)).take (ds.length - k)).sum := by
  rw [List.map_reverse, List.take_reverse]
  rw [List.sum_reverse]
  rw [← List.sum_take_add_sum_drop (ds.map fun d : ℕ => (d : ℤ) - 1) (ds.length - k)]
  have hsame : (ds.map (fun d : ℕ => (d : ℤ) - 1)).length = ds.length := by simp
  rw [hsame]
  omega

private theorem step_block {p q : ℕ} (w : (Fin p → ℕ) × (Fin q → ℕ)) :
    List.ofFn (natBlock p q w) = List.ofFn w.1 ++ List.ofFn w.2 := by
  apply List.ext_getElem (by simp only [List.length_ofFn, List.length_append])
  intro k hk₁ hk₂
  simp only [List.getElem_ofFn]
  by_cases hk : k < p
  · have hk' : k < p + q := by
      simpa only [List.length_ofFn, List.length_append] using hk₂
    have hcast : (⟨k, hk'⟩ : Fin (p + q)) = Fin.castAdd q ⟨k, hk⟩ := by
      apply Fin.ext
      rfl
    change (natBlock p q w) ⟨k, hk'⟩ = _
    rw [hcast, natBlock_left w ⟨k, hk⟩]
    calc
      w.1 ⟨k, hk⟩ = (List.ofFn w.1)[k]'(by simpa only [List.length_ofFn] using hk) := by
        symm; apply List.getElem_ofFn
      _ = (List.ofFn w.1 ++ List.ofFn w.2)[k] :=
        (List.getElem_append_left (as := List.ofFn w.1) (bs := List.ofFn w.2) (i := k)
          (by simpa only [List.length_ofFn] using hk)).symm
  · have hp : p ≤ k := Nat.le_of_not_gt hk
    have hk' : k < p + q := by
      simpa only [List.length_ofFn, List.length_append] using hk₂
    let j : Fin q := ⟨k - p, by omega⟩
    have hcast : (⟨k, hk'⟩ : Fin (p + q)) = Fin.natAdd p j := by
      apply Fin.ext
      simp only [Fin.val_natAdd, j]
      omega
    change (natBlock p q w) ⟨k, hk'⟩ = _
    rw [hcast, natBlock_right w j]
    calc
      w.2 j = (List.ofFn w.2)[k - p]'(by simp only [List.length_ofFn]; omega) := by
        symm; apply List.getElem_ofFn
      _ = (List.ofFn w.1 ++ List.ofFn w.2)[k] := by
        simpa only [List.length_ofFn] using
          (List.getElem_append_right (as := List.ofFn w.1) (bs := List.ofFn w.2) (i := k)
            (by simpa only [List.length_ofFn] using hp)).symm


end

end BGW.LocallyFinite
