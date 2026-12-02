/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence

/-!
# Counting ascending darts in a face

The change in distance sums to zero on a face cycle, and each edge step changes
distance by one. Thus the ascending darts count half the degree.
-/

open scoped BigOperators

noncomputable section
namespace BGW.RandomMaps

private theorem face_card_twice_ascents {m : ℕ} (R : RawOrientedPointedMap m)
    (f : OrbitClass (facePerm R.rotation)) :
    Nat.card {d // orbit (facePerm R.rotation) d = f} =
      2 * Nat.card {d // orbit (facePerm R.rotation) d = f ∧ isDescent R d = false} := by
  classical
  let q := facePerm R.rotation
  let F := {d // orbit q d = f}
  have hq (d : Fin (2 * m)) : orbit q (q d) = orbit q d :=
    Quotient.sound ((Equiv.Perm.SameCycle.refl q d).pow_left (n := 1))
  let e : F ≃ F :=
    { toFun := fun d => ⟨q d.1, (hq d.1).trans d.2⟩
      invFun := fun d => ⟨q.symm d.1, by
        have he := hq (q.symm d.1)
        rw [Equiv.apply_symm_apply] at he
        exact he.symm.trans d.2⟩
      left_inv := fun d => Subtype.ext (q.symm_apply_apply d.1)
      right_inv := fun d => Subtype.ext (q.apply_symm_apply d.1) }
  let z (d : F) := rawDistance R d.1
  let p (d : F) : Prop := isDescent R d.1 = false
  let : DecidablePred p := fun d => inferInstanceAs (Decidable (isDescent R d.1 = false))
  have hstep (d : F) : z (e d) - z d = if p d then (1 : ℤ) else -1 := by
    have ht : z (e d) = rawDistance R (R.rotation.edge d.1) := by
      change rawDistance R (R.rotation.vertex (R.rotation.edge d.1)) = _
      simpa only [Equiv.symm_apply_apply] using
        (rawDistance_symm_vertex R (R.rotation.vertex (R.rotation.edge d.1))).symm
    rcases mapDistance_step R d.1 with h | h
    · have hd : isDescent R d.1 = true := decide_eq_true h
      have hnp : ¬ p d := by simp [p, hd]
      rw [ht, ite_eq_right hnp]
      change _ - rawDistance R d.1 = _
      omega
    · have hd : isDescent R d.1 = false := decide_eq_false (by omega)
      have hp : p d := hd
      rw [ht, ite_eq_left hp]
      change _ - rawDistance R d.1 = _
      omega
  have hz : ∑ d : F, (if p d then (1 : ℤ) else -1) = 0 := by
    simp only [← hstep, Finset.sum_sub_distrib, Equiv.sum_comp e z, sub_self]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const] at hz
  simp only [nsmul_eq_mul, mul_one, mul_neg, ← sub_eq_add_neg] at hz
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F)) (p := p)
  let E : {d : F // p d} ≃ {d // orbit q d = f ∧ isDescent R d = false} :=
    { toFun := fun d => ⟨d.1.1, d.1.2, d.2⟩
      invFun := fun d => ⟨⟨d.1, d.2.1⟩, d.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card F = 2 * Nat.card {d // orbit q d = f ∧ isDescent R d = false}
  have hA : Nat.card {d : F // p d} = (Finset.univ.filter p).card :=
    Nat.card_eq_fintype_card.trans (Fintype.card_subtype p)
  rw [Finset.card_univ] at hc
  let A := (Finset.univ : Finset F).filter p
  let B := (Finset.univ : Finset F).filter fun d => ¬ p d
  have hbal : (A.card : ℤ) - (B.card : ℤ) = 0 := hz
  have hc' : A.card + B.card = Fintype.card F := hc
  have hb : Fintype.card F = 2 * A.card := by omega
  exact Nat.card_eq_fintype_card.trans
    (hb.trans (congrArg (2 * ·) (hA.symm.trans (Nat.card_congr E))))

end BGW.RandomMaps
