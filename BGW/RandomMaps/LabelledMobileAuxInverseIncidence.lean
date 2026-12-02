/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.SetTheory.Cardinal.NatCard
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxIncidence
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-!
# Connectivity of the inverse incidences

The backward walk around a face climbs until it reaches an ascending dart. Working
from the largest distance downward shows that the incidence component is constant
around each original map vertex, and then across the whole map.
-/

noncomputable section
namespace BGW.RandomMaps

private theorem rotation_first_positive {D : Type*} [Finite D] (p : Equiv.Perm D)
    (d : D) (P : D → Prop) (hd : P d) :
    ∃ k : ℕ, 0 < k ∧ P ((p ^ k) d) ∧ ∀ j : ℕ, 0 < j → j < k → ¬ P ((p ^ j) d) := by
  classical
  let hex : ∃ k : ℕ, 0 < k ∧ P ((p ^ k) d) :=
    ⟨orderOf p, orderOf_pos p, by simpa only [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j hj h hP => Nat.find_min hex h ⟨hj, hP⟩⟩

private theorem rawDistance_symm_vertex {m : ℕ} (R : RawOrientedPointedMap m)
    (d : Fin (2 * m)) : rawDistance R (R.rotation.vertex.symm d) = rawDistance R d := by
  have horbit : orbit R.rotation.vertex (R.rotation.vertex.symm d) = orbit R.rotation.vertex d :=
    Quotient.sound ((Equiv.Perm.SameCycle.refl R.rotation.vertex d).symm_apply_left)
  unfold rawDistance
  rw [horbit]

private theorem isDescent_edge {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    isDescent R (R.rotation.edge d) = !isDescent R d := by
  obtain h | h := mapDistance_step R d
  · have hd : isDescent R d = true := decide_eq_true h
    have he : isDescent R (R.rotation.edge d) = false := by
      unfold isDescent
      rw [R.rotation.edge_involutive]
      exact decide_eq_false (by omega)
    rw [hd, he]
    rfl
  · have hd : isDescent R d = false := decide_eq_false (by omega)
    have he : isDescent R (R.rotation.edge d) = true := by
      unfold isDescent
      rw [R.rotation.edge_involutive]
      exact decide_eq_true h
    rw [hd, he]
    rfl

private theorem faceSymm_eq {m : ℕ} (R : BDGJSRotationSystem m) (d : Fin (2 * m)) :
    (facePerm R).symm d = R.edge (R.vertex.symm d) := by
  apply (facePerm R).injective
  rw [Equiv.apply_symm_apply]
  change d = R.vertex (R.edge (R.edge (R.vertex.symm d)))
  rw [R.edge_involutive, Equiv.apply_symm_apply]

private theorem rawDistance_faceSymm_of_descent {m : ℕ} (R : RawOrientedPointedMap m)
    (d : Fin (2 * m)) (h : isDescent R ((facePerm R.rotation).symm d) = true) :
    rawDistance R ((facePerm R.rotation).symm d) = rawDistance R d + 1 := by
  have h' : rawDistance R ((facePerm R.rotation).symm d) =
      rawDistance R (R.rotation.edge ((facePerm R.rotation).symm d)) + 1 := of_decide_eq_true h
  rw [faceSymm_eq, R.rotation.edge_involutive, rawDistance_symm_vertex] at h'
  simpa only [faceSymm_eq] using h'

private theorem inverseIncidence_rotational_invariant {m : ℕ} (R : RawOrientedPointedMap m)
    {X : Type*} (c : Fin (2 * m) → X) (he : ∀ d, c (R.rotation.edge d) = c d)
    (hv : ∀ a b, isDescent R a = true → isDescent R b = true →
      R.rotation.vertex.SameCycle a b → c a = c b)
    (hf : ∀ a b, isDescent R a = false → isDescent R b = false →
      (facePerm R.rotation).SameCycle a b → c a = c b) :
    ∀ d, c (R.rotation.vertex.symm d) = c d := by
  classical
  let s := R.rotation.vertex
  let q := facePerm R.rotation
  let z : Fin (2 * m) → ℕ := fun d => (mapSimpleGraph R.rotation).dist
    (orbit R.rotation.vertex d) R.point
  let M := Finset.univ.sup z
  have hz (d : Fin (2 * m)) : (z d : ℤ) = rawDistance R d := rfl
  have hM (d : Fin (2 * m)) : z d ≤ M := Finset.le_sup (Finset.mem_univ d)
  have hstep (d : Fin (2 * m)) (hd : isDescent R (q.symm d) = true) : z (q.symm d) = z d + 1 := by
    have hh : (z (q.symm d) : ℤ) = (z d : ℤ) + 1 :=
      rawDistance_faceSymm_of_descent R d hd
    exact_mod_cast hh
  have hdv (d : Fin (2 * m)) : z (s.symm d) = z d := by
    have h := rawDistance_symm_vertex R d
    rw [← hz, ← hz] at h
    exact_mod_cast h
  suffices hall : ∀ k d, M - z d = k → c (s.symm d) = c d by
    intro d
    exact hall _ d rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have htarget (a : Fin (2 * m)) (ha : M - z a = k) (hd : isDescent R a = false) :
        c (s.symm a) = c a := by
      obtain ⟨r, hr, hlast, hprior⟩ := rotation_first_positive q.symm a
        (fun b => isDescent R b = false) hd
      have hdesc (j : ℕ) (hj : 0 < j) (hjr : j < r) : isDescent R ((q.symm ^ j) a) = true := by
        cases heq : isDescent R ((q.symm ^ j) a) with
        | false => exact (hprior j hj hjr heq).elim
        | true => rfl
      have hclimb (j : ℕ) (hj : j < r) : z ((q.symm ^ j) a) = z a + j := by
        induction j with
        | zero => simp
        | succ j hin =>
          have h := hstep ((q.symm ^ j) a) (by
            rw [← Equiv.Perm.mul_apply, ← pow_succ']
            exact hdesc _ (Nat.succ_pos _) hj)
          rw [pow_succ', Equiv.Perm.mul_apply, h, hin (by omega)]
          omega
      have hcolor (j : ℕ) (hj : j < r) : c ((q.symm ^ (j + 1)) a) = c (q.symm a) := by
        induction j with
        | zero => rw [Nat.zero_add, pow_one]
        | succ j hin =>
          let b := (q.symm ^ (j + 1)) a
          have hb : z b = z a + (j + 1) := hclimb _ hj
          have hbM := hM b
          have hlt : M - z b < k := by omega
          rw [pow_succ', Equiv.Perm.mul_apply, faceSymm_eq, he, ih _ hlt b rfl, hin (by omega)]
      have hcyc : q.SameCycle a ((q.symm ^ r) a) := by
        apply Equiv.Perm.SameCycle.of_inv
        exact (Equiv.Perm.SameCycle.refl q.symm a).pow_right (n := r)
      have hfinal := (hcolor (r - 1) (by omega))
      rw [show r - 1 + 1 = r by omega] at hfinal
      calc
        c (s.symm a) = c (q.symm a) := by
          rw [show q.symm a = R.rotation.edge (s.symm a) from faceSymm_eq _ _]
          exact (he _).symm
        _ = c ((q.symm ^ r) a) := hfinal.symm
        _ = c a := (hf a _ hd hlast hcyc).symm
    intro d hd
    cases hD : isDescent R d with
    | false => exact htarget d hd hD
    | true =>
      obtain ⟨r, hr, hlast, hprior⟩ := rotation_first_positive s.symm d
        (fun a => isDescent R a = true) hD
      have hdist (j : ℕ) : z ((s.symm ^ j) d) = z d := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, hdv, ih]
      have hcolor (j : ℕ) (hj : j < r) : c ((s.symm ^ (j + 1)) d) = c (s.symm d) := by
        induction j with
        | zero => rw [Nat.zero_add, pow_one]
        | succ j hin =>
          let a := (s.symm ^ (j + 1)) d
          have ha : M - z a = k := by rw [show z a = z d from hdist (j + 1), hd]
          have has : isDescent R a = false := Bool.eq_false_iff.mpr (hprior _ (by omega) hj)
          rw [pow_succ', Equiv.Perm.mul_apply, htarget a ha has, hin (by omega)]
      have hcyc : s.SameCycle d ((s.symm ^ r) d) := by
        apply Equiv.Perm.SameCycle.of_inv
        exact (Equiv.Perm.SameCycle.refl s.symm d).pow_right (n := r)
      have hfinal := hcolor (r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega] at hfinal
      exact hfinal.symm.trans (hv d _ hD hlast hcyc).symm

end BGW.RandomMaps
