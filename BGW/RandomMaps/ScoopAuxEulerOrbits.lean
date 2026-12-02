/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxBase
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Orbit counts through cycle types

This private module identifies the number of orbits of a permutation with the sum of its
nontrivial cycle count and its fixed-point count.
-/

noncomputable section

namespace BGW.RandomMaps.ScoopEuler

open Equiv Equiv.Perm

variable {D : Type*} [Fintype D] [DecidableEq D]

private def cyclePoint (f : Perm D) (c : f.cycleFactorsFinset) : D :=
  (mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support.choose

private theorem cyclePoint_mem (f : Perm D) (c : f.cycleFactorsFinset) :
    cyclePoint f c ∈ (c : Perm D).support :=
  (mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support.choose_spec

private noncomputable def orbitClassCycleEquiv (f : Perm D) :
    OrbitClass f ≃ f.cycleFactorsFinset ⊕ Function.fixedPoints f := by
  let toFun : OrbitClass f → f.cycleFactorsFinset ⊕ Function.fixedPoints f :=
    Quotient.lift (fun d => if hd : f d = d then Sum.inr ⟨d, hd⟩ else
      Sum.inl ⟨f.cycleOf d, cycleOf_mem_cycleFactorsFinset_iff.mpr
        (mem_support.mpr hd)⟩) (by
        intro a b hab
        have hfix : f a = a ↔ f b = b := hab.apply_eq_self_iff
        by_cases ha : f a = a
        · have hb : f b = b := hfix.mp ha
          simp only [ha, hb, dite_true]
          exact congrArg Sum.inr (Subtype.ext (hab.eq_of_left ha))
        · have hb : f b ≠ b := fun h => ha (hfix.mpr h)
          simp only [ha, hb, dite_false]
          exact congrArg Sum.inl (Subtype.ext hab.cycleOf_eq))
  let fromFun : f.cycleFactorsFinset ⊕ Function.fixedPoints f → OrbitClass f
    | Sum.inl c => orbit f (cyclePoint f c)
    | Sum.inr d => orbit f d.1
  refine ⟨toFun, fromFun, ?_, ?_⟩
  · intro x
    induction x using Quotient.inductionOn with
    | _ d =>
      by_cases hd : f d = d
      · simp only [fromFun, toFun, orbit, Quotient.lift_mk, hd, dite_true]
      · have hmem : f.cycleOf d ∈ f.cycleFactorsFinset :=
          cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hd)
        simp only [fromFun, toFun, orbit, Quotient.lift_mk, hd, dite_false]
        have hp := cyclePoint_mem f ⟨f.cycleOf d, hmem⟩
        change Quotient.mk _ (cyclePoint f _) = Quotient.mk _ d
        apply Quotient.sound
        exact (mem_support_cycleOf_iff.mp hp).1.symm
  · intro x
    cases x with
    | inl c =>
      have hc := (mem_support.mp (cyclePoint_mem f c))
      have heq : f.cycleOf (cyclePoint f c) = c :=
        (cycle_is_cycleOf (cyclePoint_mem f c) c.2).symm
      have hnon : f (cyclePoint f c) ≠ cyclePoint f c := by
        rw [← cycleOf_apply_self f (cyclePoint f c), heq]
        exact hc
      simp only [fromFun, toFun, orbit, Quotient.lift_mk, hnon, dite_false, heq]
    | inr d =>
      have hd : f d.1 = d.1 := d.2
      simp only [fromFun, toFun, orbit, Quotient.lift_mk, hd, dite_true]

private theorem card_orbitClass (f : Perm D) :
    Nat.card (OrbitClass f) = f.cycleType.card + Fintype.card (Function.fixedPoints f) := by
  rw [Nat.card_congr (orbitClassCycleEquiv f), Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, cycleType,
    Multiset.card_map, Finset.card]

private theorem card_fixedPoints_add_cycleType_sum (f : Perm D) :
    Fintype.card (Function.fixedPoints f) + f.cycleType.sum = Fintype.card D := by
  have h := card_fixedPoints f
  have hs := sum_cycleType_le f
  omega

omit [Fintype D] [DecidableEq D] in
private theorem card_orbitClass_conj (τ f : Perm D) :
    Nat.card (OrbitClass f) = Nat.card (OrbitClass (τ * f * τ⁻¹ : Perm D)) := by
  let e : OrbitClass f ≃ OrbitClass (τ * f * τ⁻¹ : Perm D) :=
    { toFun := Quotient.map τ (fun _ _ h => h.conj)
      invFun := Quotient.map τ.symm (fun a b h => by
        change f.SameCycle (τ.symm a) (τ.symm b)
        simpa using (Equiv.Perm.sameCycle_conj.mp h))
      left_inv := by
        intro x
        induction x using Quotient.inductionOn with
        | _ d => apply Quotient.sound; simp
      right_inv := by
        intro x
        induction x using Quotient.inductionOn with
        | _ d => apply Quotient.sound; simp }
  exact Nat.card_congr e

variable [Finite D]

omit [Fintype D] [DecidableEq D] [Finite D] in
private theorem orbit_eq {f : Perm D} {x y : D} (h : f.SameCycle x y) :
    orbit f x = orbit f y := Quotient.sound h

omit [Fintype D] [DecidableEq D] [Finite D] in
private theorem sameCycle_orbit {f : Perm D} {x y : D} (h : orbit f x = orbit f y) :
    f.SameCycle x y := Quotient.exact h

omit [Fintype D] [Finite D] in
private theorem swapMul_apply (f : Perm D) (a b x : D) :
    (Equiv.swap a b * f) x = if f x = a then b else if f x = b then a else f x := by
  simp only [mul_apply, Equiv.swap_apply_def]

omit [Fintype D] [Finite D] in
private theorem sameCycle_step_swapMul_same {f : Perm D} {a b : D}
    (hab : f.SameCycle a b) (x : D) : f.SameCycle x ((Equiv.swap a b * f) x) := by
  by_cases hxa : f x = a
  · simp only [swapMul_apply, hxa, ite_true]
    exact ((sameCycle_apply_right.mpr (SameCycle.refl f x)).trans (hxa.sameCycle f)).trans hab
  · by_cases hxb : f x = b
    · have hba : b ≠ a := fun h => hxa (hxb.trans h)
      simp only [swapMul_apply, hxb, hba, ite_false, ite_true]
      exact ((sameCycle_apply_right.mpr (SameCycle.refl f x)).trans
        (hxb.sameCycle f)).trans hab.symm
    · simp only [swapMul_apply, hxa, hxb, ite_false]
      exact sameCycle_apply_right.mpr (SameCycle.refl f x)

omit [Fintype D] in
private theorem sameCycle_swapMul_imp_sameCycle {f : Perm D} {a b : D}
    (hab : f.SameCycle a b) {x y : D} (hxy : (Equiv.swap a b * f).SameCycle x y) :
    f.SameCycle x y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n generalizing x with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ']
    rw [mul_apply]
    exact ih.trans (sameCycle_step_swapMul_same hab _)

omit [Fintype D] in
private theorem sameCycle_swapMul_of_outside {f : Perm D} {a b x y : D}
    (hxa : ¬f.SameCycle x a) (hxb : ¬f.SameCycle x b) (hxy : f.SameCycle x y) :
    (Equiv.swap a b * f).SameCycle x y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n generalizing x with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ']
    rw [mul_apply]
    have hzs : f.SameCycle x ((f ^ n) x) := (SameCycle.refl f x).pow_left.symm
    have hzn : (Equiv.swap a b * f) ((f ^ n) x) = f ((f ^ n) x) := by
      by_cases ha : f ((f ^ n) x) = a
      · exfalso
        exact hxa (hzs.trans
          ((sameCycle_apply_right.mpr (SameCycle.refl f _)).trans (ha.sameCycle f)))
      · by_cases hb : f ((f ^ n) x) = b
        · exfalso
          exact hxb (hzs.trans
            ((sameCycle_apply_right.mpr (SameCycle.refl f _)).trans (hb.sameCycle f)))
        · simp [swapMul_apply, ha, hb]
    exact (ih hxa hxb).trans <| by
      rw [← hzn]
      exact sameCycle_apply_right.mpr (SameCycle.refl _ _)

omit [Fintype D] in
private theorem sameCycle_swapMul_same_endpoints {f : Perm D} {a b x : D}
    (hax : f.SameCycle a x) :
    (Equiv.swap a b * f).SameCycle a x ∨ (Equiv.swap a b * f).SameCycle b x := by
  obtain ⟨n, rfl⟩ := hax.exists_nat_pow_eq
  clear hax
  induction n with
  | zero => exact Or.inl (SameCycle.refl _ _)
  | succ n ih =>
    rw [pow_succ']
    rw [mul_apply]
    have hstep : (Equiv.swap a b * f) ((f ^ n) a) = f ((f ^ n) a) ∨
        f ((f ^ n) a) = a ∨ f ((f ^ n) a) = b := by
      by_cases hza : f ((f ^ n) a) = a
      · exact Or.inr (Or.inl hza)
      · by_cases hzb : f ((f ^ n) a) = b
        · exact Or.inr (Or.inr hzb)
        · exact Or.inl (by simp [swapMul_apply, hza, hzb])
    rcases ih with ih | ih <;> rcases hstep with heq | ha | hb
    · exact Or.inl (by simpa only [heq] using sameCycle_apply_right.mpr ih)
    · exact Or.inl (Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle a y) ha.symm)
        (SameCycle.refl _ _))
    · exact Or.inr (Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle b y) hb.symm)
        (SameCycle.refl _ _))
    · exact Or.inr (by simpa only [heq] using sameCycle_apply_right.mpr ih)
    · exact Or.inl (Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle a y) ha.symm)
        (SameCycle.refl _ _))
    · exact Or.inr (Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle b y) hb.symm)
        (SameCycle.refl _ _))

omit [Fintype D] in
private theorem sameCycle_swapMul_forward_first {f : Perm D} {a b x : D}
    (hab : ¬f.SameCycle a b) (hax : f.SameCycle a x) :
    (Equiv.swap a b * f).SameCycle a x := by
  obtain ⟨n, rfl⟩ := hax.exists_nat_pow_eq
  clear hax
  induction n with
  | zero => exact SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ']
    rw [mul_apply]
    have hzs : f.SameCycle a ((f ^ n) a) := (SameCycle.refl f a).pow_left.symm
    have hstep : (Equiv.swap a b * f) ((f ^ n) a) = f ((f ^ n) a) ∨
        f ((f ^ n) a) = a := by
      rw [swapMul_apply]
      by_cases hza : f ((f ^ n) a) = a
      · exact Or.inr hza
      · by_cases hzb : f ((f ^ n) a) = b
        · exact (hab (hzs.trans
            ((sameCycle_apply_right.mpr (SameCycle.refl f _)).trans (hzb.sameCycle f)))).elim
        · exact Or.inl (by simp [hza, hzb])
    rcases hstep with heq | ha
    · exact by simpa only [heq] using sameCycle_apply_right.mpr ih
    · exact Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle a y) ha.symm)
        (SameCycle.refl _ _)

omit [Fintype D] in
private theorem sameCycle_swapMul_join {f : Perm D} {a b : D} (hab : ¬f.SameCycle a b) :
    (Equiv.swap a b * f).SameCycle a b := by
  have hpa : (Equiv.swap a b * f) (f.symm a) = b := by simp [swapMul_apply]
  have hpa' : (Equiv.swap a b * f).SameCycle (f.symm a) b := by
    exact ((sameCycle_apply_right.mpr (SameCycle.refl (Equiv.swap a b * f) _)).trans
      (hpa.sameCycle (Equiv.swap a b * f)))
  have hpre : f.SameCycle a (f.symm a) :=
    sameCycle_symm_apply_right.mpr (SameCycle.refl _ _)
  exact (sameCycle_swapMul_forward_first hab hpre).trans hpa'

omit [Fintype D] in
private theorem sameCycle_swapMul_forward_second {f : Perm D} {a b x : D}
    (hab : ¬f.SameCycle a b) (hbx : f.SameCycle b x) :
    (Equiv.swap a b * f).SameCycle a x := by
  have hjoin := sameCycle_swapMul_join hab
  obtain ⟨n, rfl⟩ := hbx.exists_nat_pow_eq
  clear hbx
  induction n with
  | zero => exact hjoin
  | succ n ih =>
    rw [pow_succ']
    rw [mul_apply]
    have hzs : f.SameCycle b ((f ^ n) b) := (SameCycle.refl f b).pow_left.symm
    have hstep : (Equiv.swap a b * f) ((f ^ n) b) = f ((f ^ n) b) ∨
        f ((f ^ n) b) = b := by
      rw [swapMul_apply]
      by_cases hzb : f ((f ^ n) b) = b
      · exact Or.inr hzb
      · by_cases hza : f ((f ^ n) b) = a
        · have hba : f.SameCycle b a := hzs.trans
            ((sameCycle_apply_right.mpr (SameCycle.refl f _)).trans (hza.sameCycle f))
          exact (hab hba.symm).elim
        · exact Or.inl (by simp [hza, hzb])
    rcases hstep with heq | hb
    · exact by simpa only [heq] using sameCycle_apply_right.mpr ih
    · exact Eq.mp (congrArg (fun y => (Equiv.swap a b * f).SameCycle a y) hb.symm) hjoin

private theorem card_orbitClass_swapMul_le_of_sameCycle {f : Perm D} {a b : D}
    (hab : f.SameCycle a b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) ≤ Nat.card (OrbitClass f) + 1 := by
  let g := Equiv.swap a b * f
  let F : OrbitClass g → Option (OrbitClass f) := Quotient.lift
    (fun x => if g.SameCycle a x then some (orbit f a) else
      if f.SameCycle a x then none else some (orbit f x)) (by
      intro x y hxy
      change g.SameCycle x y at hxy
      have hf : f.SameCycle x y := sameCycle_swapMul_imp_sameCycle hab hxy
      have hg : g.SameCycle a x ↔ g.SameCycle a y :=
        ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
      have hf' : f.SameCycle a x ↔ f.SameCycle a y :=
        ⟨fun h => h.trans hf, fun h => h.trans hf.symm⟩
      simp only [hg, hf', orbit_eq hf])
  have hF : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro heq
        by_cases hax : g.SameCycle a x
        · by_cases hay : g.SameCycle a y
          · exact orbit_eq (hax.symm.trans hay)
          · by_cases hfy : f.SameCycle a y
            · simp [F, hax, hay, hfy] at heq
            · have hfa : f.SameCycle a y := sameCycle_orbit (by
                simpa [F, hax, hay, hfy] using heq)
              exact (hfy hfa).elim
        · by_cases hay : g.SameCycle a y
          · by_cases hfx : f.SameCycle a x
            · simp [F, hax, hay, hfx] at heq
            · have hfa : f.SameCycle a x := sameCycle_orbit (by
                simpa [F, hax, hay, hfx] using heq.symm)
              exact (hfx hfa).elim
          · by_cases hfx : f.SameCycle a x
            · have hbx := (sameCycle_swapMul_same_endpoints hfx).resolve_left hax
              by_cases hfy : f.SameCycle a y
              · have hby := (sameCycle_swapMul_same_endpoints hfy).resolve_left hay
                exact orbit_eq (hbx.symm.trans hby)
              · simp [F, hax, hay, hfx, hfy] at heq
            · by_cases hfy : f.SameCycle a y
              · simp [F, hax, hay, hfx, hfy] at heq
              · have hxy : f.SameCycle x y := sameCycle_orbit (by
                  simpa [F, hax, hay, hfx, hfy] using heq)
                apply orbit_eq
                apply sameCycle_swapMul_of_outside
                · exact fun h => hfx h.symm
                · exact fun h => hfx (hab.trans h.symm)
                · exact hxy
  calc
    Nat.card (OrbitClass g) ≤ Nat.card (Option (OrbitClass f)) :=
      Nat.card_le_card_of_injective F hF
    _ = Nat.card (OrbitClass f) + 1 := by simp

omit [Fintype D] [Finite D] in
private theorem sameCycle_swapMul_special_step {f : Perm D} {a b x : D} :
    (f.SameCycle a x ∨ f.SameCycle b x) ↔
      f.SameCycle a ((Equiv.swap a b * f) x) ∨
        f.SameCycle b ((Equiv.swap a b * f) x) := by
  rw [swapMul_apply]
  by_cases hxa : f x = a
  · have hx : f.SameCycle a x := by
      rw [← hxa]
      exact sameCycle_apply_left.mpr (SameCycle.refl f x)
    simp only [hxa, ite_true]
    exact ⟨fun _ => Or.inr (SameCycle.refl _ _), fun _ => Or.inl hx⟩
  · by_cases hxb : f x = b
    · have hx : f.SameCycle b x := by
        rw [← hxb]
        exact sameCycle_apply_left.mpr (SameCycle.refl f x)
      have hba : b ≠ a := fun h => hxa (hxb.trans h)
      simp only [hxb, hba, ite_false, ite_true]
      exact ⟨fun _ => Or.inl (SameCycle.refl _ _), fun _ => Or.inr hx⟩
    · simp only [hxa, hxb, ite_false]
      constructor <;> intro h
      · exact h.imp (fun hx => sameCycle_apply_right.mpr hx)
          (fun hx => sameCycle_apply_right.mpr hx)
      · exact h.imp (fun hx => sameCycle_apply_right.mp hx)
          (fun hx => sameCycle_apply_right.mp hx)

omit [Fintype D] [Finite D] in
private theorem sameCycle_swapMul_special_power {f : Perm D} {a b : D} (n : ℕ) (x : D) :
    (f.SameCycle a (((Equiv.swap a b * f) ^ n) x) ∨
      f.SameCycle b (((Equiv.swap a b * f) ^ n) x)) ↔
        (f.SameCycle a x ∨ f.SameCycle b x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hp : ((Equiv.swap a b * f) ^ (n + 1)) x =
        (Equiv.swap a b * f) (((Equiv.swap a b * f) ^ n) x) := by
      simp only [pow_succ', mul_apply]
    rw [hp]
    exact (sameCycle_swapMul_special_step (f := f) (a := a) (b := b)
      (x := ((Equiv.swap a b * f) ^ n) x)).symm.trans (ih x)

omit [Fintype D] [Finite D] in
private theorem sameCycle_swapMul_step_outside {f : Perm D} {a b x : D}
    (hx : ¬(f.SameCycle a x ∨ f.SameCycle b x)) :
    f.SameCycle x ((Equiv.swap a b * f) x) := by
  by_cases ha : f x = a
  · exfalso
    exact hx (Or.inl (((sameCycle_apply_right.mpr (SameCycle.refl f x)).trans
      (ha.sameCycle f)).symm))
  · by_cases hb : f x = b
    · exfalso
      exact hx (Or.inr (((sameCycle_apply_right.mpr (SameCycle.refl f x)).trans
        (hb.sameCycle f)).symm))
    · simp only [swapMul_apply, ha, hb, ite_false]
      exact sameCycle_apply_right.mpr (SameCycle.refl f x)

omit [Fintype D] in
private theorem sameCycle_swapMul_outside_iff {f : Perm D} {a b x y : D}
    (hx : ¬(f.SameCycle a x ∨ f.SameCycle b x)) :
    (Equiv.swap a b * f).SameCycle x y ↔ f.SameCycle x y := by
  constructor
  · intro hxy
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction n generalizing x with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ']
      rw [mul_apply]
      have hz : ¬(f.SameCycle a (((Equiv.swap a b * f) ^ n) x) ∨
          f.SameCycle b (((Equiv.swap a b * f) ^ n) x)) := by
        simpa only [sameCycle_swapMul_special_power] using hx
      exact (ih hx).trans (sameCycle_swapMul_step_outside hz)
  · exact sameCycle_swapMul_of_outside
      (fun h => hx (Or.inl h.symm)) (fun h => hx (Or.inr h.symm))

private theorem card_orbitClass_swapMul_le_of_not_sameCycle {f : Perm D} {a b : D}
    (hab : ¬f.SameCycle a b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) ≤ Nat.card (OrbitClass f) := by
  let g := Equiv.swap a b * f
  let Q : D → Prop := fun x => f.SameCycle a x ∨ f.SameCycle b x
  have hQpow (n : ℕ) (x : D) : Q ((g ^ n) x) ↔ Q x :=
    sameCycle_swapMul_special_power n x
  let F : OrbitClass g → OrbitClass f := Quotient.lift
    (fun x => if Q x then orbit f a else orbit f x) (by
      intro x y hxy
      change g.SameCycle x y at hxy
      obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
      have hq : Q ((g ^ n) x) ↔ Q y := by rw [hn]
      have hqxy : Q x ↔ Q y := (hQpow n x).symm.trans hq
      by_cases hx : Q x
      · have hy : Q y := hqxy.mp hx
        simp [hx, hy]
      · have hy : ¬Q y := fun h => hx (hqxy.mpr h)
        have hf : f.SameCycle x y :=
          (sameCycle_swapMul_outside_iff hx).mp hxy
        simp [hx, hy, orbit_eq hf])
  have hF : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro heq
        by_cases hx : Q x
        · by_cases hy : Q y
          · have hgx : g.SameCycle a x := hx.elim
              (sameCycle_swapMul_forward_first hab)
              (sameCycle_swapMul_forward_second hab)
            have hgy : g.SameCycle a y := hy.elim
              (sameCycle_swapMul_forward_first hab)
              (sameCycle_swapMul_forward_second hab)
            exact orbit_eq (hgx.symm.trans hgy)
          · exfalso
            apply hy
            left
            exact sameCycle_orbit (by simpa [F, hx, hy] using heq)
        · by_cases hy : Q y
          · exfalso
            apply hx
            left
            exact sameCycle_orbit (by simpa [F, hx, hy] using heq.symm)
          · apply orbit_eq
            apply (sameCycle_swapMul_outside_iff hx).mpr
            exact sameCycle_orbit (by simpa [F, hx, hy] using heq)
  exact Nat.card_le_card_of_injective F hF

private theorem card_orbitClass_swapMul_le (f : Perm D) (a b : D) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) ≤ Nat.card (OrbitClass f) + 1 := by
  by_cases hab : f.SameCycle a b
  · exact card_orbitClass_swapMul_le_of_sameCycle hab
  · exact (card_orbitClass_swapMul_le_of_not_sameCycle hab).trans (Nat.le_add_right _ _)

private theorem card_orbitClass_le_swapMul_of_sameCycle {f : Perm D} {a b : D}
    (hab : f.SameCycle a b) : Nat.card (OrbitClass f) ≤
      Nat.card (OrbitClass (Equiv.swap a b * f)) := by
  let g := Equiv.swap a b * f
  let F : OrbitClass f → OrbitClass g := Quotient.lift
    (fun x => if f.SameCycle a x then orbit g a else orbit g x) (by
      intro x y hxy
      change f.SameCycle x y at hxy
      have hx : f.SameCycle a x ↔ f.SameCycle a y :=
        ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
      by_cases hax : f.SameCycle a x
      · have hay : f.SameCycle a y := hx.mp hax
        simp [hax, hay]
      · have hay : ¬f.SameCycle a y := fun h => hax (hx.mpr h)
        have hyx : g.SameCycle y x := sameCycle_swapMul_of_outside
          (fun h => hay h.symm) (fun h => hay (hab.trans h.symm)) hxy.symm
        simp [hax, hay, orbit_eq hyx.symm])
  have hF : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro heq
        by_cases hax : f.SameCycle a x
        · by_cases hay : f.SameCycle a y
          · exact orbit_eq (hax.symm.trans hay)
          · exfalso
            apply hay
            apply sameCycle_swapMul_imp_sameCycle hab
            exact sameCycle_orbit (by simpa [F, hax, hay] using heq)
        · by_cases hay : f.SameCycle a y
          · exfalso
            apply hax
            apply sameCycle_swapMul_imp_sameCycle hab
            exact sameCycle_orbit (by simpa [F, hax, hay] using heq.symm)
          · apply orbit_eq
            apply sameCycle_swapMul_imp_sameCycle hab
            exact sameCycle_orbit (by simpa [F, hax, hay] using heq)
  exact Nat.card_le_card_of_injective F hF

omit [Finite D] in
private theorem sign_orbitClass (f : Perm D) :
    sign f = (-1 : ℤˣ) ^ (Fintype.card D + Nat.card (OrbitClass f)) := by
  have h := card_fixedPoints_add_cycleType_sum f
  have hexp : Fintype.card D + Nat.card (OrbitClass f) =
      f.cycleType.sum + f.cycleType.card + 2 * Fintype.card (Function.fixedPoints f) := by
    rw [card_orbitClass]
    omega
  rw [sign_of_cycleType, hexp]
  simp only [pow_add,
    (show Even (2 * Fintype.card (Function.fixedPoints f)) from
      ⟨Fintype.card (Function.fixedPoints f), by omega⟩).neg_one_pow, mul_one]

omit [Finite D] in
private theorem card_orbitClass_swapMul_ne {f : Perm D} {a b : D} (hab : a ≠ b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) ≠ Nat.card (OrbitClass f) := by
  intro hc
  have hs : sign (Equiv.swap a b * f) = -sign f := by simp [Perm.sign_mul, sign_swap hab]
  rw [sign_orbitClass, sign_orbitClass, hc] at hs
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (Fintype.card D + Nat.card (OrbitClass f))) with h | h
  · rw [h] at hs
    exact (show (1 : ℤˣ) ≠ -1 by decide) hs
  · rw [h] at hs
    exact (show (-1 : ℤˣ) ≠ 1 by decide) hs

private theorem card_orbitClass_swapMul_eq_add_one {f : Perm D} {a b : D} (hab : a ≠ b)
    (hsame : f.SameCycle a b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) = Nat.card (OrbitClass f) + 1 := by
  have hle := card_orbitClass_swapMul_le f a b
  have hback : Nat.card (OrbitClass f) ≤ Nat.card (OrbitClass (Equiv.swap a b * f)) + 1 := by
    have h := card_orbitClass_swapMul_le (Equiv.swap a b * f) a b
    simpa [mul_assoc] using h
  have hne := card_orbitClass_swapMul_ne (f := f) hab
  have hsplit := card_orbitClass_le_swapMul_of_sameCycle hsame
  omega

private theorem card_orbitClass_swapMul_eq_add_one_rev {f : Perm D} {a b : D} (hab : a ≠ b)
    (hsame : ¬f.SameCycle a b) :
    Nat.card (OrbitClass (Equiv.swap a b * f)) + 1 = Nat.card (OrbitClass f) := by
  have hle := card_orbitClass_swapMul_le f a b
  have hback : Nat.card (OrbitClass f) ≤ Nat.card (OrbitClass (Equiv.swap a b * f)) + 1 := by
    have h := card_orbitClass_swapMul_le (Equiv.swap a b * f) a b
    simpa [mul_assoc] using h
  have hne := card_orbitClass_swapMul_ne (f := f) hab
  have hmerge := card_orbitClass_swapMul_le_of_not_sameCycle hsame
  omega

private theorem exists_swap_list_of_sq_eq_one (f : Perm D) (hf : f ^ 2 = 1) :
    ∃ l : List (D × D), (∀ p ∈ l, p.1 ≠ p.2) ∧
      (l.map fun p => Equiv.swap p.1 p.2).prod = f ∧ 2 * l.length = f.support.card := by
  induction f using cycle_induction_on with
  | base_one => exact ⟨[], by simp⟩
  | base_cycles f hc =>
    let x := hc.nonempty_support.choose
    have hxs : x ∈ f.support := hc.nonempty_support.choose_spec
    have hx : f x ≠ x := mem_support.mp hxs
    have hxx : f (f x) = x := by
      have h := congrArg (fun g : Perm D => g x) hf
      simpa [pow_two, mul_apply] using h
    have hswap : f = Equiv.swap x (f x) := hc.eq_swap_of_apply_apply_eq_self hx hxx
    refine ⟨[(x, f x)], ?_, ?_, ?_⟩
    · simpa using hx.symm
    · simpa using hswap.symm
    · rw [hswap]
      simp only [List.length_singleton, Nat.mul_one]
      symm
      exact Perm.card_support_eq_two.mpr (Perm.swap_isSwap_iff.mpr hx.symm)
  | induction_disjoint f g hdisj hc ihf ihg =>
    have hsq : (f ^ 2) * (g ^ 2) = 1 := by
      rw [← hdisj.commute.mul_pow]
      exact hf
    have hs := (Disjoint.mul_eq_one_iff (hdisj.pow_disjoint_pow 2 2)).mp hsq
    obtain ⟨lf, hlf, hpf, hcf⟩ := ihf hs.1
    obtain ⟨lg, hlg, hpg, hcg⟩ := ihg hs.2
    refine ⟨lf ++ lg, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hlf p hp
      · exact hlg p hp
    · rw [List.map_append, List.prod_append, hpf, hpg]
    · rw [List.length_append, hdisj.card_support_mul]
      omega

end BGW.RandomMaps.ScoopEuler
