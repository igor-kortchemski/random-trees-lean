/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxTurns
import all BGW.RandomMaps.LabelledMobileAuxDartCycles
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence

/-!
# First returns around an incidence

The order of incident darts is the first-return order of the vertex rotation at
white endpoints and the reversed face rotation at black endpoints.
-/

noncomputable section
namespace BGW.RandomMaps

private theorem selectedTurn_iff_powers {D : Type*} (q : Equiv.Perm D) (keep : D → Bool)
    (a b : D) : SelectedTurn q keep a b ↔
      ∃ k : ℕ, 0 < k ∧ (q ^ k) a = b ∧
        ∀ r : ℕ, 0 < r → r < k → keep ((q ^ r) a) = false := by
  let X (l : List D) := a :: (l ++ [b])
  have hpow (l : List D) (hc : (X l).IsChain (fun x y => q x = y))
      (i : ℕ) (hi : i < (X l).length) : (X l)[i] = (q ^ i) a := by
    induction i with
    | zero => simp [X]
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih (by omega)]
      exact (List.isChain_iff_getElem.mp hc i hi).symm
  constructor
  · rintro ⟨l, hc, hm⟩
    let k := l.length + 1
    have hlen : (X l).length = k + 1 := by simp [X, k, Nat.add_comm]
    have hk : (X l)[k]'(by omega) = b := by
      simp [X, k, List.getElem_append_right (Nat.le_refl l.length)]
    refine ⟨k, by omega, (hpow l hc k (by omega)).symm.trans hk, ?_⟩
    intro r hr hlt
    rw [← hpow l hc r (by omega)]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hi : i < l.length := by omega
    change keep ((l ++ [b])[i]'(by simp; omega)) = false
    rw [List.getElem_append_left hi]
    exact hm _ (List.getElem_mem hi)
  · rintro ⟨k, hk, hb, hprev⟩
    let f (i : ℕ) := (q ^ i) a
    let l := (List.range (k - 1)).map (fun i => f (i + 1))
    refine ⟨l, ?_, ?_⟩
    · have he : X l = (List.range (k + 1)).map f := by
        rw [List.range_succ, List.map_append, List.map_singleton,
          show f k = b from hb]
        have hk' : k - 1 + 1 = k := by omega
        conv_rhs => rw [← hk', List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [X, l, f]
      change (X l).IsChain _
      rw [he]
      apply List.isChain_iff_getElem.mpr
      intro i hi
      simp only [List.getElem_map, List.getElem_range, f, pow_succ', Equiv.Perm.mul_apply]
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' := List.mem_range.mp hi
      exact hprev (i + 1) (by omega) (by omega)

private theorem selectedTurn_unique {D : Type*} {p : Equiv.Perm D} {keep : D → Bool}
    {a b c : D} (hb : keep b = true) (hc : keep c = true)
    (h₁ : SelectedTurn p keep a b) (h₂ : SelectedTurn p keep a c) : b = c := by
  obtain ⟨j, hj, hbj, hpriorj⟩ := (selectedTurn_iff_powers p keep a b).mp h₁
  obtain ⟨k, hk, hck, hpriork⟩ := (selectedTurn_iff_powers p keep a c).mp h₂
  have he : j = k := by
    rcases lt_trichotomy j k with hlt | h | hlt
    · have hh := hpriork j hj hlt
      rw [hbj, hb] at hh
      cases hh
    · exact h
    · have hh := hpriorj k hk hlt
      rw [hck, hc] at hh
      cases hh
  rw [he] at hbj
  exact hbj.symm.trans hck

private def IncidenceTurn {m : ℕ} (R : RawOrientedPointedMap m) (white : Bool)
    (a b : Fin (2 * m)) : Prop :=
  if white then SelectedTurn R.rotation.vertex (isDescent R) a b
  else SelectedTurn (facePerm R.rotation).symm (fun e => !isDescent R e)
    (R.rotation.edge a) (R.rotation.edge b)

private theorem rawMobileChildren_order {m : ℕ} (R : RawOrientedPointedMap m)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true) :
    ((if root then [] else [d]) ++ rawMobileChildren R root white d ++ [d]).IsChain
      (IncidenceTurn R white) := by
  let A := R.rotation.edge
  let q := facePerm R.rotation
  cases white
  · let keep := fun e => !isDescent R e
    let l := dartCycle q.symm (A d)
    have hAd : isDescent R (A d) = false := by rw [isDescent_edge, hd]; rfl
    have hkeep : keep (A d) = true := by simp [keep, hAd]
    let c := (l.filter keep).map A
    have hhead : ∃ cs, c = d :: cs := by
      unfold c l dartCycle
      rw [List.filter_cons_of_pos hkeep, List.map_cons, R.rotation.edge_involutive]
      exact ⟨_, rfl⟩
    have hraw : rawMobileChildren R root false d = if root then c else c.drop 1 := by
      have hc : c = (l.map A).filter (isDescent R) := by
        rw [List.filter_map]
        have he : keep = isDescent R ∘ A := funext (fun a => (isDescent_edge R a).symm)
        dsimp only [c]
        rw [he]
      rw [hc]
      rfl
    have heq : (if root then [] else [d]) ++ rawMobileChildren R root false d = c := by
      obtain ⟨cs, hcs⟩ := hhead
      cases root <;> simp [hraw, hcs]
    rw [heq]
    have h := selectedTurns_filter q.symm keep (l ++ [A d]) (dartCycle_closed_chain q.symm (A d))
    have hAA (a : Fin (2 * m)) : A (A a) = a := R.rotation.edge_involutive a
    have hm : (((l ++ [A d]).filter keep).map A).IsChain (IncidenceTurn R false) := by
      apply (List.isChain_map A).mpr
      exact h.imp (fun a b hab => by
        change SelectedTurn q.symm keep (A (A a)) (A (A b))
        rwa [hAA, hAA])
    rw [List.filter_append, List.filter_cons_of_pos hkeep, List.filter_nil, List.map_append,
      List.map_singleton, R.rotation.edge_involutive] at hm
    exact hm
  · let l := dartCycle R.rotation.vertex d
    have hhead : ∃ cs, l.filter (isDescent R) = d :: cs := by
      unfold l dartCycle
      rw [List.filter_cons_of_pos hd]
      exact ⟨_, rfl⟩
    have hraw : (if root then [] else [d]) ++ rawMobileChildren R root true d =
        l.filter (isDescent R) := by
      obtain ⟨cs, hcs⟩ := hhead
      cases root
      · change [d] ++ (l.filter (isDescent R)).drop 1 = _
        rw [hcs]
        rfl
      · rfl
    rw [hraw]
    have h := selectedTurns_filter R.rotation.vertex (isDescent R) (l ++ [d])
      (dartCycle_closed_chain R.rotation.vertex d)
    rwa [List.filter_append, List.filter_cons_of_pos hd, List.filter_nil] at h

end BGW.RandomMaps
