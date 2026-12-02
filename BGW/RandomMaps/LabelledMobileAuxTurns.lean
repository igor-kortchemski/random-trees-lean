/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxDartCycles
import all BGW.RandomMaps.LabelledMobileAuxInverseContour
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence

/-!
# Local turns in the inverse contour

The incident darts at a white vertex follow the vertex rotation. At a black vertex
they follow the inverse face rotation, retaining only the ascending boundary darts.
-/

noncomputable section
namespace BGW.RandomMaps

private def SelectedTurn {D : Type*} (p : Equiv.Perm D) (keep : D → Bool) (a b : D) : Prop :=
  ∃ middle : List D, (a :: middle ++ [b]).IsChain (fun x y => p x = y) ∧
    ∀ x ∈ middle, keep x = false

private theorem selectedTurns_filter {D : Type*} (p : Equiv.Perm D) (keep : D → Bool)
    (l : List D) (h : l.IsChain (fun x y => p x = y)) :
    (l.filter keep).IsChain (SelectedTurn p keep) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hs := ih h.tail
    cases hk : keep x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hk] : ¬ keep x)]
      exact hs
    | true =>
      rw [List.filter_cons_of_pos hk]
      apply hs.cons
      intro y hy
      change (xs.filter keep).head? = some y at hy
      rw [List.head?_filter] at hy
      obtain ⟨_, pre, post, he, hm⟩ := List.find?_eq_some_iff_append.mp hy
      refine ⟨pre, ?_, fun a ha => by simpa using hm a ha⟩
      have he' : x :: xs = (x :: pre ++ [y]) ++ post := by
        rw [he]
        simp only [List.cons_append, List.append_assoc, List.nil_append]
      rw [he'] at h
      exact h.left_of_append

private theorem dartCycle_closed_chain {D : ℕ} (p : Equiv.Perm (Fin D)) (d : Fin D) :
    (dartCycle p d ++ [d]).IsChain (fun x y => p x = y) := by
  obtain ⟨r, _, hr, _, hc⟩ := dartCycle_period p d
  have he : dartCycle p d ++ [d] = (List.range (r + 1)).map (fun i => (p ^ i) d) := by
    rw [List.range_succ, List.map_append, List.map_singleton, hr, hc]
  rw [he]
  apply List.isChain_iff_getElem.mpr
  intro i hi
  simp only [List.getElem_map, List.getElem_range, pow_succ', Equiv.Perm.mul_apply]

private theorem selectedTurn_distance {m : ℕ} (R : RawOrientedPointedMap m)
    (a b : Fin (2 * m)) (hb : isDescent R b = false)
    (h : SelectedTurn (facePerm R.rotation).symm (fun d => !isDescent R d) a b) :
    rawDistance R b ≥ rawDistance R a - 1 := by
  obtain ⟨l, hl, hkeep⟩ := h
  induction l generalizing a with
  | nil =>
    have he : (facePerm R.rotation).symm a = b := by simpa using hl
    have ha : rawDistance R (R.rotation.edge b) = rawDistance R a := by
      rw [← he, faceSymm_eq, R.rotation.edge_involutive, rawDistance_symm_vertex]
    rcases mapDistance_step R b with h | h
    · have hh : isDescent R b = true := decide_eq_true h
      rw [hb] at hh
      contradiction
    · omega
  | cons x xs ih =>
    have hpair := List.isChain_cons_cons.mp hl
    have hx : isDescent R x = true := by simpa using hkeep x List.mem_cons_self
    have hstep := rawDistance_faceSymm_of_descent R a (hpair.1.symm ▸ hx)
    rw [hpair.1] at hstep
    have hrest := ih x hpair.2 (fun d hd => hkeep d (List.mem_cons_of_mem _ hd))
    omega

private def TurnDistance {m : ℕ} (R : RawOrientedPointedMap m) (white : Bool)
    (a b : Fin (2 * m)) : Prop :=
  if white then rawDistance R b = rawDistance R a
  else rawDistance R b ≥ rawDistance R a - 1

private theorem rawMobileChildren_turns {m : ℕ} (R : RawOrientedPointedMap m)
    (root white : Bool) (d : Fin (2 * m)) (hd : isDescent R d = true) :
    ((if root then [] else [d]) ++ rawMobileChildren R root white d ++ [d]).IsChain
      (TurnDistance R white) := by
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
    have hm : ((l ++ [A d]).filter keep).IsChain
        (fun a b => TurnDistance R false (A a) (A b)) := by
      apply h.imp_of_mem_imp
      intro a b ha hb hab
      have hb' : isDescent R b = false := by
        simpa [keep] using (List.mem_filter.mp hb).2
      have ha' : isDescent R a = false := by
        simpa [keep] using (List.mem_filter.mp ha).2
      have hs₁ : rawDistance R (A a) = rawDistance R a + 1 := by
        have h := isDescent_edge R a
        rw [ha'] at h
        have hh := of_decide_eq_true h
        simpa only [R.rotation.edge_involutive] using hh
      have hs₂ : rawDistance R (A b) = rawDistance R b + 1 := by
        have h := isDescent_edge R b
        rw [hb'] at h
        have hh := of_decide_eq_true h
        simpa only [R.rotation.edge_involutive] using hh
      have hle := selectedTurn_distance R a b hb' hab
      change rawDistance R (A b) ≥ rawDistance R (A a) - 1
      omega
    have hm' := (List.isChain_map A).mpr hm
    rw [List.filter_append, List.filter_cons_of_pos hkeep, List.filter_nil, List.map_append,
      List.map_singleton, R.rotation.edge_involutive] at hm'
    exact hm'
  · have hsame : ∀ a ∈ (if root then [] else [d]) ++ rawMobileChildren R root true d ++ [d],
        rawDistance R a = rawDistance R d := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · have he : a = d := by cases root <;> simp_all
          rw [he]
        · have hs := ((rawMobileChildren_spec R root true d hd).2 a).mp ha
          exact rawDistance_eq_of_end_eq R hs.1 hd hs.2.1
      · rw [List.mem_singleton.mp ha]
    apply List.isChain_iff_getElem.mpr
    intro i hi
    change rawDistance R _ = rawDistance R _
    exact (hsame _ (List.getElem_mem hi)).trans (hsame _ (List.getElem_mem _)).symm

end BGW.RandomMaps
