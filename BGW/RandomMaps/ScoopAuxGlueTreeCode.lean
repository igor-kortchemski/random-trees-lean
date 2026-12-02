/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.ScoopAuxGlueBase
import all BGW.RandomMaps.ScoopAuxSplitTree
import all BGW.RandomMaps.ScoopAuxSplitWalk

/-!
# Reading a plane tree from its relabelled contour

Decoding the relabelled contour recovers exactly the original plane tree.
-/

noncomputable section

open BGW.PlaneTree

namespace BGW.RandomMaps.ScoopData

private theorem visitDegrees_map {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (w : B → ℕ) (seen xs : List A) :
    RawBoundaryMap.visitDegrees w (seen.map f) (xs.map f) =
      RawBoundaryMap.visitDegrees (w ∘ f) seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a xs ih =>
    have hm : f a ∈ seen.map f ↔ a ∈ seen := by
      simp only [List.mem_map, hf.eq_iff, exists_eq_right]
    have ht := ih (a :: seen)
    by_cases ha : a ∈ seen
    · simp only [List.map_cons, RawBoundaryMap.visitDegrees, hm, ite_eq_left ha] at ht ⊢
      exact ht
    · simp only [List.map_cons, RawBoundaryMap.visitDegrees, hm, ite_eq_right ha,
        Function.comp_apply]
      exact congrArg (List.cons (w (f a))) ht

private theorem closedVisitDegrees_map {A B : Type*} (f : A → B)
    (hf : Function.Injective f) (xs : List A) :
    RawBoundaryMap.closedVisitDegrees (xs.map f) = RawBoundaryMap.closedVisitDegrees xs := by
  classical
  unfold RawBoundaryMap.closedVisitDegrees
  rw [show ([] : List B) = ([] : List A).map f from rfl, visitDegrees_map f hf]
  simp only [Function.comp_def, List.count_map_of_injective _ _ hf]

private theorem shiftChild_injective : Function.Injective RawBoundaryMap.shiftChild := by
  intro u v h
  cases u <;> cases v <;> simp_all [RawBoundaryMap.shiftChild]

private theorem closedVisitDegrees_vertexContour (t : PlaneTree) :
    RawBoundaryMap.closedVisitDegrees t.vertexContour = t.degrees := by
  induction t with
  | node ts ih =>
    induction ts with
    | nil => simp [RawBoundaryMap.closedVisitDegrees, RawBoundaryMap.visitDegrees]
    | cons a ts ihTs =>
      have hhead := ih a (by simp)
      have htail := ihTs (fun t ht => ih t (List.mem_cons_of_mem _ ht))
      obtain ⟨xs, hxs⟩ := List.head?_eq_some_iff.mp (head?_vertexContour (node ts))
      let q := a.vertexContour.map (List.cons 0)
      let ys := xs.map RawBoundaryMap.shiftChild
      have hdis : List.Disjoint q ([] :: ys) := by
        intro u hu hv
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
        rcases List.mem_cons.mp hv with h | h
        · cases h
        · obtain ⟨w, _, hw⟩ := List.mem_map.mp h
          cases w <;> simp [RawBoundaryMap.shiftChild] at hw
      have hys : (node ts).vertexContour.map RawBoundaryMap.shiftChild = [] :: ys := by
        simp [hxs, ys, RawBoundaryMap.shiftChild]
      have hc : ([] :: ys).count [] = ts.length + 1 := by
        rw [← hys, show ([] : List ℕ) = RawBoundaryMap.shiftChild [] from rfl,
          List.count_map_of_injective _ _ shiftChild_injective]
        have h := count_vertexContour (node ts) [] (by simp [IsVertex])
        simpa [BGW.Looptrees.childCount, rootDegree] using h
      rw [RawBoundaryMap.prependChild_contour, hys,
        RawBoundaryMap.closedVisitDegrees_prepend_excursion hdis, ← hys,
        closedVisitDegrees_map _ shiftChild_injective, htail]
      have hcount (l : List (List ℕ)) :
          @List.count _ (@instBEqOfDecidableEq _ (Classical.decEq _)) [] l = l.count [] := by
        simp only [List.count_eq_countP]
        congr 1
        funext w
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
      rw [hcount, hys, hc]
      change (ts.length + 1) :: (RawBoundaryMap.closedVisitDegrees
        (a.vertexContour.map (List.cons 0)) ++ (node ts).degrees.tail) = _
      rw [closedVisitDegrees_map _ (fun _ _ h => (List.cons.inj h).2), hhead]
      simp

private theorem contourDegrees_vertexContour_dropLast (t : PlaneTree) (ht : 2 ≤ t.size) :
    RawBoundaryMap.contourDegrees t.vertexContour.dropLast = t.degrees := by
  have hne : t.vertexContour.dropLast ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp at hl
    omega
  obtain ⟨xs, hxs⟩ := List.head?_eq_some_iff.mp (head?_vertexContour t)
  have hhead : t.vertexContour.dropLast.head? = some [] := by
    cases xs with
    | nil =>
      have hl := congrArg List.length hxs
      simp at hl
      omega
    | cons a as => simp [hxs]
  obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hhead
  have hclosed : t.vertexContour = ([] :: ys) ++ [[]] := by
    have hl := getLast?_vertexContour t
    obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp hl
    have hpre : p = [] :: ys := by simpa [hp] using hys
    rw [hp, hpre]
  rw [hys, RawBoundaryMap.contourDegrees_of_closed_support, ← hclosed,
    closedVisitDegrees_vertexContour]

private theorem contourDegrees_map_of_injOn {A B : Type*} (f : A → B) (xs : List A)
    (hf : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    RawBoundaryMap.contourDegrees (xs.map f) = RawBoundaryMap.contourDegrees xs := by
  let g : {x // x ∈ xs} → B := fun x => f x.1
  have hg : Function.Injective g := fun a b h => Subtype.ext (hf _ a.2 _ b.2 h)
  have ha : xs.attach.map Subtype.val = xs := by simp
  have hb : xs.attach.map g = xs.map f := by simp [g]
  calc
    _ = RawBoundaryMap.contourDegrees xs.attach :=
      hb ▸ RawBoundaryMap.contourDegrees_map_injective g hg _
    _ = RawBoundaryMap.contourDegrees (xs.attach.map Subtype.val) :=
      (RawBoundaryMap.contourDegrees_map_injective _ Subtype.val_injective _).symm
    _ = _ := congrArg RawBoundaryMap.contourDegrees ha

end BGW.RandomMaps.ScoopData

end
