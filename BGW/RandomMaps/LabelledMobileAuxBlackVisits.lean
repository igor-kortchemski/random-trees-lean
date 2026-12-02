/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.SetTheory.Cardinal.NatCard
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxFaces
import all BGW.RandomMaps.LabelledMobileAuxGap
import all BGW.RandomMaps.LabelledMobileAuxGapWalk
import all BGW.RandomMaps.LabelledMobileAuxContourReturns
import all BGW.RandomMaps.LabelledMobileAuxIncidence

/-!
# Black-vertex orbits of the expanded contour

Rotating to the next visit to a white vertex and taking the preceding black visit
preserves the adjacent black vertex. The connected incidence graph and the tree's
size formula show that each black vertex gives exactly one orbit.
-/

noncomputable section
namespace BGW.RandomMaps

open BGW.PlaneTree
open BGW.Multitype.TwoType (jsExpandEven size_jsExpandEven)

private def cellWhiteCorner {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    ExpandedWhiteVertex (jsExpandEven T.1.tree) :=
  expandedWhiteCorner T.1 (sourceCorner T.1 (cellSource T i))

private theorem cellWhiteCorner_eq_iff {n K : ℕ} (T : LabelledMobileCell n K)
    (i j : Fin (n - 1)) : cellWhiteCorner T i = cellWhiteCorner T j ↔
    whiteContourLeaf T.1 (cellSource T i) = whiteContourLeaf T.1 (cellSource T j) := by
  exact (expandedLeafEquiv T.1.tree).injective.eq_iff.symm

private def cellWhiteAddress {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) : List ℕ :=
  (cellWhiteCorner T i).1.1

private def cellBlackAddress {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) : List ℕ :=
  (expandedBlackCorner T i).1.1

private theorem cellBlackAddress_ne_white {n K : ℕ} (T : LabelledMobileCell n K)
    (i j : Fin (n - 1)) : cellBlackAddress T i ≠ cellWhiteAddress T j := by
  intro h
  have hwhite := (cellWhiteCorner T j).2
  change Even (cellWhiteAddress T j).length at hwhite
  rw [← h] at hwhite
  exact (expandedBlackCorner T i).2 hwhite

private theorem white_black_dist {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    graphDist (cellWhiteAddress T i) (cellBlackAddress T i) = 1 := by
  exact List.isChain_iff_getElem.mp (isChain_vertexContour _) (2 * i.1) (blackCorner_bound T i)

private theorem black_nextWhite_dist {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    graphDist (cellBlackAddress T i) (cellWhiteAddress T (contourAdvance i 1)) = 1 := by
  let t := jsExpandEven T.1.tree
  let N := n - 1
  have hi : i.1 < N := i.2
  have hlen : t.vertexContour.length = 2 * N + 1 := by
    rw [length_vertexContour, size_jsExpandEven, T.2.1]
  have hlast : 2 * i.1 + 1 + 1 < t.vertexContour.length := by rw [hlen]; omega
  have h := List.isChain_iff_getElem.mp (isChain_vertexContour t) (2 * i.1 + 1) hlast
  change graphDist (cellBlackAddress T i) (t.vertexContour[2 * i.1 + 1 + 1]'hlast) = 1 at h
  by_cases hsucc : i.1 + 1 < N
  · have hidx : 2 * i.1 + 1 + 1 = 2 * (contourAdvance i 1).val := by
      change _ = 2 * ((i.1 + 1) % N)
      rw [Nat.mod_eq_of_lt hsucc]
      omega
    convert h using 2
    exact congrArg t.vertexContour.get (Fin.ext hidx.symm)
  · have hN : i.1 + 1 = N := by omega
    have hidx : (contourAdvance i 1).val = 0 := by change (i.1 + 1) % N = 0; rw [hN, Nat.mod_self]
    have hhead : t.vertexContour[2 * (contourAdvance i 1).val]? = some [] := by
      rw [hidx, Nat.mul_zero, ← List.head?_eq_getElem?, head?_vertexContour]
    have htail : t.vertexContour[2 * i.1 + 1 + 1]? = some [] := by
      have he := getLast?_vertexContour t
      rw [List.getLast?_eq_getElem?, hlen, show 2 * N + 1 - 1 = 2 * i.1 + 1 + 1 by omega] at he
      exact he
    have hbound : 2 * (contourAdvance i 1).val < t.vertexContour.length :=
      mobileContour_white_bound T.1 (sourceCorner T.1 (cellSource T (contourAdvance i 1)))
    have heq : (some (cellWhiteAddress T (contourAdvance i 1))) =
        some (t.vertexContour[2 * i.1 + 1 + 1]'hlast) := by
      change some (t.vertexContour[2 * (contourAdvance i 1).val]'hbound) = _
      rw [← List.getElem?_eq_getElem hbound, hhead, ← List.getElem?_eq_getElem hlast, htail]
    rw [Option.some.inj heq]
    exact h

private theorem nextWhiteVisit_preserves {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) :
    whiteContourLeaf T.1 (cellSource T (nextWhiteVisit T i)) =
      whiteContourLeaf T.1 (cellSource T i) := by
  classical
  have hmem : i ∈ whiteVisitCorners T (whiteContourLeaf T.1 (cellSource T i)) := by
    simp [whiteVisitCorners]
  have hnext := List.formPerm_apply_mem_of_mem hmem
  change nextWhiteVisit T i ∈ whiteVisitCorners T (whiteContourLeaf T.1 (cellSource T i)) at hnext
  simpa [whiteVisitCorners] using hnext

private theorem nextWhiteVisit_bijective {n K : ℕ} (T : LabelledMobileCell n K) :
    Function.Bijective (nextWhiteVisit T) := by
  have hin : Function.Injective (nextWhiteVisit T) := by
    intro i j h
    have hwhite := (nextWhiteVisit_preserves T i).symm.trans
      (h ▸ nextWhiteVisit_preserves T j)
    unfold nextWhiteVisit at h
    rw [hwhite] at h
    exact (List.formPerm _).injective h
  exact ⟨hin, Finite.surjective_of_injective hin⟩

private theorem previousBlackVisit_preserves {n K : ℕ} (T : LabelledMobileCell n K)
    (i : Fin (n - 1)) :
    expandedBlackCorner T (previousBlackVisit T i) = expandedBlackCorner T i := by
  classical
  let w := cellWhiteAddress T i
  let p (j : Fin (n - 1)) := decide (whiteContourLeaf T.1 (cellSource T j) =
    whiteContourLeaf T.1 (cellSource T i))
  obtain ⟨r, hr, _, hs, hprior⟩ := firstVisit_formPerm i p (by simp [p])
  change nextWhiteVisit T i = contourAdvance i r at hs
  have hw : cellWhiteAddress T (contourAdvance i r) = w := by
    rw [← hs]
    exact congrArg (fun v : ExpandedWhiteVertex (jsExpandEven T.1.tree) => v.1.1)
      ((cellWhiteCorner_eq_iff T _ _).mpr (nextWhiteVisit_preserves T i))
  have hnot (k : ℕ) (hk : 0 < k) (hkr : k < r) : cellWhiteAddress T (contourAdvance i k) ≠ w := by
    intro he
    have h := (cellWhiteCorner_eq_iff T _ i).mp (Subtype.ext (Subtype.ext he))
    have hp : p (contourAdvance i k) = true := decide_eq_true h
    have hh := hprior k hk hkr
    rw [hp] at hh
    contradiction
  have hbranch (k : ℕ) (hk : k < r) :
      addressBranch w (cellBlackAddress T (contourAdvance i k)) =
        addressBranch w (cellBlackAddress T i) := by
    induction k with
    | zero => rw [contourAdvance_zero]
    | succ k ih =>
      let a := contourAdvance i k
      let b := contourAdvance i (k + 1)
      have h₁ : graphDist (cellBlackAddress T a) (cellWhiteAddress T b) = 1 := by
        simpa only [a, b, contourAdvance_add] using black_nextWhite_dist T a
      have hn := hnot (k + 1) (by omega) hk
      calc
        _ = addressBranch w (cellWhiteAddress T b) :=
          (addressBranch_step (white_black_dist T b) hn (cellBlackAddress_ne_white T _ _)).symm
        _ = addressBranch w (cellBlackAddress T a) :=
          (addressBranch_step h₁ (cellBlackAddress_ne_white T _ _) hn).symm
        _ = _ := ih (by omega)
  let d := contourAdvance i (r - 1)
  have hd : d = previousBlackVisit T i := by
    apply (finRotate (n - 1)).injective
    rw [previousBlackVisit, Equiv.apply_symm_apply, contourAdvance_succ,
      show r - 1 + 1 = r by omega]
    exact hs.symm
  have hd' : contourAdvance d 1 = contourAdvance i r := by
    change contourAdvance (contourAdvance i (r - 1)) 1 = _
    rw [contourAdvance_add, show r - 1 + 1 = r by omega]
  have hdAdj : graphDist w (cellBlackAddress T d) = 1 := by
    rw [graphDist_comm, ← hw, ← hd']
    exact black_nextWhite_dist T d
  rw [← hd]
  exact Subtype.ext (Subtype.ext (addressBranch_inj_of_neighbors hdAdj (white_black_dist T i)
    (hbranch (r - 1) (by omega))))

private theorem previousBlackVisit_orbits {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (i j : Fin (n - 1)) :
    (∃ k : ℕ, (previousBlackVisit T)^[k] i = j) ↔
      expandedBlackCorner T i = expandedBlackCorner T j := by
  classical
  let N := n - 1
  let C := jsExpandEven T.1.tree
  let w (i : Fin N) := whiteContourLeaf T.1 (cellSource T i)
  let β : Equiv.Perm (Fin N) := (Equiv.ofBijective _ (nextWhiteVisit_bijective T)).trans
    (finRotate N).symm
  let g := expandedBlackCorner T
  have hβ (i : Fin N) : β i = previousBlackVisit T i := rfl
  have hw : Function.Surjective w := by
    intro u
    obtain ⟨a, ha⟩ := whiteContourLeaf_surjective T.1 (by have := T.2.1; omega) u
    exact ⟨Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) a, ha⟩
  let b := orbit β
  have hb : Function.Surjective b := Quotient.exists_rep
  have hp : ∀ i, b (β i) = b i :=
    fun i => Quotient.sound ((Equiv.Perm.SameCycle.refl β i).pow_left (n := 1))
  have hConn : (indexedIncidenceGraph w b).Connected :=
    indexedIncidenceGraph_connected_of_rotation (by dsimp [N]; omega) w b hw hb β hp
      (fun k => (congrArg w ((finRotate N).apply_symm_apply (nextWhiteVisit T k))).trans
        (nextWhiteVisit_preserves T k))
  have hsize := card_of_connected_indexedIncidenceGraph w b hConn
  have hsum : Nat.card (LeafVertex T.1.tree) + Nat.card (ExpandedBlackVertex C) = n := by
    rw [Nat.card_congr (expandedLeafEquiv T.1.tree).symm, ← Nat.card_sum,
      Nat.card_congr (Equiv.sumCompl (fun v : C.Vertex => Even v.1.length)),
      Nat.card_eq_fintype_card, BGW.ContinuumTrees.FiniteTree.card_vertex,
      show C.size = n from (size_jsExpandEven _).trans T.2.1]
  have hle : Nat.card (OrbitClass β) ≤ Nat.card (ExpandedBlackVertex C) := by
    rw [Nat.card_fin] at hsize
    dsimp only [N] at hsize
    omega
  have hiter (k : ℕ) (i : Fin N) : g ((β ^ k) i) = g i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hβ]
      exact (previousBlackVisit_preserves T _).trans ih
  let G : OrbitClass β → ExpandedBlackVertex C := Quotient.lift g (by
    intro a d h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← hk]
    exact (hiter k a).symm)
  have hG : Function.Surjective G := by
    intro v
    obtain ⟨i, rfl⟩ := expandedBlackCorner_surjective T v
    exact ⟨b i, rfl⟩
  have hcard := le_antisymm hle (Nat.card_le_card_of_surjective G hG)
  let e : OrbitClass β ≃ ExpandedBlackVertex C :=
    (Finite.equivFin (OrbitClass β)).trans (Finite.equivFinOfCardEq hcard.symm).symm
  have hin : Function.Injective G := by
    have hs : Function.Surjective (e.symm ∘ G) := e.symm.surjective.comp hG
    exact fun _ _ h => (Finite.injective_iff_surjective.mpr hs) (congrArg e.symm h)
  have hpow (k : ℕ) (a : Fin N) : (β ^ k) a = (previousBlackVisit T)^[k] a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', hβ, ih]
  constructor
  · rintro ⟨k, hk⟩
    rw [← hpow] at hk
    exact (hiter k i).symm.trans (congrArg g hk)
  · intro he
    have h := Quotient.eq.mp (hin (show G (b i) = G (b j) from he))
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, (hpow k i).symm.trans hk⟩

private theorem bdgjsRawRotation_genus_zero {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) :
    Nat.card (OrbitClass (insertedCornerPermutation hn T)) +
      Nat.card (OrbitClass ((pairedDartPerm (n - 1)).trans
        (insertedCornerPermutation hn T))) = n - 1 + 2 := by
  classical
  let C := jsExpandEven T.1.tree
  let q := (pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T)
  let f (i : Fin (n - 1)) := orbit q (targetDart i)
  let g := expandedBlackCorner T
  have hw : Nat.card (ExpandedWhiteVertex C) = K :=
    (Nat.card_congr (expandedLeafEquiv T.1.tree)).trans ((natCard_leaves _).trans T.2.2)
  have hsum : Nat.card (ExpandedWhiteVertex C) + Nat.card (ExpandedBlackVertex C) = n := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun v : C.Vertex => Even v.1.length)),
      Nat.card_eq_fintype_card, BGW.ContinuumTrees.FiniteTree.card_vertex,
      show C.size = n from (size_jsExpandEven _).trans T.2.1]
  suffices hcycles : ∀ i j, f i = f j ↔ g i = g j by
    let rep (x : OrbitClass q) := Classical.choose (face_has_targetDart hn T x)
    have hrep (x : OrbitClass q) : f (rep x) = x :=
      Classical.choose_spec (face_has_targetDart hn T x)
    let E : OrbitClass q ≃ ExpandedBlackVertex C := Equiv.ofBijective (g ∘ rep) (by
      constructor
      · intro a b h
        exact (hrep a).symm.trans (((hcycles _ _).mpr h).trans (hrep b))
      · intro b
        obtain ⟨i, rfl⟩ := expandedBlackCorner_surjective T b
        exact ⟨f i, (hcycles _ _).mp (hrep _)⟩)
    rw [Nat.card_congr (insertedOrbitEquiv hn T), Finite.card_option, natCard_leaves, T.2.2]
    change K + 1 + Nat.card (OrbitClass q) = _
    rw [Nat.card_congr E, hw] at *
    omega
  suffices hgap :
      (∀ j, cellSuccessor T ((finRotate (n - 1)).symm j) ≠ some j →
        ∃ k : ℕ, (q ^ k) (cornerHead T j) = targetDart ((finRotate (n - 1)).symm j) ∧
          ∀ l : ℕ, l < k → ∀ i, (q ^ l) (cornerHead T j) ≠ targetDart i) ∧
      (∀ i j, (∃ k : ℕ, (previousBlackVisit T)^[k] i = j) ↔ g i = g j) by
    intro i j
    exact (face_orbit_iff_iterate_of_firstReturn q (previousBlackVisit T)
      (firstReturn_of_contourGap hn T rfl hgap.1) i j).trans (hgap.2 i j)
  exact ⟨firstReturn_contourGap hn T, previousBlackVisit_orbits hn T⟩

end BGW.RandomMaps
