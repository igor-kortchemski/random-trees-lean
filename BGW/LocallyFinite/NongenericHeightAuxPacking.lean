/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericAttachedIndependence
public import BGW.Tree.VertexFinite
public import BGW.MetricMeasure.ScaledGHDist

/-! The deterministic GH packing estimates for tree heights. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open Set Metric GromovHausdorff
open BGW.PlaneTree BGW.MetricMeasure

private theorem card_le_of_near_GH {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (q : GHSpace) {ε : ℝ} (hnear : dist (toGHSpace X) q < ε)
    {S : Set q.Rep} (hS : S.Finite)
    (hcover : (Set.univ : Set q.Rep) ⊆ ⋃ y ∈ S, ball y ε)
    {ι : Type*} (x : ι → X) (hsep : Pairwise fun i j => 4 * ε ≤ dist (x i) (x j)) :
    Nat.card ι ≤ Nat.card S := by
  classical
  let _ := hS.to_subtype
  obtain ⟨Φ, Ψ, hΦ, hΨ, hgh⟩ := ghDist_eq_hausdorffDist X q.Rep
  have hh : hausdorffDist (range Φ) (range Ψ) < ε := by
    rw [← hgh, ghDist, q.toGHSpace_rep]
    exact hnear
  have hfin : hausdorffEDist (range Φ) (range Ψ) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded
      (range_nonempty _) (range_nonempty _)
      (isCompact_range hΦ.continuous).isBounded (isCompact_range hΨ.continuous).isBounded
  have h (i : ι) : ∃ y : S, dist (Φ (x i)) (Ψ y) < 2 * ε := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ :=
      exists_dist_lt_of_hausdorffDist_lt (mem_range_self (x i)) hh hfin
    obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.mp (hcover (mem_univ z))
    exact ⟨⟨y, hy⟩, (dist_triangle _ (Ψ z) _).trans_lt (by
      rw [hΨ.dist_eq]
      have hh := add_lt_add hz hyz
      linarith)⟩
  choose y hy using h
  have hinj : Function.Injective y := by
    intro i j hij
    by_contra hne
    have htri := dist_triangle (Φ (x i)) (Ψ (y i)) (Φ (x j))
    rw [hΦ.dist_eq, dist_comm (Ψ (y i)), hij] at htri
    have hi := hy i
    rw [hij] at hi
    linarith [hsep hne, hy j]
  exact Nat.card_le_card_of_injective y hinj

lemma compact_GH_packing {K : Set GHSpace} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X],
      toGHSpace X ∈ K → ∀ {ι : Type} [Finite ι] (x : ι → X),
      (Pairwise fun i j => 4 * ε ≤ dist (x i) (x j)) → Nat.card ι ≤ M := by
  classical
  obtain ⟨Q, _, hQ, hcover⟩ := finite_cover_balls_of_compact hK hε
  have hnet (q : GHSpace) :
      ∃ S : Set q.Rep, S.Finite ∧ (Set.univ : Set q.Rep) ⊆ ⋃ y ∈ S, ball y ε := by
    obtain ⟨S, _, hS, hcoverS⟩ := finite_cover_balls_of_compact
      (isCompact_univ (X := q.Rep)) hε
    exact ⟨S, hS, hcoverS⟩
  choose S hS hcoverS using hnet
  refine ⟨hQ.toFinset.sup (fun q => Nat.card (S q)), ?_⟩
  intro X _ _ _ hX ι _ x hsep
  obtain ⟨q, hq, hnear⟩ := mem_iUnion₂.mp (hcover hX)
  exact (card_le_of_near_GH q hnear (hS q) (hcoverS q) x hsep).trans
    (Finset.le_sup (f := fun q => Nat.card (S q)) (hQ.mem_toFinset.mpr hq))

private lemma lca_append_cons_ne (a u v : List ℕ) {i j : ℕ} (hne : i ≠ j) :
    lca (a ++ i :: u) (a ++ j :: v) = a := by
  induction a with
  | nil => simp [lca, hne]
  | cons k a ih => simp [lca, ih]

lemma attached_slots_packing (t : PlaneTree) {k : ℕ} {ι : Type*} (slot : ι ↪ Fin k)
    (s : ι → PlaneTree) (hs : ∀ i, attachedTreePrefix t k (slot i) = some (s i))
    {b : ℕ} (hb : ∀ i, b ≤ (s i).treeHeight) :
    ∃ x : ι → t.Vertex, Pairwise fun i j => (2 * (b + 1) : ℝ) ≤ dist (x i) (x j) := by
  classical
  have hw (i : ι) : ∃ u, (s i).IsVertex u ∧ u.length = (s i).treeHeight := by
    obtain ⟨u, hu, hlen⟩ := Finset.exists_mem_eq_sup (s i).vertices.toFinset
      (vertices_nonempty (s i)) List.length
    rw [treeHeight_eq_vertices_sup]
    exact ⟨u, ((s i).mem_vertices_iff u).mp (List.mem_toFinset.mp hu), hlen.symm⟩
  choose u hu hlen using hw
  let a := t.maxDegreeVertex
  have hv (i : ι) : t.IsVertex (a ++ (slot i).val :: u i) := by
    obtain ⟨r, hr⟩ := hu i
    have hf : t.fringe? (a ++ [(slot i).val]) = some (s i) := by
      rw [show (slot i).val = (slot i).val + 1 - 1 by omega,
        fringe_maxDegreeVertex_child]
      exact hs i
    refine ⟨r, ?_⟩
    rw [show a ++ (slot i).val :: u i = (a ++ [(slot i).val]) ++ u i by simp,
      fringe?_append, hf]
    exact hr
  let x (i : ι) : t.Vertex := ⟨_, hv i⟩
  refine ⟨x, ?_⟩
  intro i j hij
  have hslot : (slot i).val ≠ (slot j).val :=
    fun h => hij (slot.injective (Fin.ext h))
  rw [dist_vertex_eq_graphDist]
  have hd : graphDist (a ++ (slot i).val :: u i) (a ++ (slot j).val :: u j) =
      (u i).length + (u j).length + 2 := by
    simp only [graphDist, lca_append_cons_ne a (u i) (u j) hslot, List.length_append,
      List.length_cons]
    omega
  change (2 * (b + 1) : ℝ) ≤
    (graphDist (a ++ (slot i).val :: u i) (a ++ (slot j).val :: u j) : ℝ)
  rw [hd]
  push_cast
  have hi : b ≤ (u i).length := by rw [hlen]; exact hb i
  have hj : b ≤ (u j).length := by rw [hlen]; exact hb j
  exact_mod_cast (show 2 * (b + 1) ≤ (u i).length + (u j).length + 2 by omega)

end BGW.LocallyFinite.NongenericHeight
