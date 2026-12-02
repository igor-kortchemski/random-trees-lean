/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Tree.Reroot
import all BGW.Combinatorics.Dissection.RerootingAuxOrbit
import BGW.Combinatorics.Dissection.MetricTransport
import BGW.Combinatorics.Dissection.GeodesicAux

/-!
# The cyclic order of a labelled dual

The order of the children at an internal face is the decreasing order of
the incident dart ranks from the parent dart. This order is transported by
the address map for a change of root.
-/

namespace BGW.Combinatorics.Dissection

open BGW.PlaneTree Internal

private abbrev DualLabel {n : ℕ} (D : ClockwiseDissection (n + 1)) :=
  ClockwiseDualFaces D ⊕ Fin (n + 1)

private theorem faceSet_eq_of_mem {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    {F G : ClockwiseDualFaces D} {d : Dart n} (hF : d ∈ F.1) (hG : d ∈ G.1) : F = G := by
  let M := geodesicFaceModel hn D
  obtain ⟨f, rfl⟩ := (clockwiseFaceEquiv M).surjective F
  obtain ⟨g, rfl⟩ := (clockwiseFaceEquiv M).surjective G
  apply congrArg (clockwiseFaceEquiv M)
  have hf : flipDart d ∈ f.1 := by
    apply (mem_image_flipDart (a := flipDart d)).1
    simpa only [flipDart_flipDart, clockwiseFaceEquiv_val] using hF
  have hg : flipDart d ∈ g.1 := by
    apply (mem_image_flipDart (a := flipDart d)).1
    simpa only [flipDart_flipDart, clockwiseFaceEquiv_val] using hG
  exact Subtype.ext (eq_of_mem_faces_of_mem_inter f.2 g.2 hf hg)

private theorem boundary_connects_not_diagonal {n : ℕ} {D : ClockwiseDissection (n + 1)}
    {d : Dart n} {k : Fin (n + 1)} (h : ClockwiseDualConnects D d (Sum.inr k)) :
    s(d.1,d.2) ∉ D.dissection.diagonals := by
  obtain rfl : d = (k, k - 1) := h
  intro hm
  have hd : IsDiagonal (n := n) s(k,k - 1) := D.dissection.isDiagonal _ hm
  apply hd.2
  refine ⟨k - 1, ?_⟩
  change s(k,k - 1) = s(k - 1,k - 1 + 1)
  rw [sub_add_cancel, Sym2.eq_swap]

private theorem dartConnects_unique {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    {d : Dart n} {x y : DualLabel D}
    (hx : ClockwiseDualConnects D d x) (hy : ClockwiseDualConnects D d y) : x = y := by
  rcases x with F | i <;> rcases y with G | j
  · exact congrArg Sum.inl (faceSet_eq_of_mem hn hx.2 hy.2)
  · exact (boundary_connects_not_diagonal hy hx.1).elim
  · exact (boundary_connects_not_diagonal hx hy.1).elim
  · exact congrArg Sum.inr (congrArg Prod.fst (hx.symm.trans hy))

private def dualAdjacent {n : ℕ} (D : ClockwiseDissection (n + 1)) (x y : DualLabel D) : Prop :=
  match x, y with
  | Sum.inl F, _ => ∃ d ∈ F.1, ClockwiseDualConnects D d y
  | Sum.inr _, Sum.inl G => ∃ d ∈ G.1, ClockwiseDualConnects D d x
  | Sum.inr _, Sum.inr _ => False

private noncomputable def addressLabel {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    (L : ClockwiseDualLabelling D t) (u : List ℕ) : DualLabel D := by
  classical
  exact if hu : t.1.IsVertex u then L ⟨u, hu⟩ else Sum.inr 0

private theorem addressLabel_vertex {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    (L : ClockwiseDualLabelling D t) (v : t.1.Vertex) : addressLabel L v.1 = L v := by
  classical
  rw [addressLabel, dite_eq_left v.2]
  rfl

private noncomputable def dartToLabel {n : ℕ} {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) (x : DualLabel D) : Dart n := by
  classical
  exact if h : ∃ a ∈ F.1, ClockwiseDualConnects D a x then h.choose else (0,0)

private theorem dartToLabel_spec {n : ℕ} {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) {x : DualLabel D} (hx : dualAdjacent D (Sum.inl F) x) :
    dartToLabel F x ∈ F.1 ∧ ClockwiseDualConnects D (dartToLabel F x) x := by
  classical
  change ∃ a ∈ F.1, ClockwiseDualConnects D a x at hx
  rw [dartToLabel, dite_eq_left hx]
  exact hx.choose_spec

private theorem dartToLabel_eq {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) {x : DualLabel D} {a : Dart n} (ha : a ∈ F.1)
    (hx : ClockwiseDualConnects D a x) : dartToLabel F x = a := by
  have hd := dartToLabel_spec F (x := x)
    (show dualAdjacent D (Sum.inl F) x from ⟨a, ha, hx⟩)
  exact faceConnects_unique hn F x hd.1 ha hd.2 hx

private theorem neighborLabel_adj {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    (L : ClockwiseDualLabelling D t)
    (hadj : ∀ v w, t.1.vertexGraph.Adj v w ↔ dualAdjacent D (L v) (L w))
    {u : t.1.Vertex} {F : ClockwiseDualFaces D} (hu : L u = Sum.inl F)
    {v : List ℕ} (hv : v ∈ neighborAddresses t.1 u.1) :
    dualAdjacent D (Sum.inl F) (addressLabel L v) := by
  let w : t.1.Vertex := ⟨v, neighborAddress_vertex u.2 hv⟩
  rw [show v = w.1 from rfl, addressLabel_vertex, ← hu, ← hadj]
  exact (neighborAddresses_iff_adj u w).1 hv

private theorem child_adj {t : PlaneTree} (v w : t.Vertex) (j : ℕ)
    (h : w.1 = v.1 ++ [j]) : t.vertexGraph.Adj v w := by
  rw [vertexGraph_adj_iff]
  refine ⟨?_, Or.inl ⟨j, h⟩⟩
  rintro rfl
  simp at h

private theorem childDart_spec {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    (L : ClockwiseDualLabelling D t)
    (hadj : ∀ v w, t.1.vertexGraph.Adj v w ↔ dualAdjacent D (L v) (L w))
    {u : t.1.Vertex} {F : ClockwiseDualFaces D} (hu : L u = Sum.inl F)
    (v : t.1.Vertex) (i : ℕ) (hv : v.1 = u.1 ++ [i]) :
    dartToLabel F (L v) ∈ F.1 ∧ ClockwiseDualConnects D (dartToLabel F (L v)) (L v) := by
  apply dartToLabel_spec
  rw [← hu, ← hadj]
  exact child_adj u v i hv

private theorem face_rank_order_iff {n : ℕ} (hn : 2 ≤ n)
    {D : ClockwiseDissection (n + 1)} (F : ClockwiseDualFaces D) {a : Dart n} (ha : a ∈ F.1)
    {x y : DualLabel D}
    (hx : dualAdjacent D (Sum.inl F) x) (hy : dualAdjacent D (Sum.inl F) y)
    {p : DualLabel D} (hpa : ClockwiseDualConnects D a p) (hyp : y ≠ p) :
    (faceRank hn F ha (dartToLabel F y) < faceRank hn F ha (dartToLabel F x)) ↔
      ∃ b ∈ F.1, ∃ c ∈ F.1, ClockwiseDualConnects D b x ∧ ClockwiseDualConnects D c y ∧
        ∃ r s : ℕ, 0 < r ∧ r < s ∧ s < F.1.card ∧
          (clockwiseNextDart D)^[r] a = c ∧ (clockwiseNextDart D)^[s] a = b := by
  have hx' := dartToLabel_spec F hx
  have hy' := dartToLabel_spec F hy
  have hr := faceRank_spec hn F ha hy'.1
  have hs := faceRank_spec hn F ha hx'.1
  constructor
  · intro hrs
    have hrpos : 0 < faceRank hn F ha (dartToLabel F y) := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he, Function.iterate_zero_apply] at hr
      exact hyp (dartConnects_unique hn (hr.2.symm ▸ hy'.2) hpa)
    exact ⟨_, hx'.1, _, hy'.1, hx'.2, hy'.2, _, _, hrpos, hrs, hs.1, hr.2, hs.2⟩
  · rintro ⟨b, hb, c, hc, hbx, hcy, r, s, _, hrs, hs', hrc, hsb⟩
    rw [dartToLabel_eq hn F hb hbx, dartToLabel_eq hn F hc hcy,
      faceRank_eq hn F ha hc (hrs.trans hs') hrc, faceRank_eq hn F ha hb hs' hsb]
    exact hrs

private def DualChildOrder {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    (L : ClockwiseDualLabelling D t) : Prop :=
  ∀ (p u : t.1.Vertex) (k : ℕ) (F : ClockwiseDualFaces D),
    p.1 ++ [k] = u.1 → L u = Sum.inl F →
    ∀ a ∈ F.1, ClockwiseDualConnects D a (L p) →
      ∀ (v w : t.1.Vertex) (i j : ℕ),
        v.1 = u.1 ++ [i] → w.1 = u.1 ++ [j] →
        (i < j ↔ ∃ b ∈ F.1, ∃ c ∈ F.1, ClockwiseDualConnects D b (L v) ∧
          ClockwiseDualConnects D c (L w) ∧
          ∃ r s : ℕ, 0 < r ∧ r < s ∧ s < F.1.card ∧
            (clockwiseNextDart D)^[r] a = c ∧ (clockwiseNextDart D)^[s] a = b)

private theorem child_ne_parent {t : PlaneTree} (p u v : t.Vertex) {k i : ℕ}
    (hpu : p.1 ++ [k] = u.1) (hv : v.1 = u.1 ++ [i]) : v ≠ p := by
  intro he
  have hp := congrArg List.length hpu
  have h := congrArg List.length hv
  simp only [List.length_append, List.length_singleton, he] at hp h
  omega

private theorem childRanks_descending {n : ℕ} (hn : 2 ≤ n)
    {D : ClockwiseDissection (n + 1)} {t : PlantedTree} (L : ClockwiseDualLabelling D t)
    (hadj : ∀ v w, t.1.vertexGraph.Adj v w ↔ dualAdjacent D (L v) (L w))
    (horder : DualChildOrder L) {p u : t.1.Vertex} {k : ℕ} {F : ClockwiseDualFaces D}
    (hpu : p.1 ++ [k] = u.1) (hu : L u = Sum.inl F)
    {a : Dart n} (ha : a ∈ F.1) (hap : ClockwiseDualConnects D a (L p)) :
    ((neighborAddresses t.1 u.1).map
      (fun v => faceRank hn F ha (dartToLabel F (addressLabel L v)))).Pairwise (· > ·) := by
  let rank (v : List ℕ) := faceRank hn F ha (dartToLabel F (addressLabel L v))
  have hun : u.1 ≠ [] := by rw [← hpu]; simp
  have hparent : u.1.dropLast = p.1 := by rw [← hpu]; simp
  change ((neighborAddresses t.1 u.1).map rank).Pairwise (· > ·)
  rw [neighborAddresses, ite_eq_right hun, hparent, List.map_append, List.pairwise_append]
  refine ⟨?_, by simp, ?_⟩
  · simp only [List.map_map, List.pairwise_map, Function.comp_def]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj hij
    let v : t.1.Vertex := ⟨u.1 ++ [i], (outDegree_child_iff u i).2 (List.mem_range.mp hi)⟩
    let w : t.1.Vertex := ⟨u.1 ++ [j], (outDegree_child_iff u j).2 (List.mem_range.mp hj)⟩
    have hv : dualAdjacent D (Sum.inl F) (L v) := by
      rw [← hu, ← hadj]
      exact child_adj u v i rfl
    have hw : dualAdjacent D (Sum.inl F) (L w) := by
      rw [← hu, ← hadj]
      exact child_adj u w j rfl
    have hnw : L w ≠ L p := L.injective.ne (child_ne_parent p u w hpu rfl)
    have hr := (face_rank_order_iff hn F ha hv hw hap hnw).2
      ((horder p u k F hpu hu a ha hap v w i j rfl rfl).1 hij)
    change rank v.1 > rank w.1
    simpa only [rank, addressLabel_vertex] using hr
  · intro r hr s hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have hs' : s = rank p.1 := by simpa using hs
    subst s
    let v : t.1.Vertex := ⟨u.1 ++ [i], (outDegree_child_iff u i).2 (List.mem_range.mp hi)⟩
    have hv := childDart_spec L hadj hu v i rfl
    have hzero : faceRank hn F ha a = 0 :=
      faceRank_eq hn F ha ha (Finset.card_pos.mpr ⟨a, ha⟩) rfl
    change rank v.1 > rank p.1
    simp only [rank, addressLabel_vertex, dartToLabel_eq hn F ha hap, hzero]
    apply Nat.pos_of_ne_zero
    intro he
    have hr := (faceRank_spec hn F ha hv.1).2
    rw [he, Function.iterate_zero_apply] at hr
    have h : L v = L p := dartConnects_unique hn (hr.symm ▸ hv.2) hap
    exact child_ne_parent p u v hpu rfl (L.injective h)

private theorem childRanks_compare {n : ℕ} (hn : 2 ≤ n)
    {D : ClockwiseDissection (n + 1)} {t : PlantedTree} (L : ClockwiseDualLabelling D t)
    {p u : t.1.Vertex} {k : ℕ} {F : ClockwiseDualFaces D} (hpu : p.1 ++ [k] = u.1)
    {a : Dart n} (ha : a ∈ F.1)
    (hdesc : ((neighborAddresses t.1 u.1).map
      (fun v => faceRank hn F ha (dartToLabel F (addressLabel L v)))).Pairwise (· > ·))
    (v w : t.1.Vertex) (i j : ℕ) (hv : v.1 = u.1 ++ [i]) (hw : w.1 = u.1 ++ [j]) :
    (i < j ↔ faceRank hn F ha (dartToLabel F (L w)) < faceRank hn F ha (dartToLabel F (L v))) := by
  have hun : u.1 ≠ [] := by rw [← hpu]; simp
  simp only [neighborAddresses, ite_eq_right hun, List.map_append, List.pairwise_append] at hdesc
  have hpair := hdesc.1
  simp only [List.map_map, List.pairwise_map, Function.comp_def] at hpair
  have hi : i < outDegree t.1 u.1 := (outDegree_child_iff u i).1 (hv ▸ v.2)
  have hj : j < outDegree t.1 u.1 := (outDegree_child_iff u j).1 (hw ▸ w.2)
  have h (i j : ℕ) (hi : i < outDegree t.1 u.1) (hj : j < outDegree t.1 u.1) (hij : i < j) :
      faceRank hn F ha (dartToLabel F (addressLabel L (u.1 ++ [j]))) <
        faceRank hn F ha (dartToLabel F (addressLabel L (u.1 ++ [i]))) := by
    have h := List.pairwise_iff_getElem.mp hpair i j (by simpa using hi) (by simpa using hj) hij
    simpa only [List.getElem_range] using h
  simp only [← addressLabel_vertex L v, ← addressLabel_vertex L w, hv, hw]
  refine ⟨h i j hi hj, ?_⟩
  intro hx
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact (lt_irrefl _ hx).elim
  · exact (lt_asymm (h j i hj hi hji) hx).elim

private theorem transferDualChildOrder {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    {t t' : PlantedTree} (L : ClockwiseDualLabelling D t) (hL : IsClockwiseMirroredPlantedDualLabel D t L)
    (e : t.1.Vertex ≃ t'.1.Vertex)
    (L' : ClockwiseDualLabelling D t') (hL' : ∀ v, L' (e v) = L v)
    (hadj' : ∀ v w, t'.1.vertexGraph.Adj v w ↔ dualAdjacent D (L' v) (L' w))
    (f : List ℕ → List ℕ) (hf : ∀ v, (e v).1 = f v.1)
    (hcyc : ∀ v, List.IsRotated ((neighborAddresses t.1 v.1).map f)
      (neighborAddresses t'.1 (e v).1)) :
    DualChildOrder L' := by
  intro p u k F hpu hu a ha hap v w i j hv hw
  let u₀ := e.symm u
  have he : e u₀ = u := e.apply_symm_apply u
  have hu₀ : L u₀ = Sum.inl F := by rw [← hL', he, hu]
  have hu₀ne : u₀.1 ≠ [] := by
    intro hz
    have heq : u₀ = ⟨[], isVertex_nil t.1⟩ := Subtype.ext hz
    rw [heq, hL.1] at hu₀
    cases hu₀
  let p₀ : t.1.Vertex := ⟨u₀.1.dropLast, isVertex_dropLast u₀.2⟩
  let k₀ := u₀.1.getLast hu₀ne
  have hpu₀ : p₀.1 ++ [k₀] = u₀.1 := List.dropLast_append_getLast hu₀ne
  obtain ⟨a₀, ha₀, hap₀⟩ : dualAdjacent D (Sum.inl F) (L p₀) := by
    rw [← hu₀]
    exact (hL.2.1 u₀ p₀).1 (child_adj p₀ u₀ k₀ hpu₀.symm).symm
  let rank₀ (v : List ℕ) := faceRank hn F ha₀ (dartToLabel F (addressLabel L v))
  let rank₁ (v : List ℕ) := faceRank hn F ha₀ (dartToLabel F (addressLabel L' v))
  let rank₂ (v : List ℕ) := faceRank hn F ha (dartToLabel F (addressLabel L' v))
  let old := neighborAddresses t.1 u₀.1
  let new := neighborAddresses t'.1 u.1
  have hrot : List.IsRotated (old.map rank₀) (new.map rank₁) := by
    have h := (hcyc u₀).map rank₁
    rw [he, List.map_map] at h
    have hm : old.map (rank₁ ∘ f) = old.map rank₀ := by
      apply List.map_congr_left
      intro x hx
      let z : t.1.Vertex := ⟨x, neighborAddress_vertex u₀.2 hx⟩
      change rank₁ (f z.1) = rank₀ z.1
      simp only [rank₁, rank₀, ← hf z, addressLabel_vertex, hL']
    exact hm ▸ h
  have hdec : (old.map rank₀).Pairwise (· > ·) :=
    childRanks_descending hn L hL.2.1 hL.2.2 hpu₀ hu₀ ha₀ hap₀
  have hbound : ∀ r ∈ old.map rank₀, r < F.1.card := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact (faceRank_spec hn F ha₀
      (dartToLabel_spec F (neighborLabel_adj L hL.2.1 hu₀ hx)).1).1
  have hp : rank₁ p.1 = faceRank hn F ha₀ a := by
    simp only [rank₁, addressLabel_vertex, dartToLabel_eq hn F ha hap]
  have hsplit : new.map rank₁ =
      ((List.range (outDegree t'.1 u.1)).map fun j => rank₁ (u.1 ++ [j])) ++ [rank₁ p.1] := by
    simp [new, neighborAddresses, ← hpu, Function.comp_def]
  have hshift := desc_shift_rotated (hsplit ▸ hrot) hdec hbound
  rw [← hsplit, List.map_map] at hshift
  have hmap : new.map (shiftRank F.1.card (rank₁ p.1) ∘ rank₁) = new.map rank₂ := by
    apply List.map_congr_left
    intro x hx
    have hd := (dartToLabel_spec F (neighborLabel_adj L' hadj' hu hx)).1
    change shiftRank F.1.card (rank₁ p.1) (rank₁ x) = rank₂ x
    rw [hp]
    exact (faceRank_shift hn F ha₀ ha hd).symm
  rw [hmap] at hshift
  have hc := childRanks_compare hn L' hpu ha hshift v w i j hv hw
  have hvc : dualAdjacent D (Sum.inl F) (L' v) := by
    rw [← hu, ← hadj']
    exact child_adj u v i hv
  have hwc : dualAdjacent D (Sum.inl F) (L' w) := by
    rw [← hu, ← hadj']
    exact child_adj u w j hw
  exact hc.trans (face_rank_order_iff hn F ha hvc hwc hap
    (L'.injective.ne (child_ne_parent p u w hpu hw)))

end BGW.Combinatorics.Dissection
