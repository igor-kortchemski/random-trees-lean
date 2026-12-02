/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour

/-!
# Transport of the inverse incidence construction

Relabelling darts transports the vertex graph, the distance descents, the ordered list
of incidences, and the enumeration obtained by traversing those incidences.
-/

open BGW.PlaneTree
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace BGW.RandomMaps

private def orbitEquiv {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) : OrbitClass f ≃ OrbitClass g := by
  have h' : ∀ d, e.symm (g d) = f (e.symm d) := by
    intro d
    apply e.injective
    simpa using (h (e.symm d)).symm
  exact ⟨orbitMap e h, orbitMap e.symm h', orbitMap_symm e h h', orbitMap_symm e.symm h' h⟩

private theorem facePerm_congr {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.edge d) = S.edge (e d))
    (hσ : ∀ d, e (R.vertex d) = S.vertex (e d)) (d : Fin (2 * m)) :
    e (facePerm R d) = facePerm S (e d) := by
  change e (R.vertex (R.edge d)) = S.vertex (S.edge (e d))
  rw [hσ, hα]

private def rawDistance {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) : ℤ :=
  ((mapSimpleGraph R.rotation).dist (orbit R.rotation.vertex d) R.point : ℤ)

private def isDescent {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) : Bool :=
  decide (rawDistance R d = rawDistance R (R.rotation.edge d) + 1)

private def rawRootSign {m : ℕ} (R : RawOrientedPointedMap m) : Bool :=
  isDescent R R.rootDart

private def rawRootSource {m : ℕ} (R : RawOrientedPointedMap m) : Fin (2 * m) :=
  if rawRootSign R then R.rootDart else R.rotation.edge R.rootDart

private def dartCycle {D : ℕ} (p : Equiv.Perm (Fin D)) (d : Fin D) : List (Fin D) :=
  d :: (((List.range (D - 1)).map (fun i => p^[i + 1] d)).takeWhile (· != d))

-- The face cycle runs backwards from the ascending partner. Each ascent supplies
-- the incidence to its higher endpoint, represented by its descending partner.
private def rawMobileChildren {m : ℕ} (R : RawOrientedPointedMap m)
    (root white : Bool) (d : Fin (2 * m)) : List (Fin (2 * m)) :=
  let incidences :=
    if white then (dartCycle R.rotation.vertex d).filter (isDescent R)
    else ((dartCycle (facePerm R.rotation).symm (R.rotation.edge d)).map
      (fun e => R.rotation.edge e)).filter (isDescent R)
  if root then incidences else incidences.drop 1

private structure RawMobileData (m : ℕ) where
  tree : PlaneTree
  contourDarts : List (Fin (2 * m))

-- Each incidence is traversed twice, once when entering the child and once when leaving it.
-- A path in the incidence tree uses at most m edges.
private def rawMobileDataAux {m : ℕ} (R : RawOrientedPointedMap m) :
    ℕ → Bool → Bool → Fin (2 * m) → RawMobileData m
  | 0, _, _, _ => ⟨PlaneTree.leaf, []⟩
  | fuel + 1, root, white, d =>
    let cs := (rawMobileChildren R root white d).map fun c =>
      (c, rawMobileDataAux R fuel false (!white) c)
    ⟨PlaneTree.node (cs.map fun c => c.2.tree),
      cs.flatMap fun c => [c.1] ++ c.2.contourDarts ++ [c.1]⟩

private def rawMobileData {m : ℕ} (R : RawOrientedPointedMap m) : RawMobileData m :=
  rawMobileDataAux R m true true (rawRootSource R)

private def rawExpandedMobile {m : ℕ} (R : RawOrientedPointedMap m) : PlaneTree :=
  (rawMobileData R).tree

private theorem mapColor_constant {m : ℕ} (R : BDGJSRotationSystem m)
    (c : Fin (2 * m) → Bool) (hσ : ∀ d, c (R.vertex d) = c d)
    {d e : Fin (2 * m)} (h : R.vertex.SameCycle d e) : c d = c e := by
  obtain ⟨i, hi⟩ := h
  rw [← hi]
  suffices hc : ∀ (i : ℤ) (d : Fin (2 * m)), c ((R.vertex ^ i) d) = c d by
    exact (hc i d).symm
  intro i d
  induction i using Int.induction_on generalizing d with
  | zero => rfl
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hσ]
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    change c (R.vertex.symm d) = c d
    rw [← hσ (R.vertex.symm d), R.vertex.apply_symm_apply]

private theorem mapDistance_step {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    rawDistance R d = rawDistance R (R.rotation.edge d) + 1 ∨
      rawDistance R (R.rotation.edge d) = rawDistance R d + 1 := by
  let G := mapSimpleGraph R.rotation
  let a := orbit R.rotation.vertex d
  let b := orbit R.rotation.vertex (R.rotation.edge d)
  have hab : G.Adj a b := ⟨d, rfl, rfl⟩
  obtain ⟨c, hα, hσ⟩ := R.rotation.bipartite
  let C : OrbitClass R.rotation.vertex → Bool :=
    Quotient.lift c (fun _ _ h => mapColor_constant R.rotation c hσ h)
  have hflip {v w} (h : G.Adj v w) : C w = !C v := by
    obtain ⟨e, rfl, rfl⟩ := h
    exact hα e
  have hwalk {v w} (p : G.Walk v w) : C v = Bool.xor (C w) (p.length % 2 == 1) := by
    induction p with
    | nil => cases C _ <;> rfl
    | @cons v w z hv p ih =>
      have hcv : C v = !C w := hflip hv.symm
      rw [hcv, ih, SimpleGraph.Walk.length_cons]
      have hpar : ((p.length + 1) % 2 == 1) = !(p.length % 2 == 1) := by
        by_cases h : p.length % 2 = 1
        · have h' : (p.length + 1) % 2 = 0 := by omega
          simp [h, h']
        · have h' : (p.length + 1) % 2 = 1 := by omega
          simp [h, h']
      rw [hpar]
      cases C z <;> cases (p.length % 2 == 1) <;> rfl
  have hc := mapSimpleGraph_connected R.rotation
  have hdist (v) : C v = Bool.xor (C R.point) (G.dist v R.point % 2 == 1) := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v R.point
    rw [← hp]
    exact hwalk p
  have hne : G.dist a R.point ≠ G.dist b R.point := by
    intro h
    have he : C a = C b := (hdist a).trans (h ▸ (hdist b).symm)
    have hf := hflip hab
    rw [← he] at hf
    cases heq : C a <;> simp [heq] at hf
  have hone : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hab
  have hrev : G.dist b a = 1 := (SimpleGraph.dist_comm).trans hone
  have h₁ : G.dist a R.point ≤ G.dist a b + G.dist b R.point := hc.dist_triangle
  have h₂ : G.dist b R.point ≤ G.dist b a + G.dist a R.point := hc.dist_triangle
  rw [hone] at h₁
  rw [hrev] at h₂
  change (G.dist a R.point : ℤ) = (G.dist b R.point : ℤ) + 1 ∨
    (G.dist b R.point : ℤ) = (G.dist a R.point : ℤ) + 1
  omega

private theorem rawRootSource_isDescent {m : ℕ} (R : RawOrientedPointedMap m) :
    isDescent R (rawRootSource R) = true := by
  unfold rawRootSource rawRootSign
  cases h : isDescent R R.rootDart with
  | true => exact h
  | false =>
    have hn := of_decide_eq_false (show
      decide (rawDistance R R.rootDart = rawDistance R (R.rotation.edge R.rootDart) + 1) =
        false from h)
    have hd := (mapDistance_step R R.rootDart).resolve_left hn
    change decide (rawDistance R (R.rotation.edge R.rootDart) =
      rawDistance R (R.rotation.edge (R.rotation.edge R.rootDart)) + 1) = true
    rw [R.rotation.edge_involutive]
    exact decide_eq_true hd

private theorem rawRootChildren_head {m : ℕ} (R : RawOrientedPointedMap m) :
    (rawMobileChildren R true true (rawRootSource R)).head? = some (rawRootSource R) := by
  simp only [rawMobileChildren, dartCycle, List.filter_cons, rawRootSource_isDescent,
    ite_true, List.head?_cons]

private theorem rawRootContour_head {m : ℕ} (R : RawOrientedPointedMap m) (hm : 0 < m) :
    (rawMobileData R).contourDarts.head? = some (rawRootSource R) := by
  obtain ⟨cs, hcs⟩ := List.head?_eq_some_iff.mp (rawRootChildren_head R)
  have h (fuel : ℕ) (hf : 0 < fuel) :
      (rawMobileDataAux R fuel true true (rawRootSource R)).contourDarts.head? =
        some (rawRootSource R) := by
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ hf).elim
    | succ k => simp [rawMobileDataAux, hcs]
  exact h m hm

private theorem mapDistance_eq_potential {V : Type*} {G : SimpleGraph V} (hc : G.Connected)
    (z : V → ℤ) (p : V) (hp : z p = 0) (hnonneg : ∀ v, 0 ≤ z v)
    (hstep : ∀ v w, G.Adj v w → z v ≤ z w + 1)
    (hdescent : ∀ v, v ≠ p → ∃ w, G.Adj v w ∧ z v = z w + 1)
    (v : V) : (G.dist v p : ℤ) = z v := by
  have hwalk {a b} (w : G.Walk a b) : z a ≤ z b + w.length := by
    induction w with
    | nil => simp
    | @cons a b c hab w ih =>
      have h := hstep a b hab
      rw [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist v p
  have hlow := hwalk w
  rw [hp, hw, zero_add] at hlow
  have hu (k : ℕ) : ∀ u, (z u).toNat = k → (G.dist u p : ℤ) ≤ z u := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u hku
      by_cases hup : u = p
      · subst u
        simp [hp]
      · obtain ⟨s, hs, hsz⟩ := hdescent u hup
        have hlt : (z s).toNat < k := by
          have hns := hnonneg s
          omega
        have hbound := ih (z s).toNat hlt s rfl
        have htri : G.dist u p ≤ G.dist u s + G.dist s p := hc.dist_triangle
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hs] at htri
        omega
  exact le_antisymm (hu _ v rfl) hlow

private def vertexRotationIso {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.edge d) = S.edge (e d))
    (hσ : ∀ d, e (R.vertex d) = S.vertex (e d)) :
    mapSimpleGraph R ≃g mapSimpleGraph S := by
  let E : OrbitClass R.vertex ≃ OrbitClass S.vertex := orbitEquiv e hσ
  refine { toEquiv := E, map_rel_iff' := ?_ }
  intro a b
  change mapAdj S (E a) (E b) ↔ mapAdj R a b
  constructor
  · rintro ⟨d, ha, hb⟩
    refine ⟨e.symm d, E.injective ?_, E.injective ?_⟩
    · change orbit S.vertex (e (e.symm d)) = E a
      simpa only [Equiv.apply_symm_apply] using ha
    · change orbit S.vertex (e (R.edge (e.symm d))) = E b
      rw [hα, Equiv.apply_symm_apply]
      exact hb
  · rintro ⟨d, rfl, rfl⟩
    refine ⟨e d, rfl, ?_⟩
    change orbit S.vertex (S.edge (e d)) = orbit S.vertex (e (R.edge d))
    rw [hα]

private theorem graphIso_dist {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (e : G ≃g H) (hG : G.Connected) (hH : H.Connected) (a b : A) :
    H.dist (e a) (e b) = G.dist a b := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  obtain ⟨q, hq⟩ := hH.exists_walk_length_eq_dist (e a) (e b)
  apply le_antisymm
  · have h : H.dist (e a) (e b) ≤ (p.map e.toHom).length :=
      H.dist_le (p.map e.toHom)
    simpa only [SimpleGraph.Walk.length_map, hp] using h
  · have h : G.dist (e.symm (e a)) (e.symm (e b)) ≤ (q.map e.symm.toHom).length :=
      G.dist_le (q.map e.symm.toHom)
    simpa only [RelIso.symm_apply_apply, SimpleGraph.Walk.length_map, hq] using h

private theorem rawDistance_congr {m : ℕ} {R S : RawOrientedPointedMap m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hp : orbitMap e hσ R.point = S.point) (d : Fin (2 * m)) :
    rawDistance R d = rawDistance S (e d) := by
  let E := vertexRotationIso e hα hσ
  have h := graphIso_dist E (mapSimpleGraph_connected _) (mapSimpleGraph_connected _)
    (orbit R.rotation.vertex d) R.point
  change (mapSimpleGraph S.rotation).dist (orbit S.rotation.vertex (e d))
    (orbitMap e hσ R.point) = (mapSimpleGraph R.rotation).dist _ _ at h
  rw [hp] at h
  exact congrArg Int.ofNat h.symm

private theorem isDescent_congr {m : ℕ} {R S : RawOrientedPointedMap m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hp : orbitMap e hσ R.point = S.point) (d : Fin (2 * m)) :
    isDescent R d = isDescent S (e d) := by
  unfold isDescent
  rw [rawDistance_congr e hα hσ hp d,
    rawDistance_congr e hα hσ hp (R.rotation.edge d), hα]

private theorem dartCycle_map {D : ℕ} {p q : Equiv.Perm (Fin D)} (e : Equiv.Perm (Fin D))
    (h : ∀ a, e (p a) = q (e a)) (d : Fin D) :
    (dartCycle p d).map e = dartCycle q (e d) := by
  have hs : Function.Semiconj e p q := h
  have hmap : (List.range (D - 1)).map (fun k => q^[k + 1] (e d)) =
      ((List.range (D - 1)).map (fun k => p^[k + 1] d)).map e :=
    by rw [List.map_map]; exact List.map_congr_left (fun k _ => (hs.iterate_right (k + 1) d).symm)
  have hn (a : Fin D) : (e a != e d) = (a != d) := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, bne_iff_ne]
    exact not_congr e.injective.eq_iff
  simp only [dartCycle, List.map_cons, hmap, List.takeWhile_map, Function.comp_def, hn]

private theorem rawMobileChildren_iso {m : ℕ} {R S : RawOrientedPointedMap m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hp : orbitMap e hσ R.point = S.point) (root white : Bool) (d : Fin (2 * m)) :
    (rawMobileChildren R root white d).map e = rawMobileChildren S root white (e d) := by
  have hf : ∀ a, e ((facePerm R.rotation).symm a) = (facePerm S.rotation).symm (e a) := by
    intro a
    apply (facePerm S.rotation).injective
    rw [← facePerm_congr e hα hσ,
      (facePerm R.rotation).apply_symm_apply, (facePerm S.rotation).apply_symm_apply]
  have hd (l : List (Fin (2 * m))) :
      (l.filter (isDescent R)).map e = (l.map e).filter (isDescent S) := by
    rw [List.filter_map]
    apply congrArg (List.map e)
    apply List.filter_congr
    intro a _
    exact isDescent_congr e hα hσ hp a
  have hm (l : List (Fin (2 * m))) :
      (l.map (fun d => R.rotation.edge d)).map e = (l.map e).map S.rotation.edge := by
    simp only [List.map_map, Function.comp_def, hα]
  cases white <;> cases root <;>
    simp only [rawMobileChildren, Bool.false_eq_true, reduceIte, List.map_drop, hd, hm,
      dartCycle_map e hσ, dartCycle_map e hf, hα]

private theorem rawMobileDataAux_iso {m : ℕ} {R S : RawOrientedPointedMap m}
    (e : Equiv.Perm (Fin (2 * m))) (hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hp : orbitMap e hσ R.point = S.point) (fuel : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (rawMobileDataAux R fuel root white d).tree =
      (rawMobileDataAux S fuel root white (e d)).tree ∧
    (rawMobileDataAux R fuel root white d).contourDarts.map e =
      (rawMobileDataAux S fuel root white (e d)).contourDarts := by
  induction fuel generalizing root white d with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hc := rawMobileChildren_iso e hα hσ hp root white d
    simp only [rawMobileDataAux, ← hc, List.map_map, List.flatMap_map, Function.comp_def]
    constructor
    · congr 1
      exact List.map_congr_left (fun a _ => (ih false (!white) a).1)
    · rw [List.map_flatMap]
      apply List.flatMap_congr
      intro a _
      simp only [List.map_append, List.map_singleton, (ih false (!white) a).2]

private theorem rawMobileDataAux_length_add_two {m : ℕ} (R : RawOrientedPointedMap m)
    (fuel : ℕ) (root white : Bool) (d : Fin (2 * m)) :
    (rawMobileDataAux R fuel root white d).contourDarts.length + 2 =
      2 * (rawMobileDataAux R fuel root white d).tree.size := by
  induction fuel generalizing root white d with
  | zero => simp [rawMobileDataAux]
  | succ fuel ih =>
    simp only [rawMobileDataAux, PlaneTree.size_node, List.length_flatMap, List.map_map]
    let length (c : Fin (2 * m)) :=
      ([c] ++ (rawMobileDataAux R fuel false (!white) c).contourDarts ++ [c]).length
    let size (c : Fin (2 * m)) := (rawMobileDataAux R fuel false (!white) c).tree.size
    have hsum (cs : List (Fin (2 * m))) :
        (cs.map length).sum = 2 * (cs.map size).sum := by
      induction cs with
      | nil => rfl
      | cons c cs hc =>
        simp only [List.map_cons, List.sum_cons]
        have h := ih false (!white) c
        have hl : length c =
            (rawMobileDataAux R fuel false (!white) c).contourDarts.length + 2 := by
          simp only [length, List.length_append, List.length_cons, List.length_nil]
          omega
        have hsize : size c = (rawMobileDataAux R fuel false (!white) c).tree.size := rfl
        omega
    change ((rawMobileChildren R root white d).map length).sum + 2 =
      2 * (1 + ((rawMobileChildren R root white d).map size).sum)
    rw [hsum]
    omega

-- Connectedness propagates an isomorphism's prescribed root image to every dart.
private def RootedDartIso {m : ℕ} (R S : RawOrientedRootedMap m)
    (e : Equiv.Perm (Fin (2 * m))) : Prop :=
  (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
  (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧ e R.rootDart = S.rootDart

private theorem rootedDartIso_unique {m : ℕ} {R S : RawOrientedRootedMap m}
    {e f : Equiv.Perm (Fin (2 * m))}
    (he : RootedDartIso R S e) (hf : RootedDartIso R S f) : e = f := by
  apply Equiv.ext
  intro d
  obtain ⟨gs, hgs, hd⟩ := R.rotation.connected R.rootDart d
  have hstep (g : Equiv.Perm (Fin (2 * m))) (hg : g ∈ gs)
      (x : Fin (2 * m)) (hx : e x = f x) : e (g x) = f (g x) := by
    rcases hgs g hg with rfl | rfl | rfl | rfl
    · rw [he.1, hf.1, hx]
    · apply S.rotation.edge.injective
      rw [← he.1, ← hf.1]
      simp only [Equiv.apply_symm_apply, hx]
    · rw [he.2.1, hf.2.1, hx]
    · apply S.rotation.vertex.injective
      rw [← he.2.1, ← hf.2.1]
      simp only [Equiv.apply_symm_apply, hx]
  have hfold : ∀ (l : List (Equiv.Perm (Fin (2 * m)))) (x : Fin (2 * m)),
      l ⊆ gs → e x = f x →
        e (l.foldl (fun x g => g x) x) = f (l.foldl (fun x g => g x) x) := by
    intro l
    induction l with
    | nil => intro x hl hx; simpa using hx
    | cons g l ih =>
      intro x hl hx
      simp only [List.foldl_cons]
      apply ih
      · exact fun a ha => hl (List.mem_cons_of_mem g ha)
      · exact hstep g (hl List.mem_cons_self) x hx
  rw [← hd]
  exact hfold gs R.rootDart (fun _ h => h) (he.2.2.trans hf.2.2.symm)

private def chooseRawPoint {m : ℕ} (R : RawOrientedRootedMap m)
    (p : OrbitClass R.rotation.vertex) : RawOrientedPointedMap m :=
  ⟨R.rotation, R.rootDart, p⟩

private theorem chooseRawPoint_injective {m : ℕ} (R : RawOrientedRootedMap m) :
    Function.Injective (fun p => OrientedRootedPointedBipartiteMap.ofRaw (chooseRawPoint R p)) := by
  intro p q h
  obtain ⟨e, hα, hσ, hr, hp⟩ := OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp h
  have he : e = Equiv.refl _ := rootedDartIso_unique (R := R) (S := R)
    ⟨hα, hσ, hr⟩ ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  subst e
  exact (orbitMap_refl p).symm.trans hp

private def forgetPoint_rawFibreEquiv {m : ℕ} (R : RawOrientedRootedMap m) :
    OrbitClass R.rotation.vertex ≃
      {P : OrientedRootedPointedBipartiteMap m // forgetPoint P = .ofRaw R} := by
  let f (p : OrbitClass R.rotation.vertex) :
      {P : OrientedRootedPointedBipartiteMap m // forgetPoint P = .ofRaw R} :=
    ⟨OrientedRootedPointedBipartiteMap.ofRaw (chooseRawPoint R p), rfl⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => chooseRawPoint_injective R (congrArg Subtype.val h), ?_⟩
  rintro ⟨P, h⟩
  revert h
  refine Quotient.inductionOn P ?_
  intro S h
  change OrientedRootedBipartiteMap.ofRaw S.forgetPoint = .ofRaw R at h
  obtain ⟨e, hα, hσ, hr⟩ := OrientedRootedBipartiteMap.ofRaw_eq_iff.mp h
  refine ⟨orbitMap e hσ S.point, Subtype.ext ?_⟩
  exact (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr ⟨e, hα, hσ, hr, rfl⟩).symm

private theorem wellLabelled_ext_address {L M : WellLabelledPlaneTree}
    (ht : L.tree = M.tree)
    (hlabel : ∀ a (ha : L.tree.IsVertex a) (hb : M.tree.IsVertex a),
      L.label ⟨a, ha⟩ = M.label ⟨a, hb⟩) : L = M := by
  cases L with
  | mk t l lr lf ls ll =>
    cases M with
    | mk s k kr kf ks kl =>
      cases ht
      have he : l = k := funext (fun u => hlabel u.1 u.2 u.2)
      cases he
      rfl

private theorem dfs_index_eq {t s : PlaneTree} (ht : t = s) (a : List ℕ)
    (ha : t.IsVertex a) (hb : s.IsVertex a) :
    (t.dfsEquiv.symm ⟨a, ha⟩).1 = (s.dfsEquiv.symm ⟨a, hb⟩).1 := by
  subst s
  rfl

private noncomputable def uniformFinitePMF (X : Type*) [Fintype X] [Nonempty X] : PMF X :=
  BGW.Probability.weightedFinitePMFNNReal (fun _ : X => 1)
    (by simpa using (Fintype.card_pos : 0 < Fintype.card X))

private theorem uniformFinitePMF_apply (X : Type*) [Fintype X] [Nonempty X] (x : X) :
    uniformFinitePMF X x = (Nat.card X : ℝ≥0∞)⁻¹ := by
  rw [uniformFinitePMF, BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply, Nat.card_eq_fintype_card]
  simp

private theorem uniformFinitePMF_map_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (e : X ≃ Y) :
    (uniformFinitePMF X).map e = uniformFinitePMF Y := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype]
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Finset.sum_eq_single x]
  · rw [ite_eq_left rfl, uniformFinitePMF_apply, uniformFinitePMF_apply, Nat.card_congr e]
  · intro b _ hb
    exact ite_eq_right (fun he => hb (e.injective he.symm))
  · intro hx
    exact (hx (Finset.mem_univ _)).elim

private noncomputable def rawUniformPointPMF {m : ℕ}
    (R : RawOrientedRootedMap m) : PMF (OrientedRootedPointedBipartiteMap m) := by
  classical
  letI : Fintype (OrbitClass R.rotation.vertex) := Fintype.ofFinite _
  letI : Nonempty (OrbitClass R.rotation.vertex) :=
    ⟨orbit R.rotation.vertex R.rootDart⟩
  exact (uniformFinitePMF (OrbitClass R.rotation.vertex)).map fun point =>
    OrientedRootedPointedBipartiteMap.ofRaw
      ({ rotation := R.rotation, rootDart := R.rootDart, point := point } :
        RawOrientedPointedMap m)

private theorem rawUniformPointPMF_iso {m : ℕ}
    {R S : RawOrientedRootedMap m} (h : RawOrientedRootedMapIso R S) :
    rawUniformPointPMF R = rawUniformPointPMF S := by
  classical
  obtain ⟨e, hα, hσ, hr⟩ := h
  let E : OrbitClass R.rotation.vertex ≃ OrbitClass S.rotation.vertex := orbitEquiv e hσ
  let _ : Fintype (OrbitClass R.rotation.vertex) := Fintype.ofFinite _
  let _ : Fintype (OrbitClass S.rotation.vertex) := Fintype.ofFinite _
  let _ : Nonempty (OrbitClass R.rotation.vertex) := ⟨orbit R.rotation.vertex R.rootDart⟩
  let _ : Nonempty (OrbitClass S.rotation.vertex) := ⟨orbit S.rotation.vertex S.rootDart⟩
  let fR (p) := OrientedRootedPointedBipartiteMap.ofRaw (chooseRawPoint R p)
  let fS (p) := OrientedRootedPointedBipartiteMap.ofRaw (chooseRawPoint S p)
  have hf : fR = fS ∘ E := by
    funext p
    exact OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr ⟨e, hα, hσ, hr, rfl⟩
  change (uniformFinitePMF _).map fR = (uniformFinitePMF _).map fS
  rw [hf, ← PMF.map_comp, uniformFinitePMF_map_equiv E]

private theorem rawUniformPointPMF_apply {m : ℕ} (R : RawOrientedRootedMap m)
    (P : OrientedRootedPointedBipartiteMap m) :
    rawUniformPointPMF R P = (by
      classical
      exact if forgetPoint P = OrientedRootedBipartiteMap.ofRaw R then
        (Nat.card (OrbitClass R.rotation.vertex) : ℝ≥0∞)⁻¹ else 0) := by
  classical
  let _ : Fintype (OrbitClass R.rotation.vertex) := Fintype.ofFinite _
  let _ : Nonempty (OrbitClass R.rotation.vertex) := ⟨orbit R.rotation.vertex R.rootDart⟩
  let f (p) := OrientedRootedPointedBipartiteMap.ofRaw (chooseRawPoint R p)
  have hfst (p) : forgetPoint (f p) = OrientedRootedBipartiteMap.ofRaw R := rfl
  change (uniformFinitePMF _ |>.map f) P = _
  rw [PMF.map_apply, tsum_fintype]
  by_cases h : forgetPoint P = OrientedRootedBipartiteMap.ofRaw R
  · obtain ⟨p, hp⟩ := (forgetPoint_rawFibreEquiv R).surjective ⟨P, h⟩
    have he : f p = P := congrArg Subtype.val hp
    rw [ite_eq_left h, Finset.sum_eq_single p]
    · rw [ite_eq_left he.symm, uniformFinitePMF_apply]
    · intro b _ hb
      exact ite_eq_right (fun hb' => hb (chooseRawPoint_injective R (hb'.symm.trans he.symm)))
    · intro hp
      exact (hp (Finset.mem_univ _)).elim
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero (fun p _ =>
      ite_eq_right (fun he => h ((congrArg forgetPoint he).trans (hfst p))))

private theorem forgetPoint_vertexCount {m : ℕ} (P : OrientedRootedPointedBipartiteMap m) :
    unpointedVertexCount (forgetPoint P) = orientedVertexCount P := by
  induction P using Quotient.inductionOn with
  | _ R => rfl

private def forgetPointCell {n K : ℕ} (P : OrientedPointedMapCell n K) :
    OrientedRootedMapCell n K :=
  ⟨forgetPoint P.1, (forgetPoint_vertexCount P.1).trans P.2⟩

private def forgetPointCell_fibreEquiv {n K : ℕ} (M : OrientedRootedMapCell n K) :
    {P : OrientedPointedMapCell n K // forgetPointCell P = M} ≃
      {P : OrientedRootedPointedBipartiteMap (n - 1) // forgetPoint P = M.1} where
  toFun P := ⟨P.1.1, congrArg Subtype.val P.2⟩
  invFun P := ⟨⟨P.1, (forgetPoint_vertexCount P.1).symm.trans
    ((congrArg unpointedVertexCount P.2).trans M.2)⟩, Subtype.ext P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped OrientedPointedMapCell OrientedRootedMapCell

private theorem sum_weight_forgetPointCell {n K : ℕ} (W : OrientedRootedMapCell n K → ℝ≥0)
    (h : ∀ M : OrientedRootedMapCell n K, Nat.card
      {P : OrientedRootedPointedBipartiteMap (n - 1) // forgetPoint P = M.1} = K + 1) :
    ∑ P : OrientedPointedMapCell n K, W (forgetPointCell P) =
      (K + 1) * ∑ M : OrientedRootedMapCell n K, W M := by
  classical
  let e := Equiv.sigmaFiberEquiv (forgetPointCell (n := n) (K := K))
  calc
    _ = ∑ z, W (forgetPointCell (e z)) :=
      (Equiv.sum_comp e (fun P => W (forgetPointCell P))).symm
    _ = ∑ M : OrientedRootedMapCell n K,
        ∑ P : {P : OrientedPointedMapCell n K // forgetPointCell P = M}, W M := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro M _
      exact Finset.sum_congr rfl fun P _ => congrArg W P.2
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro M _
      have hcard : Fintype.card {P : OrientedPointedMapCell n K // forgetPointCell P = M} =
          K + 1 :=
        (Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (forgetPointCell_fibreEquiv M))).trans
          (h M)
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end BGW.RandomMaps
