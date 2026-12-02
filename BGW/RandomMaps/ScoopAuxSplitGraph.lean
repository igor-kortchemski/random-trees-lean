/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitFill
import all BGW.RandomMaps.ScoopAuxSplitBase

/-!
# The simplified scoop boundary graph

The simplified boundary is identified with the cactus and with the contracted
Janson–Stefánsson looptree.
-/

public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees
open BGW.Multitype.TwoType (jsCollapseEven)

namespace BGW.RandomMaps



namespace RawBoundaryMap

variable {m : ℕ} (R : RawBoundaryMap m)

/-- The simplified boundary `∂T`, equal to simplified Scoop(T): exterior vertices joined by an
external dart. Loops and multiplicities are removed. -/
def scoopGraph : SimpleGraph R.ExteriorVertex :=
  SimpleGraph.fromRel fun x y => ∃ d : R.ExternalDart,
    orbit R.rotation.vertex d.1 = x.1 ∧ orbit R.rotation.vertex (R.rotation.edge d.1) = y.1

private def exteriorOf (d : R.ExternalDart) : R.ExteriorVertex :=
  ⟨orbit R.rotation.vertex d.1, ⟨d.1, d.2, rfl⟩⟩

private theorem isExternal_pow (a : R.ExternalDart) (n : ℕ) :
    R.IsExternal ((R.rotation.facePerm ^ n) a.1) := by
  induction n with
  | zero => exact a.2
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (R.isExternal_facePerm_iff _).2 ih

private theorem exterior_reachable (d e : R.ExternalDart) :
    R.scoopGraph.Reachable (R.exteriorOf d) (R.exteriorOf e) := by
  have step (a : R.ExternalDart) :
      R.scoopGraph.Reachable (R.exteriorOf a)
        (R.exteriorOf ⟨R.rotation.facePerm a.1,
          (R.isExternal_facePerm_iff a.1).2 a.2⟩) := by
    let b : R.ExternalDart := ⟨R.rotation.facePerm a.1,
      (R.isExternal_facePerm_iff a.1).2 a.2⟩
    change R.scoopGraph.Reachable (R.exteriorOf a) (R.exteriorOf b)
    by_cases h : R.exteriorOf a = R.exteriorOf b
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      rw [scoopGraph, SimpleGraph.fromRel_adj]
      refine ⟨h, Or.inl ⟨a, rfl, ?_⟩⟩
      exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
        (Equiv.Perm.SameCycle.refl R.rotation.vertex _)).symm
  have hnat (a : R.ExternalDart) (n : ℕ) :
      R.scoopGraph.Reachable (R.exteriorOf a)
        (R.exteriorOf ⟨(R.rotation.facePerm ^ n) a.1, R.isExternal_pow a n⟩) := by
    induction n generalizing a with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      have hs := step ⟨(R.rotation.facePerm ^ n) a.1, R.isExternal_pow a n⟩
      have hi := ih a
      exact hi.trans (by simpa only [pow_succ', Equiv.Perm.mul_apply] using hs)
  have hcycle : R.rotation.facePerm.SameCycle d.1 e.1 := d.2.symm.trans e.2
  obtain ⟨z, hz⟩ := hcycle
  change (R.rotation.facePerm ^ z) d.1 = e.1 at hz
  cases z with
  | ofNat n =>
    let ez : R.ExternalDart := ⟨(R.rotation.facePerm ^ (n : ℤ)) d.1, by
      have hz' : (R.rotation.facePerm ^ (n : ℤ)) d.1 = e.1 := hz
      rw [hz']
      exact e.2⟩
    have hez : ez = e := Subtype.ext (by exact hz)
    have h : R.scoopGraph.Reachable (R.exteriorOf d) (R.exteriorOf ez) := hnat d n
    rwa [hez] at h
  | negSucc n =>
    have h := (hnat e (n + 1)).symm
    have hpow : (R.rotation.facePerm ^ (n + 1 : ℕ)) e.1 = d.1 := by
      rw [← hz]
      simp only [zpow_negSucc, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    have heq : (⟨(R.rotation.facePerm ^ (n + 1 : ℕ)) e.1,
        R.isExternal_pow e (n + 1)⟩ : R.ExternalDart) = d := Subtype.ext hpow
    rw [heq] at h
    exact h


private theorem mem_zip_rotate_one_scoop {α : Type*} {x y : α} {l : List α} :
    (x, y) ∈ l.zip (l.rotate 1) ↔
      ∃ i, ∃ hi : i < l.length, x = l[i] ∧
        y = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  constructor
  · intro h
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h
    have hi' : i < l.length := by simpa using hi
    simp only [List.getElem_zip, Prod.mk.injEq] at hget
    rw [List.getElem_rotate] at hget
    exact ⟨i, hi', hget.1.symm, hget.2.symm⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp [hi], ?_⟩
    simp only [List.getElem_zip, List.getElem_rotate]

private theorem componentCycleData (b : BlackVertex R.scoopTree) :
    ∃ E : Fin (childCount R.scoopTree b.1.1 + 1) ≃
        {e : R.ExternalDart // orbit R.scoopPerm e = R.componentEquiv b},
      (R.scoopPerm ^ (childCount R.scoopTree b.1.1 + 1))
          (R.firstDart (R.componentEquiv b)) = R.firstDart (R.componentEquiv b) ∧
      ∀ j : Fin (childCount R.scoopTree b.1.1 + 1),
        (E j).1 = (R.scoopPerm ^ (j : ℕ)) (R.firstDart (R.componentEquiv b)) := by
  obtain ⟨r, hr, hret, hmin, E, hE⟩ :=
    orbitCycleDataOfFinite R.scoopPerm (R.firstDart (R.componentEquiv b))
  have hcard : Nat.card {e : R.ExternalDart // orbit R.scoopPerm e = R.componentEquiv b} =
      childCount R.scoopTree b.1.1 + 1 := by
    rw [← R.perimeter_filling, R.perimeter_filling_componentEquiv]
  let E' : Fin r ≃ {e : R.ExternalDart // orbit R.scoopPerm e = R.componentEquiv b} :=
    E.trans (Equiv.subtypeEquivRight fun e => by
      constructor
      · intro h
        calc
          orbit R.scoopPerm e = orbit R.scoopPerm (R.firstDart (R.componentEquiv b)) :=
            Quotient.sound h.symm
          _ = R.componentEquiv b := R.orbit_firstDart _
      · intro h
        have heq : orbit R.scoopPerm (R.firstDart (R.componentEquiv b)) =
            orbit R.scoopPerm e := (R.orbit_firstDart _).trans h.symm
        exact Quotient.exact heq)
  have hr' : r = childCount R.scoopTree b.1.1 + 1 := by
    have hc := Nat.card_congr E' 
    rw [hcard] at hc
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hc
  subst r
  exact ⟨E', hret, fun j => hE j⟩

private theorem exterior_cycle_entry (b : BlackVertex R.scoopTree)
    (E : Fin (childCount R.scoopTree b.1.1 + 1) ≃
      {e : R.ExternalDart // orbit R.scoopPerm e = R.componentEquiv b})
    (hE : ∀ j : Fin (childCount R.scoopTree b.1.1 + 1),
      (E j).1 = (R.scoopPerm ^ (j : ℕ)) (R.firstDart (R.componentEquiv b)))
    (j : Fin (childCount R.scoopTree b.1.1 + 1)) :
    R.exteriorEquiv ((blackCycle R.scoopTree b)[(j : ℕ)]'(by
      rw [length_blackCycle]; exact j.isLt)) = R.exteriorOf (E j) := by
  apply Subtype.ext
  change (R.exteriorEquiv _).1 = orbit R.rotation.vertex (E j).1
  rw [hE]
  exact R.exteriorEquiv_blackCycle b j

private theorem directed_scoop_of_cactus {x y : WhiteVertex R.scoopTree}
    (b : BlackVertex R.scoopTree)
    (h : (x, y) ∈ (blackCycle R.scoopTree b).zip ((blackCycle R.scoopTree b).rotate 1)) :
    ∃ d : R.ExternalDart, orbit R.scoopPerm d = R.componentEquiv b ∧
      R.exteriorEquiv x = R.exteriorOf d ∧
      R.exteriorEquiv y = R.exteriorOf (R.scoopPerm d) := by
  obtain ⟨E, hret, hE⟩ := R.componentCycleData b
  obtain ⟨i, hi, hx, hy⟩ := mem_zip_rotate_one_scoop.mp h
  simp only [length_blackCycle] at hi hx hy
  let j : Fin (childCount R.scoopTree b.1.1 + 1) := ⟨i, hi⟩
  let j' : Fin (childCount R.scoopTree b.1.1 + 1) :=
    ⟨(i + 1) % (childCount R.scoopTree b.1.1 + 1), Nat.mod_lt _ (by omega)⟩
  have hx' : R.exteriorEquiv x = R.exteriorOf (E j) := by
    rw [hx]
    exact R.exterior_cycle_entry b E hE j
  have hnext : R.scoopPerm (E j) = E j' := by
    apply Subtype.ext
    rw [hE, hE]
    have hp : (R.scoopPerm ^ (i + 1)) (R.firstDart (R.componentEquiv b)) =
        R.scoopPerm ((R.scoopPerm ^ i) (R.firstDart (R.componentEquiv b))) := by
      simp only [pow_succ', Equiv.Perm.mul_apply]
    by_cases hlast : i + 1 = childCount R.scoopTree b.1.1 + 1
    · have hmod : (j' : ℕ) = 0 := by simp [j', hlast]
      rw [hmod]
      exact congrArg Subtype.val (calc
        _ = (R.scoopPerm ^ (i + 1)) (R.firstDart (R.componentEquiv b)) := hp.symm
        _ = R.firstDart (R.componentEquiv b) := by rw [hlast, hret]
        _ = (R.scoopPerm ^ 0) (R.firstDart (R.componentEquiv b)) := by simp)
    · have hmod : (j' : ℕ) = i + 1 := by
        simp [j', Nat.mod_eq_of_lt (by omega : i + 1 < childCount R.scoopTree b.1.1 + 1)]
      rw [hmod]
      exact congrArg Subtype.val hp.symm
  refine ⟨(E j).1, (E j).2, hx', ?_⟩
  rw [hy, hnext]
  exact R.exterior_cycle_entry b E hE j'

private theorem directed_cactus_of_scoop {x y : WhiteVertex R.scoopTree}
    (b : BlackVertex R.scoopTree) (d : R.ExternalDart)
    (hd : orbit R.scoopPerm d = R.componentEquiv b)
    (hx : R.exteriorEquiv x = R.exteriorOf d)
    (hy : R.exteriorEquiv y = R.exteriorOf (R.scoopPerm d)) :
    (x, y) ∈ (blackCycle R.scoopTree b).zip ((blackCycle R.scoopTree b).rotate 1) := by
  obtain ⟨E, hret, hE⟩ := R.componentCycleData b
  have hd' : orbit R.scoopPerm d = R.componentEquiv b := hd
  obtain ⟨j, hj⟩ := E.surjective ⟨d, hd⟩
  have hjd : (E j).1 = d := congrArg Subtype.val hj
  have hx' : x = (blackCycle R.scoopTree b)[(j : ℕ)]'(by
      rw [length_blackCycle]; exact j.isLt) := by
    apply R.exteriorEquiv.injective
    rw [R.exterior_cycle_entry b E hE j, hx, hjd]
  let j' : Fin (childCount R.scoopTree b.1.1 + 1) :=
    ⟨((j : ℕ) + 1) % (childCount R.scoopTree b.1.1 + 1), Nat.mod_lt _ (by omega)⟩
  have hnext : R.scoopPerm d = E j' := by
    rw [← hjd]
    apply Subtype.ext
    rw [hE, hE]
    have hp : (R.scoopPerm ^ ((j : ℕ) + 1)) (R.firstDart (R.componentEquiv b)) =
        R.scoopPerm ((R.scoopPerm ^ (j : ℕ)) (R.firstDart (R.componentEquiv b))) := by
      simp only [pow_succ', Equiv.Perm.mul_apply]
    by_cases hlast : (j : ℕ) + 1 = childCount R.scoopTree b.1.1 + 1
    · have hmod : (j' : ℕ) = 0 := by simp [j', hlast]
      rw [hmod]
      exact congrArg Subtype.val (calc
        _ = (R.scoopPerm ^ ((j : ℕ) + 1)) (R.firstDart (R.componentEquiv b)) := hp.symm
        _ = R.firstDart (R.componentEquiv b) := by rw [hlast, hret]
        _ = (R.scoopPerm ^ 0) (R.firstDart (R.componentEquiv b)) := by simp)
    · have hmod : (j' : ℕ) = (j : ℕ) + 1 := by
        simp [j', Nat.mod_eq_of_lt (by omega : (j : ℕ) + 1 <
          childCount R.scoopTree b.1.1 + 1)]
      rw [hmod]
      exact congrArg Subtype.val hp.symm
  have hy' : y = (blackCycle R.scoopTree b)[(j' : ℕ)]'(by
      rw [length_blackCycle]; exact j'.isLt) := by
    apply R.exteriorEquiv.injective
    rw [R.exterior_cycle_entry b E hE j', hy, hnext]
  exact mem_zip_rotate_one_scoop.mpr ⟨j, by simpa only [length_blackCycle] using j.isLt,
    hx', by simpa only [length_blackCycle, j'] using hy'⟩


/-- Adjacency means unequal endpoints joined by an external dart in either orientation. -/
theorem scoopGraph_adj_iff (x y : R.ExteriorVertex) :
    R.scoopGraph.Adj x y ↔ x ≠ y ∧
      ((∃ d : R.ExternalDart,
        orbit R.rotation.vertex d.1 = x.1 ∧
        orbit R.rotation.vertex (R.rotation.edge d.1) = y.1) ∨
      (∃ d : R.ExternalDart,
        orbit R.rotation.vertex d.1 = y.1 ∧
        orbit R.rotation.vertex (R.rotation.edge d.1) = x.1)) := by
  exact SimpleGraph.fromRel_adj _ _ _

/-- The boundary graph is connected. -/
theorem scoopGraph_connected : R.scoopGraph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable R.scoopGraph).2
  refine ⟨R.exteriorOf (R.externalWalk 0), fun x => ?_⟩
  obtain ⟨d, hd, hdx⟩ := x.2
  have hx : R.exteriorOf ⟨d, hd⟩ = x := Subtype.ext hdx
  rw [← hx]
  exact R.exterior_reachable (R.externalWalk 0) ⟨d, hd⟩

private theorem scoopGraph_adj_iff_cactus {x y : R.ExteriorVertex} :
    (cactusGraph R.scoopTree).Adj (R.exteriorEquiv.symm x) (R.exteriorEquiv.symm y) ↔
      R.scoopGraph.Adj x y := by
  rw [cactusGraph_adj_iff, R.scoopGraph_adj_iff]
  have hne : R.exteriorEquiv.symm x ≠ R.exteriorEquiv.symm y ↔ x ≠ y :=
    R.exteriorEquiv.symm.apply_eq_iff_eq.not
  rw [hne]
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨b, h⟩ | ⟨b, h⟩)
    · obtain ⟨d, hd, hx, hy⟩ := R.directed_scoop_of_cactus b h
      refine Or.inl ⟨⟨d.1, d.2⟩, ?_, ?_⟩
      · change orbit R.rotation.vertex d.1 = x.1
        have := congrArg Subtype.val hx
        simpa only [Equiv.apply_symm_apply, exteriorOf] using this.symm
      · change orbit R.rotation.vertex (R.rotation.edge d.1) = y.1
        have hnext := R.orbit_vertex_scoopFacePerm d.2
        rw [← R.scoopPerm_apply] at hnext
        have hxy := congrArg Subtype.val hy
        simpa only [Equiv.apply_symm_apply, exteriorOf] using hnext.symm.trans hxy.symm
    · obtain ⟨d, hd, hy, hx⟩ := R.directed_scoop_of_cactus b h
      refine Or.inr ⟨⟨d.1, d.2⟩, ?_, ?_⟩
      · change orbit R.rotation.vertex d.1 = y.1
        have := congrArg Subtype.val hy
        simpa only [Equiv.apply_symm_apply, exteriorOf] using this.symm
      · change orbit R.rotation.vertex (R.rotation.edge d.1) = x.1
        have hnext := R.orbit_vertex_scoopFacePerm d.2
        rw [← R.scoopPerm_apply] at hnext
        have hxy := congrArg Subtype.val hx
        simpa only [Equiv.apply_symm_apply, exteriorOf] using hnext.symm.trans hxy.symm
  · rintro (⟨d, hx, hy⟩ | ⟨d, hy, hx⟩)
    · let b := R.componentEquiv.symm (orbit R.scoopPerm d)
      have hd : orbit R.scoopPerm d = R.componentEquiv b := by simp [b]
      have hx' : R.exteriorEquiv (R.exteriorEquiv.symm x) = R.exteriorOf d := by
        apply Subtype.ext
        simpa only [Equiv.apply_symm_apply, exteriorOf] using hx.symm
      have hy' : R.exteriorEquiv (R.exteriorEquiv.symm y) =
          R.exteriorOf (R.scoopPerm d) := by
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
        change y.1 = orbit R.rotation.vertex (R.scoopPerm d).1
        rw [R.scoopPerm_apply, R.orbit_vertex_scoopFacePerm d.2]
        exact hy.symm
      exact Or.inl ⟨b, R.directed_cactus_of_scoop b d hd hx' hy'⟩
    · let b := R.componentEquiv.symm (orbit R.scoopPerm d)
      have hd : orbit R.scoopPerm d = R.componentEquiv b := by simp [b]
      have hy' : R.exteriorEquiv (R.exteriorEquiv.symm y) = R.exteriorOf d := by
        apply Subtype.ext
        simpa only [Equiv.apply_symm_apply, exteriorOf] using hy.symm
      have hx' : R.exteriorEquiv (R.exteriorEquiv.symm x) =
          R.exteriorOf (R.scoopPerm d) := by
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply]
        change x.1 = orbit R.rotation.vertex (R.scoopPerm d).1
        rw [R.scoopPerm_apply, R.orbit_vertex_scoopFacePerm d.2]
        exact hx.symm
      exact Or.inr ⟨b, R.directed_cactus_of_scoop b d hd hy' hx'⟩


/-- The boundary graph is the cactus graph of the tree of components. -/
def scoopGraphIsoCactus : R.scoopGraph ≃g cactusGraph R.scoopTree where
  toEquiv := R.exteriorEquiv.symm
  map_rel_iff' := R.scoopGraph_adj_iff_cactus

/-- **`lem:claim`** ([CurienKortchemski2015] :606), simplified-graph form: the boundary graph
is the contracted
looptree of the Janson–Stefánsson transform of the tree of components. -/
def scoopGraphIsoContracted : R.scoopGraph ≃g contractedGraph (jsCollapseEven R.scoopTree) :=
  R.scoopGraphIsoCactus.trans (cactusContractedIso R.scoopTree)

/-- The metric form used in [CurienKortchemski2015] (:643): the isomorphism is an isometry onto
the contracted
looptree. -/
theorem dist_scoopGraphIsoContracted (x y : R.ExteriorVertex) :
    dist (R.scoopGraphIsoContracted x) (R.scoopGraphIsoContracted y) =
      (R.scoopGraph.dist x y : ℝ) := by
  rw [dist_contracted_eq]
  have hc : (contractedGraph (jsCollapseEven R.scoopTree)).Connected :=
    R.scoopGraphIsoContracted.connected_iff.mp R.scoopGraph_connected
  have hnat : (contractedGraph (jsCollapseEven R.scoopTree)).dist
      (R.scoopGraphIsoContracted x) (R.scoopGraphIsoContracted y) = R.scoopGraph.dist x y := by
    apply le_antisymm
    · obtain ⟨w, hw⟩ := R.scoopGraph_connected.exists_walk_length_eq_dist x y
      rw [← hw]
      simpa using SimpleGraph.dist_le (w.map R.scoopGraphIsoContracted.toHom)
    · obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist
        (R.scoopGraphIsoContracted x) (R.scoopGraphIsoContracted y)
      rw [← hw]
      simpa using SimpleGraph.dist_le (w.map R.scoopGraphIsoContracted.symm.toHom)
  exact_mod_cast hnat

end RawBoundaryMap

end BGW.RandomMaps

end
