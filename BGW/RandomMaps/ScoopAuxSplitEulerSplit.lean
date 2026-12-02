/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitCount
import Mathlib.SetTheory.Cardinal.Finite
import all BGW.RandomMaps.ScoopAuxSplitCount
import all BGW.RandomMaps.ScoopAuxEulerGraph

/-!
# Euler's inequality after splitting

The split vertex permutation cuts the original vertex cycles into segments, each containing
exactly one external dart when the original vertex is exterior. Euler's inequality gives the
matching lower bound for the incidence count and identifies the connected split pieces.
-/

@[expose] public section

noncomputable section

namespace BGW.RandomMaps

private theorem sameCycle_subtypePerm_iff {D : Type*} (f : Equiv.Perm D)
    {P : D → Prop} (hf : ∀ d, P (f d) ↔ P d) (x y : Subtype P) :
    (f.subtypePerm hf).SameCycle x y ↔ f.SameCycle x.1 y.1 := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h := congrArg Subtype.val hz
    simpa only [Equiv.Perm.subtypePerm_zpow, Equiv.Perm.subtypePerm_apply] using h
  · rintro ⟨z, hz⟩
    refine ⟨z, Subtype.ext ?_⟩
    simpa only [Equiv.Perm.subtypePerm_zpow, Equiv.Perm.subtypePerm_apply] using hz

private def orbitRestrictMap {D : Type*} (f : Equiv.Perm D)
    {P : D → Prop} (hf : ∀ d, P (f d) ↔ P d) :
    OrbitClass (f.subtypePerm hf) →
      {c : OrbitClass f // ∃ d, P d ∧ orbit f d = c} :=
  Quotient.lift (fun d : Subtype P => ⟨orbit f d.1, ⟨d.1, d.2, rfl⟩⟩)
    (fun _ _ h => Subtype.ext (Quotient.sound ((sameCycle_subtypePerm_iff f hf _ _).mp h)))

private theorem orbitRestrictMap_bijective {D : Type*} (f : Equiv.Perm D)
    {P : D → Prop} (hf : ∀ d, P (f d) ↔ P d) :
    Function.Bijective (orbitRestrictMap f hf) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        intro h
        apply Quotient.sound
        apply (sameCycle_subtypePerm_iff f hf _ _).mpr
        exact Quotient.exact (congrArg Subtype.val h)
  · rintro ⟨c, d, hd, hdc⟩
    refine ⟨orbit (f.subtypePerm hf) ⟨d, hd⟩, Subtype.ext ?_⟩
    exact hdc

private def orbitRestrictEquiv {D : Type*} (f : Equiv.Perm D)
    {P : D → Prop} (hf : ∀ d, P (f d) ↔ P d) :
    OrbitClass (f.subtypePerm hf) ≃
      {c : OrbitClass f // ∃ d, P d ∧ orbit f d = c} :=
  Equiv.ofBijective _ (orbitRestrictMap_bijective f hf)

private theorem orbit_predicate_iff {D : Type*} [Finite D] (f : Equiv.Perm D)
    {P : D → Prop} (hf : ∀ d, P (f d) ↔ P d) {d e : D} (h : orbit f d = orbit f e) :
    P d ↔ P e := by
  obtain ⟨n, hn⟩ := (Quotient.exact h : f.SameCycle d e).exists_nat_pow_eq
  rw [← hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ← ih]

private def orbitPartition {D : Type*} [Finite D] (f : Equiv.Perm D)
    {P : D → Prop} (hf : ∀ d, P (f d) ↔ P d) :
    OrbitClass (f.subtypePerm hf) ⊕
      OrbitClass (f.subtypePerm (p := fun d => ¬ P d) (fun d => not_congr (hf d))) ≃
        OrbitClass f := by
  classical
  let A (c : OrbitClass f) := ∃ d, P d ∧ orbit f d = c
  let B (c : OrbitClass f) := ∃ d, ¬ P d ∧ orbit f d = c
  have h (c : OrbitClass f) : B c ↔ ¬ A c := by
    constructor
    · rintro ⟨d, hd, hdc⟩ ⟨e, he, hec⟩
      exact hd ((orbit_predicate_iff f hf (hdc.trans hec.symm)).mpr he)
    · intro hn
      induction c using Quotient.inductionOn with
      | _ d => exact ⟨d, fun hd => hn ⟨d, hd, rfl⟩, rfl⟩
  exact (Equiv.sumCongr (orbitRestrictEquiv f hf)
    ((orbitRestrictEquiv f (P := fun d => ¬ P d) (fun d => not_congr (hf d))).trans
      (Equiv.subtypeEquivRight h))).trans
    (Equiv.sumCompl A)

end BGW.RandomMaps

namespace BGW.RandomMaps.RawBoundaryMap

open BGW.RandomMaps.ScoopEuler

variable {m : ℕ} (R : RawBoundaryMap m)

private theorem isExternal_facePerm_iff_aux (d : Fin (2 * m)) :
    R.IsExternal (R.rotation.facePerm d) ↔ R.IsExternal d :=
  R.isExternal_facePerm_iff d

private theorem scoopVertex_apply_of_not_external_edge {d : Fin (2 * m)}
    (hd : ¬ R.IsExternal (R.rotation.edge d)) : R.scoopVertexPerm d = R.rotation.vertex d := by
  rw [R.scoopVertexPerm_apply, R.scoopFacePerm_apply_of_not_isExternal hd]
  simp [PlanarRotationSystem.facePerm, R.rotation.edge_involutive]

private theorem facePerm_edge (d : Fin (2 * m)) :
    R.rotation.facePerm (R.rotation.edge d) = R.rotation.vertex d := by
  simp [PlanarRotationSystem.facePerm, R.rotation.edge_involutive]

/-- A dart in the segment starting at `e` and ending just before the next external dart. -/
private def InVertexSegment (e d : Fin (2 * m)) : Prop :=
  ∃ n : ℕ, (R.rotation.vertex ^ n) e = d ∧
    ∀ j, 0 < j → j ≤ n → ¬ R.IsExternal ((R.rotation.vertex ^ j) e)

private theorem inVertexSegment_step (e d : Fin (2 * m)) (he : R.IsExternal e)
    (hd : R.InVertexSegment e d) : R.InVertexSegment e (R.scoopVertexPerm d) := by
  obtain ⟨n, hn, hinterior⟩ := hd
  have hsucc : (R.rotation.vertex ^ (n + 1)) e = R.rotation.vertex d := by
    rw [pow_succ', Equiv.Perm.mul_apply, hn]
  by_cases hcut : R.IsExternal (R.rotation.edge d)
  · obtain ⟨k, hk, hhit, hkstep, hmin⟩ := R.scoopFacePerm_apply_of_isExternal hcut
    rw [R.facePerm_edge, ← hsucc] at hhit hkstep hmin
    have hback (j : ℕ) (hj : j ≤ n + 1) :
        (R.rotation.vertex.symm ^ j) ((R.rotation.vertex ^ (n + 1)) e) =
          (R.rotation.vertex ^ (n + 1 - j)) e := by
      simpa only [Equiv.symm_symm] using
        pow_apply_pow_symm_sub R.rotation.vertex.symm hj e
    have hkle : k ≤ n + 1 := by
      by_contra! h
      apply hmin (n + 1) (by omega) h
      simpa only [hback (n + 1) le_rfl, Nat.sub_self, pow_zero, Equiv.Perm.one_apply] using he
    have hkge : n + 1 ≤ k := by
      by_contra! h
      rw [hback k hkle] at hhit
      exact hinterior (n + 1 - k) (by omega) (by omega) hhit
    have hreturn : R.scoopVertexPerm d = e := by
      rw [R.scoopVertexPerm_apply, hkstep, le_antisymm hkle hkge, hback _ le_rfl]
      simp
    rw [hreturn]
    exact ⟨0, by simp, fun j hj hj₀ => (Nat.not_lt_of_ge hj₀ hj).elim⟩
  · rw [R.scoopVertex_apply_of_not_external_edge hcut]
    refine ⟨n + 1, hsucc, ?_⟩
    intro j hj hjn
    by_cases hj' : j ≤ n
    · exact hinterior j hj hj'
    · rw [show j = n + 1 by omega, hsucc, ← R.facePerm_edge]
      exact fun h => hcut ((R.isExternal_facePerm_iff _).mp h)

private theorem orbit_scoopVertex_injective_external :
    Function.Injective (fun e : R.ExternalDart => orbit R.scoopVertexPerm e.1) := by
  intro e f hef
  obtain ⟨n, hn⟩ := (Quotient.exact hef :
    R.scoopVertexPerm.SameCycle e.1 f.1).exists_nat_pow_eq
  have hseg (k : ℕ) : R.InVertexSegment e.1 ((R.scoopVertexPerm ^ k) e.1) := by
    induction k with
    | zero =>
      exact ⟨0, rfl, fun j hj hj₀ => (Nat.not_lt_of_ge hj₀ hj).elim⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact R.inVertexSegment_step _ _ e.2 ih
  obtain ⟨j, hj, hbefore⟩ := hn ▸ hseg n
  have hj₀ : j = 0 := by
    by_contra! h
    exact hbefore j (Nat.pos_of_ne_zero h) le_rfl (hj.symm ▸ f.2)
  exact Subtype.ext (by simpa [hj₀] using hj)

private theorem orbit_vertex_scoopVertex_step (d : Fin (2 * m)) :
    orbit R.rotation.vertex (R.scoopVertexPerm d) = orbit R.rotation.vertex d := by
  by_cases h : R.IsExternal (R.rotation.edge d)
  · rw [R.scoopVertexPerm_apply, R.orbit_vertex_scoopFacePerm h, R.rotation.edge_involutive]
  · rw [R.scoopVertex_apply_of_not_external_edge h]
    exact Quotient.sound
      (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

private theorem orbit_vertex_eq_of_split {d e : Fin (2 * m)}
    (h : orbit R.scoopVertexPerm d = orbit R.scoopVertexPerm e) :
    orbit R.rotation.vertex d = orbit R.rotation.vertex e := by
  obtain ⟨n, hn⟩ := (Quotient.exact h : R.scoopVertexPerm.SameCycle d e).exists_nat_pow_eq
  rw [← hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, R.orbit_vertex_scoopVertex_step, ← ih]

private theorem split_vertex_card_lower :
    Nat.card (OrbitClass R.rotation.vertex) + R.perimeter ≤
      Nat.card (OrbitClass R.scoopVertexPerm) + Nat.card R.ExteriorVertex := by
  classical
  let A (v : OrbitClass R.rotation.vertex) :=
    ∃ d, R.IsExternal d ∧ orbit R.rotation.vertex d = v
  have hcard := Nat.card_congr (Equiv.sumCompl A)
  rw [Nat.card_sum] at hcard
  have hrep (v : OrbitClass R.rotation.vertex) : ∃ d, orbit R.rotation.vertex d = v := by
    induction v using Quotient.inductionOn with
    | _ d => exact ⟨d, rfl⟩
  let f : R.ExternalDart ⊕ {v // ¬ A v} → OrbitClass R.scoopVertexPerm :=
    Sum.elim (fun d => orbit R.scoopVertexPerm d.1)
      (fun v => orbit R.scoopVertexPerm (hrep v.1).choose)
  have hinj : Function.Injective f := by
    intro x y h
    cases x with
    | inl d =>
      cases y with
      | inl e => exact congrArg Sum.inl (R.orbit_scoopVertex_injective_external h)
      | inr v =>
        have hv := R.orbit_vertex_eq_of_split h
        exact (v.2 ⟨d.1, d.2, hv.trans (hrep v.1).choose_spec⟩).elim
    | inr v =>
      cases y with
      | inl d =>
        have hv := R.orbit_vertex_eq_of_split h.symm
        exact (v.2 ⟨d.1, d.2, hv.trans (hrep v.1).choose_spec⟩).elim
      | inr w =>
        have hv := R.orbit_vertex_eq_of_split h
        exact congrArg Sum.inr (Subtype.ext
          ((hrep v.1).choose_spec.symm.trans (hv.trans (hrep w.1).choose_spec)))
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sum] at hle
  change Nat.card R.ExteriorVertex + Nat.card {v // ¬ A v} = _ at hcard
  change R.perimeter + Nat.card {v // ¬ A v} ≤ _ at hle
  omega

private theorem split_face_card :
    Nat.card (OrbitClass R.scoopFacePerm) + 1 =
      Nat.card (OrbitClass R.rotation.facePerm) + Nat.card R.Component := by
  classical
  have hsplit := Nat.card_congr (orbitPartition R.scoopFacePerm R.isExternal_scoopFacePerm_iff)
  have horig := Nat.card_congr (orbitPartition R.rotation.facePerm R.isExternal_facePerm_iff)
  rw [Nat.card_sum] at hsplit horig
  have hinternal :
      R.scoopFacePerm.subtypePerm (p := fun d => ¬ R.IsExternal d)
          (fun d => not_congr (R.isExternal_scoopFacePerm_iff d)) =
        R.rotation.facePerm.subtypePerm
          (fun d => not_congr (R.isExternal_facePerm_iff d)) := by
    apply Equiv.ext
    intro d
    apply Subtype.ext
    exact R.scoopFacePerm_apply_of_not_isExternal d.2
  rw [hinternal] at hsplit
  have hsingle : Nat.card (OrbitClass
      (R.rotation.facePerm.subtypePerm R.isExternal_facePerm_iff)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    let e := orbit (R.rotation.facePerm.subtypePerm R.isExternal_facePerm_iff) (R.externalWalk 0)
    refine ⟨?_, ⟨e⟩⟩
    have he (c : OrbitClass (R.rotation.facePerm.subtypePerm R.isExternal_facePerm_iff)) :
        c = e := by
      induction c using Quotient.inductionOn with
      | _ d =>
        apply Quotient.sound
        apply (sameCycle_subtypePerm_iff R.rotation.facePerm R.isExternal_facePerm_iff _ _).mpr
        have hroot : (R.externalWalk 0).1 = R.rotation.edge R.rootDart := by
          simp [R.externalWalk_apply]
        rw [hroot]
        exact d.2.symm
    exact ⟨fun a b => (he a).trans (he b).symm⟩
  rw [hsingle] at horig
  change Nat.card R.Component + _ = _ at hsplit
  omega

private theorem splitGraph_component_edge (l : List (Fin (2 * m) × Fin (2 * m)))
    (hl : (l.map fun p => Equiv.swap p.1 p.2).prod = R.rotation.edge) (d : Fin (2 * m)) :
    (swapGraph R.scoopVertexPerm l).connectedComponentMk
      (orbit R.scoopVertexPerm d) =
    (swapGraph R.scoopVertexPerm l).connectedComponentMk
      (orbit R.scoopVertexPerm (R.rotation.edge d)) := by
  apply Quot.sound
  have h := swapGraph_prod_reachable R.scoopVertexPerm l d
  rw [hl] at h
  exact h

private def SplitHasExternal (l : List (Fin (2 * m) × Fin (2 * m))) (d : Fin (2 * m)) :=
  ∃ e : R.ExternalDart, (swapGraph R.scoopVertexPerm l).connectedComponentMk
    (orbit R.scoopVertexPerm e.1) =
  (swapGraph R.scoopVertexPerm l).connectedComponentMk
    (orbit R.scoopVertexPerm d)

private theorem split_invariant_of_rotationConnected (P : Fin (2 * m) → Prop)
    (hext : ∀ d, R.IsExternal d → P d)
    (hedge : ∀ d, P d → P (R.rotation.edge d))
    (hsplit : ∀ d, P d → P (R.scoopVertexPerm d)) (d : Fin (2 * m)) : P d := by
  have hvertex (x : Fin (2 * m)) (hx : P x) : P (R.rotation.vertex x) := by
    by_cases he : R.IsExternal (R.rotation.edge x)
    · rw [← R.facePerm_edge]
      exact hext _ ((R.isExternal_facePerm_iff _).mpr he)
    · rw [← R.scoopVertex_apply_of_not_external_edge he]
      exact hsplit x hx
  have hpow (n : ℕ) (x : Fin (2 * m)) (hx : P x) : P ((R.rotation.vertex ^ n) x) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hvertex _ ih
  let e := R.rotation.edge R.rootDart
  obtain ⟨gs, hgs, hgd⟩ := R.rotation.connected e d
  have hfold (ws : List (Equiv.Perm (Fin (2 * m)))) (hw : ws ⊆ gs) (x : Fin (2 * m))
      (hx : P x) : P (ws.foldl (fun z g => g z) x) := by
    induction ws generalizing x with
    | nil => exact hx
    | cons g ws ih =>
      apply ih (fun a ha => hw (List.mem_cons_of_mem g ha)) (g x)
      rcases hgs g (hw List.mem_cons_self) with rfl | rfl | rfl | rfl
      · exact hedge x hx
      · have he : R.rotation.edge.symm = R.rotation.edge := by
          apply Equiv.ext
          intro z
          rw [Equiv.symm_apply_eq]
          exact (R.rotation.edge_involutive z).symm
        rw [he]
        exact hedge x hx
      · exact hvertex x hx
      · have hs : R.rotation.vertex.SameCycle x (R.rotation.vertex.symm x) :=
          Equiv.Perm.sameCycle_symm_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
        obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
        rw [← hk]
        exact hpow k x hx
  rw [← hgd]
  exact hfold gs (fun _ h => h) e (hext e (Equiv.Perm.SameCycle.refl _ _))

private theorem splitHasExternal_of_rotationConnected
    (l : List (Fin (2 * m) × Fin (2 * m)))
    (hl : (l.map fun p => Equiv.swap p.1 p.2).prod = R.rotation.edge)
    (d : Fin (2 * m)) : SplitHasExternal R l d := by
  apply R.split_invariant_of_rotationConnected (SplitHasExternal R l)
    (fun e he => ⟨⟨e, he⟩, rfl⟩)
  · rintro x ⟨e, he⟩
    exact ⟨e, he.trans (R.splitGraph_component_edge l hl x)⟩
  · rintro x ⟨e, he⟩
    refine ⟨e, he.trans ?_⟩
    congr 1
    exact Quotient.sound
      (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))

private def componentToSplitComponent (l : List (Fin (2 * m) × Fin (2 * m)))
    (hl : (l.map fun p => Equiv.swap p.1 p.2).prod = R.rotation.edge) :
    R.Component → (swapGraph R.scoopVertexPerm l).ConnectedComponent := by
  apply Quotient.lift (fun d : R.ExternalDart =>
    (swapGraph R.scoopVertexPerm l).connectedComponentMk (orbit R.scoopVertexPerm d.1))
  intro d e hde
  apply Quot.sound
  have hstep (x : Fin (2 * m)) :
      (swapGraph R.scoopVertexPerm l).Reachable (orbit R.scoopVertexPerm x)
        (orbit R.scoopVertexPerm (R.scoopFacePerm x)) := by
    have he := swapGraph_prod_reachable R.scoopVertexPerm l x
    rw [hl] at he
    have hs : orbit R.scoopVertexPerm (R.rotation.edge x) =
        orbit R.scoopVertexPerm (R.scoopFacePerm x) := by
      have hσ : R.scoopVertexPerm (R.rotation.edge x) = R.scoopFacePerm x := by
        rw [R.scoopVertexPerm_apply, R.rotation.edge_involutive]
      rw [← hσ]
      exact Quotient.sound (Equiv.Perm.sameCycle_apply_right.mpr
        (Equiv.Perm.SameCycle.refl _ _))
    exact he.trans (by rw [hs])
  have hpow (z : ℤ) (x : Fin (2 * m)) :
      (swapGraph R.scoopVertexPerm l).Reachable (orbit R.scoopVertexPerm x)
        (orbit R.scoopVertexPerm ((R.scoopFacePerm ^ z) x)) := by
    induction z using Int.induction_on generalizing x with
    | zero => exact .rfl
    | succ z ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact (hstep x).trans (ih (R.scoopFacePerm x))
    | pred z ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
        (hstep (R.scoopFacePerm.symm x)).symm.trans (ih (R.scoopFacePerm.symm x))
  obtain ⟨z, hz⟩ :=
    (sameCycle_subtypePerm_iff R.scoopFacePerm R.isExternal_scoopFacePerm_iff d e).mp hde
  simpa only [hz] using hpow z d.1

private theorem componentToSplitComponent_surjective
    (l : List (Fin (2 * m) × Fin (2 * m)))
    (hl : (l.map fun p => Equiv.swap p.1 p.2).prod = R.rotation.edge) :
    Function.Surjective (R.componentToSplitComponent l hl) := by
  intro k
  induction k using Quot.ind with
  | _ v =>
    induction v using Quotient.inductionOn with
    | _ d =>
      obtain ⟨e, he⟩ := R.splitHasExternal_of_rotationConnected l hl d
      exact ⟨orbit R.scoopPerm e, he⟩

private theorem split_euler_inequality_with_graph :
    ∃ l : List (Fin (2 * m) × Fin (2 * m)),
      (l.map fun p => Equiv.swap p.1 p.2).prod = R.rotation.edge ∧
      Nat.card (OrbitClass R.scoopVertexPerm) + Nat.card (OrbitClass R.scoopFacePerm) ≤
        m + 2 * Nat.card (swapGraph R.scoopVertexPerm l).ConnectedComponent := by
  classical
  have hsq : R.rotation.edge ^ 2 = 1 := by
    ext d
    simp [pow_two, Equiv.Perm.mul_apply, R.rotation.edge_involutive]
  obtain ⟨l, hl, hprod, hlength⟩ := exists_swap_list_of_sq_eq_one R.rotation.edge hsq
  have he := card_orbitClass_add_le_swap_list R.scoopVertexPerm l hl
  have hf : R.scoopFacePerm =
      R.scoopVertexPerm * (R.rotation.edge * R.scoopVertexPerm) * R.scoopVertexPerm⁻¹ := by
    have hf0 : R.scoopFacePerm = R.rotation.edge.trans R.scoopVertexPerm := by
      ext d
      simp [R.scoopVertexPerm_apply, R.rotation.edge_involutive]
    rw [hf0]
    ext d
    simp [Equiv.Perm.mul_apply]
  have hlen : l.length = m := by
    have hsupp : R.rotation.edge.support = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun d => Equiv.Perm.mem_support.mpr
        (R.rotation.edge_fixedPointFree d)
    have hc := hlength
    rw [hsupp, Finset.card_univ, Fintype.card_fin] at hc
    omega
  rw [hprod, card_orbitClass_conj R.scoopVertexPerm
    (R.rotation.edge * R.scoopVertexPerm), ← hf, hlen] at he
  exact ⟨l, hprod, by omega⟩

private theorem split_euler_inequality :
    ∃ V F K : ℕ, V = Nat.card (OrbitClass R.scoopVertexPerm) ∧
      F = Nat.card (OrbitClass R.scoopFacePerm) ∧
      V + F ≤ m + 2 * K ∧ K ≤ Nat.card R.Component := by
  obtain ⟨l, hl, hEuler⟩ := R.split_euler_inequality_with_graph
  exact ⟨_, _, _, rfl, rfl, hEuler,
    Nat.card_le_card_of_surjective _ (R.componentToSplitComponent_surjective l hl)⟩

private theorem perimeter_add_one_le_natCard_component_add_exterior :
    R.perimeter + 1 ≤ Nat.card R.Component + Nat.card R.ExteriorVertex := by
  obtain ⟨V, F, K, rfl, rfl, hEuler, hK⟩ := R.split_euler_inequality
  have hV := R.split_vertex_card_lower
  have hF := R.split_face_card
  have hgenus : Nat.card (OrbitClass R.rotation.vertex) +
      Nat.card (OrbitClass R.rotation.facePerm) = m + 2 := R.rotation.genus_zero
  omega

private theorem split_euler_equality :
    Nat.card (OrbitClass R.scoopVertexPerm) + Nat.card (OrbitClass R.scoopFacePerm) =
      m + 2 * Nat.card R.Component := by
  obtain ⟨V, F, K, rfl, rfl, hEuler, hK⟩ := R.split_euler_inequality
  have hV := R.split_vertex_card_lower
  have hF := R.split_face_card
  have hgenus : Nat.card (OrbitClass R.rotation.vertex) +
      Nat.card (OrbitClass R.rotation.facePerm) = m + 2 := R.rotation.genus_zero
  have hcount := R.natCard_component_add_exterior_le
  omega

private theorem incidence_isTree_bijective :
    (indexedIncidenceGraph R.exteriorAt R.componentAt).IsTree ∧
      Function.Bijective (indexedIncidenceEdge R.exteriorAt R.componentAt) := by
  have hconn := indexedIncidenceGraph_connected_of_rotation R.perimeter_pos
    R.exteriorAt R.componentAt R.exteriorAt_surjective R.componentAt_surjective
    R.previousComponentIndex R.componentAt_previousComponentIndex
    R.exteriorAt_rotate_previousComponentIndex
  have hsurj := indexedIncidenceEdge_surjective R.exteriorAt R.componentAt
  have hle := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_sum] at hle
  have hlower := R.perimeter_add_one_le_natCard_component_add_exterior
  have hupper := Nat.card_le_card_of_surjective _ hsurj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hupper
  have hcard : Nat.card (indexedIncidenceGraph R.exteriorAt R.componentAt).edgeSet =
      R.perimeter := by
    exact le_antisymm hupper (by omega)
  constructor
  · apply SimpleGraph.isTree_iff_connected_and_card.mpr
    exact ⟨hconn, by rw [Nat.card_sum, hcard]; omega⟩
  · apply (Nat.bijective_iff_surjective_and_card _).mpr
    exact ⟨hsurj, by simp [hcard]⟩

private theorem split_component_labels :
    ∃ f : Fin (2 * m) → R.Component,
      (∀ d : R.ExternalDart, f d.1 = orbit R.scoopPerm d) ∧
      (∀ d, f (R.rotation.edge d) = f d) ∧
      (∀ d, f (R.scoopVertexPerm d) = f d) := by
  classical
  obtain ⟨l, hl, hEuler⟩ := R.split_euler_inequality_with_graph
  have hsur := R.componentToSplitComponent_surjective l hl
  have hK := Nat.card_le_card_of_surjective _ hsur
  have heq := R.split_euler_equality
  let E := Equiv.ofBijective _ ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hsur, by omega⟩)
  let k (d : Fin (2 * m)) := (swapGraph R.scoopVertexPerm l).connectedComponentMk
    (orbit R.scoopVertexPerm d)
  refine ⟨fun d => E.symm (k d), ?_, ?_, ?_⟩
  · intro d
    apply E.injective
    rw [Equiv.apply_symm_apply]
    rfl
  · intro d
    exact congrArg E.symm (R.splitGraph_component_edge l hl d).symm
  · intro d
    apply congrArg E.symm
    apply congrArg (swapGraph R.scoopVertexPerm l).connectedComponentMk
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
      (Equiv.Perm.SameCycle.refl _ _))

private theorem exists_split_label_eq_reachable :
    ∃ f : Fin (2 * m) → R.Component,
      ∀ c d, f d = c ↔ ∃ e : R.ExternalDart, orbit R.scoopPerm e = c ∧
        ∃ g ∈ Subgroup.closure
          ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))),
          g e.1 = d := by
  obtain ⟨f, he, hα, hσ⟩ := R.split_component_labels
  let H := Subgroup.closure
    ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m))))
  have hconst {g : Equiv.Perm (Fin (2 * m))} (hg : g ∈ H) :
      ∀ d, f (g d) = f d := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact hα
      · exact hσ
    | one => intro d; rfl
    | mul g h hg hh ihg ihh =>
      intro d
      exact (ihg (h d)).trans (ihh d)
    | inv g hg ih =>
      intro d
      simpa using (ih (g⁻¹ d)).symm
  let P (d : Fin (2 * m)) := ∃ e : R.ExternalDart, ∃ g ∈ H, g e.1 = d
  have hstep (p : Equiv.Perm (Fin (2 * m))) (hp : p ∈ H) (d : Fin (2 * m))
      (hd : P d) : P (p d) := by
    obtain ⟨e, g, hg, rfl⟩ := hd
    exact ⟨e, p * g, H.mul_mem hp hg, rfl⟩
  have hall (d : Fin (2 * m)) : P d :=
    R.split_invariant_of_rotationConnected P (fun d hd => ⟨⟨d, hd⟩, 1, H.one_mem, rfl⟩)
      (hstep _ (Subgroup.subset_closure (by simp)))
      (hstep _ (Subgroup.subset_closure (by simp))) d
  refine ⟨f, fun c d => ⟨?_, ?_⟩⟩
  · obtain ⟨e, g, hg, hgd⟩ := hall d
    rintro rfl
    refine ⟨e, ?_, g, hg, hgd⟩
    rw [← he, ← hgd, hconst hg]
  · rintro ⟨e, hc, g, hg, rfl⟩
    rw [hconst hg, he, hc]

private abbrev InSplitComponent (c : R.Component) (d : Fin (2 * m)) : Prop :=
  ∃ e : R.ExternalDart, orbit R.scoopPerm e = c ∧
    ∃ g ∈ Subgroup.closure
      ({R.rotation.edge, R.scoopVertexPerm} : Set (Equiv.Perm (Fin (2 * m)))), g e.1 = d

private theorem split_filling_card_sum (k : R.Component → ℕ)
    (hk : ∀ c, Nat.card {d // R.InSplitComponent c d} = 2 * k c) : ∑ᶠ c, k c = m := by
  classical
  obtain ⟨label, hlabel⟩ := R.exists_split_label_eq_reachable
  let E : (Σ c : R.Component, {d // R.InSplitComponent c d}) ≃ Fin (2 * m) :=
    (Equiv.sigmaCongrRight fun c => Equiv.subtypeEquivRight fun d => (hlabel c d).symm).trans
      (Equiv.sigmaFiberEquiv label)
  have h := Nat.card_congr E
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  simp_rw [hk] at h
  rw [← Finset.mul_sum] at h
  rw [finsum_eq_sum_of_fintype]
  omega

private theorem card_orbits_sum_of_split [Fintype R.Component] (p : Equiv.Perm (Fin (2 * m)))
    (hp : ∀ c d, R.InSplitComponent c (p d) ↔ R.InSplitComponent c d) :
    Nat.card (OrbitClass p) =
      ∑ c : R.Component, Nat.card (OrbitClass (p.subtypePerm (hp c))) := by
  classical
  obtain ⟨label, hlabel⟩ := R.exists_split_label_eq_reachable
  let onOrbit : OrbitClass p → R.Component := Quotient.lift label (by
    intro d e h
    apply ((hlabel (label d) e).mpr _).symm
    exact (orbit_predicate_iff p (hp (label d)) (Quotient.sound h)).mp
      ((hlabel (label d) d).mp rfl))
  have hfiber (c : R.Component) (o : OrbitClass p) :
      (∃ d, R.InSplitComponent c d ∧ orbit p d = o) ↔ onOrbit o = c := by
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact (hlabel c d).mpr hd
    · induction o using Quotient.inductionOn with
      | _ d => exact fun h => ⟨d, (hlabel c d).mp h, rfl⟩
  let E : (Σ c : R.Component, OrbitClass (p.subtypePerm (hp c))) ≃ OrbitClass p :=
    (Equiv.sigmaCongrRight fun c => (orbitRestrictEquiv p (hp c)).trans
      (Equiv.subtypeEquivRight (hfiber c))).trans (Equiv.sigmaFiberEquiv onOrbit)
  rw [← Nat.card_sigma]
  exact Nat.card_congr E.symm

private theorem split_genus_zero_of_local_euler
    (k : R.Component → ℕ) (hk : ∀ c, Nat.card {d // R.InSplitComponent c d} = 2 * k c)
    (hσ : ∀ c d, R.InSplitComponent c (R.scoopVertexPerm d) ↔ R.InSplitComponent c d)
    (hφ : ∀ c d, R.InSplitComponent c (R.scoopFacePerm d) ↔ R.InSplitComponent c d)
    (hle : ∀ c, Nat.card (OrbitClass (R.scoopVertexPerm.subtypePerm (hσ c))) +
      Nat.card (OrbitClass (R.scoopFacePerm.subtypePerm (hφ c))) ≤ k c + 2)
    (c : R.Component) :
    Nat.card (OrbitClass (R.scoopVertexPerm.subtypePerm (hσ c))) +
      Nat.card (OrbitClass (R.scoopFacePerm.subtypePerm (hφ c))) = k c + 2 := by
  classical
  let _ := Fintype.ofFinite R.Component
  have hV := R.card_orbits_sum_of_split R.scoopVertexPerm hσ
  have hF := R.card_orbits_sum_of_split R.scoopFacePerm hφ
  have h := R.split_euler_equality
  rw [hV, hF] at h
  have hm := R.split_filling_card_sum k hk
  rw [finsum_eq_sum_of_fintype] at hm
  have hsum : (∑ x : R.Component,
      (Nat.card (OrbitClass (R.scoopVertexPerm.subtypePerm (hσ x))) +
        Nat.card (OrbitClass (R.scoopFacePerm.subtypePerm (hφ x))))) =
        ∑ x : R.Component, (k x + 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hm, h]
    simp [Nat.card_eq_fintype_card, Nat.mul_comm]
  refine le_antisymm (hle c) (le_of_not_gt ?_)
  intro hlt
  have hstrict := Finset.sum_lt_sum (s := (Finset.univ : Finset R.Component))
    (fun x _ => hle x) ⟨c, Finset.mem_univ c, hlt⟩
  exact (ne_of_lt hstrict) hsum

private abbrev IncidenceVertex := R.ExteriorVertex ⊕ R.Component

private abbrev incidenceGraph : SimpleGraph R.IncidenceVertex :=
  indexedIncidenceGraph R.exteriorAt R.componentAt

private def forwardDart (i : Fin R.perimeter) : R.incidenceGraph.Dart :=
  ⟨(Sum.inl (R.exteriorAt i), Sum.inr (R.componentAt i)),
    indexedIncidenceGraph_adj R.exteriorAt R.componentAt i⟩

private theorem forwardDart_injective : Function.Injective R.forwardDart := by
  intro i j h
  apply R.incidence_isTree_bijective.2.1
  exact Subtype.ext (congrArg SimpleGraph.Dart.edge h)

private def contourDart (j : Fin (2 * R.perimeter)) : R.incidenceGraph.Dart :=
  let i : Fin R.perimeter := ⟨j.1 / 2, by omega⟩
  if j.1 % 2 = 0 then R.forwardDart i
  else (R.forwardDart (R.previousComponentIndex.symm i)).symm

private theorem contourDart_injective : Function.Injective R.contourDart := by
  intro j k h
  have jlt := j.isLt
  have klt := k.isLt
  unfold contourDart at h
  split_ifs at h with hj hk
  · have hi := congrArg Fin.val (R.forwardDart_injective h)
    exact Fin.ext (by dsimp at hi; omega)
  · have he := congrArg (fun d : R.incidenceGraph.Dart => d.fst) h
    cases he
  · have he := congrArg (fun d : R.incidenceGraph.Dart => d.fst) h
    cases he
  · have hi := R.previousComponentIndex.symm.injective
      (R.forwardDart_injective (SimpleGraph.Dart.symm_involutive.injective h))
    have he := congrArg Fin.val hi
    exact Fin.ext (by dsimp at he; omega)

private theorem contourDart_surjective : Function.Surjective R.contourDart := by
  intro d
  obtain ⟨i, hi⟩ := R.incidence_isTree_bijective.2.2 ⟨d.edge, d.edge_mem⟩
  have h := congrArg Subtype.val hi
  change (R.forwardDart i).edge = d.edge at h
  rcases (SimpleGraph.dart_edge_eq_iff d (R.forwardDart i)).mp h.symm with hd | hd
  · refine ⟨⟨2 * i.1, by have := i.isLt; omega⟩, ?_⟩
    rw [hd]
    have hmod : 2 * i.1 % 2 = 0 := by omega
    simp only [contourDart, hmod, ite_true]
    congr 1
    exact Fin.ext (by dsimp; omega)
  · let j := R.previousComponentIndex i
    refine ⟨⟨2 * j.1 + 1, by have := j.isLt; omega⟩, ?_⟩
    rw [hd]
    have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
    simp only [contourDart, hmod, ite_false]
    have hdiv : (⟨(2 * j.1 + 1) / 2, by have := j.isLt; omega⟩ : Fin R.perimeter) =
        j := Fin.ext (by dsimp; omega)
    rw [hdiv, show R.previousComponentIndex.symm j = i from
      R.previousComponentIndex.symm_apply_apply i]

private theorem contourDart_fst (j : Fin (2 * R.perimeter)) :
    (R.contourDart j).fst =
      if j.1 % 2 = 0 then Sum.inl (R.exteriorAt ⟨j.1 / 2, by omega⟩)
      else Sum.inr (R.componentAt ⟨j.1 / 2, by omega⟩) := by
  simp only [contourDart]
  split_ifs
  · rfl
  · change Sum.inr (R.componentAt (R.previousComponentIndex.symm _)) = _
    congr 1
    rw [← R.componentAt_previousComponentIndex (R.previousComponentIndex.symm _),
      Equiv.apply_symm_apply]

private theorem contourDart_snd (j : Fin (2 * R.perimeter)) :
    (R.contourDart j).snd =
      if j.1 % 2 = 0 then Sum.inr (R.componentAt ⟨j.1 / 2, by omega⟩)
      else Sum.inl (R.exteriorAt (finRotate R.perimeter ⟨j.1 / 2, by omega⟩)) := by
  simp only [contourDart]
  split_ifs
  · rfl
  · change Sum.inl (R.exteriorAt (R.previousComponentIndex.symm _)) = _
    congr 1
    rw [← R.exteriorAt_rotate_previousComponentIndex (R.previousComponentIndex.symm _),
      Equiv.apply_symm_apply]

private theorem incidence_walk :
    ∃ (v : R.IncidenceVertex) (p : R.incidenceGraph.Walk v v),
      p.darts = List.ofFn R.contourDart ∧ p.darts.Nodup ∧
      (∀ d : R.incidenceGraph.Dart, d ∈ p.darts) ∧ 0 < p.length := by
  let l := List.ofFn R.contourDart
  have hp := R.perimeter_pos
  have hlen : l.length = 2 * R.perimeter := List.length_ofFn
  have hne : l ≠ [] := by
    intro h
    simp [h] at hlen
    omega
  have hchain : l.IsChain R.incidenceGraph.DartAdj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hjlt : j + 1 < 2 * R.perimeter := by simpa [hlen] using hj
    change l[j].snd = l[j + 1].fst
    simp only [l, List.getElem_ofFn, R.contourDart_fst, R.contourDart_snd]
    split_ifs with h₁ h₂ h₂
    · omega
    · have he : (⟨j / 2, by omega⟩ : Fin R.perimeter) = ⟨(j + 1) / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [he]
    · have he : finRotate R.perimeter ⟨j / 2, by omega⟩ =
          (⟨(j + 1) / 2, by omega⟩ : Fin R.perimeter) := by
        apply Fin.ext
        have hh : (j + 1) / 2 < R.perimeter := by omega
        have hh' : j / 2 + 1 = (j + 1) / 2 := by omega
        simp [finRotate_apply, Fin.add_def, hh', Nat.mod_eq_of_lt hh]
      rw [he]
    · omega
  have hclosed : (l.getLast hne).snd = (l.head hne).fst := by
    simp only [List.getLast_eq_getElem, List.head_eq_getElem, l, List.length_ofFn,
      List.getElem_ofFn, R.contourDart_fst, R.contourDart_snd, Nat.zero_mod, Nat.zero_div, ite_true]
    have hodd : (2 * R.perimeter - 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hodd]
    have he : finRotate R.perimeter ⟨(2 * R.perimeter - 1) / 2, by omega⟩ =
        (⟨0, hp⟩ : Fin R.perimeter) := by
      apply Fin.ext
      have hh : (2 * R.perimeter - 1) / 2 + 1 = R.perimeter := by omega
      simp [finRotate_apply, Fin.add_def, hh]
    rw [he]
  let p := (SimpleGraph.Walk.ofDarts l hne hchain).copy rfl hclosed
  have hds : p.darts = l := by simp [p, SimpleGraph.Walk.darts_copy]
  refine ⟨_, p, hds, ?_, ?_, ?_⟩
  · rw [hds]; exact List.nodup_ofFn_ofInjective R.contourDart_injective
  · intro d
    rw [hds, List.mem_ofFn]
    exact R.contourDart_surjective d
  · rw [← SimpleGraph.Walk.length_darts, hds, hlen]
    omega

end BGW.RandomMaps.RawBoundaryMap
