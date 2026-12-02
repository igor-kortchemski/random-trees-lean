/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Graph.Distance
public import BGW.Multitype.TwoType.JansonStefansson
public import BGW.Tree.SimplyGenerated
public import BGW.Tree.VertexFinite
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Sym.NatCard

/-!
# Labelled mobiles: labelled trees and rotation-system quotients

Local Łukasiewicz bridges and their enumeration, followed by the finite quotient types used
for oriented and unoriented rooted pointed maps.
-/

public section

open BGW.PlaneTree
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace BGW.RandomMaps

open BGW.Multitype.TwoType (jsCollapseEven jsExpandEven jsCollapseEven_jsExpandEven
  jsExpandEven_jsCollapseEven size_jsCollapseEven size_jsExpandEven)

/-- An integer bridge with steps bounded below by `-1`. -/
structure LabelBridge (k : ℕ) where
  /-- The bridge value at each time from zero through `k`. -/
  value : Fin (k + 1) → ℤ
  start : value 0 = 0
  finish : value (Fin.last k) = 0
  step : ∀ i : Fin k, value i.succ ≥ value i.castSucc - 1

private theorem finite_labelBridge_proof (k : ℕ) : Finite (LabelBridge k) := by
  classical
  have lower (b : LabelBridge k) (i : Fin (k + 1)) : -(i.1 : ℤ) ≤ b.value i := by
    induction i using Fin.induction with
    | zero => simp [b.start]
    | succ i ih =>
      have h := b.step i
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  have upper (b : LabelBridge k) (i : Fin (k + 1)) :
      b.value i ≤ (k : ℤ) - i.1 := by
    induction i using Fin.reverseInduction with
    | last => simp [b.finish]
    | cast i ih =>
      have h := b.step i
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  let S : Set (Fin (k + 1) → ℤ) := {v | ∀ i, v i ∈ Set.Icc (-(k : ℤ)) k}
  have hS : S.Finite := (Set.Finite.pi' fun _ : Fin (k + 1) =>
    Set.finite_Icc (-(k : ℤ)) k).subset (fun _ h => h)
  let _ := hS.fintype
  let encode : LabelBridge k → S := fun b =>
    ⟨b.value, fun i => ⟨(by have := lower b i; omega), (upper b i).trans (by omega)⟩⟩
  apply Finite.of_injective encode
  intro b c h
  cases b with
  | mk bv bs bf bstep =>
    cases c with
    | mk cv cs cf cstep =>
      simp only [encode] at h
      cases h
      rfl

/-- Finiteness of the local bridge space. -/
noncomputable scoped instance LabelBridge.instFinite (k : ℕ) : Finite (LabelBridge k) :=
  finite_labelBridge_proof k

/-- Finite enumeration of local label choices, in the `LabelBridge` scope. -/
noncomputable scoped instance LabelBridge.instFintype (k : ℕ) : Fintype (LabelBridge k) := by
  classical
  let _ := LabelBridge.instFinite k
  exact Fintype.ofFinite _

private def bridgeIncrement {k : ℕ} (b : LabelBridge k) (i : Fin k) : ℕ :=
  Int.toNat (b.value i.succ - b.value i.castSucc + 1)

private def bridgeIncrementNat {k : ℕ} (b : LabelBridge k) (j : ℕ) : ℕ :=
  if hj : j < k then bridgeIncrement b ⟨j, hj⟩ else 0

private theorem bridgeIncrement_cast {k : ℕ} (b : LabelBridge k) (i : Fin k) :
    (bridgeIncrement b i : ℤ) = b.value i.succ - b.value i.castSucc + 1 := by
  apply Int.toNat_of_nonneg
  have h := b.step i
  omega

private theorem bridge_value_eq_prefix {k : ℕ} (b : LabelBridge k) (i : Fin (k + 1)) :
    b.value i = (∑ j ∈ Finset.range i.1, (bridgeIncrementNat b j : ℤ)) - i.1 := by
  induction i using Fin.induction with
  | zero => simp [b.start]
  | succ i ih =>
    have hiFin : (⟨i.1, i.isLt⟩ : Fin k) = i := by rfl
    simp only [Fin.val_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
      bridgeIncrementNat, i.isLt, dite_eq_left, bridgeIncrement_cast, Fin.val_castSucc,
      hiFin] at *
    omega

private def symCountNat {k : ℕ} (s : Sym (Fin k) k) (j : ℕ) : ℕ :=
  if hj : j < k then s.1.count ⟨j, hj⟩ else 0

private def labelBridgeSym {k : ℕ} (b : LabelBridge k) : Sym (Fin k) k :=
  ⟨∑ i, Multiset.replicate (bridgeIncrement b i) i, by
    simp only [Multiset.card_sum, Multiset.card_replicate]
    have h := bridge_value_eq_prefix b (Fin.last k)
    simp only [Fin.val_last, b.finish] at h
    have hsum : ∑ i ∈ Finset.range k, (bridgeIncrementNat b i : ℤ) = k := by omega
    calc
      ∑ i : Fin k, bridgeIncrement b i = ∑ i : Fin k, bridgeIncrementNat b i.1 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [bridgeIncrementNat, i.isLt]
      _ = ∑ i ∈ Finset.range k, bridgeIncrementNat b i :=
        Fin.sum_univ_eq_sum_range (fun i => bridgeIncrementNat b i) k
      _ = k := by exact_mod_cast hsum⟩

private theorem count_labelBridgeSym {k : ℕ} (b : LabelBridge k) (i : Fin k) :
    (labelBridgeSym b).1.count i = bridgeIncrement b i := by
  classical
  change (Multiset.count i (∑ j, Multiset.replicate (bridgeIncrement b j) j)) = _
  rw [Multiset.count_sum']
  simp [Multiset.count_replicate]

private def labelBridgeOfSym {k : ℕ} (s : Sym (Fin k) k) : LabelBridge k where
  value i := (∑ j ∈ Finset.range i.1, (symCountNat s j : ℤ)) - i.1
  start := by simp
  finish := by
    simp only [Fin.val_last, sub_eq_zero]
    norm_cast
    calc
      ∑ j ∈ Finset.range k, symCountNat s j = ∑ j : Fin k, symCountNat s j.1 :=
        (Fin.sum_univ_eq_sum_range (fun j => symCountNat s j) k).symm
      _ = ∑ j : Fin k, s.1.count j := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [symCountNat, i.isLt]
      _ = s.1.card := Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)
      _ = k := s.2
  step i := by
    simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ,
      Nat.cast_add, Nat.cast_one]
    have hi : symCountNat s i.1 = s.1.count i := by simp [symCountNat, i.isLt]
    rw [hi]
    omega

private theorem labelBridge_ext_values {k : ℕ} {b c : LabelBridge k}
    (h : b.value = c.value) : b = c := by
  cases b
  cases c
  cases h
  rfl

private def labelBridgeSymEquiv (k : ℕ) : LabelBridge k ≃ Sym (Fin k) k where
  toFun := labelBridgeSym
  invFun := labelBridgeOfSym
  left_inv b := by
    have hv : (labelBridgeOfSym (labelBridgeSym b)).value = b.value := by
      funext i
      have hvalue (j : ℕ) : symCountNat (labelBridgeSym b) j = bridgeIncrementNat b j := by
        simp only [symCountNat, bridgeIncrementNat]
        split_ifs with hj
        · rw [count_labelBridgeSym]
        · rfl
      simp only [labelBridgeOfSym, hvalue]
      exact (bridge_value_eq_prefix b i).symm
    exact labelBridge_ext_values hv
  right_inv s := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro i
    rw [count_labelBridgeSym]
    change Int.toNat ((labelBridgeOfSym s).value i.succ -
      (labelBridgeOfSym s).value i.castSucc + 1) = s.1.count i
    rw [show (labelBridgeOfSym s).value i.succ - (labelBridgeOfSym s).value i.castSucc + 1 =
        (s.1.count i : ℤ) by
      simp only [labelBridgeOfSym, Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ,
        Nat.cast_add, Nat.cast_one]
      have hi : symCountNat s i.1 = s.1.count i := by simp [symCountNat, i.isLt]
      rw [hi]
      omega]
    exact Int.toNat_natCast _

/-- The local bridge count is the binomial factor in [KortchemskiMarzouk2021]. -/
theorem card_labelBridge {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (LabelBridge k) = Nat.choose (2 * k - 1) (k - 1) := by
  classical
  let _ := LabelBridge.instFintype k
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (labelBridgeSymEquiv k),
    Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [← Nat.choose_symm (show k ≤ k + k - 1 by omega)]
  have he : k + k - 1 = k + (k - 1) := by omega
  rw [he, Nat.add_sub_cancel_left]
  congr 1
  omega

/-- The zero bridge, also witnessing nonemptiness in length zero. -/
def LabelBridge.zero (k : ℕ) : LabelBridge k where
  value := fun _ => 0
  start := rfl
  finish := rfl
  step := fun _ => by omega

/-- The zero bridge witnesses nonemptiness. -/
instance LabelBridge.instNonempty (k : ℕ) : Nonempty (LabelBridge k) :=
  ⟨LabelBridge.zero k⟩

private theorem fringe_isSome {t : PlaneTree} (u : t.Vertex) :
    (t.fringe? u.1).isSome := by
  exact Option.isSome_iff_exists.mpr u.2

/-- The fringe subtree obtained from a valid address, not an arbitrary choice. -/
def subtree {t : PlaneTree} (u : t.Vertex) : PlaneTree :=
  (t.fringe? u.1).get (fringe_isSome u)

/-- Lookup characterization of `subtree`. -/
theorem fringe_subtree {t : PlaneTree} (u : t.Vertex) :
    t.fringe? u.1 = some (subtree u) := by
  exact Option.some_get (fringe_isSome u) |>.symm

/-- Outdegree at a valid address. -/
def outdegree {t : PlaneTree} (u : t.Vertex) : ℕ := (subtree u).rootDegree

/-- The `i`th ordered child of a valid vertex. -/
def childVertex {t : PlaneTree} (u : t.Vertex) (i : Fin (outdegree u)) : t.Vertex :=
  ⟨u.1 ++ [i.1], (isVertex_append_singleton_iff (fringe_subtree u) i.1).2 i.2⟩

/-- A root-zero well-labelled plane tree in the ordered-child convention. -/
structure WellLabelledPlaneTree where
  /-- The underlying plane tree. -/
  tree : PlaneTree
  /-- The integer label at each vertex. -/
  label : tree.Vertex → ℤ
  label_root : label ⟨[], isVertex_nil tree⟩ = 0
  label_first : ∀ (u : tree.Vertex) (h : 0 < outdegree u),
    label (childVertex u ⟨0, h⟩) ≥ label u - 1
  label_step : ∀ (u : tree.Vertex) (i : ℕ) (hi : i + 1 < outdegree u),
    label (childVertex u ⟨i + 1, hi⟩) ≥
      label (childVertex u ⟨i, by omega⟩) - 1
  label_last : ∀ (u : tree.Vertex) (h : 0 < outdegree u),
    label (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) = label u

/-- A leaf of the underlying plane tree. -/
abbrev LeafVertex (t : PlaneTree) := {u : t.Vertex // t.IsLeaf u.1}

/-- An internal vertex of the underlying plane tree. -/
abbrev InternalVertex (t : PlaneTree) := {u : t.Vertex // 0 < outdegree u}

private def labelBridgeValues (L : WellLabelledPlaneTree) (u : InternalVertex L.tree) :
    Fin (outdegree u.1 + 1) → ℤ :=
  fun i => if hi : i.1 = 0 then 0 else
    L.label (childVertex u.1 ⟨i.1 - 1, by omega⟩) - L.label u.1

private theorem labelBridgeValues_start (L : WellLabelledPlaneTree)
    (u : InternalVertex L.tree) : labelBridgeValues L u 0 = 0 := by
  simp [labelBridgeValues]

private theorem labelBridgeValues_finish (L : WellLabelledPlaneTree)
    (u : InternalVertex L.tree) : labelBridgeValues L u (Fin.last _) = 0 := by
  simpa [labelBridgeValues, show outdegree u.1 ≠ 0 by omega] using
    congrArg (fun v => v - L.label u.1) (L.label_last u.1 u.2)

private theorem labelBridgeValues_step (L : WellLabelledPlaneTree)
    (u : InternalVertex L.tree) (i : Fin (outdegree u.1)) :
    labelBridgeValues L u i.succ ≥ labelBridgeValues L u i.castSucc - 1 := by
  by_cases hi : i.1 = 0
  · have hidx : i = ⟨0, u.2⟩ := Fin.ext hi
    subst i
    simpa [labelBridgeValues] using L.label_first u.1 u.2
  · have hstep := L.label_step u.1 (i.1 - 1) (by omega)
    simp only [labelBridgeValues, Fin.val_succ, Fin.val_castSucc, hi,
      Nat.add_one_ne_zero, not_false_eq_true, dite_eq_right]
    have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin (outdegree u.1)) =
        ⟨i.1 - 1 + 1, by omega⟩ := by
      apply Fin.ext
      simp
      omega
    rw [hidx]
    omega

/-- The local label bridge, constructed directly from its parent-relative values. -/
def labelBridgeAt (L : WellLabelledPlaneTree)
    (u : InternalVertex L.tree) : LabelBridge (outdegree u.1) where
  value := labelBridgeValues L u
  start := labelBridgeValues_start L u
  finish := labelBridgeValues_finish L u
  step := labelBridgeValues_step L u

/-- At zero the local bridge is zero; at a successor it is child label minus parent label. -/
theorem labelBridgeAt_value (L : WellLabelledPlaneTree) (u : InternalVertex L.tree) :
    (labelBridgeAt L u).value 0 = 0 ∧
      ∀ i : Fin (outdegree u.1), (labelBridgeAt L u).value i.succ =
        L.label (childVertex u.1 i) - L.label u.1 := by
  refine ⟨labelBridgeValues_start L u, fun i => ?_⟩
  simp only [labelBridgeAt, labelBridgeValues, Fin.val_succ, Nat.add_one_ne_zero,
    not_false_eq_true, dite_eq_right, Nat.add_sub_cancel]

private noncomputable def labelRange (L : WellLabelledPlaneTree) : Finset ℤ :=
  Finset.univ.image L.label

private theorem labelRange_nonempty (L : WellLabelledPlaneTree) : (labelRange L).Nonempty := by
  let u : L.tree.Vertex := ⟨[], isVertex_nil L.tree⟩
  exact ⟨L.label u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩

/-- The minimum label on all valid vertices. -/
noncomputable def minLabel (L : WellLabelledPlaneTree) : ℤ :=
  (labelRange L).min' (labelRange_nonempty L)

/-- Shift the minimum label to `1`; the distinguished point has shifted label zero. -/
def shiftedLabel (L : WellLabelledPlaneTree) (u : L.tree.Vertex) : ℤ :=
  L.label u + 1 - minLabel L

/-- A fixed size-and-leaf cell of well-labelled trees. -/
abbrev LabelledMobileCell (n K : ℕ) :=
  {L : WellLabelledPlaneTree // L.tree.size = n ∧ L.tree.degreeCount 0 = K}

/-- Permutation orbits, quotienting by Mathlib's `SameCycle` relation. -/
abbrev OrbitClass {D : Type*} (f : Equiv.Perm D) :=
  Quotient (Equiv.Perm.SameCycle.setoid f)

/-- The orbit containing a chosen dart. -/
def orbit {D : Type*} (f : Equiv.Perm D) (d : D) : OrbitClass f := Quotient.mk _ d

private theorem orbitMap_sameCycle {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) {a b : D}
    (hab : f.SameCycle a b) : g.SameCycle (e a) (e b) := by
  obtain ⟨i, hi⟩ := hab
  refine ⟨i, ?_⟩
  have he (j : ℤ) (d : D) : e ((f ^ j) d) = (g ^ j) (e d) := by
    induction j using Int.induction_on generalizing d with
    | zero => rfl
    | succ j ih =>
      simpa only [zpow_add_one, Equiv.Perm.mul_apply, h d] using ih (f d)
    | pred j ih =>
      have hi : e (f⁻¹ d) = g⁻¹ (e d) := by
        apply g.injective
        rw [← h]
        simp
      simpa only [zpow_sub_one, Equiv.Perm.mul_apply, hi] using ih (f⁻¹ d)
  rw [← he, hi]

private def orbitMap {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) : OrbitClass f → OrbitClass g :=
  Quotient.map (fun d => e d) (fun _ _ hab => orbitMap_sameCycle e h hab)

/-- Reachability by a finite word in `α`, `σ`, and their inverses. -/
def RotationConnected {D : Type*} (α σ : Equiv.Perm D) : Prop :=
  ∀ d e : D, ∃ gs : List (Equiv.Perm D),
    (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
      (gs.foldl (fun x g => g x) d = e)

/-- A connected bipartite genus-zero rotation system on `2m` darts. -/
structure BDGJSRotationSystem (m : ℕ) where
  /-- The fixed-point-free involution pairing the two darts of each edge. -/
  edge : Equiv.Perm (Fin (2 * m))
  /-- The cyclic permutation of darts around vertices. -/
  vertex : Equiv.Perm (Fin (2 * m))
  edge_involutive : ∀ d, edge (edge d) = d
  edge_fixedPointFree : ∀ d, edge d ≠ d
  bipartite : ∃ c : Fin (2 * m) → Bool,
    (∀ d, c (edge d) = !c d) ∧ ∀ d, c (vertex d) = c d
  connected : RotationConnected edge vertex
  genus_zero : Nat.card (OrbitClass vertex) +
    Nat.card (OrbitClass (edge.trans vertex)) = m + 2

/-- The face permutation, applying `α` first and then `σ`. -/
def facePerm {m : ℕ} (R : BDGJSRotationSystem m) : Equiv.Perm (Fin (2 * m)) :=
  R.edge.trans R.vertex

/-- A raw oriented rooted map before choosing a point. -/
structure RawOrientedRootedMap (m : ℕ) where
  /-- The underlying rotation system. -/
  rotation : BDGJSRotationSystem m
  /-- The distinguished oriented root dart. -/
  rootDart : Fin (2 * m)

/-- A raw un-oriented rooted and pointed map before quotienting. -/
structure RawRootedPointedMap (m : ℕ) where
  /-- The underlying rotation system. -/
  rotation : BDGJSRotationSystem m
  /-- The un-oriented root edge, represented by a dart orbit. -/
  rootEdge : OrbitClass rotation.edge
  /-- The distinguished vertex orbit. -/
  point : OrbitClass rotation.vertex

/-- A raw oriented rooted and pointed map before quotienting. -/
structure RawOrientedPointedMap (m : ℕ) where
  /-- The underlying rotation system. -/
  rotation : BDGJSRotationSystem m
  /-- The distinguished oriented root dart. -/
  rootDart : Fin (2 * m)
  /-- The distinguished vertex orbit. -/
  point : OrbitClass rotation.vertex

/-- Forget the chosen root dart but retain its `α`-orbit. -/
def RawOrientedPointedMap.forget {m : ℕ} (R : RawOrientedPointedMap m) :
    RawRootedPointedMap m where
  rotation := R.rotation
  rootEdge := orbit R.rotation.edge R.rootDart
  point := R.point

/-- Reverse the chosen root dart. -/
def RawOrientedPointedMap.reverse {m : ℕ} (R : RawOrientedPointedMap m) :
    RawOrientedPointedMap m where
  rotation := R.rotation
  rootDart := R.rotation.edge R.rootDart
  point := R.point

/-- Forget only the point. -/
def RawOrientedPointedMap.forgetPoint {m : ℕ} (R : RawOrientedPointedMap m) :
    RawOrientedRootedMap m where
  rotation := R.rotation
  rootDart := R.rootDart

private theorem orbitMap_refl {D : Type*} {f : Equiv.Perm D} (x : OrbitClass f) :
    orbitMap (f := f) (g := f) (Equiv.refl D) (fun _ => rfl) x = x := by
  induction x using Quotient.inductionOn with
  | _ d => rfl

private theorem orbitMap_trans {D E F : Type*}
    {f : Equiv.Perm D} {g : Equiv.Perm E} {h : Equiv.Perm F}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d))
    (e' : E ≃ F) (he' : ∀ d, e' (g d) = h (e' d)) (x : OrbitClass f) :
    orbitMap e' he' (orbitMap e he x) =
      orbitMap (e.trans e') (fun d => by
        simp only [Equiv.trans_apply]
        rw [← he', ← he]) x := by
  induction x using Quotient.inductionOn with
  | _ d => rfl

private theorem orbitMap_symm {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d))
    (he' : ∀ d, e.symm (g d) = f (e.symm d)) (x : OrbitClass f) :
    orbitMap e.symm he' (orbitMap e he x) = x := by
  rw [orbitMap_trans]
  induction x using Quotient.inductionOn with
  | _ d => apply Quotient.sound; simp

/-- Isomorphism preserving rotations, the root edge, and the point. -/
def RawRootedMapIso {m : ℕ} (R S : RawRootedPointedMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    orbitMap e _hα R.rootEdge = S.rootEdge ∧ orbitMap e hσ R.point = S.point

private theorem rawRootedMapIso_equivalence (m : ℕ) :
    Equivalence (@RawRootedMapIso m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, orbitMap_refl _, orbitMap_refl _⟩
  · rintro R S ⟨e, hα, hσ, hr, hp⟩
    have hα' : ∀ d, e.symm (S.rotation.edge d) = R.rotation.edge (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hα (e.symm d)).symm
    have hσ' : ∀ d, e.symm (S.rotation.vertex d) = R.rotation.vertex (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hσ (e.symm d)).symm
    refine ⟨e.symm, hα', hσ', ?_, ?_⟩
    · rw [← hr]
      exact orbitMap_symm e hα hα' R.rootEdge
    · rw [← hp]
      exact orbitMap_symm e hσ hσ' R.point
  · rintro R S T ⟨e, hα, hσ, hr, hp⟩ ⟨e', hα', hσ', hr', hp'⟩
    refine ⟨e.trans e', ?_, ?_, ?_, ?_⟩
    · intro d
      simp only [Equiv.trans_apply, hα, hα']
    · intro d
      simp only [Equiv.trans_apply, hσ, hσ']
    · rw [← orbitMap_trans e hα e' hα', hr, hr']
    · rw [← orbitMap_trans e hσ e' hσ', hp, hp']

private def rootedMapSetoid (m : ℕ) : Setoid (RawRootedPointedMap m) where
  r := RawRootedMapIso
  iseqv := rawRootedMapIso_equivalence m

/-- An un-oriented rooted pointed bipartite planar map with `m` edges. -/
def RootedPointedBipartiteMap (m : ℕ) := Quotient (rootedMapSetoid m)


namespace RootedPointedBipartiteMap

/-- Include a raw rooted pointed map in its isomorphism quotient. -/
def ofRaw {m : ℕ} (R : RawRootedPointedMap m) : RootedPointedBipartiteMap m := Quotient.mk _ R

/-- Equality of raw quotient images is exactly rooted pointed isomorphism. -/
theorem ofRaw_eq_iff {m : ℕ} {R S : RawRootedPointedMap m} :
    ofRaw R = ofRaw S ↔ RawRootedMapIso R S := by
  exact Quotient.eq

/-- Eliminate a quotient map using invariance under rooted pointed isomorphism. -/
protected def elim {m : ℕ} {α : Sort*} (f : RawRootedPointedMap m → α)
    (h : ∀ R S, RawRootedMapIso R S → f R = f S) : RootedPointedBipartiteMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)

/-- Eliminating a raw quotient representative computes on that representative. -/
@[simp] theorem elim_ofRaw {m : ℕ} {α : Sort*} (f : RawRootedPointedMap m → α)
    (h : ∀ R S, RawRootedMapIso R S → f R = f S) (R : RawRootedPointedMap m) :
    RootedPointedBipartiteMap.elim f h (ofRaw R) = f R := by
  unfold RootedPointedBipartiteMap.elim RootedPointedBipartiteMap.ofRaw
  apply Quotient.lift_mk

/-- A rooted pointed isomorphism in terms of commuting darts and marked orbits. -/
theorem rawRootedMapIso_iff {m : ℕ} {R S : RawRootedPointedMap m} :
    RawRootedMapIso R S ↔ ∃ e : Fin (2 * m) ≃ Fin (2 * m),
      (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧
      (∀ ⦃d⦄, orbit R.rotation.edge d = R.rootEdge →
        orbit S.rotation.edge (e d) = S.rootEdge) ∧
      (∀ ⦃d⦄, orbit R.rotation.vertex d = R.point →
        orbit S.rotation.vertex (e d) = S.point) := by
  constructor
  · rintro ⟨e, hα, hσ, hr, hp⟩
    refine ⟨e, hα, hσ, ?_, ?_⟩
    · intro d hd
      rw [← hd] at hr
      exact hr
    · intro d hd
      rw [← hd] at hp
      exact hp
  · rintro ⟨e, hα, hσ, hr, hp⟩
    refine ⟨e, hα, hσ, ?_, ?_⟩
    · obtain ⟨d, hd⟩ := Quotient.exists_rep R.rootEdge
      rw [← hd]
      exact hr hd
    · obtain ⟨d, hd⟩ := Quotient.exists_rep R.point
      rw [← hd]
      exact hp hd

end RootedPointedBipartiteMap

/-- Isomorphism preserving rotations, the root dart, and the point. -/
def RawOrientedMapIso {m : ℕ} (R S : RawOrientedPointedMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart ∧ orbitMap e hσ R.point = S.point

private theorem rawOrientedMapIso_equivalence (m : ℕ) :
    Equivalence (@RawOrientedMapIso m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl, orbitMap_refl _⟩
  · rintro R S ⟨e, hα, hσ, hr, hp⟩
    have hα' : ∀ d, e.symm (S.rotation.edge d) = R.rotation.edge (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hα (e.symm d)).symm
    have hσ' : ∀ d, e.symm (S.rotation.vertex d) = R.rotation.vertex (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hσ (e.symm d)).symm
    refine ⟨e.symm, hα', hσ', by apply e.injective; simpa using hr.symm, ?_⟩
    rw [← hp]
    exact orbitMap_symm e hσ hσ' R.point
  · rintro R S T ⟨e, hα, hσ, hr, hp⟩ ⟨e', hα', hσ', hr', hp'⟩
    refine ⟨e.trans e', ?_, ?_, ?_, ?_⟩
    · intro d
      simp only [Equiv.trans_apply, hα, hα']
    · intro d
      simp only [Equiv.trans_apply, hσ, hσ']
    · simp only [Equiv.trans_apply, hr, hr']
    · rw [← orbitMap_trans e hσ e' hσ', hp, hp']

private def orientedMapSetoid (m : ℕ) : Setoid (RawOrientedPointedMap m) where
  r := RawOrientedMapIso
  iseqv := rawOrientedMapIso_equivalence m

/-- An oriented rooted pointed bipartite planar map with `m` edges. -/
def OrientedRootedPointedBipartiteMap (m : ℕ) := Quotient (orientedMapSetoid m)


namespace OrientedRootedPointedBipartiteMap

/-- Include a raw oriented pointed map in its isomorphism quotient. -/
def ofRaw {m : ℕ} (R : RawOrientedPointedMap m) : OrientedRootedPointedBipartiteMap m :=
  Quotient.mk _ R

/-- Every oriented pointed quotient map has a raw representative. -/
theorem ofRaw_surjective {m : ℕ} : Function.Surjective (@ofRaw m) := by
  intro M
  induction M using Quotient.inductionOn with
  | _ R => exact ⟨R, rfl⟩

/-- Equality of raw quotient images is exactly oriented pointed isomorphism. -/
theorem ofRaw_eq_iff {m : ℕ} {R S : RawOrientedPointedMap m} :
    ofRaw R = ofRaw S ↔ RawOrientedMapIso R S := by
  exact Quotient.eq

/-- Eliminate a quotient map using invariance under oriented pointed isomorphism. -/
protected def elim {m : ℕ} {α : Sort*} (f : RawOrientedPointedMap m → α)
    (h : ∀ R S, RawOrientedMapIso R S → f R = f S) :
    OrientedRootedPointedBipartiteMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)

/-- Eliminating a raw quotient representative computes on that representative. -/
@[simp] theorem elim_ofRaw {m : ℕ} {α : Sort*} (f : RawOrientedPointedMap m → α)
    (h : ∀ R S, RawOrientedMapIso R S → f R = f S) (R : RawOrientedPointedMap m) :
    OrientedRootedPointedBipartiteMap.elim f h (ofRaw R) = f R := by
  unfold OrientedRootedPointedBipartiteMap.elim OrientedRootedPointedBipartiteMap.ofRaw
  apply Quotient.lift_mk

/-- An oriented pointed isomorphism in terms of commuting darts and the marked orbit. -/
theorem rawOrientedMapIso_iff {m : ℕ} {R S : RawOrientedPointedMap m} :
    RawOrientedMapIso R S ↔ ∃ e : Fin (2 * m) ≃ Fin (2 * m),
      (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧
      e R.rootDart = S.rootDart ∧
      (∀ ⦃d⦄, orbit R.rotation.vertex d = R.point →
        orbit S.rotation.vertex (e d) = S.point) := by
  constructor
  · rintro ⟨e, hα, hσ, hr, hp⟩
    refine ⟨e, hα, hσ, hr, ?_⟩
    intro d hd
    rw [← hd] at hp
    exact hp
  · rintro ⟨e, hα, hσ, hr, hp⟩
    refine ⟨e, hα, hσ, hr, ?_⟩
    obtain ⟨d, hd⟩ := Quotient.exists_rep R.point
    rw [← hd]
    exact hp hd

end OrientedRootedPointedBipartiteMap

/-- Isomorphism preserving rotations and the root dart before pointing. -/
def RawOrientedRootedMapIso {m : ℕ} (R S : RawOrientedRootedMap m) : Prop :=
  ∃ (e : Fin (2 * m) ≃ Fin (2 * m))
    (_hα : ∀ d, e (R.rotation.edge d) = S.rotation.edge (e d))
    (_hσ : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)),
    e R.rootDart = S.rootDart

private theorem rawOrientedRootedMapIso_equivalence (m : ℕ) :
    Equivalence (@RawOrientedRootedMapIso m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
  · rintro R S ⟨e, hα, hσ, hr⟩
    have hα' : ∀ d, e.symm (S.rotation.edge d) = R.rotation.edge (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hα (e.symm d)).symm
    have hσ' : ∀ d, e.symm (S.rotation.vertex d) = R.rotation.vertex (e.symm d) := by
      intro d
      apply e.injective
      simpa using (hσ (e.symm d)).symm
    exact ⟨e.symm, hα', hσ', by apply e.injective; simpa using hr.symm⟩
  · rintro R S T ⟨e, hα, hσ, hr⟩ ⟨e', hα', hσ', hr'⟩
    refine ⟨e.trans e', ?_, ?_, ?_⟩
    · intro d
      simp only [Equiv.trans_apply, hα, hα']
    · intro d
      simp only [Equiv.trans_apply, hσ, hσ']
    · simp only [Equiv.trans_apply, hr, hr']

private def orientedRootedMapSetoid (m : ℕ) : Setoid (RawOrientedRootedMap m) where
  r := RawOrientedRootedMapIso
  iseqv := rawOrientedRootedMapIso_equivalence m

/-- An oriented rooted bipartite planar map before pointing. -/
def OrientedRootedBipartiteMap (m : ℕ) := Quotient (orientedRootedMapSetoid m)


namespace OrientedRootedBipartiteMap

/-- Include a raw oriented rooted map in its isomorphism quotient. -/
def ofRaw {m : ℕ} (R : RawOrientedRootedMap m) : OrientedRootedBipartiteMap m :=
  Quotient.mk _ R

/-- Equality of raw quotient images is exactly oriented rooted isomorphism. -/
theorem ofRaw_eq_iff {m : ℕ} {R S : RawOrientedRootedMap m} :
    ofRaw R = ofRaw S ↔ RawOrientedRootedMapIso R S := by
  exact Quotient.eq

/-- Eliminate a quotient map using invariance under oriented rooted isomorphism. -/
protected def elim {m : ℕ} {α : Sort*} (f : RawOrientedRootedMap m → α)
    (h : ∀ R S, RawOrientedRootedMapIso R S → f R = f S) :
    OrientedRootedBipartiteMap m → α :=
  Quotient.lift f (fun _ _ hRS => h _ _ hRS)

/-- Eliminating a raw quotient representative computes on that representative. -/
@[simp] theorem elim_ofRaw {m : ℕ} {α : Sort*} (f : RawOrientedRootedMap m → α)
    (h : ∀ R S, RawOrientedRootedMapIso R S → f R = f S) (R : RawOrientedRootedMap m) :
    OrientedRootedBipartiteMap.elim f h (ofRaw R) = f R := by
  unfold OrientedRootedBipartiteMap.elim OrientedRootedBipartiteMap.ofRaw
  apply Quotient.lift_mk

/-- An oriented rooted isomorphism in terms of commuting darts and the root. -/
theorem rawOrientedRootedMapIso_iff {m : ℕ} {R S : RawOrientedRootedMap m} :
    RawOrientedRootedMapIso R S ↔ ∃ e : Fin (2 * m) ≃ Fin (2 * m),
      (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧
      e R.rootDart = S.rootDart := by
  constructor
  · rintro ⟨e, hα, hσ, hr⟩
    exact ⟨e, hα, hσ, hr⟩
  · rintro ⟨e, hα, hσ, hr⟩
    exact ⟨e, hα, hσ, hr⟩

end OrientedRootedBipartiteMap

private theorem rawMapIso_of_rawOrientedMapIso {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : RawRootedMapIso R.forget S.forget := by
  obtain ⟨e, hα, hσ, hr, hp⟩ := h
  refine ⟨e, hα, hσ, ?_, hp⟩
  change orbit S.rotation.edge (e R.rootDart) = orbit S.rotation.edge S.rootDart
  rw [hr]

/-- Forget the root orientation on a quotient map. -/
def forgetRootOrientation {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    RootedPointedBipartiteMap m :=
  OrientedRootedPointedBipartiteMap.elim
    (fun R => RootedPointedBipartiteMap.ofRaw R.forget)
    (fun _ _ h => RootedPointedBipartiteMap.ofRaw_eq_iff.mpr (rawMapIso_of_rawOrientedMapIso h)) M

private theorem rawOrientedMapIso_reverse {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : RawOrientedMapIso R.reverse S.reverse := by
  obtain ⟨e, hα, hσ, hr, hp⟩ := h
  refine ⟨e, hα, hσ, ?_, hp⟩
  change e (R.rotation.edge R.rootDart) = S.rotation.edge S.rootDart
  rw [hα, hr]

/-- Reverse the root orientation on a quotient map. -/
def reverseRootOrientation {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    OrientedRootedPointedBipartiteMap m :=
  OrientedRootedPointedBipartiteMap.elim
    (fun R => OrientedRootedPointedBipartiteMap.ofRaw R.reverse)
    (fun _ _ h =>
      OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr (rawOrientedMapIso_reverse h)) M

private theorem rawOrientedRootedMapIso_forgetPoint {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : RawOrientedRootedMapIso R.forgetPoint S.forgetPoint := by
  obtain ⟨e, hα, hσ, hr, _⟩ := h
  exact ⟨e, hα, hσ, hr⟩

/-- Forget the point on an oriented rooted pointed map. -/
def forgetPoint {m : ℕ} (M : OrientedRootedPointedBipartiteMap m) :
    OrientedRootedBipartiteMap m :=
  OrientedRootedPointedBipartiteMap.elim
    (fun R => OrientedRootedBipartiteMap.ofRaw R.forgetPoint)
    (fun _ _ h =>
      OrientedRootedBipartiteMap.ofRaw_eq_iff.mpr (rawOrientedRootedMapIso_forgetPoint h)) M

/-- Both oriented roots above an un-oriented pointed map. -/
def rootOrientations {m : ℕ} (M : RootedPointedBipartiteMap m) :
    Set (OrientedRootedPointedBipartiteMap m) :=
  {O | forgetRootOrientation O = M}

/-- Reversal is an involution. -/
theorem reverseRootOrientation_reverseRootOrientation {m : ℕ}
    (M : OrientedRootedPointedBipartiteMap m) :
    reverseRootOrientation (reverseRootOrientation M) = M := by
  induction M using Quotient.inductionOn with
  | _ R =>
    apply OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
    refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, orbitMap_refl _⟩
    exact R.rotation.edge_involutive R.rootDart

/-- Reversal leaves the un-oriented root edge and point unchanged. -/
theorem forgetRootOrientation_reverseRootOrientation {m : ℕ}
    (M : OrientedRootedPointedBipartiteMap m) :
    forgetRootOrientation (reverseRootOrientation M) = forgetRootOrientation M := by
  induction M using Quotient.inductionOn with
  | _ R =>
    apply RootedPointedBipartiteMap.ofRaw_eq_iff.mpr
    refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_, orbitMap_refl _⟩
    change orbit R.rotation.edge (R.rotation.edge R.rootDart) = orbit R.rotation.edge R.rootDart
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
      (Equiv.Perm.SameCycle.refl R.rotation.edge R.rootDart))

private noncomputable def rawVertexCount {m : ℕ} (R : BDGJSRotationSystem m) : ℕ :=
  Nat.card (OrbitClass R.vertex)

private theorem natCard_orbit_eq_of_equiv {D : Type*}
    {f g : Equiv.Perm D} (e : D ≃ D) (h : ∀ d, e (f d) = g (e d)) :
    Nat.card (OrbitClass f) = Nat.card (OrbitClass g) := by
  have h' : ∀ d, e.symm (g d) = f (e.symm d) := by
    intro d
    apply e.injective
    simpa using (h (e.symm d)).symm
  let E : OrbitClass f ≃ OrbitClass g :=
    { toFun := orbitMap e h
      invFun := orbitMap e.symm h'
      left_inv := orbitMap_symm e h h'
      right_inv := orbitMap_symm e.symm h' h }
  exact Nat.card_congr E

private theorem rawVertexCount_orientedIso {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : rawVertexCount R.rotation = rawVertexCount S.rotation := by
  obtain ⟨e, hα, hσ, _⟩ := h
  exact natCard_orbit_eq_of_equiv e hσ

private theorem rawVertexCount_rootedIso {m : ℕ} {R S : RawRootedPointedMap m}
    (h : RawRootedMapIso R S) : rawVertexCount R.rotation = rawVertexCount S.rotation := by
  obtain ⟨e, hα, hσ, _⟩ := h
  exact natCard_orbit_eq_of_equiv e hσ

private theorem rawVertexCount_orientedRootedIso {m : ℕ} {R S : RawOrientedRootedMap m}
    (h : RawOrientedRootedMapIso R S) : rawVertexCount R.rotation = rawVertexCount S.rotation := by
  obtain ⟨e, hα, hσ, _⟩ := h
  exact natCard_orbit_eq_of_equiv e hσ

/-- Number of vertex orbits in an oriented pointed map. -/
noncomputable def orientedVertexCount {m : ℕ} :
    OrientedRootedPointedBipartiteMap m → ℕ :=
  OrientedRootedPointedBipartiteMap.elim (fun R => rawVertexCount R.rotation)
    (fun _ _ => rawVertexCount_orientedIso)

/-- Number of vertex orbits in an un-oriented pointed map. -/
noncomputable def rootedVertexCount {m : ℕ} :
    RootedPointedBipartiteMap m → ℕ :=
  RootedPointedBipartiteMap.elim (fun R => rawVertexCount R.rotation)
    (fun _ _ => rawVertexCount_rootedIso)

/-- Number of vertex orbits in an oriented rooted map before pointing. -/
noncomputable def unpointedVertexCount {m : ℕ} :
    OrientedRootedBipartiteMap m → ℕ :=
  OrientedRootedBipartiteMap.elim (fun R => rawVertexCount R.rotation)
    (fun _ _ => rawVertexCount_orientedRootedIso)

/-- A size-and-vertex cell of un-oriented rooted pointed maps. -/
abbrev RootedPointedMapCell (n K : ℕ) :=
  {M : RootedPointedBipartiteMap (n - 1) // rootedVertexCount M = K + 1}

/-- A size-and-vertex cell of oriented rooted pointed maps. -/
abbrev OrientedPointedMapCell (n K : ℕ) :=
  {M : OrientedRootedPointedBipartiteMap (n - 1) // orientedVertexCount M = K + 1}

/-- A size-and-vertex cell of oriented rooted maps before pointing. -/
abbrev OrientedRootedMapCell (n K : ℕ) :=
  {M : OrientedRootedBipartiteMap (n - 1) // unpointedVertexCount M = K + 1}

private theorem finite_rawRootedPointedMap (m : ℕ) : Finite (RawRootedPointedMap m) := by
  let _ : Finite (BDGJSRotationSystem m) :=
    Finite.of_injective (fun R => (R.edge, R.vertex)) (by
      intro R S h
      have he := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      cases R
      cases S
      cases he
      cases hv
      rfl)
  let E : RawRootedPointedMap m ≃
      Σ R : BDGJSRotationSystem m, OrbitClass R.edge × OrbitClass R.vertex :=
    { toFun := fun R => ⟨R.rotation, R.rootEdge, R.point⟩
      invFun := fun x => { rotation := x.1, rootEdge := x.2.1, point := x.2.2 }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ E.symm

private theorem finite_rawOrientedPointedMap (m : ℕ) : Finite (RawOrientedPointedMap m) := by
  let _ : Finite (BDGJSRotationSystem m) :=
    Finite.of_injective (fun R => (R.edge, R.vertex)) (by
      intro R S h
      have he := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      cases R
      cases S
      cases he
      cases hv
      rfl)
  let E : RawOrientedPointedMap m ≃
      Σ R : BDGJSRotationSystem m, Fin (2 * m) × OrbitClass R.vertex :=
    { toFun := fun R => ⟨R.rotation, R.rootDart, R.point⟩
      invFun := fun x => { rotation := x.1, rootDart := x.2.1, point := x.2.2 }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ E.symm

private theorem finite_rawOrientedRootedMap (m : ℕ) : Finite (RawOrientedRootedMap m) := by
  let _ : Finite (BDGJSRotationSystem m) :=
    Finite.of_injective (fun R => (R.edge, R.vertex)) (by
      intro R S h
      have he := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      cases R
      cases S
      cases he
      cases hv
      rfl)
  let E : RawOrientedRootedMap m ≃ BDGJSRotationSystem m × Fin (2 * m) :=
    { toFun := fun R => (R.rotation, R.rootDart)
      invFun := fun x => { rotation := x.1, rootDart := x.2 }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv _ E.symm

/-- Finiteness of the rooted pointed quotient. -/
noncomputable scoped instance RootedPointedBipartiteMap.instFinite (m : ℕ) :
    Finite (RootedPointedBipartiteMap m) := by
  let _ := finite_rawRootedPointedMap m
  exact Quotient.finite _

/-- Finiteness of the oriented pointed quotient. -/
noncomputable scoped instance OrientedRootedPointedBipartiteMap.instFinite (m : ℕ) :
    Finite (OrientedRootedPointedBipartiteMap m) := by
  let _ := finite_rawOrientedPointedMap m
  exact Quotient.finite _

/-- Finiteness of the oriented rooted quotient. -/
noncomputable scoped instance OrientedRootedBipartiteMap.instFinite (m : ℕ) :
    Finite (OrientedRootedBipartiteMap m) := by
  let _ := finite_rawOrientedRootedMap m
  exact Quotient.finite _

private theorem finite_orientedPointedMapCell (n K : ℕ) :
    Finite (OrientedPointedMapCell n K) := by
  let _ := OrientedRootedPointedBipartiteMap.instFinite (n - 1)
  infer_instance

/-- The fixed size-and-vertex cell is finite. -/
noncomputable scoped instance OrientedPointedMapCell.instFinite (n K : ℕ) :
    Finite (OrientedPointedMapCell n K) := finite_orientedPointedMapCell n K

/-- Finite enumeration of the fixed size-and-vertex cell. -/
noncomputable scoped instance OrientedPointedMapCell.instFintype (n K : ℕ) :
    Fintype (OrientedPointedMapCell n K) := by
  letI := OrientedPointedMapCell.instFinite n K
  exact Fintype.ofFinite _

private theorem finite_rootedPointedMapCell (n K : ℕ) : Finite (RootedPointedMapCell n K) := by
  let _ := RootedPointedBipartiteMap.instFinite (n - 1)
  infer_instance

/-- The fixed size-and-vertex cell is finite. -/
noncomputable scoped instance RootedPointedMapCell.instFinite (n K : ℕ) :
    Finite (RootedPointedMapCell n K) := finite_rootedPointedMapCell n K

/-- Finite enumeration of the fixed size-and-vertex cell. -/
noncomputable scoped instance RootedPointedMapCell.instFintype (n K : ℕ) :
    Fintype (RootedPointedMapCell n K) := by
  letI := RootedPointedMapCell.instFinite n K
  exact Fintype.ofFinite _

private theorem finite_orientedRootedMapCell (n K : ℕ) : Finite (OrientedRootedMapCell n K) := by
  let _ := OrientedRootedBipartiteMap.instFinite (n - 1)
  infer_instance

/-- The fixed size-and-vertex cell is finite. -/
noncomputable scoped instance OrientedRootedMapCell.instFinite (n K : ℕ) :
    Finite (OrientedRootedMapCell n K) := finite_orientedRootedMapCell n K

/-- Finite enumeration of the fixed size-and-vertex cell. -/
noncomputable scoped instance OrientedRootedMapCell.instFintype (n K : ℕ) :
    Fintype (OrientedRootedMapCell n K) := by
  letI := OrientedRootedMapCell.instFinite n K
  exact Fintype.ofFinite _

/-- A labelled tree together with the external root-orientation sign. -/
abbrev OrientedLabelledMobileCell (n K : ℕ) := LabelledMobileCell n K × Bool

open scoped LabelBridge OrientedPointedMapCell
  RootedPointedMapCell OrientedRootedMapCell RootedPointedBipartiteMap
  OrientedRootedPointedBipartiteMap OrientedRootedBipartiteMap

end BGW.RandomMaps
