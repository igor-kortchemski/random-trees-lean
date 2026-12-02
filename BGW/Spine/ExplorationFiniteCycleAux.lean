/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Spine.ExplorationSweepAux

/-!
# The finite greedy permutation is a single cycle

Private implementation of the finite-cycle theorems. Sorting all genuine edges executes the
Find permutation; the tree-transposition argument then supplies the cycle and its uniqueness.
-/

@[expose] public section

noncomputable section

open Filter Set
open BGW BGW.LocallyFinite
open scoped Topology

namespace BGW.Spine

private abbrev FiniteNonRootVertices (x : EdgeMarkedTree ℝ) :=
  {u : {u : Address // Present x.1 u} // u.1 ≠ []}

private def sweepOrderLE (inc : Bool) {x : EdgeMarkedTree ℝ}
  (u v : {u : Address // Present x.1 u}) : Prop :=
  if inc then x.2 u.1 ≤ x.2 v.1 else x.2 v.1 ≤ x.2 u.1

private theorem nonRootTrans (inc : Bool) (x : EdgeMarkedTree ℝ) :
    IsTrans (FiniteNonRootVertices x) (fun u v => sweepOrderLE inc u.1 v.1) := by
  refine ⟨fun a b c hab hbc => ?_⟩
  cases inc <;> simp only [sweepOrderLE, Bool.false_eq_true, ↓reduceIte] at hab hbc ⊢
  · exact le_trans hbc hab
  · exact le_trans hab hbc

private theorem nonRootAntisymm (inc : Bool) (x : EdgeMarkedTree ℝ)
    (hdistinct : GenuineLabelsDistinct x) :
    Std.Antisymm (fun u v : FiniteNonRootVertices x => sweepOrderLE inc u.1 v.1) := by
  refine ⟨fun a b hab hba => ?_⟩
  have hmark : x.2 a.1.1 = x.2 b.1.1 := by
    cases inc <;> simp only [sweepOrderLE, Bool.false_eq_true, ↓reduceIte] at hab hba
    · exact le_antisymm hba hab
    · exact le_antisymm hab hba
  by_contra hne
  have haddr : a.1.1 ≠ b.1.1 := by
    intro heq
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    exact heq
  exact (hdistinct a.1.1 b.1.1 a.2 b.2 a.1.2 b.1.2 haddr) hmark

private theorem nonRootTotal (inc : Bool) (x : EdgeMarkedTree ℝ) :
    Std.Total (fun u v : FiniteNonRootVertices x => sweepOrderLE inc u.1 v.1) := by
  refine ⟨fun a b => ?_⟩
  rcases le_total (x.2 a.1.1) (x.2 b.1.1) with h | h
  · cases inc
    · exact Or.inr h
    · exact Or.inl h
  · cases inc
    · exact Or.inl h
    · exact Or.inr h

private theorem strict_of_le_of_ne {inc : Bool} {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) (a b : FiniteNonRootVertices x)
    (hab : sweepOrderLE inc a.1 b.1) (hne : a ≠ b) : sweepOrder inc a.1 b.1 := by
  have haddr : a.1.1 ≠ b.1.1 := by
    intro heq
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    exact heq
  have hn := hdistinct a.1.1 b.1.1 a.2 b.2 a.1.2 b.1.2 haddr
  cases inc <;> simp only [sweepOrderLE, sweepOrder, Bool.false_eq_true,
    ↓reduceIte] at hab ⊢
  · exact lt_of_le_of_ne hab hn.symm
  · exact lt_of_le_of_ne hab hn

private theorem strict_sortedNonRoot {inc : Bool} {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x)
    (l : List (FiniteNonRootVertices x))
    (hp : List.Pairwise (fun u v : FiniteNonRootVertices x => sweepOrderLE inc u.1 v.1) l)
    (hn : l.Nodup) : List.Pairwise (fun u v : FiniteNonRootVertices x =>
      sweepOrder inc u.1 v.1) l := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons] at hp ⊢
    have hn' := List.nodup_cons.mp hn
    refine ⟨?_, ih hp.2 hn'.2⟩
    intro b hb
    exact strict_of_le_of_ne hdistinct a b (hp.1 b hb) (fun hab => hn'.1 (by simpa [hab] using hb))

private def sortedFindEdges (inc : Bool) (x : EdgeMarkedTree ℝ)
    (hdistinct : GenuineLabelsDistinct x)
    [Fintype {u : Address // Present x.1 u}] :
    List {u : Address // Present x.1 u} := by
  classical
  let _ := nonRootTrans inc x
  let _ := nonRootAntisymm inc x hdistinct
  let _ := nonRootTotal inc x
  exact (Finset.univ.sort (fun u v : FiniteNonRootVertices x => sweepOrderLE inc u.1 v.1)).map
    Subtype.val

private theorem pairwise_sortedFindEdges {inc : Bool} {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x)
    [Fintype {u : Address // Present x.1 u}] :
    List.Pairwise (sweepOrder inc) (sortedFindEdges inc x hdistinct) := by
  classical
  let _ := nonRootTrans inc x
  let _ := nonRootAntisymm inc x hdistinct
  let _ := nonRootTotal inc x
  unfold sortedFindEdges
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun {u v} h => h)
    (strict_sortedNonRoot hdistinct _ (Finset.pairwise_sort _ _)
      (Finset.sort_nodup _ _))

private theorem nodup_sortedFindEdges {inc : Bool} {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x)
    [Fintype {u : Address // Present x.1 u}] :
    (sortedFindEdges inc x hdistinct).Nodup := by
  classical
  let _ := nonRootTrans inc x
  let _ := nonRootAntisymm inc x hdistinct
  let _ := nonRootTotal inc x
  unfold sortedFindEdges
  apply List.Nodup.map
  · intro u v huv
    exact Subtype.ext huv
  · exact Finset.sort_nodup _ _

private theorem mem_sortedFindEdges {inc : Bool} {x : EdgeMarkedTree ℝ}
    (hdistinct : GenuineLabelsDistinct x) [Fintype {u : Address // Present x.1 u}]
    {u : {u : Address // Present x.1 u}} :
    u ∈ sortedFindEdges inc x hdistinct ↔ u.1 ≠ [] := by
  classical
  let _ := nonRootTrans inc x
  let _ := nonRootAntisymm inc x hdistinct
  let _ := nonRootTotal inc x
  unfold sortedFindEdges
  constructor
  · intro hu
    obtain ⟨v, hv, huv⟩ := List.mem_map.mp hu
    exact huv ▸ v.2
  · intro hu
    let v : FiniteNonRootVertices x := ⟨u, hu⟩
    apply List.mem_map.mpr
    refine ⟨v, ?_, rfl⟩
    exact (Finset.mem_sort _).mpr (Finset.mem_univ v)

private def finiteFindEquiv (x : EdgeMarkedTree ℝ)
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) :
    Equiv.Perm {u : Address // Present x.1 u} where
  toFun u := ⟨findStep x u.1, findStep_present x u.2⟩
  invFun u := ⟨ofindStep x u.1, ofindStep_present x u.2⟩
  left_inv u := Subtype.ext (ofindStep_findStep_of_finite x hfin hdistinct u.2)
  right_inv u := Subtype.ext (findStep_ofindStep_of_finite x hfin hdistinct u.2)

private theorem finiteFindEquiv_find_iterate {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) (n : ℕ)
    (v : {u : Address // Present x.1 u}) :
    ((finiteFindEquiv x hfin hdistinct ^ n) v).1 = (findStep x)^[n] v.1 := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
    change findStep x ((finiteFindEquiv x hfin hdistinct ^ n) v).1 =
      findStep x ((findStep x)^[n] v.1)
    rw [ih]

private theorem finiteFindEquiv_ofind_iterate {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) (n : ℕ)
    (v : {u : Address // Present x.1 u}) :
    (((finiteFindEquiv x hfin hdistinct)⁻¹ ^ n) v).1 = (ofindStep x)^[n] v.1 := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
    change ofindStep x (((finiteFindEquiv x hfin hdistinct)⁻¹ ^ n) v).1 =
      ofindStep x ((ofindStep x)^[n] v.1)
    rw [ih]

private theorem finiteFindEquiv_eq_treePerm {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x)
    [Fintype {u : Address // Present x.1 u}] :
    finiteFindEquiv x hfin hdistinct = treePerm (sortedFindEdges true x hdistinct).reverse := by
  apply Equiv.ext
  intro v
  apply Subtype.ext
  exact sweep_findStep hdistinct (sortedFindEdges true x hdistinct)
    (pairwise_sortedFindEdges (inc := true) hdistinct)
    (fun u hu => (mem_sortedFindEdges (inc := true) hdistinct).mpr hu)
    (fun u hu => (mem_sortedFindEdges (inc := true) hdistinct).mp hu) v

private theorem vertexCount_eq_natCard {x : EdgeMarkedTree ℝ} :
    vertexCount x.1 = Nat.card {u : Address // Present x.1 u} := by
  exact (Nat.card_coe_set_eq {u : Address | Present x.1 u}).symm

private theorem singleton_of_vertexCount_eq_one {x : EdgeMarkedTree ℝ}
    (hN : vertexCount x.1 = 1) : {u : Address | Present x.1 u} = {[]} := by
  unfold vertexCount at hN
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hN
  have hmem : ([] : Address) ∈ ({a} : Set Address) := by
    rw [← ha]
    exact present_nil x.1
  have hane : a = [] := by simpa using hmem.symm
  simpa [hane] using ha

private theorem finite_findStep_iterate_unique {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) {u : Address}
    (hu : Present x.1 u) : ∃! i : Fin (vertexCount x.1),
      (findStep x)^[i.1] [] = u := by
  let _ : Fintype {u : Address // Present x.1 u} := hfin.fintype
  by_cases hN : vertexCount x.1 = 1
  · have hset := singleton_of_vertexCount_eq_one hN
    have hu0 : u = [] := by
      have hm : u ∈ ({[]} : Set Address) := by rw [← hset]; exact hu
      simpa using hm
    refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · simpa using hu0.symm
    · intro j hj
      apply Fin.ext
      have := j.2
      omega
  · have hnonroot : ∃ a : Address, Present x.1 a ∧ a ≠ [] := by
      by_contra hn
      apply hN
      push Not at hn
      have hs : {u : Address | Present x.1 u} = {[]} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨present_nil x.1, fun a ha => hn a ha⟩
      rw [vertexCount, hs]
      simp
    obtain ⟨a, ha, hane⟩ := hnonroot
    let av : {u : Address // Present x.1 u} := ⟨a, ha⟩
    let uv : {u : Address // Present x.1 u} := ⟨u, hu⟩
    have hav : av ≠ treeRoot x := by
      intro h
      exact hane (congrArg Subtype.val h)
    let L := (sortedFindEdges true x hdistinct).reverse
    have hLnodup : L.Nodup := by
      dsimp [L]
      exact List.nodup_reverse.mpr (nodup_sortedFindEdges (inc := true) hdistinct)
    have hLne : ∀ v ∈ L, v.1 ≠ [] := by
      intro v hv
      exact (mem_sortedFindEdges (inc := true) hdistinct).mp (List.mem_reverse.mp hv)
    have hLcomplete : ∀ v, v.1 ≠ [] → v ∈ L := by
      intro v hv
      exact List.mem_reverse.mpr ((mem_sortedFindEdges (inc := true) hdistinct).mpr hv)
    have hcycle := treeProduct_isCycle (x := x) (l := L) hLnodup hLne hLcomplete av hav
    have hperm : finiteFindEquiv x hfin hdistinct = treePerm L :=
      finiteFindEquiv_eq_treePerm hfin hdistinct
    have horder : orderOf (finiteFindEquiv x hfin hdistinct) = vertexCount x.1 := by
      rw [hperm, hcycle.2, ← vertexCount_eq_natCard]
    have hsc := treeProduct_sameCycle (x := x) (l := L) hLnodup hLne hLcomplete
      (treeRoot x) uv
    rw [← hperm] at hsc
    obtain ⟨i, hi⟩ := hsc.exists_fin_pow_eq
    have hiN : i.1 < vertexCount x.1 := by rw [← horder]; exact i.2
    have hroot : (treeRoot x).1 = [] := rfl
    have hpow (n : ℕ) (v : {u : Address // Present x.1 u}) :
        ((finiteFindEquiv x hfin hdistinct ^ n) v).1 = (findStep x)^[n] v.1 := by
      induction n generalizing v with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
        change findStep x ((finiteFindEquiv x hfin hdistinct ^ n) v).1 =
          findStep x ((findStep x)^[n] v.1)
        rw [ih]
    have hpowroot : (findStep x)^[i.1] [] = u := by
      calc
        (findStep x)^[i.1] [] = ((finiteFindEquiv x hfin hdistinct ^ i.1) (treeRoot x)).1 := by
          rw [hpow, hroot]
        _ = uv.1 := congrArg Subtype.val hi
        _ = u := rfl
    let i' : Fin (vertexCount x.1) := ⟨i.1, hiN⟩
    refine ⟨i', hpowroot, ?_⟩
    intro j hj
    have hjN : j.1 < vertexCount x.1 := j.2
    have hij : (finiteFindEquiv x hfin hdistinct ^ i.1) (treeRoot x) =
        (finiteFindEquiv x hfin hdistinct ^ j.1) (treeRoot x) := by
      apply Subtype.ext
      calc
        ((finiteFindEquiv x hfin hdistinct ^ i.1) (treeRoot x)).1 = (findStep x)^[i.1] [] := by
          rw [hpow, hroot]
        _ = (findStep x)^[j.1] [] := hpowroot.trans hj.symm
        _ = ((finiteFindEquiv x hfin hdistinct ^ j.1) (treeRoot x)).1 := by
          rw [hpow, hroot]
    have hfix (d : ℕ)
        (hperiod : (finiteFindEquiv x hfin hdistinct ^ d) (treeRoot x) = treeRoot x) :
        finiteFindEquiv x hfin hdistinct ^ d = 1 := by
      apply Equiv.ext
      intro v
      simp only [Equiv.Perm.one_apply]
      have hsvc := treeProduct_sameCycle (x := x) (l := L) hLnodup hLne hLcomplete
        (treeRoot x) v
      rw [← hperm] at hsvc
      obtain ⟨k, rfl⟩ := hsvc
      have hcomm := Equiv.Perm.zpow_apply_comm (finiteFindEquiv x hfin hdistinct)
        (d : ℤ) k (x := treeRoot x)
      simpa only [zpow_natCast, hperiod] using hcomm
    have hdiff : ∀ d : ℕ, d < vertexCount x.1 →
        (finiteFindEquiv x hfin hdistinct ^ d) (treeRoot x) = treeRoot x → d = 0 := by
      intro d hd hperiod
      by_contra hd0
      have hdvd : vertexCount x.1 ∣ d := by
        rw [← horder]
        exact orderOf_dvd_of_pow_eq_one (hfix d hperiod)
      have hle := Nat.le_of_dvd (Nat.zero_lt_of_ne_zero hd0) hdvd
      omega
    have haux : ∀ a b : Fin (vertexCount x.1), a.1 ≤ b.1 →
        (finiteFindEquiv x hfin hdistinct ^ a.1) (treeRoot x) =
          (finiteFindEquiv x hfin hdistinct ^ b.1) (treeRoot x) → b = a := by
      intro a b hab heq
      have hzero : b.1 - a.1 = 0 := by
        apply hdiff (b.1 - a.1) (by omega)
        apply (finiteFindEquiv x hfin hdistinct ^ a.1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab]
        exact heq.symm
      apply Fin.ext
      omega
    rcases le_total i'.1 j.1 with hijle | hjile
    · exact haux i' j hijle hij
    · exact (haux j i' hjile hij.symm).symm

private theorem finiteFind_order {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) :
    orderOf (finiteFindEquiv x hfin hdistinct) = vertexCount x.1 := by
  by_cases hN : vertexCount x.1 = 1
  · have hset := singleton_of_vertexCount_eq_one hN
    have hp : finiteFindEquiv x hfin hdistinct = 1 := by
      apply Equiv.ext
      intro v
      apply Subtype.ext
      have hv : v.1 = [] := by
        have hm : v.1 ∈ ({[]} : Set Address) := by rw [← hset]; exact v.2
        simpa using hm
      have hstep : findStep x v.1 = [] := by
        have hm : findStep x v.1 ∈ ({[]} : Set Address) := by
          rw [← hset]
          exact findStep_present x v.2
        simpa using hm
      exact hstep.trans hv.symm
    rw [hp, orderOf_one, hN]
  · have hnonroot : ∃ a : Address, Present x.1 a ∧ a ≠ [] := by
      by_contra hn
      apply hN
      push Not at hn
      have hs : {u : Address | Present x.1 u} = {[]} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨present_nil x.1, fun a ha => hn a ha⟩
      rw [vertexCount, hs]
      simp
    obtain ⟨a, ha, hane⟩ := hnonroot
    let av : {u : Address // Present x.1 u} := ⟨a, ha⟩
    let _ : Fintype {u : Address // Present x.1 u} := hfin.fintype
    have hav : av ≠ treeRoot x := by
      intro h
      exact hane (congrArg Subtype.val h)
    let L := (sortedFindEdges true x hdistinct).reverse
    have hLnodup : L.Nodup := by
      dsimp [L]
      exact List.nodup_reverse.mpr (nodup_sortedFindEdges (inc := true) hdistinct)
    have hLne : ∀ v ∈ L, v.1 ≠ [] := by
      intro v hv
      exact (mem_sortedFindEdges (inc := true) hdistinct).mp (List.mem_reverse.mp hv)
    have hLcomplete : ∀ v, v.1 ≠ [] → v ∈ L := by
      intro v hv
      exact List.mem_reverse.mpr ((mem_sortedFindEdges (inc := true) hdistinct).mpr hv)
    have hp : finiteFindEquiv x hfin hdistinct = treePerm L :=
      finiteFindEquiv_eq_treePerm hfin hdistinct
    rw [hp, (treeProduct_isCycle (x := x) (l := L) hLnodup hLne hLcomplete av hav).2,
      ← vertexCount_eq_natCard]

private theorem finite_findStep_card_eq_root {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) :
    (findStep x)^[vertexCount x.1] [] = [] := by
  let P := finiteFindEquiv x hfin hdistinct
  have horder : orderOf P = vertexCount x.1 := finiteFind_order hfin hdistinct
  have hper : (P ^ orderOf P) (treeRoot x) = treeRoot x := by
    rw [pow_orderOf_eq_one]
    rfl
  calc
    (findStep x)^[vertexCount x.1] [] = (findStep x)^[orderOf P] [] := by rw [horder]
    _ = ((P ^ orderOf P) (treeRoot x)).1 := by
      have hb := finiteFindEquiv_find_iterate hfin hdistinct (orderOf P) (treeRoot x)
      simpa only [P, treeRoot] using hb.symm
    _ = [] := congrArg Subtype.val hper

private theorem finite_find_ofind_cancel {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) (n : ℕ)
    (u : {u : Address // Present x.1 u}) :
    (findStep x)^[n] ((ofindStep x)^[n] u.1) = u.1 := by
  let P := finiteFindEquiv x hfin hdistinct
  have hpf (m : ℕ) (v : {u : Address // Present x.1 u}) :
      ((P ^ m) v).1 = (findStep x)^[m] v.1 := by
    induction m generalizing v with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
      change findStep x ((P ^ m) v).1 = findStep x ((findStep x)^[m] v.1)
      rw [ih]
  have hpo (m : ℕ) (v : {u : Address // Present x.1 u}) :
      (((P⁻¹) ^ m) v).1 = (ofindStep x)^[m] v.1 := by
    induction m generalizing v with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
      change ofindStep x (((P⁻¹) ^ m) v).1 = ofindStep x ((ofindStep x)^[m] v.1)
      rw [ih]
  have hc : (P ^ n) (((P⁻¹) ^ n) u) = u := by
    have hg : (P ^ n) * ((P⁻¹) ^ n) = 1 := by
      rw [inv_pow]
      simp
    exact congrArg (fun q : Equiv.Perm {u : Address // Present x.1 u} => q u) hg
  calc
    (findStep x)^[n] ((ofindStep x)^[n] u.1) =
        ((P ^ n) (((P⁻¹) ^ n) u)).1 := by rw [hpf, hpo]
    _ = u.1 := congrArg Subtype.val hc

private theorem finite_ofind_card_eq_root {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) :
    (ofindStep x)^[vertexCount x.1] [] = [] := by
  let P := finiteFindEquiv x hfin hdistinct
  have hrf : (P ^ vertexCount x.1) (treeRoot x) = treeRoot x := by
    apply Subtype.ext
    exact (finiteFindEquiv_find_iterate hfin hdistinct _ _).trans
      (finite_findStep_card_eq_root hfin hdistinct)
  have hro : (((P⁻¹) ^ vertexCount x.1) (treeRoot x)) = treeRoot x := by
    apply (P ^ vertexCount x.1).injective
    calc
      (P ^ vertexCount x.1) (((P⁻¹) ^ vertexCount x.1) (treeRoot x)) =
          ((P ^ vertexCount x.1) * ((P⁻¹) ^ vertexCount x.1)) (treeRoot x) := rfl
      _ = treeRoot x := by rw [inv_pow]; simp
      _ = (P ^ vertexCount x.1) (treeRoot x) := hrf.symm
  exact (finiteFindEquiv_ofind_iterate hfin hdistinct _ _).symm.trans
    (congrArg Subtype.val hro)

private theorem finite_ofind_root_ne_of_lt {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x)
    {n : ℕ} (hn : 0 < n) (hnN : n < vertexCount x.1) :
    (ofindStep x)^[n] [] ≠ [] := by
  intro hn0
  have hpos : 0 < vertexCount x.1 := hn.trans hnN
  obtain ⟨i, hi, huniq⟩ := finite_findStep_iterate_unique hfin hdistinct (present_nil x.1)
  have hc := finite_find_ofind_cancel hfin hdistinct n (treeRoot x)
  change (findStep x)^[n] ((ofindStep x)^[n] []) = [] at hc
  rw [hn0] at hc
  have h0 := huniq ⟨0, hpos⟩ (by simp)
  have hnm := huniq ⟨n, hnN⟩ hc
  have hz : i.1 = 0 := congrArg Fin.val h0.symm
  have hm : i.1 = n := congrArg Fin.val hnm.symm
  omega

private theorem finite_ofindLabel_card_sub_one_root {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hdistinct : GenuineLabelsDistinct x) :
    ofindLabel (vertexCount x.1 - 1) x [] = some (1 - (vertexCount x.1 : ℤ)) := by
  have hpos : 0 < vertexCount x.1 := (Set.ncard_pos hfin).mpr ⟨[], present_nil x.1⟩
  have hN : vertexCount x.1 - 1 + 1 = vertexCount x.1 := Nat.sub_add_cancel hpos
  have hlast := finite_ofind_card_eq_root hfin hdistinct
  let p : ℕ → Bool := fun i => decide ((ofindStep x)^[i + 1] [] = [])
  have hf : (List.range (vertexCount x.1)).find? p = some (vertexCount x.1 - 1) := by
    apply List.find?_eq_some_iff_append.mpr
    refine ⟨?_, List.range (vertexCount x.1 - 1), [], ?_, ?_⟩
    · simp only [p, decide_eq_true_eq, hN]
      exact hlast
    · calc
        List.range (vertexCount x.1) = List.range (vertexCount x.1 - 1 + 1) := by rw [hN]
        _ = List.range (vertexCount x.1 - 1) ++ [vertexCount x.1 - 1] := List.range_succ
        _ = List.range (vertexCount x.1 - 1) ++ (vertexCount x.1 - 1) :: [] := rfl
    · intro a ha
      have haN := List.mem_range.mp ha
      by_cases ha0 : (ofindStep x)^[a + 1] [] = []
      · exact (finite_ofind_root_ne_of_lt (n := a + 1) hfin hdistinct (by omega) (by omega)
          ha0).elim
      · have hfalse := decide_eq_false ha0
        change (!decide ((ofindStep x)^[a + 1] [] = [])) = true
        rw [hfalse]
        rfl
  unfold ofindLabel
  rw [hN, hf]
  change some (-(↑(vertexCount x.1 - 1) : ℤ)) = some (1 - (vertexCount x.1 : ℤ))
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ vertexCount x.1)]
  push_cast
  omega

end BGW.Spine

end
