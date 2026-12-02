/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Fintype.BigOperators

/-!
# Auxiliary cycle calculations for transposition words

This private module describes the cycle relation after multiplying by a transposition joining
two different cycles. The composition convention is `(f * g) x = f (g x)`.
-/

namespace BGW.Combinatorics.MinimalTranspositionFactorizationAux

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
private lemma swap_mul_apply_outside (ρ : Perm α) {x y a : α}
    (hax : ¬ρ.SameCycle a x) (hay : ¬ρ.SameCycle a y) :
    (swap x y * ρ) a = ρ a := by
  have hρx : ρ a ≠ x := by
    intro h
    apply hax
    have ha : ρ.SameCycle a (ρ a) := sameCycle_apply_right.mpr SameCycle.rfl
    rwa [h] at ha
  have hρy : ρ a ≠ y := by
    intro h
    apply hay
    have ha : ρ.SameCycle a (ρ a) := sameCycle_apply_right.mpr SameCycle.rfl
    rwa [h] at ha
  simp [swap_apply_of_ne_of_ne hρx hρy]

omit [Fintype α] in
private lemma pow_swap_mul_apply_outside (ρ : Perm α) {x y a : α}
    (hax : ¬ρ.SameCycle a x) (hay : ¬ρ.SameCycle a y) (n : ℕ) :
    ((swap x y * ρ) ^ n) a = (ρ ^ n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply, ih]
    have hnx : ¬ρ.SameCycle ((ρ ^ n) a) x := by
      simpa only [sameCycle_pow_left] using hax
    have hny : ¬ρ.SameCycle ((ρ ^ n) a) y := by
      simpa only [sameCycle_pow_left] using hay
    calc
      (swap x y * ρ) ((ρ ^ n) a) = ρ ((ρ ^ n) a) :=
        swap_mul_apply_outside ρ hnx hny
      _ = (ρ ^ (n + 1)) a := by simp only [pow_succ', mul_apply]

/-- Necessary orbit description for an arbitrary transposition multiplication. -/
lemma sameCycle_swap_mul_imp (ρ : Perm α) {x y a b : α}
    (h : (swap x y * ρ).SameCycle a b) :
    ρ.SameCycle a b ∨ (ρ.SameCycle a x ∧ ρ.SameCycle y b) ∨
      (ρ.SameCycle a y ∧ ρ.SameCycle x b) := by
  by_cases ha : ρ.SameCycle a x ∨ ρ.SameCycle a y
  · by_cases hb : ρ.SameCycle b x ∨ ρ.SameCycle b y
    · rcases ha with hax | hay <;> rcases hb with hbx | hby
      · exact Or.inl (hax.trans hbx.symm)
      · by_cases hxy : ρ.SameCycle x y
        · exact Or.inl (hax.trans (hxy.trans hby.symm))
        · exact Or.inr (Or.inl ⟨hax, hby.symm⟩)
      · by_cases hxy : ρ.SameCycle x y
        · exact Or.inl (hay.trans (hxy.symm.trans hbx.symm))
        · exact Or.inr (Or.inr ⟨hay, hbx.symm⟩)
      · exact Or.inl (hay.trans hby.symm)
    · push Not at hb
      have h' := h.symm
      obtain ⟨n, -, -, hpow⟩ := h'.exists_pow_eq (swap x y * ρ)
      have hba : ρ.SameCycle b a := ⟨n, by
        rw [zpow_natCast, ← hpow, pow_swap_mul_apply_outside ρ hb.1 hb.2]⟩
      exfalso
      exact ha.elim (fun hax => hb.1 (hba.trans hax)) (fun hay => hb.2 (hba.trans hay))
  · push Not at ha
    obtain ⟨n, -, -, hpow⟩ := h.exists_pow_eq (swap x y * ρ)
    exact Or.inl ⟨n, by
      rw [zpow_natCast, ← hpow, pow_swap_mul_apply_outside ρ ha.1 ha.2]⟩

private lemma pow_apply_ne_self_of_lt_cyclePeriod (ρ : Perm α) {x : α}
    (hx : ρ x ≠ x) {n : ℕ} (hnpos : 0 < n)
    (hn : n < (ρ.cycleOf x).support.card) : (ρ ^ n) x ≠ x := by
  intro hpow
  let c := ρ.cycleOf x
  have hc : c.IsCycle := isCycle_cycleOf ρ hx
  have hcx : (c ^ n) x = x := by
    rw [cycleOf_pow_apply_self]
    exact hpow
  have hcx_ne : c x ≠ x := by
    rw [cycleOf_apply_self]
    exact hx
  have hcn : c ^ n = 1 := by
    ext z
    by_cases hz : c z = z
    · rw [pow_apply_eq_self_of_apply_eq_self hz]
      rfl
    · obtain ⟨m, hm⟩ := hc.exists_pow_eq hcx_ne hz
      rw [← hm, ← mul_apply, ← pow_add, Nat.add_comm, pow_add, mul_apply, hcx]
      rfl
  have hdvd : c.support.card ∣ n := by
    rw [← hc.orderOf]
    exact orderOf_dvd_of_pow_eq_one hcn
  have hn0 : n = 0 := by
    by_contra hn0
    have hle : c.support.card ≤ n := Nat.le_of_dvd hnpos hdvd
    exact (Nat.not_le_of_lt hn) hle
  subst n
  exact (Nat.lt_irrefl 0 hnpos)

private lemma pow_swap_mul_apply_of_lt_cyclePeriod (ρ : Perm α) {x y : α}
    (hxy : ¬ρ.SameCycle x y) (hx : ρ x ≠ x) {n : ℕ}
    (hn : n < (ρ.cycleOf x).support.card) :
    ((swap x y * ρ) ^ n) x = (ρ ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < (ρ.cycleOf x).support.card := by omega
    calc
      ((swap x y * ρ) ^ (n + 1)) x =
          (swap x y * ρ) (((swap x y * ρ) ^ n) x) := by rw [pow_succ', mul_apply]
      _ = (swap x y * ρ) ((ρ ^ n) x) := by rw [ih hn']
      _ = swap x y ((ρ ^ (n + 1)) x) := by simp only [pow_succ', mul_apply]
      _ = (ρ ^ (n + 1)) x := by
        apply swap_apply_of_ne_of_ne
        · exact pow_apply_ne_self_of_lt_cyclePeriod ρ hx (by omega) hn
        · intro h
          apply hxy
          exact ⟨(n + 1 : ℕ), by simpa only [zpow_natCast] using h⟩

private lemma pow_cyclePeriod_apply (ρ : Perm α) {x : α} (hx : ρ x ≠ x) :
    (ρ ^ (ρ.cycleOf x).support.card) x = x := by
  let c := ρ.cycleOf x
  have hc : c.IsCycle := isCycle_cycleOf ρ hx
  calc
    (ρ ^ c.support.card) x = (c ^ c.support.card) x := by rw [cycleOf_pow_apply_self]
    _ = (c ^ orderOf c) x := by rw [hc.orderOf]
    _ = x := by rw [pow_orderOf_eq_one, one_apply]

private lemma sameCycle_swap_mul_endpoints (ρ : Perm α) {x y : α}
    (hxy : ¬ρ.SameCycle x y) : (swap x y * ρ).SameCycle x y := by
  by_cases hx : ρ x = x
  · refine ⟨1, ?_⟩
    simp [hx, swap_apply_left]
  · have hpos : 0 < (ρ.cycleOf x).support.card := by
      exact Finset.card_pos.mpr (support_cycleOf_nonempty.mpr hx)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    simp only [Nat.succ_eq_add_one] at hm
    refine ⟨(ρ.cycleOf x).support.card, ?_⟩
    rw [zpow_natCast, hm]
    calc
      ((swap x y * ρ) ^ (m + 1)) x =
          (swap x y * ρ) (((swap x y * ρ) ^ m) x) := by rw [pow_succ', mul_apply]
      _ = (swap x y * ρ) ((ρ ^ m) x) := by
        rw [pow_swap_mul_apply_of_lt_cyclePeriod ρ hxy hx (by omega)]
      _ = swap x y ((ρ ^ (m + 1)) x) := by simp only [pow_succ', mul_apply]
      _ = y := by rw [← hm, pow_cyclePeriod_apply ρ hx, swap_apply_left]

private lemma sameCycle_swap_mul_from_left (ρ : Perm α) {x y a : α}
    (hxy : ¬ρ.SameCycle x y) (hxa : ρ.SameCycle x a) :
    (swap x y * ρ).SameCycle x a := by
  by_cases hx : ρ x = x
  · have hax : x = a := hxa.eq_of_left hx
    subst a
    exact SameCycle.rfl
  · obtain ⟨i, hi, hia⟩ := hxa.exists_pow_eq_of_mem_support (mem_support.mpr hx)
    refine ⟨i, ?_⟩
    rw [zpow_natCast, pow_swap_mul_apply_of_lt_cyclePeriod ρ hxy hx hi, hia]

private lemma sameCycle_swap_mul_from_right (ρ : Perm α) {x y a : α}
    (hxy : ¬ρ.SameCycle x y) (hya : ρ.SameCycle y a) :
    (swap x y * ρ).SameCycle y a := by
  rw [swap_comm x y]
  exact sameCycle_swap_mul_from_left ρ (fun h => hxy h.symm) hya

private lemma sameCycle_swap_mul_of_sameCycle (ρ : Perm α) {x y a b : α}
    (hxy : ¬ρ.SameCycle x y) (hab : ρ.SameCycle a b) :
    (swap x y * ρ).SameCycle a b := by
  by_cases hax : ρ.SameCycle a x
  · exact (sameCycle_swap_mul_from_left ρ hxy hax.symm).symm.trans
      (sameCycle_swap_mul_from_left ρ hxy (hax.symm.trans hab))
  · by_cases hay : ρ.SameCycle a y
    · exact (sameCycle_swap_mul_from_right ρ hxy hay.symm).symm.trans
        (sameCycle_swap_mul_from_right ρ hxy (hay.symm.trans hab))
    · obtain ⟨n, -, -, hpow⟩ := hab.exists_pow_eq ρ
      refine ⟨n, ?_⟩
      rw [zpow_natCast, pow_swap_mul_apply_outside ρ hax hay, ← hpow]

/-- Exact orbit description when a transposition joins two different cycles. -/
lemma sameCycle_swap_mul_iff_of_not_sameCycle (ρ : Perm α) {x y a b : α}
    (hxy : ¬ρ.SameCycle x y) :
    (swap x y * ρ).SameCycle a b ↔
      ρ.SameCycle a b ∨ (ρ.SameCycle a x ∧ ρ.SameCycle y b) ∨
        (ρ.SameCycle a y ∧ ρ.SameCycle x b) := by
  constructor
  · exact sameCycle_swap_mul_imp ρ
  · rintro (hab | ⟨hax, hyb⟩ | ⟨hay, hxb⟩)
    · exact sameCycle_swap_mul_of_sameCycle ρ hxy hab
    · have hxa := sameCycle_swap_mul_from_left ρ hxy hax.symm
      have hyb := sameCycle_swap_mul_from_right ρ hxy hyb
      exact hxa.symm.trans ((sameCycle_swap_mul_endpoints ρ hxy).trans hyb)
    · have hya := sameCycle_swap_mul_from_right ρ hxy hay.symm
      have hxb := sameCycle_swap_mul_from_left ρ hxy hxb
      exact hya.symm.trans ((sameCycle_swap_mul_endpoints ρ hxy).symm.trans hxb)

section ForestRank

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable local instance graphDecidableRel (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

private noncomputable def componentVertexEquiv (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.supp) ≃ V := by
  classical
  exact Equiv.sigmaFiberEquiv G.connectedComponentMk

private noncomputable def componentEdgeTo (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) → G.edgeSet := by
  rintro ⟨c, e, he⟩
  refine ⟨e.map (fun u => u.val), ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    change G.Adj u v
    exact he

omit [Fintype V] [DecidableEq V] in
private lemma componentEdgeTo_bijective (G : SimpleGraph V) :
    Function.Bijective (componentEdgeTo G) := by
  classical
  constructor
  · rintro ⟨c, e, he⟩ ⟨d, f, hf⟩ hef
    induction e using Sym2.ind with
    | _ u v =>
      induction f using Sym2.ind with
      | _ a b =>
        simp only [componentEdgeTo, Sym2.map_mk, Subtype.mk.injEq] at hef
        have hab : u.val = a.val ∧ v.val = b.val ∨ u.val = b.val ∧ v.val = a.val :=
          Sym2.eq_iff.mp hef
        have hcd : c = d := by
          rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [← u.property, hu, a.property]
          · rw [← u.property, hu, b.property]
        subst d
        refine Sigma.ext rfl ?_
        apply heq_of_eq
        apply Subtype.ext
        apply Sym2.map.injective Subtype.val_injective
        exact hef
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      have hu : u ∈ G.connectedComponentMk u := rfl
      have hv : v ∈ G.connectedComponentMk u := by
        change G.connectedComponentMk v = G.connectedComponentMk u
        exact SimpleGraph.ConnectedComponent.sound hadj.reachable.symm
      refine ⟨⟨G.connectedComponentMk u, ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩⟩, ?_⟩
      apply Subtype.ext
      simp [componentEdgeTo]

private noncomputable def componentEdgeEquiv (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) ≃ G.edgeSet :=
  Equiv.ofBijective (componentEdgeTo G) (componentEdgeTo_bijective G)

/-- A finite forest has `n-c` edges, where `c` is its number of components. -/
lemma card_edgeSet_add_card_components_of_isAcyclic (G : SimpleGraph V)
    (hG : G.IsAcyclic) :
    Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent = Fintype.card V := by
  classical
  have hverts : ∑ c : G.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (componentVertexEquiv G)
  have hedges : ∑ c : G.ConnectedComponent, Fintype.card c.toSimpleGraph.edgeSet =
      Fintype.card G.edgeSet := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (componentEdgeEquiv G)
  have htrees (c : G.ConnectedComponent) :
      Fintype.card c.toSimpleGraph.edgeSet + 1 = Fintype.card c.supp := by
    have h := (hG.isTree_connectedComponent c).card_edgeFinset
    rw [← SimpleGraph.edgeFinset_card]
    convert h using 1
    exact Fintype.card_congr (Equiv.refl _)
  calc
    Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent =
        ∑ c : G.ConnectedComponent, (Fintype.card c.toSimpleGraph.edgeSet + 1) := by
      rw [Finset.sum_add_distrib, hedges]
      simp
    _ = ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
      apply Finset.sum_congr rfl
      intro c _
      exact htrees c
    _ = Fintype.card V := hverts

end ForestRank

end BGW.Combinatorics.MinimalTranspositionFactorizationAux
