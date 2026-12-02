/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.LongCycleFactorization
public import BGW.Laminations.ChordCrossing
public import BGW.Laminations.CadlagAux
public import BGW.Laminations.Finite
import all BGW.Combinatorics.MinimalTranspositionFactorization
import all BGW.Combinatorics.NonCrossing.GeodesicKrewerasAux2

/-!
# Prefix transpositions span the prefix blocks

The transpositions of a prefix of a minimal factorization of the long cycle form a spanning
forest whose components are the blocks of the prefix partition. Consequently a factorization chord
joins two labels of one block, and whenever a block is split into two nonempty parts some
factorization chord joins the parts. A dotted chord of a block either has no label of its block
strictly inside it or contains its whole block; with the noncrossing property this gives a
factorization chord between any three distinct nested dotted chords. These are the combinatorial
inputs of the source's `lem:reduction_FtoK`. The private proof imports are used only for
`minimal_word_graph` and `lengths_take_drop_minimalFactorization`.
-/

@[expose] public section

open Set Filter Topology
open BGW BGW.Combinatorics BGW.Combinatorics.NonCrossingPartition

namespace BGW.Laminations.LongCycleFactorization.AuxSpanning

open BGW.Laminations BGW.Combinatorics.NonCrossing
open scoped BGW.Combinatorics.NonCrossing

noncomputable section

variable {n K : ℕ} (g : MinimalFactorization (finRotate n))

/-- Reachability in the transposition graph of a prefix is membership in a prefix block. -/
private theorem reachable_iff_mem_part (i j : Fin n) :
    (transpositionGraph (g.1.1.take K)).Reachable i j ↔
      j ∈ (prefixPartition n K g).1.part i := by
  have hswaps : ∀ τ ∈ g.1.1.take K, τ.IsSwap := fun τ hτ => g.2.1 τ (List.mem_of_mem_take hτ)
  obtain ⟨-, -, hreach⟩ := BGW.Combinatorics.NonCrossing.minimal_word_graph
    ((g.1.1.take K).reverse.prod) (g.1.1.take K)
    (BGW.Combinatorics.NonCrossing.lengths_take_drop_minimalFactorization (K := K) g).1
    hswaps rfl
  rw [hreach, prefixPartition_eq_cyclePartition, mem_cyclePartition_part_iff]

/-- A factorization chord joins two labels of one prefix block. -/
private theorem mem_part_of_swap_mem {a b : Fin n} (hab : a ≠ b)
    (h : Equiv.swap a b ∈ g.1.1.take K) : b ∈ (prefixPartition n K g).1.part a :=
  (reachable_iff_mem_part g a b).mp (SimpleGraph.Adj.reachable ⟨hab, h⟩)

/-- Splitting a prefix block into two nonempty parts, some factorization chord joins them. -/
private theorem exists_swap_cross {a b : Fin n} (hb : b ∈ (prefixPartition n K g).1.part a)
    (S : Fin n → Prop) (ha : S a) (hb' : ¬ S b) :
    ∃ x y, S x ∧ ¬ S y ∧ x ∈ (prefixPartition n K g).1.part a ∧
      y ∈ (prefixPartition n K g).1.part a ∧ x ≠ y ∧ Equiv.swap x y ∈ g.1.1.take K := by
  have hr := (reachable_iff_mem_part g a b).mpr hb
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  suffices H : ∀ c, Relation.ReflTransGen (transpositionGraph (g.1.1.take K)).Adj a c →
      ¬ S c → ∃ x y, S x ∧ ¬ S y ∧ (transpositionGraph (g.1.1.take K)).Reachable a x ∧
        (transpositionGraph (g.1.1.take K)).Adj x y by
    obtain ⟨x, y, hx, hy, hax, hxy⟩ := H b hr hb'
    exact ⟨x, y, hx, hy, (reachable_iff_mem_part g a x).mp hax,
      (reachable_iff_mem_part g a y).mp (hax.trans hxy.reachable), hxy.1, hxy.2⟩
  intro c hc
  induction hc with
  | refl => exact fun h => absurd ha h
  | @tail c d hac hcd ih =>
    intro hd
    by_cases hc' : S c
    · exact ⟨c, d, hc', hd, (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hac, hcd⟩
    · exact ih hc'

/-- Two labels sharing a block have the same block. -/
theorem part_eq_of_mem_part {P : NonCrossingPartition n} {a x : Fin n}
    (hx : x ∈ P.1.part a) : P.1.part x = P.1.part a :=
  P.1.part_eq_of_mem (P.1.part_mem.mpr (Finset.mem_univ a)) hx

/-- A label lies in its own block. -/
private theorem mem_part_self (P : NonCrossingPartition n) (a : Fin n) : a ∈ P.1.part a :=
  P.1.mem_part (Finset.mem_univ a)

/-- The two kinds of dotted chords: a nonwrapping chord has no label of its block strictly
inside, and a wrapping chord joins the block minimum to the block maximum. -/
theorem dotted_cases (P : NonCrossingPartition n) (i : Fin n) (hi : 2 ≤ (P.1.part i).card) :
    cyclicSuccessor (P.1.part i) i ∈ P.1.part i ∧
      ((i < cyclicSuccessor (P.1.part i) i ∧
          ∀ e ∈ P.1.part i, ¬(i < e ∧ e < cyclicSuccessor (P.1.part i) i)) ∨
        (cyclicSuccessor (P.1.part i) i < i ∧
          ∀ e ∈ P.1.part i, cyclicSuccessor (P.1.part i) i ≤ e ∧ e ≤ i)) := by
  have hB : (P.1.part i).Nonempty := ⟨i, mem_part_self P i⟩
  refine ⟨cyclicSuccessor_mem hB i, ?_⟩
  by_cases h : ((P.1.part i).filter fun j => i < j).Nonempty
  · left
    have hc := cyclicSuccessor_of_exists_gt h
    have hmem := Finset.min'_mem _ h
    rw [← hc] at hmem
    refine ⟨(Finset.mem_filter.mp hmem).2, fun e he hie => ?_⟩
    have hle := Finset.min'_le _ e (Finset.mem_filter.mpr ⟨he, hie.1⟩)
    rw [← hc] at hle
    exact absurd hie.2 (not_lt.mpr hle)
  · right
    have hc := cyclicSuccessor_of_not_exists_gt hB h
    have hle : ∀ e ∈ P.1.part i, e ≤ i := fun e he => by
      by_contra hlt
      exact h ⟨e, Finset.mem_filter.mpr ⟨he, lt_of_not_ge hlt⟩⟩
    have hcle : ∀ e ∈ P.1.part i, cyclicSuccessor (P.1.part i) i ≤ e := fun e he => by
      rw [hc]
      exact Finset.min'_le _ e he
    refine ⟨lt_of_le_of_ne (hcle i (mem_part_self P i)) fun hci => ?_,
      fun e he => ⟨hcle e he, hle e he⟩⟩
    have hcard : (P.1.part i).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      have h1 := hcle x hx
      have h2 := hle x hx
      have h3 := hcle y hy
      have h4 := hle y hy
      rw [hci] at h1 h3
      exact (le_antisymm h2 h1).trans (le_antisymm h4 h3).symm
    omega

/-- A normalized dotted chord `u < v` of the block of `u`, with its kind. -/
def DChord (P : NonCrossingPartition n) (u v : Fin n) : Prop :=
  u < v ∧ v ∈ P.1.part u ∧
    ((∀ e ∈ P.1.part u, ¬(u < e ∧ e < v)) ∨ (∀ e ∈ P.1.part u, u ≤ e ∧ e ≤ v))

/-- Weak nesting of normalized chords: `(u', v')` lies inside `(u, v)`. -/
private def Nest (u v u' v' : Fin n) : Prop := u ≤ u' ∧ v' ≤ v

/-- A dotted chord whose block lies inside it gives a factorization chord between it and any
distinct dotted chord nested inside it. -/
private theorem pairO {u v u' v' : Fin n} (hv : v ∈ (prefixPartition n K g).1.part u)
    (hO : ∀ e ∈ (prefixPartition n K g).1.part u, u ≤ e ∧ e ≤ v)
    (h' : DChord (prefixPartition n K g) u' v') (hN : Nest u v u' v') (hne : (u, v) ≠ (u', v')) :
    ∃ x y, u ≤ x ∧ x ≤ u' ∧ v' ≤ y ∧ y ≤ v ∧ x ≠ y ∧ Equiv.swap x y ∈ g.1.1.take K := by
  set P := prefixPartition n K g
  obtain ⟨hu'v', hv', hk'⟩ := h'
  obtain ⟨hle, hle'⟩ := hN
  have hgap : ∀ e ∈ P.1.part u, ¬(u' < e ∧ e < v') := by
    rintro e he ⟨h1, h2⟩
    by_cases hBB : u' ∈ P.1.part u
    · have hB' := part_eq_of_mem_part hBB
      rcases hk' with hI | hO'
      · exact hI e (hB' ▸ he) ⟨h1, h2⟩
      · have k1 := hO' u (hB' ▸ mem_part_self P u)
        have k2 := hO' v (hB' ▸ hv)
        exact hne (Prod.ext (le_antisymm hle k1.1) (le_antisymm k2.2 hle'))
    · have hlt : u < u' := lt_of_le_of_ne hle fun h => hBB (h ▸ mem_part_self P u)
      have hBC := P.2 _ (P.1.part_mem.mpr (Finset.mem_univ u)) _
        (P.1.part_mem.mpr (Finset.mem_univ u')) u u' e v' hlt h1 h2 (mem_part_self P u) he
        (mem_part_self P u') hv'
      exact hBB (by rw [hBC]; exact mem_part_self P u')
  obtain ⟨x, y, hx, hy, hxB, hyB, hxy, hsw⟩ :=
    exists_swap_cross g hv (fun e => e ≤ u') hle (not_le.mpr (hu'v'.trans_le hle'))
  refine ⟨x, y, (hO x hxB).1, hx, ?_, (hO y hyB).2, hxy, hsw⟩
  by_contra hyv
  exact hgap y hyB ⟨lt_of_not_ge hy, lt_of_not_ge hyv⟩

/-- A dotted chord with no label of its block strictly inside gives a factorization chord
between it and any distinct dotted chord containing it. -/
private theorem pairI {u v u' v' : Fin n} (h : DChord (prefixPartition n K g) u v)
    (hu'v' : u' < v') (hv' : v' ∈ (prefixPartition n K g).1.part u')
    (hI : ∀ e ∈ (prefixPartition n K g).1.part u', ¬(u' < e ∧ e < v'))
    (hN : Nest u v u' v') (hne : (u, v) ≠ (u', v')) :
    ∃ x y, u ≤ x ∧ x ≤ u' ∧ v' ≤ y ∧ y ≤ v ∧ x ≠ y ∧ Equiv.swap x y ∈ g.1.1.take K := by
  set P := prefixPartition n K g
  obtain ⟨huv, hv, hk⟩ := h
  obtain ⟨hle, hle'⟩ := hN
  have hin : ∀ e ∈ P.1.part u', u ≤ e ∧ e ≤ v := by
    intro e he
    by_cases hBB : u ∈ P.1.part u'
    · have hB := part_eq_of_mem_part hBB
      rcases hk with hI' | hO
      · exfalso
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hI' u' (hB ▸ mem_part_self P u') ⟨hlt, hu'v'.trans_le hle'⟩
        · rcases lt_or_eq_of_le hle' with hlt' | heq'
          · exact hI' v' (hB ▸ hv') ⟨hle.trans_lt hu'v', hlt'⟩
          · exact hne (Prod.ext heq heq'.symm)
      · exact hO e (hB ▸ he)
    · have hlt : u < u' := lt_of_le_of_ne hle fun h => hBB (h ▸ mem_part_self P u')
      have hlt' : v' < v := lt_of_le_of_ne hle' fun h => hBB (by
        have e1 := part_eq_of_mem_part hv
        have e2 := part_eq_of_mem_part hv'
        rw [h] at e2
        rw [← e2, e1]
        exact mem_part_self P u)
      by_contra hc
      rcases not_and_or.mp hc with h1 | h2
      · have hBC := P.2 _ (P.1.part_mem.mpr (Finset.mem_univ u')) _
          (P.1.part_mem.mpr (Finset.mem_univ u)) e u u' v (lt_of_not_ge h1) hlt
          (hu'v'.trans hlt') he (mem_part_self P u') (mem_part_self P u) hv
        exact hBB (by rw [hBC]; exact mem_part_self P u)
      · have hBC := P.2 _ (P.1.part_mem.mpr (Finset.mem_univ u)) _
          (P.1.part_mem.mpr (Finset.mem_univ u')) u u' v e hlt (hu'v'.trans hlt')
          (lt_of_not_ge h2) (mem_part_self P u) hv (mem_part_self P u') he
        exact hBB (by rw [← hBC]; exact mem_part_self P u)
  obtain ⟨x, y, hx, hy, hxB, hyB, hxy, hsw⟩ :=
    exists_swap_cross g hv' (fun e => e ≤ u') le_rfl (not_le.mpr hu'v')
  refine ⟨x, y, (hin x hxB).1, hx, ?_, (hin y hyB).2, hxy, hsw⟩
  by_contra hyv
  exact hI y hyB ⟨lt_of_not_ge hy, lt_of_not_ge hyv⟩

/-- Three nested distinct dotted chords: a factorization chord joins the two outer ones. -/
private theorem fromMid {uo vo um vm ui vi : Fin n} (ho : DChord (prefixPartition n K g) uo vo)
    (hm : DChord (prefixPartition n K g) um vm) (hi : DChord (prefixPartition n K g) ui vi)
    (hom : Nest uo vo um vm) (hmi : Nest um vm ui vi) (hne1 : (uo, vo) ≠ (um, vm))
    (hne2 : (um, vm) ≠ (ui, vi)) :
    ∃ x y, uo ≤ x ∧ x ≤ ui ∧ vi ≤ y ∧ y ≤ vo ∧ x ≠ y ∧ Equiv.swap x y ∈ g.1.1.take K := by
  obtain ⟨hmuv, hmv, hmk⟩ := hm
  rcases hmk with hI | hO
  · obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := pairI g ho hmuv hmv hI hom hne1
    exact ⟨x, y, h1, h2.trans hmi.1, hmi.2.trans h3, h4, h5, h6⟩
  · obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := pairO g hmv hO hi hmi hne2
    exact ⟨x, y, hom.1.trans h1, h2, h3, h4.trans hom.2, h5, h6⟩

/-- Three pairwise comparable distinct dotted chords with endpoints in two order-connected
label sets give a factorization chord with endpoints in the same two sets. -/
private theorem triple {u₁ v₁ u₂ v₂ u₃ v₃ : Fin n} (Iu Iv : Set (Fin n)) (hIu : Iu.OrdConnected)
    (hIv : Iv.OrdConnected) (h₁ : DChord (prefixPartition n K g) u₁ v₁)
    (h₂ : DChord (prefixPartition n K g) u₂ v₂) (h₃ : DChord (prefixPartition n K g) u₃ v₃)
    (c₁₂ : Nest u₁ v₁ u₂ v₂ ∨ Nest u₂ v₂ u₁ v₁) (c₁₃ : Nest u₁ v₁ u₃ v₃ ∨ Nest u₃ v₃ u₁ v₁)
    (c₂₃ : Nest u₂ v₂ u₃ v₃ ∨ Nest u₃ v₃ u₂ v₂) (d₁₂ : (u₁, v₁) ≠ (u₂, v₂))
    (d₁₃ : (u₁, v₁) ≠ (u₃, v₃)) (d₂₃ : (u₂, v₂) ≠ (u₃, v₃)) (hu₁ : u₁ ∈ Iu) (hu₂ : u₂ ∈ Iu)
    (hu₃ : u₃ ∈ Iu) (hv₁ : v₁ ∈ Iv) (hv₂ : v₂ ∈ Iv) (hv₃ : v₃ ∈ Iv) :
    ∃ x ∈ Iu, ∃ y ∈ Iv, x ≠ y ∧ Equiv.swap x y ∈ g.1.1.take K := by
  have fin {uo vo ui vi : Fin n} (huo : uo ∈ Iu) (hui : ui ∈ Iu) (hvo : vo ∈ Iv)
      (hvi : vi ∈ Iv) (H : ∃ x y, uo ≤ x ∧ x ≤ ui ∧ vi ≤ y ∧ y ≤ vo ∧ x ≠ y ∧
        Equiv.swap x y ∈ g.1.1.take K) :
      ∃ x ∈ Iu, ∃ y ∈ Iv, x ≠ y ∧ Equiv.swap x y ∈ g.1.1.take K := by
    obtain ⟨x, y, a1, a2, a3, a4, a5, a6⟩ := H
    exact ⟨x, hIu.out huo hui ⟨a1, a2⟩, y, hIv.out hvi hvo ⟨a3, a4⟩, a5, a6⟩
  rcases c₁₂ with c₁₂ | c₁₂ <;> rcases c₁₃ with c₁₃ | c₁₃ <;> rcases c₂₃ with c₂₃ | c₂₃
  · exact fin hu₁ hu₃ hv₁ hv₃ (fromMid g h₁ h₂ h₃ c₁₂ c₂₃ d₁₂ d₂₃)
  · exact fin hu₁ hu₂ hv₁ hv₂ (fromMid g h₁ h₃ h₂ c₁₃ c₂₃ d₁₃ d₂₃.symm)
  · exact fin hu₃ hu₂ hv₃ hv₂ (fromMid g h₃ h₁ h₂ c₁₃ c₁₂ d₁₃.symm d₁₂)
  · exact fin hu₃ hu₂ hv₃ hv₂ (fromMid g h₃ h₁ h₂ c₁₃ c₁₂ d₁₃.symm d₁₂)
  · exact fin hu₂ hu₃ hv₂ hv₃ (fromMid g h₂ h₁ h₃ c₁₂ c₁₃ d₁₂.symm d₁₃)
  · exact fin hu₂ hu₃ hv₂ hv₃ (fromMid g h₂ h₁ h₃ c₁₂ c₁₃ d₁₂.symm d₁₃)
  · exact fin hu₂ hu₁ hv₂ hv₁ (fromMid g h₂ h₃ h₁ c₂₃ c₁₃ d₂₃ d₁₃.symm)
  · exact fin hu₃ hu₁ hv₃ hv₁ (fromMid g h₃ h₂ h₁ c₂₃ c₁₂ d₂₃.symm d₁₂.symm)

/-- Label times are strictly increasing. -/
private theorem labelTime_strictMono : StrictMono (labelTime (n := n)) := by
  intro i j hij
  change ((i.1 + 1 : ℕ) : ℝ) / n < ((j.1 + 1 : ℕ) : ℝ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  apply div_lt_div_of_pos_right _ hn
  exact_mod_cast Nat.succ_lt_succ hij

/-- Label times are positive. -/
private theorem labelTime_pos (i : Fin n) : 0 < (labelTime i : ℝ) := by
  change 0 < ((i.1 + 1 : ℕ) : ℝ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  positivity

/-- Noncrossing normalized chords whose left labels all precede their right labels are
weakly nested. -/
private theorem nest_of_nonCrossing {u v u' v' : Fin n} (huv' : u < v') (hu'v : u' < v)
    (h : NonCrossingPair (labelTime u, labelTime v) (labelTime u', labelTime v')) :
    Nest u v u' v' ∨ Nest u' v' u v := by
  have hlt1 : ∀ {a b c d : Fin n}, a < c → c < b → b < d →
      ¬ NonCrossingPair (labelTime a, labelTime b) (labelTime c, labelTime d) :=
    fun {a _ _ d} hac hcb hbd => BrownianAux.not_nonCrossingPair_of_alternating
      (labelTime_strictMono hac) (labelTime_strictMono hcb) (labelTime_strictMono hbd)
      (by linarith [labelTime_pos a, (labelTime d).2.2])
  rcases lt_trichotomy u u' with h1 | h1 | h1
  · rcases le_or_gt v' v with h2 | h2
    · exact Or.inl ⟨h1.le, h2⟩
    · exact absurd h (hlt1 h1 hu'v h2)
  · subst h1
    rcases le_total v' v with h2 | h2
    · exact Or.inl ⟨le_rfl, h2⟩
    · exact Or.inr ⟨le_rfl, h2⟩
  · rcases le_or_gt v v' with h2 | h2
    · exact Or.inr ⟨h1.le, h2⟩
    · exact absurd (NonCrossingPair.symm h) (hlt1 h1 huv' h2)

/-- A dotted chord and a factorization chord do not cross. -/
theorem nonCrossing_dotted_fact {u v x y : Fin n} (h : DChord (prefixPartition n K g) u v)
    (hxy : x ≠ y) (hsw : Equiv.swap x y ∈ g.1.1.take K) :
    NonCrossingPair (labelTime u, labelTime v) (labelTime x, labelTime y) := by
  set P := prefixPartition n K g
  obtain ⟨huv, hv, hk⟩ := h
  have main : ∀ {x y : Fin n}, x < y → y ∈ P.1.part x →
      NonCrossingPair (labelTime u, labelTime v) (labelTime x, labelTime y) := by
    intro x y hxy' hy
    have hP := P.2
    have key : v ≤ x ∨ y ≤ u ∨ (u ≤ x ∧ y ≤ v) ∨ (x ≤ u ∧ v ≤ y) := by
      rcases le_or_gt v x with h1 | h1
      · exact Or.inl h1
      rcases le_or_gt y u with h2 | h2
      · exact Or.inr (Or.inl h2)
      rcases le_or_gt u x with h3 | h3
      · rcases le_or_gt y v with h4 | h4
        · exact Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))
        rcases eq_or_lt_of_le h3 with h5 | h5
        · exact Or.inr (Or.inr (Or.inr ⟨h5.ge, h4.le⟩))
        exfalso
        by_cases hx : x ∈ P.1.part u
        · rcases hk with hI | hO
          · exact hI x hx ⟨h5, h1⟩
          · have hyu : y ∈ P.1.part u := by
              rw [← part_eq_of_mem_part hx]
              exact hy
            exact absurd (hO y hyu).2 (not_le.mpr h4)
        · have hBC := hP _ (P.1.part_mem.mpr (Finset.mem_univ u)) _
            (P.1.part_mem.mpr (Finset.mem_univ x)) u x v y h5 h1 h4 (mem_part_self P u) hv
            (mem_part_self P x) hy
          exact hx (by rw [hBC]; exact mem_part_self P x)
      · rcases le_or_gt v y with h4 | h4
        · exact Or.inr (Or.inr (Or.inr ⟨h3.le, h4⟩))
        exfalso
        by_cases hu : u ∈ P.1.part x
        · have hux := part_eq_of_mem_part hu
          rcases hk with hI | hO
          · exact hI y (by rw [hux]; exact hy) ⟨h2, h4⟩
          · exact absurd (hO x (by rw [hux]; exact mem_part_self P x)).1 (not_le.mpr h3)
        · have hBC := hP _ (P.1.part_mem.mpr (Finset.mem_univ x)) _
            (P.1.part_mem.mpr (Finset.mem_univ u)) x u y v h3 h2 h4 (mem_part_self P x) hy
            (mem_part_self P u) hv
          exact hu (by rw [hBC]; exact mem_part_self P u)
    have hm := labelTime_strictMono (n := n)
    apply nonCrossingPair_of_ordered (hm huv) (hm hxy')
    rcases key with k | k | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Or.inl (hm.monotone k)
    · exact Or.inr (Or.inl (hm.monotone k))
    · exact Or.inr (Or.inr (Or.inl ⟨hm.monotone k1, hm.monotone k2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hm.monotone k1, hm.monotone k2⟩))
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact main hlt (mem_part_of_swap_mem g hxy hsw)
  · apply BrownianAux.nonCrossingPair_swap_right
    rw [Equiv.swap_comm] at hsw
    exact main hlt (mem_part_of_swap_mem g hxy.symm hsw)

/-- A dotted chord normalized: its labels in increasing order, with its kind. -/
theorem dChord_of_dotted (P : NonCrossingPartition n) (i : Fin n) (hi : 2 ≤ (P.1.part i).card) :
    (DChord P i (cyclicSuccessor (P.1.part i) i)) ∨
      (DChord P (cyclicSuccessor (P.1.part i) i) i) := by
  obtain ⟨hc, hk⟩ := dotted_cases P i hi
  rcases hk with ⟨hlt, hI⟩ | ⟨hlt, hO⟩
  · exact Or.inl ⟨hlt, hc, Or.inl hI⟩
  · right
    have hci := part_eq_of_mem_part hc
    refine ⟨hlt, by rw [hci]; exact mem_part_self P i, Or.inr fun e he => ?_⟩
    rw [hci] at he
    exact hO e he

/-- Every label of a block with at least two labels is an endpoint of a factorization chord. -/
theorem exists_swap_of_two_le {i : Fin n}
    (hi : 2 ≤ ((prefixPartition n K g).1.part i).card) :
    ∃ y, i ≠ y ∧ Equiv.swap i y ∈ g.1.1.take K := by
  obtain ⟨hc, hk⟩ := dotted_cases (prefixPartition n K g) i hi
  have hne : cyclicSuccessor ((prefixPartition n K g).1.part i) i ≠ i := by
    rcases hk with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.ne'
    · exact h.ne
  obtain ⟨x, y, hx, hy, -, -, hxy, hsw⟩ := exists_swap_cross g hc (fun e => e = i) rfl hne
  subst hx
  exact ⟨y, hxy, hsw⟩

/-- The dotted chord relation, with the body of the home module's `dottedChordRelation`. -/
def dottedRel (P : NonCrossingPartition n) : Set (unitInterval × unitInterval) :=
  {p | ∃ i : Fin n, 2 ≤ (P.1.part i).card ∧
    p = (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i))}

/-- The factorization chord relation, with the body of the home module's
`factorizationChordRelation`. -/
def factRel (n K : ℕ) (g : MinimalFactorization (finRotate n)) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ a b : Fin n, a ≠ b ∧ Equiv.swap a b ∈ g.1.1.take K ∧ p = (labelTime a, labelTime b)}

/-- A chord pair is `ε`-close to a reference pair in one of its two orientations. -/
def Near (p r : unitInterval × unitInterval) (ε : ℝ) : Prop :=
  dist p r < ε ∨ dist p.swap r < ε

/-- A dotted chord near a well-separated ordered pair is a normalized dotted chord whose two
labels are near the two reference times. -/
private theorem normalize_near {P : NonCrossingPartition n} {p : unitInterval × unitInterval}
    (hp : p ∈ dottedRel P) {x₀ y₀ : unitInterval} {ε : ℝ} (hsep : (x₀ : ℝ) + 3 * ε ≤ y₀)
    (hn : Near p (x₀, y₀) ε) :
    ∃ u v, DChord P u v ∧ |(labelTime u : ℝ) - x₀| < ε ∧ |(labelTime v : ℝ) - y₀| < ε ∧
      (p = (labelTime u, labelTime v) ∨ p = (labelTime v, labelTime u)) := by
  obtain ⟨i, hi, rfl⟩ := hp
  have hd (a b : unitInterval) (c : unitInterval × unitInterval) :
      dist (a, b) c < ε ↔ |(a : ℝ) - c.1| < ε ∧ |(b : ℝ) - c.2| < ε := by
    rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  have hm := labelTime_strictMono (n := n)
  rcases dChord_of_dotted P i hi with h | h
  · refine ⟨i, _, h, ?_⟩
    rcases hn with hn | hn
    · rw [hd] at hn
      exact ⟨hn.1, hn.2, Or.inl rfl⟩
    · rw [Prod.swap_prod_mk, hd] at hn
      have : (labelTime i : ℝ) < labelTime _ := hm h.1
      have h1 := (abs_lt.mp hn.1).2
      have h2 := (abs_lt.mp hn.2).1
      have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hn.1
      simp only at h1 h2
      linarith
  · refine ⟨_, i, h, ?_⟩
    rcases hn with hn | hn
    · rw [hd] at hn
      have : (labelTime _ : ℝ) < labelTime i := hm h.1
      have h1 := (abs_lt.mp hn.1).2
      have h2 := (abs_lt.mp hn.2).1
      have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hn.1
      simp only at h1 h2
      linarith
    · rw [Prod.swap_prod_mk, hd] at hn
      exact ⟨hn.1, hn.2, Or.inr rfl⟩

/-- Three pairwise distinct dotted chords near a well-separated ordered pair produce a
factorization chord near the same pair. -/
theorem exists_fact_near_of_three {x₀ y₀ : unitInterval} {ε : ℝ}
    (hsep : (x₀ : ℝ) + 3 * ε ≤ y₀) {p₁ p₂ p₃ : unitInterval × unitInterval}
    (h₁ : p₁ ∈ dottedRel (prefixPartition n K g)) (h₂ : p₂ ∈ dottedRel (prefixPartition n K g))
    (h₃ : p₃ ∈ dottedRel (prefixPartition n K g)) (n₁ : Near p₁ (x₀, y₀) ε)
    (n₂ : Near p₂ (x₀, y₀) ε) (n₃ : Near p₃ (x₀, y₀) ε) (d₁₂ : p₁ ≠ p₂ ∧ p₁ ≠ p₂.swap)
    (d₁₃ : p₁ ≠ p₃ ∧ p₁ ≠ p₃.swap) (d₂₃ : p₂ ≠ p₃ ∧ p₂ ≠ p₃.swap) :
    ∃ q ∈ factRel n K g, dist q (x₀, y₀) < ε := by
  set P := prefixPartition n K g
  have hm := labelTime_strictMono (n := n)
  obtain ⟨u₁, v₁, c₁, a₁, b₁, e₁⟩ := normalize_near h₁ hsep n₁
  obtain ⟨u₂, v₂, c₂, a₂, b₂, e₂⟩ := normalize_near h₂ hsep n₂
  obtain ⟨u₃, v₃, c₃, a₃, b₃, e₃⟩ := normalize_near h₃ hsep n₃
  let Iu : Set (Fin n) := {i | |(labelTime i : ℝ) - x₀| < ε}
  let Iv : Set (Fin n) := {i | |(labelTime i : ℝ) - y₀| < ε}
  have hord (z : unitInterval) : ({i | |(labelTime i : ℝ) - z| < ε} : Set (Fin n)).OrdConnected :=
    ⟨fun a ha b hb c hc => by
      have h1 : (labelTime a : ℝ) ≤ labelTime c := hm.monotone hc.1
      have h2 : (labelTime c : ℝ) ≤ labelTime b := hm.monotone hc.2
      have ha' := abs_lt.mp (id ha : |(labelTime a : ℝ) - z| < ε)
      have hb' := abs_lt.mp (id hb : |(labelTime b : ℝ) - z| < ε)
      exact (show |(labelTime c : ℝ) - z| < ε from abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  have hsepl {u v : Fin n} (hu : u ∈ Iu) (hv : v ∈ Iv) : u < v := by
    have h1 := (abs_lt.mp (id hu : |(labelTime u : ℝ) - x₀| < ε)).2
    have h2 := (abs_lt.mp (id hv : |(labelTime v : ℝ) - y₀| < ε)).1
    have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) (id hu : |(labelTime u : ℝ) - x₀| < ε)
    exact hm.lt_iff_lt.mp (show (labelTime u : ℝ) < labelTime v by linarith)
  have hnc {p q : unitInterval × unitInterval} (hp : p ∈ dottedRel P) (hq : q ∈ dottedRel P) :
      NonCrossingPair p q := by
    obtain ⟨i, -, rfl⟩ := hp
    obtain ⟨j, -, rfl⟩ := hq
    exact nonCrossingFamily_finiteChordRelation P _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have hnorm {p q : unitInterval × unitInterval} {u v u' v' : Fin n}
      (hp : p = (labelTime u, labelTime v) ∨ p = (labelTime v, labelTime u))
      (hq : q = (labelTime u', labelTime v') ∨ q = (labelTime v', labelTime u'))
      (h : NonCrossingPair p q) :
      NonCrossingPair (labelTime u, labelTime v) (labelTime u', labelTime v') := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact h
    · exact BrownianAux.nonCrossingPair_swap_right h
    · exact BrownianAux.nonCrossingPair_swap_left h
    · exact BrownianAux.nonCrossingPair_swap_left (BrownianAux.nonCrossingPair_swap_right h)
  have hcmp {p q : unitInterval × unitInterval} {u v u' v' : Fin n} (hp' : p ∈ dottedRel P)
      (hq' : q ∈ dottedRel P) (hu : u ∈ Iu) (hv : v ∈ Iv) (hu' : u' ∈ Iu) (hv' : v' ∈ Iv)
      (hp : p = (labelTime u, labelTime v) ∨ p = (labelTime v, labelTime u))
      (hq : q = (labelTime u', labelTime v') ∨ q = (labelTime v', labelTime u')) :
      Nest u v u' v' ∨ Nest u' v' u v :=
    nest_of_nonCrossing (hsepl hu hv') (hsepl hu' hv) (hnorm hp hq (hnc hp' hq'))
  have hdis {p q : unitInterval × unitInterval} {u v u' v' : Fin n}
      (hpq : p ≠ q ∧ p ≠ q.swap)
      (hp : p = (labelTime u, labelTime v) ∨ p = (labelTime v, labelTime u))
      (hq : q = (labelTime u', labelTime v') ∨ q = (labelTime v', labelTime u')) :
      (u, v) ≠ (u', v') := by
    intro heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact hpq.1 rfl
    · exact hpq.2 rfl
    · exact hpq.2 rfl
    · exact hpq.1 rfl
  obtain ⟨x, hx, y, hy, hxy, hsw⟩ := triple g Iu Iv (hord x₀) (hord y₀) c₁ c₂ c₃
    (hcmp h₁ h₂ a₁ b₁ a₂ b₂ e₁ e₂) (hcmp h₁ h₃ a₁ b₁ a₃ b₃ e₁ e₃)
    (hcmp h₂ h₃ a₂ b₂ a₃ b₃ e₂ e₃) (hdis d₁₂ e₁ e₂) (hdis d₁₃ e₁ e₃) (hdis d₂₃ e₂ e₃)
    a₁ a₂ a₃ b₁ b₂ b₃
  refine ⟨(labelTime x, labelTime y), ⟨x, y, hxy, hsw, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  exact ⟨hx, hy⟩

end

end BGW.Laminations.LongCycleFactorization.AuxSpanning
