/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Spine.ExplorationCore
import all BGW.Spine.ExplorationCycleAux
import all BGW.Spine.ExplorationFiniteCycleAux

/-!
# Crossings of an edge by greedy exploration

A directed edge fixes the beginning of the increasing greedy chain that traverses it.
The proof reverses the portion of the chain leading up to that edge.
-/

noncomputable section

open BGW BGW.LocallyFinite
open scoped Function

namespace BGW.Spine

private theorem findChain_crossing_start_eq {x : EdgeMarkedTree ℝ}
    (hd : GenuineLabelsDistinct x) {v w a b : Address} {p q : Option ℝ}
    (hv : Relation.ReflTransGen (explorationTransition true x) (none, v) (p, a))
    (hw : Relation.ReflTransGen (explorationTransition true x) (none, w) (q, a))
    (hp : explorationTransition true x (p, a) (some (edgeLabel x a b), b))
    (hq : explorationTransition true x (q, a) (some (edgeLabel x a b), b)) : v = w := by
  obtain ⟨c, hc, hvc⟩ := ofind_reverse_chain hd hv hp
  obtain ⟨d, hd', hwd⟩ := ofind_reverse_chain hd hw hq
  exact congrArg Prod.snd (terminal_eq_of_reflTransGen
    (r := explorationTransition false x)
    (fun ht hu => explorationTransition_deterministic hd ht hu) hc hd'
    (noTransition_of_noEligible (s := (c, v)) hvc)
    (noTransition_of_noEligible (s := (d, w)) hwd))

private theorem adjacent_of_enter_prefix {T : Tree} {a v w : Address} {j : ℕ}
    (h : TreeAdjacent T v w) (hv : ¬ (a ++ [j]) <+: v) (hw : (a ++ [j]) <+: w) :
    v = a ∧ w = a ++ [j] := by
  rcases h.2.2 with ⟨_, hparent⟩ | ⟨hw0, hparent⟩
  · have hpre := List.dropLast_prefix v
    rw [hparent] at hpre
    exact (hv (hw.trans hpre)).elim
  · obtain ⟨s, rfl⟩ := hw
    cases s with
    | nil =>
      simp only [List.append_nil, List.dropLast_concat] at hparent
      exact ⟨hparent.symm, List.append_nil _⟩
    | cons i s =>
      exfalso
      apply hv
      rw [← hparent, List.dropLast_append_of_ne_nil (by simp)]
      exact List.prefix_append _ _

private theorem findChain_enters_prefix {x : EdgeMarkedTree ℝ} {a v : Address} {j : ℕ}
    {t : Option ℝ × Address}
    (h : Relation.ReflTransGen (explorationTransition true x) (none, v) t)
    (hv : ¬ (a ++ [j]) <+: v) (ht : (a ++ [j]) <+: t.2) :
    ∃ p, Relation.ReflTransGen (explorationTransition true x) (none, v) (p, a) ∧
      explorationTransition true x (p, a) (some (edgeLabel x a (a ++ [j])), a ++ [j]) := by
  induction h with
  | refl => exact (hv ht).elim
  | @tail s t h hs ih =>
    by_cases hs' : (a ++ [j]) <+: s.2
    · exact ih hs'
    · obtain ⟨ha, hb⟩ := adjacent_of_enter_prefix hs.2.1.1.1 hs' ht
      have ht' : t = (some (edgeLabel x a (a ++ [j])), a ++ [j]) := by
        apply Prod.ext
        · simpa only [ha, hb] using hs.2.2
        · exact hb
      have hs'' : s = (s.1, a) := Prod.ext rfl ha
      have hprefix : Relation.ReflTransGen (explorationTransition true x)
          (none, v) (s.1, a) := by rwa [← hs'']
      have htransition : explorationTransition true x (s.1, a)
          (some (edgeLabel x a (a ++ [j])), a ++ [j]) := by rwa [← hs'', ← ht']
      exact ⟨s.1, hprefix, htransition⟩

private theorem findStep_enter_prefix_unique {x : EdgeMarkedTree ℝ}
    (hI : NoInfiniteIncreasingPath x) (hd : GenuineLabelsDistinct x)
    {a v w : Address} {j : ℕ} (hv : Present x.1 v) (hw : Present x.1 w)
    (hv₀ : ¬ (a ++ [j]) <+: v) (hw₀ : ¬ (a ++ [j]) <+: w)
    (hv₁ : (a ++ [j]) <+: findStep x v) (hw₁ : (a ++ [j]) <+: findStep x w) : v = w := by
  obtain ⟨p, hp, _, _⟩ := findStep_spec
    (existsUnique_findReaches_of_genuineLabelsDistinct hd
      (exists_findReaches_of_noInfiniteIncreasingPath x hI hd hv))
  obtain ⟨q, hq, _, _⟩ := findStep_spec
    (existsUnique_findReaches_of_genuineLabelsDistinct hd
      (exists_findReaches_of_noInfiniteIncreasingPath x hI hd hw))
  obtain ⟨b, hb, hb'⟩ := findChain_enters_prefix hp hv₀ hv₁
  obtain ⟨c, hc, hc'⟩ := findChain_enters_prefix hq hw₀ hw₁
  exact findChain_crossing_start_eq hd hb hc hb' hc'

private theorem findStep_iterate_injective_range {x : EdgeMarkedTree ℝ}
    (hf : FiniteVertices x.1) (hd : GenuineLabelsDistinct x) :
    Function.Injective (fun i : Fin (vertexCount x.1) => (findStep x)^[i.1] []) := by
  intro i j hij
  obtain ⟨k, _, hk⟩ := findStep_iterate_unique_of_finite x hf hd
    (findStep_iterate_present x i.1 (present_nil x.1))
  exact (hk i rfl).trans (hk j hij.symm).symm

private theorem finite_find_ofind_ne {x : EdgeMarkedTree ℝ}
    (hfin : FiniteVertices x.1) (hd : GenuineLabelsDistinct x)
    (i j : ℕ) (hN : i + j + 1 < vertexCount x.1) :
    (findStep x)^[i] [] ≠ (ofindStep x)^[j + 1] [] := by
  intro heq
  have hreturn : (findStep x)^[i + j + 1] [] = [] := by
    rw [show i + j + 1 = (j + 1) + i by omega, Function.iterate_add_apply, heq]
    exact finite_find_ofind_cancel hfin hd (j + 1) ⟨[], present_nil x.1⟩
  have he := findStep_iterate_injective_range hfin hd
    (a₁ := ⟨i + j + 1, hN⟩) (a₂ := ⟨0, by omega⟩) hreturn
  have heq_idx : i + j + 1 = 0 := congrArg Fin.val he
  omega

private theorem findOrbit_has_crossing {x : EdgeMarkedTree ℝ} (hf : FiniteVertices x.1)
    (hd : GenuineLabelsDistinct x) {a : Address} {j : ℕ} {S : Set Address}
    (hS : S.Finite) (hsub : ∀ v, Present x.1 v → ¬ (a ++ [j]) <+: v → v ∈ S)
    (i : ℕ) (hi : i + S.ncard < vertexCount x.1)
    (hstart : ¬ (a ++ [j]) <+: (findStep x)^[i] []) :
    ∃ d, i ≤ d ∧ d < i + S.ncard ∧
      ¬ (a ++ [j]) <+: (findStep x)^[d] [] ∧
      (a ++ [j]) <+: (findStep x)^[d + 1] [] := by
  classical
  have hinj := findStep_iterate_injective_range hf hd
  have hex : ∃ t, t ≤ S.ncard ∧ (a ++ [j]) <+: (findStep x)^[i + t] [] := by
    by_contra! h
    let f : Fin (S.ncard + 1) → S := fun t => ⟨(findStep x)^[i + t.1] [],
      hsub _ (findStep_iterate_present x _ (present_nil x.1)) (h t.1 (by omega))⟩
    have hfj : Function.Injective f := by
      intro t u htu
      have heq := hinj (a₁ := ⟨i + t.1, by omega⟩) (a₂ := ⟨i + u.1, by omega⟩)
        (congrArg Subtype.val htu)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq))
    let := hS.fintype
    have hc := Fintype.card_le_of_injective f hfj
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hc
    omega
  let t := Nat.find hex
  have ht : t ≤ S.ncard ∧ (a ++ [j]) <+: (findStep x)^[i + t] [] := Nat.find_spec hex
  have ht0 : 0 < t := by
    by_contra! h
    have he : t = 0 := Nat.eq_zero_of_le_zero h
    exact hstart (by simpa [he] using ht.2)
  have hprev : ¬ (a ++ [j]) <+: (findStep x)^[i + (t - 1)] [] := by
    intro hp
    exact Nat.find_min hex (show t - 1 < t by omega) ⟨by omega, hp⟩
  refine ⟨i + (t - 1), by omega, by omega, hprev, ?_⟩
  rw [show i + (t - 1) + 1 = i + t by omega]
  exact ht.2

private theorem finite_findOrbit_near_root {x : EdgeMarkedTree ℝ} (hf : FiniteVertices x.1)
    (hd : GenuineLabelsDistinct x) {a u : Address} {j : ℕ} {S : Set Address}
    (hS : S.Finite) (hsub : ∀ v, Present x.1 v → ¬ (a ++ [j]) <+: v → v ∈ S)
    (hu : Present x.1 u) (hu₀ : ¬ (a ++ [j]) <+: u) :
    (∃ i ≤ S.ncard, (findStep x)^[i] [] = u) ∨
      (∃ i, 0 < i ∧ i ≤ S.ncard ∧ (ofindStep x)^[i] [] = u) := by
  obtain ⟨i, hi, _⟩ := findStep_iterate_unique_of_finite x hf hd hu
  by_cases hi' : i.1 ≤ S.ncard
  · exact Or.inl ⟨i.1, hi', hi⟩
  let N := vertexCount x.1
  have hiN : i.1 < N := i.2
  by_cases hj : N - i.1 ≤ S.ncard
  · right
    refine ⟨N - i.1, by omega, hj, ?_⟩
    have hN := findStep_iterate_card_eq_root x hf hd
    have he : (findStep x)^[N - i.1] u = [] := by
      rw [← hi, ← Function.iterate_add_apply, show N - i.1 + i.1 = N by omega]
      exact hN
    -- Cancel the same number of forward steps on the present vertices.
    have hcancel := finite_find_ofind_cancel (x := x) hf hd (N - i.1)
      ⟨[], present_nil x.1⟩
    have hInj : ∀ m v w, Present x.1 v → Present x.1 w →
        (findStep x)^[m] v = (findStep x)^[m] w → v = w := by
      intro m
      induction m with
      | zero => exact fun _ _ _ _ h => h
      | succ m ih =>
        intro v w hv hw h
        simp only [Function.iterate_succ_apply'] at h
        apply ih v w hv hw
        exact findStep_injective x hf hd
          (findStep_iterate_present x m hv) (findStep_iterate_present x m hw) h
    exact hInj _ _ _ (ofindStep_iterate_present x _ (present_nil x.1))
      hu (hcancel.trans he.symm)
  · exfalso
    obtain ⟨d, _, hd₁, hd₂, hd₃⟩ := findOrbit_has_crossing hf hd hS hsub 0
      (by omega) (by simp)
    obtain ⟨e, he₀, he₁, he₂, he₃⟩ := findOrbit_has_crossing hf hd hS hsub i.1
      (by omega) (by rwa [hi])
    have heq := findStep_enter_prefix_unique (noInfiniteIncreasingPath_of_finite hf) hd
      (findStep_iterate_present x d (present_nil x.1))
      (findStep_iterate_present x e (present_nil x.1)) hd₂ he₂
      (by simpa only [Function.iterate_succ_apply'] using hd₃)
      (by simpa only [Function.iterate_succ_apply'] using he₃)
    have hde := findStep_iterate_injective_range hf hd
      (a₁ := ⟨d, by omega⟩) (a₂ := ⟨e, by omega⟩) heq
    have hd_eq : d = e := congrArg Fin.val hde
    omega

end BGW.Spine

end
