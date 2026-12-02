/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.LabelledTreeCount
public import Mathlib.Combinatorics.SimpleGraph.Metric
import BGW.Combinatorics.CayleyPairDistanceAuxPrufer
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

/-!
# The distance fibres of Cayley trees

For distinct labels `i ≠ k` of `Fin n` and `1 ≤ j < n`, the number `N` of Cayley trees in which
`i` and `k` are at graph distance `j` satisfies
`n * N = (j + 1) * (n - 2).descFactorial (j - 1) * n ^ (n - 1 - j)`.
The lower bound comes from relabelled Prüfer decodings containing a prescribed path; equality
follows because both sides sum to `n ^ (n - 1)` over `1 ≤ j < n`.
-/

public section

namespace BGW.Combinatorics.CayleyPairDistanceAux

open scoped BGW.Combinatorics

section Walks

variable {V : Type*} (G : SimpleGraph V)

/-- The walk visiting `f 0, f 1, …, f j`. -/
private def seqWalk : (j : ℕ) → (f : ℕ → V) →
    (∀ t < j, G.Adj (f t) (f (t + 1))) → G.Walk (f 0) (f j)
  | 0, _, _ => SimpleGraph.Walk.nil
  | j + 1, f, h => SimpleGraph.Walk.cons (h 0 (Nat.succ_pos j))
      (seqWalk j (fun t => f (t + 1)) fun t ht => h (t + 1) (by omega))

private theorem length_seqWalk (j : ℕ) (f : ℕ → V) (h : ∀ t < j, G.Adj (f t) (f (t + 1))) :
    (seqWalk G j f h).length = j := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => simp only [seqWalk, SimpleGraph.Walk.length_cons, ih]

private theorem getVert_seqWalk (j : ℕ) (f : ℕ → V) (h : ∀ t < j, G.Adj (f t) (f (t + 1))) {t : ℕ}
    (ht : t ≤ j) : (seqWalk G j f h).getVert t = f t := by
  induction j generalizing f t with
  | zero =>
    obtain rfl : t = 0 := by omega
    exact SimpleGraph.Walk.getVert_zero _
  | succ j ih =>
    cases t with
    | zero => exact SimpleGraph.Walk.getVert_zero _
    | succ t =>
      simp only [seqWalk, SimpleGraph.Walk.getVert_cons_succ]
      exact ih (fun t => f (t + 1)) _ (by omega)

private theorem isPath_seqWalk (j : ℕ) (f : ℕ → V) (h : ∀ t < j, G.Adj (f t) (f (t + 1)))
    (hf : Set.InjOn f {t | t ≤ j}) : (seqWalk G j f h).IsPath := by
  rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]
  intro a ha b hb hab
  have ha' : a ≤ j := by simpa [length_seqWalk] using ha
  have hb' : b ≤ j := by simpa [length_seqWalk] using hb
  rw [getVert_seqWalk G j f h ha', getVert_seqWalk G j f h hb'] at hab
  exact hf ha' hb' hab

/-- In a tree, a vertex sequence along edges without repetition realizes the graph distance. -/
private theorem dist_eq_of_seq (hT : G.IsTree) (j : ℕ) (f : ℕ → V)
    (h : ∀ t < j, G.Adj (f t) (f (t + 1))) (hf : Set.InjOn f {t | t ≤ j}) :
    G.dist (f 0) (f j) = j := by
  obtain ⟨p, hp, hpl⟩ := hT.connected.exists_path_of_dist (f 0) (f j)
  have huniq := (hT.isAcyclic.subsingleton_path (f 0) (f j)).elim
    ⟨seqWalk G j f h, isPath_seqWalk G j f h hf⟩ ⟨p, hp⟩
  have hlen := congrArg (fun q : G.Path (f 0) (f j) => q.1.length) huniq
  simp only [length_seqWalk] at hlen
  omega

/-- In an acyclic graph, two vertex sequences without repetition along edges, with the same
endpoints and the same length, coincide. -/
private theorem seq_eq_of_isAcyclic (hT : G.IsAcyclic) (j : ℕ) (f g : ℕ → V)
    (hf : ∀ t < j, G.Adj (f t) (f (t + 1))) (hg : ∀ t < j, G.Adj (g t) (g (t + 1)))
    (hfi : Set.InjOn f {t | t ≤ j}) (hgi : Set.InjOn g {t | t ≤ j})
    (h0 : f 0 = g 0) (hj : f j = g j) {t : ℕ} (ht : t ≤ j) : f t = g t := by
  have hp := isPath_seqWalk G j f hf hfi
  have hq := isPath_seqWalk G j g hg hgi
  have huniq := (hT.subsingleton_path (g 0) (g j)).elim ⟨(seqWalk G j f hf).copy h0 hj,
    (SimpleGraph.Walk.isPath_copy _ _ _).mpr hp⟩ ⟨seqWalk G j g hg, hq⟩
  have h' := congrArg (fun q : G.Path (g 0) (g j) => q.1.getVert t) huniq
  simp only [SimpleGraph.Walk.getVert_copy] at h'
  rwa [getVert_seqWalk G j f hf ht, getVert_seqWalk G j g hg ht] at h'

end Walks

/-- Relabel a Cayley tree by a permutation of its labels. -/
private noncomputable def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) :
    LabelledTree n :=
  ⟨T.1.comap σ.symm, (SimpleGraph.Iso.comap σ.symm _).isTree_iff.mpr T.2⟩

private theorem relabel_adj {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) (u v : Fin n) :
    (relabel σ T).1.Adj u v ↔ T.1.Adj (σ.symm u) (σ.symm v) :=
  Iff.rfl

private theorem relabel_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (relabel σ) := by
  intro T T' h
  apply Subtype.ext
  ext u v
  have h' := congrArg (fun S : LabelledTree n => S.1.Adj (σ u) (σ v)) h
  simpa only [relabel_adj, Equiv.symm_apply_apply, eq_iff_iff] using h'

/-- Two injective label sequences of the same length are related by a permutation. -/
private theorem exists_perm_of_injOn {n j : ℕ} (a b : ℕ → Fin n) (ha : Set.InjOn a {t | t ≤ j})
    (hb : Set.InjOn b {t | t ≤ j}) :
    ∃ σ : Equiv.Perm (Fin n), ∀ t ≤ j, σ (a t) = b t := by
  have hA : Function.Injective fun t : Fin (j + 1) => a t := fun s t hst =>
    Fin.ext (ha (show (s : ℕ) ≤ j by have := s.isLt; omega)
      (show (t : ℕ) ≤ j by have := t.isLt; omega) hst)
  have hB : Function.Injective fun t : Fin (j + 1) => b t := fun s t hst =>
    Fin.ext (hb (show (s : ℕ) ≤ j by have := s.isLt; omega)
      (show (t : ℕ) ≤ j by have := t.isLt; omega) hst)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hA hB
  exact ⟨σ, fun t ht => hσ ⟨t, by omega⟩⟩

section Paths

variable {n j : ℕ} {i k : Fin n}

/-- The label sequence `i, e 0, …, e (j - 2), k, k, …` of a path with prescribed interior. -/
private def pathSeq (i k : Fin n)
    (e : Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) (t : ℕ) : Fin n :=
  if t = 0 then i else if h : t - 1 < j - 1 then (e ⟨t - 1, h⟩).1 else k

private theorem pathSeq_zero
    (e : Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) : pathSeq i k e 0 = i := by
  simp [pathSeq]

private theorem pathSeq_last (hj : 1 ≤ j) (e : Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) :
    pathSeq i k e j = k := by
  have h0 : j ≠ 0 := by omega
  simp [pathSeq, h0]

private theorem pathSeq_succ
    (e : Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) (t : ℕ) (ht : t < j - 1) :
    pathSeq i k e (t + 1) = (e ⟨t, ht⟩).1 := by
  simp [pathSeq, ht]

private theorem pathSeq_injOn (hik : i ≠ k) (e : Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) :
    Set.InjOn (pathSeq i k e) {t | t ≤ j} := by
  intro a ha b hb hab
  have ha' : a ≤ j := ha
  have hb' : b ≤ j := hb
  simp only [pathSeq] at hab
  split_ifs at hab <;> first
    | omega
    | exact absurd hab (e _).2.1
    | exact absurd hab.symm (e _).2.1
    | exact absurd hab (e _).2.2
    | exact absurd hab.symm (e _).2.2
    | (have := e.injective (Subtype.ext hab)
       simp only [Fin.mk.injEq] at this
       omega)

private theorem card_inner (hik : i ≠ k) : Fintype.card {x : Fin n // x ≠ i ∧ x ≠ k} = n - 2 := by
  rw [Fintype.card_subtype]
  have hset : (Finset.univ.filter fun x : Fin n => x ≠ i ∧ x ≠ k) =
      (Finset.univ.erase i).erase k := by
    ext x
    simp [and_comm]
  rw [hset, Finset.card_erase_of_mem (by simp [Ne.symm hik]),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

end Paths

/-- The canonical increasing path on the top `j + 1` labels. -/
private def starSeq {n j : ℕ} (hjn : j < n) (t : ℕ) : Fin n :=
  ⟨min (n - j - 1 + t) (n - 1), by omega⟩

private theorem starSeq_eq {n j : ℕ} (hjn : j < n) {t : ℕ} (ht : t ≤ j) :
    starSeq hjn t = ⟨n - j - 1 + t, by omega⟩ :=
  Fin.ext (by simp only [starSeq]; omega)

private theorem starSeq_injOn {n j : ℕ} (hjn : j < n) : Set.InjOn (starSeq hjn) {t | t ≤ j} := by
  intro a ha b hb hab
  have ha' : a ≤ j := ha
  have hb' : b ≤ j := hb
  have := congrArg Fin.val hab
  simp only [starSeq] at this
  omega

/-- The number of Cayley trees in which `i` and `k` are at distance `d`. -/
@[expose] noncomputable def fibreCard {n : ℕ} (i k : Fin n) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun T : LabelledTree n => T.1.dist i k = d).card

theorem fibreCard_def {n : ℕ} (i k : Fin n) (d : ℕ) :
    fibreCard i k d = (Finset.univ.filter fun T : LabelledTree n => T.1.dist i k = d).card :=
  rfl

section Lower

variable {n j : ℕ} {i k : Fin n}

/-- A permutation carrying the canonical path to the path with interior `e`. -/
private noncomputable def pathPerm (hik : i ≠ k) (hjn : j < n)
    (e : Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) : Equiv.Perm (Fin n) :=
  Classical.choose (exists_perm_of_injOn (j := j) (starSeq hjn) (pathSeq i k e)
    (starSeq_injOn hjn) (pathSeq_injOn hik e))

private theorem pathPerm_symm_apply (hik : i ≠ k) (hjn : j < n)
    (e : Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) {t : ℕ} (ht : t ≤ j) :
    (pathPerm hik hjn e).symm (pathSeq i k e t) = starSeq hjn t := by
  rw [Equiv.symm_apply_eq]
  exact (Classical.choose_spec (exists_perm_of_injOn (j := j) (starSeq hjn) (pathSeq i k e)
    (starSeq_injOn hjn) (pathSeq_injOn hik e)) t ht).symm

/-- Relabelling a tree containing the canonical path produces a tree containing the path with
interior `e`. -/
private theorem relabel_adj_pathSeq (hik : i ≠ k) (hjn : j < n)
    (e : Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) (T : LabelledTree n)
    (hT : ∀ t < j, T.1.Adj (starSeq hjn t) (starSeq hjn (t + 1))) :
    ∀ t < j, (relabel (pathPerm hik hjn e) T).1.Adj (pathSeq i k e t) (pathSeq i k e (t + 1)) := by
  intro t ht
  rw [relabel_adj, pathPerm_symm_apply hik hjn e (by omega),
    pathPerm_symm_apply hik hjn e (by omega)]
  exact hT t ht

private theorem dist_relabel (hik : i ≠ k) (hj : 1 ≤ j) (hjn : j < n)
    (e : Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) (T : LabelledTree n)
    (hT : ∀ t < j, T.1.Adj (starSeq hjn t) (starSeq hjn (t + 1))) :
    (relabel (pathPerm hik hjn e) T).1.dist i k = j := by
  have h := dist_eq_of_seq _ (relabel (pathPerm hik hjn e) T).2 j (pathSeq i k e)
    (relabel_adj_pathSeq hik hjn e T hT) (pathSeq_injOn hik e)
  rwa [pathSeq_zero, pathSeq_last hj] at h

private theorem relabel_pathPerm_inj (hik : i ≠ k) (hj : 1 ≤ j) (hjn : j < n)
    {e e' : Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}} {T T' : LabelledTree n}
    (hT : ∀ t < j, T.1.Adj (starSeq hjn t) (starSeq hjn (t + 1)))
    (hT' : ∀ t < j, T'.1.Adj (starSeq hjn t) (starSeq hjn (t + 1)))
    (h : relabel (pathPerm hik hjn e) T = relabel (pathPerm hik hjn e') T') :
    e = e' ∧ T = T' := by
  have hseq : ∀ t ≤ j, pathSeq i k e t = pathSeq i k e' t := by
    intro t ht
    have h1 := relabel_adj_pathSeq hik hjn e T hT
    have h2 := relabel_adj_pathSeq hik hjn e' T' hT'
    rw [h] at h1
    exact seq_eq_of_isAcyclic _ (relabel (pathPerm hik hjn e') T').2.isAcyclic j _ _ h1 h2
      (pathSeq_injOn hik e) (pathSeq_injOn hik e') (by rw [pathSeq_zero, pathSeq_zero])
      (by rw [pathSeq_last hj, pathSeq_last hj]) ht
  have he : e = e' := by
    ext t : 1
    have := hseq (t.val + 1) (by omega)
    rw [pathSeq_succ e t.val t.isLt, pathSeq_succ e' t.val t.isLt] at this
    exact Subtype.ext this
  subst he
  exact ⟨rfl, relabel_injective _ h⟩

private theorem lower_fibreCard (hik : i ≠ k) (hj : 1 ≤ j) (hjn : j < n) :
    (j + 1) * (n - 2).descFactorial (j - 1) * n ^ (n - 1 - j) ≤ n * fibreCard i k j := by
  classical
  have hEmb : Fintype.card (Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) =
      (n - 2).descFactorial (j - 1) := by
    rw [Fintype.card_embedding_eq, card_inner hik, Fintype.card_fin]
  by_cases hjn2 : j + 2 ≤ n
  · obtain ⟨F, hFinj, hFadj⟩ := exists_injective_pathTrees hj hjn2
    have hF : ∀ z, ∀ t < j, (F z).1.Adj (starSeq hjn t) (starSeq hjn (t + 1)) := by
      intro z t ht
      rw [starSeq_eq hjn (by omega), starSeq_eq hjn (by omega)]
      exact hFadj z t ht
    let Ψ : (Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) ×
        ((Fin (n - j - 2) → Fin n) × Fin (j + 1)) →
        {T : LabelledTree n // T.1.dist i k = j} :=
      fun x => ⟨relabel (pathPerm hik hjn x.1) (F x.2), dist_relabel hik hj hjn _ _ (hF x.2)⟩
    have hΨ : Function.Injective Ψ := by
      intro x y hxy
      obtain ⟨h1, h2⟩ := relabel_pathPerm_inj hik hj hjn (hF x.2) (hF y.2)
        (congrArg Subtype.val hxy)
      exact Prod.ext h1 (hFinj h2)
    have hle := Fintype.card_le_of_injective Ψ hΨ
    rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_prod, hEmb, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hle
    have hexp : n ^ (n - 1 - j) = n * n ^ (n - j - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    change _ ≤ n * (Finset.univ.filter fun T : LabelledTree n => T.1.dist i k = j).card
    rw [hexp]
    calc
      (j + 1) * (n - 2).descFactorial (j - 1) * (n * n ^ (n - j - 2)) =
          n * ((n - 2).descFactorial (j - 1) * (n ^ (n - j - 2) * (j + 1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left n hle
  · have hjeq : j = n - 1 := by omega
    obtain ⟨T₀, hT₀⟩ := exists_fullPathTree (n := n) (by omega)
    have hF : ∀ t < j, T₀.1.Adj (starSeq hjn t) (starSeq hjn (t + 1)) := by
      intro t ht
      rw [starSeq_eq hjn (by omega), starSeq_eq hjn (by omega)]
      have h := hT₀ (t) (by omega)
      have h1 : (⟨n - j - 1 + t, by omega⟩ : Fin n) = ⟨t, by omega⟩ :=
        Fin.ext (show n - j - 1 + t = t by omega)
      have h2 : (⟨n - j - 1 + (t + 1), by omega⟩ : Fin n) = ⟨t + 1, by omega⟩ :=
        Fin.ext (show n - j - 1 + (t + 1) = t + 1 by omega)
      rw [h1, h2]
      exact h
    let Ψ : (Fin (j - 1) ↪ {x : Fin n // x ≠ i ∧ x ≠ k}) →
        {T : LabelledTree n // T.1.dist i k = j} :=
      fun e => ⟨relabel (pathPerm hik hjn e) T₀, dist_relabel hik hj hjn _ _ hF⟩
    have hΨ : Function.Injective Ψ := fun x y hxy =>
      (relabel_pathPerm_inj hik hj hjn hF hF (congrArg Subtype.val hxy)).1
    have hle := Fintype.card_le_of_injective Ψ hΨ
    rw [Fintype.card_subtype, hEmb] at hle
    change _ ≤ n * (Finset.univ.filter fun T : LabelledTree n => T.1.dist i k = j).card
    have hexp : n - 1 - j = 0 := by omega
    rw [hexp, pow_zero, mul_one, hjeq, show n - 1 + 1 = n by omega]
    rw [hjeq] at hle
    exact Nat.mul_le_mul_left n hle

end Lower

/-- The distance between distinct labels of a Cayley tree lies in `[1, n)`. -/
private theorem dist_mem_Ico {n : ℕ} {i k : Fin n} (hik : i ≠ k) (T : LabelledTree n) :
    T.1.dist i k ∈ Finset.Ico 1 n := by
  rw [Finset.mem_Ico]
  constructor
  · rw [Nat.one_le_iff_ne_zero]
    intro h
    exact hik (T.2.connected.dist_eq_zero_iff.mp h)
  · obtain ⟨p, hp, hpl⟩ := T.2.connected.exists_path_of_dist i k
    have := hp.length_lt
    rw [Fintype.card_fin, hpl] at this
    exact this

theorem fibreCard_eq_zero {n d : ℕ} {i k : Fin n} (hik : i ≠ k) (hd : d ∉ Finset.Ico 1 n) :
    fibreCard i k d = 0 := by
  rw [fibreCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T _ hT
  exact hd (hT ▸ dist_mem_Ico hik T)

private theorem sum_fibreCard {n : ℕ} (hn : 1 ≤ n) {i k : Fin n} (hik : i ≠ k) :
    ∑ j ∈ Finset.Ico 1 n, fibreCard i k j = n ^ (n - 2) := by
  classical
  rw [← card_labelledTree hn, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun T : LabelledTree n => T.1.dist i k)
      (t := Finset.Ico 1 n) (by intro T _; exact dist_mem_Ico hik T)]
  rfl

/-- Telescoping form of the pair-mass identity. -/
private theorem telescope {n : ℕ} (hn : 2 ≤ n) (J : ℕ) (hJ : J ≤ n - 1) :
    ∑ j ∈ Finset.Ico 1 (J + 1), (j + 1) * (n - 2).descFactorial (j - 1) * n ^ (n - 1 - j) +
      (n - 2).descFactorial J * n ^ (n - 1 - J) = n ^ (n - 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ J + 1), ← ih (by omega)]
    obtain ⟨D, hD⟩ : ∃ D, D = (n - 2).descFactorial J := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = n ^ (n - 1 - (J + 1)) := ⟨_, rfl⟩
    have h1 : (n - 2).descFactorial (J + 1) = (n - 2 - J) * D := by
      rw [Nat.descFactorial_succ, hD]
    have h2 : n ^ (n - 1 - J) = P * n := by
      rw [hP, ← pow_succ]
      congr 1
      omega
    have h3 : (n - 2).descFactorial (J + 1 - 1) = D := by
      rw [hD, Nat.add_sub_cancel]
    rw [h1, h2, h3, ← hD, ← hP, add_assoc]
    congr 1
    have hsum : J + 1 + 1 + (n - 2 - J) = n := by omega
    calc
      (J + 1 + 1) * D * P + (n - 2 - J) * D * P = (J + 1 + 1 + (n - 2 - J)) * D * P := by ring
      _ = D * (P * n) := by rw [hsum]; ring

/-- The pair masses, multiplied by `n ^ (n - 1)`, sum to `n ^ (n - 1)`. -/
theorem sum_pairNumerator {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, (j + 1) * (n - 2).descFactorial (j - 1) * n ^ (n - 1 - j) =
      n ^ (n - 1) := by
  have h := telescope hn (n - 1) le_rfl
  rw [show n - 1 + 1 = n by omega,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n - 2 < n - 1), zero_mul, add_zero] at h
  exact h

/-- The tail of the pair numerators beyond `J`. -/
theorem sum_pairNumerator_tail {n : ℕ} (hn : 2 ≤ n) (J : ℕ) (hJ : J ≤ n - 1) :
    ∑ j ∈ Finset.Ico (J + 1) n, (j + 1) * (n - 2).descFactorial (j - 1) * n ^ (n - 1 - j) =
      (n - 2).descFactorial J * n ^ (n - 1 - J) := by
  have h1 := telescope hn J hJ
  have h2 := sum_pairNumerator hn
  rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ J + 1) (by omega : J + 1 ≤ n)] at h2
  omega

/-- The exact distance-fibre count for distinct labels. -/
theorem mul_fibreCard {n : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i ≠ k) {j : ℕ}
    (hj : j ∈ Finset.Ico 1 n) :
    n * fibreCard i k j = (j + 1) * (n - 2).descFactorial (j - 1) * n ^ (n - 1 - j) := by
  have hle : ∀ j ∈ Finset.Ico 1 n,
      (j + 1) * (n - 2).descFactorial (j - 1) * n ^ (n - 1 - j) ≤ n * fibreCard i k j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact lower_fibreCard hik hj.1 hj.2
  have hsum : ∑ j ∈ Finset.Ico 1 n, n * fibreCard i k j = n ^ (n - 1) := by
    rw [← Finset.mul_sum, sum_fibreCard (by omega) hik, ← pow_succ']
    congr 1
    omega
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [hsum, sum_pairNumerator hn])
  exact (heq j hj).symm

end BGW.Combinatorics.CayleyPairDistanceAux
