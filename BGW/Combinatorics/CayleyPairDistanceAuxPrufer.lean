/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.LabelledTreeCount
import all BGW.Combinatorics.LabelledTreeCountAuxIdentity
import Mathlib.Order.Interval.Finset.Fin

/-!
# Prüfer decoding of trees containing a prescribed path

When the vertices of a path are the largest labels, Prüfer decoding of a word whose last entries
are the code of that path, preceded by an entry on the path, removes all other vertices first and
therefore produces a tree containing the path. This gives injective families of labelled trees
containing a canonical path, used for the exact distance law of uniform Cayley trees.
-/

public section

namespace BGW.Combinatorics.CayleyPairDistanceAux

open BGW.Combinatorics.LabelledTreeCountAux

section Generic

variable {V : Type*} [LinearOrder V]

/-- Decoding a nonempty word adds the edge from the first missing vertex to the first letter. -/
private lemma decode_cons_graph (A : Finset V) (hs : 2 ≤ A.card) (a : V) (w : List V)
    (hlen : (a :: w).length = A.card - 2) (hsub : (a :: w).toFinset ⊆ A) (B : Finset V)
    (hB : A.erase (firstMissing A (a :: w) (missingVertices_nonempty hs hlen)) = B)
    (hsB : 2 ≤ B.card) (hlenB : w.length = B.card - 2) (hsubB : w.toFinset ⊆ B) :
    (decode A hs (a :: w) hlen hsub).graph =
      (decode B hsB w hlenB hsubB).graph ⊔
        SimpleGraph.edge (firstMissing A (a :: w) (missingVertices_nonempty hs hlen)) a := by
  subst hB
  rfl

/-- Decoding the empty word joins the two surviving vertices. -/
private lemma decode_nil_adj (A : Finset V) (hs : 2 ≤ A.card)
    (hlen : ([] : List V).length = A.card - 2) (hsub : ([] : List V).toFinset ⊆ A)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    (decode A hs [] hlen hsub).graph.Adj u v := by
  have hcard : A.card = 2 := by simp only [List.length_nil] at hlen; omega
  have hg : (decode A hs [] hlen hsub).graph = SimpleGraph.edge
      (Finset.card_eq_two.mp hcard).choose (Finset.card_eq_two.mp hcard).choose_spec.choose :=
    rfl
  rw [hg]
  generalize Finset.card_eq_two.mp hcard = c
  obtain ⟨_, hA⟩ := c.choose_spec.choose_spec
  rw [SimpleGraph.edge_adj]
  refine ⟨?_, huv⟩
  rw [hA] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl huv

/-- If some vertex outside a top set is missing from the word, the first missing vertex is
outside the top set. -/
private lemma firstMissing_notMem_of_exists {A S : Finset V} {word : List V}
    (hS : ∀ x, x ∉ S → ∀ y ∈ S, x < y) (h : (missingVertices A word).Nonempty) {z : V}
    (hzA : z ∈ A) (hzS : z ∉ S) (hzw : z ∉ word) :
    firstMissing A word h ∉ S := by
  intro hm
  exact absurd (hS z hzS _ hm) (not_lt.mpr (firstMissing_le h hzA hzw))

/-- Pigeonhole: a short prefix cannot cover all surviving vertices outside a set containing the
suffix. -/
private lemma exists_outside {A S : Finset V} (pre rest : List V) (hrest : ∀ v ∈ rest, v ∈ S)
    (hcard : pre.length < (A \ S).card) : ∃ z ∈ A, z ∉ S ∧ z ∉ pre ++ rest := by
  have hns : ¬ (A \ S ⊆ pre.toFinset) := by
    intro hsub
    have := (Finset.card_le_card hsub).trans (List.toFinset_card_le pre)
    omega
  obtain ⟨z, hz, hzpre⟩ := Finset.not_subset.mp hns
  obtain ⟨hzA, hzS⟩ := Finset.mem_sdiff.mp hz
  refine ⟨z, hzA, hzS, fun hmem => ?_⟩
  rcases List.mem_append.mp hmem with h | h
  · exact hzpre (List.mem_toFinset.mpr h)
  · exact hzS (hrest z h)

/-- Decoding a word whose suffix is a code on a top set `S`, preceded by a letter of `S`, keeps
every edge of the decoded tree on `S`. -/
private lemma decode_prefix_adj (S : Finset V) (hS : ∀ x, x ∉ S → ∀ y ∈ S, x < y)
    (hS2 : 2 ≤ S.card) (y : V) (hy : y ∈ S) (c : List V) (hc : ∀ v ∈ c, v ∈ S)
    (hlenS : c.length = S.card - 2) (hsubS : c.toFinset ⊆ S) {u v : V}
    (huv : (decode S hS2 c hlenS hsubS).graph.Adj u v) :
    ∀ (x : List V) (A : Finset V) (_hSA : S ⊆ A) (hs : 2 ≤ A.card)
      (hlen : (x ++ y :: c).length = A.card - 2) (hsub : (x ++ y :: c).toFinset ⊆ A),
      (decode A hs (x ++ y :: c) hlen hsub).graph.Adj u v := by
  have hrest : ∀ w ∈ y :: c, w ∈ S := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [hy, hc w hw]
  intro x
  induction x with
  | nil =>
    intro A hSA hs hlen hsub
    have hlen' : (y :: c).length = A.card - 2 := hlen
    have hcardA : A.card = S.card + 1 := by
      simp only [List.length_cons] at hlen'
      omega
    have hdiff : ([] : List V).length < (A \ S).card := by
      rw [Finset.card_sdiff_of_subset hSA]
      simp only [List.length_nil]
      omega
    obtain ⟨z, hzA, hzS, hzw⟩ := exists_outside (A := A) (S := S) [] (y :: c) hrest hdiff
    have hℓ := firstMissing_notMem_of_exists (word := y :: c) hS
      (missingVertices_nonempty hs hlen') hzA hzS hzw
    have hB : A.erase (firstMissing A (y :: c) (missingVertices_nonempty hs hlen')) = S := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        exact Finset.mem_erase.mpr ⟨fun h => hℓ (h ▸ hw), hSA hw⟩
      · rw [Finset.card_erase_of_mem (firstMissing_mem _)]
        omega
    have hg := decode_cons_graph A hs y c hlen' hsub S hB hS2 hlenS hsubS
    change (decode A hs (y :: c) hlen' hsub).graph.Adj u v
    rw [hg]
    exact Or.inl huv
  | cons a x ih =>
    intro A hSA hs hlen hsub
    have hlen' : (a :: (x ++ y :: c)).length = A.card - 2 := hlen
    have hsub' : (a :: (x ++ y :: c)).toFinset ⊆ A := hsub
    have hcardA : A.card = S.card + x.length + 2 := by
      simp only [List.length_cons, List.length_append] at hlen'
      omega
    have hdiff : (a :: x).length < (A \ S).card := by
      rw [Finset.card_sdiff_of_subset hSA]
      simp only [List.length_cons]
      omega
    obtain ⟨z, hzA, hzS, hzw⟩ := exists_outside (a :: x) (y :: c) hrest hdiff
    have hzw' : z ∉ a :: (x ++ y :: c) := hzw
    have hm := missingVertices_nonempty hs hlen'
    have hℓ := firstMissing_notMem_of_exists hS hm hzA hzS hzw'
    have hSB : S ⊆ A.erase (firstMissing A (a :: (x ++ y :: c)) hm) := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨fun h => hℓ (h ▸ hw), hSA hw⟩
    have hBcard : (A.erase (firstMissing A (a :: (x ++ y :: c)) hm)).card = A.card - 1 :=
      Finset.card_erase_of_mem (firstMissing_mem _)
    have hsB : 2 ≤ (A.erase (firstMissing A (a :: (x ++ y :: c)) hm)).card := by omega
    have hlenB : (x ++ y :: c).length =
        (A.erase (firstMissing A (a :: (x ++ y :: c)) hm)).card - 2 := by
      simp only [List.length_cons] at hlen'
      omega
    have hsubB : (x ++ y :: c).toFinset ⊆
        A.erase (firstMissing A (a :: (x ++ y :: c)) hm) := by
      intro w hw
      have hwA : w ∈ A := hsub' (List.mem_toFinset.mpr
        (List.mem_cons_of_mem a (List.mem_toFinset.mp hw)))
      refine Finset.mem_erase.mpr ⟨?_, hwA⟩
      intro hwℓ
      apply firstMissing_not_mem hm
      rw [← hwℓ]
      exact List.mem_cons_of_mem a (List.mem_toFinset.mp hw)
    have hg := decode_cons_graph A hs a (x ++ y :: c) hlen' hsub' _ rfl hsB hlenB hsubB
    change (decode A hs (a :: (x ++ y :: c)) hlen' hsub').graph.Adj u v
    rw [hg]
    exact Or.inl (ih _ hSB hsB hlenB hsubB)

end Generic

/-- A label clamped into `Fin n`. -/
private def clampFin {n : ℕ} (hn : 0 < n) (a : ℕ) : Fin n := ⟨min a (n - 1), by omega⟩

private lemma clampFin_val {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : a < n) :
    (clampFin hn a).val = a := by
  show min a (n - 1) = a
  omega

private lemma card_Ici_mk {n r : ℕ} (hr : r < n) :
    (Finset.Ici (⟨r, hr⟩ : Fin n)).card = n - r :=
  Fin.card_Ici _

private lemma mem_Ici_mk {n r : ℕ} (hr : r < n) (v : Fin n) :
    v ∈ Finset.Ici (⟨r, hr⟩ : Fin n) ↔ r ≤ v.val := by
  rw [Finset.mem_Ici]
  exact Iff.rfl

/-- The Prüfer code `r + 1, …, r + d` of the increasing path on the labels `r, …, r + d + 1`. -/
private def canonWord {n : ℕ} (hn : 0 < n) (r d : ℕ) : List (Fin n) :=
  (List.range d).map fun t => clampFin hn (r + 1 + t)

private lemma canonWord_succ {n : ℕ} (hn : 0 < n) (r d : ℕ) :
    canonWord hn r (d + 1) = clampFin hn (r + 1) :: canonWord hn (r + 1) d := by
  rw [canonWord, canonWord, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  congr 1
  omega

private lemma length_canonWord {n : ℕ} (hn : 0 < n) (r d : ℕ) :
    (canonWord hn r d).length = d := by
  simp [canonWord]

private lemma le_of_mem_canonWord {n : ℕ} (hn : 0 < n) {r d : ℕ} (hrd : r + d + 2 ≤ n)
    {v : Fin n} (hv : v ∈ canonWord hn r d) : r + 1 ≤ v.val := by
  simp only [canonWord, List.mem_map, List.mem_range] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  simp only [clampFin]
  omega

/-- Decoding the canonical code on the top labels from `r` gives the increasing path. -/
private lemma decode_canon_adj {n : ℕ} (hn : 0 < n) :
    ∀ (d r : ℕ) (hr : r + d + 2 = n) (w : List (Fin n)) (_hw : w = canonWord hn r d)
      (hs : 2 ≤ (Finset.Ici (⟨r, by omega⟩ : Fin n)).card)
      (hlen : w.length = (Finset.Ici (⟨r, by omega⟩ : Fin n)).card - 2)
      (hsub : w.toFinset ⊆ Finset.Ici ⟨r, by omega⟩)
      (t : ℕ) (_ht : r ≤ t) (ht' : t + 1 < n),
      (decode _ hs w hlen hsub).graph.Adj (clampFin hn t) (clampFin hn (t + 1)) := by
  intro d
  induction d with
  | zero =>
    intro r hr w hw hs hlen hsub t ht ht'
    have hw0 : w = [] := by simp [hw, canonWord]
    subst hw0
    have htr : t = r := by omega
    subst htr
    apply decode_nil_adj
    · simp only [Finset.mem_Ici, Fin.le_iff_val_le_val, clampFin]
      omega
    · simp only [Finset.mem_Ici, Fin.le_iff_val_le_val, clampFin]
      omega
    · intro h
      have := congrArg Fin.val h
      simp only [clampFin] at this
      omega
  | succ d ih =>
    intro r hr w hw hs hlen hsub t ht ht'
    rw [canonWord_succ] at hw
    subst hw
    have hm := missingVertices_nonempty hs hlen
    have hrmem : clampFin hn r ∈ Finset.Ici (⟨r, by omega⟩ : Fin n) := by
      simp only [Finset.mem_Ici, Fin.le_iff_val_le_val, clampFin]
      omega
    have hrnot : clampFin hn r ∉ clampFin hn (r + 1) :: canonWord hn (r + 1) d := by
      intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · have := congrArg Fin.val h
        simp only [clampFin] at this
        omega
      · have := le_of_mem_canonWord hn (by omega) h
        simp only [clampFin] at this
        omega
    have hfm : firstMissing _ _ hm = clampFin hn r := by
      apply le_antisymm (firstMissing_le hm hrmem hrnot)
      have h1 := (mem_Ici_mk (by omega) _).mp (firstMissing_mem hm)
      have h2 : (clampFin hn r).val = r := clampFin_val hn (by omega)
      exact Fin.le_def.mpr (by omega)
    have hsB : 2 ≤ (Finset.Ici (⟨r + 1, by omega⟩ : Fin n)).card := by
      rw [card_Ici_mk]
      omega
    have hlenB : (canonWord hn (r + 1) d).length =
        (Finset.Ici (⟨r + 1, by omega⟩ : Fin n)).card - 2 := by
      rw [card_Ici_mk, length_canonWord]
      omega
    have hsubB : (canonWord hn (r + 1) d).toFinset ⊆ Finset.Ici ⟨r + 1, by omega⟩ := by
      intro v hv
      have := le_of_mem_canonWord hn (by omega) (List.mem_toFinset.mp hv)
      simp only [Finset.mem_Ici, Fin.le_iff_val_le_val]
      omega
    rw [decode_cons_graph _ hs _ _ hlen hsub (Finset.Ici ⟨r + 1, by omega⟩) (by
      rw [hfm]
      ext v
      simp only [Finset.mem_erase, Finset.mem_Ici, Fin.le_iff_val_le_val, ne_eq, Fin.ext_iff,
        clampFin]
      omega) hsB hlenB hsubB, hfm]
    by_cases htr : t = r
    · subst htr
      refine Or.inr ?_
      rw [SimpleGraph.edge_adj]
      refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only [clampFin] at this
      omega
    · exact Or.inl (ih (r + 1) (by omega) _ rfl hsB hlenB hsubB t (by omega) ht')

/-- A tree state on all labels, viewed as a labelled tree. -/
private noncomputable def ofState {k : ℕ} (s : TreeState (Fin k))
    (hs : s.alive = Finset.univ) : LabelledTree k :=
  ⟨s.graph, by
    apply s.graph.induceUnivIso.isTree_iff.mp
    rw [← show (↑s.alive : Set (Fin k)) = Set.univ by rw [hs]; ext; simp]
    exact s.isTree⟩

/-- Distinct words of the right length decode to distinct labelled trees. -/
private lemma ofState_decode_injective {k : ℕ} (hk : 2 ≤ (Finset.univ : Finset (Fin k)).card)
    {w w' : List (Fin k)} (hw : w.length = (Finset.univ : Finset (Fin k)).card - 2)
    (hw' : w'.length = (Finset.univ : Finset (Fin k)).card - 2)
    (hsub : w.toFinset ⊆ Finset.univ) (hsub' : w'.toFinset ⊆ Finset.univ)
    (h : ofState (decode Finset.univ hk w hw hsub) (decode_alive _ _ _ _ _) =
      ofState (decode Finset.univ hk w' hw' hsub') (decode_alive _ _ _ _ _)) : w = w' := by
  have hst : decode Finset.univ hk w hw hsub = decode Finset.univ hk w' hw' hsub' := by
    apply TreeState.ext
    · rw [decode_alive, decode_alive]
    · exact congrArg Subtype.val h
  calc
    w = encode (decode Finset.univ hk w hw hsub) := (encode_decode _ _ _ _ _).symm
    _ = encode (decode Finset.univ hk w' hw' hsub') := by rw [hst]
    _ = w' := encode_decode _ _ _ _ _

/-- For a path on `j + 1 ≥ 2` top labels with at least one label left over, there is an injective
family of `n ^ (n - j - 2) * (j + 1)` labelled trees containing the increasing path on the labels
`n - j - 1, …, n - 1`. -/
theorem exists_injective_pathTrees {n j : ℕ} (hj : 1 ≤ j) (hjn : j + 2 ≤ n) :
    ∃ F : (Fin (n - j - 2) → Fin n) × Fin (j + 1) → LabelledTree n, Function.Injective F ∧
      ∀ z (t : ℕ) (ht : t < j),
        (F z).1.Adj ⟨n - j - 1 + t, by omega⟩ ⟨n - j - 1 + t + 1, by omega⟩ := by
  have hn : 0 < n := by omega
  have hmn : n - j - 1 < n := by omega
  have hcardU : (Finset.univ : Finset (Fin n)).card = n := by simp
  set S : Finset (Fin n) := Finset.Ici ⟨n - j - 1, hmn⟩ with hSdef
  have hmem : ∀ v : Fin n, v ∈ S ↔ n - j - 1 ≤ v.val := fun v => by
    rw [hSdef, mem_Ici_mk]
  have hScard : S.card = j + 1 := by
    rw [hSdef, card_Ici_mk]
    omega
  have hS : ∀ x, x ∉ S → ∀ y ∈ S, x < y := by
    intro x hx y hy
    rw [hmem] at hx hy
    rw [Fin.lt_def]
    omega
  have hS2 : 2 ≤ S.card := by omega
  set c := canonWord hn (n - j - 1) (j - 1) with hcdef
  have hc : ∀ v ∈ c, v ∈ S := by
    intro v hv
    have := le_of_mem_canonWord hn (by omega) hv
    rw [hmem]
    omega
  have hlenS : c.length = S.card - 2 := by
    rw [hcdef, length_canonWord, hScard]
    omega
  have hsubS : c.toFinset ⊆ S := fun v hv => hc v (List.mem_toFinset.mp hv)
  let word : (Fin (n - j - 2) → Fin n) × Fin (j + 1) → List (Fin n) :=
    fun z => List.ofFn z.1 ++ clampFin hn (n - j - 1 + z.2.val) :: c
  have hlen : ∀ z, (word z).length = (Finset.univ : Finset (Fin n)).card - 2 := by
    intro z
    have h1 := hlenS
    have h2 := hScard
    simp only [word, List.length_append, List.length_ofFn, List.length_cons, hcardU]
    omega
  have hsub : ∀ z, (word z).toFinset ⊆ Finset.univ := fun _ => Finset.subset_univ _
  have hk : 2 ≤ (Finset.univ : Finset (Fin n)).card := by omega
  refine ⟨fun z => ofState (decode Finset.univ hk (word z) (hlen z) (hsub z))
    (decode_alive _ _ _ _ _), ?_, ?_⟩
  · intro z z' h
    have hw := ofState_decode_injective hk (hlen z) (hlen z') (hsub z) (hsub z') h
    simp only [word] at hw
    obtain ⟨h1, h2⟩ := List.append_inj hw (by simp)
    have hx : z.1 = z'.1 := List.ofFn_injective h1
    have hy := congrArg Fin.val (List.cons_eq_cons.mp h2).1
    simp only [clampFin] at hy
    have := z.2.isLt
    have := z'.2.isLt
    exact Prod.ext hx (Fin.ext (by omega))
  · intro z t ht
    have hy : clampFin hn (n - j - 1 + z.2.val) ∈ S := by
      rw [hmem]
      simp only [clampFin]
      omega
    have hpath := decode_canon_adj hn (j - 1) (n - j - 1) (by omega) c hcdef hS2 hlenS hsubS
      (n - j - 1 + t) (by omega) (by omega)
    have hdec := decode_prefix_adj S hS hS2 _ hy c hc hlenS hsubS hpath (List.ofFn z.1)
      Finset.univ (Finset.subset_univ _) hk (hlen z) (hsub z)
    have h1 : clampFin hn (n - j - 1 + t) = ⟨n - j - 1 + t, by omega⟩ :=
      Fin.ext (clampFin_val hn (by omega))
    have h2 : clampFin hn (n - j - 1 + t + 1) = ⟨n - j - 1 + t + 1, by omega⟩ :=
      Fin.ext (clampFin_val hn (by omega))
    rw [h1, h2] at hdec
    exact hdec

/-- The increasing path on all labels of `Fin n`, as a labelled tree. -/
theorem exists_fullPathTree {n : ℕ} (hn : 2 ≤ n) :
    ∃ T : LabelledTree n, ∀ (t : ℕ) (ht : t + 1 < n), T.1.Adj ⟨t, by omega⟩ ⟨t + 1, ht⟩ := by
  have hn0 : 0 < n := by omega
  have hU : Finset.Ici (⟨0, hn0⟩ : Fin n) = Finset.univ := by
    ext v
    simp only [mem_Ici_mk, Finset.mem_univ, iff_true]
    omega
  have hs : 2 ≤ (Finset.Ici (⟨0, hn0⟩ : Fin n)).card := by
    rw [card_Ici_mk]
    omega
  have hlen : (canonWord hn0 0 (n - 2)).length = (Finset.Ici (⟨0, hn0⟩ : Fin n)).card - 2 := by
    rw [card_Ici_mk, length_canonWord]
    omega
  have hsub : (canonWord hn0 0 (n - 2)).toFinset ⊆ Finset.Ici ⟨0, hn0⟩ := by
    rw [hU]
    exact Finset.subset_univ _
  refine ⟨ofState (decode _ hs _ hlen hsub) (by rw [decode_alive, hU]), fun t ht => ?_⟩
  have h := decode_canon_adj hn0 (n - 2) 0 (by omega) _ rfl hs hlen hsub t (Nat.zero_le _) ht
  have h1 : clampFin hn0 t = ⟨t, by omega⟩ := Fin.ext (clampFin_val hn0 (by omega))
  have h2 : clampFin hn0 (t + 1) = ⟨t + 1, ht⟩ := Fin.ext (clampFin_val hn0 ht)
  rw [h1, h2] at h
  exact h

end BGW.Combinatorics.CayleyPairDistanceAux
