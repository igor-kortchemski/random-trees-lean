/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferForestAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferCondLawAux
import BGW.Tree.ForestCycle
import BGW.Tree.Decode
import Mathlib.Data.List.Rotate

/-!
# Packet coding of ordered black forests

Each black vertex of an alternating forest carries the packet of child degrees of its white
children. Read in black depth-first order, these packets code the forest. A right-to-left parser
inverts the coding, and its successful parses are exactly the packet words whose grandchild
counts form a forest code. Summing out the packet compositions and applying the generalized cycle
lemma to the resulting pair words gives the two-colour forest count identity.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-! ### Packets of a plane tree -/

/-- Root degree, even-depth packets and odd-depth packets of a plane tree. The packet of an
even-depth vertex lists the child degrees of its children. -/
private def packetData : BGW.PlaneTree → ℕ × List (List ℕ) × List (List ℕ) :=
  BGW.PlaneTree.fold fun rs =>
    (rs.length, (rs.map Prod.fst) :: (rs.map fun r => r.2.2).flatten,
      (rs.map fun r => r.2.1).flatten)

private theorem packetData_node (ts : List BGW.PlaneTree) :
    packetData (.node ts) = (ts.length, (ts.map fun t => (packetData t).1) ::
      (ts.map fun t => (packetData t).2.2).flatten,
        (ts.map fun t => (packetData t).2.1).flatten) := by
  simp [packetData, List.map_map, Function.comp_def]

private theorem packetData_fst (t : BGW.PlaneTree) : (packetData t).1 = t.rootDegree := by
  cases t with
  | node ts => rw [packetData_node, BGW.PlaneTree.rootDegree_node]

/-- Packets of the even-depth vertices, in depth-first order. -/
private def evenPackets (t : BGW.PlaneTree) : List (List ℕ) := (packetData t).2.1

/-- Packets of the odd-depth vertices, in depth-first order. -/
private def oddPackets (t : BGW.PlaneTree) : List (List ℕ) := (packetData t).2.2

private theorem evenPackets_node (ts : List BGW.PlaneTree) :
    evenPackets (.node ts) =
      (ts.map BGW.PlaneTree.rootDegree) :: (ts.map oddPackets).flatten := by
  rw [evenPackets, packetData_node]
  dsimp only
  rw [List.map_congr_left fun t _ => packetData_fst t]
  rfl

private theorem oddPackets_node (ts : List BGW.PlaneTree) :
    oddPackets (.node ts) = (ts.map evenPackets).flatten := by
  rw [oddPackets, packetData_node]
  rfl

/-- Packets of an ordered forest of black-rooted trees. -/
private def forestPackets (ts : List BGW.PlaneTree) : List (List ℕ) :=
  (ts.map evenPackets).flatten

private theorem forestPackets_nil : forestPackets [] = [] := rfl

private theorem forestPackets_cons (t : BGW.PlaneTree) (ts : List BGW.PlaneTree) :
    forestPackets (t :: ts) = evenPackets t ++ forestPackets ts := rfl

private theorem forestPackets_append (ts ss : List BGW.PlaneTree) :
    forestPackets (ts ++ ss) = forestPackets ts ++ forestPackets ss := by
  simp [forestPackets]

private theorem oddPackets_eq (u : BGW.PlaneTree) :
    oddPackets u = forestPackets u.children := by
  cases u with
  | node vs => rw [oddPackets_node, BGW.PlaneTree.children_node]; rfl

private theorem flatten_oddPackets (us : List BGW.PlaneTree) :
    (us.map oddPackets).flatten = forestPackets (us.map BGW.PlaneTree.children).flatten := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.map_cons, List.flatten_cons,
      forestPackets_append, oddPackets_eq]

/-! ### The right-to-left parser -/

/-- Group consecutive trees into white blocks of prescribed sizes. -/
private def groupBlocks : List ℕ → List BGW.PlaneTree → List BGW.PlaneTree
  | [], _ => []
  | k :: ks, gs => .node (gs.take k) :: groupBlocks ks (gs.drop k)

private theorem groupBlocks_children (us : List BGW.PlaneTree) :
    groupBlocks (us.map BGW.PlaneTree.rootDegree) (us.map BGW.PlaneTree.children).flatten =
      us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u with
    | node vs =>
      simp [groupBlocks, BGW.PlaneTree.rootDegree, ih]

private theorem groupBlocks_rootDegree (ks : List ℕ) (gs : List BGW.PlaneTree)
    (h : ks.sum ≤ gs.length) :
    (groupBlocks ks gs).map BGW.PlaneTree.rootDegree = ks := by
  induction ks generalizing gs with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.sum_cons] at h
    simp only [groupBlocks, List.map_cons, BGW.PlaneTree.rootDegree_node, List.length_take]
    rw [ih (gs.drop k) (by rw [List.length_drop]; omega), Nat.min_eq_left (by omega)]

private theorem groupBlocks_flatten (ks : List ℕ) (gs : List BGW.PlaneTree)
    (h : ks.sum = gs.length) :
    ((groupBlocks ks gs).map BGW.PlaneTree.children).flatten = gs := by
  induction ks generalizing gs with
  | nil =>
    have : gs = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst this
    rfl
  | cons k ks ih =>
    simp only [List.sum_cons] at h
    simp only [groupBlocks, List.map_cons, BGW.PlaneTree.children_node, List.flatten_cons]
    rw [ih (gs.drop k) (by rw [List.length_drop]; omega), List.take_append_drop]

/-- Read packets from right to left. A packet with total `d` takes the first `d` trees already
built, groups them into its white blocks, and puts the new black root in front. -/
private def ofPackets? : List (List ℕ) → Option (List BGW.PlaneTree)
  | [] => some []
  | ks :: ps => (ofPackets? ps).bind fun ts =>
      if ks.sum ≤ ts.length then
        some (.node (groupBlocks ks (ts.take ks.sum)) :: ts.drop ks.sum)
      else none

private theorem ofPackets?_forest_prefix (ts : List BGW.PlaneTree)
    (h : ∀ t ∈ ts, ∀ ps, ofPackets? (evenPackets t ++ ps) = (ofPackets? ps).map (t :: ·)) :
    ∀ ps, ofPackets? (forestPackets ts ++ ps) = (ofPackets? ps).map (ts ++ ·) := by
  induction ts with
  | nil => intro ps; simp [forestPackets_nil]
  | cons t ts ih =>
    intro ps
    rw [forestPackets_cons, List.append_assoc, h t List.mem_cons_self,
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) ps, Option.map_map]
    rfl

private theorem ofPackets?_tree_prefix (t : BGW.PlaneTree) :
    (∀ ps, ofPackets? (evenPackets t ++ ps) = (ofPackets? ps).map (t :: ·)) ∧
      ∀ u ∈ t.children, ∀ ps,
        ofPackets? (evenPackets u ++ ps) = (ofPackets? ps).map (u :: ·) := by
  induction t with
  | node us ih =>
    rw [BGW.PlaneTree.children_node]
    refine ⟨fun ps => ?_, fun u hu => (ih u hu).1⟩
    have hG : ∀ v ∈ (us.map BGW.PlaneTree.children).flatten, ∀ ps,
        ofPackets? (evenPackets v ++ ps) = (ofPackets? ps).map (v :: ·) := by
      intro v hv
      obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      exact (ih u hu).2 v hvl
    have hsum : (us.map BGW.PlaneTree.rootDegree).sum =
        ((us.map BGW.PlaneTree.children).flatten).length := by
      rw [List.length_flatten, List.map_map]
      rfl
    rw [evenPackets_node, List.cons_append, flatten_oddPackets]
    simp only [ofPackets?]
    rw [ofPackets?_forest_prefix _ hG ps]
    cases ofPackets? ps with
    | none => rfl
    | some ss =>
      simp only [Option.map, Option.bind]
      rw [hsum, ite_eq_left (by simp), List.take_left, List.drop_left, groupBlocks_children]

private theorem ofPackets?_forestPackets (ts : List BGW.PlaneTree) :
    ofPackets? (forestPackets ts) = some ts := by
  have := ofPackets?_forest_prefix ts (fun t _ => (ofPackets?_tree_prefix t).1) []
  simpa [ofPackets?] using this

private theorem forestPackets_of_ofPackets? {ps : List (List ℕ)} {ts : List BGW.PlaneTree}
    (h : ofPackets? ps = some ts) : forestPackets ts = ps := by
  induction ps generalizing ts with
  | nil =>
    simp only [ofPackets?, Option.some.injEq] at h
    subst h
    rfl
  | cons ks ps ih =>
    simp only [ofPackets?, Option.bind_eq_some_iff] at h
    obtain ⟨ss, hss, h⟩ := h
    split at h
    next hk =>
      simp only [Option.some.injEq] at h
      subst h
      have hG : ks.sum = (ss.take ks.sum).length := by
        rw [List.length_take, Nat.min_eq_left hk]
      rw [forestPackets_cons, evenPackets_node, groupBlocks_rootDegree _ _ hG.le,
        flatten_oddPackets, groupBlocks_flatten _ _ hG, List.cons_append,
        ← forestPackets_append, List.take_append_drop, ih hss]
    next => simp at h

private theorem forestPackets_injective : Function.Injective forestPackets := by
  intro ts ss h
  have := congrArg ofPackets? h
  rwa [ofPackets?_forestPackets, ofPackets?_forestPackets, Option.some.injEq] at this

/-- The parser and the one-type degree parser build forests with the same number of trees. -/
private theorem map_length_ofPackets? (ps : List (List ℕ)) :
    (ofPackets? ps).map List.length =
      (BGW.PlaneForest.ofDegrees? (ps.map List.sum)).map List.length := by
  induction ps with
  | nil => rfl
  | cons ks ps ih =>
    rw [List.map_cons, BGW.PlaneForest.ofDegrees?_cons]
    simp only [ofPackets?]
    cases h1 : ofPackets? ps with
    | none =>
      rw [h1] at ih
      cases h2 : BGW.PlaneForest.ofDegrees? (ps.map List.sum) with
      | none => rfl
      | some rs => rw [h2] at ih; simp at ih
    | some ts =>
      rw [h1] at ih
      cases h2 : BGW.PlaneForest.ofDegrees? (ps.map List.sum) with
      | none => rw [h2] at ih; simp at ih
      | some rs =>
        rw [h2] at ih
        have hl : ts.length = rs.length := by simpa using ih
        simp only [Option.bind]
        by_cases hk : ks.sum ≤ ts.length
        · rw [ite_eq_left hk, ite_eq_left (hl ▸ hk)]
          simp [hl]
        · rw [ite_eq_right hk, ite_eq_right (hl ▸ hk)]

/-- Number of white children and number of black grandchildren recorded by a packet. -/
private def packetPair (ks : List ℕ) : ℕ × ℕ := (ks.length, ks.sum)

/-- Łukasiewicz step of the black generation carried by a pair. -/
private def pairCode (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - 1

private theorem isForestCode_iff_ofPackets? {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ps : List (List ℕ)) :
    IsForestCode ℓ ((ps.map packetPair).map pairCode) ↔
      ∃ ts, ofPackets? ps = some ts ∧ ts.length = ℓ := by
  have hcode : ∀ rs : List BGW.PlaneTree,
      BGW.PlaneForest.increments rs = (ps.map packetPair).map pairCode ↔
        BGW.PlaneForest.ofDegrees? (ps.map List.sum) = some rs := by
    intro rs
    have hinj : Function.Injective fun d : ℕ => (d : ℤ) - 1 := fun a b hab => by
      simpa using hab
    have hi : BGW.PlaneForest.increments rs =
        (BGW.PlaneForest.degrees rs).map fun d : ℕ => (d : ℤ) - 1 := by
      simp [BGW.PlaneForest.increments, BGW.PlaneForest.degrees, List.map_flatten,
        List.map_map, Function.comp_def]
      rfl
    have hp : (ps.map packetPair).map pairCode =
        (ps.map List.sum).map fun d : ℕ => (d : ℤ) - 1 := by
      simp only [List.map_map]
      rfl
    rw [BGW.PlaneForest.ofDegrees?_eq_some_iff, hi, hp]
    exact (List.map_injective_iff.mpr hinj).eq_iff
  rw [BGW.PlaneForest.isForestCode_iff_existsUnique hℓ]
  have hlen := map_length_ofPackets? ps
  constructor
  · rintro ⟨rs, ⟨hrl, hrs⟩, -⟩
    rw [(hcode rs).mp hrs] at hlen
    cases h : ofPackets? ps with
    | none => rw [h] at hlen; simp at hlen
    | some ts =>
      rw [h] at hlen
      exact ⟨ts, rfl, by simpa [hrl] using hlen⟩
  · rintro ⟨ts, hts, htl⟩
    rw [hts] at hlen
    cases h : BGW.PlaneForest.ofDegrees? (ps.map List.sum) with
    | none => rw [h] at hlen; simp at hlen
    | some rs =>
      rw [h] at hlen
      have hl : ts.length = rs.length := by simpa using hlen
      refine ⟨rs, ⟨by omega, (hcode rs).mpr h⟩, ?_⟩
      rintro rs' ⟨-, hrs'⟩
      rw [(hcode rs').mp hrs'] at h
      exact Option.some_injective _ h

/-! ### Weights and counts through packets -/

/-- Weight of one packet: the black atom at its length and the white atoms at its entries. -/
private def packetWeight (w : VertexType → ℕ → ℝ≥0) (ks : List ℕ) : ℝ≥0 :=
  w .even ks.length * (ks.map (w .odd)).prod

private theorem parityWeights_packets (w : VertexType → ℕ → ℝ≥0) (t : BGW.PlaneTree) :
    (parityWeights (w .even) (w .odd) t).1 = ((evenPackets t).map (packetWeight w)).prod ∧
      (parityWeights (w .even) (w .odd) t).2 =
        w .odd t.rootDegree * ((oddPackets t).map (packetWeight w)).prod := by
  induction t with
  | node ts ih =>
    have h2 : (ts.map fun t => (parityWeights (w .even) (w .odd) t).2) =
        ts.map fun t => w .odd t.rootDegree * ((oddPackets t).map (packetWeight w)).prod :=
      List.map_congr_left fun t ht => (ih t ht).2
    have h1 : (ts.map fun t => (parityWeights (w .even) (w .odd) t).1) =
        ts.map fun t => ((evenPackets t).map (packetWeight w)).prod :=
      List.map_congr_left fun t ht => (ih t ht).1
    constructor
    · rw [parityWeights_even_node, h2, evenPackets_node]
      simp only [packetWeight, List.map_cons, List.prod_cons, List.map_flatten,
        List.prod_flatten, List.length_map, List.map_map, Function.comp_def, List.prod_map_mul]
      ac_rfl
    · rw [parityWeights_odd_node, h1, oddPackets_node, BGW.PlaneTree.rootDegree_node]
      simp only [List.map_flatten, List.prod_flatten, List.map_map, Function.comp_def]

private theorem parityDegrees_packets (t : BGW.PlaneTree) :
    (evenPackets t).map List.length = (parityDegrees t).1 ∧
      (oddPackets t).map List.length = (parityDegrees t).2 := by
  induction t with
  | node ts ih =>
    have h2 : (ts.map fun t => (oddPackets t).map List.length) =
        ts.map fun t => (parityDegrees t).2 :=
      List.map_congr_left fun t ht => (ih t ht).2
    have h1 : (ts.map fun t => (evenPackets t).map List.length) =
        ts.map fun t => (parityDegrees t).1 :=
      List.map_congr_left fun t ht => (ih t ht).1
    constructor
    · simp only [evenPackets_node, parityDegrees_node, List.map_cons, List.length_map,
        List.map_flatten, List.map_map, Function.comp_def, h2]
    · simp only [oddPackets_node, parityDegrees_node, List.map_flatten, List.map_map,
        Function.comp_def, h1]

private theorem count_even_packets (t : BGW.PlaneTree) :
    count ⟨t, .even⟩ .even = (evenPackets t).length := by
  rw [count_mk_even_even, ← (parityDegrees_packets t).1, List.length_map]

private theorem count_odd_packets (t : BGW.PlaneTree) :
    count ⟨t, .even⟩ .odd = ((evenPackets t).map List.length).sum := by
  rw [count_mk_even_odd, (parityDegrees_packets t).1, (parityDegrees_sums t).1]

private theorem twoTypeWeight_packets (w : VertexType → ℕ → ℝ≥0) (t : BGW.PlaneTree) :
    twoTypeWeight w ⟨t, .even⟩ = ((evenPackets t).map (packetWeight w)).prod :=
  (parityWeights_packets w t).1

private theorem mkEven_forest (w : VertexType → ℕ → ℝ≥0) (ts : List BGW.PlaneTree) :
    ((ts.map fun t => (⟨t, .even⟩ : TwoTypeTree)).map fun g => count g .even).sum =
        (forestPackets ts).length ∧
      ((ts.map fun t => (⟨t, .even⟩ : TwoTypeTree)).map fun g => count g .odd).sum =
        ((forestPackets ts).map List.length).sum ∧
      ((ts.map fun t => (⟨t, .even⟩ : TwoTypeTree)).map (twoTypeWeight w)).prod =
        ((forestPackets ts).map (packetWeight w)).prod := by
  induction ts with
  | nil => simp [forestPackets_nil]
  | cons t ts ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.map_cons, List.sum_cons, List.prod_cons, forestPackets_cons,
      List.length_append, List.map_append, List.sum_append, List.prod_append, h1, h2, h3,
      count_even_packets, count_odd_packets, twoTypeWeight_packets, and_self]

/-! ### Generic sums over lists -/

private theorem pk_tsum_indicator_comp {X Y : Type*} (κ : X → Y) (hκ : Function.Injective κ)
    (S : Set Y) (hS : ∀ y ∈ S, ∃ x, κ x = y) (g : Y → ℝ≥0∞) :
    ∑' y, S.indicator g y = ∑' x, S.indicator g (κ x) := by
  have hsupp : Function.support (S.indicator g) ⊆ Set.range κ := by
    intro y hy
    by_cases hyS : y ∈ S
    · obtain ⟨x, rfl⟩ := hS y hyS
      exact ⟨x, rfl⟩
    · exact absurd (Set.indicator_of_notMem hyS g) hy
  exact (hκ.tsum_eq hsupp).symm

private theorem pk_coe_prod_map {α : Type*} (f : α → ℝ≥0) (l : List α) :
    (((l.map f).prod : ℝ≥0) : ℝ≥0∞) = (l.map fun a => (f a : ℝ≥0∞)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Summing a product weight over the lists with a prescribed image word factorizes. -/
private theorem tsum_map_fiber_prod {α β : Type*} (g : α → β) (f : α → ℝ≥0∞) :
    ∀ y : List β, ∑' l : List α, {l : List α | l.map g = y}.indicator
        (fun l => (l.map f).prod) l =
      (y.map fun b => ∑' a, {a | g a = b}.indicator f a).prod
  | [] => by
      rw [pk_tsum_indicator_comp (fun _ : Unit => ([] : List α)) (fun _ _ _ => rfl)
        {l : List α | l.map g = []} (fun l hl => ⟨(), (List.map_eq_nil_iff.mp hl).symm⟩),
        tsum_fintype]
      simp
  | b :: y => by
      rw [pk_tsum_indicator_comp (fun x : α × List α => x.1 :: x.2)
        (fun x z h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)
        {l : List α | l.map g = b :: y} (fun l hl => by
          obtain ⟨a, l', rfl, -⟩ := List.map_eq_cons_iff.mp hl
          exact ⟨(a, l'), rfl⟩), ENNReal.tsum_prod', List.map_cons, List.prod_cons,
        ← tsum_map_fiber_prod g f y, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun a => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun l => ?_
      by_cases ha : g a = b <;> by_cases hl : l.map g = y <;>
        simp [Set.indicator, ha, hl]

private theorem pk_tsum_indicator_const_ncard {S : Set ℕ} (hS : S.Finite) (c : ℝ≥0∞) :
    ∑' i, S.indicator (fun _ => c) i = (S.ncard : ℝ≥0∞) * c := by
  rw [tsum_eq_sum (s := hS.toFinset) (fun i hi =>
      Set.indicator_of_notMem (fun h => hi (hS.mem_toFinset.mpr h)) _),
    Finset.sum_congr rfl (fun i hi => Set.indicator_of_mem (hS.mem_toFinset.mp hi) _),
    Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card S hS]

private theorem pk_rotate_rotate_eq_self {α : Type*} (l : List α) {a b : ℕ}
    (h : (a + b) % l.length = 0) : (l.rotate a).rotate b = l := by
  rw [List.rotate_rotate, ← List.rotate_mod, h, List.rotate_zero]

private theorem pk_mod_complement_add {n i : ℕ} (hi : i < n) : ((n - i) % n + i) % n = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · have h1 : (n - i) % n = n - i := Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - i + i = n by omega, Nat.mod_self]

/-- **Cycle lemma, weighted form, for coded words.** On a rotation-invariant set of words of
length `n` whose codes have steps at least `-1` and sum `-ℓ`, the words whose code is a forest
code carry the fraction `ℓ / n` of any rotation-invariant weight. -/
private theorem pk_cycle {α : Type*} (code : α → ℤ) (hcode : ∀ a, -1 ≤ code a)
    (S : Set (List α)) (n ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hS : ∀ y ∈ S, y.length = n ∧ (y.map code).sum = -(ℓ : ℤ))
    (hrot : ∀ y ∈ S, ∀ i, y.rotate i ∈ S)
    (F : List α → ℝ≥0∞) (hF : ∀ y i, F (y.rotate i) = F y) :
    (n : ℝ≥0∞) * ∑' y, {y | y ∈ S ∧ IsForestCode ℓ (y.map code)}.indicator F y =
      ℓ * ∑' y, S.indicator F y := by
  set FC : Set (List α) := {y | y ∈ S ∧ IsForestCode ℓ (y.map code)} with hFC
  set Q : Set (List α × ℕ) :=
    {q | q.1 ∈ S ∧ q.2 < n ∧ IsForestCode ℓ ((q.1.map code).rotate q.2)} with hQ
  have ha : ∑' q, Q.indicator (fun q => F q.1) q = (ℓ : ℝ≥0∞) * ∑' y, S.indicator F y := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ S
    · have hlen : (y.map code).length = n := by rw [List.length_map]; exact (hS y hy).1
      have hpt : ∀ i, Q.indicator (fun q => F q.1) (y, i) =
          {i : ℕ | i < (y.map code).length ∧
            IsForestCode ℓ ((y.map code).rotate i)}.indicator (fun _ => F y) i := by
        intro i
        by_cases hi : i < (y.map code).length ∧ IsForestCode ℓ ((y.map code).rotate i)
        · rw [Set.indicator_of_mem (show (y, i) ∈ Q from ⟨hy, hlen ▸ hi.1, hi.2⟩),
            Set.indicator_of_mem (show i ∈ {i : ℕ | i < (y.map code).length ∧
              IsForestCode ℓ ((y.map code).rotate i)} from hi)]
        · rw [Set.indicator_of_notMem (show (y, i) ∉ Q from fun h =>
              hi ⟨hlen ▸ h.2.1, h.2.2⟩),
            Set.indicator_of_notMem (show i ∉ {i : ℕ | i < (y.map code).length ∧
              IsForestCode ℓ ((y.map code).rotate i)} from hi)]
      simp_rw [hpt]
      have hfin : {i : ℕ | i < (y.map code).length ∧
          IsForestCode ℓ ((y.map code).rotate i)}.Finite :=
        (Set.finite_Iio _).subset fun i hi => hi.1
      rw [pk_tsum_indicator_const_ncard hfin,
        ncard_rotate_isForestCode (fun a ha => by
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
          exact hcode x) hℓ (hS y hy).2,
        Set.indicator_of_mem hy]
    · have : ∀ i : ℕ, Q.indicator (fun q => F q.1) (y, i) = 0 := fun i =>
        Set.indicator_of_notMem (fun h => hy h.1) _
      simp [this, Set.indicator_of_notMem hy]
  have hb : ∑' q, Q.indicator (fun q => F q.1) q = (n : ℝ≥0∞) * ∑' z, FC.indicator F z := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    have hfib : ∀ i : ℕ, ∑' y, Q.indicator (fun q => F q.1) (y, i) =
        if i < n then ∑' z, FC.indicator F z else 0 := by
      intro i
      by_cases hi : i < n
      · rw [ite_eq_left hi]
        have hg : Function.Injective (fun z : List α => z.rotate ((n - i) % n)) :=
          List.rotate_injective _
        have hrange : Function.support (fun y => Q.indicator (fun q => F q.1) (y, i)) ⊆
            Set.range (fun z : List α => z.rotate ((n - i) % n)) := by
          intro y hy
          by_contra hr
          apply hy
          refine Set.indicator_of_notMem (fun hq => hr ⟨y.rotate i, ?_⟩) _
          have hlen : y.length = n := (hS y hq.1).1
          exact pk_rotate_rotate_eq_self y
            (by rw [hlen, add_comm]; exact pk_mod_complement_add hi)
        rw [← hg.tsum_eq hrange]
        refine tsum_congr fun z => ?_
        by_cases hz : z ∈ FC
        · have hzlen : z.length = n := (hS z hz.1).1
          have hmem : (z.rotate ((n - i) % n), i) ∈ Q := by
            refine ⟨hrot z hz.1 _, hi, ?_⟩
            show IsForestCode ℓ (((z.rotate ((n - i) % n)).map code).rotate i)
            rw [← List.map_rotate, pk_rotate_rotate_eq_self z
              (by rw [hzlen]; exact pk_mod_complement_add hi)]
            exact hz.2
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hz]
          exact hF z _
        · have hmem : (z.rotate ((n - i) % n), i) ∉ Q := by
            rintro ⟨hS', -, hfc⟩
            have hlen : z.length = n := by
              have := (hS _ hS').1
              rwa [List.length_rotate] at this
            have hzz : (z.rotate ((n - i) % n)).rotate i = z :=
              pk_rotate_rotate_eq_self z (by rw [hlen]; exact pk_mod_complement_add hi)
            apply hz
            refine ⟨?_, ?_⟩
            · have := hrot _ hS' i
              rwa [hzz] at this
            · rw [← List.map_rotate, hzz] at hfc
              exact hfc
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hz]
      · rw [ite_eq_right hi]
        exact (tsum_congr fun y => Set.indicator_of_notMem (fun h => hi h.2.1) _).trans
          tsum_zero
    simp_rw [hfib]
    rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by
        rw [ite_eq_right (by simpa using hi)]),
      Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [← hb, ha]

/-! ### From forests to pair words -/

/-- Pair words of forest type with `N` black and `A` white vertices. -/
private def pairWordSet (b N A : ℕ) : Set (List (ℕ × ℕ)) :=
  {y | IsForestCode b (y.map pairCode) ∧ y.length = N ∧ (y.map Prod.fst).sum = A}

/-- Plane forests with `b` trees and colour counts `(N,A)` read through their packets. -/
private def planeForestSet (b N A : ℕ) : Set (List BGW.PlaneTree) :=
  {ts | ts.length = b ∧ ((forestPackets ts).map packetPair).length = N ∧
    (((forestPackets ts).map packetPair).map Prod.fst).sum = A}

private theorem orderedBlackForestNormalizer_eq_tsum_plane (w : VertexType → ℕ → ℝ≥0)
    (b N A : ℕ) :
    (orderedBlackForestNormalizer w b N A : ℝ≥0∞) =
      ∑' ts : List BGW.PlaneTree, (planeForestSet b N A).indicator
        (fun ts => (((forestPackets ts).map (packetWeight w)).prod : ℝ≥0∞)) ts := by
  have hinj : Function.Injective
      (fun ts : List BGW.PlaneTree => ts.map fun t => (⟨t, .even⟩ : TwoTypeTree)) :=
    List.map_injective_iff.mpr fun s t h => congrArg TwoTypeTree.tree h
  rw [← tsum_forestList, pk_tsum_indicator_comp _ hinj _ ?_]
  · refine tsum_congr fun ts => ?_
    obtain ⟨h1, h2, h3⟩ := mkEven_forest w ts
    have hfst : ((forestPackets ts).map packetPair).map Prod.fst =
        (forestPackets ts).map List.length := by
      rw [List.map_map]
      rfl
    by_cases h : ts.length = b ∧ (forestPackets ts).length = N ∧
        ((forestPackets ts).map List.length).sum = A
    · rw [Set.indicator_of_mem (show (ts.map fun t => (⟨t, .even⟩ : TwoTypeTree)) ∈
          {L : List TwoTypeTree | L.length = b ∧ GraftListValid N A L} from
          ⟨by rw [List.length_map]; exact h.1, fun g hg => by
            obtain ⟨t, -, rfl⟩ := List.mem_map.mp hg
            rfl, h1.trans h.2.1, h2.trans h.2.2⟩),
        Set.indicator_of_mem (show ts ∈ planeForestSet b N A from
          ⟨h.1, by rw [List.length_map]; exact h.2.1, by rw [hfst]; exact h.2.2⟩), h3]
    · rw [Set.indicator_of_notMem (show (ts.map fun t => (⟨t, .even⟩ : TwoTypeTree)) ∉
          {L : List TwoTypeTree | L.length = b ∧ GraftListValid N A L} from fun hL =>
          h ⟨by simpa using hL.1, h1.symm.trans hL.2.2.1, h2.symm.trans hL.2.2.2⟩),
        Set.indicator_of_notMem (show ts ∉ planeForestSet b N A from fun hT =>
          h ⟨hT.1, by simpa using hT.2.1, by rw [← hfst]; exact hT.2.2⟩)]
  · rintro L ⟨-, hroot, -, -⟩
    refine ⟨L.map TwoTypeTree.tree, ?_⟩
    show (L.map TwoTypeTree.tree).map (fun t => (⟨t, .even⟩ : TwoTypeTree)) = L
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    exact List.map_congr_left fun g hg => TwoTypeTree.ext rfl (hroot g hg).symm

private theorem tsum_plane_eq_tsum_packets (w : VertexType → ℕ → ℝ≥0) (b N A : ℕ)
    (hb : 1 ≤ b) :
    ∑' ts : List BGW.PlaneTree, (planeForestSet b N A).indicator
        (fun ts => (((forestPackets ts).map (packetWeight w)).prod : ℝ≥0∞)) ts =
      ∑' ps : List (List ℕ), {ps : List (List ℕ) |
        ps.map packetPair ∈ pairWordSet b N A}.indicator
        (fun ps => ((ps.map (packetWeight w)).prod : ℝ≥0∞)) ps := by
  rw [pk_tsum_indicator_comp forestPackets forestPackets_injective _ ?_]
  · refine tsum_congr fun ts => ?_
    have hiff : IsForestCode b (((forestPackets ts).map packetPair).map pairCode) ↔
        ts.length = b := by
      rw [isForestCode_iff_ofPackets? hb, ofPackets?_forestPackets]
      constructor
      · rintro ⟨ts', h, hl⟩
        rw [Option.some.injEq] at h
        rw [h]
        exact hl
      · intro h
        exact ⟨ts, rfl, h⟩
    by_cases h : ts ∈ planeForestSet b N A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show forestPackets ts ∈
          {ps : List (List ℕ) | ps.map packetPair ∈ pairWordSet b N A} from
          ⟨hiff.mpr h.1, h.2⟩)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show forestPackets ts ∉
          {ps : List (List ℕ) | ps.map packetPair ∈ pairWordSet b N A} from
          fun h' => h ⟨hiff.mp h'.1, h'.2⟩)]
  · rintro ps ⟨hfc, -, -⟩
    obtain ⟨ts, hts, -⟩ := (isForestCode_iff_ofPackets? hb ps).mp hfc
    exact ⟨ts, forestPackets_of_ofPackets? hts⟩

private theorem tsum_packet_fiber (w : VertexType → ℕ → ℝ≥0) (p : ℕ × ℕ) :
    ∑' ks : List ℕ, {ks | packetPair ks = p}.indicator
        (fun ks => (packetWeight w ks : ℝ≥0∞)) ks =
      (twoCoordinateStepWeight w p : ℝ≥0∞) := by
  obtain ⟨h, j⟩ := p
  have hpt : ∀ ks : List ℕ, {ks | packetPair ks = (h, j)}.indicator
      (fun ks => (packetWeight w ks : ℝ≥0∞)) ks =
      (w .even h : ℝ≥0∞) * {ks : List ℕ | ks.length = h ∧ ks.sum = j}.indicator
        (fun ks => ((ks.map (w .odd)).prod : ℝ≥0∞)) ks := by
    intro ks
    by_cases hk : ks.length = h ∧ ks.sum = j
    · rw [Set.indicator_of_mem (show ks ∈ {ks | packetPair ks = (h, j)} by
          simp [packetPair, hk.1, hk.2]),
        Set.indicator_of_mem (show ks ∈ {ks : List ℕ | ks.length = h ∧ ks.sum = j} from hk),
        packetWeight, ENNReal.coe_mul, hk.1]
    · rw [Set.indicator_of_notMem (show ks ∉ {ks | packetPair ks = (h, j)} by
          simpa [packetPair] using hk),
        Set.indicator_of_notMem (show ks ∉ {ks : List ℕ | ks.length = h ∧ ks.sum = j} from hk),
        mul_zero]
  rw [tsum_congr hpt, ENNReal.tsum_mul_left, tsum_bridgeList, twoCoordinateStepWeight,
    ENNReal.coe_mul]

private theorem tsum_packets_eq_tsum_pairs (w : VertexType → ℕ → ℝ≥0)
    (Y : Set (List (ℕ × ℕ))) :
    ∑' ps : List (List ℕ), {ps : List (List ℕ) | ps.map packetPair ∈ Y}.indicator
        (fun ps => ((ps.map (packetWeight w)).prod : ℝ≥0∞)) ps =
      ∑' y, Y.indicator
        (fun y => (y.map fun p => (twoCoordinateStepWeight w p : ℝ≥0∞)).prod) y := by
  have hpt : ∀ ps : List (List ℕ), {ps : List (List ℕ) | ps.map packetPair ∈ Y}.indicator
      (fun ps => ((ps.map (packetWeight w)).prod : ℝ≥0∞)) ps =
      ∑' y, Y.indicator (fun y => {ps : List (List ℕ) | ps.map packetPair = y}.indicator
        (fun ps => (ps.map fun ks => (packetWeight w ks : ℝ≥0∞)).prod) ps) y := by
    intro ps
    rw [tsum_eq_single (ps.map packetPair)]
    · by_cases h : ps.map packetPair ∈ Y
      · have h' : ps ∈ {ps' : List (List ℕ) | ps'.map packetPair = ps.map packetPair} := rfl
        simp only [Set.indicator_of_mem (show ps ∈ {ps : List (List ℕ) |
          ps.map packetPair ∈ Y} from h), Set.indicator_of_mem h, Set.indicator_of_mem h',
          pk_coe_prod_map]
      · simp only [Set.indicator_of_notMem (show ps ∉ {ps : List (List ℕ) |
          ps.map packetPair ∈ Y} from h), Set.indicator_of_notMem h]
    · intro y hy
      by_cases hyY : y ∈ Y
      · have h' : ps ∉ {ps' : List (List ℕ) | ps'.map packetPair = y} := fun h => hy h.symm
        simp only [Set.indicator_of_mem hyY, Set.indicator_of_notMem h']
      · simp only [Set.indicator_of_notMem hyY]
  rw [tsum_congr hpt, ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ Y
  · simp only [Set.indicator_of_mem hy]
    rw [tsum_map_fiber_prod packetPair (fun ks => (packetWeight w ks : ℝ≥0∞)) y]
    congr 1
    exact List.map_congr_left fun p _ => tsum_packet_fiber w p
  · simp only [Set.indicator_of_notMem hy, tsum_zero]

/-- Pair words with prescribed length and coordinate sums. -/
private def allPairWordSet (n a b : ℕ) : Set (List (ℕ × ℕ)) :=
  {y | y.length = n ∧ (y.map Prod.fst).sum = a ∧ (y.map Prod.snd).sum = b}

private theorem twoCoordinateNormalizer_eq_tsum (w : VertexType → ℕ → ℝ≥0) (n a b : ℕ) :
    (twoCoordinateNormalizer w n a b : ℝ≥0∞) =
      ∑' y : List (ℕ × ℕ), (allPairWordSet n a b).indicator
        (fun y => (y.map fun p => (twoCoordinateStepWeight w p : ℝ≥0∞)).prod) y := by
  have hinj : Function.Injective (fun p : TwoCoordinateBridge n a b => List.ofFn p.1) :=
    fun p q h => Subtype.ext (List.ofFn_injective h)
  rw [tsum_indicator_eq_tsum _ hinj _ ?_ ?_, tsum_fintype, twoCoordinateNormalizer,
    ENNReal.ofNNReal_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp [List.map_ofFn, List.prod_ofFn, twoCoordinateWeight, Function.comp_def]
  · rintro y ⟨rfl, ha, hb⟩
    refine ⟨⟨fun i => y[i.1], ?_, ?_⟩, List.ofFn_getElem⟩
    · rw [← ha, ← List.sum_ofFn, List.ofFn_getElem_eq_map y Prod.fst]
    · rw [← hb, ← List.sum_ofFn, List.ofFn_getElem_eq_map y Prod.snd]
  · intro p
    refine ⟨List.length_ofFn, ?_, ?_⟩
    · rw [List.map_ofFn, List.sum_ofFn]
      exact p.2.1
    · rw [List.map_ofFn, List.sum_ofFn]
      exact p.2.2

private theorem sum_map_pairCode (y : List (ℕ × ℕ)) :
    (y.map pairCode).sum = ((y.map Prod.snd).sum : ℤ) - y.length := by
  induction y with
  | nil => simp
  | cons p y ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, pairCode]
    push_cast
    ring

private theorem natCast_mul_orderedBlackForestNormalizer (w : VertexType → ℕ → ℝ≥0)
    (b N A : ℕ) (hb : 0 < b) (hbN : b ≤ N) :
    (N : ℝ≥0∞) * orderedBlackForestNormalizer w b N A =
      b * twoCoordinateNormalizer w N A (N - b) := by
  have hset : {y | y ∈ allPairWordSet N A (N - b) ∧ IsForestCode b (y.map pairCode)} =
      pairWordSet b N A := by
    ext y
    constructor
    · rintro ⟨⟨hl, ha, -⟩, hfc⟩
      exact ⟨hfc, hl, ha⟩
    · rintro ⟨hfc, hl, ha⟩
      refine ⟨⟨hl, ha, ?_⟩, hfc⟩
      have h1 := hfc.2.1
      have h2 := sum_map_pairCode y
      omega
  have hcyc := pk_cycle pairCode (fun p => by unfold pairCode; omega)
    (allPairWordSet N A (N - b)) N b hb
    (fun y hy => ⟨hy.1, by
      have h2 := sum_map_pairCode y
      have h3 := hy.2.2
      have h4 := hy.1
      omega⟩)
    (fun y hy i => ⟨by rw [List.length_rotate]; exact hy.1,
      by rw [List.map_rotate, (List.rotate_perm _ _).sum_eq]; exact hy.2.1,
      by rw [List.map_rotate, (List.rotate_perm _ _).sum_eq]; exact hy.2.2⟩)
    (fun y => (y.map fun p => (twoCoordinateStepWeight w p : ℝ≥0∞)).prod)
    (fun y i => by
      simp only [List.map_rotate]
      exact (List.rotate_perm _ _).prod_eq)
  rw [hset] at hcyc
  rw [orderedBlackForestNormalizer_eq_tsum_plane, tsum_plane_eq_tsum_packets w b N A hb,
    tsum_packets_eq_tsum_pairs, twoCoordinateNormalizer_eq_tsum]
  exact hcyc

/-- The two-type black-forest count identity with the number of components at most the black
total. The zero-component formula is handled by the empty forest. -/
theorem orderedBlackForestNormalizer_eq (w : VertexType → ℕ → ℝ≥0)
    (b N A : ℕ) (hb : 0 < b) (hbN : b ≤ N) :
    (orderedBlackForestNormalizer w b N A : ℝ) =
      (b : ℝ) / N *
        BGW.Probability.WeightedBridge.normalizer (w .even) N A *
        BGW.Probability.WeightedBridge.normalizer (w .odd) A (N - b) := by
  have key := natCast_mul_orderedBlackForestNormalizer w b N A hb hbN
  rw [twoCoordinateNormalizer_eq_mul] at key
  have key' : ((N : ℝ≥0) * orderedBlackForestNormalizer w b N A : ℝ≥0) =
      (b : ℝ≥0) * (BGW.Probability.WeightedBridge.normalizer (w .even) N A *
        BGW.Probability.WeightedBridge.normalizer (w .odd) A (N - b)) := by
    apply ENNReal.coe_injective
    exact_mod_cast key
  have hR := congrArg (fun x : ℝ≥0 => (x : ℝ)) key'
  push_cast at hR
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hN.ne']
  linear_combination hR

end BGW.Multitype.TwoType
