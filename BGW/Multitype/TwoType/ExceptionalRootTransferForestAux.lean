/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferCountAux

public import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.List.InsertIdx

/-!
# Ordered black forests and selected grafts

Bounded ordered forests carry exact aggregate colour counts. Strict white dominance of an inserted
tree makes it the unique dominant graft independently of its insertion index.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- An ordinary black-root tree whose two colour counts are bounded by `N` and `A`. The bounds
make the type finite without fixing the individual graft cell in advance. -/
abbrev BoundedBlackTree (N A : ℕ) :=
  Σ Nb : Fin (N + 1), Σ Aw : Fin (A + 1), CountCell .even Nb.1 Aw.1

/-- Ordered forests of `b` black-root trees with aggregate counts `(N,A)`. -/
abbrev OrderedBlackForest (b N A : ℕ) :=
  {f : Fin b → BoundedBlackTree N A //
    (∑ i, (f i).1.1) = N ∧ (∑ i, (f i).2.1.1) = A}

/-- Finite ordered forests are finite through their bounded per-graft cells. -/
noncomputable scoped instance fintypeOrderedBlackForest (b N A : ℕ) :
    Fintype (OrderedBlackForest b N A) := by
  classical
  exact Fintype.ofFinite _

/-- The ordered list of grafts in an ordinary forest. -/
def OrderedBlackForest.toList {b N A : ℕ} (f : OrderedBlackForest b N A) :
    List TwoTypeTree :=
  List.ofFn fun i => (f.1 i).2.2.1

/-- Exact ordinary weight of an ordered forest. -/
noncomputable def orderedBlackForestWeight (w : VertexType → ℕ → ℝ≥0)
    {b N A : ℕ} (f : OrderedBlackForest b N A) : ℝ≥0 :=
  ∏ i, twoTypeWeight w (f.1 i).2.2.1

/-- Total ordinary weight on ordered black forests with prescribed length and totals. -/
noncomputable def orderedBlackForestNormalizer (w : VertexType → ℕ → ℝ≥0)
    (b N A : ℕ) : ℝ≥0 :=
  ∑ f : OrderedBlackForest b N A, orderedBlackForestWeight w f

/-- Ordinary weighted ordered-forest law on a positive-normalizer cell. -/
noncomputable def orderedBlackForestPMF (w : VertexType → ℕ → ℝ≥0) (b N A : ℕ)
    (h : 0 < orderedBlackForestNormalizer w b N A) :
    PMF (OrderedBlackForest b N A) :=
  BGW.Probability.weightedFinitePMFNNReal _ h

open scoped Classical in
/-- Total weight of forests with the prescribed selected index and white-first remainder.
The atom identity uses this sum on valid subtractions and with a nonempty graft forest. -/
@[no_expose]
noncomputable def selectedGraftForestWeight (w : VertexType → ℕ → ℝ≥0)
    (N A a b U V : ℕ) : ℝ≥0 :=
  ∑ j : Fin b, ∑ s : CountCell .even (N - 1 - V) (A - a - U),
    ∑ f : OrderedBlackForest (b - 1) V U,
      if (dominantGraft ⟨[], f.toList.insertIdx j.1 s.1⟩).map Fin.val = some j.1 then
        twoTypeWeight w s.1 * orderedBlackForestWeight w f
      else 0

private theorem nat_le_list_sum_of_mem (x : TwoTypeTree) (f : TwoTypeTree → ℕ)
    (l : List TwoTypeTree) (hx : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hx
  | cons t l ih =>
      simp only [List.mem_cons] at hx
      simp only [List.map_cons, List.sum_cons]
      rcases hx with rfl | hx
      · omega
      · have h := ih hx
        omega

private theorem selectedGraftForestWeight_insert (N A a b U V : ℕ) (hb : 0 < b)
    (hU : U < A - a - U)
    (j : Fin b) (s : CountCell .even (N - 1 - V) (A - a - U))
    (f : OrderedBlackForest (b - 1) V U) :
    (dominantGraft ⟨[], f.toList.insertIdx j.1 s.1⟩).map Fin.val = some j.1 := by
  let L := f.toList.insertIdx j.1 s.1
  let d : RootGraftData := ⟨[], L⟩
  have hlenL : L.length = b := by
    simp only [L, List.length_insertIdx, OrderedBlackForest.toList, List.length_ofFn]
    rw [ite_eq_left (by omega)]
    omega
  have hlen : d.grafts.length = b := hlenL
  have hnone : dominantGraft d ≠ none := by
    intro hn
    have hg := (dominantGraft_eq_none_iff d).mp hn
    have hz : d.grafts.length = 0 := by simp [hg]
    omega
  obtain ⟨i, hi⟩ : ∃ i, dominantGraft d = some i := by
    cases hd : dominantGraft d with
    | none => exact (hnone hd).elim
    | some i => exact ⟨i, rfl⟩
  let jD : Fin d.grafts.length := Fin.cast hlen.symm j
  have hjval : jD.1 = j.1 := rfl
  have herase : d.eraseGraft jD = f.toList := by
    change (f.toList.insertIdx j.1 s.1).take j.1 ++
      (f.toList.insertIdx j.1 s.1).drop (j.1 + 1) = f.toList
    rw [← List.eraseIdx_eq_take_drop_succ, List.eraseIdx_insertIdx_self]
  have hUj : (nonDominantCountsAt_BW d jD).2 = U := by
    simp only [nonDominantCountsAt_BW, herase]
    have hc (i : Fin (b - 1)) : count (f.1 i).2.2.1 .odd = (f.1 i).2.1.1 :=
      (f.1 i).2.2.2.2.2
    have hm : ((List.ofFn fun i => (f.1 i).2.2.1).map fun t => count t .odd) =
        List.ofFn fun i => (f.1 i).2.1.1 := by
      simp only [List.map_ofFn, Function.comp_def]
      apply List.ofFn_inj.mpr
      funext i
      exact hc i
    change ((List.ofFn fun i => (f.1 i).2.2.1).map fun t => count t .odd).sum = U
    rw [hm, List.sum_ofFn]
    exact f.2.2
  have hmin := dominantGraft_minimizer d hi jD
  have hle := (Prod.Lex.toLex_le_toLex'.mp hmin).1
  rw [hUj] at hle
  have hival : i.1 = j.1 := by
    by_contra hne
    have hmem : s.1 ∈ d.eraseGraft i := by
      change s.1 ∈ L.take i.1 ++ L.drop (i.1 + 1)
      rw [← List.eraseIdx_eq_take_drop_succ]
      apply List.mem_eraseIdx_iff_getElem?.mpr
      refine ⟨j.1, by omega, ?_⟩
      have hjle : j.1 ≤ f.toList.length := by
        simp only [OrderedBlackForest.toList, List.length_ofFn]
        omega
      simp [L, List.getElem?_insertIdx, hjle]
    have hsW : count s.1 .odd = A - a - U := s.2.2.2
    have hlarge := nat_le_list_sum_of_mem s.1 (fun t => count t .odd) (d.eraseGraft i) hmem
    change (nonDominantCountsAt_BW d i).2 ≤ U at hle
    change count s.1 .odd ≤ (nonDominantCountsAt_BW d i).2 at hlarge
    omega
  rw [hi]
  simp only [Option.map_some]
  congr

open scoped Classical in
/-- On moving cells this separation of white counts makes every inserted graft the unique
lexicographic maximizer of graft counts, independently of its insertion index. -/
private theorem selectedGraftForestWeight_eq (w : VertexType → ℕ → ℝ≥0)
    (N A a b U V : ℕ) (hb : 0 < b) (hU : U < A - a - U) :
    selectedGraftForestWeight w N A a b U V =
      b * countNormalizer w .even (N - 1 - V) (A - a - U) *
        orderedBlackForestNormalizer w (b - 1) V U := by
  classical
  unfold selectedGraftForestWeight
  simp_rw [selectedGraftForestWeight_insert N A a b U V hb hU, ite_true]
  have hinner (j : Fin b) :
      (∑ s : CountCell .even (N - 1 - V) (A - a - U),
        ∑ f : OrderedBlackForest (b - 1) V U,
          twoTypeWeight w s.1 * orderedBlackForestWeight w f) =
        countNormalizer w .even (N - 1 - V) (A - a - U) *
          orderedBlackForestNormalizer w (b - 1) V U := by
    unfold countNormalizer orderedBlackForestNormalizer
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mul_sum]
  calc
    _ = ∑ _j : Fin b, (countNormalizer w .even (N - 1 - V) (A - a - U) *
        orderedBlackForestNormalizer w (b - 1) V U) :=
      Finset.sum_congr rfl fun j _ => hinner j
    _ = _ := by simp; ac_rfl

end BGW.Multitype.TwoType
