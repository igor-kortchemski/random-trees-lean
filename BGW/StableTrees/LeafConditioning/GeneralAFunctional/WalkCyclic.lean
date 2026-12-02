/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkClock
public import BGW.StableTrees.LeafConditioning.Vervaat.Cyclic

/-!
# Marked Vervaat word law

This module defines the finite-tree event with a prescribed number of marked vertices, its
admissibility predicate and its packaged conditional law. On the walk side, it defines the bridge
at the first `n`-th marked time and its atoms indexed by complete Vervaat words. The main identities
give the mass of each word atom, the total bridge mass, and the conditional word law.

The bridge requires an actual first-hit witness with endpoint `-1`; the junk value
`aMarkTime A n ω = 0` supplies no such witness. The conditional tree law is the actual Bienaymé
conditional law at admissible counts and the Dirac measure on `LocallyFinite.leaf` otherwise. This
fallback has no first-hit interpretation. The conditional word-law theorem requires `1 ≤ n` as
well as admissibility; the unnormalized atom and total identities hold for every `n`.

Word marks use `(z + 1).toNat`, including in the public theorem `wordACount_vervaat`.
This maps an integer below `-1` to offspring degree zero. The intended marked-degree count is
for words with letters at least `-1`. Only private formulas use `List.getD`, with default
increment `0` for out-of-range lookups. The main atoms retain complete words and their lengths.
At `n = 0`, the marked bridge is empty even if the corresponding tree event is admissible.

Marking exactly the leaves recovers the leaf bridge, Vervaat atoms, tree-word atoms, finite event,
admissibility predicate and packaged tree law. The conditional mass identity is the arbitrary-mark
extension of the leaf case `A = {0}` in [Kortchemski2012], Proposition 6.5. Donor guidance is
revision `0f3642f00d79fe45b87d6dae021868696f9c00f3`, files
`BGWLeaves/GeneralAFunctional/Defs.lean` and `BGWLeaves/GeneralAFunctional/WalkCyclic.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory BGW BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.Vervaat.Cyclic
open scoped ENNReal NNReal BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

local notation "𝐏w[" μ "]" => Measure.infinitePi (fun _ : ℕ => μ)

/-- The locally finite event represented by finite plane trees with exactly `n` `A`-marked
vertices. Infinite trees never enter this event. -/
def zetaAEvent (A : Set ℕ) (n : ℕ) : Set LocallyFinite.Tree :=
  finiteTreeEvent fun t => PlaneTree.treeACount A t = n

/-- The finite-tree marked-count event agrees with the explicit finite-vertices presentation of
`zetaA A T = n`. -/
theorem zetaAEvent_eq_finiteVertices (A : Set ℕ) (n : ℕ) :
    zetaAEvent A n = {T | FiniteVertices T ∧ zetaA A T = (n : ℕ∞)} := by
  ext T
  constructor
  · rintro ⟨t, rfl, hn⟩
    refine ⟨t.finiteVertices_toLocallyFinite, ?_⟩
    rw [GeneralA.MarkedLaw.zetaA_toLocallyFinite]
    simpa only [GeneralA.Marked.treeACount] using
      congrArg (fun m : ℕ => (m : ℕ∞)) hn
  · rintro ⟨hT, hn⟩
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
    rw [GeneralA.MarkedLaw.zetaA_toLocallyFinite, ENat.natCast_inj] at hn
    exact ⟨t, rfl, hn⟩

/-- The free-size marked event is the union over all sizes of the joint size/mark events. -/
theorem zetaAEvent_eq_iUnion_markedSizeEvent (A : Set ℕ) (n : ℕ) :
    zetaAEvent A n = ⋃ p : ℕ, markedSizeEvent A p n := by
  ext T
  constructor
  · rintro ⟨t, rfl, hn⟩
    exact Set.mem_iUnion.mpr ⟨t.size, t, rfl, rfl, hn⟩
  · intro hT
    obtain ⟨p, t, rfl, hp, hn⟩ := Set.mem_iUnion.mp hT
    exact ⟨t, rfl, hn⟩

/-- The finite-tree marked-count event is measurable. -/
theorem measurableSet_zetaAEvent (A : Set ℕ) (n : ℕ) :
    MeasurableSet (zetaAEvent A n) := by
  rw [zetaAEvent_eq_iUnion_markedSizeEvent]
  exact MeasurableSet.iUnion fun p => measurableSet_markedSizeEvent A p n

/-- Admissibility means that the finite-tree event with `n` marks has nonzero Bienaymé mass. -/
def ZetaAAdmissible (μ : PMF ℕ) (A : Set ℕ) (n : ℕ) : Prop :=
  bienaymeLaw μ.toMeasure (zetaAEvent A n) ≠ 0

/-- The Bienaymé law conditioned on `n` marked vertices at admissible `n`, with the Dirac leaf as
junk value when the conditioning mass is zero. -/
def zetaATreeLaw (μ : PMF ℕ) (A : Set ℕ) (n : ℕ) :
    ProbabilityMeasure LocallyFinite.Tree :=
  if h : ZetaAAdmissible μ A n then
    ⟨(bienaymeLaw μ.toMeasure)[|zetaAEvent A n], cond_isProbabilityMeasure h⟩
  else ⟨Measure.dirac LocallyFinite.leaf, inferInstance⟩

/-- At an admissible mark count, the packaged tree law coerces to the actual conditional measure.
-/
theorem coe_zetaATreeLaw {μ : PMF ℕ} {A : Set ℕ} {n : ℕ}
    (hn : ZetaAAdmissible μ A n) :
    (zetaATreeLaw μ A n : Measure LocallyFinite.Tree) =
      (bienaymeLaw μ.toMeasure)[|zetaAEvent A n] := by
  have h : zetaATreeLaw μ A n =
      ⟨(bienaymeLaw μ.toMeasure)[|zetaAEvent A n], cond_isProbabilityMeasure hn⟩ := by
    unfold zetaATreeLaw
    exact dite_eq_left hn
  rw [h]
  rfl

/-- At an inadmissible mark count, the packaged tree law is the Dirac leaf junk value. -/
theorem zetaATreeLaw_of_not_admissible {μ : PMF ℕ} {A : Set ℕ} {n : ℕ}
    (hn : ¬ ZetaAAdmissible μ A n) :
    (zetaATreeLaw μ A n : Measure LocallyFinite.Tree) =
      Measure.dirac LocallyFinite.leaf := by
  have h : zetaATreeLaw μ A n =
      ⟨Measure.dirac LocallyFinite.leaf, inferInstance⟩ := by
    unfold zetaATreeLaw
    exact dite_eq_right hn
  rw [h]
  rfl

/-- Marking exactly the leaves recovers the existing finite leaf-count event. -/
theorem zetaAEvent_singleton_zero (n : ℕ) :
    zetaAEvent {0} n = leafCountEvent n := by
  unfold zetaAEvent leafCountEvent BGW.LocallyFinite.leafCountEvent
  congr 1
  funext t
  classical
  simp only [PlaneTree.treeACount, PlaneTree.degreeCount, List.count_eq_countP,
    Set.mem_singleton_iff]
  congr 1

/-- Marking exactly the leaves recovers the existing leaf-admissibility predicate. -/
theorem zetaAAdmissible_singleton_zero (μ : PMF ℕ) (n : ℕ) :
    ZetaAAdmissible μ {0} n ↔ LeafAdmissible μ n := by
  simp only [ZetaAAdmissible, LeafAdmissible, zetaAEvent_singleton_zero]

/-- Marking exactly the leaves recovers the existing packaged leaf-conditioned tree law,
including its Dirac-leaf junk branch. -/
theorem zetaATreeLaw_singleton_zero (μ : PMF ℕ) (n : ℕ) :
    zetaATreeLaw μ {0} n = leafTreeLaw μ n := by
  apply ProbabilityMeasure.toMeasure_injective
  by_cases h : ZetaAAdmissible μ {0} n
  · have hl := (zetaAAdmissible_singleton_zero μ n).mp h
    calc
      (zetaATreeLaw μ {0} n : Measure LocallyFinite.Tree) =
          (bienaymeLaw μ.toMeasure)[|zetaAEvent {0} n] := coe_zetaATreeLaw h
      _ = (bienaymeLaw μ.toMeasure)[|leafCountEvent n] := by
        rw [zetaAEvent_singleton_zero]
      _ = (leafTreeLaw μ n : Measure LocallyFinite.Tree) := (coe_leafTreeLaw hl).symm
  · have hl : ¬ LeafAdmissible μ n := by
      rwa [← zetaAAdmissible_singleton_zero]
    have he : (leafTreeLaw μ n : Measure LocallyFinite.Tree) =
        Measure.dirac LocallyFinite.leaf := by
      have hleaf : leafTreeLaw μ n =
          ⟨Measure.dirac LocallyFinite.leaf, inferInstance⟩ := by
        unfold leafTreeLaw
        exact dite_eq_right hl
      rw [hleaf]
      rfl
    rw [zetaATreeLaw_of_not_admissible h]
    exact he.symm

/-- The first-`n`-mark bridge event, witnessed by an actual first-hit time and endpoint `-1`.
-/
def bridgeAtAMark (A : Set ℕ) (n : ℕ) : Set (ℕ → ℕ) :=
  {ω | ∃ k, IsAMarkTime A n ω k ∧ walkSum ω k = -1}

/-- The zero-mark bridge is empty: its only possible first-hit time is zero, with sum zero. -/
theorem bridgeAtAMark_zero (A : Set ℕ) :
    bridgeAtAMark A 0 = ∅ := by
  ext ω
  simp only [bridgeAtAMark, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, hk, hs⟩
  have hk0 : k = 0 := by
    by_contra hne
    have := hk.2 0 (Nat.pos_of_ne_zero hne)
    omega
  subst k
  simp [walkSum] at hs

/-- Marking exactly the leaves recovers the existing leaf bridge event. -/
theorem bridgeAtAMark_singleton_zero (n : ℕ) :
    bridgeAtAMark {0} n =
      BGW.StableTrees.LeafConditioning.bridgeAtMark n := by
  simp [bridgeAtAMark, BGW.StableTrees.LeafConditioning.bridgeAtMark,
    IsAMarkTime, IsMarkTime, walkACount, walkLeafCount]

/-- The bridge atom whose full Vervaat-transformed stopping word is `x`. The existential retains
both the stopping time and the word length. -/
def vervaatAtAMark (A : Set ℕ) (n : ℕ) (x : List ℤ) : Set (ℕ → ℕ) :=
  {ω | ∃ k, IsAMarkTime A n ω k ∧ walkSum ω k = -1 ∧ vervaat (walkWord ω k) = x}

/-- Marking exactly the leaves recovers the existing leaf Vervaat word atoms. -/
theorem vervaatAtAMark_singleton_zero (n : ℕ) (x : List ℤ) :
    vervaatAtAMark {0} n x =
      BGW.StableTrees.LeafConditioning.vervaatAtMark n x := by
  simp [vervaatAtAMark, BGW.StableTrees.LeafConditioning.vervaatAtMark,
    IsAMarkTime, IsMarkTime, walkACount, walkLeafCount]

/-- The finite-tree atom with full increment word `x` and exactly `n` marked vertices. -/
def treeWordAMarks (A : Set ℕ) (n : ℕ) (x : List ℤ) : Set LocallyFinite.Tree :=
  finiteTreeEvent fun t => t.increments = x ∧ PlaneTree.treeACount A t = n

/-- Marking exactly the leaves recovers the existing leaf tree-word atoms. -/
theorem treeWordAMarks_singleton_zero (n : ℕ) (x : List ℤ) :
    treeWordAMarks {0} n x =
      BGW.StableTrees.LeafConditioning.treeWordLeaves n x := by
  unfold treeWordAMarks BGW.StableTrees.LeafConditioning.treeWordLeaves
  congr 1
  funext t
  classical
  simp only [PlaneTree.treeACount, PlaneTree.degreeCount, List.count_eq_countP,
    Set.mem_singleton_iff]
  congr 1

/-- The marked count of a stopping word is the marked count of its offspring prefix. -/
theorem wordACount_walkWord (A : Set ℕ) (ω : ℕ → ℕ) (k : ℕ) :
    BGW.wordACount A (walkWord ω k) = walkACount A ω k := by
  induction k with
  | zero => simp [BGW.wordACount, walkWord, walkACount]
  | succ k ih =>
    have e : walkWord ω (k + 1) = walkWord ω k ++ [(ω k : ℤ) - 1] := by
      unfold walkWord; rw [List.range_succ, List.map_append]; rfl
    rw [e, BGW.wordACount, List.countP_append, ← BGW.wordACount, ih, walkACount_succ]
    simp

/-- Vervaat rotation preserves the number of marked increments. -/
theorem wordACount_vervaat (A : Set ℕ) (x : List ℤ) :
    BGW.wordACount A (vervaat x) = BGW.wordACount A x := by
  rw [vervaat, cyclicShift_eq_rotate, wordACount_rotate]

/-- For a tree word with `n` marks, the marked first-hit atom is characterized by the Vervaat
word together with a mark on the last letter of the *unrotated* stopping word. -/
theorem vervaatAtAMark_eq {A : Set ℕ} {n : ℕ} {x : List ℤ}
    (hx : IsTreeExcursion x) (hcount : BGW.wordACount A x = n) :
    vervaatAtAMark A n x =
      {ω | vervaat (walkWord ω x.length) = x ∧ ω (x.length - 1) ∈ A} := by
  have hk : 1 ≤ x.length := by
    have : x ≠ [] := by intro he; simpa [he] using hx.2.1
    exact List.length_pos_iff.mpr this
  obtain ⟨k, he⟩ : ∃ k, x.length = k + 1 := ⟨x.length - 1, by omega⟩
  rw [he]
  ext ω
  simp only [vervaatAtAMark, Set.mem_ofPred_eq, Nat.add_sub_cancel]
  constructor
  · rintro ⟨k', ⟨h1, h2⟩, hs, hv⟩
    have heq : k' = k + 1 := by
      have := congrArg List.length hv
      rw [length_vervaat, length_walkWord, he] at this
      exact this
    subst k'
    refine ⟨hv, ?_⟩
    have := h2 k (by omega)
    rw [walkACount_succ] at h1
    split_ifs at h1 with hmark
    · exact hmark
    · omega
  · rintro ⟨hv, hm⟩
    have hc : walkACount A ω (k + 1) = n := by
      rw [← wordACount_walkWord, ← wordACount_vervaat, hv, hcount]
    have hsucc := walkACount_succ A ω k
    rw [ite_eq_left hm] at hsucc
    refine ⟨k + 1, ⟨hc, fun q hq => ?_⟩, ?_, hv⟩
    · have := walkACount_mono A ω (show q ≤ k by omega)
      omega
    · rw [← sum_walkWord, ← sum_vervaat, hv]
      exact hx.2.1

/-- The marked count is the cardinality of the marked index set. Here `(z + 1).toNat` treats a
letter below `-1` as offspring degree zero; the intended degree count is for words with letters
at least `-1`. The `getD` default is never selected on the filtered range. -/
private theorem wordACount_eq_card (A : Set ℕ) (x : List ℤ) :
    BGW.wordACount A x = ((Finset.range x.length).filter
      fun m => (x.getD m 0 + 1).toNat ∈ A).card := by
  induction x with
  | nil => simp [BGW.wordACount]
  | cons b t ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [BGW.wordACount, List.countP_cons, ← BGW.wordACount, ih, List.length_cons,
      Finset.sum_range_succ']
    simp

/-- Summing a last-letter mark indicator over the `k` cyclic rotations gives the marked count.
The mark test uses `(z + 1).toNat`, the identity holds for every `x` of length `k`, and the weight
`w` may be zero or infinite. -/
private theorem sum_rotate_last_mark (A : Set ℕ) (w : ℝ≥0∞) {x : List ℤ} {k : ℕ}
    (hl : x.length = k) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k,
      (if ((x.rotate (k - i)).getD (k - 1) 0 + 1).toNat ∈ A then w else 0) =
        (BGW.wordACount A x : ℝ≥0∞) * w := by
  have hσ : ∀ i ∈ Finset.Icc 1 k,
      (k - 1 + (k - i)) % k = if i = k then k - 1 else k - 1 - i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    split_ifs with h
    · subst h
      rw [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    · have : k - 1 + (k - i) = (k - 1 - i) + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have step1 : (∑ i ∈ Finset.Icc 1 k,
      (if ((x.rotate (k - i)).getD (k - 1) 0 + 1).toNat ∈ A then w else 0)) =
      ∑ m ∈ Finset.range k, (if (x.getD m 0 + 1).toNat ∈ A then w else 0) := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [getD_rotate_last hl hk, hσ i hi])]
    refine Finset.sum_nbij' (fun i => if i = k then k - 1 else k - 1 - i)
      (fun m => if m = k - 1 then k else k - 1 - m) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      simp only [Finset.mem_range]
      split_ifs <;> omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_Icc]
      split_ifs <;> omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      split_ifs <;> omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      split_ifs <;> omega
    · intro i hi; rfl
  rw [step1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, wordACount_eq_card, hl]

/-- Restricting a full walk-word atom by a mark on its last offspring either leaves it unchanged
or makes it empty, according to the letter read by `getD` at `k - 1`. If `y.length ≠ k`, the
full-word atom is empty and both sides vanish. With `1 ≤ k`, the lookup returns the default
exactly when `y.length < k`, and reads an actual letter when `y.length > k`. -/
private theorem walkLaw_walkWord_inter_lastStep_mem (μ : Measure ℕ)
    (A : Set ℕ) {k : ℕ} (hk : 1 ≤ k) (y : List ℤ) :
    𝐏w[μ] ({ω : ℕ → ℕ | walkWord ω k = y} ∩ {ω | ω (k - 1) ∈ A}) =
      if (y.getD (k - 1) 0 + 1).toNat ∈ A then
        𝐏w[μ] {ω | walkWord ω k = y} else 0 := by
  have hletter (ω : ℕ → ℕ) (hy : walkWord ω k = y) :
      (y.getD (k - 1) 0 + 1).toNat = ω (k - 1) := by
    rw [← hy, getD_walkWord hk]
    simp
  by_cases h : (y.getD (k - 1) 0 + 1).toNat ∈ A
  · rw [ite_eq_left h]
    congr 1
    ext ω
    constructor
    · exact fun h => h.1
    · intro hy
      refine ⟨hy, ?_⟩
      change ω (k - 1) ∈ A
      rwa [← hletter ω hy]
  · rw [ite_eq_right h]
    have hempty : {ω : ℕ → ℕ | walkWord ω k = y} ∩
        {ω | ω (k - 1) ∈ A} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hy, hm⟩
      exact h ((hletter ω hy).symm ▸ hm)
    rw [hempty, measure_empty]

/-- On a tree excursion, the probability of a Vervaat word and a marked last unrotated letter is
its marked count times the probability of the unrotated full word atom. -/
private theorem walkLaw_vervaat_lastStep_mem_eq_mul_wordACount (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (A : Set ℕ) {x : List ℤ} (hx : IsTreeExcursion x) :
    𝐏w[μ] {ω | vervaat (walkWord ω x.length) = x ∧ ω (x.length - 1) ∈ A} =
      (BGW.wordACount A x : ℝ≥0∞) * 𝐏w[μ] {ω | walkWord ω x.length = x} := by
  have hxS : x ∈ SBar x.length (x.count (-1)) :=
    mem_SBar_iff.mpr ⟨rfl, hx, rfl⟩
  have hk := one_le_of_mem_SBar hxS
  have hset : {ω : ℕ → ℕ | vervaat (walkWord ω x.length) = x ∧ ω (x.length - 1) ∈ A} =
      ⋃ i ∈ Finset.Icc 1 x.length, ({ω : ℕ → ℕ | walkWord ω x.length = x.rotate (x.length - i)} ∩
        {ω | ω (x.length - 1) ∈ A}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      have hW : walkSum ω x.length = -1 := by
        rw [← sum_walkWord, ← sum_vervaat, h1]; exact hxS.2.2.1
      have hi := vervaatIdx_walkWord_mem_Icc hk ω
      refine ⟨vervaatIdx (walkWord ω x.length), hi, ?_, h2⟩
      have hm : ω ∈ {ω : ℕ → ℕ |
          vervaatIdx (walkWord ω x.length) = vervaatIdx (walkWord ω x.length) ∧
          vervaat (walkWord ω x.length) = x ∧ walkSum ω x.length = -1} := ⟨rfl, h1, hW⟩
      exact (vervaatIdx_event_eq_rotate hxS hi).subset hm
    · rintro ⟨i, hi, h1, h2⟩
      obtain ⟨-, b, -, -⟩ :=
        vervaatIdx_vervaat_rotate_of_mem_SBar hxS (j := x.length - i) (by omega) h1
      exact ⟨b, h2⟩
  have hC : MeasurableSet {ω : ℕ → ℕ | ω (x.length - 1) ∈ A} :=
    (measurable_pi_apply (x.length - 1)) (MeasurableSet.of_discrete (s := A))
  rw [hset, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl (fun i hi =>
      walkLaw_walkWord_inter_lastStep_mem μ A hk (x.rotate (x.length - i))),
      Finset.sum_congr rfl (fun i hi => by rw [walkLaw_walkWord_rotate_eq μ hxS (x.length - i)]),
      sum_rotate_last_mark A _ hxS.1 hk]

  · intro i hi j hj hij
    have hi' := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
    refine Set.disjoint_left.mpr (fun ω h1 h2 => hij ?_)
    obtain ⟨a, -, -, -⟩ :=
      vervaatIdx_vervaat_rotate_of_mem_SBar hxS (j := x.length - i) (by omega) h1.1
    obtain ⟨b, -, -, -⟩ :=
      vervaatIdx_vervaat_rotate_of_mem_SBar hxS (j := x.length - j) (by omega) h2.1
    omega
  · exact fun i _ => (measurableSet_walkWord_eq x.length _).inter hC

/-- A marked tree-word atom has the same mass as the corresponding full walk-word atom when `x`
is a tree excursion with `n` marks, and has zero mass otherwise. This formula retains `x.length`;
its `if` uses the local classical decidability instance. -/
theorem treeWordAMarks_prob (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (n : ℕ) (x : List ℤ) :
    bienaymeLaw μ (treeWordAMarks A n x) =
      if IsTreeExcursion x ∧ BGW.wordACount A x = n then
        𝐏w[μ] {ω | walkWord ω x.length = x} else 0 := by
  by_cases hx : IsTreeExcursion x ∧ BGW.wordACount A x = n
  · rw [ite_eq_left hx]
    obtain ⟨hexc, hcount⟩ := hx
    obtain ⟨t, ht, -⟩ := (PlaneTree.isTreeExcursion_iff_existsUnique x).mp hexc
    have hdeg : PlaneTree.treeACount A t = n := by
      rw [← BGW.PlaneTree.wordACount_increments, ht]
      exact hcount
    have hset : treeWordAMarks A n x = {t.toLocallyFinite} := by
      ext T
      constructor
      · rintro ⟨s, rfl, hs1, hs2⟩
        have : s = t := PlaneTree.increments_injective (hs1.trans ht.symm)
        subst this
        rfl
      · rintro rfl
        exact ⟨t, rfl, ht, hdeg⟩
    rw [hset, bienaymeLaw_toLocallyFinite, ← PlaneTree.walkWeight_increments, ht,
      walkWord_atom μ x, ite_eq_left hexc.1]
    rfl
  · rw [ite_eq_right hx]
    have : treeWordAMarks A n x = ∅ := by
      ext T
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, rfl, h1, h2⟩
      subst h1
      apply hx
      refine ⟨PlaneTree.isTreeExcursion_increments s, ?_⟩
      rw [BGW.PlaneTree.wordACount_increments, h2]
    rw [this]
    simp

/-- A word that is not a tree excursion with `n` marks has empty marked Vervaat atom. -/
theorem vervaatAtAMark_eq_empty {A : Set ℕ} {n : ℕ} {x : List ℤ}
    (hx : ¬ (IsTreeExcursion x ∧ BGW.wordACount A x = n)) :
    vervaatAtAMark A n x = ∅ := by
  ext ω
  simp only [vervaatAtAMark, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨k, hk, hs, hv⟩
  have hne : walkWord ω k ≠ [] := by
    intro he
    have hz : k = 0 := by simpa [length_walkWord] using congrArg List.length he
    subst k
    simp [walkSum] at hs
  have hc := vervaat_mem_SBar hne (walkWord_ge ω k) (by rwa [sum_walkWord])
  apply hx
  refine ⟨(mem_SBar_iff.mp hc).2.1 |> (hv ▸ ·), ?_⟩
  rw [← hv, wordACount_vervaat, wordACount_walkWord]
  exact hk.1

/-- The arbitrary-mark prefix counter is measurable. -/
theorem measurable_walkACount (A : Set ℕ) (k : ℕ) :
    Measurable fun ω : ℕ → ℕ => walkACount A ω k := by
  unfold walkACount
  simp_rw [Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_from_top (f := fun a : ℕ => if a ∈ A then 1 else 0)).comp
      (measurable_pi_apply i)

/-- The explicitly witnessed marked bridge event is measurable. -/
theorem measurableSet_bridgeAtAMark (A : Set ℕ) (n : ℕ) :
    MeasurableSet (bridgeAtAMark A n) := by
  have he : bridgeAtAMark A n = ⋃ k : ℕ,
      (({ω : ℕ → ℕ | walkACount A ω k = n} ∩
        (⋂ q ∈ Finset.range k, {ω : ℕ → ℕ | walkACount A ω q < n})) ∩
          {ω : ℕ → ℕ | walkSum ω k = -1}) := by
    ext ω
    simp only [bridgeAtAMark, IsAMarkTime, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
  rw [he]
  refine MeasurableSet.iUnion fun k => (MeasurableSet.inter ?_ ?_).inter ?_
  · exact measurable_walkACount A k (measurableSet_singleton n)
  · exact Finset.measurableSet_biInter _ fun q _ =>
      measurable_walkACount A q (MeasurableSet.of_discrete (s := Set.Iio n))
  · exact measurable_walkSum k (measurableSet_singleton (-1))

/-- Every full marked Vervaat word atom is measurable. -/
theorem measurableSet_vervaatAtAMark (A : Set ℕ) (n : ℕ) (x : List ℤ) :
    MeasurableSet (vervaatAtAMark A n x) := by
  by_cases hx : IsTreeExcursion x ∧ BGW.wordACount A x = n
  · rw [vervaatAtAMark_eq hx.1 hx.2]
    have hk : 1 ≤ x.length := by
      have he : x ≠ [] := by intro he; simpa [he] using hx.1.2.1
      exact List.length_pos_iff.mpr he
    have he : {ω : ℕ → ℕ | vervaat (walkWord ω x.length) = x ∧
        ω (x.length - 1) ∈ A} =
        {ω : ℕ → ℕ | vervaat (walkWord ω x.length) = x ∧ walkSum ω x.length = -1} ∩
          {ω | ω (x.length - 1) ∈ A} := by
      ext ω
      constructor
      · rintro ⟨hv, hm⟩
        refine ⟨⟨hv, ?_⟩, hm⟩
        rw [← sum_walkWord, ← sum_vervaat, hv]
        exact hx.1.2.1
      · exact fun h => ⟨h.1.1, h.2⟩
    rw [he]
    exact (measurableSet_vervaat_event hk x).inter
      ((measurable_pi_apply _ ) (MeasurableSet.of_discrete (s := A)))
  · rw [vervaatAtAMark_eq_empty hx]
    exact MeasurableSet.empty

/-- Every finite-tree marked word atom is measurable. -/
theorem measurableSet_treeWordAMarks (A : Set ℕ) (n : ℕ) (x : List ℤ) :
    MeasurableSet (treeWordAMarks A n x) := by
  have he : treeWordAMarks A n x = PlaneTree.toLocallyFinite ''
      {t | t.increments = x ∧ PlaneTree.treeACount A t = n} := by
    ext T
    simp [treeWordAMarks, finiteTreeEvent, and_comm]
  rw [he]
  exact ((Set.to_countable _).image _).measurableSet

/-- The unnormalized full-word identity: the marked Vervaat atom has `n` times the mass of the
corresponding tree-word atom. No admissibility or stable-attraction hypothesis is needed. -/
theorem walkLaw_vervaatAtAMark_eq_mul_bienaymeLaw_treeWordAMarks
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (A : Set ℕ) (n : ℕ) (x : List ℤ) :
    𝐏w[μ] (vervaatAtAMark A n x) =
      (n : ℝ≥0∞) * bienaymeLaw μ (treeWordAMarks A n x) := by
  rw [treeWordAMarks_prob]
  by_cases hx : IsTreeExcursion x ∧ BGW.wordACount A x = n
  · rw [ite_eq_left hx, vervaatAtAMark_eq hx.1 hx.2,
      walkLaw_vervaat_lastStep_mem_eq_mul_wordACount μ A hx.1, hx.2]
  · rw [ite_eq_right hx, vervaatAtAMark_eq_empty hx]
    simp

/-- The marked bridge is the union of its full Vervaat word atoms, and these atoms are pairwise
disjoint. -/
theorem bridgeAtAMark_eq_iUnion (A : Set ℕ) (n : ℕ) :
    bridgeAtAMark A n = ⋃ x : List ℤ, vervaatAtAMark A n x ∧
      Pairwise (Function.onFun Disjoint fun x : List ℤ => vervaatAtAMark A n x) := by
  constructor
  · ext ω
    simp only [bridgeAtAMark, vervaatAtAMark, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk, hs⟩
      exact ⟨vervaat (walkWord ω k), k, hk, hs, rfl⟩
    · rintro ⟨x, k, hk, hs, -⟩
      exact ⟨k, hk, hs⟩
  · intro x y hxy
    refine Set.disjoint_left.mpr (fun ω h1 h2 => hxy ?_)
    obtain ⟨k, hk, -, hx⟩ := h1
    obtain ⟨k', hk', -, hy⟩ := h2
    have hkk := IsAMarkTime.unique hk hk'
    subst k'
    exact hx.symm.trans hy

/-- The marked finite-tree event is the union of its full increment-word atoms, and these atoms
are pairwise disjoint. -/
theorem zetaAEvent_eq_iUnion (A : Set ℕ) (n : ℕ) :
    zetaAEvent A n = ⋃ x : List ℤ, treeWordAMarks A n x ∧
      Pairwise (Function.onFun Disjoint fun x : List ℤ => treeWordAMarks A n x) := by
  constructor
  · ext T
    constructor
    · rintro ⟨t, rfl, hn⟩
      exact Set.mem_iUnion.mpr ⟨t.increments, t, rfl, rfl, hn⟩
    · intro hT
      obtain ⟨x, t, rfl, hx, hn⟩ := Set.mem_iUnion.mp hT
      exact ⟨t, rfl, hn⟩
  · intro x y hxy
    refine Set.disjoint_left.mpr (fun T h1 h2 => hxy ?_)
    obtain ⟨s, rfl, hs1, -⟩ := h1
    obtain ⟨s', hs', hs1', -⟩ := h2
    have hss : s' = s := PlaneTree.toLocallyFinite_injective hs'
    subst s'
    exact hs1.symm.trans hs1'

/-- Summing the unnormalized word identity gives the bridge mass, including the factor `n`. -/
theorem walkLaw_bridgeAtAMark_eq_mul_bienaymeLaw_zetaAEvent
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (A : Set ℕ) (n : ℕ) :
    𝐏w[μ] (bridgeAtAMark A n) =
      (n : ℝ≥0∞) * bienaymeLaw μ (zetaAEvent A n) := by
  have hdisj1 : Pairwise
      (Function.onFun Disjoint (fun x : List ℤ => vervaatAtAMark A n x)) :=
    (bridgeAtAMark_eq_iUnion A n).2
  have hdisj2 : Pairwise
      (Function.onFun Disjoint (fun x : List ℤ => treeWordAMarks A n x)) :=
    (zetaAEvent_eq_iUnion A n).2
  rw [(bridgeAtAMark_eq_iUnion A n).1,
    measure_iUnion hdisj1 (fun x => measurableSet_vervaatAtAMark A n x),
    (zetaAEvent_eq_iUnion A n).1,
    measure_iUnion hdisj2 (fun x => measurableSet_treeWordAMarks A n _),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr
    (fun x => walkLaw_vervaatAtAMark_eq_mul_bienaymeLaw_treeWordAMarks μ A n x)

/-- The arbitrary-mark extension of Proposition 6.5 of [Kortchemski2012]: at positive admissible
`n`, the conditional law of the full marked Vervaat word is the full increment-word law under
`zetaATreeLaw`. The leaf case is `A = {0}`. -/
theorem iidWalk_cond_vervaatAtAMark_eq_zetaATreeLaw_treeWordAMarks
    (μ : PMF ℕ) (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hadm : ZetaAAdmissible μ A n) (x : List ℤ) :
    ((iidWalk μ)[|bridgeAtAMark A n]) (vervaatAtAMark A n x) =
      (zetaATreeLaw μ A n : Measure LocallyFinite.Tree) (treeWordAMarks A n x) := by
  rw [coe_zetaATreeLaw hadm]
  have hA : vervaatAtAMark A n x ⊆ bridgeAtAMark A n :=
    fun ω ⟨k, hk, hs, _⟩ => ⟨k, hk, hs⟩
  have hB : treeWordAMarks A n x ⊆ zetaAEvent A n := by
    rintro T ⟨t, rfl, -, hn⟩
    exact ⟨t, rfl, hn⟩
  rw [cond_apply (measurableSet_bridgeAtAMark A n),
    cond_apply (measurableSet_zetaAEvent A n),
    Set.inter_eq_right.2 hA, Set.inter_eq_right.2 hB,
    walkLaw_vervaatAtAMark_eq_mul_bienaymeLaw_treeWordAMarks μ.toMeasure A n x,
    walkLaw_bridgeAtAMark_eq_mul_bienaymeLaw_zetaAEvent μ.toMeasure A n]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnT : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hinv : (n : ℝ≥0∞)⁻¹ * n = 1 := ENNReal.inv_mul_cancel hn0 hnT
  rw [ENNReal.mul_inv (Or.inl hn0) (Or.inl hnT)]
  calc
    (n : ℝ≥0∞)⁻¹ * (bienaymeLaw μ.toMeasure (zetaAEvent A n))⁻¹ *
        (n * bienaymeLaw μ.toMeasure (treeWordAMarks A n x)) =
      ((n : ℝ≥0∞)⁻¹ * n) * ((bienaymeLaw μ.toMeasure (zetaAEvent A n))⁻¹ *
        bienaymeLaw μ.toMeasure (treeWordAMarks A n x)) := by ring
    _ = _ := by rw [hinv, one_mul]

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
