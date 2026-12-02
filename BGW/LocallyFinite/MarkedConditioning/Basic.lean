/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.MarkedCount
public import BGW.LocallyFinite.DegreeConditioning
public import BGW.LocallyFinite.FiniteTreeEvent

/-!
# Basic conditioning on tree size and a marked degree count

The joint event consists of finite trees with prescribed size and number of marked vertices.
Its law, support, null conditioning and marked bridge mass are expressed through the actual
Bienaymé measure, with no positivity or criticality assumptions.
Provenance: donor `invariance-principles-galton-watson-leaves`.
Revision: `0f3642f00d79fe45b87d6dae021868696f9c00f3`.
Sources:
`BGWLeaves/GeneralA/Marked.lean`.
`BGWLeaves/GeneralA/MarkedLaw.lean`.
-/

@[expose] public section

namespace BGW

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- The marked count of an offspring step word is the number of coordinates in `A`. -/
theorem wordACount_stepWord (A : Set ℕ) {p : ℕ} (ω : Fin p → ℕ) :
    wordACount A (stepWord ω) = (List.ofFn ω).countP (fun k => decide (k ∈ A)) := by
  classical
  change wordACount A (List.ofFn ((fun k : ℕ => (k : ℤ) - 1) ∘ ω)) = _
  rw [← List.map_ofFn]
  simp only [wordACount, List.countP_map]
  congr 1
  funext k
  change decide ((((k : ℤ) - 1) + 1).toNat ∈ A) = decide (k ∈ A)
  simp

namespace PlaneTree

/-- Singleton marks recover the count of vertices of a prescribed degree. -/
theorem treeACount_singleton (t : PlaneTree) (k : ℕ) :
    treeACount {k} t = t.degreeCount k := by
  classical
  unfold treeACount degreeCount
  simp only [Set.mem_singleton_iff]
  generalize t.degrees = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      by_cases h : d = k <;> simp [h, ih]

end PlaneTree

end BGW

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open StableTrees.LeafConditioning

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Finite ordered forests of `j` trees with total size `p` and exactly `n` marked vertices. -/
def forestAEvent (A : Set ℕ) (j p n : ℕ) : Set (Fin j → Tree) :=
  {F | ∃ ts : Fin j → PlaneTree, (∑ i, (ts i).size = p) ∧
    (∑ i, PlaneTree.treeACount A (ts i) = n) ∧ F = fun i => (ts i).toLocallyFinite}

/-- The independent `j`-tree law of the joint forest size/mark event is its product-weight
series. -/
theorem pi_bienaymeLaw_forestAEvent (A : Set ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (j p n : ℕ) :
    Measure.pi (fun _ : Fin j => bienaymeLaw μ) (forestAEvent A j p n) =
      PlaneForest.forestAWeight A (fun d => μ {d}) j p n := by
  let toLF : (Fin j → PlaneTree) → (Fin j → Tree) :=
    fun ts i => (ts i).toLocallyFinite
  have hinj : Function.Injective toLF := by
    intro ts us h
    funext i
    exact PlaneTree.toLocallyFinite_injective (congrFun h i)
  let good : Set (Fin j → PlaneTree) :=
    {ts | (∑ i, (ts i).size = p) ∧ (∑ i, PlaneTree.treeACount A (ts i) = n)}
  have hevent_eq : forestAEvent A j p n =
      ⋃ ts : good, ({toLF ts.1} : Set (Fin j → Tree)) := by
    ext F
    constructor
    · rintro ⟨ts, hp, hn, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨ts, hp, hn⟩, rfl⟩
    · intro hF
      obtain ⟨⟨ts, hp, hn⟩, rfl⟩ := Set.mem_iUnion.mp hF
      exact ⟨ts, hp, hn, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun ts : good =>
      ({toLF ts.1} : Set (Fin j → Tree))) := by
    intro ts us hne
    apply Set.disjoint_singleton.mpr
    intro hEq
    apply hne
    apply Subtype.ext
    exact hinj hEq
  calc
    Measure.pi (fun _ : Fin j => bienaymeLaw μ) (forestAEvent A j p n) =
        ∑' ts : good, Measure.pi (fun _ : Fin j => bienaymeLaw μ) {toLF ts.1} := by
      rw [hevent_eq, measure_iUnion hdisj (fun _ => measurableSet_singleton _)]
    _ = ∑' ts : good, ∏ i, PlaneTree.weight (fun d => μ {d}) (ts.1 i) := by
      refine tsum_congr fun ts => ?_
      rw [Measure.pi_singleton]
      apply Finset.prod_congr rfl
      intro i hi
      exact bienaymeLaw_toLocallyFinite μ (ts.1 i)
    _ = ∑' ts : Fin j → PlaneTree,
          if (∑ i, (ts i).size = p) ∧ (∑ i, PlaneTree.treeACount A (ts i) = n) then
            ∏ i, PlaneTree.weight (fun d => μ {d}) (ts i) else 0 := by
      rw [tsum_subtype good (fun ts => ∏ i, PlaneTree.weight (fun d => μ {d}) (ts i))]
      refine tsum_congr fun ts => ?_
      by_cases h : (∑ i, (ts i).size = p) ∧ (∑ i, PlaneTree.treeACount A (ts i) = n) <;>
        simp [Set.indicator, good, h]
    _ = PlaneForest.forestAWeight A (fun d => μ {d}) j p n :=
      (PlaneForest.forestAWeight_eq_tsum_fin A (fun d => μ {d}) j p n).symm

/-- The exact event of finite trees with size `n` and `m` vertices of outdegree in `A`. -/
def markedSizeEvent (A : Set ℕ) (n m : ℕ) : Set Tree :=
  finiteTreeEvent (fun t : PlaneTree => t.size = n ∧ PlaneTree.treeACount A t = m)

/-- Membership of a finite-tree realization in the joint size/mark event. -/
theorem toLocallyFinite_mem_markedSizeEvent_iff (A : Set ℕ) (n m : ℕ) (t : PlaneTree) :
    t.toLocallyFinite ∈ markedSizeEvent A n m ↔
      t.size = n ∧ PlaneTree.treeACount A t = m := by
  constructor
  · rintro ⟨u, hu, h⟩
    have hut : u = t := PlaneTree.toLocallyFinite_injective hu
    subst u
    exact h
  · intro h
    exact ⟨t, rfl, h⟩

/-- Every joint size/mark event is measurable in the finite-tree measurable-space policy. -/
theorem measurableSet_markedSizeEvent (A : Set ℕ) (n m : ℕ) :
    MeasurableSet (markedSizeEvent A n m) := by
  exact measurableSet_finiteTreeEvent _

/-- A joint size/mark event refines the size event. -/
theorem markedSizeEvent_subset_sizeEvent (A : Set ℕ) (n m : ℕ) :
    markedSizeEvent A n m ⊆ sizeEvent n := by
  rintro T ⟨t, rfl, ht⟩
  exact (toLocallyFinite_mem_sizeEvent_iff t n).mpr ht.1

/-- The mass of the joint event is the sum of the product weights of its finite trees. -/
theorem bienaymeLaw_markedSizeEvent (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (n m : ℕ) :
    bienaymeLaw μ (markedSizeEvent A n m) =
      ∑' t : {t : PlaneTree // t.size = n},
        PlaneTree.weight (fun d => μ {d}) t.val *
          (if PlaneTree.treeACount A t.val = m then 1 else 0) := by
  classical
  have hA := measurableSet_markedSizeEvent A n m
  have hsub : markedSizeEvent A n m ⊆ {T | FiniteVertices T} :=
    fun T hT => (markedSizeEvent_subset_sizeEvent A n m hT).1
  have h : bienaymeLaw μ (markedSizeEvent A n m) =
      (bienaymeLaw μ).restrict {T | FiniteVertices T} (markedSizeEvent A n m) := by
    rw [Measure.restrict_apply hA, Set.inter_eq_left.mpr hsub]
  rw [h, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hA]
  trans ∑' t : PlaneTree, Set.indicator {t : PlaneTree | t.size = n}
    (fun t => PlaneTree.weight (fun d => μ {d}) t *
      (if PlaneTree.treeACount A t = m then 1 else 0)) t
  · apply tsum_congr
    intro t
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    by_cases hn : t.size = n
    · by_cases hm : PlaneTree.treeACount A t = m
      · simp [Set.indicator, hn, hm, toLocallyFinite_mem_markedSizeEvent_iff]
      · simp [Set.indicator, hn, hm, toLocallyFinite_mem_markedSizeEvent_iff]
    · simp [Set.indicator, hn, toLocallyFinite_mem_markedSizeEvent_iff]
  · exact (tsum_subtype {t : PlaneTree | t.size = n} _).symm

/-- The marked count of a step word is the number of coordinates in `A`. -/
theorem wordACount_stepWord_eq_card (A : Set ℕ) {p : ℕ} (ω : Fin p → ℕ) :
    BGW.wordACount A (BGW.stepWord ω) =
      (Finset.univ.filter fun i : Fin p => ω i ∈ A).card := by
  rw [BGW.wordACount_stepWord]
  calc
    (List.ofFn ω).countP (fun k => decide (k ∈ A)) =
        (List.finRange p).countP (fun i => decide (ω i ∈ A)) := by
      rw [List.ofFn_eq_map, List.countP_map]
      rfl
    _ = _ := by
      rw [List.countP_eq_length_filter]
      rw [← List.toFinset_card_of_nodup
        ((List.nodup_finRange p).filter (fun i => decide (ω i ∈ A)))]
      rw [← List.filter_toFinset]
      simp

/-- A one-tree marked bridge is a count bridge with the prescribed marked count. -/
theorem mem_markedForestBridges_one_iff (A : Set ℕ) (n m : ℕ) (ω : Fin n → ℕ) :
    ω ∈ PlaneForest.markedForestBridges A 1 n m ↔
      ω ∈ BGW.countBridges n ∧ BGW.wordACount A (BGW.stepWord ω) = m := by
  rw [PlaneForest.markedForestBridges, BGW.countBridges]
  simp only [Set.mem_ofPred_eq]
  rw [wordACount_stepWord_eq_card]

/-- The marked Kemperman identity for the actual Bienaymé and iid-increment measures: size times
joint event mass equals the marked bridge mass. -/
theorem natCast_mul_bienaymeLaw_markedSizeEvent (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (n m : ℕ) :
    (n : ℝ≥0∞) * bienaymeLaw μ (markedSizeEvent A n m) =
      Measure.pi (fun _ : Fin n => μ) (PlaneForest.markedForestBridges A 1 n m) := by
  classical
  rw [bienaymeLaw_markedSizeEvent]
  let g : List ℤ → ℝ≥0∞ := fun x => if BGW.wordACount A x = m then 1 else 0
  calc
    (n : ℝ≥0∞) * (∑' t : {t : PlaneTree // t.size = n},
        PlaneTree.weight (fun d => μ {d}) t.val *
          (if PlaneTree.treeACount A t.val = m then 1 else 0)) =
        ∑' q : {t : PlaneTree // t.size = n} × Fin n,
          PlaneTree.weight (fun d => μ {d}) q.1.val * g (q.1.val.increments.rotate q.2) := by
      simp only [g, BGW.wordACount_rotate, PlaneTree.wordACount_increments]
      rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      simp [tsum_fintype]
    _ = ∑' x : List ℤ, Set.indicator (BGW.bridgeWords n)
        (fun x => BGW.walkWeight (fun d => μ {d}) x * g x) x := by
      rw [BGW.tsum_shift_weight_mul]
    _ = ∑' ω : Fin n → ℕ, Set.indicator (BGW.countBridges n)
        (fun ω => (∏ i, μ {ω i}) * g (BGW.stepWord ω)) ω := by
      rw [BGW.tsum_bridgeWords_walkWeight_mul]
    _ = ∑' ω : Fin n → ℕ, Set.indicator (PlaneForest.markedForestBridges A 1 n m)
        (fun ω => ∏ i, μ {ω i}) ω := by
      apply tsum_congr
      intro ω
      by_cases hb : ω ∈ BGW.countBridges n
      · by_cases hm : BGW.wordACount A (BGW.stepWord ω) = m
        · have hmem := (mem_markedForestBridges_one_iff A n m ω).mpr ⟨hb, hm⟩
          simp [Set.indicator, hb, hm, g, hmem]
        · have hmem : ω ∉ PlaneForest.markedForestBridges A 1 n m := by
            intro h
            exact hm ((mem_markedForestBridges_one_iff A n m ω).mp h).2
          simp [Set.indicator, hb, hm, g, hmem]
      · have hmem : ω ∉ PlaneForest.markedForestBridges A 1 n m := by
          intro h
          exact hb ((mem_markedForestBridges_one_iff A n m ω).mp h).1
        simp [Set.indicator, hb, hmem]
    _ = Measure.pi (fun _ : Fin n => μ) (PlaneForest.markedForestBridges A 1 n m) := by
      rw [pi_eq_tsum_indicator]

/-- Explicit constructive support: the joint event has nonzero mass exactly when some finite tree
of the requested size and mark count has nonzero product weight. -/
theorem bienaymeLaw_markedSizeEvent_ne_zero_iff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (n m : ℕ) :
    bienaymeLaw μ (markedSizeEvent A n m) ≠ 0 ↔
      ∃ t : PlaneTree, t.size = n ∧ PlaneTree.treeACount A t = m ∧
        PlaneTree.weight (fun d => μ {d}) t ≠ 0 := by
  rw [Ne, bienaymeLaw_markedSizeEvent, ENNReal.tsum_eq_zero]
  push Not
  constructor
  · rintro ⟨t, ht⟩
    by_cases hm : PlaneTree.treeACount A t.val = m
    · exact ⟨t.val, t.property, hm, by simpa [hm] using ht⟩
    · exact absurd (by simp [hm]) ht
  · rintro ⟨t, hn, hm, ht⟩
    exact ⟨⟨t, hn⟩, by simpa [hm] using ht⟩

/-- At zero joint-event mass, the actual conditional Bienaymé measure is zero. -/
theorem cond_markedSizeEvent_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (n m : ℕ) (h : bienaymeLaw μ (markedSizeEvent A n m) = 0) :
    (bienaymeLaw μ)[|markedSizeEvent A n m] = 0 := by
  exact cond_eq_zero_of_meas_eq_zero h

end

end BGW.LocallyFinite
