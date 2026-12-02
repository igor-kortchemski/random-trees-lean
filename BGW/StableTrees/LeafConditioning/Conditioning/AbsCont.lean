/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.Conditioning.Defs
public import BGW.StableTrees.LeafConditioning.Conditioning.Basics
import BGW.Tree.Forest

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/Conditioning/AbsCont.lean`.

# Proposition 5.2: absolute continuity at the `k`-th leaf

Proposition 5.2 (`prop:abscon`): `treeLeafTime_ne_top_iff`, `treeStopPos_nonneg_and_eq_zero_iff`,
`tree_markov_leafCount`, `tree_markov_leafGe`,
`lintegral_leafCountEvent_treeStopPath_eq_leafGeEvent`,
`lintegral_cond_leafCount_treeStopPath_eq_cond_leafGe`.  The theorems are those
stated in `BGW.StableTrees.LeafConditioning.Conditioning`; they are exported in namespace
`BGW.StableTrees.LeafConditioning.Conditioning.AbsCont` with exactly the types stated there.

Route (purely combinatorial, no strong Markov property of a walk).  A finite plane tree `t` with
`k ≤ λ(t)` is cut at its `k`-th leaf into the prefix word `P = degreePrefixToLeaf k t` of the degree
list
(up to and including the `k`-th leaf, `IsLeafPrefix k P`) and the degree word of a forest of `j =
pendingCountOf P`
trees (`decomp_tree`, `exists_tree`: parsing of the degree list from the right, and the Łukasiewicz
excursion criterion); the weight is multiplicative, `λ(t) = k + λ(forest)`, and `P ↦ t` is
injective (`degreePrefixToLeaf_of_append`).  The total mass of the forests of `j` finite trees is
`1` in the
critical case with `μ 1 ≠ 1` (`forestLeafSetWeight_univ`, from `forestLaw_infinite_null`).  Hence
`tsum_decomp`
reindexes the sum over trees as a sum over prefixes of `degreeWordWeight P` times a sum over
forests, and
`tsum_leafPrefix_eq` follows for every set `E` of admissible forest leaf counts;
`tree_markov_leafCount` is `E = {m}`, `tree_markov_leafGe` is `E = [m, ∞)`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.Conditioning.AbsCont

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning.Conditioning.Basics
open scoped ENNReal Topology Classical

/-- The number of zeros in a list prefix increases by one exactly when the next entry is zero. -/
theorem count_take_succ (ds : List ℕ) (i : ℕ) :
    (ds.take (i + 1)).count 0 = (ds.take i).count 0 + if ds[i]? = some 0 then 1 else 0 := by
  rw [List.take_add_one, List.count_append]
  rcases h : ds[i]? with _ | a
  · simp
  · by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]

/-- The number of zeros in list prefixes is monotone in the prefix length. -/
theorem count_take_mono (ds : List ℕ) {a b : ℕ} (h : a ≤ b) :
    (ds.take a).count 0 ≤ (ds.take b).count 0 := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [count_take_succ]; omega

/-- A zero degree entry with exactly `k - 1` preceding zeros is the time of the `k`-th leaf. -/
theorem treeLeafTime_eq_of {t : PlaneTree} {k i : ℕ} (_hk : 1 ≤ k) (h0 : t.degrees[i]? = some 0)
    (hc : (t.degrees.take i).count 0 + 1 = k) : treeLeafTime t k = i := by
  unfold treeLeafTime
  apply le_antisymm
  · refine iInf₂_le i ?_
    rw [count_take_succ]; simp [h0]; omega
  · refine le_iInf₂ fun i' hi' => ?_
    by_contra hlt
    have hlt' : i' < i := by
      have : (i' : ℕ∞) < i := not_le.1 hlt
      exact_mod_cast this
    have := count_take_mono t.degrees (show i' + 1 ≤ i by omega)
    omega

/-- Every leaf index bounded by the leaf count has a corresponding zero entry and prefix count. -/
theorem exists_treeLeafTime {t : PlaneTree} {k : ℕ} (hk : 1 ≤ k) (hkl : k ≤ t.degreeCount 0) :
    ∃ i : ℕ, treeLeafTime t k = (i : ℕ∞) ∧ t.degrees[i]? = some 0 ∧
      (t.degrees.take i).count 0 + 1 = k := by
  have hex : ∃ i, k ≤ (t.degrees.take (i + 1)).count 0 := by
    refine ⟨t.degrees.length - 1, ?_⟩
    have hpos : 0 < t.degrees.length := by
      rcases Nat.eq_zero_or_pos t.degrees.length with h | h
      · have : t.degrees = [] := List.length_eq_zero_iff.1 h
        have h2 : t.degreeCount 0 = 0 := by simp [PlaneTree.degreeCount, this]
        omega
      · exact h
    rw [show t.degrees.length - 1 + 1 = t.degrees.length by omega, List.take_length]
    exact hkl
  classical
  set T := Nat.find hex with hT
  have hTk : k ≤ (t.degrees.take (T + 1)).count 0 := Nat.find_spec hex
  have hlt : (t.degrees.take T).count 0 < k := by
    rcases Nat.eq_zero_or_pos T with h0 | hpos
    · rw [h0]; simp; omega
    · have := Nat.find_min hex (show T - 1 < T by omega)
      rw [show T - 1 + 1 = T by omega] at this
      omega
  have hel : t.degrees[T]? = some 0 := by
    by_contra hne
    rw [count_take_succ] at hTk
    simp [hne] at hTk
    omega
  have hc : (t.degrees.take T).count 0 + 1 = k := by
    rw [count_take_succ] at hTk
    simp [hel] at hTk
    omega
  exact ⟨T, treeLeafTime_eq_of hk hel hc, hel, hc⟩

/-- The next Łukasiewicz value adds the increment given by the next vertex degree. -/
theorem lukasiewicz_succ (t : PlaneTree) {i d : ℕ} (h : t.degrees[i]? = some d) :
    t.lukasiewicz (i + 1) = t.lukasiewicz i + ((d : ℤ) - 1) := by
  unfold PlaneTree.lukasiewicz
  have h2 : t.increments[i]? = some ((d : ℤ) - 1) := by
    simp [PlaneTree.increments, h]
  rw [List.take_add_one, h2]
  simp

/-- The Łukasiewicz path of a plane tree is nonnegative before its terminal time. -/
theorem lukasiewicz_nonneg (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    0 ≤ t.lukasiewicz i :=
  PlaneTree.sum_take_increments_nonneg t (by simpa using hi)

/-- The Łukasiewicz path of a plane tree ends at `-1` at the tree size. -/
theorem lukasiewicz_size (t : PlaneTree) : t.lukasiewicz t.size = -1 := by
  unfold PlaneTree.lukasiewicz
  rw [← PlaneTree.length_increments, List.take_length]
  exact PlaneTree.sum_increments t

/-- A degree entry that exists has index smaller than the tree size. -/
theorem getElem?_lt_size {t : PlaneTree} {i d : ℕ} (h : t.degrees[i]? = some d) : i < t.size := by
  have := (List.getElem?_eq_some_iff.1 h).1
  simpa using this

/-- The last vertex of a finite tree is a leaf, and the Łukasiewicz path is `0` just before it. -/
theorem last_leaf (t : PlaneTree) :
    t.degrees[t.size - 1]? = some 0 ∧ t.lukasiewicz (t.size - 1) = 0 := by
  have hpos := PlaneTree.size_pos t
  have hlt : t.size - 1 < t.size := by omega
  have hsome : ∃ d, t.degrees[t.size - 1]? = some d := by
    refine ⟨t.degrees[t.size - 1]'(by simpa using hlt), ?_⟩
    exact List.getElem?_eq_getElem _
  obtain ⟨d, hd⟩ := hsome
  have h1 := lukasiewicz_succ t hd
  rw [show t.size - 1 + 1 = t.size by omega, lukasiewicz_size] at h1
  have h2 := lukasiewicz_nonneg t hlt
  have : d = 0 := by omega
  subst this
  exact ⟨hd, by omega⟩

/-- Nonnegativity and vanishing criterion for the pending-tree count. -/
theorem treeStopPos_nonneg_and_eq_zero_iff (t : PlaneTree) {k : ℕ} (hk : 1 ≤ k)
    (hkl : k ≤ t.degreeCount 0) :
    0 ≤ treeStopPos t k ∧ (treeStopPos t k = 0 ↔ k = t.degreeCount 0) := by
  obtain ⟨i, hi, h0, hc⟩ := exists_treeLeafTime hk hkl
  have hilt := getElem?_lt_size h0
  have hsucc := lukasiewicz_succ t h0
  have hpos := lukasiewicz_nonneg t hilt
  have hstop : treeStopPos t k = t.lukasiewicz i := by
    unfold treeStopPos; rw [hi]; rfl
  rw [hstop]
  refine ⟨hpos, ⟨fun hz => ?_, fun hkl' => ?_⟩⟩
  · -- W_i = 0 : the tree ends at the leaf
    have hW : t.lukasiewicz (i + 1) = -1 := by rw [hsucc, hz]; simp
    have hi1 : i + 1 = t.size := by
      by_contra hne
      have := lukasiewicz_nonneg t (show i + 1 < t.size by omega)
      omega
    have : (t.degrees.take (i + 1)).count 0 = t.degreeCount 0 := by
      rw [hi1, ← PlaneTree.length_degrees, List.take_length]; rfl
    rw [count_take_succ] at this
    simp [h0] at this
    omega
  · by_contra hne
    have hW1 : 1 ≤ t.lukasiewicz i := by omega
    have hW : 0 ≤ t.lukasiewicz (i + 1) := by rw [hsucc]; omega
    have hi1 : i + 1 < t.size := by
      by_contra hge
      have hi1' : i + 1 = t.size := by omega
      rw [hi1', lukasiewicz_size] at hW; omega
    obtain ⟨hl0, -⟩ := last_leaf t
    have hmono := count_take_mono t.degrees (show i + 1 ≤ t.size - 1 by omega)
    have hlast := count_take_succ t.degrees (t.size - 1)
    rw [show t.size - 1 + 1 = t.size by omega, ← PlaneTree.length_degrees,
      List.take_length] at hlast
    rw [← PlaneTree.length_degrees] at hmono
    have hc1 := count_take_succ t.degrees i
    simp [h0] at hc1
    simp [hl0] at hlast
    have : t.degreeCount 0 = t.degrees.count 0 := rfl
    rw [PlaneTree.length_degrees] at hmono
    omega


/-- The weight of a finite tree, `∏` of the offspring masses of its outdegrees. -/
noncomputable def treeWeight (μ : PMF ℕ) (t : PlaneTree) : ℝ≥0∞ :=
  PlaneTree.weight (fun d => μ d) t

/-- The plane-tree weight associated with the measure of a PMF is `treeWeight μ`. -/
theorem weight_toMeasure (μ : PMF ℕ) :
    PlaneTree.weight (fun d => μ.toMeasure {d}) = treeWeight μ := by
  funext t
  unfold treeWeight
  congr 1
  funext d
  exact PMF.toMeasure_apply_singleton μ d (measurableSet_singleton _)

/-- The integral of a finite-tree lift over a finite-tree event is its weighted plane-tree
series. -/
theorem lintegral_finiteTreeEvent (μ : PMF ℕ) (Q : PlaneTree → Prop)
    (G : PlaneTree → ℝ≥0∞) :
    ∫⁻ τ in finiteTreeEvent Q, finiteTreeLift G τ ∂bienaymeLaw μ.toMeasure =
      ∑' t, if Q t then G t * treeWeight μ t else 0 := by
  have hS := measurableSet_finiteTreeEvent Q
  have hmeas := measurable_finiteTreeLift G
  rw [← lintegral_indicator hS]
  have hpt : (finiteTreeEvent Q).indicator (finiteTreeLift G) =
      {T : LocallyFinite.Tree | FiniteVertices T}.indicator
        ((finiteTreeEvent Q).indicator (finiteTreeLift G)) := by
    funext T
    by_cases hT : T ∈ finiteTreeEvent Q
    · have : T ∈ {T : LocallyFinite.Tree | FiniteVertices T} := by
        obtain ⟨t, rfl, -⟩ := hT
        exact PlaneTree.finiteVertices_toLocallyFinite t
      simp [Set.indicator_of_mem this]
    · simp only [Set.indicator_apply]; simp [hT]
  rw [hpt, lintegral_indicator measurableSet_finiteVertices]
  have : IsProbabilityMeasure μ.toMeasure := inferInstance
  rw [bienaymeLaw_restrict_finiteVertices, lintegral_sum_measure]
  refine tsum_congr fun t => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (hmeas.indicator hS), weight_toMeasure]
  by_cases hQ : Q t
  · have hm : t.toLocallyFinite ∈ finiteTreeEvent Q := ⟨t, rfl, hQ⟩
    simp [Set.indicator_of_mem hm, hQ, finiteTreeLift_toLocallyFinite, mul_comm]
  · have hm : t.toLocallyFinite ∉ finiteTreeEvent Q := by
      rintro ⟨t', ht', hq⟩
      exact hQ (PlaneTree.toLocallyFinite_injective ht' ▸ hq)
    simp [Set.indicator_of_notMem hm, hQ]

/-! ## Forest sums -/

/-- The total weight of the forests (lists of finite trees) with `j` trees and a total number of
leaves in `E`. -/
noncomputable def forestLeafSetWeight (μ : PMF ℕ) (E : Set ℕ) (j : ℕ) : ℝ≥0∞ :=
  ∑' ts : PlaneForest, if ts.length = j ∧ forestLeafCount ts ∈ E then
    (ts.map (treeWeight μ)).prod else 0

/-- The length-`j` plane-forest series can be reindexed by functions from `Fin j` to plane
trees. -/
theorem tsum_forest_eq_tsum_fin (j : ℕ) (h : PlaneForest → ℝ≥0∞) :
    ∑' ts : PlaneForest, (if ts.length = j then h ts else 0) =
      ∑' f : Fin j → PlaneTree, h (List.ofFn f) := by
  rw [← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma', tsum_eq_single j]
  · simp only [List.equivSigmaTuple_symm_apply, List.length_ofFn, ite_true]
  · intro k hk
    simp [List.equivSigmaTuple_symm_apply, hk]

/-- The forest law of a finite-tree event is the product-weight series over ordered plane
forests. -/
theorem forestLaw_event (μ : PMF ℕ) (j : ℕ) (Q : (Fin j → PlaneTree) → Prop) :
    forestLaw μ j {F | ∃ ts : Fin j → PlaneTree, Q ts ∧
      F = fun i => (ts i).toLocallyFinite} =
      ∑' ts : Fin j → PlaneTree, if Q ts then ∏ i, treeWeight μ (ts i) else 0 := by
  let toLF : (Fin j → PlaneTree) → (Fin j → LocallyFinite.Tree) :=
    fun ts i => (ts i).toLocallyFinite
  have hinj : Function.Injective toLF := by
    intro ts us h
    funext i
    exact PlaneTree.toLocallyFinite_injective (congrFun h i)
  let good : Set (Fin j → PlaneTree) := {ts | Q ts}
  have hevent_eq : {F | ∃ ts : Fin j → PlaneTree, Q ts ∧
      F = fun i => (ts i).toLocallyFinite} =
      ⋃ ts : good, ({toLF ts.1} : Set (Fin j → LocallyFinite.Tree)) := by
    ext F
    constructor
    · rintro ⟨ts, hq, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨ts, hq⟩, rfl⟩
    · intro hF
      obtain ⟨⟨ts, hq⟩, rfl⟩ := Set.mem_iUnion.mp hF
      exact ⟨ts, hq, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun ts : good =>
      ({toLF ts.1} : Set (Fin j → LocallyFinite.Tree))) := by
    intro ts us hne
    apply Set.disjoint_singleton.mpr
    intro hEq
    apply hne
    apply Subtype.ext
    exact hinj hEq
  unfold forestLaw
  rw [hevent_eq, measure_iUnion hdisj (fun _ => measurableSet_singleton _)]
  calc
    ∑' ts : good, Measure.pi (fun _ : Fin j => bienaymeLaw μ.toMeasure) {toLF ts.1} =
        ∑' ts : good, ∏ i, treeWeight μ (ts.1 i) := by
      refine tsum_congr fun ts => ?_
      rw [Measure.pi_singleton]
      apply Finset.prod_congr rfl
      intro i _
      rw [bienaymeLaw_toLocallyFinite, weight_toMeasure]
    _ = ∑' ts : Fin j → PlaneTree, if Q ts then ∏ i, treeWeight μ (ts i) else 0 := by
      rw [tsum_subtype good (fun ts => ∏ i, treeWeight μ (ts i))]
      refine tsum_congr fun ts => ?_
      by_cases h : Q ts <;> simp [Set.indicator, good, h]

/-- The weight `forestLeafSetWeight μ E j` is the forest law of total leaf count belonging to `E`.
-/
theorem forestLeafSetWeight_eq_forestLaw (μ : PMF ℕ) (E : Set ℕ) (j : ℕ) :
    forestLeafSetWeight μ E j = forestLaw μ j {F | ∃ ts : Fin j → PlaneTree,
      (∑ i, (ts i).degreeCount 0) ∈ E ∧
      F = fun i => (ts i).toLocallyFinite} := by
  rw [forestLaw_event, forestLeafSetWeight]
  have : ∀ ts : PlaneForest, (if ts.length = j ∧ forestLeafCount ts ∈ E then
      (ts.map (treeWeight μ)).prod else 0) =
      if ts.length = j then
        (if forestLeafCount ts ∈ E then (ts.map (treeWeight μ)).prod else 0) else 0 := by
    intro ts;
    by_cases h1 : ts.length = j <;> by_cases h2 : forestLeafCount ts ∈ E <;> simp [h1, h2]
  simp_rw [this]
  rw [tsum_forest_eq_tsum_fin j
    (fun ts => if forestLeafCount ts ∈ E then (ts.map (treeWeight μ)).prod else 0)]
  refine tsum_congr fun f => ?_
  simp only [forestLeafCount, List.map_ofFn, List.sum_ofFn, List.prod_ofFn]
  rfl

/-- The exact leaf-count probability `psi μ m j` is the forest weight at singleton `{m}`. -/
theorem psi_eq_forestLeafSetWeight (μ : PMF ℕ) (m j : ℕ) : psi μ m j = forestLeafSetWeight μ {m} j
    := by
  rw [forestLeafSetWeight_eq_forestLaw]
  unfold psi
  congr 1
  ext F
  simp only [forestLeafCountEvent, forestEvent, Set.mem_iUnion, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, ts, -, h2, rfl⟩
    exact ⟨ts, h2, rfl⟩
  · rintro ⟨ts, h2, rfl⟩
    exact ⟨_, ts, rfl, h2, rfl⟩

/-- The leaf-tail probability `psiStar μ m j` is the forest weight over `Set.Ici m`. -/
theorem psiStar_eq_forestLeafSetWeight (μ : PMF ℕ) (m j : ℕ) : psiStar μ m j = forestLeafSetWeight μ
    (Set.Ici m) j := by
  rw [forestLeafSetWeight_eq_forestLaw]
  unfold psiStar
  congr 1
  ext F
  simp only [forestLeafGeEvent, forestEvent, Set.mem_ofPred_eq,
    Set.mem_Ici]
  constructor
  · rintro ⟨p, m', hm, ts, -, h2, rfl⟩
    exact ⟨ts, h2 ▸ hm, rfl⟩
  · rintro ⟨ts, h2, rfl⟩
    exact ⟨_, _, h2, ts, rfl, rfl, rfl⟩

/-- For critical nondegenerate offspring, the forest weight over all leaf counts is one. -/
theorem forestLeafSetWeight_univ {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) (j : ℕ) :
    forestLeafSetWeight μ Set.univ j = 1 := by
  rw [forestLeafSetWeight_eq_forestLaw]
  have hP : IsProbabilityMeasure (forestLaw μ j) := by unfold forestLaw; infer_instance
  apply le_antisymm prob_le_one
  have hnull := forestLaw_infinite_null hc hne j
  calc (1 : ℝ≥0∞) = forestLaw μ j Set.univ := measure_univ.symm
    _ ≤ forestLaw μ j ({F | ∃ i, ¬ FiniteVertices (F i)} ∪
        {F | ∃ ts : Fin j → PlaneTree, (∑ i, (ts i).degreeCount 0) ∈ Set.univ ∧
          F = fun i => (ts i).toLocallyFinite}) := by
      refine measure_mono fun F _ => ?_
      by_cases h : ∃ i, ¬ FiniteVertices (F i)
      · exact Or.inl h
      · right
        push Not at h
        choose ts hts using fun i => (exists_toLocallyFinite_iff (F i)).2 (h i)
        exact ⟨ts, Set.mem_univ _, funext fun i => (hts i).symm⟩
    _ ≤ _ + _ := measure_union_le _ _
    _ = _ := by rw [hnull, zero_add]



/-- `W` of a word of offspring numbers: `∑ (d - 1)`. -/
def degreeWordSum (P : List ℕ) : ℤ := (P.map fun d : ℕ => (d : ℤ) - 1).sum

/-- `P` is a prefix of a Łukasiewicz word up to the `k`-th leaf. -/
def IsLeafPrefix (k : ℕ) (P : List ℕ) : Prop :=
  P.count 0 = k ∧ P.getLast? = some 0 ∧ ∀ i < P.length, 0 ≤ degreeWordSum (P.take i)

/-- The number of pending trees determined by a prefix. -/
def pendingCountOf (P : List ℕ) : ℕ := (degreeWordSum P + 1).toNat

/-- The degree prefix through the `k`-th leaf. -/
noncomputable def degreePrefixToLeaf (k : ℕ) (t : PlaneTree) : List ℕ :=
  t.degrees.take ((treeLeafTime t k).toNat + 1)

/-- The Łukasiewicz path associated with a degree prefix. -/
def degreePrefixPath (P : List ℕ) : List ℤ := (List.range P.length).map fun i => degreeWordSum
    (P.take i)

/-- The weighted path sum is additive under concatenation. -/
theorem degreeWordSum_append (P Q : List ℕ) : degreeWordSum (P ++ Q) = degreeWordSum P +
    degreeWordSum Q := by
  simp [degreeWordSum, List.map_append, List.sum_append]

/-- The weighted path sum equals the ordinary sum minus the list length. -/
theorem degreeWordSum_eq (P : List ℕ) : degreeWordSum P = (P.sum : ℤ) - P.length := by
  induction P with
  | nil => simp [degreeWordSum]
  | cons d P ih =>
    simp only [degreeWordSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]; push_cast; ring

/-- Appending one degree entry updates the weighted prefix sum by that degree minus one. -/
theorem degreeWordSum_take_add_one (P : List ℕ) {i d : ℕ} (h : P[i]? = some d) :
    degreeWordSum (P.take (i + 1)) = degreeWordSum (P.take i) + ((d : ℤ) - 1) := by
  rw [List.take_add_one, h]
  simp [degreeWordSum]

/-- The Łukasiewicz prefix is the weighted sum of the degree prefix. -/
theorem lukasiewicz_eq_degreeWordSum (t : PlaneTree) (i : ℕ) :
    t.lukasiewicz i = degreeWordSum (t.degrees.take i) := by
  simp [PlaneTree.lukasiewicz, PlaneTree.increments, degreeWordSum, List.map_take]

/-- Forest increments are obtained by subtracting one from every vertex degree. -/
theorem forest_increments_eq (ts : PlaneForest) :
    PlaneForest.increments ts = (PlaneForest.degrees ts).map (fun d : ℕ => (d : ℤ) - 1) := by
  simp [PlaneForest.increments, PlaneForest.degrees, List.map_flatten,
    List.map_map, Function.comp_def]
  rfl

/-- The weighted degree sum of a forest is minus its number of trees. -/
theorem degreeWordSum_forest (ts : PlaneForest) : degreeWordSum (PlaneForest.degrees ts) =
    -(ts.length : ℤ) := by
  have := PlaneForest.sum_increments ts
  rw [forest_increments_eq] at this
  exact this

/-- The prefix decomposition satisfies `IsLeafPrefix` and determines both the stopped path and
pending-tree count. -/
theorem degreePrefixToLeaf_spec {t : PlaneTree} {k : ℕ} (hk : 1 ≤ k) (hkl : k ≤ t.degreeCount 0) :
    IsLeafPrefix k (degreePrefixToLeaf k t) ∧ treeStopPath t k = degreePrefixPath
      (degreePrefixToLeaf k t) ∧
      pendingTrees t k = pendingCountOf (degreePrefixToLeaf k t) := by
  obtain ⟨i, hi, h0, hc⟩ := exists_treeLeafTime hk hkl
  have hT : (treeLeafTime t k).toNat = i := by rw [hi]; rfl
  have hilt := getElem?_lt_size h0
  have hlen : (t.degrees.take (i + 1)).length = i + 1 := by
    rw [List.length_take, PlaneTree.length_degrees]; omega
  have hpre : degreePrefixToLeaf k t = t.degrees.take (i + 1) := by unfold degreePrefixToLeaf; rw
    [hT]
  have hw : ∀ i' ≤ i, degreeWordSum ((t.degrees.take (i + 1)).take i') = t.lukasiewicz i' := by
    intro i' hi'
    rw [lukasiewicz_eq_degreeWordSum, List.take_take, min_eq_left (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpre]
    refine ⟨?_, ?_, ?_⟩
    · rw [count_take_succ]; simp [h0]; omega
    · rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega)]
      exact h0
    · intro i' hi'
      rw [hlen] at hi'
      rw [hw i' (by omega)]
      exact lukasiewicz_nonneg t (by omega)
  · rw [hpre]
    unfold treeStopPath degreePrefixPath
    rw [hT, hlen]
    refine List.map_congr_left fun i' hi' => ?_
    rw [hw i' (by have := List.mem_range.1 hi'; omega)]
  · rw [hpre]
    unfold pendingTrees treeStopPos pendingCountOf
    rw [hT, degreeWordSum_take_add_one _ h0, ← lukasiewicz_eq_degreeWordSum]
    simp


/-- A tree whose degree list extends an `IsLeafPrefix` prefix has that prefix as its canonical
stopped
prefix. -/
theorem degreePrefixToLeaf_of_append {t : PlaneTree} {k : ℕ} {P S : List ℕ} (hk : 1 ≤ k) (hP :
    IsLeafPrefix k P)
    (ht : t.degrees = P ++ S) :
    k ≤ t.degreeCount 0 ∧ treeLeafTime t k = ((P.length - 1 : ℕ) : ℕ∞) ∧
      degreePrefixToLeaf k t = P := by
  obtain ⟨hcount, hlast, -⟩ := hP
  have hPne : P ≠ [] := by
    rintro rfl
    simp at hcount; omega
  have hL : 1 ≤ P.length := List.length_pos_iff.2 hPne
  have hPl : P[P.length - 1]? = some 0 := by
    rw [← List.getLast?_eq_getElem?]; exact hlast
  have hPfull : P.take (P.length - 1 + 1) = P := by
    rw [show P.length - 1 + 1 = P.length by omega, List.take_length]
  have hc1 := count_take_succ P (P.length - 1)
  rw [hPfull, hPl] at hc1
  simp at hc1
  have hdl : t.degrees[P.length - 1]? = some 0 := by
    rw [ht, List.getElem?_append_left (by omega)]; exact hPl
  have htake : t.degrees.take (P.length - 1) = P.take (P.length - 1) := by
    rw [ht, List.take_append_of_le_length (by omega)]
  have hT : treeLeafTime t k = ((P.length - 1 : ℕ) : ℕ∞) :=
    treeLeafTime_eq_of hk hdl (by rw [htake]; omega)
  refine ⟨?_, hT, ?_⟩
  · have : t.degreeCount 0 = P.count 0 + S.count 0 := by
      show t.degrees.count 0 = _
      rw [ht, List.count_append]
    omega
  · unfold degreePrefixToLeaf
    rw [hT, ht]
    simp only [ENat.toNat_natCast]
    rw [show P.length - 1 + 1 = P.length by omega]
    exact List.take_left' rfl

/-- The pending-tree count of an `IsLeafPrefix` prefix is its weighted sum plus one. -/
theorem pendingCountOf_cast {k : ℕ} {P : List ℕ} (hP : IsLeafPrefix k P) : (pendingCountOf P : ℤ) =
    degreeWordSum P + 1 := by
  obtain ⟨hcount, hlast, hnn⟩ := hP
  have hPne : P ≠ [] := by
    rintro rfl
    simp at hlast
  have hL : 1 ≤ P.length := List.length_pos_iff.2 hPne
  have hPl : P[P.length - 1]? = some 0 := by
    rw [← List.getLast?_eq_getElem?]; exact hlast
  have h1 := degreeWordSum_take_add_one P hPl
  rw [show P.length - 1 + 1 = P.length by omega, List.take_length] at h1
  have h2 := hnn (P.length - 1) (by omega)
  unfold pendingCountOf
  rw [Int.toNat_of_nonneg (by omega)]

/-- The weighted sum is the sum of the integer degree increments. -/
theorem degreeWordSum_def (P : List ℕ) : degreeWordSum P = (P.map fun d : ℕ => (d : ℤ) - 1).sum :=
    rfl

/-- Every `IsLeafPrefix` prefix can be completed by a forest of the prescribed pending-tree count.
-/
theorem exists_tree {k : ℕ} {P : List ℕ} (hP : IsLeafPrefix k P) (ts : PlaneForest)
    (hl : ts.length = pendingCountOf P) : ∃ t : PlaneTree, t.degrees = P ++ PlaneForest.degrees ts
      := by
  have hj := pendingCountOf_cast hP
  obtain ⟨-, -, hnn⟩ := hP
  have hexc : IsTreeExcursion ((P ++ PlaneForest.degrees ts).map fun d : ℕ => (d : ℤ) - 1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
      omega
    · have := degreeWordSum_append P (PlaneForest.degrees ts)
      rw [degreeWordSum_forest] at this
      rw [← degreeWordSum_def, this]
      omega
    · intro i hi
      rw [← List.map_take, ← degreeWordSum_def]
      by_cases hiP : i < P.length
      · rw [List.take_append_of_le_length hiP.le]
        exact hnn i hiP
      · rw [List.take_append, List.take_of_length_le (by omega), degreeWordSum_append]
        have hsz : (PlaneForest.degrees ts).length = PlaneForest.size ts := by
          have := congrArg List.length (forest_increments_eq ts)
          simpa using this.symm
        have hgt := PlaneForest.sum_take_increments_gt ts
          (i := i - P.length) (by
            rw [PlaneForest.length_increments]
            rw [List.length_map] at hi
            simp at hi
            omega)
        rw [forest_increments_eq, ← List.map_take, ← degreeWordSum_def] at hgt
        omega
  obtain ⟨t, ht⟩ := PlaneTree.exists_ofIncrements?_eq_some _ hexc
  have hinc := PlaneTree.increments_ofIncrements? ht
  refine ⟨t, ?_⟩
  unfold PlaneTree.increments at hinc
  exact (List.map_injective_iff.2 (fun a b h => by simp at h; omega)) hinc


/-- Successful degree decoding after a prefix implies successful decoding of the suffix. -/
theorem ofDegrees_append_isSome (P S : List ℕ) :
    (PlaneForest.ofDegrees? (P ++ S)).isSome → (PlaneForest.ofDegrees? S).isSome := by
  induction P with
  | nil => simp
  | cons d P ih =>
    intro h
    rw [List.cons_append, PlaneForest.ofDegrees?_cons] at h
    cases hh : PlaneForest.ofDegrees? (P ++ S) with
    | none => simp [hh] at h
    | some a => exact ih (by simp [hh])

/-- A tree with at least `k` leaves decomposes into its stopped prefix and a pending forest. -/
theorem decomp_tree {t : PlaneTree} {k : ℕ} (hk : 1 ≤ k) (hkl : k ≤ t.degreeCount 0) :
    ∃ ts : PlaneForest, ts.length = pendingCountOf (degreePrefixToLeaf k t) ∧
      t.degrees = degreePrefixToLeaf k t ++ PlaneForest.degrees ts := by
  obtain ⟨hP, -, -⟩ := degreePrefixToLeaf_spec hk hkl
  have hj := pendingCountOf_cast hP
  set P := degreePrefixToLeaf k t with hPdef
  set S := t.degrees.drop ((treeLeafTime t k).toNat + 1) with hS
  have ht : t.degrees = P ++ S := by
    rw [hPdef, hS]; unfold degreePrefixToLeaf; exact (List.take_append_drop _ _).symm
  have h1 : PlaneForest.ofDegrees? t.degrees = some [t] := by
    simpa using PlaneForest.ofDegrees?_degrees [t]
  have h2 : (PlaneForest.ofDegrees? S).isSome :=
    ofDegrees_append_isSome P S (by rw [← ht, h1]; rfl)
  obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.1 h2
  have h3 := PlaneForest.degrees_of_ofDegrees?_eq_some hts
  have h4 := PlaneForest.length_add_sum_of_ofDegrees?_eq_some hts
  refine ⟨ts, ?_, by rw [ht, h3]⟩
  have h5 := PlaneTree.sum_degrees_add_one t
  rw [← PlaneTree.length_degrees] at h5
  rw [ht] at h5
  simp only [List.sum_append, List.length_append] at h5
  have h6 := degreeWordSum_eq P
  have : (pendingCountOf P : ℤ) = ts.length := by
    rw [hj, h6]; omega
  exact_mod_cast this.symm


/-- The weight of a word of degrees. -/
noncomputable def degreeWordWeight (μ : PMF ℕ) (P : List ℕ) : ℝ≥0∞ := (P.map fun d => μ d).prod

/-- The product of degree probabilities over a forest equals the product of its subtree weights. -/
theorem prod_forest_degrees (μ : PMF ℕ) (ts : PlaneForest) :
    ((PlaneForest.degrees ts).map fun d => μ d).prod = (ts.map (treeWeight μ)).prod := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [PlaneForest.degrees_cons, List.map_append, List.prod_append, ih, List.map_cons,
      List.prod_cons]
    rfl

/-- The number of zero degrees in a forest is its total leaf count. -/
theorem count_forest_degrees (ts : PlaneForest) :
    (PlaneForest.degrees ts).count 0 = forestLeafCount ts := by
  induction ts with
  | nil => simp [forestLeafCount]
  | cons t ts ih =>
    rw [PlaneForest.degrees_cons, List.count_append, ih]
    simp [forestLeafCount, PlaneTree.degreeCount]

/-- The stopped-prefix and pending-forest decomposition turns a tree series into a double
series. -/
theorem tsum_decomp (μ : PMF ℕ) {k : ℕ} (hk : 1 ≤ k) (Ψ : List ℕ → ℕ → ℝ≥0∞) :
    ∑' t : PlaneTree, (if k ≤ t.degreeCount 0 then
        Ψ (degreePrefixToLeaf k t) (t.degreeCount 0 - k) * treeWeight μ t else 0) =
      ∑' P : List ℕ, if IsLeafPrefix k P then degreeWordWeight μ P *
        ∑' ts : PlaneForest, (if ts.length = pendingCountOf P then
          Ψ P (forestLeafCount ts) * (ts.map (treeWeight μ)).prod else 0) else 0 := by
  let s : Set (List ℕ × PlaneForest) := {p | IsLeafPrefix k p.1 ∧ p.2.length = pendingCountOf p.1}
  let ι : s → PlaneTree := fun x => Classical.choose (exists_tree x.2.1 x.1.2 x.2.2)
  have hι : ∀ x, (ι x).degrees = x.1.1 ++ PlaneForest.degrees x.1.2 :=
    fun x => Classical.choose_spec (exists_tree x.2.1 x.1.2 x.2.2)
  have hpre : ∀ x, degreePrefixToLeaf k (ι x) = x.1.1 := fun x => (degreePrefixToLeaf_of_append hk
    x.2.1 (hι x)).2.2
  have hlam : ∀ x : s, (ι x).degreeCount 0 = k + forestLeafCount x.1.2 := by
    intro x
    show (ι x).degrees.count 0 = _
    rw [hι, List.count_append, count_forest_degrees, x.2.1.1]
  have hwt : ∀ x : s, treeWeight μ (ι x) = degreeWordWeight μ x.1.1 * (x.1.2.map (treeWeight
    μ)).prod := by
    intro x
    show ((ι x).degrees.map fun d => μ d).prod = _
    rw [hι, List.map_append, List.prod_append, prod_forest_degrees]
    rfl
  have hinj : Function.Injective ι := by
    intro x y h
    have h1 : x.1.1 = y.1.1 := by rw [← hpre x, ← hpre y, h]
    have h2 : PlaneForest.degrees x.1.2 = PlaneForest.degrees y.1.2 := by
      have := hι x
      rw [h, hι y, h1] at this
      exact (List.append_cancel_left this).symm
    exact Subtype.ext (Prod.ext h1 (PlaneForest.degrees_injective h2))
  set f : PlaneTree → ℝ≥0∞ := fun t => if k ≤ t.degreeCount 0 then
        Ψ (degreePrefixToLeaf k t) (t.degreeCount 0 - k) * treeWeight μ t else 0 with hf
  have hsupp : Function.support f ⊆ Set.range ι := by
    intro t ht
    have hkl : k ≤ t.degreeCount 0 := by
      by_contra h
      exact ht (by simp [hf, h])
    obtain ⟨ts, hl, hts⟩ := decomp_tree hk hkl
    obtain ⟨hP, -, -⟩ := degreePrefixToLeaf_spec hk hkl
    refine ⟨⟨(degreePrefixToLeaf k t, ts), hP, hl⟩, ?_⟩
    exact PlaneTree.degrees_injective (by rw [hι]; exact hts.symm)
  rw [← hinj.tsum_eq hsupp]
  have hfx : ∀ x : s, f (ι x) = Ψ x.1.1 (forestLeafCount x.1.2) *
      (degreeWordWeight μ x.1.1 * (x.1.2.map (treeWeight μ)).prod) := by
    intro x
    have hk' : k ≤ (ι x).degreeCount 0 := by rw [hlam]; omega
    simp only [hf, ite_eq_left hk', hpre, hlam, hwt]
    congr 2
    omega
  simp_rw [hfx]
  rw [tsum_subtype s (fun p => Ψ p.1 (forestLeafCount p.2) * (degreeWordWeight μ p.1 * (p.2.map
    (treeWeight μ)).prod)),
    ENNReal.tsum_prod']
  refine tsum_congr fun P => ?_
  by_cases hP : IsLeafPrefix k P
  · rw [ite_eq_left hP, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ts => ?_
    by_cases hl : ts.length = pendingCountOf P
    · have : (P, ts) ∈ s := ⟨hP, hl⟩
      simp only [Set.indicator_of_mem this, ite_eq_left hl]
      ring
    · have : (P, ts) ∉ s := fun h => hl h.2
      simp only [Set.indicator_of_notMem this, ite_eq_right hl, mul_zero]
  · rw [ite_eq_right hP]
    refine ENNReal.tsum_eq_zero.2 fun ts => ?_
    have : (P, ts) ∉ s := fun h => hP h.1
    exact Set.indicator_of_notMem this _


/-- Forest-sum form of the leaf-prefix Markov identity. -/
theorem tsum_leafPrefix_eq {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) {k : ℕ}
    (hk : 1 ≤ k)
    (E : Set ℕ) (Φ : List ℕ → ℝ≥0∞) :
    ∑' t : PlaneTree, (if k ≤ t.degreeCount 0 ∧ t.degreeCount 0 - k ∈ E then
        Φ (degreePrefixToLeaf k t) * treeWeight μ t else 0) =
      ∑' t : PlaneTree, (if k ≤ t.degreeCount 0 then
        Φ (degreePrefixToLeaf k t) * forestLeafSetWeight μ E (pendingCountOf (degreePrefixToLeaf k
          t)) * treeWeight μ t else 0) := by
  have h1 := tsum_decomp μ hk (fun P c => if c ∈ E then Φ P else 0)
  have h2 := tsum_decomp μ hk (fun P _ => Φ P * forestLeafSetWeight μ E (pendingCountOf P))
  have e1 : ∀ t : PlaneTree, (if k ≤ t.degreeCount 0 ∧ t.degreeCount 0 - k ∈ E then
        Φ (degreePrefixToLeaf k t) * treeWeight μ t else 0) =
      (if k ≤ t.degreeCount 0 then
        (fun P c => if c ∈ E then Φ P else 0) (degreePrefixToLeaf k t) (t.degreeCount 0 - k) *
          treeWeight μ t
          else 0) := by
    intro t
    by_cases h1 : k ≤ t.degreeCount 0 <;> by_cases h2 : t.degreeCount 0 - k ∈ E <;>
      simp [h1, h2]
  have e2 : ∀ t : PlaneTree, (if k ≤ t.degreeCount 0 then
        Φ (degreePrefixToLeaf k t) * forestLeafSetWeight μ E (pendingCountOf (degreePrefixToLeaf k
          t)) * treeWeight μ t else 0) =
      (if k ≤ t.degreeCount 0 then
        (fun P (_ : ℕ) => Φ P * forestLeafSetWeight μ E (pendingCountOf P)) (degreePrefixToLeaf k t)
          (t.degreeCount 0 - k) * treeWeight μ t
          else 0) := fun t => rfl
  rw [tsum_congr e1, tsum_congr e2, h1, h2]
  refine tsum_congr fun P => ?_
  by_cases hP : IsLeafPrefix k P
  · simp only [ite_eq_left hP]
    congr 1
    have a1 : ∑' ts : PlaneForest, (if ts.length = pendingCountOf P then
        (if forestLeafCount ts ∈ E then Φ P else 0) * (ts.map (treeWeight μ)).prod else 0) =
        Φ P * forestLeafSetWeight μ E (pendingCountOf P) := by
      unfold forestLeafSetWeight
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun ts => ?_
      by_cases h1 : ts.length = pendingCountOf P <;> by_cases h2 : forestLeafCount ts ∈ E <;> simp
        [h1, h2]
    have a2 : ∑' ts : PlaneForest, (if ts.length = pendingCountOf P then
        Φ P * forestLeafSetWeight μ E (pendingCountOf P) * (ts.map (treeWeight μ)).prod else 0) = Φ
          P * forestLeafSetWeight μ E (pendingCountOf P) := by
      have := forestLeafSetWeight_univ hc hne (pendingCountOf P)
      unfold forestLeafSetWeight at this
      simp only [Set.mem_univ, and_true] at this
      have e : ∀ ts : PlaneForest, (if ts.length = pendingCountOf P then
          Φ P * forestLeafSetWeight μ E (pendingCountOf P) * (ts.map (treeWeight μ)).prod else 0) =
          Φ P * forestLeafSetWeight μ E (pendingCountOf P) * (if ts.length = pendingCountOf P then
            (ts.map (treeWeight μ)).prod else 0) := by
        intro ts; by_cases h : ts.length = pendingCountOf P <;> simp [h]
      rw [tsum_congr e, ENNReal.tsum_mul_left, this, mul_one]
    rw [a1, a2]
  · simp only [ite_eq_right hP]


/-- Integral form of the leaf-prefix Markov identity for a general leaf event. -/
theorem lintegral_leafPrefix_eq {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    (E : Set ℕ) (Q : PlaneTree → Prop)
    (hQ : ∀ t : PlaneTree, k ≤ t.degreeCount 0 → (Q t ↔ t.degreeCount 0 - k ∈ E))
    (hQk : ∀ t : PlaneTree, Q t → k ≤ t.degreeCount 0)
    (F : List ℤ → ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    ∫⁻ τ in finiteTreeEvent Q, finiteTreeLift
        (fun t => F (treeStopPath t k) * g (pendingTrees t k)) τ ∂bienaymeLaw μ.toMeasure =
      ∫⁻ τ in leafGeEvent k, finiteTreeLift
        (fun t => F (treeStopPath t k) * (g (pendingTrees t k) * forestLeafSetWeight μ E
          (pendingTrees t k))) τ
          ∂bienaymeLaw μ.toMeasure := by
  have hlg : leafGeEvent k = finiteTreeEvent (fun t : PlaneTree => k ≤ t.degreeCount 0) := rfl
  rw [lintegral_finiteTreeEvent, hlg, lintegral_finiteTreeEvent]
  calc _ = ∑' t : PlaneTree, (if k ≤ t.degreeCount 0 ∧ t.degreeCount 0 - k ∈ E then
          (fun P => F (degreePrefixPath P) * g (pendingCountOf P)) (degreePrefixToLeaf k t) *
            treeWeight μ t else 0) := by
        refine tsum_congr fun t => ?_
        by_cases hkl : k ≤ t.degreeCount 0
        · obtain ⟨-, hpath, hpend⟩ := degreePrefixToLeaf_spec hk hkl
          have hq : Q t ↔ t.degreeCount 0 - k ∈ E := hQ t hkl
          by_cases h : t.degreeCount 0 - k ∈ E
          · simp [hq.2 h, h, hkl, hpath, hpend]
          · simp [h, mt hq.1 h, hkl]
        · have : ¬ Q t := fun h => hkl (hQk t h)
          simp [hkl, this]
    _ = ∑' t : PlaneTree, (if k ≤ t.degreeCount 0 then
          (fun P => F (degreePrefixPath P) * g (pendingCountOf P)) (degreePrefixToLeaf k t) *
            forestLeafSetWeight μ E (pendingCountOf (degreePrefixToLeaf k t)) * treeWeight μ t
            else 0) := tsum_leafPrefix_eq hc hne hk E (fun P => F (degreePrefixPath P) * g
              (pendingCountOf P))
    _ = _ := by
        refine tsum_congr fun t => ?_
        by_cases hkl : k ≤ t.degreeCount 0
        · obtain ⟨-, hpath, hpend⟩ := degreePrefixToLeaf_spec hk hkl
          simp only [hkl, ite_true, hpath, hpend]
          ring
        · simp [hkl]


/-- Leaf-prefix Markov identity conditioned on an exact total leaf count. -/
theorem tree_markov_leafCount {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) {k : ℕ}
    (hk : 1 ≤ k)
    (m : ℕ) (F : List ℤ → ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    ∫⁻ τ in leafCountEvent (k + m), finiteTreeLift
        (fun t => F (treeStopPath t k) * g (pendingTrees t k)) τ ∂bienaymeLaw μ.toMeasure =
      ∫⁻ τ in leafGeEvent k, finiteTreeLift
        (fun t => F (treeStopPath t k) * (g (pendingTrees t k) * psi μ m (pendingTrees t k))) τ
          ∂bienaymeLaw μ.toMeasure := by
  have h := lintegral_leafPrefix_eq hc hne hk {m} (fun t : PlaneTree => t.degreeCount 0 = k + m)
    (fun t ht => by simp only [Set.mem_singleton_iff]; omega) (fun t ht => by omega) F g
  simp only [psi_eq_forestLeafSetWeight]
  exact h

/-- Leaf-prefix Markov identity conditioned on a lower leaf-count bound. -/
theorem tree_markov_leafGe {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) {k : ℕ}
    (hk : 1 ≤ k)
    (m : ℕ) (F : List ℤ → ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    ∫⁻ τ in leafGeEvent (k + m), finiteTreeLift
        (fun t => F (treeStopPath t k) * g (pendingTrees t k)) τ ∂bienaymeLaw μ.toMeasure =
      ∫⁻ τ in leafGeEvent k, finiteTreeLift
        (fun t => F (treeStopPath t k) *
          (g (pendingTrees t k) * psiStar μ m (pendingTrees t k))) τ
          ∂bienaymeLaw μ.toMeasure := by
  have h := lintegral_leafPrefix_eq hc hne hk (Set.Ici m) (fun t : PlaneTree => k + m ≤
    t.degreeCount 0)
    (fun t ht => by simp only [Set.mem_Ici]; omega) (fun t ht => by omega) F g
  simp only [psiStar_eq_forestLeafSetWeight]
  exact h

/-- The exact leaf probability divided by its tail and multiplied back recovers the exact
probability. -/
theorem psi_div_mul (μ : PMF ℕ) (m j : ℕ) :
    psi μ m j / psiStar μ m j * psiStar μ m j = psi μ m j := by
  by_cases h : psiStar μ m j = 0
  · have : psi μ m j = 0 := le_antisymm ((psi_le_psiStar μ m j).trans h.le) zero_le
    simp [h, this]
  · exact ENNReal.div_mul_cancel h (psiStar_ne_top μ m j)

/-- Unnormalized absolute-continuity identity at the `k`-th leaf. -/
theorem lintegral_leafCountEvent_treeStopPath_eq_leafGeEvent {μ : PMF ℕ} (hc : IsCritical μ) (hne :
    μ 1 ≠ 1) {n k : ℕ}
    (hk1 : 1 ≤ k)
    (hkn : k < n) (f : List ℤ → ℝ≥0∞) :
    ∫⁻ τ in leafCountEvent n, finiteTreeLift (fun t => f (treeStopPath t k)) τ
        ∂bienaymeLaw μ.toMeasure =
      ∫⁻ τ in leafGeEvent n, finiteTreeLift
        (fun t => f (treeStopPath t k) *
          (psi μ (n - k) (pendingTrees t k) / psiStar μ (n - k) (pendingTrees t k))) τ
          ∂bienaymeLaw μ.toMeasure := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have h1 := tree_markov_leafCount hc hne hk1 m f (fun _ => 1)
  have h2 := tree_markov_leafGe hc hne hk1 m f (fun j => psi μ m j / psiStar μ m j)
  simp only [mul_one] at h1
  rw [h1, h2]
  congr 2
  funext τ
  congr 1
  funext t
  rw [psi_div_mul, one_mul]

/-- Extended-nonnegative-real quotients satisfy the displayed product identity under finiteness
and zero compatibility. -/
theorem ennreal_div_div (x y a b : ℝ≥0∞) (hyT : y ≠ ⊤)
    (hxy : y = 0 → x = 0) : (x / a) / (y / b) = (x / y) * (b / a) := by
  by_cases hy : y = 0
  · simp [hy, hxy hy]
  · rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hy) (Or.inl hyT), inv_inv]
    simp only [div_eq_mul_inv]
    ring

/-- Constant multiplication commutes with lifting a finite-tree functional to locally finite
trees. -/
theorem finiteTreeLift_const_mul (c : ℝ≥0∞) (G : PlaneTree → ℝ≥0∞)
    (τ : LocallyFinite.Tree) :
    finiteTreeLift (fun t => c * G t) τ = c * finiteTreeLift G τ := by
  unfold finiteTreeLift
  split_ifs <;> simp

/-- Proposition 5.2: absolute continuity at the `k`-th leaf. -/
theorem lintegral_cond_leafCount_treeStopPath_eq_cond_leafGe {μ : PMF ℕ} (hc : IsCritical μ) (hne :
    μ 1 ≠ 1) {n k : ℕ}
    (hk1 : 1 ≤ k)
    (hkn : k < n) (f : List ℤ → ℝ≥0∞) :
    ∫⁻ τ, finiteTreeLift (fun t => f (treeStopPath t k)) τ
        ∂((bienaymeLaw μ.toMeasure)[|leafCountEvent n]) =
      ∫⁻ τ, finiteTreeLift
        (fun t => f (treeStopPath t k) *
          ((psi μ (n - k) (pendingTrees t k) / psi μ n 1) /
            (psiStar μ (n - k) (pendingTrees t k) / psiStar μ n 1))) τ
        ∂((bienaymeLaw μ.toMeasure)[|leafGeEvent n]) := by
  have core := lintegral_leafCountEvent_treeStopPath_eq_leafGeEvent hc hne hk1 hkn f
  have hν : IsProbabilityMeasure (bienaymeLaw μ.toMeasure) := inferInstance
  have hpsi : psi μ n 1 = bienaymeLaw μ.toMeasure (leafCountEvent n) := psi_one μ n
  have hpsis : psiStar μ n 1 = bienaymeLaw μ.toMeasure (leafGeEvent n) := psiStar_one μ n
  have hb0 : psiStar μ n 1 ≠ 0 := by rw [hpsis]; exact leafGeEvent_ne_zero hc hne n
  have hbT : psiStar μ n 1 ≠ ⊤ := psiStar_ne_top μ n 1
  have hcA : (bienaymeLaw μ.toMeasure)[|leafCountEvent n] =
      (psi μ n 1)⁻¹ • (bienaymeLaw μ.toMeasure).restrict (leafCountEvent n) := by
    rw [hpsi]; rfl
  have hcB : (bienaymeLaw μ.toMeasure)[|leafGeEvent n] =
      (psiStar μ n 1)⁻¹ • (bienaymeLaw μ.toMeasure).restrict (leafGeEvent n) := by
    rw [hpsis]; rfl
  rw [hcA, hcB, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  have hxy : ∀ j : ℕ, psiStar μ (n - k) j = 0 → psi μ (n - k) j = 0 := fun j h =>
    le_antisymm ((psi_le_psiStar μ _ j).trans h.le) zero_le
  have hmeasL := measurable_finiteTreeLift
    (fun t : PlaneTree => f (treeStopPath t k) *
      (psi μ (n - k) (pendingTrees t k) / psiStar μ (n - k) (pendingTrees t k)))
  by_cases ha0 : psi μ n 1 = 0
  · have hA0 : bienaymeLaw μ.toMeasure (leafCountEvent n) = 0 := by rw [← hpsi]; exact ha0
    have hI0 : ∫⁻ τ in leafGeEvent n, finiteTreeLift
        (fun t => f (treeStopPath t k) *
          (psi μ (n - k) (pendingTrees t k) / psiStar μ (n - k) (pendingTrees t k))) τ
          ∂bienaymeLaw μ.toMeasure = 0 := by
      rw [← core]
      exact setLIntegral_measure_zero _ _ hA0
    have hae := (lintegral_eq_zero_iff hmeasL).1 hI0
    have hJ0 : ∫⁻ τ in leafGeEvent n, finiteTreeLift
        (fun t => f (treeStopPath t k) *
          ((psi μ (n - k) (pendingTrees t k) / psi μ n 1) /
            (psiStar μ (n - k) (pendingTrees t k) / psiStar μ n 1))) τ
          ∂bienaymeLaw μ.toMeasure = 0 := by
      refine (lintegral_eq_zero_iff (measurable_finiteTreeLift _)).2 ?_
      filter_upwards [hae] with τ hτ
      by_cases hT : ∃ t : PlaneTree, t.toLocallyFinite = τ
      · obtain ⟨t, rfl⟩ := hT
        simp only [finiteTreeLift_toLocallyFinite, Pi.zero_apply] at hτ ⊢
        rcases mul_eq_zero.1 hτ with h | h
        · rw [h, zero_mul]
        · have hψ : psi μ (n - k) (pendingTrees t k) = 0 := by
            rcases ENNReal.div_eq_zero_iff.1 h with h | h
            · exact h
            · exact absurd h (psiStar_ne_top _ _ _)
          rw [hψ]; simp
      · simp [finiteTreeLift, hT]
    rw [hJ0, mul_zero, setLIntegral_measure_zero _ _ hA0, mul_zero]
  · have haT : psi μ n 1 ≠ ⊤ := psi_ne_top μ n 1
    have hfun : (fun τ => finiteTreeLift
        (fun t => f (treeStopPath t k) *
          ((psi μ (n - k) (pendingTrees t k) / psi μ n 1) /
            (psiStar μ (n - k) (pendingTrees t k) / psiStar μ n 1))) τ) =
        fun τ => (psiStar μ n 1 / psi μ n 1) * finiteTreeLift
          (fun t => f (treeStopPath t k) *
            (psi μ (n - k) (pendingTrees t k) / psiStar μ (n - k) (pendingTrees t k))) τ := by
      funext τ
      rw [← finiteTreeLift_const_mul]
      congr 1
      funext t
      rw [ennreal_div_div _ _ _ _ (psiStar_ne_top _ _ _) (hxy _)]
      ring
    rw [hfun, lintegral_const_mul' _ _ (ENNReal.div_ne_top hbT ha0), ← core, ← mul_assoc]
    congr 1
    rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hb0 hbT, one_mul]


end BGW.StableTrees.LeafConditioning.Conditioning.AbsCont
