/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SizeConditioning
public import BGW.LocallyFinite.Branching
public import BGW.LocallyFinite.ForestSize
import Lean.Elab.Tactic.Omega

/-!
# BGW trees with a modified root law

The root offspring law may differ from the ordinary offspring law at every other vertex. Pruning
the corresponding independent offspring field gives the modified BGW law. Its finite-tree atoms
replace only the root weight, its ordered children satisfy the product rectangle formula, and
size conditioning is ordinary measure conditioning, hence zero at a null size.

Finite root-child statistics and exact forest factorizations use finite plane-tree representatives.
The exact root/forest bridge holds without dividing by a root atom. These interfaces cover the
modified laws used in [KortchemskiMarzouk2015] and [CurienKortchemski2014NonCrossing].
-/

@[expose] public section

namespace BGW.LocallyFinite

open Filter MeasureTheory ProbabilityTheory
open BGW
open scoped ENNReal BigOperators Topology

/-- The largest size of a root child; the empty list at a leaf gives zero. -/
def largestRootSubtreeSize (t : PlaneTree) : ℕ :=
  (t.children.map PlaneTree.size).foldr max 0

/-- At a node, the statistic is the maximum of the listed child sizes, with empty-list value
zero. -/
theorem largestRootSubtreeSize_node (ts : List PlaneTree) :
    largestRootSubtreeSize (PlaneTree.node ts) =
      (ts.map PlaneTree.size).foldr max 0 := by
  simp [largestRootSubtreeSize]

/-- A leaf has largest root-child size zero. -/
@[simp] theorem largestRootSubtreeSize_leaf : largestRootSubtreeSize PlaneTree.leaf = 0 := by
  rfl

/-- Independent potential offspring counts with law `μ₀` at the root and `μ`
elsewhere. The probability instances fix the intended domain: `Measure.infinitePi`
is zero unless every factor is a probability measure. -/
@[nolint unusedArguments]
noncomputable def rootModifiedFieldLaw (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] : Measure Offspring :=
  Measure.infinitePi (fun u : Address => if u = [] then μ₀ else μ)

/-- The root-modified offspring field is a probability measure. -/
scoped instance rootModifiedFieldLaw_probability (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rootModifiedFieldLaw μ₀ μ) := by
  unfold rootModifiedFieldLaw
  infer_instance

/-- The BGW law whose root offspring law is `μ₀` and whose other vertices have
offspring law `μ`. -/
noncomputable def rootModifiedLaw (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] : Measure Tree :=
  (rootModifiedFieldLaw μ₀ μ).map prune

/-- The root-modified tree law is a probability measure. -/
scoped instance rootModifiedLaw_probability (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (rootModifiedLaw μ₀ μ) := by
  unfold rootModifiedLaw
  infer_instance

/-- Evaluate the pruned root-modified law on a measurable set. -/
theorem rootModifiedLaw_apply (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] {A : Set Tree} (hA : MeasurableSet A) :
    rootModifiedLaw μ₀ μ A = rootModifiedFieldLaw μ₀ μ (prune ⁻¹' A) := by
  exact Measure.map_apply measurable_prune hA

/-- Pruning transports the modified offspring field to the modified tree law. -/
theorem measurePreserving_prune_rootModified (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] :
    MeasurePreserving prune (rootModifiedFieldLaw μ₀ μ) (rootModifiedLaw μ₀ μ) := by
  exact ⟨measurable_prune, rfl⟩

/-- The root degree has law `μ₀`. -/
theorem rootModifiedLaw_map_degree (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] : (rootModifiedLaw μ₀ μ).map degree = μ₀ := by
  rw [rootModifiedLaw, Measure.map_map continuous_degree.measurable measurable_prune]
  change (rootModifiedFieldLaw μ₀ μ).map (fun f : Offspring => f []) = μ₀
  unfold rootModifiedFieldLaw
  simpa using (Measure.infinitePi_map_eval
    (fun u : Address => if u = [] then μ₀ else μ) [])

private theorem rootModified_branch_groups (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] (k : ℕ) :
    (rootModifiedFieldLaw μ₀ μ).map
        (fun f (i : Fin (k + 1)) (u : Address) => f (branchAddress k (i, u))) =
      Measure.pi (fun i : Fin (k + 1) => Measure.infinitePi
        (fun u : Address => if branchAddress k (i, u) = [] then μ₀ else μ)) := by
  have hi := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun u : Address => if u = [] then μ₀ else μ) (branchAddress_injective k)
  unfold rootModifiedFieldLaw
  calc
    _ = ((Measure.infinitePi (fun u : Address => if u = [] then μ₀ else μ)).map
          (fun f q => f (branchAddress k q))).map
          (MeasurableEquiv.curry (Fin (k + 1)) Address ℕ) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [hi, Measure.infinitePi_map_curry
        (fun (i : Fin (k + 1)) (u : Address) =>
          if branchAddress k (i, u) = [] then μ₀ else μ), Measure.infinitePi_eq_pi]

private theorem raw_rootModified_childrenEvent_measure (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (k : ℕ) (E : Fin k → Set Tree)
    (hE : ∀ i, MeasurableSet (E i)) :
    rootModifiedFieldLaw μ₀ μ {f | f [] = k ∧
      ∀ i : Fin k, prune (fun u => f ((i.val + 1) :: u)) ∈ E i} =
      μ₀ {k} * ∏ i : Fin k, bienaymeLaw μ (E i) := by
  let B : Fin (k + 1) → Set Offspring :=
    Fin.cases {f | f [] = k} (fun i => prune ⁻¹' E i)
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (measurable_pi_apply [] : Measurable (fun f : Offspring => f []))
        (measurableSet_singleton (k : ℕ))
    · exact (hE j).preimage measurable_prune
  have hg := congrArg (fun ν : Measure (Fin (k + 1) → Offspring) =>
    ν (Set.pi Set.univ B)) (rootModified_branch_groups μ₀ μ k)
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hB),
    Measure.pi_pi, Fin.prod_univ_succ] at hg
  have he : (fun (f : Offspring) (i : Fin (k + 1)) (u : Address) =>
      f (branchAddress k (i, u))) ⁻¹' Set.pi Set.univ B =
      {f | f [] = k ∧ ∀ i : Fin k, prune (fun u => f ((i.val + 1) :: u)) ∈ E i} := by
    ext f
    simp [Set.mem_pi, Fin.forall_fin_succ, B, branchAddress]
  rw [he] at hg
  have hroot : (Measure.infinitePi
      (fun u : Address => if branchAddress k (0, u) = [] then μ₀ else μ)) (B 0) =
        μ₀ {k} := by
    have hh := congrArg (fun ν : Measure ℕ => ν {k})
      (Measure.infinitePi_map_eval
        (fun u : Address => if branchAddress k (0, u) = [] then μ₀ else μ) [])
    rw [Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton k)] at hh
    change (Measure.infinitePi
      (fun u : Address => if branchAddress k (0, u) = [] then μ₀ else μ))
        ((fun f : Offspring => f []) ⁻¹' {k}) = μ₀ {k}
    simpa [branchAddress] using hh
  calc
    _ = (Measure.infinitePi
        (fun u : Address => if branchAddress k (0, u) = [] then μ₀ else μ)) (B 0) *
        ∏ i : Fin k, (Measure.infinitePi
          (fun u : Address => if branchAddress k (i.succ, u) = [] then μ₀ else μ))
            (B i.succ) := hg
    _ = _ := by
      rw [hroot]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have hP : (fun u : Address => if branchAddress k (i.succ, u) = [] then μ₀ else μ) =
          (fun _ : Address => μ) := by
        funext u
        simp [branchAddress]
      rw [hP]
      change offspringFieldLaw μ (prune ⁻¹' E i) = bienaymeLaw μ (E i)
      exact (bienaymeLaw_apply μ (hE i)).symm

/-- An ordered root-child rectangle has the root factor times the product of the
ordinary BGW masses of its child events. -/
theorem rootModifiedLaw_childrenEvent (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] (k : ℕ) (E : Fin k → Set Tree)
    (hE : ∀ i, MeasurableSet (E i)) :
    rootModifiedLaw μ₀ μ (childrenEvent k E) =
      μ₀ {k} * ∏ i : Fin k, bienaymeLaw μ (E i) := by
  rw [rootModifiedLaw_apply μ₀ μ (measurableSet_childrenEvent k E hE)]
  have he : prune ⁻¹' childrenEvent k E =
      {f | f [] = k ∧ ∀ i : Fin k, prune (fun u => f ((i.val + 1) :: u)) ∈ E i} := by
    ext f
    change (f [] = k ∧ ∀ i : Fin k, child (prune f) (i.val + 1) ∈ E i) ↔ _
    constructor
    · rintro ⟨hf, hc⟩
      refine ⟨hf, fun i => ?_⟩
      have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ f [] := by rw [hf]; exact ⟨by omega, by omega⟩
      simpa only [child_prune, ite_eq_left hi] using hc i
    · rintro ⟨hf, hc⟩
      refine ⟨hf, fun i => ?_⟩
      have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ f [] := by rw [hf]; exact ⟨by omega, by omega⟩
      simpa only [child_prune, ite_eq_left hi] using hc i
  rw [he]
  exact raw_rootModified_childrenEvent_measure μ₀ μ k E hE

/-- The atom of a finite tree replaces only its root weight by `μ₀`; no ordinary
root weight needs to be nonzero. -/
theorem rootModifiedLaw_toLocallyFinite (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] (t : PlaneTree) :
    rootModifiedLaw μ₀ μ {t.toLocallyFinite} =
      μ₀ {t.rootDegree} *
        (t.children.map (PlaneTree.weight (fun d => μ {d}))).prod := by
  induction t with
  | node ts ih =>
    have hset : ({(PlaneTree.node ts).toLocallyFinite} : Set Tree) =
        childrenEvent ts.length (fun i => {(ts.get i).toLocallyFinite}) := by
      ext S
      constructor
      · rintro rfl
        refine ⟨by simp, fun i => ?_⟩
        have hc : (PlaneTree.node ts).children[i.val]? = some (ts.get i) := by simp
        exact PlaneTree.child_toLocallyFinite i.val hc
      · rintro ⟨hd, hc⟩
        apply eq_of_degree_child_eq (by simpa using hd)
        intro j hj hjd
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        have hi : i < ts.length := by simpa [hd] using hjd
        have hc' := hc ⟨i, hi⟩
        have hch : (PlaneTree.node ts).children[i]? = some (ts.get ⟨i, hi⟩) := by simp
        exact hc'.trans (PlaneTree.child_toLocallyFinite i hch).symm
    rw [hset, rootModifiedLaw_childrenEvent μ₀ μ _ _ (fun i => measurableSet_singleton _),
      PlaneTree.rootDegree_node]
    have hmap : ts.map (PlaneTree.weight (fun d => μ {d})) =
        List.ofFn (fun i : Fin ts.length => PlaneTree.weight (fun d => μ {d}) (ts.get i)) := by
      rw [show (fun i : Fin ts.length => PlaneTree.weight (fun d => μ {d}) (ts.get i)) =
        PlaneTree.weight (fun d => μ {d}) ∘ ts.get from rfl, ← List.map_ofFn, List.ofFn_get]
    rw [PlaneTree.children_node, hmap, List.prod_ofFn]
    apply congrArg (fun x => μ₀ {ts.length} * x)
    exact Finset.prod_congr rfl fun i hi => bienaymeLaw_toLocallyFinite μ (ts.get i)

/-- Using the same offspring law at the root recovers ordinary BGW. -/
theorem rootModifiedLaw_eq_bienaymeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    rootModifiedLaw μ μ = bienaymeLaw μ := by
  unfold rootModifiedLaw bienaymeLaw rootModifiedFieldLaw offspringFieldLaw
  congr 2
  funext u
  split_ifs <;> rfl

private noncomputable def rootWeight (μ₀ μ : Measure ℕ) (t : PlaneTree) : ℝ≥0∞ :=
  μ₀ {t.rootDegree} * (t.children.map (PlaneTree.weight (fun d => μ {d}))).prod

private theorem rootModifiedLaw_eq_tsum_of_subset_finite (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (A : Set Tree)
    (hsub : A ⊆ {T | FiniteVertices T}) : rootModifiedLaw μ₀ μ A =
      ∑' t : PlaneTree, Set.indicator {t | t.toLocallyFinite ∈ A} (rootWeight μ₀ μ) t := by
  let S : Set PlaneTree := {t | t.toLocallyFinite ∈ A}
  have hset : A = ⋃ t : S, {t.1.toLocallyFinite} := by
    ext T
    constructor
    · intro hT
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr (hsub hT)
      exact Set.mem_iUnion.mpr ⟨⟨t, hT⟩, rfl⟩
    · intro hT
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hT
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact t.2
  conv_lhs => rw [hset]
  rw [measure_iUnion]
  · rw [tsum_subtype S (fun t => rootModifiedLaw μ₀ μ {t.toLocallyFinite})]
    apply tsum_congr
    intro t
    by_cases ht : t.toLocallyFinite ∈ A
    · rw [Set.indicator_of_mem (show t ∈ S from ht),
        Set.indicator_of_mem (show t ∈ {t | t.toLocallyFinite ∈ A} from ht),
        rootModifiedLaw_toLocallyFinite]
      rfl
    · rw [Set.indicator_of_notMem (show t ∉ S from ht), Set.indicator_of_notMem
      (show t ∉ {t | t.toLocallyFinite ∈ A} from ht)]
  · intro s t hst
    exact Set.disjoint_singleton.mpr fun heq =>
      hst (Subtype.ext (PlaneTree.toLocallyFinite_injective heq))
  · intro t
    exact measurableSet_singleton _

private theorem rootModifiedLaw_sizeEvent_tsum (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] (n : ℕ) : rootModifiedLaw μ₀ μ (sizeEvent n) =
      ∑' t : PlaneTree, if t.size = n then rootWeight μ₀ μ t else 0 := by
  rw [rootModifiedLaw_eq_tsum_of_subset_finite μ₀ μ (sizeEvent n) (fun _ hT => hT.1)]
  apply tsum_congr
  intro t
  simp only [Set.indicator_apply, toLocallyFinite_mem_sizeEvent_iff, Set.mem_ofPred_eq]

/-- There are no size-zero trees, so the exact size normalizer vanishes at zero. -/
@[simp] theorem rootModifiedLaw_sizeEvent_zero (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] :
    rootModifiedLaw μ₀ μ (sizeEvent 0) = 0 := by
  rw [sizeEvent_zero, measure_empty]

/-- At size `q + 1`, the root degree summed against the `q`-vertex forest weight gives the mass. -/
theorem rootModifiedLaw_sizeEvent_succ (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] (q : ℕ) :
    rootModifiedLaw μ₀ μ (sizeEvent (q + 1)) =
      ∑' L : ℕ, μ₀ {L} * forestWeight (fun d => μ {d}) L q := by
  calc
    _ = ∑' t : PlaneTree, if t.size = q + 1 then rootWeight μ₀ μ t else 0 :=
      rootModifiedLaw_sizeEvent_tsum μ₀ μ (q + 1)
    _ = ∑' ts : PlaneForest, if (PlaneTree.node ts).size = q + 1 then
        μ₀ {ts.length} * (ts.map (PlaneTree.weight (fun d => μ {d}))).prod else 0 := by
      rw [← PlaneTree.equivChildren.symm.tsum_eq]
      apply tsum_congr
      intro ts
      change (if (PlaneTree.node ts).size = q + 1 then rootWeight μ₀ μ (PlaneTree.node ts)
        else 0) = _
      simp only [rootWeight, PlaneTree.children_node, PlaneTree.rootDegree_node]
    _ = ∑' ts : PlaneForest, μ₀ {ts.length} *
        if PlaneForest.size ts = q then (ts.map (PlaneTree.weight (fun d => μ {d}))).prod
          else 0 := by
      apply tsum_congr
      intro ts
      by_cases h : PlaneForest.size ts = q
      · have hs : (PlaneTree.node ts).size = q + 1 := by
          rw [PlaneTree.size_node]
          unfold PlaneForest.size at h
          omega
        rw [ite_eq_left hs, ite_eq_left h]
      · have hs : (PlaneTree.node ts).size ≠ q + 1 := by
          rw [PlaneTree.size_node]
          unfold PlaneForest.size at h
          omega
        rw [ite_eq_right hs, ite_eq_right h, mul_zero]
    _ = ∑' ts : PlaneForest, ∑' L : ℕ, μ₀ {L} *
        if ts.length = L ∧ PlaneForest.size ts = q then
          (ts.map (PlaneTree.weight (fun d => μ {d}))).prod else 0 := by
      apply tsum_congr
      intro ts
      rw [tsum_eq_single ts.length]
      · by_cases h : PlaneForest.size ts = q <;> simp [h]
      · intro L hL
        simp [Ne.symm hL]
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro L
      rw [ENNReal.tsum_mul_left]
      rfl

/-- The root-modified law conditioned on exactly `n` vertices. At an inadmissible
size this is the zero measure, not a probability law. -/
noncomputable def rootModifiedCondSize (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] (n : ℕ) : Measure Tree :=
  (rootModifiedLaw μ₀ μ)[|sizeEvent n]

/-- At an admissible size, root-modified size conditioning is a probability
measure. -/
theorem isProbabilityMeasure_rootModifiedCondSize (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] {n : ℕ}
    (h : rootModifiedLaw μ₀ μ (sizeEvent n) ≠ 0) :
    IsProbabilityMeasure (rootModifiedCondSize μ₀ μ n) := by
  exact cond_isProbabilityMeasure h

/-- An admissible conditioned root-modified law gives mass one to its size event. -/
theorem rootModifiedCondSize_self (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] {n : ℕ}
    (h : rootModifiedLaw μ₀ μ (sizeEvent n) ≠ 0) :
    rootModifiedCondSize μ₀ μ n (sizeEvent n) = 1 := by
  exact cond_apply_self h (measure_ne_top _ _)

/-- Conditioning at a null size gives the zero measure. -/
theorem rootModifiedCondSize_eq_zero (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] {n : ℕ}
    (h : rootModifiedLaw μ₀ μ (sizeEvent n) = 0) :
    rootModifiedCondSize μ₀ μ n = 0 := by
  exact cond_eq_zero_of_meas_eq_zero h

/-- A conditioned finite-tree atom is its directly root-modified weight divided
by the exact size mass, and is zero outside the conditioning size. -/
theorem rootModifiedCondSize_toLocallyFinite (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (n : ℕ) (t : PlaneTree) :
    rootModifiedCondSize μ₀ μ n {t.toLocallyFinite} =
      if t.size = n then
        (μ₀ {t.rootDegree} *
          (t.children.map (PlaneTree.weight (fun d => μ {d}))).prod) /
            rootModifiedLaw μ₀ μ (sizeEvent n)
      else 0 := by
  rw [rootModifiedCondSize, cond_apply (measurableSet_sizeEvent n)]
  by_cases ht : t.size = n
  · rw [ite_eq_left ht, Set.inter_eq_right.mpr
      (Set.singleton_subset_iff.mpr ((toLocallyFinite_mem_sizeEvent_iff t n).mpr ht)),
      rootModifiedLaw_toLocallyFinite, ENNReal.div_eq_inv_mul]
  · rw [ite_eq_right ht, Set.inter_singleton_eq_empty.mpr
      fun h => ht ((toLocallyFinite_mem_sizeEvent_iff t n).mp h), measure_empty, mul_zero]

/-- Finite trees of size `n`, root degree `L`, and largest-root-child complement
`m`, represented without infinite-tree `Set.ncard` junk values. -/
def rootDegreeLargestSubtreeComplementEvent (n L m : ℕ) : Set Tree :=
  {T | T ∈ sizeEvent n ∧ ∃ t : PlaneTree, T = t.toLocallyFinite ∧
    t.rootDegree = L ∧ n - 1 - largestRootSubtreeSize t = m}

/-- The finite-representative root-degree/complement event is measurable. -/
theorem measurableSet_rootDegreeLargestSubtreeComplementEvent (n L m : ℕ) :
    MeasurableSet (rootDegreeLargestSubtreeComplementEvent n L m) := by
  let e : PlaneTree → Tree := PlaneTree.toLocallyFinite
  have he : {T | ∃ t : PlaneTree, T = t.toLocallyFinite ∧
      t.rootDegree = L ∧ n - 1 - largestRootSubtreeSize t = m} =
      e '' {t | t.rootDegree = L ∧ n - 1 - largestRootSubtreeSize t = m} := by
    ext T
    constructor
    · rintro ⟨t, rfl, ht⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, rfl, ht⟩
  change MeasurableSet (sizeEvent n ∩ {T : Tree | ∃ t : PlaneTree,
    T = t.toLocallyFinite ∧ t.rootDegree = L ∧ n - 1 - largestRootSubtreeSize t = m})
  rw [he]
  exact (measurableSet_sizeEvent n).inter ((Set.to_countable _).image _).measurableSet

/-- Forests of `L` finite trees, total size `q`, for which the complement of a
largest component has size `m`. Empty forests use maximum zero. -/
def forestLargestSubtreeComplementEvent (L q m : ℕ) : Set (Fin L → Tree) :=
  {F | F ∈ forestSizeEvent L q ∧ ∃ ts : Fin L → PlaneTree,
    (F = fun i => (ts i).toLocallyFinite) ∧
      q - (List.ofFn (fun i => (ts i).size)).foldr max 0 = m}

/-- The finite-forest largest-component complement event is measurable. -/
theorem measurableSet_forestLargestSubtreeComplementEvent (L q m : ℕ) :
    MeasurableSet (forestLargestSubtreeComplementEvent L q m) := by
  let e : (Fin L → PlaneTree) → (Fin L → Tree) := fun ts i => (ts i).toLocallyFinite
  have he : {F | ∃ ts : Fin L → PlaneTree,
      (F = fun i => (ts i).toLocallyFinite) ∧
        q - (List.ofFn (fun i => (ts i).size)).foldr max 0 = m} =
      e '' {ts | q - (List.ofFn (fun i => (ts i).size)).foldr max 0 = m} := by
    ext F
    constructor
    · rintro ⟨ts, rfl, ht⟩
      exact ⟨ts, ht, rfl⟩
    · rintro ⟨ts, ht, rfl⟩
      exact ⟨ts, rfl, ht⟩
  change MeasurableSet (forestSizeEvent L q ∩ {F : Fin L → Tree |
    ∃ ts : Fin L → PlaneTree, (F = fun i => (ts i).toLocallyFinite) ∧
      q - (List.ofFn (fun i => (ts i).size)).foldr max 0 = m})
  rw [he]
  exact (measurableSet_forestSizeEvent L q).inter ((Set.to_countable _).image _).measurableSet

private def forestTuple {L : ℕ} (ts : Fin L → PlaneTree) : Fin L → Tree :=
  fun i => (ts i).toLocallyFinite

private theorem forestTuple_injective (L : ℕ) : Function.Injective (forestTuple (L := L)) := by
  intro ts ss h
  funext i
  exact PlaneTree.toLocallyFinite_injective (congrFun h i)

private noncomputable def forestProductWeight (μ : Measure ℕ) {L : ℕ}
    (ts : Fin L → PlaneTree) : ℝ≥0∞ :=
  ∏ i, PlaneTree.weight (fun d => μ {d}) (ts i)

private theorem forestLaw_eq_tsum_of_subset_finite (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {L : ℕ} (A : Set (Fin L → Tree))
    (hsub : A ⊆ {F | ∀ i, FiniteVertices (F i)}) : forestLaw μ L A =
      ∑' ts : Fin L → PlaneTree, Set.indicator {ts | forestTuple ts ∈ A}
        (forestProductWeight μ) ts := by
  let S : Set (Fin L → PlaneTree) := {ts | forestTuple ts ∈ A}
  have hset : A = ⋃ ts : S, {forestTuple ts.1} := by
    ext F
    constructor
    · intro hF
      have hf : ∀ i, ∃ t : PlaneTree, t.toLocallyFinite = F i := fun i =>
        (exists_toLocallyFinite_iff (F i)).mpr (hsub hF i)
      choose ts hts using hf
      have hFe : F = forestTuple ts := by
        funext i
        exact (hts i).symm
      rw [hFe] at hF ⊢
      exact Set.mem_iUnion.mpr ⟨⟨ts, hF⟩, rfl⟩
    · intro hF
      obtain ⟨ts, ht⟩ := Set.mem_iUnion.mp hF
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact ts.2
  conv_lhs => rw [hset]
  rw [measure_iUnion]
  · rw [tsum_subtype S (fun ts => forestLaw μ L {forestTuple ts})]
    apply tsum_congr
    intro ts
    by_cases ht : forestTuple ts ∈ A
    · rw [Set.indicator_of_mem (show ts ∈ S from ht),
        Set.indicator_of_mem (show ts ∈ {ts | forestTuple ts ∈ A} from ht)]
      simp only [forestLaw, Measure.pi_singleton, forestTuple, bienaymeLaw_toLocallyFinite,
        forestProductWeight]
    · rw [Set.indicator_of_notMem (show ts ∉ S from ht),
        Set.indicator_of_notMem (show ts ∉ {ts | forestTuple ts ∈ A} from ht)]
  · intro s t hst
    exact Set.disjoint_singleton.mpr fun heq =>
      hst (Subtype.ext (forestTuple_injective L heq))
  · intro ts
    exact measurableSet_singleton _

private theorem forestTuple_mem_complement_iff {L q m : ℕ} (ts : Fin L → PlaneTree) :
    forestTuple ts ∈ forestLargestSubtreeComplementEvent L q m ↔
      (∑ i, (ts i).size) = q ∧
        q - (List.ofFn (fun i => (ts i).size)).foldr max 0 = m := by
  constructor
  · rintro ⟨⟨ss, hsum, heq⟩, ss', heq', hmax⟩
    have hss : ts = ss := forestTuple_injective L heq
    have hss' : ts = ss' := forestTuple_injective L heq'
    subst ss
    subst ss'
    exact ⟨hsum, hmax⟩
  · rintro ⟨hsum, hmax⟩
    exact ⟨⟨ts, hsum, rfl⟩, ts, rfl, hmax⟩

private theorem forestLaw_complement_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (L q m : ℕ) : forestLaw μ L (forestLargestSubtreeComplementEvent L q m) =
      ∑' ts : Fin L → PlaneTree, if (∑ i, (ts i).size) = q ∧
        q - (List.ofFn (fun i => (ts i).size)).foldr max 0 = m then
          forestProductWeight μ ts else 0 := by
  rw [forestLaw_eq_tsum_of_subset_finite μ (forestLargestSubtreeComplementEvent L q m) (by
    intro F hF
    obtain ⟨ts, hts, rfl⟩ := hF.1
    intro i
    exact (ts i).finiteVertices_toLocallyFinite)]
  apply tsum_congr
  intro ts
  simp only [Set.indicator_apply, forestTuple_mem_complement_iff, Set.mem_ofPred_eq]

private theorem size_le_fold_max {L : ℕ} (ts : Fin L → PlaneTree) (i : Fin L) :
    (ts i).size ≤ (List.ofFn (fun j => (ts j).size)).foldr max 0 := by
  apply List.le_max_of_le
  exact List.mem_ofFn.mpr ⟨i, rfl⟩
  exact le_rfl

private theorem fold_max_le {L : ℕ} (ts : Fin L → PlaneTree) (b : ℕ)
    (h : ∀ i, (ts i).size ≤ b) : (List.ofFn (fun i => (ts i).size)).foldr max 0 ≤ b := by
  apply List.max_le_of_forall_le
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact h i

private theorem exists_succAbove_of_ne {k : ℕ} (i j : Fin (k + 1)) (hji : j ≠ i) :
    ∃ r, j = i.succAbove r := by
  cases h : finSuccEquiv' i j with
  | none =>
    have hij : i = j := (finSuccEquiv'_eq_none (i := i) (j := j)).mp h
    exact absurd hij.symm hji
  | some r => exact ⟨r, (finSuccEquiv'_eq_some (i := i) (j := j) (k := r)).mp h⟩

private def GoodComplement {k q m : ℕ} (i : Fin (k + 1))
    (ts : Fin (k + 1) → PlaneTree) : Prop :=
  (ts i).size = q - m ∧ ∑ r, (ts (i.succAbove r)).size = m

private noncomputable instance goodComplementDecidable {k q m : ℕ} (i : Fin (k + 1))
    (ts : Fin (k + 1) → PlaneTree) : Decidable (GoodComplement (q := q) (m := m) i ts) :=
  Classical.propDecidable _

private theorem goodComplement_unique {k q m : ℕ} (hq : 2 * m < q)
    {ts : Fin (k + 1) → PlaneTree} {i j : Fin (k + 1)}
    (hi : GoodComplement (q := q) (m := m) i ts)
    (hj : GoodComplement (q := q) (m := m) j ts) : i = j := by
  by_contra hij
  obtain ⟨r, hr⟩ := exists_succAbove_of_ne i j (Ne.symm hij)
  have hle : (ts j).size ≤ ∑ s, (ts (i.succAbove s)).size := by
    rw [hr]
    exact Finset.single_le_sum (f := fun s : Fin k => (ts (i.succAbove s)).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  rw [hi.2, hj.1] at hle
  omega

private theorem forest_complement_iff_exists_good {k q m : ℕ} (hq : 2 * m < q)
    (ts : Fin (k + 1) → PlaneTree) :
    ((∑ i, (ts i).size) = q ∧
      q - (List.ofFn (fun i => (ts i).size)).foldr max 0 = m) ↔
      ∃ i, GoodComplement (q := q) (m := m) i ts := by
  constructor
  · rintro ⟨hsum, hmax⟩
    obtain ⟨i, hi, hmaxi⟩ := Finset.exists_max_image Finset.univ (fun i => (ts i).size)
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (k + 1))).Nonempty)
    have hfold : (List.ofFn (fun j => (ts j).size)).foldr max 0 = (ts i).size := by
      apply le_antisymm
      · exact fold_max_le ts _ (fun j => hmaxi j (Finset.mem_univ j))
      · exact size_le_fold_max ts i
    rw [hfold] at hmax
    have hiq : (ts i).size ≤ q := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun j : Fin (k + 1) => (ts j).size)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hmq : m ≤ q := by omega
    have hi_size : (ts i).size = q - m := by omega
    refine ⟨i, hi_size, ?_⟩
    have hdecomp := Fin.sum_univ_succAbove (fun j => (ts j).size) i
    rw [hsum, hi_size] at hdecomp
    omega
  · rintro ⟨i, hi_size, hrest⟩
    have hbig : m < q - m := by omega
    have hle : ∀ j, (ts j).size ≤ (ts i).size := by
      intro j
      by_cases hji : j = i
      · subst j
        exact le_rfl
      · obtain ⟨r, rfl⟩ := exists_succAbove_of_ne i j hji
        calc
          (ts (i.succAbove r)).size ≤ ∑ s, (ts (i.succAbove s)).size :=
            Finset.single_le_sum (f := fun s : Fin k => (ts (i.succAbove s)).size)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          _ = m := hrest
          _ ≤ (ts i).size := by rw [hi_size]; omega
    have hfold : (List.ofFn (fun j => (ts j).size)).foldr max 0 = (ts i).size :=
      le_antisymm (fold_max_le ts _ hle) (size_le_fold_max ts i)
    have hsum : (∑ j, (ts j).size) = q := by
      rw [Fin.sum_univ_succAbove _ i, hi_size, hrest]
      omega
    exact ⟨hsum, by rw [hfold, hi_size]; omega⟩

private def insertTree {k : ℕ} (i : Fin (k + 1)) (t : PlaneTree)
    (ts : Fin k → PlaneTree) : Fin (k + 1) → PlaneTree :=
  fun j => (finSuccEquiv' i j).elim t ts

private def insertTreeEquiv {k : ℕ} (i : Fin (k + 1)) :
    (PlaneTree × (Fin k → PlaneTree)) ≃ (Fin (k + 1) → PlaneTree) where
  toFun p := insertTree i p.1 p.2
  invFun ts := (ts i, fun r => ts (i.succAbove r))
  left_inv p := by
    apply Prod.ext
    · simp [insertTree, finSuccEquiv'_at]
    · funext r
      simp [insertTree, finSuccEquiv'_succAbove]
  right_inv ts := by
    funext j
    cases h : finSuccEquiv' i j with
    | none =>
      have hij : i = j := (finSuccEquiv'_eq_none (i := i) (j := j)).mp h
      subst j
      simp [insertTree, h]
    | some r =>
      have hj : j = i.succAbove r := (finSuccEquiv'_eq_some (i := i) (j := j) (k := r)).mp h
      subst j
      simp [insertTree, h]

private theorem goodComplement_insert {k q m : ℕ} (i : Fin (k + 1))
    (t : PlaneTree) (ts : Fin k → PlaneTree) :
    GoodComplement (q := q) (m := m) i (insertTree i t ts) ↔
      t.size = q - m ∧ ∑ r, (ts r).size = m := by
  simp [GoodComplement, insertTree, finSuccEquiv'_at, finSuccEquiv'_succAbove]

private theorem forestProductWeight_insert {k : ℕ} (μ : Measure ℕ) (i : Fin (k + 1))
    (t : PlaneTree) (ts : Fin k → PlaneTree) :
    forestProductWeight μ (insertTree i t ts) =
      PlaneTree.weight (fun d => μ {d}) t * forestProductWeight μ ts := by
  simp only [forestProductWeight]
  rw [Fin.prod_univ_succAbove _ i]
  simp [insertTree, finSuccEquiv'_at, finSuccEquiv'_succAbove]

private theorem forestWeight_eq_tsum_fin_root (p : ℕ → ℝ≥0∞) (j n : ℕ) :
    forestWeight p j n = ∑' ts : Fin j → PlaneTree,
      if (∑ i, (ts i).size) = n then ∏ i, PlaneTree.weight p (ts i) else 0 := by
  unfold forestWeight
  rw [← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma']
  have h : ∀ k : ℕ, (∑' ts : Fin k → PlaneTree,
      if (List.ofFn ts).length = j ∧ PlaneForest.size (List.ofFn ts) = n then
        ((List.ofFn ts).map (PlaneTree.weight p)).prod else 0) =
      if k = j then ∑' ts : Fin j → PlaneTree,
        if (∑ i, (ts i).size) = n then ∏ i, PlaneTree.weight p (ts i) else 0 else 0 := by
    intro k
    by_cases hk : k = j
    · subst k
      simp only [List.length_ofFn, true_and, ↓reduceIte, List.map_ofFn, List.prod_ofFn]
      apply tsum_congr
      intro ts
      simp [PlaneForest.size, List.sum_ofFn]
    · simp [hk]
  simp only [List.equivSigmaTuple_symm_apply]
  simp_rw [h]
  exact tsum_ite_eq j _

/-- For `q > 2m` and positive `L`, the largest forest component is unique; summing its `L`
positions gives the numerator. At `L = 0`, both sides vanish without a positivity premise. -/
theorem forestLaw_forestLargestSubtreeComplementEvent (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {L q m : ℕ} (hq : 2 * m < q) :
    forestLaw μ L (forestLargestSubtreeComplementEvent L q m) =
      (L : ℝ≥0∞) * forestWeight (fun d => μ {d}) 1 (q - m) *
        forestWeight (fun d => μ {d}) (L - 1) m := by
  cases L with
  | zero =>
    have hq0 : q ≠ 0 := by omega
    have he : forestLargestSubtreeComplementEvent 0 q m = ∅ := by
      ext F
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨ts, hsum, heq⟩, -⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact hq0 hsum.symm
    rw [he, measure_empty]
    simp
  | succ k =>
    rw [forestLaw_complement_tsum]
    have hterm : ∀ ts : Fin (k + 1) → PlaneTree,
        (if (∑ i, (ts i).size) = q ∧
          q - (List.ofFn (fun i => (ts i).size)).foldr max 0 = m then
            forestProductWeight μ ts else 0) =
        ∑' i : Fin (k + 1), if GoodComplement (q := q) (m := m) i ts then
          forestProductWeight μ ts else 0 := by
      intro ts
      by_cases hex : ∃ i, GoodComplement (q := q) (m := m) i ts
      · obtain ⟨i, hi⟩ := hex
        rw [tsum_eq_single i]
        · rw [ite_eq_left ((forest_complement_iff_exists_good hq ts).mpr ⟨i, hi⟩),
            ite_eq_left hi]
        · intro j hji
          rw [ite_eq_right]
          intro hj
          exact hji (goodComplement_unique hq hj hi)
      · have horig : ¬((∑ i, (ts i).size) = q ∧
            q - (List.ofFn (fun i => (ts i).size)).foldr max 0 = m) := by
          intro h
          exact hex ((forest_complement_iff_exists_good hq ts).mp h)
        rw [ite_eq_right horig]
        apply Eq.symm
        calc
          (∑' i : Fin (k + 1), if GoodComplement (q := q) (m := m) i ts then
            forestProductWeight μ ts else 0) = ∑' _ : Fin (k + 1), 0 := by
            apply tsum_congr
            intro i
            exact ite_eq_right (fun hi => hex ⟨i, hi⟩)
          _ = 0 := tsum_zero
    simp_rw [hterm]
    rw [ENNReal.tsum_comm]
    have hinsert : ∀ i : Fin (k + 1),
        (∑' ts : Fin (k + 1) → PlaneTree,
          if GoodComplement (q := q) (m := m) i ts then forestProductWeight μ ts else 0) =
        forestWeight (fun d => μ {d}) 1 (q - m) *
          forestWeight (fun d => μ {d}) k m := by
      intro i
      rw [← (insertTreeEquiv i).tsum_eq, ENNReal.tsum_prod']
      simp only [insertTreeEquiv, Equiv.coe_fn_mk]
      simp_rw [goodComplement_insert, forestProductWeight_insert]
      rw [forestWeight_eq_tsum_fin_root, forestWeight_eq_tsum_fin_root]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hone : (∑' t : PlaneTree, if t.size = q - m then
          PlaneTree.weight (fun d => μ {d}) t else 0) =
          ∑' ts : Fin 1 → PlaneTree, if (ts 0).size = q - m then
            ∏ i, PlaneTree.weight (fun d => μ {d}) (ts i) else 0 := by
        rw [← (Equiv.funUnique (Fin 1) PlaneTree).tsum_eq]
        apply tsum_congr
        intro t
        simp
      calc
        (∑' t : PlaneTree, ∑' ts : Fin k → PlaneTree,
          if t.size = q - m ∧ (∑ i, (ts i).size) = m then
            PlaneTree.weight (fun d => μ {d}) t * forestProductWeight μ ts else 0) =
            (∑' t : PlaneTree, if t.size = q - m then PlaneTree.weight (fun d => μ {d}) t
              else 0) * (∑' ts : Fin k → PlaneTree,
                if (∑ i, (ts i).size) = m then forestProductWeight μ ts else 0) := by
          rw [← ENNReal.tsum_mul_right]
          apply tsum_congr
          intro t
          by_cases ht : t.size = q - m
          · simp only [ht, true_and, ite_eq_left]
            calc
              _ = ∑' ts : Fin k → PlaneTree, PlaneTree.weight (fun d => μ {d}) t *
                  (if (∑ i, (ts i).size) = m then forestProductWeight μ ts else 0) := by
                apply tsum_congr
                intro ts
                by_cases hts : (∑ i, (ts i).size) = m <;> simp [hts]
              _ = _ := ENNReal.tsum_mul_left
          · simp [ht]
        _ = _ := by rw [hone]; rfl
    simp_rw [hinsert]
    simp [tsum_fintype, nsmul_eq_mul, mul_assoc]

private theorem forestLaw_complement_tsum_list (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (L q m : ℕ) : forestLaw μ L (forestLargestSubtreeComplementEvent L q m) =
      ∑' ts : PlaneForest, if ts.length = L ∧ PlaneForest.size ts = q ∧
        q - (ts.map PlaneTree.size).foldr max 0 = m then
          (ts.map (PlaneTree.weight (fun d => μ {d}))).prod else 0 := by
  rw [forestLaw_complement_tsum]
  rw [← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma', tsum_eq_single L]
  · apply tsum_congr
    intro ts
    simp [PlaneForest.size, List.sum_ofFn, forestProductWeight, Function.comp_def,
      List.prod_ofFn]
  · intro k hL
    refine (tsum_congr fun ts => ?_).trans tsum_zero
    rw [ite_eq_right]
    intro h
    simp only [List.equivSigmaTuple_symm_apply, List.length_ofFn] at h
    exact hL h.1

private theorem node_mem_rootComplement_iff (ts : PlaneForest) (q L m : ℕ) :
    (PlaneTree.node ts).toLocallyFinite ∈
        rootDegreeLargestSubtreeComplementEvent (q + 1) L m ↔
      ts.length = L ∧ PlaneForest.size ts = q ∧
        q - (ts.map PlaneTree.size).foldr max 0 = m := by
  constructor
  · rintro ⟨hsize, t, heq, hdeg, hcomp⟩
    have ht : PlaneTree.node ts = t := PlaneTree.toLocallyFinite_injective heq
    subst t
    rw [toLocallyFinite_mem_sizeEvent_iff] at hsize
    rw [largestRootSubtreeSize_node] at hcomp
    refine ⟨by simpa using hdeg, ?_, ?_⟩
    · rw [PlaneTree.size_node] at hsize
      unfold PlaneForest.size
      omega
    · simpa using hcomp
  · rintro ⟨hlen, hsize, hcomp⟩
    change (PlaneTree.node ts).toLocallyFinite ∈ sizeEvent (q + 1) ∧ ∃ t : PlaneTree,
      (PlaneTree.node ts).toLocallyFinite = t.toLocallyFinite ∧
        t.rootDegree = L ∧ q + 1 - 1 - largestRootSubtreeSize t = m
    rw [toLocallyFinite_mem_sizeEvent_iff]
    refine ⟨?_, PlaneTree.node ts, rfl, by simpa using hlen, ?_⟩
    · rw [PlaneTree.size_node]
      unfold PlaneForest.size at hsize
      omega
    · rw [largestRootSubtreeSize_node]
      simpa using hcomp

/-- The exact joint root/forest factorization at successor size, valid for every `L`, including
zero and null root atoms. -/
theorem rootModifiedLaw_rootDegreeLargestSubtreeComplementEvent
    (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (q L m : ℕ) :
    rootModifiedLaw μ₀ μ (rootDegreeLargestSubtreeComplementEvent (q + 1) L m) =
      μ₀ {L} * forestLaw μ L (forestLargestSubtreeComplementEvent L q m) := by
  calc
    _ = ∑' t : PlaneTree, Set.indicator
        {t | t.toLocallyFinite ∈ rootDegreeLargestSubtreeComplementEvent (q + 1) L m}
        (rootWeight μ₀ μ) t :=
      rootModifiedLaw_eq_tsum_of_subset_finite μ₀ μ _ (fun _ hT => hT.1.1)
    _ = ∑' ts : PlaneForest, if ts.length = L ∧ PlaneForest.size ts = q ∧
        q - (ts.map PlaneTree.size).foldr max 0 = m then
          μ₀ {L} * (ts.map (PlaneTree.weight (fun d => μ {d}))).prod else 0 := by
      rw [← PlaneTree.equivChildren.symm.tsum_eq]
      apply tsum_congr
      intro ts
      change Set.indicator _ (rootWeight μ₀ μ) (PlaneTree.node ts) = _
      by_cases h : ts.length = L ∧ PlaneForest.size ts = q ∧
        q - (ts.map PlaneTree.size).foldr max 0 = m
      · rw [Set.indicator_of_mem (show PlaneTree.node ts ∈
          {t | t.toLocallyFinite ∈ rootDegreeLargestSubtreeComplementEvent (q + 1) L m} from
            (node_mem_rootComplement_iff ts q L m).mpr h), ite_eq_left h]
        simp only [rootWeight, PlaneTree.children_node, PlaneTree.rootDegree_node, h.1]
      · rw [Set.indicator_of_notMem (show PlaneTree.node ts ∉
          {t | t.toLocallyFinite ∈ rootDegreeLargestSubtreeComplementEvent (q + 1) L m} from
            fun hm => h ((node_mem_rootComplement_iff ts q L m).mp hm)), ite_eq_right h]
    _ = μ₀ {L} * ∑' ts : PlaneForest, if ts.length = L ∧ PlaneForest.size ts = q ∧
        q - (ts.map PlaneTree.size).foldr max 0 = m then
          (ts.map (PlaneTree.weight (fun d => μ {d}))).prod else 0 := by
      calc
        _ = ∑' ts : PlaneForest, μ₀ {L} * (if ts.length = L ∧ PlaneForest.size ts = q ∧
            q - (ts.map PlaneTree.size).foldr max 0 = m then
              (ts.map (PlaneTree.weight (fun d => μ {d}))).prod else 0) := by
          apply tsum_congr
          intro ts
          by_cases h : ts.length = L ∧ PlaneForest.size ts = q ∧
            q - (ts.map PlaneTree.size).foldr max 0 = m <;> simp [h]
        _ = _ := ENNReal.tsum_mul_left
    _ = _ := by rw [forestLaw_complement_tsum_list]

/-- At successor size, the joint size/root-degree mass is the root atom times the
corresponding forest-size weight. -/
theorem rootModifiedLaw_size_inter_degree (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ] (q L : ℕ) :
    rootModifiedLaw μ₀ μ (sizeEvent (q + 1) ∩ {T | degree T = L}) =
      μ₀ {L} * forestWeight (fun d => μ {d}) L q := by
  calc
    _ = ∑' t : PlaneTree, Set.indicator
        {t | t.toLocallyFinite ∈ sizeEvent (q + 1) ∩ {T | degree T = L}}
        (rootWeight μ₀ μ) t :=
      rootModifiedLaw_eq_tsum_of_subset_finite μ₀ μ _ (fun _ hT => hT.1.1)
    _ = ∑' ts : PlaneForest, if ts.length = L ∧ PlaneForest.size ts = q then
        μ₀ {L} * (ts.map (PlaneTree.weight (fun d => μ {d}))).prod else 0 := by
      rw [← PlaneTree.equivChildren.symm.tsum_eq]
      apply tsum_congr
      intro ts
      change Set.indicator _ (rootWeight μ₀ μ) (PlaneTree.node ts) = _
      have hmem : (PlaneTree.node ts).toLocallyFinite ∈
          sizeEvent (q + 1) ∩ {T | degree T = L} ↔
          ts.length = L ∧ PlaneForest.size ts = q := by
        rw [Set.mem_inter_iff, toLocallyFinite_mem_sizeEvent_iff]
        simp only [Set.mem_ofPred_eq, PlaneTree.degree_toLocallyFinite,
          PlaneTree.rootDegree_node, PlaneTree.size_node]
        unfold PlaneForest.size
        omega
      by_cases h : ts.length = L ∧ PlaneForest.size ts = q
      · rw [Set.indicator_of_mem (show PlaneTree.node ts ∈
          {t | t.toLocallyFinite ∈ sizeEvent (q + 1) ∩ {T | degree T = L}} from hmem.mpr h),
          ite_eq_left h]
        simp only [rootWeight, PlaneTree.children_node, PlaneTree.rootDegree_node, h.1]
      · rw [Set.indicator_of_notMem (show PlaneTree.node ts ∉
          {t | t.toLocallyFinite ∈ sizeEvent (q + 1) ∩ {T | degree T = L}} from
            fun ht => h (hmem.mp ht)), ite_eq_right h]
    _ = μ₀ {L} * ∑' ts : PlaneForest, if ts.length = L ∧ PlaneForest.size ts = q then
        (ts.map (PlaneTree.weight (fun d => μ {d}))).prod else 0 := by
      calc
        _ = ∑' ts : PlaneForest, μ₀ {L} * (if ts.length = L ∧ PlaneForest.size ts = q then
            (ts.map (PlaneTree.weight (fun d => μ {d}))).prod else 0) := by
          apply tsum_congr
          intro ts
          by_cases hts : ts.length = L ∧ PlaneForest.size ts = q <;> simp [hts]
        _ = _ := ENNReal.tsum_mul_left
    _ = _ := by rfl

end BGW.LocallyFinite
