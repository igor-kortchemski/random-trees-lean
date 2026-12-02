/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.RootModifiedSize
public import BGW.StableTrees.ExactPlaneTreeLaw
public import BGW.Laminations.NoncrossingTreeCoding
public import BGW.Laminations.UniformlyEmbeddedTreeAuxFinite
import all BGW.Laminations.RootModifiedResidualWalkAuxFirstMaximum
import all BGW.Laminations.RootModifiedResidualWalkAuxDegree
import all BGW.Laminations.RootModifiedResidualWalkAuxMixture
import all BGW.Laminations.RootModifiedResidualWalkAuxComplement
import all BGW.Laminations.RootModifiedResidualWalkAuxPadding
import all BGW.Laminations.RootModifiedResidualWalkAuxResidualTail
import all BGW.Laminations.RootModifiedResidualWalkAuxWeak

/-!
# Root-modified residual walks

Exact-size root-modified plane trees, their first dominant root subtrees, and the associated
residual Łukasiewicz walks. The dominant walk uses its own size for normalization; the full
walk uses the original conditioned size.
-/

@[expose] public section

namespace BGW.Laminations

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.LocallyFinite BGW.Skorokhod BGW.StableTrees
open BGW.Combinatorics.NonCrossingTree
open scoped Classical ENNReal BigOperators Topology

noncomputable section

attribute [local instance] planeTreeMeasurableSpace

attribute [local instance] noncrossingTreeMeasurableSpace
  noncrossingTreeDiscreteMeasurableSpace

/-- The exact-size root-modified law decoded to plane trees, with `Dirac PlaneTree.leaf` as the
fallback at size zero or any null size-conditioning event. These statements use the discrete
`PlaneTree` sigma-algebra supplied by the local `planeTreeMeasurableSpace` instance; clients
must enable the same instance when transferring them. -/
def rootModifiedPlaneTreeLaw (μ₀ : Measure ℕ) [IsProbabilityMeasure μ₀]
    (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure PlaneTree :=
  if h : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0 then
    letI := isProbabilityMeasure_rootModifiedCondSize μ₀ μ.toMeasure h
    ⟨(rootModifiedCondSize μ₀ μ.toMeasure n).map BGW.Looptrees.finiteTreeOrLeaf,
      inferInstance⟩
  else
    ⟨Measure.dirac PlaneTree.leaf, inferInstance⟩

/-- At a positive-mass size-conditioning event, the decoded root-modified law is exactly the
pushforward of `rootModifiedCondSize`; the singleton fallback is not used. -/
theorem coe_rootModifiedPlaneTreeLaw
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) (n : ℕ)
    (h : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0) :
    (rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree) =
      (rootModifiedCondSize μ₀ μ.toMeasure n).map BGW.Looptrees.finiteTreeOrLeaf := by
  unfold rootModifiedPlaneTreeLaw ProbabilityMeasure.toMeasure ProbabilityMeasure
  rw [dite_eq_left h]

/-- At a null size-conditioning event, including size zero, the totalized decoded law is the
Dirac mass at the singleton plane tree. -/
theorem rootModifiedPlaneTreeLaw_of_eq_zero
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) (n : ℕ)
    (h : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) = 0) :
    (rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree) = Measure.dirac PlaneTree.leaf := by
  unfold rootModifiedPlaneTreeLaw ProbabilityMeasure.toMeasure ProbabilityMeasure
  rw [dite_eq_right (not_not_intro h)]

/-- At a positive-mass size-conditioning event, the decoded plane tree has exactly `n` vertices
almost surely, by `rootModifiedCondSize_self` and finite decoding. -/
theorem ae_size_rootModifiedPlaneTreeLaw
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) (n : ℕ)
    (h : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0) :
    ∀ᵐ t ∂(rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree), t.size = n := by
  rw [coe_rootModifiedPlaneTreeLaw μ n h]
  apply (ae_map_iff BGW.Looptrees.measurable_finiteTreeOrLeaf.aemeasurable
    MeasurableSet.of_discrete).mpr
  filter_upwards [ae_cond_mem (measurableSet_sizeEvent n)] with T hT
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
  rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
  exact (LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t n).mp hT

/-- The first root child attaining the largest root-subtree size, with the singleton fallback
when there is no root child. -/
def dominantRootSubtree (t : PlaneTree) : PlaneTree :=
  (t.children.find? fun s => s.size = largestRootSubtreeSize t).getD PlaneTree.leaf

private theorem exists_size_eq_foldr_max (ts : PlaneForest) (hne : ts ≠ []) :
    ∃ s ∈ ts, s.size = (ts.map PlaneTree.size).foldr max 0 := by
  induction ts with
  | nil => contradiction
  | cons s ts ih =>
    cases ts with
    | nil => exact ⟨s, by simp, by simp⟩
    | cons u us =>
      by_cases hle : (List.map PlaneTree.size (u :: us)).foldr max 0 ≤ s.size
      · refine ⟨s, by simp, ?_⟩
        simp only [List.map_cons, List.foldr_cons]
        exact (max_eq_left hle).symm
      · obtain ⟨v, hv, hsize⟩ := ih (by simp)
        refine ⟨v, by simp [hv], ?_⟩
        simp only [List.map_cons, List.foldr_cons]
        rw [hsize]
        exact (max_eq_right (Nat.le_of_not_ge hle)).symm

private theorem exists_rootChild_size_eq_largest {t : PlaneTree} (ht : 0 < t.rootDegree) :
    ∃ s ∈ t.children, s.size = largestRootSubtreeSize t := by
  cases t with
  | node ts =>
    rw [PlaneTree.rootDegree_node] at ht
    have hne : ts ≠ [] := by
      intro hnil
      subst ts
      simp at ht
    simpa [largestRootSubtreeSize] using exists_size_eq_foldr_max ts hne

private theorem take_drop_dominant (M : ℕ) (pre post : PlaneForest) (d : PlaneTree)
    (hd : d.size = M) (hpre : ∀ s ∈ pre, s.size ≠ M) :
    (pre ++ d :: post).takeWhile (fun s => s.size ≠ M) = pre ∧
      (pre ++ d :: post).dropWhile (fun s => s.size ≠ M) = d :: post := by
  simp only [decide_not]
  induction pre with
  | nil => simp [hd]
  | cons s pre ih =>
    have hs : s.size ≠ M := hpre s (by simp)
    have htail : ∀ u ∈ pre, u.size ≠ M := fun u hu => hpre u (by simp [hu])
    simp [hs, ih htail]

/-- The singleton fallback is computationally the singleton. -/
@[simp] theorem dominantRootSubtree_leaf :
    dominantRootSubtree PlaneTree.leaf = PlaneTree.leaf := by
  rfl

/-- The root children before the first dominant root child; `[]` on a leaf. -/
def dominantRootPrefix (t : PlaneTree) : PlaneForest :=
  t.children.takeWhile fun s => s.size ≠ largestRootSubtreeSize t

/-- The root children after the first dominant root child; `[]` on a leaf. -/
def dominantRootSuffix (t : PlaneTree) : PlaneForest :=
  (t.children.dropWhile fun s => s.size ≠ largestRootSubtreeSize t).drop 1

/-- The selected root child has the largest possible size whenever the root has a child. -/
theorem size_dominantRootSubtree {t : PlaneTree} (ht : 0 < t.rootDegree) :
    (dominantRootSubtree t).size = largestRootSubtreeSize t := by
  cases hf : t.children.find? (fun s => s.size = largestRootSubtreeSize t) with
  | none =>
    obtain ⟨s, hs, hsize⟩ := exists_rootChild_size_eq_largest ht
    have hn := List.find?_eq_none.mp hf s hs
    exact (hn (by simp [hsize])).elim
  | some s =>
    have hsize : s.size = largestRootSubtreeSize t := of_decide_eq_true
      (List.find?_some (p := fun s : PlaneTree => s.size = largestRootSubtreeSize t) hf)
    simpa [dominantRootSubtree, hf] using hsize

/-- The first-maximum decomposition reconstructs the ordered root forest exactly. -/
theorem root_children_eq_dominant_concat {t : PlaneTree} (ht : 0 < t.rootDegree) :
    t.children = dominantRootPrefix t ++ dominantRootSubtree t :: dominantRootSuffix t := by
  cases hf : t.children.find? (fun s => s.size = largestRootSubtreeSize t) with
  | none =>
    obtain ⟨s, hs, hsize⟩ := exists_rootChild_size_eq_largest ht
    exact ((List.find?_eq_none.mp hf s hs) (by simp [hsize])).elim
  | some d =>
    obtain ⟨hd, pre, post, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hf
    have hdom : dominantRootSubtree t = d := by simp [dominantRootSubtree, hf]
    have hpre' : ∀ s ∈ pre, s.size ≠ largestRootSubtreeSize t := by
      intro s hs
      simpa using hpre s hs
    obtain ⟨htake, hdrop⟩ := take_drop_dominant (largestRootSubtreeSize t) pre post d
      (of_decide_eq_true hd) hpre'
    rw [hdom, dominantRootPrefix, dominantRootSuffix, hsplit, htake, hdrop]
    simp

/-- In [KortchemskiMarzouk2015], the complete Łukasiewicz word is the root increment followed
by concatenation of the prefix, dominant and suffix words. This identity needs no probabilistic
or support hypothesis. -/
theorem increments_eq_dominantRoot_concat {t : PlaneTree} (ht : 0 < t.rootDegree) :
    t.increments = ((t.rootDegree : ℤ) - 1) ::
      (PlaneForest.increments (dominantRootPrefix t) ++
        (dominantRootSubtree t).increments ++
        PlaneForest.increments (dominantRootSuffix t)) := by
  rw [show t.increments = ((t.rootDegree : ℤ) - 1) ::
    PlaneForest.increments t.children from by
      cases t
      simp [PlaneTree.increments_node, PlaneForest.increments]]
  rw [root_children_eq_dominant_concat ht]
  simp [PlaneForest.increments, List.map_append]

private theorem dvd_iff_modEq (d q L : ℕ) :
    (d : ℤ) ∣ -(L : ℤ) + q ↔ q % d = L % d := by
  rw [show -(L : ℤ) + q = (q : ℤ) - L by ring, ← Int.modEq_iff_dvd]
  change (L : ℤ) % (d : ℤ) = (q : ℤ) % (d : ℤ) ↔ _
  simp only [← Int.natCast_mod, Nat.cast_inj]
  exact eq_comm

private theorem forest_lattice {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) {q L : ℕ} (hq : 0 < q)
    (hn : forestWeight μ L q ≠ 0) :
    0 < L ∧ q % Scalar.latticeSpan μ = L % Scalar.latticeSpan μ := by
  have hL : 0 < L := by
    by_contra! he
    obtain rfl : L = 0 := by omega
    exact hn (by simp [Scalar.forestWeight_zero_left, hq.ne'])
  refine ⟨hL, (dvd_iff_modEq ..).mp ?_⟩
  by_contra hnD
  have hz := Scalar.walkProb_eq_zero_of_not_dvd h hnD
  have hf := Scalar.forestWeight_toReal_eq μ hL hq
  rw [hz, mul_zero] at hf
  exact hn ((ENNReal.toReal_eq_zero_iff _).mp hf |>.resolve_right
    (Scalar.forestWeight_ne_top μ L q))

private theorem walk_limit_residue {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (L r : ℕ) :
    Tendsto (fun q : ℕ => B q * walkProb μ q (-(L : ℤ)))
      (atTop ⊓ 𝓟 {q | q % Scalar.latticeSpan μ = r})
      (𝓝 (if L % Scalar.latticeSpan μ = r then
        (Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity α 0 else 0)) := by
  by_cases hr : L % Scalar.latticeSpan μ = r
  · rw [ite_eq_left hr]
    have harg : Tendsto (fun q : ℕ => -(L : ℝ) / B q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Scalar.tendsto_atTop h)
    have hc := (((Scalar.continuous_stableDensity h.alpha_mem).tendsto 0).comp
      harg).const_mul (Scalar.latticeSpan μ : ℝ)
    let l := atTop ⊓ 𝓟 {q : ℕ | q % Scalar.latticeSpan μ = r}
    have he : Tendsto (fun q : ℕ => B q * walkProb μ q (-(L : ℤ)) -
        (Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity α (-(L : ℝ) / B q))
        l (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := Scalar.localLimit h (show 0 < ε / 2 by positivity)
      have hlq : ∀ᶠ q in l, N ≤ q := (eventually_ge_atTop N).filter_mono inf_le_left
      have hlr : ∀ᶠ q in l, q % Scalar.latticeSpan μ = r :=
        (eventually_principal.mpr fun _ hq => hq).filter_mono inf_le_right
      filter_upwards [hlq, hlr] with q hq hqr
      have hb := hN q hq (-(L : ℤ)) ((dvd_iff_modEq ..).mpr (hqr.trans hr.symm))
      simpa [Real.dist_eq] using hb.trans_lt (show ε / 2 < ε by linarith)
    have hsum := he.add (hc.mono_left (show l ≤ atTop from inf_le_left))
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hsum
  · rw [ite_eq_right hr]
    apply tendsto_const_nhds.congr'
    have hlr : ∀ᶠ q in atTop ⊓ 𝓟 {q : ℕ | q % Scalar.latticeSpan μ = r},
        q % Scalar.latticeSpan μ = r :=
      (eventually_principal.mpr fun _ hq => hq).filter_mono inf_le_right
    filter_upwards [hlr] with q hq
    rw [Scalar.walkProb_eq_zero_of_not_dvd h, mul_zero]
    exact fun hd => hr (((dvd_iff_modEq ..).1 hd).symm.trans hq)

private theorem forest_limit_residue {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (L r : ℕ) :
    Tendsto (fun q : ℕ => (q : ℝ) * B q * (forestWeight μ L q).toReal)
      (atTop ⊓ 𝓟 {q | q % Scalar.latticeSpan μ = r})
      (𝓝 ((L : ℝ) * if L % Scalar.latticeSpan μ = r then
        (Scalar.latticeSpan μ : ℝ) * Scalar.stableDensity α 0 else 0)) := by
  by_cases hL : L = 0
  · subst L
    rw [Nat.cast_zero, zero_mul]
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_gt_atTop 0).filter_mono
      (inf_le_left : atTop ⊓ 𝓟 {q : ℕ | q % Scalar.latticeSpan μ = r} ≤ atTop)] with q hq
    simp [Scalar.forestWeight_zero_left, hq.ne']
  apply ((walk_limit_residue h L r).const_mul (L : ℝ)).congr'
  filter_upwards with q
  rw [mul_comm (q : ℝ), mul_assoc,
    Scalar.natCast_mul_forestWeight_toReal μ (by omega : 1 ≤ L), ← mul_assoc, mul_comm (B q)]
  ring

private theorem exact_walk_limit_admissible {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) :
    Tendsto (fun q : ℕ => (BGW.Looptrees.exactPlaneTreeLaw μ q).map
      (fun t => stepPath t.increments (B q)))
      (atTop ⊓ 𝓟 {q | Admissible μ q}) (𝓝 (levyExcLaw α)) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hqt : Tendsto q atTop atTop := hq.mono_right inf_le_left
  have hqa : ∀ᶠ k in atTop, Admissible μ (q k) :=
    tendsto_principal.mp (hq.mono_right inf_le_right)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hqa
  have hlim := BGW.Looptrees.tendsto_exactPlaneTree_stepPath h
    (hqt.comp (tendsto_add_atTop_nat N)) (fun k => hN (k + N) (by omega))
  exact (tendsto_add_atTop_iff_nat N).mp hlim

private theorem firstMaxSize_eq (t : PlaneTree) :
    RootModifiedResidualWalk.firstMaxSize t = largestRootSubtreeSize t := rfl

-- The setwise identity of the decoded root-modified law, from the root atom formula.
private theorem rootModifiedPlaneTreeLaw_markedSet {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    (μ : PMF ℕ) {n : ℕ} (hn : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0) (m : ℕ)
    (Q : PlaneTree → Prop) :
    (rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree) (RootModifiedResidualWalk.markedSet m Q) =
      (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n))⁻¹ *
        RootModifiedResidualWalk.markedRootWeight μ₀ μ.toMeasure n m Q := by
  rw [coe_rootModifiedPlaneTreeLaw μ n hn, Measure.map_apply
    BGW.Looptrees.measurable_finiteTreeOrLeaf MeasurableSet.of_discrete, rootModifiedCondSize,
    cond_apply (measurableSet_sizeEvent n), RootModifiedResidualWalk.measure_eq_tsum_of_atoms _ _
      (rootModifiedLaw_toLocallyFinite μ₀ μ.toMeasure)
      (sizeEvent n ∩ BGW.Looptrees.finiteTreeOrLeaf ⁻¹' RootModifiedResidualWalk.markedSet m Q)
      (fun _ hT => hT.1.1)]
  congr 1
  unfold RootModifiedResidualWalk.markedRootWeight
  apply tsum_congr
  intro t
  have hmem : t.toLocallyFinite ∈ sizeEvent n ∩ BGW.Looptrees.finiteTreeOrLeaf ⁻¹'
      RootModifiedResidualWalk.markedSet m Q ↔ t.size = n ∧ RootModifiedResidualWalk.firstMaxSize t = m ∧ Q (RootModifiedResidualWalk.firstMaxSubtree t) := by
    rw [Set.mem_inter_iff, toLocallyFinite_mem_sizeEvent_iff, Set.mem_preimage,
      BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
    rfl
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hmem]
  rfl

-- The setwise identity of the exact-size law, from the ordinary atom formula.
private theorem exactPlaneTreeLaw_apply_selected (μ : PMF ℕ) {m : ℕ} (hm : Admissible μ m)
    (A : Set PlaneTree) :
    (BGW.Looptrees.exactPlaneTreeLaw μ m : Measure PlaneTree) A =
      (bienaymeLaw μ.toMeasure (sizeEvent m))⁻¹ * RootModifiedResidualWalk.selectedWeight μ.toMeasure m (· ∈ A) := by
  have hmeas : MeasurableSet (sizeEvent m ∩ BGW.Looptrees.finiteTreeOrLeaf ⁻¹' A) :=
    (measurableSet_sizeEvent m).inter
      (BGW.Looptrees.measurable_finiteTreeOrLeaf MeasurableSet.of_discrete)
  change ((BGW.StableTrees.DiscreteForest.exactTreeLaw μ m : Measure Tree).map
    BGW.Looptrees.finiteTreeOrLeaf) A = _
  rw [Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf MeasurableSet.of_discrete,
    BGW.StableTrees.DiscreteForest.exactTreeLaw_toMeasure μ m hm,
    cond_apply (measurableSet_sizeEvent m)]
  congr 1
  rw [← Set.inter_eq_left.mpr (show sizeEvent m ∩ BGW.Looptrees.finiteTreeOrLeaf ⁻¹' A ⊆
      {T | FiniteVertices T} from fun _ hT => hT.1.1), ← Measure.restrict_apply hmeas,
    LocallyFinite.bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hmeas]
  unfold RootModifiedResidualWalk.selectedWeight
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.dirac_apply' _ hmeas, smul_eq_mul]
  have hmem : t.toLocallyFinite ∈ sizeEvent m ∩ BGW.Looptrees.finiteTreeOrLeaf ⁻¹' A ↔
      t.size = m ∧ t ∈ A := by
    rw [Set.mem_inter_iff, toLocallyFinite_mem_sizeEvent_iff, Set.mem_preimage,
      BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
  simp only [Set.indicator_apply, hmem]
  split_ifs <;> simp

private theorem selectedWeight_true (μ : PMF ℕ) (m : ℕ) :
    RootModifiedResidualWalk.selectedWeight μ.toMeasure m (fun _ => True) =
      bienaymeLaw μ.toMeasure (sizeEvent m) := by
  unfold RootModifiedResidualWalk.selectedWeight
  simp only [and_true]
  exact (bienaymeLaw_sizeEvent μ.toMeasure m).symm

private theorem rootModified_size_mass_lower {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in atTop,
      rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1)) ≠ 0 →
      c ≤ (q : ℝ) * B q * (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1))).toReal := by
  have hd := Scalar.latticeSpan_pos h.critical h.nondegenerate
  refine RootModifiedResidualWalk.size_mass_lower (F := fun L q => forestWeight μ L q) hd
    (mul_pos (Nat.cast_pos.mpr hd) (Scalar.stableDensity_zero_pos h.alpha_mem)) h.pos
    (forest_lattice h) (forest_limit_residue h) (fun L => μ₀ {L}) (fun _ => measure_ne_top _ _)
    _ (fun q => ?_) (fun _ => measure_ne_top _ _)
  rw [rootModifiedLaw_sizeEvent_succ]
  simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]

private theorem rootModified_degree_tail {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B)
    (hm0 : offspringMean μ₀ ≠ 0) (hmfin : offspringMean μ₀ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ q : ℕ in atTop,
      rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1)) ≠ 0 →
      (rootModifiedCondSize μ₀ μ.toMeasure (q + 1) {T | K ≤ degree T}).toReal < ε := by
  obtain ⟨C, hC, hforest⟩ := Scalar.forestWeight_toReal_le h
  have hmean : 0 < (offspringMean μ₀).toReal := ENNReal.toReal_pos hm0 hmfin
  refine RootModifiedResidualWalk.root_degree_tail (rootModifiedLaw μ₀ μ.toMeasure)
    (F := fun L q => forestWeight μ L q) h.pos (fun L => μ₀ {L}) (fun q => sizeEvent (q + 1))
    (fun _ => measurableSet_sizeEvent _) degree continuous_degree.measurable (fun q L => ?_)
    (rootModified_size_mass_lower h) ⟨C + (offspringMean μ₀).toReal,
      add_pos_of_nonneg_of_pos hC hmean, fun L q hq => (hforest L q hq).trans ?_⟩
    (ENNReal.summable_toReal (by simpa only [offspringMean, lintegral_countable'] using hmfin)) hε
  · rw [rootModifiedLaw_size_inter_degree]
    simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hmean.le) (Nat.cast_nonneg L))
      (mul_pos (Nat.cast_pos.mpr hq) (h.pos q hq)).le

private theorem rootModified_complement_tail {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B) (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ q : ℕ in atTop,
      (q : ℝ) * B q * (rootModifiedLaw μ₀ μ.toMeasure).real
        ((sizeEvent (q + 1) ∩ {T | degree T = L}) \
          ⋃ m ∈ Finset.range K, rootDegreeLargestSubtreeComplementEvent (q + 1) L m) < δ := by
  have hw : HasSum (fun m => (forestWeight μ (L - 1) m).toReal) 1 := by
    have hz := Scalar.tsum_forestWeight_eq_one h.critical h.nondegenerate (L - 1)
    have ht := ENNReal.tsum_toReal_eq (fun m => Scalar.forestWeight_ne_top μ (L - 1) m)
    rw [hz, ENNReal.toReal_one] at ht
    exact ht.symm ▸ (Scalar.summable_forestWeight_toReal μ (L - 1)).hasSum
  refine RootModifiedResidualWalk.exists_normalized_complement_tail (rootModifiedLaw μ₀ μ.toMeasure)
    (F := fun L q => forestWeight μ L q) h.pos
    (fun m => by simpa using Scalar.tendsto_div_of_tendsto_div h one_pos (RootModifiedResidualWalk.sub_ratio m))
    (forest_lattice h) (fun _ hL => forestWeight_eq_zero_of_lt _ hL)
    (fun q hq => by rw [Scalar.forestWeight_zero_left, ite_eq_right hq.ne'])
    (forest_limit_residue h) L hw (μ₀ {L}) (fun q => sizeEvent (q + 1) ∩ {T | degree T = L})
    (fun q m => rootDegreeLargestSubtreeComplementEvent (q + 1) L m) (fun q => ?_)
    (fun q m hqm => ?_)
    (fun q m => measurableSet_rootDegreeLargestSubtreeComplementEvent (q + 1) L m)
    (fun q m T hT => ?_) (fun q i j hij => ?_) hδ
  · rw [rootModifiedLaw_size_inter_degree]
    simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
  · rw [rootModifiedLaw_rootDegreeLargestSubtreeComplementEvent,
      forestLaw_forestLargestSubtreeComplementEvent μ.toMeasure hqm]
    simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
  · obtain ⟨hs, t, rfl, hdegree, -⟩ := hT
    refine ⟨hs, ?_⟩
    change degree t.toLocallyFinite = L
    rwa [PlaneTree.degree_toLocallyFinite]
  · refine Set.disjoint_left.mpr ?_
    rintro T ⟨_, t, rfl, _, ht⟩ ⟨_, u, hu, _, huc⟩
    obtain rfl := PlaneTree.toLocallyFinite_injective hu
    exact hij (ht.symm.trans huc)

private theorem rootModified_residual_tail {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀]
    {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ} (h : StableDomain μ α B)
    (hm0 : offspringMean μ₀ ≠ 0) (hmfin : offspringMean μ₀ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ q : ℕ in atTop,
      rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (q + 1)) ≠ 0 →
      ((rootModifiedCondSize μ₀ μ.toMeasure (q + 1)).map BGW.Looptrees.finiteTreeOrLeaf).real
        {t | K ≤ q - largestRootSubtreeSize t} < ε := by
  have hincl (q K J L : ℕ) (T : Tree) (hJK : J ≤ K) (hT : T ∈ sizeEvent (q + 1))
      (hcomp : T ∈ BGW.Looptrees.finiteTreeOrLeaf ⁻¹' {t | K ≤ q - largestRootSubtreeSize t})
      (_ : degree T = L) :
      T ∉ ⋃ m ∈ Finset.range J, rootDegreeLargestSubtreeComplementEvent (q + 1) L m := by
    intro hm
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
    change K ≤ q - largestRootSubtreeSize (BGW.Looptrees.finiteTreeOrLeaf t.toLocallyFinite)
      at hcomp
    rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] at hcomp
    obtain ⟨m, hmJ, _, u, heq, _, hmu⟩ := Set.mem_iUnion₂.mp hm
    obtain rfl := PlaneTree.toLocallyFinite_injective heq
    have hmJ := Finset.mem_range.mp hmJ
    omega
  obtain ⟨K, hK⟩ := RootModifiedResidualWalk.residual_tail_of_bounds (rootModifiedLaw μ₀ μ.toMeasure)
    (fun q => sizeEvent (q + 1)) (fun _ => measurableSet_sizeEvent _) (fun q => (q : ℝ) * B q)
    (fun q hq => mul_pos (Nat.cast_pos.mpr hq) (h.pos q hq)) degree
    (fun q K => BGW.Looptrees.finiteTreeOrLeaf ⁻¹' {t | K ≤ q - largestRootSubtreeSize t})
    (fun q L m => rootDegreeLargestSubtreeComplementEvent (q + 1) L m) hincl
    (rootModified_size_mass_lower h) (fun _ hε => rootModified_degree_tail h hm0 hmfin hε)
    (fun L _ hδ => rootModified_complement_tail h L hδ) hε
  refine ⟨K, hK.mono fun q hq hpos => ?_⟩
  rw [measureReal_def, Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf
    MeasurableSet.of_discrete]
  exact hq hpos

/-- Conditional on the dominant size `m`, the selected dominant subtree has the ordinary
exact-size law. Admissibility is imposed only at the residue `m`; positivity of the conditioning
event is explicit. The notation `μ[|E]` is the **normalized conditional law** of `μ` given `E`,
under this positive-mass premise, not the unnormalized restriction. No support relation between
`μ₀` and `μ` is required, as demanded by Remark `rem:diff` in [KortchemskiMarzouk2015].
Statements use
the discrete `PlaneTree` sigma-algebra supplied by the local `planeTreeMeasurableSpace` instance;
clients must enable the same instance when transferring them. -/
theorem cond_dominantRootSubtree_rootModifiedPlaneTreeLaw
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {n m : ℕ}
    (hm : Admissible μ m)
    (hpos : (rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree)
      {t | largestRootSubtreeSize t = m} ≠ 0) :
    ((rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree)[|
      {t | largestRootSubtreeSize t = m}]).map dominantRootSubtree =
        (BGW.Looptrees.exactPlaneTreeLaw μ m : Measure PlaneTree) := by
  have hmpos : 0 < m := by
    by_contra hm0
    have hz : m = 0 := by omega
    exact hm (by simp [hz, LocallyFinite.sizeEvent_zero])
  have hn : rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0 := by
    intro hz
    rw [rootModifiedPlaneTreeLaw_of_eq_zero μ n hz] at hpos
    apply hpos
    simp [Ne.symm (Nat.ne_of_gt hmpos)]
  have hL : largestRootSubtreeSize = RootModifiedResidualWalk.firstMaxSize := rfl
  have hdom : dominantRootSubtree = RootModifiedResidualWalk.firstMaxSubtree := rfl
  rw [hL] at hpos ⊢
  rw [hdom]
  exact RootModifiedResidualWalk.cond_firstMaxSubtree_of_setwise μ₀ μ.toMeasure hmpos _ _
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr hn)
    (measure_ne_top _ _) (rootModifiedPlaneTreeLaw_markedSet μ hn m) (selectedWeight_true μ m)
    (exactPlaneTreeLaw_apply_selected μ hm) hpos (measure_ne_top _ _)


private theorem tendsto_dominantRootSubtree_stepPath_randomSize_admissible_aux
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hm0 : offspringMean μ₀ ≠ 0)
    (hmfin : offspringMean μ₀ ≠ ⊤) :
    Tendsto (fun n => (rootModifiedPlaneTreeLaw μ₀ μ n).map (fun t =>
      stepPath (dominantRootSubtree t).increments (B (dominantRootSubtree t).size)))
      (atTop ⊓ 𝓟 {n | rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0})
      (𝓝 (levyExcLaw α)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let I := ∫ x, f x ∂(levyExcLaw α : Measure (D 1 ℝ))
  have hI : ‖I‖ ≤ ‖f‖ := by
    simpa [I] using (norm_integral_le_of_norm_le_const
      (μ := (levyExcLaw α : Measure (D 1 ℝ))) (ae_of_all _ f.norm_coe_le_norm))
  let W (m : ℕ) (t : PlaneTree) := stepPath t.increments (B m)
  let M := largestRootSubtreeSize
  let F (t : PlaneTree) := W (dominantRootSubtree t).size (dominantRootSubtree t)
  let g (t : PlaneTree) := f (F t) - I
  have hg (t : PlaneTree) : ‖g t‖ ≤ 2 * ‖f‖ := by
    calc
      _ ≤ ‖f (F t)‖ + ‖I‖ := norm_sub_le _ _
      _ ≤ 2 * ‖f‖ := by linarith [f.norm_coe_le_norm (F t)]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (exact_walk_limit_admissible h) f
  have hev := (Metric.tendsto_nhds.mp hlim (ε / 2) (by positivity))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (eventually_inf_principal.mp hev)
  let K := max J 1
  obtain ⟨A, hA⟩ := rootModified_degree_tail (μ₀ := μ₀) h hm0 hmfin
    (show 0 < ε / (2 * (1 + 2 * ‖f‖)) by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hA
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop (max N (A * K) + 2)] with n hn hnZ
  let P : Measure PlaneTree := rootModifiedPlaneTreeLaw μ₀ μ n
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hbad : (P {t | M t < K}).toReal < ε / (2 * (1 + 2 * ‖f‖)) := by
    have hn1 : n = (n - 1) + 1 := by omega
    have htail := hN (n - 1) (by omega) (by simpa only [← hn1] using hnZ)
    rw [← hn1] at htail
    let _ := isProbabilityMeasure_rootModifiedCondSize μ₀ μ.toMeasure hnZ
    refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) ?_) htail
    change (rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree) _ ≤ _
    rw [coe_rootModifiedPlaneTreeLaw μ n hnZ,
      Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf MeasurableSet.of_discrete]
    apply measure_mono_ae
    filter_upwards [ae_cond_mem (μ := rootModifiedLaw μ₀ μ.toMeasure)
      (measurableSet_sizeEvent n)] with T hT ht
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
    have hs := (toLocallyFinite_mem_sizeEvent_iff t n).mp hT
    change M (BGW.Looptrees.finiteTreeOrLeaf t.toLocallyFinite) < K at ht
    rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] at ht
    change A ≤ degree t.toLocallyFinite
    rw [PlaneTree.degree_toLocallyFinite]
    cases t with
    | node ts =>
      rw [PlaneTree.rootDegree_node]
      rw [PlaneTree.size_node] at hs
      have hsum : (ts.map PlaneTree.size).sum ≤ ts.length * K := by
        have aux (xs : List ℕ) (hx : ∀ k ∈ xs, k ≤ K) : xs.sum ≤ xs.length * K := by
          induction xs with
          | nil => simp
          | cons k xs ih =>
            simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have hl := ih fun i hi => hx i (List.mem_cons_of_mem _ hi)
            have hk := hx k List.mem_cons_self
            omega
        simpa only [List.length_map] using aux (ts.map PlaneTree.size) (fun k hk => by
          have hle : k ≤ (ts.map PlaneTree.size).foldr max 0 := List.le_max_of_le hk le_rfl
          exact hle.trans (by simpa only [M, largestRootSubtreeSize_node] using ht.le))
      by_contra! hlt
      have hAK : ts.length * K ≤ A * K := Nat.mul_le_mul_right K hlt.le
      omega
  have hF : Measurable F := measurable_from_top
  have hfg : Integrable (fun t => f (F t)) P :=
    Integrable.of_bound (f.continuous.measurable.comp hF).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun t => f.norm_coe_le_norm (F t))
  have hbound := RootModifiedResidualWalk.abs_integral_le_of_fiber_bounds P M measurable_from_top g
    (hfg.sub (integrable_const I)) (2 * ‖f‖) (show 0 ≤ ε / 2 by positivity) K hg
  have hgood (m : ℕ) (hmK : K ≤ m) (hmP : P {t | M t = m} ≠ 0) :
      ‖∫ t, g t ∂P[|{t | M t = m}]‖ ≤ ε / 2 := by
    let S : Set PlaneTree := {t | M t = m}
    have hmpos : 0 < m := (le_max_right _ _).trans hmK
    have hm : Admissible μ m := by
      intro hz
      apply hmP
      have he := rootModifiedPlaneTreeLaw_markedSet μ hnZ m (fun _ => True)
      rw [RootModifiedResidualWalk.markedRootWeight_factor μ₀ μ.toMeasure n m hmpos,
        selectedWeight_true μ m, hz, mul_zero, mul_zero] at he
      simpa [P, RootModifiedResidualWalk.markedSet, M, firstMaxSize_eq] using he
    have hcond : (P[|S]).map dominantRootSubtree =
        (BGW.Looptrees.exactPlaneTreeLaw μ m : Measure PlaneTree) :=
      cond_dominantRootSubtree_rootModifiedPlaneTreeLaw μ hm hmP
    let _ := cond_isProbabilityMeasure hmP
    have hs : ∀ᵐ t ∂P[|S], (dominantRootSubtree t).size = m := by
      filter_upwards [ae_cond_mem (μ := P) (s := S) MeasurableSet.of_discrete] with t ht
      have hMt : M t = m := ht
      rw [← hMt]
      apply size_dominantRootSubtree
      cases t with
      | node ts =>
        cases ts with
        | nil =>
          have he : M (.node []) = 0 := rfl
          exact (hmpos.ne' (hMt.symm.trans he)).elim
        | cons x xs => simp [PlaneTree.rootDegree_node]
    have hgi : Integrable (fun t => f (F t)) P[|S] :=
      Integrable.of_bound (f.continuous.measurable.comp hF).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun t => f.norm_coe_le_norm (F t))
    have hid : (∫ t, g t ∂P[|S]) =
        (∫ x, f x ∂((BGW.Looptrees.exactPlaneTreeLaw μ m).map (W m) : Measure (D 1 ℝ))) -
          I := by
      rw [integral_sub hgi (integrable_const I), integral_const, probReal_univ,
        one_smul]
      congr 1
      calc
        _ = ∫ t, f (W m (dominantRootSubtree t)) ∂P[|S] := integral_congr_ae
          (hs.mono fun t ht => by simp only [F, ht])
        _ = ∫ t, f (W m t) ∂(P[|S]).map dominantRootSubtree := by
          symm
          exact integral_map measurable_from_top.aemeasurable
            (f.continuous.measurable.comp measurable_from_top).aestronglyMeasurable
        _ = _ := by
          rw [hcond]
          symm
          exact integral_map measurable_from_top.aemeasurable
            f.continuous.measurable.aestronglyMeasurable
    rw [hid]
    exact (by
      simpa only [Real.dist_eq, Real.norm_eq_abs, W, I] using
        (hJ m ((le_max_left _ _).trans hmK) hm).le)
  have hlast := hbound hgood
  rw [integral_sub hfg (integrable_const I), integral_const, probReal_univ,
    one_smul] at hlast
  have hmap := integral_map (μ := P) hF.aemeasurable
    f.continuous.measurable.aestronglyMeasurable
  change dist (∫ x, f x ∂P.map F) I < ε
  rw [hmap, dist_eq_norm]
  have hb0 : 0 ≤ (P {t | M t < K}).toReal := ENNReal.toReal_nonneg
  have hb := (lt_div_iff₀ (show 0 < 2 * (1 + 2 * ‖f‖) by positivity)).mp hbad
  nlinarith

/-- In [KortchemskiMarzouk2015], along the aperiodic full size-conditioned root-modified sequence,
the dominant subtree sampled at its random size has the stable excursion walk limit. The norming
uses the random dominant size itself. -/
theorem tendsto_dominantRootSubtree_stepPath_randomSize
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hap : Attraction.Aperiodic μ)
    (hm0 : offspringMean μ₀ ≠ 0) (hmfin : offspringMean μ₀ ≠ ⊤) :
    Tendsto (fun n => (rootModifiedPlaneTreeLaw μ₀ μ n).map (fun t =>
      stepPath (dominantRootSubtree t).increments (B (dominantRootSubtree t).size))) atTop
      (𝓝 (levyExcLaw α)) := by
  apply (tendsto_dominantRootSubtree_stepPath_randomSize_admissible_aux μ h hm0 hmfin).mono_left
  exact le_inf le_rfl (le_principal_iff.mpr
    (rootModifiedLaw_sizeEvent_ne_zero_eventually μ h hap hm0 hmfin))

/-- The random-size dominant-walk convergence, restricted to original sizes whose
root-modified size event has positive mass. No aperiodicity hypothesis is imposed. -/
theorem tendsto_dominantRootSubtree_stepPath_randomSize_admissible
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hm0 : offspringMean μ₀ ≠ 0)
    (hmfin : offspringMean μ₀ ≠ ⊤) :
    Tendsto (fun n => (rootModifiedPlaneTreeLaw μ₀ μ n).map (fun t =>
      stepPath (dominantRootSubtree t).increments (B (dominantRootSubtree t).size)))
      (atTop ⊓ 𝓟 {n | rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0})
      (𝓝 (levyExcLaw α)) := by
  exact tendsto_dominantRootSubtree_stepPath_randomSize_admissible_aux μ h hm0 hmfin

private theorem tendsto_rootModifiedPlaneTree_stepPath_admissible_aux
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hm0 : offspringMean μ₀ ≠ 0)
    (hmfin : offspringMean μ₀ ≠ ⊤) :
    Tendsto (fun n => (rootModifiedPlaneTreeLaw μ₀ μ n).map (fun t =>
      stepPath t.increments (B n)))
      (atTop ⊓ 𝓟 {n | rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0})
      (𝓝 (levyExcLaw α)) := by
  let l := atTop ⊓ 𝓟 {n : ℕ | rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0}
  let P := rootModifiedPlaneTreeLaw μ₀ μ
  let s := dominantRootSubtree
  let u (n : ℕ) (t : PlaneTree) := stepPath (s t).increments (B (s t).size)
  let v (n : ℕ) (t : PlaneTree) := stepPath t.increments (B n)
  have hu : Tendsto (fun n => (P n).map (u n)) l (𝓝 (levyExcLaw α)) :=
    tendsto_dominantRootSubtree_stepPath_randomSize_admissible_aux μ h hm0 hmfin
  apply RootModifiedResidualWalk.weak_transfer P u v (fun _ => measurable_from_top)
    (fun _ => measurable_from_top) hu
  intro η δ hη hδ
  let z : D 1 ℝ := ofContinuous (T := 1) (ContinuousMap.const _ 0)
  obtain ⟨R, hR⟩ := RootModifiedResidualWalk.weak_tail hu z (ENNReal.ofReal_pos.mpr (half_pos hδ))
  obtain ⟨K, hK⟩ := rootModified_residual_tail h (μ₀ := μ₀) hm0 hmfin (half_pos hδ)
  have hrat (r : ℕ) : Tendsto (fun n : ℕ => B (n - (r + 1)) / B n) atTop (𝓝 1) := by
    simpa using Scalar.tendsto_div_of_tendsto_div' h one_pos (RootModifiedResidualWalk.sub_ratio (r + 1))
  have huni := (eventually_all_finite (Finset.range K).finite_toSet).2 fun r _ =>
    (Metric.tendsto_nhds.mp (hrat r) (η / (4 * ((R : ℝ) + 1))) (by positivity))
  have hB := (Scalar.tendsto_atTop h).const_div_atTop ((K : ℝ) + 1)
  have hn := tendsto_natCast_atTop_atTop.const_div_atTop ((K : ℝ) + 1)
  have hsmall : ∀ᶠ n : ℕ in atTop, ((K : ℝ) + 1) / n +
      ((K : ℝ) + 1) / B n < η / 2 := by
    have hlim := hn.add hB
    rw [zero_add] at hlim
    exact hlim.eventually (gt_mem_nhds (half_pos hη))
  have hshift : Tendsto (fun n : ℕ => n - 1) atTop atTop := tendsto_sub_atTop_nat 1
  have hK' := hshift.eventually hK
  change ∀ᶠ n in l, _
  apply eventually_inf_principal.mpr
  have hR' := eventually_inf_principal.mp hR
  filter_upwards [eventually_ge_atTop (K + 2), hK', hR', huni, hsmall]
    with n hnK hnres hnR hnrat hnsmall hpos
  have hnS : n - 1 + 1 = n := by omega
  let Q : Measure PlaneTree := P n
  let G : Set PlaneTree := {t | K ≤ n - 1 - largestRootSubtreeSize t}
  let H : Set PlaneTree := {t | (R : ℝ) ≤ dist (u n t) z}
  have hG : Q.real G < δ / 2 := by
    have hh := hnres (show rootModifiedLaw μ₀ μ.toMeasure (sizeEvent (n - 1 + 1)) ≠ 0 by
      simpa only [hnS] using hpos)
    simp only [hnS] at hh
    change (rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree).real G < δ / 2
    rw [coe_rootModifiedPlaneTreeLaw μ n hpos]
    exact hh
  have hH : Q.real H < δ / 2 := by
    have hh := hnR hpos
    change (Q.map (u n)) {x | (R : ℝ) ≤ dist x z} < _ at hh
    have hS : MeasurableSet {x : D 1 ℝ | (R : ℝ) ≤ dist x z} :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
    rw [Measure.map_apply measurable_from_top hS] at hh
    exact (ENNReal.toReal_lt_toReal (measure_ne_top Q H) ENNReal.ofReal_ne_top).2 hh
      |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hbad : {t | η ≤ dist (u n t) (v n t)} ≤ᵐ[Q] G ∪ H := by
    filter_upwards [ae_size_rootModifiedPlaneTreeLaw μ n hpos] with t ht hdist
    by_contra hbad
    have hr : n - 1 - largestRootSubtreeSize t < K :=
      lt_of_not_ge (fun hh => hbad (Or.inl hh))
    have hsmallu : dist (u n t) z < R := lt_of_not_ge (fun hh => hbad (Or.inr hh))
    have htroot : 0 < t.rootDegree := by
      cases t with
      | node ts =>
        cases ts with
        | nil => simp [PlaneTree.size_node] at ht; omega
        | cons x xs => simp [PlaneTree.rootDegree_node]
    let pre := ((t.rootDegree : ℤ) - 1) :: PlaneForest.increments (dominantRootPrefix t)
    let y := (s t).increments
    let suf := PlaneForest.increments (dominantRootSuffix t)
    have hword : t.increments = pre ++ y ++ suf := by
      simpa only [pre, y, s, suf, List.cons_append, List.append_assoc] using
        increments_eq_dominantRoot_concat htroot
    have hlen : (pre ++ y ++ suf).length = n := by
      rw [← hword, PlaneTree.length_increments, ht]
    have hy : y.length = largestRootSubtreeSize t := by
      change (s t).increments.length = _
      rw [PlaneTree.length_increments]
      exact size_dominantRootSubtree htroot
    have hrlen : pre.length + suf.length = n - 1 - largestRootSubtreeSize t + 1 := by
      have hp : 1 ≤ pre.length := Nat.succ_le_succ (Nat.zero_le _)
      simp only [List.length_append, hy] at hlen
      omega
    have hshort : (s t).size = n - ((n - 1 - largestRootSubtreeSize t) + 1) := by
      have hpy : y.length = (s t).size := PlaneTree.length_increments _
      simp only [List.length_append, hy] at hlen
      omega
    have hsp : 0 < B n := h.pos _ (by omega)
    have hxexc : IsTreeExcursion (pre ++ y ++ suf) := by
      rw [← hword]
      exact PlaneTree.isTreeExcursion_increments t
    obtain ⟨σ, _, hσ, hw⟩ := RootModifiedResidualWalk.exists_block_timeChange pre y suf hxexc
      (PlaneTree.isTreeExcursion_increments _) (Nat.succ_le_succ (Nat.zero_le _)) (B n) hsp
    let w := stepPath y (B n)
    have hpart : dist (v n t) w ≤ ((K : ℝ) + 1) / n + ((K : ℝ) + 1) / B n := by
      rw [dist_eq_j1Dist]
      apply (j1Dist_le_timeChange_cost zero_le_one _ _ σ).trans
      apply max_le
      · apply ciSup_le
        intro a
        rw [hlen] at hσ
        refine (hσ a).trans ?_
        have hh : ((pre.length + suf.length + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
          exact_mod_cast (show pre.length + suf.length + 1 ≤ K + 1 by omega)
        exact (div_le_div_of_nonneg_right hh (Nat.cast_nonneg n)).trans
          (le_add_of_nonneg_right (by positivity))
      · apply ciSup_le
        intro a
        have hw' := hw a
        rw [← hword] at hw'
        refine hw'.trans ?_
        have hh : ((pre.length + suf.length : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
          exact_mod_cast (show pre.length + suf.length ≤ K + 1 by omega)
        exact (div_le_div_of_nonneg_right hh hsp.le).trans
          (le_add_of_nonneg_left (by positivity))
    have hr' := hnrat (n - 1 - largestRootSubtreeSize t) (Finset.mem_range.mpr hr)
    rw [← hshort, Real.dist_eq] at hr'
    have hscale : dist (u n t) w ≤ |B (s t).size / B n - 1| * (R : ℝ) := by
      apply (dist_le_iSup_dist _ _).trans
      apply ciSup_le
      intro a
      have hap := (RootModifiedResidualWalk.abs_eval_le_dist_zero (u n t) a).trans hsmallu.le
      have he : w a = (B (s t).size / B n) * u n t a := by
        change _ / B n = (B (s t).size / B n) * (_ / B (s t).size)
        have hBs : B (s t).size ≠ 0 := (h.pos _ (PlaneTree.size_pos _)).ne'
        field_simp
        simp only [y, mul_comm]
      rw [Real.dist_eq, he, show u n t a - (B (s t).size / B n) * u n t a =
          -(B (s t).size / B n - 1) * u n t a by ring, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left hap (abs_nonneg _)
    have hscale' : dist (u n t) w < η / 2 := by
      have hh := (lt_div_iff₀ (show 0 < 4 * ((R : ℝ) + 1) by positivity)).mp hr'
      exact hscale.trans_lt (by nlinarith [abs_nonneg (B (s t).size / B n - 1)])
    have hd := dist_triangle (u n t) w (v n t)
    rw [dist_comm w (v n t)] at hd
    linarith
  apply lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae hbad))
  exact (measureReal_union_le G H).trans_lt (by linarith)

/-- **[KortchemskiMarzouk2015], Theorem `thm:convergence_contour_arbre_SG`.** For every
`1 < α ≤ 2`, the full size-conditioned root-modified Łukasiewicz path,
normalized by the original size and `B n`, converges to the normalized `α`-stable
excursion. The root law has finite positive mean and may have support different from that
of `μ`; ordinary offspring aperiodicity is retained from the source proof. -/
theorem tendsto_rootModifiedPlaneTree_stepPath
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hap : Attraction.Aperiodic μ)
    (hm0 : offspringMean μ₀ ≠ 0) (hmfin : offspringMean μ₀ ≠ ⊤) :
    Tendsto (fun n => (rootModifiedPlaneTreeLaw μ₀ μ n).map (fun t =>
      stepPath t.increments (B n))) atTop (𝓝 (levyExcLaw α)) := by
  apply (tendsto_rootModifiedPlaneTree_stepPath_admissible_aux μ h hm0 hmfin).mono_left
  exact le_inf le_rfl (le_principal_iff.mpr
    (rootModifiedLaw_sizeEvent_ne_zero_eventually μ h hap hm0 hmfin))

/-- The full-walk convergence, restricted to original sizes whose root-modified size event
has positive mass. No aperiodicity hypothesis is imposed. -/
theorem tendsto_rootModifiedPlaneTree_stepPath_admissible
    {μ₀ : Measure ℕ} [IsProbabilityMeasure μ₀] (μ : PMF ℕ) {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hm0 : offspringMean μ₀ ≠ 0)
    (hmfin : offspringMean μ₀ ≠ ⊤) :
    Tendsto (fun n => (rootModifiedPlaneTreeLaw μ₀ μ n).map (fun t =>
      stepPath t.increments (B n)))
      (atTop ⊓ 𝓟 {n | rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n) ≠ 0})
      (𝓝 (levyExcLaw α)) := by
  exact tendsto_rootModifiedPlaneTree_stepPath_admissible_aux μ h hm0 hmfin

end

end BGW.Laminations
