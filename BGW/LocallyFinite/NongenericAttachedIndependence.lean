/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
import BGW.LocallyFinite.BridgeStatistics
import BGW.LocallyFinite.Normalization
import BGW.LocallyFinite.NongenericAttachedIndependenceAuxCyclic
import BGW.LocallyFinite.NongenericAttachedIndependenceAuxTransfer
import all BGW.LocallyFinite.NongenericAttachedIndependenceAuxDecode
import all BGW.LocallyFinite.NongenericAttachedIndependenceAuxProbability
import all BGW.LocallyFinite.NongenericLocationAuxWalkProbability

/-!
# Independence of the growing attached forest

For fixed `0 < η < 1`, `attachedForestCutoff γ η n` is `k_n = ⌊γηn⌋₊`. Under
exact-size conditioning `(bienaymeLaw μ)[|sizeEvent n]`, the main theorem compares the law of the
first `k_n` ordered attached trees with `k_n` independent unconditioned Bienaymé trees. Child
positions are one-based through `PlaneTree.attachedChild`; `none` explicitly records an absent
slot. The iid product is embedded by `some`, hence gives probability zero to every absent slot.
The fixed-`k` theorem follows by projection, not by asserting control of positions of order `n`.

The source law is an atomic sum over finite plane trees of size `n`. Thus null size classes give
the zero measure, and no infinite-tree decoding or junk tree enters the statement. Plane trees
use this module's local discrete measurable structure; no global `MeasurableSpace PlaneTree`
instance is installed. A client restating these laws must reproduce local `⊤` structures on
`PlaneTree` and `Option PlaneTree`, together with their `MeasurableSingletonClass` instances.
`tvDist` has Mathlib's full, unhalved convention.

**Proof outline.** Ordered deletion is supplied by
`tendsto_tvDist_deletedIncrements`. Uniqueness follows from `nongeneric_uniqueMaxDegree`.
Rotation-invariant event transfer uses `conditioned_bridge_rotation_invariant_event`, and
`bridge_alignedCounts_event` supplies strict-maximum fibre reindexing. Decode the first `k_n`
forest blocks as in [Kortchemski2015NongenericTrees] `prop:links`. The increment weak law
`tendsto_iid_centered_sum` proves
exhaustion with the strict margin from `η < 1`; `tvDist_map_le_compl_of_good` supplies the
all-present TV comparison bounding the missing-slot error. Total variation then contracts
through decoding and prefix projection. The random-clock transfer and reversal tightness
through `t = 1` are consumers of, not premises for, this independence theorem.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal Classical

noncomputable section

/-- Local discrete measurable structure for finite tree slots; no global core instance. -/
local instance attachedPrefixPlaneTreeMeasurableSpace : MeasurableSpace PlaneTree := ⊤

/-- Singletons are measurable in the local discrete plane-tree structure. -/
local instance attachedPrefixPlaneTreeMeasurableSingletonClass :
    MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

/-- Local discrete measurable structure for optional finite tree slots. -/
local instance attachedPrefixOptionPlaneTreeMeasurableSpace : MeasurableSpace (Option PlaneTree) := ⊤

/-- Singleton optional slots are measurable in the local discrete structure. -/
local instance attachedPrefixOptionPlaneTreeMeasurableSingletonClass :
    MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}

/-- The growing number of attached trees in [Kortchemski2015NongenericTrees] `cor:indep`, `k_n =
⌊γηn⌋₊`.
`Nat.floor` truncates negative inputs to zero, and the cutoff is zero at `n = 0`. -/
def attachedForestCutoff (γ η : ℝ) (n : ℕ) : ℕ := ⌊γ * η * (n : ℝ)⌋₊

/-- The first `k` ordered attached trees, retaining absent slots as `none`. -/
def attachedTreePrefix (t : PlaneTree) (k : ℕ) : Fin k → Option PlaneTree :=
  fun j => t.attachedChild (j.val + 1)

/-- The unconditioned Bienaymé law on finite plane trees, as its weighted atomic measure.
For a probability offspring law, its total mass is the extinction probability. -/
def finiteBienaymeTreeLaw (μ : Measure ℕ) : Measure PlaneTree :=
  Measure.sum fun t : PlaneTree =>
    PlaneTree.weight (fun d => μ {d}) t • Measure.dirac t

/-- Embed an all-present vector of finite trees into the explicit-slot carrier. -/
def presentAttachedTreePrefix {k : ℕ} (x : Fin k → PlaneTree) :
    Fin k → Option PlaneTree := fun j => some (x j)

/-- The law of `k` independent finite Bienaymé trees, embedded in the all-present slots.
If the finite-tree mass is `q`, its total mass is `q ^ k`. At `k = 0` it is the unit Dirac
measure on the empty vector for every `q` (including `q = 0`, e.g. `μ = δ₁`);
for `k > 0` it is a probability law exactly when `q = 1`. -/
def iidAttachedTreeLaw (μ : Measure ℕ) (k : ℕ) :
    Measure (Fin k → Option PlaneTree) :=
  (Measure.pi fun _ : Fin k => finiteBienaymeTreeLaw μ).map presentAttachedTreePrefix

/-- The exact atomic size-conditioned law of the first `k` ordered attached slots.
It is zero at a null size class; at `k = 0` and a nonnull size class it is the unit Dirac
measure on the empty vector. -/
def attachedTreePrefixLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n k : ℕ) : Measure (Fin k → Option PlaneTree) :=
  Measure.sum fun t : {t : PlaneTree // t.size = n} =>
    ((bienaymeLaw μ)[|sizeEvent n]) {t.1.toLocallyFinite} •
      Measure.dirac (attachedTreePrefix t.1 k)

/-- Restrict a slot vector to its first `k` coordinates when `k ≤ N`. -/
def projectAttachedTreePrefix {k N : ℕ} (h : k ≤ N)
    (x : Fin N → Option PlaneTree) : Fin k → Option PlaneTree :=
  fun j => x (Fin.castLE h j)

/-- The finite-tree law is finite because the total tree weight is at most one. -/
instance finiteBienaymeTreeLaw_isFiniteMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (finiteBienaymeTreeLaw μ) := by
  refine ⟨?_⟩
  rw [finiteBienaymeTreeLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
  exact (tsum_weight_le_one μ).trans_lt ENNReal.one_lt_top

/-- The embedded finite product law is finite. -/
instance iidAttachedTreeLaw_isFiniteMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) : IsFiniteMeasure (iidAttachedTreeLaw μ k) := by
  dsimp [iidAttachedTreeLaw]
  infer_instance

private theorem attachedPrefix_attachedTreePrefixLaw_univ_le_one (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (n k : ℕ) : attachedTreePrefixLaw μ n k Set.univ ≤ 1 := by
  have heq : attachedTreePrefixLaw μ n k Set.univ =
      (bienaymeLaw μ)[|sizeEvent n] (PlaneTree.toLocallyFinite '' Set.univ) := by
    rw [attachedTreePrefixLaw, Measure.sum_apply _ MeasurableSet.univ,
      cond_sizeEvent_image_eq_tsum]
    apply tsum_congr
    intro t
    simp [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
  rw [heq]
  by_cases hn : bienaymeLaw μ (sizeEvent n) = 0
  · rw [cond_sizeEvent_eq_zero μ hn]
    simp
  · let _ := isProbabilityMeasure_cond_sizeEvent μ hn
    exact prob_le_one

/-- The exact conditioned prefix law is finite, including at a null size class. -/
instance attachedTreePrefixLaw_isFiniteMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n k : ℕ) : IsFiniteMeasure (attachedTreePrefixLaw μ n k) := by
  exact ⟨(attachedPrefix_attachedTreePrefixLaw_univ_le_one μ n k).trans_lt ENNReal.one_lt_top⟩

/-- Semantics of the weighted finite-tree law: its image is the finite-vertex restriction of the
Bienaymé law. -/
theorem finiteBienaymeTreeLaw_map_toLocallyFinite [IsProbabilityMeasure μ] :
    (finiteBienaymeTreeLaw μ).map PlaneTree.toLocallyFinite =
      (bienaymeLaw μ).restrict {T | FiniteVertices T} := by
  rw [bienaymeLaw_restrict_finiteVertices]
  ext A hA
  rw [Measure.map_apply measurableEmbedding_toLocallyFinite.measurable hA,
    finiteBienaymeTreeLaw, Measure.sum_apply _ (hA.preimage
      measurableEmbedding_toLocallyFinite.measurable), Measure.sum_apply _ hA]
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (hA.preimage measurableEmbedding_toLocallyFinite.measurable),
    Measure.dirac_apply' _ hA]
  rfl

/-- The exact prefix law evaluated on an event is the conditioned mass of its finite-tree
preimage, transported through `PlaneTree.toLocallyFinite`. -/
theorem attachedTreePrefixLaw_apply [IsProbabilityMeasure μ] (n k : ℕ)
    (A : Set (Fin k → Option PlaneTree)) :
    attachedTreePrefixLaw μ n k A =
      (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | attachedTreePrefix t k ∈ A}) := by
  rw [attachedTreePrefixLaw, Measure.sum_apply _ (Set.to_countable A).measurableSet,
    cond_sizeEvent_image_eq_tsum]
  apply tsum_congr
  intro t
  rw [Measure.smul_apply, Measure.dirac_apply' _ (Set.to_countable A).measurableSet,
    smul_eq_mul]
  by_cases ht : attachedTreePrefix t.1 k ∈ A <;> simp [ht]

private theorem attachedPrefix_decode_toLocallyFinite (t : PlaneTree) :
    (if h : FiniteVertices t.toLocallyFinite then
      PlaneTree.equivFiniteVertices.symm ⟨t.toLocallyFinite, h⟩ else PlaneTree.leaf) = t := by
  rw [dite_eq_left t.finiteVertices_toLocallyFinite]
  change PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t) = t
  rw [Equiv.symm_apply_apply]

private theorem attachedPrefix_measurable_attachedTreePrefix_decode (k : ℕ) :
    Measurable (fun T : Tree =>
      letI := Classical.propDecidable (FiniteVertices T)
      attachedTreePrefix
        (if h : FiniteVertices T then
          PlaneTree.equivFiniteVertices.symm ⟨T, h⟩ else PlaneTree.leaf) k) := by
  apply (measurable_const (a := attachedTreePrefix PlaneTree.leaf k)).measurable_of_countable_ne
  apply (Set.countable_range PlaneTree.toLocallyFinite).mono
  intro T hT
  by_contra h
  have hi : ¬ FiniteVertices T := by
    simpa only [LocallyFinite.range_toLocallyFinite, Set.mem_ofPred_eq] using h
  exact hT (by simp [hi])

/-- The atomic prefix law is the pushforward of the size-conditioned tree law by measurable
finite-tree decoding; the irrelevant infinite-tree fallback is `PlaneTree.leaf`. -/
theorem attachedTreePrefixLaw_eq_map [IsProbabilityMeasure μ] (n k : ℕ) :
    attachedTreePrefixLaw μ n k =
      ((bienaymeLaw μ)[|sizeEvent n]).map (fun T =>
        letI := Classical.propDecidable (FiniteVertices T)
        attachedTreePrefix
          (if h : FiniteVertices T then
            PlaneTree.equivFiniteVertices.symm ⟨T, h⟩ else PlaneTree.leaf) k) := by
  classical
  let F : Tree → (Fin k → Option PlaneTree) := fun T =>
    attachedTreePrefix
      (if h : FiniteVertices T then
        PlaneTree.equivFiniteVertices.symm ⟨T, h⟩ else PlaneTree.leaf) k
  have hF : Measurable F := attachedPrefix_measurable_attachedTreePrefix_decode k
  ext A hA
  have hpre : ((bienaymeLaw μ)[|sizeEvent n]) (F ⁻¹' A) =
      ((bienaymeLaw μ)[|sizeEvent n])
        (PlaneTree.toLocallyFinite '' {t | attachedTreePrefix t k ∈ A}) := by
    simp only [ProbabilityTheory.cond_apply (measurableSet_sizeEvent n)]
    congr 2
    ext T
    constructor
    · rintro ⟨hsize, hTA⟩
      obtain ⟨t, rfl⟩ : ∃ t : PlaneTree, t.toLocallyFinite = T := by
        have hfin : T ∈ Set.range PlaneTree.toLocallyFinite := by
          rw [LocallyFinite.range_toLocallyFinite]
          exact hsize.1
        exact hfin
      refine ⟨hsize, t, ?_, rfl⟩
      simpa only [F, Set.mem_preimage, attachedPrefix_decode_toLocallyFinite,
        Set.mem_ofPred_eq] using hTA
    · rintro ⟨hsize, t, htA, rfl⟩
      refine ⟨hsize, ?_⟩
      simpa only [F, attachedPrefix_decode_toLocallyFinite, Set.mem_preimage,
        Set.mem_ofPred_eq] using htA
  rw [Measure.map_apply hF hA, hpre, ← attachedTreePrefixLaw_apply]

/-- On an all-present singleton, the reference law factors into the Bienaymé tree weights. -/
theorem iidAttachedTreeLaw_present_singleton [IsProbabilityMeasure μ]
    (k : ℕ) (x : Fin k → PlaneTree) :
    iidAttachedTreeLaw μ k {presentAttachedTreePrefix x} =
      ∏ j, PlaneTree.weight (fun d => μ {d}) (x j) := by
  have hinj : Function.Injective (@presentAttachedTreePrefix k) := by
    intro y z hyz
    funext j
    exact Option.some.inj (congrFun hyz j)
  have hpre : presentAttachedTreePrefix ⁻¹' {presentAttachedTreePrefix x} = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hinj.eq_iff
  rw [iidAttachedTreeLaw, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), hpre, Measure.pi_singleton]
  apply Finset.prod_congr rfl
  intro j _
  rw [finiteBienaymeTreeLaw, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    smul_eq_mul]
  simp [Set.indicator_apply, mul_ite]

/-- At a nonnull size class, the conditioned attached-prefix law has mass one. -/
theorem attachedTreePrefixLaw_mass_one [IsProbabilityMeasure μ]
    {n : ℕ} (hn : bienaymeLaw μ (sizeEvent n) ≠ 0) (k : ℕ) :
    attachedTreePrefixLaw μ n k Set.univ = 1 := by
  have heq : attachedTreePrefixLaw μ n k Set.univ =
      (bienaymeLaw μ)[|sizeEvent n] (PlaneTree.toLocallyFinite '' Set.univ) := by
    rw [attachedTreePrefixLaw, Measure.sum_apply _ MeasurableSet.univ,
      cond_sizeEvent_image_eq_tsum]
    apply tsum_congr
    intro t
    simp [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
  rw [heq]
  rw [ProbabilityTheory.cond_apply (measurableSet_sizeEvent n)]
  have hsub : sizeEvent n ⊆ PlaneTree.toLocallyFinite '' Set.univ := by
    intro T hT
    have hfin : T ∈ Set.range PlaneTree.toLocallyFinite := by
      rw [LocallyFinite.range_toLocallyFinite]
      exact hT.1
    obtain ⟨t, rfl⟩ := hfin
    exact ⟨t, trivial, rfl⟩
  rw [Set.inter_eq_left.mpr hsub]
  exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)

/-- Under almost-sure finiteness, the embedded iid reference law has mass one. -/
theorem iidAttachedTreeLaw_mass_one [IsProbabilityMeasure μ]
    (hq : bienaymeLaw μ {T | FiniteVertices T} = 1) (k : ℕ) :
    iidAttachedTreeLaw μ k Set.univ = 1 := by
  have hf : finiteBienaymeTreeLaw μ Set.univ = 1 := by
    have hm := congrArg (fun ν : Measure Tree => ν Set.univ)
      (finiteBienaymeTreeLaw_map_toLocallyFinite (μ := μ))
    simpa only [Measure.map_apply measurableEmbedding_toLocallyFinite.measurable
      MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
      Set.inter_univ, Set.univ_inter, hq] using hm
  rw [iidAttachedTreeLaw, Measure.map_apply (measurable_of_countable _)
    MeasurableSet.univ, Set.preimage_univ, Measure.pi_univ]
  simp [hf]

/-- Projection commutes with the exact conditioned prefix laws. -/
theorem attachedTreePrefixLaw_map_project [IsProbabilityMeasure μ]
    {k N : ℕ} (h : k ≤ N) (n : ℕ) :
    (attachedTreePrefixLaw μ n N).map (projectAttachedTreePrefix h) =
      attachedTreePrefixLaw μ n k := by
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA,
    attachedTreePrefixLaw_apply, attachedTreePrefixLaw_apply]
  congr 2

/-- Projection commutes with the embedded iid laws when the finite-tree law has mass one.
Pushforward preserves the source mass `q ^ N`, whereas the `k`-fold target has mass `q ^ k`.
Without `hq`, projection can discard mass: for example `μ = δ₁`, `N = 1`, and `k = 0`. -/
theorem iidAttachedTreeLaw_map_project [IsProbabilityMeasure μ]
    (hq : bienaymeLaw μ {T | FiniteVertices T} = 1) {k N : ℕ} (h : k ≤ N) :
    (iidAttachedTreeLaw μ N).map (projectAttachedTreePrefix h) =
      iidAttachedTreeLaw μ k := by
  have hf : finiteBienaymeTreeLaw μ Set.univ = 1 := by
    have hm := congrArg (fun ν : Measure Tree => ν Set.univ)
      (finiteBienaymeTreeLaw_map_toLocallyFinite (μ := μ))
    simpa only [Measure.map_apply measurableEmbedding_toLocallyFinite.measurable
      MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, hq] using hm
  let _ : IsProbabilityMeasure (finiteBienaymeTreeLaw μ) := ⟨hf⟩
  let p : (Fin N → PlaneTree) → (Fin k → PlaneTree) := fun x j => x (Fin.castLE h j)
  have hp : Measurable p := Measurable.of_eval fun j => measurable_pi_apply (Fin.castLE h j)
  have hproj : (Measure.pi fun _ : Fin N => finiteBienaymeTreeLaw μ).map p =
      Measure.pi fun _ : Fin k => finiteBienaymeTreeLaw μ := by
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply hp (MeasurableSet.univ_pi hs)]
    have hpre : p ⁻¹' Set.pi Set.univ s = Set.pi Set.univ
        (fun i : Fin N => if hi : i.val < k then s ⟨i.val, hi⟩ else Set.univ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hx i
        by_cases hi : i.val < k
        · simpa [hi, p] using hx ⟨i.val, hi⟩
        · simp [hi]
      · intro hx j
        simpa [p] using hx (Fin.castLE h j)
    rw [hpre, Measure.pi_pi]
    have he (i : Fin N) : finiteBienaymeTreeLaw μ
        (if hi : i.val < k then s ⟨i.val, hi⟩ else Set.univ) =
        if hi : i.val < k then finiteBienaymeTreeLaw μ (s ⟨i.val, hi⟩) else 1 := by
      split_ifs <;> simp
    simp_rw [he]
    rw [Fin.prod_univ_eq_prod_range
      (fun i => if hi : i < k then finiteBienaymeTreeLaw μ (s ⟨i, hi⟩) else 1) N]
    calc
      _ = ∏ i ∈ Finset.range k,
          if hi : i < k then finiteBienaymeTreeLaw μ (s ⟨i, hi⟩) else 1 :=
        (Finset.prod_subset (Finset.range_mono h) (by
          intro i _ hi
          simp only [Finset.mem_range, not_lt] at hi
          simp [hi])).symm
      _ = ∏ j : Fin k,
          if hj : j.val < k then finiteBienaymeTreeLaw μ (s ⟨j.val, hj⟩) else 1 :=
        (Fin.prod_univ_eq_prod_range
          (fun i => if hi : i < k then finiteBienaymeTreeLaw μ (s ⟨i, hi⟩) else 1) k).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        simp [j.isLt]
  rw [iidAttachedTreeLaw, iidAttachedTreeLaw]
  calc
    ((Measure.pi fun _ : Fin N => finiteBienaymeTreeLaw μ).map
        presentAttachedTreePrefix).map (projectAttachedTreePrefix h) =
        (Measure.pi fun _ : Fin N => finiteBienaymeTreeLaw μ).map
          (projectAttachedTreePrefix h ∘ presentAttachedTreePrefix) :=
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)
    _ = (Measure.pi fun _ : Fin N => finiteBienaymeTreeLaw μ).map
        (presentAttachedTreePrefix ∘ p) := by rfl
    _ = ((Measure.pi fun _ : Fin N => finiteBienaymeTreeLaw μ).map p).map
        presentAttachedTreePrefix :=
      (Measure.map_map (measurable_of_countable _) hp).symm
    _ = _ := by rw [hproj]

/-- [Kortchemski2015NongenericTrees] `cor:indep`. For each fixed `0 < η < 1`, the first
`⌊γηn⌋₊` ordered attached trees under exact-size conditioning converge in total variation to
that many iid Bienaymé trees. Absent source slots are explicit; the product is all-present. -/
theorem nongeneric_attachedTreePrefix_tvDist [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    Tendsto (fun n : ℕ => tvDist
      (attachedTreePrefixLaw μ n (attachedForestCutoff γ η n))
      (iidAttachedTreeLaw μ (attachedForestCutoff γ η n))) atTop (𝓝 0) := by
  have hγpos : 0 < γ := by
    have hm := h.mean_lt_one
    rw [hγ] at hm
    linarith
  have hintNat : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact lt_irrefl 0 hp
  have hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ k, (k : ℝ) ∂μ) := by
    simpa only [ENNReal.ofReal_natCast] using
      (ofReal_integral_eq_lintegral_ofReal hintNat
        (ae_of_all μ fun k : ℕ => Nat.cast_nonneg k)).symm
  have hne : μ {1} ≠ 1 := by
    intro hμ1
    have hae : ∀ᵐ k : ℕ ∂μ, k = 1 := by
      rw [ae_iff, show {a : ℕ | ¬a = 1} = {1}ᶜ from by ext k; simp]
      exact (prob_compl_eq_zero_iff (measurableSet_singleton (1 : ℕ))).2 hμ1
    have hm1 : ∫ k, (k : ℝ) ∂μ = 1 := by
      calc
        _ = ∫ _ : ℕ, (1 : ℝ) ∂μ := integral_congr_ae (hae.mono fun k hk => by simp [hk])
        _ = 1 := by simp
    exact h.mean_lt_one.ne hm1
  have hq : bienaymeLaw μ {T | FiniteVertices T} = 1 := by
    apply bienaymeLaw_finiteVertices_eq_one μ
    · rw [hm]
      exact (ENNReal.ofReal_le_one).2 h.mean_lt_one.le
    · exact hne
  let decode (n : ℕ) := NongenericAttachedIndependence.attachedPrefixDecode (m := n - 1)
    (attachedForestCutoff γ η n)
  let R (n : ℕ) := (bridgeCountsLaw μ n).map (deletedIncrements n)
  let P (n : ℕ) := Measure.pi fun _ : Fin (n - 1) =>
    Probability.WordStatistics.incrementLaw μ
  let B (n : ℕ) := (R n).map (decode n)
  let C (n : ℕ) := (P n).map (decode n)
  have hBC : Tendsto (fun n => tvDist (B n) (C n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => tvDist_nonneg) ?_ h.tendsto_tvDist_deletedIncrements
    intro n
    let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ n) := by
      unfold bridgeCountsLaw
      infer_instance
    let _ : IsProbabilityMeasure (Probability.WordStatistics.incrementLaw μ) := by
      unfold Probability.WordStatistics.incrementLaw
      infer_instance
    exact BGW.Probability.TotalVariation.tvDist_map_le (R n) (P n) (decode n)
      (measurable_of_countable _)
  have hAB : Tendsto (fun n => tvDist
      (attachedTreePrefixLaw μ n (attachedForestCutoff γ η n)) (B n)) atTop (𝓝 0) := by
    let U := BGW.StableTrees.LeafConditioning.finiteTreeEvent
      (fun t : PlaneTree => t.maximalVertices.card = 1)
    have hu : Tendsto (fun n : ℕ => 1 - ((bienaymeLaw μ)[|sizeEvent n]).real U)
        atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (nongeneric_uniqueMaxDegree h)
    refine squeeze_zero' (g := fun n : ℕ => 2 * (1 - ((bienaymeLaw μ)[|sizeEvent n]).real U))
      (Eventually.of_forall fun _ => tvDist_nonneg) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      let n := m + 1
      let k := attachedForestCutoff γ η n
      let T := (bienaymeLaw μ)[|sizeEvent n]
      let Q := bridgeCountsLaw μ n
      let V : Set (Fin n → ℕ) := {ω | NongenericAttachedIndependence.uniqueDegree (List.ofFn ω)}
      let _ : IsZeroOrProbabilityMeasure Q := by unfold Q bridgeCountsLaw; infer_instance
      have hU : MeasurableSet U :=
        BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _
      have hV : MeasurableSet V := (Set.to_countable V).measurableSet
      have huV : T.real U = Q.real V := by
        have he : finiteDegreeEvent NongenericAttachedIndependence.uniqueDegree = U := by
          unfold finiteDegreeEvent U
          congr 1
          funext t
          exact propext (NongenericAttachedIndependence.uniqueDegree_tree t)
        rw [← he]
        exact congrArg ENNReal.toReal
          (bridge_degree_permutation_event μ NongenericAttachedIndependence.uniqueDegree
            (fun _ _ hp => NongenericAttachedIndependence.uniqueDegree_perm hp)).symm
      apply BGW.Probability.TotalVariation.tvDist_le_of_forall_set
      intro A hA
      let D := PlaneTree.toLocallyFinite '' {t | attachedTreePrefix t k ∈ A}
      let E : Set (Fin n → ℕ) := (decode n ∘ deletedIncrements n) ⁻¹' A
      have heq : T.real (D ∩ U) = Q.real (E ∩ V) := by
        apply congrArg ENNReal.toReal
        have hdecode (s : PlaneTree) :
            NongenericAttachedIndependence.decodeResidualCounts k (NongenericAttachedIndependence.alignedCounts s.degrees) =
              attachedTreePrefix s k := NongenericAttachedIndependence.decodeResidualCounts_aligned_tree s k
        have hset : D ∩ U = finiteDegreeEvent (fun ds => NongenericAttachedIndependence.uniqueDegree ds ∧
            NongenericAttachedIndependence.decodeResidualCounts k (NongenericAttachedIndependence.alignedCounts ds) ∈ A) := by
          ext t
          constructor
          · rintro ⟨⟨s, hs, rfl⟩, ⟨r, hr, hu⟩⟩
            have he := PlaneTree.toLocallyFinite_injective hr
            subst r
            refine ⟨s, rfl, (NongenericAttachedIndependence.uniqueDegree_tree s).mpr hu, ?_⟩
            rw [hdecode]
            exact hs
          · rintro ⟨s, rfl, hu, ha⟩
            refine ⟨⟨s, ?_, rfl⟩, ⟨s, rfl, (NongenericAttachedIndependence.uniqueDegree_tree s).mp hu⟩⟩
            rw [hdecode] at ha
            exact ha
        have hrot (ds : List ℕ) (i : ℕ) :
            (NongenericAttachedIndependence.uniqueDegree (ds.rotate i) ∧
              NongenericAttachedIndependence.decodeResidualCounts k (NongenericAttachedIndependence.alignedCounts (ds.rotate i)) ∈ A) ↔
            (NongenericAttachedIndependence.uniqueDegree ds ∧
              NongenericAttachedIndependence.decodeResidualCounts k (NongenericAttachedIndependence.alignedCounts ds) ∈ A) := by
          have hue := NongenericAttachedIndependence.uniqueDegree_perm (List.rotate_perm ds i)
          constructor
          · rintro ⟨hus, ha⟩
            exact ⟨hue.mp hus, NongenericAttachedIndependence.alignedCounts_rotate (hue.mp hus) i ▸ ha⟩
          · rintro ⟨hus, ha⟩
            exact ⟨hue.mpr hus, (NongenericAttachedIndependence.alignedCounts_rotate hus i).symm ▸ ha⟩
        rw [hset, ← NongenericAttachedIndependence.bridge_degree_rotation_event μ _ hrot]
        refine (NongenericAttachedIndependence.bridge_alignedCounts_event μ (m := m)
          (fun ds => NongenericAttachedIndependence.decodeResidualCounts k ds ∈ A)).trans ?_
        change bridgeCountsLaw μ n _ = bridgeCountsLaw μ n (E ∩ V)
        congr 1
        ext ω
        have hd := NongenericAttachedIndependence.attachedPrefixDecode_eq_decodeResidualCounts
          (k := k) (NongenericAttachedIndependence.ofFn_deletedIncrements ω)
        change (NongenericAttachedIndependence.uniqueDegree (List.ofFn ω) ∧
          NongenericAttachedIndependence.decodeResidualCounts k (Probability.WordStatistics.deleteMaxCounts (List.ofFn ω))
            ∈ A) ↔ (NongenericAttachedIndependence.attachedPrefixDecode k (deletedIncrements (m + 1) ω) ∈ A ∧
              NongenericAttachedIndependence.uniqueDegree (List.ofFn ω))
        rw [hd, and_comm]
      have hb : (B n).real A = Q.real E := by
        simp only [B, R, Q, Measure.real, Measure.map_apply (measurable_of_countable _),
          (measurable_of_countable _ hA), hA, E, Set.preimage_comp]
      change |(attachedTreePrefixLaw μ n k).real A - (B n).real A| ≤ 1 - T.real U
      rw [hb, Measure.real, attachedTreePrefixLaw_apply]
      exact NongenericAttachedIndependence.abs_measureReal_sub_le T Q hU hV heq huV
    · simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hu
  let G (n : ℕ) : Set (Fin (n - 1) → ℤ) :=
    {z | NongenericAttachedIndependence.attachedDecodeGood (attachedForestCutoff γ η n) z}
  let H (n : ℕ) : Set (Fin (n - 1) → ℤ) := {z | ∀ a ∈ List.ofFn z, -1 ≤ a}
  let S (n : ℕ) := G n ∩ H n
  have hSupport (n : ℕ) : ∀ᵐ z ∂P n, ∀ a ∈ List.ofFn z, -1 ≤ a := by
    have hs : ∀ᵐ z ∂P n, ∀ i, -1 ≤ z i := by
      change ∀ᵐ z ∂(Measure.pi fun _ : Fin (n - 1) =>
        Probability.WordStatistics.incrementLaw μ), ∀ i, -1 ≤ z i
      rw [← map_count_increments μ (n - 1),
        ae_map_iff (measurable_of_countable _).aemeasurable
          (Set.to_countable {z : Fin (n - 1) → ℤ | ∀ i, -1 ≤ z i}).measurableSet]
      exact Eventually.of_forall fun ω i => by omega
    filter_upwards [hs] with z hz
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hz i
  have hbad : Tendsto (fun n => (P n).real (S n)ᶜ) atTop (𝓝 0) := by
    have heq (n : ℕ) : (P n).real (S n)ᶜ = (P n).real (G n)ᶜ := by
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [hSupport n] with z hz
      apply propext
      simp [S, H, G, hz]
    rw [show (fun n => (P n).real (S n)ᶜ) = (fun n => (P n).real (G n)ᶜ) from funext heq]
    simpa only [P, G, attachedForestCutoff, Set.compl_ofPred] using
      NongenericAttachedIndependence.tendsto_attachedDecodeGood h hγ hη₀ hη₁
  have hCI : Tendsto (fun n => tvDist (C n)
      (iidAttachedTreeLaw μ (attachedForestCutoff γ η n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hbad) (ε / 2) (half_pos hε)] with n hn
    let _ : IsProbabilityMeasure (Probability.WordStatistics.incrementLaw μ) := by
      unfold Probability.WordStatistics.incrementLaw
      infer_instance
    let _ : IsProbabilityMeasure (iidAttachedTreeLaw μ (attachedForestCutoff γ η n)) :=
      ⟨iidAttachedTreeLaw_mass_one hq _⟩
    have hSingle (y : Fin (attachedForestCutoff γ η n) → Option PlaneTree) :
        ((P n).restrict (S n)) (NongenericAttachedIndependence.attachedPrefixDecode
          (attachedForestCutoff γ η n) ⁻¹' {y}) ≤
            iidAttachedTreeLaw μ (attachedForestCutoff γ η n) {y} := by
      rw [Measure.restrict_apply (Set.to_countable _).measurableSet]
      by_cases hy : ∃ x, y = presentAttachedTreePrefix x
      · obtain ⟨x, rfl⟩ := hy
        by_cases hsize : PlaneForest.size (List.ofFn x) ≤ n - 1
        · rw [iidAttachedTreeLaw_present_singleton]
          calc
            (P n) (NongenericAttachedIndependence.attachedPrefixDecode (attachedForestCutoff γ η n) ⁻¹'
                {presentAttachedTreePrefix x} ∩ S n) ≤
                (P n) {z | PlaneForest.degrees (List.ofFn x) <+:
                  List.ofFn fun j => (z j + 1).toNat} := by
              apply measure_mono ?_
              intro z hz
              exact NongenericAttachedIndependence.degrees_prefix_of_attachedPrefixDecode_good
                hz.2.2 hz.2.1 (Set.mem_singleton_iff.mp hz.1)
            _ = _ := NongenericAttachedIndependence.increment_degreePrefix x hsize
        · have hempty : NongenericAttachedIndependence.attachedPrefixDecode (attachedForestCutoff γ η n) ⁻¹'
              {presentAttachedTreePrefix x} ∩ S n = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro z hz
            have hpre := NongenericAttachedIndependence.degrees_prefix_of_attachedPrefixDecode_good
              hz.2.2 hz.2.1 (Set.mem_singleton_iff.mp hz.1)
            have hlen := hpre.length_le
            rw [NongenericAttachedIndependence.degrees_length] at hlen
            exact hsize (by simpa only [List.length_ofFn] using hlen)
          rw [hempty, measure_empty]
          exact bot_le
      · have hempty : NongenericAttachedIndependence.attachedPrefixDecode (attachedForestCutoff γ η n) ⁻¹'
            {y} ∩ S n = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨x, hx⟩ := NongenericAttachedIndependence.attachedPrefixDecode_good hz.2.2 hz.2.1
          apply hy
          refine ⟨x, ?_⟩
          calc
            y = NongenericAttachedIndependence.attachedPrefixDecode (attachedForestCutoff γ η n) z :=
              (Set.mem_singleton_iff.mp hz.1).symm
            _ = presentAttachedTreePrefix x := hx
        rw [hempty, measure_empty]
        exact bot_le
    have hbound (A : Set (Fin (attachedForestCutoff γ η n) → Option PlaneTree))
        (hA : MeasurableSet A) : ((P n).restrict (S n))
          (NongenericAttachedIndependence.attachedPrefixDecode (attachedForestCutoff γ η n) ⁻¹' A) ≤
            iidAttachedTreeLaw μ (attachedForestCutoff γ η n) A := by
      rw [← Measure.map_apply (measurable_of_countable _) hA,
        ← Measure.tsum_indicator_apply_singleton (((P n).restrict (S n)).map
          (NongenericAttachedIndependence.attachedPrefixDecode (attachedForestCutoff γ η n))) A hA,
        ← Measure.tsum_indicator_apply_singleton
          (iidAttachedTreeLaw μ (attachedForestCutoff γ η n)) A hA]
      apply ENNReal.tsum_le_tsum
      intro y
      by_cases hy : y ∈ A
      · simpa only [Set.indicator_of_mem hy, Measure.map_apply (measurable_of_countable _)
          (measurableSet_singleton _)] using hSingle y
      · simp only [Set.indicator_of_notMem hy, zero_le]
    have htv := NongenericAttachedIndependence.tvDist_map_le_compl_of_good (P n)
      (iidAttachedTreeLaw μ (attachedForestCutoff γ η n))
      (NongenericAttachedIndependence.attachedPrefixDecode (attachedForestCutoff γ η n)) (measurable_of_countable _)
      (S n) (Set.to_countable _).measurableSet hbound
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg]
    exact htv.trans_lt (by linarith)
  have htri (n : ℕ) : tvDist
      (attachedTreePrefixLaw μ n (attachedForestCutoff γ η n))
      (iidAttachedTreeLaw μ (attachedForestCutoff γ η n)) ≤
      (tvDist (attachedTreePrefixLaw μ n (attachedForestCutoff γ η n)) (B n) +
        tvDist (B n) (C n)) + tvDist (C n)
          (iidAttachedTreeLaw μ (attachedForestCutoff γ η n)) := by
    let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ n) := by
      unfold bridgeCountsLaw
      infer_instance
    let _ : IsProbabilityMeasure (Probability.WordStatistics.incrementLaw μ) := by
      unfold Probability.WordStatistics.incrementLaw
      infer_instance
    calc
      _ ≤ tvDist (attachedTreePrefixLaw μ n (attachedForestCutoff γ η n)) (B n) +
          tvDist (B n) (iidAttachedTreeLaw μ (attachedForestCutoff γ η n)) :=
        tvDist_triangle _ _ _
      _ ≤ _ := by
        have hc := tvDist_triangle (B n) (C n)
          (iidAttachedTreeLaw μ (attachedForestCutoff γ η n))
        linarith only [hc]
  apply squeeze_zero (fun _ => tvDist_nonneg) (fun n => htri n)
  simpa only [add_zero] using (hAB.add hBC).add hCI

/-- Fixed-`k` asymptotic factorization, obtained from the growing theorem by projection and TV
contraction. This supplies the required finite marginal, without claiming control at
positions of linear order. Its proof derives `hq` from `h.mean_lt_one`, the supplied mean
identity, and `bienaymeLaw_finiteVertices_eq_one`. -/
theorem nongeneric_attachedTreePrefix_tvDist_fixed [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (k : ℕ) :
    Tendsto (fun n : ℕ => tvDist (attachedTreePrefixLaw μ n k)
      (iidAttachedTreeLaw μ k)) atTop (𝓝 0) := by
  have hγpos : 0 < γ := by
    have hm := h.mean_lt_one
    rw [hγ] at hm
    linarith
  have hintNat : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact lt_irrefl 0 hp
  have hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ k, (k : ℝ) ∂μ) := by
    simpa only [ENNReal.ofReal_natCast] using
      (ofReal_integral_eq_lintegral_ofReal hintNat
        (ae_of_all μ fun k : ℕ => Nat.cast_nonneg k)).symm
  have hne : μ {1} ≠ 1 := by
    intro hμ1
    have hae : ∀ᵐ k : ℕ ∂μ, k = 1 := by
      rw [ae_iff, show {a : ℕ | ¬a = 1} = {1}ᶜ from by ext k; simp]
      exact (prob_compl_eq_zero_iff (measurableSet_singleton (1 : ℕ))).2 hμ1
    have hm1 : ∫ k, (k : ℝ) ∂μ = 1 := by
      calc
        _ = ∫ _ : ℕ, (1 : ℝ) ∂μ := integral_congr_ae (hae.mono fun k hk => by simp [hk])
        _ = 1 := by simp
    exact h.mean_lt_one.ne hm1
  have hq : bienaymeLaw μ {T | FiniteVertices T} = 1 := by
    apply bienaymeLaw_finiteVertices_eq_one μ
    · rw [hm]
      exact (ENNReal.ofReal_le_one).2 h.mean_lt_one.le
    · exact hne
  have hreal : Tendsto (fun n : ℕ => γ * (1 / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hγpos (by norm_num))
  have hcut : Tendsto (fun n => attachedForestCutoff γ (1 / 2) n) atTop atTop :=
    tendsto_nat_floor_atTop.comp hreal
  have hg := nongeneric_attachedTreePrefix_tvDist h hγ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hg) ε hε, hcut.eventually_ge_atTop k] with n hn hkn
  have hc := BGW.Probability.TotalVariation.tvDist_map_le
    (attachedTreePrefixLaw μ n (attachedForestCutoff γ (1 / 2) n))
    (iidAttachedTreeLaw μ (attachedForestCutoff γ (1 / 2) n))
    (projectAttachedTreePrefix hkn) (measurable_of_countable _)
  rw [attachedTreePrefixLaw_map_project, iidAttachedTreeLaw_map_project hq] at hc
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hn ⊢
  exact hc.trans_lt hn
