/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.Normalization
public import BGW.LocallyFinite.SurvivalBridges
public import BGW.LocallyFinite.Topology
public import BGW.Tree.LocallyFinite
public import BGW.Tree.Excursion
public import BGW.Looptrees.DominantCycle
public import BGW.Probability.RandomWalk.NegativeDriftPathLimit
public import BGW.StableTrees.Attraction.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Pareto
public import BGW.Looptrees.AtLeastSizeCircle
import BGW.StableTrees.Attraction.TailTransfer
import BGW.Tree.FringeWalk
import BGW.LocallyFinite.Atoms
import BGW.StableTrees.LeafConditioning.Passage.Atoms
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import all BGW.Looptrees.TailTreeMaximumAux
import all BGW.Looptrees.TailTreeMaximumAux2
import all BGW.Looptrees.TailTreeMaximumAux3
import all BGW.Looptrees.TailTreeMaximumAux4
import all BGW.Looptrees.TailTreeMaximumAux5

/-!
# The maximum-degree vertex of a subcritical heavy-tailed BGW tree of size at least `n`

Let `μ` be an offspring law with mean `m_μ < 1` whose step law `K - 1` has a closed right tail
regularly varying with index `-β`, `β > 1`. Let `τₙ` be a BGW tree conditioned on having
at least `n` vertices. Then `maxDegree τₙ / n` converges in law to the Pareto variable `J` with
`P(J ≥ x) = ((1 - m_μ) / x) ^ β` for `x ≥ 1 - m_μ`; with probability tending to one
the maximum degree is attained at a single vertex; and the largest connected component of `τₙ`
deprived of its
lexicographically first maximum-degree vertex, the component towards the root included, has size
`o(n)` in probability. These are the three tree statements in the proof of Theorem 1.1 of
[KortchemskiRichier2020].

The proof codes the tree by the first `ζ` increments of a random walk with steps `K - 1`
conditioned on `ζ ≥ n`, where `ζ` is the first time the walk is negative. The first-passage
decoder and its law identity are exported.

Every division by `(n : ℝ)` uses Lean's totalized division, hence equals `0` when `n = 0`.
At `n = 0`, `tailPlaneTreeLaw μ 0` is the decoded unconditioned BGW law.

Plane trees carry the discrete σ-algebra `planeTreeMeasurableSpace`, activated locally; consumers
activate the same instance.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

-- The discrete tree sigma-algebra (`BGW.Looptrees.FiniteTreeDecode`), installed locally.
attribute [local instance] planeTreeMeasurableSpace

namespace BGW.Looptrees

open BGW.Analysis.RegularVariation
open BGW.LocallyFinite (offspringMean)
open BGW.Probability.RandomWalk
open BGW.StableTrees (stepLaw)
open TailTreeMaximumGeometry (sum_map_range_tailTreeMaximum walkPath_eq_sum_take_tailTreeMaximum)

/-! #### Step-law adapters -/

/-- A finite offspring mean makes the step `K - 1` of the Łukasiewicz walk integrable. -/
theorem integrable_stepLaw_of_offspringMean_ne_top {μ : PMF ℕ}
    (hm : offspringMean μ.toMeasure ≠ ∞) :
    Integrable (fun z : ℤ => (z : ℝ)) (stepLaw μ) := by
  have hmean : ∑' j : ℕ, (j : ℝ≥0∞) * μ j ≠ ∞ := by
    rwa [← BGW.LocallyFinite.offspringMean_toMeasure]
  have hnat : Integrable (fun j : ℕ => (j : ℝ)) μ.toMeasure := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun j => Nat.cast_nonneg j),
      lintegral_countable']
    simp only [ENNReal.ofReal_natCast,
      PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
    exact hmean.lt_top
  rw [stepLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  have h := hnat.sub (integrable_const (1 : ℝ))
  simp only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact h

/-- With a finite offspring mean `m_μ`, the step `K - 1` has mean `-(1 - m_μ)`, the drift
premise `mean ν = -γ` of the negative-drift path theorems at `γ = 1 - m_μ`. -/
theorem mean_stepLaw_of_offspringMean_ne_top {μ : PMF ℕ}
    (hm : offspringMean μ.toMeasure ≠ ∞) :
    mean (stepLaw μ) = -(1 - (offspringMean μ.toMeasure).toReal) := by
  have hmean : ∑' j : ℕ, (j : ℝ≥0∞) * μ j ≠ ∞ := by
    rwa [← BGW.LocallyFinite.offspringMean_toMeasure]
  have hnat : Integrable (fun j : ℕ => (j : ℝ)) μ.toMeasure := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun j => Nat.cast_nonneg j),
      lintegral_countable']
    simp only [ENNReal.ofReal_natCast,
      PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
    exact hmean.lt_top
  rw [mean, stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [integral_sub hnat (integrable_const _), integral_const, probReal_univ, one_smul]
  have hreal : (∫ j : ℕ, (j : ℝ) ∂μ.toMeasure) =
      (offspringMean μ.toMeasure).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun j => Nat.cast_nonneg j)
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [offspringMean, ENNReal.ofReal_natCast]
  rw [hreal]
  simp

/-- An extended offspring mean below one gives the positive Pareto scale `γ = 1 - m_μ` of
[KortchemskiRichier2020], Theorem 1.1. -/
theorem one_sub_toReal_offspringMean_pos {μ : Measure ℕ} (hm : offspringMean μ < 1) :
    0 < 1 - (offspringMean μ).toReal := by
  have hlt := (ENNReal.toReal_lt_toReal (ne_top_of_lt hm) ENNReal.one_ne_top).mpr hm
  simpa only [ENNReal.toReal_one, sub_pos] using hlt

/-- The cumulative tail hypothesis `μ([j, ∞)) = j ^ (-β) L(j)` for every `j ≥ 1`, with `L`
measurable, nonnegative and slowly varying, of [KortchemskiRichier2020], Theorem 1.1, makes the
closed right tail `P(K - 1 ≥ x)` of the step law regularly varying with index `-β`. This is the
tail premise of the negative-drift path theorems. -/
theorem isRegVaryAtTop_rightTail_stepLaw {μ : PMF ℕ} {β : ℝ} {L : ℝ → ℝ}
    (hmeas : Measurable L) (hnn : ∀ x, 0 < x → 0 ≤ L x) (hL : SlowlyVarying L)
    (htail : ∀ j : ℕ, 1 ≤ j → (μ.toMeasure (Set.Ici j)).toReal = (j : ℝ) ^ (-β) * L j) :
    IsRegVaryAtTop (rightTail (stepLaw μ)) (-β) := by
  let T : ℝ → ℝ := fun x => (stepLaw μ).real {z : ℤ | x < (z : ℝ)}
  have hT : IsRegVaryAtTop T (-β) :=
    BGW.StableTrees.Attraction.TailTransfer.isRegVaryAtTop_stepLaw_tail hmeas hnn hL htail
  have hanti : Antitone T := by
    intro x y hxy
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    exact hxy.trans_lt hz
  have hTR (x : ℝ) : T x ≤ rightTail (stepLaw μ) x := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change x < (z : ℝ) at hz
    exact hz.le
  have hRs (x : ℝ) : rightTail (stepLaw μ) x ≤ T (x - 1) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change x - 1 < (z : ℝ)
    change x ≤ (z : ℝ) at hz
    linarith
  exact TailTreeMaximumAux.isRegVaryAtTop_closed_of_strict hanti hTR hRs hT
    (BGW.StableTrees.Attraction.TailTransfer.stepLaw_tail_eventually_pos hnn hL htail)

/-! #### The first-passage tree -/

/-- The plane tree coded by the increments before the first passage below zero: the word
`ω 0, …, ω (ζ - 1)` with `ζ = walkHitting ω`, decoded by `PlaneTree.ofIncrements?`.
Junk value `PlaneTree.leaf` when `ζ = ⊤` or when decoding fails (an increment below `-1` before
`ζ`). -/
noncomputable def firstPassagePlaneTree (ω : ℕ → ℤ) : PlaneTree :=
  if walkHitting ω = ⊤ then PlaneTree.leaf
  else (PlaneTree.ofIncrements? ((List.range (walkHitting ω).toNat).map ω)).getD PlaneTree.leaf

/-- The first-passage tree is a measurable function of the increment path, for the product
sigma-algebra and the local discrete sigma-algebra on plane trees. -/
theorem measurable_firstPassagePlaneTree : Measurable firstPassagePlaneTree := by
  classical
  apply measurable_to_countable'
  intro t
  have heq : firstPassagePlaneTree ⁻¹' {t} =
      ⋃ a : ℕ∞, ⋃ xs : List ℤ,
        if (if a = ⊤ then PlaneTree.leaf
            else (PlaneTree.ofIncrements? xs).getD PlaneTree.leaf) = t then
          {ω | walkHitting ω = a ∧ (List.range a.toNat).map ω = xs}
        else ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨walkHitting ω, (List.range (walkHitting ω).toNat).map ω, ?_⟩
      by_cases hd : (if walkHitting ω = ⊤ then PlaneTree.leaf
          else (PlaneTree.ofIncrements? ((List.range (walkHitting ω).toNat).map ω)).getD
            PlaneTree.leaf) = t
      · simp [hd]
      · exact (hd (by simpa only [firstPassagePlaneTree] using h)).elim
    · rintro ⟨a, xs, h⟩
      by_cases hd : (if a = ⊤ then PlaneTree.leaf
          else (PlaneTree.ofIncrements? xs).getD PlaneTree.leaf) = t
      · rw [ite_eq_left hd] at h
        rcases h with ⟨ha, hxs⟩
        rw [firstPassagePlaneTree, ha]
        simpa only [hxs] using hd
      · rw [ite_eq_right hd] at h
        exact h.elim
  rw [heq]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun xs => ?_
  by_cases hd : (if a = ⊤ then PlaneTree.leaf
      else (PlaneTree.ofIncrements? xs).getD PlaneTree.leaf) = t
  · rw [ite_eq_left hd]
    exact (measurable_walkHitting (measurableSet_singleton a)).inter
      (TailTreeMaximumAux.measurableSet_range_map_eq a.toNat xs)
  · rw [ite_eq_right hd]
    exact MeasurableSet.empty

/-- An infinite first passage decodes to the junk leaf. -/
theorem firstPassagePlaneTree_of_walkHitting_eq_top {ω : ℕ → ℤ} (h : walkHitting ω = ⊤) :
    firstPassagePlaneTree ω = PlaneTree.leaf := by
  simp [firstPassagePlaneTree, h]

/-- If the first `t.size` increments are the Łukasiewicz increments of `t`, the walk first becomes
negative at time `t.size`, whatever the later increments. -/
theorem walkHitting_eq_size_of_increments {ω : ℕ → ℤ} {t : PlaneTree}
    (h : (List.range t.size).map ω = t.increments) : walkHitting ω = t.size := by
  have hnonneg : ω ∈ prefixEvent t.size := by
    intro k hk
    rw [walkPath_eq_sum_take_tailTreeMaximum h hk.le]
    exact (PlaneTree.isTreeExcursion_increments t).2.2 k (by simpa using hk)
  have hge : (t.size : ℕ∞) ≤ walkHitting ω := by
    change ω ∈ {ω | (t.size : WithTop ℕ) ≤ walkHitting ω}
    rw [← prefixEvent_eq_le_walkHitting]
    exact hnonneg
  have hneg : walkPath ω t.size < 0 := by
    rw [walkPath_eq_sum_take_tailTreeMaximum h le_rfl,
      List.take_of_length_le (by simp), (PlaneTree.isTreeExcursion_increments t).2.1]
    norm_num
  have hle : walkHitting ω ≤ (t.size : ℕ∞) := by
    apply hittingAfter_le_of_mem (u := fun k (ω : ℕ → ℤ) => walkPath ω k)
      (s := Set.Iio 0) (n := 1)
    · exact_mod_cast t.size_pos
    · exact hneg
  exact le_antisymm hle hge

/-- If the first `t.size` increments are the Łukasiewicz increments of `t`, the first-passage tree
is `t`, whatever the later increments. -/
theorem firstPassagePlaneTree_eq_of_increments {ω : ℕ → ℤ} {t : PlaneTree}
    (h : (List.range t.size).map ω = t.increments) : firstPassagePlaneTree ω = t := by
  rw [firstPassagePlaneTree, walkHitting_eq_size_of_increments h]
  simp [h]

/-- At a finite first passage `ζ = k`, with increments at least `-1` before it, the Łukasiewicz
increments of the first-passage tree are the first `k` increments. -/
theorem increments_firstPassagePlaneTree {ω : ℕ → ℤ} {k : ℕ} (hk : walkHitting ω = k)
    (hskip : ∀ i < k, -1 ≤ ω i) :
    (firstPassagePlaneTree ω).increments = (List.range k).map ω := by
  have hktop : walkHitting ω ≠ ⊤ := by rw [hk]; exact ENat.natCast_ne_top k
  have hneg : walkPath ω k < 0 := by
    have h := hittingAfter_mem_set_of_ne_top
      (u := fun k (ω : ℕ → ℤ) => walkPath ω k) (s := Set.Iio 0) (n := 1) hktop
    change walkPath ω (walkHitting ω).untopA < 0 at h
    simpa [hk] using h
  have hkpos : 1 ≤ k := by
    have h := le_hittingAfter (u := fun k (ω : ℕ → ℤ) => walkPath ω k)
      (s := Set.Iio 0) (n := 1) ω
    change 1 ≤ walkHitting ω at h
    rw [hk] at h
    exact_mod_cast h
  have hpref : ω ∈ prefixEvent k := by
    rw [prefixEvent_eq_le_walkHitting]
    change (k : WithTop ℕ) ≤ walkHitting ω
    rw [hk]
    exact le_rfl
  have hprev : 0 ≤ walkPath ω (k - 1) := hpref (k - 1) (by omega)
  have hwalk : walkPath ω k = walkPath ω (k - 1) + ω (k - 1) := by
    simpa [Nat.sub_add_cancel hkpos] using walkPath_succ ω (k - 1)
  have hlast : -1 ≤ ω (k - 1) := hskip (k - 1) (by omega)
  have hsum : walkPath ω k = -1 := by omega
  let xs := (List.range k).map ω
  have hxs : IsTreeExcursion xs := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hskip i (List.mem_range.mp hi)
    · change ((List.range k).map ω).sum = -1
      rw [sum_map_range_tailTreeMaximum]
      exact hsum
    · intro i hi
      have hik : i < k := by simpa [xs] using hi
      change (((List.range k).map ω).take i).sum ≥ 0
      rw [← List.map_take, List.take_range, min_eq_left hik.le,
        sum_map_range_tailTreeMaximum]
      exact hpref i hik
  obtain ⟨t, ht⟩ := PlaneTree.exists_ofIncrements?_eq_some xs hxs
  have hdecode : firstPassagePlaneTree ω = t := by
    simp [firstPassagePlaneTree, hk, xs, ht]
  rw [hdecode, PlaneTree.increments_ofIncrements? ht]


/-- At a finite first passage `ζ = k`, with increments at least `-1` before it, the first-passage
tree has `k` vertices. -/
theorem size_firstPassagePlaneTree {ω : ℕ → ℤ} {k : ℕ} (hk : walkHitting ω = k)
    (hskip : ∀ i < k, -1 ≤ ω i) :
    (firstPassagePlaneTree ω).size = k := by
  have h := congrArg List.length (increments_firstPassagePlaneTree hk hskip)
  simpa using h

private theorem ae_walkHitting_lt_top_iid_stepLaw (μ : PMF ℕ)
    (hm : offspringMean μ.toMeasure ≤ 1) (hne : μ 1 ≠ 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => stepLaw μ), walkHitting ω < ⊤ := by
  apply TailTreeMaximumFinite.ae_of_treeCylinder (μ := μ) hm hne (A := {ω | walkHitting ω < ⊤})
  · intro s t hst
    apply Set.disjoint_left.mpr
    intro ω hs ht
    apply hst
    apply PlaneTree.increments_injective
    have hsize : s.size = t.size := by
      have hs' := walkHitting_eq_size_of_increments hs
      have ht' := walkHitting_eq_size_of_increments ht
      have hcast : (s.size : ℕ∞) = (t.size : ℕ∞) := hs'.symm.trans ht'
      exact_mod_cast hcast
    calc
      s.increments = (List.range s.size).map ω := hs.symm
      _ = (List.range t.size).map ω := by rw [hsize]
      _ = t.increments := ht
  intro t ω h
  change walkHitting ω < ⊤
  rw [walkHitting_eq_size_of_increments h]
  exact ENat.natCast_lt_top _

private theorem ae_all_neg_one_le_iid_stepLaw (μ : PMF ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => stepLaw μ), ∀ i, -1 ≤ ω i := by
  apply ae_all_iff.mpr
  intro i
  have hν : ∀ᵐ z ∂stepLaw μ, -1 ≤ z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (BGW.StableTrees.Attraction.stepLaw_lt_neg_one μ)] with z hz
    exact le_of_not_gt hz
  have hmap : (Measure.infinitePi fun _ : ℕ => stepLaw μ).map (fun ω => ω i) = stepLaw μ :=
    Measure.infinitePi_map_eval (fun _ : ℕ => stepLaw μ) i
  apply (ae_map_iff (measurable_pi_apply i).aemeasurable MeasurableSet.of_discrete).mp
  rwa [hmap]

/-- The first-passage tree of the walk with steps `K - 1`, conditioned on `ζ ≥ n`, has the law of
the BGW tree conditioned on having at least `n` vertices, for every `n`. On a positive-mass
conditioning event, mean at most one and `μ ≠ δ₁` make the walk's first passage and
the BGW tree
almost surely finite. On a null event both decoded laws are Dirac at the leaf: the zero-path
fallback never hits and decodes to the junk leaf. -/
theorem map_firstPassagePlaneTree_conditionedPathLaw (μ : PMF ℕ)
    (hm : offspringMean μ.toMeasure ≤ 1) (hne : μ 1 ≠ 1) (n : ℕ) :
    (conditionedPathLaw (stepLaw μ) n).map firstPassagePlaneTree = tailPlaneTreeLaw μ n := by
  classical
  let P := Measure.infinitePi fun _ : ℕ => stepLaw μ
  let B := LocallyFinite.bienaymeLaw μ.toMeasure
  let S := BGW.StableTrees.Attraction.sizeGeEvent n
  have hdecode (t : PlaneTree) : finiteTreeOrLeaf t.toLocallyFinite = t := by
    rw [finiteTreeOrLeaf, dite_eq_left t.finiteVertices_toLocallyFinite]
    exact PlaneTree.equivFiniteVertices.symm_apply_apply t
  have hmeas : Measurable finiteTreeOrLeaf := by
    apply measurable_to_countable'
    intro t
    have hfinite : {T | LocallyFinite.FiniteVertices T} ∩ finiteTreeOrLeaf ⁻¹' {t} =
        {t.toLocallyFinite} := by
      ext T
      constructor
      · rintro ⟨hT, ht⟩
        obtain ⟨u, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT
        simpa [hdecode] using congrArg PlaneTree.toLocallyFinite (Set.mem_singleton_iff.mp ht)
      · rintro rfl
        exact ⟨t.finiteVertices_toLocallyFinite, by simp [hdecode]⟩
    by_cases ht : t = PlaneTree.leaf
    · have hpre : finiteTreeOrLeaf ⁻¹' {t} =
          {t.toLocallyFinite} ∪ {T | LocallyFinite.FiniteVertices T}ᶜ := by
        ext T
        by_cases hT : LocallyFinite.FiniteVertices T
        · have he := Set.ext_iff.mp hfinite T
          simpa [hT] using he
        · simp [finiteTreeOrLeaf, hT, ht]
      rw [hpre]
      exact (measurableSet_singleton _).union LocallyFinite.measurableSet_finiteVertices.compl
    · have hpre : finiteTreeOrLeaf ⁻¹' {t} = {t.toLocallyFinite} := by
        rw [← hfinite]
        ext T
        by_cases hT : LocallyFinite.FiniteVertices T
        · simp [hT]
        · simp [finiteTreeOrLeaf, hT, Ne.symm ht]
      rw [hpre]
      exact measurableSet_singleton _
  have hfin : ∀ᵐ T ∂B, LocallyFinite.FiniteVertices T := by
    apply LocallyFinite.ae_finiteVertices_bienaymeLaw μ.toMeasure hm
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using hne
  have hwfin := ae_walkHitting_lt_top_iid_stepLaw μ hm hne
  have hwskip := ae_all_neg_one_le_iid_stepLaw μ
  have hmass (t : PlaneTree) :
      P ((prefixEvent n) ∩ firstPassagePlaneTree ⁻¹' {t}) =
        B (S ∩ finiteTreeOrLeaf ⁻¹' {t}) := by
    have hpath : (prefixEvent n ∩ firstPassagePlaneTree ⁻¹' {t}) =ᵐ[P]
        {ω | (List.range t.size).map ω = t.increments ∧ n ≤ t.size} := by
      filter_upwards [hwfin, hwskip] with ω hω hskip
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hω.ne
      have hs := size_firstPassagePlaneTree hk.symm (fun i _ => hskip i)
      have hi := increments_firstPassagePlaneTree hk.symm (fun i _ => hskip i)
      rw [prefixEvent_eq_le_walkHitting]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        hk.symm, eq_iff_iff]
      constructor
      · rintro ⟨hn, he⟩
        rw [he] at hs hi
        exact ⟨hs ▸ hi.symm, hs ▸ ENat.natCast_le_natCast.mp hn⟩
      · rintro ⟨ht, hn⟩
        have he := firstPassagePlaneTree_eq_of_increments ht
        rw [he] at hs
        exact ⟨ENat.natCast_le_natCast.mpr (hs ▸ hn), he⟩
    have htree : (S ∩ finiteTreeOrLeaf ⁻¹' {t}) =ᵐ[B]
        {T | T = t.toLocallyFinite ∧ n ≤ t.size} := by
      filter_upwards [hfin] with T hT
      obtain ⟨u, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT
      simp [S, BGW.StableTrees.Attraction.sizeGeEvent, u.finiteVertices_toLocallyFinite,
        LocallyFinite.ncard_present_toLocallyFinite, hdecode,
        PlaneTree.toLocallyFinite_injective.eq_iff, and_comm, and_congr_right_iff]
      rintro rfl
      rfl
    rw [measure_congr hpath, measure_congr htree]
    by_cases ht : n ≤ t.size
    · simp only [ht, and_true]
      rw [show {T | T = t.toLocallyFinite} = {t.toLocallyFinite} from rfl]
      rw [TailTreeMaximumAtoms.measure_infinitePi_treeCylinder,
        LocallyFinite.bienaymeLaw_toLocallyFinite]
      simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
    · simp [ht]
  have hrestrict : (P.restrict (prefixEvent n)).map firstPassagePlaneTree =
      (B.restrict S).map finiteTreeOrLeaf := by
    apply Measure.ext_of_singleton
    intro t
    rw [Measure.map_apply measurable_firstPassagePlaneTree (measurableSet_singleton _),
      Measure.map_apply hmeas (measurableSet_singleton _),
      Measure.restrict_apply ((measurableSet_singleton _).preimage
        measurable_firstPassagePlaneTree),
      Measure.restrict_apply ((measurableSet_singleton _).preimage hmeas),
      Set.inter_comm _ (prefixEvent n), Set.inter_comm _ S]
    exact hmass t
  have htot : P (prefixEvent n) = B S := by
    have h := congrArg (fun M : Measure PlaneTree => M Set.univ) hrestrict
    simpa [Measure.map_apply measurable_firstPassagePlaneTree MeasurableSet.univ,
      Measure.map_apply hmeas MeasurableSet.univ] using h
  apply ProbabilityMeasure.toMeasure_injective
  simp only [tailPlaneTreeLaw, ProbabilityMeasure.toMeasure_map]
  by_cases h : B S = 0
  · rw [conditionedPathLaw_eq_dirac _ (htot.trans h)]
    have hB : (BGW.StableTrees.DiscreteForest.tailTreeLaw μ n).toMeasure =
        Measure.dirac LocallyFinite.leaf := by
      change LocallyFinite.bienaymeLaw μ.toMeasure
        (BGW.StableTrees.Attraction.sizeGeEvent n) = 0 at h
      simp [BGW.StableTrees.DiscreteForest.tailTreeLaw, h]
    rw [hB, Measure.map_dirac' measurable_firstPassagePlaneTree, Measure.map_dirac' hmeas]
    rw [← PlaneTree.toLocallyFinite_leaf, hdecode,
      firstPassagePlaneTree_of_walkHitting_eq_top]
    apply top_unique
    suffices hsurvive : ∀ j : ℕ, (j : ℕ∞) ≤ walkHitting 0 by
      exact ENat.iSup_natCast ▸ iSup_le hsurvive
    intro j
    have hz : (0 : ℕ → ℤ) ∈ prefixEvent j := by simp [prefixEvent, walkPath]
    rw [prefixEvent_eq_le_walkHitting j] at hz
    exact hz
  · rw [conditionedPathLaw_toMeasure _ (htot ▸ h)]
    have hB : (BGW.StableTrees.DiscreteForest.tailTreeLaw μ n).toMeasure = B[|S] := by
      change LocallyFinite.bienaymeLaw μ.toMeasure
        (BGW.StableTrees.Attraction.sizeGeEvent n) ≠ 0 at h
      simp [BGW.StableTrees.DiscreteForest.tailTreeLaw, h, B, S]
    rw [hB]
    unfold ProbabilityTheory.cond
    rw [Measure.map_smul _ measurable_firstPassagePlaneTree.aemeasurable,
      Measure.map_smul _ hmeas.aemeasurable, htot, hrestrict]

/-! #### The three tree limits -/

/-- Under mean `m_μ < 1` and a closed step tail regularly varying with index `-β`, `β > 1`, the
maximum outdegree of the BGW tree conditioned on having at least `n` vertices, divided by `n`,
converges in law to the Pareto variable `J` with `P(J ≥ x) = ((1 - m_μ) / x) ^ β` for
`x ≥ 1 - m_μ`. Proof of Theorem 1.1 of [KortchemskiRichier2020]. -/
theorem tendsto_tailPlaneTreeLaw_maxDegree_div (μ : PMF ℕ) {β : ℝ} (hβ : 1 < β)
    (hm : offspringMean μ.toMeasure < 1)
    (hreg : IsRegVaryAtTop (rightTail (stepLaw μ)) (-β)) :
    Tendsto (fun n : ℕ => (tailPlaneTreeLaw μ n).map
        (fun τ : PlaneTree => (τ.maxDegree : ℝ) / (n : ℝ)))
      atTop (𝓝 (paretoJumpLaw (zero_lt_one.trans hβ)
        (one_sub_toReal_offspringMean_pos hm))) := by
  have hfin : offspringMean μ.toMeasure ≠ ∞ := (hm.trans ENNReal.one_lt_top).ne
  exact (TailTreeMaximumLimits.tendsto_decoded_tree_statistics (stepLaw μ) hβ
    (one_sub_toReal_offspringMean_pos hm) (integrable_stepLaw_of_offspringMean_ne_top hfin)
    (mean_stepLaw_of_offspringMean_ne_top hfin)
    (BGW.StableTrees.Attraction.stepLaw_lt_neg_one μ) hreg
    firstPassagePlaneTree measurable_firstPassagePlaneTree @increments_firstPassagePlaneTree
    (tailPlaneTreeLaw μ)
    (map_firstPassagePlaneTree_conditionedPathLaw μ hm.le
      (TailTreeMaximumLimits.pmf_one_ne_one_of_mean_lt hm))).1

/-- Under the same hypotheses, with probability tending to one the maximum outdegree of the BGW
tree conditioned on having at least `n` vertices is attained at a single vertex. Proof of
Theorem 1.1 of [KortchemskiRichier2020]. -/
theorem tendsto_tailPlaneTreeLaw_uniqueMaxDegree (μ : PMF ℕ) {β : ℝ} (hβ : 1 < β)
    (hm : offspringMean μ.toMeasure < 1)
    (hreg : IsRegVaryAtTop (rightTail (stepLaw μ)) (-β)) :
    Tendsto (fun n : ℕ => (tailPlaneTreeLaw μ n : Measure PlaneTree).real
        {τ | τ.maximalVertices.card = 1}) atTop (𝓝 1) := by
  have hfin : offspringMean μ.toMeasure ≠ ∞ := (hm.trans ENNReal.one_lt_top).ne
  exact (TailTreeMaximumLimits.tendsto_decoded_tree_statistics (stepLaw μ) hβ
    (one_sub_toReal_offspringMean_pos hm) (integrable_stepLaw_of_offspringMean_ne_top hfin)
    (mean_stepLaw_of_offspringMean_ne_top hfin)
    (BGW.StableTrees.Attraction.stepLaw_lt_neg_one μ) hreg
    firstPassagePlaneTree measurable_firstPassagePlaneTree @increments_firstPassagePlaneTree
    (tailPlaneTreeLaw μ)
    (map_firstPassagePlaneTree_conditionedPathLaw μ hm.le
      (TailTreeMaximumLimits.pmf_one_ne_one_of_mean_lt hm))).2.1

/-- Under the same hypotheses, the largest connected component of the tree deprived of its
lexicographically first maximum-degree vertex, the component towards the root included, has size
`o(n)` in probability: for every `ε > 0` the probability that it exceeds `ε n` tends to zero.
Proof of Theorem 1.1 of [KortchemskiRichier2020]. -/
theorem tendsto_tailPlaneTreeLaw_largestDetachedSize_div (μ : PMF ℕ) {β : ℝ} (hβ : 1 < β)
    (hm : offspringMean μ.toMeasure < 1)
    (hreg : IsRegVaryAtTop (rightTail (stepLaw μ)) (-β)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (tailPlaneTreeLaw μ n : Measure PlaneTree).real
        {τ | ε <
          (largestDetachedSize τ ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩ : ℝ) /
          (n : ℝ)}) atTop (𝓝 0) := by
  have hfin : offspringMean μ.toMeasure ≠ ∞ := (hm.trans ENNReal.one_lt_top).ne
  exact (TailTreeMaximumLimits.tendsto_decoded_tree_statistics (stepLaw μ) hβ
    (one_sub_toReal_offspringMean_pos hm) (integrable_stepLaw_of_offspringMean_ne_top hfin)
    (mean_stepLaw_of_offspringMean_ne_top hfin)
    (BGW.StableTrees.Attraction.stepLaw_lt_neg_one μ) hreg
    firstPassagePlaneTree measurable_firstPassagePlaneTree @increments_firstPassagePlaneTree
    (tailPlaneTreeLaw μ)
    (map_firstPassagePlaneTree_conditionedPathLaw μ hm.le
      (TailTreeMaximumLimits.pmf_one_ne_one_of_mean_lt hm))).2.2 ε hε

end BGW.Looptrees
