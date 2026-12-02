/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
public import BGW.LocallyFinite.NongenericAttachedIndependence
public import BGW.LocallyFinite.FiniteTreeDecode
public import BGW.Tree.ContourBracket
public import BGW.Tree.GraphMetric
public import BGW.Tree.VertexFinite
public import BGW.MetricMeasure.ScaledGHDist
public import Mathlib.Probability.Distributions.Geometric
import BGW.LocallyFinite.NongenericHeightAuxPacking
import BGW.LocallyFinite.NongenericHeightAuxTall
import BGW.LocallyFinite.NongenericHeightAuxConcentration
import BGW.LocallyFinite.NongenericHeightAuxMoment
import BGW.LocallyFinite.NongenericHeightAuxFDDApproximation
import BGW.LocallyFinite.NongenericAttachedForestAuxPrefix

/-!
# Height of a conditioned non-generic Bienaymé tree

The exact-size law is atomic on finite plane trees and is zero on a null size class. The growing
prefix has `⌊(1-m)n/2⌋₊` branches, obtained from the growing-prefix theorem with `η = 1/2`; total
variation is
unhalved. The logarithmic norming is `a_n = log n / log(1/m)`. The moment theorem uses real
powers and hence applies at every real order `r ≥ 1`. DFS heights use `heightSeq`, whose zero
value at an absent index affects only initial terms because the public FDD hypotheses are strictly
interior. The GH scale is `(log n)⁻¹` when `log n > 0`, with scale `1` at `n = 0` and `n = 1`.
Geometric variables are zero-based with success parameter `γ = 1-m`; the FDD limit has one shared
`E₀` and coordinates `1 + E₀ + Eⱼ`.

At `k = 0`, the prefix maximum is zero and the FDD target is the unique probability measure on the
empty function. At `k = 1`, the target is `1 + E₀ + E₁`, not a sum of three geometrics.
At a leaf, `treeHeight = 0`; at `n = 0`, the log norm and scaled-GH fallback impose no
asymptotic claim. The transferred prefix cutoff is zero at `n = 0`.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.PlaneTree
open BGW.MetricMeasure GromovHausdorff

noncomputable section

/-- Local discrete measurable structure for finite tree slots; no global core instance. -/
local instance nongenericHeightPlaneTreeMeasurableSpace : MeasurableSpace PlaneTree := ⊤

/-- Singletons are measurable in the local discrete plane-tree structure. -/
local instance nongenericHeightPlaneTreeMeasurableSingletonClass :
    MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

/-- Local discrete measurable structure for optional finite tree slots. -/
local instance nongenericHeightOptionPlaneTreeMeasurableSpace : MeasurableSpace (Option PlaneTree) := ⊤

/-- Singleton optional slots are measurable in the local discrete structure. -/
local instance nongenericHeightOptionPlaneTreeMeasurableSingletonClass :
    MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩

/-- Local Borel structure on compact metric spaces modulo isometry; no global instance. -/
local instance nongenericHeightGHMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace

/-- Compatibility of the local GH measurable structure with the metric topology. -/
local instance nongenericHeightGHBorelSpace : BorelSpace GHSpace := ⟨rfl⟩

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}

/-! ## Exact-size height laws and normings -/

/-- The exact atomic law of a size-conditioned finite plane tree. This is zero at a null size
class and otherwise is the normalized size-conditioned Bienaymé law. -/
def sizeConditionedPlaneTreeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) : Measure PlaneTree :=
  Measure.sum fun t : {t : PlaneTree // t.size = n} =>
    ((bienaymeLaw μ)[|sizeEvent n]) {t.1.toLocallyFinite} • Measure.dirac t.1

/-- The atomic size-conditioned law is the pushforward of the actual conditioned locally finite
tree law by the existing finite-tree decoder. The transport proof checks measurable sets with
`cond_sizeEvent_image_eq_tsum`; at a null size class both sides are zero. -/
theorem sizeConditionedPlaneTreeLaw_eq_map [IsProbabilityMeasure μ] (n : ℕ) :
    sizeConditionedPlaneTreeLaw μ n =
      ((bienaymeLaw μ)[|sizeEvent n]).map BGW.Looptrees.finiteTreeOrLeaf := by
  classical
  ext A hA
  have hpre : ((bienaymeLaw μ)[|sizeEvent n])
      (BGW.Looptrees.finiteTreeOrLeaf ⁻¹' A) =
      ((bienaymeLaw μ)[|sizeEvent n]) (PlaneTree.toLocallyFinite '' A) := by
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
      simpa only [Set.mem_preimage,
        BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using hTA
    · rintro ⟨hsize, t, htA, rfl⟩
      refine ⟨hsize, ?_⟩
      simpa only [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite,
        Set.mem_preimage] using htA
  rw [sizeConditionedPlaneTreeLaw, Measure.sum_apply _ hA,
    Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf hA, hpre,
    cond_sizeEvent_image_eq_tsum]
  apply tsum_congr
  intro t
  by_cases ht : t.1 ∈ A <;>
    simp [Measure.dirac_apply' _ hA, Set.indicator, ht]

/-- The first `⌊γn/2⌋₊` attached branches, the prefix used by the height and packing
arguments. With `γ = 1-m`, this is the cutoff `⌊(1-m)n/2⌋₊`. -/
def nongenericHeightBranchCutoff (γ : ℝ) (n : ℕ) : ℕ :=
  attachedForestCutoff γ (1 / 2 : ℝ) n

/-- The maximum edge-based height of an explicit-slot finite forest prefix, with maximum zero
on an empty prefix or on absent slots. -/
def attachedTreePrefixMaxHeight {k : ℕ} (x : Fin k → Option PlaneTree) : ℕ :=
  Finset.univ.sup fun j => ((x j).map PlaneTree.treeHeight).getD 0

/-- The logarithmic height norming `log n / log(1/m)`, with Lean's totalized logarithms and
division. The intended regime `0 < m < 1` is supplied by `IsNongenericLaw`. Writing `m = 1 - p`,
the norming `ℓ n` is positive for `0 < p < 1` and `n > 1`, since then both `log n` and
`log (1 / (1 - p))` are positive. The norm is zero at `n = 0, 1` and at `m = 0, 1`. -/
def nongenericHeightLogNorm (m : ℝ) (n : ℕ) : ℝ :=
  Real.log n / Real.log (1 / m)

/-- The DFS-height vector at real proportions, using the existing totalized `heightSeq`.
For `t.size = n` and strictly interior fixed proportions, the indices are actual DFS indices
eventually. At an absent index, namely an index at least `t.size`, `heightSeq` is zero. -/
def nongenericHeightVector {k : ℕ} (time : Fin k → ℝ) (n : ℕ)
    (t : PlaneTree) : Fin k → ℕ :=
  fun j => t.heightSeq ⌊(n : ℝ) * time j⌋₊

/-- The law of the centered tree height `Hₙ-aₙ` under exact-size conditioning. -/
def nongenericCenteredHeightLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (m : ℝ) (n : ℕ) : Measure ℝ :=
  (sizeConditionedPlaneTreeLaw μ n).map
    (fun t => (t.treeHeight : ℝ) - nongenericHeightLogNorm m n)

/-- The graph metric on vertices of a finite plane tree, scaled by `(log n)⁻¹` when
`log n > 0`. The fallback value is one at `n = 0` and `n = 1`, where `log n = 0`; it is immaterial
to tightness. -/
def nongenericLogScaledGH (t : PlaneTree) (n : ℕ) : GHSpace :=
  toGHSpace (ScaledMetric
    (⟨if 0 < Real.log n then (Real.log n)⁻¹ else 1, by
      split_ifs with hn
      · exact inv_pos.mpr hn
      · exact zero_lt_one⟩ : Set.Ioi (0 : ℝ)) t.Vertex)

/-- The law of the logarithmically scaled graph metric under exact-size conditioning. -/
def nongenericLogScaledGHLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) : Measure GHSpace :=
  (sizeConditionedPlaneTreeLaw μ n).map (fun t => nongenericLogScaledGH t n)

/-- The FDD law at prescribed proportions under exact-size conditioning. -/
def nongenericHeightVectorLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {k : ℕ} (time : Fin k → ℝ) (n : ℕ) : Measure (Fin k → ℕ) :=
  (sizeConditionedPlaneTreeLaw μ n).map (nongenericHeightVector time n)

/-- The shared-offset geometric target. The input at coordinate zero is `E₀`; for each `j`, the
output is `1 + E₀ + Eⱼ`, using the independent input at `j.succ`. At `p = 0`, Mathlib uses the
`δ₀` fallback; `p = 1` also gives `δ₀` inputs, and both endpoints give the all-ones vector. At
`k = 0`, the target is the unique probability measure on the empty function. The public FDD theorem
forces `0 < p < 1` through `IsNongenericLaw`. -/
def nongenericSharedGeometricHeightLaw (p : unitInterval) (k : ℕ) :
    Measure (Fin k → ℕ) :=
  (Measure.pi fun _ : Fin (k + 1) => geometricMeasure p).map
    (fun e j => 1 + e 0 + e j.succ)

/-! ## Public height results -/

/-- Growing-prefix maximum-height transfer. Mapping through the maximum height contracts the
full unhalved TV bound for the growing prefix, uniformly over all height threshold events. -/
theorem nongeneric_attachedPrefixMaxHeight_tvDist [IsProbabilityMeasure μ]
    (p : unitInterval) (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - (p : ℝ)) :
    Tendsto (fun n : ℕ => tvDist
      ((attachedTreePrefixLaw μ n (nongenericHeightBranchCutoff p n)).map
        attachedTreePrefixMaxHeight)
      ((iidAttachedTreeLaw μ (nongenericHeightBranchCutoff p n)).map
        attachedTreePrefixMaxHeight)) atTop (𝓝 0) := by
  have htv := nongeneric_attachedTreePrefix_tvDist
    (γ := (p : ℝ)) h hγ (η := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hbound (n : ℕ) : tvDist
      ((attachedTreePrefixLaw μ n (nongenericHeightBranchCutoff p n)).map
        attachedTreePrefixMaxHeight)
      ((iidAttachedTreeLaw μ (nongenericHeightBranchCutoff p n)).map
        attachedTreePrefixMaxHeight) ≤
      tvDist (attachedTreePrefixLaw μ n (nongenericHeightBranchCutoff p n))
        (iidAttachedTreeLaw μ (nongenericHeightBranchCutoff p n)) :=
    BGW.Probability.TotalVariation.tvDist_map_le _ _
      attachedTreePrefixMaxHeight (measurable_of_countable _)
  apply squeeze_zero (fun _ => tvDist_nonneg) hbound
  change Tendsto (fun n : ℕ => tvDist
    (attachedTreePrefixLaw μ n (attachedForestCutoff (p : ℝ) (1 / 2 : ℝ) n))
    (iidAttachedTreeLaw μ (attachedForestCutoff (p : ℝ) (1 / 2 : ℝ) n))) atTop (𝓝 0)
  convert htv using 1

/-- [Kortchemski2015NongenericTrees], `thmintro:height`: tightness of the height centered by
`aₙ = log n/log(1/m)` is equivalent to the source's `λₙ → ∞` formulation, since
finitely many initial laws are individually tight. In particular `Hₙ/aₙ → 1` in probability.
For the whole-tree upper bound, control vertices outside the selected fringe using the first-maximum
index and the reversed residual last-zero time. For the attached maximum, use the half-prefix
lower bound and, for the upper bound, reversal of the two halves and the growing-prefix theorem at
`η = 2/3`.
Real thresholds use integer-rounded geometric bounds. -/
theorem nongeneric_height_log_concentration [IsProbabilityMeasure μ]
    (p : unitInterval) (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - (p : ℝ)) :
    IsTightMeasureSet (Set.range fun n : ℕ =>
      nongenericCenteredHeightLaw μ (1 - (p : ℝ)) n) := by
  classical
  let m : ℝ := 1 - (p : ℝ)
  have hnorm (n : ℕ) : nongenericHeightLogNorm m n = Real.log n / -Real.log m := by
    rw [nongenericHeightLogNorm, one_div, Real.log_inv]
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  let δ : ℝ≥0∞ := min ε 1
  have hδtop : δ ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  have hδpos : 0 < δ.toReal := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hδtop
  obtain ⟨R, hR, htail⟩ := NongenericHeight.eventually_centered_height_small h hγ rfl p.2.2 hδpos
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let S := max R (∑ j ∈ Finset.range N, ((j : ℝ) + |nongenericHeightLogNorm m j|))
  have hRS : R ≤ S := le_max_left _ _
  refine ⟨Set.Icc (-S) S, isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  let f : PlaneTree → ℝ := fun t => (t.treeHeight : ℝ) - nongenericHeightLogNorm m n
  let A := BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t => S < |f t|
  have heq : nongenericCenteredHeightLaw μ m n (Set.Icc (-S) S)ᶜ =
      ((bienaymeLaw μ)[|sizeEvent n]) A := by
    rw [nongenericCenteredHeightLaw, Measure.map_apply (measurable_of_countable _)
      isClosed_Icc.measurableSet.compl, sizeConditionedPlaneTreeLaw_eq_map,
      Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf MeasurableSet.of_discrete,
      ProbabilityTheory.cond_apply (measurableSet_sizeEvent n),
      ProbabilityTheory.cond_apply (measurableSet_sizeEvent n)]
    congr 2
    dsimp only [A]
    rw [NongenericHeight.finiteTreeEvent_eq_image]
    ext T
    constructor
    · rintro ⟨hsize, hpre⟩
      rw [sizeEvent_eq_image] at hsize
      obtain ⟨t, ht, rfl⟩ := hsize
      have hs : S < |f t| := by
        change ¬ (f (BGW.Looptrees.finiteTreeOrLeaf t.toLocallyFinite) ∈ Set.Icc (-S) S) at hpre
        rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] at hpre
        exact lt_of_not_ge (fun hle => hpre (abs_le.mp hle))
      exact ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mpr ht, t, hs, rfl⟩
    · rintro ⟨hsize, t, ht, rfl⟩
      refine ⟨hsize, ?_⟩
      change ¬ (f (BGW.Looptrees.finiteTreeOrLeaf t.toLocallyFinite) ∈ Set.Icc (-S) S)
      rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
      exact fun hmem => ht.not_ge (abs_le.mpr hmem)
  rw [heq]
  by_cases hn : N ≤ n
  · apply le_trans ?_ (min_le_left _ _ : δ ≤ ε)
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hδtop).mp
    refine le_trans (measureReal_mono ?_) (hN n hn)
    rintro _ ⟨t, rfl, ht⟩
    refine ⟨t, rfl, ?_⟩
    change R < |(t.treeHeight : ℝ) - Real.log n / -Real.log m|
    rw [← hnorm]
    exact hRS.trans_lt ht
  · have hs : (sizeEvent n ∩ A) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨hsize, t, rfl, ht⟩
      have hts : t.size = n := (toLocallyFinite_mem_sizeEvent_iff t n).mp hsize
      have hnS : (n : ℝ) + |nongenericHeightLogNorm m n| ≤ S := by
        have hb := Finset.single_le_sum
          (f := fun j : ℕ => (j : ℝ) + |nongenericHeightLogNorm m j|)
          (fun j _ => add_nonneg (Nat.cast_nonneg j) (abs_nonneg _))
          (Finset.mem_range.mpr (lt_of_not_ge hn))
        exact hb.trans (le_max_right _ _)
      have hh : (t.treeHeight : ℝ) ≤ n := by
        exact_mod_cast (NongenericHeight.height_lt_size t).le.trans_eq hts
      have hf : |f t| ≤ S := by
        have ha := abs_sub_le (t.treeHeight : ℝ) 0 (nongenericHeightLogNorm m n)
        simp only [sub_zero, zero_sub, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg t.treeHeight : (0 : ℝ) ≤ t.treeHeight)] at ha
        exact ha.trans ((add_le_add hh le_rfl).trans hnS)
      exact ht.not_ge hf
    rw [ProbabilityTheory.cond_apply (measurableSet_sizeEvent n), hs, measure_empty, mul_zero]
    exact zero_le

/-- [Kortchemski2015NongenericTrees], `prop:lp`: every real moment of order at least one is
asymptotic to the corresponding power of the
logarithmic height norming. Null initial size classes do not affect the limit. -/
theorem nongeneric_height_moment_asymp [IsProbabilityMeasure μ]
    (p : unitInterval) (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - (p : ℝ)) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ =>
      (∫ t, (t.treeHeight : ℝ) ^ r ∂sizeConditionedPlaneTreeLaw μ n) /
        (nongenericHeightLogNorm (1 - (p : ℝ)) n) ^ r) atTop (𝓝 1) := by
  classical
  let m := 1 - (p : ℝ)
  have hm0 : 0 < m := by simpa only [m, ← hγ] using h.mean_pos
  have hm1 : m < 1 := by simpa only [m, ← hγ] using h.mean_lt_one
  let a (n : ℕ) := Real.log n / -Real.log m
  have haeq (n : ℕ) : a n = nongenericHeightLogNorm m n := by
    rw [nongenericHeightLogNorm, one_div, Real.log_inv]
  have ha := NongenericHeight.log_center_tendsto hm0 hm1
  let P (n : ℕ) := (bienaymeLaw μ)[|sizeEvent n]
  let H (T : Tree) := ((BGW.Looptrees.finiteTreeOrLeaf T).treeHeight : ℝ)
  let X (n : ℕ) (T : Tree) := H T / a n
  have hH : Measurable H :=
    (measurable_of_countable (fun t : PlaneTree => (t.treeHeight : ℝ))).comp
      BGW.Looptrees.measurable_finiteTreeOrLeaf
  have hX (n : ℕ) : Measurable (X n) := hH.div_const _
  have hP : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (P n) := by
    filter_upwards [NongenericHeight.size_mass_polynomial_lower h hγ, eventually_gt_atTop (0 : ℕ)]
      with n hn hn0
    apply isProbabilityMeasure_cond_sizeEvent μ
    intro hz
    have hpos := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0 : (0 : ℝ) < n) (-θ - 3)
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hn
    exact hpos.not_ge hn
  have hsizes (n : ℕ) : ∀ᵐ T ∂P n, T ∈ sizeEvent n := by
    rw [ae_iff]
    change (P n) (sizeEvent n)ᶜ = 0
    rw [ProbabilityTheory.cond_apply (measurableSet_sizeEvent n), Set.inter_compl_self,
      measure_empty, mul_zero]
  have hbounded : ∀ᶠ n : ℕ in atTop, ∀ᵐ T ∂P n, 0 ≤ X n T ∧ X n T ≤ n := by
    filter_upwards [ha.eventually_ge_atTop 1] with n hn
    filter_upwards [hsizes n] with T hsize
    rw [sizeEvent_eq_image] at hsize
    obtain ⟨t, ht, rfl⟩ := hsize
    change 0 ≤ H t.toLocallyFinite / a n ∧ H t.toLocallyFinite / a n ≤ n
    have hht : H t.toLocallyFinite = t.treeHeight := by
      simp only [H, BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
    rw [hht]
    have hn' : 1 ≤ a n := hn
    have hh : (t.treeHeight : ℝ) ≤ n := by exact_mod_cast (NongenericHeight.height_lt_size t).le.trans_eq ht
    exact ⟨div_nonneg (by positivity) (by linarith),
      (div_le_self (Nat.cast_nonneg _) hn').trans hh⟩
  have hprob (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => (P n).real {T | δ ≤ |X n T - 1|}) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun x hx => Eventually.of_forall (fun _ => hx.trans_le measureReal_nonneg), ?_⟩
    intro ε hε
    obtain ⟨R, _, htail⟩ := NongenericHeight.eventually_centered_height_small h hγ rfl p.2.2
      (show 0 < ε / 2 by positivity)
    filter_upwards [htail, (ha.const_mul_atTop hδ).eventually_gt_atTop R,
      ha.eventually_ge_atTop 1] with n htailn hn hn1
    let E := BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t =>
      R < |(t.treeHeight : ℝ) - a n|
    have hsub : {T | δ ≤ |X n T - 1|} ∩ sizeEvent n ⊆ E := by
      rintro T ⟨hT, hs⟩
      rw [sizeEvent_eq_image] at hs
      obtain ⟨t, _, rfl⟩ := hs
      refine ⟨t, rfl, hn.trans_le ?_⟩
      have ha0 : 0 < a n := by change 1 ≤ a n at hn1; linarith
      change δ ≤ |H t.toLocallyFinite / a n - 1| at hT
      rw [show H t.toLocallyFinite / a n - 1 =
          (H t.toLocallyFinite - a n) / a n by field_simp,
        abs_div, abs_of_pos ha0, le_div_iff₀ ha0] at hT
      simpa only [H, BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using hT
    have hle : (P n).real {T | δ ≤ |X n T - 1|} ≤ (P n).real E := by
      have hconull : (P n) (sizeEvent n)ᶜ = 0 := ae_iff.mp (hsizes n)
      rw [measureReal_def, ← measure_inter_conull hconull]
      exact measureReal_mono hsub
    exact hle.trans_lt (htailn.trans_lt (by linarith))
  obtain ⟨C, hC, hhigh⟩ := NongenericHeight.conditioned_survival_high_moment h hγ rfl r
  have hlarge : Tendsto (fun n : ℕ => (n : ℝ) ^ r * (P n).real {T | C < X n T}) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hhigh
    filter_upwards [ha.eventually_ge_atTop 1] with n hn
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsub : {T | C < X n T} ∩ sizeEvent n ⊆ survivalEvent ⌊C * a n⌋₊ := by
      rintro T ⟨hT, hsize⟩
      rw [sizeEvent_eq_image] at hsize
      obtain ⟨t, ht, rfl⟩ := hsize
      have ha0 : 0 < a n := by change 1 ≤ a n at hn; linarith
      change C < ((BGW.Looptrees.finiteTreeOrLeaf t.toLocallyFinite).treeHeight : ℝ) /
        a n at hT
      rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite, lt_div_iff₀ ha0] at hT
      rw [survivalEvent_eq_compl_extinctBy]
      intro he
      have hb := (toLocallyFinite_mem_extinctBy_iff t _).mp he
      exact hT.not_ge ((by exact_mod_cast hb.le : (t.treeHeight : ℝ) ≤ ⌊C * a n⌋₊).trans
        (Nat.floor_le (mul_nonneg (zero_le_one.trans hC) ha0.le)))
    rw [measureReal_def,
      ← measure_inter_conull (show (P n) (sizeEvent n)ᶜ = 0 from ae_iff.mp (hsizes n))]
    exact measureReal_mono hsub
  apply (NongenericHeight.power_mean_tendsto P X hX (zero_le_one.trans hr) hC
    hP hbounded hprob hlarge).congr'
  filter_upwards [ha.eventually_ge_atTop 1] with n hn
  have ha0 : 0 ≤ a n := by change 1 ≤ a n at hn; linarith
  rw [← haeq, sizeConditionedPlaneTreeLaw_eq_map,
    integral_map BGW.Looptrees.measurable_finiteTreeOrLeaf.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with T
  change (H T / a n) ^ r = (H T) ^ r / (a n) ^ r
  exact Real.div_rpow (by positivity : 0 ≤ H T) ha0 r

/-- [Kortchemski2015NongenericTrees], `thm:GH`. Logarithmically scaled conditioned tree metrics
are not GH-tight. Transfer the count of tall branches by full prefix TV, then choose one deep vertex
per tall branch to obtain fixed positive separation after scaling. More than any fixed number of
such branches on a high-probability growing-prefix event obstructs every totally bounded GH
covering candidate. -/
theorem nongeneric_logScaled_gh_notTight [IsProbabilityMeasure μ]
    (p : unitInterval) (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - (p : ℝ)) :
    ¬ IsTightMeasureSet (Set.range fun n : ℕ => nongenericLogScaledGHLaw μ n) := by
  classical
  let m : ℝ := 1 - (p : ℝ)
  have hm0 : 0 < m := by simpa only [m, ← hγ] using h.mean_pos
  have hm1 : m < 1 := by simpa only [m, ← hγ] using h.mean_lt_one
  have hp : 0 < (p : ℝ) := by dsimp [m] at hm1; linarith
  let d := -Real.log m
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hm0 hm1)
  let ε := 1 / (8 * d)
  have hε : 0 < ε := by dsimp [ε]; positivity
  intro ht
  obtain ⟨K, hK, hbound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := NongenericHeight.compact_GH_packing hK hε
  let k := nongenericHeightBranchCutoff (p : ℝ)
  let b (n : ℕ) := ⌈Real.log n / (2 * d)⌉₊
  let A (n : ℕ) := NongenericHeight.tallSlots (k n) (M + 1) (b n)
  have hi := NongenericHeight.iid_tallSlots_tendsto h hγ hp (M + 1) (Nat.succ_pos M)
  have htv := nongeneric_attachedTreePrefix_tvDist h hγ (η := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have hI : Tendsto (fun n => (iidAttachedTreeLaw μ (k n)).real (A n)) atTop (𝓝 1) := by
    have hpt (n : ℕ) : (iidAttachedTreeLaw μ (k n)).real (A n) =
        1 - (iidAttachedTreeLaw μ (k n)).real (A n)ᶜ := by
      let _ : IsProbabilityMeasure (iidAttachedTreeLaw μ (k n)) :=
        ⟨iidAttachedTreeLaw_mass_one (NongenericHeight.finite_law_full h) _⟩
      rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, sub_sub_cancel]
    change Tendsto (fun n => (iidAttachedTreeLaw μ (k n)).real (A n)ᶜ) atTop (𝓝 0) at hi
    simpa only [← hpt, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  have hlim : Tendsto (fun n => (iidAttachedTreeLaw μ (k n)).real (A n) -
      tvDist (attachedTreePrefixLaw μ n (k n)) (iidAttachedTreeLaw μ (k n))) atTop (𝓝 1) := by
    change Tendsto (fun n => tvDist
      (attachedTreePrefixLaw μ n (k n)) (iidAttachedTreeLaw μ (k n))) atTop (𝓝 0) at htv
    simpa only [sub_zero] using hI.sub htv
  have hlarge := hlim.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  have hsmall (n : ℕ) (hn : 1 < n) :
      (attachedTreePrefixLaw μ n (k n)).real (A n) ≤ 1 / 2 := by
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    let C : Set.Ioi (0 : ℝ) := ⟨(Real.log n)⁻¹, inv_pos.mpr hlog⟩
    let B := (fun t => nongenericLogScaledGH t n) ⁻¹' Kᶜ
    have hsub : PlaneTree.toLocallyFinite '' {t | attachedTreePrefix t (k n) ∈ A n} ⊆
        BGW.Looptrees.finiteTreeOrLeaf ⁻¹' B := by
      rintro _ ⟨t, htall, rfl⟩
      rw [Set.mem_preimage, BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
      change nongenericLogScaledGH t n ∈ Kᶜ
      intro hmem
      have heq : nongenericLogScaledGH t n = toGHSpace (ScaledMetric C t.Vertex) := by
        unfold nongenericLogScaledGH
        apply congrArg (fun c : Set.Ioi (0 : ℝ) => toGHSpace (ScaledMetric c t.Vertex))
        apply Subtype.ext
        exact ite_eq_left hlog
      rw [heq] at hmem
      obtain ⟨slot, s, hs⟩ := htall
      obtain ⟨x, hx⟩ := NongenericHeight.attached_slots_packing t slot s
        (fun i => (hs i).1) (fun i => (hs i).2)
      have hsep : Pairwise fun i j =>
          4 * ε ≤ dist (ScaledMetric.toScaled C (x i)) (ScaledMetric.toScaled C (x j)) := by
        intro i j hij
        rw [ScaledMetric.dist_toScaled]
        change 4 * ε ≤ (Real.log n)⁻¹ * dist (x i) (x j)
        have hb := Nat.le_ceil (Real.log n / (2 * d))
        change Real.log n / (2 * d) ≤ (b n : ℝ) at hb
        have h4 : 4 * ε = 1 / (2 * d) := by
          dsimp [ε]
          field_simp
          norm_num
        rw [h4, ← div_eq_inv_mul, le_div_iff₀ hlog, div_mul_eq_mul_div, one_mul]
        linarith [hx hij]
      have hcard := hM (ScaledMetric C t.Vertex) hmem
        (fun i => ScaledMetric.toScaled C (x i)) hsep
      simp at hcard
    have hle : attachedTreePrefixLaw μ n (k n) (A n) ≤
        nongenericLogScaledGHLaw μ n Kᶜ := by
      rw [attachedTreePrefixLaw_apply, nongenericLogScaledGHLaw,
        Measure.map_apply (measurable_of_countable _) hK.isClosed.measurableSet.compl,
        sizeConditionedPlaneTreeLaw_eq_map,
        Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf MeasurableSet.of_discrete]
      exact measure_mono hsub
    simpa [Measure.real] using ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞)
      (hle.trans (hbound _ ⟨n, rfl⟩))
  obtain ⟨n, hn, hn1⟩ := (hlarge.and (eventually_gt_atTop (1 : ℕ))).exists
  have hv := NongenericHeight.measureReal_le_add_tv (iidAttachedTreeLaw μ (k n))
    (attachedTreePrefixLaw μ n (k n)) (A n) MeasurableSet.of_discrete
  rw [tvDist_comm] at hv
  linarith [hsmall n hn1]

/-- [Kortchemski2015NongenericTrees], `thm:cvfinidim`. At strictly ordered interior times, the DFS
heights converge to the explicit law with one shared offset and independent zero-based geometric
innovations. To handle the random index shift, truncate the terminal reversed record window and
condition on it to fix the shift; then use disjoint interior windows for every possible truncated
shift. Negative drift removes the truncation. The transfer into this argument uses the
first-maximum index, the fringe endpoint, and deleted-increment total variation. Bounded
continuous tests are used on the finite product of discrete naturals. -/
theorem nongeneric_height_fdd [IsProbabilityMeasure μ]
    (p : unitInterval) (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - (p : ℝ)) {k : ℕ} {time : Fin k → ℝ}
    (htime₀ : ∀ j, 0 < time j) (htime₁ : ∀ j, time j < 1)
    (htime : StrictMono time) :
    ∀ f : BoundedContinuousFunction (Fin k → ℕ) ℝ,
      Tendsto (fun n : ℕ => ∫ x, f x ∂nongenericHeightVectorLaw μ time n) atTop
        (𝓝 (∫ x, f x ∂nongenericSharedGeometricHeightLaw p k)) := by
  classical
  intro f
  have hpos : 0 < (p : ℝ) := by linarith [h.mean_lt_one, hγ]
  have hp : p ≠ 0 := by
    intro he
    have hz : (p : ℝ) = 0 := congrArg Subtype.val he
    exact hpos.ne' hz
  let ν := BGW.Probability.WordStatistics.incrementLaw μ
  let _ : IsProbabilityMeasure ν := by
    unfold ν BGW.Probability.WordStatistics.incrementLaw
    infer_instance
  obtain ⟨hint, hmean⟩ := NongenericHeight.step_integrable_mean h
  have hneg : BGW.Probability.RandomWalk.mean ν < 0 := by
    change BGW.Probability.RandomWalk.mean (BGW.Probability.WordStatistics.incrementLaw μ) < 0
    rw [hmean]
    linarith [h.mean_lt_one]
  have hpLim := NongenericHeight.weakLadderTail_atTop h hγ
  have hid := NongenericHeight.iid_residualHeight_tv_tendsto ν hint hneg p hp hpLim htime₀ htime₁ htime
  have htr := NongenericHeight.tendsto_tvDist_tree_residualHeights h htime₀ htime₁
  let e : Fin (k + 1) ≃ Option (Fin k) := finSuccEquiv k
  let F : (Fin (k + 1) → ℕ) ≃ᵐ (Option (Fin k) → ℕ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℕ) e
  have hshared : NongenericHeight.sharedRecordLaw p k = nongenericSharedGeometricHeightLaw p k := by
    rw [NongenericHeight.sharedRecordLaw, ← Measure.pi_map_piCongrLeft e (fun _ => geometricMeasure p),
      Measure.map_map (measurable_of_countable _) F.measurable, nongenericSharedGeometricHeightLaw]
    congr 1
  let Q : ProbabilityMeasure (Fin k → ℕ) :=
    ⟨nongenericSharedGeometricHeightLaw p k, by
      unfold nongenericSharedGeometricHeightLaw
      infer_instance⟩
  have hmap (n : ℕ) :
      nongenericHeightVectorLaw μ time n = ((bienaymeLaw μ)[|sizeEvent n]).map (fun T j =>
        (BGW.Looptrees.finiteTreeOrLeaf T).heightSeq ⌊(n : ℝ) * time j⌋₊) := by
    rw [nongenericHeightVectorLaw, sizeConditionedPlaneTreeLaw_eq_map,
      Measure.map_map (measurable_of_countable _) BGW.Looptrees.measurable_finiteTreeOrLeaf]; rfl
  let asProbability (n : ℕ) (hn : bienaymeLaw μ (sizeEvent n) ≠ 0) :
      ProbabilityMeasure (Fin k → ℕ) :=
    ⟨nongenericHeightVectorLaw μ time n, by
      let _ := isProbabilityMeasure_cond_sizeEvent μ hn
      rw [hmap]
      infer_instance⟩
  let P (n : ℕ) : ProbabilityMeasure (Fin k → ℕ) :=
    if hn : bienaymeLaw μ (sizeEvent n) ≠ 0 then asProbability n hn else Q
  have hev : ∀ᶠ n : ℕ in atTop, bienaymeLaw μ (sizeEvent n) ≠ 0 := by
    filter_upwards [NongenericHeight.size_mass_polynomial_lower h hγ, eventually_gt_atTop (0 : ℕ)]
      with n hn hn'
    intro he
    rw [measureReal_def, he, ENNReal.toReal_zero] at hn
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn') _).not_ge hn
  have heq : ∀ᶠ n in atTop, (P n : Measure (Fin k → ℕ)) =
      nongenericHeightVectorLaw μ time n :=
    hev.mono fun n hn => by
      have hPn : P n = asProbability n hn := by
        dsimp only [P]
        exact dite_eq_left hn
      exact congrArg (fun R : ProbabilityMeasure (Fin k → ℕ) => (R : Measure (Fin k → ℕ))) hPn
  have hTV : Tendsto (fun n => tvDist (P n : Measure (Fin k → ℕ)) Q) atTop (𝓝 0) := by
    have hadd := htr.add hid
    rw [add_zero] at hadd
    apply squeeze_zero' (Eventually.of_forall fun _ => tvDist_nonneg) ?_ hadd
    filter_upwards [heq] with n hn
    change tvDist (P n : Measure (Fin k → ℕ)) (nongenericSharedGeometricHeightLaw p k) ≤ _
    rw [hn, hmap, ← hshared]
    let _ : IsFiniteMeasure (NongenericHeight.iidResidualHeightLaw ν time n) := by
      unfold NongenericHeight.iidResidualHeightLaw
      infer_instance
    exact tvDist_triangle _ (NongenericHeight.iidResidualHeightLaw ν time n) _
  have hP := NongenericAttachedForest.tendsto_of_tvDist P (fun _ => Q) tendsto_const_nhds hTV
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hP f
  exact hf.congr' (heq.mono fun n hn => by rw [hn])

end

end BGW.LocallyFinite
