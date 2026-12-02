/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.LeafLimits.Defs
import BGW.StableTrees.LeafConditioning.Conditioning.AbsCont
import BGW.StableTrees.LeafConditioning.Conditioning.Basics
import BGW.StableTrees.DiscreteForestPrefixMass
import BGW.Probability.SeparableRepresentation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import BGW.StableTrees.ExactPrefixBasic
import BGW.StableTrees.ExactPrefixLimit
import BGW.StableTrees.KendallAdapter

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LeafLimits/Absolue.lean`.

# Lemma 5.8

Proof of Lemma 5.8: the source’s `lem_absolue` from `BGWLeaves.LeafLimits`, exported in
`BGW.StableTrees.LeafConditioning.LeafLimits.AbsPair` with exactly the same type.
Inputs: `lintegral_cond_leafCount_treeStopPath_eq_cond_leafGe`,
`psiStar_shifted_sub_sizeTailKernel_le/ii`, `tendsto_clockDev_cond_sizeGe`,
`tendsto_integral_cond_leafGe_leafCutoff_of_cond_sizeGe`; from the current
`ClassicalLimits` modules: `tendsto_tailTreeLaw_map_treePairPath`,
`integral_excLaw_restrictPair_eq_gammaA_mul`, `gammaA_eq_qKernel_div_sizeTailKernel`,
`tendsto_map_timeSpaceScale_pair_of_scales_tendsto_one`.

Lemma 5.8 is proved by transferring the stopped-tail law through Proposition 4.4(ii),
identifying the exact endpoint density, and applying atom-free cutoffs to nonnegative bounded
continuous tests. Fatou gives the lower bound and probability mass gives weak convergence.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.LeafLimits.AbsPair

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning.Conditioning.Basics
open scoped ENNReal NNReal Topology

/-- The perturbed real leaf cutoff, divided by its index, tends to the leaf frequency. -/
theorem realCutoff_ratio (μ : PMF ℕ) :
    Tendsto (fun n : ℕ => ((μ 0).toReal * n - (n : ℝ) ^ (3 / 4 : ℝ)) / n)
      atTop (𝓝 (μ 0).toReal) := by
  have ht : Tendsto (fun n : ℕ => (μ 0).toReal - (n : ℝ) ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 ((μ 0).toReal - 0)) := tendsto_const_nhds.sub
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop)
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sub_div, mul_div_cancel_right₀ _ hnpos.ne', ← Real.rpow_sub_one hnpos.ne']
  norm_num

/-- Taking the natural ceiling does not change the asymptotic slope. -/

theorem leafCutoff_ratio {μ : PMF ℕ} (h0 : 0 < (μ 0).toReal) :
    Tendsto (fun n : ℕ => (leafCutoff μ n : ℝ) / n) atTop (𝓝 (μ 0).toReal) := by
  have hr := realCutoff_ratio μ
  have hpos := hr.eventually (eventually_gt_nhds h0)
  have hu := hr.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hr hu
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n)
  · filter_upwards [hpos, eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have he : 0 ≤ (μ 0).toReal * n - (n : ℝ) ^ (3 / 4 : ℝ) :=
      ((div_pos_iff_of_pos_right hnpos).1 hn).le
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one he).le hnpos.le

/-- The cutoff tends to infinity; monotonicity of the cutoff is not needed. -/

theorem tendsto_leafCutoff {μ : PMF ℕ} (h0 : 0 < (μ 0).toReal) :
    Tendsto (leafCutoff μ) atTop atTop := by
  have ht := Filter.Tendsto.pos_mul_atTop h0 (leafCutoff_ratio h0)
    tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => (leafCutoff μ n : ℝ)) atTop atTop := by
    apply ht.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)
  exact tendsto_natCast_atTop_iff.mp ht'

/-- Every positive fibre defining `rGreatest` is finite and nonempty. -/

theorem rGreatest_fiber {μ : PMF ℕ} (h0 : 0 < (μ 0).toReal)
    (h1 : (μ 0).toReal < 1) {n : ℕ} (hn : 1 ≤ n) :
    ({r : ℕ | 1 ≤ r ∧ leafCutoff μ r = n}).Finite ∧
      ({r : ℕ | 1 ≤ r ∧ leafCutoff μ r = n}).Nonempty := by
  constructor
  · obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_leafCutoff h0).eventually (eventually_gt_atTop n))
    apply (Set.finite_Iio N).subset
    intro r hr
    exact lt_of_not_ge fun h => (ne_of_gt (hN r h)) hr.2
  · obtain ⟨r, hr⟩ := leafCutoff_surjective h0 h1 n hn
    refine ⟨r, ?_, hr⟩
    by_contra h
    have hz : r = 0 := by omega
    simp [hz, leafCutoff] at hr
    omega

/-- The defining maximum is attained, including at every small positive leaf number. -/

theorem rGreatest_spec {μ : PMF ℕ} (h0 : 0 < (μ 0).toReal)
    (h1 : (μ 0).toReal < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ rGreatest μ n ∧ leafCutoff μ (rGreatest μ n) = n := by
  obtain ⟨hf, he⟩ := rGreatest_fiber h0 h1 hn
  exact he.csSup_mem hf

/-- The leaf cutoff never exceeds its index. -/

theorem leafCutoff_le (μ : PMF ℕ) (r : ℕ) : leafCutoff μ r ≤ r := by
  apply Nat.ceil_le.2
  have hp : (μ 0).toReal ≤ 1 := by
    exact_mod_cast ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ 0)
  have hm := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  have hr := Real.rpow_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) (3 / 4 : ℝ)
  linarith

/-- In particular the maximum index is at least the positive leaf number. -/

theorem le_rGreatest {μ : PMF ℕ} (h0 : 0 < (μ 0).toReal)
    (h1 : (μ 0).toReal < 1) {n : ℕ} (hn : 1 ≤ n) : n ≤ rGreatest μ n := by
  calc
    n = leafCutoff μ (rGreatest μ n) := (rGreatest_spec h0 h1 hn).2.symm
    _ ≤ rGreatest μ n := leafCutoff_le μ _

/-- Under positive subcritical leaf frequency, the greatest-negative-step index function tends
to infinity. -/
theorem tendsto_rGreatest {μ : PMF ℕ} (h0 : 0 < (μ 0).toReal)
    (h1 : (μ 0).toReal < 1) : Tendsto (rGreatest μ) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact le_rGreatest h0 h1 hn

/-- The inverse cutoff normalization used in Corollary 5.5. -/

theorem tendsto_leaf_div_rGreatest {μ : PMF ℕ} (h0 : 0 < (μ 0).toReal)
    (h1 : (μ 0).toReal < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) / rGreatest μ n) atTop (𝓝 (μ 0).toReal) := by
  apply ((leafCutoff_ratio h0).comp (tendsto_rGreatest h0 h1)).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_def, (rGreatest_spec h0 h1 hn).2]

/-- The paper's `r_n/n → 1/μ₀`. -/

theorem tendsto_rGreatest_div_leaf {μ : PMF ℕ} (h0 : 0 < (μ 0).toReal)
    (h1 : (μ 0).toReal < 1) :
    Tendsto (fun n : ℕ => (rGreatest μ n : ℝ) / n) atTop (𝓝 (1 / (μ 0).toReal)) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) / rGreatest μ n)) atTop
      (𝓝 (1 / (μ 0).toReal)) :=
    tendsto_const_nhds.div (tendsto_leaf_div_rGreatest h0 h1) h0.ne'
  exact ht.congr fun n => by simp only [one_div_div]

/-- For `a < 1`, the requested clock uses fewer than `n` leaves eventually.
This removes the junk clock values at the finitely many small leaf numbers. -/

theorem eventually_clock_index_lt {μ : PMF ℕ} (h0 : 0 < (μ 0).toReal)
    (h1 : (μ 0).toReal < 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ᶠ n : ℕ in atTop, ⌊a * (μ 0).toReal * rGreatest μ n⌋₊ < n := by
  have ht := (tendsto_rGreatest_div_leaf h0 h1).const_mul (a * (μ 0).toReal)
  have hv : a * (μ 0).toReal * (1 / (μ 0).toReal) = a := by
    field_simp
  rw [hv] at ht
  filter_upwards [ht.eventually (gt_mem_nhds ha1), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hb : a * (μ 0).toReal * rGreatest μ n < n := by
    apply (div_lt_one hn0).1
    simpa only [mul_div_assoc] using hn
  apply Nat.floor_lt (by positivity) |>.2
  exact hb

/-- The positive survival kernel has a positive minimum on every compact interval away from zero.
This is the denominator bound left implicit in `eq:cva`. -/

theorem clock_eq_of_treeStopPath_eq {t s : PlaneTree} {k : ℕ}
    (he : treeStopPath t k = treeStopPath s k) :
    (treeLeafTime t k).toNat = (treeLeafTime s k).toNat := by
  have h := congrArg List.length he
  simp only [treeStopPath, List.length_map, List.length_range] at h
  omega

/-- Equal stopped tree paths determine equal Łukasiewicz prefixes through the leaf time. -/
theorem luka_eq_of_treeStopPath_eq {t s : PlaneTree} {k i : ℕ}
    (he : treeStopPath t k = treeStopPath s k) (hi : i ≤ (treeLeafTime t k).toNat) :
    t.lukasiewicz i = s.lukasiewicz i := by
  have hc := clock_eq_of_treeStopPath_eq he
  have hh := congrArg (fun x : List ℤ => x[i]?) he
  simp only [treeStopPath, List.getElem?_map,
    List.getElem?_range (by omega : i < (treeLeafTime t k).toNat + 1),
    List.getElem?_range (by omega : i < (treeLeafTime s k).toNat + 1),
    Option.map_some, Option.some.injEq] at hh
  exact hh

/-- Equal Łukasiewicz prefixes determine equal height-sequence prefixes at existing vertices. -/
theorem heightSeq_eq_of_luka_prefix {t s : PlaneTree} {m i : ℕ}
    (ht : m < t.size) (hs : m < s.size)
    (he : ∀ j ≤ m, t.lukasiewicz j = s.lukasiewicz j) (hi : i ≤ m) :
    t.heightSeq i = s.heightSeq i := by
  classical
  rw [PlaneTree.heightSeq_of_lt t (hi.trans_lt ht),
    PlaneTree.heightSeq_of_lt s (hi.trans_lt hs),
    PlaneTree.height_eq_card_recordMin, PlaneTree.height_eq_card_recordMin]
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hjm : j ≤ m := (Finset.mem_range.mp hj).le.trans hi
  simp only [he j hjm]
  constructor <;> intro hh l hjl hli
  · rw [← he l (hli.trans hi)]
    exact hh l hjl hli
  · rw [he l (hli.trans hi)]
    exact hh l hjl hli

/-- Equal Łukasiewicz prefixes determine equal linearly interpolated heights on the
corresponding interval. -/
theorem heightLin_eq_of_luka_prefix {t s : PlaneTree} {m : ℕ}
    (ht : m < t.size) (hs : m < s.size)
    (he : ∀ j ≤ m, t.lukasiewicz j = s.lukasiewicz j)
    {u : ℝ} (hu0 : 0 ≤ u) (hum : u ≤ m) : t.heightLin u = s.heightLin u := by
  by_cases hu : u = m
  · rw [hu, PlaneTree.heightLin_natCast, PlaneTree.heightLin_natCast,
      heightSeq_eq_of_luka_prefix ht hs he le_rfl]
  · have hul : u < m := lt_of_le_of_ne hum hu
    have hf : ⌊u⌋₊ < m := (Nat.floor_lt hu0).2 hul
    rw [PlaneTree.heightLin, PlaneTree.heightLin,
      heightSeq_eq_of_luka_prefix ht hs he (by omega : ⌊u⌋₊ ≤ m),
      heightSeq_eq_of_luka_prefix ht hs he (by omega : ⌊u⌋₊ + 1 ≤ m)]

/-- An existing leaf time lies strictly before the plane-tree size. -/
theorem treeLeafTime_toNat_lt_size {t : PlaneTree} {k : ℕ}
    (hk : 1 ≤ k) (hkt : k ≤ t.degreeCount 0) : (treeLeafTime t k).toNat < t.size := by
  obtain ⟨i, hi, hd, _⟩ :=
    BGW.StableTrees.LeafConditioning.Conditioning.AbsCont.exists_treeLeafTime hk hkt
  rw [hi]
  have hl := List.getElem?_eq_some_iff.1 hd
  simpa only [PlaneTree.length_degrees, ENat.toNat_natCast] using hl.1

/-- Equal stopped tree paths determine equal interpolated heights through the leaf time. -/
theorem heightLin_eq_of_treeStopPath_eq {t s : PlaneTree} {k : ℕ}
    (hk : 1 ≤ k) (hkt : k ≤ t.degreeCount 0) (hks : k ≤ s.degreeCount 0)
    (he : treeStopPath t k = treeStopPath s k) {u : ℝ}
    (hu0 : 0 ≤ u) (huT : u ≤ (treeLeafTime t k).toNat) :
    t.heightLin u = s.heightLin u := by
  have hc := clock_eq_of_treeStopPath_eq he
  apply heightLin_eq_of_luka_prefix (treeLeafTime_toNat_lt_size hk hkt)
    (hc ▸ treeLeafTime_toNat_lt_size hk hks)
    (fun _ hj => luka_eq_of_treeStopPath_eq he hj) hu0 huT

/-- The rescaled Łukasiewicz path at time `m` depends only on the Łukasiewicz prefix through
`m`. -/
theorem rescaledLuka_eq_of_luka_prefix {t s : PlaneTree} {m : ℕ} (b : ℝ)
    (he : ∀ j ≤ m, t.lukasiewicz j = s.lukasiewicz j) :
    rescaledLuka m b t.toLocallyFinite = rescaledLuka m b s.toLocallyFinite := by
  apply Skorokhod.ext
  intro u
  change BGW.Probability.RealWalk.partialSum (PathTail.treeIncrementSeq t.toLocallyFinite)
      ⌊(m : ℝ) * (u : ℝ)⌋₊ / b =
    BGW.Probability.RealWalk.partialSum (PathTail.treeIncrementSeq s.toLocallyFinite)
      ⌊(m : ℝ) * (u : ℝ)⌋₊ / b
  simp only [BGW.Probability.RealWalk.partialSum, PathTail.treeIncrementSeq,
    ExactPrefix.treeIncrements_toLocallyFinite, ExactPrefix.sum_range_getD]
  congr 2
  apply he
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_right (Nat.cast_nonneg m) u.2.2

/-- The interpolated height of a locally finite plane tree agrees with its finite-tree height
function. -/
theorem treeHeightLin_toLocallyFinite (t : PlaneTree) (u : ℝ) :
    TailPair.treeHeightLin t.toLocallyFinite u = t.heightLin u := by
  simp only [TailPair.treeHeightLin, dite_eq_left t.finiteVertices_toLocallyFinite]
  change (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).heightLin _ = _
  rw [Equiv.symm_apply_apply]

/-- The absolute-continuity stopped-path pair depends on a tree only through its stopped path. -/
theorem absPair_eq_of_treeStopPath_eq {t s : PlaneTree} {μ0 : ℝ} {B : ℕ → ℝ} {r : ℕ}
    {a : ℝ≥0} (ha : 0 < (a : ℝ))
    (hk : 1 ≤ ⌊(a : ℝ) * μ0 * r⌋₊)
    (hkt : ⌊(a : ℝ) * μ0 * r⌋₊ ≤ t.degreeCount 0)
    (hks : ⌊(a : ℝ) * μ0 * r⌋₊ ≤ s.degreeCount 0)
    (he : treeStopPath t ⌊(a : ℝ) * μ0 * r⌋₊ =
      treeStopPath s ⌊(a : ℝ) * μ0 * r⌋₊) :
    absPair μ0 B r a ha t.toLocallyFinite = absPair μ0 B r a ha s.toLocallyFinite := by
  have hc := clock_eq_of_treeStopPath_eq he
  have hW := rescaledLuka_eq_of_luka_prefix (B r)
    (fun j hj => luka_eq_of_treeStopPath_eq he hj)
  apply Prod.ext
  · change Skorokhod.timeSpaceScale (a : ℝ) zero_le_one (rescaledLuka _ _ _, _, _) =
      Skorokhod.timeSpaceScale (a : ℝ) zero_le_one (rescaledLuka _ _ _, _, _)
    simp only [treeLeafClock, toPlaneTree_toLocallyFinite, ← hc, hW]
  · apply ContinuousMap.ext
    intro u
    change B r / r * TailPair.treeHeightLin t.toLocallyFinite
        ((treeLeafClock t.toLocallyFinite ((a : ℝ) * μ0 * r) : ℝ) * (u : ℝ) / a) =
      B r / r * TailPair.treeHeightLin s.toLocallyFinite
        ((treeLeafClock s.toLocallyFinite ((a : ℝ) * μ0 * r) : ℝ) * (u : ℝ) / a)
    simp only [treeLeafClock, toPlaneTree_toLocallyFinite, ← hc, treeHeightLin_toLocallyFinite]
    congr 1
    apply heightLin_eq_of_treeStopPath_eq hk hkt hks he
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) u.2.1) ha.le
    · rw [div_le_iff₀ ha]
      exact mul_le_mul_of_nonneg_left u.2.2 (Nat.cast_nonneg _)

/-- The absolute-continuity pair factors through a deterministic function of the stopped tree
path. -/
theorem exists_absPair_eq_comp_treeStopPath (μ0 : ℝ) (B : ℕ → ℝ) (r : ℕ)
    (a : ℝ≥0) (ha : 0 < (a : ℝ)) (hk : 1 ≤ ⌊(a : ℝ) * μ0 * r⌋₊) :
    ∃ G : List ℤ → Skorokhod.D (a : ℝ) ℝ × C(Set.Icc (0 : ℝ) a, ℝ),
      ∀ t : PlaneTree, ⌊(a : ℝ) * μ0 * r⌋₊ ≤ t.degreeCount 0 →
        absPair μ0 B r a ha t.toLocallyFinite =
          G (treeStopPath t ⌊(a : ℝ) * μ0 * r⌋₊) := by
  classical
  let G := fun w : List ℤ =>
    if h : ∃ t : PlaneTree, ⌊(a : ℝ) * μ0 * r⌋₊ ≤ t.degreeCount 0 ∧
        treeStopPath t ⌊(a : ℝ) * μ0 * r⌋₊ = w then
      absPair μ0 B r a ha (Classical.choose h).toLocallyFinite
    else absPair μ0 B r a ha LocallyFinite.leaf
  refine ⟨G, fun t ht => ?_⟩
  have hex : ∃ s : PlaneTree, ⌊(a : ℝ) * μ0 * r⌋₊ ≤ s.degreeCount 0 ∧
      treeStopPath s ⌊(a : ℝ) * μ0 * r⌋₊ = treeStopPath t ⌊(a : ℝ) * μ0 * r⌋₊ :=
    ⟨t, ht, rfl⟩
  dsimp only [G]
  rw [dite_eq_left hex]
  exact absPair_eq_of_treeStopPath_eq ha hk ht (Classical.choose_spec hex).1
    (Classical.choose_spec hex).2.symm

end BGW.StableTrees.LeafConditioning.LeafLimits.AbsPair
