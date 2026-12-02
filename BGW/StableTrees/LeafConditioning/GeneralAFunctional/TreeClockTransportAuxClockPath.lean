/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAuxClockDensity
public import BGW.StableTrees.TailPair
public import BGW.StableTrees.ExactPairLocality
public import BGW.StableTrees.ExactPrefixLimit
public import BGW.Skorokhod.RestrictContinuity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Augmented marked-prefix path measures and their densities
-/


namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux

namespace TreeAugmented

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.TailPair BGW.Skorokhod
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
  BGW.StableTrees.LeafConditioning.Coding.Norming
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeMarkTail
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeClocks
open scoped ENNReal NNReal Topology

abbrev PairSpace (b : ℝ≥0) := D (b : ℝ) ℝ × C(Set.Icc (0 : ℝ) (b : ℝ), ℝ)

noncomputable def augmentedMap (A : Set ℕ) (B : ℕ → ℝ) (n r : ℕ) (b : ℝ≥0)
    (T : LocallyFinite.Tree) : PairSpace b × ℝ :=
  (treePairPath B r b T, (prefixMarks A (treePrefix (prefixLength b r) T) : ℝ) / n)

theorem measurable_augmentedMap (A : Set ℕ) (B : ℕ → ℝ) (n r : ℕ) (b : ℝ≥0) :
    Measurable (augmentedMap A B n r b) :=
  (measurable_treePairPath B r b).prodMk
    (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_prefix_marks A (prefixLength b r))).div_const n)

noncomputable def augmentedTailLaw (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ)
    (n : ℕ) (b : ℝ≥0) : ProbabilityMeasure (PairSpace b × ℝ) :=
  (tailTreeLaw μ (explorationIndex μ A n)).map
    (augmentedMap A B n (explorationIndex μ A n) b)

noncomputable def augmentedTailLimit (θ : ℝ) (b : ℝ≥0) : ProbabilityMeasure (PairSpace b × ℝ) :=
  (tailExcLaw θ b).map (fun z => (z, (b : ℝ)))

/-- B combined with the total-tail joint invariance principle. The augmentation
retains the mark count needed by the exact deterministic-prefix density. -/
theorem augmentedTailLaw_tendsto {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {A : Set ℕ}
    (hA : μ.toMeasure A ≠ 0) (hA1 : μ.toMeasure A ≠ 1)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {b : ℝ≥0}
    (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (fun k => augmentedTailLaw μ A B (q k) b) atTop
      (𝓝 (augmentedTailLimit θ b)) := by
  let r := fun k => explorationIndex μ A (q k)
  have hr : Tendsto r atTop atTop := (explorationIndex_atTop hA).comp hq
  have hb0R : 0 < (b : ℝ) := hb0
  have hm := (prefixLength_ratio b).comp hr
  have hmq := (prefixLength_exploration_ratio hA b).comp hq
  have hlt : ∀ᶠ k in atTop, prefixLength b (r k) < r k := by
    filter_upwards [hr.eventually_ge_atTop 1] with k hk
    exact prefixLength_lt hb1 (by omega)
  have hp : 0 < (μ.toMeasure A).toReal := ENNReal.toReal_pos hA (measure_ne_top _ _)
  have hconst : (μ.toMeasure A).toReal * ((b : ℝ) / (μ.toMeasure A).toReal) = b := by
    field_simp
  have hbase := (tendsto_tailPairLaw h hb0).comp hr
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hbase
    (continuous_id.prodMk continuous_const : Continuous (fun z : PairSpace b => (z, (b : ℝ))))
  have hG (k : ℕ) : ((tailPairLaw μ B (r k) b).map (fun z => (z, (b : ℝ)))) =
      (tailTreeLaw μ (r k)).map (fun T => (treePairPath B (r k) b T, (b : ℝ))) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map (measurable_id.prodMk measurable_const) (measurable_treePairPath B (r k)
      b)
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun k => tailTreeLaw μ (r k))
    (fun k => measurable_augmentedMap A B (q k) (r k) b)
    (fun k => (measurable_treePairPath B (r k) b).prodMk measurable_const) ?_
    (hlim.congr fun k => hG k)
  intro ε hε
  have ht := tail_prefix_marks_scaled h.critical h.nondegenerate ⟨B, h⟩
    hA hA1 hr hb0R hm hmq hlt hε
  rw [hconst] at ht
  simpa only [augmentedMap, dist_prod_same_left, Real.dist_eq] using ht

end TreeAugmented

namespace TreePathDensity

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.TailPair BGW.StableTrees.PathTail BGW.Skorokhod
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePrefixMeasure
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePrefixSupport
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeAugmented
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeClocks
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeKernel
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open scoped ENNReal NNReal Topology Classical

noncomputable def recoveredMarks (n : ℕ) {b : ℝ≥0} (z : PairSpace b × ℝ) : ℕ := ⌊z.2 * n⌋₊

noncomputable def rawStack (B : ℕ → ℝ) (r : ℕ) (b : ℝ≥0) (z : PairSpace b × ℝ) : ℕ :=
  ⌊DiscreteBridge.endValue b z.1.1 * B r⌋₊ + 1

noncomputable def recoveredStack (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ)
    (n r : ℕ) (b : ℝ≥0) (z : PairSpace b × ℝ) : ℕ :=
  pendingProject (arithFactor μ A) n (recoveredMarks n z) (rawStack B r b z)

noncomputable def pathWeight (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ)
    (n r : ℕ) (b : ℝ≥0) (z : PairSpace b × ℝ) : ℝ :=
  if recoveredMarks n z ≤ n then
    max (kernelDensity μ A n r (prefixLength b r) (recoveredMarks n z)
      (recoveredStack μ A B n r b z)) 0 else 0

theorem measurable_recoveredMarks (n : ℕ) (b : ℝ≥0) :
    Measurable (recoveredMarks n (b := b)) := by
  have hm : Measurable (fun z : PairSpace b × ℝ => z.2 * (n : ℝ)) := measurable_snd.mul_const _
  exact hm.nat_floor

theorem measurable_rawStack (B : ℕ → ℝ) (r : ℕ) (b : ℝ≥0) :
    Measurable (rawStack B r b) :=
  ((((measurable_evalEnd b).comp (measurable_fst.comp measurable_fst)).mul_const (B
    r)).nat_floor).add_const 1

theorem measurable_recoveredStack (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ)
    (n r : ℕ) (b : ℝ≥0) : Measurable (recoveredStack μ A B n r b) :=
  (measurable_of_countable (fun p : ℕ × ℕ => pendingProject (arithFactor μ A) n p.1 p.2)).comp
    ((measurable_recoveredMarks n b).prodMk (measurable_rawStack B r b))

theorem measurable_pathWeight (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ)
    (n r : ℕ) (b : ℝ≥0) : Measurable (pathWeight μ A B n r b) := by
  have hk := measurable_recoveredMarks n b
  have hj := measurable_recoveredStack μ A B n r b
  exact Measurable.ite (measurableSet_le hk measurable_const)
    (((measurable_of_countable (fun p : ℕ × ℕ =>
      kernelDensity μ A n r (prefixLength b r) p.1 p.2)).comp (hk.prodMk hj)).max measurable_const)
    measurable_const

theorem pathWeight_nonneg (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ)
    (n r : ℕ) (b : ℝ≥0) (z : PairSpace b × ℝ) : 0 ≤ pathWeight μ A B n r b z := by
  unfold pathWeight
  split_ifs
  · exact le_max_right _ _
  · rfl

theorem recoveredMarks_augmented (A : Set ℕ) (B : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (r : ℕ) (b : ℝ≥0) (T : LocallyFinite.Tree) :
    recoveredMarks n (augmentedMap A B n r b T) = prefixMarks A (treePrefix (prefixLength b r) T) :=
      by
  unfold recoveredMarks augmentedMap
  dsimp only
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_mul_cancel₀ _ hnR, Nat.floor_natCast]

theorem endValue_treePair (B : ℕ → ℝ) (r : ℕ) (b : ℝ≥0) (t : PlaneTree) :
    DiscreteBridge.endValue b (treePairPath B r b t.toLocallyFinite).1 =
      (prefixWalk (treePrefix (prefixLength b r) t.toLocallyFinite) : ℝ) / B r := by
  change BGW.Probability.RealWalk.partialSum (treeIncrementSeq t.toLocallyFinite)
    ⌊(r : ℝ) * (b : ℝ)⌋₊ / B r = _
  simp only [BGW.Probability.RealWalk.partialSum, treeIncrementSeq,
    ExactPrefix.treeIncrements_toLocallyFinite, ExactPrefix.sum_range_getD,
      treePrefix_toLocallyFinite,
    prefixWalk_eq_sum_steps, PlaneTree.increments, ← List.map_take, mul_comm (r : ℝ), prefixLength]

theorem rawStack_augmented (A : Set ℕ) (B : ℕ → ℝ) (n r : ℕ) (b : ℝ≥0)
    (hB : B r ≠ 0) (t : PlaneTree)
    (hs : IsSurvivingPrefix (treePrefix (prefixLength b r) t.toLocallyFinite)) :
    rawStack B r b (augmentedMap A B n r b t.toLocallyFinite) =
      prefixStack (treePrefix (prefixLength b r) t.toLocallyFinite) := by
  let a := treePrefix (prefixLength b r) t.toLocallyFinite
  have hc : (prefixStack a : ℤ) = prefixWalk a + 1 := prefixStack_cast hs
  have hp : 1 ≤ prefixStack a := prefixStack_pos hs
  have hv : prefixWalk a = ((prefixStack a - 1 : ℕ) : ℤ) := by omega
  unfold rawStack augmentedMap
  dsimp only
  rw [endValue_treePair, div_mul_cancel₀ _ hB]
  change ⌊(prefixWalk a : ℝ)⌋₊ + 1 = prefixStack a
  rw [hv, Int.cast_natCast, Nat.floor_natCast]
  omega

/-- On supported surviving prefixes the projected path density equals the
exact finite-word density. Impossible revealed mark counts give zero on both sides. -/
theorem pathWeight_augmented (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (B : ℕ → ℝ) {n r : ℕ} (hn : ZetaAAdmissible μ A n)
    (hn0 : 0 < n) (hB : B r ≠ 0) (b : ℝ≥0) (t : PlaneTree)
    (hg : treePrefix (prefixLength b r) t.toLocallyFinite ∈ goodWords (prefixLength b r))
    (hμ : ∀ d ∈ treePrefix (prefixLength b r) t.toLocallyFinite, μ d ≠ 0) :
    pathWeight μ A B n r b (augmentedMap A B n r b t.toLocallyFinite) =
      markedPrefixDensity μ A n r (treePrefix (prefixLength b r) t.toLocallyFinite) := by
  let a := treePrefix (prefixLength b r) t.toLocallyFinite
  have hlen : a.length = prefixLength b r := hg.1
  have hs : IsSurvivingPrefix a := hg.2
  unfold pathWeight recoveredStack
  rw [recoveredMarks_augmented A B hn0, rawStack_augmented A B n r b hB t hs]
  change (if prefixMarks A a ≤ n then
    max (kernelDensity μ A n r (prefixLength b r) (prefixMarks A a)
      (pendingProject (arithFactor μ A) n (prefixMarks A a) (prefixStack a))) 0 else 0) =
      markedPrefixDensity μ A n r a
  by_cases hkn : prefixMarks A a ≤ n
  · rw [ite_eq_left hkn, pendingProject_prefix hc hne hn hs hμ hkn,
      show kernelDensity μ A n r (prefixLength b r) (prefixMarks A a) (prefixStack a) =
          markedPrefixDensity μ A n r a from by
        rw [← hlen]; exact (prefixDensity_eq_kernelDensity μ A n r a hkn).symm]
    apply max_eq_left
    unfold markedPrefixDensity prefixRemainingMass
    rw [ite_eq_left hkn]
    apply mul_nonneg
    · exact div_nonneg (forestTail_pos μ hc hne r).le (markedMass_pos hn).le
    · exact div_nonneg ENNReal.toReal_nonneg
        (TreeTailPositive.forestTail_stack_pos μ hc hne (prefixStack_pos hs) _).le
  · rw [ite_eq_right hkn]
    simp only [markedPrefixDensity, prefixRemainingMass, ite_eq_right hkn, zero_div, mul_zero]

end TreePathDensity

namespace TreePathLimit

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.Skorokhod
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeAugmented
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeClocks
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePathDensity
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeKernel
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open scoped ENNReal NNReal Topology

/-- A moving nonnegative floor introduces only `o(c_n)` error at a diverging scale. -/
theorem floor_mul_div_tendsto {c v : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {x : ℝ} (hx : 0 < x) (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun i => (⌊v i * c i⌋₊ : ℝ) / c i) atTop (𝓝 x) := by
  have hinv : Tendsto (fun i => 1 / c i) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.div_atTop hc
  have hlo := hv.sub hinv
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hv
  · filter_upwards [hc.eventually (eventually_gt_atTop 0)] with i hi
    have he : v i - 1 / c i = (v i * c i - 1) / c i := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (v i * c i)]) hi.le
  · filter_upwards [hc.eventually (eventually_gt_atTop 0), hv.eventually (eventually_gt_nhds hx)]
    with i hi hvi
    have hh := div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg hvi.le hi.le)) hi.le
    simpa only [mul_div_cancel_right₀ _ hi.ne'] using hh

/-- Density convergence on arbitrary moving augmented states, not just actual prefixes. -/
theorem pathWeight_continuousConv {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {A : Set ℕ} (hA : μ.toMeasure A ≠ 0)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (hqadm : ∀ i, ZetaAAdmissible μ A (q i))
    {b : ℝ≥0} (hb0 : 0 < b) (hb1 : b < 1) {z : PairSpace b × ℝ}
    (hend : ContinuousAt z.1.1 ⟨(b : ℝ), b.coe_nonneg, le_rfl⟩)
    (hx : 0 < DiscreteBridge.endValue b z.1.1) (hzmark : z.2 = b)
    {v : ℕ → PairSpace b × ℝ} (hv : Tendsto v atTop (𝓝 z)) :
    Tendsto (fun i => pathWeight μ A B (q i) (explorationIndex μ A (q i)) b (v i)) atTop
      (𝓝 (gammaA θ b (DiscreteBridge.endValue b z.1.1))) := by
  let r := fun i => explorationIndex μ A (q i)
  let k := fun i => recoveredMarks (q i) (v i)
  let raw := fun i => rawStack B (r i) b (v i)
  let j := fun i => recoveredStack μ A B (q i) (r i) b (v i)
  let x := DiscreteBridge.endValue b z.1.1
  have hr := (explorationIndex_atTop hA).comp hq
  have hc : Tendsto (fun i => B (r i)) atTop atTop :=
    h.isRealStableAttracted.tendsto_norming_atTop.comp hr
  have hn : Tendsto (fun i => (q i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hmark : Tendsto (fun i => (v i).2) atTop (𝓝 (b : ℝ)) := by simpa only [hzmark] using
    hv.snd_nhds
  have hk : Tendsto (fun i => (k i : ℝ) / q i) atTop (𝓝 (b : ℝ)) :=
    floor_mul_div_tendsto hn hb0 hmark
  have heval : Tendsto (fun i => DiscreteBridge.endValue b (v i).1.1) atTop (𝓝 x) :=
    (Skorokhod.continuousAt_eval hend).tendsto.comp hv.fst_nhds.fst_nhds
  have hrawB : Tendsto (fun i => (raw i : ℝ) / B (r i)) atTop (𝓝 x) := by
    have ht := (floor_mul_div_tendsto hc hx heval).add
      (tendsto_const_nhds.div_atTop hc : Tendsto (fun i => (1 : ℝ) / B (r i)) atTop (𝓝 0))
    simp only [add_zero] at ht
    convert ht using 1
    funext i
    simp only [raw, rawStack, Nat.cast_add, Nat.cast_one, add_div]
  have hscale := (markScale_ratio_exploration h hA).comp hq
  have hraw : Tendsto (fun i => (raw i : ℝ) / markScale μ A θ (q i)) atTop (𝓝 x) := by
    have ht := hrawB.div hscale one_ne_zero
    simp only [div_one] at ht
    apply ht.congr'
    filter_upwards [hr.eventually h.isRealStableAttracted.pos] with i hi
    change 0 < B (r i) at hi
    change ((raw i : ℝ) / B (r i)) / (markScale μ A θ (q i) / B (r i)) = _
    field_simp [hi.ne']
  have he : 0 < arithFactor μ A := GeneralA.Arithmetic.arithFactor_pos h.critical h.nondegenerate A
  have hctop := (markScale_atTop h.critical h.nondegenerate ⟨B, h⟩ hA).comp hq
  have hj : Tendsto (fun i => (j i : ℝ) / markScale μ A θ (q i)) atTop (𝓝 x) :=
    pendingProject_normalized_tendsto he hctop hraw
  have hjpos : ∀ᶠ i in atTop, 1 ≤ j i := by
    filter_upwards with i
    exact le_trans (Nat.succ_le_succ (Nat.zero_le _))
      (LeafLimitsGeneral.Residue.natProject_bounds he _ _).1
  have hres : ∀ᶠ i in atTop, (arithFactor μ A : ℤ) ∣ ((q i - k i : ℕ) : ℤ) - j i := by
    filter_upwards with i
    exact pendingProject_residue he _ _ _
  have ht := kernelDensity_tendsto h ⟨B, h⟩ hA hq hqadm hr hscale hb1 hx
    ((prefixLength_ratio b).comp hr) hk hj hjpos hres
  have hkn : ∀ᶠ i in atTop, k i ≤ q i := by
    filter_upwards [hk.eventually (eventually_lt_nhds (show (b : ℝ) < 1 from hb1)),
      hq.eventually_ge_atTop 1] with i hi hqi
    have hqpos : (0 : ℝ) < q i := by exact_mod_cast hqi
    have hh := (div_lt_iff₀ hqpos).mp hi
    simp only [one_mul] at hh
    exact_mod_cast hh.le
  have hgamma : 0 ≤ gammaA θ b (DiscreteBridge.endValue b z.1.1) :=
    gammaA_nonneg h.alpha_mem hb1 hx
  have ht' := ht.max (tendsto_const_nhds (x := (0 : ℝ)))
  have ht'' : Tendsto (fun i => max (kernelDensity μ A (q i) (r i) (prefixLength b (r i)) (k i) (j
    i)) 0)
      atTop (𝓝 (gammaA θ b (DiscreteBridge.endValue b z.1.1))) := by
    convert ht' using 1
    congr 1
    exact congrArg (fun x : ℝ => 𝓝 x) (max_eq_left hgamma).symm
  apply ht''.congr'
  filter_upwards [hkn] with i hi
  exact (ite_eq_left hi).symm

end TreePathLimit

namespace TreePathMeasure

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.TailPair BGW.StableTrees.ExactPair BGW.Skorokhod
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePrefixMeasure
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePrefixSupport
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeAugmented
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeClocks
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePathDensity
open scoped ENNReal NNReal Topology Classical

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

theorem prefix_eq_lintegral (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) {n r m : ℕ} (hn : ZetaAAdmissible μ A n) (hmr : m < r)
    (S : Set (List ℕ)) :
    (zetaATreeLaw μ A n).toMeasure (treePrefix m ⁻¹' (S ∩ goodWords m)) =
      ∫⁻ T in treePrefix m ⁻¹' S, wordDensity μ A n r m (treePrefix m T)
        ∂(tailTreeLaw μ r).toMeasure := by
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hw : Measurable (wordDensity μ A n r m) := measurable_of_countable _
  have he := congrArg (fun M : Measure (List ℕ) => M S)
    (surviving_prefix_map_eq_withDensity μ hc hne A hn hmr)
  rw [Measure.restrict_apply hS, Measure.map_apply (measurable_treePrefix m)
      (hS.inter (Set.to_countable _).measurableSet), withDensity_apply _ hS,
    setLIntegral_map hS hw (measurable_treePrefix m)] at he
  exact he

theorem pathWeight_eq_wordDensity_ae (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (B : ℕ → ℝ) {n r : ℕ} (hn : ZetaAAdmissible μ A n)
    (hn0 : 0 < n) (hB : B r ≠ 0) (b : ℝ≥0) (hmr : prefixLength b r < r) :
    ∀ᵐ T ∂(tailTreeLaw μ r).toMeasure,
      wordDensity μ A n r (prefixLength b r) (treePrefix (prefixLength b r) T) =
        ENNReal.ofReal (pathWeight μ A B n r b (augmentedMap A B n r b T)) := by
  filter_upwards [ae_tail_finite μ hc hne r, ae_tail_good_prefix μ hc hne hmr,
    ae_tail_prefix_supported μ hc hne r (prefixLength b r)] with T hT hg hs
  obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
  rw [pathWeight_augmented μ hc hne A B hn hn0 hB b t hg hs, wordDensity, ite_eq_left hg]

/-- Exact finite-measure path identity at `a<b`. The left side is restricted to
prefix survival; its missing mass tends to zero by `TreePrefixMeasure`. -/
theorem surviving_pair_eq_map_withDensity (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (B : ℕ → ℝ) {n r : ℕ} (hn : ZetaAAdmissible μ A n)
    (hn0 : 0 < n) (hB : B r ≠ 0) {a b : ℝ≥0} (hab : a ≤ b)
    (hmr : prefixLength b r < r) (hroom : ⌊(a : ℝ) * r⌋₊ + 1 ≤ prefixLength b r) :
    (((zetaATreeLaw μ A n).toMeasure.restrict
      (treePrefix (prefixLength b r) ⁻¹' goodWords (prefixLength b r))).map (treePairPath B r a)) =
      ((((tailTreeLaw μ r).map (augmentedMap A B n r b)).toMeasure.withDensity
        (fun z => ENNReal.ofReal (pathWeight μ A B n r b z))).map
          (fun z => restrictPair hab z.1)) := by
  let m := prefixLength b r
  obtain ⟨g, hg⟩ := exists_treePairPath_eq_comp_treePrefix B r a hroom
  have hgm : Measurable g := measurable_of_countable _
  have hρ : Measurable (fun z => ENNReal.ofReal (pathWeight μ A B n r b z)) :=
    ENNReal.measurable_ofReal.comp (measurable_pathWeight μ A B n r b)
  have hout : Measurable (fun z : PairSpace b × ℝ => restrictPair hab z.1) :=
    (measurable_restrictPair hab).comp measurable_fst
  ext S hS
  rw [Measure.map_apply (measurable_treePairPath B r a) hS,
    Measure.restrict_apply ((measurable_treePairPath B r a) hS),
    Measure.map_apply hout hS, withDensity_apply _ (hout hS),
    ProbabilityMeasure.toMeasure_map,
    setLIntegral_map (hout hS) hρ (measurable_augmentedMap A B n r b)]
  have hpre : treePairPath B r a ⁻¹' S = treePrefix m ⁻¹' (g ⁻¹' S) := by
    ext T
    simp only [mem_preimage, hg, m]
  have hset : augmentedMap A B n r b ⁻¹' ((fun z : PairSpace b × ℝ => restrictPair hab z.1) ⁻¹' S) =
      treePairPath B r a ⁻¹' S := by
    ext T
    simp only [mem_preimage, augmentedMap, restrictPair_treePairPath]
  rw [hset, hpre, ← Set.preimage_inter, prefix_eq_lintegral μ hc hne A hn hmr (g ⁻¹' S)]
  apply setLIntegral_congr_fun_ae ((measurable_treePrefix m) (hgm hS))
  exact (pathWeight_eq_wordDensity_ae μ hc hne A B hn hn0 hB b hmr).mono
    (fun _ he _ => he)

/-- Bounded test-integral form of the surviving path identity. -/
theorem integral_surviving_pair (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (B : ℕ → ℝ) {n r : ℕ} (hn : ZetaAAdmissible μ A n)
    (hn0 : 0 < n) (hB : B r ≠ 0) {a b : ℝ≥0} (hab : a ≤ b)
    (hmr : prefixLength b r < r) (hroom : ⌊(a : ℝ) * r⌋₊ + 1 ≤ prefixLength b r)
    (F : BoundedContinuousFunction (PairSpace a) ℝ) :
    (∫ T in treePrefix (prefixLength b r) ⁻¹' goodWords (prefixLength b r),
      F (treePairPath B r a T) ∂(zetaATreeLaw μ A n).toMeasure) =
      ∫ z, F (restrictPair hab z.1) * pathWeight μ A B n r b z
        ∂((tailTreeLaw μ r).map (augmentedMap A B n r b)).toMeasure := by
  have hm := congrArg (fun M : Measure (PairSpace a) => ∫ z, F z ∂M)
    (surviving_pair_eq_map_withDensity μ hc hne A B hn hn0 hB hab hmr hroom)
  have hout : Measurable (fun z : PairSpace b × ℝ => restrictPair hab z.1) :=
    (measurable_restrictPair hab).comp measurable_fst
  rw [integral_map (measurable_treePairPath B r a).aemeasurable F.continuous.aestronglyMeasurable,
    integral_map hout.aemeasurable F.continuous.aestronglyMeasurable] at hm
  rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun z => ENNReal.ofReal (pathWeight μ A B n r b z))
      (g := fun z => F (restrictPair hab z.1))
      (ENNReal.measurable_ofReal.comp (measurable_pathWeight μ A B n r b))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hm
  convert hm using 1
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (pathWeight_nonneg μ A B n r b z), smul_eq_mul, mul_comm]

end TreePathMeasure

namespace TreePathMass

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.TailPair BGW.Skorokhod
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePrefixMeasure
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeSurvival
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeAugmented
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeClocks
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePathDensity
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePathMeasure
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePathLimit
open scoped ENNReal NNReal Topology Classical

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

theorem lintegral_pathWeight_eq_mass (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (B : ℕ → ℝ) {n r : ℕ} (hn : ZetaAAdmissible μ A n)
    (hn0 : 0 < n) (hB : B r ≠ 0) (b : ℝ≥0) (hm0 : 0 < prefixLength b r)
    (hmr : prefixLength b r < r) :
    (∫⁻ z, ENNReal.ofReal (pathWeight μ A B n r b z)
      ∂((tailTreeLaw μ r).map (augmentedMap A B n r b)).toMeasure) =
      (zetaATreeLaw μ A n).toMeasure
        (treePrefix (prefixLength b r) ⁻¹' goodWords (prefixLength b r)) := by
  have he := surviving_pair_eq_map_withDensity μ hc hne A B hn hn0 hB (a := 0) (b := b)
    (show (0 : ℝ≥0) ≤ b from zero_le) hmr (by simpa only [NNReal.coe_zero, zero_mul, Nat.floor_zero,
      zero_add] using (show 1 ≤ prefixLength b r by omega))
  have hm := congrArg (fun M : Measure (PairSpace 0) => M univ) he
  have hout : Measurable (fun z : PairSpace b × ℝ => restrictPair (show (0 : ℝ≥0) ≤ b from zero_le)
    z.1) :=
    (measurable_restrictPair _).comp measurable_fst
  rw [Measure.map_apply (measurable_treePairPath B r 0) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.map_apply hout MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
  exact hm.symm

theorem integrable_pathWeight (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (B : ℕ → ℝ) {n r : ℕ} (hn : ZetaAAdmissible μ A n)
    (hn0 : 0 < n) (hB : B r ≠ 0) (b : ℝ≥0) (hm0 : 0 < prefixLength b r)
    (hmr : prefixLength b r < r) :
    Integrable (pathWeight μ A B n r b)
      ((tailTreeLaw μ r).map (augmentedMap A B n r b)).toMeasure := by
  apply (lintegral_ofReal_ne_top_iff_integrable (measurable_pathWeight μ A B n r
    b).aestronglyMeasurable
    (ae_of_all _ (pathWeight_nonneg μ A B n r b))).mp
  rw [lintegral_pathWeight_eq_mass μ hc hne A B hn hn0 hB b hm0 hmr]
  exact measure_ne_top _ _

theorem integral_pathWeight_eq_mass (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (B : ℕ → ℝ) {n r : ℕ} (hn : ZetaAAdmissible μ A n)
    (hn0 : 0 < n) (hB : B r ≠ 0) (b : ℝ≥0) (hm0 : 0 < prefixLength b r)
    (hmr : prefixLength b r < r) :
    (∫ z, pathWeight μ A B n r b z
      ∂((tailTreeLaw μ r).map (augmentedMap A B n r b)).toMeasure) =
      (zetaATreeLaw μ A n).toMeasure.real
        (treePrefix (prefixLength b r) ⁻¹' goodWords (prefixLength b r)) := by
  have hm := congrArg ENNReal.toReal (lintegral_pathWeight_eq_mass μ hc hne A B hn hn0 hB b hm0 hmr)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pathWeight μ hc hne A B hn hn0 hB b hm0 hmr)
    (ae_of_all _ (pathWeight_nonneg μ A B n r b)),
    ENNReal.toReal_ofReal (integral_nonneg (pathWeight_nonneg μ A B n r b))] at hm
  exact hm

/-- Suppress finitely many small clocks, where the prefix may be empty.
This changes no asymptotic statement and ensures integrability at every index. -/
noncomputable def safeWeight (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ) (n r : ℕ) (b : ℝ≥0)
    (z : PairSpace b × ℝ) : ℝ :=
  if 0 < n ∧ 0 < r ∧ 0 < prefixLength b r ∧ prefixLength b r < r then
    pathWeight μ A B n r b z else 0

theorem measurable_safeWeight (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ) (n r : ℕ) (b : ℝ≥0) :
    Measurable (safeWeight μ A B n r b) := by
  unfold safeWeight
  split_ifs
  · exact measurable_pathWeight μ A B n r b
  · exact measurable_const

theorem safeWeight_nonneg (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ) (n r : ℕ) (b : ℝ≥0)
    (z : PairSpace b × ℝ) : 0 ≤ safeWeight μ A B n r b z := by
  unfold safeWeight
  split_ifs
  · exact pathWeight_nonneg μ A B n r b z
  · rfl

theorem integrable_safeWeight {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (h : StableDomain μ θ B)
    (A : Set ℕ) {n : ℕ} (hn : ZetaAAdmissible μ A n) (b : ℝ≥0) :
    Integrable (safeWeight μ A B n (explorationIndex μ A n) b)
      (augmentedTailLaw μ A B n b).toMeasure := by
  unfold safeWeight
  split_ifs with hi
  · exact integrable_pathWeight μ h.critical h.nondegenerate A B hn hi.1
      (h.pos _ hi.2.1).ne' b hi.2.2.1 hi.2.2.2
  · exact integrable_zero _ _ _

theorem eventually_safeWeight {μ : PMF ℕ} {A : Set ℕ} (hA : μ.toMeasure A ≠ 0)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {b : ℝ≥0} (hb0 : 0 < b) (hb1 : b < 1)
    (B : ℕ → ℝ) :
    ∀ᶠ i in atTop, safeWeight μ A B (q i) (explorationIndex μ A (q i)) b =
      pathWeight μ A B (q i) (explorationIndex μ A (q i)) b := by
  have hr := (explorationIndex_atTop hA).comp hq
  have hm : Tendsto (fun i => prefixLength b (explorationIndex μ A (q i))) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp hr).const_mul_atTop hb0)
  filter_upwards [hq.eventually_ge_atTop 1, hr.eventually_ge_atTop 1, hm.eventually_ge_atTop 1]
    with i hqi hri hmi
  change 1 ≤ explorationIndex μ A (q i) at hri
  funext z
  unfold safeWeight
  rw [ite_eq_left ⟨by omega, by omega, by omega, prefixLength_lt hb1 (by omega)⟩]

theorem safeWeight_mass_tendsto {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {A : Set ℕ} (hA : μ.toMeasure A ≠ 0)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (hqadm : ∀ i, ZetaAAdmissible μ A (q i))
    {b : ℝ≥0} (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (fun i => ∫ z, safeWeight μ A B (q i) (explorationIndex μ A (q i)) b z
      ∂(augmentedTailLaw μ A B (q i) b).toMeasure) atTop (𝓝 1) := by
  have hp : 0 < (μ.toMeasure A).toReal := ENNReal.toReal_pos hA (measure_ne_top _ _)
  have hl := (prefixLength_exploration_ratio hA b).comp hq
  have hs : (b : ℝ) / (μ.toMeasure A).toReal < 1 / (μ.toMeasure A).toReal :=
    div_lt_div_of_pos_right hb1 hp
  have hmissing := missing_prefix_mass_tendsto h.critical h.nondegenerate ⟨B, h⟩ hA hq hqadm hl hs
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hmissing
  simp only [sub_zero] at ht
  apply ht.congr'
  have hr := (explorationIndex_atTop hA).comp hq
  have hm : Tendsto (fun i => prefixLength b (explorationIndex μ A (q i))) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp hr).const_mul_atTop hb0)
  filter_upwards [eventually_safeWeight hA hq hb0 hb1 B, hq.eventually_ge_atTop 1,
    hr.eventually_ge_atTop 1, hm.eventually_ge_atTop 1] with i hi hqi hri hmi
  change 1 ≤ explorationIndex μ A (q i) at hri
  rw [hi]
  dsimp only [augmentedTailLaw]
  rw [integral_pathWeight_eq_mass μ h.critical h.nondegenerate A B (hqadm i)
    (by omega) (h.pos _ (by omega)).ne' b (by omega) (prefixLength_lt hb1 (by omega))]
  have hS : MeasurableSet (treePrefix (prefixLength b (explorationIndex μ A (q i))) ⁻¹'
      goodWords (prefixLength b (explorationIndex μ A (q i)))) :=
    (measurable_treePrefix _) (Set.to_countable _).measurableSet
  have hc := probReal_add_probReal_compl (μ := (zetaATreeLaw μ A (q i)).toMeasure) hS
  simp only [Set.preimage_compl]
  linarith

end TreePathMass

namespace TreeGoodState

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.Skorokhod
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeAugmented
open scoped ENNReal NNReal Topology

theorem continuousAt_of_leftLim_eq {T : ℝ≥0} (f : D (T : ℝ) ℝ)
    (t : Set.Icc (0 : ℝ) T) (ht : Function.leftLim f t = f t) : ContinuousAt f t := by
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (isCadlag f).isRightContinuous _⟩
  change Tendsto f (𝓝[<] t) (𝓝 (f t))
  simpa only [ht] using (isCadlag f).tendsto_nhdsLT_leftLim t

theorem continuousAt_restrictPair {a b : ℝ≥0} (hab : a ≤ b) {z : PairSpace b}
    (hz : ContinuousAt z.1 ⟨a, a.coe_nonneg, hab⟩) : ContinuousAt (restrictPair hab) z := by
  apply ContinuousAt.prodMk
  · exact (Skorokhod.continuousAt_restrict a.coe_nonneg (NNReal.coe_le_coe.mpr hab) hz).comp
      continuousAt_fst
  · exact (ContinuousMap.continuous_precomp
      ⟨Set.inclusion (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hab)), continuous_inclusion
        _⟩).continuousAt.comp
        continuousAt_snd

theorem ae_tail_pair_leftLim {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ z ∂(tailExcLaw θ b).toMeasure,
      Function.leftLim z.1 ⟨a, a.coe_nonneg, hab⟩ = z.1 ⟨a, a.coe_nonneg, hab⟩ := by
  let t : Icc (0 : ℝ) b := ⟨a, a.coe_nonneg, hab⟩
  change ∀ᵐ z ∂((tailExcursionLaw θ).toMeasure.map (excursionPair θ b)), _
  apply (ae_map_iff (measurable_excursionPair θ b).aemeasurable
    (measurableSet_eq_fun ((measurable_leftLim_eval t).comp measurable_fst)
      ((measurable_eval t).comp measurable_fst))).mpr
  rw [coe_tailExcursionLaw hθ, tailExcursionMeasure]
  apply Measure.ae_smul_measure
  have hh := ae_restrict_of_ae (s := {e : Excursion | (1 : ℝ) < (e.lifetime : ℝ)})
    (N_noFixedJump hθ a ha)
  filter_upwards [hh] with e he
  change Function.leftLim (excursionRestrict b e) t = excursionRestrict b e t
  rw [leftLim_excursionRestrict b a ha hab]
  exact he

def goodState {a b : ℝ≥0} (hab : a ≤ b) : Set (PairSpace b × ℝ) :=
  {z | Function.leftLim z.1.1 ⟨b, b.coe_nonneg, le_rfl⟩ = z.1.1 ⟨b, b.coe_nonneg, le_rfl⟩ ∧
    0 < DiscreteBridge.endValue b z.1.1 ∧ z.2 = b ∧
    Function.leftLim z.1.1 ⟨a, a.coe_nonneg, hab⟩ = z.1.1 ⟨a, a.coe_nonneg, hab⟩}

theorem measurableSet_goodState {a b : ℝ≥0} (hab : a ≤ b) : MeasurableSet (goodState hab) := by
  have hf : Measurable (fun z : PairSpace b × ℝ => z.1.1) := measurable_fst.comp measurable_fst
  exact (measurableSet_eq_fun ((measurable_leftLim_eval _).comp hf) ((measurable_eval _).comp
    hf)).inter
    ((measurableSet_lt measurable_const ((measurable_eval _).comp hf)).inter
      ((measurableSet_eq_fun measurable_snd measurable_const).inter
        (measurableSet_eq_fun ((measurable_leftLim_eval _).comp hf) ((measurable_eval _).comp hf))))

theorem ae_goodState {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {a b : ℝ≥0}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ∈ Ioo (0 : ℝ≥0) 1) :
    ∀ᵐ z ∂(augmentedTailLimit θ b).toMeasure, z ∈ goodState hab := by
  have hfst : (tailExcLaw θ b).toMeasure.map Prod.fst = (PathTail.tailPrefixLimit θ b).toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (tailExcLaw_map_fst θ b)
  have hpos : ∀ᵐ z ∂(tailExcLaw θ b).toMeasure, 0 < DiscreteBridge.endValue b z.1 := by
    have hh := (ExactPrefix.ae_tailPrefix_continuousAt_pos hθ b hb).mono fun _ h => h.2
    rw [← hfst] at hh
    exact ae_of_ae_map measurable_fst.aemeasurable hh
  change ∀ᵐ z ∂((tailExcLaw θ b).toMeasure.map (fun z => (z, (b : ℝ)))), z ∈ goodState hab
  apply (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable (measurableSet_goodState
    hab)).mpr
  filter_upwards [ae_tail_pair_leftLim hθ hb.1 le_rfl, hpos, ae_tail_pair_leftLim hθ ha hab]
    with z hz hp hza
  exact ⟨hz, hp, rfl, hza⟩

end TreeGoodState


end BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux
