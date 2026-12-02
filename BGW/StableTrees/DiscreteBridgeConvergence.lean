/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.DiscreteBridgeRN
public import BGW.StableTrees.DiscreteBridgeLocalLimit
public import BGW.StableTrees.BridgeProjective
import BGW.StableTrees.StableProcessLaw
import BGW.Probability.SkorokhodRepresentation
import BGW.Skorokhod.PolishTightness
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import BGW.Probability.Rounding
import BGW.StableTrees.RealAttractionInteger
import BGW.StableTrees.StableProcessAttraction

/-!
# Convergence of strict prefixes of the discrete bridge

Skorokhod representation of the unconditioned FCLT and the signed lattice local
limit theorem give convergence of bounded weighted expectations. Conditioning is
handled by the prefix Radon–Nikodym identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical

namespace BGW.StableTrees.DiscreteBridge

open BGW BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees.DiscreteForest
open BGW.Probability

private theorem measurable_rounded_end (B : ℕ → ℝ) (n : ℕ) (a : ℝ≥0) :
    Measurable (fun x : D (a : ℝ) ℝ => round (endValue a x * B n)) := by
  exact measurable_round.comp ((measurable_eval _).mul_const _)

private theorem ae_prefix_lattice {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {n : ℕ} (hn : 1 ≤ n) (a : ℝ≥0) :
    ∀ᵐ x ∂(stepPathLaw (realOffspringStepLaw μ) (a : ℝ) B n : Measure (D (a : ℝ) ℝ)),
      (Scalar.latticeSpan μ : ℤ) ∣ round (endValue a x * B n) + ⌊(a : ℝ) * n⌋₊ := by
  let m := ⌊(a : ℝ) * n⌋₊
  have hlaw : ∀ᵐ z ∂walkLaw μ m, (Scalar.latticeSpan μ : ℤ) ∣ z + m := by
    apply ae_iff_of_countable.mpr
    intro z hz
    by_contra hnot
    apply hz
    apply (measureReal_eq_zero_iff).mp
    exact Scalar.walkProb_eq_zero_of_not_dvd h hnot
  have hseq : ∀ᵐ ω ∂(offspringSeqLaw μ).toMeasure,
      (Scalar.latticeSpan μ : ℤ) ∣ walk ω m + m := by
    have hh : ∀ᵐ z ∂((offspringSeqLaw μ).toMeasure.map (fun ω => walk ω m)),
        (Scalar.latticeSpan μ : ℤ) ∣ z + m := by
      rw [map_offspringSeqLaw_walk]
      exact hlaw
    exact ae_of_ae_map (measurable_walk m).aemeasurable hh
  rw [← map_forestWalkPath]
  have hm : MeasurableSet {x : D (a : ℝ) ℝ | (Scalar.latticeSpan μ : ℤ) ∣
      round (endValue a x * B n) + m} :=
    (measurable_rounded_end B n a)
      (Set.to_countable {z : ℤ | (Scalar.latticeSpan μ : ℤ) ∣ z + m}).measurableSet
  apply (ae_map_iff ((measurable_forestPairPath B n a).fst).aemeasurable hm).mpr
  filter_upwards [hseq] with ω hω
  change (Scalar.latticeSpan μ : ℤ) ∣ round (endValue a (forestWalkPath B n a ω) * B n) + m
  rw [endValue_forestWalkPath, div_mul_cancel₀ _ (h.pos n hn).ne', round_intCast]
  exact hω

/-- Shift of an integer `z` onto the residue class of `-R` modulo `d`, by at most `d`. -/
private def latticeShift (d R : ℕ) (z : ℤ) : ℤ :=
  z - (z + R) % d

private theorem dvd_latticeShift (d R : ℕ) (z : ℤ) : (d : ℤ) ∣ latticeShift d R z + R := by
  refine ⟨(z + R) / d, ?_⟩
  have h := Int.emod_add_mul_ediv (z + R) d
  unfold latticeShift
  linarith

private theorem latticeShift_of_dvd {d R : ℕ} {z : ℤ} (h : (d : ℤ) ∣ z + R) :
    latticeShift d R z = z := by
  rw [latticeShift, Int.emod_eq_zero_of_dvd h, sub_zero]

private theorem abs_latticeShift_sub_le {d : ℕ} (hd : 1 ≤ d) (R : ℕ) (z : ℤ) :
    |((latticeShift d R z : ℤ) : ℝ) - z| ≤ d := by
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have h0 := Int.emod_nonneg (z + R) hd0
  have h1 := Int.emod_lt_of_pos (z + R) (show (0 : ℤ) < d by exact_mod_cast hd)
  have heq : ((latticeShift d R z : ℤ) : ℝ) - z = -(((z + R) % d : ℤ) : ℝ) := by
    rw [latticeShift, Int.cast_sub]
    ring
  rw [heq, abs_neg, abs_of_nonneg (by exact_mod_cast h0)]
  exact_mod_cast h1.le

/-- The bridge prefix density with its remaining endpoint shifted onto the lattice of the walk.
It agrees almost surely with `bridgePathDensity` under the unconditioned prefix law, and it
converges along every convergent sequence of paths. -/
private noncomputable def latticePathDensity (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) (a : ℝ≥0)
    (x : D (a : ℝ) ℝ) : ℝ :=
  walkProb μ ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℤ)
      (latticeShift (Scalar.latticeSpan μ) (n - ⌊(a : ℝ) * n⌋₊)
        (-1 - round (endValue a x * B n))) /
    walkProb μ (n : ℤ) (-1)

private theorem measurable_latticePathDensity (μ : PMF ℕ) (B : ℕ → ℝ) (n : ℕ) (a : ℝ≥0) :
    Measurable (latticePathDensity μ B n a) :=
  ((measurable_of_countable (fun z : ℤ => walkProb μ ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℤ)
    (latticeShift (Scalar.latticeSpan μ) (n - ⌊(a : ℝ) * n⌋₊) (-1 - z)))).comp
    (measurable_rounded_end B n a)).div_const _

/-- Admissibility puts the endpoint `-1` on the lattice, so a lattice prefix endpoint leaves a
lattice remaining endpoint. -/
private theorem dvd_remaining_of_dvd {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (h : StableDomain μ θ B)
    {n : ℕ} (hn : Admissible μ n) (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1) {r : ℤ}
    (hr : (Scalar.latticeSpan μ : ℤ) ∣ r + ⌊(a : ℝ) * n⌋₊) :
    (Scalar.latticeSpan μ : ℤ) ∣ (-1 - r) + (n - ⌊(a : ℝ) * n⌋₊ : ℕ) := by
  have hdivn : (Scalar.latticeSpan μ : ℤ) ∣ (-1 : ℤ) + n := by
    by_contra hnd
    have hzero := Scalar.walkProb_eq_zero_of_not_dvd h hnd
    have hpos := walkProb_neg_one_pos hn
    rw [hzero] at hpos
    exact (lt_irrefl 0) hpos
  have hfloor : ⌊(a : ℝ) * n⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    have haR : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2.le
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) haR
  have hh := dvd_sub hdivn hr
  simpa only [Nat.cast_sub hfloor] using (show (Scalar.latticeSpan μ : ℤ) ∣
    (-1 - r) + ((n : ℤ) - ⌊(a : ℝ) * n⌋₊) by convert hh using 1; ring)

private theorem latticePathDensity_ae_eq {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {n : ℕ} (hn : Admissible μ n) (hn1 : 1 ≤ n) (a : ℝ≥0)
    (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    (fun x => ENNReal.ofReal (bridgePathDensity μ B n a x)) =ᵐ[
      (stepPathLaw (realOffspringStepLaw μ) (a : ℝ) B n : Measure (D (a : ℝ) ℝ))]
      fun x => ENNReal.ofReal (latticePathDensity μ B n a x) := by
  filter_upwards [ae_prefix_lattice h hn1 a] with x hx
  rw [latticePathDensity, latticeShift_of_dvd (dvd_remaining_of_dvd h hn a ha hx)]
  rfl

/-- Every value of the shifted density is a value of `bridgePathDensity`, at a constant path. -/
private theorem exists_latticePathDensity_eq (μ : PMF ℕ) {B : ℕ → ℝ} {n : ℕ} (hB : B n ≠ 0)
    (a : ℝ≥0) (x : D (a : ℝ) ℝ) :
    ∃ x' : D (a : ℝ) ℝ, latticePathDensity μ B n a x = bridgePathDensity μ B n a x' := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = latticeShift (Scalar.latticeSpan μ) (n - ⌊(a : ℝ) * n⌋₊)
      (-1 - round (endValue a x * B n)) := ⟨_, rfl⟩
  let c : ℝ := ((-1 - s : ℤ) : ℝ) / B n
  refine ⟨BGW.Skorokhod.ofContinuous (ContinuousMap.const _ c), ?_⟩
  have hend : endValue a (BGW.Skorokhod.ofContinuous (ContinuousMap.const _ c)) * B n =
      ((-1 - s : ℤ) : ℝ) := by
    change c * B n = _
    exact div_mul_cancel₀ _ hB
  rw [latticePathDensity, bridgePathDensity, ← hs, hend, round_intCast, sub_sub_cancel]

private theorem latticePathDensity_tendsto {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {x : ℕ → D (a : ℝ) ℝ} {y : D (a : ℝ) ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun k => latticePathDensity μ B (q k) a (x k)) atTop
      (𝓝 (bridgePrefixWeight θ (a : ℝ) a.coe_nonneg y)) := by
  let d := Scalar.latticeSpan μ
  let R : ℕ → ℕ := fun k => q k - ⌊(a : ℝ) * q k⌋₊
  let z₀ : ℕ → ℤ := fun k => -1 - round (endValue a (x k) * B (q k))
  have he := ((lipschitzWith_one_eval_right (E := ℝ) a.coe_nonneg).continuous.tendsto y).comp hx
  have hBtop := (Scalar.tendsto_atTop h).comp hqtop
  have hr := round_normalized_tendsto he hBtop
  have hz₀ : Tendsto (fun k => (z₀ k : ℝ) / B (q k)) atTop (𝓝 (-endValue a y)) := by
    have ht := (hBtop.const_div_atTop (-1 : ℝ)).sub hr
    simpa only [z₀, Function.comp_def, endValue, BGW.Probability.BridgeConvergence.endValue,
      Int.cast_sub, Int.cast_neg, Int.cast_one, sub_div, zero_sub] using ht
  have hsmall : Tendsto (fun k => ((latticeShift d (R k) (z₀ k) : ℝ) - z₀ k) / B (q k))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hBtop.const_div_atTop (d : ℝ))
    filter_upwards [hqtop.eventually (eventually_ge_atTop 1)] with k hk
    have hB := h.pos (q k) hk
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hB]
    exact div_le_div_of_nonneg_right
      (abs_latticeShift_sub_le (Scalar.latticeSpan_pos h.critical h.nondegenerate) _ _) hB.le
  have hz : Tendsto (fun k => (latticeShift d (R k) (z₀ k) : ℝ) / B (q k)) atTop
      (𝓝 (-endValue a y)) := by
    have ht := hz₀.add hsmall
    rw [add_zero] at ht
    refine ht.congr fun k => ?_
    rw [← add_div]
    congr 1
    ring
  exact bridgeRatio_tendsto h hqtop hq a ha hz
    (Eventually.of_forall fun k => dvd_latticeShift d (R k) (z₀ k))

/-- **Prefix convergence of the walk bridge**: for every `a ∈ (0,1)` the law of the walk bridge
on `[0,a]` converges to the corresponding prefix of the stable bridge. -/
theorem tendsto_restrictLaw_walkBridgeLaw {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    Tendsto (fun k => restrictLaw a ha.2.le (walkBridgeLaw μ B (q k) (hq k))) atTop
      (𝓝 (restrictLaw a ha.2.le (stableBridgeLaw θ))) := by
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha.1
  have ha1 : (a : ℝ) < 1 := by exact_mod_cast ha.2
  have hq1 (k : ℕ) : 1 ≤ q k := by
    by_contra hk
    have : q k = 0 := by omega
    have hh := hq k
    rw [this] at hh
    exact hh (by simp [LocallyFinite.sizeEvent_zero])
  let U := fun k => stepPathLaw (realOffspringStepLaw μ) 1 B (q k)
  let Q := stableProcessLaw θ 1
  have hUa (k : ℕ) : BGW.Probability.BridgeConvergence.prefixLaw (U k) a ha.2.le =
      stepPathLaw (realOffspringStepLaw μ) (a : ℝ) B (q k) := by
    apply Subtype.ext
    refine (Measure.map_map (μ := (iidLaw (realOffspringStepLaw μ) : Measure (ℕ → ℝ)))
      (measurable_restrict (show (a : ℝ) ≤ 1 by exact_mod_cast ha.2.le))
      (measurable_realStepPath 1 (q k) (B (q k)))).trans ?_
    change _ = Measure.map (realStepPath (a : ℝ) (q k) (B (q k)))
      (iidLaw (realOffspringStepLaw μ) : Measure (ℕ → ℝ))
    congr 1
  have hQa : BGW.Probability.BridgeConvergence.prefixLaw Q a ha.2.le =
      stableProcessLaw θ (a : ℝ) :=
    map_restrict_stableProcessLaw h.alpha_mem ha0 ha1.le
  refine BGW.Probability.BridgeConvergence.tendsto_prefixLaw_of_withDensity U
    (fun k => walkBridgeLaw μ B (q k) (hq k)) Q (stableBridgeLaw θ) ha
    (fun k => latticePathDensity μ B (q k) a) (bridgePrefixWeight θ (a : ℝ) a.coe_nonneg)
    ((h.tendsto_stepPathLaw one_pos).comp hqtop)
    (IsStableLevyLaw.ae_continuousAt h.alpha_mem one_pos
      (isStableLevyLaw_stableProcessLaw h.alpha_mem one_pos) _) ?_ ?_
    (fun k => measurable_latticePathDensity μ B (q k) a)
    (measurable_bridgePrefixWeight h.alpha_mem a.coe_nonneg)
    (fun hx => latticePathDensity_tendsto h hqtop hq a ha hx) ?_
  · refine Eventually.of_forall fun k => ?_
    change ((restrictLaw a ha.2.le (walkBridgeLaw μ B (q k) (hq k)) :
      ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)) = _
    rw [restrictLaw_walkBridgeLaw_eq_withDensity (hq k) (h.pos (q k) (hq1 k)).ne' a ha, hUa k]
    exact withDensity_congr_ae (latticePathDensity_ae_eq h (hq k) (hq1 k) a ha)
  · rw [hQa]
    change (stableBridgeLaw θ : Measure (D 1 ℝ)).map (BGW.Skorokhod.restrict ha1.le) = _
    rw [map_restrict_stableBridgeLaw h.alpha_mem ha0 ha1, bridgePrefixLaw]
  · obtain ⟨C, hC⟩ := bridgePathDensity_le h a ha
    refine ⟨C, ?_⟩
    filter_upwards [hqtop.eventually hC, hqtop.eventually (eventually_ge_atTop 1)]
      with k hk hk1 x
    obtain ⟨x', hx'⟩ := exists_latticePathDensity_eq μ (h.pos (q k) hk1).ne' a x
    rw [hx']
    exact hk (hq k) x'


end BGW.StableTrees.DiscreteBridge
