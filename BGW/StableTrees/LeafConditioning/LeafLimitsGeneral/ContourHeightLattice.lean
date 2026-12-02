/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.Attraction.TransformConvergence
import BGW.StableTrees.ExactContourBasic
import BGW.StableTrees.ExactContourGlobal
public import BGW.StableTrees.LeafConditioning.ClassicalLimits.Cited
import BGW.StableTrees.LeafConditioning.ClassicalLimits.Perturbation
import BGW.StableTrees.LeafConditioning.ClassicalLimits.WalkClock
import BGW.StableTrees.LeafConditioning.Coding.Defs
import BGW.StableTrees.LeafConditioning.ContourTransport
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransport
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeMirror
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkCyclic
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeSize
import BGW.StableTrees.LeafConditioning.Coding.Norming
import BGW.StableTrees.LeafConditioning.Conditioning.Clock
import BGW.StableTrees.LeafConditioning.Conditioning.Defs
import BGW.StableTrees.LeafConditioning.LeafConcentration.Defs
public import BGW.StableTrees.LeafConditioning.LeafLimits.AbsPair
public import BGW.StableTrees.LeafConditioning.LeafLimits.Defs
public import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatio
import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.AbsPairLattice
import BGW.StableTrees.LeafConditioning.LeafMass.Defs
import BGW.StableTrees.LeafConditioning.LocalEstimates.NormRatios
import BGW.StableTrees.LeafConditioning.Vervaat.Discrete
import BGW.StableTrees.NonmonotoneNorming
import BGW.StableTrees.RealAttractionBounds
public import BGW.StableTrees.RealAttractionInteger
import BGW.StableTrees.UnitExcursionDensity
import BGW.Skorokhod.OptionalGaps
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LeafLimitsGeneral/ContourHeightLattice.lean`.

# Lattice contour/height propagation

Copied and adapted from `LeafLimits.ContourHeight`, using lattice Lemma 5.8.

Theorems 5.9(i) and 5.9(ii), without `hnl`. The local joint walk/height limit
uses Lemma 5.8 on a strictly larger horizon and Lemma 5.7. At random tree size, compact
height sets give the local contour comparison. Leaf-conditioned mirror invariance, reflection
at the true contour duration, and zero padding give terminal control;
`Skorokhod.tendsto_continuous_of_tendsto_restrict_of_oscillation` then gives the
whole-interval contour limit. The global contour/height comparison gives the diagonal limit.
An equivalent monotone stable norming supplies the discrete estimates, and a scalar Slutsky
argument transfers the result to every admissible norming.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.ContourHeightLattice


open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.LeafConditioning.StableAnalysis
open BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning.LeafLimits.AbsPair
open BGW.StableTrees.ExactContour
open Set
open BGW.StableTrees.LeafConditioning.LeafLimits
open scoped ENNReal NNReal Topology

private theorem cond_real_le_of_inter_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L E F : Set Ω} (hL : MeasurableSet L) (h : L ∩ E ⊆ F) :
    (P[|L]).real E ≤ (P[|L]).real F := by
  have hm : P (L ∩ E) ≤ P (L ∩ F) := measure_mono (Set.subset_inter Set.inter_subset_left h)
  have hle : P[|L] E ≤ P[|L] F := by
    rw [cond_apply hL, cond_apply hL]
    gcongr
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle

/-- Lemma 5.6(ii) at the moving leaf fraction `b μ₀ r_n/n`. -/
private theorem tendsto_leafClock_div_leaf {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).toMeasure.real
      {τ | ε < |(treeLeafClock τ (b * (μ 0).toReal * rGreatest μ (q k)) : ℝ) /
        q k - b / (μ 0).toReal|}) atTop (𝓝 0) := by
  obtain ⟨hp, hp1⟩ := LocalEstimates.NormRatios.mu0_bounds hc hne
  let c := fun k => b * (μ 0).toReal * (rGreatest μ (q k) : ℝ) / q k
  have hct : Tendsto c atTop (𝓝 b) := by
    have ht := ((tendsto_rGreatest_div_leaf hp hp1).comp hqtop).const_mul
      (b * (μ 0).toReal)
    have hv : b * (μ 0).toReal * (1 / (μ 0).toReal) = b := by field_simp
    rw [hv] at ht
    exact ht.congr fun k => by dsimp only [c, Function.comp_apply]; ring
  let δ := min b (1 - b) / 8
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos (lt_min hb.1 (sub_pos.mpr hb.2)) (by norm_num)
  have hδα : δ < min (b / 2) ((1 - b) / 2) := by
    have h1 := min_le_left b (1 - b)
    have h2 := min_le_right b (1 - b)
    dsimp [δ]
    exact lt_min (by linarith [hb.1]) (by linarith [hb.2])
  have hbad :=
    (Conditioning.Clock.tendsto_clockDev_cond_leafCount_general hc hne hDA hb hδα).comp hqtop
  have hcin : ∀ᶠ k in atTop, c k ∈ Set.Ioo (b - δ) (b + δ) :=
    hct.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hsmall : Tendsto (fun k => (q k : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.comp hqtop)
  have hR : Tendsto (fun k => (q k : ℝ) ^ (-(1 / 4 : ℝ)) +
      |c k / (μ 0).toReal - b / (μ 0).toReal|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, add_zero] using
      hsmall.add (((hct.div_const (μ 0).toReal).sub_const (b / (μ 0).toReal)).abs)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbad
  filter_upwards [hcin, hR.eventually (gt_mem_nhds hε), hqtop.eventually_ge_atTop 1]
    with k hck hRk hqk
  simp only [Function.comp_apply]
  rw [coe_leafTreeLaw (hq k)]
  apply cond_real_le_of_inter_subset (Vervaat.Discrete.measurableSet_leafCountEvent (q k))
  rintro τ ⟨⟨t, rfl, _⟩, hE⟩
  refine ⟨t, rfl, c k, hck, ?_⟩
  by_contra hcd
  have hbound : |((treeLeafTime t ⌊c k * q k⌋₊).toNat : ℝ) / q k -
      c k / (μ 0).toReal| ≤ (q k : ℝ) ^ (-(1 / 4 : ℝ)) := by
    exact le_of_not_gt (not_or.mp hcd).2
  have hnR : (q k : ℝ) ≠ 0 := by exact_mod_cast (by omega : q k ≠ 0)
  have harg : c k * q k = b * (μ 0).toReal * rGreatest μ (q k) := by
    dsimp [c]
    field_simp [hnR]
  change ε < |(treeLeafClock t.toLocallyFinite
    (b * (μ 0).toReal * rGreatest μ (q k)) : ℝ) / q k - b / (μ 0).toReal| at hE
  simp only [treeLeafClock, toPlaneTree_toLocallyFinite, ← harg] at hE
  have hab := abs_sub_le (((treeLeafTime t ⌊c k * q k⌋₊).toNat : ℝ) / q k)
    (c k / (μ 0).toReal) (b / (μ 0).toReal)
  linarith

private theorem probability_continuous_pair {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {X Y : ∀ n, Ω n → ℝ} {c d : ℝ}
    (hX : ∀ ε > 0, Tendsto
      (fun n => (P n).toMeasure.real {ω | ε < dist (X n ω) c}) atTop (𝓝 0))
    (hY : ∀ ε > 0, Tendsto
      (fun n => (P n).toMeasure.real {ω | ε < dist (Y n ω) d}) atTop (𝓝 0))
    {G : ℝ × ℝ → ℝ} (hG : ContinuousAt G (c, d)) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist (G (X n ω, Y n ω)) (G (c, d))}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hG ε hε
  have hlim := (hX (δ / 2) (half_pos hδ)).add (hY (δ / 2) (half_pos hδ))
  simp only [zero_add] at hlim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim
  apply (measureReal_mono (s₂ := {ω | δ / 2 < dist (X n ω) c} ∪
    {ω | δ / 2 < dist (Y n ω) d}) ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra hout
  have hx : dist (X n ω) c ≤ δ / 2 := le_of_not_gt (fun h => hout (Or.inl h))
  have hy : dist (Y n ω) d ≤ δ / 2 := le_of_not_gt (fun h => hout (Or.inr h))
  have hp : dist (X n ω, Y n ω) (c, d) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (hx.trans_lt (half_lt_self hδ)) (hy.trans_lt (half_lt_self hδ))
  exact (not_lt_of_ge (hclose hp).le) hω

private theorem probability_const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {x : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto x atTop (𝓝 c)) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real {_ω | ε < dist (x n) c})
      atTop (𝓝 0) := by
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_iff_dist_tendsto_zero.mp hx).eventually (gt_mem_nhds hε)] with n hn
  simp [not_lt_of_gt hn]

private theorem probability_continuous {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (hX : ∀ ε > 0, Tendsto
      (fun n => (P n).toMeasure.real {ω | ε < dist (X n ω) c}) atTop (𝓝 0))
    {G : ℝ → ℝ} (hG : ContinuousAt G c) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist (G (X n ω)) (G c)}) atTop (𝓝 0) :=
  probability_continuous_pair P (X := X) (Y := fun _ _ => (0 : ℝ))
    (c := c) (d := 0) (G := fun p : ℝ × ℝ => G p.1) hX
    (probability_const P (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    (hG.comp continuous_fst.continuousAt)

private theorem probability_max_index {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    {m : ∀ n, Ω n → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist ((m n ω : ℝ) / q n) c}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist ((max (m n ω) 1 : ℕ) / (q n : ℝ)) c}) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun n => 1 / (q n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hqtop
  have ht := probability_continuous_pair P hm (probability_const P hsmall)
    (continuous_fst.max continuous_snd).continuousAt
  simp only [max_eq_left hc.le] at ht
  intro ε hε
  apply (ht ε hε).congr'
  filter_upwards [hqtop.eventually_ge_atTop 1] with n hn
  congr 1
  ext ω
  have hnR : (0 : ℝ) < q n := by exact_mod_cast hn
  have heq : (max (m n ω) 1 : ℕ) / (q n : ℝ) =
      max ((m n ω : ℝ) / q n) (1 / (q n : ℝ)) := by
    by_cases hm0 : m n ω = 0
    · simp [hm0]
    · have hm1 : 1 ≤ m n ω := by omega
      rw [max_eq_left hm1, max_eq_left]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm1) hnR.le
  change (ε < dist (max ((m n ω : ℝ) / q n) (1 / (q n : ℝ))) c) ↔
    (ε < dist ((max (m n ω) 1 : ℕ) / (q n : ℝ)) c)
  rw [heq]


private theorem probability_index_ratio {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {q r : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    {m : ∀ n, Ω n → ℕ} {c : ℝ} (hc : 0 < c)
    (hr : Tendsto (fun n => (r n : ℝ) / q n) atTop (𝓝 c))
    (hm : ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist ((m n ω : ℝ) / q n) c}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist ((m n ω : ℝ) / r n) 1}) atTop (𝓝 0) := by
  have ht := probability_continuous_pair P
    (G := fun p : ℝ × ℝ => p.1 / p.2) hm (probability_const P hr)
    (continuous_fst.continuousAt.div continuous_snd.continuousAt hc.ne')
  simp only [div_self hc.ne'] at ht
  intro ε hε
  apply (ht ε hε).congr'
  filter_upwards [hqtop.eventually (eventually_ne_atTop (0 : ℕ))] with n hn
  congr 1
  ext ω
  change (ε < dist (((m n ω : ℝ) / q n) / ((r n : ℝ) / q n)) 1) ↔
    (ε < dist ((m n ω : ℝ) / r n) 1)
  rw [div_div_div_cancel_right₀ (show (q n : ℝ) ≠ 0 by exact_mod_cast hn)]

private theorem probability_norming_ratio {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, ProbabilityMeasure (Ω n)) {ν : ProbabilityMeasure ℝ} {θ : ℝ}
    {B : ℕ → ℝ}
    (hB : IsRealStableAttracted ν θ B) {r : ℕ → ℕ} (hrtop : Tendsto r atTop atTop)
    {m : ∀ n, Ω n → ℕ}
    (hm : ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist ((m n ω : ℝ) / r n) 1}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => (P n).toMeasure.real
      {ω | ε < dist (B (m n ω) / B (r n)) 1}) atTop (𝓝 0) := by
  intro ε hε
  have hp : ContinuousAt (fun x : ℝ => x ^ (1 / θ)) 1 :=
    Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
  obtain ⟨η, hη, hpη⟩ := Metric.continuousAt_iff.mp hp (ε / 2) (half_pos hε)
  let δ := min (η / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hη) (by norm_num)
  have hδη : δ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨N, hN⟩ := hB.uniform_ratio (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 2) (ε / 2) (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (hm δ hδ)
  filter_upwards [hrtop.eventually_ge_atTop N, hrtop.eventually_ge_atTop 1] with n hn hn1
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  by_contra hnot
  have hrat : |(m n ω : ℝ) / r n - 1| ≤ δ := by
    simpa only [Real.dist_eq] using le_of_not_gt hnot
  have hrpos : (0 : ℝ) < r n := by exact_mod_cast hn1
  have hbds := abs_le.mp hrat
  have hlo : (1 / 2 : ℝ) * r n ≤ m n ω :=
    (le_div_iff₀ hrpos).mp (by linarith [hbds.1])
  have hhi : (m n ω : ℝ) ≤ 2 * r n :=
    (div_le_iff₀ hrpos).mp (by linarith [hbds.2])
  have happrox := hN (r n) hn (m n ω) hlo hhi
  have hpclose : |((m n ω : ℝ) / r n) ^ (1 / θ) - 1| < ε / 2 := by
    have hdist : dist ((m n ω : ℝ) / r n) 1 < η := by
      rw [Real.dist_eq]
      exact hrat.trans_lt hδη
    simpa only [Real.dist_eq, Real.one_rpow] using hpη hdist
  have htri := abs_sub_le (B (m n ω) / B (r n))
    (((m n ω : ℝ) / r n) ^ (1 / θ)) 1
  change ε < dist (B (m n ω) / B (r n)) 1 at hω
  rw [Real.dist_eq] at hω
  linarith


private noncomputable def clockScale (p : ℝ) (r : ℕ) (b : ℝ≥0) (hb : 0 < (b : ℝ))
    (τ : LocallyFinite.Tree) : Set.Ioi (0 : ℝ) :=
  ⟨(b : ℝ) * (max (treeSize τ) 1 : ℕ) /
      (max (treeLeafClock τ ((b : ℝ) * p * r)) 1 : ℕ),
    div_pos (mul_pos hb (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)))
      (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))⟩

private theorem measurable_clockScale (p : ℝ) (r : ℕ) (b : ℝ≥0) (hb : 0 < (b : ℝ)) :
    Measurable (fun τ => (clockScale p r b hb τ : ℝ)) := by
  exact (measurable_const.mul
    ((measurable_from_nat (f := fun z : ℕ => ((max z 1 : ℕ) : ℝ))).comp
      measurable_treeSize)).div
    ((measurable_from_nat (f := fun z : ℕ => ((max z 1 : ℕ) : ℝ))).comp
      (measurable_treeLeafClock _))

private theorem scale_absPair_eq_sizePair (p : ℝ) (B : ℕ → ℝ) {r : ℕ}
    (hr : 0 < r) (hBr : B r ≠ 0) (a b : ℝ≥0) (hb : 0 < (b : ℝ))
    (τ : LocallyFinite.Tree) (hm : 0 < treeLeafClock τ ((b : ℝ) * p * r))
    (hz : 0 < treeSize τ) (S : Set.Ioi (0 : ℝ))
    (hS : (S : ℝ) = b * treeSize τ / treeLeafClock τ ((b : ℝ) * p * r))
    (hSa : (S : ℝ) * a ≤ b) :
    (Skorokhod.timeSpaceScale (a : ℝ) b.coe_nonneg
        ((absPair p B r b hb τ).1, B r / B (treeSize τ), S),
      Skorokhod.timeSpaceScaleC (a : ℝ) b.coe_nonneg
        ((absPair p B r b hb τ).2, (B (treeSize τ) / B r) * (r / (treeSize τ : ℝ)), S)) =
      GeneralAFunctional.sizePair B a τ := by
  let m := treeLeafClock τ ((b : ℝ) * p * r)
  let z := treeSize τ
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hzR : (z : ℝ) ≠ 0 := by exact_mod_cast hz.ne'
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have htime (u : Set.Icc (0 : ℝ) a) : (S : ℝ) * u ≤ b :=
    (mul_le_mul_of_nonneg_left u.2.2 S.2.le).trans hSa
  have harg (u : Set.Icc (0 : ℝ) a) :
      (m : ℝ) * (1 / (b : ℝ) * ((S : ℝ) * u)) = (z : ℝ) * u := by
    rw [hS]
    dsimp only [m, z] at hmR ⊢
    field_simp [hmR, hb.ne']
  apply Prod.ext
  · apply Skorokhod.ext
    intro u
    have hin : 1 / (b : ℝ) * ((S : ℝ) * u) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hb]
      exact htime u
    change B r / B z * (1 *
      (BGW.Probability.RealWalk.partialSum (PathTail.treeIncrementSeq τ)
        ⌊(m : ℝ) * min (1 / (b : ℝ) * min ((S : ℝ) * u) b) 1⌋₊ / B r)) =
      BGW.Probability.RealWalk.partialSum (PathTail.treeIncrementSeq τ)
        ⌊(z : ℝ) * u⌋₊ / B z
    rw [min_eq_left (htime u), min_eq_left hin, harg u, one_mul]
    exact div_mul_div_cancel₀' hBr _ _
  · apply ContinuousMap.ext
    intro u
    change (B z / B r * (r / (z : ℝ))) *
        (B r / r * TailPair.treeHeightLin τ ((m : ℝ) * min ((S : ℝ) * u) b / b)) =
      TailPair.treeHeightPath B z a τ u
    rw [min_eq_left (htime u)]
    have harg' : (m : ℝ) * ((S : ℝ) * u) / b = (z : ℝ) * u := by
      calc
        _ = (m : ℝ) * (1 / (b : ℝ) * ((S : ℝ) * u)) := by ring
        _ = _ := harg u
    rw [harg']
    simp only [TailPair.treeHeightPath, dite_eq_left (TailPair.continuous_treeHeightLin τ),
      ContinuousMap.coe_mk]
    field_simp [hBr, hrR, hzR]


private theorem probability_clockScale {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {b : ℝ≥0} (hb : b ∈ Set.Ioo (0 : ℝ≥0) 1)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    ∀ ε > 0, Tendsto (fun k => (leafTreeLaw μ (q k)).toMeasure.real
      {τ | ε < dist (clockScale (μ 0).toReal (rGreatest μ (q k)) b
        (NNReal.coe_pos.mpr hb.1) τ : ℝ) 1}) atTop (𝓝 0) := by
  let P := fun k => leafTreeLaw μ (q k)
  obtain ⟨hp, _⟩ := LocalEstimates.NormRatios.mu0_bounds hc hne
  have hb0 : (0 : ℝ) < b := NNReal.coe_pos.mpr hb.1
  have hb1 : (b : ℝ) < 1 := NNReal.coe_lt_coe.mpr hb.2
  have hsize : ∀ ε > 0, Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < dist ((treeSize τ : ℝ) / q k) (1 / (μ 0).toReal)}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [Real.dist_eq] using
      _root_.BGW.StableTrees.LeafConditioning.tendsto_treeSize_div_leaf hc hne hDA
      hqtop hq hε
  have hclock : ∀ ε > 0, Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < dist ((treeLeafClock τ ((b : ℝ) * (μ 0).toReal * rGreatest μ (q k)) : ℝ) /
        q k) ((b : ℝ) / (μ 0).toReal)}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [Real.dist_eq] using tendsto_leafClock_div_leaf hc hne hDA
      ⟨hb0, hb1⟩ hqtop hq hε
  have hmaxsize := probability_max_index P hqtop (one_div_pos.mpr hp) hsize
  have hmaxclock := probability_max_index P hqtop (div_pos hb0 hp) hclock
  have ht := probability_continuous_pair P (G := fun p : ℝ × ℝ => (b : ℝ) * p.1 / p.2)
    hmaxsize hmaxclock
    ((continuous_const.mul continuous_fst).continuousAt.div continuous_snd.continuousAt
      (div_pos hb0 hp).ne')
  have hv : (b : ℝ) * (1 / (μ 0).toReal) / ((b : ℝ) / (μ 0).toReal) = 1 := by
    field_simp [hb0.ne', hp.ne']
  rw [hv] at ht
  intro ε hε
  apply (ht ε hε).congr'
  filter_upwards [hqtop.eventually (eventually_ne_atTop (0 : ℕ))] with k hk
  congr 1
  ext τ
  have hkR : (q k : ℝ) ≠ 0 := by exact_mod_cast hk
  have heq : (b : ℝ) * ((max (treeSize τ) 1 : ℕ) / (q k : ℝ)) /
        ((max (treeLeafClock τ ((b : ℝ) * (μ 0).toReal * rGreatest μ (q k))) 1 : ℕ) /
          (q k : ℝ)) =
      (clockScale (μ 0).toReal (rGreatest μ (q k)) b hb0 τ : ℝ) := by
    rw [← mul_div_assoc, div_div_div_cancel_right₀ hkR]
    rfl
  change (ε < dist (_ : ℝ) 1) ↔ (ε < dist (_ : ℝ) 1)
  rw [heq]

private theorem ae_continuousAt_exc_prefix {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∀ᵐ z ∂((excLaw θ).map (restrictPair hb.le)).toMeasure,
      ContinuousAt (z.1 : Set.Icc (0 : ℝ) b → ℝ)
        ⟨(a : ℝ), a.coe_nonneg, NNReal.coe_le_coe.mpr hab⟩ := by
  let t : Set.Icc (0 : ℝ) b := ⟨a, a.coe_nonneg, NNReal.coe_le_coe.mpr hab⟩
  have hleft : ∀ᵐ z ∂((excLaw θ).map (restrictPair hb.le)).toMeasure,
      Function.leftLim (z.1 : Set.Icc (0 : ℝ) b → ℝ) t = z.1 t := by
    change ∀ᵐ z ∂(((unitExcursionLaw θ : Measure Excursion).map (excursionPair θ 1)).map
      (restrictPair hb.le)), _
    rw [Measure.map_map (measurable_restrictPair hb.le) (measurable_excursionPair θ 1)]
    apply (ae_map_iff ((measurable_restrictPair hb.le).comp
      (measurable_excursionPair θ 1)).aemeasurable
      (measurableSet_eq_fun ((Skorokhod.measurable_leftLim_eval t).comp measurable_fst)
        ((Skorokhod.measurable_eval t).comp measurable_fst))).mpr
    filter_upwards [levyExcLaw_noFixedJump hθ a ⟨ha, hab.trans_lt hb⟩] with e he
    change Function.leftLim (excursionRestrict b e) t = excursionRestrict b e t
    rw [leftLim_excursionRestrict b a ha hab e]
    exact he
  filter_upwards [hleft] with z hz
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (Skorokhod.isCadlag z.1).isRightContinuous _⟩
  change Tendsto z.1 (𝓝[<] t) (𝓝 (z.1 t))
  simpa only [hz] using (Skorokhod.isCadlag z.1).tendsto_nhdsLT_leftLim t


/-- Joint local walk/height convergence. The buffer `a < b < 1` is essential for Lemma 5.7. -/
private theorem tendsto_sizePair {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {a : ℝ≥0} (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (GeneralAFunctional.sizePair B a)) atTop
      (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
  change 0 < a ∧ a < 1 at ha
  let b : ℝ≥0 := (a + 1) / 2
  have hab : a < b := by
    change (a : ℝ) < (b : ℝ)
    dsimp [b]
    linarith [show (a : ℝ) < 1 from ha.2]
  have hb : b ∈ Set.Ioo (0 : ℝ≥0) 1 := by
    refine ⟨ha.1.trans hab, ?_⟩
    change (b : ℝ) < 1
    dsimp [b]
    linarith [show (a : ℝ) < 1 from ha.2]
  have ha0 : (0 : ℝ) < a := NNReal.coe_pos.mpr ha.1
  have hb0 : (0 : ℝ) < b := NNReal.coe_pos.mpr hb.1
  have habR : (a : ℝ) < b := NNReal.coe_lt_coe.mpr hab
  have hDA := (Coding.Norming.stableDomain_of_isRealStableAttracted hc hne hB).1
  obtain ⟨hp, hp1⟩ := LocalEstimates.NormRatios.mu0_bounds hc hne
  let P := fun k => leafTreeLaw μ (q k)
  let r := fun k => rGreatest μ (q k)
  let Z := fun k => absPair (μ 0).toReal B (r k) b hb0
  let K := fun k τ => (B (r k) / B (treeSize τ),
    B (treeSize τ) / B (r k) * ((r k : ℝ) / treeSize τ))
  let S := fun k => clockScale (μ 0).toReal (r k) b hb0
  let G := fun k τ =>
    (Skorokhod.timeSpaceScale (a : ℝ) b.coe_nonneg ((Z k τ).1, (K k τ).1, S k τ),
      Skorokhod.timeSpaceScaleC (a : ℝ) b.coe_nonneg ((Z k τ).2, (K k τ).2, S k τ))
  have hrtop : Tendsto r atTop atTop := (tendsto_rGreatest hp hp1).comp hqtop
  have hrdet : Tendsto (fun k => (r k : ℝ) / q k) atTop (𝓝 (1 / (μ 0).toReal)) :=
    (tendsto_rGreatest_div_leaf hp hp1).comp hqtop
  have hsize : ∀ ε > 0, Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < dist ((treeSize τ : ℝ) / q k) (1 / (μ 0).toReal)}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [Real.dist_eq] using
      _root_.BGW.StableTrees.LeafConditioning.tendsto_treeSize_div_leaf hc hne hDA
      hqtop hq hε
  have hratio := probability_index_ratio P hqtop (one_div_pos.mpr hp) hrdet hsize
  have hBN := probability_norming_ratio P hB hrtop hratio
  have hK₁ := probability_continuous P (G := fun x : ℝ => 1 / x) hBN
    (continuousAt_const.div continuousAt_id one_ne_zero)
  simp only [one_div_div, div_one] at hK₁
  have hRinv := probability_continuous P (G := fun x : ℝ => 1 / x) hratio
    (continuousAt_const.div continuousAt_id one_ne_zero)
  simp only [one_div_div, div_one] at hRinv
  have hK₂ := probability_continuous_pair P (G := fun p : ℝ × ℝ => p.1 * p.2) hBN hRinv
    (continuous_fst.mul continuous_snd).continuousAt
  simp only [one_mul] at hK₂
  have hKerr : ∀ ε > 0, Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < dist (K k τ) 1}) atTop (𝓝 0) := by
    intro ε hε
    have hlim := (hK₁ ε hε).add (hK₂ ε hε)
    simp only [zero_add] at hlim
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) hlim
    have heq : {τ | ε < dist (K k τ) 1} =
        {τ | ε < dist (B (r k) / B (treeSize τ)) 1} ∪
          {τ | ε < dist (B (treeSize τ) / B (r k) * ((r k : ℝ) / treeSize τ)) 1} := by
      ext τ
      change ε < max _ _ ↔ (_ ∨ _)
      exact lt_max_iff
    rw [heq]
    exact measureReal_union_le _ _
  have hSerr := probability_clockScale hc hne hDA hb hqtop hq
  have hZm : ∀ k, Measurable (Z k) := fun k => measurable_absPair _ _ _ _ _
  have hBz : Measurable (fun τ => B (treeSize τ)) :=
    (measurable_from_nat (f := B)).comp measurable_treeSize
  have hzr : Measurable (fun τ => (treeSize τ : ℝ)) :=
    (measurable_from_nat (f := fun z : ℕ => (z : ℝ))).comp measurable_treeSize
  have hKm : ∀ k, Measurable (K k) := fun k =>
    (measurable_const.div hBz).prodMk ((hBz.div measurable_const).mul (measurable_const.div hzr))
  have hSm : ∀ k, Measurable (fun τ => (S k τ : ℝ)) := fun k => measurable_clockScale _ _ _ _
  have hGm : ∀ k, Measurable (G k) := fun k =>
    ((measurable_timeSpaceScale (a : ℝ) b.coe_nonneg).comp
      ((hZm k).fst.prodMk ((hKm k).fst.prodMk (hSm k).subtype_mk))).prodMk
    ((measurable_timeSpaceScaleC (a : ℝ) b.coe_nonneg).comp
      ((hZm k).snd.prodMk ((hKm k).snd.prodMk (hSm k).subtype_mk)))
  have hlim := ClassicalLimits.Perturbation.tendsto_map_timeSpaceScale_pair_of_scales_tendsto_one
    ha.1 hab P Z K S hZm hKm hSm
    ((excLaw θ).map (restrictPair hb.2.le))
    (AbsPairLattice.tendsto_leafTreeLaw_absPair
      hc hne hB hb hqtop hq)
    (ae_continuousAt_exc_prefix hB.index_mem ha.1 hab.le hb.2) hKerr hSerr
  have hlimlaw : ((excLaw θ).map (restrictPair hb.2.le)).map (restrictPair hab.le) =
      (excLaw θ).map (restrictPair ha.2.le) := by
    apply Subtype.ext
    change ((excLaw θ).toMeasure.map (restrictPair hb.2.le)).map (restrictPair hab.le) =
      (excLaw θ).toMeasure.map (restrictPair ha.2.le)
    erw [Measure.map_map (measurable_restrictPair hab.le) (measurable_restrictPair hb.2.le)]
    rfl
  rw [hlimlaw] at hlim
  have herr : ∀ ε > 0, Tendsto (fun k => (P k).toMeasure.real
      {τ | ε < dist (GeneralAFunctional.sizePair B a τ) (G k τ)}) atTop (𝓝 0) := by
    intro ε hε
    let η := ((b : ℝ) - a) / (2 * a)
    have hη : 0 < η := div_pos (sub_pos.mpr habR) (mul_pos (by norm_num) ha0)
    let d := (b : ℝ) / (2 * (μ 0).toReal)
    have hd : 0 < d := div_pos hb0 (by positivity)
    have hclock : Tendsto (fun k => (P k).toMeasure.real
        {τ | d < dist ((treeLeafClock τ ((b : ℝ) * (μ 0).toReal * r k) : ℝ) / q k)
          ((b : ℝ) / (μ 0).toReal)}) atTop (𝓝 0) := by
      simpa only [Real.dist_eq] using tendsto_leafClock_div_leaf hc hne hDA
        ⟨hb0, NNReal.coe_lt_coe.mpr hb.2⟩ hqtop hq hd
    have hbad := (hSerr η hη).add hclock
    simp only [zero_add] at hbad
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbad
    filter_upwards [hqtop.eventually_ge_atTop 1, hrtop.eventually_ge_atTop 1,
      hrtop.eventually hB.pos] with k hqk hrk hbr
    have hmem : ∀ᵐ τ ∂(P k).toMeasure, τ ∈ leafCountEvent (q k) := by
      rw [coe_leafTreeLaw (hq k)]
      exact ae_cond_mem (Vervaat.Discrete.measurableSet_leafCountEvent _)
    have hsub : {τ | ε < dist (GeneralAFunctional.sizePair B a τ) (G k τ)} ≤ᵐ[(P k).toMeasure]
        ({τ | η < dist (S k τ : ℝ) 1} ∪
          {τ | d < dist ((treeLeafClock τ ((b : ℝ) * (μ 0).toReal * r k) : ℝ) / q k)
            ((b : ℝ) / (μ 0).toReal)}) := by
      filter_upwards [hmem] with τ hτ hbadτ
      by_contra hout
      have hsg : dist (S k τ : ℝ) 1 ≤ η := le_of_not_gt (fun h => hout (Or.inl h))
      have hcg : dist ((treeLeafClock τ ((b : ℝ) * (μ 0).toReal * r k) : ℝ) / q k)
          ((b : ℝ) / (μ 0).toReal) ≤ d := le_of_not_gt (fun h => hout (Or.inr h))
      have hqR : (0 : ℝ) < q k := by exact_mod_cast hqk
      have hratpos : (0 : ℝ) <
          (treeLeafClock τ ((b : ℝ) * (μ 0).toReal * r k) : ℝ) / q k := by
        rw [Real.dist_eq] at hcg
        have hh := (abs_le.mp hcg).1
        dsimp [d] at hh
        have hbd : (0 : ℝ) < b / (μ 0).toReal := div_pos hb0 hp
        have heq : (b : ℝ) / (2 * (μ 0).toReal) = (b / (μ 0).toReal) / 2 := by ring
        rw [heq] at hh
        linarith
      have hm : 0 < treeLeafClock τ ((b : ℝ) * (μ 0).toReal * r k) := by
        exact_mod_cast (div_pos_iff_of_pos_right hqR).mp hratpos
      have hz : 0 < treeSize τ := by
        obtain ⟨t, rfl, _⟩ := hτ
        rw [treeSize_toLocallyFinite]
        exact t.size_pos
      have hSeq : (S k τ : ℝ) = b * treeSize τ /
          treeLeafClock τ ((b : ℝ) * (μ 0).toReal * r k) := by
        change (b : ℝ) * (max (treeSize τ) 1 : ℕ) /
          (max (treeLeafClock τ ((b : ℝ) * (μ 0).toReal * r k)) 1 : ℕ) = _
        rw [max_eq_left (Nat.succ_le_iff.mpr hz), max_eq_left (Nat.succ_le_iff.mpr hm)]
      have hSa : (S k τ : ℝ) * a ≤ b := by
        rw [Real.dist_eq] at hsg
        have hsupper := (abs_le.mp hsg).2
        have heq : η * (a : ℝ) = ((b : ℝ) - a) / 2 := by
          dsimp [η]
          field_simp [ha0.ne']
        have hmul := mul_le_mul_of_nonneg_right
          (show (S k τ : ℝ) ≤ 1 + η by linarith) a.coe_nonneg
        nlinarith
      have hid : G k τ = GeneralAFunctional.sizePair B a τ :=
        scale_absPair_eq_sizePair (μ 0).toReal B (by omega : 0 < r k) hbr.ne'
          a b hb0 τ hm hz (S k τ) hSeq hSa
      change ε < dist (GeneralAFunctional.sizePair B a τ) (G k τ) at hbadτ
      rw [hid, dist_self] at hbadτ
      exact (not_lt.mpr hε.le) hbadτ
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
      (measureReal_union_le _ _)
  exact BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P
    (fun _ => GeneralAFunctional.measurable_sizePair B a) hGm herr hlim

/-- Theorem 5.9(ii): joint contour/height convergence on the whole unit interval,
without the aperiodicity assumption. -/
theorem tendsto_leafTreeLaw_contourHeight {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc :
    IsCritical μ)
    (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ => (codingTriple B τ).2))
      atTop (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  have hsize (N : ℕ) :
      ∀ᶠ k in atTop, ∀ᵐ τ ∂(leafTreeLaw μ (q k)).toMeasure, N ≤ treeSize τ := by
    have h := GeneralAFunctional.eventually_ae_le_treeSize (μ := μ) (A := {0}) (q := q)
      hqtop (fun k => (GeneralAFunctional.zetaAAdmissible_singleton_zero μ (q k)).mpr (hq k)) N
    simpa only [GeneralAFunctional.zetaATreeLaw_singleton_zero] using h
  have hmir (k : ℕ) :
      (leafTreeLaw μ (q k)).map ExactContour.treeMirror = leafTreeLaw μ (q k) := by
    have h := GeneralAFunctional.map_mirror_zetaATreeLaw μ {0} (q k)
    rwa [GeneralAFunctional.zetaATreeLaw_singleton_zero] at h
  exact tendsto_contourHeight_of_sizePair hc hne hB (fun k => leafTreeLaw μ (q k))
    hsize hmir (fun _ ha => tendsto_sizePair hc hne hB ha hqtop hq)

/-- Joint local walk/height convergence, retaining the coupling for Introduction (II),
without the aperiodicity assumption. -/
theorem tendsto_treePairPath_treeSize_general {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {a : ℝ≥0} (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map
      (fun τ => TailPair.treePairPath B (treeSize τ) a τ)) atTop
      (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
  exact tendsto_sizePair hc hne hB ha hqtop hq

-- Retain the original aperiodicity binder for interface compatibility.
set_option linter.unusedVariables false in
/-- Theorem 5.9(ii): joint contour/height convergence on the whole unit interval. -/
@[nolint unusedArguments]
theorem tendsto_leafTreeLaw_contourHeight_of_aperiodic {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc :
    IsCritical μ)
    (hne : μ 1 ≠ 1)
    (hap : Aperiodic μ) (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ => (codingTriple B τ).2))
      atTop (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  exact tendsto_leafTreeLaw_contourHeight hc hne hB hqtop hq

-- Retain the original aperiodicity binder for interface compatibility.
set_option linter.unusedVariables false in
/-- Joint local walk/height convergence, retaining the coupling for Introduction (II). -/
@[nolint unusedArguments]
theorem tendsto_treePairPath_treeSize {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hap : Aperiodic μ)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {a : ℝ≥0} (ha : a ∈ Set.Ioo (0 : ℝ≥0) 1)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map
      (fun τ => TailPair.treePairPath B (treeSize τ) a τ)) atTop
      (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
  exact tendsto_treePairPath_treeSize_general hc hne hB ha hqtop hq


end BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.ContourHeightLattice
