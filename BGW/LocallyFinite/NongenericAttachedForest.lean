/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
public import BGW.Probability.BridgeConvergence.TiltedA2
public import BGW.StableTrees.StableProcessAttraction
public import BGW.LocallyFinite.RootModified
public import BGW.Skorokhod.Postcomp
public import BGW.Skorokhod.Jump
public import BGW.Skorokhod.ReverseIncrements
public import BGW.LocallyFinite.NongenericAttachedForestAuxPath
public import BGW.LocallyFinite.StableMaxJumpCDF
import BGW.LocallyFinite.NongenericAttachedForestAuxProcess
import BGW.LocallyFinite.NongenericAttachedForestAuxEndpoint
import BGW.LocallyFinite.NongenericAttachedForestAuxProgeny
import BGW.LocallyFinite.NongenericAttachedForestAuxJump
import all BGW.LocallyFinite.NongenericLocationAuxConcentration
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import BGW.StableTrees.StableProcessBrownian
import BGW.StableTrees.StableJumpCompensationAux
import Mathlib.Probability.CDF

/-!
# Non-generic attached-forest size fluctuations

The construction fixes the selected maximum-degree vertex and its ordered attached forest.
The source is [Kortchemski2015NongenericTrees], arXiv:1205.3145, lines 289–302.

**Encodings and conventions.** Child positions are zero-based: `attachedSize t j` is the source's
`ξ_{j+1}`, with zero at an absent position. `attachedSizeSum t j` is `Z_j`; beyond the forest it
saturates at its total size. The empty maximum is zero. The path is `(Z_{⌊Δ(t)s⌋₊} -
Δ(t)s/γ)/b`, including the last jump at `s = 1`. Its limit is `Y_s/γ`, where `Y` has law
`stableProcessLaw (min θ 2) 1`. Both variance cases at `θ = 2` are included.

The size-conditioned path law is the actual conditional measure pushed forward by measurable
finite-tree decoding. It is zero at a null size class and has mass one at a nonnull size class.
`totalProgenyLaw` uses `treeSize`, whose zero fallback on infinite trees is excluded almost surely
by subcriticality. The norming is `B' n = B ⌊n/γ⌋₊ / γ`, so
`B'⌊γn⌋₊ / B n → 1/γ`. At `b = 0` the attached-size path is zero; at `γ = 0` its
drift is zero and the limit law
is the zero-path Dirac measure. The `(H_θ)` and attraction hypotheses exclude these
cases in the source-facing results. A separate mean equality records the source convention
`γ = 1 - ∫ k ∂μ`. The attraction witness itself implies this equality, so no redundant `hγ`
appears beside `hB` in the two progeny attraction/norming statements.

The shared owner of `stableMaxJumpCDF` is re-exported by both fluctuation modules.
Its continuous extension at zero concerns `1 < θ < 2`, whereas the scaling identity below
needs only `γ, u > 0`.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators Classical
open BGW.Probability.WordStatistics
open BGW.Skorokhod (D maxJump realStepPath reverseIncrements)
open BGW.StableTrees (stableProcessLaw)
open BGW.StableTrees.Attraction (IsStableAttracted norming)
open BGW.Probability.BridgeConvergence (driftPath)
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)

noncomputable section

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ} {B : ℕ → ℝ}

/-! ## Total progeny and its norming -/

/-- The integer law of the number of vertices of an unconditioned Bienaymé tree. -/
-- Infinite trees have size zero by convention; subcriticality excludes this fallback almost surely.
def totalProgenyLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] : Measure ℤ :=
  (bienaymeLaw μ).map
    (fun T => ({u | Present T u}.ncard : ℤ))

/-- The total-progeny map is measurable. This is `treeSize`, stated at its local definition. -/
theorem measurable_ncard_present : Measurable (fun T : LocallyFinite.Tree =>
    ({u | Present T u}.ncard : ℤ)) := by
  apply (measurable_const (a := (0 : ℤ))).measurable_of_countable_ne
  apply (Set.countable_range PlaneTree.toLocallyFinite).mono
  intro T hT
  by_contra h
  have hi : ¬ FiniteVertices T := by
    simpa only [LocallyFinite.range_toLocallyFinite, Set.mem_ofPred_eq] using h
  exact hT (by simp [Set.Infinite.ncard hi])

/-- Named probability instance for the unconditioned total-progeny law. -/
instance totalProgenyLaw_isProbabilityMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (totalProgenyLaw μ) := by
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_ncard_present.aemeasurable).2 inferInstance

private lemma nongenericAttachedForest_stable_integral_bump_pos {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    0 < ∫ x, max 0 (1 - |x|) ∂(BGW.StableTrees.stableLaw α : Measure ℝ) := by
  let bump : ℝ → ℝ := fun x => max 0 (1 - |x|)
  have hbcont : Continuous bump := by dsimp [bump]; fun_prop
  have hbcomp : HasCompactSupport bump := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 1)
    intro x hx
    have hx' : 1 < |x| := by
      have : x ∉ Metric.closedBall (0 : ℝ) 1 := hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at this
      exact this
    simp [bump, max_eq_left (sub_nonpos.mpr hx'.le)]
  have hgcont : Continuous (fun x => BGW.StableTrees.Scalar.stableDensity α x * bump x) :=
    (BGW.StableTrees.Scalar.continuous_stableDensity hα).mul hbcont
  have hgpos : 0 < ∫ x, BGW.StableTrees.Scalar.stableDensity α x * bump x := by
    apply hgcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hbcomp.mul_left
    · intro x
      exact mul_nonneg (BGW.StableTrees.stableDensity_nonneg hα x)
        (le_max_left _ _)
    · show BGW.StableTrees.Scalar.stableDensity α 0 * bump 0 ≠ 0
      simpa [bump] using (BGW.StableTrees.Scalar.stableDensity_zero_pos hα).ne'
  rw [BGW.StableTrees.stableLaw_eq_withDensity hα,
    integral_withDensity_eq_integral_toReal_smul
      (BGW.StableTrees.Scalar.continuous_stableDensity hα).measurable.ennreal_ofReal (by simp)]
  simpa only [ENNReal.toReal_ofReal (BGW.StableTrees.stableDensity_nonneg hα _),
    smul_eq_mul, bump] using hgpos

private lemma nongenericAttachedForest_center_eq_mean {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {α m : ℝ} {a : ℕ → ℝ}
    (h : BGW.StableTrees.Attraction.IsStableAttracted ν α m a)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) :
    BGW.Probability.RandomWalk.mean ν = m := by
  obtain ⟨q, hq, hscale⟩ := NongenericAttachedForest.exists_norming_subsequence_ratio_zero h
  obtain ⟨X, hX, hL, hconv⟩ := h.converges
  have hXeq : X = (BGW.StableTrees.stableLaw α : Measure ℝ) :=
    BGW.StableTrees.eq_stableLaw_of_laplace h.alpha_mem hL
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max 0 (1 - |x|)) (by fun_prop) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [abs_nonneg x]))
  have hfstable : 0 < ∫ x, f x ∂X := by
    rw [hXeq]
    exact nongenericAttachedForest_stable_integral_bump_pos h.alpha_mem
  have hdiv (hne : BGW.Probability.RandomWalk.mean ν ≠ m) :
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
        Tendsto (fun k => ((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
          (q k : ℝ) * m) / a (q k)) atTop atTop) ∨
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
        Tendsto (fun k => ((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
          (q k : ℝ) * m) / a (q k)) atTop atBot) := by
    have hmean := BGW.Probability.RandomWalk.ae_tendsto_intWalkAverage ν hint
    obtain ⟨N, hN⟩ := h.pos
    have hqpos : ∀ᶠ k in atTop, 0 < a (q k) / (q k : ℝ) := by
      filter_upwards [hq.eventually_ge_atTop N, hq.eventually_gt_atTop 0] with k hk hk0
      exact div_pos (hN (q k) hk) (by exact_mod_cast hk0)
    have hscale' : Tendsto (fun k => a (q k) / (q k : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hscale, hqpos⟩
    have hinv := tendsto_inv_nhdsGT_zero.comp hscale'
    have hnum (δ : ℝ) (hδ : BGW.Probability.RandomWalk.mean ν = δ) :
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
          Tendsto (fun k => (∑ i ∈ Finset.range (q k), (ω i : ℝ)) / (q k : ℝ) - m)
            atTop (𝓝 (δ - m)) := by
      filter_upwards [hmean] with ω hω
      simpa only [hδ, Function.comp_apply] using (hω.comp hq).sub_const m
    have hrewrite (ω : ℕ → ℤ) (k : ℕ) :
        ((∑ i ∈ Finset.range (q k), (ω i : ℝ)) - (q k : ℝ) * m) / a (q k) =
          ((∑ i ∈ Finset.range (q k), (ω i : ℝ)) / (q k : ℝ) - m) *
            (a (q k) / (q k : ℝ))⁻¹ := by
      by_cases hk : q k = 0
      · rw [hk]
        simp
      · have hqR : (q k : ℝ) ≠ 0 := by exact_mod_cast hk
        simp only [div_eq_mul_inv, mul_inv_rev]
        field_simp
    by_cases hd : 0 < BGW.Probability.RandomWalk.mean ν - m
    · left
      filter_upwards [hnum _ rfl] with ω hω
      apply (hω.pos_mul_atTop hd hinv).congr'
      filter_upwards [] with k
      rw [hrewrite ω k]
      simp only [Function.comp_apply]
    · right
      have hd' : BGW.Probability.RandomWalk.mean ν - m < 0 :=
        lt_of_le_of_ne (le_of_not_gt hd) (sub_ne_zero.mpr hne)
      filter_upwards [hnum _ rfl] with ω hω
      apply (hω.neg_mul_atTop hd' hinv).congr'
      filter_upwards [] with k
      rw [hrewrite ω k]
      simp only [Function.comp_apply]
  by_contra hne
  have hint0 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (fun k => f (((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
        (q k : ℝ) * m) / a (q k))) atTop (𝓝 0) := by
    rcases hdiv hne with htop | hbot
    · filter_upwards [htop] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.eventually_ge_atTop 1] with k hk
      symm
      change max 0 (1 - |((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
        (q k : ℝ) * m) / a (q k)|) = 0
      rw [max_eq_left]
      have : 1 ≤ ((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
        (q k : ℝ) * m) / a (q k) := hk
      rw [abs_of_nonneg (zero_le_one.trans this)]
      linarith
    · filter_upwards [hbot] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.eventually_le_atBot (-1)] with k hk
      symm
      change max 0 (1 - |((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
        (q k : ℝ) * m) / a (q k)|) = 0
      rw [max_eq_left]
      have hz : ((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
        (q k : ℝ) * m) / a (q k) ≤ -1 := hk
      rw [abs_of_nonpos (hz.trans (by norm_num))]
      linarith
  have hraw : Tendsto (fun k => ∫ ω, f (((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
      (q k : ℝ) * m) / a (q k)) ∂(Measure.infinitePi fun _ : ℕ => ν)) atTop (𝓝 0) := by
    have hm (k : ℕ) : AEStronglyMeasurable (fun ω : ℕ → ℤ =>
        f (((∑ i ∈ Finset.range (q k), (ω i : ℝ)) - (q k : ℝ) * m) / a (q k)))
        (Measure.infinitePi fun _ : ℕ => ν) := by
      have hs : Measurable (fun ω : ℕ → ℤ => ∑ i ∈ Finset.range (q k), (ω i : ℝ)) :=
        Finset.measurable_sum _ (fun i _ =>
          (measurable_of_countable _).comp (measurable_pi_apply i))
      exact (f.continuous.measurable.comp
        (((hs.sub (measurable_const.mul measurable_const)).div_const _))).aestronglyMeasurable
    have hb : ∀ k, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
        ‖f (((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
          (q k : ℝ) * m) / a (q k))‖ ≤ 1 := by
      intro k
      filter_upwards [] with ω
      change |max 0 (1 - |((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
        (q k : ℝ) * m) / a (q k)|)| ≤ 1
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [abs_nonneg (((∑ i ∈ Finset.range (q k),
        (ω i : ℝ)) - (q k : ℝ) * m) / a (q k))])
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall hm) (Eventually.of_forall hb) (integrable_const 1) hint0
  have hmmap (k : ℕ) : ∫ ω, f (((∑ i ∈ Finset.range (q k), (ω i : ℝ)) -
      (q k : ℝ) * m) / a (q k)) ∂(Measure.infinitePi fun _ : ℕ => ν) =
      ∫ z, f (((z : ℝ) - (q k : ℝ) * m) / a (q k))
        ∂BGW.Probability.RandomWalk.intWalk ν (q k) := by
    rw [← NongenericAttachedForest.map_sum_infinitePi_eq_intWalk ν (q k)]
    rw [integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [] with ω
    push_cast
    rfl
  have hzero : ∫ x, f x ∂X = 0 := by
    apply tendsto_nhds_unique ((hconv f).comp hq)
    apply hraw.congr'
    filter_upwards [] with k
    rw [hmmap k]
    change (∫ z, f (((z : ℝ) - (q k : ℝ) * m) / a (q k))
      ∂BGW.Probability.RandomWalk.intWalk ν (q k)) =
        ∫ x, f x ∂(BGW.Probability.RandomWalk.intWalk ν (q k)).map
          (fun z : ℤ => ((z : ℝ) - (q k : ℝ) * m) / a (q k))
    rw [integral_map (measurable_of_countable _).aemeasurable
      f.continuous.aestronglyMeasurable]
  exact hfstable.ne hzero.symm

private lemma nongenericAttachedForest_nongeneric_gamma_of_attracted [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    ∫ k, (k : ℝ) ∂μ = 1 - γ := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hintNat : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact lt_irrefl 0 hp
  have hint : Integrable (fun z : ℤ => (z : ℝ)) (incrementLaw μ) := by
    rw [incrementLaw]
    apply (integrable_map_measure (g := fun z : ℤ => (z : ℝ))
      (by fun_prop) (measurable_of_countable _).aemeasurable).2
    have hi : Integrable (fun k : ℕ => (k : ℝ) - 1) μ :=
      hintNat.sub (integrable_const 1)
    apply hi.congr
    filter_upwards [] with k
    simp only [Function.comp_apply, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  have hm := nongenericAttachedForest_center_eq_mean hB hint
  rw [BGW.Probability.RandomWalk.mean, incrementLaw,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)] at hm
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one] at hm
  rw [integral_sub hintNat (integrable_const 1), integral_const, probReal_univ] at hm
  simp only [smul_eq_mul, one_mul] at hm
  linarith

/-- The inverse-clock norming of a sum of independent total progenies. At `γ = 0` the
ordinary division-by-zero convention applies; attraction hypotheses exclude it. -/
def subcriticalTotalProgenyNorming (γ : ℝ) (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  B ⌊(n : ℝ) / γ⌋₊ / γ

/-- The subcritical total progeny has mean `1/γ`, with `γ = 1 - ∫k ∂μ`. -/
theorem subcriticalTotalProgeny_mean [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    ∫ z, (z : ℝ) ∂totalProgenyLaw μ = 1 / γ := by
  rw [totalProgenyLaw, integral_map measurable_ncard_present.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have hm : Measurable (fun T : LocallyFinite.Tree =>
      ((({u | Present T u}.ncard : ℤ)) : ℝ)) :=
    (measurable_of_countable _).comp measurable_ncard_present
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun T => by positivity) hm.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast, Int.cast_natCast]
  rw [NongenericAttachedForest.lintegral_ncard h hγ]
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (NongenericAttachedForest.gamma_pos h hγ).le)]
  exact (one_div γ).symm

/-- In the finite-offspring-variance case, the total-progeny variance is `σ²/γ³`. -/
theorem subcriticalTotalProgeny_variance [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ)
    (hfin : MemLp (fun k : ℕ => (k : ℝ)) 2 μ) :
    BGW.Probability.RandomWalk.variance (totalProgenyLaw μ) =
      ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ / γ ^ 3 := by
  let ν := incrementLaw μ
  let _ : IsProbabilityMeasure ν := by unfold ν incrementLaw; infer_instance
  have hg := NongenericAttachedForest.gamma_pos h hγ
  obtain ⟨hi, hm⟩ := NongenericAttachedForest.increment_integrable_mean h hγ
  obtain ⟨L', hL'⟩ := h.exists_isLocalRegVaryStepLaw
  have hs : ν {z : ℤ | z < -1} = 0 := hL'.skipFree
  have h₂ : MemLp (fun z : ℤ => (z : ℝ)) 2 ν := by
    apply (memLp_map_measure_iff (μ := μ)
      (g := fun z : ℤ => (z : ℝ)) (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable (fun k : ℕ => (k : ℤ) - 1)).aemeasurable).2
    refine MemLp.ae_eq ?_ (hfin.sub (memLp_const (1 : ℝ)))
    filter_upwards [] with k
    simp only [Function.comp_apply, Pi.sub_apply, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  let P := Measure.infinitePi fun _ : ℕ => ν
  let τ (ω : ℕ → ℤ) : ℤ := (BGW.Probability.RandomWalk.walkHitting ω).toNat
  have hτ : Measurable τ := (measurable_of_countable (fun k : ℕ∞ => (k.toNat : ℤ))).comp
    BGW.Probability.RandomWalk.measurable_walkHitting
  have ht := BGW.Probability.RandomWalk.summable_survivalTail_add_one ν hg hi hm hs
  have hfinite := NongenericAttachedForest.ae_walkHitting_ne_top ν ht
  have htail (n : ℕ) : totalProgenyLaw μ (Set.Ici (n : ℤ)) = P.map τ (Set.Ici (n : ℤ)) := by
    cases n with
    | zero =>
      rw [Nat.cast_zero, totalProgenyLaw,
        Measure.map_apply measurable_ncard_present measurableSet_Ici,
        Measure.map_apply hτ measurableSet_Ici]
      have hleft : (fun T : Tree => ({u | Present T u}.ncard : ℤ)) ⁻¹' Set.Ici 0 =
          Set.univ := by ext T; simp
      have hright : τ ⁻¹' Set.Ici 0 = Set.univ := by ext ω; simp [τ]
      rw [hleft, hright, measure_univ, measure_univ]
    | succ n =>
      rw [totalProgenyLaw, Measure.map_apply measurable_ncard_present measurableSet_Ici,
        Measure.map_apply hτ measurableSet_Ici]
      have hleft :
          (fun T : Tree => ({u | Present T u}.ncard : ℤ)) ⁻¹'
            Set.Ici ((n + 1 : ℕ) : ℤ) =ᵐ[bienaymeLaw μ]
              BGW.StableTrees.Attraction.sizeGeEvent (n + 1) := by
        filter_upwards [NongenericAttachedForest.ae_finite h] with T hT
        simp [BGW.StableTrees.Attraction.sizeGeEvent, hT]
      have hright : τ ⁻¹' Set.Ici ((n + 1 : ℕ) : ℤ) =ᵐ[P]
          BGW.Probability.RandomWalk.prefixEvent (n + 1) := by
        rw [BGW.Probability.RandomWalk.prefixEvent_eq_le_walkHitting]
        filter_upwards [hfinite] with ω hω
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hω
        apply propext
        change ((n + 1 : ℕ) : ℤ) ≤ τ ω ↔ ((n + 1 : ℕ) : WithTop ℕ) ≤ _
        rw [show τ ω = (k : ℤ) from congrArg (fun a : ℕ∞ => (a.toNat : ℤ)) hk.symm,
          ← hk]
        exact Int.ofNat_le.trans (WithTop.coe_le_coe (α := ℕ)).symm
      rw [measure_congr hleft, measure_congr hright]
      have he := NongenericAttachedForest.survivalTail_eq_sizeGe (μ := μ) n
      have he' := congrArg ENNReal.ofReal he
      simpa only [BGW.Probability.RandomWalk.survivalTail_eq_measureReal_prefixEvent,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using he'.symm
  have hlaw : totalProgenyLaw μ = P.map τ := by
    apply Measure.ext_of_singleton
    intro z
    cases z with
    | ofNat n =>
      change totalProgenyLaw μ {(n : ℤ)} = P.map τ {(n : ℤ)}
      have he : ({(n : ℤ)} : Set ℤ) = Set.Ici (n : ℤ) \ Set.Ici ((n + 1 : ℕ) : ℤ) := by
        ext z
        simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici, Int.natCast_succ]
        omega
      have hsub : Set.Ici ((n + 1 : ℕ) : ℤ) ⊆ Set.Ici (n : ℤ) := by
        intro z hz
        exact le_trans (Int.ofNat_le.mpr (Nat.le_succ n)) hz
      rw [he, measure_sdiff hsub measurableSet_Ici.nullMeasurableSet (measure_ne_top _ _),
        measure_sdiff hsub measurableSet_Ici.nullMeasurableSet (measure_ne_top _ _),
        htail, htail]
    | negSucc n =>
      rw [totalProgenyLaw, Measure.map_apply measurable_ncard_present (measurableSet_singleton _),
        Measure.map_apply hτ (measurableSet_singleton _)]
      have hleft : (fun T : Tree => ({u | Present T u}.ncard : ℤ)) ⁻¹'
          {Int.negSucc n} = ∅ := by ext T; simp
      have hright : τ ⁻¹' {Int.negSucc n} = ∅ := by ext ω; simp [τ]
      rw [hleft, hright, measure_empty, measure_empty]
  have hvar : BGW.Probability.RandomWalk.variance ν =
      ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ := by
    dsimp only [ν]
    rw [BGW.Probability.RandomWalk.variance, hm, incrementLaw,
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable,
      ProbabilityTheory.variance_eq_integral (measurable_of_countable _).aemeasurable, hγ]
    apply integral_congr_ae
    filter_upwards [] with k
    push_cast
    ring
  rw [BGW.Probability.RandomWalk.variance, BGW.Probability.RandomWalk.mean,
    subcriticalTotalProgeny_mean h hγ, hlaw, integral_map hτ.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, ← hvar]
  simpa only [τ, Int.cast_natCast] using NongenericAttachedForest.hitting_variance ν hg hm hs h₂

/-- Progeny attraction: the inverse-clock norming gives the same stable index, with centering
`1/γ` per tree. This covers both variance branches at `θ = 2`. -/
theorem subcriticalTotalProgeny_isStableAttracted [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    IsStableAttracted (totalProgenyLaw μ) (min θ 2) (1 / γ)
      (subcriticalTotalProgenyNorming γ B) := by
  let ν := incrementLaw μ
  let _ : IsProbabilityMeasure ν := by unfold ν incrementLaw; infer_instance
  have hγ := nongenericAttachedForest_nongeneric_gamma_of_attracted h hB
  obtain ⟨hi, hm⟩ := NongenericAttachedForest.increment_integrable_mean h hγ
  have hη : totalProgenyLaw μ {z : ℤ | z < 0} = 0 := by
    rw [totalProgenyLaw, Measure.map_apply measurable_ncard_present MeasurableSet.of_discrete]
    exact measure_eq_zero_iff_ae_notMem.mpr (ae_of_all _ fun T => by
      change ¬({u | Present T u}.ncard : ℤ) < 0
      omega)
  have hsize (r : ℕ) : totalProgenyLaw μ {(r : ℤ)} = bienaymeLaw μ (sizeEvent r) := by
    rw [totalProgenyLaw, Measure.map_apply measurable_ncard_present (measurableSet_singleton _)]
    apply measure_congr
    filter_upwards [NongenericAttachedForest.ae_finite h] with T hT
    simp [sizeEvent, hT]
  refine NongenericAttachedForest.inverseClock_attracted ν (totalProgenyLaw μ) (NongenericAttachedForest.gamma_pos h hγ)
    hi hm hB hη ?_ ?_
  · intro j hj k
    let S (ω : ℕ → ℕ) (i : ℕ) : ℤ := (ω i : ℤ) - 1
    have hS : Measurable S := Measurable.of_eval fun i =>
      (measurable_of_countable (fun k : ℕ => (k : ℤ) - 1)).comp (measurable_pi_apply i)
    have hmap : (Measure.infinitePi fun _ : ℕ => μ).map S =
        Measure.infinitePi fun _ : ℕ => ν :=
      Measure.infinitePi_map_pi (fun _ : ℕ => μ)
        (f := fun _ (k : ℕ) => (k : ℤ) - 1) (fun _ => measurable_of_countable _)
    let C : Set (ℕ → ℤ) :=
      {ω | ∃ i ≤ k, BGW.Probability.RandomWalk.walkPath ω i ≤ -(j : ℤ)}
    have hC : MeasurableSet C := by
      rw [show C = ⋃ i : Fin (k + 1),
          {ω | BGW.Probability.RandomWalk.walkPath ω i ≤ -(j : ℤ)} by
        ext ω
        simp only [C, Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun ⟨i, hi, hw⟩ => ⟨⟨i, by omega⟩, hw⟩,
          fun ⟨i, hw⟩ => ⟨i, by omega, hw⟩⟩]
      exact MeasurableSet.iUnion fun i =>
        measurableSet_le (BGW.Probability.RandomWalk.measurable_walkPath i) measurable_const
    rw [NongenericAttachedForest.progenySum_le_eq_passage μ _ hη hsize hj]
    change (Measure.infinitePi fun _ : ℕ => μ) (S ⁻¹' C) =
      (Measure.infinitePi fun _ : ℕ => ν) C
    rw [← Measure.map_apply hS hC, hmap]
  · intro Q hL x
    rw [BGW.StableTrees.eq_stableLaw_of_laplace hB.alpha_mem hL,
      BGW.StableTrees.stableLaw_eq_withDensity hB.alpha_mem,
      withDensity_apply _ (measurableSet_singleton x)]
    simp

/-- The inverse-clock norming comparison. -/
theorem subcriticalTotalProgeny_norming_ratio [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (fun n : ℕ =>
      subcriticalTotalProgenyNorming γ B ⌊γ * (n : ℝ)⌋₊ / B n)
      atTop (𝓝 (1 / γ)) := by
  have hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ :=
    nongenericAttachedForest_nongeneric_gamma_of_attracted h hB
  have hγpos := NongenericAttachedForest.gamma_pos h hγ
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  let m : ℕ → ℕ := fun n => ⌊((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) / γ⌋₊
  let C : ℝ := 1 / γ + 1
  have hm_upper (n : ℕ) : (m n : ℝ) ≤ n := by
    have hx : ((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) / γ ≤ n := by
      apply (div_le_iff₀ hγpos).2
      calc
        ((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ γ * n :=
          Nat.floor_le (mul_nonneg hγpos.le (Nat.cast_nonneg n))
        _ = n * γ := by ring
    exact (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hγpos.le)).trans hx
  have hm_lower (n : ℕ) : (n : ℝ) - C ≤ m n := by
    have hfloor := Nat.lt_floor_add_one (γ * (n : ℝ))
    have hx : (n : ℝ) - 1 / γ < ((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) / γ := by
      apply (lt_div_iff₀ hγpos).2
      have heq : ((n : ℝ) - 1 / γ) * γ = γ * n - 1 := by
        field_simp [hγpos.ne']
      rw [heq]
      linarith
    have hnext := Nat.lt_floor_add_one (((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) / γ)
    dsimp only [C, m]
    nlinarith
  have hquot : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 1) := by
    have htop : Tendsto (fun n : ℕ => ((n : ℝ) - C) / n) atTop (𝓝 1) := by
      have hz := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
      rw [mul_zero, sub_zero] at hlim
      apply hlim.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      field_simp [Nat.cast_ne_zero.mpr hn]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' htop tendsto_const_nhds
    · filter_upwards [] with n
      exact div_le_div_of_nonneg_right (hm_lower n) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ne_atTop 0] with n hn
      apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).2
      exact hm_upper n
  have hratio := NongenericAttachedForest.attracted_norming_ratio hB (q := m)
    one_pos hquot
  simp only [Real.one_rpow] at hratio
  apply (hratio.div_const γ).congr'
  filter_upwards [] with n
  dsimp only [subcriticalTotalProgenyNorming, m]
  ring

private lemma maxJump_attachedSizeProcess_le_iff (γ b : ℝ) (hb : 0 < b)
    (t : PlaneTree) {u : ℝ} (hu : 0 ≤ u) :
    maxJump (attachedSizeProcess γ b t) ≤ u ↔ (attachedSizeMax t : ℝ) / b ≤ u := by
  rw [div_le_iff₀ hb]
  change maxJump (attachedSizeProcess γ b t) ≤ u ↔
    (((PlaneTree.attachedForest t).map PlaneTree.size).foldr max 0 : ℕ) ≤ u * b
  by_cases hΔ : PlaneTree.maxDegree t = 0
  · have hlen : (PlaneTree.attachedForest t).length = 0 := by
      rw [PlaneTree.length_attachedForest, hΔ]
    have hforest : PlaneTree.attachedForest t = [] := List.eq_nil_of_length_eq_zero hlen
    have hzero : realStepPath 1 (PlaneTree.maxDegree t) b
        (fun j => (attachedSize t j : ℝ)) =
        BGW.Skorokhod.ofContinuous (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) := by
      ext s
      simp [realStepPath, BGW.Probability.RealWalk.partialSum, hΔ,
        BGW.Skorokhod.ofContinuous]
    have hcont : Continuous
        (BGW.Skorokhod.ofContinuous (0 : C(Set.Icc (0 : ℝ) 1, ℝ))) :=
      (0 : C(Set.Icc (0 : ℝ) 1, ℝ)).continuous
    rw [attachedSizeProcess, NongenericAttachedForest.maxJump_driftPath, hzero,
      BGW.Skorokhod.maxJump_eq_zero_of_continuous hcont]
    simp [hforest, hu, mul_nonneg hu hb.le]
  · have hpos : 0 < PlaneTree.maxDegree t := Nat.pos_of_ne_zero hΔ
    rw [attachedSizeProcess, NongenericAttachedForest.maxJump_driftPath]
    rw [NongenericAttachedForest.realStepPath_jump_le_iff zero_le_one hu hb hpos]
    simp only [mul_one, Nat.floor_natCast]
    have hlist := (NongenericAttachedForest.list_foldr_max_cast_le_iff
      ((PlaneTree.attachedForest t).map PlaneTree.size) (u * b)
      (mul_nonneg hu hb.le)).symm
    simpa only [attachedSize, PlaneTree.length_attachedForest, List.length_map,
      List.getElem?_map, Option.getD_map] using hlist

/-- The law of `s ↦ Y_s/γ` on the unit interval. At `γ = 0`, postcomposition is by
`x / 0 = 0`, hence the zero-path Dirac fallback, including when `θ ≤ 1`; the valid source branch
has `1 < θ` and Laplace exponent `λ ^ min θ 2` before scaling. -/
-- This zero-path fallback is independent of the source hypotheses, including when `θ ≤ 1`.
noncomputable def attachedSizeLimitLaw (θ γ : ℝ) : Measure (D 1 ℝ) :=
  (stableProcessLaw (min θ 2) 1 : Measure (D 1 ℝ)).map
    (D.postcomp ⟨fun x : ℝ => x / γ, by fun_prop⟩)

private lemma nongenericAttachedForest_zero_atom_pos [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) : μ {0} ≠ 0 := by
  intro h0
  have hint := nongeneric_integrable h
  have hle : (1 : ℝ) ≤ ∫ k, (k : ℝ) ∂μ := by
    calc
      (1 : ℝ) = ∫ _k : ℕ, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ k, (k : ℝ) ∂μ := by
        apply integral_mono_ae (integrable_const 1) hint
        have hae : ∀ᵐ k : ℕ ∂μ, k ≠ 0 := by
          simp [ae_iff, h0]
        filter_upwards [hae] with k hk
        have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        exact_mod_cast hk'
  exact (not_le_of_gt h.mean_lt_one) hle

private lemma nongenericAttachedForest_eventually_sizeEvent_ne_zero [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) :
    ∀ᶠ n : ℕ in atTop, bienaymeLaw μ (sizeEvent n) ≠ 0 := by
  have hnat : ∀ᶠ k : ℕ in atTop, 0 < L (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h.eventually_pos
  have hprev : ∀ᶠ n : ℕ in atTop, 0 < L ((n - 1 : ℕ) : ℝ) :=
    (tendsto_sub_atTop_nat 1).eventually hnat
  filter_upwards [hprev, eventually_gt_atTop 1] with n hnL hn
  have hn1 : 1 ≤ n - 1 := by omega
  have hnpos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast hn1
  have hden : 0 < ((n - 1 : ℕ) : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hnpos _
  have hreal : 0 < μ.real {n - 1} := by rw [h.atom (n - 1) hn1]; positivity
  have hμn : μ {n - 1} ≠ 0 := by
    intro hz
    simp [Measure.real, hz] at hreal
  rw [bienaymeLaw_sizeEvent_ne_zero_iff]
  let t : PlaneTree := .node (List.replicate (n - 1) .leaf)
  refine ⟨t, ?_, ?_⟩
  · simp only [t, PlaneTree.size_node, List.map_replicate, List.sum_replicate,
      PlaneTree.leaf, List.map_nil, List.sum_nil, add_zero, nsmul_eq_mul, mul_one]
    exact Nat.add_sub_cancel' (by omega)
  · simp only [t, PlaneTree.weight_node, List.length_replicate, List.map_replicate,
      List.prod_replicate, PlaneTree.weight_leaf]
    exact mul_ne_zero hμn (pow_ne_zero _ (nongenericAttachedForest_zero_atom_pos h))

/-- [Kortchemski2015NongenericTrees] `thm:fluctenfants`: the ordered attached-size
process, centered by `Δt/γ`, converges in
J1 distribution to `Y/γ` through time one. Both variance cases at `θ = 2` are included. -/
theorem nongeneric_attachedSizeProcess_tendsto [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    ∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ x, f x ∂attachedSizeProcessLaw μ γ B n) atTop
        (𝓝 (∫ x, f x ∂attachedSizeLimitLaw θ γ)) := by
  let A := subcriticalTotalProgenyNorming γ B
  let b : ℕ → ℝ := fun n => B n / γ
  let N : ℕ → ℕ := fun n => ⌊γ * (n : ℝ)⌋₊
  let Q := stableProcessLaw (min θ 2) 1
  let c : C(ℝ, ℝ) := ⟨fun x => x / γ, by fun_prop⟩
  have hg := NongenericAttachedForest.gamma_pos h hγ
  have hn := nongenericAttachedForest_eventually_sizeEvent_ne_zero h
  have hN : Tendsto N atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hg)
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  have hb : Tendsto b atTop atTop :=
    (BGW.StableTrees.Attraction.TransformConvergence.tendsto_atTop
      (incrementLaw μ) hB).atTop_div_const hg
  have hratio : Tendsto (fun n => A (N n) / b n) atTop (𝓝 1) := by
    have hr := (subcriticalTotalProgeny_norming_ratio h hB).mul_const γ
    rw [div_mul_cancel₀ _ hg.ne'] at hr
    exact hr.congr (fun n => by dsimp [A, N, b]; rw [div_div_eq_mul_div, div_mul_eq_mul_div])
  let ρ : ProbabilityMeasure ℝ :=
    ⟨(totalProgenyLaw μ).map (fun z : ℤ => (z : ℝ) - 1 / γ), inferInstance⟩
  let _ : MeasurableSpace PlaneTree := ⊤
  have hρ : (finiteBienaymeTreeLaw μ).map (fun t : PlaneTree => (t.size : ℝ) - 1 / γ) =
      (ρ : Measure ℝ) := by
    rw [NongenericAttachedForest.finiteBienaymeTreeLaw_map_centeredSize μ (NongenericAttachedForest.ae_finite h)]
    change _ = ((bienaymeLaw μ).map _).map _
    rw [Measure.map_map (measurable_of_countable _) measurable_ncard_present]
    simp only [Function.comp_def, Int.cast_natCast]
  have hAtt := subcriticalTotalProgeny_isStableAttracted h hB
  have hA : ∀ᶠ n in atTop, 0 < A n := by
    obtain ⟨K, hK⟩ := hAtt.pos
    exact (eventually_ge_atTop K).mono hK
  have hReal : BGW.StableTrees.IsRealStableAttracted ρ (min θ 2) A := by
    refine ⟨hAtt.alpha_mem, hA, ?_⟩
    obtain ⟨M, _, hLaplace, hconv⟩ := hAtt.converges
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    rw [← BGW.StableTrees.eq_stableLaw_of_laplace hAtt.alpha_mem hLaplace]
    refine (hconv f).congr fun n => ?_
    rw [NongenericAttachedForest.scaledSumLaw_map_sub (BGW.StableTrees.castLaw (totalProgenyLaw μ)) ρ
        (1 / γ) (by
          change _ = ((totalProgenyLaw μ).map _).map _
          rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
          rfl) A n,
      BGW.StableTrees.sumLaw_castLaw, Measure.map_map (by fun_prop) (measurable_of_countable _)]
    rfl
  have hpre (a : ℝ) (ha : 0 < a) (ha₁ : a < 1) :
      Tendsto (fun n => (NongenericAttachedForest.conditionedProbability μ n).map (fun t =>
        BGW.Skorokhod.restrict ha₁.le
          (attachedSizeProcess γ (b n) (BGW.Looptrees.finiteTreeOrLeaf t))))
        atTop (𝓝 (Q.map (BGW.Skorokhod.restrict ha₁.le))) := by
    let T := (a + 1) / 2
    have haT : a < T := by dsimp [T]; linarith
    have hT : T < 1 := by dsimp [T]; linarith
    have hFCLT := hReal.tendsto_stepPathLaw_subseq (ha.trans haT) hN
    have hCont := BGW.StableTrees.ae_continuousAt_stableProcessLaw hB.alpha_mem
      (ha.trans haT) ⟨a, ha.le, haT.le⟩
    have hLimit := NongenericAttachedForest.tendsto_attachedSizePrefix h hγ hg ha haT hT hn hb hA hratio
      ρ hρ hFCLT hCont
    rw [BGW.StableTrees.map_restrict_stableProcessLaw hB.alpha_mem ha haT.le] at hLimit
    simpa only [Q, BGW.StableTrees.map_restrict_stableProcessLaw hB.alpha_mem ha ha₁.le]
      using hLimit
  have hFull := NongenericAttachedForest.tendsto_full_of_reversed_prefix h hγ hg hn hb hpre
    (BGW.StableTrees.ae_continuousAt_stableProcessLaw hB.alpha_mem one_pos
      ⟨0, le_rfl, zero_le_one⟩)
    (BGW.StableTrees.ae_eval_zero_stableProcessLaw hB.alpha_mem one_pos)
    (BGW.StableTrees.ae_continuousAt_stableProcessLaw hB.alpha_mem one_pos
      ⟨1, zero_le_one, le_rfl⟩)
  have hMap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hFull
    (D.continuous_postcomp c)
  intro f
  apply ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hMap) f).congr'
  filter_upwards [hn] with n hn₀
  let Y : LocallyFinite.Tree → D 1 ℝ := fun t =>
    attachedSizeProcess γ (b n) (BGW.Looptrees.finiteTreeOrLeaf t)
  have hY : Measurable Y := NongenericAttachedForest.measurable_attachedSizeDecode γ (b n)
  have hEq : D.postcomp c ∘ Y = fun t =>
      attachedSizeProcess γ (B n) (BGW.Looptrees.finiteTreeOrLeaf t) := by
    funext t
    apply BGW.Skorokhod.ext
    intro s
    change attachedSizeProcess γ (b n) (BGW.Looptrees.finiteTreeOrLeaf t) s / γ =
      attachedSizeProcess γ (B n) (BGW.Looptrees.finiteTreeOrLeaf t) s
    rw [attachedSizeProcess_apply, attachedSizeProcess_apply]
    dsimp [b]
    rw [div_div_eq_mul_div, div_div, mul_div_mul_right _ _ hg.ne']
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (D.measurable_postcomp c) hY,
    hEq, NongenericAttachedForest.conditionedProbability_coe μ hn₀, attachedSizeProcessLaw_eq_map]
  rfl

private noncomputable def attachedSizeProcessProbability [IsProbabilityMeasure μ]
    (γ : ℝ) (B : ℕ → ℝ) (n : ℕ) : ProbabilityMeasure (D 1 ℝ) := by
  classical
  by_cases hn : bienaymeLaw μ (sizeEvent n) = 0
  · exact ⟨Measure.dirac (BGW.Skorokhod.ofContinuous
      (0 : C(Set.Icc (0 : ℝ) 1, ℝ))), inferInstance⟩
  · letI : IsProbabilityMeasure (attachedSizeProcessLaw μ γ B n) :=
      ⟨attachedSizeProcessLaw_mass_one γ B hn⟩
    exact ⟨attachedSizeProcessLaw μ γ B n, inferInstance⟩

private noncomputable def attachedSizeLimitProbability (θ γ : ℝ) :
    ProbabilityMeasure (D 1 ℝ) :=
  ⟨attachedSizeLimitLaw θ γ, by unfold attachedSizeLimitLaw; infer_instance⟩

private lemma attachedSizeProcessProbability_coe [IsProbabilityMeasure μ]
    (γ : ℝ) (B : ℕ → ℝ) {n : ℕ} (hn : bienaymeLaw μ (sizeEvent n) ≠ 0) :
    (attachedSizeProcessProbability (μ := μ) γ B n : Measure (D 1 ℝ)) =
      attachedSizeProcessLaw μ γ B n := by
  classical
  simp [attachedSizeProcessProbability, hn]

private lemma attachedSizeProcessProbability_tendsto [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (attachedSizeProcessProbability (μ := μ) γ B) atTop
      (𝓝 (attachedSizeLimitProbability θ γ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  apply (nongeneric_attachedSizeProcess_tendsto h hγ hB f).congr'
  filter_upwards [nongenericAttachedForest_eventually_sizeEvent_ne_zero h] with n hn
  rw [attachedSizeProcessProbability_coe γ B hn]

private lemma attachedSizeProcessProbability_maxJump_tendsto [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (fun n => (attachedSizeProcessProbability (μ := μ) γ B n).map maxJump) atTop
      (𝓝 ((attachedSizeLimitProbability θ γ).map maxJump)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (attachedSizeProcessProbability_tendsto h hγ hB)
    BGW.Skorokhod.lipschitzWith_two_maxJump.continuous

private lemma attachedSizeMax_event_eq [IsProbabilityMeasure μ]
    (γ : ℝ) (B : ℕ → ℝ) {u : ℝ} {N : ℕ}
    (hn : bienaymeLaw μ (sizeEvent N) ≠ 0) (hB : 0 < B N) (hu : 0 ≤ u) :
    ((bienaymeLaw μ)[|sizeEvent N]).real
      (finiteTreeEvent fun t : PlaneTree => (attachedSizeMax t : ℝ) / B N ≤ u) =
      (((attachedSizeProcessProbability (μ := μ) γ B N).map maxJump : ProbabilityMeasure ℝ) :
        Measure ℝ).real (Set.Iic u) := by
  let _ : IsProbabilityMeasure ((bienaymeLaw μ)[|sizeEvent N]) :=
    isProbabilityMeasure_cond_sizeEvent μ hn
  have hm : Measurable (maxJump (T := (1 : ℝ))) :=
    BGW.Skorokhod.lipschitzWith_two_maxJump.continuous.measurable
  have hs : MeasurableSet (maxJump ⁻¹' Set.Iic u) := hm measurableSet_Iic
  have hdecode : Measurable (fun T : LocallyFinite.Tree => attachedSizeProcess γ (B N)
      (if h : FiniteVertices T then
        PlaneTree.equivFiniteVertices.symm ⟨T, h⟩ else PlaneTree.leaf)) :=
    NongenericAttachedForest.measurable_attachedSizeDecode γ (B N)
  simp only [measureReal_def]
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm measurableSet_Iic,
    attachedSizeProcessProbability_coe γ B hn, attachedSizeProcessLaw_eq_map,
    Measure.map_apply hdecode hs]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ProbabilityTheory.ae_cond_mem (μ := bienaymeLaw μ)
    (measurableSet_sizeEvent N)] with T hT
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
  have htdecode : (if h : FiniteVertices t.toLocallyFinite then
      PlaneTree.equivFiniteVertices.symm ⟨t.toLocallyFinite, h⟩ else PlaneTree.leaf) = t :=
    BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite t
  simp only [finiteTreeEvent, Set.mem_ofPred_eq, htdecode, Set.mem_preimage, Set.mem_Iic]
  apply propext
  constructor
  · rintro ⟨t', ht', hsize⟩
    have heq : t' = t := PlaneTree.toLocallyFinite_injective ht'
    subst t'
    exact (maxJump_attachedSizeProcess_le_iff γ (B N) hB t hu).2 hsize
  · intro hj
    exact ⟨t, rfl, (maxJump_attachedSizeProcess_le_iff γ (B N) hB t hu).1 hj⟩

private lemma attachedSizeLimit_maxJump_real_Iic (θ γ u : ℝ) (hγ : 0 < γ) :
    (((attachedSizeLimitProbability θ γ).map maxJump : ProbabilityMeasure ℝ) :
      Measure ℝ).real (Set.Iic u) =
      (stableProcessLaw (min θ 2) 1 : Measure (D 1 ℝ)).real
        {f | maxJump f ≤ γ * u} := by
  have hm : Measurable (maxJump (T := (1 : ℝ))) :=
    BGW.Skorokhod.lipschitzWith_two_maxJump.continuous.measurable
  have hs : MeasurableSet (maxJump ⁻¹' Set.Iic u) := hm measurableSet_Iic
  simp only [measureReal_def]
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm measurableSet_Iic]
  change (((attachedSizeLimitLaw θ γ) (maxJump ⁻¹' Set.Iic u)).toReal) = _
  rw [attachedSizeLimitLaw,
    Measure.map_apply (D.measurable_postcomp ⟨fun x : ℝ => x / γ, by fun_prop⟩) hs]
  apply congrArg ENNReal.toReal
  congr 1
  ext f
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
  rw [NongenericAttachedForest.maxJump_postcomp_div hγ, div_le_iff₀ hγ, mul_comm]

private lemma nongenericAttachedForest_singleton_zero_of_continuousAt_cdf {Q : ProbabilityMeasure ℝ}
    {u : ℝ} (hc : ContinuousAt (ProbabilityTheory.cdf (Q : Measure ℝ)) u) :
    (Q : Measure ℝ) {u} = 0 := by
  have hm : (Q : Measure ℝ) {u} = ENNReal.ofReal
      (ProbabilityTheory.cdf (Q : Measure ℝ) u -
        Function.leftLim (ProbabilityTheory.cdf (Q : Measure ℝ)) u) := by
    calc
      (Q : Measure ℝ) {u} = (ProbabilityTheory.cdf (Q : Measure ℝ)).measure {u} :=
        congrArg (fun ν : Measure ℝ => ν {u})
          (ProbabilityTheory.measure_cdf (Q : Measure ℝ)).symm
      _ = _ := StieltjesFunction.measure_singleton _ u
  have hlr := (ProbabilityTheory.monotone_cdf
    (Q : Measure ℝ)).continuousAt_iff_leftLim_eq_rightLim.mp hc
  have hleft : Function.leftLim (ProbabilityTheory.cdf (Q : Measure ℝ)) u =
      ProbabilityTheory.cdf (Q : Measure ℝ) u :=
    hlr.trans ((ProbabilityTheory.cdf (Q : Measure ℝ)).rightLim_eq u)
  rw [hleft, sub_self, ENNReal.ofReal_zero] at hm
  exact hm

private lemma attachedSizeMax_Iic_tendsto_of_noAtom [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) {u : ℝ} (hu : 0 < u)
    (hno : (((attachedSizeLimitProbability θ γ).map maxJump : ProbabilityMeasure ℝ) :
      Measure ℝ) {u} = 0) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => (attachedSizeMax t : ℝ) / B n ≤ u)) atTop
      (𝓝 ((((attachedSizeLimitProbability θ γ).map maxJump : ProbabilityMeasure ℝ) :
        Measure ℝ).real (Set.Iic u))) := by
  have hfront : (((attachedSizeLimitProbability θ γ).map maxJump : ProbabilityMeasure ℝ) :
      Measure ℝ) (frontier (Set.Iic u)) = 0 :=
    measure_mono_null (frontier_Iic_subset u) hno
  have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (attachedSizeProcessProbability_maxJump_tendsto h hγ hB) hfront
  obtain ⟨N, hN⟩ := hB.pos
  apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hm).congr'
  filter_upwards [nongenericAttachedForest_eventually_sizeEvent_ne_zero h,
    (eventually_ge_atTop N).mono hN] with n hn hnB
  simp only [Function.comp_def]
  simpa only [measureReal_def] using (attachedSizeMax_event_eq γ B hn hnB hu.le).symm

/-- [Kortchemski2015NongenericTrees] `cor:intro`, continuous case: for `θ ≥ 2`, the
largest attached component divided by
`B n` tends to zero in probability. Both variance cases at `θ = 2` are included. -/
theorem nongeneric_attachedSizeMax_tendsto_zero [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hθ : 2 ≤ θ)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => ε < (attachedSizeMax t : ℝ) / B n))
      atTop (𝓝 0) := by
  have hg := NongenericAttachedForest.gamma_pos h hγ
  let Q := (attachedSizeLimitProbability θ γ).map maxJump
  have hzero : ∀ᵐ x ∂(Q : Measure ℝ), x = 0 := by
    have hm : Measurable (maxJump (T := (1 : ℝ))) :=
      BGW.Skorokhod.lipschitzWith_two_maxJump.continuous.measurable
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hm.aemeasurable (p := fun x : ℝ => x = 0)
      (measurableSet_singleton _)).2
    change ∀ᵐ f ∂attachedSizeLimitLaw θ γ, maxJump f = 0
    rw [attachedSizeLimitLaw, min_eq_right hθ]
    apply (ae_map_iff (D.measurable_postcomp
      ⟨fun x : ℝ => x / γ, by fun_prop⟩).aemeasurable
      (p := fun f => maxJump f = 0) (hm (measurableSet_singleton _))).2
    filter_upwards [BGW.StableTrees.ae_mem_range_ofContinuous_stableProcessLaw_two
      (by norm_num : (0 : ℝ) < 1)] with _ hf
    obtain ⟨g, rfl⟩ := hf
    rw [NongenericAttachedForest.maxJump_postcomp_div hg, BGW.Skorokhod.maxJump_eq_zero_of_continuous
      g.continuous, zero_div]
  have hno : (Q : Measure ℝ) {ε} = 0 := by
    apply measure_mono_null (t := {x | x ≠ 0})
    · intro x hx
      exact (Set.mem_singleton_iff.mp hx).symm ▸ hε.ne'
    · exact ae_iff.mp hzero
  have hQ : (Q : Measure ℝ).real (Set.Iic ε) = 1 := by
    rw [measureReal_def, measure_congr (t := Set.univ), measure_univ, ENNReal.toReal_one]
    filter_upwards [hzero] with x hx
    simp [hx, hε.le]
  have hlim := attachedSizeMax_Iic_tendsto_of_noAtom h hγ hB hε hno
  change Tendsto _ atTop (𝓝 ((Q : Measure ℝ).real (Set.Iic ε))) at hlim
  rw [hQ] at hlim
  have htail := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  rw [sub_self] at htail
  apply htail.congr'
  filter_upwards [nongenericAttachedForest_eventually_sizeEvent_ne_zero h] with n hn
  let _ : IsProbabilityMeasure ((bienaymeLaw μ)[|sizeEvent n]) :=
    isProbabilityMeasure_cond_sizeEvent μ hn
  rw [← probReal_compl_eq_one_sub
    (BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ae_cond_mem (μ := bienaymeLaw μ) (measurableSet_sizeEvent n)] with T hT
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
  simp [BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff]

/-- [Kortchemski2015NongenericTrees] `cor:intro`, jump case: for `1 < θ < 2` and
`u > 0`, the normalized maximum attached
size has the displayed Fréchet CDF limit. Compare `exp_frechet_eq_stableMaxJumpCDF`. -/
theorem nongeneric_attachedSizeMax_frechet [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hθ : θ < 2)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => (attachedSizeMax t : ℝ) / B n ≤ u)) atTop
      (𝓝 (Real.exp ((1 / (γ ^ θ * Real.Gamma (1 - θ))) * u ^ (-θ)))) := by
  have hg := NongenericAttachedForest.gamma_pos h hγ
  let Q := (attachedSizeLimitProbability θ γ).map maxJump
  have hG : Real.Gamma (1 - θ) = -θ * Real.Gamma (-θ) := by
    simpa only [show -θ + 1 = 1 - θ by ring] using
      (Real.Gamma_add_one (s := -θ) (by linarith [h.one_lt]))
  have hcdf (v : ℝ) (hv : 0 < v) :
      (Q : Measure ℝ).real (Set.Iic v) =
        Real.exp ((1 / (γ ^ θ * Real.Gamma (1 - θ))) * v ^ (-θ)) := by
    rw [show (Q : Measure ℝ).real (Set.Iic v) = _ from
      attachedSizeLimit_maxJump_real_Iic θ γ v hg,
      min_eq_left hθ.le, measureReal_def,
      BGW.StableTrees.stableProcessLaw_maxJump_le ⟨h.one_lt, hθ⟩ (by norm_num) (mul_pos hg hv),
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 1
    rw [BGW.Probability.Stable.levyConst, hG, Real.mul_rpow hg.le hv.le,
      Real.rpow_neg hg.le]
    simp only [one_mul, div_eq_mul_inv, mul_inv_rev, inv_neg]
    ring
  have hc : ContinuousAt (ProbabilityTheory.cdf (Q : Measure ℝ)) u := by
    have he : (fun v => Real.exp ((1 / (γ ^ θ * Real.Gamma (1 - θ))) * v ^ (-θ)))
        =ᶠ[𝓝 u] ProbabilityTheory.cdf (Q : Measure ℝ) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [ProbabilityTheory.cdf_eq_real, hcdf v hv]
    apply ContinuousAt.congr _ he
    exact Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hu.ne')))
  have hlim := attachedSizeMax_Iic_tendsto_of_noAtom h hγ hB hu
    (nongenericAttachedForest_singleton_zero_of_continuousAt_cdf hc)
  change Tendsto _ atTop (𝓝 ((Q : Measure ℝ).real (Set.Iic u))) at hlim
  rwa [hcdf u hu] at hlim

/-- The source constant is the stable maximum-jump CDF at `γu`. No index premise is needed. -/
theorem exp_frechet_eq_stableMaxJumpCDF {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) :
    Real.exp ((1 / (γ ^ θ * Real.Gamma (1 - θ))) * u ^ (-θ)) =
      stableMaxJumpCDF θ (γ * u) := by
  rw [stableMaxJumpCDF, ite_eq_left (mul_pos hγ hu), Real.mul_rpow hγ.le hu.le]
  congr 1
  rw [Real.rpow_neg hγ.le]
  simp only [one_div, mul_inv_rev]
  ring

end

end BGW.LocallyFinite
