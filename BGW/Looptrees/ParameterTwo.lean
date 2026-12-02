/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.StableConvergence
public import BGW.Looptrees.ExcursionQuotient
public import BGW.ContinuumTrees.CodingGH
public import BGW.ContinuumTrees.VervaatBridge
public import BGW.StableTrees.BrownianExcursion
public import BGW.StableTrees.BrownianPair
public import BGW.StableTrees.StraddlingExcursionLaw
public import Mathlib.MeasureTheory.Measure.Tight
import BGW.Looptrees.ParameterTwoAux
import BGW.Looptrees.ParameterTwoAuxFeller
import BGW.Looptrees.ParameterTwoAuxProduct
import BGW.Looptrees.ParameterTwoAuxGH
import BGW.Looptrees.ParameterTwoAuxWindow
import BGW.Looptrees.ParameterTwoAuxModulus
import BGW.Looptrees.ParameterTwoAuxEvaluation
import BGW.Looptrees.ParameterTwoAuxBranches
import BGW.Looptrees.ParameterTwoAuxBridge
import BGW.Looptrees.ParameterTwoRecordPrefix
import BGW.Skorokhod.ContinuousEmbedding
import BGW.Skorokhod.Measurable
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau
import BGW.StableTrees.StableProcessBrownian

/-!
# Stable looptrees at parameter two

This interface states convergence of the stable process and its normalized excursion as the
index tends to two, uniform convergence of the loop pseudometric, and the resulting
Gromov--Hausdorff limit. At index two the stable laws already have their Brownian
identifications. The final tree is coded by half the height coordinate of `excLaw 2`, which is
the project's established representation of `½ · 𝒯₂` for this source.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees

open BGW.ContinuumTrees GromovHausdorff

attribute [local instance] ghMeasurableSpace ghBorelSpace

/-- The real-valued start and end of the excursion straddling time `t`. For positive `t` and
`1 < θ ≤ 2`, these are `(g_t,d_t)` almost surely under `stableLocalLaw θ`, as described by
`ae_straddle_zero_description`. The inherited passage-time totalization sends an infinite start
or end to zero. -/
noncomputable def straddlingEndpoints (t : ℝ≥0) (f : DLoc) : ℝ × ℝ :=
  ((straddleStart t f : ℝ), (straddleEnd t f : ℝ))

/-- The law of `(g_t,d_t)` under the stable local law. Its source domain is positive `t` and
`1 < θ ≤ 2`. Outside the stable index range it is the Dirac law at `(0,0)`. The distinct
start--lifetime law `(g,ζ) = (g,d-g)` is called `straddleLaw`. -/
noncomputable def straddlingEndpointLaw (θ : ℝ) (t : ℝ≥0) :
    ProbabilityMeasure (ℝ × ℝ) :=
  (stableLocalLaw θ).map (straddlingEndpoints t)

open Classical in
/-- The loop pseudometric as a continuous function of two times, with zero fallback away from
loop excursions. -/
noncomputable def loopPseudometric (f : D 1 ℝ) : C(unitInterval × unitInterval, ℝ) :=
  if h : IsLoopExcursion f then
    ⟨fun p => excursionLoopDist f p.1 p.2, continuous_excursionLoopDist f h⟩
  else 0

/-- The continuous-tree pseudometric `d_e` on pairs of coding times. -/
noncomputable def codingPseudometric (e : C(unitInterval, ℝ)) :
    C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p => Coding.codingDist e p.1 p.2, Coding.continuous_codingDist e⟩

/-- Law of the continuous loop pseudometric at stable index `θ`. The source uses `1 < θ < 2`;
the excursion-law totalization defines it at other indices. At index two this is the point
mass at the zero pseudometric, while the left limit has the separate Brownian target. -/
noncomputable def loopPseudometricLaw (θ : ℝ) :
    ProbabilityMeasure C(unitInterval × unitInterval, ℝ) :=
  (levyExcLaw θ).map loopPseudometric

/-- The Brownian target `d_e / √2`, written with the source coefficient `√2 / 2`. -/
noncomputable def brownianLoopPseudometricLaw :
    ProbabilityMeasure C(unitInterval × unitInterval, ℝ) :=
  BGW.ContinuumTrees.VervaatBridge.law.map
    (fun e => (Real.sqrt 2 / 2 : ℝ) • codingPseudometric e)

open Classical in
/-- A unit-horizon path viewed on all nonnegative times, with value zero strictly after one. -/
noncomputable def zeroExtendedExcursion (f : D 1 ℝ) (t : ℝ≥0) : ℝ :=
  if h : (t : ℝ) ≤ 1 then f ⟨t, t.2, h⟩ else 0

/-- The endpoint observation is measurable, so its probability pushforward agrees with measure
pushforward rather than a junk map. -/
theorem measurable_straddlingEndpoints (t : ℝ≥0) : Measurable (straddlingEndpoints t) := by
  exact LooptreeBrownianLimit.measurable_straddlingEndpoints_aux t

/-- The totalized continuous loop-pseudometric observation is measurable. -/
theorem measurable_loopPseudometric : Measurable loopPseudometric := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  classical
  have heq : (fun f => loopPseudometric f p) = fun f =>
      if IsLoopExcursion f then excursionLoopDist f p.1 p.2 else (0 : ℝ) := by
    funext f
    simp only [loopPseudometric]
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite measurableSet_isLoopExcursion
    (measurable_excursionLoopDist_at (f := fun f => f) (s := fun _ => p.1)
      (t := fun _ => p.2) measurable_id measurable_const measurable_const) measurable_const

/-- The continuous-tree pseudometric depends continuously on its coding function for the uniform
topologies. -/
theorem continuous_codingPseudometric : Continuous codingPseudometric := by
  apply LipschitzWith.continuous (K := 4)
  apply LipschitzWith.of_dist_le_mul
  intro e g
  rw [ContinuousMap.dist_le (by positivity)]
  intro p
  rw [Real.dist_eq, dist_eq_norm e g]
  norm_num only [NNReal.coe_ofNat]
  simpa only [codingPseudometric, ContinuousMap.coe_mk, Real.norm_eq_abs]
    using Coding.abs_codingDist_sub_le_norm e g p.1 p.2

/-- On a genuine loop excursion, the packaged pseudometric is exactly `excursionLoopDist`. -/
theorem loopPseudometric_eq_excursionLoopDist (f : D 1 ℝ) (hf : IsLoopExcursion f) :
    loopPseudometric f =
      ⟨fun p => excursionLoopDist f p.1 p.2, continuous_excursionLoopDist f hf⟩ := by
  simp [loopPseudometric, hf]

/-- Stable processes on every positive finite horizon converge in Skorokhod law to the index-two
stable process, hence to `√2` times Brownian motion by `stableProcessLaw_two`. This extends
[CurienKortchemski2014], eq. (cvB), to an arbitrary positive finite horizon. -/
theorem tendsto_stableProcessLaw_at_two_of_pos {T : ℝ} (hT : 0 < T) :
    Tendsto (fun θ => stableProcessLaw θ T) (𝓝[<] 2) (𝓝 (stableProcessLaw 2 T)) := by
  exact LooptreeBrownianLimit.tendsto_stableProcessLaw_at_two_aux hT

/-- Stable processes on the unit horizon converge in Skorokhod law to the index-two stable
process, hence to `√2` times Brownian motion by `stableProcessLaw_two`, as in
[CurienKortchemski2014], eq. (cvB). -/
theorem tendsto_stableProcessLaw_at_two :
    Tendsto (fun θ => stableProcessLaw θ 1) (𝓝[<] 2) (𝓝 (stableProcessLaw 2 1)) := by
  exact tendsto_stableProcessLaw_at_two_of_pos zero_lt_one

/-- Compact-horizon marginals of the local stable laws converge weakly at index two. -/
theorem tendsto_stableLocalLaw_at_two (T : ℝ≥0) :
    Tendsto (fun θ => (stableLocalLaw θ).map (DLoc.restrict T)) (𝓝[<] 2)
      (𝓝 ((stableLocalLaw 2).map (DLoc.restrict T))) := by
  by_cases hT : T = 0
  · subst T
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ =>
        (stableLocalLaw 2).map (DLoc.restrict 0)) (𝓝[<] 2) _).congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (1 : ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with θ hθ2 hθ1
    apply Subtype.ext
    change Measure.map (DLoc.restrict 0) (stableLocalLaw 2 : Measure DLoc) =
      Measure.map (DLoc.restrict 0) (stableLocalLaw θ : Measure DLoc)
    rw [map_restrict_zero_stableLocalLaw ⟨hθ1, hθ2.le⟩,
      map_restrict_zero_stableLocalLaw (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2),
      stableProcessLaw_zero, stableProcessLaw_zero]
  · have hTpos : 0 < T := lt_of_le_of_ne T.2 (Ne.symm hT)
    have hTreal : 0 < (T : ℝ) := hTpos
    rw [stableLocalLaw_restrict (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2) hTpos]
    apply (tendsto_stableProcessLaw_at_two_of_pos hTreal).congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (1 : ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with θ hθ2 hθ1
    exact (stableLocalLaw_restrict ⟨hθ1, hθ2.le⟩ hTpos).symm

/-- The stable process laws along every source-range sequence approaching two from below have a
tight range. This is the sequence-tightness form of the modulus argument in
[CurienKortchemski2014], proof of `prop:cve`. `_hq` keeps every sequence term in the source
domain. -/
@[nolint unusedArguments]
theorem isTightMeasureSet_stableProcessLaw_near_two
    (q : ℕ → ℝ) (_hq : ∀ n, q n ∈ Set.Ioo 1 2) (hqt : Tendsto q atTop (𝓝[<] 2)) :
    IsTightMeasureSet
      (Set.range fun n => (stableProcessLaw (q n) 1 : Measure (D 1 ℝ))) := by
  let P : ℕ → ProbabilityMeasure (D 1 ℝ) := fun n => stableProcessLaw (q n) 1
  have hlim : Tendsto P atTop (𝓝 (stableProcessLaw 2 1)) :=
    tendsto_stableProcessLaw_at_two.comp hqt
  have hc : IsCompact (insert (stableProcessLaw 2 1) (Set.range P)) :=
    hlim.isCompact_insert_range
  have htight := (BGW.Skorokhod.isTightMeasureSet_iff_isCompact_closure_D
    (E := ℝ) (T := 1) (insert (stableProcessLaw 2 1) (Set.range P))).2 (by
      rw [hc.isClosed.closure_eq]
      exact hc)
  apply htight.subset
  rintro _ ⟨n, rfl⟩
  exact ⟨P n, mem_insert_of_mem _ (mem_range_self n), rfl⟩

/-- Along every stable-index sequence approaching two, the local stable processes have a shared
coupling with exact `DLoc` marginals and almost-sure uniform convergence on every finite horizon.
This single coupling supplies the moving straddling window as well as every fixed-horizon limit.
`_hq` keeps every sequence term in the source domain. -/
@[nolint unusedArguments]
theorem exists_uniform_coupling_stableLocalLaw_at_two
    (q : ℕ → ℝ) (_hq : ∀ n, q n ∈ Set.Ioo 1 2) (hqt : Tendsto q atTop (𝓝[<] 2)) :
    ∃ (X : ℕ → unitInterval → DLoc) (Y : unitInterval → DLoc),
      (∀ n, Measurable (X n)) ∧ Measurable Y ∧
      (∀ n, Measure.map (X n) (volume : Measure unitInterval) =
        (stableLocalLaw (q n) : Measure DLoc)) ∧
      Measure.map Y (volume : Measure unitInterval) = (stableLocalLaw 2 : Measure DLoc) ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ T : ℝ≥0,
        Tendsto (fun n => ⨆ t : Set.Icc (0 : ℝ) (T : ℝ),
          dist (DLoc.restrict T (X n ω) t) (DLoc.restrict T (Y ω) t)) atTop (𝓝 0) := by
  apply LooptreeBrownianLimit.exists_uniform_coupling_DLoc_of_tendsto_restrict
    (μ := fun n => stableLocalLaw (q n)) (ν := stableLocalLaw 2)
  · intro T
    exact (tendsto_stableLocalLaw_at_two T).comp hqt
  · intro n
    have hn : 0 < (((n : ℝ) + 1 : ℝ)) := by positivity
    rw [LooptreeBrownianLimit.localMarginal_stableLocalLaw_two n]
    exact ae_mem_range_ofContinuous_stableProcessLaw_two hn

/-- On a shared local-path coupling at index two, the straddling endpoints and the normalized
excursion converge almost surely, and the limiting lifetime is positive. -/
theorem LooptreeBrownianLimit.ae_straddling_transfer_of_uniform_coupling
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Ioo 1 2) (hqt : Tendsto q atTop (𝓝 2))
    {X : ℕ → unitInterval → DLoc} {Y : unitInterval → DLoc}
    (hXm : ∀ n, Measurable (X n)) (hYm : Measurable Y)
    (hXlaw : ∀ n, Measure.map (X n) (volume : Measure unitInterval) =
      (stableLocalLaw (q n) : Measure DLoc))
    (hYlaw : Measure.map Y (volume : Measure unitInterval) = (stableLocalLaw 2 : Measure DLoc))
    (hXY : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ T : ℝ≥0,
      Tendsto (fun n => ⨆ t : Icc (0 : ℝ) (T : ℝ),
        dist (DLoc.restrict T (X n ω) t) (DLoc.restrict T (Y ω) t)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => straddleStart 1 (X n ω)) atTop (𝓝 (straddleStart 1 (Y ω))) ∧
      Tendsto (fun n => straddleEnd 1 (X n ω)) atTop (𝓝 (straddleEnd 1 (Y ω))) ∧
      0 < straddleLife 1 (Y ω) ∧
      Tendsto (fun n => excursionRestrict 1 (normalizeExc (q n) (straddlingExcursion 1 (X n ω))))
        atTop (𝓝 (excursionRestrict 1 (normalizeExc 2 (straddlingExcursion 1 (Y ω))))) :=
  LooptreeBrownianLimit.ae_straddling_transfer hq hqt hXm hYm hXlaw hYlaw hXY

/-- The start and end of the straddling excursion converge jointly at the Brownian endpoint. -/
theorem tendsto_straddlingEndpointLaw_at_two :
    Tendsto (fun θ => straddlingEndpointLaw θ 1) (𝓝[<] 2)
      (𝓝 (straddlingEndpointLaw 2 1)) := by
  apply LooptreeBrownianLimit.tendsto_two_of_Ioo_sequences
  intro q hq hqt
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hXY⟩ :=
    exists_uniform_coupling_stableLocalLaw_at_two q hq hqt
  let F := straddlingEndpoints 1
  have hF := measurable_straddlingEndpoints 1
  have hlim := LooptreeBrownianLimit.ae_straddling_transfer hq (hqt.mono_right nhdsWithin_le_nhds)
    hX hY hXlaw hYlaw hXY
  have hconv := tendstoInDistribution_of_ae_tendsto
    (fun n => (hF.comp (hX n)).aemeasurable) (hF.comp hY).aemeasurable (by
      filter_upwards [hlim] with ω ⟨hg, hd, _, _⟩
      exact ((NNReal.continuous_coe.continuousAt.tendsto.comp hg).prodMk_nhds
        (NNReal.continuous_coe.continuousAt.tendsto.comp hd) :
        Tendsto (fun n => F (X n ω)) atTop (𝓝 (F (Y ω)))))
  have hmap (Z : unitInterval → DLoc) (hZ : Measurable Z) {θ : ℝ}
      (hZlaw : Measure.map Z volume = (stableLocalLaw θ : Measure DLoc)) :
      (⟨Measure.map (F ∘ Z) volume, inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)) =
        straddlingEndpointLaw θ 1 := by
    apply Subtype.ext
    change Measure.map (F ∘ Z) volume = Measure.map F (stableLocalLaw θ : Measure DLoc)
    rw [← Measure.map_map hF hZ, hZlaw]
  have heq : (fun n => (⟨Measure.map (F ∘ X n) volume, inferInstance⟩ :
      ProbabilityMeasure (ℝ × ℝ))) = fun n => straddlingEndpointLaw (q n) 1 :=
    funext fun n => hmap (X n) (hX n) (hXlaw n)
  rw [← heq, ← hmap Y hY hYlaw]
  exact hconv.tendsto

/-- The normalized stable excursions converge in Skorokhod law to `√2` times the normalized
Brownian excursion, represented by the index-two law: [CurienKortchemski2014],
`prop:cve`. -/
theorem tendsto_levyExcLaw_at_two :
    Tendsto levyExcLaw (𝓝[<] 2) (𝓝 (levyExcLaw 2)) := by
  let : OpensMeasurableSpace (D 1 ℝ) :=
    @BorelSpace.opensMeasurable (D 1 ℝ) _ _ BGW.Skorokhod.instBorelSpace
  apply LooptreeBrownianLimit.tendsto_two_of_Ioo_sequences
  intro q hq hqt
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hXY⟩ :=
    exists_uniform_coupling_stableLocalLaw_at_two q hq hqt
  let F (θ : ℝ) (f : DLoc) : D 1 ℝ :=
    excursionRestrict 1 (normalizeExc θ (straddlingExcursion 1 f))
  have hF {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
      AEMeasurable (F θ) (stableLocalLaw θ : Measure DLoc) :=
    (measurable_excursionRestrict 1).comp_aemeasurable (aemeasurable_straddleData hθ 1).snd
  have hp (n : ℕ) : 1 < q n ∧ q n ≤ 2 := ⟨(hq n).1, (hq n).2.le⟩
  have hp₂ : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  have hm {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (Z : unitInterval → DLoc) (hZ : Measurable Z)
      (hZlaw : Measure.map Z volume = (stableLocalLaw θ : Measure DLoc)) :
      AEMeasurable (F θ ∘ Z) (volume : Measure unitInterval) :=
    (hZlaw.symm ▸ hF hθ).comp_measurable hZ
  have hmap {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (Z : unitInterval → DLoc) (hZ : Measurable Z)
      (hZlaw : Measure.map Z volume = (stableLocalLaw θ : Measure DLoc)) :
      (⟨Measure.map (F θ ∘ Z) volume, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ)) =
        levyExcLaw θ := by
    apply Subtype.ext
    change Measure.map (F θ ∘ Z) volume = (levyExcLaw θ : Measure (D 1 ℝ))
    have hFm : AEMeasurable (F θ) (Measure.map Z (volume : Measure unitInterval)) := by
      rw [hZlaw]
      exact hF hθ
    rw [← hFm.map_map_of_aemeasurable hZ.aemeasurable, hZlaw]
    exact map_straddling_restrict_eq_levyExcLaw hθ (t := 1) (by simp)
  have hlim := LooptreeBrownianLimit.ae_straddling_transfer hq (hqt.mono_right nhdsWithin_le_nhds)
    hX hY hXlaw hYlaw hXY
  have hconv := tendstoInDistribution_of_ae_tendsto (E := D 1 ℝ)
    (X := fun n => F (q n) ∘ X n) (Z := F 2 ∘ Y)
    (fun n => hm (hp n) (X n) (hX n) (hXlaw n)) (hm hp₂ Y hY hYlaw)
    (hlim.mono fun _ h => h.2.2.2)
  have heq : (fun n => (⟨Measure.map (F (q n) ∘ X n) volume, inferInstance⟩ :
      ProbabilityMeasure (D 1 ℝ))) = fun n => levyExcLaw (q n) :=
    funext fun n => hmap (hp n) (X n) (hX n) (hXlaw n)
  rw [← heq, ← hmap hp₂ Y hY hYlaw]
  exact hconv.tendsto

/-- Along every stable-index sequence approaching two, the normalized excursions have a coupling
with exact Skorokhod-space marginals and almost-sure uniform convergence on `[0,1]`. Their zero
extensions after time one also converge uniformly on every compact horizon. `_hq` keeps every
sequence term in the source domain. -/
@[nolint unusedArguments]
theorem exists_uniform_coupling_levyExcLaw_at_two
    (q : ℕ → ℝ) (_hq : ∀ n, q n ∈ Set.Ioo 1 2) (hqt : Tendsto q atTop (𝓝[<] 2)) :
    ∃ (X : ℕ → unitInterval → D 1 ℝ) (Y : unitInterval → D 1 ℝ),
      (∀ n, Measurable (X n)) ∧ Measurable Y ∧
      (∀ n, Measure.map (X n) (volume : Measure unitInterval) =
        (levyExcLaw (q n) : Measure (D 1 ℝ))) ∧
      Measure.map Y (volume : Measure unitInterval) = (levyExcLaw 2 : Measure (D 1 ℝ)) ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval),
        (Tendsto (fun n => ⨆ t, dist (X n ω t) (Y ω t)) atTop (𝓝 0)) ∧
        ∀ T : ℝ≥0, Tendsto (fun n => ⨆ t : Set.Icc (0 : ℝ≥0) T,
          dist (zeroExtendedExcursion (X n ω) t) (zeroExtendedExcursion (Y ω) t))
          atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => levyExcLaw (q n)) atTop (𝓝 (levyExcLaw 2)) :=
    tendsto_levyExcLaw_at_two.comp hqt
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Skorokhod.exists_tendsto_ae_of_tendsto_D hlim
  have hQ : ∀ᵐ f ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      f ∈ Set.range (ofContinuous : C(unitInterval, ℝ) → D 1 ℝ) := by
    rw [BrownianIdentification.levyExcLaw_two]
    have hc : MeasurableSet (Set.range (ofContinuous : C(unitInterval, ℝ) → D 1 ℝ)) :=
      BGW.Skorokhod.isClosedEmbedding_ofContinuous.isClosed_range.measurableSet
    have hm : Measurable (fun e : C(unitInterval, ℝ) =>
        ofContinuous (T := 1) (Real.sqrt 2 • e)) :=
      BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp
        (continuous_id.const_smul (Real.sqrt 2)).measurable
    apply (ae_map_iff hm.aemeasurable hc).2
    exact Eventually.of_forall fun e => ⟨Real.sqrt 2 • e, rfl⟩
  rw [← hYlaw] at hQ
  have hYc : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Y ω ∈ Set.range (ofContinuous : C(unitInterval, ℝ) → D 1 ℝ) :=
    ae_of_ae_map hYm.aemeasurable hQ
  refine ⟨X, Y, hXm, hYm, hXlaw, hYlaw, ?_⟩
  filter_upwards [hXY, hYc] with ω hlim ⟨e, he⟩
  rw [← he] at hlim ⊢
  have hu : Tendsto (fun n => ⨆ t, dist (X n ω t) (ofContinuous e t)) atTop (𝓝 0) :=
    tendsto_iSup_dist_of_tendsto_ofContinuous hlim
  refine ⟨hu, fun T => ?_⟩
  let _ : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, by simp⟩⟩
  have hle (n : ℕ) : (⨆ t : Set.Icc (0 : ℝ≥0) T,
      dist (zeroExtendedExcursion (X n ω) t)
        (zeroExtendedExcursion (ofContinuous e) t)) ≤
      ⨆ t : unitInterval, dist (X n ω t) (ofContinuous e t) := by
    have hb : BddAbove (Set.range fun t : unitInterval =>
        dist (X n ω t) (ofContinuous e t)) :=
      bddAbove_range_dist (X n ω) (ofContinuous e) (OrderIso.refl _)
    apply ciSup_le
    intro t
    by_cases ht : ((t : ℝ≥0) : ℝ) ≤ 1
    · let s : unitInterval := ⟨((t : ℝ≥0) : ℝ), NNReal.coe_nonneg _, ht⟩
      have hs : dist (zeroExtendedExcursion (X n ω) t)
          (zeroExtendedExcursion (ofContinuous e) t) =
          dist (X n ω s) (ofContinuous e s) := by
        simp [zeroExtendedExcursion, ht, s]
      rw [hs]
      exact le_ciSup hb s
    · have hz : (0 : ℝ) ≤ ⨆ t : unitInterval, dist (X n ω t) (ofContinuous e t) :=
        le_ciSup_of_le hb 0 dist_nonneg
      simpa [zeroExtendedExcursion, ht] using hz
  apply squeeze_zero (fun n => ?_) hle hu
  have hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T =>
      dist (zeroExtendedExcursion (X n ω) t)
        (zeroExtendedExcursion (ofContinuous e) t)) := by
    have hbUnit : BddAbove (Set.range fun t : unitInterval =>
        dist (X n ω t) (ofContinuous e t)) :=
      bddAbove_range_dist (X n ω) (ofContinuous e) (OrderIso.refl _)
    apply (hbUnit.union (bddAbove_singleton (a := (0 : ℝ)))).mono
    rintro x ⟨t, rfl⟩
    by_cases ht : ((t : ℝ≥0) : ℝ) ≤ 1
    · let s : unitInterval := ⟨((t : ℝ≥0) : ℝ), NNReal.coe_nonneg _, ht⟩
      exact Or.inl ⟨s, by simp [zeroExtendedExcursion, ht, s]⟩
    · exact Or.inr (by simp [zeroExtendedExcursion, ht])
  exact le_ciSup_of_le hb ⟨0, by simp⟩ dist_nonneg

/-- The loop pseudometrics converge in law for the uniform topology on `[0,1]²` to
`d_e / √2`, following [CurienKortchemski2014], proof of `thm:1and2`(ii). -/
theorem tendsto_loopPseudometricLaw_at_two :
    Tendsto loopPseudometricLaw (𝓝[<] 2) (𝓝 brownianLoopPseudometricLaw) := by
  have hjump (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun θ => (levyExcLaw θ : Measure (D 1 ℝ)) {f | ε ≤ maxJump f})
        (𝓝[<] 2) (𝓝 0) := by
    let : OpensMeasurableSpace (D 1 ℝ) :=
      @BorelSpace.opensMeasurable (D 1 ℝ) _ _ BGW.Skorokhod.instBorelSpace
    have hclosed : IsClosed {f : D 1 ℝ | ε ≤ maxJump f} :=
      isClosed_le continuous_const lipschitzWith_two_maxJump.continuous
    have hzero : (levyExcLaw 2 : Measure (D 1 ℝ)) {f | ε ≤ maxJump f} = 0 := by
      rw [BrownianIdentification.levyExcLaw_two]
      have hm : Measurable (fun e : C(unitInterval, ℝ) =>
          ofContinuous (T := 1) (Real.sqrt 2 • e)) :=
        BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp
          (continuous_id.const_smul (Real.sqrt 2)).measurable
      rw [Measure.map_apply hm hclosed.measurableSet]
      suffices h :
          (fun e : C(unitInterval, ℝ) => ofContinuous (T := 1) (Real.sqrt 2 • e)) ⁻¹'
            {f | ε ≤ maxJump f} = ∅ by rw [h, measure_empty]
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hc : Continuous (ofContinuous (T := 1) (Real.sqrt 2 • e)) :=
        (Real.sqrt 2 • e).continuous
      change ε ≤ maxJump (ofContinuous (T := 1) (Real.sqrt 2 • e)) at he
      rw [maxJump_eq_zero_of_continuous hc] at he
      exact hε.not_ge he
    apply tendsto_of_le_liminf_of_limsup_le (show (0 : ℝ≥0∞) ≤ _ from zero_le)
    simpa only [hzero] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_levyExcLaw_at_two hclosed
  have tendsto_random_pair_loop_error_at_two (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun θ => ((levyExcLaw θ : Measure (D 1 ℝ)).prod
        (volume : Measure (unitInterval × unitInterval)))
        {z | ε ≤ |loopPseudometric z.1 z.2 - LooptreeBrownianLimit.halfExcursionCoding z.1 z.2|})
        (𝓝[<] 2) (𝓝 0) := by
    have hbranch := LooptreeBrownianLimit.tendsto_ancestral_branch_error_at_two (ε / 3) (by positivity)
    have hbig := hjump (2 * (ε / 3)) (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hbranch.add hbranch).add hbig)
      (Eventually.of_forall fun _ => by exact zero_le) ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (one_lt_two : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
      with θ hθ₂ hθ₁
    have hgood : ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)), f ∈ goodLoopExcursions :=
      (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
        (levyExcLaw_goodLoopExcursions ⟨hθ₁, hθ₂⟩)
    exact LooptreeBrownianLimit.measure_pair_stop_error_le _ loopPseudometric (hgood.mono fun _ h => h.1)
      (fun f hf p => by rw [loopPseudometric_eq_excursionLoopDist f hf]; rfl) hε
  apply LooptreeBrownianLimit.tendsto_two_of_Ioo_sequences
  intro q hq hqt
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hXY⟩ :=
    exists_uniform_coupling_levyExcLaw_at_two q hq hqt
  let E := C(unitInterval, ℝ)
  let J : E → D 1 ℝ := ofContinuous
  let Q := BGW.ContinuumTrees.VervaatBridge.law
  let S (e : E) := Real.sqrt 2 • e
  have hS : Measurable S := (continuous_id.const_smul (Real.sqrt 2)).measurable
  have hJ : MeasurableEmbedding J :=
    BGW.Skorokhod.isClosedEmbedding_ofContinuous.measurableEmbedding
  obtain ⟨F, hF, hFJ⟩ := hJ.exists_measurable_extend (g := id) measurable_id (fun _ => ⟨0⟩)
  have hleft (e : E) : F (J e) = e := congrFun hFJ e
  have hm : Measurable (J ∘ S) := hJ.measurable.comp hS
  have hYlaw' : Measure.map Y (volume : Measure unitInterval) =
      Measure.map (J ∘ S) (Q : Measure E) := hYlaw.trans BrownianIdentification.levyExcLaw_two
  have hYc : ∀ᵐ ω ∂(volume : Measure unitInterval), J (F (Y ω)) = Y ω := by
    apply ae_of_ae_map (p := fun f => J (F f) = f) hY.aemeasurable
    rw [hYlaw']
    refine (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun (hJ.measurable.comp hF) measurable_id)).mpr ?_
    exact Eventually.of_forall fun e => congrArg J (hleft (S e))
  have hYmap : Measure.map (F ∘ Y) (volume : Measure unitInterval) =
      Measure.map S (Q : Measure E) := by
    rw [← Measure.map_map hF hY, hYlaw', Measure.map_map hF hm]
    congr 1
    exact funext fun e => hleft (S e)
  have hgood (n : ℕ) :
      ∀ᵐ ω ∂(volume : Measure unitInterval), IsLoopExcursion (X n ω) := by
    apply ae_of_ae_map (hX n).aemeasurable
    rw [hXlaw n]
    have hgood' : ∀ᵐ f ∂(levyExcLaw (q n) : Measure (D 1 ℝ)), f ∈ goodLoopExcursions :=
      (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
        (levyExcLaw_goodLoopExcursions (hq n))
    exact hgood'.mono fun _ h => h.1
  let c (e : E) := (1 / 2 : ℝ) • codingPseudometric e
  have hc : Measurable c := (continuous_codingPseudometric.const_smul (1 / 2 : ℝ)).measurable
  have hcode (e : E) (p : unitInterval × unitInterval) :
      c e p = Coding.codingDist e p.1 p.2 / 2 := by
    change (1 / 2) * Coding.codingDist e p.1 p.2 = _
    ring
  have hconv := LooptreeBrownianLimit.tendstoInDistribution_of_loop_pair_error X (F ∘ Y)
    loopPseudometric c hX (hF.comp hY) measurable_loopPseudometric hc (ae_all_iff.mpr hgood)
    (fun f hf p => by rw [loopPseudometric_eq_excursionLoopDist f hf]; rfl) hcode (by
      filter_upwards [hXY, hYc] with ω hω heq
      have heval (u : unitInterval) : F (Y ω) u = Y ω u :=
        congrArg (fun f : D 1 ℝ => f u) heq
      simpa only [Function.comp_apply, heval] using hω.1)
    (fun ε hε => by
      apply ((tendsto_random_pair_loop_error_at_two ε hε).comp hqt).congr'
      filter_upwards with n
      change ((levyExcLaw (q n) : Measure (D 1 ℝ)).prod _)
          {z | ε ≤ |loopPseudometric z.1 z.2 - LooptreeBrownianLimit.halfExcursionCoding z.1 z.2|} = _
      rw [hXlaw n])
  have hleftLaw (n : ℕ) : Measure.map (loopPseudometric ∘ X n) (volume : Measure unitInterval) =
      (loopPseudometricLaw (q n) : Measure C(unitInterval × unitInterval, ℝ)) := by
    change Measure.map (loopPseudometric ∘ X n) volume =
      Measure.map loopPseudometric (levyExcLaw (q n) : Measure (D 1 ℝ))
    rw [← Measure.map_map measurable_loopPseudometric (hX n), hXlaw n]
  have hrightLaw : Measure.map (c ∘ (F ∘ Y)) (volume : Measure unitInterval) =
      (brownianLoopPseudometricLaw : Measure C(unitInterval × unitInterval, ℝ)) := by
    rw [← Measure.map_map hc (hF.comp hY), hYmap, Measure.map_map hc hS]
    change Measure.map (c ∘ S) (Q : Measure E) =
      Measure.map (fun e => (Real.sqrt 2 / 2 : ℝ) • codingPseudometric e) (Q : Measure E)
    rw [show c ∘ S = fun e => (Real.sqrt 2 / 2 : ℝ) • codingPseudometric e from by
      funext e
      ext p
      change c (S e) p = _
      rw [hcode]
      change Coding.codingDist (Real.sqrt 2 • e) p.1 p.2 / 2 =
        (Real.sqrt 2 / 2) * Coding.codingDist e p.1 p.2
      rw [Coding.codingDist_smul e _ (Real.sqrt_nonneg _)]
      ring]
  let P n : ProbabilityMeasure C(unitInterval × unitInterval, ℝ) :=
    ⟨Measure.map (loopPseudometric ∘ X n) (volume : Measure unitInterval), inferInstance⟩
  let L : ProbabilityMeasure C(unitInterval × unitInterval, ℝ) :=
    ⟨Measure.map (c ∘ F ∘ Y) (volume : Measure unitInterval), inferInstance⟩
  have hP : P = fun n => loopPseudometricLaw (q n) :=
    funext fun n => Subtype.ext (hleftLaw n)
  have hL : L = brownianLoopPseudometricLaw := Subtype.ext hrightLaw
  have ht : Tendsto P atTop (𝓝 L) := hconv.tendsto
  rwa [hP, hL] at ht

/-- The continuous loop-pseudometric laws along every source-range sequence approaching two from
below have a tight range for the uniform topology. This is the sequence-tightness form of the
modulus argument in [CurienKortchemski2014], proof of `thm:1and2`(ii). -/
theorem isTightMeasureSet_loopPseudometricLaw_near_two
    (q : ℕ → ℝ) (hq : ∀ n, q n ∈ Set.Ioo 1 2) (hqt : Tendsto q atTop (𝓝[<] 2)) :
    IsTightMeasureSet (Set.range fun n =>
      (loopPseudometricLaw (q n) : Measure C(unitInterval × unitInterval, ℝ))) := by
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hXY⟩ :=
    exists_uniform_coupling_levyExcLaw_at_two q hq hqt
  have hgood (n : ℕ) :
      ∀ᵐ ω ∂(volume : Measure unitInterval), X n ω ∈ goodLoopExcursions := by
    apply ae_of_ae_map (hX n).aemeasurable
    rw [hXlaw n]
    exact (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
      (levyExcLaw_goodLoopExcursions (hq n))
  have hYc : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Y ω ∈ Set.range (ofContinuous : C(unitInterval, ℝ) → D 1 ℝ) := by
    apply ae_of_ae_map hY.aemeasurable
    rw [hYlaw, BrownianIdentification.levyExcLaw_two]
    have hm : Measurable (fun e : C(unitInterval, ℝ) =>
        ofContinuous (T := 1) (Real.sqrt 2 • e)) :=
      BGW.ContinuumTrees.BrownianD.measurable_ofContinuous.comp
        (continuous_id.const_smul (Real.sqrt 2)).measurable
    exact (ae_map_iff hm.aemeasurable
      BGW.Skorokhod.isClosedEmbedding_ofContinuous.isClosed_range.measurableSet).2
      (Eventually.of_forall fun e => ⟨Real.sqrt 2 • e, rfl⟩)
  let d n := loopPseudometric ∘ X n
  have hd n : Measurable (d n) := measurable_loopPseudometric.comp (hX n)
  have hcompact : ∀ᵐ ω ∂(volume : Measure unitInterval),
      IsCompact (closure (Set.range fun n => d n ω)) := by
    filter_upwards [ae_all_iff.mpr hgood, hYc, hXY] with ω hω ⟨g, hg⟩ hlim
    let e n := ⨆ u, dist (X n ω u) (Y ω u)
    refine LooptreeBrownianLimit.isCompact_closure_range_loopDistances (fun n => X n ω)
      (fun n => (hω n).1) g e hlim.1 (fun n u => ?_) (fun n => d n ω) (fun n p => ?_)
    · have hb := bddAbove_range_dist (X n ω) (Y ω) (OrderIso.refl _)
      change dist (X n ω u) (ofContinuous g u) ≤ e n
      rw [hg]
      exact le_ciSup hb u
    · rw [show d n ω = loopPseudometric (X n ω) from rfl,
        loopPseudometric_eq_excursionLoopDist _ (hω n).1]
      rfl
  apply (LooptreeBrownianLimit.isTightMeasureSet_map_of_ae_compact_range d hd hcompact).subset
  rintro _ ⟨n, rfl⟩
  refine ⟨n, ?_⟩
  change Measure.map (loopPseudometric ∘ X n) volume =
    Measure.map loopPseudometric (levyExcLaw (q n) : Measure (D 1 ℝ))
  rw [← Measure.map_map measurable_loopPseudometric (hX n), hXlaw n]

/-- Half the height coordinate continuously determines a measurable coded-tree point in GH space. -/
theorem measurable_halfCodedTreeGH :
    Measurable (fun p : D 1 ℝ × C(unitInterval, ℝ) =>
      toGHSpace (Coding.Space ((1 / 2 : ℝ) • p.2))) := by
  exact (Coding.lipschitzWith_two_toGHSpace.continuous.comp
    (continuous_snd.const_smul (1 / 2 : ℝ))).measurable

/-- Stable looptrees converge in Gromov--Hausdorff law to half the index-two coded tree,
[CurienKortchemski2014], `thm:1and2`(ii). This fixes the [CurienKortchemski2014] coefficient
independently of [KortchemskiRichier2020]. -/
theorem tendsto_looptreeLaw_at_two :
    Tendsto looptreeLaw (𝓝[<] 2)
      (𝓝 ((excLaw 2).map (fun p =>
        toGHSpace (Coding.Space ((1 / 2 : ℝ) • p.2))))) := by
  apply LooptreeBrownianLimit.tendsto_two_of_Ioo_sequences
  intro q hq hqt
  let E := C(unitInterval, ℝ)
  let d (e : E) := (Real.sqrt 2 / 2 : ℝ) • codingPseudometric e
  let G (e : E) := toGHSpace (Coding.Space ((Real.sqrt 2 / 2 : ℝ) • e))
  let Q := BGW.ContinuumTrees.VervaatBridge.law
  have hd : Measurable d := by
    change Measurable ((Real.sqrt 2 / 2 : ℝ) • codingPseudometric)
    exact (continuous_codingPseudometric.const_smul (Real.sqrt 2 / 2 : ℝ)).measurable
  have hgood : ∀ n, ∀ᵐ f ∂(levyExcLaw (q n) : Measure (D 1 ℝ)),
      f ∈ goodLoopExcursions := by
    intro n
    exact (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
      (levyExcLaw_goodLoopExcursions (hq n))
  have hcode : ∀ n, ∀ᵐ f ∂(levyExcLaw (q n) : Measure (D 1 ℝ)),
      LooptreeBrownianLimit.RealizesCodingDistance (loopPseudometric f) (looptreeGH f) := by
    intro n
    filter_upwards [hgood n] with f hf
    let e : LoopExcursion := ⟨f, hf.1⟩
    refine ⟨CodedLooptree e, inferInstance, inferInstance, inferInstance,
      ?_, looptreeProjection e, looptreeProjection_surjective e, ?_⟩
    · simp [looptreeGH, e, hf.1]
    · intro s t
      simp only [dist_looptreeProjection, loopPseudometric_eq_excursionLoopDist f hf.1,
        ContinuousMap.coe_mk]
      rfl
  have hcode₂ : ∀ᵐ e ∂(Q : Measure E), LooptreeBrownianLimit.RealizesCodingDistance (d e) (G e) := by
    apply Eventually.of_forall
    intro e
    let e' : E := (Real.sqrt 2 / 2 : ℝ) • e
    refine ⟨Coding.Space e', inferInstance, inferInstance, inferInstance, rfl,
      Coding.projection e', Coding.projection_surjective e', ?_⟩
    intro s t
    change dist (Coding.projection e' s) (Coding.projection e' t) =
      (Real.sqrt 2 / 2) * Coding.codingDist e s t
    rw [Coding.dist_projection]
    exact Coding.codingDist_smul e _ (by positivity) s t
  have hlim : Tendsto (fun n => (levyExcLaw (q n)).map loopPseudometric)
      atTop (𝓝 (Q.map d)) := tendsto_loopPseudometricLaw_at_two.comp hqt
  have hGH := LooptreeBrownianLimit.tendsto_gh_of_coding_distances (fun n => levyExcLaw (q n)) Q
    loopPseudometric d looptreeGH G measurable_loopPseudometric hd hcode₂ hcode hlim
  have heq : Q.map G = (excLaw 2).map (fun p =>
      toGHSpace (Coding.Space ((1 / 2 : ℝ) • p.2))) := by
    rw [BrownianIdentification.excLaw_two]
    apply Subtype.ext
    change Measure.map G (Q : Measure E) =
      Measure.map (fun p : D 1 ℝ × E => toGHSpace (Coding.Space ((1 / 2 : ℝ) • p.2)))
        (Measure.map (fun e : E => (ofContinuous (Real.sqrt 2 • e), Real.sqrt 2 • e))
          (Q : Measure E))
    rw [Measure.map_map measurable_halfCodedTreeGH BrownianIdentification.measurable_sqrtTwoPair]
    congr 1
    funext e
    change G e = toGHSpace (Coding.Space ((1 / 2 : ℝ) • (Real.sqrt 2 • e)))
    rw [smul_smul, one_div_mul_eq_div]
  exact heq ▸ hGH

end BGW.Looptrees
