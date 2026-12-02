/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ParameterTwoAux
public import BGW.StableTrees.StableProcessLaw
import BGW.StableTrees.StableConvolution
import all BGW.Probability.Levy.FellerCore
import BGW.Probability.Feller.PathLawConvergence
import BGW.Probability.SkorokhodRepresentation
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Stable convolution semigroups for the parameter-two limit

Semigroup and Feller-model adapters used by the analytic proof in
`BGW.Looptrees.ParameterTwo`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology ZeroAtInfty
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees.LooptreeBrownianLimit

open BGW.Probability.Feller BGW.Probability.Levy

private theorem tendsto_stableProcessIncrements_at_two {T : ℝ} (hT : 0 < T)
    (k : ℕ) (t : Fin (k + 1) → Set.Icc (0 : ℝ) T) (ht : StrictMono t) :
    Tendsto (fun θ => (stableProcessLaw θ T).map (incrementsMap t)) (𝓝[<] 2)
      (𝓝 ((stableProcessLaw 2 T).map (incrementsMap t))) := by
  let d : Fin k → ℝ := fun i => (t i.succ : ℝ) - t i.castSucc
  have hd (i : Fin k) : 0 < d i := sub_pos.mpr (ht Fin.castSucc_lt_succ)
  have hprod : Tendsto (fun θ => ProbabilityMeasure.pi (fun i => stableLawAt θ (d i)))
      (𝓝[<] 2) (𝓝 (ProbabilityMeasure.pi (fun i => stableLawAt 2 (d i)))) := by
    apply ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    exact tendsto_pi_nhds.mpr fun i => tendsto_stableLawAt_two (hd i)
  have hmap {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) : (stableProcessLaw θ T).map (incrementsMap t) =
      ProbabilityMeasure.pi (fun i => stableLawAt θ (d i)) := by
    apply Subtype.ext
    exact (isStableLevyLaw_stableProcessLaw hθ hT).map_increments k t ht
  rw [hmap (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2)]
  apply hprod.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (show (1 : ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with θ hθ2 hθ1
  exact (hmap ⟨hθ1, hθ2.le⟩).symm

private theorem tendsto_stableMarginalFamily_varying {q : ℕ → ℝ}
    (hq : ∀ n, 1 < q n ∧ q n ≤ 2) (hqt : Tendsto q atTop (𝓝 2))
    {t : ℕ → ℝ≥0} {s : ℝ≥0} (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => stableMarginalFamily (q n) (t n)) atTop
      (𝓝 (stableMarginalFamily 2 s)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro z
  simp only [charFun_stableMarginalFamily (hq _),
    charFun_stableMarginalFamily (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2)]
  have hexp : Tendsto (fun n => (-((z : ℂ) * Complex.I)) ^ (q n : ℂ))
      atTop (𝓝 ((-((z : ℂ) * Complex.I)) ^ (2 : ℂ))) :=
    (stableCpow_pair_continuousAt_two z).tendsto.comp (hqt.prodMk_nhds tendsto_const_nhds)
  have ht' : Tendsto (fun n => ((t n : ℝ) : ℂ)) atTop (𝓝 ((s : ℝ) : ℂ)) :=
    (show Continuous (fun v : ℝ≥0 => ((v : ℝ) : ℂ)) by fun_prop).continuousAt.tendsto.comp
      ht
  exact Complex.continuous_exp.continuousAt.tendsto.comp (ht'.mul hexp)

private theorem tendsto_levy_smear {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (h : Tendsto μ atTop (𝓝 ν)) (f : C₀(ℝ, ℝ)) :
    TendstoUniformly (fun n x => ∫ y, f (x + y) ∂(μ n : Measure ℝ))
      (fun x => ∫ y, f (x + y) ∂(ν : Measure ℝ)) atTop := by
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto h
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have huc := ZeroAtInftyContinuousMap.uniformContinuous f
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
  let B (n : ℕ) (ω : unitInterval) : ℝ :=
    if dist (Y ω) (X n ω) < δ then ε / 2 else ε / 2 + 2 * ‖f.toBCF‖
  have hBm (n : ℕ) : Measurable (B n) :=
    Measurable.ite (measurableSet_lt (hY.dist (hX n)) measurable_const)
      measurable_const measurable_const
  have hBbound (n : ℕ) (ω : unitInterval) : ‖B n ω‖ ≤ ε / 2 + 2 * ‖f.toBCF‖ := by
    dsimp [B]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_nonneg (by positivity)]
  have hBlim : Tendsto (fun n => ∫ ω, B n ω) atTop (𝓝 (ε / 2)) := by
    have hc := tendsto_integral_of_dominated_convergence
      (μ := (volume : Measure unitInterval)) (fun _ => ε / 2 + 2 * ‖f.toBCF‖)
      (fun n => (hBm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hBbound n)) (f := fun _ => ε / 2) (by
        filter_upwards [hXY] with ω hω
        apply tendsto_const_nhds.congr'
        filter_upwards [Metric.tendsto_nhds.mp hω δ hδ] with n hn
        simp [B, dist_comm (Y ω) (X n ω), hn])
    simpa using hc
  filter_upwards [(tendsto_order.mp hBlim).2 ε (by linarith)] with n hn
  intro x
  let g : ℝ → ℝ := fun y => f (x + y)
  have hg : Continuous g := f.continuous.comp (continuous_const.add continuous_id)
  have hi {Z : unitInterval → ℝ} (hZ : Measurable Z) : Integrable (fun ω => g (Z ω)) :=
    Integrable.of_bound (hg.measurable.comp hZ).aestronglyMeasurable ‖f.toBCF‖
      (Eventually.of_forall fun ω => f.toBCF.norm_coe_le_norm (x + Z ω))
  change dist (∫ y, g y ∂(ν : Measure ℝ)) (∫ y, g y ∂(μ n : Measure ℝ)) < ε
  rw [← hYlaw, ← hXlaw, integral_map hY.aemeasurable hg.aestronglyMeasurable,
    integral_map (hX n).aemeasurable hg.aestronglyMeasurable, dist_eq_norm,
    ← integral_sub (hi hY) (hi (hX n))]
  apply lt_of_le_of_lt _ hn
  apply norm_integral_le_of_norm_le
    (Integrable.of_bound (hBm n).aestronglyMeasurable _ (Eventually.of_forall (hBbound n)))
  refine Eventually.of_forall fun ω => ?_
  by_cases hω : dist (Y ω) (X n ω) < δ
  · rw [show B n ω = ε / 2 by simp [B, hω], ← dist_eq_norm]
    apply (hmod ?_).le
    simpa only [dist_add_left] using hω
  · rw [show B n ω = ε / 2 + 2 * ‖f.toBCF‖ by simp [B, hω]]
    apply (norm_sub_le _ _).trans
    have hy := f.toBCF.norm_coe_le_norm (x + Y ω)
    have hx := f.toBCF.norm_coe_le_norm (x + X n ω)
    change ‖f (x + Y ω)‖ ≤ ‖f.toBCF‖ at hy
    change ‖f (x + X n ω)‖ ≤ ‖f.toBCF‖ at hx
    change |f (x + Y ω)| ≤ ‖f‖ at hy
    change |f (x + X n ω)| ≤ ‖f‖ at hx
    change |f (x + Y ω)| + |f (x + X n ω)| ≤ ε / 2 + 2 * ‖f‖
    linarith

private theorem strongC0_stableModels {q : ℕ → ℝ} (hq : ∀ n, 1 < q n ∧ q n ≤ 2)
    (hqt : Tendsto q atTop (𝓝 2)) (S : ℕ → C0FellerSemigroup ℝ)
    (S₂ : C0FellerSemigroup ℝ)
    (hS : ∀ n t f x, (S n).op t f x =
      ∫ y, f (x + y) ∂(stableMarginalFamily (q n) t : Measure ℝ))
    (hS₂ : ∀ t f x, S₂.op t f x =
      ∫ y, f (x + y) ∂(stableMarginalFamily 2 t : Measure ℝ)) :
    StrongC0ConvergenceOnCompactTime S S₂ := by
  intro f u
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra! hbad
  obtain ⟨r, hr, hbad⟩ := extraction_of_frequently_atTop hbad
  choose t ht htbad using hbad
  obtain ⟨s, _, p, hp, hts⟩ := isCompact_Icc.tendsto_subseq ht
  have hq' : Tendsto (fun n => q (r (p n))) atTop (𝓝 2) :=
    hqt.comp (hr.comp hp).tendsto_atTop
  have hμ := tendsto_stableMarginalFamily_varying (fun n => hq (r (p n))) hq' hts
  have hop : Tendsto (fun n => (S (r (p n))).op (t (p n)) f) atTop (𝓝 (S₂.op s f)) := by
    apply ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
    rw [show (fun (n : ℕ) (x : ℝ) => (S (r (p n))).op (t (p n)) f x) = _ from
      funext fun n => funext (hS (r (p n)) (t (p n)) f),
      show (⇑(S₂.op s f) : ℝ → ℝ) = _ from funext (hS₂ s f)]
    exact tendsto_levy_smear hμ f
  have hop₂ : Tendsto (fun n => S₂.op (t (p n)) f) atTop (𝓝 (S₂.op s f)) :=
    (S₂.stronglyContinuous f).continuousAt.tendsto.comp hts
  have hd : Tendsto (fun n => dist (S₂.op (t (p n)) f)
      ((S (r (p n))).op (t (p n)) f)) atTop (𝓝 0) := by
    simpa using hop₂.dist hop
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hd).2 ε hε).exists
  exact (htbad (p n)).not_gt hn

private theorem stableModel_pathLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {S : C0FellerSemigroup ℝ} {μ : ProbabilityMeasure DLoc}
    {P : ∀ T : ℝ≥0, HasFellerPathLaw S (T := (T : ℝ))}
    (hμ : IsCadlagConvolutionLaw (stableMarginalFamily θ) μ)
    (hP : ∀ T x, (P T).pathLaw x =
      μ.map (fun p => DLoc.restrict T (levyTranslatePath x p)))
    {T : ℝ≥0} (hT : 0 < T) :
    (P T).pathLaw 0 = stableProcessLaw θ (T : ℝ) := by
  apply (eq_stableProcessLaw_iff hθ (show (0 : ℝ) < T from hT)).mpr
  refine ⟨?_, ?_⟩
  · intro hT₀
    let z : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, hT₀⟩
    have hz : (((P T).pathLaw 0 : ProbabilityMeasure (D (T : ℝ) ℝ)) : Measure _).map
        (fun f : D (T : ℝ) ℝ => f z) = Measure.dirac 0 := (P T).start_law 0
    change ∀ᵐ f ∂((P T).pathLaw 0 : Measure (D (T : ℝ) ℝ)), f z ∈ ({0} : Set ℝ)
    apply (ae_map_iff (measurable_eval z).aemeasurable
      (p := fun x : ℝ => x ∈ ({0} : Set ℝ)) (measurableSet_singleton 0)).mp
    rw [hz]
    exact (ae_dirac_iff (p := fun x : ℝ => x ∈ ({0} : Set ℝ))
      (measurableSet_singleton 0)).2 (mem_singleton _)
  · intro k t ht _
    let v (i : Fin (k + 1)) : ℝ≥0 := ⟨t i, (t i).2.1⟩
    have hv : Monotone v := ht.monotone
    let inc (i : Fin k) (p : DLoc) := p.1 (v i.succ) - p.1 (v i.castSucc)
    have hinc (i : Fin k) : Measurable (inc i) :=
      (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
    change Measure.map (incrementsMap t) ((P T).pathLaw 0 : Measure _) = _
    rw [hP T 0, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_incrementsMap t) (measurable_levyTranslateRestrict T 0)]
    rw [show incrementsMap t ∘ (fun p => DLoc.restrict T (levyTranslatePath 0 p)) =
      (fun p => fun i => inc i p) by
        funext p i
        change (0 + p.1 (v i.succ)) - (0 + p.1 (v i.castSucc)) = _
        simp [inc]]
    rw [(hμ.2.1 k v hv).map_fun_eq_pi_map (fun i => (hinc i).aemeasurable)]
    congr 1
    funext i
    have hh := hv (Fin.castSucc_le_succ i)
    have h := hμ.2.2 _ _ hh
    change Measure.map (inc i) (μ : Measure DLoc) =
      (stableLawAt θ ((v i.succ - v i.castSucc : ℝ≥0) : ℝ) : Measure ℝ) at h
    rw [NNReal.coe_sub hh] at h
    exact h

/-- Left continuity at index two of the stable process law on every positive time horizon. -/
public theorem tendsto_stableProcessLaw_at_two_aux {T : ℝ} (hT : 0 < T) :
    Tendsto (fun θ => stableProcessLaw θ T) (𝓝[<] 2) (𝓝 (stableProcessLaw 2 T)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  let r (n : ℕ) : ℝ := if 1 < q n ∧ q n ≤ 2 then q n else 2
  have hre : r =ᶠ[atTop] q := by
    filter_upwards [hq.eventually self_mem_nhdsWithin,
      (hq.mono_right nhdsWithin_le_nhds).eventually
        (eventually_gt_nhds (one_lt_two : (1 : ℝ) < 2))] with n hu hl
    exact ite_eq_left ⟨hl, (show q n < 2 from hu).le⟩
  have hr (n : ℕ) : 1 < r n ∧ r n ≤ 2 := by
    dsimp [r]
    split_ifs with hn
    · exact hn
    · norm_num
  have hrt : Tendsto r atTop (𝓝 2) :=
    (hq.mono_right nhdsWithin_le_nhds).congr' hre.symm
  choose S μ P hμ hS hP using fun n =>
    exists_levyPathModel _ (isContinuousConvolutionSemigroup_stableMarginalFamily (hr n))
  have h₂ : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2 := by norm_num
  obtain ⟨S₂, μ₂, P₂, hμ₂, hS₂, hP₂⟩ :=
    exists_levyPathModel _ (isContinuousConvolutionSemigroup_stableMarginalFamily h₂)
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  have hTnn : 0 < Tnn := hT
  have hlim := tendsto_pathLaw_of_strongC0ConvergenceOnCompactTime S S₂
    (fun n => P n Tnn) (P₂ Tnn) (strongC0_stableModels hr hrt S S₂ hS hS₂)
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  simp only [stableModel_pathLaw (hr _) (hμ _) (hP _) hTnn,
    stableModel_pathLaw h₂ hμ₂ hP₂ hTnn] at hlim
  exact hlim.congr' (hre.mono fun n hn => congrArg (fun θ => stableProcessLaw θ T) hn)

/-- Sequential criterion for the left limit, with every approximating index in the source range. -/
public theorem tendsto_two_of_Ioo_sequences {S : Type*} [TopologicalSpace S]
    {F : ℝ → S} {L : S}
    (h : ∀ q : ℕ → ℝ, (∀ n, q n ∈ Ioo 1 2) → Tendsto q atTop (𝓝[<] 2) →
      Tendsto (fun n => F (q n)) atTop (𝓝 L)) :
    Tendsto F (𝓝[<] 2) (𝓝 L) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  let r (n : ℕ) := if q n ∈ Ioo 1 2 then q n else 3 / 2
  have hr (n : ℕ) : r n ∈ Ioo 1 2 := by
    dsimp [r]
    split_ifs with hn
    · exact hn
    · norm_num
  have hre : r =ᶠ[atTop] q := by
    filter_upwards [hq.eventually self_mem_nhdsWithin,
      (hq.mono_right nhdsWithin_le_nhds).eventually
        (eventually_gt_nhds (one_lt_two : (1 : ℝ) < 2))] with n ht hs
    exact ite_eq_left ⟨hs, ht⟩
  exact (h r hr (hq.congr' hre.symm)).congr' (hre.mono fun _ hn => congrArg F hn)

end BGW.Looptrees.LooptreeBrownianLimit
