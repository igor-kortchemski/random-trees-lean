/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.RandomJumpBridge
public import BGW.Probability.OneLargeJump.LocalBigJump
public import BGW.LocallyFinite.MaximumDeletion
public import BGW.Probability.BridgeConvergence.TiltedA2
public import BGW.Analysis.RegularVariation.Defs
import BGW.Analysis.RegularVariation.SlowVariation
import BGW.Skorokhod.MeasurableCylinders
import BGW.Skorokhod.ProductPaths
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.Postcomp

public import BGW.LocallyFinite.NongenericInvarianceAuxModel
import all BGW.Probability.OneLargeJump.RandomJumpBridgeAuxCond
import all BGW.LocallyFinite.NongenericInvarianceAuxResidual
import all BGW.LocallyFinite.NongenericInvarianceAuxDrift

/-!
# Non-generic invariance

The local regularly varying step model attached to a non-generic offspring law, and the
ordered-deletion and conditioned Łukasiewicz-bridge limits.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter
open scoped Topology BigOperators ENNReal
open BGW.Analysis.RegularVariation
open BGW.Probability.WordStatistics
open BGW.Probability.OneLargeJump
open BGW.Probability.OneLargeJump.ArmendarizLoulakis (alSwapDrop)
open BGW.Probability.BridgeConvergence (driftPath)
open BGW.Skorokhod

noncomputable section

private theorem driftPath_apply (γ : ℝ) (x : D 1 ℝ) (t : Set.Icc (0 : ℝ) 1) :
    driftPath γ x t = x t - γ * (t : ℝ) := by
  rfl

private theorem measurable_driftPath (γ : ℝ) : Measurable (driftPath γ) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (driftPath γ) (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
      dense_univ (by norm_num) (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact ((BGW.Skorokhod.measurable_eval (T := 1) (E := ℝ) t).sub
    measurable_const).comap_le

private theorem continuous_driftPath (γ : ℝ) : Continuous (driftPath γ) := by
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t => γ * (t : ℝ), by fun_prop⟩
  let φ : C(ℝ × ℝ, ℝ) := ⟨fun p => p.1 - p.2, continuous_fst.sub continuous_snd⟩
  have hc := (D.continuous_postcomp φ).comp
    ((continuous_prodWithCont (T := 1) (E := ℝ) (F := ℝ)).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : D 1 ℝ => g))))
  apply hc.congr
  intro x
  apply BGW.Skorokhod.ext
  intro t
  rfl

namespace IsNongenericLaw

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}

/-- **[Kortchemski2015NongenericTrees], `eq:estimee`.** For the centred step
`X̄ = ξ - 1 + γ`, `γ = 1 - m`, and all `ε, τ > 0`, eventually
`|P(W̄_n ∈ (x, x + 1]) / (n P(X̄ ∈ (x, x + 1])) - 1| ≤ τ` uniformly for
`x ≥ ε n`. -/
theorem window_sum_ratio_linear [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    ∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      |(Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * (centeredIncrementLaw μ γ).real (Set.Ioc x (x + 1))) - 1| ≤ τ := by
  obtain ⟨L', hL'⟩ := h.exists_isLocalRegVaryStepLaw
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hintNat : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact lt_irrefl 0 hp
  have hmean : ∫ z, (z : ℝ) ∂incrementLaw μ = -γ := by
    rw [incrementLaw, integral_map (measurable_of_countable _).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℤ => (z : ℝ)) _)]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [integral_sub hintNat (integrable_const 1), integral_const, probReal_univ, hγ]
    simp only [smul_eq_mul, one_mul]
    ring
  have hmap : (incrementLaw μ).map (fun z : ℤ => (z : ℝ) + γ) =
      centeredIncrementLaw μ γ := by
    rw [incrementLaw, centeredIncrementLaw, Measure.map_map
      ((measurable_of_countable _).add_const γ) (measurable_of_countable _)]
    congr 1
    funext z
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [← hmap]
  exact hL'.window_sum_ratio_linear hmean

/-- **[Kortchemski2015NongenericTrees], `thm:AL`.** Under `(H_θ)`, conditionally on
`W̄_n ∈ (x, x + 1]`, the swap-and-drop residual of the first maximum is within `τ` in
total variation of the iid law of `n - 1` centred steps, eventually and uniformly for
`x ≥ ε n`. -/
theorem tvDist_swapDrop_linear [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    ∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ)
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ) ≤ τ := by
  obtain ⟨L', hL'⟩ := h.exists_isLocalRegVaryStepLaw
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hintNat : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact lt_irrefl 0 hp
  have hmean : ∫ z, (z : ℝ) ∂incrementLaw μ = -γ := by
    rw [incrementLaw, integral_map (measurable_of_countable _).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℤ => (z : ℝ)) _)]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [integral_sub hintNat (integrable_const 1), integral_const, probReal_univ, hγ]
    simp only [smul_eq_mul, one_mul]
    ring
  have hmap : (incrementLaw μ).map (fun z : ℤ => (z : ℝ) + γ) =
      centeredIncrementLaw μ γ := by
    rw [incrementLaw, centeredIncrementLaw, Measure.map_map
      ((measurable_of_countable _).add_const γ) (measurable_of_countable _)]
    congr 1
    funext z
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [← hmap]
  exact hL'.tvDist_swapDrop_linear hmean

/-- **Ordered first-maximum deletion TV, used in the proof of [Kortchemski2015NongenericTrees],
`prop:tilde`.** Under `(H_θ)`, the `n - 1` ordered increments left after deleting the first
maximum of the bridge `W_n = -1` converge in total variation to `n - 1` iid steps of law
`incrementLaw μ`. Direct cyclic-form source credit additionally requires
`bridgeCountsLaw_map_rotation` and asymptotic uniqueness of the maximum. -/
theorem tendsto_tvDist_deletedIncrements [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) :
    Tendsto (fun n : ℕ => tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
      (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ)) atTop (𝓝 0) := by
  let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂μ
  have hm : ∫ k, (k : ℝ) ∂μ = 1 - γ := by dsimp [γ]; ring
  have hγ : 0 < γ := by
    dsimp [γ]
    exact sub_pos.mpr h.mean_lt_one
  have hlarge : ∀ᶠ n : ℕ in atTop, γ / 2 * n ≤ γ * n - 2 := by
    have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 / γ)
    filter_upwards [he] with n hn
    have hn' : 4 ≤ γ * (n : ℝ) := by
      calc
        4 = (4 / γ) * γ := by field_simp
        _ ≤ (n : ℝ) * γ := mul_le_mul_of_nonneg_right hn hγ.le
        _ = γ * (n : ℝ) := by ring
    nlinarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.tvDist_swapDrop_linear hm (γ / 2) (half_pos hγ) (ε / 2)
    (half_pos hε), hlarge] with n hn hx
  have hn0 : n ≠ 0 := by
    intro hn0
    subst n
    norm_num at hx
  specialize hn (γ * n - 2) hx
  have hbound := hn.trans_lt (half_lt_self hε)
  rw [← alSwapDrop_orderedDeleted_tvDist_eq μ γ hn0]
  have hend : γ * (n : ℝ) - 2 + 1 = γ * (n : ℝ) - 1 := by ring
  simpa only [hend, Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] using hbound

/-- **[Kortchemski2015NongenericTrees], `prop:invGW`.** Under `(H_θ)` with `γ = 1 - m`, the
Łukasiewicz bridge path `t ↦ W_{⌊nt⌋} / n` conditioned on `W_n = -1` converges in
distribution in `D[0,1]` to `-γt + γ𝟙{R ≤ t}`, `R` uniform on `[0,1]`. -/
theorem tendsto_bridgePath [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    ∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ, Tendsto (fun n : ℕ =>
      ∫ ω, f ω ∂((bridgeCountsLaw μ n).map
        (fun c => finStepPath n n (fun i => (c i : ℝ) - 1))))
      atTop (𝓝 (∫ ω, f ω
        ∂((oneJumpBridgeLaw γ : Measure (D 1 ℝ)).map (driftPath γ)))) := by
  let ρ : Measure ℝ := centeredIncrementLaw μ γ
  let _ : IsProbabilityMeasure ρ := by
    dsimp [ρ, centeredIncrementLaw]
    infer_instance
  have hγpos : 0 < γ := by
    have hm := h.mean_lt_one
    rw [hγ] at hm
    linarith
  have hintNat : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact lt_irrefl 0 hp
  have hint : Integrable (fun x : ℝ => x) ρ := by
    change Integrable (fun x : ℝ => x)
      (μ.map (fun k : ℕ => (k : ℝ) - 1 + γ))
    apply (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).2
    convert Integrable.add (Integrable.sub' hintNat (integrable_const (1 : ℝ)))
      (integrable_const γ) using 1
    funext k
    rfl

  have hmean : ∫ x, x ∂ρ = 0 := by
    change ∫ x : ℝ, x ∂(μ.map (fun k : ℕ => (k : ℝ) - 1 + γ)) = 0
    have hmap := integral_map (μ := μ) (φ := fun k : ℕ => (k : ℝ) - 1 + γ) (f := id)
      (measurable_of_countable _).aemeasurable stronglyMeasurable_id.aestronglyMeasurable
    calc
      (∫ x : ℝ, x ∂(μ.map (fun k : ℕ => (k : ℝ) - 1 + γ))) =
          ∫ k : ℕ, ((k : ℝ) - 1 + γ) ∂μ := by
        simpa only [id_eq] using hmap
      _ = (∫ k : ℕ, (k : ℝ) ∂μ) - 1 + γ := by
        rw [integral_add (Integrable.sub' hintNat (integrable_const 1)) (integrable_const γ),
          integral_sub hintNat (integrable_const 1), integral_const, probReal_univ]
        simp
      _ = 0 := by rw [hγ]; ring
  have hres : ∀ η > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
      {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * (n : ℝ) <
        |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
      atTop (𝓝 0) := by
    intro η hη
    exact RandomJumpBridge.tendsto_pi_maxPrefix ρ hint hmean η hη
  have hb : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul, mul_comm, mul_one, mul_zero] using
      tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hx' : Tendsto (fun n : ℕ => γ - (2 : ℝ) / (n : ℝ)) atTop (𝓝 γ) := by
    simpa using tendsto_const_nhds.sub hz
  have hx : Tendsto (fun n : ℕ => (γ * n - 2) / (n : ℝ)) atTop (𝓝 γ) := by
    apply hx'.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hlarge : ∀ᶠ n : ℕ in atTop, γ / 2 * n ≤ γ * n - 2 := by
    filter_upwards [hb.eventually_ge_atTop (4 / γ)] with n hn
    have hn' : 4 ≤ γ * (n : ℝ) := by
      calc
        4 = (4 / γ) * γ := by field_simp
        _ ≤ (n : ℝ) * γ := mul_le_mul_of_nonneg_right hn hγpos.le
        _ = γ * (n : ℝ) := by ring
    nlinarith
  have htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
      (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Set.Ioc (γ * n - 2) (γ * n - 2 + 1)}).map
        (ArmendarizLoulakis.alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h.tvDist_swapDrop_linear hγ (γ / 2) (half_pos hγpos) (ε / 2)
      (half_pos hε), hlarge] with n hn hx
    have hbound := (hn (γ * n - 2) hx).trans_lt (half_lt_self hε)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] using hbound
  have hgeneric := tendsto_cond_finStepPath ρ hγpos hb hx htv hres
  have hpack : Tendsto (fun n : ℕ =>
      (BGW.Probability.OneLargeJump.RandomJumpBridge.conditionedPiLaw ρ (fun n => γ * n - 2) n).map
        (finStepPath n n)) atTop (𝓝 (oneJumpBridgeLaw γ)) :=
    (BGW.Probability.OneLargeJump.RandomJumpBridge.tendsto_conditionedPiLaw_map_iff ρ htv).2 hgeneric
  let P : (n : ℕ) → ProbabilityMeasure (Fin n → ℝ) := fun n =>
    BGW.Probability.OneLargeJump.RandomJumpBridge.conditionedPiLaw ρ (fun n => γ * n - 2) n
  let F : (n : ℕ) → (Fin n → ℝ) → D 1 ℝ := fun n c =>
    finStepPath n n (fun i => c i - γ)
  let G : (n : ℕ) → (Fin n → ℝ) → D 1 ℝ := fun n c =>
    driftPath γ (finStepPath n n c)
  have hF : ∀ n, Measurable (F n) := by
    intro n
    exact (measurable_finStepPath n n).comp (by fun_prop)
  have hG : ∀ n, Measurable (G n) := by
    intro n
    exact (measurable_driftPath γ).comp (measurable_finStepPath n n)
  have hGlim : Tendsto (fun n => (P n).map (G n)) atTop
      (𝓝 ((oneJumpBridgeLaw γ).map (driftPath γ))) := by
    have hmap (n : ℕ) : (P n).map (G n) =
        ((P n).map (finStepPath n n)).map (driftPath γ) := by
      apply Subtype.ext
      change (P n : Measure (Fin n → ℝ)).map (G n) =
        (((P n : Measure (Fin n → ℝ)).map (finStepPath n n)).map (driftPath γ))
      exact (Measure.map_map (measurable_driftPath γ) (measurable_finStepPath n n)).symm
    simpa only [P, hmap] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => (P n).map (finStepPath n n)) (oneJumpBridgeLaw γ) hpack
      (continuous_driftPath γ)
  have herr : ∀ ε > 0, Tendsto (fun n =>
      (P n : Measure (Fin n → ℝ)).real {c | ε < dist (F n c) (G n c)}) atTop (𝓝 0) := by
    intro ε hε
    have hratio : Tendsto (fun n : ℕ => |γ| / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, zero_mul, mul_comm, mul_one, mul_zero] using
        tendsto_one_div_atTop_nhds_zero_nat.const_mul |γ|
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_order.1 hratio).2 ε hε, eventually_gt_atTop 0] with n hn hn0
    have hempty : {c : Fin n → ℝ | ε < dist (F n c) (G n c)} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_lt_of_ge ((RandomJumpBridge.dist_finStepPath_uncentered_driftPath_le γ hn0.ne' c).trans
        hn.le)
    simp [hempty]
  have hweak : Tendsto (fun n => (P n).map (F n)) atTop
      (𝓝 ((oneJumpBridgeLaw γ).map (driftPath γ))) :=
    BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P hF hG herr hGlim
  intro f
  apply ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) f).congr'
  filter_upwards [
    BGW.Probability.OneLargeJump.RandomJumpBridge.eventually_conditionedPiLaw_toMeasure ρ htv] with n hn
  have hcenter : Measurable (centeredCountVector γ (n := n)) := by fun_prop
  have hfun : F n ∘ centeredCountVector γ =
      (fun c : Fin n → ℕ => finStepPath n n (fun i => (c i : ℝ) - 1)) := by
    funext c
    simp only [Function.comp_apply, F, centeredCountVector]
    congr 2
    funext i
    ring
  rw [ProbabilityMeasure.toMeasure_map, hn]
  have hend : γ * (n : ℝ) - 2 + 1 = γ * (n : ℝ) - 1 := by ring
  rw [hend, ← hfun, ← Measure.map_map (hF n) hcenter,
    ← conditioned_centeredCountLaw μ γ n]


end IsNongenericLaw

end

end BGW.LocallyFinite
