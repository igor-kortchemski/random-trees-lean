/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
public import BGW.StableTrees.Scalar.AbstractLocalLimit
public import BGW.StableTrees.StableLaw
public import BGW.StableTrees.Attraction.Norming
public import BGW.StableTrees.Attraction.CanonicalAttraction
import BGW.StableTrees.Attraction.TransformConvergence
import BGW.StableTrees.Scalar.Normalization

/-!
# Private local-limit adapters for critical drift

Proportional-time consequences of the abstract local limit theorem for an attracted natural-valued
step law, including the residual endpoint estimates needed on strict prefixes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RandomWalk
open BGW.StableTrees
open BGW.StableTrees.Attraction

private theorem not_isLatticeLaw_of_hasSpan_one {ν : Measure ℤ} (h : HasSpan ν 1) :
    ¬ IsLatticeLaw ν := by
  rintro ⟨b, d, hd, hbd⟩
  have hone : d ∣ 1 := h.2.2 d ⟨b, hbd⟩
  exact (not_le_of_gt hd) (Nat.le_of_dvd (by omega) hone)

private theorem stepIntegerMeasure_sumMeasureZ (ν : PMF ℕ) (n : ℕ) :
    intWalk (stepIntegerMeasure ν) n = sumMeasureZ ν n := by
  rfl

private theorem summable_firstMoment_of_integrable {ν : PMF ℕ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν)) :
    Summable (fun k : ℕ => (k : ℝ) * (ν k).toReal) := by
  rw [stepIntegerMeasure, integrable_map_measure (by fun_prop)
    (measurable_of_countable _).aemeasurable] at hint
  rw [← Measure.sum_smul_dirac ν.toMeasure] at hint
  have hs := hint.summable_of_dirac
  simpa only [Function.comp_apply, id_eq, Int.cast_natCast, Real.norm_natCast, mul_comm,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hs

private theorem integrable_of_integrable_sq_probability {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    Integrable (fun z : ℤ => (z : ℝ)) ν := by
  have hm : MemLp (fun z : ℤ => (z : ℝ)) 2 ν :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  exact hm.integrable (by norm_num)

private theorem variance_pos_of_span_one {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) (hspan : HasSpan ν 1) :
    0 < variance ν := by
  by_contra hvar
  have hvn : 0 ≤ variance ν := integral_nonneg fun z => sq_nonneg _
  have hz : variance ν = 0 := le_antisymm (le_of_not_gt hvar) hvn
  have hm : MemLp (fun z : ℤ => (z : ℝ)) 2 ν :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  have hvar' : Var[(fun z : ℤ => (z : ℝ)); ν] = 0 := by
    rw [variance_eq_integral hm.aemeasurable]
    exact hz
  have hae := ae_eq_integral_of_variance_eq_zero hm hvar'
  obtain ⟨z₀, hz₀⟩ := hae.exists
  apply not_isLatticeLaw_of_hasSpan_one hspan
  refine ⟨z₀, 2, by norm_num, ?_⟩
  filter_upwards [hae] with z hz
  have hzz : z = z₀ := by
    have hz₀' : (z₀ : ℝ) = mean ν := hz₀
    exact_mod_cast hz.trans hz₀'.symm
  subst z
  simp

private theorem stepIntegerMeasure_neg_one (ν : PMF ℕ) :
    stepIntegerMeasure ν {z : ℤ | z < -1} = 0 := by
  rw [stepIntegerMeasure, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  have he : (fun k : ℕ => (k : ℤ)) ⁻¹' {z : ℤ | z < -1} = ∅ := by
    ext k
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    omega
  rw [he, measure_empty]

private theorem stepMean_eq_mean_of_integrable {ν : PMF ℕ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν)) :
    stepMean ν = mean (stepIntegerMeasure ν) := by
  exact stepMean_eq_randomWalkMean_of_summable ν (summable_firstMoment_of_integrable hint)

private theorem isStableAttracted_mean {ν : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν))
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r) :
    IsStableAttracted (stepIntegerMeasure ν) α (mean (stepIntegerMeasure ν)) r := by
  rw [← stepMean_eq_mean_of_integrable hint]
  exact hatt

private theorem intWalkProb_stepIntegerMeasure (ν : PMF ℕ) (k : ℕ) (z : ℤ) :
    intWalkProb (stepIntegerMeasure ν) k z = (sumMeasureZ ν k {z}).toReal := rfl

private theorem eventually_pos_attracted {ν : Measure ℤ} {α m : ℝ} {r : ℕ → ℝ}
    (hatt : IsStableAttracted ν α m r) :
    ∀ᶠ n : ℕ in atTop, 0 < r n := by
  obtain ⟨N, hN⟩ := hatt.pos
  exact (eventually_ge_atTop N).mono hN

private theorem llt_proportional {ν : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν))
    (hspan : HasSpan (stepIntegerMeasure ν) 1) (hmono : Monotone r)
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {k : ℕ → ℕ} {z : ℕ → ℤ} {c w : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 c))
    (hz : Tendsto (fun n => ((z n : ℝ) - k n * stepMean ν) / r n) atTop (𝓝 w)) :
    Tendsto (fun n => r n * (sumMeasureZ ν (k n) {z n}).toReal) atTop
      (𝓝 (stableDensityAt α c w)) := by
  let ρ := stepIntegerMeasure ν
  let _ : IsProbabilityMeasure ρ := by
    dsimp only [ρ]
    unfold stepIntegerMeasure
    infer_instance
  have hmean : stepMean ν = mean ρ := stepMean_eq_mean_of_integrable hint
  have ha : IsStableAttracted ρ α (mean ρ) r := isStableAttracted_mean hint hatt
  have hkTop : Tendsto k atTop atTop :=
    Scalar.tendsto_natCast_of_div (m' := k) hc hk
  have hratio : Tendsto (fun n => r (k n) / r n) atTop (𝓝 (c ^ (1 / α))) := by
    exact TransformConvergence.tendsto_div_of_tendsto_div' ρ ha ha hc hk
  have hratio0 : c ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have herr : Tendsto (fun n => r (k n) * (sumMeasureZ ν (k n) {z n}).toReal -
      Scalar.stableDensity α (((z n : ℝ) - k n * mean ρ) / r (k n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hLLT⟩ := BGW.StableTrees.Scalar.AbstractLaw.llt_abstract ρ hint
      (not_isLatticeLaw_of_hasSpan_one hspan) hmono ha (half_pos hε)
    filter_upwards [hkTop.eventually_ge_atTop N] with n hn
    have he := hLLT (k n) hn (z n)
    rw [intWalkProb_stepIntegerMeasure] at he
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using he) (half_lt_self hε)
  have harg : Tendsto (fun n => ((z n : ℝ) - k n * mean ρ) / r (k n)) atTop
      (𝓝 (w / c ^ (1 / α))) := by
    have hz' : Tendsto (fun n => ((z n : ℝ) - k n * mean ρ) / r n) atTop (𝓝 w) := by
      simpa only [hmean] using hz
    have hdiv := hz'.div hratio hratio0
    refine hdiv.congr' ?_
    filter_upwards [hkTop.eventually (eventually_pos_attracted hatt),
      eventually_pos_attracted hatt] with n hrk hrn
    simp only [Pi.div_apply, div_div_div_cancel_right₀ hrn.ne']
  have hdens : Tendsto (fun n => Scalar.stableDensity α
      (((z n : ℝ) - k n * mean ρ) / r (k n))) atTop
      (𝓝 (Scalar.stableDensity α (w / c ^ (1 / α)))) :=
    (Scalar.continuous_stableDensity hatt.alpha_mem).continuousAt.tendsto.comp harg
  have hraw := herr.add hdens
  simp only [sub_add_cancel, zero_add] at hraw
  have hfinal := (hratio.inv₀ hratio0).mul hraw
  have hexp : (-1 / α : ℝ) = -(1 / α : ℝ) := by ring
  have hdensity : stableDensityAt α c w = (c ^ (1 / α))⁻¹ *
      Scalar.stableDensity α (w / c ^ (1 / α)) := by
    rw [stableDensityAt, hexp, Real.rpow_neg hc.le, div_eq_mul_inv]
    ring_nf
  rw [hdensity]
  refine hfinal.congr' ?_
  filter_upwards [hkTop.eventually (eventually_pos_attracted hatt),
    eventually_pos_attracted hatt] with n hrk hrn
  have hrkn : r (k n) ≠ 0 := hrk.ne'
  have hrnn : r n ≠ 0 := hrn.ne'
  field_simp

private theorem proportional_uniform_bound {ν : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν))
    (hspan : HasSpan (stepIntegerMeasure ν) 1) (hmono : Monotone r)
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, c * (n : ℝ) ≤ k → ∀ z : ℤ,
      r n * (sumMeasureZ ν k {z}).toReal ≤ M := by
  let ρ := stepIntegerMeasure ν
  let _ : IsProbabilityMeasure ρ := by
    dsimp only [ρ]
    unfold stepIntegerMeasure
    infer_instance
  have hmean : stepMean ν = mean ρ := stepMean_eq_mean_of_integrable hint
  have ha : IsStableAttracted ρ α (mean ρ) r := isStableAttracted_mean hint hatt
  let j : ℕ → ℕ := fun n => ⌊c * n⌋₊
  have hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 c) := by
    simpa only [j, Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n => r n / r (j n)) atTop (𝓝 (c ^ (-(1 / α)))) :=
    TransformConvergence.tendsto_div_of_tendsto_div ρ ha ha hc hj
  let R := |c ^ (-(1 / α))| + 1
  have hR : c ^ (-(1 / α)) < R := by
    dsimp only [R]
    linarith [le_abs_self (c ^ (-(1 / α)))]
  obtain ⟨M, hM0, hM⟩ := Scalar.exists_stableDensity_le (α := α)
  obtain ⟨N, hLLT⟩ := BGW.StableTrees.Scalar.AbstractLaw.llt_abstract ρ hint
    (not_isLatticeLaw_of_hasSpan_one hspan) hmono ha one_pos
  have hjTop : Tendsto j atTop atTop :=
    Scalar.tendsto_natCast_of_div (m' := j) hc hj
  refine ⟨R * (M + 1), ?_⟩
  filter_upwards [hratio.eventually (gt_mem_nhds hR),
    hjTop.eventually (eventually_pos_attracted hatt), eventually_pos_attracted hatt,
    hjTop.eventually_ge_atTop N] with
    n hn hrj hrn hN k hkn z
  have hjk : j n ≤ k := by
    dsimp only [j]
    simpa only [Nat.floor_natCast] using Nat.floor_le_floor hkn
  have hrk_ge : r (j n) ≤ r k := hmono hjk
  have hrk : 0 < r k := lt_of_lt_of_le hrj hrk_ge
  have herr := hLLT k (hN.trans hjk) z
  change |r k * (sumMeasureZ ν k {z}).toReal -
    Scalar.stableDensity α (((z : ℝ) - k * mean ρ) / r k)| ≤ 1 at herr
  have hprob : r k * (sumMeasureZ ν k {z}).toReal ≤ M + 1 := by
    have hd := (le_abs_self _).trans herr
    have hs := (le_abs_self
      (Scalar.stableDensity α (((z : ℝ) - k * mean ρ) / r k))).trans (hM _)
    linarith
  have hnn : 0 ≤ (sumMeasureZ ν k {z}).toReal := ENNReal.toReal_nonneg
  have hratio_le : r n / r k ≤ R := by
    calc
      r n / r k ≤ r n / r (j n) := div_le_div_of_nonneg_left hrn.le hrj hrk_ge
      _ ≤ R := hn.le
  calc
    r n * (sumMeasureZ ν k {z}).toReal =
        (r n / r k) * (r k * (sumMeasureZ ν k {z}).toReal) := by field_simp
    _ ≤ R * (M + 1) := by
      apply mul_le_mul hratio_le hprob (by positivity) (by positivity)

end BGW.Probability.BridgeConvergence
