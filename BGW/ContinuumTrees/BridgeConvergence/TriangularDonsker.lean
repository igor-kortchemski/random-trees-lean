/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.TriangularCLTAux
public import BGW.ContinuumTrees.BridgeConvergence.TriangularTightnessAux
public import BGW.StableTrees.StableProcessBrownian
public import BGW.StableTrees.WalkPathFDD
import BGW.StableTrees.StableProcessLimits
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.MeasurableJumps
import BGW.Skorokhod.Separable
import BGW.Skorokhod.CompleteMetricCompleteness
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Donsker's theorem for centered triangular arrays

Centered rows with uniformly bounded third moments and converging variances give step paths whose
increments converge to independent Gaussian increments (the scalar triangular central limit
theorem and Lévy's continuity theorem). Tightness and right approximation by times without fixed
jumps identify every subsequential limit with Brownian motion, normalized here as the index-two
stable process `√2 · B` (P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley,
1999, Theorems 7.5 and 13.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees BGW.ContinuumTrees.BrownianD

private theorem stableLawAt_two_eq {t : ℝ} (ht : 0 < t) :
    (stableLawAt 2 t : Measure ℝ) = gaussianReal 0 (2 * Real.toNNReal t) := by
  change Measure.map (fun x : ℝ => t ^ (1 / (2 : ℝ)) * x) (stableLaw 2 : Measure ℝ) = _
  rw [stableLaw_two]
  change Measure.map (t ^ (1 / (2 : ℝ)) * ·) (gaussianReal 0 2) = _
  rw [gaussianReal_map_const_mul]
  simp only [mul_zero]
  congr 1
  have hpow : t ^ (1 / (2 : ℝ)) = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
  rw [hpow]
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  norm_num
  rw [Real.sq_sqrt ht.le, max_eq_left ht.le]
  ring

private theorem charFun_map_div (μ : Measure ℝ) (c u : ℝ) :
    charFun (μ.map (fun x => x / c)) u = charFun μ (u / c) := by
  have h : (fun x : ℝ => x / c) = (c⁻¹ * ·) := by
    funext x
    rw [div_eq_inv_mul]
  rw [h, charFun_map_mul, div_eq_inv_mul]

private theorem tendsto_floor_sub_div {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ((⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊ : ℕ) : ℝ) / n) atTop
      (𝓝 (t - s)) := by
  have ht : 0 ≤ t := hs.trans hst
  have hb' := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht).comp tendsto_natCast_atTop_atTop
  have ha' := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hs).comp tendsto_natCast_atTop_atTop
  have hsub := hb'.sub ha'
  apply hsub.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hfloor : ⌊(n : ℝ) * s⌋₊ ≤ ⌊(n : ℝ) * t⌋₊ := by
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)
  simp only [Function.comp_apply]
  rw [Nat.cast_sub hfloor, mul_comm (n : ℝ) t, mul_comm (n : ℝ) s]
  field_simp

/-- Scaled block sums of a centered triangular array converge to the Gaussian increment law
(normalized as the index-two stable law). -/
private theorem tendsto_triangular_block_law {ρ : ℕ → ProbabilityMeasure ℝ} {M σ : ℝ}
    (hσ : 0 < σ) (h3 : TriangularThirdMomentBound ρ M)
    (hvar : Tendsto (fun n => ∫ x, x ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 (σ ^ 2)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun n : ℕ => (sumLaw (ρ n) (⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊)).map
      (fun x => x / (σ / Real.sqrt 2 * Real.sqrt n))) atTop (𝓝 (stableLawAt 2 (t - s))) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro u
  have hclt := tendsto_charFun_triangular hσ h3 hvar
    (fun n => ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊) (tendsto_floor_sub_div hs hst.le)
    (Real.sqrt 2 * u)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have harg (n : ℕ) : u / (σ / Real.sqrt 2 * Real.sqrt n) =
      Real.sqrt 2 * u / (σ * Real.sqrt n) := by
    by_cases hn : Real.sqrt (n : ℝ) = 0
    · simp [hn]
    · field_simp
  have hlim : charFun (stableLawAt 2 (t - s) : Measure ℝ) u =
      Complex.exp (-((t - s : ℝ) : ℂ) * ((Real.sqrt 2 * u : ℝ) : ℂ) ^ 2 / 2) := by
    rw [stableLawAt_two_eq (sub_pos.mpr hst), charFun_gaussianReal]
    congr 1
    have hsq : ((Real.sqrt 2 * u : ℝ) : ℂ) ^ 2 = 2 * (u : ℂ) ^ 2 := by
      have : (Real.sqrt 2 * u) ^ 2 = 2 * u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact_mod_cast this
    rw [hsq]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (sub_pos.mpr hst).le]
    push_cast
    ring
  rw [hlim]
  refine hclt.congr fun n => ?_
  rw [ProbabilityMeasure.toMeasure_map, charFun_map_div, harg]

/-- Increments of the triangular step paths converge to independent Gaussian increments. -/
private theorem tendsto_triangular_increments {ρ : ℕ → ProbabilityMeasure ℝ} {M σ : ℝ}
    (hσ : 0 < σ) (h3 : TriangularThirdMomentBound ρ M)
    (hvar : Tendsto (fun n => ∫ x, x ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 (σ ^ 2)))
    {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) 1) (ht : StrictMono t) :
    Tendsto (fun n => (stepPathLaw (ρ n) 1 (fun n => σ / Real.sqrt 2 * Real.sqrt n) n).map
      (incrementsMap t)) atTop (𝓝 (incrementVectorLaw 2 (fun i => (t i : ℝ)))) := by
  let B : ℕ → ℝ := fun n => σ / Real.sqrt 2 * Real.sqrt n
  let μ : ℕ → Fin k → ProbabilityMeasure ℝ := fun n i =>
    (sumLaw (ρ n) (⌊(n : ℝ) * t i.succ⌋₊ - ⌊(n : ℝ) * t i.castSucc⌋₊)).map
      (fun x => x / B n)
  have hμ' : Tendsto μ atTop (𝓝 fun i : Fin k =>
      stableLawAt 2 ((t i.succ : ℝ) - t i.castSucc)) := by
    apply tendsto_pi_nhds.2
    intro i
    exact tendsto_triangular_block_law hσ h3 hvar (t i.castSucc).property.1
      (ht Fin.castSucc_lt_succ)
  have hprod := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hμ'
  have heq (n : ℕ) : (stepPathLaw (ρ n) 1 B n).map (incrementsMap t) =
      ProbabilityMeasure.pi (fun i : Fin k => μ n i) := by
    apply Subtype.ext
    exact map_stepPathLaw_incrementsMap (ρ n) 1 B n t ht.monotone
  have hprod' : Tendsto (fun n => (stepPathLaw (ρ n) 1 B n).map (incrementsMap t)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun i : Fin k =>
        stableLawAt 2 ((t i.succ : ℝ) - t i.castSucc)))) :=
    hprod.congr' (Filter.Eventually.of_forall fun n => (heq n).symm)
  simpa only [incrementVectorLaw] using hprod'

/-! ## Identification of subsequential limits -/

private theorem ae_continuous_eval_of_no_jump' {T : ℝ} (P : ProbabilityMeasure (D T ℝ))
    (t : Set.Icc (0 : ℝ) T)
    (ht : (P : Measure (D T ℝ)) {f | Function.leftLim f t ≠ f t} = 0) :
    ∀ᵐ f ∂(P : Measure (D T ℝ)), ContinuousAt (fun g : D T ℝ => g t) f := by
  have hj : ∀ᵐ f : D T ℝ ∂(P : Measure (D T ℝ)), Function.leftLim f t = f t := by
    simpa only [ae_iff, not_not] using ht
  filter_upwards [hj] with f hf
  apply continuousAt_eval
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · change Tendsto f (𝓝[<] t) (𝓝 (f t))
    simpa [hf] using (isCadlag f).tendsto_nhdsLT_leftLim t
  · exact (isCadlag f).isRightContinuous t

private theorem exists_good_approximation' {T : ℝ} (P : ProbabilityMeasure (D T ℝ))
    (t : Set.Icc (0 : ℝ) T) :
    ∃ s : ℕ → Set.Icc (0 : ℝ) T,
      (∀ n, t ≤ s n) ∧ Tendsto s atTop (𝓝 t) ∧
      ∀ n, ∀ᵐ f ∂(P : Measure (D T ℝ)),
        ContinuousAt (fun g : D T ℝ => g (s n)) f := by
  by_cases ht : (t : ℝ) = T
  · refine ⟨fun _ => t, fun _ => le_rfl, tendsto_const_nhds, fun _ => ?_⟩
    have heq : t = ⟨T, t.property.1.trans t.property.2, le_rfl⟩ := Subtype.ext ht
    rw [heq]
    have hT : 0 ≤ T := t.property.1.trans t.property.2
    have hLip : LipschitzWith 1 (fun g : D T ℝ => g ⟨T, hT, le_rfl⟩) :=
      LipschitzWith.of_dist_le_mul fun f g => by simpa using dist_eval_top_le hT f g
    exact Eventually.of_forall fun _ => hLip.continuous.continuousAt
  · have htT : (t : ℝ) < T := lt_of_le_of_ne t.property.2 ht
    have hex (n : ℕ) : ∃ s : Set.Icc (0 : ℝ) T, t < s ∧ (s : ℝ) < (t : ℝ) + 1 / (n + 1 : ℝ) ∧
        (P : Measure (D T ℝ)) {f | Function.leftLim f s ≠ f s} = 0 := by
      have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      let J := {s : Set.Icc (0 : ℝ) T |
        (P : Measure (D T ℝ)) {f | Function.leftLim f s ≠ f s} ≠ 0}
      have hJ : Set.Countable (Subtype.val '' J : Set ℝ) :=
        (countable_setOf_measure_jump_ne_zero P).image Subtype.val
      have hd := hJ.dense_compl ℝ
      obtain ⟨s, hsJ, hs⟩ := hd.exists_mem_open isOpen_Ioo
        (Set.nonempty_Ioo.mpr (lt_min htT (by linarith : (t : ℝ) < (t : ℝ) + 1 / (n + 1 : ℝ))))
      let u : Set.Icc (0 : ℝ) T := ⟨s, t.property.1.trans hs.1.le,
        (hs.2.trans_le (min_le_left _ _)).le⟩
      refine ⟨u, hs.1, hs.2.trans_le (min_le_right _ _), ?_⟩
      by_contra hu
      exact hsJ ⟨u, hu, rfl⟩
    choose s hts hclose hj using hex
    refine ⟨s, fun n => (hts n).le, ?_, fun n =>
      ae_continuous_eval_of_no_jump' P (s n) (hj n)⟩
    apply tendsto_subtype_rng.mpr
    have hr : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hr)
      (fun n => (hts n).le) (fun n => (hclose n).le)

private theorem tendsto_eval_of_right' {T : ℝ} (f : D T ℝ)
    {s : ℕ → Set.Icc (0 : ℝ) T} {t : Set.Icc (0 : ℝ) T}
    (hs : ∀ n, t ≤ s n) (hlim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => f (s n)) atTop (𝓝 (f t)) := by
  exact (continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag f).isRightContinuous t)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hs⟩)

private theorem tendsto_stableLawAt_two {d : ℝ} (hd : 0 < d)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 d)) :
    Tendsto (fun n => stableLawAt 2 (u n)) atTop (𝓝 (stableLawAt 2 d)) := by
  have hp : Tendsto (fun n => (u n) ^ (1 / (2 : ℝ))) atTop (𝓝 (d ^ (1 / (2 : ℝ)))) :=
    (Real.continuousAt_rpow_const d (1 / 2) (Or.inl hd.ne')).tendsto.comp hu
  apply tendsto_probabilityMeasure_map_of_ae_tendsto (stableLaw 2)
    (fun _ => by fun_prop) (by fun_prop)
  exact Eventually.of_forall fun x => hp.mul_const x

/-- Every cluster law of a family whose increments converge to independent Gaussian increments has
these increments. -/
private theorem map_increments_of_tendsto' {Q : ℕ → ProbabilityMeasure (D 1 ℝ)}
    (hinc : ∀ {k : ℕ} (v : Fin (k + 1) → Set.Icc (0 : ℝ) 1), StrictMono v →
      Tendsto (fun n => (Q n).map (incrementsMap v)) atTop
        (𝓝 (incrementVectorLaw 2 (fun i => (v i : ℝ)))))
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {P : ProbabilityMeasure (D 1 ℝ)}
    (hP : Tendsto (fun j => Q (q j)) atTop (𝓝 P))
    {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) 1) (ht : StrictMono t) :
    P.map (incrementsMap t) = incrementVectorLaw 2 (fun i => (t i : ℝ)) := by
  choose s hs hlim hcont using fun i => exists_good_approximation' P (t i)
  let v : ℕ → Fin (k + 1) → Set.Icc (0 : ℝ) 1 := fun n i => s i n
  have hv : ∀ᶠ n in atTop, StrictMono (v n) := by
    have hpair : ∀ i j, ∀ᶠ n in atTop, i < j → v n i < v n j := by
      intro i j
      by_cases hij : i < j
      · exact ((hlim i).eventually_lt (hlim j) (ht hij)).mono fun _ hn _ => hn
      · exact Eventually.of_forall fun _ hh => (hij hh).elim
    have hh := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)
    exact hh.mono fun _ hn i j hij => hn i j hij
  have heq : ∀ᶠ n in atTop,
      P.map (incrementsMap (v n)) = incrementVectorLaw 2 (fun i => (v n i : ℝ)) := by
    filter_upwards [hv] with n hn
    have hc : ∀ᵐ f ∂(P : Measure (D 1 ℝ)), ContinuousAt (incrementsMap (v n)) f := by
      have hh := ae_all_iff.mpr fun i => hcont i n
      filter_upwards [hh] with f hf
      apply continuousAt_pi.mpr
      intro i
      exact (hf i.succ).sub (hf i.castSucc)
    have hm := BGW.Probability.tendsto_map_of_ae_continuousAt hP
      (fun _ => (measurable_incrementsMap (v n)).aemeasurable) hc
    exact tendsto_nhds_unique hm ((hinc (v n) hn).comp hq)
  have hleft : Tendsto (fun n => P.map (incrementsMap (v n))) atTop
      (𝓝 (P.map (incrementsMap t))) := by
    apply tendsto_probabilityMeasure_map_of_ae_tendsto P
      (fun _ => measurable_incrementsMap _) (measurable_incrementsMap _)
    apply Eventually.of_forall
    intro f
    apply tendsto_pi_nhds.mpr
    intro i
    exact (tendsto_eval_of_right' f (hs i.succ) (hlim i.succ)).sub
      (tendsto_eval_of_right' f (hs i.castSucc) (hlim i.castSucc))
  have hright : Tendsto (fun n => incrementVectorLaw 2 (fun i => (v n i : ℝ))) atTop
      (𝓝 (incrementVectorLaw 2 (fun i => (t i : ℝ)))) := by
    apply ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_stableLawAt_two (sub_pos.mpr (ht Fin.castSucc_lt_succ))
    exact ((continuous_subtype_val.tendsto _).comp (hlim i.succ)).sub
      ((continuous_subtype_val.tendsto _).comp (hlim i.castSucc))
  exact tendsto_nhds_unique hleft (hright.congr' (heq.mono fun _ hh => hh.symm))

/-- Cluster laws of step paths start at zero. -/
private theorem ae_start_of_tendsto {ρ : ℕ → ProbabilityMeasure ℝ} {B : ℕ → ℝ}
    {q : ℕ → ℕ} {P : ProbabilityMeasure (D 1 ℝ)}
    (hP : Tendsto (fun j => stepPathLaw (ρ (q j)) 1 B (q j)) atTop (𝓝 P)) :
    ∀ᵐ f : D 1 ℝ ∂(P : Measure (D 1 ℝ)), f ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let Q : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have hz : Continuous (fun f : D 1 ℝ => f z) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [NNReal.coe_one, one_mul]
    exact dist_eval_zero_le zero_le_one f g
  have hzero (n : ℕ) (ν : ProbabilityMeasure ℝ) :
      (stepPathLaw ν 1 B n).map (fun f : D 1 ℝ => f z) = Q := by
    apply Subtype.ext
    change Measure.map (fun f : D 1 ℝ => f z)
      (Measure.map (realStepPath 1 n (B n)) (iidLaw ν : Measure (ℕ → ℝ))) = _
    rw [Measure.map_map (measurable_eval z) (measurable_realStepPath 1 n (B n))]
    have heq : (fun f : D 1 ℝ => f z) ∘ realStepPath 1 n (B n) = fun _ => 0 := by
      funext ω
      exact realStepPath_apply_zero zero_le_one n (B n) ω
    rw [heq]
    simp [Q]
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hz
  have hPQ : P.map (fun f : D 1 ℝ => f z) = Q :=
    tendsto_nhds_unique hm (by simpa only [hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Q) atTop (𝓝 Q)))
  have hae : ∀ᵐ x : ℝ ∂(P.map (fun f : D 1 ℝ => f z) : Measure ℝ), x = 0 := by
    rw [hPQ]
    simp [Q]
  exact (ae_map_iff (measurable_eval z).aemeasurable (measurableSet_singleton 0)).mp hae

/-- **Triangular Donsker theorem.** Centered rows with a uniform third moment bound and variances
converging to `σ²` have step paths, normalized by `σ√n/√2`, converging to `√2 · B`. -/
theorem tendsto_triangularStepPathLaw {ρ : ℕ → ProbabilityMeasure ℝ} {M C σ : ℝ}
    (hC : 0 ≤ C) (hσ : 0 < σ) (h3 : TriangularThirdMomentBound ρ M)
    (h2 : TriangularSecondMomentBound ρ C)
    (hvar : Tendsto (fun n => ∫ x, x ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 (σ ^ 2))) :
    Tendsto (fun n => stepPathLaw (ρ n) 1 (fun n => σ / Real.sqrt 2 * Real.sqrt n) n) atTop
      (𝓝 (wienerD (NNReal.sqrt 2) 1)) := by
  let B : ℕ → ℝ := fun n => σ / Real.sqrt 2 * Real.sqrt n
  have hσ' : 0 < σ / Real.sqrt 2 := by positivity
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) |
        μ ∈ Set.range (fun n => stepPathLaw (ρ n) 1 B n)} := by
    convert isTightMeasureSet_triangularStepPathLaw hC hσ' h2 using 1
    ext μ
    simp [B]
  rw [← stableProcessLaw_two zero_lt_one]
  apply Filter.tendsto_of_subseq_tendsto
  intro q hq
  have hc := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨P, _, r, hr, hlim⟩ := hc.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self (q n)))
  have hqr : Tendsto (q ∘ r) atTop atTop := hq.comp hr.tendsto_atTop
  have hstable : IsStableLevyLaw 2 1 P := by
    refine ⟨fun _ => ae_start_of_tendsto (ρ := ρ) (q := q ∘ r) hlim, ?_⟩
    intro k t ht _
    have h := map_increments_of_tendsto' (Q := fun n => stepPathLaw (ρ n) 1 B n)
      (fun v hv => tendsto_triangular_increments hσ h3 hvar v hv) hqr hlim t ht
    exact congrArg ProbabilityMeasure.toMeasure h
  have heq := (eq_stableProcessLaw_iff (by norm_num) zero_lt_one).mpr hstable
  exact ⟨r, heq ▸ hlim⟩

end BGW.Probability.BridgeConvergence
