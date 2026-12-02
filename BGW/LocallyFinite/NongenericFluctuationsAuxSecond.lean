/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericInvariance
public import BGW.StableTrees.StableLaw
import all BGW.LocallyFinite.MaximumDeletion
import all BGW.LocallyFinite.NongenericFluctuationsAuxRestricted
import all BGW.LocallyFinite.NongenericLocationAuxConcentration
import all BGW.Probability.RealWalk
import all BGW.StableTrees.StableJumpCompensationAux
import BGW.StableTrees.StableProcessBrownian
import BGW.StableTrees.StableProcessAttraction
import Mathlib.Probability.CDF

/-! Private residual-maximum transfer for `NongenericFluctuations`. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericFluctuations

open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology BigOperators ENNReal
open BGW.Probability.WordStatistics
open BGW.Probability.RealWalk
open BGW.Probability.TotalVariation (tvDist_map_le)
open BGW.StableTrees
open BGW.StableTrees.Attraction
open BGW.Skorokhod
open BGW.Probability.Stable (levyConst)

noncomputable section

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ} {B : ℕ → ℝ}

private def realResidualMaximum (γ : ℝ) {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  (List.ofFn fun i => x i - γ).foldr max (-1)

private def secondStat (γ : ℝ) (B : ℕ → ℝ) (n : ℕ) (x : Fin (n - 1) → ℝ) : ℝ :=
  (realResidualMaximum γ x + 1) / B n

private lemma continuous_foldr_max {ι : Type*} [TopologicalSpace ι] (fs : List (ι → ℝ))
    (hf : ∀ f ∈ fs, Continuous f) :
    Continuous (fun ω => ((fs.map fun f => f ω).foldr max (-1))) := by
  induction fs with
  | nil => simpa using (continuous_const : Continuous (fun _ : ι => (-1 : ℝ)))
  | cons f fs ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact (hf f (by simp)).max (ih fun g hg => hf g (by simp [hg]))

private lemma continuous_realResidualMaximum {m : ℕ} :
    Continuous (realResidualMaximum γ (m := m)) := by
  unfold realResidualMaximum
  let fs : List ((Fin m → ℝ) → ℝ) := List.ofFn fun i x => x i - γ
  have hh : ∀ f ∈ fs, Continuous f := by
    intro f hf
    simp only [fs, List.mem_ofFn] at hf
    obtain ⟨i, rfl⟩ := hf
    fun_prop
  apply (continuous_foldr_max fs hh).congr
  intro x
  simp only [fs, List.map_ofFn]
  rfl

private lemma continuous_secondStat {n : ℕ} : Continuous (secondStat γ B n) := by
  exact (continuous_realResidualMaximum.add continuous_const).div_const _

private lemma foldr_max_le {xs : List ℝ} {r : ℝ} (hr : -1 ≤ r) :
    xs.foldr max (-1) ≤ r ↔ ∀ x ∈ xs, x ≤ r := by
  induction xs with
  | nil => simp [hr]
  | cons x xs ih =>
      simp only [List.foldr_cons, max_le_iff, List.mem_cons]
      rw [ih]
      aesop

private lemma intCast_foldr_max (xs : List ℤ) :
    (xs.map (fun z : ℤ => (z : ℝ))).foldr max (-1) = (xs.foldr max (-1) : ℤ) := by
  induction xs with
  | nil => norm_num
  | cons z xs ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      norm_cast

private lemma ofFn_deleted_counts {n : ℕ} (ω : Fin n → ℕ) :
    List.ofFn (deletedIncrements n ω) = deletedMaximumWord (List.ofFn ω) := by
  by_cases hn : n = 0
  · subst n
    rfl
  have hne : List.ofFn ω ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_ofFn, List.length_nil] at hlen
    exact hn hlen
  have hlen : (deletedMaximumWord (List.ofFn ω)).length = n - 1 := by
    simpa only [List.length_ofFn] using length_deletedMaximumWord hne
  apply List.ext_getElem (by simp only [List.length_ofFn, hlen])
  intro k hk₁ hk₂
  have hk : k < n - 1 := by rwa [← hlen]
  simp only [deletedIncrements, List.getD_eq_getElem _ _ hk₂, List.getElem_ofFn]

private lemma realResidualMaximum_centering {n : ℕ} (z : Fin (n - 1) → ℤ) :
    realResidualMaximum γ (integerCentering γ z) = (incrementMaximum (List.ofFn z) : ℤ) := by
  unfold realResidualMaximum integerCentering
  unfold incrementMaximum
  have hlist : (List.ofFn fun i => ((z i : ℝ) + γ) - γ) =
      (List.ofFn z).map (fun a : ℤ => (a : ℝ)) := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  rw [hlist, intCast_foldr_max]

private lemma bridge_secondStat (n : ℕ) :
    (((bridgeCountsLaw μ n).map (deletedIncrements n)).map (integerCentering γ)).map
        (secondStat γ B n) =
      (bridgeCountsLaw μ n).map (fun ω : Fin n → ℕ =>
        ((listSecondMaxDegree (List.ofFn ω) : ℝ) / B n)) := by
  rw [Measure.map_map continuous_secondStat.measurable (by fun_prop)]
  have hraw : secondStat γ B n ∘ integerCentering γ = fun z : Fin (n - 1) → ℤ =>
      ((incrementMaximum (List.ofFn z) : ℝ) + 1) / B n := by
    funext z
    dsimp only [secondStat, Function.comp_def]
    rw [realResidualMaximum_centering]
  rw [hraw]
  rw [Measure.map_map (μ := bridgeCountsLaw μ n) (f := deletedIncrements n)
    (g := fun z : Fin (n - 1) → ℤ => ((incrementMaximum (List.ofFn z) : ℝ) + 1) / B n)
    (measurable_of_countable _) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [] with ω
  dsimp only [secondStat, Function.comp_def]
  rw [ofFn_deleted_counts, incrementMaximum_deleted_word]
  push_cast
  ring

private lemma centered_sum_law [IsProbabilityMeasure μ] (n : ℕ) :
    (sumLaw (⟨centeredIncrementLaw μ γ, by unfold centeredIncrementLaw; infer_instance⟩ :
      ProbabilityMeasure ℝ) n : Measure ℝ) =
      (BGW.Probability.RandomWalk.intWalk (incrementLaw μ) n).map
        (fun z : ℤ => (z : ℝ) + n * γ) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  erw [sumLaw_eq_map_sum_pi]
  change Measure.map (fun x : Fin n → ℝ => ∑ i, x i)
    (Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ) = _
  rw [pi_centered_eq_map_integerCentering,
    Measure.map_map (by fun_prop) (by fun_prop),
    ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk,
    Measure.map_map (measurable_of_countable _) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [] with z
  simp only [Function.comp_def, integerCentering]
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private lemma real_stable_attraction [IsProbabilityMeasure μ]
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    IsRealStableAttracted
      (⟨centeredIncrementLaw μ γ, by unfold centeredIncrementLaw; infer_instance⟩ :
        ProbabilityMeasure ℝ) (min θ 2) B := by
  obtain ⟨X, hX, hlap, hconv⟩ := hB.converges
  have hXeq : X = (stableLaw (min θ 2) : Measure ℝ) :=
    eq_stableLaw_of_laplace hB.alpha_mem hlap
  refine ⟨hB.alpha_mem, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hB.pos
    exact (eventually_ge_atTop N).mono hN
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hh := hconv f
    rw [hXeq] at hh
    apply hh.congr'
    filter_upwards [] with n
    congr 1
    change _ = Measure.map (fun x : ℝ => x / B n)
      (sumLaw (⟨centeredIncrementLaw μ γ, by unfold centeredIncrementLaw; infer_instance⟩ :
        ProbabilityMeasure ℝ) n : Measure ℝ)
    erw [centered_sum_law]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    apply Measure.map_congr
    filter_upwards [] with z
    dsimp only [Function.comp_def]
    ring

private lemma path_attracted [IsProbabilityMeasure μ]
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) :
    Tendsto (fun n : ℕ => stepPathLaw
      (⟨centeredIncrementLaw μ γ, by unfold centeredIncrementLaw; infer_instance⟩ :
        ProbabilityMeasure ℝ) 1 B (n - 1)) atTop (𝓝 (stableProcessLaw (min θ 2) 1)) := by
  exact ((real_stable_attraction hB).tendsto_stepPathLaw one_pos).comp (tendsto_sub_atTop_nat 1)

private lemma secondStat_eq_path [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 < n)
    {u : ℝ} (hu : 0 < u) (hBn : 0 < B n) (hBprev : 0 < B (n - 1))
    (hqpos : 0 ≤ u * (B n / B (n - 1)) - (1 - γ) / B (n - 1)) :
    (Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ).real
        {x | secondStat γ B n x ≤ u} =
      (stepPathLaw
        (⟨centeredIncrementLaw μ γ, by unfold centeredIncrementLaw; infer_instance⟩ :
          ProbabilityMeasure ℝ) 1 B (n - 1) : Measure (D 1 ℝ)).real
        (maxJump ⁻¹' Set.Iic (u * (B n / B (n - 1)) - (1 - γ) / B (n - 1))) := by
  let q := u * (B n / B (n - 1)) - (1 - γ) / B (n - 1)
  have hq : q * B (n - 1) = u * B n - (1 - γ) := by
    dsimp [q]
    field_simp
  have hqpos : 0 ≤ q := hqpos
  have hsets : {x : Fin (n - 1) → ℝ | secondStat γ B n x ≤ u} =
      Set.univ.pi (fun _ => Set.Iic (q * B (n - 1))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic]
    rw [secondStat, div_le_iff₀ hBn]
    unfold realResidualMaximum
    rw [show (List.ofFn fun i => x i - γ).foldr max (-1) + 1 ≤ u * B n ↔
      (List.ofFn fun i => x i - γ).foldr max (-1) ≤ u * B n - 1 by
        constructor <;> intro hh <;> linarith]
    rw [foldr_max_le (by nlinarith [mul_pos hu hBn])]
    simp only [List.mem_ofFn]
    constructor
    · intro hx i
      have hi := hx (x i - γ) ⟨i, rfl⟩
      rw [hq]
      linarith
    · intro hx y hy
      obtain ⟨i, rfl⟩ := hy
      have hi := hx i
      rw [hq] at hi
      linarith
  rw [hsets]
  let _ : IsProbabilityMeasure (centeredIncrementLaw μ γ) := by
    unfold centeredIncrementLaw
    infer_instance
  change ((Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ)
    (Set.univ.pi fun _ => Set.Iic (q * B (n - 1)))).toReal = _
  rw [Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow]
  change _ = (((stepPathLaw
    (⟨centeredIncrementLaw μ γ, by unfold centeredIncrementLaw; infer_instance⟩ :
      ProbabilityMeasure ℝ) 1 B (n - 1) : Measure (D 1 ℝ))
    {f | maxJump f ≤ q}).toReal)
  erw [measure_maxJump_stepPathLaw zero_le_one hqpos (by omega) hBprev]
  simp

private lemma threshold_tendsto [IsProbabilityMeasure μ]
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) {u : ℝ} :
    Tendsto (fun n : ℕ => u * (B n / B (n - 1)) - (1 - γ) / B (n - 1)) atTop (𝓝 u) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  have hm : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / n) atTop (𝓝 1) := by
      have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      convert tendsto_const_nhds.sub h0 using 1
      norm_num
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [Nat.cast_sub hn]
    push_cast
    field_simp
  have hr₀ := TransformConvergence.tendsto_div_of_tendsto_div' (incrementLaw μ) hB hB one_pos hm
  have hr₀' : Tendsto (fun n : ℕ => B (n - 1) / B n) atTop (𝓝 1) := by
    convert hr₀ using 1
    norm_num
  have hr := hr₀'.inv₀ one_ne_zero
  simp only [inv_div, inv_one] at hr
  have htop := (TransformConvergence.tendsto_atTop (incrementLaw μ) hB).comp
    (tendsto_sub_atTop_nat 1)
  have hc := htop.inv_tendsto_atTop.const_mul (1 - γ)
  simpa only [div_eq_mul_inv, mul_zero, mul_one, sub_zero,
    Function.comp_apply, Pi.inv_apply] using (hr.const_mul u).sub hc

private lemma continuousAt_cdf_of_noAtom {Q : Measure ℝ} [IsProbabilityMeasure Q] {c : ℝ}
    (hc : Q {c} = 0) : ContinuousAt (cdf Q) c := by
  have hm : Q {c} = ENNReal.ofReal (cdf Q c - Function.leftLim (cdf Q) c) := by
    calc
      Q {c} = (cdf Q).measure {c} := congrArg (fun ν : Measure ℝ => ν {c}) (measure_cdf Q).symm
      _ = _ := StieltjesFunction.measure_singleton (cdf Q) c
  have hzero : ENNReal.ofReal (cdf Q c - Function.leftLim (cdf Q) c) = 0 := by rw [← hm, hc]
  have hle : cdf Q c - Function.leftLim (cdf Q) c ≤ 0 := ENNReal.ofReal_eq_zero.mp hzero
  have hleft : Function.leftLim (cdf Q) c = cdf Q c := by
    have hmono := Monotone.leftLim_le (monotone_cdf Q) (x := c) (y := c) le_rfl
    linarith
  exact (monotone_cdf Q).continuousAt_iff_leftLim_eq_rightLim.mpr
    (hleft.trans ((cdf Q).rightLim_eq c).symm)

private lemma cdf_moving_positive {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    {q : ℕ → ℝ} {c : ℝ} (hcpos : 0 < c)
    (hq : Tendsto q atTop (𝓝 c)) (hno : ∀ z : ℝ, z ≠ 0 → (Q : Measure ℝ) {z} = 0)
    (hfixed : ∀ z : ℝ, z ≠ 0 → Tendsto (fun n => cdf (P n : Measure ℝ) z) atTop
      (𝓝 (cdf (Q : Measure ℝ) z))) :
    Tendsto (fun n => cdf (P n : Measure ℝ) (q n)) atTop (𝓝 (cdf (Q : Measure ℝ) c)) := by
  have hcont := continuousAt_cdf_of_noAtom (hno c hcpos.ne')
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
  let r := min (δ / 2) (c / 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrc : r < c := by dsimp [r]; linarith [min_le_right (δ / 2) (c / 2)]
  have hrd : r < δ := by dsimp [r]; linarith [min_le_left (δ / 2) (c / 2)]
  have hlo : c - r ≠ 0 := by linarith
  have hhi : c + r ≠ 0 := by linarith
  have hloDist := hδf (show dist (c - r) c < δ by
    rw [Real.dist_eq, show c - r - c = -r by ring, abs_neg, abs_of_pos hr]
    exact hrd)
  have hhiDist := hδf (show dist (c + r) c < δ by
    rw [Real.dist_eq, show c + r - c = r by ring, abs_of_pos hr]
    exact hrd)
  rw [Real.dist_eq] at hloDist hhiDist
  have hloAbs := abs_lt.mp hloDist
  have hhiAbs := abs_lt.mp hhiDist
  have hloLim : cdf (Q : Measure ℝ) c - ε / 2 < cdf (Q : Measure ℝ) (c - r) := by linarith
  have hhiLim : cdf (Q : Measure ℝ) (c + r) < cdf (Q : Measure ℝ) c + ε / 2 := by linarith
  apply Filter.eventually_atTop.1
  filter_upwards [hq.eventually (Metric.ball_mem_nhds _ hr),
    (hfixed (c - r) hlo).eventually (Ioi_mem_nhds hloLim),
    (hfixed (c + r) hhi).eventually (Iio_mem_nhds hhiLim)] with n hn hnl hnu
  have hqc := abs_lt.mp (show |q n - c| < r by simpa only [Real.dist_eq] using hn)
  have hmono1 := monotone_cdf (P n : Measure ℝ) (show c - r ≤ q n by linarith [hqc.1])
  have hmono2 := monotone_cdf (P n : Measure ℝ) (show q n ≤ c + r by linarith [hqc.2])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma map_maxJump_no_atom_frechet {α u : ℝ} (hα : 1 < α ∧ α < 2) (hu : 0 < u) :
    (((stableProcessLaw α 1).map maxJump : ProbabilityMeasure ℝ) : Measure ℝ) {u} = 0 := by
  let Q : Measure ℝ := ((stableProcessLaw α 1).map maxJump : ProbabilityMeasure ℝ)
  have hcdf (v : ℝ) (hv : 0 < v) :
      cdf Q v = Real.exp (-(levyConst α * v ^ (-α) / α)) := by
    rw [cdf_eq_real]
    rw [measureReal_def]
    dsimp [Q]
    erw [Measure.map_apply
      lipschitzWith_two_maxJump.continuous.measurable measurableSet_Iic]
    change ((stableProcessLaw α 1 : Measure (D 1 ℝ)) {f | maxJump f ≤ v}).toReal = _
    rw [stableProcessLaw_maxJump_le hα zero_lt_one hv]
    simp only [one_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hc : ContinuousAt (cdf Q) u := by
    have hp := Real.continuousAt_rpow_const u (-α) (Or.inl hu.ne')
    have he : ContinuousAt (fun v : ℝ => Real.exp (-(levyConst α * v ^ (-α) / α))) u :=
      Real.continuous_exp.continuousAt.comp
        (((continuousAt_const.mul hp).div_const α).neg)
    apply he.congr
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact (hcdf v hv).symm
  have hm : Q {u} = ENNReal.ofReal (cdf Q u - Function.leftLim (cdf Q) u) := by
    calc
      Q {u} = (cdf Q).measure {u} := congrArg (fun ν : Measure ℝ => ν {u}) (measure_cdf Q).symm
      _ = _ := StieltjesFunction.measure_singleton (cdf Q) u
  have hlr := (monotone_cdf Q).continuousAt_iff_leftLim_eq_rightLim.mp hc
  have hleft : Function.leftLim (cdf Q) u = cdf Q u :=
    hlr.trans ((cdf Q).rightLim_eq u)
  rw [hleft, sub_self, ENNReal.ofReal_zero] at hm
  exact hm

private lemma map_maxJump_two_no_atom {u : ℝ} (hu : u ≠ 0) :
    (((stableProcessLaw 2 1).map maxJump : ProbabilityMeasure ℝ) : Measure ℝ) {u} = 0 := by
  have hae := ae_mem_range_ofContinuous_stableProcessLaw_two one_pos
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
    lipschitzWith_two_maxJump.continuous.measurable (measurableSet_singleton u)]
  have hset : maxJump ⁻¹' {u} =ᵐ[(stableProcessLaw 2 1 : Measure (D 1 ℝ))]
      (∅ : Set (D 1 ℝ)) := by
    filter_upwards [hae] with f hf
    obtain ⟨g, rfl⟩ := hf
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    rw [maxJump_eq_zero_of_continuous
      (show Continuous (ofContinuous g : D 1 ℝ) from g.continuous)]
    simp [Ne.symm hu]
  simpa using measure_congr hset

private lemma map_maxJump_two_cdf {u : ℝ} (hu : 0 < u) :
    (((stableProcessLaw 2 1).map maxJump : ProbabilityMeasure ℝ) : Measure ℝ).real
      (Set.Iic u) = 1 := by
  have hae := ae_mem_range_ofContinuous_stableProcessLaw_two one_pos
  rw [measureReal_def]
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
    lipschitzWith_two_maxJump.continuous.measurable measurableSet_Iic]
  have hset : maxJump ⁻¹' Set.Iic u =ᵐ[(stableProcessLaw 2 1 : Measure (D 1 ℝ))]
      Set.univ := by
    filter_upwards [hae] with f hf
    obtain ⟨g, rfl⟩ := hf
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ]
    simp [maxJump_eq_zero_of_continuous
      (show Continuous (ofContinuous g : D 1 ℝ) from g.continuous), hu.le]
  rw [measure_congr hset]
  simp

private lemma iid_secondStat_tendsto [IsProbabilityMeasure μ]
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B)
    (hno : ∀ z : ℝ, z ≠ 0 →
      (((stableProcessLaw (min θ 2) 1).map maxJump : ProbabilityMeasure ℝ) : Measure ℝ) {z} = 0)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ).real
      {x | secondStat γ B n x ≤ u}) atTop
      (𝓝 ((((stableProcessLaw (min θ 2) 1).map maxJump : ProbabilityMeasure ℝ) : Measure ℝ).real
        (Set.Iic u))) := by
  obtain ⟨N, hN⟩ := hB.pos
  have hBev : ∀ᶠ n : ℕ in atTop, 0 < B n := (eventually_ge_atTop N).mono hN
  have hBev' : ∀ᶠ n : ℕ in atTop, 0 < B (n - 1) := by
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    exact hN (n - 1) (by omega)
  let P : ℕ → ProbabilityMeasure ℝ := fun n => (stepPathLaw
    (⟨centeredIncrementLaw μ γ, by unfold centeredIncrementLaw; infer_instance⟩ :
      ProbabilityMeasure ℝ) 1 B (n - 1)).map maxJump
  let Q : ProbabilityMeasure ℝ := (stableProcessLaw (min θ 2) 1).map maxJump
  have hPQ : Tendsto P atTop (𝓝 Q) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (path_attracted hB) lipschitzWith_two_maxJump.continuous
  have hfixed (z : ℝ) (hz : z ≠ 0) :
      Tendsto (fun n => cdf (P n : Measure ℝ) z) atTop (𝓝 (cdf (Q : Measure ℝ) z)) := by
    have hm : (Q : Measure ℝ) (frontier (Set.Iic z)) = 0 :=
      measure_mono_null (frontier_Iic_subset z) (hno z hz)
    simpa only [cdf_eq_real, measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top (Q : Measure ℝ) (Set.Iic z))).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hPQ hm)
  have hm := cdf_moving_positive hu (threshold_tendsto hB) hno hfixed
  rw [cdf_eq_real] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop 1, hBev, hBev',
    (threshold_tendsto hB (u := u)).eventually (Ioi_mem_nhds hu)] with n hn hBn hBp hq
  rw [show cdf (P n : Measure ℝ)
      (u * (B n / B (n - 1)) - (1 - γ) / B (n - 1)) =
      (stepPathLaw
        (⟨centeredIncrementLaw μ γ, by unfold centeredIncrementLaw; infer_instance⟩ :
          ProbabilityMeasure ℝ) 1 B (n - 1) : Measure (D 1 ℝ)).real
        (maxJump ⁻¹' Set.Iic (u * (B n / B (n - 1)) - (1 - γ) / B (n - 1))) by
    simp only [P, ProbabilityMeasure.toMeasure_map, cdf_eq_real, measureReal_def]
    rw [Measure.map_apply lipschitzWith_two_maxJump.continuous.measurable measurableSet_Iic]]
  exact (secondStat_eq_path hn hu hBn hBp hq.le).symm

private lemma tree_secondStat_tendsto [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B)
    (hno : ∀ z : ℝ, z ≠ 0 →
      (((stableProcessLaw (min θ 2) 1).map maxJump : ProbabilityMeasure ℝ) : Measure ℝ) {z} = 0)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t : PlaneTree =>
        (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ u)) atTop
      (𝓝 ((((stableProcessLaw (min θ 2) 1).map maxJump : ProbabilityMeasure ℝ) : Measure ℝ).real
        (Set.Iic u))) := by
  have hiid := iid_secondStat_tendsto hB hno hu
  let T : ℕ → Set Tree := fun n =>
    BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t : PlaneTree =>
      (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ u
  let E : (n : ℕ) → Set (Fin n → ℕ) := fun n =>
    {ω | (listSecondMaxDegree (List.ofFn ω) : ℝ) / B n ≤ u}
  have hu : Tendsto (fun n =>
      ((bienaymeLaw μ)[|sizeEvent n]).real uniqueMaxTreeEvent) atTop (𝓝 1) := by
    simpa only [uniqueMaxTreeEvent] using nongeneric_uniqueMaxDegree h
  have herr : Tendsto (fun n => 2 * (1 -
      ((bienaymeLaw μ)[|sizeEvent n]).real uniqueMaxTreeEvent)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hu).const_mul (2 : ℝ)
  have htree : Tendsto (fun n => dist (((bienaymeLaw μ)[|sizeEvent n]).real (T n))
      ((bridgeCountsLaw μ n).real (E n))) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ herr
    filter_upwards [nongeneric_eventually_sizeEvent_ne_zero h,
      eventually_gt_atTop 0] with n hn hn0
    let _ : IsProbabilityMeasure ((bienaymeLaw μ)[|sizeEvent n]) :=
      isProbabilityMeasure_cond_sizeEvent μ hn
    let _ : IsProbabilityMeasure (bridgeCountsLaw μ n) :=
      isProbabilityMeasure_cond_pi_countBridges μ (Nat.ne_of_gt hn0) hn
    apply dist_measureReal_le_two_mul_one_sub_unique
    · exact BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _
    · exact (Set.to_countable (uniqueMaxCountsEvent n)).measurableSet
    · exact tree_bridge_inter_unique (μ := μ) (n := n)
        (q := fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ u)
        (Q := fun ds : List ℕ => (listSecondMaxDegree ds : ℝ) / B n ≤ u)
        (fun _ => Iff.rfl) (fun _ _ hperm => by rw [listSecondMaxDegree_perm hperm])
    · exact tree_bridge_unique (μ := μ) n
    · exact (tree_bridge_inter_unique (μ := μ) (n := n)
        (q := fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ u)
        (Q := fun ds : List ℕ => (listSecondMaxDegree ds : ℝ) / B n ≤ u)
        (fun _ => Iff.rfl) (fun _ _ hperm => by rw [listSecondMaxDegree_perm hperm])).symm
    · exact (tree_bridge_unique (μ := μ) n).symm
  have hbridge : Tendsto (fun n => dist ((bridgeCountsLaw μ n).real (E n))
      ((Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ).real
        {x | secondStat γ B n x ≤ u})) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) ?_ h.tendsto_tvDist_deletedIncrements
    intro n
    let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ n) := by
      unfold bridgeCountsLaw
      infer_instance
    let P := ((bridgeCountsLaw μ n).map (deletedIncrements n)).map (integerCentering γ)
    let Q := Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ
    let F : Set (Fin (n - 1) → ℝ) := {x | secondStat γ B n x ≤ u}
    let _ : IsFiniteMeasure P := by dsimp [P]; infer_instance
    let _ : IsProbabilityMeasure Q := by
      dsimp [Q]
      unfold centeredIncrementLaw
      infer_instance
    have hPQ : tvDist P Q ≤ tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) := by
      dsimp [P, Q]
      let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
      rw [pi_centered_eq_map_integerCentering]
      exact tvDist_map_le _ _ _ (by fun_prop)
    have hF : MeasurableSet F := continuous_secondStat.measurable measurableSet_Iic
    have h₁ := measureReal_le_add_tvDist P Q F hF
    have h₂ := measureReal_le_add_tvDist Q P F hF
    rw [tvDist_comm Q P] at h₂
    have hstat : (bridgeCountsLaw μ n).real (E n) =
        ((bridgeCountsLaw μ n).map (fun ω : Fin n → ℕ =>
          (listSecondMaxDegree (List.ofFn ω) : ℝ) / B n)).real (Set.Iic u) := by
      dsimp only [E]
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
      rfl
    rw [hstat, ← bridge_secondStat (μ := μ) (γ := γ) (B := B) n]
    have hmap : (((bridgeCountsLaw μ n).map (deletedIncrements n)).map
        (integerCentering γ)).map (secondStat γ B n) = P.map (secondStat γ B n) := rfl
    rw [hmap, Measure.real, Measure.real,
      Measure.map_apply continuous_secondStat.measurable measurableSet_Iic]
    change dist (P.real F) (Q.real F) ≤ _
    rw [Real.dist_eq]
    exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans hPQ
  have hd := htree.add hbridge
  have hdiff : Tendsto (fun n => dist (((bienaymeLaw μ)[|sizeEvent n]).real (T n))
      ((Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ).real
        {x | secondStat γ B n x ≤ u})) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa only [add_zero] using hd)
    intro n
    exact dist_triangle _ _ _
  have hiid' := tendsto_iff_dist_tendsto_zero.mp hiid
  have hh := hdiff.add hiid'
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh0 : Tendsto (fun n => dist
      (((bienaymeLaw μ)[|sizeEvent n]).real (T n))
      ((Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ).real
        {x | secondStat γ B n x ≤ u}) +
      dist ((Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ).real
        {x | secondStat γ B n x ≤ u})
      ((((stableProcessLaw (min θ 2) 1).map maxJump : ProbabilityMeasure ℝ) : Measure ℝ).real
        (Set.Iic u))) atTop (𝓝 0) := by
    simpa only [add_zero] using hh
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hh0
  filter_upwards [] with n
  exact dist_triangle _ _ _

private lemma secondMax_frechet [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hθ : θ < 2)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t : PlaneTree =>
        (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ u)) atTop
      (𝓝 (ENNReal.toReal (ENNReal.ofReal (Real.exp
        (-(levyConst θ * u ^ (-θ) / θ)))))) := by
  have hmin : min θ 2 = θ := min_eq_left hθ.le
  have hno : ∀ z : ℝ, z ≠ 0 →
      (((stableProcessLaw (min θ 2) 1).map maxJump : ProbabilityMeasure ℝ) :
        Measure ℝ) {z} = 0 := by
    intro z hz
    rw [hmin]
    by_cases hzpos : 0 < z
    · exact map_maxJump_no_atom_frechet ⟨h.one_lt, hθ⟩ hzpos
    · have hzneg : z < 0 := lt_of_le_of_ne (le_of_not_gt hzpos) hz
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
        lipschitzWith_two_maxJump.continuous.measurable (measurableSet_singleton z)]
      have hset : maxJump ⁻¹' {z} = (∅ : Set (D 1 ℝ)) := by
        ext f
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro heq
        have hnonneg : 0 ≤ maxJump f := Real.iSup_nonneg fun _ => le_max_right _ _
        rw [heq] at hnonneg
        linarith
      rw [hset, measure_empty]
  have hh := tree_secondStat_tendsto h hB hno hu
  rw [hmin] at hh
  have hval : (((stableProcessLaw θ 1).map maxJump : ProbabilityMeasure ℝ) : Measure ℝ).real
      (Set.Iic u) = (ENNReal.ofReal (Real.exp (-(levyConst θ * u ^ (-θ) / θ)))).toReal := by
    rw [measureReal_def]
    erw [Measure.map_apply
      lipschitzWith_two_maxJump.continuous.measurable measurableSet_Iic]
    change ((stableProcessLaw θ 1 : Measure (D 1 ℝ)) {f | maxJump f ≤ u}).toReal = _
    rw [stableProcessLaw_maxJump_le ⟨h.one_lt, hθ⟩ zero_lt_one hu]
    simp only [one_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rwa [hval] at hh

private lemma secondMax_gaussian [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hθ : 2 ≤ θ)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t : PlaneTree =>
        (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ u)) atTop (𝓝 1) := by
  have hmin : min θ 2 = 2 := min_eq_right hθ
  have hno : ∀ z : ℝ, z ≠ 0 →
      (((stableProcessLaw (min θ 2) 1).map maxJump : ProbabilityMeasure ℝ) :
        Measure ℝ) {z} = 0 := by
    intro z hz
    rw [hmin]
    exact map_maxJump_two_no_atom hz
  have hh := tree_secondStat_tendsto h hB hno hu
  rw [hmin, map_maxJump_two_cdf hu] at hh
  exact hh

end

end BGW.LocallyFinite.NongenericFluctuations
