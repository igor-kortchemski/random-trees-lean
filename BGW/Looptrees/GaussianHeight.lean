/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.StableConvergence
public import BGW.StableTrees.HeightTightnessCompact
public import BGW.StableTrees.Scalar.FiniteVariance
public import BGW.Looptrees.LoopHeight

import all BGW.Looptrees.GaussianHeightAuxLaw
import all BGW.Looptrees.GaussianHeightAuxWindow
import all BGW.StableTrees.TailPairBasic
import BGW.StableTrees.Attraction.StableDomainTail
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Tightness of Gaussian exact-size looptree-height paths

Linear interpolation turns the looptree height of an exact-size BGW tree into a continuous path.
At Gaussian index, the normalized paths are tight in `C(unitInterval, ℝ)` along admissible sizes.
The interfaces also cover the terminal zero extension, path oscillation, the norming bound, the
maximum degree and the maximum looptree height. Marginal identification and the continuum
looptree limit are outside this module's scope.

Source: [KortchemskiRichier2020], §5, Lemma `lem:tightfd` (i).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Classical
open BGW.PlaneTree BGW.StableTrees BGW.Skorokhod

attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

namespace BGW.Looptrees

/-- Linear interpolation of looptree height, used for nonnegative time and extended by zero from
`τ.size` onward. For `u < 0`, the harmless extension is `u * (loopHeight τ 1 : ℝ)`. -/
noncomputable def loopHeightLin (τ : PlaneTree) (u : ℝ) : ℝ :=
  (1 - (u - ⌊u⌋₊)) * (loopHeight τ ⌊u⌋₊ : ℝ) +
    (u - ⌊u⌋₊) * (loopHeight τ (⌊u⌋₊ + 1) : ℝ)

/-- Interpolated looptree height is continuous on the whole real line. -/
theorem continuous_loopHeightLin (τ : PlaneTree) : Continuous (loopHeightLin τ) := by
  exact BGW.StableTrees.TailPair.continuous_interpolation (fun i => (loopHeight τ i : ℝ))

/-- At a natural time, interpolated looptree height is the discrete looptree height. -/
@[simp]
theorem loopHeightLin_natCast (τ : PlaneTree) (i : ℕ) :
    loopHeightLin τ i = loopHeight τ i := by
  simp [loopHeightLin]

/-- Interpolated looptree height vanishes at and after the terminal time. -/
theorem loopHeightLin_eq_zero_of_size_le {τ : PlaneTree} {u : ℝ}
    (hu : (τ.size : ℝ) ≤ u) : loopHeightLin τ u = 0 := by
  have hf : τ.size ≤ ⌊u⌋₊ := (Nat.le_floor_iff (Nat.cast_nonneg _ |>.trans hu)).2 hu
  simp [loopHeightLin, loopHeight_of_size_le hf, loopHeight_of_size_le (by omega :
    τ.size ≤ ⌊u⌋₊ + 1)]

/-- Halfway from the last DFS vertex to the zero extension, the interpolated height is half the
last vertex's looptree height. -/
theorem loopHeightLin_last_midpoint (τ : PlaneTree) :
    loopHeightLin τ ((τ.size : ℝ) - 1 / 2) = (loopHeight τ (τ.size - 1) : ℝ) / 2 := by
  have hsize : τ.size - 1 + 1 = τ.size := by have := τ.size_pos; omega
  have hcast : ((τ.size - 1 : ℕ) : ℝ) = (τ.size : ℝ) - 1 := by
    rw [Nat.cast_sub τ.size_pos, Nat.cast_one]
  have hf : ⌊(τ.size : ℝ) - 1 / 2⌋₊ = τ.size - 1 := by
    have hn := Nat.cast_nonneg (α := ℝ) (τ.size - 1)
    apply (Nat.floor_eq_iff (by linarith [hcast])).2
    rw [hcast]
    constructor <;> linarith
  rw [loopHeightLin, hf, hsize, loopHeight_of_size_le le_rfl, hcast]
  push_cast
  ring

/-- The normalized looptree-height path with sample-size clock `nt` and amplitude `1 / B n`.
It is the zero path when `B n = 0` or `n = 0`. -/
noncomputable def loopHeightPath (B : ℕ → ℝ) (n : ℕ) (τ : PlaneTree) :
    C(unitInterval, ℝ) :=
  ⟨fun t => (1 / B n) * loopHeightLin τ ((n : ℝ) * (t : ℝ)),
    continuous_const.mul ((continuous_loopHeightLin τ).comp
      (continuous_const.mul continuous_subtype_val))⟩

/-- Evaluation of a normalized looptree-height path. -/
@[simp]
theorem loopHeightPath_apply (B : ℕ → ℝ) (n : ℕ) (τ : PlaneTree) (t : unitInterval) :
    loopHeightPath B n τ t = (1 / B n) * loopHeightLin τ ((n : ℝ) * (t : ℝ)) := by
  rfl

/-- The oscillation of a normalized looptree-height path over pairs at distance at most `δ`.
Every summand is at most `2 * ‖loopHeightPath B n τ‖`, so the real suprema are bounded. The
oscillation is zero for `δ ≤ 0`. -/
noncomputable def loopHeightOscillation (B : ℕ → ℝ) (n : ℕ) (δ : ℝ)
    (τ : PlaneTree) : ℝ :=
  ⨆ s : unitInterval, ⨆ t : unitInterval,
    if |(s : ℝ) - t| ≤ δ then
      |loopHeightPath B n τ s - loopHeightPath B n τ t|
    else 0

/-- Every selected path increment is bounded by the path oscillation. -/
theorem abs_loopHeightPath_sub_le_loopHeightOscillation
    (B : ℕ → ℝ) (n : ℕ) (δ : ℝ) (τ : PlaneTree) {s t : unitInterval}
    (hst : |(s : ℝ) - t| ≤ δ) :
    |loopHeightPath B n τ s - loopHeightPath B n τ t| ≤ loopHeightOscillation B n δ τ := by
  unfold loopHeightOscillation
  have hbound (u v : unitInterval) :
      (if |(u : ℝ) - v| ≤ δ then |loopHeightPath B n τ u - loopHeightPath B n τ v|
        else 0) ≤ 2 * ‖loopHeightPath B n τ‖ := by
    split_ifs
    · have hval (x : unitInterval) :
          |loopHeightPath B n τ x| ≤ ‖loopHeightPath B n τ‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm _ _
      exact (abs_sub _ _).trans (by linarith [hval u, hval v])
    · positivity
  have hinner (u : unitInterval) : BddAbove (Set.range fun v : unitInterval =>
      if |(u : ℝ) - v| ≤ δ then |loopHeightPath B n τ u - loopHeightPath B n τ v|
      else 0) := by
    refine ⟨2 * ‖loopHeightPath B n τ‖, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hbound u v
  have houter : BddAbove (Set.range fun u : unitInterval => ⨆ v : unitInterval,
      if |(u : ℝ) - v| ≤ δ then |loopHeightPath B n τ u - loopHeightPath B n τ v|
      else 0) := by
    refine ⟨2 * ‖loopHeightPath B n τ‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ciSup_le (hbound u)
  calc
    _ = (if |(s : ℝ) - t| ≤ δ then |loopHeightPath B n τ s - loopHeightPath B n τ t|
        else 0) := (ite_eq_left hst).symm
    _ ≤ _ := (le_ciSup (hinner s) t).trans (le_ciSup houter s)

/-- A nonnegative bound on the oscillation is equivalent to the same bound on every selected
path increment. -/
theorem loopHeightOscillation_le_iff (B : ℕ → ℝ) (n : ℕ) (δ : ℝ) (τ : PlaneTree)
    {a : ℝ} (ha : 0 ≤ a) :
    loopHeightOscillation B n δ τ ≤ a ↔ ∀ s t : unitInterval, |(s : ℝ) - t| ≤ δ →
      |loopHeightPath B n τ s - loopHeightPath B n τ t| ≤ a := by
  constructor
  · intro h s t hst
    exact (abs_loopHeightPath_sub_le_loopHeightOscillation B n δ τ hst).trans h
  · intro h
    apply ciSup_le
    intro s
    apply ciSup_le
    intro t
    split_ifs with hst
    · exact h s t hst
    · exact ha

/-- At Gaussian index, `n / B n ^ 2` is eventually bounded in both variance regimes. -/
theorem exists_natCast_div_norming_sq_le {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) / (B n) ^ 2 ≤ C := by
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)
  · obtain ⟨c, hc, he⟩ :=
      Scalar.exists_norming_isEquivalent_sqrt h (Attraction.memLp_offspring_of_integrable_sq hsq)
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < c * Real.sqrt n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact mul_pos hc (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn))
    have ht := (Asymptotics.isEquivalent_iff_tendsto_one (hpos.mono fun _ hn => hn.ne')).mp he
    refine ⟨(2 / c) ^ 2, by positivity, ?_⟩
    filter_upwards [hpos, ht.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)]
      with n hn hratio
    change 1 / 2 < B n / (c * Real.sqrt n) at hratio
    have hle : c * Real.sqrt n / 2 ≤ B n := by
      have hh := (lt_div_iff₀ hn).mp hratio
      linarith
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by
      by_contra hn0
      simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hn0 : (n : ℝ) ≤ 0)] at hn)
    apply (div_le_iff₀ (sq_pos_of_pos ((div_pos hn (by norm_num)).trans_le hle))).2
    have hmul : Real.sqrt n ≤ (2 / c) * B n := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hc).2
      linarith
    rw [← Real.sq_sqrt (Nat.cast_nonneg n), ← mul_pow]
    exact pow_le_pow_left₀ hs.le hmul 2
  · have ht := Survival.tendsto_natCast_div_norming_sq_infiniteVariance h hsq
    exact ⟨1, one_pos, (ht.eventually_lt_const (show (0 : ℝ) < 1 from one_pos)).mono
      fun _ hn => hn.le⟩

/-- Source: [KortchemskiRichier2020], `eqn:DegreMax`. For exact-size Gaussian trees, the
probability that maximum outdegree exceeds `ε B (q k)` tends to zero for every positive `ε`. -/
theorem tendsto_exactMaxDegree_div_norming {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
      {τ | ε * B (q k) < (τ.maxDegree : ℝ)}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨M, _, δ, hδ, hwalk⟩ := eventually_walk_bounds h hqtop hq (half_pos hε) he
  have hn : Tendsto (fun k => (q k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hqtop
  have hb := (Survival.tendsto_B_atTop h).comp hqtop
  filter_upwards [hwalk, hn.eventually_ge_atTop (1 / δ), hb.eventually_ge_atTop (2 / ε)]
    with k hk hn' hb'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply lt_of_le_of_lt _ hk
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_exact_plane_size (hq k)] with τ hτ hbad hgood
  change ε * B (q k) < (τ.maxDegree : ℝ) at hbad
  change PathBounds M δ (ε / 2) (stepPath τ.increments (B (q k))) at hgood
  have hpos := norming_pos_of_admissible h (hq k)
  obtain ⟨i, hi, hinc⟩ := maxDegree_increment τ
  have hgap : |((i + 1 : ℕ) : ℝ) - i| ≤ (τ.size : ℝ) * δ := by
    push_cast
    have hn'' := (div_le_iff₀ hδ).mp hn'
    rw [hτ]
    simpa only [add_sub_cancel_left, abs_one, mul_comm] using hn''
  have hd := lukasiewicz_window τ hpos hgood (Nat.succ_le_of_lt hi) hi.le hgap
  have hh : (τ.lukasiewicz (i + 1) : ℝ) - τ.lukasiewicz i = (τ.maxDegree : ℝ) - 1 := by
    exact_mod_cast hinc
  rw [hh] at hd
  have hsmall := (div_le_iff₀ hε).mp hb'
  change 2 ≤ B (q k) * ε at hsmall
  nlinarith only [hsmall, hbad, hd, le_abs_self ((τ.maxDegree : ℝ) - 1)]

/-- Gaussian order of the maximum looptree height: for every positive tail probability there is
a positive level eventually uniform along the admissible exact sizes. -/
theorem exactMaxLoopHeight_tight {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop,
      (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {τ | M * B (q k) <
          ((Finset.univ.sup fun i : Fin τ.size => loopHeight τ i : ℕ) : ℝ)} < ε := by
  obtain ⟨C, hC, hratio⟩ := exists_natCast_div_norming_sq_le h
  obtain ⟨M, hM, δ, _, hw⟩ := eventually_walk_bounds h hqtop hq one_pos (half_pos hε)
  obtain ⟨L, hL, d, _, hh⟩ := eventually_height_bounds h hqtop hq one_pos (half_pos hε)
  refine ⟨C * L + M, by positivity, ?_⟩
  filter_upwards [hw, hqtop.eventually hratio] with k hk hrat
  let P : Measure PlaneTree := exactPlaneTreeLaw μ (q k)
  let E := {τ : PlaneTree | ¬ PathBounds M δ 1 (stepPath τ.increments (B (q k)))}
  let F := {τ : PlaneTree |
    ¬ PathBounds L d 1 (TailPair.treeHeightPath B (q k) 1 τ.toLocallyFinite)}
  have hsub : {τ | (C * L + M) * B (q k) <
      ((Finset.univ.sup fun i : Fin τ.size => loopHeight τ i : ℕ) : ℝ)}
      ≤ᵐ[P] E ∪ F := by
    filter_upwards [ae_exact_plane_size (hq k)] with τ hτ ht
    by_contra hn
    have hwalk : PathBounds M δ 1 (stepPath τ.increments (B (q k))) :=
      not_not.mp fun he => hn (Or.inl he)
    have hheight : PathBounds L d 1 (TailPair.treeHeightPath B (q k) 1 τ.toLocallyFinite) :=
      not_not.mp fun hf => hn (Or.inr hf)
    have hpos := norming_pos_of_admissible h (hq k)
    rw [← hτ] at hpos hwalk hheight hrat ht
    apply (not_lt_of_ge ?_) ht
    let _ : Nonempty (Fin τ.size) := ⟨⟨0, τ.size_pos⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j : Fin τ.size => loopHeight τ j)
    have hsup : (Finset.univ.sup fun j : Fin τ.size => loopHeight τ j) ≤ loopHeight τ i :=
      Finset.sup_le fun j _ => hi j
    apply (Nat.cast_le.mpr hsup).trans
    have h1 := heightSeq_bound τ hpos hrat hL.le hheight i.isLt.le
    rw [heightSeq_of_lt τ i.isLt] at h1
    have h2 := (le_abs_self _).trans (hwalk.1 (heightNodeTime τ i i.isLt.le))
    rw [stepPath_heightNodeTime τ _ i.isLt.le] at h2
    have h3 := (div_le_iff₀ hpos).mp h2
    have h4 : (loopHeight τ i : ℝ) ≤ (τ.height i : ℝ) + τ.lukasiewicz i := by
      exact_mod_cast loopHeight_le_height_add_lukasiewicz τ i
    calc
      _ ≤ C * L * B τ.size + M * B τ.size := h4.trans (add_le_add h1 h3)
      _ = _ := by ring
  have hbound := ENNReal.toReal_mono (measure_ne_top P (E ∪ F)) (measure_mono_ae hsub)
  exact hbound.trans_lt ((measureReal_union_le E F).trans_lt
    (by linarith [show P.real E < ε / 2 from hk, show P.real F < ε / 2 from hh k]))

/-- Source: [KortchemskiRichier2020], l. 781–785. This is the interpolated counterpart of the
discrete modulus criterion: the exact-size normalized modulus is eventually uniformly small at
a sufficiently fine fixed scale. -/
theorem tendsto_exactLoopHeight_modulus {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {τ | η < loopHeightOscillation B (q k) δ τ} < ε := by
  obtain ⟨C, hC, hratio⟩ := exists_natCast_div_norming_sq_le h
  let a := η / 5
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨M, _, dw, hdw, hw⟩ :=
    eventually_walk_bounds h hqtop hq ha (by positivity : 0 < ε / 3)
  obtain ⟨L, _, dh, hdh, hh⟩ :=
    eventually_height_bounds h hqtop hq (div_pos ha hC) (by positivity : 0 < ε / 3)
  let d := min dw dh
  have hd : 0 < d := lt_min hdw hdh
  refine ⟨d / 2, half_pos hd, ?_⟩
  have hn : Tendsto (fun k => (q k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hqtop
  have htail := tendsto_exactMaxDegree_div_norming h hqtop hq ha
  filter_upwards [hw, hqtop.eventually hratio, hn.eventually_ge_atTop (4 / d),
    htail.eventually_lt_const (by positivity : 0 < ε / 3)] with k hk hrat hsize hdeg
  let P : Measure PlaneTree := exactPlaneTreeLaw μ (q k)
  let E := {τ : PlaneTree | ¬ PathBounds M dw a (stepPath τ.increments (B (q k)))}
  let F := {τ : PlaneTree |
    ¬ PathBounds L dh (a / C) (TailPair.treeHeightPath B (q k) 1 τ.toLocallyFinite)}
  let G := {τ : PlaneTree | a * B (q k) < (τ.maxDegree : ℝ)}
  have hsub : {τ | η < loopHeightOscillation B (q k) (d / 2) τ} ≤ᵐ[P] (E ∪ F) ∪ G := by
    filter_upwards [ae_exact_plane_size (hq k)] with τ hτ hbad
    by_contra hn
    have hwalk : PathBounds M dw a (stepPath τ.increments (B (q k))) :=
      not_not.mp fun he => hn (Or.inl (Or.inl he))
    have hheight : PathBounds L dh (a / C)
        (TailPair.treeHeightPath B (q k) 1 τ.toLocallyFinite) :=
      not_not.mp fun hf => hn (Or.inl (Or.inr hf))
    have hdeg' : (τ.maxDegree : ℝ) ≤ a * B (q k) :=
      le_of_not_gt fun hg => hn (Or.inr hg)
    have hpos := norming_pos_of_admissible h (hq k)
    rw [← hτ] at hpos hwalk hheight hrat hsize hdeg' hbad
    apply (not_lt_of_ge ((loopHeightOscillation_le_iff _ _ _ _ hη.le).2 ?_)) hbad
    intro s t hst
    rw [loopHeightPath_apply, loopHeightPath_apply, ← mul_sub, abs_mul,
      abs_of_pos (one_div_pos.mpr hpos)]
    have hdelta := (div_le_iff₀ hd).mp hsize
    have hgap : |(τ.size : ℝ) * (s : ℝ) - τ.size * (t : ℝ)| + 2 ≤ τ.size * d := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) τ.size)]
      have hst' := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg τ.size)
      linarith
    have hbuf (i j : ℕ)
        (hij : |(i : ℝ) - j| ≤ |(τ.size : ℝ) * (s : ℝ) - τ.size * (t : ℝ)| + 2) :
        |(loopHeight τ i : ℝ) - loopHeight τ j| ≤ η * B τ.size := by
      have hCcancel : C * (a / C) = a := by field_simp
      have hW (r : ℕ) (hr : r ≤ τ.size) (u : ℕ) (hu : u ≤ τ.size)
          (hru : |(r : ℝ) - u| ≤ τ.size * d) :
          |(τ.lukasiewicz r : ℝ) - τ.lukasiewicz u| ≤ a * B τ.size :=
        lukasiewicz_window τ hpos hwalk hr hu (hru.trans
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)))
      have hH (r : ℕ) (hr : r ≤ τ.size) (u : ℕ) (hu : u ≤ τ.size)
          (hru : |(r : ℝ) - u| ≤ τ.size * d) :
          |(τ.heightSeq r : ℝ) - τ.heightSeq u| ≤ a * B τ.size := by
        rw [← hCcancel]
        exact heightSeq_window τ hpos hrat (div_pos ha hC).le hheight hr hu (hru.trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)))
      have he := loopHeight_discrete_window τ (mul_nonneg (Nat.cast_nonneg _) hd.le)
        (mul_pos ha hpos).le (mul_pos ha hpos).le hW hH (hij.trans hgap)
      dsimp [a] at hdeg' he
      linarith
    have he := abs_interpolation_sub_le (fun i => (loopHeight τ i : ℝ))
      (mul_nonneg (Nat.cast_nonneg τ.size) s.property.1)
      (mul_nonneg (Nat.cast_nonneg τ.size) t.property.1) hbuf
    calc
      _ ≤ (1 / B τ.size) * (η * B τ.size) :=
        mul_le_mul_of_nonneg_left he (one_div_pos.mpr hpos).le
      _ = _ := by field_simp
  have hreal := ENNReal.toReal_mono (measure_ne_top P ((E ∪ F) ∪ G)) (measure_mono_ae hsub)
  have hEF : P.real (E ∪ F) ≤ P.real E + P.real F := measureReal_union_le _ _
  have hEFG : P.real ((E ∪ F) ∪ G) ≤ P.real (E ∪ F) + P.real G := measureReal_union_le _ _
  change P.real {τ | η < loopHeightOscillation B (q k) (d / 2) τ} < ε
  exact hreal.trans_lt (hEFG.trans_lt (by
    linarith only [hEF, show P.real E < ε / 3 from hk,
      show P.real F < ε / 3 from hh k, show P.real G < ε / 3 from hdeg]))

/-- Source: [KortchemskiRichier2020], Lemma `lem:tightfd` (i). The laws of the interpolated
looptree-height paths at Gaussian index form a tight set in `C[0,1]`. -/
theorem isTightMeasureSet_exactLoopHeightPath {μ : PMF ℕ} {B : ℕ → ℝ}
    (h : StableDomain μ 2 B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    IsTightMeasureSet (Set.range fun k =>
      ((exactPlaneTreeLaw μ (q k)).map (loopHeightPath B (q k)) :
        Measure C(unitInterval, ℝ))) := by
  have hm : ∀ n, Measurable (loopHeightPath B n) := fun _ => measurable_from_top
  let P k := (exactPlaneTreeLaw μ (q k)).map (loopHeightPath B (q k))
  have huniform (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
      ∃ δ > 0, ∀ k, (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {τ | η < loopHeightOscillation B (q k) δ τ} ≤ ε := by
    obtain ⟨δ₀, hδ₀, he⟩ := tendsto_exactLoopHeight_modulus h hqtop hq hη hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    have hfinite (i : Fin (N + 1)) :
        ∃ d > 0, (exactPlaneTreeLaw μ (q i) : Measure PlaneTree).real
          {τ | η < loopHeightOscillation B (q i) d τ} ≤ ε := by
      obtain ⟨K, hK, hsmall⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (P i : Measure C(unitInterval, ℝ))))
        (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
      obtain ⟨M, _, d, hd, hmod⟩ := compact_path_bounds K hK hη
      refine ⟨d, hd, ?_⟩
      have hKmass := hsmall (P i : Measure _) (mem_singleton _)
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKmass
      change ((P i : Measure _) Kᶜ).toReal ≤ _ at hr
      rw [ENNReal.toReal_ofReal hε.le] at hr
      change (P i : Measure _).real Kᶜ ≤ ε at hr
      rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply (hm _) hK.measurableSet.compl]
        at hr
      apply (measureReal_mono ?_).trans hr
      intro τ hbad hmem
      exact (not_lt_of_ge ((loopHeightOscillation_le_iff _ _ _ _ hη.le).2
        (hmod _ hmem).2)) hbad
    choose d hd hp using hfinite
    have hne : (Finset.univ : Finset (Fin (N + 1))).Nonempty :=
      ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
    let dmin := Finset.univ.inf' hne d
    have hdmin : 0 < dmin := by
      obtain ⟨i, _, heq⟩ := Finset.exists_mem_eq_inf' hne d
      change 0 < Finset.univ.inf' hne d
      rw [heq]
      exact hd i
    refine ⟨min δ₀ dmin, lt_min hδ₀ hdmin, fun k => ?_⟩
    have hmono (b c : ℝ) (hbc : b ≤ c) (τ : PlaneTree)
        (hbad : η < loopHeightOscillation B (q k) b τ) :
        η < loopHeightOscillation B (q k) c τ := by
      by_contra hn
      have hgood := (loopHeightOscillation_le_iff _ _ _ _ hη.le).1 (le_of_not_gt hn)
      exact (not_lt_of_ge ((loopHeightOscillation_le_iff _ _ _ _ hη.le).2
        fun s t hst => hgood s t (hst.trans hbc))) hbad
    by_cases hk : N ≤ k
    · exact (measureReal_mono fun τ ht => hmono _ _ (min_le_left _ _) τ ht).trans (hN k hk).le
    · let i : Fin (N + 1) := ⟨k, by omega⟩
      have hdi : min δ₀ dmin ≤ d i :=
        (min_le_right _ _).trans (Finset.inf'_le d (Finset.mem_univ i))
      exact (measureReal_mono fun τ ht => hmono _ _ hdi τ ht).trans (hp i)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e, _, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hepos := ENNReal.ofReal_pos.mp he
  let b (j : ℕ) : ℝ := (e / 2) * (1 / 2) ^ j
  have hb (j : ℕ) : 0 < b j := by dsimp [b]; positivity
  choose δ hδ hp using fun j : ℕ => huniform (1 / (j + 1 : ℝ)) (b j) (by positivity) (hb j)
  obtain ⟨K, hK, hKmem⟩ := HeightTightness.exists_isCompact_of_height_moduli 1 δ hδ
  refine ⟨K, hK, ?_⟩
  rintro ν ⟨k, rfl⟩
  change (P k : Measure C(unitInterval, ℝ)) Kᶜ ≤ ε
  rw [ProbabilityMeasure.toMeasure_map]
  erw [Measure.map_apply (hm _) hK.measurableSet.compl]
  let E (j : ℕ) : Set PlaneTree :=
    {τ | 1 / (j + 1 : ℝ) < loopHeightOscillation B (q k) (δ j) τ}
  have hsub : loopHeightPath B (q k) ⁻¹' Kᶜ ⊆ ⋃ j, E j := by
    intro τ hτ
    by_contra hn
    apply hτ
    apply hKmem
    · change (1 / B (q k)) * loopHeightLin τ ((q k : ℝ) * 0) = 0
      simp [loopHeightLin, loopHeight_zero]
    · intro j s t hst
      have hgood : loopHeightOscillation B (q k) (δ j) τ ≤ 1 / (j + 1 : ℝ) :=
        le_of_not_gt fun he => hn (mem_iUnion.mpr ⟨j, he⟩)
      exact (abs_loopHeightPath_sub_le_loopHeightOscillation _ _ _ _ hst).trans hgood
  have hprob (j : ℕ) : (exactPlaneTreeLaw μ (q k) : Measure PlaneTree) (E j) ≤
      ENNReal.ofReal (b j) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hp j k)
  have hs : Summable b :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left (e / 2)
  have hsum : ∑' j, b j = e := by
    dsimp only [b]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
    ring
  calc
    _ ≤ (exactPlaneTreeLaw μ (q k) : Measure PlaneTree) (⋃ j, E j) := measure_mono hsub
    _ ≤ ∑' j, (exactPlaneTreeLaw μ (q k) : Measure PlaneTree) (E j) := measure_iUnion_le _
    _ ≤ ∑' j, ENNReal.ofReal (b j) := ENNReal.tsum_le_tsum hprob
    _ = ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (hb j).le) hs, hsum]
    _ ≤ ε := heε.le

end BGW.Looptrees
