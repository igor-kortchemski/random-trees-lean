/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.MeasurableLaws
import BGW.Skorokhod.CompleteMetricInterpolation
import BGW.Skorokhod.TightnessMatching
import BGW.Skorokhod.TightnessPartitions
import BGW.Skorokhod.Continuous
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Regular-grid projections of a càdlàg bridge

Rounding the nodes of a small-oscillation partition upwards aligns the original
partition with the floor-sampled path, including its terminal value.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology

namespace BGW.Skorokhod.ExchangeableBlockBridge

/-- Arbitrary values indexed by the floor of scaled time form a càdlàg path. -/
theorem cadlag_grid_values (k : ℕ) (v : ℕ → ℝ) :
    IsCadlag (fun t : Icc (0 : ℝ) 1 => v ⌊(k : ℝ) * t⌋₊) := by
  by_cases hk : k = 0
  · subst k
    simp
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let a : Icc (0 : ℝ) 1 → ℝ := fun t => k * t
  have ha : Continuous a := continuous_const.mul continuous_subtype_val
  have hmono : StrictMono a := fun s t h => mul_lt_mul_of_pos_left h hkpos
  constructor
  · intro t
    have ht : Tendsto a (𝓝[>] t) (𝓝[≥] (a t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using (hmono hs).le⟩
    have hfloor := (tendsto_floor_right_pure_floor (a t)).comp ht
    simpa only [ContinuousWithinAt, Function.comp_def, Int.floor_toNat, a] using
      (tendsto_pure_nhds (fun j : ℤ => v j.toNat) ⌊a t⌋).comp hfloor
  · intro t
    have ht : Tendsto a (𝓝[<] t) (𝓝[<] (a t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using hmono hs⟩
    have hfloor := (tendsto_floor_left_pure_ceil_sub_one (a t)).comp ht
    refine ⟨v (⌈a t⌉ - 1).toNat, ?_⟩
    simpa only [Function.comp_def, Int.floor_toNat] using
      (tendsto_pure_nhds (fun j : ℤ => v j.toNat) (⌈a t⌉ - 1)).comp hfloor

/-- The regular-grid point of rank `j`, with ranks beyond the grid capped at one.
At zero grid size, `gridPoint 0 j = 0`. -/
def gridPoint (n j : ℕ) : unitInterval :=
  ⟨min 1 ((j : ℝ) / n), le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- Ranks within the grid have their usual scaled coordinate. -/
theorem coe_gridPoint {n j : ℕ} (hj : j ≤ n) :
    (gridPoint n j : ℝ) = (j : ℝ) / n := by
  by_cases hn : n = 0
  · simp [gridPoint, hn]
  · exact min_eq_right ((div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hj))

/-- A floor-sampled rank is at most the terminal rank. -/
theorem floor_le_grid (n : ℕ) (u : unitInterval) : ⌊(n : ℝ) * u⌋₊ ≤ n := by
  exact (Nat.floor_mono (mul_le_mul_of_nonneg_left u.2.2 (Nat.cast_nonneg n))).trans
    (by simp)

private theorem ceil_le_grid (n : ℕ) (u : unitInterval) : ⌈(n : ℝ) * u⌉₊ ≤ n := by
  exact Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left u.2.2 (Nat.cast_nonneg n))

/-- Evaluation at the preceding grid point as a càdlàg path. At zero grid size,
`gridProjection 0 b` is constant at `b 0`. -/
def gridProjection (n : ℕ) (b : D 1 ℝ) : D 1 ℝ where
  toFun t := b (gridPoint n ⌊(n : ℝ) * t⌋₊)
  isCadlag' := cadlag_grid_values n (fun j => b (gridPoint n j))

/-- The floor-sampled path is a measurable function of the source path. -/
theorem measurable_gridProjection (n : ℕ) : Measurable (gridProjection n) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (gridProjection n) (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
      dense_univ zero_le_one (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp]
  exact fun t _ => (measurable_eval (gridPoint n ⌊(n : ℝ) * t⌋₊)).comap_le

private def upper (n : ℕ) (t : unitInterval) := gridPoint n ⌈(n : ℝ) * t⌉₊

private theorem upper_tendsto (t : unitInterval) :
    Tendsto (fun n => (upper n t : ℝ)) atTop (𝓝 (t : ℝ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  change dist (gridPoint n ⌈(n : ℝ) * t⌉₊ : ℝ) (t : ℝ) ≤ _
  rw [Real.dist_eq, coe_gridPoint (ceil_le_grid n t)]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [show (⌈(n : ℝ) * t⌉₊ : ℝ) / n - t = ((⌈(n : ℝ) * t⌉₊ : ℝ) - n * t) / n by
    field_simp, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right (Nat.abs_ceil_sub_le (mul_nonneg hn'.le t.2.1)) hn'.le

private theorem round_adjunction {n : ℕ} (hn : 0 < n) (s t : unitInterval) :
    upper n s ≤ t ↔ s ≤ gridPoint n ⌊(n : ℝ) * t⌋₊ := by
  change (gridPoint n ⌈(n : ℝ) * s⌉₊ : ℝ) ≤ t ↔ (s : ℝ) ≤ gridPoint n ⌊(n : ℝ) * t⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [coe_gridPoint (ceil_le_grid n s), coe_gridPoint (floor_le_grid n t),
    div_le_iff₀ hn', le_div_iff₀ hn', mul_comm (t : ℝ), mul_comm (s : ℝ),
    ← Nat.le_floor_iff (mul_nonneg hn'.le t.2.1), Nat.ceil_le]

/-- Regular-grid sampling converges pathwise in the Skorokhod metric. -/
theorem tendsto_gridProjection (b : D 1 ℝ) : Tendsto (fun n => gridProjection n b) atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (1 / 2 : ℝ) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hδ₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨k, p, h0, h1, hmono, hosc⟩ := exists_partition_dist_le b zero_le_one hδ
  let x (i : Fin (k + 1)) : unitInterval := ⟨p i,
    h0 ▸ hmono.monotone (Fin.zero_le i), h1 ▸ hmono.monotone (Fin.le_last i)⟩
  have hpair (i j : Fin (k + 1)) : ∀ᶠ n : ℕ in atTop, x i ≤ x j →
      (1 - δ) * ((x j : ℝ) - x i) ≤ (upper n (x j) : ℝ) - upper n (x i) ∧
        (upper n (x j) : ℝ) - upper n (x i) ≤ (1 + δ) * ((x j : ℝ) - x i) := by
    by_cases hi : i = j
    · subst j; simp
    by_cases hij : i < j
    · have hx : (x i : ℝ) < x j := hmono hij
      have h := (upper_tendsto (x j)).sub (upper_tendsto (x i))
      have hp := mul_pos hδ (sub_pos.mpr hx)
      let d := (x j : ℝ) - x i
      have hlo : (1 - δ) * d < d := by dsimp [d]; linarith only [hp]
      have hhi : d < (1 + δ) * d := by dsimp [d]; linarith only [hp]
      filter_upwards [h.eventually (Ioo_mem_nhds hlo hhi)] with n hn using
        fun _ => ⟨hn.1.le, hn.2.le⟩
    · exact Eventually.of_forall fun _ h => False.elim
        (hij (lt_of_le_of_ne (hmono.le_iff_le.mp (show p i ≤ p j from h)) hi))
  have hall := eventually_all.mpr fun i => eventually_all.mpr (hpair i)
  filter_upwards [hall, eventually_gt_atTop 0] with n hp hn
  have hx0 : x 0 = 0 := Subtype.ext h0
  have hx1 : x (Fin.last k) = 1 := Subtype.ext h1
  have hu1 : upper n 1 = 1 := by
    apply Subtype.ext
    simp [upper, gridPoint, (by positivity : (n : ℝ) ≠ 0)]
  obtain ⟨σ, hσ, hbound⟩ := exists_timeChange_of_finite_secant_bounds x (upper n ∘ x)
    0 (Fin.last k) h0 h1 (by simp [hx0, upper, gridPoint]) (by simp [hx1, hu1])
    (sub_pos.mpr hδ₁) (by linarith : 1 - δ ≤ 1 + δ) hp
  rw [dist_comm, dist_eq_j1Dist]
  refine (j1Dist_le_timeChange_cost zero_le_one b (gridProjection n b) σ).trans_lt ?_
  apply lt_of_le_of_lt (max_le ?_ ?_) hδ'
  · apply ciSup_le
    intro t
    have hs := hbound 0 t t.2.1
    have hzero : σ 0 = 0 := TimeChange.apply_zero σ zero_le_one
    rw [hzero] at hs
    change (1 - δ) * ((t : ℝ) - 0) ≤ (σ t : ℝ) - 0 ∧ _ at hs
    simp at hs
    have ht := mul_le_mul_of_nonneg_left t.2.2 hδ.le
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ht]
  · apply ciSup_le
    intro t
    by_cases ht : t = 1
    · subst t
      have hs : σ 1 = 1 := by simpa only [hx1, Function.comp_apply, hu1] using hσ (Fin.last k)
      simp [hs, gridProjection, gridPoint, (by positivity : (n : ℝ) ≠ 0), hδ.le]
    obtain ⟨i, hi, hi'⟩ := exists_halfOpen_partition_block p (by simpa [h0] using t.2.1)
      (by rw [h1]; exact lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h)))
    have hsl : upper n (x i.castSucc) ≤ σ t := (hσ i.castSucc).ge.trans (σ.monotone hi)
    have hsu : σ t < upper n (x i.succ) := (σ.strictMono hi').trans_le (hσ i.succ).le
    exact hosc i t _ hi hi' ((round_adjunction hn _ _).mp hsl)
      (lt_of_not_ge fun h => hsu.not_ge ((round_adjunction hn _ _).mpr h))

/-- Each law may use its own sufficiently fine grid. The residual theorem permits every
such diverging choice of meshes. -/
theorem exists_projection_mesh (μ : ℕ → ProbabilityMeasure (D 1 ℝ)) :
    ∃ q : ℕ → ℕ, (∀ k, 0 < q k) ∧ Tendsto q atTop atTop ∧ ∀ r > 0,
      Tendsto (fun k => (μ k).toMeasure.real
        {b | r ≤ dist (gridProjection (4 * q k) b) b}) atTop (𝓝 0) := by
  let d (k : ℕ) : ℝ := 1 / (k + 1 : ℕ)
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hdpos (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hm : Tendsto (fun q : ℕ => 4 * q) atTop atTop :=
    tendsto_atTop_mono (fun q => by change q ≤ 4 * q; omega) tendsto_id
  have hex (k : ℕ) : ∃ q : ℕ, k + 1 ≤ q ∧ (μ k).toMeasure.real
      {b | d k ≤ dist (gridProjection (4 * q) b) b} < d k := by
    have h := tendstoInMeasure_of_tendsto_ae_of_measurable_edist (μ := (μ k).toMeasure)
      (g := id) (f := gridProjection) (fun n => (measurable_gridProjection n).edist measurable_id)
      (ae_of_all _ tendsto_gridProjection)
    have hlim := ((tendstoInMeasure_iff_measureReal_dist.mp h (d k) (hdpos k)).comp hm)
    exact ((eventually_ge_atTop (k + 1)).and (hlim.eventually_lt_const (hdpos k))).exists
  choose q hq hdq using hex
  refine ⟨q, fun k => by have := hq k; omega, tendsto_atTop_mono (fun k => (hq k).trans' (by
    change k ≤ k + 1; omega)) tendsto_id, fun r hr => ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hd
  filter_upwards [hd.eventually_lt_const hr] with k hk
  exact (measureReal_mono (μ := (μ k).toMeasure) (fun b hb => hk.le.trans hb)).trans (hdq k).le

end BGW.Skorokhod.ExchangeableBlockBridge
