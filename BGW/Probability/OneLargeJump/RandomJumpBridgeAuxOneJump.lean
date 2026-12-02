/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.ArmendarizLoulakis
public import BGW.Skorokhod.ExitPartition
public import BGW.Skorokhod.Measurable
import BGW.Skorokhod.MeasurableCylinders
import BGW.Skorokhod.Scaling
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Random-jump bridges

A càdlàg path with one jump at a uniform random time, together with the finite step-path
interface and the conditioned-walk convergence theorem used for non-generic bridges.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump

open MeasureTheory Filter
open scoped Topology BigOperators
open BGW.Skorokhod
open BGW.Probability.OneLargeJump.ArmendarizLoulakis (alSwapDrop)

noncomputable section

/-- The one-jump function `t ↦ j 𝟙{v ≤ t}` on `[0,1]`. -/
private def oneJumpPathFun (j v : ℝ) (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  if v ≤ (t : ℝ) then j else 0

/-- The one-jump function is càdlàg: it is a right-continuous step function with at most one
jump. -/
private theorem isCadlag_oneJumpPathFunOn (T j v : ℝ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) T => if v ≤ (t : ℝ) then j else 0) := by
  have hreal : IsCadlag (fun t : ℝ => if v ≤ t then j else 0) := by
    constructor
    · intro x
      by_cases hx : v ≤ x
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hyv : v ≤ y := hx.trans hy.le
        simp [hyv, hx]
      · apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hx))] with y hy
        have hyv : ¬v ≤ y := not_le_of_gt hy
        simp [hyv, hx]
    · intro x
      by_cases hx : v < x
      · refine ⟨j, ?_⟩
        apply tendsto_const_nhds.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with y hy
        have hyv : v ≤ y := hy.le
        simp [hyv]
      · refine ⟨0, ?_⟩
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hyv : ¬v ≤ y := not_le_of_gt (hy.trans_le (le_of_not_gt hx))
        simp [hyv]
  constructor
  · intro x
    have h := hreal.isRightContinuous (x : ℝ)
    have hc : Tendsto (fun y : Set.Icc (0 : ℝ) T => (y : ℝ))
        (𝓝[>] x) (𝓝[>] (x : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact continuous_subtype_val.continuousAt.continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hy
    exact Filter.Tendsto.comp h hc
  · intro x
    obtain ⟨l, hl⟩ := hreal.tendsto_nhdsLT (x : ℝ)
    refine ⟨l, hl.comp ?_⟩
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact continuous_subtype_val.continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hy

/-- The one-jump function is càdlàg: it is a right-continuous step function with at most one
jump. -/
private theorem isCadlag_oneJumpPathFun (j v : ℝ) : IsCadlag (oneJumpPathFun j v) := by
  exact isCadlag_oneJumpPathFunOn 1 j v

/-- The càdlàg one-jump path `t ↦ j 𝟙{v ≤ t}` in `D[0,1]`: a jump of size `j` at time `v`.
For `v ≤ 0` it is the constant path `j`; at `v = 1` the jump is terminal; for `v > 1` or
`j = 0` it is zero. All probabilistic uses have `v ∈ [0,1]`. -/
@[no_expose]
def oneJumpPath (j v : ℝ) : D 1 ℝ where
  toFun := oneJumpPathFun j v
  isCadlag' := isCadlag_oneJumpPathFun j v

/-- Evaluation of the one-jump path. -/
@[simp] theorem oneJumpPath_apply (j v : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    oneJumpPath j v t = if v ≤ (t : ℝ) then j else 0 := by
  rfl

/-- The jump time enters measurably: `v ↦ oneJumpPath j v` is Borel measurable into the J1
space, proved from `measurableSpace_eq_iSup_comap_eval` since each evaluation is a half-line
indicator. -/
theorem measurable_oneJumpPath (j : ℝ) : Measurable (oneJumpPath j) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (oneJumpPath j) (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
      dense_univ (by norm_num) (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  have ht : Measurable (fun v : ℝ => oneJumpPath j v t) := by
    simp only [oneJumpPath_apply]
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  exact ht.comap_le

/-- The one-jump path is jointly continuous in its jump size and interior jump time for the J1
metric. The proof uses an explicit jump-position estimate. -/
private theorem continuousAt_oneJumpPath_joint (j v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ => oneJumpPath p.1 p.2) (j, v) := by
  by_cases hj : j = 0
  · subst j
    change Tendsto (fun p : ℝ × ℝ => oneJumpPath p.1 p.2) (𝓝 (0, v))
      (𝓝 (oneJumpPath 0 v))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hnorm : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, v), |p.1| < ε := by
      have h := (continuousAt_fst (X := ℝ) (Y := ℝ) (p := (0, v))).norm
      exact (tendsto_order.1 h).2 _ (by simpa using hε)
    filter_upwards [hnorm] with p hp
    calc
      dist (oneJumpPath p.1 p.2) (oneJumpPath 0 v) ≤
          ⨆ t, dist (oneJumpPath p.1 p.2 t) (oneJumpPath 0 v t) :=
        dist_le_iSup_dist _ _
      _ ≤ |p.1| := by
        apply ciSup_le
        intro t
        have hz : (if v ≤ (t : ℝ) then (0 : ℝ) else 0) = 0 := by split_ifs <;> rfl
        by_cases hp' : p.2 ≤ (t : ℝ)
        · simp only [oneJumpPath_apply, hp', hz, ↓reduceIte, dist_zero_right,
          Real.norm_eq_abs, le_rfl]
        · simp only [oneJumpPath_apply, hp', hz, ↓reduceIte, dist_self, abs_nonneg]
      _ < ε := hp
  · let base : D 2 ℝ :=
      ⟨fun t => if v ≤ (t : ℝ) then j else 0, isCadlag_oneJumpPathFunOn 2 j v⟩
    have hbase : ContinuousAt base ⟨1, by norm_num, by norm_num⟩ := by
      change Tendsto base _ _
      have hb : base ⟨1, by norm_num, by norm_num⟩ = j := by simp [base, hv.2.le]
      rw [hb]
      apply tendsto_const_nhds.congr'
      have hv1 : (⟨v, hv.1.le, by linarith [hv.2]⟩ : Set.Icc (0 : ℝ) 2) <
          ⟨1, by norm_num, by norm_num⟩ := by exact hv.2
      filter_upwards [Ioi_mem_nhds hv1] with y hy
      simp [base, hy.le]
    let s : ℝ × ℝ → Set.Ioi (0 : ℝ) := fun p =>
      ⟨v / max p.2 (v / 2), div_pos hv.1
        ((half_pos hv.1).trans_le (le_max_right _ _))⟩
    let F : ℝ × ℝ → D 2 ℝ × ℝ × Set.Ioi (0 : ℝ) := fun p => (base, p.1 / j, s p)
    have hs : ContinuousAt s (j, v) := by
      rw [ContinuousAt, tendsto_subtype_rng]
      exact continuousAt_const.div
        (continuousAt_snd.max continuousAt_const)
        ((half_pos hv.1).trans_le (le_max_right _ _)).ne'
    have hF : ContinuousAt F (j, v) := by
      exact continuousAt_const.prodMk ((continuousAt_fst.div_const j).prodMk hs)
    have hFc : F (j, v) = (base, 1, ⟨1, Set.mem_Ioi.mpr one_pos⟩) := by
      simp [F, s, hj, hv.1.ne', max_eq_left (by linarith [hv.1] : v / 2 ≤ v)]
    have hscale : ContinuousAt (fun p : ℝ × ℝ => timeSpaceScale 1 (by norm_num) (F p))
        (j, v) := by
      have hc := continuousAt_timeSpaceScale (T := 2) (a := 1) zero_lt_one
        (by norm_num) hbase
      rw [← hFc] at hc
      exact hc.comp hF
    have heq : (fun p : ℝ × ℝ => timeSpaceScale 1 (by norm_num) (F p)) =ᶠ[𝓝 (j, v)]
        (fun p => oneJumpPath p.1 p.2) := by
      have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (j, v), v / 2 < p.2 := by
        exact (tendsto_order.1 (continuousAt_snd (p := (j, v)))).1 _
          (half_lt_self hv.1)
      filter_upwards [hp] with p hp'
      apply BGW.Skorokhod.ext
      intro t
      have hp0 : 0 < p.2 := (half_pos hv.1).trans hp'
      have hs0 : 0 < v / p.2 := div_pos hv.1 hp0
      have hs2 : v / p.2 < 2 := (div_lt_iff₀ hp0).2 (by linarith)
      have hst : v / p.2 * (t : ℝ) ≤ 2 := by
        calc
          v / p.2 * (t : ℝ) ≤ v / p.2 * 1 :=
            mul_le_mul_of_nonneg_left t.2.2 hs0.le
          _ = v / p.2 := mul_one _
          _ ≤ 2 := hs2.le
      have hmax : max p.2 (v / 2) = p.2 := max_eq_left hp'.le
      have hiff : v ≤ v / p.2 * (t : ℝ) ↔ p.2 ≤ (t : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp0, mul_le_mul_iff_of_pos_left hv.1]
      change (p.1 / j) * (if v ≤ min ((s p : ℝ) * (t : ℝ)) 2 then j else 0) = _
      dsimp only [s]
      simp only [hmax, min_eq_left hst, hiff]
      by_cases h : p.2 ≤ (t : ℝ) <;> simp [h, hj]
    exact hscale.congr heq

/-- The one-jump path varies continuously in the J1 metric for jump times in the open unit
interval. -/
theorem continuousOn_oneJumpPath (j : ℝ) : ContinuousOn (oneJumpPath j) (Set.Ioo 0 1) := by
  intro v hv
  exact ((continuousAt_oneJumpPath_joint j v hv).comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

/-- The random-jump bridge law: the law of `t ↦ κ 𝟙{R ≤ t}` with `R` uniform on `[0,1]`
(Mathlib's `volume` on `unitInterval`). -/
def oneJumpBridgeLaw (κ : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  ProbabilityMeasure.map (⟨volume, inferInstance⟩ : ProbabilityMeasure unitInterval)
    (fun v : unitInterval => oneJumpPath κ v)

/-- The underlying measure of the random-jump bridge is the pushforward of uniform volume.
Use this with `measurable_oneJumpPath` in map and integral calculations. -/
@[simp] theorem oneJumpBridgeLaw_toMeasure (κ : ℝ) :
    (oneJumpBridgeLaw κ : Measure (D 1 ℝ)) =
      (volume : Measure unitInterval).map (fun v : unitInterval => oneJumpPath κ v) := by
  rfl

/-- The rescaled step path of a finite vector: `t ↦ (y 0 + ⋯ + y (⌊n t⌋ - 1)) / b`, the
existing `realStepPath 1 n b` of the zero-extended vector. It is the zero path when `n = 0`
or `b = 0`, and at `t = 1` it is the full sum divided by `b`. -/
def finStepPath (n : ℕ) (b : ℝ) (y : Fin n → ℝ) : D 1 ℝ :=
  realStepPath 1 n b (fun i => if h : i < n then y ⟨i, h⟩ else 0)

/-- Evaluation of the finite-vector step path, obtained from `realStepPath_apply` and
`partialSum`. -/
theorem finStepPath_apply (n : ℕ) (b : ℝ) (y : Fin n → ℝ) (t : Set.Icc (0 : ℝ) 1) :
    finStepPath n b y t =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n =>
        (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), y i) / b := by
  classical
  rw [finStepPath, realStepPath_apply]
  congr 1
  rw [BGW.Probability.RealWalk.partialSum]
  let z : ℕ → ℝ := fun i => if h : i < n then y ⟨i, h⟩ else 0
  let m := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hmnR : (m : ℝ) ≤ n := by
    calc
      (m : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left t.2.2 (by positivity)
      _ = n := mul_one _
  have hmn : m ≤ n := by exact_mod_cast hmnR
  have hz (i : Fin n) : z i = y i := by simp [z, i.isLt]
  have hrw : (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), y i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), z i := by
    apply Finset.sum_congr rfl
    intro i _
    exact (hz i).symm
  change (∑ i ∈ Finset.range m, z i) = _
  rw [hrw, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m then z i else 0) n]
  calc
    (∑ i ∈ Finset.range m, z i) = ∑ i ∈ Finset.range m, if i < m then z i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    _ = ∑ i ∈ Finset.range n, if i < m then z i else 0 := by
      apply Finset.sum_subset (Finset.range_mono hmn)
      intro i hi hni
      simp only [Finset.mem_range, not_lt] at hni
      simp [hni]

/-- The finite-vector step path is measurable in the vector, using evaluation-generated Borel
sets and measurability of each finite filtered sum divided by `b`. -/
theorem measurable_finStepPath (n : ℕ) (b : ℝ) : Measurable (finStepPath n b) := by
  classical
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (finStepPath n b) (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
      dense_univ (by norm_num) (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  simp only [finStepPath_apply]
  exact (by fun_prop : Measurable (fun y : Fin n → ℝ =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin n =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), y i) / b)).comap_le


end

end BGW.Probability.OneLargeJump
