/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.RandomJumpBridgeAuxIndex
import all BGW.Probability.OneLargeJump.RandomJumpBridgeAuxCond
import all BGW.Probability.OneLargeJump.RandomJumpBridgeAuxIndex
import all BGW.Probability.OneLargeJump.RandomJumpBridgeAuxPath
import all BGW.Probability.OneLargeJump.RandomJumpBridgeAuxTime
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import BGW.MetricMeasure.WeakPerturbation
import BGW.Skorokhod.Separable

/-!
# Assembly of the random-jump bridge limit

The conditioned path is compared with a single jump at its first-maximum position.  Residual
control bounds this comparison, strict-cell uniformity identifies the limiting law, and the
unit-interval grid supplies the continuous uniform time.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.RandomJumpBridge

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators
open BGW.Probability.OneLargeJump.ArmendarizLoulakis
open BGW.Skorokhod
open BGW.Probability.TotalVariation (tvDist_map_le)

noncomputable section

/-- The right edge of the first maximum's grid cell. -/
private def firstJumpTime : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, z => (((firstMaxIndex z : ℕ) : ℝ) + 1) / (m + 1)

/-- The one-jump path at the normalized first-maximum position. -/
private def firstJumpPath (a : ℝ) (n : ℕ) (z : Fin n → ℝ) : D 1 ℝ :=
  oneJumpPath a (firstJumpTime n z)

/-- The normalized first-maximum position is measurable. -/
private theorem measurable_firstJumpTime (n : ℕ) : Measurable (firstJumpTime n) := by
  cases n with
  | zero => exact measurable_const
  | succ m =>
      have hval : Measurable (fun z : Fin (m + 1) → ℝ => (firstMaxIndex z).val) :=
        (measurable_of_countable _).comp (al_firstMaxIndex_measurable (n := m))
      exact (((MeasurableEmbedding.natCast (α := ℝ)).measurable.comp hval).add_const 1).div_const _

/-- The first-maximum one-jump path is measurable. -/
private theorem measurable_firstJumpPath (a : ℝ) (n : ℕ) : Measurable (firstJumpPath a n) :=
  (measurable_oneJumpPath a).comp (measurable_firstJumpTime n)

/-- The discretized uniform one-jump reference law. -/
private def gridRefLaw (a : ℝ) (n : ℕ) : ProbabilityMeasure (D 1 ℝ) :=
  ProbabilityMeasure.map (⟨volume, inferInstance⟩ : ProbabilityMeasure unitInterval)
    (fun u : unitInterval => oneJumpPath a (gridTime n u))

/-- The discretized reference laws converge to the continuous one-jump law. -/
private theorem tendsto_gridRefLaw {a : ℕ → ℝ} {κ : ℝ} (ha : Tendsto a atTop (𝓝 κ)) :
    Tendsto (fun n => gridRefLaw (a n) n) atTop (𝓝 (oneJumpBridgeLaw κ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  apply (tendsto_grid_oneJump_integrals ha f).congr'
  filter_upwards [] with n
  have hm : (gridRefLaw (a n) n : Measure (D 1 ℝ)) =
      (volume : Measure unitInterval).map (fun u => oneJumpPath (a n) (gridTime n u)) := by
    rfl
  rw [hm]
  exact (integral_map ((measurable_oneJumpPath (a n)).comp
    (measurable_gridTime n)).aemeasurable f.continuous.aestronglyMeasurable).symm

/-- On a non-null window, total variation to the discretized reference is at most twice the
residual-bad mass. -/
private theorem tvDist_firstJump_grid_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {η b x : ℝ} {m : ℕ} (hb : 0 < b) (hscale : 3 * η + 1 / b < x / b)
    (hE : (Measure.pi fun _ : Fin (m + 1) => ρ)
      {z | ∑ i, z i ∈ Set.Ioc x (x + 1)} ≠ 0) :
    tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin (m + 1) => ρ)
      {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}).map (firstJumpPath (x / b) (m + 1)))
      (gridRefLaw (x / b) (m + 1) : Measure (D 1 ℝ)) ≤
      2 * (ProbabilityTheory.cond (Measure.pi fun _ : Fin (m + 1) => ρ)
        {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}).real
        {z | alResidual (firstMaxIndex z) z ∈ residualBad η b m} := by
  let P : Measure (Fin (m + 1) → ℝ) := ProbabilityTheory.cond (Measure.pi fun _ => ρ)
    {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}
  let _ : IsProbabilityMeasure P := ProbabilityTheory.cond_isProbabilityMeasure hE
  let H : Fin (m + 1) → D 1 ℝ := fun k =>
    oneJumpPath (x / b) ((((k : ℕ) : ℝ) + 1) / (m + 1))
  have hH : Measurable H := by
    apply (measurable_oneJumpPath (x / b)).comp
    fun_prop
  have hleft : P.map (firstJumpPath (x / b) (m + 1)) = (P.map firstMaxIndex).map H := by
    rw [Measure.map_map hH al_firstMaxIndex_measurable]
    rfl
  have hgrid : (gridRefLaw (x / b) (m + 1) : Measure (D 1 ℝ)) =
      (uniformOn Set.univ : Measure (Fin (m + 1))).map H := by
    change (volume : Measure unitInterval).map
      (fun u => oneJumpPath (x / b) (gridTime (m + 1) u)) = _
    have hfun : (fun u => oneJumpPath (x / b) (gridTime (m + 1) u)) =
        H ∘ gridIndex (m + 1) (Nat.succ_pos m) := by
      funext u
      simp [H, gridTime_of_pos]
    rw [hfun, ← map_gridIndex (m + 1) (Nat.succ_pos m), Measure.map_map hH
      (measurable_gridIndex _ _)]
  calc
    tvDist (P.map (firstJumpPath (x / b) (m + 1)))
        (gridRefLaw (x / b) (m + 1) : Measure (D 1 ℝ)) =
        tvDist ((P.map firstMaxIndex).map H)
          ((uniformOn Set.univ : Measure (Fin (m + 1))).map H) := by rw [hleft, hgrid]
    _ ≤ tvDist (P.map firstMaxIndex) (uniformOn Set.univ : Measure (Fin (m + 1))) :=
        tvDist_map_le _ _ _ hH
    _ ≤ 2 * P.real (strictMaxEvent m)ᶜ :=
        tvDist_map_firstMax_le P (fun k l => cond_strictMaxAt_real_eq ρ k l)
    _ ≤ 2 * P.real {z | alResidual (firstMaxIndex z) z ∈ residualBad η b m} := by
        exact mul_le_mul_of_nonneg_left (cond_strictMaxEvent_compl_le ρ hb hscale m) (by norm_num)

/-- Total variation between the actual first-jump approximation and the uniform-grid reference
tends to zero. -/
private theorem tendsto_tvDist_firstJump_grid (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {x b : ℕ → ℝ} {η : ℝ}
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0))
    (hres : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
        (residualBad η (b n) (n - 1))) atTop (𝓝 0))
    (hb : ∀ᶠ n : ℕ in atTop, 0 < b n)
    (hscale : ∀ᶠ n : ℕ in atTop, 3 * η + 1 / b n < x n / b n) :
    Tendsto (fun n => tvDist
      ((conditionedPiLaw ρ x n).map (firstJumpPath (x n / b n) n) : Measure (D 1 ℝ))
      (gridRefLaw (x n / b n) n : Measure (D 1 ℝ))) atTop (𝓝 0) := by
  have hbad := tendsto_cond_residualBad ρ htv hres
  apply squeeze_zero' (Eventually.of_forall fun _ => tvDist_nonneg) ?_
    (by simpa using hbad.const_mul 2)
  filter_upwards [hb, hscale, eventually_conditionedPiLaw_toMeasure ρ htv,
    eventually_window_ne_zero ρ htv, eventually_gt_atTop 0] with n hbn hsn hEn hwin hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [ProbabilityMeasure.toMeasure_map, hEn]
  exact tvDist_firstJump_grid_le ρ hbn hsn hwin

/-- The first-jump approximation converges weakly to the continuous random-jump law. -/
private theorem tendsto_firstJumpPath (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {x b : ℕ → ℝ} {κ η : ℝ} (ha : Tendsto (fun n => x n / b n) atTop (𝓝 κ))
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0))
    (hres : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
        (residualBad η (b n) (n - 1))) atTop (𝓝 0))
    (hb : ∀ᶠ n : ℕ in atTop, 0 < b n)
    (hscale : ∀ᶠ n : ℕ in atTop, 3 * η + 1 / b n < x n / b n) :
    Tendsto (fun n => (conditionedPiLaw ρ x n).map (firstJumpPath (x n / b n) n)) atTop
      (𝓝 (oneJumpBridgeLaw κ)) := by
  exact tendsto_probabilityMeasure_of_tvDist _ _ _ (tendsto_gridRefLaw ha)
    (tendsto_tvDist_firstJump_grid ρ htv hres hb hscale)

/-- The probability of a prescribed path-comparison error tends to zero. -/
private theorem tendsto_firstJump_path_error (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {x b : ℕ → ℝ} (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0))
    (hbT : Tendsto b atTop atTop)
    (hres : ∀ η > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
      {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * b n <
        |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
      atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => (conditionedPiLaw ρ x n : Measure (Fin n → ℝ)).real
      {z | ε < dist (finStepPath n (b n) z) (firstJumpPath (x n / b n) n z)}) atTop (𝓝 0) := by
  intro ε hε
  let η := ε / 12
  have hη : 0 < η := by dsimp [η]; positivity
  have hresN : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
      (residualBad η (b n) (n - 1))) atTop (𝓝 0) := by
    simpa only [residualBad, finPrefix] using hres η hη
  have hbad := tendsto_cond_residualBad ρ htv hresN
  have hbinv : Tendsto (fun n => 1 / b n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hbT
  have hsmall : ∀ᶠ n : ℕ in atTop, 6 * η + 1 / b n < ε := by
    have hlim : Tendsto (fun n => 6 * η + 1 / b n) atTop (𝓝 (ε / 2)) := by
      have hlim0 := hbinv.const_add (6 * η)
      have he : 6 * η = ε / 2 := by dsimp [η]; ring
      simpa only [he, add_zero] using hlim0
    exact hlim.eventually_lt_const (by linarith)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbad
  filter_upwards [hsmall, hbT.eventually_gt_atTop 0,
    eventually_conditionedPiLaw_toMeasure ρ htv, eventually_gt_atTop 0] with n hsn hbn hEn hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hEn]
  let P : Measure (Fin (m + 1) → ℝ) := ProbabilityTheory.cond (Measure.pi fun _ => ρ)
    {z | ∑ i, z i ∈ Set.Ioc (x (m + 1)) (x (m + 1) + 1)}
  let E : Set (Fin (m + 1) → ℝ) :=
    {z | ∑ i, z i ∈ Set.Ioc (x (m + 1)) (x (m + 1) + 1)}
  let A : Set (Fin (m + 1) → ℝ) :=
    {z | alResidual (firstMaxIndex z) z ∈ residualBad η (b (m + 1)) m}
  have hsub : {z | ε < dist (finStepPath (m + 1) (b (m + 1)) z)
      (firstJumpPath (x (m + 1) / b (m + 1)) (m + 1) z)} ⊆ A ∪ Eᶜ := by
    intro z hz
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    · by_cases hzE : z ∈ E
      · exfalso
        exact (not_lt_of_ge
          (dist_finStepPath_oneJumpPath_le hbn z (firstMaxIndex z) hzE hzA)) (hsn.trans hz)
      · exact Or.inr hzE
  have hzE : P.real Eᶜ = 0 := cond_real_compl_window ρ
  calc
    P.real {z | ε < dist (finStepPath (m + 1) (b (m + 1)) z)
        (firstJumpPath (x (m + 1) / b (m + 1)) (m + 1) z)} ≤ P.real (A ∪ Eᶜ) :=
      measureReal_mono hsub
    _ ≤ P.real A + P.real Eᶜ := measureReal_union_le _ _
    _ = P.real A := by rw [hzE, add_zero]

/-- The packaged conditioned step paths converge to the random one-jump bridge. -/
private theorem tendsto_conditioned_finStepPath (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {x b : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hb : Tendsto b atTop atTop)
    (hx : Tendsto (fun n : ℕ => x n / b n) atTop (𝓝 κ))
    (htv : Tendsto (fun n : ℕ => tvDist ((ProbabilityTheory.cond
        (Measure.pi fun _ : Fin n => ρ) {y | ∑ i, y i ∈ Set.Ioc (x n) (x n + 1)}).map
          (alSwapDrop n)) (Measure.pi fun _ : Fin (n - 1) => ρ)) atTop (𝓝 0))
    (hres : ∀ η > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
        {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * b n <
          |∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i|})
        atTop (𝓝 0)) :
    Tendsto (fun n => (conditionedPiLaw ρ x n).map (finStepPath n (b n))) atTop
      (𝓝 (oneJumpBridgeLaw κ)) := by
  let η := κ / 6
  have hη : 0 < η := by dsimp [η]; positivity
  have hresN : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
      (residualBad η (b n) (n - 1))) atTop (𝓝 0) := by
    simpa only [residualBad, finPrefix] using hres η hη
  have hbpos : ∀ᶠ n : ℕ in atTop, 0 < b n := hb.eventually_gt_atTop 0
  have hbinv : Tendsto (fun n => 1 / b n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hb
  have hleft : Tendsto (fun n => 3 * η + 1 / b n) atTop (𝓝 (κ / 2)) := by
    have hlim0 := hbinv.const_add (3 * η)
    have he : 3 * η = κ / 2 := by dsimp [η]; ring
    simpa only [he, add_zero] using hlim0
  have hscale : ∀ᶠ n : ℕ in atTop, 3 * η + 1 / b n < x n / b n :=
    hleft.eventually_lt hx (by linarith)
  have hlim := tendsto_firstJumpPath ρ hx htv hresN hbpos hscale
  exact BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun n => conditionedPiLaw ρ x n) (fun n => measurable_finStepPath n (b n))
    (fun n => measurable_firstJumpPath (x n / b n) n)
    (tendsto_firstJump_path_error ρ htv hb hres) hlim

end

end BGW.Probability.OneLargeJump.RandomJumpBridge
