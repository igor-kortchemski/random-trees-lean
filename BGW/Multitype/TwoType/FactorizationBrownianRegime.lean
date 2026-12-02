/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.BorelOffspringRows
public import BGW.Multitype.TwoType.ExceptionalRootTransfer
public import BGW.Multitype.TwoType.OrdinaryVervaat
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxRegime
import all BGW.Multitype.TwoType.ExceptionalRootTransferConstructionAux

/-!
The shifted-tree Brownian path and clock regime for the [FerayKortchemski2018]
offspring rows, with the scale-free normalization.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.Skorokhod
open BGW.Probability.BridgeConvergence
open scoped ENNReal NNReal Topology BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

/-- Positivity of the actual shifted-root normalizer for `N = m-K` and `A = K+1`. -/
theorem rootCountNormalizer_pos {m K : ℕ} (hKm : K < m) :
    0 < _root_.BGW.Multitype.TwoType.rootCountNormalizer
      (Function.update (rows (m - K) (K + 1)) .even
        (degreeShift (rows (m - K) (K + 1) .even)))
      (rows (m - K) (K + 1)) .even (m - K) (K + 1) := by
  have hN : 0 < m - K := by omega
  have hA : 0 < K + 1 := by omega
  have hw : ∀ c k, 0 < rows (m - K) (K + 1) c k := by
    intro c k
    exact row_pos (parameter_pos hN hA c) k
  let w := rows (m - K) (K + 1)
  let t := positiveCellTree_mem (m - K) (K + 1) hN hA
  have hd : 0 < t.1.tree.rootDegree := by simp [t, positiveCellTree_mem, positiveCellTree]
  have hprod : 0 < twoTypeWeight w t.1 :=
    twoTypeWeight_positiveCellTree_pos w (m - K) (K + 1) hN hA hw
  have hshift : 0 < degreeShift (w .even) t.1.tree.rootDegree := by
    cases hd' : t.1.tree.rootDegree with
    | zero => omega
    | succ k => rw [degreeShift_succ]; exact hw .even k
  unfold rootCountNormalizer
  refine Finset.sum_pos' (fun _ _ => zero_le) ⟨t, Finset.mem_univ _, ?_⟩
  have hh := rootTwoTypeWeight_mul_rootWeight
    (Function.update w .even (degreeShift (w .even))) w t.1
  rw [show t.1.rootType = .even from rfl, Function.update_self] at hh
  by_contra! hz
  have hz0 := le_antisymm hz bot_le
  change _ = _ at hh
  rw [hz0, mul_zero] at hh
  exact (mul_pos hshift hprod).ne' hh.symm


/-- The shifted-root conditional law on an `(m+1)`-vertex, `m`-edge tree. -/
noncomputable def shiftedRootCountLaw (m K : ℕ) (hKm : K < m) :
    PMF (CountCell .even (m - K) (K + 1)) :=
  _root_.BGW.Multitype.TwoType.shiftedRootCountLaw
    (rows (m - K) (K + 1)) (m - K) (K + 1) (rootCountNormalizer_pos hKm)

/-- The shifted black residual path law at spatial scale `B`; zero scale gives the zero-path
Dirac law and negative scale reverses the path's sign. -/
noncomputable def shiftedResidualPathLaw (m K : ℕ) (hKm : K < m) (B : ℝ) :
    ProbabilityMeasure (D 1 ℝ) :=
  _root_.BGW.Multitype.TwoType.shiftedResidualPathLaw
    (rows (m - K) (K + 1)) (m - K) (K + 1) (rootCountNormalizer_pos hKm) B

/-- Bounded-cell ordinary path and clock premises for the actual
[FerayKortchemski2018] rows, with limiting path law
`ordinaryExcursionLimitLaw (alpha gamma)`. -/
theorem tendsto_ordinaryResidualPathLaw_boundedCell (m K : ℕ → ℕ) {γ : ℝ}
    (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (C : ℕ) :
    ∃ n₀ : ℕ, ∃ hc : ∀ (n : Set.Ici n₀) (a U V : ℕ),
      a ≤ C → U ≤ C → V ≤ C →
        0 < countNormalizer (rows (m n - K n) (K n + 1)) .even
          (m n - K n - 1 - V) (K n + 1 - a - U),
      ∀ (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C),
        (Tendsto (fun n : Set.Ici n₀ => ordinaryResidualPathLaw
          (rows (m n - K n) (K n + 1)) (m n - K n - 1 - V) (K n + 1 - a - U)
          (hc n a U V ha hU hV) (Dcirc (m n) (K n))) atTop
          (𝓝 (ordinaryExcursionLimitLaw (alpha γ)))) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n : Set.Ici n₀ =>
          ENNReal.toReal (PMF.toOuterMeasure
            (countPMF (rows (m n - K n) (K n + 1)) .even
              (m n - K n - 1 - V) (K n + 1 - a - U) (hc n a U V ha hU hV))
            {s | ε ≤ whiteChildPrefixClockError s.1.tree (K n + 1 - a - U)}))
          atTop (𝓝 0) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_K_lt m K hm hratio hγ1)
  let m' : ℕ → ℕ := fun n => if n₀ ≤ n then m n else K n + 1
  have hKm' : ∀ n, K n < m' n := by
    intro n
    dsimp [m']
    split_ifs with hn
    · exact hn₀ n hn
    · omega
  have hm' : Tendsto m' atTop atTop := hm.congr' (by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [m', hn])
  have hratio' : Tendsto (fun n => (K n : ℝ) / m' n) atTop (𝓝 γ) := by
    apply hratio.congr'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [m', hn]
  obtain ⟨n₁, hc, hlim⟩ := actual_ordinaryPath_valid m' K hKm' hm' hγ0 hγ1 hratio' C
  let n₂ := max n₀ n₁
  let i : Set.Ici n₂ → Set.Ici n₁ := fun n =>
    ⟨n.1, show n₁ ≤ n.1 from (le_max_right n₀ n₁).trans n.2⟩
  have hi : Tendsto i atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop
      (⟨max n₂ b.1, show n₂ ≤ max n₂ b.1 from le_max_left _ _⟩ : Set.Ici n₂)]
      with n hn
    change b.1 ≤ n.1
    exact (le_max_right n₂ b.1).trans hn
  have heq (n : Set.Ici n₂) : m' n = m n := by
    have hn : n₀ ≤ n.1 := (le_max_left n₀ n₁).trans n.2
    simp [m', hn]
  have heqi (n : Set.Ici n₂) : m' (i n) = m n := heq n
  let hc' : ∀ (n : Set.Ici n₂) (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C →
      0 < countNormalizer (rows (m n - K n) (K n + 1)) .even
        (m n - K n - 1 - V) (K n + 1 - a - U) := fun n a U V ha hU hV => by
    simpa only [i, heqi n] using hc (i n) a U V ha hU hV
  refine ⟨n₂, hc', fun a U V ha hU hV => ?_⟩
  constructor
  · apply ((hlim a U V ha hU hV).1.comp hi).congr'
    filter_upwards with n
    simp only [Function.comp_apply, i]
    congr 1 <;> simp_all only [heq n]
  · intro ε hε
    apply ((hlim a U V ha hU hV).2 ε hε).comp hi |>.congr'
    filter_upwards with n
    simp only [Function.comp_apply, i]
    exact countPMF_outerMeasure_toReal_data_eq
      (w₁ := rows (m' n - K n) (K n + 1)) (w₂ := rows (m n - K n) (K n + 1))
      (root := .even)
      (S := fun _ _ => {s | ε ≤ whiteChildPrefixClockError s.1.tree (K n + 1 - a - U)})
      (by rw [heq n]) (by rw [heq n]) rfl _ _

/-- The shifted-root tightness premise for the actual positive-proportion rows. -/
theorem shiftedRootData_tight (m K : ℕ → ℕ) {γ : ℝ}
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ᶠ n in atTop,
      1 - ENNReal.ofReal ε ≤ (_root_.BGW.Multitype.TwoType.shiftedRootDataLaw
        (rows (m n - K n) (K n + 1)) (m n - K n) (K n + 1)
        (rootCountNormalizer_pos (hKm n))).toOuterMeasure
          {d | 0 < d.graftCount ∧ d.whiteDegree ≤ C ∧ d.graftCount ≤ C ∧
            (nonDominantCounts d).1 ≤ C ∧ (nonDominantCounts d).2 ≤ C} := by
  have hlim1 (c : VertexType) : limitingParameter γ c < 1 := by
    change ((limitingParameter γ c : ℝ≥0) : ℝ) < 1
    cases c <;> simp [limitingParameter, hγ0.le, sub_nonneg.mpr hγ1.le] <;> linarith
  exact _root_.BGW.Multitype.TwoType.shiftedRootData_tight
    (fun n => rows (m n - K n) (K n + 1)) (limitingRows γ) m K γ
    hm hγ0 hγ1 hratio (fun n => rootCountNormalizer_pos (hKm n))
    (fun c k => tendsto_rows_of_ratio m K hm hratio hγ0 hγ1 c k)
    (fun c k => row_pos (limitingParameter_pos hγ0 hγ1 c) k)
    (fun c => row_prob _ (hlim1 c)) (limitingRows_mean hγ0 hγ1).1
    (limitingRows_mean hγ0 hγ1).2
    (fun a U V => actual_normalizer_ratio m K hKm hm hγ0 hγ1 hratio a U V) hε

/-- The bounded-cell corner estimate required by the shifted-corner theorem. -/
theorem ordinaryCorner_boundedCell (m K : ℕ → ℕ) {γ : ℝ}
    (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (C : ℕ) :
    ∃ n₀ : ℕ, ∃ hc : ∀ (n : Set.Ici n₀) (a U V : ℕ),
      a ≤ C → U ≤ C → V ≤ C →
        0 < countNormalizer (rows (m n - K n) (K n + 1)) .even
          (m n - K n - 1 - V) (K n + 1 - a - U),
      ∀ (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C),
        ∀ δ : ℝ, 0 < δ → Tendsto (fun n : Set.Ici n₀ =>
          (PMF.toOuterMeasure
            (countPMF (rows (m n - K n) (K n + 1)) .even
              (m n - K n - 1 - V) (K n + 1 - a - U) (hc n a U V ha hU hV))
            {s | δ ≤ (countCellBlackRightCornerMax s : ℝ) / (m n : ℝ)}).toReal)
          atTop (𝓝 0) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_K_lt m K hm hratio hγ1)
  let m' : ℕ → ℕ := fun n => if n₀ ≤ n then m n else K n + 1
  have hKm' : ∀ n, K n < m' n := by
    intro n
    dsimp [m']
    split_ifs with hn
    · exact hn₀ n hn
    · omega
  have hm' : Tendsto m' atTop atTop := hm.congr' (by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [m', hn])
  have hratio' : Tendsto (fun n => (K n : ℝ) / m' n) atTop (𝓝 γ) := by
    apply hratio.congr'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [m', hn]
  obtain ⟨n₁, hc, hlim⟩ := actual_ordinaryCorner_valid m' K hKm' hm' hγ0 hγ1 hratio' C
  let n₂ := max n₀ n₁
  let i : Set.Ici n₂ → Set.Ici n₁ := fun n =>
    ⟨n.1, show n₁ ≤ n.1 from (le_max_right n₀ n₁).trans n.2⟩
  have hi : Tendsto i atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop
      (⟨max n₂ b.1, show n₂ ≤ max n₂ b.1 from le_max_left _ _⟩ : Set.Ici n₂)]
      with n hn
    change b.1 ≤ n.1
    exact (le_max_right n₂ b.1).trans hn
  have heq (n : Set.Ici n₂) : m' n = m n := by
    have hn : n₀ ≤ n.1 := (le_max_left n₀ n₁).trans n.2
    simp [m', hn]
  have heqi (n : Set.Ici n₂) : m' (i n) = m n := heq n
  let hc' : ∀ (n : Set.Ici n₂) (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C →
      0 < countNormalizer (rows (m n - K n) (K n + 1)) .even
        (m n - K n - 1 - V) (K n + 1 - a - U) := fun n a U V ha hU hV => by
    simpa only [i, heqi n] using hc (i n) a U V ha hU hV
  refine ⟨n₂, hc', fun a U V ha hU hV δ hδ => ?_⟩
  apply ((hlim a U V ha hU hV δ hδ).comp hi).congr'
  filter_upwards with n
  simp only [Function.comp_apply, i]
  have hw : rows (m' n - K n) (K n + 1) = rows (m n - K n) (K n + 1) := by
    rw [heq n]
  have hn : m' n - K n - 1 - V = m n - K n - 1 - V := by rw [heq n]
  calc
    _ = ((countPMF (rows (m n - K n) (K n + 1)) .even
      (m n - K n - 1 - V) (K n + 1 - a - U) (hc' n a U V ha hU hV)).toOuterMeasure
      {s | δ ≤ (countCellBlackRightCornerMax s : ℝ) / (m' n : ℝ)}).toReal := by
      exact countPMF_outerMeasure_toReal_data_eq
        (w₁ := rows (m' n - K n) (K n + 1)) (w₂ := rows (m n - K n) (K n + 1))
        (root := .even)
        (S := fun _ _ => {s | δ ≤ (countCellBlackRightCornerMax s : ℝ) / (m' n : ℝ)})
        hw hn rfl _ _
    _ = _ := by rw [heq n]

/-- Scale-free shifted-tree residual convergence at `sqrt(1 + alpha^2) * Dcirc`,
with limit the standard Brownian excursion. -/
theorem tendsto_shiftedResidual_excursion (m K : ℕ → ℕ) {γ : ℝ}
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun n => shiftedResidualPathLaw (m n) (K n) (hKm n)
      (BrownianScale γ (m n) (K n))) atTop (𝓝 brownianExcursionLaw) := by
  let c := BrownianScaleFactor γ
  have hc : 0 < c := by unfold c BrownianScaleFactor; positivity
  obtain ⟨hN, hA⟩ := actual_counts_atTop m K hKm hm hγ0 hγ1 hratio
  have hB : Tendsto (fun n => Dcirc (m n) (K n)) atTop atTop := by
    apply ((tendsto_brownianScale m K hm hratio hγ0 hγ1).const_mul_atTop
      (inv_pos.mpr hc)).congr'
    filter_upwards with n
    change c⁻¹ * BrownianScale γ (m n) (K n) = Dcirc (m n) (K n)
    simp only [BrownianScale, ← mul_assoc, c, inv_mul_cancel₀ hc.ne', one_mul]
  have htransfer := _root_.BGW.Multitype.TwoType.dominantGraft_transfer
    (fun n => rows (m n - K n) (K n + 1))
    (fun n => m n - K n) (fun n => K n + 1) (fun n => Dcirc (m n) (K n))
    (fun n => rootCountNormalizer_pos (hKm n)) (ordinaryExcursionLimitLaw (alpha γ))
    hN hA hB
    (fun C => tendsto_ordinaryResidualPathLaw_boundedCell m K hm hratio hγ0 hγ1 C)
    (fun δ hδ => shiftedRootData_tight m K hKm hm hratio hγ0 hγ1 hδ)
  have hmapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => shiftedResidualPathLaw (m n) (K n) (hKm n) (Dcirc (m n) (K n)))
    (ordinaryExcursionLimitLaw (alpha γ)) htransfer.1
    (D.continuous_postcomp ⟨fun x => c⁻¹ * x, continuous_const.mul continuous_id⟩)
  have hid : mulPath c⁻¹ ∘ mulPath c = (id : D 1 ℝ → D 1 ℝ) := by
    funext f
    apply BGW.Skorokhod.ext
    intro t
    change c⁻¹ * (c * f t) = f t
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have htarget : (ordinaryExcursionLimitLaw (alpha γ)).map (mulPath c⁻¹) =
      brownianExcursionLaw := by
    unfold ordinaryExcursionLimitLaw
    change (brownianExcursionLaw.map (mulPath c)).map (mulPath c⁻¹) = _
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_mulPath _) (measurable_mulPath _), hid, Measure.map_id]
  have hmul : (D.postcomp ⟨fun x => c⁻¹ * x, continuous_const.mul continuous_id⟩ :
      D 1 ℝ → D 1 ℝ) = mulPath c⁻¹ := by
    funext f
    apply BGW.Skorokhod.ext
    intro t
    rfl
  rw [hmul] at hmapped
  rw [htarget] at hmapped
  apply hmapped.congr'
  filter_upwards with n
  change (_root_.BGW.Multitype.TwoType.shiftedResidualPathLaw
    (rows (m n - K n) (K n + 1)) (m n - K n) (K n + 1) (rootCountNormalizer_pos (hKm n))
      (Dcirc (m n) (K n))).map (mulPath c⁻¹) =
    _root_.BGW.Multitype.TwoType.shiftedResidualPathLaw
      (rows (m n - K n) (K n + 1)) (m n - K n) (K n + 1) (rootCountNormalizer_pos (hKm n))
      (c * Dcirc (m n) (K n))
  exact (shiftedResidualPathLaw_div_scale (m n) (K n) (rootCountNormalizer_pos (hKm n))
    c hc.ne' (Dcirc (m n) (K n))).symm

/-- Scale-free shifted-tree clock and corner bounds: vanishing clock error and maximum
black right-corner count, both under the same shifted conditional law, with clock denominator
`K+1` and corner
denominator `m`. -/
theorem tendsto_shiftedClock_and_corner (m K : ℕ → ℕ) {γ : ℝ}
    (hKm : ∀ n, K n < m n) (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {ε : ℝ} (hε : 0 < ε) :
    (Tendsto (fun n => ((shiftedRootCountLaw (m n) (K n) (hKm n)).toOuterMeasure
      {s | ε ≤ whiteChildPrefixClockError s.1.tree (K n + 1)}).toReal) atTop (𝓝 0)) ∧
    (Tendsto (fun n => ((shiftedRootCountLaw (m n) (K n) (hKm n)).toOuterMeasure
      {s | ε ≤ (countCellBlackRightCornerMax s : ℝ) / (m n : ℝ)}).toReal)
      atTop (𝓝 0)) := by
  let c := BrownianScaleFactor γ
  have hc : 0 < c := by unfold c BrownianScaleFactor; positivity
  obtain ⟨hN, hA⟩ := actual_counts_atTop m K hKm hm hγ0 hγ1 hratio
  have hB : Tendsto (fun n => Dcirc (m n) (K n)) atTop atTop := by
    apply ((tendsto_brownianScale m K hm hratio hγ0 hγ1).const_mul_atTop
      (inv_pos.mpr hc)).congr'
    filter_upwards with n
    change c⁻¹ * BrownianScale γ (m n) (K n) = Dcirc (m n) (K n)
    simp only [BrownianScale, ← mul_assoc, c, inv_mul_cancel₀ hc.ne', one_mul]
  have htransfer := _root_.BGW.Multitype.TwoType.dominantGraft_transfer
    (fun n => rows (m n - K n) (K n + 1))
    (fun n => m n - K n) (fun n => K n + 1) (fun n => Dcirc (m n) (K n))
    (fun n => rootCountNormalizer_pos (hKm n)) (ordinaryExcursionLimitLaw (alpha γ))
    hN hA hB
    (fun C => tendsto_ordinaryResidualPathLaw_boundedCell m K hm hratio hγ0 hγ1 C)
    (fun δ hδ => shiftedRootData_tight m K hKm hm hratio hγ0 hγ1 hδ)
  refine ⟨htransfer.2 ε hε, ?_⟩
  exact _root_.BGW.Multitype.TwoType.shifted_blackRightCornerMax_div_tendsto
    (fun n => rows (m n - K n) (K n + 1))
    (fun n => m n - K n) (fun n => K n + 1)
    (fun n => rootCountNormalizer_pos (hKm n))
    (fun n => (m n : ℝ)) (tendsto_natCast_atTop_atTop.comp hm)
    (fun C => ordinaryCorner_boundedCell m K hm hratio hγ0 hγ1 C)
    (fun δ hδ => shiftedRootData_tight m K hKm hm hratio hγ0 hγ1 hδ) hε


end BGW.Multitype.TwoType.LongCycleFactorization
