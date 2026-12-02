/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.BorelOffspringRows
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxLimits
import BGW.Multitype.TwoType.OrdinaryVervaat
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootLawAux
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxJoint
import BGW.Multitype.TwoType.JointBridgeLimitCoreAux
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxLLT
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxOrdinary

/-!
Private scalar local-limit and exponential-envelope inputs for the [FerayKortchemski2018]
Brownian regime.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.Skorokhod BGW.ContinuumTrees.BrownianD
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open scoped ENNReal NNReal Topology BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem rowPMF_parameter_mean {N A : ℕ} (hN : 0 < N) (hA : 0 < A) :
    stepMean (rowPMF (parameter N A .even)) = (A : ℝ) / N ∧
      stepMean (rowPMF (parameter N A .odd)) = (N : ℝ) / A := by
  have hm := rows_mean hN hA
  unfold rows at hm
  rw [row_mean _ (parameter_lt_one hN hA .even),
    row_mean _ (parameter_lt_one hN hA .odd)] at hm
  rw [rowPMF_mean _ (parameter_lt_one hN hA .even),
    rowPMF_mean _ (parameter_lt_one hN hA .odd)]
  exact hm

private theorem parameter_tendsto_actual (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) (c : VertexType) :
    Tendsto (fun n => parameter (m n - K n) (K n + 1) c) atTop
      (𝓝 (limitingParameter γ c)) := by
  cases c
  · simpa only [parameter, limitingParameter] using
      tendsto_parameter_aux m K hKm hm hγ0 hγ1 hratio .even
  · simpa only [parameter, limitingParameter] using
      tendsto_parameter_aux m K hKm hm hγ0 hγ1 hratio .odd

private theorem actual_row_envelope (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    ∃ M r : ℝ, 0 < M ∧ 0 < r ∧
      ∀ n c k, (rows (m n - K n) (K n + 1) c k : ℝ) ≤ M * Real.exp (-r * k) := by
  have hlt (c : VertexType) : limitingParameter γ c < 1 := by
    change ((limitingParameter γ c : ℝ≥0) : ℝ) < 1
    cases c <;> simp [limitingParameter, hγ0.le, sub_nonneg.mpr hγ1.le] <;> linarith
  have he := row_envelope
    (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
    (hlt .even) (parameter_tendsto_actual m K hKm hm hγ0 hγ1 hratio .even)
  have ho := row_envelope
    (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd)
    (hlt .odd) (parameter_tendsto_actual m K hKm hm hγ0 hγ1 hratio .odd)
  obtain ⟨re, hre, he⟩ := he
  obtain ⟨ro, hro, ho⟩ := ho
  refine ⟨Real.exp 1, min re ro, Real.exp_pos 1, lt_min hre hro, fun n c k => ?_⟩
  cases c
  · exact (he n k).trans (by gcongr; exact min_le_left _ _)
  · exact (ho n k).trans (by gcongr; exact min_le_right _ _)

private theorem actual_scalar_limits (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    ∃ Lb Lw : ℝ, 0 < Lb ∧ 0 < Lw ∧
      (∀ s t : ℕ, Tendsto (fun n => Real.sqrt (m n) *
        BGW.Probability.WeightedBridge.normalizer (rows (m n - K n) (K n + 1) .even)
        (m n - K n - s) (K n + 1 - t)) atTop (𝓝 Lb)) ∧
      (∀ s t : ℕ, Tendsto (fun n => Real.sqrt (m n) *
        BGW.Probability.WeightedBridge.normalizer (rows (m n - K n) (K n + 1) .odd)
        (K n + 1 - s) (m n - K n - t)) atTop (𝓝 Lw)) := by
  obtain ⟨hNr, hAr⟩ := tendsto_countRatios m K hKm hm hratio
  have hlimE := limitingParameter_pos hγ0 hγ1
  have hlim1 (c : VertexType) : limitingParameter γ c < 1 := by
    change ((limitingParameter γ c : ℝ≥0) : ℝ) < 1
    cases c <;> simp [limitingParameter, hγ0.le, sub_nonneg.mpr hγ1.le] <;> linarith
  obtain ⟨⟨Lb, hLb, hB⟩, _⟩ := rowScalarLLT
    (fun n => parameter (m n - K n) (K n + 1) .even) (limitingParameter γ .even)
    (fun n => parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
    (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
    (hlimE .even) (hlim1 .even) (parameter_tendsto_actual m K hKm hm hγ0 hγ1 hratio .even)
    m (fun n => m n - K n) (fun n => K n + 1) hm
    (sub_pos.mpr hγ1) hγ0 hNr hAr
    (fun n => (rowPMF_parameter_mean (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _)).1)
  obtain ⟨⟨Lw, hLw, hW⟩, _⟩ := rowScalarLLT
    (fun n => parameter (m n - K n) (K n + 1) .odd) (limitingParameter γ .odd)
    (fun n => parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd)
    (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd)
    (hlimE .odd) (hlim1 .odd) (parameter_tendsto_actual m K hKm hm hγ0 hγ1 hratio .odd)
    m (fun n => K n + 1) (fun n => m n - K n) hm
    hγ0 (sub_pos.mpr hγ1) hAr hNr
    (fun n => (rowPMF_parameter_mean (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _)).2)
  exact ⟨Lb, Lw, hLb, hLw, hB, hW⟩

private theorem actual_local_bound (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ k : ℕ, Real.sqrt (m n) *
      BGW.Probability.WeightedBridge.normalizer (rows (m n - K n) (K n + 1) .even)
      (m n - K n - 1) k ≤ M := by
  obtain ⟨hNr, hAr⟩ := tendsto_countRatios m K hKm hm hratio
  have hlim1 (c : VertexType) : limitingParameter γ c < 1 := by
    change ((limitingParameter γ c : ℝ≥0) : ℝ) < 1
    cases c <;> simp [limitingParameter, hγ0.le, sub_nonneg.mpr hγ1.le] <;> linarith
  obtain ⟨_, h⟩ := rowScalarLLT
    (fun n => parameter (m n - K n) (K n + 1) .even) (limitingParameter γ .even)
    (fun n => parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
    (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
    (limitingParameter_pos hγ0 hγ1 .even) (hlim1 .even)
    (parameter_tendsto_actual m K hKm hm hγ0 hγ1 hratio .even)
    m (fun n => m n - K n) (fun n => K n + 1) hm
    (sub_pos.mpr hγ1) hγ0 hNr hAr
    (fun n => (rowPMF_parameter_mean (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _)).1)
  exact h

private theorem actual_counts_atTop (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    Tendsto (fun n => m n - K n) atTop atTop ∧ Tendsto (fun n => K n + 1) atTop atTop := by
  obtain ⟨hN, hA⟩ := tendsto_countRatios m K hKm hm hratio
  exact ⟨tendsto_count_of_ratio (sub_pos.mpr hγ1) hm hN,
    tendsto_count_of_ratio hγ0 hm hA⟩

private theorem actual_normalizer_ratio (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) (a U V : ℕ) :
    Tendsto (fun n =>
      (countNormalizer (rows (m n - K n) (K n + 1)) .even
        (m n - K n - 1 - V) (K n + 1 - a - U) : ℝ) /
      _root_.BGW.Multitype.TwoType.rootCountNormalizer
        (Function.update (rows (m n - K n) (K n + 1)) .even
          (degreeShift (rows (m n - K n) (K n + 1) .even)))
        (rows (m n - K n) (K n + 1)) .even (m n - K n) (K n + 1)) atTop (𝓝 γ) := by
  have hlim1 (c : VertexType) : limitingParameter γ c < 1 := by
    change ((limitingParameter γ c : ℝ≥0) : ℝ) < 1
    cases c <;> simp [limitingParameter, hγ0.le, sub_nonneg.mpr hγ1.le] <;> linarith
  obtain ⟨M, r, hM, hr, henv⟩ := actual_row_envelope m K hKm hm hγ0 hγ1 hratio
  exact _root_.BGW.Multitype.TwoType.countNormalizer_div_shifted_tendsto
    (fun n => rows (m n - K n) (K n + 1)) (limitingRows γ .even) m K γ
    hm hγ0 hγ1 hratio
    (fun k => tendsto_rows_of_ratio m K hm hratio hγ0 hγ1 .even k)
    (row_prob _ (hlim1 .even)) (limitingRows_mean hγ0 hγ1).1
    (actual_scalar_limits m K hKm hm hγ0 hγ1 hratio)
    (actual_local_bound m K hKm hm hγ0 hγ1 hratio)
    ⟨M, r, hM, hr, Eventually.of_forall fun n k => henv n .even k⟩ a U V

private theorem countPMF_outerMeasure_toReal_counts_eq
    {w : VertexType → ℕ → ℝ≥0} {root : VertexType} {a b c d : ℕ}
    (hac : a = c) (hbd : b = d)
    (h : 0 < countNormalizer w root a b) (h' : 0 < countNormalizer w root c d)
    (S : ∀ a b : ℕ, Set (CountCell root a b)) :
    ((countPMF w root a b h).toOuterMeasure (S a b)).toReal =
      ((countPMF w root c d h').toOuterMeasure (S c d)).toReal := by
  subst c
  subst d
  rfl

private theorem countPMF_outerMeasure_toReal_data_eq
    {w₁ w₂ : VertexType → ℕ → ℝ≥0} {root : VertexType} {a b c d : ℕ}
    (hw : w₁ = w₂) (hac : a = c) (hbd : b = d)
    (h : 0 < countNormalizer w₁ root a b) (h' : 0 < countNormalizer w₂ root c d)
    (S : ∀ a b : ℕ, Set (CountCell root a b)) :
    ((countPMF w₁ root a b h).toOuterMeasure (S a b)).toReal =
      ((countPMF w₂ root c d h').toOuterMeasure (S c d)).toReal := by
  subst w₂
  subst c
  subst d
  rfl

private theorem actual_ordinaryCorner_valid (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) (C : ℕ) :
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
  obtain ⟨hNt, hAt⟩ := actual_counts_atTop m K hKm hm hγ0 hγ1 hratio
  obtain ⟨n₁, hc₁⟩ := ordinaryGraftBox_eventually_pos
    (fun n => rows (m n - K n) (K n + 1)) (fun n => m n - K n) (fun n => K n + 1)
    hNt hAt (Eventually.of_forall fun n c k =>
      row_pos (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) c) k) C
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (hAt.eventually_gt_atTop (2 * C + 1))
  let n₀ := max n₁ n₂
  let hc : ∀ (n : Set.Ici n₀) (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C →
      0 < countNormalizer (rows (m n - K n) (K n + 1)) .even
        (m n - K n - 1 - V) (K n + 1 - a - U) := fun n a U V ha hU hV =>
    hc₁ ⟨n.1, (le_max_left n₁ n₂).trans n.2⟩ a U V ha hU hV
  have hwhite (n : Set.Ici n₀) : 2 * C + 1 < K n + 1 :=
    hn₂ n.1 ((le_max_right _ _).trans n.2)
  refine ⟨n₀, hc, fun a U V ha hU hV δ hδ => ?_⟩
  obtain ⟨Lb, Lw, hLb, hLw, hB, hW⟩ := actual_scalar_limits m K hKm hm hγ0 hγ1 hratio
  have hposN (n : ℕ) : 0 < m n - K n := Nat.sub_pos_of_lt (hKm n)
  have hposA (n : ℕ) : 0 < K n + 1 := Nat.succ_pos _
  have hN' (n : Set.Ici n₀) : 0 < m n - K n - (1 + V) := by
    have hp := count_pos_of_countNormalizer_pos _ (hc n a U V ha hU hV)
    omega
  have hA' (n : Set.Ici n₀) : 0 < K n + 1 - (a + U) := by
    have hsum : a + U ≤ 2 * C := by omega
    have hw := hwhite n
    omega
  have hlower := whiteNormalizer_lower
    (fun n => rows (m n - K n) (K n + 1)) m (fun n => m n - K n) (fun n => K n + 1)
    hm hAt (fun n => Nat.succ_le_of_lt (hKm n)) hLb hLw hB hW (1 + V) (a + U)
  have htail := ordinary_corner_on_tail m (fun n => m n - K n) (fun n => K n + 1)
    hposN hposA hm (fun n => Nat.succ_le_of_lt (hKm n)) (limitingRows γ)
    (row_pos (limitingParameter_pos hγ0 hγ1 .odd) 0)
    (fun c k => tendsto_rows_of_ratio m K hm hratio hγ0 hγ1 c k)
    (actual_row_envelope m K hKm hm hγ0 hγ1 hratio)
    (1 + V) (a + U) n₀ hN' hA' hlower
    (fun n => by
      simpa only [Nat.sub_sub, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        hc n a U V ha hU hV) δ hδ
  apply htail.congr'
  filter_upwards with n
  have hn : m n - K n - 1 - V = m n - K n - (1 + V) := by omega
  have ha' : K n + 1 - a - U = K n + 1 - (a + U) := by omega
  exact countPMF_outerMeasure_toReal_counts_eq
    (w := rows (m n - K n) (K n + 1)) (root := .even)
    (S := fun _ _ => {s | δ ≤ (countCellBlackRightCornerMax s : ℝ) / (m n : ℝ)})
    hn.symm ha'.symm _ _


private theorem borelOffspring_tail_real {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [HasOuterApproxClosed S] {L : Filter ι}
    {P : ι → ProbabilityMeasure S} {Q : ProbabilityMeasure S} (h : Tendsto P L (𝓝 Q))
    {s : Set S} (hs : IsClosed s) (hzero : (Q : Measure S) s = 0) :
    Tendsto (fun i => (P i : Measure S).real s) L (𝓝 0) := by
  have hfront : (Q : Measure S) (frontier s) = 0 :=
    measure_mono_null (frontier_subset_iff_isClosed.mpr hs) hzero
  have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hfront
  rw [hzero] at hm
  exact ENNReal.tendsto_toReal_zero_iff (fun i => measure_ne_top (P i : Measure S) s) |>.mpr hm

private theorem borelOffspring_prod_dirac_tail (P : ProbabilityMeasure (D 2 ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ((P.prod (diracProba (0 : ℝ))) : Measure (D 2 ℝ × ℝ)) {p | ε ≤ p.2} = 0 := by
  rw [ProbabilityMeasure.toMeasure_prod]
  rw [show {p : D 2 ℝ × ℝ | ε ≤ p.2} = Set.univ ×ˢ Set.Ici ε by ext; simp]
  rw [Measure.prod_prod, diracProba_toMeasure_apply' _ measurableSet_Ici]
  simp [hε.not_ge]

private theorem ordinaryExcursionClock_singleCell
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ)
    (Db Dc : ℕ → ℝ) (α : ℝ) (n₀ : ℕ)
    (hc : ∀ n : Set.Ici n₀, 0 < countNormalizer (w n) .even (N n) (A n))
    (hA : Tendsto A atTop atTop)
    (hbridge : Tendsto (fun n : Set.Ici n₀ => jointBridgeLaw w N A Db Dc n
      (count_pos_of_countNormalizer_pos (w n.1) (hc n))
      (twoCoordinateNormalizer_pos_of_countNormalizer_pos (w n.1) (hc n))) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))))
    (hα : Tendsto (fun n : Set.Ici n₀ => (N n : ℝ) * Db n / ((A n : ℝ) * Dc n))
      atTop (𝓝 α))
    (hDbK : Tendsto (fun n : Set.Ici n₀ => Db n / ((A n - 1 : ℕ) : ℝ)) atTop (𝓝 0))
    (hDb : ∀ᶠ n : Set.Ici n₀ in atTop, 0 < Db n)
    (hDc : ∀ᶠ n : Set.Ici n₀ in atTop, 0 < Dc n) :
    (Tendsto (fun n : Set.Ici n₀ => ordinaryResidualPathLaw (w n) (N n) (A n)
      (hc n) (Dc n)) atTop (𝓝 (ordinaryExcursionLimitLaw α))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : Set.Ici n₀ =>
      ENNReal.toReal (PMF.toOuterMeasure (countPMF (w n) .even (N n) (A n) (hc n))
        {s | ε ≤ whiteChildPrefixClockError s.1.tree (A n)})) atTop (𝓝 0) := by
  let i (k : ℕ) : Set.Ici n₀ := ⟨k + n₀, Nat.le_add_left _ _⟩
  let j (n : Set.Ici n₀) : ℕ := n.1 - n₀
  have hi : Tendsto i atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b.1] with k hk
    change b.1 ≤ k + n₀
    omega
  have hj : Tendsto j atTop atTop :=
    (tendsto_sub_atTop_nat n₀).comp (tendsto_comp_val_Ici_atTop.mpr tendsto_id)
  have hij (n : Set.Ici n₀) : i (j n) = n := Subtype.ext (Nat.sub_add_cancel n.2)
  let w' k := w (i k)
  let N' k := N (i k)
  let A' k := A (i k)
  let K' k := A' k - 1
  let Db' k := Db (i k)
  let Dc' k := Dc (i k)
  have hc' k := hc (i k)
  have hN' k := count_pos_of_countNormalizer_pos (w' k) (hc' k)
  have hp' k := twoCoordinateNormalizer_pos_of_countNormalizer_pos (w' k) (hc' k)
  have hbridge' : Tendsto (fun k => jointBridgeLaw w' N' A' Db' Dc' k (hN' k) (hp' k)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
    apply (hbridge.comp hi).congr'
    filter_upwards with k
    dsimp only [w', N', A', Db', Dc', hN', hp', Function.comp_def]
    apply ProbabilityMeasure.toMeasure_injective
    rw [jointBridgeLaw_eq_map, jointBridgeLaw_eq_map]
  have hα' := hα.comp hi
  have hDc' := hi.eventually hDc
  have hpath := (tendsto_ordinaryResidualExcursionLaw w' N' A' Db' Dc' α
    hN' hp' hbridge' hα').1
  have hpath' : Tendsto (fun k => ordinaryResidualPathLaw (w' k) (N' k) (A' k) (hc' k)
      (Dc' k)) atTop (𝓝 (ordinaryExcursionLimitLaw α)) := by
    apply hpath.congr'
    filter_upwards [hDc'] with k hk
    dsimp only [w', N', A', Dc', hc', hN', hp']
    rw [ordinaryTreeLaw_vervaat (w (i k)) (N (i k)) (A (i k)) (hc' k) (Dc (i k)) hk]
    congr 1
  refine ⟨(hpath'.comp hj).congr fun n => ?_, ?_⟩
  · change ordinaryResidualPathLaw (w (i (j n))) (N (i (j n))) (A (i (j n)))
      (hc (i (j n))) (Dc (i (j n))) = _
    rw [hij]
  intro ε hε
  have hA' : Tendsto A' atTop atTop :=
    hA.comp ((tendsto_comp_val_Ici_atTop.mpr tendsto_id).comp hi)
  have hK' : Tendsto K' atTop atTop := (tendsto_sub_atTop_nat 1).comp hA'
  have hAeq : ∀ᶠ k in atTop, A' k = K' k + 1 := by
    filter_upwards [hA'.eventually_ge_atTop 1] with k hk
    exact (Nat.sub_add_cancel hk).symm
  have ht := tendsto_ordinaryTreeExcursionLaw w' N' A' K' Db' Dc' α hc' hAeq hK'
    (hi.eventually hDb) (hDbK.comp hi) hDc' hbridge' hα'
  let S : Set (D 2 ℝ × ℝ) := {p | ε ≤ p.2}
  have hS : IsClosed S := isClosed_le continuous_const continuous_snd
  have htail := borelOffspring_tail_real ht hS (borelOffspring_prod_dirac_tail _ hε)
  refine (htail.comp hj).congr fun n => ?_
  change (ordinaryTreeExcursionClockLaw (w (i (j n))) (N (i (j n))) (A (i (j n)))
    (hc (i (j n))) (Dc (i (j n))) : Measure _).real S = _
  rw [hij]
  let _ : MeasurableSpace (CountCell .even (N n) (A n)) := ⊤
  change (Measure.map (fun t =>
      (paddedVervaat (blackResidualPath t.1.tree (Dc n)),
        whiteChildPrefixClockError t.1.tree (A n)))
      (countPMF (w n) .even (N n) (A n) (hc n)).toMeasure S).toReal = _
  rw [Measure.map_apply Measurable.of_discrete hS.measurableSet,
    PMF.toMeasure_apply_eq_toOuterMeasure]
  rfl

private theorem actual_ordinaryPath_valid (m K : ℕ → ℕ) (hKm : ∀ n, K n < m n)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) (C : ℕ) :
    ∃ n₀ : ℕ, ∃ hc : ∀ (n : Set.Ici n₀) (a U V : ℕ),
      a ≤ C → U ≤ C → V ≤ C →
        0 < countNormalizer ((rows (m n - K n) (K n + 1))) .even
          (m n - K n - 1 - V) (K n + 1 - a - U),
      ∀ (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C),
        (Tendsto (fun n : Set.Ici n₀ => ordinaryResidualPathLaw
          ((rows (m n - K n) (K n + 1)))
          (m n - K n - 1 - V) (K n + 1 - a - U)
          (hc n a U V ha hU hV) (Dcirc (m n) (K n))) atTop
          (𝓝 (ordinaryExcursionLimitLaw (alpha γ)))) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n : Set.Ici n₀ =>
          ENNReal.toReal (PMF.toOuterMeasure
            (countPMF ((rows (m n - K n) (K n + 1))) .even
              (m n - K n - 1 - V) (K n + 1 - a - U) (hc n a U V ha hU hV))
            {s | ε ≤ whiteChildPrefixClockError s.1.tree (K n + 1 - a - U)}))
          atTop (𝓝 0) := by
  obtain ⟨hNt, hAt⟩ := actual_counts_atTop m K hKm hm hγ0 hγ1 hratio
  obtain ⟨n₁, hc₁⟩ := ordinaryGraftBox_eventually_pos
    (fun n => rows (m n - K n) (K n + 1)) (fun n => m n - K n) (fun n => K n + 1)
    hNt hAt
    (Eventually.of_forall fun n c k =>
      row_pos (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) c) k) C
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (hAt.eventually_gt_atTop (2 * C + 1))
  let n₀ := max n₁ n₂
  let hc : ∀ (n : Set.Ici n₀) (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C →
      0 < countNormalizer (rows (m n - K n) (K n + 1)) .even
        (m n - K n - 1 - V) (K n + 1 - a - U) :=
    fun n a U V ha hU hV => hc₁ ⟨n.1, (le_max_left n₁ n₂).trans n.2⟩ a U V ha hU hV
  have hwhite (n : Set.Ici n₀) : 2 * C + 1 < K n + 1 :=
    hn₂ n.1 ((le_max_right _ _).trans n.2)
  refine ⟨n₀, hc, fun a U V ha hU hV => ?_⟩
  let N : Set.Ici n₀ → ℕ := fun n => m n - K n - 1 - V
  let A : Set.Ici n₀ → ℕ := fun n => K n + 1 - a - U
  let K' : Set.Ici n₀ → ℕ := fun n => A n - 1
  let pe : Set.Ici n₀ → ℝ≥0 := fun n => parameter (N n) (A n) .even
  let po : Set.Ici n₀ → ℝ≥0 := fun n => parameter (N n) (A n) .odd
  let re : Set.Ici n₀ → ℝ≥0 := fun n => parameter (m n - K n) (K n + 1) .even
  let ro : Set.Ici n₀ → ℝ≥0 := fun n => parameter (m n - K n) (K n + 1) .odd
  let DbN : ℕ → ℝ := fun n => Real.sqrt
    (variance (parameter (m n - K n) (K n + 1) .even) * ((m n - K n - 1 - V : ℕ) : ℝ))
  let DcN : ℕ → ℝ := fun n => Dcirc (m n) (K n)
  let DbFull : Set.Ici n₀ → ℝ := fun n => Dbullet (m n) (K n)
  let Db : Set.Ici n₀ → ℝ := fun n => DbN n
  let Dc : Set.Ici n₀ → ℝ := fun n => DcN n
  let Dc₀ : Set.Ici n₀ → ℝ := fun n => Real.sqrt (variance (po n) * (K' n : ℝ))
  have hN (n : Set.Ici n₀) : 0 < N n := by
    simpa only [N] using count_pos_of_countNormalizer_pos _ (hc n a U V ha hU hV)
  have hA (n : Set.Ici n₀) : 0 < A n := by
    have hsum : a + U ≤ 2 * C := by omega
    have hw := hwhite n
    dsimp [A]
    omega
  have hK (n : Set.Ici n₀) : A n = K' n + 1 := by
    dsimp [K']
    exact (Nat.sub_add_cancel (hA n)).symm
  have hv : Tendsto (fun n : Set.Ici n₀ => (n : ℕ)) atTop atTop :=
    tendsto_comp_val_Ici_atTop.mpr tendsto_id
  let f : ℕ → Set.Ici n₀ := fun n =>
    ⟨max n n₀, show n₀ ≤ max n n₀ from le_max_right n n₀⟩
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max b.1 n₀)] with n hn
    change b.1 ≤ max n n₀
    exact (le_max_left b.1 n₀).trans (hn.trans (le_max_left n n₀))
  have hmr : Tendsto (fun n : Set.Ici n₀ => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hm.comp hv)
  have hmT : Tendsto (fun n : Set.Ici n₀ => m n) atTop atTop := hm.comp hv
  have hNtT : Tendsto (fun n : Set.Ici n₀ => m n - K n) atTop atTop := hNt.comp hv
  have hAtT : Tendsto (fun n : Set.Ici n₀ => K n + 1) atTop atTop := hAt.comp hv
  have hNr : Tendsto (fun n : Set.Ici n₀ => ((N n : ℕ) : ℝ) / m n) atTop
      (𝓝 (1 - γ)) := by
    apply (offset_ratio hNt hm (tendsto_countRatios m K hKm hm hratio).1 (1 + V)).comp hv |>.congr'
    filter_upwards with n
    simp only [N, Nat.sub_sub, Nat.add_assoc, Function.comp_def]
  have hAr : Tendsto (fun n : Set.Ici n₀ => ((K n + 1 - a - U : ℕ) : ℝ) / m n) atTop
      (𝓝 γ) := by
    simpa only [A, Function.comp_def, Nat.sub_sub] using
      (offset_ratio hAt hm (tendsto_countRatios m K hKm hm hratio).2 (a + U)).comp hv
  have hNfull : Tendsto (fun n : Set.Ici n₀ => ((m n - K n : ℕ) : ℝ) / m n) atTop
      (𝓝 (1 - γ)) := by
    simpa only [Function.comp_def] using
      (tendsto_countRatios m K hKm hm hratio).1.comp hv
  have hAfull : Tendsto (fun n : Set.Ici n₀ => ((K n + 1 : ℕ) : ℝ) / m n) atTop
      (𝓝 γ) := by
    simpa only [Function.comp_def] using
      (tendsto_countRatios m K hKm hm hratio).2.comp hv
  have hSr : Tendsto (fun n : Set.Ici n₀ =>
      (((m n - K n : ℕ) + (K n + 1 : ℕ) : ℕ) : ℝ) / m n) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, add_div, Pi.add_apply, sub_add_cancel, Function.comp_def] using
      ((tendsto_countRatios m K hKm hm hratio).1.add
        (tendsto_countRatios m K hKm hm hratio).2).comp hv
  have hNtop : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hl := hNr.eventually_const_le (by linarith : (1 - γ) / 2 < 1 - γ)
    have ht := hmr.const_mul_atTop (half_pos (sub_pos.mpr hγ1)) |>.eventually_ge_atTop b
    filter_upwards [hl, ht, hmr.eventually_gt_atTop 0] with n hl ht hpos
    exact_mod_cast ht.trans ((le_div_iff₀ hpos).mp hl)
  have hAtop : Tendsto A atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have hl := hAr.eventually_const_le (by linarith : γ / 2 < γ)
    have ht := hmr.const_mul_atTop (half_pos hγ0) |>.eventually_ge_atTop b
    filter_upwards [hl, ht, hmr.eventually_gt_atTop 0] with n hl ht hpos
    exact_mod_cast ht.trans ((le_div_iff₀ hpos).mp hl)
  have hKtop : Tendsto K' atTop atTop := (tendsto_sub_atTop_nat 1).comp hAtop
  have hKr : Tendsto (fun n : Set.Ici n₀ => (K' n : ℝ) / m n) atTop (𝓝 γ) := by
    have hh : Tendsto (fun n : Set.Ici n₀ =>
        ((K n + 1 - (a + U + 1) : ℕ) : ℝ) / m n) atTop (𝓝 γ) := by
      simpa only [Function.comp_def] using
        (offset_ratio hAt hm (tendsto_countRatios m K hKm hm hratio).2 (a + U + 1)).comp hv
    apply hh.congr'
    filter_upwards with n
    congr 2
    dsimp [K', A]
    omega
  have hMTtop : Tendsto (fun n => N n + K' n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hNtop
    filter_upwards with n
    omega
  have hMTratio : Tendsto (fun n => (K' n : ℝ) / (N n + K' n : ℕ)) atTop (𝓝 γ) := by
    have hNAr : Tendsto (fun n => ((N n + K' n : ℕ) : ℝ) / m n) atTop (𝓝 1) := by
      simpa only [Nat.cast_add, add_div, Pi.add_apply, sub_add_cancel] using hNr.add hKr
    have hh := hKr.div hNAr one_ne_zero
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [hmT.eventually_gt_atTop 0] with n hn
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change ((K' n : ℝ) / m n) / (((N n + K' n : ℕ) : ℝ) / m n) =
      (K' n : ℝ) / (N n + K' n : ℕ)
    exact div_div_div_cancel_right₀ hm0 _ _
  have hpe : Tendsto pe atTop (𝓝 (limitingParameter γ .even)) := by
    simpa only [pe, parameter, limitingParameter, Nat.add_sub_cancel_right, ← hK] using
      tendsto_parameter_aux (fun n => N n + K' n) K' (fun n => by
        have hn := hN n
        omega) hMTtop hγ0 hγ1 hMTratio .even
  have hpo : Tendsto po atTop (𝓝 (limitingParameter γ .odd)) := by
    simpa only [po, parameter, limitingParameter, Nat.add_sub_cancel_right, ← hK] using
      tendsto_parameter_aux (fun n => N n + K' n) K' (fun n => by
        have hn := hN n
        omega) hMTtop hγ0 hγ1 hMTratio .odd
  have hre : Tendsto re atTop (𝓝 (limitingParameter γ .even)) := by
    simpa only [re, Function.comp_def] using
      parameter_tendsto_actual m K hKm hm hγ0 hγ1 hratio .even |>.comp hv
  have hro : Tendsto ro atTop (𝓝 (limitingParameter γ .odd)) := by
    simpa only [ro, Function.comp_def] using
      parameter_tendsto_actual m K hKm hm hγ0 hγ1 hratio .odd |>.comp hv
  have hpos (n : Set.Ici n₀) : (0 : ℝ≥0) < twoCoordinateNormalizer
      (fun c => row (match c with | .even => pe n | .odd => po n)) (N n) (A n) (N n - 1) := by
    rw [twoCoordinateNormalizer_eq_mul]
    simp only [pe, po]
    exact mul_pos
      (normalizer_row_pos (parameter_pos (hN n) (hA n) .even) (N n) (A n) (hN n))
      (normalizer_row_pos (parameter_pos (hN n) (hA n) .odd) (A n) (N n - 1) (hA n))
  have hmeanB (n : Set.Ici n₀) : stepMean (rowPMF (pe n)) =
      (A n : ℝ) / N n := by
    exact (rowPMF_parameter_mean (hN n) (hA n)).1
  have hmeanW (n : Set.Ici n₀) : stepMean (rowPMF (po n)) =
      (N n : ℝ) / A n := by
    exact (rowPMF_parameter_mean (hN n) (hA n)).2
  have hDbFull (n : Set.Ici n₀) : 0 < DbFull n := by
    unfold DbFull Dbullet
    exact Real.sqrt_pos.2 (mul_pos
      (variance_pos (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
        (parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even))
      (by exact_mod_cast Nat.sub_pos_of_lt (hKm n)))
  have hDb : ∀ᶠ n in atTop, 0 < Db n := Eventually.of_forall fun n => by
    unfold Db DbN
    exact Real.sqrt_pos.2 (mul_pos
      (variance_pos (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
        (parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even))
      (by exact_mod_cast hN n))
  have hDtop := tendsto_Dcirc_valid m K hKm hm hratio hγ0 hγ1
  have hDtopT : Tendsto Dc atTop atTop := by
    simpa only [Dc, Function.comp_def] using hDtop.comp hv
  let σe := Real.sqrt (variance (limitingParameter γ .even))
  let σo := Real.sqrt (variance (limitingParameter γ .odd))
  have hσe : 0 < σe := Real.sqrt_pos.mpr (variance_pos
    (limitingParameter_pos hγ0 hγ1 .even) (limitingParameter_lt_one hγ0 hγ1 .even))
  have hσo : 0 < σo := Real.sqrt_pos.mpr (variance_pos
    (limitingParameter_pos hγ0 hγ1 .odd) (limitingParameter_lt_one hγ0 hγ1 .odd))
  have hvare : stepVariance (rowPMF (limitingParameter γ .even)) = σe ^ 2 := by
    rw [variance_old]
    exact (Real.sq_sqrt (variance_pos (limitingParameter_pos hγ0 hγ1 .even)
      (limitingParameter_lt_one hγ0 hγ1 .even)).le).symm
  have hvaro : stepVariance (rowPMF (limitingParameter γ .odd)) = σo ^ 2 := by
    rw [variance_old]
    exact (Real.sq_sqrt (variance_pos (limitingParameter_pos hγ0 hγ1 .odd)
      (limitingParameter_lt_one hγ0 hγ1 .odd)).le).symm
  have hKfullTop : Tendsto (fun n : Set.Ici n₀ => K n) atTop atTop :=
    (tendsto_count_of_ratio hγ0 hm hratio).comp hv
  have hγ10 : (1 - γ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ1)
  have hNratio : Tendsto (fun n : Set.Ici n₀ => (N n : ℝ) /
      ((m n - K n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hh := hNr.div hNfull hγ10
    rw [div_self hγ10] at hh
    apply hh.congr'
    filter_upwards [hmT.eventually_gt_atTop 0] with n hn
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change ((N n : ℝ) / m n) / (((m n - K n : ℕ) : ℝ) / m n) =
      (N n : ℝ) / ((m n - K n : ℕ) : ℝ)
    exact div_div_div_cancel_right₀ hm0 _ _
  have hAratio : Tendsto (fun n : Set.Ici n₀ => ((K n + 1 : ℕ) : ℝ) / (A n : ℝ))
      atTop (𝓝 1) := by
    have hh := hAfull.div hAr hγ0.ne'
    rw [div_self hγ0.ne'] at hh
    apply hh.congr'
    filter_upwards [hmT.eventually_gt_atTop 0] with n hn
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (((K n + 1 : ℕ) : ℝ) / m n) / ((A n : ℝ) / m n) =
      ((K n + 1 : ℕ) : ℝ) / (A n : ℝ)
    exact div_div_div_cancel_right₀ hm0 _ _
  have hKAratio : Tendsto (fun n => (K' n : ℝ) / A n) atTop (𝓝 1) := by
    have hh := hKr.div hAr hγ0.ne'
    rw [div_self hγ0.ne'] at hh
    apply hh.congr'
    filter_upwards [hmT.eventually_gt_atTop 0] with n hn
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change ((K' n : ℝ) / m n) / ((A n : ℝ) / m n) = (K' n : ℝ) / (A n : ℝ)
    exact div_div_div_cancel_right₀ hm0 _ _
  have hKK' : Tendsto (fun n : Set.Ici n₀ => (K' n : ℝ) / (K n : ℝ)) atTop (𝓝 1) := by
    have hr : Tendsto (fun n : Set.Ici n₀ => (K n : ℝ) / m n) atTop (𝓝 γ) := hratio.comp hv
    have hh := hKr.div hr hγ0.ne'
    rw [div_self hγ0.ne'] at hh
    apply hh.congr'
    filter_upwards [hmT.eventually_gt_atTop 0] with n hn
    have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change ((K' n : ℝ) / m n) / ((K n : ℝ) / m n) = (K' n : ℝ) / (K n : ℝ)
    exact div_div_div_cancel_right₀ hm0 _ _
  have hscaleD₀ := row_scale_ratio (po ∘ f) (limitingParameter γ .odd)
    (fun n => parameter_pos (hN (f n)) (hA (f n)) .odd)
    (fun n => parameter_lt_one (hN (f n)) (hA (f n)) .odd)
    (limitingParameter_pos hγ0 hγ1 .odd)
    (limitingParameter_lt_one hγ0 hγ1 .odd) (hpo.comp hf) (K' ∘ f) (hKtop.comp hf)
    hσo hvaro
  have hscaleD := row_scale_ratio (ro ∘ f) (limitingParameter γ .odd)
    (fun n => parameter_pos (Nat.sub_pos_of_lt (hKm (f n))) (Nat.succ_pos _) .odd)
    (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hKm (f n))) (Nat.succ_pos _) .odd)
    (limitingParameter_pos hγ0 hγ1 .odd)
    (limitingParameter_lt_one hγ0 hγ1 .odd) (hro.comp hf)
    ((fun n : Set.Ici n₀ => K n) ∘ f) (hKfullTop.comp hf)
    hσo hvaro
  have hBulkRatioW : Tendsto (fun n => bulkNorm σo (K' n) / bulkNorm σo (K n))
      atTop (𝓝 1) := by
    have hh := hKK'.sqrt
    rw [Real.sqrt_one] at hh
    apply hh.congr'
    filter_upwards [hKtop.eventually_gt_atTop 0, hKfullTop.eventually_gt_atTop 0]
      with n hn' hn
    have hnR : (0 : ℝ) < K n := by exact_mod_cast hn
    rw [bulkNorm_eq_mul_sqrt hσo, bulkNorm_eq_mul_sqrt hσo,
      Real.sqrt_div (Nat.cast_nonneg (K' n))]
    field_simp [hσo.ne', hnR.ne']
  have hDcRatio : Tendsto (fun n => Dc₀ n / Dc n) atTop (𝓝 1) := by
    have hh := (hscaleD₀.inv₀ one_ne_zero).mul (hBulkRatioW.comp hf) |>.mul hscaleD
    have hh' := hh.comp hv
    norm_num at hh'
    apply hh'.congr'
    filter_upwards [hKtop.eventually_gt_atTop 0, hKfullTop.eventually_gt_atTop 0]
      with n hn' hn
    simp only [Function.comp_def, f, max_eq_left (show n₀ ≤ (n : ℕ) from n.2),
      Subtype.coe_eta]
    have hnR : (0 : ℝ) < K n := by exact_mod_cast hn
    have hnR' : (0 : ℝ) < K' n := by exact_mod_cast hn'
    have hB : bulkNorm σo (K n) ≠ 0 := by
      rw [bulkNorm_eq_mul_sqrt hσo]
      positivity
    have hB' : bulkNorm σo (K' n) ≠ 0 := by
      rw [bulkNorm_eq_mul_sqrt hσo]
      positivity
    have hD : Dc n ≠ 0 := by
      unfold Dc DcN Dcirc
      exact Real.sqrt_ne_zero'.mpr (mul_pos
        (variance_pos (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd)
          (parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd)) hnR)
    have hD₀ : Dc₀ n ≠ 0 := by
      unfold Dc₀
      exact Real.sqrt_ne_zero'.mpr (mul_pos
        (variance_pos (parameter_pos (hN n) (hA n) .odd)
          (parameter_lt_one (hN n) (hA n) .odd)) hnR')
    have hvro : 0 ≤ variance (ro n) := (variance_pos
      (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd)
      (parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd)).le
    have hvpo : 0 ≤ variance (po n) :=
      (variance_pos (parameter_pos (hN n) (hA n) .odd)
        (parameter_lt_one (hN n) (hA n) .odd)).le
    unfold Dc DcN Dcirc Dc₀
    rw [Real.sqrt_mul hvro, Real.sqrt_mul hvpo]
    field_simp [hB, hB', hD, hD₀]
  have hDc₀top : Tendsto Dc₀ atTop atTop :=
    atTop_of_ratio_one hDtopT hDcRatio
  have hscaleB := row_scale_ratio (re ∘ f) (limitingParameter γ .even)
    (fun n => parameter_pos (Nat.sub_pos_of_lt (hKm (f n))) (Nat.succ_pos _) .even)
    (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hKm (f n))) (Nat.succ_pos _) .even)
    (limitingParameter_pos hγ0 hγ1 .even)
    (limitingParameter_lt_one hγ0 hγ1 .even) (hre.comp hf) (N ∘ f) (hNtop.comp hf)
    hσe hvare
  have hscaleBFull := row_scale_ratio (re ∘ f) (limitingParameter γ .even)
    (fun n => parameter_pos (Nat.sub_pos_of_lt (hKm (f n))) (Nat.succ_pos _) .even)
    (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hKm (f n))) (Nat.succ_pos _) .even)
    (limitingParameter_pos hγ0 hγ1 .even)
    (limitingParameter_lt_one hγ0 hγ1 .even) (hre.comp hf)
    ((fun n : Set.Ici n₀ => m n - K n) ∘ f) (hNtT.comp hf) hσe hvare
  have hBulkRatioB : Tendsto (fun n => bulkNorm σe (N n) /
      bulkNorm σe (m n - K n)) atTop (𝓝 1) := by
    have hh := hNratio.sqrt
    rw [Real.sqrt_one] at hh
    apply hh.congr'
    filter_upwards [hNtop.eventually_gt_atTop 0] with n hn'
    have hnR : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (hKm n)
    rw [bulkNorm_eq_mul_sqrt hσe, bulkNorm_eq_mul_sqrt hσe,
      Real.sqrt_div (Nat.cast_nonneg (N n))]
    field_simp [hσe.ne', hnR.ne']
  have hDbRatio : Tendsto (fun n => Db n / DbFull n) atTop (𝓝 1) := by
    have hh := (hscaleB.inv₀ one_ne_zero).mul (hBulkRatioB.comp hf) |>.mul hscaleBFull
    have hh' := hh.comp hv
    norm_num at hh'
    apply hh'.congr'
    filter_upwards [hNtop.eventually_gt_atTop 0] with n hn'
    simp only [Function.comp_def, f, max_eq_left (show n₀ ≤ (n : ℕ) from n.2),
      Subtype.coe_eta]
    have hnR : (0 : ℝ) < N n := by exact_mod_cast hn'
    have hnF : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (hKm n)
    have hB : bulkNorm σe (m n - K n) ≠ 0 := by
      rw [bulkNorm_eq_mul_sqrt hσe]
      positivity
    have hB' : bulkNorm σe (N n) ≠ 0 := by
      rw [bulkNorm_eq_mul_sqrt hσe]
      positivity
    have hD₀ : Db n ≠ 0 := by
      unfold Db DbN
      exact Real.sqrt_ne_zero'.mpr (mul_pos
        (variance_pos (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
          (parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)) hnR)
    have hD : DbFull n ≠ 0 := (hDbFull n).ne'
    have hvre : 0 ≤ variance (parameter (m n - K n) (K n + 1) .even) :=
      (variance_pos (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
        (parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)).le
    unfold Db DbN DbFull Dbullet
    simp only [Real.sqrt_mul hvre]
    field_simp [hB, hB', hD, hD₀]
    ring
  have hDzero : Tendsto (fun n => Dc n / ((m n - K n : ℕ) : ℝ)) atTop (𝓝 0) := by
    let H : Set.Ici n₀ → ℝ := fun n => ((K n : ℝ) / m n) *
      ((((m n - K n : ℕ) + (K n + 1 : ℕ) : ℕ) : ℝ) / m n) ^ 2 /
      ((((m n - K n : ℕ) : ℝ) / m n) * (((K n + 1 : ℕ) : ℝ) / m n) ^ 3)
    have hHr : Tendsto H atTop (𝓝 (γ * 1 ^ 2 / ((1 - γ) * γ ^ 3))) := by
      have hr : Tendsto (fun n : Set.Ici n₀ => (K n : ℝ) / m n) atTop (𝓝 γ) :=
        hratio.comp hv
      exact (hr.mul (hSr.pow 2)).div
        (hNfull.mul (hAfull.pow 3)) (mul_ne_zero hγ10 (pow_ne_zero 3 hγ0.ne'))
    have hinv : Tendsto (fun n : Set.Ici n₀ => (m n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hmr
    have hsq := hHr.mul hinv
    rw [mul_zero] at hsq
    have hsq' : Tendsto (fun n => (Dc n / ((m n - K n : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) := by
      apply hsq.congr'
      filter_upwards [hmT.eventually_gt_atTop 0] with n hn
      dsimp [Dc, DcN]
      rw [div_pow, Dcirc_sq (hKm n)]
      have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hn0 : ((m n - K n : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.sub_pos_of_lt (hKm n)).ne'
      have ha0 : ((K n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [H]
      field_simp
      push_cast [Nat.cast_sub (hKm n).le]
      ring
    have hs := hsq'.sqrt
    rw [Real.sqrt_zero] at hs
    apply hs.congr'
    filter_upwards with n
    exact Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (by positivity))
  have hαfull : Tendsto (fun n : Set.Ici n₀ => ((m n - K n : ℕ) : ℝ) * DbFull n /
      (((K n + 1 : ℕ) : ℝ) * Dc n)) atTop (𝓝 (alpha γ)) := by
    simpa only [DbFull, Dc, Function.comp_def] using
      (tendsto_alpha_valid m K hKm hm hratio hγ0 hγ1).comp hv
  have hαshift : Tendsto (fun n => ((N n : ℝ) * Db n) / ((A n : ℝ) * Dc n))
      atTop (𝓝 (alpha γ)) := by
    have hh := hαfull.mul hNratio |>.mul hAratio |>.mul hDbRatio
    rw [mul_one, mul_one, mul_one] at hh
    apply hh.congr'
    filter_upwards [hDtopT.eventually_gt_atTop 0] with n hnD
    have hn : ((m n - K n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt (hKm n)).ne'
    have ha : ((K n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hN0 : (N n : ℝ) ≠ 0 := by exact_mod_cast (hN n).ne'
    have hA0 : (A n : ℝ) ≠ 0 := by exact_mod_cast (hA n).ne'
    have hDc0 : Dc n ≠ 0 := hnD.ne'
    have hDbFull0 : DbFull n ≠ 0 := (hDbFull n).ne'
    field_simp
  have hDzeroShift : Tendsto (fun n => Dc n / (N n : ℝ)) atTop (𝓝 0) := by
    have hh := hDzero.mul (hNratio.inv₀ one_ne_zero)
    rw [inv_one, zero_mul] at hh
    apply hh.congr'
    filter_upwards with n
    have hn : ((m n - K n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt (hKm n)).ne'
    have hN0 : (N n : ℝ) ≠ 0 := by exact_mod_cast (hN n).ne'
    field_simp
  have hDbA : Tendsto (fun n => Db n / A n) atTop (𝓝 0) := by
    have hh := hαshift.mul hDzeroShift
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hDtopT.eventually_gt_atTop 0] with n hnD
    have hN0 : (N n : ℝ) ≠ 0 := by exact_mod_cast (hN n).ne'
    have hA0 : (A n : ℝ) ≠ 0 := by exact_mod_cast (hA n).ne'
    have hDc0 : Dc n ≠ 0 := hnD.ne'
    field_simp
  have hαpos : 0 < alpha γ := by
    rw [alpha_eq hγ0 hγ1]
    exact Real.sqrt_pos.2 (div_pos hγ0 (sub_pos.mpr hγ1))
  have hDposAlpha : Tendsto (fun n => ((N n : ℝ) * Db n) / ((A n : ℝ) * Dc n) * Dc n)
      atTop atTop := by
    have hp' : Tendsto (fun n => (alpha γ / 2) * Dc n) atTop atTop :=
      hDtopT.const_mul_atTop (half_pos hαpos)
    apply tendsto_atTop.2
    intro b
    filter_upwards [hp'.eventually_ge_atTop b,
      hαshift.eventually_const_le (half_lt_self hαpos),
      hDtopT.eventually_ge_atTop 0, hDb] with n hb hα hn hDbn
    have hnonneg : 0 ≤ ((N n : ℝ) * Db n) / ((A n : ℝ) * Dc n) := by
      have hN0 : (0 : ℝ) < N n := by exact_mod_cast hN n
      have hA0 : (0 : ℝ) < A n := by exact_mod_cast hA n
      positivity
    exact hb.trans (mul_le_mul hα le_rfl hn hnonneg)
  have hmesh : Tendsto (fun n => (A n : ℝ) / (N n * Db n)) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp hDposAlpha
    apply hi.congr'
    filter_upwards [hDb, hαshift.eventually_const_le (half_lt_self hαpos)] with n hDbn hαn
    have hpos : 0 < ((N n : ℝ) * Db n) / ((A n : ℝ) * Dc n) :=
      (half_pos hαpos).trans_le hαn
    have hD0 : Dc n ≠ 0 := by
      intro h
      simp [h] at hpos
    have hA0 : (A n : ℝ) ≠ 0 := by exact_mod_cast (hA n).ne'
    have hN0 : (N n : ℝ) ≠ 0 := by exact_mod_cast (hN n).ne'
    have hDb0 : Db n ≠ 0 := ne_of_gt hDbn
    change (((N n : ℝ) * Db n) / ((A n : ℝ) * Dc n) * Dc n)⁻¹ =
      (A n : ℝ) / ((N n : ℝ) * Db n)
    field_simp
  have hDbK : Tendsto (fun n => Db n / ((A n - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hKA : Tendsto (fun n => (A n : ℝ) / (A n - 1 : ℕ)) atTop (𝓝 1) := by
      simpa only [inv_div, K', inv_one] using hKAratio.inv₀ one_ne_zero
    have hh := hDbA.mul hKA
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [hKtop.eventually_gt_atTop 0] with n hnK
    have hK0 : ((A n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hnK.ne'
    have hA0 : (A n : ℝ) ≠ 0 := by exact_mod_cast (hA n).ne'
    change (Db n / (A n : ℝ)) * ((A n : ℝ) / ((A n - 1 : ℕ) : ℝ)) =
      Db n / ((A n - 1 : ℕ) : ℝ)
    field_simp
  have hDcpos : ∀ᶠ n in atTop, 0 < Dc n := hDtopT.eventually_gt_atTop 0
  have hDbDef (n : Set.Ici n₀) : Db n = Real.sqrt (variance (re n) * (N n : ℝ)) := rfl
  have hDc₀ (n : Set.Ici n₀) : Dc₀ n = Real.sqrt (variance (po n) * (K' n : ℝ)) := rfl
  have hcbridge := critical_jointBridge (pe ∘ f) (po ∘ f) (re ∘ f)
    (limitingParameter γ .even) (limitingParameter γ .odd)
    (fun n => parameter_pos (hN (f n)) (hA (f n)) .even)
    (fun n => parameter_lt_one (hN (f n)) (hA (f n)) .even)
    (fun n => parameter_pos (hN (f n)) (hA (f n)) .odd)
    (fun n => parameter_lt_one (hN (f n)) (hA (f n)) .odd)
    (fun n => parameter_pos (Nat.sub_pos_of_lt (hKm (f n))) (Nat.succ_pos _) .even)
    (fun n => parameter_lt_one (Nat.sub_pos_of_lt (hKm (f n))) (Nat.succ_pos _) .even)
    (limitingParameter_pos hγ0 hγ1 .even) (limitingParameter_lt_one hγ0 hγ1 .even)
    (limitingParameter_pos hγ0 hγ1 .odd) (limitingParameter_lt_one hγ0 hγ1 .odd)
    (hpe.comp hf) (hpo.comp hf) (hre.comp hf) (N ∘ f) (A ∘ f) (K' ∘ f)
    (Db ∘ f) (Dc ∘ f) (Dc₀ ∘ f) (fun n => hN (f n)) (hNtop.comp hf)
    (hAtop.comp hf) (hKtop.comp hf) (Eventually.of_forall fun n => hK (f n))
    (fun n => hmeanB (f n)) (fun n => hmeanW (f n)) (hf.eventually hDb) (hDc₀top.comp hf)
    (hDbA.comp hf) (hmesh.comp hf) (fun n => by exact_mod_cast hpos (f n))
    (fun n => hDc₀ (f n)) (hDcRatio.comp hf)
    (fun n => hDbDef (f n)) (hKAratio.comp hf)
  have hbridge : Tendsto (fun n : Set.Ici n₀ =>
      jointBridgeLaw (fun n => rows (m n - K n) (K n + 1))
        (fun n => m n - K n - 1 - V) (fun n => K n + 1 - a - U) DbN DcN n
        (count_pos_of_countNormalizer_pos _ (hc n a U V ha hU hV))
        (twoCoordinateNormalizer_pos_of_countNormalizer_pos _
          (hc n a U V ha hU hV))) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
    apply (hcbridge.comp hv).congr'
    filter_upwards with n
    have hfn : f (n : ℕ) = n := Subtype.ext (max_eq_left n.2)
    let v : VertexType → ℕ → ℝ≥0 := fun c =>
      row (match c with | .even => pe n | .odd => po n)
    let a' : VertexType → ℝ≥0 := fun c => rowTiltA
      (match c with | .even => re n | .odd => ro n)
      (match c with | .even => pe n | .odd => po n)
    let b' : VertexType → ℝ≥0 := fun c => rowTiltB
      (match c with | .even => re n | .odd => ro n)
      (match c with | .even => pe n | .odd => po n)
    have hv : rows (m n - K n) (K n + 1) = twoTypeTilt v a' b' := by
      funext c k
      cases c
      · simpa only [rows, twoTypeTilt, v, a', b', re, pe] using
          (congrFun (row_eq_tilt (re n) (pe n)
            (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
            (parameter_pos (hN n) (hA n) .even)) k)
      · simpa only [rows, twoTypeTilt, v, a', b', ro, po] using
          (congrFun (row_eq_tilt (ro n) (po n)
            (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd)
            (parameter_pos (hN n) (hA n) .odd)) k)
    have hp := twoCoordinateNormalizer_pos_of_countNormalizer_pos _
      (hc n a U V ha hU hV)
    have hposv : (0 : ℝ≥0) < twoCoordinateNormalizer v (N n) (A n) (N n - 1) := by
      simpa only [v, pe, po] using hpos n
    calc
      _ = jointBridgeLaw (fun _ c k => v c k) (fun _ => N n) (fun _ => A n)
          (fun _ => Db n) (fun _ => Dc n) 0 (hN n) hposv := by
        refine jointBridgeLaw_congr_at
          (w₁ := fun n c => row (match c with | .even => (pe ∘ f) n | .odd => (po ∘ f) n))
          (w₂ := fun _ c k => v c k) (N₁ := N ∘ f) (N₂ := fun _ => N n)
          (A₁ := A ∘ f) (A₂ := fun _ => A n) (Db₁ := Db ∘ f) (Db₂ := fun _ => Db n)
          (Dc₁ := Dc ∘ f) (Dc₂ := fun _ => Dc n) (j₁ := (n : ℕ)) (j₂ := 0)
          (count_pos_of_countNormalizer_pos _ (hc (f n) a U V ha hU hV)) (hN n)
          (hpos (f n)) hposv ?_ ?_ ?_ ?_ ?_
        · simp only [Function.comp_def, hfn, v]
        · simp only [Function.comp_def, hfn]
        · simp only [Function.comp_def, hfn]
        · simp only [Function.comp_def, hfn]
        · simp only [Function.comp_def, hfn]
      _ = jointBridgeLaw (fun _ => rows (m n - K n) (K n + 1))
          (fun _ => m n - K n - 1 - V) (fun _ => K n + 1 - a - U)
          (fun _ => DbN n) (fun _ => DcN n) 0 (hN n) hp := by
        symm
        apply jointBridgeLaw_row_tilt (pe n) (re n) (po n) (ro n)
          (parameter_pos (hN n) (hA n) .even) (parameter_lt_one (hN n) (hA n) .even)
          (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
          (parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .even)
          (parameter_pos (hN n) (hA n) .odd) (parameter_lt_one (hN n) (hA n) .odd)
          (parameter_pos (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd)
          (parameter_lt_one (Nat.sub_pos_of_lt (hKm n)) (Nat.succ_pos _) .odd)
          (N n) (A n) (Db n) (Dc n) (hN n) _ _ hv (by constructor <;> rfl) hp hposv
      _ = _ := by
        refine jointBridgeLaw_congr_at
          (w₁ := fun _ => rows (m n - K n) (K n + 1))
          (w₂ := fun n => rows (m n - K n) (K n + 1))
          (N₁ := fun _ => m n - K n - 1 - V) (N₂ := fun n => m n - K n - 1 - V)
          (A₁ := fun _ => K n + 1 - a - U) (A₂ := fun n => K n + 1 - a - U)
          (Db₁ := fun _ => DbN n) (Db₂ := DbN)
          (Dc₁ := fun _ => DcN n) (Dc₂ := DcN) (j₁ := 0) (j₂ := (n : ℕ))
          (hN n) (hN n) hp hp rfl rfl rfl rfl rfl


  exact ordinaryExcursionClock_singleCell (fun n => rows (m n - K n) (K n + 1))
    (fun n => m n - K n - 1 - V) (fun n => K n + 1 - a - U) DbN DcN (alpha γ) n₀
    (fun n => hc n a U V ha hU hV)
    ((tendsto_sub_atTop_nat U).comp ((tendsto_sub_atTop_nat a).comp hAt))
    hbridge hαshift hDbK hDb hDcpos

private theorem blackResidualPath_div_scale (t : PlaneTree) (c B : ℝ) (hc : c ≠ 0) :
    blackResidualPath t (c * B) = mulPath c⁻¹ (blackResidualPath t B) := by
  let x := blackIncrements t
  change BGW.Skorokhod.stepPath x (c * B) = mulPath c⁻¹ (BGW.Skorokhod.stepPath x B)
  apply BGW.Skorokhod.ext
  intro s
  change ((x.take ⌊(x.length : ℝ) * (s : ℝ)⌋₊).sum : ℝ) / (c * B) =
    c⁻¹ * (((x.take ⌊(x.length : ℝ) * (s : ℝ)⌋₊).sum : ℝ) / B)
  by_cases hB : B = 0
  · simp [hB]
  · field_simp

private theorem shiftedResidualPathLaw_div_scale (m K : ℕ)
    (h : 0 < _root_.BGW.Multitype.TwoType.rootCountNormalizer
      (Function.update (rows (m - K) (K + 1)) .even
        (degreeShift (rows (m - K) (K + 1) .even)))
      (rows (m - K) (K + 1)) .even (m - K) (K + 1)) (c : ℝ) (hc : c ≠ 0) (B : ℝ) :
    _root_.BGW.Multitype.TwoType.shiftedResidualPathLaw
      (rows (m - K) (K + 1)) (m - K) (K + 1) h (c * B) =
    (_root_.BGW.Multitype.TwoType.shiftedResidualPathLaw
      (rows (m - K) (K + 1)) (m - K) (K + 1) h B).map
        (mulPath c⁻¹) := by
  let _ : MeasurableSpace (CountCell .even (m - K) (K + 1)) := ⊤
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  unfold shiftedResidualPathLaw
  change Measure.map (fun t : CountCell .even (m - K) (K + 1) =>
    blackResidualPath t.1.tree (c * B)) _ =
    Measure.map (mulPath c⁻¹) (Measure.map
    (fun t : CountCell .even (m - K) (K + 1) => blackResidualPath t.1.tree B) _)
  rw [Measure.map_map (measurable_mulPath _) (measurable_of_countable _)]
  congr 1
  funext t
  exact blackResidualPath_div_scale t.1.tree c B hc

end BGW.Multitype.TwoType.LongCycleFactorization
