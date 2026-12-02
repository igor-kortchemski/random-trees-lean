/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferCondLawAux

import all BGW.Multitype.TwoType.ExceptionalRootTransferForestAux
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Fixed-atom limits of the root summary

In the bulk regime both colour totals of the shifted cell diverge. A nonempty summary therefore
eventually has valid subtractions and strict white dominance, so its atom factors through the
ordinary selected-cell normalizer. The fixed weights converge, and the normalizer ratio supplies
the remaining factor.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- Fixed-atom limit in the bulk regime. The component count biases the white-block weight by
`b`; the remaining `b-1` black trees have their ordinary limiting forest weights. -/
@[no_expose]
noncomputable def rootSummaryLimitMass (w : VertexType → ℕ → ℝ≥0) (γ : ℝ)
    (s : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ≥0∞ :=
  let ((a, b), (U, V)) := s
  ENNReal.ofReal γ * ((degreeShift (w .even) a : ℝ≥0) : ℝ≥0∞) *
    (BGW.Probability.WeightedBridge.normalizer (w .odd) a b : ℝ≥0∞) * b *
      (orderedBlackForestNormalizer w (b - 1) V U : ℝ≥0∞)

private theorem tendsto_twoTypeWeight {w : ℕ → VertexType → ℕ → ℝ≥0}
    {wlim : VertexType → ℕ → ℝ≥0}
    (hw : ∀ c k, Tendsto (fun j => w j c k) atTop (𝓝 (wlim c k))) (t : TwoTypeTree) :
    Tendsto (fun j => twoTypeWeight (w j) t) atTop (𝓝 (twoTypeWeight wlim t)) := by
  rcases t with ⟨tree, root⟩
  cases root with
  | even =>
      simp only [twoTypeWeight, parityWeights_fst_eq_prod_parityDegrees]
      exact (tendsto_list_prod _ fun k _ => hw .even k).mul
        (tendsto_list_prod _ fun k _ => hw .odd k)
  | odd =>
      simp only [twoTypeWeight, parityWeights_snd_eq_prod_parityDegrees]
      exact (tendsto_list_prod _ fun k _ => hw .odd k).mul
        (tendsto_list_prod _ fun k _ => hw .even k)

private theorem tendsto_bulk_counts {m K : ℕ → ℕ} {γ : ℝ}
    (hm : Tendsto m atTop atTop) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun j => (K j : ℝ) / m j) atTop (𝓝 γ)) :
    Tendsto K atTop atTop ∧ Tendsto (fun j => m j - K j) atTop atTop := by
  have hmR : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  constructor
  · have h1 : ∀ᶠ j in atTop, γ / 2 < (K j : ℝ) / m j :=
      hratio.eventually (lt_mem_nhds (by linarith))
    have h2 : Tendsto (fun j => (γ / 2) * (m j : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) hmR
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' atTop ?_ h2
    filter_upwards [h1, hm.eventually_gt_atTop 0] with j hj hmj
    have hmpos : (0 : ℝ) < m j := by exact_mod_cast hmj
    rw [lt_div_iff₀ hmpos] at hj
    linarith
  · have h1 : ∀ᶠ j in atTop, (K j : ℝ) / m j < (1 + γ) / 2 :=
      hratio.eventually (gt_mem_nhds (by linarith))
    have h2 : Tendsto (fun j => ((1 - γ) / 2) * (m j : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) hmR
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' atTop ?_ h2
    filter_upwards [h1, hm.eventually_gt_atTop 0] with j hj hmj
    have hmpos : (0 : ℝ) < m j := by exact_mod_cast hmj
    rw [div_lt_iff₀ hmpos] at hj
    have hKm : K j ≤ m j := by
      have : (K j : ℝ) ≤ m j := by nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub hKm]
    nlinarith

section Bulk

variable (w : ℕ → VertexType → ℕ → ℝ≥0) (wlim : VertexType → ℕ → ℝ≥0)
  (m K : ℕ → ℕ) (γ : ℝ)

variable
  (hm : Tendsto m atTop atTop)
  (hγ0 : 0 < γ) (hγ1 : γ < 1)
  (hratio : Tendsto (fun j => (K j : ℝ) / m j) atTop (𝓝 γ))
  (h : ∀ j, 0 < rootCountNormalizer
    (Function.update (w j) .even (degreeShift (w j .even)))
      (w j) .even (m j - K j) (K j + 1))
  (hw : ∀ c k, Tendsto (fun j => w j c k) atTop (𝓝 (wlim c k)))
  (hwpos : ∀ c k, 0 < wlim c k)
  (hprob : ∀ c, (∑' k, (wlim c k : ℝ≥0∞)) = 1)
  (hblack : (∑' k : ℕ, (k : ℝ) * wlim .even k) = γ / (1 - γ))
  (hwhite : (∑' k : ℕ, (k : ℝ) * wlim .odd k) = (1 - γ) / γ)
  (hLLT : ∀ a U V : ℕ, Tendsto (fun j =>
    (countNormalizer (w j) .even (m j - K j - 1 - V) (K j + 1 - a - U) : ℝ) /
      rootCountNormalizer (Function.update (w j) .even (degreeShift (w j .even)))
        (w j) .even (m j - K j) (K j + 1)) atTop (𝓝 γ))

include hm hγ0 hγ1 hratio hw hLLT in
/-- Each nonempty summary eventually has valid subtractions and strict white dominance. The
ordinary/shifted normalizer ratio is the sole moving large-cell LLT input. Empty summaries
eventually vanish because the black total diverges. -/
theorem rootConditioningSummaryLaw_tendsto_apply (s : (ℕ × ℕ) × (ℕ × ℕ)) :
    Tendsto (fun j => rootConditioningSummaryLaw (w j) (m j - K j) (K j + 1) (h j) s)
      atTop (𝓝 (rootSummaryLimitMass wlim γ s)) := by
  obtain ⟨⟨a, b⟩, ⟨U, V⟩⟩ := s
  obtain ⟨hK, hNK⟩ := tendsto_bulk_counts hm hγ0 hγ1 hratio
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hlim : rootSummaryLimitMass wlim γ ((a, 0), (U, V)) = 0 := by
      simp [rootSummaryLimitMass]
    rw [hlim]
    apply tendsto_const_nhds.congr'
    filter_upwards [hNK.eventually_ge_atTop 2] with j hj
    rw [rootConditioningSummaryLaw_apply_empty, ite_eq_right (by omega)]
  · have hev : ∀ᶠ j in atTop, V < m j - K j ∧ a + U ≤ K j + 1 ∧ U < K j + 1 - a - U := by
      filter_upwards [hNK.eventually_gt_atTop V, hK.eventually_ge_atTop (a + 2 * U + 1)]
        with j h1 h2
      exact ⟨h1, by omega, by omega⟩
    have hdS : Tendsto (fun j => (degreeShift (w j .even) a : ℝ≥0)) atTop
        (𝓝 (degreeShift (wlim .even) a)) := by
      cases a with
      | zero =>
          simp only [degreeShift_zero]
          exact tendsto_const_nhds
      | succ k =>
          simp only [degreeShift_succ]
          exact hw .even k
    have hWB : Tendsto (fun j => BGW.Probability.WeightedBridge.normalizer (w j .odd) a b)
        atTop (𝓝 (BGW.Probability.WeightedBridge.normalizer (wlim .odd) a b)) := by
      unfold BGW.Probability.WeightedBridge.normalizer BGW.Probability.WeightedBridge.weight
      exact tendsto_finsetSum _ fun p _ => tendsto_finsetProd _ fun i _ => hw .odd (p.1 i)
    have hfN : Tendsto (fun j => orderedBlackForestNormalizer (w j) (b - 1) V U) atTop
        (𝓝 (orderedBlackForestNormalizer wlim (b - 1) V U)) := by
      unfold orderedBlackForestNormalizer orderedBlackForestWeight
      exact tendsto_finsetSum _ fun f _ => tendsto_finsetProd _ fun i _ =>
        tendsto_twoTypeWeight hw _
    have hr : Tendsto (fun j =>
        ((degreeShift (w j .even) a : ℝ≥0) : ℝ) *
          (BGW.Probability.WeightedBridge.normalizer (w j .odd) a b : ℝ) * (b : ℝ) *
          (orderedBlackForestNormalizer (w j) (b - 1) V U : ℝ) *
          ((countNormalizer (w j) .even (m j - K j - 1 - V) (K j + 1 - a - U) : ℝ) /
            rootCountNormalizer (Function.update (w j) .even (degreeShift (w j .even)))
              (w j) .even (m j - K j) (K j + 1))) atTop
        (𝓝 (((degreeShift (wlim .even) a : ℝ≥0) : ℝ) *
          (BGW.Probability.WeightedBridge.normalizer (wlim .odd) a b : ℝ) * (b : ℝ) *
          (orderedBlackForestNormalizer wlim (b - 1) V U : ℝ) * γ)) :=
      ((((NNReal.tendsto_coe.mpr hdS).mul (NNReal.tendsto_coe.mpr hWB)).mul
        tendsto_const_nhds).mul (NNReal.tendsto_coe.mpr hfN)).mul (hLLT a U V)
    have hlim : rootSummaryLimitMass wlim γ ((a, b), (U, V)) =
        ENNReal.ofReal (((degreeShift (wlim .even) a : ℝ≥0) : ℝ) *
          (BGW.Probability.WeightedBridge.normalizer (wlim .odd) a b : ℝ) * (b : ℝ) *
          (orderedBlackForestNormalizer wlim (b - 1) V U : ℝ) * γ) := by
      simp only [rootSummaryLimitMass]
      rw [show ((degreeShift (wlim .even) a : ℝ≥0) : ℝ) *
          (BGW.Probability.WeightedBridge.normalizer (wlim .odd) a b : ℝ) * (b : ℝ) *
          (orderedBlackForestNormalizer wlim (b - 1) V U : ℝ) * γ =
          ((degreeShift (wlim .even) a * BGW.Probability.WeightedBridge.normalizer
            (wlim .odd) a b * b * orderedBlackForestNormalizer wlim (b - 1) V U : ℝ≥0) : ℝ) *
            γ by push_cast; ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
      push_cast
      ring
    rw [hlim]
    refine (ENNReal.tendsto_ofReal hr).congr' ?_
    filter_upwards [hev] with j hj
    obtain ⟨hV, hU, hU2⟩ := hj
    rw [rootConditioningSummaryLaw_apply_factor (w j) _ _ a b U V (h j) hb hV hU,
      selectedGraftForestWeight_eq (w j) _ _ a b U V hb hU2, ← ENNReal.coe_div (h j).ne',
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    ring

end Bulk

end BGW.Multitype.TwoType
