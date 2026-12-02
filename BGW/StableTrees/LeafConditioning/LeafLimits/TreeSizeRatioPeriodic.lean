/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.LeafConditioning.Coding.Defs
import BGW.StableTrees.LeafConditioning.LeafConcentration.Defs
import BGW.StableTrees.LeafConditioning.LeafConcentration.OeLemmas
import BGW.StableTrees.LeafConditioning.LeafLimits.Defs
import BGW.StableTrees.LeafConditioning.LeafMass.LeafCountDeviation
import BGW.StableTrees.LeafConditioning.LeafMass.Defs
import BGW.StableTrees.LeafConditioning.Vervaat.Defs
import BGW.StableTrees.LeafConditioning.Vervaat.Discrete

/-!
# Size concentration under leaf conditioning without aperiodicity

The general form of `eq:lg` uses the periodic leaf-conditioned concentration estimate.
The proof and private helpers come from `TreeSizeRatio`, extracted from
`invariance-principles-galton-watson-leaves` (revision `0f3642f`).
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.LeafConcentration.OeLemmas
open BGW.StableTrees.LeafConditioning.LeafMass.LeafCountDeviation
open BGW.StableTrees.LeafConditioning.Vervaat.Discrete
open scoped ENNReal NNReal Topology

/-! ## Common tools -/

private theorem mu0_pos {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    0 < (μ 0).toReal :=
  ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (PMF.apply_ne_top μ 0)

/-- A nonnegative `oe_{1/2}` sequence tends to `0`. -/
private theorem tendsto_zero_of_isOe {x : ℕ → ℝ} (hx : IsOe (1 / 2) x)
    (hx0 : ∀ n, 0 ≤ x n) :
    Tendsto x atTop (𝓝 0) :=
  (IsOe.tail (by norm_num) hx0 hx).1.tendsto_atTop_zero

/-- Monotonicity of a conditional probability through the conditioning event. -/
private theorem cond_real_le_of_inter_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {L E F : Set Ω} (hL : MeasurableSet L) (h : L ∩ E ⊆ F) :
    (P[|L]).real E ≤ (P[|L]).real F := by
  have hm : P (L ∩ E) ≤ P (L ∩ F) := measure_mono (Set.subset_inter Set.inter_subset_left h)
  have hle : P[|L] E ≤ P[|L] F := by
    rw [cond_apply hL, cond_apply hL]
    gcongr
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle

/-- `δ / n^{1/4} ≤ δ` for every natural `n` (`0^{1/4} = 0` and `x / 0 = 0`). -/
private theorem div_rpow_quarter_le {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    δ / (n : ℝ) ^ (1 / 4 : ℝ) ≤ δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hδ]
  · exact div_le_self hδ (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

/-- The deviation of Corollary 3.3 at time `1` is `λ/ζ - μ₀`. -/
private theorem treeLeafDev_one (p : ℝ) (t : PlaneTree) :
    treeLeafDev p t t.size 1 = (t.degreeCount 0 : ℝ) / t.size - p := by
  simp [treeLeafDev, Lambda]

/-! ## `ζ/n → 1/μ₀` -/

private theorem abs_one_div_sub_le {μ₀ δ ε a : ℝ} (hμ : 0 < μ₀) (hε : 0 ≤ ε)
    (hδ1 : δ ≤ μ₀ / 2)
    (hδ2 : δ ≤ ε * μ₀ ^ 2 / 2) (ha : |a - μ₀| < δ) : |1 / a - 1 / μ₀| ≤ ε := by
  obtain ⟨ha1, -⟩ := abs_lt.1 ha
  have hapos : μ₀ / 2 < a := by linarith
  have ha0 : 0 < a := by linarith
  rw [div_sub_div _ _ ha0.ne' hμ.ne', abs_div, abs_of_pos (mul_pos ha0 hμ),
    div_le_iff₀ (mul_pos ha0 hμ)]
  have h1 : |1 * μ₀ - a * 1| = |a - μ₀| := by rw [one_mul, mul_one, abs_sub_comm]
  rw [h1]
  have h2 : ε * (μ₀ / 2 * μ₀) ≤ ε * (a * μ₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hapos.le hμ.le) hε
  have h3 : ε * (μ₀ / 2 * μ₀) = ε * μ₀ ^ 2 / 2 := by ring
  linarith

end BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatioPeriodic

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.LeafConcentration.OeLemmas
open BGW.StableTrees.LeafConditioning.LeafMass.LeafCountDeviation
open BGW.StableTrees.LeafConditioning.Vervaat.Discrete
open scoped ENNReal NNReal Topology

open LeafLimits.TreeSizeRatioPeriodic

/-- Size concentration under leaf conditioning, periodic offspring laws allowed: under the law of
a BGW tree conditioned to have `q k` leaves (`q k` admissible, `q k → ∞`), the number of vertices
divided by `q k` converges in probability to `1 / μ 0`; `θ = 2` is allowed. -/
theorem tendsto_treeSize_div_leaf {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / q k - 1 / (μ 0).toReal|}) atTop (𝓝 0) := by
  have hμ0 : 0 < (μ 0).toReal := mu0_pos hc hne
  set δ : ℝ := min ((μ 0).toReal / 2) (ε * (μ 0).toReal ^ 2 / 2) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ (μ 0).toReal / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε * (μ 0).toReal ^ 2 / 2 := min_le_right _ _
  have hOe := isOe_treeLeafDev_cond_leafCount_general hc hne hDA (η := 1 / 2) (by norm_num) (by
    norm_num) hδ0
  have hbad := (tendsto_zero_of_isOe hOe (fun n => measureReal_nonneg)).comp hqtop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
    (fun k => measureReal_nonneg) (fun k => ?_)
  try simp only [Function.comp_apply]
  rw [coe_leafTreeLaw (hq k)]
  apply cond_real_le_of_inter_subset (measurableSet_leafCountEvent (q k))
  rintro τ ⟨⟨t, rfl, hdeg⟩, hE⟩
  refine ⟨t, rfl, ?_⟩
  rw [Set.mem_ofPred_eq, treeSize_toLocallyFinite, ← one_div_div (q k : ℝ) (t.size : ℝ)] at hE
  have hsup : ENNReal.ofReal |treeLeafDev (μ 0).toReal t t.size 1| ≤
      supDev (1 / 2) (treeLeafDev (μ 0).toReal t t.size) :=
    le_iSup₂ (f := fun s (_ : s ∈ Set.Icc (1 / 2 : ℝ) 1) =>
      ENNReal.ofReal |treeLeafDev (μ 0).toReal t t.size s|) 1 ⟨by norm_num, le_rfl⟩
  refine le_trans ?_ hsup
  apply ENNReal.ofReal_le_ofReal
  rw [treeLeafDev_one, hdeg]
  refine (div_rpow_quarter_le hδ0.le (q k)).trans ?_
  by_contra hlt
  rw [not_le] at hlt
  exact absurd hE (not_lt.2 (abs_one_div_sub_le hμ0 hε.le hδ1 hδ2 hlt))

end BGW.StableTrees.LeafConditioning
