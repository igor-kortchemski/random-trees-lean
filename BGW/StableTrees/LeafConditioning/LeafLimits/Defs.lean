/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Skorokhod.Scaling
import BGW.Skorokhod.VervaatMeasurable
import BGW.Skorokhod.VervaatStep
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.LeafConditioning.ClassicalLimits.Defs
public import BGW.StableTrees.LeafConditioning.Coding.Defs
import BGW.StableTrees.LeafConditioning.Conditioning.Defs
import BGW.StableTrees.LeafConditioning.Vervaat.Defs
import BGW.StableTrees.LeafConditioning.Vervaat.Discrete

/-!
# Leaf conditioning: LeafLimits definitions and adapters

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LeafLimits/Defs.lean`.
The adapter `iidWalk_bridgeAtMark_ne_zero_iff` (`LeafAdmissible μ n` if and only if the bridge
event has positive mass) follows from the discrete Vervaat identity
`walkLaw_bridgeAtMark_eq_mul_bienaymeLaw_leafCountEvent` (`Vervaat.Discrete`).
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

/-- `T_u(τ) = T_{⌊u⌋}(τ)` of §5 (tree leaf clock `treeLeafTime`, lines 1280 and 1471) as a natural
number; junk `0` when `T = ∞` (fewer than `⌊u⌋` leaves).
-/
noncomputable def treeLeafClock (τ : LocallyFinite.Tree) (u : ℝ) : ℕ :=
  (treeLeafTime (toPlaneTree τ) ⌊u⌋₊).toNat

/-- `r_n` of Lemma 5.8: the greatest positive integer `r` with `⌈μ₀ r - r^{3/4}⌉ = n` (`leafCutoff μ
r`); junk `0` if the set is empty or unbounded (never for `n ≥ 1`, `0 < μ₀ < 1`, which follows
from `IsCritical μ` and `μ 1 ≠ 1`).
-/
noncomputable def rGreatest (μ : PMF ℕ) (n : ℕ) : ℕ := sSup {r : ℕ | 1 ≤ r ∧ leafCutoff μ r = n}

/-- The pair of Lemma 5.8 on `[0,a]`: `((1/B_r) W_{⌊T_{a μ₀ r}(τ) t/a⌋}(τ), (B_r/r) H_{T_{a μ₀ r}(τ)
t/a}(τ))_{0 ≤ t ≤ a}`.
-/
noncomputable def absPair (μ0 : ℝ) (B : ℕ → ℝ) (r : ℕ) (a : ℝ≥0) (ha : 0 < (a : ℝ))
    (τ : LocallyFinite.Tree) : Skorokhod.D (a : ℝ) ℝ × C(Set.Icc (0 : ℝ) a, ℝ) :=
  (Skorokhod.timeSpaceScale (a : ℝ) zero_le_one
      (rescaledLuka (treeLeafClock τ ((a : ℝ) * μ0 * r)) (B r) τ, 1,
        ⟨1 / (a : ℝ), Set.mem_Ioi.mpr (one_div_pos.mpr ha)⟩),
    ⟨fun t => B r / r * TailPair.treeHeightLin τ
        ((treeLeafClock τ ((a : ℝ) * μ0 * r) : ℝ) * (t : ℝ) / a),
      continuous_const.mul ((TailPair.continuous_treeHeightLin τ).comp
        ((continuous_const.mul continuous_subtype_val).div_const _))⟩)

/-- `T_n` of the walk (time just after the `n`-th step `-1`, `walkLeafTime`, line 1999) as a natural
number; junk `0` if `T_n = ∞` (null for `μ 0 ≠ 0`).
-/
noncomputable def markTime (n : ℕ) (ω : ℕ → ℕ) : ℕ := (walkLeafTime ω n).toNat

/-- A mark time for the `n`-th leaf is exactly the value of `walkLeafTime ω n`. -/
theorem walkLeafTime_eq_of_isMarkTime {n m : ℕ} {ω : ℕ → ℕ} (hm : IsMarkTime n ω m) :
    walkLeafTime ω n = (m : ℕ∞) := by
  unfold walkLeafTime
  apply le_antisymm
  · exact iInf₂_le m hm.1
  · refine le_iInf₂ fun q hq => ?_
    have hmq : m ≤ q := by
      by_contra h
      have := hm.2 q (not_le.mp h)
      omega
    exact_mod_cast hmq

/-- The natural-valued clock agrees with any witness of the first mark time. -/

theorem markTime_eq_of_isMarkTime {n m : ℕ} {ω : ℕ → ℕ} (hm : IsMarkTime n ω m) :
    markTime n ω = m := by
  simp [markTime, walkLeafTime_eq_of_isMarkTime hm]

/-- `(W_{⌊T_n t⌋} / B_{T_n})_{0 ≤ t ≤ 1}` (Corollary 6.7), as BGW's word step path of `(W_1, …,
W_{T_n} - W_{T_n - 1})` (`walkWord`).  Its value at `t = 1` is `-1/B_{T_n}` on `{W_{T_n} = -1}`.
-/
noncomputable def bridgeWalkPath (B : ℕ → ℝ) (n : ℕ) (ω : ℕ → ℕ) : Skorokhod.D 1 ℝ :=
  Skorokhod.stepPath (walkWord ω (markTime n ω)) (B (markTime n ω))

open Classical in
/-- `P[· | W_{T_n} = -1]` (`bridgeAtMark n`) as a probability measure; junk Dirac at the constant
sequence `0` when the event is null (never for `n ≥ 1` admissible:
`iidWalk_bridgeAtMark_ne_zero_iff`).
-/
noncomputable def bridgeWalkLaw (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure (ℕ → ℕ) :=
  if h : iidWalk μ (bridgeAtMark n) ≠ 0 then
    ⟨(iidWalk μ)[|bridgeAtMark n], @cond_isProbabilityMeasure _ _ _ _
      (by unfold iidWalk; infer_instance) h⟩
  else ⟨Measure.dirac (fun _ => 0), inferInstance⟩

/-- The tree leaf clock is measurable.
-/
theorem measurable_treeLeafClock (u : ℝ) : Measurable (fun τ => treeLeafClock τ u) :=
  measurable_comp_toPlaneTree (fun t => (treeLeafTime t ⌊u⌋₊).toNat)

/-- The pair of Lemma 5.8 is a measurable function of the tree.
-/
theorem measurable_absPair (μ0 : ℝ) (B : ℕ → ℝ) (r : ℕ) (a : ℝ≥0) (ha : 0 < (a : ℝ)) :
    Measurable (absPair μ0 B r a ha) := by
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_timeSpaceScale (E := ℝ) (a : ℝ) zero_le_one).comp
      ((measurable_rescaledLuka_comp (fun τ => treeLeafClock τ ((a : ℝ) * μ0 * r))
        (fun _ => B r)).prodMk (measurable_const.prodMk measurable_const))
  · refine measurable_of_eq_of_not_finiteVertices fun τ τ' h h' => ContinuousMap.ext fun t => ?_
    change B r / r * TailPair.treeHeightLin τ _ = B r / r * TailPair.treeHeightLin τ' _
    simp [TailPair.treeHeightLin, h, h']

/-- The walk clock `T_n` is measurable.
-/
theorem measurable_markTime (n : ℕ) : Measurable (markTime n) :=
  measurable_walkLeafTime_toNat n

/-- The word step path of the first `k` steps, with a fixed divisor, is measurable (it depends on `ω
0, …, ω (k-1)` only, a countable-valued measurable map).
-/
theorem measurable_stepPath_walkWord (k : ℕ) (b : ℝ) :
    Measurable (fun ω : ℕ → ℕ => Skorokhod.stepPath (walkWord ω k) b) := by
  let R : (ℕ → ℕ) → (Fin k → ℕ) := fun ω i => ω i
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply (i : ℕ)
  let F : (Fin k → ℕ) → Skorokhod.D 1 ℝ := fun x =>
    Skorokhod.stepPath (walkWord (fun i => if h : i < k then x ⟨i, h⟩ else 0) k) b
  have hFR : (fun ω : ℕ → ℕ => Skorokhod.stepPath (walkWord ω k) b) = F ∘ R := by
    funext ω
    simp only [Function.comp_apply, F, R]
    congr 1
    unfold walkWord
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp [hi]
  rw [hFR]
  exact (measurable_of_countable F).comp hR

/-- The bridge walk path of Corollary 6.7 is measurable.
-/
theorem measurable_bridgeWalkPath (B : ℕ → ℝ) (n : ℕ) : Measurable (bridgeWalkPath B n) :=
  measurable_comp_nat (G := fun k ω => Skorokhod.stepPath (walkWord ω k) (B k))
    (measurable_markTime n) (fun k => measurable_stepPath_walkWord k (B k))

/-- For `n ≥ 1`, `P[W_{T_n} = -1] ≠ 0 ↔ P_μ[λ = n] ≠ 0`
(`walkLaw_bridgeAtMark_eq_mul_bienaymeLaw_leafCountEvent`: `P[W_{T_n} = -1] = n P_μ[λ = n]`), so
`bridgeWalkLaw μ n` is the
genuine conditional law along admissible `n`.
-/
theorem iidWalk_bridgeAtMark_ne_zero_iff (μ : PMF ℕ) {n : ℕ} (hn : 1 ≤ n) :
    iidWalk μ (bridgeAtMark n) ≠ 0 ↔ LeafAdmissible μ n := by
  unfold iidWalk LeafAdmissible
  rw [Vervaat.Discrete.walkLaw_bridgeAtMark_eq_mul_bienaymeLaw_leafCountEvent μ.toMeasure hn]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · intro h h0
    exact h (by rw [h0, mul_zero])
  · intro h
    exact mul_ne_zero hn0 h

/-- `bridgeWalkLaw` is the conditional law when `P[W_{T_n} = -1] ≠ 0`.
-/
theorem coe_bridgeWalkLaw {μ : PMF ℕ} {n : ℕ} (hn : iidWalk μ (bridgeAtMark n) ≠ 0) :
    (bridgeWalkLaw μ n : Measure (ℕ → ℕ)) = (iidWalk μ)[|bridgeAtMark n] := by
  have h : bridgeWalkLaw μ n = ⟨(iidWalk μ)[|bridgeAtMark n], @cond_isProbabilityMeasure _ _ _ _
      (by unfold iidWalk; infer_instance) hn⟩ := by
    unfold bridgeWalkLaw
    exact dite_eq_left hn
  rw [h]
  rfl

end BGW.StableTrees.LeafConditioning
