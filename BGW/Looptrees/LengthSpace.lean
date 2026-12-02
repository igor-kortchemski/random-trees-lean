/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Looptrees.StableCoding
public import BGW.Looptrees.StableConvergence
public import BGW.ContinuumTrees.ApproxMidpointsGH
public import BGW.ContinuumTrees.RealTree

/-!
# Length-space structure of stable coded looptrees

The stable excursion law bundled on loop excursions, together with its transport back
to the original path law.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees

/-- `levyExcLaw θ` viewed as a measure on bundled excursions, by restricting
to the measurable subtype `LoopExcursion`. The measurable subtype inclusion
(`measurableSet_isLoopExcursion`) ensures that `comap` uses its pullback branch, not its
zero fallback; full support for `1 < θ < 2` makes it a probability measure, as
`map_val_bundledLevyExcLaw` records. -/
noncomputable def bundledLevyExcLaw (θ : ℝ) : Measure LoopExcursion :=
  (levyExcLaw θ : Measure (D 1 ℝ)).comap
    (Subtype.val : LoopExcursion → D 1 ℝ)

/-- Mapping the subtype restriction back to paths recovers `levyExcLaw`; in particular
the bundled measure is a probability measure. This uses the proved measurable set
`measurableSet_isLoopExcursion` and excursion-law support, rather than a raw-path conclusion. -/
theorem map_val_bundledLevyExcLaw {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    Measure.map (Subtype.val : LoopExcursion → D 1 ℝ) (bundledLevyExcLaw θ) =
      (levyExcLaw θ : Measure (D 1 ℝ)) := by
  change Measure.map (Subtype.val : LoopExcursion → D 1 ℝ)
    ((levyExcLaw θ : Measure (D 1 ℝ)).comap Subtype.val) = _
  calc
    _ = (levyExcLaw θ : Measure (D 1 ℝ)).restrict
        {f : D 1 ℝ | IsLoopExcursion f} :=
      map_comap_subtype_coe measurableSet_isLoopExcursion _
    _ = _ := by
      apply Measure.restrict_eq_self_of_ae_mem
      have hgood : ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)),
          f ∈ goodLoopExcursions :=
        (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
          (levyExcLaw_goodLoopExcursions hθ)
      filter_upwards [hgood] with f hf
      exact hf.1

end BGW.Looptrees

namespace BGW.Looptrees

open GromovHausdorff BGW.MetricMeasure BGW.PlaneTree
open BGW.StableTrees.DiscreteForest BGW.ContinuumTrees.RealTree
open BGW.ContinuumTrees.ApproxMidpointsGH

attribute [local instance] ghMeasurableSpace ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

private theorem looptreeLaw_ghApproxMidpoints {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {ε : ℝ} (hε : 0 < ε) :
    (looptreeLaw θ : Measure GHSpace) (ghApproxMidpoints ε) = 1 := by
  obtain ⟨w⟩ := BGW.StableTrees.VervaatIto.exists_discreteWitness ⟨hθ.1, hθ.2.le⟩
  let c := fun k => reciprocalScale (w.B (w.q k))
    (norming_pos_of_admissible w.h (w.hq k))
  let f := fun k (τ : LocallyFinite.Tree) =>
    toGHSpace (ScaledMetric (c k) (LoopPoint (finiteTreeOrLeaf τ)))
  let P := fun k => (exactTreeLaw w.μ (w.q k)).map (f k)
  have hp : Tendsto P atTop (𝓝 (looptreeLaw θ)) :=
    (tendsto_exactTree_loop_laws w.h hθ w.hqtop w.hq).1
  have hc : Tendsto (fun k => (c k : ℝ) / 2) atTop (𝓝 0) := by
    have hb := (BGW.StableTrees.Survival.tendsto_B_atTop w.h).comp w.hqtop
    have hi : Tendsto (fun k => 1 / w.B (w.q k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hb
    simpa only [c, reciprocalScale, zero_div] using hi.div_const 2
  have hm (k : ℕ) : Measurable (f k) :=
    measurable_scaledLoopGH_maps.2.comp
      (measurable_finiteTreeOrLeaf.prodMk (measurable_const
        (a := (⟨w.B (w.q k), norming_pos_of_admissible w.h (w.hq k)⟩ : Ioi (0 : ℝ)))))
  have hmass : ∀ᶠ k in atTop,
      (P k : Measure GHSpace) (ghApproxMidpoints ε) = 1 := by
    filter_upwards [hc.eventually_lt_const hε] with k hk
    have hall (τ : LocallyFinite.Tree) : f k τ ∈ ghApproxMidpoints ε := by
      apply (mem_ghApproxMidpoints_toGHSpace ε).mpr
      have ha := approxMidpoints_loop (finiteTreeOrLeaf τ) (c k)
      intro x y
      obtain ⟨m, hm⟩ := ha x y
      exact ⟨m, hm.1.trans hk.le, hm.2.trans hk.le⟩
    change Measure.map (f k) (exactTreeLaw w.μ (w.q k) : Measure _)
      (ghApproxMidpoints ε) = 1
    rw [Measure.map_apply (hm k) (isClosed_ghApproxMidpoints ε).measurableSet]
    have hpre : (f k) ⁻¹' ghApproxMidpoints ε = univ :=
      Set.eq_univ_of_forall hall
    rw [hpre, measure_univ]
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hp
    (isClosed_ghApproxMidpoints ε)
  have hls : atTop.limsup (fun k => (P k : Measure GHSpace) (ghApproxMidpoints ε)) = 1 := by
    rw [limsup_congr hmass]
    exact limsup_const (f := (atTop : Filter ℕ)) (1 : ENNReal)
  rw [hls] at hport
  exact le_antisymm prob_le_one hport

/-- [CurienKortchemski2014] `cor:lengthspace`, l. 1027--1031, in bundled-excursion form. No
real-tree or uniqueness
claim is made. The proof starts from the vertex-conditioned convergence result,
with its actual approximating family supplied by `exists_discreteWitness`. The discrete estimates
`approxMidpoints_loopPrime` and `approxMidpoints_loop`, transfer and closedness,
and the portmanteau inequality give full mass for every positive rational
`ghApproxMidpoints` class. A countable intersection and
`hasMidpoints_of_forall_rat_approx` then give the result. This replaces [CurienKortchemski2014]
l. 1031's insufficient appeal to an arbitrary GH limit of finite spaces.
In detail: take `w := exists_discreteWitness`, the deterministic-scale form of that result with
`b_k = B (w.q k)` (`b_k → ∞` by `Survival.tendsto_B_atTop` and `w.hqtop`, height negligibility
from its height adapter), the discrete tolerance `1/(2 b_k) → 0`, the portmanteau inequality
`limsup μ_k(A_ε) ≤ looptreeLaw θ (A_ε)` for the closed `A_ε = ghApproxMidpoints ε`, then
`measurable_looptreeGH`, `mem_ghApproxMidpoints_toGHSpace`, `looptreeGH e = toGHSpace
(CodedLooptree e)` on loop excursions (`dif_pos`) and `map_val_bundledLevyExcLaw` to transport
the event to bundled excursions. -/
theorem ae_hasMidpoints_codedLooptree {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ e ∂(bundledLevyExcLaw θ), HasMidpoints (CodedLooptree e) := by
  have hraw (ε : ℚ) : ∀ᵐ f ∂(levyExcLaw θ : Measure (D 1 ℝ)),
      0 < ε → looptreeGH f ∈ ghApproxMidpoints (ε : ℝ) := by
    by_cases hε : 0 < ε
    · have hevent : ∀ᵐ p ∂(looptreeLaw θ : Measure GHSpace),
          p ∈ ghApproxMidpoints (ε : ℝ) :=
        (mem_ae_iff_prob_eq_one (isClosed_ghApproxMidpoints (ε : ℝ)).measurableSet).mpr
          (looptreeLaw_ghApproxMidpoints hθ (by exact_mod_cast hε))
      have hpull := ae_of_ae_map measurable_looptreeGH.aemeasurable hevent
      exact hpull.mono fun _ hf _ => hf
    · exact Eventually.of_forall fun _ h => (hε h).elim
  have hbundle : ∀ᵐ e ∂(bundledLevyExcLaw θ), ∀ ε : ℚ,
      0 < ε → looptreeGH e.1 ∈ ghApproxMidpoints (ε : ℝ) := by
    have hpath : ∀ᵐ f ∂(Measure.map (Subtype.val : LoopExcursion → D 1 ℝ)
        (bundledLevyExcLaw θ)), ∀ ε : ℚ,
        0 < ε → looptreeGH f ∈ ghApproxMidpoints (ε : ℝ) := by
      rw [map_val_bundledLevyExcLaw hθ]
      exact ae_all_iff.mpr hraw
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable hpath
  filter_upwards [hbundle] with e he
  apply hasMidpoints_of_forall_rat_approx
  intro ε hε
  apply (mem_ghApproxMidpoints_toGHSpace (ε : ℝ)).mp
  have heq : looptreeGH e.1 = toGHSpace (CodedLooptree e) := dite_eq_left e.2
  rw [← heq]
  exact he ε hε

/-- The segment form of the same length-space corollary. Almost every
bundled coded looptree has a geodesic segment between every ordered pair of
points, by compactness, `ae_hasMidpoints_codedLooptree`, and `exists_isSegment`.
No uniqueness or four-point/real-tree assertion is included. -/
theorem ae_exists_isSegment_codedLooptree {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ e ∂(bundledLevyExcLaw θ), ∀ s t : CodedLooptree e,
      ∃ γ, IsSegment s t γ := by
  filter_upwards [ae_hasMidpoints_codedLooptree hθ] with e he
  exact exists_isSegment he


end BGW.Looptrees
