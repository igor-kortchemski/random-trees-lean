/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.SkorokhodLift
public import BGW.Skorokhod.PolishTightness
public import BGW.Skorokhod.VervaatStep
public import BGW.Tree.Height

/-!
# Lifted Skorokhod couplings for scaled plane trees

A plane tree with a positive scale `b` is observed through its scaled Łukasiewicz step path
and its height error `treeHeight τ / b`. The scale is recovered measurably from the terminal
value of the path (`scaleFromObservation`), and weak convergence of the observations lifts to
a coupling on the unit interval that preserves the joint law of (tree, scale, observation),
satisfies both observation identities almost surely for every `n`, and converges almost surely
along the full sequence (`exists_tendsto_ae_scaledTree_lift`; deterministic scales:
`exists_tendsto_ae_tree_lift`). Tree decoding from the path is impossible (different trees can
have the same step path), so the tree coordinate is resampled, not decoded. The discrete
σ-algebra on `PlaneTree` is a local instance.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical

namespace BGW.Probability

open BGW.Skorokhod

/-! ## Plane-tree / scaled Lukasiewicz observation interface

The discrete measurable structure on `PlaneTree` is a local instance (`⊤`); no global
instance is introduced.
-/

/-- The discrete σ-algebra on finite plane trees (local instance). -/
local instance planeTreeMeasurableSpace : MeasurableSpace BGW.PlaneTree := ⊤

/-- The Polish observation consists of the observation path and its height error. -/
abbrev TreeObservation := D (1 : ℝ) ℝ × ℝ

/-- Joint observation of a tree and a strictly positive real scale, using the
positive-scale subtype. -/
def scaledTreeObservation (z : BGW.PlaneTree × Ioi (0 : ℝ)) : TreeObservation :=
  (stepPath z.1.increments z.2, (z.1.treeHeight : ℝ) / z.2)

/-- Measurable scale recovery. On supported observations the terminal value is
negative and b = -1/x(1); elsewhere use the strictly positive fallback 1. In particular
the limiting excursion with terminal value zero receives fallback 1, not an infinite scale. -/
def scaleFromObservation (z : TreeObservation) : ℝ :=
  if z.1 1 < 0 then -1 / z.1 1 else 1

/-- Law-level map retaining ((tree, scale), (path, error)); this is stronger than
retaining either the tree marginal or the tree/scale marginal alone. -/
def scaledTreeJointObservation (z : BGW.PlaneTree × Ioi (0 : ℝ)) :
    (BGW.PlaneTree × Ioi (0 : ℝ)) × TreeObservation := (z, scaledTreeObservation z)

/-- Canonical limit observation: a path with zero height error. -/
def treeLimitObservation (x : D (1 : ℝ) ℝ) : TreeObservation := (x, 0)

private theorem abs_intCast_sum_le (xs : List ℤ) :
    |((xs.sum : ℤ) : ℝ)| ≤ (xs.map fun a : ℤ => |(a : ℝ)|).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons, List.map_cons, Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) ih)

private theorem absPrefixSum_le (x : List ℤ) (k : ℕ) :
    |(((x.take k).sum : ℤ) : ℝ)| ≤ (x.map fun a : ℤ => |(a : ℝ)|).sum := by
  apply (abs_intCast_sum_le (x.take k)).trans
  obtain ⟨rest, hrest⟩ := List.take_prefix k x
  have hnonneg (u : List ℤ) : 0 ≤ (u.map fun a : ℤ => |(a : ℝ)|).sum := by
    induction u with
    | nil => simp
    | cons a u ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (abs_nonneg _) ih
  conv_rhs => rw [← hrest, List.map_append, List.sum_append]
  linarith [hnonneg rest]

private theorem dist_stepPath_le (x : List ℤ) (b c : Ioi (0 : ℝ)) :
    dist (stepPath x b) (stepPath x c) ≤
      (x.map fun a : ℤ => |(a : ℝ)|).sum * |1 / (b : ℝ) - 1 / (c : ℝ)| := by
  apply (dist_le_iSup_dist _ _).trans
  apply ciSup_le
  intro t
  let k := ⌊(x.length : ℝ) * t⌋₊
  let A : ℝ := (((x.take k).sum : ℤ) : ℝ)
  have hA : |A| ≤ (x.map fun a : ℤ => |(a : ℝ)|).sum := absPrefixSum_le x k
  have hb : (b : ℝ) ≠ 0 := ne_of_gt b.property
  have hc : (c : ℝ) ≠ 0 := ne_of_gt c.property
  have heq : A / (b : ℝ) - A / (c : ℝ) = A * (1 / (b : ℝ) - 1 / (c : ℝ)) := by
    field_simp
  change dist (A / (b : ℝ)) (A / (c : ℝ)) ≤ _
  rw [Real.dist_eq, heq, abs_mul]
  exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)

private theorem continuous_stepPath_pos (x : List ℤ) :
    Continuous (fun b : Ioi (0 : ℝ) => stepPath x (b : ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro c
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun b => dist_stepPath_le x b c)
  have hb : (c : ℝ) ≠ 0 := ne_of_gt c.property
  have hdiv : Tendsto (fun b : Ioi (0 : ℝ) => 1 / (b : ℝ)) (𝓝 c) (𝓝 (1 / (c : ℝ))) :=
    continuousAt_const.div continuous_subtype_val.continuousAt hb
  have hsub : Tendsto (fun b : Ioi (0 : ℝ) => 1 / (b : ℝ) - 1 / (c : ℝ))
      (𝓝 c) (𝓝 0) := by
    have hconst : Tendsto (fun _ : Ioi (0 : ℝ) => 1 / (c : ℝ)) (𝓝 c)
        (𝓝 (1 / (c : ℝ))) := tendsto_const_nhds
    simpa only [sub_self] using hdiv.sub hconst
  have hlim : Tendsto (fun b : Ioi (0 : ℝ) =>
      (x.map fun a : ℤ => |(a : ℝ)|).sum * |1 / (b : ℝ) - 1 / (c : ℝ)|)
      (𝓝 c) (𝓝 0) := by
    have habs := hsub.abs
    have hmul := habs.const_mul (x.map fun a : ℤ => |(a : ℝ)|).sum
    simpa only [abs_zero, mul_zero] using hmul
  exact hlim

private theorem measurable_stepPath_scaled :
    Measurable (fun z : BGW.PlaneTree × Ioi (0 : ℝ) => stepPath z.1.increments z.2) := by
  intro A hA
  have hpre : (fun z : BGW.PlaneTree × Ioi (0 : ℝ) => stepPath z.1.increments z.2) ⁻¹' A =
      ⋃ τ : BGW.PlaneTree, ({τ} : Set BGW.PlaneTree) ×ˢ
        ((fun b : Ioi (0 : ℝ) => stepPath τ.increments b) ⁻¹' A) := by
    ext z
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun τ =>
    (measurableSet_singleton τ).prod ((continuous_stepPath_pos τ.increments).measurable hA)

/-- Both observation maps and the recovery map are genuinely measurable;
ProbabilityMeasure.map's totalized behavior alone would not establish this obligation. -/
theorem measurable_treeObservation_maps :
    Measurable scaledTreeObservation ∧ Measurable scaleFromObservation ∧
    Measurable scaledTreeJointObservation ∧ Measurable treeLimitObservation := by
  have hheight : Measurable (fun τ : BGW.PlaneTree => (τ.treeHeight : ℝ)) :=
    measurable_of_countable _
  have hobs : Measurable scaledTreeObservation :=
    measurable_stepPath_scaled.prodMk
      ((hheight.comp measurable_fst).div measurable_snd.subtype_val)
  have heval : Measurable (fun z : TreeObservation => z.1 1) :=
    (BGW.Skorokhod.measurable_eval_top (E := ℝ) (by positivity)).comp measurable_fst
  have hscale : Measurable scaleFromObservation :=
    Measurable.ite (measurableSet_lt heval measurable_const)
      (measurable_const.div heval) measurable_const
  exact ⟨hobs, hscale, measurable_id.prodMk hobs,
    measurable_id.prodMk measurable_const⟩


/-- Every tree code ends at -1; on strictly positive scales the observed endpoint
is negative and scale recovery returns the original scale exactly. -/
theorem scaleFromObservation_scaledTree (τ : BGW.PlaneTree) (b : Ioi (0 : ℝ)) :
    (scaledTreeObservation (τ, b)).1 1 = -1 / (b : ℝ) ∧
    (scaledTreeObservation (τ, b)).1 1 < 0 ∧
    scaleFromObservation (scaledTreeObservation (τ, b)) = (b : ℝ) := by
  have hb : 0 < (b : ℝ) := b.property
  have heq : (scaledTreeObservation (τ, b)).1 1 = -1 / (b : ℝ) := by
    change ((τ.increments.take ⌊(τ.increments.length : ℝ) * 1⌋₊).sum : ℝ) / (b : ℝ) = _
    rw [mul_one, Nat.floor_natCast, List.take_length, BGW.PlaneTree.sum_increments]
    norm_num
  have hneg : -1 / (b : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hb
  refine ⟨heq, heq ▸ hneg, ?_⟩
  simp only [scaleFromObservation, heq, hneg, ↓reduceIte]
  field_simp


/-- Recovery is strictly positive even away from supported observations. -/
theorem scaleFromObservation_pos (z : TreeObservation) :
    0 < scaleFromObservation z := by
  rw [scaleFromObservation]
  split_ifs with hz
  · exact div_pos_of_neg_of_neg (by norm_num) hz
  · norm_num


/-- Recovery packaged as a strictly positive scale; the value has the concrete
terminal-value formula above, and its proof field uses `scaleFromObservation_pos`. -/
def recoveredTreeScale (z : TreeObservation) : Ioi (0 : ℝ) :=
  ⟨scaleFromObservation z, scaleFromObservation_pos z⟩

/-- The positive-subtype recovery used in the joint law is measurable. -/
theorem measurable_recoveredTreeScale : Measurable recoveredTreeScale := by
  exact Measurable.subtype_mk measurable_treeObservation_maps.2.1


/-- Random-scale tree specialization of the countable-coordinate lift. Only the
tree is conditionally resampled; the scale is recovered measurably from X_n. The joint
law includes the original random scale and BOTH observations. The single a.s. event
asserts both observation identities for every n and convergence along the full sequence,
including height error tending to zero. No limit tree or scale convergence is asserted.
Deterministic scales are the case where P_n is supported on z.2 = b_n. -/
theorem exists_tendsto_ae_scaledTree_lift
    (P : ℕ → ProbabilityMeasure (BGW.PlaneTree × Ioi (0 : ℝ)))
    (Q : ProbabilityMeasure (D (1 : ℝ) ℝ))
    (h : Tendsto (fun n => (P n).map scaledTreeObservation) atTop
      (𝓝 (Q.map treeLimitObservation))) :
    ∃ (T : ℕ → unitInterval → BGW.PlaneTree)
      (X : ℕ → unitInterval → TreeObservation) (Y : unitInterval → D (1 : ℝ) ℝ),
      (∀ n, Measurable (T n)) ∧ (∀ n, Measurable (X n)) ∧ Measurable Y ∧
      (∀ n, Measurable (fun ω => scaleFromObservation (X n ω))) ∧
      (∀ n, Measure.map
        (fun ω => ((T n ω, recoveredTreeScale (X n ω)), X n ω))
        (volume : Measure unitInterval) =
        Measure.map scaledTreeJointObservation
          (P n : Measure (BGW.PlaneTree × Ioi (0 : ℝ)))) ∧
      (∀ n, Measure.map (T n) (volume : Measure unitInterval) =
        Measure.map Prod.fst (P n : Measure (BGW.PlaneTree × Ioi (0 : ℝ)))) ∧
      Measure.map Y (volume : Measure unitInterval) = (Q : Measure (D (1 : ℝ) ℝ)) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval),
        (∀ n, 0 < scaleFromObservation (X n ω) ∧
          (X n ω).1 = stepPath (T n ω).increments (scaleFromObservation (X n ω)) ∧
          (X n ω).2 = (BGW.PlaneTree.treeHeight (T n ω) : ℝ) /
            scaleFromObservation (X n ω)) ∧
        Tendsto (fun n => X n ω) atTop (𝓝 (treeLimitObservation (Y ω))) ∧
        Tendsto (fun n => (X n ω).1) atTop (𝓝 (Y ω)) ∧
        Tendsto (fun n => (X n ω).2) atTop (𝓝 0)) := by
  let J : ℕ → ProbabilityMeasure (BGW.PlaneTree × TreeObservation) := fun n =>
    (P n).map (fun z => (z.1, scaledTreeObservation z))
  have hpair : Measurable (fun z : BGW.PlaneTree × Ioi (0 : ℝ) =>
      (z.1, scaledTreeObservation z)) :=
    measurable_fst.prodMk (measurable_treeObservation_maps.1)
  have hmarg (n : ℕ) : (J n).map Prod.snd = (P n).map scaledTreeObservation := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.snd (Measure.map (fun z => (z.1, scaledTreeObservation z))
      (P n : Measure (BGW.PlaneTree × Ioi (0 : ℝ)))) =
        Measure.map scaledTreeObservation (P n : Measure (BGW.PlaneTree × Ioi (0 : ℝ)))
    rw [Measure.map_map measurable_snd hpair]
    rfl
  have hJ : Tendsto (fun n => (J n).map Prod.snd) atTop
      (𝓝 (Q.map treeLimitObservation)) := by
    simpa only [hmarg] using h
  obtain ⟨T, X, W, hT, hX, hW, hLaw, hWlaw, hconv⟩ :=
    exists_tendsto_ae_joint_lift J (Q.map treeLimitObservation) hJ
  let Y : unitInterval → D (1 : ℝ) ℝ := fun ω => (W ω).1
  have hY : Measurable Y := measurable_fst.comp hW
  have hzeroW : ∀ᵐ ω ∂(volume : Measure unitInterval), (W ω).2 = 0 := by
    apply ae_of_ae_map hW.aemeasurable (p := fun z : TreeObservation => z.2 = 0)
    rw [hWlaw]
    apply (ae_map_iff measurable_treeObservation_maps.2.2.2.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mpr
    exact Eventually.of_forall fun x => rfl
  have hYlaw : Measure.map Y volume = (Q : Measure (D (1 : ℝ) ℝ)) := by
    calc
      Measure.map Y volume = Measure.map Prod.fst (Measure.map W volume) := by
        rw [Measure.map_map measurable_fst hW]
        rfl
      _ = Measure.map Prod.fst (Measure.map treeLimitObservation (Q : Measure (D 1 ℝ))) := by
        rw [hWlaw]
        rfl
      _ = (Q : Measure (D 1 ℝ)) := by
        rw [Measure.map_map measurable_fst measurable_treeObservation_maps.2.2.2]
        exact Measure.map_id
  let q : BGW.PlaneTree × TreeObservation →
      (BGW.PlaneTree × Ioi (0 : ℝ)) × TreeObservation :=
    fun z => ((z.1, recoveredTreeScale z.2), z.2)
  have hq : Measurable q :=
    (measurable_fst.prodMk (measurable_recoveredTreeScale.comp measurable_snd)).prodMk
      measurable_snd
  have hqpair : q ∘ (fun z : BGW.PlaneTree × Ioi (0 : ℝ) =>
      (z.1, scaledTreeObservation z)) = scaledTreeJointObservation := by
    funext z
    change ((z.1, recoveredTreeScale (scaledTreeObservation z)), scaledTreeObservation z) =
      (z, scaledTreeObservation z)
    rw [show recoveredTreeScale (scaledTreeObservation z) = z.2 from
      Subtype.ext (scaleFromObservation_scaledTree z.1 z.2).2.2]
  have houtLaw (n : ℕ) : Measure.map
      (fun ω => ((T n ω, recoveredTreeScale (X n ω)), X n ω)) volume =
      Measure.map scaledTreeJointObservation (P n : Measure (BGW.PlaneTree × Ioi (0 : ℝ))) := by
    calc
      Measure.map (fun ω => ((T n ω, recoveredTreeScale (X n ω)), X n ω)) volume =
          Measure.map q (Measure.map (fun ω => (T n ω, X n ω)) volume) := by
        rw [Measure.map_map hq ((hT n).prodMk (hX n))]
        rfl
      _ = Measure.map q (J n : Measure (BGW.PlaneTree × TreeObservation)) := by rw [hLaw n]
      _ = Measure.map q (Measure.map (fun z : BGW.PlaneTree × Ioi (0 : ℝ) =>
          (z.1, scaledTreeObservation z)) (P n : Measure (BGW.PlaneTree × Ioi (0 : ℝ)))) := rfl
      _ = Measure.map scaledTreeJointObservation
          (P n : Measure (BGW.PlaneTree × Ioi (0 : ℝ))) := by
        rw [← hqpair, Measure.map_map hq hpair]
  have hTreeLaw (n : ℕ) : Measure.map (T n) volume =
      Measure.map Prod.fst (P n : Measure (BGW.PlaneTree × Ioi (0 : ℝ))) := by
    calc
      Measure.map (T n) volume = Measure.map Prod.fst
          (Measure.map (fun ω => (T n ω, X n ω)) volume) := by
        rw [Measure.map_map measurable_fst ((hT n).prodMk (hX n))]
        rfl
      _ = Measure.map Prod.fst (J n : Measure (BGW.PlaneTree × TreeObservation)) := by
        rw [hLaw n]
      _ = Measure.map Prod.fst (Measure.map (fun z : BGW.PlaneTree × Ioi (0 : ℝ) =>
          (z.1, scaledTreeObservation z)) (P n : Measure (BGW.PlaneTree × Ioi (0 : ℝ)))) := rfl
      _ = Measure.map Prod.fst (P n : Measure (BGW.PlaneTree × Ioi (0 : ℝ))) := by
        rw [Measure.map_map measurable_fst hpair]
        rfl
  have hobsRec : Measurable (fun z : BGW.PlaneTree × TreeObservation =>
      scaledTreeObservation (z.1, recoveredTreeScale z.2)) :=
    measurable_treeObservation_maps.1.comp
      (measurable_fst.prodMk (measurable_recoveredTreeScale.comp measurable_snd))
  have hrelJ (n : ℕ) : ∀ᵐ z ∂(J n : Measure (BGW.PlaneTree × TreeObservation)),
      z.2 = scaledTreeObservation (z.1, recoveredTreeScale z.2) := by
    apply (ae_map_iff hpair.aemeasurable
      (measurableSet_eq_fun measurable_snd hobsRec)).mpr
    filter_upwards with z
    rw [show recoveredTreeScale (scaledTreeObservation z) = z.2 from
      Subtype.ext (scaleFromObservation_scaledTree z.1 z.2).2.2]
  have hrel (n : ℕ) : ∀ᵐ ω ∂(volume : Measure unitInterval),
      X n ω = scaledTreeObservation (T n ω, recoveredTreeScale (X n ω)) := by
    apply ae_of_ae_map ((hT n).prodMk (hX n)).aemeasurable
      (p := fun z : BGW.PlaneTree × TreeObservation =>
        z.2 = scaledTreeObservation (z.1, recoveredTreeScale z.2))
    rw [hLaw n]
    exact hrelJ n
  have hconvLimit : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => X n ω) atTop (𝓝 (treeLimitObservation (Y ω))) := by
    filter_upwards [hconv, hzeroW] with ω hconvω hzeroω
    change Tendsto (fun n => X n ω) atTop (𝓝 ((W ω).1, 0))
    simpa only [← hzeroω, Prod.mk.eta] using hconvω
  refine ⟨T, X, Y, hT, hX, hY, fun n => measurable_treeObservation_maps.2.1.comp (hX n),
    houtLaw, hTreeLaw, hYlaw, ?_⟩
  filter_upwards [ae_all_iff.mpr hrel, hconvLimit, hconv, hzeroW] with ω hrelω hlim hbase hzero
  refine ⟨?_, hlim, continuous_fst.continuousAt.tendsto.comp hbase, ?_⟩
  · intro n
    have hn := hrelω n
    refine ⟨scaleFromObservation_pos _, ?_, ?_⟩
    · exact congrArg Prod.fst hn
    · exact congrArg Prod.snd hn
  · have hsnd := continuous_snd.continuousAt.tendsto.comp hbase
    simpa only [hzero, Function.comp_def] using hsnd



/-- Named deterministic-scale specialization retained alongside the random-scale
interface. The two observation identities and full-sequence convergence hold
simultaneously a.s., and the tree/observation joint law is preserved for every n. -/
theorem exists_tendsto_ae_tree_lift
    (P : ℕ → ProbabilityMeasure BGW.PlaneTree) (b : ℕ → Ioi (0 : ℝ))
    (Q : ProbabilityMeasure (D (1 : ℝ) ℝ))
    (h : Tendsto (fun n => (P n).map (fun τ => scaledTreeObservation (τ, b n)))
      atTop (𝓝 (Q.map treeLimitObservation))) :
    ∃ (T : ℕ → unitInterval → BGW.PlaneTree)
      (X : ℕ → unitInterval → TreeObservation) (Y : unitInterval → D (1 : ℝ) ℝ),
      (∀ n, Measurable (T n)) ∧ (∀ n, Measurable (X n)) ∧ Measurable Y ∧
      (∀ n, Measure.map (fun ω => (T n ω, X n ω)) (volume : Measure unitInterval) =
        Measure.map (fun τ => (τ, scaledTreeObservation (τ, b n)))
          (P n : Measure BGW.PlaneTree)) ∧
      Measure.map Y (volume : Measure unitInterval) = (Q : Measure (D (1 : ℝ) ℝ)) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval),
        (∀ n, (X n ω).1 = stepPath (T n ω).increments (b n) ∧
          (X n ω).2 = (BGW.PlaneTree.treeHeight (T n ω) : ℝ) / (b n : ℝ)) ∧
        Tendsto (fun n => X n ω) atTop (𝓝 (treeLimitObservation (Y ω)))) := by
  have hg (n : ℕ) : Measurable (fun τ => scaledTreeObservation (τ, b n)) :=
    measurable_treeObservation_maps.1.comp (measurable_id.prodMk measurable_const)
  obtain ⟨T, X, W, hT, hX, hW, hLaw, hWlaw, hconv⟩ :=
    exists_tendsto_ae_observed_lift P (fun n τ => scaledTreeObservation (τ, b n)) hg
      (Q.map treeLimitObservation) h
  let Y : unitInterval → D (1 : ℝ) ℝ := fun ω => (W ω).1
  have hY : Measurable Y := measurable_fst.comp hW
  have hzeroW : ∀ᵐ ω ∂(volume : Measure unitInterval), (W ω).2 = 0 := by
    apply ae_of_ae_map hW.aemeasurable (p := fun z : TreeObservation => z.2 = 0)
    rw [hWlaw]
    apply (ae_map_iff measurable_treeObservation_maps.2.2.2.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mpr
    exact Eventually.of_forall fun x => rfl
  have hYlaw : Measure.map Y volume = (Q : Measure (D (1 : ℝ) ℝ)) := by
    calc
      Measure.map Y volume = Measure.map Prod.fst (Measure.map W volume) := by
        rw [Measure.map_map measurable_fst hW]
        rfl
      _ = Measure.map Prod.fst (Measure.map treeLimitObservation (Q : Measure (D 1 ℝ))) := by
        rw [hWlaw]
        rfl
      _ = (Q : Measure (D 1 ℝ)) := by
        rw [Measure.map_map measurable_fst measurable_treeObservation_maps.2.2.2]
        exact Measure.map_id
  refine ⟨T, X, Y, hT, hX, hY, hLaw, hYlaw, ?_⟩
  filter_upwards [hconv, hzeroW] with ω hconvω hzeroω
  refine ⟨fun n => ⟨congrArg Prod.fst (hconvω.1 n),
    congrArg Prod.snd (hconvω.1 n)⟩, ?_⟩
  change Tendsto (fun n => X n ω) atTop (𝓝 ((W ω).1, 0))
  simpa only [← hzeroω, Prod.mk.eta] using hconvω.2



end BGW.Probability

