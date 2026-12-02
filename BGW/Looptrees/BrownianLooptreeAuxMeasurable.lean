/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.CodingRealTree
public import BGW.ContinuumTrees.Gluing
import BGW.ContinuumTrees.CodingStability
import Mathlib.Topology.UniformSpace.Dini

/-!
# Finite-prefix approximation on the full space of coding functions and labels
-/

public section

open Set Filter Topology Metric GromovHausdorff MeasureTheory
open scoped Classical ENNReal NNReal Topology

namespace BGW.Looptrees.BrownianLooptreeGluing

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure

universe u

private theorem exists_common_coupling {S : Type*} {X Y : Type u} [Nonempty S]
    [MetricSpace X] [MetricSpace Y] (p : S → X) (q : S → Y)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (ε : ℝ) (hε : 0 < ε)
    (h : ∀ x y, |dist (p x) (p y) - dist (q x) (q y)| ≤ 2 * ε) :
    ∃ C : GHPCoupling X Y, hausdorffDist (range C.left) (range C.right) ≤ ε ∧
      ∀ s, dist (C.left (p s)) (C.right (q s)) = ε := by
  let m : MetricSpace (X ⊕ Y) := Metric.glueMetricApprox p q ε hε h
  let C : GHPCoupling X Y :=
    ⟨X ⊕ Y, m, Sum.inl, Sum.inr,
      Isometry.of_dist_eq fun _ _ => rfl, Isometry.of_dist_eq fun _ _ => rfl⟩
  refine ⟨C, ?_, fun s => Metric.glueDist_glued_points p q ε s⟩
  apply hausdorffDist_le_of_mem_dist hε.le
  · rintro _ ⟨x, rfl⟩
    obtain ⟨s, rfl⟩ := hp x
    exact ⟨C.right (q s), mem_range_self _, (Metric.glueDist_glued_points p q ε s).le⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨s, rfl⟩ := hq y
    exact ⟨C.left (p s), mem_range_self _, by
      rw [dist_comm]
      exact (Metric.glueDist_glued_points p q ε s).le⟩

private theorem tendsto_glu_prefix {X : Type*} [MetricSpace X] [CompactSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) :
    Tendsto (fun k : ℕ => toGHSpace (Glu h4 hseg x (k + 1 : ℕ∞)))
      atTop (𝓝 (toGHSpace (Glu h4 hseg x ⊤))) := by
  let p (k : ℕ) := gluProj h4 hseg x (k + 1 : ℕ∞)
  let q := gluProj h4 hseg x ⊤
  have hL (N : ℕ∞) : LipschitzWith 1 (gluProj h4 hseg x N) :=
    IdentificationQuotient.lipschitzWith_proj _ _
  have hmono (u v : X) : Antitone (fun k => dist (p k u) (p k v)) := by
    intro i j hij
    apply IdentificationQuotient.dist_proj_map_le id LipschitzWith.id
    intro a
    have hcast : (i + 1 : ℕ∞) ≤ (j + 1 : ℕ∞) := by exact_mod_cast Nat.succ_le_succ hij
    exact Or.inl ⟨⟨a.1, a.2.trans_le hcast⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hlower (u v : X) (k : ℕ) : dist (q u) (q v) ≤ dist (p k u) (p k v) := by
    apply IdentificationQuotient.dist_proj_map_le id LipschitzWith.id
    intro a
    exact Or.inl ⟨⟨a.1, a.2.trans_le le_top⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hp (u v : X) : Tendsto (fun k => dist (p k u) (p k v)) atTop
      (𝓝 (dist (q u) (q v))) := by
    let f (z : X) := ⨅ k : ℕ, dist (p k z) (p k v)
    have hf (z : X) : Tendsto (fun k => dist (p k z) (p k v)) atTop (𝓝 (f z)) :=
      tendsto_atTop_ciInf (hmono z v) ⟨0, fun _ ⟨_, he⟩ => he ▸ dist_nonneg⟩
    have hLip : LipschitzWith 1 f := by
      apply LipschitzWith.mk_one
      intro a b
      apply le_of_tendsto ((hf a).dist (hf b))
      exact Eventually.of_forall fun k => by
        rw [Real.dist_eq]
        exact (abs_dist_sub_le _ _ _).trans ((hL _).dist_le_mul a b |>.trans_eq (one_mul _))
    have hpair (i : GluIndex ⊤) :
        dist (f (gluLeft x ⊤ i)) (f (gluRight h4 hseg x ⊤ i)) = 0 := by
      apply tendsto_nhds_unique
        ((hf (gluLeft x ⊤ i)).dist (hf (gluRight h4 hseg x ⊤ i)))
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (i.1 + 1)] with k hk
      have hi : (i.1 + 1 : ℕ∞) < (k + 1 : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le hk
      rw [show p k (gluLeft x ⊤ i) = p k (gluRight h4 hseg x ⊤ i) from
        gluProj_label_eq h4 hseg x ⟨i.1, hi⟩, dist_self]
    have hmin := IdentificationQuotient.le_dist_proj (gluLeft x ⊤) (gluRight h4 hseg x ⊤)
      f hLip hpair u v
    have hv : f v = 0 := by simp [f]
    have hnonneg : 0 ≤ f u := ge_of_tendsto (hf u) (Eventually.of_forall fun _ => dist_nonneg)
    rw [hv, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hmin
    have hEq := le_antisymm hmin (ge_of_tendsto (hf u) (Eventually.of_forall (hlower u v)))
    change f u = dist (q u) (q v) at hEq
    exact hEq ▸ hf u
  have hunif := Antitone.tendstoUniformly_of_forall_tendsto (α := X × X)
    (F := fun k z => dist (p k z.1) (p k z.2))
    (f := fun z => dist (q z.1) (q z.2))
    (fun _ => ((hL _).continuous.comp continuous_fst).dist
      ((hL _).continuous.comp continuous_snd))
    (fun i j hij z => hmono z.1 z.2 hij)
    (((hL _).continuous.comp continuous_fst).dist ((hL _).continuous.comp continuous_snd))
    (fun z => hp z.1 z.2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / 2) hε'] with k hk
  have hsurj (N : ℕ∞) : Function.Surjective (gluProj h4 hseg x N) :=
    IdentificationQuotient.proj_surjective _ _
  let : Nonempty X := ⟨x 0⟩
  obtain ⟨C, hC, _⟩ := exists_common_coupling (p k) q (hsurj _) (hsurj _) (ε / 2) hε'
    (fun u v => by
      have h := hk (u, v)
      rw [dist_comm, Real.dist_eq] at h
      exact h.le.trans (by linarith only [hε]))
  exact ((ghDist_le_hausdorffDist C.left_isometry C.right_isometry).trans hC).trans_lt
    (by linarith)

/-- The finite-prefix observation on the space of continuous codes and all label sequences. -/
noncomputable def codedGluPrefixGH (k : ℕ)
    (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) : GHSpace :=
  toGHSpace (Glu (Coding.fourPoint z.1) (fun a b => (Coding.isRealTree z.1 a b).1)
    (fun i => Coding.projection z.1 (z.2 i)) (k + 1 : ℕ∞))

/-- Finite-prefix gluing is continuous in the code and the prefix labels. -/
theorem continuous_codedGluPrefixGH (k : ℕ) : Continuous (codedGluPrefixGH k) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  let ε := δ / (768 * ((k : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hnorm : ∀ᶠ w in 𝓝 z, ‖w.1 - z.1‖ < ε / 2 := by
    have hc : ContinuousAt (Prod.fst : C(unitInterval, ℝ) × (ℕ → unitInterval) →
        C(unitInterval, ℝ)) z := continuous_fst.continuousAt
    have hh := hc.eventually (Metric.ball_mem_nhds z.1 (show 0 < ε / 2 by positivity))
    exact hh.mono fun w hw => by simpa only [mem_ball, dist_eq_norm] using hw
  have hmark : ∀ᶠ w in 𝓝 z, ∀ i : Fin (k + 1),
      dist (Coding.projection z.1 (w.2 i)) (Coding.projection z.1 (z.2 i)) < ε := by
    apply eventually_all.mpr
    intro i
    have hcont : Continuous (fun w : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
        Coding.projection z.1 (w.2 i)) :=
      (Coding.continuous_projection z.1).comp ((continuous_apply (i : ℕ)).comp continuous_snd)
    exact hcont.continuousAt.tendsto (Metric.ball_mem_nhds _ hε)
  filter_upwards [hnorm, hmark] with w hw hwm
  obtain ⟨C, hC, hCE⟩ := exists_common_coupling
    (Coding.projection w.1) (Coding.projection z.1)
    (Coding.projection_surjective w.1) (Coding.projection_surjective z.1) ε hε
    (fun s t => (Coding.abs_codingDist_sub_le_norm _ _ s t).trans (by linarith))
  let x := fun i : ℕ => Coding.projection w.1 (w.2 i)
  let y := fun i : ℕ => Coding.projection z.1 (z.2 i)
  have hcost : markedCouplingCost k C x y ≤ 2 * ε := by
    apply (markedCouplingCost_le_iff k C x y).2
    refine ⟨hC.trans (by linarith), fun i => ?_⟩
    apply (dist_triangle _ (C.right (Coding.projection z.1 (w.2 i))) _).trans
    rw [hCE, C.right_isometry.dist_eq]
    linarith [hwm i]
  apply (ghDist_glu_le_of_coupling k C (Coding.fourPoint w.1)
    (fun a b => (Coding.isRealTree w.1 a b).1) (Coding.fourPoint z.1)
    (fun a b => (Coding.isRealTree z.1 a b).1) x y).trans_lt
  refine (mul_le_mul_of_nonneg_left hcost (by positivity)).trans_lt ?_
  have heq : 192 * ((k : ℝ) + 1) * (2 * ε) = δ / 2 := by
    dsimp [ε]
    field_simp
    ring
  rw [heq]
  linarith

/-- The finite-prefix observations converge for every choice of the coding times. -/
theorem tendsto_codedGluPrefixGH (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) :
    Tendsto (fun k => codedGluPrefixGH k z) atTop
      (𝓝 (toGHSpace (Glu (Coding.fourPoint z.1) (fun a b => (Coding.isRealTree z.1 a b).1)
        (fun i => Coding.projection z.1 (z.2 i)) ⊤))) :=
  tendsto_glu_prefix _ _ _

/-- Density of a sequence of coding times is a measurable event. -/
theorem measurableSet_denseCodingTimes :
    MeasurableSet {u : ℕ → unitInterval | DenseRange u} := by
  let T := TopologicalSpace.countableBasis unitInterval
  have : Countable T := (TopologicalSpace.countable_countableBasis _).to_subtype
  have heq : {u : ℕ → unitInterval | DenseRange u} =
      ⋂ s : T, ⋃ i : ℕ,
        (fun u : ℕ → unitInterval => u i) ⁻¹' (s : Set unitInterval) := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage]
    change Dense (range u) ↔ _
    rw [(TopologicalSpace.isBasis_countableBasis _).dense_iff]
    constructor
    · intro hu s
      obtain ⟨_, hs, i, rfl⟩ :=
        hu s s.2 (TopologicalSpace.nonempty_of_mem_countableBasis s.2)
      exact ⟨i, hs⟩
    · intro hu s hs _
      obtain ⟨i, hi⟩ := hu ⟨s, hs⟩
      exact ⟨u i, hi, mem_range_self i⟩
  rw [heq]
  exact MeasurableSet.iInter fun s => MeasurableSet.iUnion fun i =>
    (measurable_pi_apply i) (TopologicalSpace.isOpen_of_mem_countableBasis s.2).measurableSet

/-- Projected density for every continuous code implies density of the times themselves,
by using the code that represents the unit interval isometrically. -/
theorem ae_denseCodingTimes (P : Measure (ℕ → unitInterval))
    (h : ∀ e : C(unitInterval, ℝ), ∀ᵐ u ∂P,
      DenseRange (fun i => Coding.projection e (u i))) :
    ∀ᵐ u ∂P, DenseRange u := by
  let e : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hle (s t : unitInterval) (hst : s ≤ t) :
      dist (Coding.projection e s) (Coding.projection e t) = dist s t := by
    have hm : Coding.intervalMin e s t = (s : ℝ) := by
      apply le_antisymm (Coding.intervalMin_le_left e s t)
      apply Coding.le_intervalMin
      intro r hr
      rw [uIcc_of_le hst] at hr
      exact hr.1
    rw [Coding.dist_projection, Coding.codingDist, hm]
    change (s : ℝ) + (t : ℝ) - 2 * (s : ℝ) = |(s : ℝ) - (t : ℝ)|
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))]
    ring
  have hiso : Isometry (Coding.projection e) := Isometry.of_dist_eq fun s t => by
    rcases le_total s t with h | h
    · exact hle s t h
    · rw [dist_comm s t, dist_comm (Coding.projection e s)]
      exact hle t s h
  let E : unitInterval ≃ᵢ Coding.Space e :=
    ⟨Equiv.ofBijective (Coding.projection e) ⟨hiso.injective, Coding.projection_surjective e⟩,
      hiso⟩
  filter_upwards [h e] with u hu
  have heq : (E.symm ∘ fun i => Coding.projection e (u i)) = u :=
    funext fun i => E.symm_apply_apply (u i)
  rw [← heq]
  exact E.symm.surjective.denseRange.comp hu E.symm.isometry.continuous

end BGW.Looptrees.BrownianLooptreeGluing
