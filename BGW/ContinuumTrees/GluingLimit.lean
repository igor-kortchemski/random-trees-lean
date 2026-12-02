/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.DiscreteGluing
public import BGW.ContinuumTrees.ContourDensity
public import BGW.ContinuumTrees.CodingRealTree
public import BGW.MetricMeasure.ScaledGHDist
import all BGW.ContinuumTrees.GluingLimitAuxRealization

/-!
# Infinite gluing limits

Finite marked Gromov--Hausdorff approximations and dense labels give convergence of infinite
metric identifications. Finite graph trees admit isometric half-net realizations in compact real
trees.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical

namespace BGW.ContinuumTrees.RealTree

open BGW.MetricMeasure

universe u

/-- Two finite prefix net radii differ by at most twice any actual marked coupling cost. -/
theorem abs_netRadius_sub_netRadius_le {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] (k : ℕ) (C : GHPCoupling X Y)
    (x : ℕ → X) (y : ℕ → Y) :
    |netRadius (fun j : Fin (k + 1) => x j) - netRadius (fun j : Fin (k + 1) => y j)| ≤
      2 * markedCouplingCost k C x y := by
  let C' : GHPCoupling Y X :=
    { ambient := C.ambient
      metric := C.metric
      left := C.right
      right := C.left
      left_isometry := C.right_isometry
      right_isometry := C.left_isometry }
  have h₁ := netRadius_le_of_coupling k C x y
  have h₂ := netRadius_le_of_coupling k C' y x
  have hcost : markedCouplingCost k C' y x = markedCouplingCost k C x y := by
    simp [C', markedCouplingCost, hausdorffDist_comm, dist_comm]
  rw [hcost] at h₂
  rw [abs_le]
  constructor <;> linarith

/-- Marked GH convergence to one fixed labelled compactum gives convergence of prefix radii.
-/
theorem tendsto_netRadius_of_markedGHDist {E : ℕ → Type u} {Y : Type u}
    [∀ n, MetricSpace (E n)] [∀ n, CompactSpace (E n)] [MetricSpace Y] [CompactSpace Y]
    (k : ℕ) (x : ∀ n, ℕ → E n) (y : ℕ → Y)
    (h : Tendsto (fun n => markedGHDist k (x n) y) atTop (𝓝 0)) :
    Tendsto (fun n => netRadius (fun j : Fin (k + 1) => x n j)) atTop
      (𝓝 (netRadius (fun j : Fin (k + 1) => y j))) := by
  obtain ⟨C, hC⟩ := (tendsto_markedGHDist_iff_exists_coupling k x (fun _ => y)).mp h
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun n => (abs_netRadius_sub_netRadius_le k (C n) (x n) y).trans_eq' (Real.dist_eq _ _))
  simpa only [mul_zero] using hC.const_mul (2 : ℝ)

/-- Every nonempty finite graph tree has a compact real-tree realization whose vertex embedding
is isometric and whose embedded vertices form a `1/2`-net. The binders `_h4` and `_hseg` supply
its four-point and segment real-tree witnesses. They are intentionally not explicitly referenced
in the proof; their types are retained unchanged as part of the realization interface. -/
theorem exists_isometric_halfNet_realization {V : Type u} [Finite V]
    (G : SimpleGraph V) (hG : G.IsTree) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : CompactSpace X)
      (_h4 : FourPoint X) (_hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (ι : V → X),
      letI := hG.connected.metricSpace
      Isometry ι ∧ ∀ z : X, ∃ v : V, dist z (ι v) ≤ 1 / 2 := by
  exact FiniteTreeGluingRealization.exists_halfNet_realization G hG

/-- An isometric real-tree embedding sends the discrete preceding-span attachment to the
continuum attachment for the embedded labels. -/
theorem isometry_discreteAttachment {V X : Type*} [MetricSpace X]
    {G : SimpleGraph V} (hG : G.IsTree) (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (ι : V → X)
    (hι : letI := hG.connected.metricSpace
      Isometry ι)
    (x : ℕ → V) (i : ℕ) :
    ι (discreteAttachment G x i) = attachmentPoint h4 hseg (ι ∘ x) i := by
  exact FiniteTreeGluingRealization.isometry_discreteAttachment_aux hG h4 hseg ι hι x i

/-- The isometric realization descended to the two metric identification quotients. -/
noncomputable def discreteGluRealization {V X : Type*} [MetricSpace X]
    {G : SimpleGraph V} (hG : G.IsTree) (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (ι : V → X)
    (hι : letI := hG.connected.metricSpace
      Isometry ι)
    (x : ℕ → V) (N : ℕ∞) : DiscreteGlu hG x N → Glu h4 hseg (ι ∘ x) N :=
  Quotient.lift (fun u => gluProj h4 hseg (ι ∘ x) N (ι u)) (by
    intro u v huv
    induction huv with
    | rel u v h =>
        obtain ⟨i, rfl, rfl⟩ := h
        exact (gluProj_label_eq h4 hseg (ι ∘ x) i).trans
          (congrArg (gluProj h4 hseg (ι ∘ x) N)
            (isometry_discreteAttachment hG h4 hseg ι hι x i.1).symm)
    | refl u => rfl
    | symm u v _ h => exact h.symm
    | trans u v w _ _ huv hvw => exact huv.trans hvw)

/-- The quotient realization commutes with the graph-vertex and continuum projections. -/
@[simp] theorem discreteGluRealization_proj {V X : Type*} [MetricSpace X]
    {G : SimpleGraph V} (hG : G.IsTree) (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (ι : V → X)
    (hι : letI := hG.connected.metricSpace
      Isometry ι)
    (x : ℕ → V) (N : ℕ∞) (u : V) :
    discreteGluRealization hG h4 hseg ι hι x N (discreteGluProj hG x N u) =
      gluProj h4 hseg (ι ∘ x) N (ι u) := by
  rfl

/-- The descended realization preserves simplified glued-graph distance. -/
theorem isometry_discreteGluRealization {V X : Type u} [MetricSpace X]
    {G : SimpleGraph V} (hG : G.IsTree) (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (ι : V → X)
    (hι : letI := hG.connected.metricSpace
      Isometry ι)
    (x : ℕ → V) (N : ℕ∞) :
    Isometry (discreteGluRealization hG h4 hseg ι hι x N) := by
  let _ := hG.connected.metricSpace
  apply Isometry.of_dist_eq
  intro a b
  obtain ⟨u, rfl⟩ := discreteGluProj_surjective hG x N a
  obtain ⟨v, rfl⟩ := discreteGluProj_surjective hG x N b
  simp only [discreteGluRealization_proj]
  rw [dist_discreteGlu_eq_chain hG x N u v,
    ← IdentificationQuotient.dist_proj]
  change dist (IdentificationQuotient.proj (gluLeft (ι ∘ x) N)
    (gluRight h4 hseg (ι ∘ x) N) (ι u))
      (IdentificationQuotient.proj (gluLeft (ι ∘ x) N)
        (gluRight h4 hseg (ι ∘ x) N) (ι v)) = _
  exact FiniteTreeGluingRealization.dist_proj_of_isometry ι hι (gluLeft x N)
    (fun i : GluIndex N => discreteAttachment G x i.1) (gluLeft (ι ∘ x) N)
    (gluRight h4 hseg (ι ∘ x) N) (fun _ => rfl)
    (fun i => isometry_discreteAttachment hG h4 hseg ι hι x i.1) u v

/-- Discrete gluing and its unit-edge continuum realization differ by at most `1/2` in GH
distance. Scaling by `1 / sqrt n` therefore gives the required `1 / (2 * sqrt n)` error. -/
theorem ghDist_discreteGlu_glu_le_half {V X : Type u} [Finite V]
    [MetricSpace X] [CompactSpace X] {G : SimpleGraph V} (hG : G.IsTree)
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (ι : V → X) (hι : letI := hG.connected.metricSpace
      Isometry ι) (x : ℕ → V) (N : ℕ∞)
    (hnet : ∀ z : X, ∃ v : V, dist z (ι v) ≤ 1 / 2) :
    GromovHausdorff.ghDist (DiscreteGlu hG x N) (Glu h4 hseg (ι ∘ x) N) ≤ 1 / 2 := by
  apply (GromovHausdorff.ghDist_le_hausdorffDist
    (isometry_discreteGluRealization hG h4 hseg ι hι x N)
    (Isometry.of_dist_eq fun _ _ => rfl)).trans
  apply hausdorffDist_le_of_mem_dist (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · rintro _ ⟨a, rfl⟩
    obtain ⟨u, rfl⟩ := discreteGluProj_surjective hG x N a
    refine ⟨discreteGluRealization hG h4 hseg ι hι x N
      (discreteGluProj hG x N u), ⟨discreteGluRealization hG h4 hseg ι hι x N
        (discreteGluProj hG x N u), rfl⟩, ?_⟩
    simp
  · intro z _
    obtain ⟨w, rfl⟩ := IdentificationQuotient.proj_surjective _ _ z
    obtain ⟨v, hv⟩ := hnet w
    refine ⟨discreteGluRealization hG h4 hseg ι hι x N
      (discreteGluProj hG x N v),
      ⟨discreteGluProj hG x N v, rfl⟩, ?_⟩
    change dist (gluProj h4 hseg (ι ∘ x) N w)
      (gluProj h4 hseg (ι ∘ x) N (ι v)) ≤ 1 / 2
    exact (IdentificationQuotient.dist_proj_le _ _ _ _).trans hv

/-- An isometric `1/2`-net realization has marked vertex-inclusion error at most `1/2`. -/
theorem markedGHDist_vertices_le_half {V X : Type u} [Finite V] [MetricSpace X]
    [CompactSpace X] {G : SimpleGraph V} (hG : G.IsTree) (ι : V → X)
    (hι : letI := hG.connected.metricSpace
      Isometry ι)
    (hnet : ∀ z : X, ∃ v : V, dist z (ι v) ≤ 1 / 2) (k : ℕ) (x : ℕ → V) :
    letI := hG.connected.metricSpace
    markedGHDist k x (ι ∘ x) ≤ 1 / 2 := by
  let _ := hG.connected.metricSpace
  let C : GHPCoupling V X :=
    { ambient := X
      metric := inferInstance
      left := ι
      right := id
      left_isometry := hι
      right_isometry := Isometry.of_dist_eq fun _ _ => rfl }
  apply (markedGHDist_le k C x (ι ∘ x)).trans
  apply (markedCouplingCost_le_iff k C x (ι ∘ x)).2
  constructor
  · apply hausdorffDist_le_of_mem_dist (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · rintro _ ⟨v, rfl⟩
      exact ⟨ι v, ⟨ι v, rfl⟩, by simp [C]⟩
    · rintro z ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hnet v
      exact ⟨ι w, ⟨w, rfl⟩, hw⟩
  · intro i
    simp [C]

/-- Positive scaling scales the marked vertex-inclusion half-net error. -/
theorem markedGHDist_scaled_vertices_le_half {V X : Type u} [Finite V] [MetricSpace X]
    [CompactSpace X] {G : SimpleGraph V} (hG : G.IsTree) (ι : V → X)
    (hι : letI := hG.connected.metricSpace
      Isometry ι)
    (hnet : ∀ z : X, ∃ v : V, dist z (ι v) ≤ 1 / 2)
    (c : Set.Ioi (0 : ℝ)) (k : ℕ) (x : ℕ → V) :
    letI := hG.connected.metricSpace
    markedGHDist k
      (fun i => BGW.MetricMeasure.ScaledMetric.toScaled c (x i))
      (fun i => BGW.MetricMeasure.ScaledMetric.toScaled c (ι (x i))) ≤ (c : ℝ) / 2 := by
  let _ := hG.connected.metricSpace
  let C : GHPCoupling (BGW.MetricMeasure.ScaledMetric c V)
      (BGW.MetricMeasure.ScaledMetric c X) :=
    { ambient := BGW.MetricMeasure.ScaledMetric c X
      metric := inferInstance
      left := fun v => BGW.MetricMeasure.ScaledMetric.toScaled c (ι
        (BGW.MetricMeasure.ScaledMetric.ofScaled c v))
      right := id
      left_isometry := Isometry.of_dist_eq fun u v => by
        change (c : ℝ) * dist (ι (BGW.MetricMeasure.ScaledMetric.ofScaled c u))
          (ι (BGW.MetricMeasure.ScaledMetric.ofScaled c v)) = _
        rw [hι.dist_eq]
        rfl
      right_isometry := Isometry.of_dist_eq fun _ _ => rfl }
  apply (markedGHDist_le k C _ _).trans
  apply (markedCouplingCost_le_iff k C _ _).2
  constructor
  · apply hausdorffDist_le_of_mem_dist (div_nonneg c.property.le (by norm_num))
    · rintro _ ⟨v, rfl⟩
      exact ⟨C.left v, ⟨C.left v, rfl⟩, by
        rw [dist_self]
        exact div_nonneg c.property.le (by norm_num)⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hnet (BGW.MetricMeasure.ScaledMetric.ofScaled c v)
      refine ⟨BGW.MetricMeasure.ScaledMetric.toScaled c (ι w),
        ⟨BGW.MetricMeasure.ScaledMetric.toScaled c w, rfl⟩, ?_⟩
      change (c : ℝ) * dist (BGW.MetricMeasure.ScaledMetric.ofScaled c v) (ι w) ≤
        (c : ℝ) / 2
      exact (mul_le_mul_of_nonneg_left hw c.property.le).trans_eq (by ring)
  · intro i
    change (c : ℝ) * dist (ι (x i)) (ι (x i)) ≤ (c : ℝ) / 2
    simp only [dist_self, mul_zero]
    exact div_nonneg c.property.le (by norm_num)


private theorem tendsto_netRadius_of_dense {X : Type u} [MetricSpace X] [CompactSpace X]
    (x : ℕ → X) (hx : DenseRange x) :
    Tendsto (fun k : ℕ => netRadius (fun j : Fin (k + 1) => x j)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcover : (Set.univ : Set X) ⊆ ⋃ n, Metric.ball (x n) (ε / 2) := by
    intro u _
    obtain ⟨n, hn⟩ := hx.exists_dist_lt u (by linarith : 0 < ε / 2)
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun n => Metric.ball (x n) (ε / 2)) (fun _ => isOpen_ball) hcover
  refine ⟨t.sup id + 1, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (netRadius_nonneg _)]
  have hle : netRadius (fun j : Fin (k + 1) => x j) ≤ ε / 2 := by
    apply csInf_le ⟨0, fun r hr => hr.1.le⟩
    refine ⟨by linarith, fun u => ?_⟩
    have hu := ht (Set.mem_univ u)
    simp only [Set.mem_iUnion] at hu
    obtain ⟨n, hn⟩ := hu
    obtain ⟨hnt, hun⟩ := hn
    refine ⟨⟨n, ?_⟩, hun⟩
    have hnk : n ≤ k := (Finset.le_sup (f := id) hnt).trans
      (Nat.succ_le_iff.mp hk).le
    omega
  linarith

/-- Fixed-prefix marked convergence and dense limit labels imply convergence of the infinitely
glued compacta, with cutoffs eventually containing every finite prefix. -/
theorem tendsto_ghDist_glu_of_pointed_of_dense {E : ℕ → Type u} {Y : Type u}
    [∀ n, MetricSpace (E n)] [∀ n, CompactSpace (E n)] [MetricSpace Y] [CompactSpace Y]
    (h4E : ∀ n, FourPoint (E n)) (hsegE : ∀ n (a b : E n), ∃ γ, IsSegment a b γ)
    (h4Y : FourPoint Y) (hsegY : ∀ a b : Y, ∃ γ, IsSegment a b γ)
    (x : ∀ n, ℕ → E n) (y : ℕ → Y) (N : ℕ → ℕ∞)
    (hN : ∀ k : ℕ, ∀ᶠ n in atTop, (k + 1 : ℕ∞) ≤ N n)
    (hpoint : ∀ k : ℕ, Tendsto (fun n => markedGHDist k (x n) y) atTop (𝓝 0))
    (hy : DenseRange y) :
    Tendsto (fun n => GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (N n))
      (Glu h4Y hsegY y ⊤)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hyRadius := tendsto_netRadius_of_dense y hy
  have hprefix (k : ℕ) := tendsto_ghDist_glu_of_markedGHDist k h4E hsegE
    (fun _ => h4Y) (fun _ => hsegY) x (fun _ => y) (hpoint k)
  have hxRadius (k : ℕ) := tendsto_netRadius_of_markedGHDist k x y (hpoint k)
  have hsource (k : ℕ) := (hxRadius k).const_mul (2 : ℝ)
  have heps : 0 < ε / 3 := by positivity
  obtain ⟨k, hk, hkRadius⟩ := ((tendsto_ghDist_glu_prefix h4Y hsegY y hy).eventually
    (gt_mem_nhds heps)).and (hyRadius.eventually
      (gt_mem_nhds (show 0 < ε / 12 by positivity))) |>.exists
  have hklt : GromovHausdorff.ghDist (Glu h4Y hsegY y (k + 1 : ℕ∞))
      (Glu h4Y hsegY y ⊤) < ε / 3 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hk
  have hkRadius' : netRadius (fun j : Fin (k + 1) => y j) < ε / 12 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (netRadius_nonneg _)] using hkRadius
  filter_upwards [hN k, (hsource k).eventually
    (Metric.ball_mem_nhds _ (show 0 < ε / 6 by positivity)),
    (hprefix k).eventually (gt_mem_nhds heps)] with n hn hsn hpn
  have hsn' : 2 * netRadius (fun j : Fin (k + 1) => x n j) < ε / 3 := by
    have hclose := hsn
    rw [Real.dist_eq] at hclose
    have habs := abs_lt.mp hclose
    linarith
  have hse : GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (k + 1 : ℕ∞))
      (Glu (h4E n) (hsegE n) (x n) (N n)) < ε / 3 :=
    (ghDist_glu_prefix_le (h4E n) (hsegE n) (x n) hn).trans_lt hsn' 
  have hpe : GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (k + 1 : ℕ∞))
      (Glu h4Y hsegY y (k + 1 : ℕ∞)) < ε / 3 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hpn
  have hse' : GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (N n))
      (Glu (h4E n) (hsegE n) (x n) (k + 1 : ℕ∞)) < ε / 3 := by
    simpa only [GromovHausdorff.ghDist, dist_comm] using hse
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ GromovHausdorff.ghDist
    (Glu (h4E n) (hsegE n) (x n) (N n)) (Glu h4Y hsegY y ⊤) from dist_nonneg)]
  have htriN : GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (N n))
      (Glu h4Y hsegY y ⊤) ≤
      GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (N n))
        (Glu (h4E n) (hsegE n) (x n) (k + 1 : ℕ∞)) +
      GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (k + 1 : ℕ∞))
        (Glu h4Y hsegY y ⊤) := dist_triangle _ _ _
  have htriE : GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (k + 1 : ℕ∞))
      (Glu h4Y hsegY y ⊤) ≤
      GromovHausdorff.ghDist (Glu (h4E n) (hsegE n) (x n) (k + 1 : ℕ∞))
        (Glu h4Y hsegY y (k + 1 : ℕ∞)) +
      GromovHausdorff.ghDist (Glu h4Y hsegY y (k + 1 : ℕ∞))
        (Glu h4Y hsegY y ⊤) := dist_triangle _ _ _
  linarith

/-- Almost-sure infinite-gluing convergence from a countable family of fixed-prefix events. No
measurable coupling selection is required. -/
theorem tendsto_ghDist_glu_ae_of_pointed_of_dense
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Ω → ℕ → Type u} {Y : Ω → Type u}
    [∀ ω n, MetricSpace (E ω n)] [∀ ω n, CompactSpace (E ω n)]
    [∀ ω, MetricSpace (Y ω)] [∀ ω, CompactSpace (Y ω)]
    (h4E : ∀ ω n, FourPoint (E ω n))
    (hsegE : ∀ ω n (a b : E ω n), ∃ γ, IsSegment a b γ)
    (h4Y : ∀ ω, FourPoint (Y ω)) (hsegY : ∀ ω (a b : Y ω), ∃ γ, IsSegment a b γ)
    (x : ∀ ω n, ℕ → E ω n) (y : ∀ ω, ℕ → Y ω) (N : Ω → ℕ → ℕ∞)
    (hN : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop, (k + 1 : ℕ∞) ≤ N ω n)
    (hpoint : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      Tendsto (fun n => markedGHDist k (x ω n) (y ω)) atTop (𝓝 0))
    (hy : ∀ᵐ ω ∂μ, DenseRange (y ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => GromovHausdorff.ghDist
      (Glu (h4E ω n) (hsegE ω n) (x ω n) (N ω n))
      (Glu (h4Y ω) (hsegY ω) (y ω) ⊤)) atTop (𝓝 0) := by
  filter_upwards [hN, ae_all_iff.2 hpoint, hy] with ω hNω hpointω hyω
  exact tendsto_ghDist_glu_of_pointed_of_dense (h4E ω) (hsegE ω) (h4Y ω)
    (hsegY ω) (x ω) (y ω) (N ω) hNω hpointω hyω

end BGW.ContinuumTrees.RealTree
