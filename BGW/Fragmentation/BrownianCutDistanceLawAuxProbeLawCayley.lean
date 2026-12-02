/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxBrownianProbe
import BGW.Fragmentation.BrownianCutDistanceLawAuxBridge
import BGW.ContinuumTrees.GluingLimit
import BGW.Fragmentation.FiniteCutsAux

/-!
# The exponential clock calculation for Cayley arc probes
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory SimpleGraph
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- A finite family of probe arcs survives when each pair is connected at its indicated
left-limit horizon. Deterministic times have zero clock atoms. -/
private def cayleyProbeArcsSurvive {n m q : ℕ} (hn : 0 < n) (x : CayleyMarkedInput n m)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) : Prop :=
  ∀ l, (cayleyCutGraph x.1 (fun f => x.2.2 (.inl f.val)) (tests l).2.2).Reachable
    (cayleyRootedMarks hn x (tests l).1) (cayleyRootedMarks hn x (tests l).2.1)

private noncomputable def probePath {n : ℕ} (tree : LabelledTree n) (a b : Fin n) :
    tree.1.Path a b :=
  ⟨(tree.2.existsUnique_path a b).exists.choose,
    (tree.2.existsUnique_path a b).exists.choose_spec⟩

private noncomputable def clockThreshold {n m q : ℕ} (tree : LabelledTree n)
    (a : Fin (m + 1) → Fin n) (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0)
    (l : CayleyClockLabel n) : ℝ≥0 := by
  classical
  exact Finset.univ.sup fun j =>
    if ∃ e ∈ (probePath tree (a (tests j).1) (a (tests j).2.1)).val.edges,
        l = Sum.inl e then (tests j).2.2 else 0

private theorem clockThreshold_le_iff {n m q : ℕ} (tree : LabelledTree n)
    (a : Fin (m + 1) → Fin n) (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0)
    (l : CayleyClockLabel n) (t : ℝ≥0) :
    clockThreshold tree a tests l ≤ t ↔
      ∀ j, (∃ e ∈ (probePath tree (a (tests j).1) (a (tests j).2.1)).val.edges,
        l = Sum.inl e) → (tests j).2.2 ≤ t := by
  classical
  unfold clockThreshold
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]
  apply forall_congr' fun j => ?_
  split_ifs with h
  · simp only [h, true_implies]
  · simp only [h, false_implies, zero_le]

private theorem cayleyProbeArcsSurvive_iff_threshold {n m q : ℕ} (hn : 0 < n)
    (tree : LabelledTree n) (marks : Fin m → Fin n)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0)
    (τ : CayleyClockLabel n → ℝ) :
    cayleyProbeArcsSurvive hn (tree, marks, τ) tests ↔
      ∀ l, clockThreshold tree (cayleyRootedMarks hn (tree, marks, fun _ => 0)) tests l ≤
        (τ l).toNNReal := by
  let a := cayleyRootedMarks hn (tree, marks, fun _ => 0)
  let c (e : tree.1.edgeSet) := τ (.inl e.val)
  have he (j : Fin q) :
      (cayleyCutGraph tree c (tests j).2.2).Reachable (a (tests j).1) (a (tests j).2.1) ↔
      ∀ e ∈ (probePath tree (a (tests j).1) (a (tests j).2.1)).val.edges,
        (tests j).2.2 ≤ (τ (.inl e)).toNNReal := by
    let G := cayleyCutGraph tree c (tests j).2.2
    let p := probePath tree (a (tests j).1) (a (tests j).2.1)
    have hle : G ≤ tree.1 := tree.1.deleteEdges_le _
    change G.Reachable _ _ ↔ _
    rw [BrownianCutDistanceLaw.reachable_iff_edges tree.2.isAcyclic hle p]
    exact forall_congr' fun e => forall_congr' fun he =>
      cayleyCutGraph_edgeSet_iff tree c (tests j).2.2 ⟨e, p.val.edges_subset_edgeSet he⟩
  change (∀ j, (cayleyCutGraph tree c (tests j).2.2).Reachable
      (a (tests j).1) (a (tests j).2.1)) ↔ _
  simp only [he, clockThreshold_le_iff]
  constructor
  · intro h l j he
    obtain ⟨e, hep, rfl⟩ := he
    exact h j e hep
  · intro h j e hep
    exact h (Sum.inl e) j ⟨e, hep, rfl⟩

private theorem measureReal_clockThreshold {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (b : CayleyClockLabel n → ℝ≥0) :
    (cayleyClockSourceLaw n lam).real {τ | ∀ l, b l ≤ (τ l).toNNReal} =
      Real.exp (-(lam * ∑ l, (b l : ℝ))) := by
  classical
  let ρ := expMeasure lam
  let hρ : ∀ _ : CayleyClockLabel n, IsProbabilityMeasure ρ :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_expMeasure hlam
  let _ : NullSingletonClass ρ := by
    unfold ρ expMeasure gammaMeasure
    infer_instance
  let μ := cayleyClockSourceLaw n lam
  have ha (l : CayleyClockLabel n) : ∀ᵐ τ ∂μ, 0 < τ l ∧ τ l ≠ (b l : ℝ) := by
    let F (τ : CayleyClockLabel n → ℝ) := τ l
    refine ae_of_ae_map (μ := μ) (p := fun x => 0 < x ∧ x ≠ (b l : ℝ))
      (show Measurable F from measurable_pi_apply l).aemeasurable ?_
    rw [show μ.map F = ρ from (measurePreserving_eval (fun _ => ρ) l).map_eq]
    have hpos : ∀ᵐ x ∂ρ, 0 < x :=
      (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr
        (by simpa using expMeasure_Ioi_of_nonneg hlam (le_refl 0))
    have hne : ∀ᵐ x ∂ρ, x ≠ (b l : ℝ) := by
      rw [ae_iff]
      simp
    exact hpos.and hne
  have hb : {τ | ∀ l, b l ≤ (τ l).toNNReal} =ᵐ[μ] univ.pi (fun l => Ioi (b l : ℝ)) := by
    filter_upwards [ae_all_iff.mpr ha] with c hc
    apply propext
    simp only [mem_univ_pi, mem_Ioi]
    apply forall_congr' fun l => ?_
    rw [Real.le_toNNReal_iff_coe_le (hc l).1.le]
    exact ⟨fun h => lt_of_le_of_ne h (Ne.symm (hc l).2), le_of_lt⟩
  rw [measureReal_congr hb]
  change ((Measure.pi (fun _ : CayleyClockLabel n => ρ)).real _) = _
  rw [measureReal_def, Measure.pi_pi]
  unfold ρ
  simp_rw [expMeasure_Ioi_of_nonneg hlam (NNReal.coe_nonneg _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ENNReal.toReal_ofReal (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)), ← Real.exp_sum]
  rw [Finset.sum_neg_distrib, Finset.mul_sum]

private theorem cayleyProbeArcsSurvive_clockThreshold {n m q : ℕ} (hn : 0 < n)
    (tree : LabelledTree n) (marks : Fin m → Fin n)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    (cayleyClockSourceLaw n (1 / Real.sqrt n)).real
      {τ | cayleyProbeArcsSurvive hn (tree, marks, τ) tests} =
    Real.exp (-((1 / Real.sqrt n) *
      ∑ l, (clockThreshold tree
        (cayleyRootedMarks hn (tree, marks, fun _ => 0)) tests l : ℝ))) := by
  have he : {τ | cayleyProbeArcsSurvive hn (tree, marks, τ) tests} =
      {τ | ∀ l, clockThreshold tree (cayleyRootedMarks hn (tree, marks, fun _ => 0)) tests l ≤
        (τ l).toNNReal} := Set.ext (cayleyProbeArcsSurvive_iff_threshold hn tree marks tests)
  rw [he]
  exact measureReal_clockThreshold (by positivity) _

section EdgeGeometry

variable {V X : Type*} [MetricSpace X] {G : SimpleGraph V}
  (hG : G.IsTree) (h4 : FourPoint X) (f : V → X) {d : ℝ} (hd : 0 < d)
  (hf : ∀ a b, dist (f a) (f b) = d * (G.dist a b : ℝ))

include hG hf in
private theorem dist_edge_add {a b j : V} (hab : G.Adj a b) :
    dist (f j) (f a) = dist (f j) (f b) + d ∨
      dist (f j) (f b) = dist (f j) (f a) + d := by
  rcases hG.dist_eq_dist_add_one_of_adj j hab with h | h
  · left
    simp [hf, h, mul_add]
  · right
    simp [hf, h, mul_add]

include h4 hf in
private theorem dist_of_edge_near_left {a b j : V} {z : X} (hab : G.Adj a b)
    (hz : z ∈ RealTree.segment (f a) (f b))
    (hj : dist (f j) (f b) = dist (f j) (f a) + d) :
    dist (f j) z = dist (f j) (f a) + dist (f a) z := by
  have he : dist (f a) (f b) = d := by
    rw [hf, SimpleGraph.dist_eq_one_iff_adj.mpr hab]
    simp
  have hc : Metric.gromovProduct (f a) (f b) (f j) = 0 := by
    rw [Metric.gromovProduct_eq, he, dist_comm (f a) (f j), dist_comm (f b) (f j), hj]
    ring
  have hh := FiniteCuts.dist_of_mem_segment h4 (y := f j) hz
  rw [hc, min_eq_right dist_nonneg, mul_zero, sub_zero, dist_comm z,
    dist_comm (f a) (f j)] at hh
  linarith

include hG h4 hd hf in
private theorem edgeInterior_hit_iff {a b i j : V} {z : X} (hab : G.Adj a b)
    (p : G.Path i j) (hz : z ∈ RealTree.openSegment (f a) (f b)) :
    z ∈ RealTree.segment (f i) (f j) ↔ s(a, b) ∈ p.val.edges := by
  have he : dist (f a) (f b) = d := by
    rw [hf, SimpleGraph.dist_eq_one_iff_adj.mpr hab]
    simp
  obtain ⟨hz, hza, hzb⟩ := mem_openSegment_iff.mp hz
  have hza' : 0 < dist (f a) z := dist_pos.mpr (Ne.symm hza)
  have hzb' : 0 < dist (f b) z := dist_pos.mpr (Ne.symm hzb)
  have hadd := mem_segment_iff.mp hz
  rw [dist_comm z (f b), he] at hadd
  have hzg : z ∈ RealTree.segment (f b) (f a) := by rwa [segment_comm]
  have hpaths := BrownianCutDistanceLaw.mem_pathEdges_iff hG p.val p.property (u := a) (v := b)
  rw [hpaths, and_iff_right hab, mem_segment_iff, dist_comm z (f j)]
  have scale_eq (x : V) :
      G.dist i x + G.dist x j = G.dist i j ↔
        dist (f i) (f x) + dist (f j) (f x) = dist (f i) (f j) := by
    rw [dist_comm (f j) (f x), hf, hf, hf, ← mul_add, mul_right_inj' hd.ne']
    exact_mod_cast Iff.rfl
  rw [scale_eq a, scale_eq b]
  have htA := dist_triangle (f i) (f a) (f j)
  have htB := dist_triangle (f i) (f b) (f j)
  rw [dist_comm (f a) (f j)] at htA
  rw [dist_comm (f b) (f j)] at htB
  rcases dist_edge_add hG f hf hab (j := i) with hi | hi <;>
    rcases dist_edge_add hG f hf hab (j := j) with hj | hj
  · rw [dist_of_edge_near_left h4 f hf hab.symm hzg hi,
      dist_of_edge_near_left h4 f hf hab.symm hzg hj]
    constructor <;> intro H
    · linarith
    · linarith [H.2]
  · rw [dist_of_edge_near_left h4 f hf hab.symm hzg hi,
      dist_of_edge_near_left h4 f hf hab hz hj]
    constructor
    · intro H
      constructor <;> linarith
    · intro H
      linarith [H.1]
  · rw [dist_of_edge_near_left h4 f hf hab hz hi,
      dist_of_edge_near_left h4 f hf hab.symm hzg hj]
    constructor
    · intro H
      constructor <;> linarith
    · intro H
      linarith [H.1]
  · rw [dist_of_edge_near_left h4 f hf hab hz hi,
      dist_of_edge_near_left h4 f hf hab hz hj]
    constructor <;> intro H
    · linarith
    · linarith [H.1]

include hG hd hf in
private theorem edgeInterior_not_vertex {a b i : V} {z : X} (hab : G.Adj a b)
    (hz : z ∈ RealTree.openSegment (f a) (f b)) : z ≠ f i := by
  intro hi
  obtain ⟨hseg, ha, hb⟩ := mem_openSegment_iff.mp hz
  rw [hi, mem_segment_iff, hf, hf, hf, SimpleGraph.dist_eq_one_iff_adj.mpr hab,
    Nat.cast_one, mul_one, ← mul_add] at hseg
  have hsum : G.dist a i + G.dist i b = 1 := by
    have hh : d * ((G.dist a i : ℝ) + (G.dist i b : ℝ)) = d * 1 := by
      simpa only [mul_one] using hseg
    exact_mod_cast (mul_right_inj' hd.ne').mp hh
  have han : G.dist a i ≠ 0 := by
    intro h
    exact ha (hi.trans (congrArg f (hG.connected.dist_eq_zero_iff.mp h).symm))
  have hbn : G.dist i b ≠ 0 := by
    intro h
    exact hb (hi.trans (congrArg f (hG.connected.dist_eq_zero_iff.mp h)))
  omega

include hG hf in
private theorem dist_path_vertex {a b : V} (p : G.Path a b) {j : ℕ}
    (hj : j ≤ p.val.length) :
    dist (f a) (f (p.val.getVert j)) = d * (j : ℝ) ∧
      dist (f (p.val.getVert j)) (f b) = d * ((p.val.length - j : ℕ) : ℝ) := by
  constructor
  · rw [hf, ← BrownianCutDistanceLaw.path_length_eq_dist hG (p.val.take j) (p.property.take j),
      Walk.take_length, min_eq_left hj]
  · rw [hf, ← BrownianCutDistanceLaw.path_length_eq_dist hG (p.val.drop j) (p.property.drop j),
      Walk.drop_length]

include hG h4 hf in
private theorem path_vertex_on_geodesic {a b : V} (p : G.Path a b)
    {γ : ℝ → X} (hγ : IsSegment (f a) (f b) γ) {j : ℕ} (hj : j ≤ p.val.length) :
    γ (d * (j : ℝ)) = f (p.val.getVert j) := by
  obtain ⟨hleft, hright⟩ := dist_path_vertex hG f hf p hj
  rw [← hleft]
  apply eq_of_dist_add_dist h4 hγ
  rw [hleft, hright, hf, ← BrownianCutDistanceLaw.path_length_eq_dist hG p.val p.property, ← mul_add]
  congr 1
  exact_mod_cast Nat.add_sub_of_le hj

private def edgeAt {a b : V} (p : G.Path a b) (j : Fin p.val.length) : Sym2 V :=
  s(p.val.getVert j.val, p.val.getVert (j.val + 1))

private theorem edgeAt_mem {a b : V} (p : G.Path a b) (j : Fin p.val.length) :
    edgeAt p j ∈ p.val.edges :=
  (Walk.mk_mem_edges_iff_exists p.val).mpr ⟨j.val, j.isLt, rfl⟩

private theorem edgeAt_exists {a b : V} (p : G.Path a b) {e : Sym2 V}
    (he : e ∈ p.val.edges) :
    ∃ j : Fin p.val.length, edgeAt p j = e := by
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨j, hj, he⟩ := (Walk.mk_mem_edges_iff_exists p.val).mp he
    exact ⟨⟨j, hj⟩, he⟩

private theorem edgeAt_injective {a b : V} (p : G.Path a b) :
    Function.Injective (edgeAt p) := by
  intro i j h
  apply Fin.ext
  have hi : i.val < p.val.edges.length := by simpa only [Walk.length_edges] using i.isLt
  have hj : j.val < p.val.edges.length := by simpa only [Walk.length_edges] using j.isLt
  have he : p.val.edges[i.val] = p.val.edges[j.val] := by
    rw [Walk.getElem_edges hi, Walk.getElem_edges hj]
    exact h
  exact p.property.isTrail.edges_nodup.getElem_inj_iff.mp he

include hG h4 hd hf in
private theorem interior_edgeAt {a b : V} (p : G.Path a b)
    {γ : ℝ → X} (hγ : IsSegment (f a) (f b) γ) (j : Fin p.val.length) {u : ℝ}
    (hu : d * (j.val : ℝ) < u ∧ u < d * ((j.val : ℝ) + 1)) :
    γ u ∈ RealTree.openSegment (f (p.val.getVert j.val)) (f (p.val.getVert (j.val + 1))) := by
  have hj₁ : j.val ≤ p.val.length := j.isLt.le
  have hj₂ : j.val + 1 ≤ p.val.length := j.isLt
  have hlen : dist (f a) (f b) = d * (p.val.length : ℝ) := by
    rw [hf, BrownianCutDistanceLaw.path_length_eq_dist hG p.val p.property]
  have h₁ : d * (j.val : ℝ) ∈ Icc 0 (dist (f a) (f b)) := by
    rw [hlen]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (by exact_mod_cast hj₁) hd.le⟩
  have h₂ : d * ((j.val : ℝ) + 1) ∈ Icc 0 (dist (f a) (f b)) := by
    rw [hlen]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (by exact_mod_cast hj₂) hd.le⟩
  have hmid : u ∈ Icc 0 (dist (f a) (f b)) :=
    ⟨h₁.1.trans hu.1.le, hu.2.le.trans h₂.2⟩
  have hleft := hγ.2.2 _ h₁ _ hmid
  have hright := hγ.2.2 _ hmid _ h₂
  rw [path_vertex_on_geodesic hG h4 f hf p hγ hj₁, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
    at hleft
  have hrw : γ (d * ((j.val : ℝ) + 1)) = f (p.val.getVert (j.val + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using path_vertex_on_geodesic hG h4 f hf p hγ hj₂
  rw [hrw, abs_of_nonpos (sub_nonpos.mpr hu.2.le)] at hright
  apply mem_openSegment_iff.mpr
  refine ⟨mem_segment_iff.mpr ?_, ?_, ?_⟩
  · rw [hleft, hright, hf, SimpleGraph.dist_eq_one_iff_adj.mpr (p.val.adj_getVert_succ j.isLt)]
    push_cast
    ring
  · exact Ne.symm (dist_pos.mp (by linarith))
  · exact dist_pos.mp (by linarith)

end EdgeGeometry

private theorem scaled_tree_realization {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {d : ℝ} (hd : 0 < d) :
    ∃ (X : Type) (_ : MetricSpace X) (h4 : FourPoint X)
      (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (f : V → X),
      (∀ a b, dist (f a) (f b) = d * (G.dist a b : ℝ)) ∧
        ∀ (x : ℕ → V) (r : ℕ), f (discreteAttachment G x r) =
          spanProjection h4 hseg (fun i : Fin (r + 1) => f (x i.val)) (f (x (r + 1))) := by
  obtain ⟨X, hX, _, h₄, hsegments, f, hf, _⟩ :=
    exists_isometric_halfNet_realization G hG
  let c : Ioi (0 : ℝ) := ⟨d, hd⟩
  let Y := ScaledMetric c X
  let S := ScaledMetric.toScaled c (X := X)
  let U := ScaledMetric.ofScaled c (X := X)
  have hdS (a b : Y) : dist a b = d * dist (U a) (U b) := rfl
  have h₄' : FourPoint Y := by
    intro a b x y
    simpa only [hdS, ← mul_add, ← mul_max_of_nonneg _ _ hd.le] using
      mul_le_mul_of_nonneg_left (h₄ (U a) (U b) (U x) (U y)) hd.le
  have hseg' : ∀ a b : Y, ∃ γ, IsSegment a b γ := by
    intro a b
    obtain ⟨γ, hγ⟩ := hsegments (U a) (U b)
    refine ⟨fun u => S (γ (u / d)), ?_, ?_, ?_⟩
    · simp [S, U, hγ.1]
    · have he : dist a b / d = dist (U a) (U b) := by
        rw [hdS, mul_comm, mul_div_cancel_right₀ _ hd.ne']
      simp only [he, hγ.2.1, S, U, ScaledMetric.toScaled_ofScaled]
    · intro u hu v hv
      have hh (t : ℝ) (ht : t ∈ Icc 0 (dist a b)) : t / d ∈ Icc 0 (dist (U a) (U b)) := by
        refine ⟨div_nonneg ht.1 hd.le, (div_le_iff₀ hd).mpr ?_⟩
        rw [mul_comm, ← hdS]
        exact ht.2
      change d * dist (γ (u / d)) (γ (v / d)) = _
      rw [hγ.2.2 _ (hh u hu) _ (hh v hv), ← sub_div, abs_div, abs_of_pos hd,
        mul_comm, div_mul_cancel₀ _ hd.ne']
  refine ⟨Y, inferInstance, h₄', hseg', S ∘ f, ?_, ?_⟩
  · intro a b
    let _ := hG.connected.metricSpace
    exact congrArg (fun r : ℝ => d * r) (hf.dist_eq a b)
  · intro x r
    let y : Fin (r + 1) → X := fun i => f (x i.val)
    let w := f (x (r + 1))
    let p := f (discreteAttachment G x r)
    have hp : p = spanProjection h₄ hsegments y w := by
      exact isometry_discreteAttachment hG h₄ hsegments f hf x r
    have hs (z : Y) : z ∈ span (S ∘ y) ↔ U z ∈ span y := by
      simp only [span, mem_iUnion]
      apply exists_congr fun i => exists_congr fun j => ?_
      simp only [mem_segment_iff, hdS, Function.comp_apply, S, U,
        ScaledMetric.ofScaled_toScaled, ← mul_add, mul_right_inj' hd.ne']
    change S p = spanProjection h₄' hseg' (S ∘ y) (S w)
    apply eq_spanProjection h₄' hseg' _ _ _
    · apply (hs _).mpr
      change p ∈ span y
      rw [hp]
      exact spanProjection_mem h₄ hsegments y w
    · intro z hz
      have hz' := (hs z).mp hz
      have hh := dist_spanProjection_le h₄ hsegments y w hz'
      rw [← hp] at hh
      change d * dist w p ≤ d * dist w (U z)
      exact mul_le_mul_of_nonneg_left hh hd.le

/-- Length–time measure of the union of the tested arc strips. For each stick, the offset
interval is clipped to its strict interior. Equal offsets contribute zero length, whether
their common projection belongs to the arc or the arc misses the stick. The volume formula
is total on raw real matrices. -/
private theorem le_clockThreshold_iff {n m q : ℕ} (tree : LabelledTree n)
    (a : Fin (m + 1) → Fin n) (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0)
    (e : Sym2 (Fin n)) (t : ℝ) (ht : 0 < t) :
    t ≤ (clockThreshold tree a tests (.inl e) : ℝ) ↔
      ∃ l, e ∈ (probePath tree (a (tests l).1) (a (tests l).2.1)).val.edges ∧
        t ≤ ((tests l).2.2 : ℝ) := by
  classical
  unfold clockThreshold
  rw [← Real.coe_toNNReal t ht.le, NNReal.coe_le_coe]
  have hpos : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  simp only [Sum.inl.injEq]
  rw [← not_lt, Finset.sup_lt_iff hpos, not_forall]
  simp only [Finset.mem_univ, true_implies, not_lt]
  apply exists_congr fun l => ?_
  have hmatch : (∃ e' ∈ (probePath tree (a (tests l).1) (a (tests l).2.1)).val.edges,
      e = e') ↔ e ∈ (probePath tree (a (tests l).1) (a (tests l).2.1)).val.edges :=
    ⟨fun ⟨_, h, he⟩ => he ▸ h, fun h => ⟨e, h, rfl⟩⟩
  split_ifs with h
  · simp only [hmatch.mp h, true_and, NNReal.coe_le_coe]
  · simp only [hpos.not_ge]
    exact ⟨False.elim, fun h' => h (hmatch.mpr h'.1)⟩

private theorem rawStickVolume_eq_threshold_sum {n m q : ℕ} (tree : LabelledTree n)
    (a : Fin (m + 1) → Fin n) (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0)
    {X : Type} [MetricSpace X] (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (f : Fin n → X) {d : ℝ} (hd : 0 < d)
    (hf : ∀ u v, dist (f u) (f v) = d * (tree.1.dist u v : ℝ))
    (r : Fin m) (b : Fin n)
    (hb : f b = spanProjection h4 hseg (prefixSample (f ∘ a) r) (f (a r.succ))) :
    let D := distanceMatrix (m + 1) (f ∘ a)
    let p := probePath tree (a r.succ) b
    volume.real (⋃ l : Fin q,
      Ioc (0 : ℝ) (tests l).2.2 ×ˢ
        {u | 0 < u ∧ u < stickLength D r ∧
          ¬ FiniteCuts.RawAvoidsCut D r u (tests l).1 (tests l).2.1}) =
      ∑ j : Fin p.val.length, d * (clockThreshold tree a tests (.inl (edgeAt p j)) : ℝ) := by
  classical
  let y := f ∘ a
  let D := distanceMatrix (m + 1) y
  let p := probePath tree (a r.succ) b
  change f b = spanProjection h4 hseg (prefixSample y r) (y r.succ) at hb
  let B (j : Fin p.val.length) := clockThreshold tree a tests (.inl (edgeAt p j))
  obtain ⟨γ, hγ⟩ := hseg (f (a r.succ)) (f b)
  have hlen : stickLength D r = d * (p.val.length : ℝ) := by
    rw [← FiniteCuts.dist_projection_newSample h4 hseg y r, ← hb, dist_comm (f b),
      show y r.succ = f (a r.succ) from rfl, hf, BrownianCutDistanceLaw.path_length_eq_dist tree.2 p.val p.property]
  let R (j : Fin p.val.length) :=
    Ioc (0 : ℝ) (B j : ℝ) ×ˢ Ioo (d * (j.val : ℝ)) (d * ((j.val : ℝ) + 1))
  have hcut (u : ℝ) (hu : 0 < u ∧ u < stickLength D r) (l : Fin q) :
      ¬FiniteCuts.RawAvoidsCut D r u (tests l).1 (tests l).2.1 ↔
        γ u ∈ RealTree.segment (y (tests l).1) (y (tests l).2.1) := by
    let c : FiniteCuts.StickCut D r := ⟨u, hu.1, hu.2⟩
    have hc := FiniteCuts.cutPoint_mem_segment h4 hseg y c
    rw [← hb, segment_comm] at hc
    have hh := FiniteCuts.dist_newSample_cutPoint h4 hseg y c
    have he : γ u = FiniteCuts.cutPoint h4 hseg y c := by
      change dist (f (a r.succ)) (FiniteCuts.cutPoint h4 hseg y c) = u at hh
      rw [← hh]
      exact eq_of_dist_add_dist h4 hγ (mem_segment_iff.mp hc)
    rw [he]
    change ¬FiniteCuts.AvoidsCut c (tests l).1 (tests l).2.1 ↔ _
    exact (not_congr (FiniteCuts.avoidsCut_iff_not_mem_segment h4 hseg y c _ _)).trans (not_not)
  have hgrid : ∀ᵐ u : ℝ, ∀ j : ℕ, u ≠ d * (j : ℝ) := by
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    simp
  have hgrid₂ : ∀ᵐ z : ℝ × ℝ, ∀ j : ℕ, z.2 ≠ d * (j : ℝ) := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hgrid
  have hAE :
      (⋃ l : Fin q, Ioc (0 : ℝ) (tests l).2.2 ×ˢ
        {u | 0 < u ∧ u < stickLength D r ∧
          ¬ FiniteCuts.RawAvoidsCut D r u (tests l).1 (tests l).2.1})
      =ᵐ[(volume : Measure (ℝ × ℝ))] ⋃ j, R j := by
    filter_upwards [hgrid₂] with z hne
    obtain ⟨t, u⟩ := z
    apply propext
    simp only [mem_iUnion]
    constructor
    · rintro ⟨l, hl⟩
      rcases hl with ⟨ht, hu, hul, hcutl⟩
      let k := ⌊u / d⌋₊
      have hk₁ : (k : ℝ) ≤ u / d := Nat.floor_le (div_nonneg hu.le hd.le)
      have hk₂ : u / d < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hleft : d * (k : ℝ) < u :=
        lt_of_le_of_ne (by rw [mul_comm]; exact (le_div_iff₀ hd).mp hk₁) (Ne.symm (hne k))
      have hright : u < d * ((k : ℝ) + 1) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hd).mp hk₂
      have hk : k < p.val.length := by
        rw [hlen] at hul
        exact_mod_cast (lt_of_mul_lt_mul_left (hleft.trans hul) hd.le)
      let j : Fin p.val.length := ⟨k, hk⟩
      have hz := interior_edgeAt tree.2 h4 f hd hf p hγ j ⟨hleft, hright⟩
      have hp := (edgeInterior_hit_iff tree.2 h4 f hd hf (p.val.adj_getVert_succ hk)
        (probePath tree (a (tests l).1) (a (tests l).2.1)) hz).mp
        ((hcut u ⟨hu, hul⟩ l).mp hcutl)
      exact ⟨j, ⟨ht.1, (le_clockThreshold_iff tree a tests _ t ht.1).mpr ⟨l, hp, ht.2⟩⟩,
        hleft, hright⟩
    · rintro ⟨j, hj⟩
      obtain ⟨l, hp, ht⟩ := (le_clockThreshold_iff tree a tests _ t hj.1.1).mp hj.1.2
      have hu : 0 < u ∧ u < stickLength D r := by
        rw [hlen]
        exact ⟨(by positivity : 0 ≤ d * (j.val : ℝ)).trans_lt hj.2.1,
          hj.2.2.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt) hd.le)⟩
      have hz := interior_edgeAt tree.2 h4 f hd hf p hγ j hj.2
      have ha := (edgeInterior_hit_iff tree.2 h4 f hd hf (p.val.adj_getVert_succ j.isLt)
        (probePath tree (a (tests l).1) (a (tests l).2.1)) hz).mpr hp
      exact ⟨l, ⟨hj.1.1, ht⟩, hu.1, hu.2, (hcut u hu l).mpr ha⟩
  have hdis : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      linarith [hi.2.2, hj.2.1, mul_le_mul_of_nonneg_left h' hd.le]
    · have h' : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
      linarith [hj.2.2, hi.2.1, mul_le_mul_of_nonneg_left h' hd.le]
  have hfinite (j : Fin p.val.length) : volume (R j) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  change volume.real (⋃ l : Fin q, Ioc (0 : ℝ) (tests l).2.2 ×ˢ
    {u | 0 < u ∧ u < stickLength D r ∧
      ¬ FiniteCuts.RawAvoidsCut D r u (tests l).1 (tests l).2.1}) =
    ∑ j : Fin p.val.length, d * (B j : ℝ)
  rw [measureReal_congr hAE, measureReal_iUnion_fintype hdis
    (fun _ => measurableSet_Ioc.prod measurableSet_Ioo) hfinite]
  apply Finset.sum_congr rfl
  intro j _
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioc, Real.volume_Ioo, sub_zero, show d * ((j.val : ℝ) + 1) -
      d * (j.val : ℝ) = d by ring, ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (NNReal.coe_nonneg (B j)), ENNReal.toReal_ofReal hd.le, mul_comm]

private theorem jointCutExposure_eq_clockThreshold {n m q : ℕ} (tree : LabelledTree n)
    (a : Fin (m + 1) → Fin n) (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0)
    {d : ℝ} (hd : 0 < d) :
    cutArcExposure (fun i j => d * (tree.1.dist (a i) (a j) : ℝ)) tests =
      d * ∑ l, (clockThreshold tree a tests l : ℝ) := by
  classical
  obtain ⟨X, _, h4, hseg, f, hf, ha⟩ := scaled_tree_realization tree.2 hd
  let z (i : ℕ) := a (if hi : i < m + 1 then ⟨i, hi⟩ else 0)
  have hz (i : Fin (m + 1)) : z i.val = a i := by
    unfold z
    rw [dite_eq_left i.isLt]
  let x := f ∘ z
  let y := f ∘ a
  let D := distanceMatrix (m + 1) y
  let b (r : Fin m) := discreteAttachment tree.1 z r.val
  let p (r : Fin m) := probePath tree (a r.succ) (b r)
  have hb (r : Fin m) : f (b r) =
      spanProjection h4 hseg (prefixSample y r) (y r.succ) := by
    have H := ha z r.val
    have hp : (fun i : Fin (r.val + 1) => f (z i.val)) = prefixSample y r := by
      funext i
      exact congrArg f (hz (Fin.castLE (by omega) i))
    rw [hp, show z (r.val + 1) = a r.succ from hz r.succ] at H
    exact H
  have hD : (fun i j => d * (tree.1.dist (a i) (a j) : ℝ)) = D := by
    funext i j
    exact (hf (a i) (a j)).symm
  have hy : (fun i : Fin (m + 1) => x i.val) = y := by
    funext i
    exact congrArg f (hz i)
  let U (k : ℕ) := span (fun i : Fin (k + 1) => x i.val)
  let A (k : ℕ) :=
    RealTree.segment (f (discreteAttachment tree.1 z k)) (x (k + 1))
  have hs (k : ℕ) : U (k + 1) = U k ∪ A k := by
    simpa only [U, A, ha, x, Function.comp_apply] using sampledSpan_succ h4 hseg x k
  have hm : Monotone U := monotone_nat_of_le_succ (fun k => by rw [hs]; exact subset_union_left)
  have hnold (r : ℕ) {w : X} (hw : w ∈ A r) (hw' : w ∈ U r) :
      w = f (discreteAttachment tree.1 z r) := by
    have he := (mem_segment_iff.mp hw)
    have hmin := dist_spanProjection_le h4 hseg (fun i : Fin (r + 1) => x i.val)
      (x (r + 1)) hw'
    have hproj : f (discreteAttachment tree.1 z r) =
        spanProjection h4 hseg (fun i : Fin (r + 1) => x i.val) (x (r + 1)) := ha z r
    rw [← hproj, dist_comm (x (r + 1)) (f (discreteAttachment tree.1 z r)),
      dist_comm (x (r + 1)) w] at hmin
    have hz : dist (f (discreteAttachment tree.1 z r)) w ≤ 0 := by linarith
    exact (dist_le_zero.mp hz).symm
  have hA (r : Fin m) :
      RealTree.segment (f (a r.succ)) (f (b r)) = A r.val := by
    rw [segment_comm]
    exact congrArg (RealTree.segment (f (b r))) (congrArg f (hz r.succ).symm)
  have hLocated : ∀ k (w : X), w ∈ U k → w ≠ x 0 → ∃ r < k, w ∈ A r := by
    intro k
    induction k with
    | zero =>
      intro w hw hne
      simp only [U, span, mem_iUnion] at hw
      obtain ⟨i, j, h⟩ := hw
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      rw [hi, hj, mem_segment_iff, _root_.dist_self, dist_comm w] at h
      change dist (x 0) w + dist (x 0) w = 0 at h
      exact (hne (dist_eq_zero.mp (by linarith : dist (x 0) w = 0)).symm).elim
    | succ k ih =>
      intro w hw hne
      rw [hs] at hw
      rcases hw with hw | hw
      · obtain ⟨r, hr, h⟩ := ih w hw hne
        exact ⟨r, hr.trans k.lt_succ_self, h⟩
      · exact ⟨k, k.lt_succ_self, hw⟩
  have hInterior {u v : Fin n} (huv : tree.1.Adj u v) :
      ∃ w ∈ RealTree.openSegment (f u) (f v), ∀ z : Fin n, w ≠ f z := by
    obtain ⟨γ, hγ⟩ := hseg (f u) (f v)
    have hdist : dist (f u) (f v) = d := by rw [hf, dist_eq_one_iff_adj.mpr huv]; simp
    have hmem : d / 2 ∈ Icc 0 (dist (f u) (f v)) := by rw [hdist]; constructor <;> linarith
    have hs₁ := hγ.dist_left hmem
    have hs₂ := hγ.dist_right hmem
    rw [hdist] at hs₂
    have hI : γ (d / 2) ∈ RealTree.openSegment (f u) (f v) :=
      mem_openSegment_iff.mpr ⟨mem_segment_iff.mpr (by rw [hs₁, hs₂, hdist]; ring),
        Ne.symm (dist_pos.mp (by linarith)), dist_pos.mp (by linarith)⟩
    exact ⟨_, hI, fun _ => edgeInterior_not_vertex tree.2 f hd hf huv hI⟩
  have hpath {u v : Fin n} (huv : tree.1.Adj u v) {w : X}
      (hw : w ∈ RealTree.openSegment (f u) (f v)) (r : Fin m) :
      s(u, v) ∈ (p r).val.edges ↔ w ∈ A r.val := by
    rw [← hA]
    exact (edgeInterior_hit_iff tree.2 h4 f hd hf huv (p r) hw).symm
  have hUnique {r s : Fin m} {e : Sym2 (Fin n)} (hr : e ∈ (p r).val.edges)
      (hs' : e ∈ (p s).val.edges) : r = s := by
    suffices H : ∀ i j : Fin m, i < j →
        ∀ e : Sym2 (Fin n), e ∈ (p i).val.edges → e ∉ (p j).val.edges by
      by_contra he
      rcases lt_or_gt_of_ne he with h | h
      · exact H r s h e hr hs'
      · exact H s r h e hs' hr
    intro i j hij e hi hj
    induction e using Sym2.ind with
    | h u v =>
      have huv := (p i).val.adj_of_mem_edges hi
      obtain ⟨w, hw, hwf⟩ := hInterior huv
      have hlo : w ∈ A i.val := (hpath huv hw i).mp hi
      have hhi : w ∈ A j.val := (hpath huv hw j).mp hj
      have hold : w ∈ U j.val := hm (show i.val + 1 ≤ j.val from hij) (by
        rw [hs]
        exact Or.inr hlo)
      exact hwf _ (hnold j.val hhi hold)
  let E := Σ r : Fin m, Fin (p r).val.length
  let edgeLabel : E ↪ CayleyClockLabel n :=
    ⟨fun e => Sum.inl (edgeAt (p e.1) e.2), by
      rintro ⟨r, i⟩ ⟨s, j⟩ he
      have he := Sum.inl.inj he
      have hrs := hUnique (edgeAt_mem (p r) i) (he ▸ edgeAt_mem (p s) j)
      subst s
      exact congrArg (Sigma.mk r) (edgeAt_injective (p r) he)⟩
  have hexhaust (l : CayleyClockLabel n)
      (h : 0 < (clockThreshold tree a tests l : ℝ)) : l ∈ Set.range edgeLabel := by
    rcases l with e | aux
    · obtain ⟨j, he, _⟩ := (le_clockThreshold_iff tree a tests e _ h).mp le_rfl
      induction e using Sym2.ind with
      | h u v =>
        let P := probePath tree (a (tests j).1) (a (tests j).2.1)
        have huv := P.val.adj_of_mem_edges he
        obtain ⟨w, hw, hwf⟩ := hInterior huv
        have htest := (edgeInterior_hit_iff tree.2 h4 f hd hf huv P hw).mpr he
        have hU : w ∈ U m := by
          change w ∈ span (fun i : Fin (m + 1) => x i.val)
          rw [hy]
          exact mem_iUnion_of_mem (tests j).1 (mem_iUnion_of_mem (tests j).2.1 htest)
        obtain ⟨r, hr, hmem⟩ := hLocated m w hU (hwf _)
        let r' : Fin m := ⟨r, hr⟩
        obtain ⟨k, hk⟩ := edgeAt_exists (p r') ((hpath huv hw r').mpr hmem)
        exact ⟨⟨r', k⟩, congrArg Sum.inl hk⟩
    · simp [clockThreshold] at h
  have hsum : (∑ e : E, (clockThreshold tree a tests (edgeLabel e) : ℝ)) =
      ∑ l : CayleyClockLabel n, (clockThreshold tree a tests l : ℝ) := by
    calc
      _ = ∑ l ∈ (Finset.univ : Finset E).map edgeLabel,
          (clockThreshold tree a tests l : ℝ) :=
        (Finset.sum_map _ edgeLabel (fun l => (clockThreshold tree a tests l : ℝ))).symm
      _ = _ := ?_
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hl
    have hnp : ¬0 < (clockThreshold tree a tests l : ℝ) := by
      intro hpos
      obtain ⟨e, rfl⟩ := hexhaust l hpos
      exact hl (Finset.mem_map_of_mem _ (Finset.mem_univ e))
    exact le_antisymm (le_of_not_gt hnp) (clockThreshold tree a tests l).2
  rw [hD, BrownianCutDistanceLaw.jointCutExposure_eq_raw h4 y tests]
  calc
    _ = ∑ r : Fin m, ∑ j : Fin (p r).val.length,
        d * (clockThreshold tree a tests (.inl (edgeAt (p r) j)) : ℝ) :=
      Finset.sum_congr rfl fun r _ =>
        rawStickVolume_eq_threshold_sum tree a tests h4 hseg f hd hf r (b r) (hb r)
    _ = d * ∑ l, (clockThreshold tree a tests l : ℝ) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [← hsum, Fintype.sum_sigma]
      rfl

/-- The finite joint survival probability conditional on the labelled input and samples,
expressed by the common exponential clocks: identify tested arc membership on each edge by
its split, and sum the maximum active horizon over edges at scale `1 / √n`. This is exactly
the marked arc exposure. A test of a repeated vertex imposes no edge conditions. -/
private theorem cayleyProbeArcsSurvive_clockLaw {n m q : ℕ} (hn : 0 < n) (tree : LabelledTree n)
    (marks : Fin m → Fin n) (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    (cayleyClockSourceLaw n (1 / Real.sqrt n)).real
      {τ | cayleyProbeArcsSurvive hn (tree, marks, τ) tests} =
    Real.exp (-cutArcExposure
      (cayleyRootedInputMatrix hn (tree, marks, fun _ => 0)) tests) := by
  rw [cayleyProbeArcsSurvive_clockThreshold hn tree marks tests]
  have he := jointCutExposure_eq_clockThreshold tree
    (cayleyRootedMarks hn (tree, marks, fun _ => 0)) tests (by positivity : 0 < 1 / Real.sqrt n)
  have hD : cayleyRootedInputMatrix hn (tree, marks, fun _ => 0) =
      fun i j => (1 / Real.sqrt n) * (tree.1.dist
        (cayleyRootedMarks hn (tree, marks, fun _ => 0) i)
        (cayleyRootedMarks hn (tree, marks, fun _ => 0) j) : ℝ) := by
    funext i j
    simp [cayleyRootedInputMatrix, scaledCayleyDistance, div_eq_mul_inv, mul_comm]
  rw [hD, he]

/-- Conditional Cayley joint survival, expressed using reachability on the common clock field. -/
theorem BrownianCutDistanceLaw.cayleyJointSurvival_clockLaw {n m q : ℕ} (hn : 0 < n) (tree : LabelledTree n)
    (marks : Fin m → Fin n) (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    (cayleyClockSourceLaw n (1 / Real.sqrt n)).real
      {τ | ∀ l, (cayleyCutGraph tree (fun f => τ (.inl f.val)) (tests l).2.2).Reachable
        (cayleyRootedMarks hn (tree, marks, τ) (tests l).1)
        (cayleyRootedMarks hn (tree, marks, τ) (tests l).2.1)} =
    Real.exp (-cutArcExposure
      (cayleyRootedInputMatrix hn (tree, marks, fun _ => 0)) tests) :=
  cayleyProbeArcsSurvive_clockLaw hn tree marks tests

/-- Joint reachability at finitely many fixed horizons is measurable in the Cayley input. -/
theorem BrownianCutDistanceLaw.measurable_cayleyJointSurvival {n m q : ℕ} (hn : 0 < n)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    Measurable (fun x : CayleyMarkedInput n m =>
      ∀ l, (cayleyCutGraph x.1 (fun f => x.2.2 (.inl f.val)) (tests l).2.2).Reachable
        (cayleyRootedMarks hn x (tests l).1) (cayleyRootedMarks hn x (tests l).2.1)) := by
  let S (x : CayleyMarkedInput n m) := cayleyProbeArcsSurvive hn x tests
  change Measurable S
  have he : S = fun x => ∃ (tree : LabelledTree n) (marks : Fin m → Fin n),
      x.1 = tree ∧ x.2.1 = marks ∧ cayleyProbeArcsSurvive hn (tree, marks, x.2.2) tests := by
    funext x
    rcases x with ⟨tree, marks, τ⟩
    exact propext ⟨fun h => ⟨tree, marks, rfl, rfl, h⟩,
      by rintro ⟨_, _, rfl, rfl, h⟩; exact h⟩
  rw [he]
  refine Measurable.exists fun tree => Measurable.exists fun marks =>
    (measurable_fst.eq_const tree).and ((measurable_snd.fst.eq_const marks).and ?_)
  simp only [cayleyProbeArcsSurvive_iff_threshold]
  exact Measurable.forall fun l => measurable_const.le'
    (measurable_real_toNNReal.comp ((measurable_pi_apply l).comp measurable_snd.snd))

end

end BGW.Fragmentation
