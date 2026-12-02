/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.EdgeMarks
public import BGW.Spine.SizeLocalLimitGeneral

/-!
# Marked local limits for uniformly ranked edges

Conditioning on a full finite shape identifies the marks of a fixed truncation with a rank
marginal indexed by the full size. The cylinder limits and convergence of those marginals give
joint limits for the shape and marks.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.StableTrees
open scoped ENNReal Topology BoundedContinuousFunction

namespace BGW.Spine

/-- On the depth-`k` cylinder of a finite tree, evaluate genuine truncation-edge marks in the
uniform order of the recovered full shape. Off the finite cylinder the value is explicitly zero. -/
private def uniformEdgeOrderExpectation (k : ℕ) (T : Tree) (t : PlaneTree)
    (f : (Fin (t.size - 1) → ℝ) → ℝ) : ℝ :=
  open scoped Classical in
  if h : FiniteVertices T ∧ truncate k T = t then
    let S : PlaneTree := PlaneTree.equivFiniteVertices.symm ⟨T, h.1⟩
    ∫ ℓ, f (planeEdgeMarkVector t ℓ) ∂(uniformEdgeOrderLaw S).toMeasure
  else
    0

/-- On the finite depth-`k` cylinder, evaluate the full-shape order probability of a truncation
edge set. Off that cylinder the mass is explicitly zero. -/
private def uniformEdgeOrderSetMass (k : ℕ) (T : Tree) (t : PlaneTree)
    (A : Set (Fin (t.size - 1) → ℝ)) : ℝ :=
  open scoped Classical in
  if h : FiniteVertices T ∧ truncate k T = t then
    let S : PlaneTree := PlaneTree.equivFiniteVertices.symm ⟨T, h.1⟩
    ((uniformEdgeOrderLaw S).toMeasure {ℓ | planeEdgeMarkVector t ℓ ∈ A}).toReal
  else
    0

/-- A representative shape of size `max n (d+1)` with room for `d` edges. -/
private def rankStar (d n : ℕ) : PlaneTree :=
  PlaneTree.node (List.replicate (max d (n - 1)) PlaneTree.leaf)

private theorem rankStar_size (d n : ℕ) : (rankStar d n).size = max n (d + 1) := by
  simp [rankStar, PlaneTree.size_node, PlaneTree.leaf]
  omega

private def rankStarEmbedding (d n : ℕ) : Fin d ↪ Fin ((rankStar d n).size - 1) :=
  Fin.castLEEmb (by rw [rankStar_size]; omega)

private theorem tendsto_rankStarLaw (d : ℕ) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) :
    Tendsto (fun m => uniformEdgeOrderMarginalLaw (rankStar d (q m)) (rankStarEmbedding d (q m)))
      atTop (𝓝 (unitIidMarginalLaw d)) := by
  apply tendsto_uniformEdgeOrderMarginalLaw
  exact tendsto_atTop.mpr fun b =>
    (hq.eventually (eventually_ge_atTop b)).mono fun m hm => by rw [rankStar_size]; omega

private theorem integral_cond_sizeEvent_eq_mul {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (k : ℕ) (t : PlaneTree) {n : ℕ} (hn : t.size ≤ n)
    (Φ : ProbabilityMeasure (Fin (t.size - 1) → ℝ) → ℝ) (F : PlaneTree → ℝ)
    (hF : ∀ S : PlaneTree, ∀ e : Fin (t.size - 1) ↪ Fin (S.size - 1),
      (∀ i, nonRootDfsAddress S (e i) = nonRootDfsAddress t i) →
      F S = Φ (uniformEdgeOrderMarginalLaw S e)) :
    (∫ T, Set.indicator {T : Tree | truncate k T = t}
      (fun T => open scoped Classical in
        if hT : FiniteVertices T ∧ truncate k T = t then
          F (PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩)
        else 0) T ∂(bienaymeLaw μ)[|sizeEvent n]) =
      ((bienaymeLaw μ)[|sizeEvent n] {T : Tree | truncate k T = t}).toReal *
        Φ (uniformEdgeOrderMarginalLaw (rankStar (t.size - 1) n)
          (rankStarEmbedding (t.size - 1) n)) := by
  classical
  let C : Set Tree := {T | truncate k T = t}
  let R := rankStar (t.size - 1) n
  let L := uniformEdgeOrderMarginalLaw R (rankStarEmbedding (t.size - 1) n)
  have heq : R.size = n := by
    rw [rankStar_size, max_eq_left]
    have := t.size_pos
    omega
  change (∫ T, C.indicator (fun T =>
      if hT : FiniteVertices T ∧ truncate k T = t then
        F (PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩)
      else 0) T ∂(bienaymeLaw μ)[|sizeEvent n]) =
      ((bienaymeLaw μ)[|sizeEvent n] C).toReal * Φ L
  rw [integral_congr_ae (g := C.indicator fun _ => Φ L)]
  · rw [integral_indicator (measurableSet_truncate_eq k t), setIntegral_const, smul_eq_mul]
    rfl
  · filter_upwards [ae_cond_mem (μ := bienaymeLaw μ) (measurableSet_sizeEvent n)] with T hT
    by_cases hc : T ∈ C
    · have hfin : FiniteVertices T ∧ truncate k T = t := ⟨hT.1, hc⟩
      simp only [Set.indicator_of_mem hc, dite_eq_left hfin]
      let S := PlaneTree.equivFiniteVertices.symm ⟨T, hfin.1⟩
      have hS : S.toLocallyFinite = T := congrArg Subtype.val
        (PlaneTree.equivFiniteVertices.apply_symm_apply ⟨T, hfin.1⟩)
      obtain ⟨e, he⟩ := exists_truncationEdgeInjection (hS ▸ hc)
      have hsize : S.size = n := (toLocallyFinite_mem_sizeEvent_iff S n).mp (hS ▸ hT)
      change F S = Φ L
      rw [hF S e he]
      exact congrArg Φ (uniformEdgeOrderMarginalLaw_eq_of_size_eq (hsize.trans heq.symm)
        e (rankStarEmbedding (t.size - 1) n))
    · simp [Set.indicator_of_notMem hc]

private theorem tendsto_integral_cond_sizeEvent {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (k : ℕ) (t : PlaneTree) {K : ℝ≥0∞}
    (hcyl : Tendsto (fun m => (bienaymeLaw μ)[|sizeEvent (q m)]
      {T : Tree | truncate k T = t}) atTop (𝓝 K))
    (Φ : ProbabilityMeasure (Fin (t.size - 1) → ℝ) → ℝ)
    (hΦ : ContinuousAt Φ (unitIidMarginalLaw (t.size - 1))) (F : PlaneTree → ℝ)
    (hF : ∀ S : PlaneTree, ∀ e : Fin (t.size - 1) ↪ Fin (S.size - 1),
      (∀ i, nonRootDfsAddress S (e i) = nonRootDfsAddress t i) →
      F S = Φ (uniformEdgeOrderMarginalLaw S e)) :
    Tendsto (fun m => ∫ T, Set.indicator {T : Tree | truncate k T = t}
      (fun T => open scoped Classical in
        if hT : FiniteVertices T ∧ truncate k T = t then
          F (PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩)
        else 0) T ∂(bienaymeLaw μ)[|sizeEvent (q m)]) atTop
      (𝓝 (K.toReal * Φ (unitIidMarginalLaw (t.size - 1)))) := by
  have hK : K ≤ 1 := le_of_tendsto' hcyl fun _ => prob_le_one
  have hmass := (ENNReal.tendsto_toReal (hK.trans_lt ENNReal.one_lt_top).ne).comp hcyl
  apply (hmass.mul (hΦ.tendsto.comp (tendsto_rankStarLaw (t.size - 1) hq))).congr'
  filter_upwards [hq.eventually (eventually_ge_atTop t.size)] with m hm
  exact (integral_cond_sizeEvent_eq_mul k t hm Φ F hF).symm

private theorem continuous_integral_test {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (hf : Continuous f) (hbounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) :
    Continuous (fun P : ProbabilityMeasure (Fin d → ℝ) => ∫ z, f z ∂P.toMeasure) := by
  obtain ⟨C, hC⟩ := hbounded
  let g := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (C + C) fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (hC x) (hC y))
  exact continuous_iff_continuousAt.mpr fun P =>
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp continuousAt_id g

private theorem tendsto_integral_cond_sizeEvent_test {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (k : ℕ) (t : PlaneTree) {K : ℝ≥0∞}
    (hcyl : Tendsto (fun m => (bienaymeLaw μ)[|sizeEvent (q m)]
      {T : Tree | truncate k T = t}) atTop (𝓝 K))
    (f : (Fin (t.size - 1) → ℝ) → ℝ)
    (hf : Continuous f) (hbounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun m => ∫ T, Set.indicator {T : Tree | truncate k T = t}
      (fun T => uniformEdgeOrderExpectation k T t f) T
      ∂(bienaymeLaw μ)[|sizeEvent (q m)]) atTop
      (𝓝 (K.toReal * ∫ z, f z ∂(unitIidMarginalLaw (t.size - 1)).toMeasure)) :=
  tendsto_integral_cond_sizeEvent hq k t hcyl
    (fun P => ∫ z, f z ∂P.toMeasure) (continuous_integral_test f hf hbounded).continuousAt
    (fun S => ∫ ℓ, f (planeEdgeMarkVector t ℓ) ∂(uniformEdgeOrderLaw S).toMeasure)
    (fun _ e he => uniformEdgeOrderLaw_integral_of_nonRootDfsAddress_eq e he f)

/-- The hypothesis-driven marked local limit. The hypothesis is precisely convergence of the
size-conditioned tree-cylinder masses; `sizeEvent` supplies their finite-tree support. -/
theorem tendsto_cond_sizeEvent_uniformEdgeOrder_truncate_of_cylinderLimit
    {μ : PMF ℕ} {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (k : ℕ) (t : PlaneTree) {K : ℝ≥0∞}
    (hcyl : Tendsto (fun m => (bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]
      {T : Tree | truncate k T = t}) atTop (𝓝 K))
    (f : (Fin (t.size - 1) → ℝ) → ℝ)
    (hf : Continuous f) (hbounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun m => ∫ T, Set.indicator {T : Tree | truncate k T = t}
      (fun T =>
        open scoped Classical in
        if hT : FiniteVertices T ∧ truncate k T = t then
          let S : PlaneTree := PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩
          ∫ ℓ, f (planeEdgeMarkVector t ℓ) ∂(uniformEdgeOrderLaw S).toMeasure
        else
          0) T
      ∂(bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]) atTop
      (𝓝 (K.toReal * ∫ z, f z ∂(unitIidMarginalLaw (t.size - 1)).toMeasure)) := by
  exact tendsto_integral_cond_sizeEvent_test hq k t hcyl f hf hbounded

/-- **Marked size-conditioned local limit.** This is the plane-tree cylinder input to
[FerayKortchemski2019, Proposition 2.1]. For every bounded continuous test of the genuine non-root
edges of a fixed truncation, the size-conditioned expectation converges to its Kesten cylinder mass
times the finite iid expectation. The hypotheses `h`, `hq`, `hadm`, `hm0`, and `hmfin` are those
of the unmarked cylinder limit. -/
theorem tendsto_cond_sizeEvent_uniformEdgeOrder_truncate_of_stableDomain
    {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ} (h : StableDomain μ α a)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hadm : ∀ m, bienaymeLaw μ.toMeasure (sizeEvent (q m)) ≠ 0)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (k : ℕ) (t : PlaneTree) (f : (Fin (t.size - 1) → ℝ) → ℝ)
    (hf : Continuous f) (hbounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun m => ∫ T, Set.indicator {T : Tree | truncate k T = t}
      (fun T =>
        open scoped Classical in
        if hT : FiniteVertices T ∧ truncate k T = t then
          let S : PlaneTree := PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩
          ∫ ℓ, f (planeEdgeMarkVector t ℓ) ∂(uniformEdgeOrderLaw S).toMeasure
        else
          0) T
      ∂(bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]) atTop
      (𝓝 ((treeLaw μ.toMeasure hm0 hmfin {T : Tree | truncate k T = t}).toReal *
        ∫ z, f z ∂(unitIidMarginalLaw (t.size - 1)).toMeasure)) := by
  exact tendsto_cond_sizeEvent_uniformEdgeOrder_truncate_of_cylinderLimit hq k t
    (tendsto_cond_sizeEvent_truncate_of_stableDomain h hq hadm hm0 hmfin k t) f hf hbounded

/-- Continuity-set form of the marked size-conditioned local limit. The null-frontier hypothesis
is with respect to the finite iid target, so interval boundaries are allowed for uniform marks. -/
theorem tendsto_cond_sizeEvent_uniformEdgeOrder_set_of_stableDomain
    {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ} (h : StableDomain μ α a)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hadm : ∀ m, bienaymeLaw μ.toMeasure (sizeEvent (q m)) ≠ 0)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (k : ℕ) (t : PlaneTree) (A : Set (Fin (t.size - 1) → ℝ))
    (hA : MeasurableSet A) (hfrontier : (unitIidMarginalLaw (t.size - 1)).toMeasure
      (frontier A) = 0) :
    Tendsto (fun m => ∫ T, Set.indicator {T : Tree | truncate k T = t}
      (fun T =>
        open scoped Classical in
        if hT : FiniteVertices T ∧ truncate k T = t then
          let S : PlaneTree := PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩
          ((uniformEdgeOrderLaw S).toMeasure {ℓ | planeEdgeMarkVector t ℓ ∈ A}).toReal
        else
          0) T
      ∂(bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]) atTop
      (𝓝 ((treeLaw μ.toMeasure hm0 hmfin {T : Tree | truncate k T = t}).toReal *
        (unitIidMarginalLaw (t.size - 1) A).toReal)) := by
  let C : Set Tree := {T | truncate k T = t}
  let P := unitIidMarginalLaw (t.size - 1)
  have hΦ : ContinuousAt (fun Q : ProbabilityMeasure (Fin (t.size - 1) → ℝ) =>
      (Q.toMeasure A).toReal) P := by
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        (show Tendsto id (𝓝 P) (𝓝 P) from tendsto_id) hfrontier)
  change Tendsto (fun m => ∫ T, Set.indicator C
    (fun T => uniformEdgeOrderSetMass k T t A) T
    ∂(bienaymeLaw μ.toMeasure)[|sizeEvent (q m)]) atTop
    (𝓝 ((treeLaw μ.toMeasure hm0 hmfin C).toReal * (P.toMeasure A).toReal))
  exact tendsto_integral_cond_sizeEvent hq k t
    (tendsto_cond_sizeEvent_truncate_of_stableDomain h hq hadm hm0 hmfin k t)
    (fun Q => (Q.toMeasure A).toReal) hΦ
    (fun S => ((uniformEdgeOrderLaw S).toMeasure {ℓ | planeEdgeMarkVector t ℓ ∈ A}).toReal)
    (fun _ e he => congrArg ENNReal.toReal
      (uniformEdgeOrderLaw_apply_of_nonRootDfsAddress_eq e he A hA))

/-- Poisson(1) specialization of the hypothesis-driven marked local limit, parallel to the
Poisson cylinder theorem. Size zero uses the zero conditional measure without affecting the
limit; positivity at positive sizes is proved in the Poisson cylinder theorem. -/
theorem tendsto_cond_sizeEvent_uniformEdgeOrder_truncate_poisson_one
    (k : ℕ) (t : PlaneTree) (f : (Fin (t.size - 1) → ℝ) → ℝ)
    (hf : Continuous f) (hbounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun m => ∫ T, Set.indicator {T : Tree | truncate k T = t}
      (fun T =>
        open scoped Classical in
        if hT : FiniteVertices T ∧ truncate k T = t then
          let S : PlaneTree := PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩
          ∫ ℓ, f (planeEdgeMarkVector t ℓ) ∂(uniformEdgeOrderLaw S).toMeasure
        else
          0) T
      ∂(bienaymeLaw (poissonMeasure 1))[|sizeEvent m]) atTop
      (𝓝 ((treeLaw (poissonMeasure 1)
        (by simp [offspringMean_poisson_one]) (by simp [offspringMean_poisson_one])
        {T : Tree | truncate k T = t}).toReal *
        ∫ z, f z ∂(unitIidMarginalLaw (t.size - 1)).toMeasure)) := by
  exact tendsto_integral_cond_sizeEvent_test tendsto_id k t
    (tendsto_cond_sizeEvent_truncate_poisson_one k t) f hf hbounded

/-- The continuity-set form of the Poisson(1) marked local limit. -/
theorem tendsto_cond_sizeEvent_uniformEdgeOrder_set_poisson_one
    (k : ℕ) (t : PlaneTree) (A : Set (Fin (t.size - 1) → ℝ)) (hA : MeasurableSet A)
    (hfrontier : (unitIidMarginalLaw (t.size - 1)).toMeasure (frontier A) = 0) :
    Tendsto (fun m => ∫ T, Set.indicator {T : Tree | truncate k T = t}
      (fun T =>
        open scoped Classical in
        if hT : FiniteVertices T ∧ truncate k T = t then
          let S : PlaneTree := PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩
          ((uniformEdgeOrderLaw S).toMeasure {ℓ | planeEdgeMarkVector t ℓ ∈ A}).toReal
        else 0) T ∂(bienaymeLaw (poissonMeasure 1))[|sizeEvent m]) atTop
      (𝓝 ((treeLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
        (by simp [offspringMean_poisson_one]) {T : Tree | truncate k T = t}).toReal *
        ((unitIidMarginalLaw (t.size - 1)).toMeasure A).toReal)) := by
  let C : Set Tree := {T | truncate k T = t}
  let P := unitIidMarginalLaw (t.size - 1)
  have hΦ : ContinuousAt (fun Q : ProbabilityMeasure (Fin (t.size - 1) → ℝ) =>
      (Q.toMeasure A).toReal) P := by
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        (show Tendsto id (𝓝 P) (𝓝 P) from tendsto_id) hfrontier)
  change Tendsto (fun m => ∫ T, Set.indicator C
    (fun T => uniformEdgeOrderSetMass k T t A) T
    ∂(bienaymeLaw (poissonMeasure 1))[|sizeEvent m]) atTop
    (𝓝 ((treeLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
      (by simp [offspringMean_poisson_one]) C).toReal * (P.toMeasure A).toReal))
  exact tendsto_integral_cond_sizeEvent tendsto_id k t
    (tendsto_cond_sizeEvent_truncate_poisson_one k t)
    (fun Q => (Q.toMeasure A).toReal) hΦ
    (fun S => ((uniformEdgeOrderLaw S).toMeasure {ℓ | planeEdgeMarkVector t ℓ ∈ A}).toReal)
    (fun _ e he => congrArg ENNReal.toReal
      (uniformEdgeOrderLaw_apply_of_nonRootDfsAddress_eq e he A hA))

end BGW.Spine

end
