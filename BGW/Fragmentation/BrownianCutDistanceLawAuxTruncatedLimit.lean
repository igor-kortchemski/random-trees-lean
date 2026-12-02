/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs

/-!
# Measurability of finite Cayley cut-distance matrices
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

private theorem measurable_reachable_cut {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (tree : LabelledTree n) (τ : Ω → tree.1.edgeSet → ℝ) (hτ : Measurable τ)
    (t : Ω → ℝ≥0) (ht : Measurable t) (u v : Fin n) :
    Measurable (fun ω => (cayleyCutGraph tree (τ ω) (t ω)).Reachable u v) := by
  classical
  let G (A : Set tree.1.edgeSet) :=
    tree.1.deleteEdges ((fun e : tree.1.edgeSet => e.val) '' A)
  have heq (ω : Ω) :
      (cayleyCutGraph tree (τ ω) (t ω)).Reachable u v ↔
      ∃ A : Set tree.1.edgeSet,
        (∀ e, e ∈ A ↔ (τ ω e).toNNReal < t ω) ∧ (G A).Reachable u v := by
    constructor
    · exact fun h => ⟨{e | (τ ω e).toNNReal < t ω}, fun _ => Iff.rfl, h⟩
    · rintro ⟨A, hA, h⟩
      have hset : A = {e | (τ ω e).toNNReal < t ω} := Set.ext hA
      subst A
      exact h
  simp_rw [heq]
  refine Measurable.exists fun A => Measurable.and (Measurable.forall fun e => ?_)
    measurable_const
  have hclock : Measurable (fun ω => (τ ω e).toNNReal) :=
    ((measurable_pi_apply e).comp hτ).real_toNNReal
  have he := hclock.lt ht
  by_cases h : e ∈ A
  · simpa only [h, true_iff] using he
  · simpa only [h, false_iff] using he.not

private theorem measurable_separation {n : ℕ} (tree : LabelledTree n) (u v : Fin n) :
    Measurable (fun τ => cayleySeparationTime tree τ u v) := by
  by_cases h : u = v
  · subst v
    simpa only [cayleySeparationTime_eq_zero] using
      (measurable_const : Measurable (fun _ : tree.1.edgeSet → ℝ => (0 : ℝ≥0)))
  · apply measurable_of_Iio
    intro t
    have hr := measurable_reachable_cut tree id measurable_id (fun _ => t) measurable_const u v
    convert hr.setOf.compl using 1
    ext τ
    exact not_le.symm.trans (not_congr (reachable_iff_le_cayleySeparationTime tree τ h t).symm)

private theorem measurable_componentFraction {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (tree : LabelledTree n) (τ : Ω → tree.1.edgeSet → ℝ) (hτ : Measurable τ)
    (t : Ω → ℝ≥0) (ht : Measurable t) (u : Fin n) :
    Measurable (fun ω => ((cayleyComponent tree (τ ω) (t ω) u).card : ℝ) / n) := by
  classical
  simp only [cayleyComponent, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro v _
  exact Measurable.ite (measurable_reachable_cut tree τ hτ t ht u v).setOf
    measurable_const measurable_const

private theorem measurable_scaledCount {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (tree : LabelledTree n) (τ : Ω → tree.1.edgeSet → ℝ) (hτ : Measurable τ)
    (t : Ω → ℝ≥0) (ht : Measurable t) (u : Fin n) :
    Measurable (fun ω => (cayleyEffectiveCutCount tree (τ ω) u (t ω) : ℝ) / Real.sqrt n) := by
  classical
  simp only [cayleyEffectiveCutCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro e _
  have he : Measurable (fun ω => (τ ω e).toNNReal) :=
    ((measurable_pi_apply e).comp hτ).real_toNNReal
  have heff := Measurable.exists fun v => Measurable.and
    (measurable_const : Measurable (fun _ : Ω => v ∈ (e : Sym2 (Fin n))))
    (measurable_reachable_cut tree τ hτ _ he u v)
  exact Measurable.ite ((he.le' ht).and heff).setOf measurable_const measurable_const

private theorem measurable_mixedInput {n m : ℕ} {Y : Type*} [MeasurableSpace Y]
    (F : CayleyMarkedInput n m → Y)
    (hF : ∀ tree marks, Measurable fun τ => F (tree, marks, τ)) : Measurable F := by
  intro S hS
  have hpre : F ⁻¹' S = ⋃ a : LabelledTree n, ⋃ b : Fin m → Fin n,
      {a} ×ˢ ({b} ×ˢ ((fun τ => F (a, b, τ)) ⁻¹' S)) := by
    ext ⟨a, b, τ⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    (measurableSet_singleton a).prod ((measurableSet_singleton b).prod (hF a b hS))

private theorem measurable_setIntegral_horizon {Ω : Type*} [MeasurableSpace Ω]
    (m : Ω × ℝ → ℝ) (hm : Measurable m) (T : ℝ≥0) (l : Ω → ℝ) (hl : Measurable l) :
    Measurable (fun ω => ∫ s in Ioc (l ω) (T : ℝ), m (ω, s)) := by
  let D : Set (Ω × ℝ) := {q | l q.1 < q.2 ∧ q.2 ≤ (T : ℝ)}
  have hD : MeasurableSet D :=
    (measurableSet_lt (hl.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h := (hm.indicator hD).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))
  have heq : (fun ω => ∫ s, D.indicator m (ω, s)) =
      (fun ω => ∫ s in Ioc (l ω) (T : ℝ), m (ω, s)) := by
    funext ω
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
  rw [← heq]
  exact h.measurable

/-- The finite truncated matrix is measurable in the labelled tree, marks and original clocks.
This gives genuine finite cut pushforwards under the product law. -/
theorem measurable_cayleyTruncatedCutMatrix {n : ℕ} (hn : 0 < n) (k : ℕ) (T : ℝ≥0) :
    Measurable (fun x : CayleyMarkedInput n k =>
      cayleyTruncatedCutMatrix x.1 (fun a => x.2.2 (.inl a.val)) (cayleyRootedMarks hn x) T) := by
  apply measurable_mixedInput
  intro tree marks
  let τ (c : CayleyClockLabel n → ℝ) (e : tree.1.edgeSet) := c (.inl e.val)
  have hτ : Measurable τ := Measurable.of_eval fun e =>
    measurable_pi_apply (Sum.inl e.val : CayleyClockLabel n)
  let a := cayleyRootedMarks hn (tree, marks, fun _ => 0)
  let m (i : Fin (k + 1)) (q : (CayleyClockLabel n → ℝ) × ℝ) :=
    ((cayleyComponent tree (τ q.1) q.2.toNNReal (a i)).card : ℝ) / n
  have hm (i : Fin (k + 1)) : Measurable (m i) :=
    measurable_componentFraction tree (τ ∘ Prod.fst) (hτ.comp measurable_fst)
      _ measurable_snd.real_toNNReal _
  have hroot (i : Fin (k + 1)) :
      Measurable (fun c => ∫ s in Ioc (0 : ℝ) (T : ℝ), m i (c, s)) :=
    measurable_setIntegral_horizon _ (hm _) T _ measurable_const
  have hpair (i j : Fin (k + 1)) :
      Measurable (fun c => ∫ s in Ioc (cayleySeparationTime tree (τ c) (a i) (a j) : ℝ)
        (T : ℝ), m i (c, s) + m j (c, s)) :=
    measurable_setIntegral_horizon _ ((hm _).add (hm _)) T _
      (((measurable_separation tree (a i) (a j)).comp hτ).coe_nnreal_real)
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  refine Fin.cases ?_ (fun u => ?_) i
  · refine Fin.cases ?_ (fun w => ?_) j
    · exact measurable_const
    · exact hroot w
  · refine Fin.cases ?_ (fun w => ?_) j
    · exact hroot u
    · by_cases he : a u = a w
      · simp only [cayleyTruncatedCutMatrix, Fin.cases_succ,
          show ∀ c : CayleyClockLabel n → ℝ, cayleyRootedMarks hn (tree, marks, c) u =
            cayleyRootedMarks hn (tree, marks, c) w from fun _ => he, ite_true]
        exact measurable_const
      · simp only [cayleyTruncatedCutMatrix, Fin.cases_succ,
          show ∀ c : CayleyClockLabel n → ℝ, ¬cayleyRootedMarks hn (tree, marks, c) u =
            cayleyRootedMarks hn (tree, marks, c) w from fun _ => he, ite_false]
        exact hpair u w

/-- The finite actual-cut matrix is measurable in the labelled tree, marks and original clocks.
This gives genuine finite cut pushforwards under the product law. -/
theorem measurable_cayleyActualCutMatrix {n : ℕ} (hn : 0 < n) (k : ℕ) (T : ℝ≥0) :
    Measurable (fun x : CayleyMarkedInput n k =>
      cayleyActualCutMatrix x.1 (fun a => x.2.2 (.inl a.val)) (cayleyRootedMarks hn x) T) := by
  apply measurable_mixedInput
  intro tree marks
  let τ (c : CayleyClockLabel n → ℝ) (e : tree.1.edgeSet) := c (.inl e.val)
  have hτ : Measurable τ := Measurable.of_eval fun e =>
    measurable_pi_apply (Sum.inl e.val : CayleyClockLabel n)
  let a := cayleyRootedMarks hn (tree, marks, fun _ => 0)
  let count (i : Fin (k + 1)) (c : CayleyClockLabel n → ℝ) (s : ℝ≥0) :=
    (cayleyEffectiveCutCount tree (τ c) (a i) s : ℝ) / Real.sqrt n
  have hroot (i : Fin (k + 1)) : Measurable (fun c => count i c T) :=
    measurable_scaledCount tree τ hτ _ measurable_const _
  let stop (i j : Fin (k + 1)) (c : CayleyClockLabel n → ℝ) :=
    min T (cayleySeparationTime tree (τ c) (a i) (a j))
  have hstop (i j : Fin (k + 1)) : Measurable (stop i j) :=
    measurable_const.min ((measurable_separation tree (a i) (a j)).comp hτ)
  have hlater (u i j : Fin (k + 1)) : Measurable (fun c => count u c (stop i j c)) :=
    measurable_scaledCount tree τ hτ _ (hstop i j) _
  have hpair (i j : Fin (k + 1)) :
      Measurable (fun c =>
        (count i c T - count i c (stop i j c)) + (count j c T - count j c (stop i j c))) :=
    ((hroot i).sub (hlater i i j)).add ((hroot j).sub (hlater j i j))
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  refine Fin.cases ?_ (fun u => ?_) i
  · refine Fin.cases ?_ (fun w => ?_) j
    · exact measurable_const
    · exact hroot w
  · refine Fin.cases ?_ (fun w => ?_) j
    · exact hroot u
    · by_cases he : a u = a w
      · simp only [cayleyActualCutMatrix, Fin.cases_succ,
          show ∀ c : CayleyClockLabel n → ℝ, cayleyRootedMarks hn (tree, marks, c) u =
            cayleyRootedMarks hn (tree, marks, c) w from fun _ => he, ite_true]
        exact measurable_const
      · simp only [cayleyActualCutMatrix, Fin.cases_succ,
          show ∀ c : CayleyClockLabel n → ℝ, ¬cayleyRootedMarks hn (tree, marks, c) u =
            cayleyRootedMarks hn (tree, marks, c) w from fun _ => he, ite_false]
        exact hpair u w

private def vertexFraction {n : ℕ} (tree : LabelledTree n)
    (τ : tree.1.edgeSet → ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  ((cayleyComponent tree τ s.toNNReal i).card : ℝ) / n

private def scaledCutCount {n : ℕ} (tree : LabelledTree n)
    (τ : tree.1.edgeSet → ℝ) (i : Fin n) (s : ℝ≥0) : ℝ :=
  (cayleyEffectiveCutCount tree τ i s : ℝ) / Real.sqrt n

private theorem integrableOn_vertexFraction {n : ℕ} (tree : LabelledTree n)
    (τ : tree.1.edgeSet → ℝ) (i : Fin n) (a b : ℝ) :
    IntegrableOn (vertexFraction tree τ i) (Ioc a b) := by
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    ((measurable_componentFraction tree (fun _ => τ) measurable_const _
      measurable_real_toNNReal i).aestronglyMeasurable) ?_
  exact ae_of_all _ fun s => by
    have hc : (cayleyComponent tree τ s.toNNReal i).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hpos : (0 : ℝ) < n := by exact_mod_cast i.isLt.pos
    unfold vertexFraction
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hpos, one_mul]
    exact_mod_cast hc

private theorem scaledCutCount_sub_integral {n : ℕ} (tree : LabelledTree n)
    (τ : tree.1.edgeSet → ℝ) (i : Fin n) (T : ℝ≥0) :
    scaledCutCount tree τ i T - (∫ s in Ioc (0 : ℝ) (T : ℝ), vertexFraction tree τ i s) =
      cayleyCenteredCutCount tree i T τ - (T : ℝ) / n := by
  have hc : cayleyCutCompensator tree τ i T =
      (∫ s in Ioc (0 : ℝ) (T : ℝ), vertexFraction tree τ i s) - (T : ℝ) / n := by
    simp only [cayleyCutCompensator, sub_div]
    change (∫ s in Ioc (0 : ℝ) (T : ℝ), vertexFraction tree τ i s - 1 / (n : ℝ)) = _
    have hvol : (volume : Measure ℝ).real (Ioc 0 (T : ℝ)) = T := by
      rw [Real.volume_real_Ioc, sub_zero]
      exact max_eq_left (show 0 ≤ (T : ℝ) from T.2)
    rw [integral_sub (integrableOn_vertexFraction tree τ i _ _)
      (integrableOn_const measure_Ioc_lt_top.ne), setIntegral_const, hvol, smul_eq_mul, mul_one_div]
  unfold scaledCutCount cayleyCenteredCutCount
  rw [hc]
  ring

private theorem integral_vertexFraction_from_sep {n : ℕ} (tree : LabelledTree n)
    (τ : tree.1.edgeSet → ℝ) (i : Fin n) (a b : ℝ≥0) :
    (∫ s in Ioc (a : ℝ) (b : ℝ), vertexFraction tree τ i s) =
      (∫ s in Ioc (0 : ℝ) (b : ℝ), vertexFraction tree τ i s) -
      (∫ s in Ioc (0 : ℝ) (min b a : ℝ≥0), vertexFraction tree τ i s) := by
  by_cases h : a ≤ b
  · rw [min_eq_right h, ← Ioc_union_Ioc_eq_Ioc a.2 (NNReal.coe_le_coe.mpr h)]
    rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_vertexFraction tree τ i _ _) (integrableOn_vertexFraction tree τ i _ _)]
    exact (add_sub_cancel_left _ _).symm
  · have hb : b ≤ a := (le_of_not_ge h)
    rw [min_eq_left hb, Ioc_eq_empty_of_le (NNReal.coe_le_coe.mpr hb)]
    simp

private theorem integral_sq_of_pointwise_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Integrable g μ) (h : ∀ ω, f ω ^ 2 ≤ g ω) :
    Integrable (fun ω => f ω ^ 2) μ ∧ ∫ ω, f ω ^ 2 ∂μ ≤ ∫ ω, g ω ∂μ := by
  have hi := hg.mono' (hf.pow_const 2).aestronglyMeasurable (ae_of_all μ fun ω => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h ω)
  exact ⟨hi, integral_mono hi hg h⟩

private theorem integrable_sq_rootCutError {n : ℕ} (tree : LabelledTree n) (i : Fin n)
    (T : ℝ≥0) :
    let err := fun τ =>
      (scaledCutCount tree τ i T - (∫ s in Ioc (0 : ℝ) (T : ℝ), vertexFraction tree τ i s)) ^ 2
    Integrable err (cayleyClockLaw tree) ∧
      ∫ τ, err τ ∂cayleyClockLaw tree ≤
        32 * (T : ℝ) / Real.sqrt n + 8 * ((T : ℝ) / n) ^ 2 := by
  dsimp only
  let := isProbabilityMeasure_cayleyClockLaw tree
  let C := (T : ℝ) / n
  let B (τ : tree.1.edgeSet → ℝ) := cayleyCenteredCutCount tree i T τ ^ 2
  have hB := integrable_sq_cayleyCenteredCutCount i.isLt.pos tree i T
  have hX : Measurable (fun τ => scaledCutCount tree τ i T) :=
    measurable_scaledCount tree id measurable_id _ measurable_const i
  have hY : Measurable (fun τ =>
      ∫ s in Ioc (0 : ℝ) (T : ℝ), vertexFraction tree τ i s) :=
    measurable_setIntegral_horizon _ (measurable_componentFraction tree Prod.fst measurable_fst
      _ measurable_snd.real_toNNReal i) T _ measurable_const
  have hdom : Integrable (fun τ => 2 * B τ + 2 * C ^ 2) (cayleyClockLaw tree) :=
    (hB.const_mul 2).add (integrable_const _)
  have h := integral_sq_of_pointwise_bound (hX.sub hY) hdom fun τ => by
    change (scaledCutCount tree τ i T -
      (∫ s in Ioc (0 : ℝ) (T : ℝ), vertexFraction tree τ i s)) ^ 2 ≤ _
    rw [scaledCutCount_sub_integral]
    dsimp [B, C]
    nlinarith [sq_nonneg (cayleyCenteredCutCount tree i T τ + (T : ℝ) / n)]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [integral_add (hB.const_mul 2) (integrable_const _), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  have hbound := integral_sq_cayleyCenteredCutCount_le i.isLt.pos tree i T
  have hnonneg : 0 ≤ (T : ℝ) / Real.sqrt n := by positivity
  dsimp [B, C]
  have heq : 32 * (T : ℝ) / Real.sqrt n = 32 * ((T : ℝ) / Real.sqrt n) := by ring
  rw [heq]
  nlinarith [sq_nonneg ((T : ℝ) / n)]

private theorem integrable_sq_pairCutError {n : ℕ} (tree : LabelledTree n) (i j : Fin n)
    (T : ℝ≥0) :
    let err := fun τ =>
      let S := cayleySeparationTime tree τ i j
      ((scaledCutCount tree τ i T - scaledCutCount tree τ i (min T S)) +
        (scaledCutCount tree τ j T - scaledCutCount tree τ j (min T S)) -
        (∫ s in Ioc (S : ℝ) (T : ℝ),
          vertexFraction tree τ i s + vertexFraction tree τ j s)) ^ 2
    Integrable err (cayleyClockLaw tree) ∧
      ∫ τ, err τ ∂cayleyClockLaw tree ≤
        32 * (T : ℝ) / Real.sqrt n + 8 * ((T : ℝ) / n) ^ 2 := by
  dsimp only
  let := isProbabilityMeasure_cayleyClockLaw tree
  let C := (T : ℝ) / n
  let S (τ : tree.1.edgeSet → ℝ) := cayleySeparationTime tree τ i j
  let A (u : Fin n) (τ : tree.1.edgeSet → ℝ) := cayleyCenteredCutCount tree u T τ
  let B (u v : Fin n) (τ : tree.1.edgeSet → ℝ) := cayleyStoppedCenteredCutCount tree u v T τ
  let G (τ : tree.1.edgeSet → ℝ) :=
    8 * (((A i τ ^ 2 + B i j τ ^ 2) + A j τ ^ 2) + B j i τ ^ 2) + 8 * C ^ 2
  have hS : Measurable S := measurable_separation tree i j
  have hX (u : Fin n) : Measurable (fun τ => scaledCutCount tree τ u T) :=
    measurable_scaledCount tree id measurable_id _ measurable_const u
  have hstop (u : Fin n) : Measurable (fun τ => scaledCutCount tree τ u (min T (S τ))) :=
    (measurable_scaledCount tree id measurable_id _ (measurable_const.min hS) u)
  have hM (u : Fin n) : Measurable (fun p : (tree.1.edgeSet → ℝ) × ℝ =>
      vertexFraction tree p.1 u p.2) :=
    measurable_componentFraction tree Prod.fst measurable_fst _ measurable_snd.real_toNNReal u
  have hY : Measurable (fun τ => ∫ s in Ioc (S τ : ℝ) (T : ℝ),
      vertexFraction tree τ i s + vertexFraction tree τ j s) :=
    measurable_setIntegral_horizon _ ((hM i).add (hM j)) T _ hS.coe_nnreal_real
  have hAi := integrable_sq_cayleyCenteredCutCount i.isLt.pos tree i T
  have hAj := integrable_sq_cayleyCenteredCutCount j.isLt.pos tree j T
  have hBi := integrable_sq_cayleyStoppedCenteredCutCount i.isLt.pos tree i j T
  have hBj := integrable_sq_cayleyStoppedCenteredCutCount j.isLt.pos tree j i T
  have hsum : Integrable (fun τ => ((A i τ ^ 2 + B i j τ ^ 2) + A j τ ^ 2) + B j i τ ^ 2)
      (cayleyClockLaw tree) := ((hAi.add hBi).add hAj).add hBj
  have hdom : Integrable G (cayleyClockLaw tree) :=
    (hsum.const_mul 8).add (integrable_const _)
  have hs_symm (τ : tree.1.edgeSet → ℝ) : cayleySeparationTime tree τ j i = S τ := by
    unfold S cayleySeparationTime
    simp only [SimpleGraph.reachable_comm (u := j) (v := i)]
  have he := integral_sq_of_pointwise_bound
    (((hX i).sub (hstop i)).add ((hX j).sub (hstop j)) |>.sub hY) hdom fun τ => by
    change ((scaledCutCount tree τ i T - scaledCutCount tree τ i (min T (S τ))) +
      (scaledCutCount tree τ j T - scaledCutCount tree τ j (min T (S τ))) -
      (∫ s in Ioc (S τ : ℝ) (T : ℝ), vertexFraction tree τ i s + vertexFraction tree τ j s)) ^ 2
      ≤ G τ
    rw [integral_add (integrableOn_vertexFraction tree τ i _ _)
      (integrableOn_vertexFraction tree τ j _ _),
      integral_vertexFraction_from_sep, integral_vertexFraction_from_sep]
    let t := min T (S τ)
    let w := 2 * (((T : ℝ) - t) / n)
    have hcenter (u v : Fin n) (hsep : cayleySeparationTime tree τ u v = S τ) :
        scaledCutCount tree τ u T - scaledCutCount tree τ u t -
          ((∫ s in Ioc (0 : ℝ) (T : ℝ), vertexFraction tree τ u s) -
            (∫ s in Ioc (0 : ℝ) (t : ℝ), vertexFraction tree τ u s)) =
          A u τ - B u v τ - ((T : ℝ) - t) / n := by
      unfold A B
      rw [cayleyStoppedCenteredCutCount_eq_min, hsep]
      change _ = _ - cayleyCenteredCutCount tree u t τ - _
      rw [sub_div]
      linarith only [scaledCutCount_sub_integral tree τ u T,
        scaledCutCount_sub_integral tree τ u t]
    have hEq :
        (scaledCutCount tree τ i T - scaledCutCount tree τ i t) +
            (scaledCutCount tree τ j T - scaledCutCount tree τ j t) -
          (((∫ s in Ioc (0 : ℝ) (T : ℝ), vertexFraction tree τ i s) -
            (∫ s in Ioc (0 : ℝ) (t : ℝ), vertexFraction tree τ i s)) +
          ((∫ s in Ioc (0 : ℝ) (T : ℝ), vertexFraction tree τ j s) -
            (∫ s in Ioc (0 : ℝ) (t : ℝ), vertexFraction tree τ j s))) =
        (A i τ - B i j τ) + (A j τ - B j i τ) - w := by
      linarith only [hcenter i j rfl, hcenter j i (hs_symm τ), show
        w = 2 * (((T : ℝ) - t) / n) from rfl]
    change _ ^ 2 ≤ G τ
    rw [hEq]
    have hw₀ : 0 ≤ w := by
      dsimp only [w]
      exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by positivity))
    have hw : w ≤ 2 * C := by
      dsimp only [w, C]
      gcongr
      exact sub_le_self _ t.2
    have hwSq := pow_le_pow_left₀ hw₀ hw 2
    have hx : (A i τ - B i j τ) ^ 2 ≤ 2 * (A i τ ^ 2 + B i j τ ^ 2) := by
      nlinarith only [sq_nonneg (A i τ + B i j τ)]
    have hy : (A j τ - B j i τ) ^ 2 ≤ 2 * (A j τ ^ 2 + B j i τ ^ 2) := by
      nlinarith only [sq_nonneg (A j τ + B j i τ)]
    let x := A i τ - B i j τ
    let y := A j τ - B j i τ
    change (x + y - w) ^ 2 ≤ _
    have hxy : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith only [sq_nonneg (x - y)]
    have hxyw : (x + y - w) ^ 2 ≤ 2 * ((x + y) ^ 2 + w ^ 2) := by
      nlinarith only [sq_nonneg (x + y + w)]
    dsimp only [G]
    linarith only [hxyw, hxy, hx, hy, show x ^ 2 = (A i τ - B i j τ) ^ 2 from rfl,
      show y ^ 2 = (A j τ - B j i τ) ^ 2 from rfl,
      show w ^ 2 ≤ 4 * C ^ 2 by nlinarith only [hwSq]]
  refine ⟨he.1, he.2.trans ?_⟩
  dsimp only [G]
  rw [integral_add (hsum.const_mul 8) (integrable_const _), integral_const_mul, integral_const]
  have hi : Integrable (fun τ => A i τ ^ 2 + B i j τ ^ 2) (cayleyClockLaw tree) :=
    hAi.add hBi
  have hij : Integrable (fun τ => (A i τ ^ 2 + B i j τ ^ 2) + A j τ ^ 2)
      (cayleyClockLaw tree) :=
    hi.add hAj
  rw [integral_add hij hBj, integral_add hi hAj, integral_add hAi hBi]
  simp only [probReal_univ, one_smul]
  have h1 := integral_sq_cayleyCenteredCutCount_le i.isLt.pos tree i T
  have h2 := integral_sq_cayleyCenteredCutCount_le j.isLt.pos tree j T
  have h3 := integral_sq_cayleyStoppedCenteredCutCount_le i.isLt.pos tree i j T
  have h4 := integral_sq_cayleyStoppedCenteredCutCount_le j.isLt.pos tree j i T
  have heq : 32 * (T : ℝ) / Real.sqrt n = 32 * ((T : ℝ) / Real.sqrt n) := by ring
  rw [heq]
  dsimp only [A, B, C]
  linarith only [h1, h2, h3, h4]

/-- The full and stopped mean-square bounds for the Cayley cutting run control the actual matrix
entrywise.
Replacing the live-edge fractions by vertex fractions costs at most `2T/n` per entry. -/
theorem integral_sq_cayleyActualCutMatrix_sub_truncated_le {n k : ℕ}
    (tree : LabelledTree n) (marks : Fin (k + 1) → Fin n) (T : ℝ≥0)
    (i j : Fin (k + 2)) :
    let err := fun τ =>
      (cayleyActualCutMatrix tree τ marks T i j - cayleyTruncatedCutMatrix tree τ marks T i j) ^ 2
    Integrable err (cayleyClockLaw tree) ∧
      ∫ τ, err τ ∂cayleyClockLaw tree ≤
        32 * (T : ℝ) / Real.sqrt n + 8 * ((T : ℝ) / n) ^ 2 := by
  dsimp only
  refine Fin.cases ?_ (fun u => ?_) i
  · refine Fin.cases ?_ (fun w => ?_) j
    · simp only [cayleyActualCutMatrix, cayleyTruncatedCutMatrix, Fin.cases_zero,
        sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
      exact ⟨integrable_zero _ _ _, by positivity⟩
    · exact integrable_sq_rootCutError tree (marks w) T
  · refine Fin.cases ?_ (fun w => ?_) j
    · exact integrable_sq_rootCutError tree (marks u) T
    · by_cases h : marks u = marks w
      · simp only [cayleyActualCutMatrix, cayleyTruncatedCutMatrix, Fin.cases_succ, h, ite_true,
          sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
        exact ⟨integrable_zero _ _ _, by positivity⟩
      · simpa only [cayleyActualCutMatrix, cayleyTruncatedCutMatrix, Fin.cases_succ, h,
          ite_false, scaledCutCount, vertexFraction] using
          integrable_sq_pairCutError tree (marks u) (marks w) T

end

end BGW.Fragmentation
