/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CodedTreeCuts
public import BGW.ContinuumTrees.FiniteTree

/-! Narrow checks for sampled sticks and mixed global cuts on finite trees. -/

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Fragmentation.RandomTreeCutsNarrow

open BGW.ContinuumTrees.RealTree BGW.Fragmentation.FiniteCuts BGW.Probability
open BGW.MetricMeasure BGW.PlaneTree

abbrev tA : PlaneTree := node [leaf]
abbrev tB : PlaneTree := node [leaf, leaf]

noncomputable def rootA : Vertex tA := ContinuumTrees.FiniteTree.root tA
noncomputable def rootB : Vertex tB := ContinuumTrees.FiniteTree.root tB
noncomputable def leafA : Vertex tA := ⟨[0], by simp [tA, PlaneTree.IsVertex]⟩
noncomputable def leafB : Vertex tB := ⟨[0], by simp [tB, PlaneTree.IsVertex]⟩
noncomputable def leafB' : Vertex tB := ⟨[1], by simp [tB, PlaneTree.IsVertex]⟩

noncomputable def xA001 : ℕ → Vertex tA
  | 0 => rootA
  | 1 => rootA
  | _ => leafA

noncomputable def xA010 : ℕ → Vertex tA
  | 0 => rootA
  | _ => leafA

noncomputable def xB000 : ℕ → Vertex tB := fun _ => rootB

/-- The samples `(-1,-1,1)` in the test calculation: a leaf, the same leaf,
then the other leaf. The vertex carrier is used only for sampling, not for segment geometry. -/
noncomputable def xBSelected : ℕ → Vertex tB
  | 0 => leafB
  | 1 => leafB
  | _ => leafB'

private theorem dist_leafA_rootA : dist leafA rootA = 1 := by
  rw [dist_vertex_eq_graphDist]
  change ((graphDist [0] [] : ℕ) : ℝ) = 1
  rw [graphDist_comm, graphDist_root]
  norm_num

private theorem sampled_xA001_zero : sampledStickSequence xA001 0 = 0 := by
  apply sampledStickSequence_eq_zero_of_eq _ _ 0
  rfl

example : sampledStickSequence xA001 1 = 1 := by
  unfold sampledStickSequence stickLength
  apply le_antisymm
  · apply (Finset.inf'_le _ (Finset.mem_univ (0, 0))).trans
    simp only [distanceMatrix]
    change (dist leafA rootA + dist leafA rootA - dist rootA rootA) / 2 ≤ 1
    rw [dist_leafA_rootA, dist_self]
    norm_num
  · rw [Finset.le_inf'_iff]
    rintro ⟨j, k⟩ hp
    fin_cases j
    all_goals fin_cases k
    all_goals simp only [distanceMatrix]
    all_goals change (1 : ℝ) ≤ (dist leafA rootA + dist leafA rootA - dist rootA rootA) / 2
    all_goals rw [dist_leafA_rootA, dist_self]
    all_goals norm_num

example : sampledStickSequence xA010 0 = 1 := by
  unfold sampledStickSequence stickLength
  apply le_antisymm
  · apply (Finset.inf'_le _ (Finset.mem_univ (0, 0))).trans
    simp only [distanceMatrix]
    change (dist leafA rootA + dist leafA rootA - dist rootA rootA) / 2 ≤ 1
    rw [dist_leafA_rootA, dist_self]
    norm_num
  · rw [Finset.le_inf'_iff]
    rintro ⟨j, k⟩ hp
    fin_cases j
    all_goals fin_cases k
    all_goals simp only [distanceMatrix]
    all_goals change (1 : ℝ) ≤ (dist leafA rootA + dist leafA rootA - dist rootA rootA) / 2
    all_goals rw [dist_leafA_rootA, dist_self]
    all_goals norm_num

example : sampledStickSequence xA010 1 = 0 := by
  apply sampledStickSequence_eq_zero_of_eq _ _ 1
  rfl

example : sampledStickSequence xB000 0 = 0 := by
  apply sampledStickSequence_eq_zero_of_eq _ _ 0
  rfl

private theorem sampled_xBSelected_zero : sampledStickSequence xBSelected 0 = 0 := by
  apply sampledStickSequence_eq_zero_of_eq _ _ 0
  rfl

private theorem dist_leafB'_leafB : dist leafB' leafB = 2 := by
  rw [dist_vertex_eq_graphDist]
  change ((graphDist [1] [0] : ℕ) : ℝ) = 2
  norm_num [graphDist, lca]

private theorem sampled_xBSelected_one : sampledStickSequence xBSelected 1 = 2 := by
  unfold sampledStickSequence stickLength
  apply le_antisymm
  · apply (Finset.inf'_le _ (Finset.mem_univ (0, 0))).trans
    change (dist leafB' leafB + dist leafB' leafB - dist leafB leafB) / 2 ≤ 2
    rw [dist_leafB'_leafB, dist_self]
    norm_num
  · rw [Finset.le_inf'_iff]
    rintro ⟨j, k⟩ -
    fin_cases j <;> fin_cases k
    all_goals change (2 : ℝ) ≤
      (dist leafB' leafB + dist leafB' leafB - dist leafB leafB) / 2
    all_goals rw [dist_leafB'_leafB, dist_self]
    all_goals norm_num

noncomputable def lengthsB : ℕ → ℝ
  | 0 => 0
  | 1 => 2
  | _ => 0

private theorem sampled_xBSelected_eq : sampledStickSequence xBSelected = lengthsB := by
  funext n
  rcases n with _ | _ | n
  · exact sampled_xBSelected_zero
  · exact sampled_xBSelected_one
  · exact sampledStickSequence_eq_zero_of_eq _ _ ⟨2, by omega⟩ rfl

example : (fun i : Fin 2 => sampledStickSequence xBSelected i) = ![0, 2] := by
  funext i
  rw [sampled_xBSelected_eq]
  fin_cases i <;> rfl

example : (Measure.pi fun _ : Fin 3 =>
    (ContinuumTrees.FiniteTree.mass tB : Measure (Vertex tB)))
    {fun j : Fin 3 => xBSelected j} = 1 / 27 := by
  have hsample : (fun j : Fin 3 => xBSelected j) = ![leafB, leafB, leafB'] := by
    funext j
    fin_cases j <;> rfl
  rw [hsample, Measure.pi_singleton]
  simp [tB]
  norm_num [← ENNReal.inv_pow]

noncomputable def stickLawA : ProbabilityMeasure (ℕ → ℝ) :=
  sampledStickLawOn (ContinuumTrees.FiniteTree.mass tA)

noncomputable def stickLawB : ProbabilityMeasure (ℕ → ℝ) :=
  sampledStickLawOn (ContinuumTrees.FiniteTree.mass tB)

noncomputable def lengthMixture : Measure (ℕ → ℝ) :=
  (1 / 3 : ℝ≥0∞) • (stickLawA : Measure (ℕ → ℝ)) +
    (2 / 3 : ℝ≥0∞) • (stickLawB : Measure (ℕ → ℝ))

example : lengthMixture univ = 1 := by
  norm_num [lengthMixture]
  rw [← one_div,
    show (1 / 3 : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) by norm_num,
    show (2 / 3 : ℝ≥0∞) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_add]
  norm_num

example : lengthMixture = (1 / 3 : ℝ≥0∞) • (stickLawA : Measure (ℕ → ℝ)) +
    (2 / 3 : ℝ≥0∞) • (stickLawB : Measure (ℕ → ℝ)) := rfl

example (n : ℕ) (i : Fin n) : sampledStickSequence xA001 i = stickCoordinates
    (distanceMatrix (n + 1) (fun j : Fin (n + 1) => xA001 j)) i :=
  sampledStickSequence_prefix xA001 n i

private noncomputable abbrev matrixA001 :=
  distanceMatrix 3 (fun j : Fin 3 => xA001 j)

example (T : ℝ≥0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ))}
    (hξ : IsPoissonRandomMeasure P ξ (stickExhaustionIntensity T (sampledStickSequence xA001))) :
    IsPoissonRandomMeasure P (fun ω => (ξ ω).restrict (stickExhaustionPrefix 2))
      (timeLengthIntensity T matrixA001) :=
  isPoissonRandomMeasure_stickExhaustionPrefix hξ matrixA001
    (sampledStickSequence_prefix xA001 2)

example (T : ℝ≥0) :
    (timeLengthIntensity T matrixA001).restrict (stickExhaustionBlock 0) = 0 := by
  rw [← stickExhaustionIntensity_restrict T _ matrixA001 (sampledStickSequence_prefix xA001 2),
    Measure.restrict_restrict (measurableSet_stickExhaustionBlock 0),
    inter_eq_left.mpr (show stickExhaustionBlock 0 ⊆ stickExhaustionPrefix 2 by
      intro p hp
      simp [mem_stickExhaustionBlock.mp hp])]
  exact stickExhaustionIntensity_restrict_block_of_nonpos T _
    (le_of_eq sampled_xA001_zero)

private theorem fourPoint_real : FourPoint ℝ := by
  intro x y z w
  simp only [Real.dist_eq]
  rw [le_max_iff]
  rcases abs_cases (x - y) with ⟨hxy, hxy0⟩ | ⟨hxy, hxy0⟩ <;>
    rcases abs_cases (z - w) with ⟨hzw, hzw0⟩ | ⟨hzw, hzw0⟩ <;>
    rcases abs_cases (x - z) with ⟨hxz, hxz0⟩ | ⟨hxz, hxz0⟩ <;>
    rcases abs_cases (y - w) with ⟨hyw, hyw0⟩ | ⟨hyw, hyw0⟩ <;>
    rcases abs_cases (x - w) with ⟨hxw, hxw0⟩ | ⟨hxw, hxw0⟩ <;>
    rcases abs_cases (y - z) with ⟨hyz, hyz0⟩ | ⟨hyz, hyz0⟩ <;>
    rw [hxy, hzw, hxz, hyw, hxw, hyz] <;>
    first | (right; linarith) | (left; linarith)

private theorem exists_isSegment_real (a b : ℝ) :
    ∃ γ : ℝ → ℝ, IsSegment a b γ := by
  refine ⟨fun t => if a ≤ b then a + t else a - t, ?_, ?_, ?_⟩
  · split_ifs <;> ring
  · simp only [Real.dist_eq]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  · intro u hu v hv
    split_ifs <;> simp only [Real.dist_eq] <;> ring_nf
    rw [show -u + v = -(u - v) by ring, abs_neg]

noncomputable def realA : ℕ → ℝ
  | 0 => 0
  | _ => 1

noncomputable def realB : ℕ → ℝ
  | 0 => 0
  | 1 => -1
  | _ => 1

example (n : ℕ) : sampledStickSequence realA n = dist (realA (n + 1))
    (spanProjection fourPoint_real exists_isSegment_real
      (fun i : Fin (n + 1) => realA i) (realA (n + 1))) :=
  sampledStickSequence_eq_dist_spanProjection fourPoint_real exists_isSegment_real realA n

example (n : ℕ) :
    span (fun i : Fin (n + 2) => realA i) = span (fun i : Fin (n + 1) => realA i) ∪
      segment (spanProjection fourPoint_real exists_isSegment_real
        (fun i : Fin (n + 1) => realA i) (realA (n + 1))) (realA (n + 1)) :=
  sampledSpan_succ fourPoint_real exists_isSegment_real realA n

example : (⋃ n, span (fun i : Fin (n + 1) => realA i)) = {realA 0} ∪
    ⋃ n, segment (spanProjection fourPoint_real exists_isSegment_real
      (fun i : Fin (n + 1) => realA i) (realA (n + 1))) (realA (n + 1)) :=
  iUnion_sampledSpan_eq fourPoint_real exists_isSegment_real realA

example (n : ℕ) : sampledStickSequence realB n = dist (realB (n + 1))
    (spanProjection fourPoint_real exists_isSegment_real
      (fun i : Fin (n + 1) => realB i) (realB (n + 1))) :=
  sampledStickSequence_eq_dist_spanProjection fourPoint_real exists_isSegment_real realB n

example (n : ℕ) :
    span (fun i : Fin (n + 2) => realB i) = span (fun i : Fin (n + 1) => realB i) ∪
      segment (spanProjection fourPoint_real exists_isSegment_real
        (fun i : Fin (n + 1) => realB i) (realB (n + 1))) (realB (n + 1)) :=
  sampledSpan_succ fourPoint_real exists_isSegment_real realB n

example : (⋃ n, span (fun i : Fin (n + 1) => realB i)) = {realB 0} ∪
    ⋃ n, segment (spanProjection fourPoint_real exists_isSegment_real
      (fun i : Fin (n + 1) => realB i) (realB (n + 1))) (realB (n + 1)) :=
  iUnion_sampledSpan_eq fourPoint_real exists_isSegment_real realB

example (n : ℕ) :
    (sampledStickLaw (toMeasuredGHSpace (ContinuumTrees.FiniteTree.compactMeasuredSpace tA))).map
      (fun ℓ => fun i : Fin n => ℓ i) =
      (MeasuredGHSpace.sampledDistanceLaw (n + 1)
        (toMeasuredGHSpace (ContinuumTrees.FiniteTree.compactMeasuredSpace tA))).map
        stickCoordinates := by
  rw [sampledStickLaw_toMeasuredGHSpace]
  exact sampledStickLawOn_prefix _ _

example (T : ℝ≥0) (ℓ : ℕ → ℝ) (n : ℕ) :
    (mixedSkeletonCutLaw T (Measure.dirac ℓ)).map
      (fun ξ => ξ.restrict (stickExhaustionPrefix n)) =
      (stickExhaustionCutLaw T ℓ).map (fun ξ => ξ.restrict (stickExhaustionPrefix n)) := by
  rw [mixedSkeletonCutLaw_prefix]
  have hm : Measurable (fun ξ : Measure (ℝ≥0 × (ℕ × ℝ)) =>
      ξ.restrict (stickExhaustionPrefix n)) :=
    BGW.Probability.measurable_restrict_pointMeasure measurable_id
      (measurableSet_stickExhaustionPrefix n)
  have hmap : Measurable (fun ℓ => (stickExhaustionCutLaw T ℓ).map
      (fun ξ => ξ.restrict (stickExhaustionPrefix n))) := by
    exact (Measure.measurable_map _ hm).comp (measurable_stickExhaustionCutLaw T)
  exact Measure.dirac_bind hmap ℓ

private abbrev CutPoint := ℝ≥0 × (ℕ × ℝ)

private def zeroExtend (v : Fin 2 → ℝ) (i : ℕ) : ℝ :=
  if hi : i < 2 then v ⟨i, hi⟩ else 0

private theorem measurable_zeroExtend : Measurable zeroExtend := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < 2
  · simpa only [zeroExtend, dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : Fin 2) :
      Measurable (fun v : Fin 2 → ℝ => v ⟨i, hi⟩))
  · simpa only [zeroExtend, dite_eq_right hi] using
      (measurable_const : Measurable (fun _ : Fin 2 → ℝ => (0 : ℝ)))

private theorem restrict_zeroExtend_intensity (T : ℝ≥0) (v : Fin 2 → ℝ) :
    (stickExhaustionIntensity T (zeroExtend v)).restrict (stickExhaustionPrefix 2) =
      stickExhaustionIntensity T (zeroExtend v) := by
  apply Measure.restrict_eq_self_of_ae_mem
  have hcompl : (stickExhaustionPrefix 2)ᶜ = univ ×ˢ (Ici 2 ×ˢ (univ : Set ℝ)) := by
    ext p
    simp
    omega
  change stickExhaustionIntensity T (zeroExtend v) (stickExhaustionPrefix 2)ᶜ = 0
  rw [hcompl, stickExhaustionIntensity, Measure.sum_apply _
    (MeasurableSet.univ.prod (measurableSet_Ici.prod MeasurableSet.univ)),
    ENNReal.tsum_eq_zero]
  intro i
  rw [Measure.prod_prod, Measure.prod_prod]
  by_cases hi : i < 2
  · simp [not_le_of_gt hi]
  · simp [zeroExtend, hi]

private noncomputable def twoStickKernel (T : ℝ≥0) (v : Fin 2 → ℝ) :
    Measure (Measure CutPoint) :=
  stickExhaustionCutLaw T (zeroExtend v)

private theorem measurable_twoStickKernel (T : ℝ≥0) : Measurable (twoStickKernel T) :=
  (measurable_stickExhaustionCutLaw T).comp measurable_zeroExtend

private theorem restrictedLaw_eq_twoStickKernel (T : ℝ≥0) (ℓ : ℕ → ℝ) :
    (stickExhaustionCutLaw T ℓ).map (fun ξ => ξ.restrict (stickExhaustionPrefix 2)) =
      twoStickKernel T (fun i : Fin 2 => ℓ i) := by
  -- This raw matrix makes the two prefix contributions cancel in each stick coordinate.
  let w (i : Fin 3) := ℓ (i.val - 1)
  let D : Fin 3 → Fin 3 → ℝ := fun i j => w i + w j
  let v : Fin 2 → ℝ := fun i => ℓ i
  have hzero (i : Fin 2) : zeroExtend v i = ℓ i := by rw [zeroExtend, dite_eq_left i.isLt]
  have hagree : ∀ i : Fin 2, ℓ i = stickLength D i := by
    intro i
    unfold stickLength
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      rintro ⟨j, k⟩ -
      change ℓ i ≤ ((ℓ i + ℓ (j.val - 1)) + (ℓ i + ℓ (k.val - 1)) -
        (ℓ (j.val - 1) + ℓ (k.val - 1))) / 2
      linarith
    · apply (Finset.inf'_le _ (Finset.mem_univ (0, 0))).trans
      change ((ℓ i + ℓ 0) + (ℓ i + ℓ 0) - (ℓ 0 + ℓ 0)) / 2 ≤ ℓ i
      linarith
  obtain ⟨Ω, mΩ, P, _, ξ, _, hξ, _⟩ := exists_stickExhaustionPoissonCuts T ℓ
  let _ : MeasurableSpace Ω := mΩ
  have hrestrict : Measurable (fun ξ : Measure CutPoint =>
      ξ.restrict (stickExhaustionPrefix 2)) :=
    BGW.Probability.measurable_restrict_pointMeasure measurable_id
      (measurableSet_stickExhaustionPrefix 2)
  rw [← map_isPoissonRandomMeasure_stickExhaustion hξ,
    Measure.map_map hrestrict hξ.measurable]
  have hprm := isPoissonRandomMeasure_stickExhaustionPrefix hξ D hagree
  rw [← stickExhaustionIntensity_restrict T (zeroExtend v) D (fun i =>
      (hzero i).trans (hagree i)), restrict_zeroExtend_intensity] at hprm
  exact map_isPoissonRandomMeasure_stickExhaustion hprm

private noncomputable def twoStickLaw {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) : ProbabilityMeasure (Fin 2 → ℝ) :=
  (iidDistanceLawOn μ 3).map stickCoordinates

private theorem twoPrefixLaw {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (T : ℝ≥0) (μ : ProbabilityMeasure X) :
    (mixedSkeletonCutLaw T (sampledStickLawOn μ : Measure (ℕ → ℝ))).map
        (fun ξ => ξ.restrict (stickExhaustionPrefix 2)) =
      (twoStickLaw μ : Measure (Fin 2 → ℝ)).bind (twoStickKernel T) := by
  have hp := congrArg (fun μ : ProbabilityMeasure (Fin 2 → ℝ) =>
    (μ : Measure (Fin 2 → ℝ))) (sampledStickLawOn_prefix μ 2)
  change (sampledStickLawOn μ : Measure (ℕ → ℝ)).map (fun ℓ (i : Fin 2) => ℓ i) =
    (twoStickLaw μ : Measure (Fin 2 → ℝ)) at hp
  have hprefix : Measurable (fun (ℓ : ℕ → ℝ) (i : Fin 2) => ℓ i) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  rw [mixedSkeletonCutLaw_prefix, ← hp,
    Measure.bind_map hprefix.aemeasurable (measurable_twoStickKernel T).aemeasurable]
  exact Measure.bind_congr_right
    (Filter.Eventually.of_forall (restrictedLaw_eq_twoStickKernel T))

example : (mixedSkeletonCutLaw 1 (stickLawA : Measure (ℕ → ℝ))).map
      (fun ξ => ξ.restrict (stickExhaustionPrefix 2)) =
    (twoStickLaw (ContinuumTrees.FiniteTree.mass tA) : Measure (Fin 2 → ℝ)).bind
      (twoStickKernel 1) :=
  twoPrefixLaw 1 _

example : (mixedSkeletonCutLaw 1 (stickLawB : Measure (ℕ → ℝ))).map
      (fun ξ => ξ.restrict (stickExhaustionPrefix 2)) =
    (twoStickLaw (ContinuumTrees.FiniteTree.mass tB) : Measure (Fin 2 → ℝ)).bind
      (twoStickKernel 1) :=
  twoPrefixLaw 1 _

example :
    (mixedSkeletonCutLaw 1 lengthMixture).map (fun ξ => ξ.restrict (stickExhaustionPrefix 2)) =
      (1 / 3 : ℝ≥0∞) • ((twoStickLaw (ContinuumTrees.FiniteTree.mass tA) :
        Measure (Fin 2 → ℝ)).bind (twoStickKernel 1)) +
      (2 / 3 : ℝ≥0∞) • ((twoStickLaw (ContinuumTrees.FiniteTree.mass tB) :
        Measure (Fin 2 → ℝ)).bind (twoStickKernel 1)) := by
  rw [← twoPrefixLaw 1, ← twoPrefixLaw 1]
  simp only [mixedSkeletonCutLaw_prefix]
  have hkernel : Measurable (fun ℓ => (stickExhaustionCutLaw 1 ℓ).map
      (fun ξ => ξ.restrict (stickExhaustionPrefix 2))) :=
    (Measure.measurable_map _ (BGW.Probability.measurable_restrict_pointMeasure measurable_id
      (measurableSet_stickExhaustionPrefix 2))).comp (measurable_stickExhaustionCutLaw 1)
  ext A hA
  simp only [lengthMixture, stickLawA, stickLawB, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul, Measure.bind_apply hA hkernel.aemeasurable,
    lintegral_add_measure, lintegral_smul_measure]

noncomputable def offsetsB : Set (ℝ≥0 × (ℕ × ℝ)) :=
  stickExhaustionBlock 1 ∩ {p | p.2.2 ∈ Ioo (1 : ℝ) 2}

lemma measurable_offsetsB : MeasurableSet offsetsB :=
  (measurableSet_stickExhaustionBlock 1).inter (measurableSet_Ioo.preimage
    (measurable_snd.comp measurable_snd))

private theorem intensity_offsets (ℓ : ℕ → ℝ) (a b : ℝ) :
    stickExhaustionIntensity 1 ℓ (univ ×ˢ ({1} ×ˢ Ioo a b)) =
      volume (Ioo a b ∩ Ioo 0 (ℓ 1)) := by
  rw [stickExhaustionIntensity, Measure.sum_apply _
    (MeasurableSet.univ.prod ((measurableSet_singleton 1).prod measurableSet_Ioo)),
    tsum_eq_single 1]
  · rw [Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo]
    norm_num [lebNN_Ioc]
  · intro k hk
    rw [Measure.prod_prod, Measure.prod_prod]
    simp [hk]

private theorem offsetsB_eq : offsetsB = univ ×ˢ ({1} ×ˢ Ioo (1 : ℝ) 2) := by
  ext p
  simp [offsetsB, stickExhaustionBlock]

private theorem intensity_xBSelected_offsetsB :
    stickExhaustionIntensity 1 (sampledStickSequence xBSelected) offsetsB = 1 := by
  have hsub : Ioo (1 : ℝ) 2 ⊆ Ioo 0 2 := Ioo_subset_Ioo_left (by norm_num)
  rw [offsetsB_eq, intensity_offsets, sampled_xBSelected_one,
    inter_eq_left.mpr hsub, Real.volume_Ioo]
  norm_num

private theorem vertexA_cases (v : Vertex tA) : v = rootA ∨ v = leafA := by
  obtain ⟨u, hu⟩ := v
  cases u with
  | nil => exact Or.inl (Subtype.ext rfl)
  | cons i u =>
    cases i with
    | zero =>
      cases u with
      | nil => exact Or.inr (Subtype.ext rfl)
      | cons j u => simp [tA, PlaneTree.IsVertex] at hu
    | succ i => simp [tA, PlaneTree.IsVertex] at hu

private theorem dist_vertexA_le_one (v w : Vertex tA) : dist v w ≤ 1 := by
  rcases vertexA_cases v with rfl | rfl <;> rcases vertexA_cases w with rfl | rfl
  · simp
  · rw [dist_comm, dist_leafA_rootA]
  · rw [dist_leafA_rootA]
  · simp

example (x : Fin 3 → Vertex tA) :
    stickExhaustionIntensity 1 (zeroExtend (stickCoordinates (distanceMatrix 3 x))) offsetsB =
      0 := by
  have hlen : zeroExtend (stickCoordinates (distanceMatrix 3 x)) 1 ≤ 1 := by
    change stickLength (distanceMatrix 3 x) (1 : Fin 2) ≤ 1
    exact (stickLength_le_dist_prefix x (1 : Fin 2) 0).trans (dist_vertexA_le_one _ _)
  rw [offsetsB_eq, intensity_offsets, show Ioo (1 : ℝ) 2 ∩ Ioo 0
      (zeroExtend (stickCoordinates (distanceMatrix 3 x)) 1) = ∅ by
    apply eq_empty_iff_forall_notMem.mpr
    rintro u ⟨hu, hu'⟩
    exact (not_lt_of_ge hlen) (hu.1.trans hu'.2), measure_empty]

example : stickExhaustionIntensity 1 (fun _ => 1) (stickExhaustionBlock 0) = 1 := by
  rw [stickExhaustionIntensity_block]
  norm_num

example (ℓ : ℕ → ℝ) : stickExhaustionIntensity 0 ℓ offsetsB = 0 := by
  rw [stickExhaustionIntensity_zero_time]
  rfl

example : stickExhaustionIntensity 1 lengthsB (stickExhaustionPrefix 0) = 0 := by
  rw [stickExhaustionIntensity_prefix]
  norm_num

example : stickExhaustionIntensity 1 lengthsB (stickExhaustionBlock 0) = 0 := by
  rw [stickExhaustionIntensity_block]
  norm_num [lengthsB]


noncomputable def testSets : Fin 2 → Set (ℝ≥0 × (ℕ × ℝ)) :=
  ![stickExhaustionBlock 0, offsetsB]

lemma measurable_testSets (i : Fin 2) : MeasurableSet (testSets i) := by
  fin_cases i
  · exact measurableSet_stickExhaustionBlock 0
  · exact measurable_offsetsB

lemma finite_testSets (i : Fin 2) : stickExhaustionIntensity 1 lengthsB (testSets i) < ⊤ := by
  fin_cases i
  · change stickExhaustionIntensity 1 lengthsB (stickExhaustionBlock 0) < ⊤
    rw [stickExhaustionIntensity_block]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · change stickExhaustionIntensity 1 lengthsB offsetsB < ⊤
    apply (measure_mono inter_subset_left).trans_lt
    rw [stickExhaustionIntensity_block]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

lemma disjoint_testSets (i j : Fin 2) (hij : i ≠ j) : Disjoint (testSets i) (testSets j) := by
  fin_cases i <;> fin_cases j <;> simp_all [testSets, offsetsB, stickExhaustionBlock, disjoint_left]

lemma prefix_testSets (i : Fin 2) : testSets i ⊆ stickExhaustionPrefix 2 := by
  intro p hp
  fin_cases i
  · change p.2.1 = 0 at hp
    change p.2.1 < 2
    omega
  · have h := hp.1
    change p.2.1 = 1 at h
    change p.2.1 < 2
    omega

example : (stickExhaustionCutLaw 1 lengthsB).map
    (fun ξ i => natCount ξ (testSets i)) = Measure.pi (fun i =>
      poissonMeasure (stickExhaustionIntensity 1 lengthsB (testSets i)).toNNReal) := by
  exact stickExhaustionCutLaw_map_natCount 1 lengthsB testSets measurable_testSets
    finite_testSets disjoint_testSets

example (i : Fin 2) : (Measure.pi (fun i =>
      poissonMeasure (stickExhaustionIntensity 1 lengthsB (testSets i)).toNNReal)).map
      (fun q => q i) = poissonMeasure
        ((stickExhaustionIntensity 1 lengthsB (testSets i)).toNNReal) := by
  simpa only [measure_univ, Finset.prod_const_one, one_smul] using
    (Measure.pi_map_eval
      (μ := fun i => poissonMeasure (stickExhaustionIntensity 1 lengthsB (testSets i)).toNNReal) i)

example : (mixedSkeletonCutLaw 1 (Measure.dirac lengthsB)).map
    (fun ξ i => natCount ξ (testSets i)) =
    (Measure.dirac lengthsB).bind (fun ℓ => Measure.pi (fun i =>
      poissonMeasure (stickExhaustionIntensity 1 ℓ (testSets i)).toNNReal)) := by
  exact mixedSkeletonCutLaw_prefix_counts 1 (Measure.dirac lengthsB) testSets
    measurable_testSets disjoint_testSets prefix_testSets

private def positiveSets : Fin 2 → Set CutPoint :=
  ![univ ×ˢ ({1} ×ˢ Ioo (0 : ℝ) 1), offsetsB]

private theorem measurable_positiveSets (i : Fin 2) : MeasurableSet (positiveSets i) := by
  fin_cases i
  · exact MeasurableSet.univ.prod ((measurableSet_singleton 1).prod measurableSet_Ioo)
  · exact measurable_offsetsB

private theorem disjoint_positiveSets (i j : Fin 2) (hij : i ≠ j) :
    Disjoint (positiveSets i) (positiveSets j) := by
  have h : Disjoint (positiveSets 0) (positiveSets 1) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have hp' : p.2.2 ∈ Ioo (0 : ℝ) 1 := hp.2.2
    have hq' : p.2.2 ∈ Ioo (1 : ℝ) 2 := hq.2
    exact (not_lt_of_ge hp'.2.le) hq'.1
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h
  · exact h.symm
  · exact (hij rfl).elim

private theorem prefix_positiveSets (i : Fin 2) : positiveSets i ⊆ stickExhaustionPrefix 2 := by
  fin_cases i <;> intro p hp
  · have h : p.2.1 ∈ ({1} : Set ℕ) := hp.2.1
    simp [mem_singleton_iff.mp h]
  · have h : p.2.1 = 1 := hp.1
    simp [h]

example (i : Fin 2) : stickExhaustionIntensity 1 (sampledStickSequence xBSelected)
    (positiveSets i) = 1 := by
  fin_cases i
  · change stickExhaustionIntensity 1 (sampledStickSequence xBSelected)
      (univ ×ˢ ({1} ×ˢ Ioo (0 : ℝ) 1)) = 1
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo 0 2 := Ioo_subset_Ioo le_rfl (by norm_num)
    rw [intensity_offsets, sampled_xBSelected_one, inter_eq_left.mpr hsub, Real.volume_Ioo]
    norm_num
  · exact intensity_xBSelected_offsetsB

example : (mixedSkeletonCutLaw 1 lengthMixture).map
    (fun ξ i => natCount ξ (positiveSets i)) =
    lengthMixture.bind (fun ℓ => Measure.pi (fun i =>
      poissonMeasure (stickExhaustionIntensity 1 ℓ (positiveSets i)).toNNReal)) :=
  mixedSkeletonCutLaw_prefix_counts 1 lengthMixture positiveSets measurable_positiveSets
    disjoint_positiveSets prefix_positiveSets

example : (mixedSkeletonCutLaw 1 lengthMixture).map
    (fun ξ => fun i : Fin 0 => natCount ξ (Fin.elim0 i)) =
    lengthMixture.bind (fun ℓ => Measure.pi (fun i : Fin 0 =>
      poissonMeasure (stickExhaustionIntensity 1 ℓ (Fin.elim0 i)).toNNReal)) := by
  apply mixedSkeletonCutLaw_prefix_counts _ _ _ (n := 0) <;>
    simp [stickExhaustionPrefix]

end BGW.Fragmentation.RandomTreeCutsNarrow
