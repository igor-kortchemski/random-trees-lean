/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxBrownianProbe
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedJointPrefix

/-!
# Conditional void probabilities for Brownian arc probes
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology Metric MeasureTheory ProbabilityTheory MeasurableSpace
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators unitInterval MeasureTheory
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

open scoped ProbabilityTheory
open ProbabilityTheory.Kernel

/-- Length–time measure of the union of the tested arc strips. For each stick, the offset
interval is clipped to its strict interior. Equal offsets contribute zero length, whether
their common projection belongs to the arc or the arc misses the stick. The volume formula
is total on raw real matrices. -/
private theorem ae_condExpKernel_comap_eq {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    [mβ : MeasurableSpace β] [StandardBorelSpace Ω] [StandardBorelSpace β] [Nonempty β]
    (P : Measure Ω) [IsFiniteMeasure P] {Z : Ω → β} (hZ : Measurable Z) :
    ∀ᵐ ω ∂P,
      ∀ᵐ ω' ∂condExpKernel (mΩ := mΩ) P (MeasurableSpace.comap Z inferInstance) ω,
      Z ω' = Z ω := by
  classical
  have hself : ∀ᵐ ω ∂P, condDistrib Z Z P (Z ω) = Kernel.id (Z ω) :=
    ae_of_ae_map hZ.aemeasurable (condDistrib_self hZ.aemeasurable)
  have hEval (n : ℕ) : ∀ᵐ ω ∂P,
      (condExpKernel (mΩ := mΩ) P (MeasurableSpace.comap Z inferInstance) ω).map Z
        (natGeneratingSequence β n) =
        if Z ω ∈ natGeneratingSequence β n then 1 else 0 := by
    have he := condDistrib_apply_ae_eq_condExpKernel_map (μ := P) hZ hZ
      (measurableSet_natGeneratingSequence n)
    filter_upwards [he, hself] with ω heω hsω
    rw [← Kernel.map_apply _ hZ ω, ← heω, hsω]
    by_cases hn : Z ω ∈ natGeneratingSequence β n <;> simp [Kernel.id_apply, hn]
  have hEvalAll : ∀ᵐ ω ∂P, ∀ n,
      (condExpKernel (mΩ := mΩ) P (MeasurableSpace.comap Z inferInstance) ω).map Z
        (natGeneratingSequence β n) =
        if Z ω ∈ natGeneratingSequence β n then 1 else 0 := by
    rw [ae_all_iff]
    exact hEval
  filter_upwards [hEvalAll] with ω hω
  have hmem : ∀ᵐ ω' ∂condExpKernel (mΩ := mΩ) P
      (MeasurableSpace.comap Z inferInstance) ω, ∀ n,
      Z ω' ∈ (if Z ω ∈ natGeneratingSequence β n then natGeneratingSequence β n
        else (natGeneratingSequence β n)ᶜ) := by
    rw [ae_all_iff]
    intro n
    have hmass := hω n
    by_cases hn : Z ω ∈ natGeneratingSequence β n
    · simp only [hn, ite_true] at hmass ⊢
      apply ae_of_ae_map hZ.aemeasurable
      exact (mem_ae_iff_prob_eq_one (measurableSet_natGeneratingSequence n)).mpr hmass
    · simp only [hn, ite_false] at hmass ⊢
      apply ae_of_ae_map hZ.aemeasurable
      exact ae_iff.mpr (by simpa using hmass)
  filter_upwards [hmem] with ω' hmemω'
  have hatom (n : ℕ) : Z ω' ∈ natGeneratingSequence β n ↔ Z ω ∈ natGeneratingSequence β n := by
    have h := hmemω' n
    by_cases hn : Z ω ∈ natGeneratingSequence β n
    · simp only [hn, ite_true] at h
      exact iff_of_true h hn
    · simp only [hn, ite_false, mem_compl_iff] at h
      exact iff_of_false h hn
  have hsep : @SeparatesPoints β (generateFrom (range (natGeneratingSequence β))) := by
    rw [generateFrom_natGeneratingSequence]
    infer_instance
  exact @separating_of_generateFrom β (range (natGeneratingSequence β)) hsep
    (Z ω') (Z ω) (fun s hs => by
      obtain ⟨n, rfl⟩ := hs
      exact hatom n)

private theorem cut_on_sampled_arc_iff {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) {m : ℕ} (i j : Fin (m + 1)) (r : ℕ) {u : ℝ}
    (hu : 0 < u ∧ u < sampledStickSequence x r) :
    realizedCutPoint h4 hseg x r u ∈ RealTree.segment (x i.val) (x j.val) ↔
      ∃ hr : r < m, ¬ FiniteCuts.RawAvoidsCut
        (distanceMatrix (m + 1) (fun a : Fin (m + 1) => x a.val)) ⟨r, hr⟩ u i j := by
  by_cases hr : r < m
  · let y : Fin (m + 1) → X := fun a => x a.val
    let a : Fin m := ⟨r, hr⟩
    let c : FiniteCuts.StickCut (distanceMatrix (m + 1) y) a := ⟨u, hu.1, hu.2⟩
    have hc : realizedCutPoint h4 hseg x r u = FiniteCuts.cutPoint h4 hseg y c := by
      unfold realizedCutPoint
      rw [dite_eq_left hu]
      rfl
    rw [hc]
    have havoid := not_congr (FiniteCuts.avoidsCut_iff_not_mem_segment h4 hseg y c i j)
    exact ⟨fun h => ⟨hr, havoid.mpr (not_not_intro h)⟩,
      fun ⟨_, h⟩ => not_not.mp (havoid.mp h)⟩
  · have hm : m ≤ r := Nat.le_of_not_gt hr
    let z : Fin (r + 2) → X := fun a => x a.val
    let c : FiniteCuts.StickCut (distanceMatrix (r + 2) z) (Fin.last r) := ⟨u, hu.1, hu.2⟩
    have he : realizedCutPoint h4 hseg x r u = FiniteCuts.cutPoint h4 hseg z c := by
      unfold realizedCutPoint
      rw [dite_eq_left hu]
    have hn : realizedCutPoint h4 hseg x r u ∉ RealTree.segment (x i.val) (x j.val) := by
      rw [he]
      intro h
      apply FiniteCuts.newestCut_not_mem_oldSpan h4 hseg z c
      exact mem_iUnion_of_mem (Fin.castLE (Nat.succ_le_succ hm) i)
        (mem_iUnion_of_mem (Fin.castLE (Nat.succ_le_succ hm) j) h)
    exact ⟨fun h => (hn h).elim, fun ⟨h, _⟩ => (hr h).elim⟩

private theorem prm_real_void {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {K : Measure Ω} {N : Ω → Measure M} {ν : Measure M}
    (hN : IsPoissonRandomMeasure K N ν) {A : Set M}
    (hA : MeasurableSet A) (hf : ν A < ⊤) :
    K.real {ω | N ω A = 0} = Real.exp (-(ν.real A)) := by
  let f (ω : Ω) := ⌊ENNReal.toNNReal (N ω A)⌋₊
  have hf' : Measurable f :=
    (measurable_coe_nnreal_real.comp
      ((Measure.measurable_coe hA).comp hN.measurable).ennreal_toNNReal).nat_floor
  have he : {ω | N ω A = 0} =ᵐ[K] f ⁻¹' ({0} : Set ℕ) := by
    filter_upwards [hN.counting A hA hf] with ω hω
    obtain ⟨L, hL⟩ := hω
    have hmass := congrArg (fun μ : Measure M => μ univ) hL
    rw [Measure.restrict_apply_univ] at hmass
    have hsum : ∀ L : List M, ((L.map Measure.dirac).sum : Measure M) univ = L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a L ih => simp [ih, add_comm]
    rw [hsum] at hmass
    simp [f, hmass]
  rw [measureReal_congr he, measureReal_def, ← Measure.map_apply hf' (measurableSet_singleton _),
    hN.poisson A hA hf, ← measureReal_def, poissonMeasure_real_singleton]
  simp [measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

private def testedArcs {X : Type*} [MetricSpace X] (x : ℕ → X) {m q : ℕ}
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) : Set (ℝ≥0 × X) :=
  ⋃ l : Fin q, Ioc 0 (tests l).2.2 ×ˢ RealTree.segment (x (tests l).1.val) (x (tests l).2.1.val)

private theorem measurableSet_testedArcs {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x : ℕ → X) {m q : ℕ} (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    MeasurableSet (testedArcs x tests) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioc.prod (measurableSet_segment _ _)

private def validAtom (ℓ : ℕ → ℝ) (b : RainSlab) (p : ℝ≥0 × ℝ) : Prop :=
  0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
    0 < (b.2.2 : ℝ) + p.2 ∧ (b.2.2 : ℝ) + p.2 < ℓ b.1

private def atomTime (b : RainSlab) (p : ℝ≥0 × ℝ) : ℝ≥0 :=
  ⟨(b.2.1 : ℝ) + p.1, add_nonneg (Nat.cast_nonneg _) p.1.2⟩

private theorem geometric_count_eq_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (points : RainSlab → FiniteSlab)
    {A : Set (ℝ≥0 × X)} (hA : MeasurableSet A) :
    geometricRainMeasure h4 hseg x points A = 0 ↔
      ∀ b (i : Fin (points b).1),
        validAtom (sampledStickSequence x) b ((points b).2 i) →
          (atomTime b ((points b).2 i),
            realizedCutPoint h4 hseg x b.1 ((b.2.2 : ℝ) + ((points b).2 i).2)) ∉ A := by
  rw [geometricRainMeasure_apply _ _ _ _ _ hA, ENNReal.tsum_eq_zero]
  have hz (a : ℝ≥0∞) : 0 ≤ a := zero_le
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hz _),
    Finset.mem_univ, true_implies]
  apply forall_congr' fun b => forall_congr' fun i => ?_
  dsimp only [validAtom, atomTime]
  classical
  split_ifs with h
  · simp [Set.indicator]
    tauto
  · simp [h]

private theorem geometric_count_zero_iff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x y : ℕ → X)
    (points : RainSlab → FiniteSlab) {m q : ℕ}
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    geometricRainMeasure h4 hseg x points (testedArcs y tests) = 0 ↔
      ∀ l, Disjoint (RealTree.segment (y (tests l).1.val) (y (tests l).2.1.val))
        (geometricRain h4 hseg x points (tests l).2.2) := by
  rw [geometric_count_eq_zero h4 hseg x points (measurableSet_testedArcs y tests)]
  have hs (l : Fin q) (z : X) :
      MeasurableSet {p : ℝ≥0 × X | (p.1 : ℝ) ≤ (tests l).2.2 ∧ p.2 = z} :=
    (measurableSet_le measurable_fst.coe_nnreal_real measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  constructor
  · intro h l
    rw [Set.disjoint_left]
    intro z hz hcut
    rw [mem_geometricRain_iff] at hcut
    apply hcut
    rw [geometric_count_eq_zero h4 hseg x points (hs l z)]
    intro b a hv ⟨ht, he⟩
    apply h b a hv
    refine mem_iUnion_of_mem l ⟨⟨?_, ht⟩, he ▸ hz⟩
    exact_mod_cast add_pos_of_nonneg_of_pos (Nat.cast_nonneg b.2.1) hv.1
  · intro h b a hv hmem
    obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
    apply Set.disjoint_left.mp (h l) hl.2
    rw [mem_geometricRain_iff]
    intro hz
    exact (geometric_count_eq_zero h4 hseg x points (hs l _)).mp hz b a hv ⟨hl.1.2, rfl⟩

private def rawStrip {m q : ℕ} (D : Fin (m + 1) → Fin (m + 1) → ℝ)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) (r : Fin m) : Set (ℝ × ℝ) :=
  ⋃ l : Fin q,
    Ioc (0 : ℝ) (tests l).2.2 ×ˢ
      {u | 0 < u ∧ u < stickLength D r ∧ ¬ FiniteCuts.RawAvoidsCut D r u (tests l).1 (tests l).2.1}

private theorem measurableSet_rawStrip {m q : ℕ} (D : Fin (m + 1) → Fin (m + 1) → ℝ)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) (r : Fin m) :
    MeasurableSet (rawStrip D tests r) := by
  apply MeasurableSet.iUnion
  intro l
  have h : MeasurableSet {u : ℝ | FiniteCuts.RawAvoidsCut D r u (tests l).1 (tests l).2.1} :=
    (FiniteCuts.isOpen_rawAvoidsCut_prod r (tests l).1 (tests l).2.1).measurableSet.preimage
      (measurable_const.prodMk measurable_id)
  apply measurableSet_Ioc.prod
  convert (measurableSet_Ioo : MeasurableSet (Ioo 0 (stickLength D r))).inter h.compl using 1
  ext u
  simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_compl_iff, and_assoc]

private def rawArcTests {m q : ℕ} (D : Fin (m + 1) → Fin (m + 1) → ℝ)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) : Set (ℝ≥0 × (ℕ × ℝ)) :=
  ⋃ r : Fin m, {z | z.2.1 = r.val ∧ ((z.1 : ℝ), z.2.2) ∈ rawStrip D tests r}

private theorem measurableSet_rawArcTests {m q : ℕ}
    (D : Fin (m + 1) → Fin (m + 1) → ℝ)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    MeasurableSet (rawArcTests D tests) :=
  MeasurableSet.iUnion fun r =>
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      ((measurableSet_rawStrip D tests r).preimage
        (measurable_fst.coe_nnreal_real.prodMk (measurable_snd.comp measurable_snd)))

private theorem rawArcTests_iff {m q : ℕ} (D : Fin (m + 1) → Fin (m + 1) → ℝ)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0)
    (t : ℝ≥0) (r : ℕ) (u : ℝ) :
    (t, r, u) ∈ rawArcTests D tests ↔
      ∃ hr : r < m, ((t : ℝ), u) ∈ rawStrip D tests ⟨r, hr⟩ := by
  simp only [rawArcTests, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, h⟩
    change r = s.val at hs
    subst r
    exact ⟨s.isLt, h⟩
  · rintro ⟨hr, h⟩
    exact ⟨⟨r, hr⟩, rfl, h⟩

private theorem rawArcTests_atom_iff {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    {m q : ℕ} (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0)
    (t : ℝ≥0) (r : ℕ) (u : ℝ) (hu : 0 < u ∧ u < sampledStickSequence x r) :
    let D := distanceMatrix (m + 1) (fun i : Fin (m + 1) => x i.val)
    (t, r, u) ∈ rawArcTests D tests ↔
      (t, realizedCutPoint h4 hseg x r u) ∈ testedArcs x tests := by
  dsimp only
  rw [rawArcTests_iff]
  constructor
  · rintro ⟨hr, h⟩
    obtain ⟨l, hl⟩ := mem_iUnion.mp h
    exact mem_iUnion_of_mem l
      ⟨⟨by exact_mod_cast hl.1.1, NNReal.coe_le_coe.mp hl.1.2⟩,
        (cut_on_sampled_arc_iff h4 hseg x _ _ r hu).mpr ⟨hr, hl.2.2.2⟩⟩
  · intro h
    obtain ⟨l, hl⟩ := mem_iUnion.mp h
    obtain ⟨hr, ha⟩ := (cut_on_sampled_arc_iff h4 hseg x _ _ r hu).mp hl.2
    exact ⟨hr, mem_iUnion_of_mem l ⟨⟨by exact_mod_cast hl.1.1,
      NNReal.coe_le_coe.mpr hl.1.2⟩, hu.1, hu.2, ha⟩⟩

private theorem map_restricted_time (T : ℝ≥0) :
    (lebNN.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc 0 (T : ℝ)) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_coe_nnreal_real hs,
    Measure.restrict_apply (measurable_coe_nnreal_real hs), lebNN, Measure.restrict_apply hs]
  have hco : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [hco.comap_apply]
  congr 1
  ext t
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha.1, by exact_mod_cast ha.2⟩
  · rintro ⟨hs, ht⟩
    exact ⟨⟨t, ht.1.le⟩, ⟨hs, by exact_mod_cast ht⟩, rfl⟩

private theorem rawArcTests_intensity {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (x : ℕ → X) {m q : ℕ}
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0)
    (T : ℝ≥0) (hT : ∀ l, (tests l).2.2 ≤ T) :
    let D := distanceMatrix (m + 1) (fun i : Fin (m + 1) => x i.val)
    let ν := stickExhaustionIntensity T (sampledStickSequence x)
    ν (rawArcTests D tests) < ⊤ ∧
      ν.real (rawArcTests D tests) = cutArcExposure D tests := by
  let D := distanceMatrix (m + 1) (fun i : Fin (m + 1) => x i.val)
  let A := rawArcTests D tests
  let ν := stickExhaustionIntensity T (sampledStickSequence x)
  have hA := measurableSet_rawArcTests D tests
  have hf : ν A < ⊤ := by
    refine (measure_mono (show A ⊆ stickExhaustionPrefix m from ?_)).trans_lt ?_
    · rintro ⟨t, r, u⟩ h
      obtain ⟨hr, _⟩ := (rawArcTests_iff D tests t r u).mp h
      exact hr
    · rw [stickExhaustionIntensity_prefix]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        ((ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top).lt_top)
  refine ⟨hf, ?_⟩
  let μ := lebNN.restrict (Ioc 0 T)
  let sigma : ℕ → Measure ℝ := fun r => volume.restrict (Ioo 0 (sampledStickSequence x r))
  let _ : IsFiniteMeasure μ := ⟨by simp [μ, lebNN_Ioc]⟩
  let sfin (r : ℕ) : IsFiniteMeasure (sigma r) := ⟨by simp [sigma, Real.volume_Ioo]⟩
  have hterm (r : ℕ) : (μ.prod ((Measure.dirac r).prod (sigma r))) A =
      if hr : r < m then volume (rawStrip D tests ⟨r, hr⟩) else 0 := by
    let _ := sfin r
    have hmap := Measure.map_prod_map μ (sigma r) measurable_id
      (measurable_prodMk_left (x := r))
    rw [Measure.map_id] at hmap
    rw [Measure.dirac_prod, hmap,
      Measure.map_apply (measurable_id.prodMap measurable_prodMk_left) hA]
    by_cases hr : r < m
    · let R := rawStrip D tests ⟨r, hr⟩
      have hR := measurableSet_rawStrip D tests ⟨r, hr⟩
      have hpre : (Prod.map (id : ℝ≥0 → ℝ≥0) (Prod.mk r)) ⁻¹' A =
          (Prod.map ((↑) : ℝ≥0 → ℝ) (id : ℝ → ℝ)) ⁻¹' R := by
        ext ⟨t, u⟩
        simp only [mem_preimage, Prod.map_apply, id_eq, A, rawArcTests_iff, R]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hr, h⟩⟩
      rw [dite_eq_left hr, hpre,
        ← Measure.map_apply (measurable_coe_nnreal_real.prodMap measurable_id) hR,
        ← Measure.map_prod_map _ _ measurable_coe_nnreal_real measurable_id, Measure.map_id,
        show μ.map ((↑) : ℝ≥0 → ℝ) = _ from map_restricted_time T]
      change ((volume.restrict (Ioc 0 (T : ℝ))).prod
        (volume.restrict (Ioo 0 (sampledStickSequence x r)))) R = _
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.restrict_apply hR]
      congr 1
      apply inter_eq_left.mpr
      intro z hz
      obtain ⟨l, hl⟩ := mem_iUnion.mp hz
      exact ⟨⟨hl.1.1, hl.1.2.trans (NNReal.coe_le_coe.mpr (hT l))⟩, hl.2.1, hl.2.2.1⟩
    · rw [dite_eq_right hr, show (Prod.map (id : ℝ≥0 → ℝ≥0) (Prod.mk r)) ⁻¹' A = ∅ from by
          ext ⟨t, u⟩
          simp [A, rawArcTests_iff, hr], measure_empty]
  change ν.real A = _
  rw [BrownianCutDistanceLaw.jointCutExposure_eq_raw h4 (fun i : Fin (m + 1) => x i.val) tests]
  change ν.real A = ∑ r : Fin m, volume.real (rawStrip D tests r)
  rw [measureReal_def, show ν = Measure.sum (fun r => μ.prod ((Measure.dirac r).prod (sigma r)))
    from rfl, Measure.sum_apply _ hA]
  change (∑' r, (μ.prod ((Measure.dirac r).prod (sigma r))) A).toReal = _
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range m) (fun r hr => by
    simp [show ¬r < m by simpa using hr]), ← Fin.sum_univ_eq_sum_range]
  simp only [Fin.isLt, dite_eq_left]
  apply ENNReal.toReal_sum
  intro r _
  refine measure_ne_top_of_subset (show rawStrip D tests r ⊆
      Ioc (0 : ℝ) (T : ℝ) ×ˢ Ioo 0 (stickLength D r) from ?_) ?_
  · intro z hz
    obtain ⟨l, hl⟩ := mem_iUnion.mp hz
    exact ⟨⟨hl.1.1, hl.1.2.trans (NNReal.coe_le_coe.mpr (hT l))⟩, hl.2.1, hl.2.2.1⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    finiteness

private def prefixSpan {X : Type*} [MetricSpace X] (x : ℕ → X) (k : ℕ) : Set X :=
  span (fun i : Fin (k + 1) => x i)

private noncomputable def attachment {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (k : ℕ) : X :=
  spanProjection h4 hseg (fun i : Fin (k + 1) => x i) (x (k + 1))

private noncomputable def stickInterior {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (k : ℕ) : Set X :=
  RealTree.openSegment (attachment h4 hseg x k) (x (k + 1))

private theorem prefixSpan_mono {X : Type*} [MetricSpace X] (x : ℕ → X) :
    Monotone (prefixSpan x) := by
  intro i j hij
  simpa only [prefixSpan, span] using
    (show (⋃ a : Fin (i + 1), ⋃ b : Fin (i + 1),
          RealTree.segment (x a) (x b)) ⊆
        ⋃ a : Fin (j + 1), ⋃ b : Fin (j + 1), RealTree.segment (x a) (x b) from by
      intro z hz
      obtain ⟨a, ha⟩ := mem_iUnion.mp hz
      obtain ⟨b, hb⟩ := mem_iUnion.mp ha
      exact mem_iUnion_of_mem (Fin.castLE (Nat.succ_le_succ hij) a)
        (mem_iUnion_of_mem (Fin.castLE (Nat.succ_le_succ hij) b) hb))

private theorem stickInterior_disjoint {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) :
    Pairwise (Function.onFun Disjoint (stickInterior h4 hseg x)) := by
  suffices h : ∀ i j : ℕ, i < j → Disjoint (stickInterior h4 hseg x i)
      (stickInterior h4 hseg x j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact h i j hlt
    · exact (h j i hlt).symm
  intro i j hij
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hi : z ∈ prefixSpan x (i + 1) := by
    rw [prefixSpan, sampledSpan_succ h4 hseg x i]
    exact Or.inr (mem_openSegment_iff.mp hzi).1
  have hj : z ∈ prefixSpan x j := prefixSpan_mono x hij hi
  obtain ⟨hsegz, hne, _⟩ := mem_openSegment_iff.mp hzj
  have hmin := dist_spanProjection_le h4 hseg (fun i : Fin (j + 1) => x i) (x (j + 1)) hj
  change dist (x (j + 1)) (attachment h4 hseg x j) ≤ dist (x (j + 1)) z at hmin
  rw [mem_segment_iff, dist_comm z (x (j + 1)),
    dist_comm (attachment h4 hseg x j) (x (j + 1))] at hsegz
  linarith [dist_pos.mpr (Ne.symm hne)]

private theorem realized_mem_stickInterior {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (k : ℕ) {u : ℝ} (hu : 0 < u ∧ u < sampledStickSequence x k) :
    realizedCutPoint h4 hseg x k u ∈ stickInterior h4 hseg x k := by
  obtain ⟨hm, hd⟩ := realizedCutPoint_mem_segment h4 hseg x k hu
  refine mem_openSegment_iff.mpr ⟨hm, ?_, ?_⟩
  · intro h
    have hlen : dist (x (k + 1)) (attachment h4 hseg x k) = sampledStickSequence x k :=
      (sampledStickSequence_eq_dist_spanProjection h4 hseg x k).symm
    rw [h, hlen] at hd
    exact (ne_of_lt hu.2) hd.symm
  · intro h
    rw [h, dist_self] at hd
    exact (ne_of_gt hu.1) hd.symm

private theorem map_stickOffset {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (k : ℕ) :
    (volume.restrict (Ioo 0 (sampledStickSequence x k))).map (realizedCutPoint h4 hseg x k) =
      (lengthMeasure X).restrict (stickInterior h4 hseg x k) := by
  let a := attachment h4 hseg x k
  let z := x (k + 1)
  let L := sampledStickSequence x k
  let f := realizedCutPoint h4 hseg x k
  let U := Ioo 0 L
  let V := stickInterior h4 hseg x k
  obtain ⟨γ, hγ⟩ := hseg z a
  have hL : L = dist z a := sampledStickSequence_eq_dist_spanProjection h4 hseg x k
  have he {u : ℝ} (hu : u ∈ U) : f u = γ u := by
    obtain ⟨hm, hd⟩ := realizedCutPoint_mem_segment h4 hseg x k hu
    change f u ∈ RealTree.segment a z at hm
    rw [segment_comm] at hm
    exact (eq_of_dist_add_dist h4 hγ hm).symm.trans (congrArg γ hd)
  let F : U → X := fun u => f u
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro u v
    change dist (f u) (f v) = dist (u : ℝ) (v : ℝ)
    rw [he u.property, he v.property, Real.dist_eq]
    exact hγ.2.2 _ ⟨u.property.1.le, hL ▸ u.property.2.le⟩
      _ ⟨v.property.1.le, hL ▸ v.property.2.le⟩
  have himg : f '' U = V := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact realized_mem_stickInterior h4 hseg x k hu
    · intro hy
      obtain ⟨hh, ha, hz⟩ := mem_openSegment_iff.mp hy
      change y ∈ RealTree.segment a z at hh
      rw [segment_comm] at hh
      have hpos : 0 < dist z y := dist_pos.mpr hz.symm
      have hlt : dist z y < L := by
        rw [mem_segment_iff] at hh
        linarith [dist_pos.mpr ha]
      refine ⟨dist z y, ⟨hpos, hlt⟩, ?_⟩
      rw [he ⟨hpos, hlt⟩]
      exact eq_of_dist_add_dist h4 hγ hh
  have hf : Measurable f := (measurable_realizedCutPoint h4 hseg x).comp measurable_prodMk_left
  have hV : MeasurableSet V := measurableSet_openSegment _ _
  have hsv : V ⊆ skeleton X :=
    fun _ h => mem_skeleton_iff_exists_mem_openSegment.mpr ⟨_, _, h⟩
  apply Measure.ext
  intro B hB
  change ((volume.restrict U).map f) B = ((lengthMeasure X).restrict V) B
  rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB), Measure.restrict_apply hB,
    lengthMeasure_apply (hB.inter hV), inter_eq_left.mpr (inter_subset_right.trans hsv)]
  let C : Set U := (Subtype.val : U → ℝ) ⁻¹' (f ⁻¹' B)
  have hc : (Subtype.val : U → ℝ) '' C = f ⁻¹' B ∩ U := by
    ext t
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.property⟩,
      by rintro ⟨hb, ht⟩; exact ⟨⟨t, ht⟩, hb, rfl⟩⟩
  have hFC : F '' C = B ∩ V := by
    rw [← himg, inter_comm B, ← image_inter_preimage, inter_comm U]
    rw [← hc]
    exact (image_image f Subtype.val C).symm
  rw [← hausdorffMeasure_real, ← hc, ← hFC,
    isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one),
    hF.hausdorffMeasure_image (Or.inl zero_le_one)]

private theorem lengthMeasure_eq_sum_stickInteriors {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (hdense : Dense (⋃ n, prefixSpan x n)) :
    lengthMeasure X = Measure.sum (fun k => (lengthMeasure X).restrict (stickInterior h4 hseg x k))
    := by
  let S := stickInterior h4 hseg x
  have hSk : skeleton X ⊆ ⋃ n, prefixSpan x n := by
    rw [skeleton_eq_iUnion_openSegment h4 hdense]
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨a, ⟨n, ha⟩, b, ⟨m, hb⟩, hab⟩ := hz
    exact mem_iUnion_of_mem (max n m) (segment_subset_span h4 hseg _
      (prefixSpan_mono x (le_max_left n m) ha)
      (prefixSpan_mono x (le_max_right n m) hb) (mem_openSegment_iff.mp hab).1)
  have hm (n : ℕ) : MeasurableSet (S n) := measurableSet_openSegment _ _
  rw [← Measure.restrict_iUnion (stickInterior_disjoint h4 hseg x) hm]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change lengthMeasure X (⋃ n, S n)ᶜ = 0
  rw [lengthMeasure_apply (MeasurableSet.iUnion hm).compl]
  let E := {x 0} ∪ (range (attachment h4 hseg x) ∪ range (fun n : ℕ => x (n + 1)))
  have hE : E.Countable :=
    (countable_singleton _).union ((countable_range _).union (countable_range _))
  have hsub : (⋃ n, S n)ᶜ ∩ skeleton X ⊆ E := by
    intro z hz
    have hz' := hSk hz.2
    change z ∈ (⋃ n, span (fun i : Fin (n + 1) => x i)) at hz'
    rw [iUnion_sampledSpan_eq h4 hseg x] at hz'
    rcases hz' with hz' | hz'
    · exact Or.inl hz'
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hz'
      have hn' : z ∉ S n := fun h => hz.1 (mem_iUnion_of_mem n h)
      have hend : z = attachment h4 hseg x n ∨ z = x (n + 1) := by
        by_contra hnE
        exact hn' (mem_openSegment_iff.mpr
          ⟨hn, fun h => hnE (Or.inl h), fun h => hnE (Or.inr h)⟩)
      rcases hend with rfl | rfl
      · exact Or.inr (Or.inl (mem_range_self n))
      · exact Or.inr (Or.inr (mem_range_self n))
  let _ : NullSingletonClass (μH[1] : Measure X) :=
    Measure.nullSingletonClass_hausdorff X zero_lt_one
  exact measure_mono_null hsub (hE.measure_zero _)

private theorem map_stickExhaustionIntensity {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (hdense : Dense (⋃ n, prefixSpan x n)) (T : ℝ≥0) :
    (stickExhaustionIntensity T (sampledStickSequence x)).map
        (fun p => (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2)) =
      (lebNN.restrict (Ioc 0 T)).prod (lengthMeasure X) := by
  let f : ℝ≥0 × (ℕ × ℝ) → ℝ≥0 × X := fun p =>
    (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2)
  have hf : Measurable f :=
    measurable_fst.prodMk ((measurable_realizedCutPoint h4 hseg x).comp measurable_snd)
  let μ := lebNN.restrict (Ioc 0 T)
  let V (k : ℕ) := (lengthMeasure X).restrict (stickInterior h4 hseg x k)
  let _ (k : ℕ) : IsFiniteMeasure (V k) := ⟨by
    rw [Measure.restrict_apply_univ, stickInterior, lengthMeasure_openSegment h4 (hseg _ _)]
    exact ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure μ := ⟨by simp [μ, lebNN_Ioc]⟩
  change _ = μ.prod (lengthMeasure X)
  rw [lengthMeasure_eq_sum_stickInteriors h4 hseg x hdense, Measure.prod_sum_right,
    stickExhaustionIntensity, Measure.map_sum hf.aemeasurable]
  congr 1
  funext k
  rw [← map_stickOffset h4 hseg x k]
  let B := volume.restrict (Ioo 0 (sampledStickSequence x k))
  change (μ.prod ((Measure.dirac k).prod B)).map f =
    μ.prod (B.map (realizedCutPoint h4 hseg x k))
  rw [Measure.dirac_prod]
  have hleft := Measure.map_prod_map μ B
    (measurable_id (α := ℝ≥0)) (measurable_prodMk_left (x := k))
  have hm : Measurable (realizedCutPoint h4 hseg x k) :=
    (measurable_realizedCutPoint h4 hseg x).comp (measurable_prodMk_left (x := k))
  have hright := Measure.map_prod_map μ B (measurable_id (α := ℝ≥0)) hm
  rw [Measure.map_id] at hleft hright
  rw [hleft, hright, Measure.map_map hf (by fun_prop)]
  rfl

private theorem lebNN_zero_atom : lebNN ({0} : Set ℝ≥0) = 0 := by
  let e : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [lebNN, e.comap_apply]
  simp

/-- The nonnegative time measure has a countable cover by finite intervals. -/
private theorem sigmaFinite_time : SigmaFinite lebNN := by
  refine Measure.sigmaFinite_of_countable (S := range (fun n : ℕ => Iic (n : ℝ≥0)))
    (countable_range _) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    have he : Iic (n : ℝ≥0) = Ioc 0 (n : ℝ≥0) ∪ {0} := by
      ext t
      rcases eq_or_lt_of_le t.2 with ht | ht
      · have : t = 0 := NNReal.eq (by simpa using ht.symm)
        simp [this]
      · simp
    change lebNN (Iic (n : ℝ≥0)) < ⊤
    rw [he]
    apply (measure_union_le _ _).trans_lt
    rw [lebNN_zero_atom, add_zero, lebNN_Ioc]
    exact ENNReal.coe_lt_top
  · rw [sUnion_range]
    refine eq_univ_iff_forall.mpr fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact mem_iUnion_of_mem n hn.le

private theorem testedArcs_intensity {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (hdense : Dense (⋃ n, prefixSpan x n)) {m q : ℕ}
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    let ν := lebNN.prod (lengthMeasure X)
    ν (testedArcs x tests) < ⊤ ∧
      ν.real (testedArcs x tests) =
        cutArcExposure
          (distanceMatrix (m + 1) (fun i : Fin (m + 1) => x i.val)) tests := by
  let T := Finset.univ.sup (fun l : Fin q => (tests l).2.2)
  have hT (l : Fin q) : (tests l).2.2 ≤ T :=
    Finset.le_sup (f := fun l : Fin q => (tests l).2.2) (Finset.mem_univ l)
  let ν := lebNN.prod (lengthMeasure X)
  let A := testedArcs x tests
  let K := stickExhaustionIntensity T (sampledStickSequence x)
  let D := distanceMatrix (m + 1) (fun i : Fin (m + 1) => x i.val)
  let B := rawArcTests D tests
  let F : ℝ≥0 × (ℕ × ℝ) → ℝ≥0 × X := fun p =>
    (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2)
  have hf : Measurable F :=
    measurable_fst.prodMk ((measurable_realizedCutPoint h4 hseg x).comp measurable_snd)
  have htA : A ⊆ Ioc 0 T ×ˢ univ := by
    intro z hz
    obtain ⟨l, hl⟩ := mem_iUnion.mp hz
    exact ⟨⟨hl.1.1, hl.1.2.trans (hT l)⟩, mem_univ _⟩
  let _ : SigmaFinite (lengthMeasure X) := sigmaFinite_lengthMeasure h4 hseg
  let _ : SigmaFinite lebNN := sigmaFinite_time
  have he : ν A = K (F ⁻¹' A) := by
    rw [← Measure.map_apply hf (measurableSet_testedArcs x tests)]
    rw [map_stickExhaustionIntensity h4 hseg x hdense T,
      Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply (measurableSet_testedArcs x tests),
      inter_eq_left.mpr htA]
  have hvalid : ∀ᵐ p ∂K, p.2.2 ∈ Ioo 0 (sampledStickSequence x p.2.1) := by
    rw [show K = Measure.sum (fun k => (lebNN.restrict (Ioc 0 T)).prod
      ((Measure.dirac k).prod (volume.restrict (Ioo 0 (sampledStickSequence x k))))) from rfl,
      Measure.ae_sum_iff]
    intro r
    have hm : MeasurableSet {p : ℕ × ℝ | p.2 ∈ Ioo 0 (sampledStickSequence x p.1)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd
          ((measurable_of_countable (sampledStickSequence x)).comp measurable_fst))
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (hm.preimage measurable_snd)).mpr ?_
    apply ae_of_all
    intro t
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hm).mpr ?_
    rw [ae_dirac_eq, Filter.eventually_pure]
    change ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioo 0 (sampledStickSequence x r)),
      u ∈ Ioo 0 (sampledStickSequence x r)
    exact ae_restrict_mem measurableSet_Ioo
  have hAE : F ⁻¹' A =ᵐ[K] B := by
    filter_upwards [hvalid] with p hp
    obtain ⟨t, r, u⟩ := p
    have h := rawArcTests_atom_iff h4 hseg x tests t r u hp
    exact propext h.symm
  obtain ⟨hfin, hval⟩ : K B < ⊤ ∧ K.real B = cutArcExposure D tests :=
    rawArcTests_intensity h4 x tests T hT
  change ν A < ⊤ ∧ ν.real A = cutArcExposure D tests
  rw [measureReal_def, he, measure_congr hAE]
  exact ⟨hfin, hval⟩

section BrownianProbe

open BrownianCutDistanceLaw (insertJointProbeTimes)

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

private def augmentedArcsSurvive {m q : ℕ} (e : C(unitInterval, ℝ))
    (v w : ℕ → unitInterval) (points : RainSlab → FiniteSlab)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) : Prop :=
  ∀ l, Disjoint
    (RealTree.segment (codedMarks e w (tests l).1.val) (codedMarks e w (tests l).2.1.val))
    (brownianCutLocations e v points (tests l).2.2)

private theorem ae_augmentedArcsSurvive_condLaw
    (hP : IsBrownianCutRainSource P e v points ξ)
    (w : C(unitInterval, ℝ) → (ℕ → unitInterval) → ℕ → unitInterval)
    (hdense : ∀ᵐ ω ∂(P : Measure Ω), Dense
      (⋃ n, prefixSpan (codedMarks (e ω) (w (e ω) (v ω))) n))
    {m q : ℕ} (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (condExpKernel (P : Measure Ω) (excursionMarkMeasurableSpace e v) ω).real
        {ω' | augmentedArcsSurvive (e ω') (v ω') (w (e ω') (v ω')) (points ω') tests} =
      Real.exp (-cutArcExposure
        (brownianRootedInputMatrix m (e ω) (w (e ω) (v ω))) tests) := by
  have hrain := conditional_brownianGeometricRain_isPoissonRandomMeasure
    (P : Measure Ω) e v hP.measurable_excursion hP.measurable_times hP.excursion_law hP.time_law
    hP.independent_excursion_times points ξ hP.measurable_points hP.poisson_slabs
    hP.representation hP.independent_slabs hP.independent_marks_slabs
  have hfibre := ae_condExpKernel_comap_eq (P : Measure Ω)
    (hP.measurable_excursion.prodMk hP.measurable_times)
  filter_upwards [hrain, hfibre, hdense] with ω hr hf hd
  let X := Coding.Space (codedExcursion (e ω))
  let x : ℕ → X := codedMarks (e ω) (v ω)
  let y : ℕ → X := codedMarks (e ω) (w (e ω) (v ω))
  let h4 := Coding.fourPoint (codedExcursion (e ω))
  let hseg := fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1
  let D := brownianRootedInputMatrix m (e ω) (w (e ω) (v ω))
  let B := testedArcs y tests
  let K := condExpKernel (P : Measure Ω) (excursionMarkMeasurableSpace e v) ω
  let N := fun ω' => geometricRainMeasure h4 hseg x (points ω')
  have he : {ω' | augmentedArcsSurvive (e ω') (v ω') (w (e ω') (v ω')) (points ω') tests}
      =ᵐ[K] {ω' | N ω' B = 0} := by
    filter_upwards [hf] with ω' hω'
    have h₁ : e ω' = e ω := congrArg Prod.fst hω'
    have h₂ : v ω' = v ω := congrArg Prod.snd hω'
    change augmentedArcsSurvive (e ω') (v ω') (w (e ω') (v ω')) (points ω') tests =
      (N ω' B = 0)
    rw [h₁, h₂]
    exact propext (geometric_count_zero_iff h4 hseg x y (points ω') tests).symm
  let ν := lebNN.prod (lengthMeasure X)
  obtain ⟨hfin, hexp⟩ : ν B < ⊤ ∧ ν.real B = cutArcExposure D tests :=
    testedArcs_intensity h4 hseg y hd tests
  have hPRM : IsPoissonRandomMeasure K N ν := hr
  rw [measureReal_congr he]
  exact (prm_real_void hPRM (measurableSet_testedArcs y tests) hfin).trans
    (congrArg (fun r : ℝ => Real.exp (-r)) hexp)

private theorem codedMark_exists_after_probe_insertion (m : ℕ) {r : ℕ}
    (u : Fin r → unitInterval) (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) (i : ℕ) :
    ∃ j, codedMarks e (insertJointProbeTimes m u v) j = codedMarks e v i := by
  cases i with
  | zero => exact ⟨0, rfl⟩
  | succ i =>
    by_cases h : i < m
    · exact ⟨i + 1, by simp only [codedMarks, insertJointProbeTimes, dite_eq_left h]⟩
    · have h₁ : ¬i + r < m := by omega
      have h₂ : ¬i + r < m + r := by omega
      exact ⟨i + r + 1, by
        simp only [codedMarks, insertJointProbeTimes, dite_eq_right h₁, dite_eq_right h₂,
          Nat.add_sub_cancel]⟩

private theorem prefixSpan_subset_after_probe_insertion (m : ℕ) {r : ℕ}
    (u : Fin r → unitInterval) (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) :
    (⋃ n, prefixSpan (codedMarks e v) n) ⊆
      ⋃ n, prefixSpan (codedMarks e (insertJointProbeTimes m u v)) n := by
  intro z hz
  simp only [prefixSpan, span, mem_iUnion] at hz ⊢
  obtain ⟨n, i, j, hz⟩ := hz
  obtain ⟨i', hi⟩ := codedMark_exists_after_probe_insertion m u e v i.val
  obtain ⟨j', hj⟩ := codedMark_exists_after_probe_insertion m u e v j.val
  refine ⟨max i' j', ⟨i', Nat.lt_succ_of_le (le_max_left _ _)⟩,
    ⟨j', Nat.lt_succ_of_le (le_max_right _ _)⟩, ?_⟩
  change z ∈ RealTree.segment (codedMarks e (insertJointProbeTimes m u v) i')
    (codedMarks e (insertJointProbeTimes m u v) j')
  simpa only [hi, hj] using hz

private theorem ae_insertedProbesArcsSurvive_condLaw
    (hP : IsBrownianCutRainSource P e v points ξ) {m r q : ℕ}
    (u : Fin r → unitInterval)
    (tests : Fin q → Fin (m + r + 1) × Fin (m + r + 1) × ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (condExpKernel (P : Measure Ω) (excursionMarkMeasurableSpace e v) ω).real
        {ω' | augmentedArcsSurvive (e ω') (v ω') (insertJointProbeTimes m u (v ω'))
          (points ω') tests} =
      Real.exp (-cutArcExposure
        (brownianRootedInputMatrix (m + r) (e ω) (insertJointProbeTimes m u (v ω))) tests) := by
  have hd := ae_of_ae_map hP.measurable_times.aemeasurable
    (by rw [hP.time_law]; exact ae_dense_codedSpan)
  apply ae_augmentedArcsSurvive_condLaw hP (fun _ => insertJointProbeTimes m u) _ tests
  filter_upwards [hd] with ω hω
  exact (hω (e ω)).mono (prefixSpan_subset_after_probe_insertion m u (e ω) (v ω))

/-- The same probe arc family tested against the Brownian geometric cuts. -/
private def brownianProbeArcsSurvive {m q : ℕ} (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab)
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    Prop :=
  ∀ l, Disjoint
    (RealTree.segment (codedMarks e v (tests l).1.val) (codedMarks e v (tests l).2.1.val))
    (brownianCutLocations e v points (tests l).2.2)

/-- Conditional void probabilities on the probe arcs come from the geometric length–time
PRM. The conditioning kernel keeps the excursion and marks. -/
private theorem ae_brownianProbeArcsSurvive_condLaw
    (hP : IsBrownianCutRainSource P e v points ξ) {m q : ℕ}
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (condExpKernel (P : Measure Ω) (excursionMarkMeasurableSpace e v) ω).real
        {ω' | brownianProbeArcsSurvive (e ω') (v ω') (points ω') tests} =
      Real.exp (-cutArcExposure (brownianRootedInputMatrix m (e ω) (v ω)) tests) := by
  have hd := ae_of_ae_map hP.measurable_times.aemeasurable
    (by rw [hP.time_law]; exact ae_dense_codedSpan)
  exact ae_augmentedArcsSurvive_condLaw hP (fun _ v => v)
    (hd.mono fun ω hω => hω (e ω)) tests

/-- Conditional Brownian joint survival with ordinary marks, expressed on the geometric rain. -/
theorem BrownianCutDistanceLaw.ae_brownianJointSurvival_condLaw
    (hP : IsBrownianCutRainSource P e v points ξ) {m q : ℕ}
    (tests : Fin q → Fin (m + 1) × Fin (m + 1) × ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (condExpKernel (P : Measure Ω) (excursionMarkMeasurableSpace e v) ω).real
        {ω' | ∀ l, Disjoint
          (RealTree.segment (codedMarks (e ω') (v ω') (tests l).1.val)
            (codedMarks (e ω') (v ω') (tests l).2.1.val))
          (brownianCutLocations (e ω') (v ω') (points ω') (tests l).2.2)} =
      Real.exp (-cutArcExposure (brownianRootedInputMatrix m (e ω) (v ω)) tests) :=
  ae_brownianProbeArcsSurvive_condLaw hP tests

/-- Conditional Brownian joint survival with inserted coding times, on the original rain. -/
theorem BrownianCutDistanceLaw.ae_insertedJointSurvival_condLaw
    (hP : IsBrownianCutRainSource P e v points ξ) {m r q : ℕ}
    (u : Fin r → unitInterval)
    (tests : Fin q → Fin (m + r + 1) × Fin (m + r + 1) × ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (condExpKernel (P : Measure Ω) (excursionMarkMeasurableSpace e v) ω).real
        {ω' | ∀ l, Disjoint
          (RealTree.segment (codedMarks (e ω') (insertJointProbeTimes m u (v ω')) (tests l).1.val)
            (codedMarks (e ω') (insertJointProbeTimes m u (v ω')) (tests l).2.1.val))
          (brownianCutLocations (e ω') (v ω') (points ω') (tests l).2.2)} =
      Real.exp (-cutArcExposure
        (brownianRootedInputMatrix (m + r) (e ω) (insertJointProbeTimes m u (v ω))) tests) :=
  ae_insertedProbesArcsSurvive_condLaw hP u tests

end BrownianProbe

end

end BGW.Fragmentation
