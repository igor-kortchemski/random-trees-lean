/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLaw
import BGW.Fragmentation.CayleyCutCompensatorAux
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Probes for the integrands in the truncated cut-distance matrices
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

open scoped Classical in
private theorem cayley_mass_eq_probe_integral {n : ℕ} (tree : LabelledTree n)
    (τ : tree.1.edgeSet → ℝ) (a : Fin n) (s : ℝ≥0) :
    ((cayleyComponent tree τ s a).card : ℝ) / n =
      ∫ b, if (cayleyCutGraph tree τ s).Reachable a b then (1 : ℝ) else 0
        ∂Measure.uniformOfFinset (Finset.univ : Finset (Fin n)) := by
  let A := {b | (cayleyCutGraph tree τ s).Reachable a b}
  let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  have hA : MeasurableSet A := Set.to_countable A |>.measurableSet
  change _ = ∫ b, A.indicator (1 : Fin n → ℝ) b ∂μ
  rw [integral_indicator_one hA, measureReal_def, Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.card_univ,
    Fintype.card_fin]
  rfl

open scoped Classical in
private theorem cayley_pair_integrand {n k : ℕ} (tree : LabelledTree n)
    (τ : tree.1.edgeSet → ℝ) (a : Fin (k + 1) → Fin n) (T : ℝ≥0) (i j : Fin (k + 1)) :
    let m (b : Fin n) (s : ℝ) := ((cayleyComponent tree τ s.toNNReal b).card : ℝ) / n
    cayleyTruncatedCutMatrix tree τ a T i.succ j.succ =
      ∫ s in Ioc (0 : ℝ) (T : ℝ),
        if (cayleyCutGraph tree τ s.toNNReal).Reachable (a i) (a j) then 0
        else m (a i) s + m (a j) s := by
  dsimp only [cayleyTruncatedCutMatrix, Fin.cases_succ]
  by_cases h : a i = a j
  · simp [h]
  · rw [ite_eq_right h]
    let S := (cayleySeparationTime tree τ (a i) (a j) : ℝ)
    have hS : 0 ≤ S := NNReal.coe_nonneg _
    have hset : Ioc S (T : ℝ) = Ioc 0 (T : ℝ) ∩ Ioi S := by
      ext t
      simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
      exact ⟨fun ht => ⟨⟨hS.trans_lt ht.1, ht.2⟩, ht.1⟩, fun ht => ⟨ht.2, ht.1.2⟩⟩
    rw [hset, ← setIntegral_indicator measurableSet_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hr := reachable_iff_le_cayleySeparationTime tree τ h s.toNNReal
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1.le] at hr
    change _ ↔ s ≤ S at hr
    by_cases hle : s ≤ S
    · simp [Set.indicator, hr, hle, not_lt.mpr hle]
    · simp [Set.indicator, hr, hle, lt_of_not_ge hle]

open scoped Classical in
private theorem brownian_mass_eq_probe_integral (e : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab) (i : ℕ) (s : ℝ) :
    brownianCutMass e v points i s =
      ∫ u : unitInterval, if Disjoint
        (RealTree.segment (codedMarks e v i) (Coding.projection (codedExcursion e) u))
        (brownianCutLocations e v points s) then (1 : ℝ) else 0 := by
  let X := Coding.Space (codedExcursion e)
  let x : ℕ → X := codedMarks e v
  let P := brownianCutLocations e v points
  let h4 := Coding.fourPoint (codedExcursion e)
  let hseg := fun a b => (Coding.isRealTree (codedExcursion e) a b).1
  let ξ := geometricRainMeasure h4 hseg x points
  let B := {z : X | Disjoint (RealTree.segment (x i) z) (P s)}
  obtain ⟨A, hA, hcover, hcount⟩ :=
    exists_measurableCover_finite_geometricRainMeasure h4 hseg x
  have hm := measurableSet_fullComponent_rainCuts h4 hseg (fun _ : Unit => ξ)
    measurable_const A hA hcover fun _ n => hcount points n
  let C : Set X := {z | z ∈ fullComponent P s (x i)}
  have hC : MeasurableSet C := by
    have hp : P = rainCuts ξ := geometricRain_eq_rainCuts h4 hseg x points
    rw [show C = (fun z : X => (((), s, x i), z)) ⁻¹'
        {q | q.2 ∈ fullComponent (rainCuts (ξ : Measure (ℝ≥0 × X))) q.1.2.1 q.1.2.2}
      from by ext z; simp only [C, hp, mem_preimage, mem_ofPred_eq]]
    exact hm.preimage (measurable_const.prodMk measurable_id)
  have he : B = C := by
    ext z
    exact (mem_fullComponent_iff_disjoint_segment h4 hseg P s (x i) z).symm
  have hB : MeasurableSet B := he.symm ▸ hC
  let pr := Coding.projection (codedExcursion e)
  change _ = ∫ u, (pr ⁻¹' B).indicator (1 : unitInterval → ℝ) u
  rw [integral_indicator_one ((Coding.measurable_projection _) hB)]
  unfold brownianCutMass
  rw [fullComponentMass_eq_measure_arcSurvivors _ h4 hseg]
  change ((Coding.mass (codedExcursion e) : Measure X)).real B = _
  rw [measureReal_def, Coding.mass_apply _ hB, measureReal_def]

open scoped Classical in
private theorem brownian_pair_integrand (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (T : ℝ≥0) {k : ℕ} (i j : Fin (k + 1))
    (hsep : ∀ s : ℝ≥0,
      firstSeparation (brownianCutLocations e v points) (codedMarks e v i.val)
          (codedMarks e v j.val) ≤ (s : ℝ≥0∞) ↔
        ¬Disjoint (RealTree.segment (codedMarks e v i.val) (codedMarks e v j.val))
          (brownianCutLocations e v points s)) :
    brownianTruncatedCutMatrix k T e v points i.succ j.succ =
      ∫ s in Ioc (0 : ℝ) (T : ℝ), if
        Disjoint (RealTree.segment (codedMarks e v i.val) (codedMarks e v j.val))
          (brownianCutLocations e v points s) then 0
        else brownianCutMass e v points i.val s + brownianCutMass e v points j.val s := by
  let S := firstSeparation (brownianCutLocations e v points) (codedMarks e v i.val)
    (codedMarks e v j.val)
  let A := {s : ℝ | S ≤ ENNReal.ofReal s}
  have hA : MeasurableSet A := measurableSet_le measurable_const ENNReal.measurable_ofReal
  change (∫ s in Ioc (0 : ℝ) (T : ℝ) ∩ A, _) = _
  rw [← setIntegral_indicator hA]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have he : s ∈ A ↔ ¬Disjoint
      (RealTree.segment (codedMarks e v i.val) (codedMarks e v j.val))
      (brownianCutLocations e v points s) := by
    change S ≤ (s.toNNReal : ℝ≥0∞) ↔ _
    simpa only [Real.coe_toNNReal _ hs.1.le, S] using hsep s.toNNReal
  simp [Set.indicator, he]

private theorem product_integrals_eq_joint_probe_integral
    {ι U : Type*} [Fintype ι] [MeasurableSpace U] (μ : Measure U) [SigmaFinite μ]
    (T : ι → ℝ≥0) (f : ι → ℝ × U → ℝ) :
    (∏ i, ∫ z, f i z ∂((volume.restrict (Ioc (0 : ℝ) (T i : ℝ))).prod μ)) =
      ∫ z, ∏ i, f i (z i)
        ∂(Measure.pi fun i => (volume.restrict (Ioc (0 : ℝ) (T i : ℝ))).prod μ) :=
  (integral_fintype_prod_eq_prod f).symm

open scoped Classical in
private def arcIndicator (P : Prop) : ℝ := if P then 1 else 0

private theorem arcIndicator_and (P Q : Prop) :
    arcIndicator (P ∧ Q) = arcIndicator P * arcIndicator Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [arcIndicator, hP, hQ]

private theorem arcIndicator_separated (P Q : Prop) :
    arcIndicator (P ∧ ¬ Q) = arcIndicator P - arcIndicator (P ∧ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [arcIndicator, hP, hQ]

private theorem prod_arcIndicator {ι : Type*} (I : Finset ι) (P : ι → Prop) :
    (∏ i ∈ I, arcIndicator (P i)) = arcIndicator (∀ i ∈ I, P i) := by
  classical
  by_cases h : ∀ i ∈ I, P i
  · rw [show arcIndicator (∀ i ∈ I, P i) = 1 by
      unfold arcIndicator
      rw [ite_eq_left h]]
    exact Finset.prod_eq_one fun i hi => by simp [arcIndicator, h i hi]
  · have h' : ∃ i ∈ I, ¬ P i := by push Not at h; exact h
    obtain ⟨i, hi, hni⟩ := h'
    rw [show arcIndicator (∀ i ∈ I, P i) = 0 by simp [arcIndicator, h]]
    exact Finset.prod_eq_zero hi (by simp [arcIndicator, hni])

private theorem prod_separatedProbeIndicators {ι : Type*} (I : Finset ι)
    (probeSurvives pairSurvives : ι → Prop) :
    (∏ i ∈ I, arcIndicator (probeSurvives i ∧ ¬ pairSurvives i)) =
      ∑ J ∈ I.powerset, (-1 : ℝ) ^ J.card * arcIndicator
        ((∀ i ∈ I, probeSurvives i) ∧ ∀ j ∈ J, pairSurvives j) := by
  classical
  simp_rw [arcIndicator_separated]
  rw [Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro J hJ
  have hjI := Finset.mem_powerset.mp hJ
  simp only [prod_arcIndicator, mul_assoc]
  rw [← arcIndicator_and]
  congr 2
  apply propext
  constructor
  · rintro ⟨hi, hj⟩
    refine ⟨fun i hm => ?_, fun j hmem => (hj j hmem).2⟩
    by_cases hmem : i ∈ J
    · exact (hj i hmem).1
    · exact hi i (Finset.mem_sdiff.mpr ⟨hm, hmem⟩)
  · rintro ⟨hi, hj⟩
    exact ⟨fun i hm => hi i (Finset.mem_sdiff.mp hm).1,
      fun j hmem => ⟨hi j (hjI hmem), hj j hmem⟩⟩


namespace BrownianCutDistanceLaw

/-- A signed term in the expansion of a cut entry. It tests a fresh probe from
one marked endpoint and, when specified, also the arc between the marked endpoints. -/
structure CutProbeTerm (k : ℕ) where
  /-- The retained endpoint for the arc to a fresh probe. -/
  mark : Fin (k + 1)
  /-- The optional additional arc between retained endpoints. -/
  pair : Option (Fin (k + 1) × Fin (k + 1))
  /-- The signed coefficient in the inclusion–exclusion expansion. -/
  coefficient : ℝ

/-- The two Boolean indices choose an endpoint and whether to include the pair survival test. -/
def cutProbeTerm {k : ℕ} (i j : Fin (k + 2)) (b : Bool × Bool) : CutProbeTerm k :=
  let root (a : Fin (k + 1)) : CutProbeTerm k := ⟨a, none, if b.1 || b.2 then 0 else 1⟩
  Fin.cases (Fin.cases ⟨0, none, 0⟩ root) (fun a => Fin.cases (root a) fun c =>
    ⟨if b.1 then c else a, if b.2 then some (a, c) else none, if b.2 then -1 else 1⟩) i j

/-- The single-term survival predicate, with fresh endpoints in the right summand. -/
def CutProbeTerm.survives {k : ℕ} {U : Type*} (d : CutProbeTerm k)
    (arc : (Fin (k + 1) ⊕ U) → (Fin (k + 1) ⊕ U) → ℝ → Prop)
    (s : ℝ) (u : U) : Prop :=
  arc (.inl d.mark) (.inr u) s ∧
    d.pair.elim True (fun p => arc (.inl p.1) (.inl p.2) s)


private abbrev cutProbeSingleTimeMeasure (T : ℝ≥0) : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) (T : ℝ))

private theorem measurable_probeTerm_survives {A U : Type*} [MeasurableSpace A]
    [MeasurableSpace U] {k : ℕ}
    (arc : A → (Fin (k + 1) ⊕ U) → (Fin (k + 1) ⊕ U) → ℝ → Prop)
    (hprobe : ∀ i, Measurable (fun z : A × (ℝ × U) => arc z.1 (.inl i) (.inr z.2.2) z.2.1))
    (hpair : ∀ i j, Measurable (fun z : A × ℝ => arc z.1 (.inl i) (.inl j) z.2))
    (d : CutProbeTerm k) :
    Measurable (fun z : A × (ℝ × U) => d.survives (arc z.1) z.2.1 z.2.2) := by
  refine (hprobe d.mark).and ?_
  cases hp : d.pair with
  | none => exact measurable_const
  | some p => exact (hpair p.1 p.2).comp (measurable_fst.prodMk measurable_snd.fst)

open scoped Classical in
/-- The real-valued indicator of an arc survival event. -/
def cutProbeIndicator (p : Prop) : ℝ := if p then 1 else 0

private theorem ite_zero_else_eq_probeIndicator_mul {R S : Prop} [Decidable R]
    (h : S ↔ R) (m : ℝ) : (if R then 0 else m) = cutProbeIndicator (¬ S) * m := by
  by_cases hR : R
  · have hS := h.mpr hR
    simp [cutProbeIndicator, hR, hS]
  · have hS := h.not.mpr hR
    simp [cutProbeIndicator, hR, hS]

private theorem norm_cutProbeIndicator_le (p : Prop) : ‖cutProbeIndicator p‖ ≤ 1 := by
  by_cases hp : p <;> simp [cutProbeIndicator, hp]

private theorem measurable_cutProbeIndicator {A : Type*} [MeasurableSpace A] {p : A → Prop}
    (hp : Measurable p) : Measurable (fun z => cutProbeIndicator (p z)) := by
  classical
  exact Measurable.ite hp.setOf measurable_const measurable_const

private theorem integrable_of_bounded {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f : A → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)

private theorem cut_entry_eq_sum_probe_integrals {A U : Type*} [MeasurableSpace A]
    [MeasurableSpace U] {k : ℕ} (μ : Measure U) [IsFiniteMeasure μ]
    (arc : A → (Fin (k + 1) ⊕ U) → (Fin (k + 1) ⊕ U) → ℝ → Prop)
    (hprobe : ∀ i, Measurable (fun z : A × (ℝ × U) => arc z.1 (.inl i) (.inr z.2.2) z.2.1))
    (hpair : ∀ i j, Measurable (fun z : A × ℝ => arc z.1 (.inl i) (.inl j) z.2))
    (a : A) (T : ℝ≥0) (i j : Fin (k + 2)) :
    let m (i : Fin (k + 1)) (t : ℝ) := ∫ u, cutProbeIndicator (arc a (.inl i) (.inr u) t) ∂μ
    let r (i : Fin (k + 1)) := ∫ t, m i t ∂cutProbeSingleTimeMeasure T
    let p (i j : Fin (k + 1)) := ∫ t,
      cutProbeIndicator (¬ arc a (.inl i) (.inl j) t) * (m i t + m j t) ∂cutProbeSingleTimeMeasure T
    Fin.cases (Fin.cases 0 r) (fun i => Fin.cases (r i) (p i)) i j =
      ∑ b : Bool × Bool, (cutProbeTerm i j b).coefficient *
        ∫ z, cutProbeIndicator ((cutProbeTerm i j b).survives (arc a) z.1 z.2)
          ∂((cutProbeSingleTimeMeasure T).prod μ) := by
  classical
  let W (d : CutProbeTerm k) (z : ℝ × U) := cutProbeIndicator (d.survives (arc a) z.1 z.2)
  have hW (d : CutProbeTerm k) : Measurable (W d) :=
    (measurable_cutProbeIndicator (measurable_probeTerm_survives arc hprobe hpair d)).comp
      (measurable_const.prodMk measurable_id)
  have hWi (d : CutProbeTerm k) : Integrable (W d) ((cutProbeSingleTimeMeasure T).prod μ) :=
    integrable_of_bounded (hW d) fun _ => norm_cutProbeIndicator_le _
  have hWu (d : CutProbeTerm k) (t : ℝ) : Integrable (fun u => W d (t, u)) μ :=
    integrable_of_bounded ((hW d).comp (measurable_const.prodMk measurable_id))
      fun _ => norm_cutProbeIndicator_le _
  have hroot (i : Fin (k + 1)) :
      (∫ t, ∫ u, cutProbeIndicator (arc a (.inl i) (.inr u) t) ∂μ ∂cutProbeSingleTimeMeasure T) =
        ∫ z, W ⟨i, none, 1⟩ z ∂((cutProbeSingleTimeMeasure T).prod μ) := by
    rw [integral_prod _ (hWi _)]
    simp [W, CutProbeTerm.survives]
  have hsplit (i j l : Fin (k + 1)) :
      (∫ t, cutProbeIndicator (¬ arc a (.inl i) (.inl j) t) *
        (∫ u, cutProbeIndicator (arc a (.inl l) (.inr u) t) ∂μ) ∂cutProbeSingleTimeMeasure T) =
      (∫ z, W ⟨l, none, 1⟩ z ∂((cutProbeSingleTimeMeasure T).prod μ)) -
        ∫ z, W ⟨l, some (i, j), -1⟩ z ∂((cutProbeSingleTimeMeasure T).prod μ) := by
    rw [← integral_sub (hWi _) (hWi _)]
    let G := W ⟨l, none, 1⟩ - W ⟨l, some (i, j), -1⟩
    change _ = ∫ z, G z ∂((cutProbeSingleTimeMeasure T).prod μ)
    rw [integral_prod G ((hWi _).sub (hWi _))]
    congr 1
    funext t
    simp only [G, Pi.sub_apply]
    rw [integral_sub (hWu _ _) (hWu _ _)]
    by_cases h : arc a (.inl i) (.inl j) t <;>
      simp [W, CutProbeTerm.survives, cutProbeIndicator, h]
  have hmi (i j l : Fin (k + 1)) :
      Integrable (fun t => cutProbeIndicator (¬ arc a (.inl i) (.inl j) t) *
        (∫ u, cutProbeIndicator (arc a (.inl l) (.inr u) t) ∂μ)) (cutProbeSingleTimeMeasure T) := by
    apply (((hWi ⟨l, none, 1⟩).sub (hWi ⟨l, some (i, j), -1⟩)).integral_prod_left).congr
    apply ae_of_all
    intro t
    simp only [Pi.sub_apply]
    rw [integral_sub (hWu _ _) (hWu _ _)]
    by_cases h : arc a (.inl i) (.inl j) t <;>
      simp [W, CutProbeTerm.survives, cutProbeIndicator, h]
  have hp (i j : Fin (k + 1)) :
      (∫ t, cutProbeIndicator (¬ arc a (.inl i) (.inl j) t) *
        ((∫ u, cutProbeIndicator (arc a (.inl i) (.inr u) t) ∂μ) +
          ∫ u, cutProbeIndicator (arc a (.inl j) (.inr u) t) ∂μ) ∂cutProbeSingleTimeMeasure T) =
      ((∫ z, W ⟨i, none, 1⟩ z ∂((cutProbeSingleTimeMeasure T).prod μ)) -
        ∫ z, W ⟨i, some (i, j), -1⟩ z ∂((cutProbeSingleTimeMeasure T).prod μ)) +
      ((∫ z, W ⟨j, none, 1⟩ z ∂((cutProbeSingleTimeMeasure T).prod μ)) -
        ∫ z, W ⟨j, some (i, j), -1⟩ z ∂((cutProbeSingleTimeMeasure T).prod μ)) := by
    simp_rw [mul_add]
    rw [integral_add (hmi i j i) (hmi i j j), hsplit, hsplit]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  refine Fin.cases ?_ (fun u => ?_) i
  · refine Fin.cases ?_ (fun v => ?_) j
    · simp [cutProbeTerm]
    · simpa [cutProbeTerm, W] using hroot v
  · refine Fin.cases ?_ (fun v => ?_) j
    · simpa [cutProbeTerm, W] using hroot u
    · simp only [cutProbeTerm, Fin.cases_succ, Bool.false_eq_true, ite_false, ite_true,
        one_mul, neg_mul, W] at hp ⊢
      rw [hp]
      ring


/-- The product of the time measures for all entries of a mixed moment. -/
abbrev cutProbeTimeMeasure {r : ℕ} (T : Fin r → ℝ≥0) : Measure (Fin r → ℝ) :=
  Measure.pi fun i => volume.restrict (Ioc (0 : ℝ) (T i : ℝ))

private theorem measurable_probeFamily {A U : Type*} [MeasurableSpace A]
    [MeasurableSpace U] {k r : ℕ}
    (arc : A → (Fin (k + 1) ⊕ U) → (Fin (k + 1) ⊕ U) → ℝ → Prop)
    (hprobe : ∀ i, Measurable (fun z : A × (ℝ × U) => arc z.1 (.inl i) (.inr z.2.2) z.2.1))
    (hpair : ∀ i j, Measurable (fun z : A × ℝ => arc z.1 (.inl i) (.inl j) z.2))
    (d : Fin r → CutProbeTerm k) :
    Measurable (fun z : A × ((Fin r → ℝ) × (Fin r → U)) =>
      ∀ i, (d i).survives (arc z.1) (z.2.1 i) (z.2.2 i)) :=
  by
  apply Measurable.forall
  intro i
  have hz : Measurable (fun z : A × ((Fin r → ℝ) × (Fin r → U)) =>
      (z.1, z.2.1 i, z.2.2 i)) :=
    measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd.snd))
  exact (measurable_probeTerm_survives arc hprobe hpair (d i)).comp hz

/-- The annealed weighted survival test after integrating the fresh probes and test times. -/
def cutProbeIntegral {A U : Type*} [MeasurableSpace A] [MeasurableSpace U] {k r : ℕ}
    (μ : Measure A) (ν : Measure U) (T : Fin r → ℝ≥0)
    (arc : A → (Fin (k + 1) ⊕ U) → (Fin (k + 1) ⊕ U) → ℝ → Prop)
    (w : A → ℝ) (d : Fin r → CutProbeTerm k) : ℝ :=
  ∫ t, ∫ u, ∫ a, w a * cutProbeIndicator (∀ i, (d i).survives (arc a) (t i) (u i)) ∂μ
    ∂(Measure.pi fun _ : Fin r => ν) ∂cutProbeTimeMeasure T

private def cutProbeEntry {U : Type*} [MeasurableSpace U] {k : ℕ} (ν : Measure U)
    (arc : (Fin (k + 1) ⊕ U) → (Fin (k + 1) ⊕ U) → ℝ → Prop)
    (T : ℝ≥0) : Fin (k + 2) → Fin (k + 2) → ℝ :=
  let m (i : Fin (k + 1)) (t : ℝ) := ∫ u, cutProbeIndicator (arc (.inl i) (.inr u) t) ∂ν
  let root (i : Fin (k + 1)) := ∫ t, m i t ∂cutProbeSingleTimeMeasure T
  let pair (i j : Fin (k + 1)) := ∫ t, cutProbeIndicator (¬ arc (.inl i) (.inl j) t) *
    (m i t + m j t) ∂cutProbeSingleTimeMeasure T
  Fin.cases (Fin.cases 0 root) (fun i => Fin.cases (root i) (pair i))

/-- Finite inclusion–exclusion followed by Fubini, with one independent probe and time
for each factor. The entry identities may hold almost surely under the input law. -/
private theorem integral_cut_moment_eq_sum {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
    {k r : ℕ} (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure U) [IsFiniteMeasure ν]
    (T : Fin r → ℝ≥0) (i j : Fin r → Fin (k + 2))
    (arc : A → (Fin (k + 1) ⊕ U) → (Fin (k + 1) ⊕ U) → ℝ → Prop)
    (hprobe : ∀ i, Measurable (fun z : A × (ℝ × U) => arc z.1 (.inl i) (.inr z.2.2) z.2.1))
    (hpair : ∀ i j, Measurable (fun z : A × ℝ => arc z.1 (.inl i) (.inl j) z.2))
    (w : A → ℝ) (hw : Measurable w) (C : ℝ) (hC : ∀ a, ‖w a‖ ≤ C)
    (entry : Fin r → A → ℝ)
    (he : ∀ᵐ a ∂μ, ∀ l, entry l a = cutProbeEntry ν (arc a) (T l) (i l) (j l)) :
    (∫ a, w a * ∏ l, entry l a ∂μ) =
      ∑ b : Fin r → Bool × Bool,
        (∏ l, (cutProbeTerm (i l) (j l) (b l)).coefficient) *
          cutProbeIntegral μ ν T arc w (fun l => cutProbeTerm (i l) (j l) (b l)) := by
  classical
  let V := cutProbeTimeMeasure T
  let _ : IsFiniteMeasure V := inferInstanceAs (IsFiniteMeasure (cutProbeTimeMeasure T))
  let U' := Measure.pi fun _ : Fin r => ν
  let _ : IsFiniteMeasure U' := inferInstanceAs
    (IsFiniteMeasure (Measure.pi fun _ : Fin r => ν))
  let W (d : Fin r → CutProbeTerm k) (z : A × ((Fin r → ℝ) × (Fin r → U))) :=
    w z.1 * cutProbeIndicator (∀ l, (d l).survives (arc z.1) (z.2.1 l) (z.2.2 l))
  have hW (d : Fin r → CutProbeTerm k) : Measurable (W d) :=
    (hw.comp measurable_fst).mul
      (measurable_cutProbeIndicator (measurable_probeFamily arc hprobe hpair d))
  have hWi (d : Fin r → CutProbeTerm k) : Integrable (W d) (μ.prod (V.prod U')) :=
    integrable_of_bounded (hW d) fun z => by
      rw [show W d z = _ from rfl, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_cutProbeIndicator_le _)).trans (hC z.1)
  have heq (a : A) (d : Fin r → CutProbeTerm k) :
      w a * (∏ l, ∫ z, cutProbeIndicator ((d l).survives (arc a) z.1 z.2)
        ∂((cutProbeSingleTimeMeasure (T l)).prod ν)) =
      ∫ z, W d (a, z) ∂(V.prod U') := by
    rw [product_integrals_eq_joint_probe_integral, ← integral_const_mul]
    have hmp := measurePreserving_arrowProdEquivProdArrow ℝ U (Fin r)
      (fun l => cutProbeSingleTimeMeasure (T l)) (fun _ => ν)
    let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ U (Fin r)
    rw [← hmp.integral_comp E.measurableEmbedding]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    change w a * (∏ l, arcIndicator ((d l).survives (arc a) (z l).1 (z l).2)) =
      w a * arcIndicator (∀ l, (d l).survives (arc a) (z l).1 (z l).2)
    rw [prod_arcIndicator]
    simp
  calc
    _ = ∫ a, ∑ b : Fin r → Bool × Bool,
        (∏ l, (cutProbeTerm (i l) (j l) (b l)).coefficient) *
          (∫ z, W (fun l => cutProbeTerm (i l) (j l) (b l)) (a, z) ∂(V.prod U')) ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with a ha
      simp only [ha, cutProbeEntry, cut_entry_eq_sum_probe_integrals ν arc hprobe hpair]
      rw [Fintype.prod_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.prod_mul_distrib, mul_left_comm, heq]
    _ = _ := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro b _
        rw [integral_const_mul]
        congr 1
        rw [integral_integral_swap (hWi _)]
        exact integral_prod _ (hWi _).integral_prod_right
      · intro b _
        exact (hWi _).integral_prod_left.const_mul _

/-- Finite arc survival, with coordinates in the retained prefix and fresh uniform labels. -/
def cayleyCutProbeArc {n k p : ℕ} (hn : 0 < n) (x : CayleyMarkedInput n (k + p))
    (i j : Fin (k + 1) ⊕ Fin n) (s : ℝ) : Prop :=
  let a := Sum.elim (fun i : Fin (k + 1) => cayleyRootedMarks hn x (Fin.castLE (by omega) i)) id
  (cayleyCutGraph x.1 (fun e => x.2.2 (.inl e.val)) s.toNNReal).Reachable (a i) (a j)

private theorem measurable_cayleyCutProbeArc {A : Type*} [MeasurableSpace A] {n k p : ℕ}
    (hn : 0 < n) {x : A → CayleyMarkedInput n (k + p)} (hx : Measurable x)
    {i j : A → Fin (k + 1) ⊕ Fin n} (hi : Measurable i) (hj : Measurable j)
    {s : A → ℝ} (hs : Measurable s) :
    Measurable (fun z => cayleyCutProbeArc hn (x z) (i z) (j z) (s z)) := by
  classical
  let eval (z : A) (b : Fin (k + 1) ⊕ Fin n) : Fin n :=
    b.elim (fun l => cayleyRootedMarks hn (x z) (Fin.castLE (by omega) l)) id
  have heval (b : Fin (k + 1) ⊕ Fin n) : Measurable (fun z => eval z b) := by
    rcases b with b | b
    · change Measurable (fun z => cayleyRootedMarks hn (x z)
        (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right k p)) b))
      generalize (Fin.castLE (Nat.succ_le_succ (Nat.le_add_right k p)) b) = b'
      refine Fin.cases measurable_const (fun l => ?_) b'
      exact (measurable_pi_apply l).comp hx.snd.fst
    · exact measurable_const
  have heval' (b : A → Fin (k + 1) ⊕ Fin n) (hb : Measurable b) :
      Measurable (fun z => eval z (b z)) := by
    intro S hS
    have heq : (fun z => eval z (b z)) ⁻¹' S =
        ⋃ l : Fin (k + 1) ⊕ Fin n, (b ⁻¹' {l}) ∩ ((fun z => eval z l) ⁻¹' S) := by
      ext z
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun hz => ⟨b z, rfl, hz⟩, by rintro ⟨l, rfl, hz⟩; exact hz⟩
    rw [heq]
    apply MeasurableSet.iUnion
    intro l
    apply MeasurableSet.inter _ (heval l hS)
    apply hb
    rcases l with l | l <;> simp [measurableSet_sum_iff]
  let G (tree : LabelledTree n) (z : A) :=
    cayleyCutGraph tree (fun e => (x z).2.2 (.inl e.val)) (s z).toNNReal
  have hG (tree : LabelledTree n) (u w : Fin n) :
      Measurable (fun z => (G tree z).Reachable u w) := by
    apply CayleyCutCompensatorAux.measurable_reachable
    intro a b
    change Measurable (fun z => (tree.1.deleteEdges ((fun e : tree.1.edgeSet => e.val) ''
      {e | ((x z).2.2 (.inl e.val)).toNNReal < (s z).toNNReal})).Adj a b)
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_image, mem_ofPred_eq]
    refine measurable_const.and (Measurable.exists fun e => ?_).not
    have hc := (measurable_pi_apply (.inl e.val : CayleyClockLabel n)).comp hx.snd.snd
    exact (hc.real_toNNReal.lt hs.real_toNNReal).and measurable_const
  have heq (z : A) : cayleyCutProbeArc hn (x z) (i z) (j z) (s z) ↔
      ∃ (tree : LabelledTree n) (u w : Fin n),
        (x z).1 = tree ∧ eval z (i z) = u ∧ eval z (j z) = w ∧ (G tree z).Reachable u w := by
    constructor
    · exact fun hz => ⟨_, _, _, rfl, rfl, rfl, hz⟩
    · rintro ⟨tree, u, w, rfl, rfl, rfl, hz⟩
      exact hz
  simp_rw [heq]
  exact Measurable.exists fun tree => Measurable.exists fun u => Measurable.exists fun w =>
    (hx.fst.eq_const tree).and (((heval' i hi).eq_const u).and
      (((heval' j hj).eq_const w).and (hG tree u w)))

/-- Brownian arc survival on the original rain, allowing fresh coding times as endpoints. -/
def brownianCutProbeArc {k : ℕ} (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (i j : Fin (k + 1) ⊕ unitInterval) (s : ℝ) : Prop :=
  let a := Sum.elim (fun l : Fin (k + 1) => markTime v l.val) id
  arcCount e v points (a i) (a j) s = 0

/-- The countable slab test is equivalent to geometric arc survival. -/
theorem brownianCutProbeArc_iff {k : ℕ} (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (i j : Fin (k + 1) ⊕ unitInterval) (s : ℝ) :
    brownianCutProbeArc e v points i j s ↔
      let g := codedExcursion e
      let a := Sum.elim (fun l : Fin (k + 1) => codedMarks e v l.val) (Coding.projection g)
      Disjoint (RealTree.segment (a i) (a j)) (brownianCutLocations e v points s) := by
  let g := codedExcursion e
  let t := Sum.elim (fun l : Fin (k + 1) => markTime v l.val) id
  let a := Sum.elim (fun l : Fin (k + 1) => codedMarks e v l.val) (Coding.projection g)
  have he (l) : Coding.projection g (t l) = a l :=
    Sum.rec (fun l => projection_markTime e v l.val) (fun _ => rfl) l
  change arcCount e v points (t i) (t j) s = 0 ↔
    Disjoint (RealTree.segment (a i) (a j)) (brownianCutLocations e v points s)
  unfold arcCount
  rw [he i, he j]
  exact geomMeasure_arcStrip_eq_zero_iff _ _ _ _ _ _ _

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

private theorem measurable_brownianCutProbeArc_inl_inr (hP : IsBrownianCutRainSource P e v points ξ)
    {k : ℕ} (i : Fin (k + 1)) :
    Measurable (fun z : Ω × (ℝ × unitInterval) =>
      brownianCutProbeArc (e z.1) (v z.1) (points z.1) (.inl i) (.inr z.2.2) z.2.1) :=
  (measurable_arcCount (hP.measurable_excursion.comp measurable_fst)
    (hP.measurable_times.comp measurable_fst)
    (fun q => (hP.measurable_points q).comp measurable_fst)
    (((measurable_markTime i.val).comp hP.measurable_times).comp measurable_fst)
    measurable_snd.snd measurable_snd.fst).eq_const 0

private theorem measurable_brownianCutProbeArc_inl_inl (hP : IsBrownianCutRainSource P e v points ξ)
    {k : ℕ} (i j : Fin (k + 1)) :
    Measurable (fun z : Ω × ℝ =>
      brownianCutProbeArc (e z.1) (v z.1) (points z.1) (.inl i) (.inl j) z.2) :=
  (measurable_arcCount (hP.measurable_excursion.comp measurable_fst)
    (hP.measurable_times.comp measurable_fst)
    (fun q => (hP.measurable_points q).comp measurable_fst)
    (((measurable_markTime i.val).comp hP.measurable_times).comp measurable_fst)
    (((measurable_markTime j.val).comp hP.measurable_times).comp measurable_fst)
    measurable_snd).eq_const 0

end

/-- Uniform fresh labels turn each discrete cut entry into its probe expansion. -/
theorem integral_cayleyCut_moment_eq_sum {n k p r : ℕ} (hn : 0 < n)
    (T : Fin r → ℝ≥0) (i j : Fin r → Fin (k + 2))
    (w : CayleyMarkedInput n (k + p) → ℝ) (hw : Measurable w) (C : ℝ)
    (hC : ∀ a, ‖w a‖ ≤ C) :
    (∫ x, w x * (∏ l, cayleyTruncatedCutMatrix x.1 (fun e => x.2.2 (.inl e.val))
        (fun a => cayleyRootedMarks hn x (Fin.castLE (by omega) a)) (T l) (i l) (j l))
        ∂cayleyMarkedInputMeasure n (k + p)) =
      ∑ b : Fin r → Bool × Bool,
        (∏ l, (cutProbeTerm (i l) (j l) (b l)).coefficient) *
          cutProbeIntegral (cayleyMarkedInputMeasure n (k + p))
            (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) T (cayleyCutProbeArc hn)
            w (fun l => cutProbeTerm (i l) (j l) (b l)) := by
  classical
  let _ := isProbabilityMeasure_cayleyMarkedInputMeasure hn (k + p)
  let U := Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : IsProbabilityMeasure U := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast
      (Finset.card_ne_zero.mpr Finset.univ_nonempty)) (ENNReal.natCast_ne_top _)⟩
  refine integral_cut_moment_eq_sum _ U T i j (cayleyCutProbeArc hn)
    (fun a => measurable_cayleyCutProbeArc hn measurable_fst measurable_const
      (measurable_inr.comp measurable_snd.snd) measurable_snd.fst)
    (fun a b => measurable_cayleyCutProbeArc hn measurable_fst measurable_const
      measurable_const measurable_snd) w hw C hC _ ?_
  refine ae_of_all _ fun x l => ?_
  let a (i : Fin (k + 1)) := cayleyRootedMarks hn x (Fin.castLE (by omega) i)
  let τ (e : x.1.1.edgeSet) := x.2.2 (.inl e.val)
  have hm (i : Fin (k + 1)) (s : ℝ) :
      (∫ u, cutProbeIndicator (cayleyCutProbeArc hn x (.inl i) (.inr u) s) ∂U) =
        ((cayleyComponent x.1 τ s.toNNReal (a i)).card : ℝ) / n :=
    (cayley_mass_eq_probe_integral x.1 τ (a i) s.toNNReal).symm
  simp only [cutProbeEntry, hm]
  generalize i l = u, j l = v
  refine Fin.cases ?_ (fun u => ?_) u
  · exact Fin.cases rfl (fun _ => rfl) v
  · refine Fin.cases rfl (fun v => ?_) v
    rw [cayley_pair_integrand]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    let R := (cayleyCutGraph x.1 τ s.toNNReal).Reachable (a u) (a v)
    change (if R then 0 else _) = cutProbeIndicator (¬ R) * _
    exact ite_zero_else_eq_probeIndicator_mul Iff.rfl _

section
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

private theorem integral_brownianCutProbeArc {k : ℕ} (f : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab) (a : Fin (k + 1)) (s : ℝ) :
    (∫ u, cutProbeIndicator (brownianCutProbeArc f v points (.inl a) (.inr u) s)) =
      brownianCutMass f v points a.val s := by
  classical
  let S := {u | arcCount f v points (markTime v a.val) u s = 0}
  have hc : Measurable (fun u : unitInterval => arcCount f v points (markTime v a.val) u s) :=
    measurable_arcCount (e := fun _ => f) (v := fun _ => v) (points := fun _ => points)
      (a := fun _ => markTime v a.val) (b := id) (s := fun _ => s)
      measurable_const measurable_const (fun _ => measurable_const) measurable_const
      measurable_id measurable_const
  have hS : MeasurableSet S := (hc.eq_const 0).setOf
  change (∫ u, S.indicator (1 : unitInterval → ℝ) u) = _
  rw [integral_indicator_one hS]
  exact (brownianCutMass_eq_probe f v points a.val s).symm

open scoped Classical in
private theorem brownian_pair_eq_probe_integral (f : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab) (T : ℝ≥0)
    {k : ℕ} (a b : Fin (k + 1)) :
    let mass (s : ℝ) := brownianCutMass f v points a.val s + brownianCutMass f v points b.val s
    (∫ s in Ioc (0 : ℝ) (T : ℝ), if
      Disjoint (RealTree.segment (codedMarks f v a.val) (codedMarks f v b.val))
        (brownianCutLocations f v points s) then 0 else mass s) =
      ∫ s in Ioc (0 : ℝ) (T : ℝ),
        cutProbeIndicator (¬ brownianCutProbeArc f v points (.inl a) (.inl b) s) * mass s := by
  dsimp only
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  have h := brownianCutProbeArc_iff f v points (.inl a) (.inl b) s
  exact ite_zero_else_eq_probeIndicator_mul h _

private theorem brownian_truncated_eq_probeEntry (f : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab) (T : ℝ≥0) {k : ℕ}
    (a b : Fin (k + 2))
    (hsep : ∀ (i j : ℕ) (s : ℝ≥0),
      let x := codedMarks f v
      let cuts := brownianCutLocations f v points
      firstSeparation cuts (x i) (x j) ≤ (s : ℝ≥0∞) ↔
        ¬ Disjoint (RealTree.segment (x i) (x j)) (cuts s)) :
    brownianTruncatedCutMatrix k T f v points a b =
      cutProbeEntry volume (brownianCutProbeArc f v points) T a b := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
    · simp only [brownianTruncatedCutMatrix, cutProbeEntry, Fin.cases_zero]
    · simp only [brownianTruncatedCutMatrix, cutProbeEntry, Fin.cases_zero, Fin.cases_succ,
        integral_brownianCutProbeArc]
  · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
    · simp only [brownianTruncatedCutMatrix, cutProbeEntry, Fin.cases_zero, Fin.cases_succ,
        integral_brownianCutProbeArc]
    · refine (brownian_pair_integrand f v points T a b (hsep a.val b.val)).trans ?_
      refine (brownian_pair_eq_probe_integral f v points T a b).trans ?_
      simp only [cutProbeEntry, Fin.cases_succ, integral_brownianCutProbeArc]

/-- Fresh uniform coding times give the probe expansion on the original Brownian rain. -/
theorem integral_brownianCut_moment_eq_sum (hP : IsBrownianCutRainSource P e v points ξ)
    {k r : ℕ} (T : Fin r → ℝ≥0) (i j : Fin r → Fin (k + 2))
    (w : Ω → ℝ) (hw : Measurable w) (C : ℝ) (hC : ∀ a, ‖w a‖ ≤ C):
    (∫ ω, w ω * (∏ l, brownianTruncatedCutMatrix k (T l) (e ω) (v ω) (points ω) (i l) (j l))
        ∂(P : Measure Ω)) =
      ∑ b : Fin r → Bool × Bool,
        (∏ l, (cutProbeTerm (i l) (j l) (b l)).coefficient) *
          cutProbeIntegral (P : Measure Ω) volume T
            (fun ω => brownianCutProbeArc (e ω) (v ω) (points ω))
            w (fun l => cutProbeTerm (i l) (j l) (b l)) := by
  classical
  refine integral_cut_moment_eq_sum _ volume T i j
    (fun ω => brownianCutProbeArc (e ω) (v ω) (points ω))
    (measurable_brownianCutProbeArc_inl_inr hP) (measurable_brownianCutProbeArc_inl_inl hP)
    w hw C hC _ ?_
  filter_upwards [ae_brownianFirstSeparation_le_iff hP] with ω hsep l
  exact brownian_truncated_eq_probeEntry (e ω) (v ω) (points ω) (T l) (i l) (j l) hsep

end

/-- A weighted survival test after averaging the fresh endpoints, at a fixed time vector. -/
def cutProbeAtTime {A U : Type*} [MeasurableSpace A] [MeasurableSpace U] {k r : ℕ}
    (μ : Measure A) (ν : Measure U)
    (arc : A → (Fin (k + 1) ⊕ U) → (Fin (k + 1) ⊕ U) → ℝ → Prop)
    (w : A → ℝ) (d : Fin r → CutProbeTerm k) (t : Fin r → ℝ) : ℝ :=
  ∫ u, ∫ a, w a * cutProbeIndicator (∀ i, (d i).survives (arc a) (t i) (u i)) ∂μ
    ∂(Measure.pi fun _ : Fin r => ν)

private theorem measurable_cutProbeAtTime {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
    {k r : ℕ} (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure U) [IsFiniteMeasure ν]
    (arc : A → (Fin (k + 1) ⊕ U) → (Fin (k + 1) ⊕ U) → ℝ → Prop)
    (hprobe : ∀ i, Measurable (fun z : A × (ℝ × U) => arc z.1 (.inl i) (.inr z.2.2) z.2.1))
    (hpair : ∀ i j, Measurable (fun z : A × ℝ => arc z.1 (.inl i) (.inl j) z.2))
    (w : A → ℝ) (hw : Measurable w) (d : Fin r → CutProbeTerm k) :
    Measurable (cutProbeAtTime μ ν arc w d) := by
  let W (z : A × ((Fin r → ℝ) × (Fin r → U))) :=
    w z.1 * cutProbeIndicator (∀ l, (d l).survives (arc z.1) (z.2.1 l) (z.2.2 l))
  have hW : Measurable W := (hw.comp measurable_fst).mul
    (measurable_cutProbeIndicator (measurable_probeFamily arc hprobe hpair d))
  have h := (hW.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
  exact ((h.integral_prod_right' (ν := μ)).integral_prod_right'
    (ν := Measure.pi fun _ : Fin r => ν)).measurable

private theorem norm_cutProbeAtTime_le {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
    {k r : ℕ} (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure U) [IsProbabilityMeasure ν]
    (arc : A → (Fin (k + 1) ⊕ U) → (Fin (k + 1) ⊕ U) → ℝ → Prop)
    (w : A → ℝ) (C : ℝ) (hC : ∀ a, ‖w a‖ ≤ C) (d : Fin r → CutProbeTerm k) (t : Fin r → ℝ) :
    ‖cutProbeAtTime μ ν arc w d t‖ ≤ C := by
  unfold cutProbeAtTime
  refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun u => ?_)).trans_eq (by simp)
  refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun a => ?_)).trans_eq (by simp)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_cutProbeIndicator_le _)).trans (hC a)

private theorem measurable_cayleyCutProbeArc_inl_inr {n k p : ℕ} (hn : 0 < n)
    (i : Fin (k + 1)) :
    Measurable (fun z : CayleyMarkedInput n (k + p) × (ℝ × Fin n) =>
      cayleyCutProbeArc hn z.1 (.inl i) (.inr z.2.2) z.2.1) :=
  measurable_cayleyCutProbeArc hn measurable_fst measurable_const
    (measurable_inr.comp measurable_snd.snd) measurable_snd.fst

private theorem measurable_cayleyCutProbeArc_inl_inl {n k p : ℕ} (hn : 0 < n)
    (i j : Fin (k + 1)) :
    Measurable (fun z : CayleyMarkedInput n (k + p) × ℝ =>
      cayleyCutProbeArc hn z.1 (.inl i) (.inl j) z.2) :=
  measurable_cayleyCutProbeArc hn measurable_fst measurable_const
    measurable_const measurable_snd

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab}

/-- The fixed-time annealed survival limits imply convergence after time integration. -/
theorem tendsto_cutProbeIntegral_of_fixedTime
    {k p r : ℕ} (T : Fin r → ℝ≥0) (d : Fin r → CutProbeTerm k)
    (w : ∀ n : ℕ, CayleyMarkedInput (n + 1) (k + p) → ℝ)
    (hw : ∀ n, Measurable (w n)) (w' : Ω → ℝ) (C : ℝ) (hC : ∀ n x, ‖w n x‖ ≤ C)
    (hlim : ∀ t : Fin r → ℝ, Tendsto (fun n : ℕ =>
      cutProbeAtTime (cayleyMarkedInputMeasure (n + 1) (k + p))
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1))))
        (cayleyCutProbeArc (Nat.zero_lt_succ n)) (w n) d t) atTop
      (𝓝 (cutProbeAtTime (P : Measure Ω) volume
        (fun ω => brownianCutProbeArc (e ω) (v ω) (points ω)) w' d t))) :
    Tendsto (fun n : ℕ =>
      cutProbeIntegral (cayleyMarkedInputMeasure (n + 1) (k + p))
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))) T
        (cayleyCutProbeArc (Nat.zero_lt_succ n)) (w n) d) atTop
      (𝓝 (cutProbeIntegral (P : Measure Ω) volume T
        (fun ω => brownianCutProbeArc (e ω) (v ω) (points ω)) w' d)) := by
  let U (n : ℕ) := Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))
  let _ (n : ℕ) : IsProbabilityMeasure (U n) := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast
      (Finset.card_ne_zero.mpr Finset.univ_nonempty)) (ENNReal.natCast_ne_top _)⟩
  let _ (n : ℕ) : IsProbabilityMeasure (cayleyMarkedInputMeasure (n + 1) (k + p)) :=
    isProbabilityMeasure_cayleyMarkedInputMeasure (Nat.zero_lt_succ n) (k + p)
  apply tendsto_integral_of_dominated_convergence (fun _ => C) _ (integrable_const _) _
    (ae_of_all _ hlim)
  · intro n
    exact (measurable_cutProbeAtTime _ (U n) _
      (measurable_cayleyCutProbeArc_inl_inr _) (measurable_cayleyCutProbeArc_inl_inl _)
      _ (hw n) d).aestronglyMeasurable
  · intro n
    exact ae_of_all _ (norm_cutProbeAtTime_le _ (U n) _ _ _ (hC n) d)

end

end BrownianCutDistanceLaw


end

end BGW.Fragmentation
