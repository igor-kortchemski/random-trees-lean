/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawConditional

/-!
# Attainment of first separation and measurability of the Brownian mass integrals
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory BrownianCutDistanceLaw
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Probability
open scoped ENNReal NNReal

noncomputable section

private theorem firstSeparation_le_iff_of_finite {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (points : RainSlab → FiniteSlab) (a b : X)
    (hfin : ∀ n : ℕ, geometricRainMeasure h4 hseg x points (arcStrip a b n) ≠ ⊤)
    (huncut : ∀ n : ℕ, b ∉ geometricRain h4 hseg x points n) (s : ℝ≥0) :
    firstSeparation (geometricRain h4 hseg x points) a b ≤ (s : ℝ≥0∞) ↔
      ¬ Disjoint (segment a b) (geometricRain h4 hseg x points s) := by
  let cuts := geometricRain h4 hseg x points
  let ζ := geometricRainMeasure h4 hseg x points
  have hsep (t : ℝ) :
      fullComponent cuts t a ≠ fullComponent cuts t b ↔ ¬ Disjoint (segment a b) (cuts t) := by
    have hmem := mem_fullComponent_iff_disjoint_segment h4 hseg cuts t a b
    have hnmem : b ∉ cuts t := by
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact fun h => huncut n (geometricRain_mono h4 hseg x points hn.le h)
    constructor
    · exact fun h hd => h (connectedComponentIn_eq (hmem.mpr hd))
    · intro hd heq
      apply hd
      exact hmem.mp (heq ▸ mem_connectedComponentIn (F := (cuts t)ᶜ) hnmem)
  constructor
  · intro hs hdis
    let t (n : ℕ) := (s : ℝ) + 1 / ((n : ℝ) + 1)
    have hgt (n : ℕ) : (s : ℝ) < t n :=
      lt_add_of_pos_right _ (by positivity)
    have hanti : Antitone t := by
      intro i j hij
      dsimp [t]
      gcongr
    have hlim : Tendsto t atTop (𝓝 (s : ℝ)) := by
      simpa only [add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (s : ℝ)
    have hinter : (⋂ n, arcStrip a b (t n)) = arcStrip a b s := by
      ext p
      simp only [mem_iInter, arcStrip, mem_ofPred_eq]
      exact ⟨fun h => ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => (h n).1,
          (h 0).2⟩, fun h n => ⟨h.1.trans (hgt n).le, h.2⟩⟩
    have hcounts (n : ℕ) : 1 ≤ ζ (arcStrip a b (t n)) := by
      have ht : (s : ℝ≥0∞) < ENNReal.ofReal (t n) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (s.coe_nonneg.trans_lt (hgt n))).mpr (hgt n)
      obtain ⟨_, ⟨u, hu, rfl⟩, hult⟩ := sInf_lt_iff.mp (hs.trans_lt ht)
      have hul := (ENNReal.ofReal_lt_ofReal_iff (s.coe_nonneg.trans_lt (hgt n))).mp hult
      have hn : ¬ Disjoint (segment a b) (cuts (t n)) :=
        fun hd => (hsep u).mp hu.2 (hd.mono_right (geometricRain_mono h4 hseg x points hul.le))
      exact one_le_geomMeasure h4 hseg x points (measurableSet_arcStrip _ _ _)
        (mt (geomMeasure_arcStrip_eq_zero_iff h4 hseg x points a b (t n)).mp hn)
    have hfinite : ∃ n, ζ (arcStrip a b (t n)) ≠ ⊤ := by
      obtain ⟨N, hN⟩ := exists_nat_gt (t 0)
      exact ⟨0, ne_top_of_le_ne_top (hfin N) (measure_mono fun p hp =>
        ⟨hp.1.trans hN.le, hp.2⟩)⟩
    have hanti' : Antitone (fun n => arcStrip a b (t n)) :=
      fun i j hij _ hp => ⟨hp.1.trans (hanti hij), hp.2⟩
    have hi := hanti'.measure_iInter (μ := ζ)
      (fun n => (measurableSet_arcStrip a b (t n)).nullMeasurableSet) hfinite
    rw [hinter, (geomMeasure_arcStrip_eq_zero_iff h4 hseg x points a b s).mpr hdis] at hi
    exact one_ne_zero (le_antisymm (hi ▸ le_iInf hcounts) bot_le)
  · intro h
    change sInf (ENNReal.ofReal '' separationTimes cuts a b) ≤ _
    rw [← ENNReal.ofReal_coe_nnreal]
    exact sInf_le ⟨s, ⟨s.coe_nonneg, (hsep s).mpr h⟩, rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

private theorem ae_mark_arcCount_ne_top (hP : IsBrownianCutRainSource P e v points ξ)
    (i j n : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      arcCount (e ω) (v ω) (points ω) (markTime (v ω) i) (markTime (v ω) j) n ≠ ⊤ := by
  exact_mod_cast ae_arcCount_ne_top hP
    ((measurable_markTime i).comp hP.measurable_times)
    ((measurable_markTime j).comp hP.measurable_times)
    (ae_kernel_markTime hP i) (ae_kernel_markTime hP j) (n : ℝ≥0)

private theorem ae_mark_arcCount_eq_zero (hP : IsBrownianCutRainSource P e v points ξ)
    (i n : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      arcCount (e ω) (v ω) (points ω) (markTime (v ω) i) (markTime (v ω) i) n = 0 := by
  let a := fun ω => markTime (v ω) i
  let μ : Measure Ω := P
  have ha : Measurable a := (measurable_markTime i).comp hP.measurable_times
  let S := {ω | arcCount (e ω) (v ω) (points ω) (a ω) (a ω) (n : ℝ≥0) = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun
    (measurable_arcCount hP.measurable_excursion hP.measurable_times hP.measurable_points ha ha
      measurable_const) measurable_const
  have h := measure_arcCount_zero hP ha ha (ae_kernel_markTime hP i) (ae_kernel_markTime hP i)
    (n : ℝ≥0)
  have h1 : μ S = 1 := by simpa [S, a] using h
  have he := (mem_ae_iff_prob_eq_one hS).mpr h1
  exact_mod_cast he

/-- All sampled arcs, including arcs from the original root, have their first separation by
`s` exactly when they contain a cut by `s`. This is simultaneous in indices and horizons
under the coherent rain. No sampled endpoint is hit. -/
theorem ae_brownianFirstSeparation_le_iff (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ (i j : ℕ) (s : ℝ≥0),
      let x := codedMarks (e ω) (v ω)
      let cuts := brownianCutLocations (e ω) (v ω) (points ω)
      firstSeparation cuts (x i) (x j) ≤ (s : ℝ≥0∞) ↔
        ¬ Disjoint (RealTree.segment (x i) (x j)) (cuts s) := by
  have hf := ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j =>
    ae_all_iff.mpr (ae_mark_arcCount_ne_top hP i j))
  have hz := ae_all_iff.mpr (fun i => ae_all_iff.mpr (ae_mark_arcCount_eq_zero hP i))
  filter_upwards [hf, hz] with ω hfω hzω i j s
  let g := codedExcursion (e ω)
  let x := codedMarks (e ω) (v ω)
  let h4 := Coding.fourPoint g
  let hseg := fun a b => (Coding.isRealTree g a b).1
  refine firstSeparation_le_iff_of_finite h4 hseg x (points ω) (x i) (x j) ?_ ?_ s
  · intro n
    simpa only [arcCount, projection_markTime] using hfω i j n
  · intro n hj
    have h := hzω j n
    simp only [arcCount, projection_markTime] at h
    have hdis := (geomMeasure_arcStrip_eq_zero_iff h4 hseg x (points ω) (x j) (x j) n).mp h
    exact Set.disjoint_left.mp hdis (by simp) hj

namespace BrownianCutDistanceLaw

/-- The Brownian mass is the fresh-probe probability that its sampled arc survives. -/
theorem brownianCutMass_eq_probe (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (i : ℕ) (s : ℝ) :
    brownianCutMass e v points i s =
      (volume : Measure unitInterval).real {u | arcCount e v points (markTime v i) u s = 0} := by
  let g := codedExcursion e
  let h4 := Coding.fourPoint g
  let hseg := fun a b => (Coding.isRealTree g a b).1
  let x := codedMarks e v
  let B := {y | Disjoint (segment (x i) y) (geometricRain h4 hseg x points s)}
  have hm : MeasurableSet B := measurableSet_geomArcSurvivors h4 hseg x points (x i) s
  unfold brownianCutMass
  rw [fullComponentMass_eq_measure_arcSurvivors _ h4 hseg]
  change ((Coding.mass g : Measure (Coding.Space g)).real B) = _
  rw [Coding.coe_mass, map_measureReal_apply (Coding.measurable_projection g) hm]
  congr 1
  ext u
  change Disjoint (segment (x i) (Coding.projection g u)) (geometricRain h4 hseg x points s) ↔ _
  unfold arcCount
  rw [projection_markTime]
  exact (geomMeasure_arcStrip_eq_zero_iff h4 hseg x points _ _ _).symm

omit [StandardBorelSpace Ω] in
/-- The component mass is jointly measurable in the outcome and real time. -/
theorem measurable_brownianCutMass (hP : IsBrownianCutRainSource P e v points ξ) (i : ℕ) :
    Measurable (fun z : Ω × ℝ => brownianCutMass (e z.1) (v z.1) (points z.1) i z.2) := by
  have hA : MeasurableSet {z : (Ω × ℝ) × unitInterval |
      arcCount (e z.1.1) (v z.1.1) (points z.1.1) (markTime (v z.1.1) i) z.2 z.1.2 = 0} :=
    measurableSet_eq_fun (measurable_arcCount
      (hP.measurable_excursion.comp measurable_fst.fst)
      (hP.measurable_times.comp measurable_fst.fst)
      (fun q => (hP.measurable_points q).comp measurable_fst.fst)
      (((measurable_markTime i).comp hP.measurable_times).comp measurable_fst.fst)
      measurable_snd measurable_fst.snd) measurable_const
  simp_rw [brownianCutMass_eq_probe]
  exact (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) hA).ennreal_toReal

end BrownianCutDistanceLaw

omit [StandardBorelSpace Ω] in
private theorem measurable_root_truncation (hP : IsBrownianCutRainSource P e v points ξ)
    (i : ℕ) (T : ℝ≥0) :
    Measurable (fun ω =>
      ∫ s in Ioc (0 : ℝ) (T : ℝ), brownianCutMass (e ω) (v ω) (points ω) i s) :=
  (measurable_brownianCutMass hP i).stronglyMeasurable.integral_prod_right'.measurable

private theorem aemeasurable_pair_truncation (hP : IsBrownianCutRainSource P e v points ξ)
    (i j : ℕ) (T : ℝ≥0) :
    AEMeasurable (fun ω =>
      ∫ s in {s ∈ Ioc (0 : ℝ) (T : ℝ) |
        firstSeparation (brownianCutLocations (e ω) (v ω) (points ω))
          (codedMarks (e ω) (v ω) i) (codedMarks (e ω) (v ω) j) ≤ ENNReal.ofReal s},
        brownianCutMass (e ω) (v ω) (points ω) i s +
          brownianCutMass (e ω) (v ω) (points ω) j s) (P : Measure Ω) := by
  let A := {z : Ω × ℝ |
    arcCount (e z.1) (v z.1) (points z.1) (markTime (v z.1) i) (markTime (v z.1) j) z.2 ≠ 0}
  have hA : MeasurableSet A := (measurableSet_eq_fun (measurable_arcCount
    (hP.measurable_excursion.comp measurable_fst) (hP.measurable_times.comp measurable_fst)
    (fun q => (hP.measurable_points q).comp measurable_fst)
    ((measurable_markTime i).comp (hP.measurable_times.comp measurable_fst))
    ((measurable_markTime j).comp (hP.measurable_times.comp measurable_fst))
    measurable_snd) measurable_const).compl
  let f := fun z : Ω × ℝ => brownianCutMass (e z.1) (v z.1) (points z.1) i z.2 +
    brownianCutMass (e z.1) (v z.1) (points z.1) j z.2
  have hf : Measurable f := (measurable_brownianCutMass hP i).add (measurable_brownianCutMass hP j)
  have hM : Measurable (fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), A.indicator f (ω, s)) :=
    (hf.indicator hA).stronglyMeasurable.integral_prod_right'.measurable
  apply hM.aemeasurable.congr
  filter_upwards [ae_brownianFirstSeparation_le_iff hP] with ω hω
  have heq : Prod.mk ω ⁻¹' A ∩ Ioc (0 : ℝ) (T : ℝ) =
      {s ∈ Ioc (0 : ℝ) (T : ℝ) |
        firstSeparation (brownianCutLocations (e ω) (v ω) (points ω))
          (codedMarks (e ω) (v ω) i) (codedMarks (e ω) (v ω) j) ≤ ENNReal.ofReal s} := by
    ext s
    constructor
    · rintro ⟨ha, hs⟩
      have hN := mt (geomMeasure_arcStrip_eq_zero_iff (Coding.fourPoint (codedExcursion (e ω)))
        (fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1)
        (codedMarks (e ω) (v ω)) (points ω) (codedMarks (e ω) (v ω) i)
        (codedMarks (e ω) (v ω) j) s).mpr
      have h := hN (by simpa only [A, mem_preimage, mem_ofPred_eq, arcCount, projection_markTime]
        using ha)
      let r : ℝ≥0 := ⟨s, hs.1.le⟩
      have hs' : ENNReal.ofReal s = (r : ℝ≥0∞) :=
        ENNReal.ofReal_eq_coe_nnreal hs.1.le
      exact ⟨hs, hs'.symm ▸ (hω i j r).mpr h⟩
    · rintro ⟨hs, ht⟩
      let r : ℝ≥0 := ⟨s, hs.1.le⟩
      have hs' : ENNReal.ofReal s = (r : ℝ≥0∞) :=
        ENNReal.ofReal_eq_coe_nnreal hs.1.le
      have hd := (hω i j r).mp (hs' ▸ ht)
      refine ⟨?_, hs⟩
      simpa only [A, mem_preimage, mem_ofPred_eq, arcCount, projection_markTime] using
        mt (geomMeasure_arcStrip_eq_zero_iff (Coding.fourPoint (codedExcursion (e ω)))
          (fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1)
          (codedMarks (e ω) (v ω)) (points ω) (codedMarks (e ω) (v ω) i)
          (codedMarks (e ω) (v ω) j) s).mp hd
  simp only [← indicator_comp_right, Function.comp_def]
  rw [integral_indicator (measurable_prodMk_left hA),
    Measure.restrict_restrict (measurable_prodMk_left hA), heq]

/-- Fixed-horizon Brownian cut observables are a.e. measurable under the rain source.
 -/
theorem aemeasurable_brownianTruncatedCutMatrix (hP : IsBrownianCutRainSource P e v points ξ)
    (k : ℕ) (T : ℝ≥0) :
    AEMeasurable (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω))
      (P : Measure Ω) := by
  change AEMeasurable (fun ω => show Fin (k + 2) → Fin (k + 2) → ℝ from
    brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω)) (P : Measure Ω)
  apply AEMeasurable.of_eval
  intro i
  apply AEMeasurable.of_eval
  intro j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · exact aemeasurable_const
    · exact (measurable_root_truncation hP b T).aemeasurable
  · refine Fin.cases ?_ (fun b => ?_) j
    · exact (measurable_root_truncation hP a T).aemeasurable
    · exact aemeasurable_pair_truncation hP a b T

end

end BGW.Fragmentation
