/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxTailLawPair
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTailLawInverse
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLaw
public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The Rayleigh probe law, Brownian mass tails, and horizon convergence
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory BrownianCutDistanceLaw
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Probability
open scoped ENNReal NNReal

noncomputable section

private theorem map_pair_infinitePi {A I : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {a b : I} (hab : a ≠ b) :
    (Measure.infinitePi (fun _ : I => μ)).map (fun z => (z a, z b)) = μ.prod μ := by
  have h : iIndepFun (fun (i : I) (z : I → A) => z i)
      (Measure.infinitePi (fun _ : I => μ)) :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  rw [(h.indepFun hab).map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
    (measurable_pi_apply b).aemeasurable, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private def retainedSlot (i : ℕ) : Fin (i + 2) := ⟨i, by omega⟩

private def probeSlot (i : ℕ) : Fin (i + 2) := Fin.last (i + 1)

private theorem slots_ne (i : ℕ) : retainedSlot i ≠ probeSlot i := by
  intro h
  have hh := congrArg Fin.val h
  simp [retainedSlot, probeSlot] at hh

private theorem measurable_coding_pair :
    Measurable (fun z : C(unitInterval, ℝ) × unitInterval × unitInterval =>
      Coding.codingDist (codedExcursion z.1) z.2.1 z.2.2) := by
  let f := fun z : C(unitInterval, ℝ) × unitInterval × unitInterval =>
    ((z.1, fun _ : ℕ => z.2.1), z.2.2)
  have hf : Measurable f := (measurable_fst.prodMk
    (Measurable.of_eval fun _ => measurable_snd.fst)).prodMk measurable_snd.snd
  simpa only [f, Function.comp_def, brownianDistanceToProbe, codedMarks_succ,
    Coding.dist_projection] using (BrownianCutDistanceLaw.measurable_distanceToProbe 1).comp hf

private theorem probe_map_rooted_entry (i : ℕ) :
    brownianProbeCoordinatesLaw.toMeasure.map (brownianDistanceToProbe i) =
      brownianMarkCoordinatesLaw.toMeasure.map (fun z =>
        brownianRootedInputMatrix (i + 1) z.1 z.2 (retainedSlot i) (probeSlot i)) := by
  let μ : Measure C(unitInterval, ℝ) := VervaatBridge.law
  let ν : Measure unitInterval := volume
  let νs := Measure.infinitePi (fun _ : ℕ => ν)
  let d := fun z : C(unitInterval, ℝ) × unitInterval × unitInterval =>
    Coding.codingDist (codedExcursion z.1) z.2.1 z.2.2
  have hd : Measurable d := measurable_coding_pair
  cases i with
  | zero =>
    let f := fun z : (C(unitInterval, ℝ) × (ℕ → unitInterval)) × unitInterval =>
      (z.1.1, z.2)
    let g := fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) => (z.1, z.2 0)
    let D := fun z : C(unitInterval, ℝ) × unitInterval => d (z.1, 0, z.2)
    have hD : Measurable D :=
      hd.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hg : Measurable g := measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
    have hfm : (((μ.prod νs).prod ν).map f) = μ.prod ν := by
      change ((μ.prod νs).prod ν).map (Prod.map Prod.fst id) = μ.prod ν
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_id,
        Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]
    have hgm : (μ.prod νs).map g = μ.prod ν := by
      change (μ.prod νs).map (Prod.map id (fun z => z 0)) = μ.prod ν
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id,
        Measure.infinitePi_map_eval]
    change ((μ.prod νs).prod ν).map (D ∘ f) = (μ.prod νs).map (D ∘ g)
    rw [← Measure.map_map hD hf, ← Measure.map_map hD hg, hfm, hgm]
  | succ i =>
    let f := fun z : (C(unitInterval, ℝ) × (ℕ → unitInterval)) × unitInterval =>
      (z.1.1, z.1.2 i, z.2)
    let g := fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) => (z.1, z.2 i, z.2 (i + 1))
    have hf : Measurable f := measurable_fst.fst.prodMk
      (((measurable_pi_apply i).comp measurable_fst.snd).prodMk measurable_snd)
    have hg : Measurable g := measurable_fst.prodMk
      (((measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1))).comp measurable_snd)
    have hfm : (((μ.prod νs).prod ν).map f) = μ.prod (ν.prod ν) := by
      change ((μ.prod νs).prod ν).map
        (Prod.map id (Prod.map (fun z => z i) id) ∘ MeasurableEquiv.prodAssoc) = _
      have heval : Measurable (fun z : ℕ → unitInterval => z i) := measurable_pi_apply i
      have h := heval.prodMap (measurable_id (α := unitInterval))
      rw [← Measure.map_map (measurable_id.prodMap h)
        MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod,
        ← Measure.map_prod_map _ _ measurable_id ((measurable_pi_apply i).prodMap measurable_id),
        ← Measure.map_prod_map _ _ (measurable_pi_apply i) measurable_id,
        Measure.map_id, Measure.map_id, Measure.infinitePi_map_eval]
    have hgm : (μ.prod νs).map g = μ.prod (ν.prod ν) := by
      change (μ.prod νs).map (Prod.map id (fun z => (z i, z (i + 1)))) = _
      rw [← Measure.map_prod_map _ _ measurable_id
        ((measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1))), Measure.map_id,
        map_pair_infinitePi ν (by omega : i ≠ i + 1)]
    change ((μ.prod νs).prod ν).map (d ∘ f) = (μ.prod νs).map (d ∘ g)
    rw [← Measure.map_map hd hf, ← Measure.map_map hd hg, hfm, hgm]

private theorem cdf_of_weak_survival
    {μ : ProbabilityMeasure ℝ} {μs : ℕ → ProbabilityMeasure ℝ}
    (hw : Tendsto μs atTop (𝓝 μ))
    (hs : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n => (μs n).toMeasure.real (Ioi x)) atTop (𝓝 (Real.exp (-x ^ 2 / 2))))
    (x : ℝ) (hx : 0 ≤ x) :
    μ.toMeasure.real (Iic x) = 1 - Real.exp (-x ^ 2 / 2) := by
  let F := fun y : ℝ => 1 - Real.exp (-y ^ 2 / 2)
  have hm (y : ℝ) (hy : 0 ≤ y) :
      Tendsto (fun n => (μs n : Measure ℝ) (Iic y)) atTop (𝓝 (ENNReal.ofReal (F y))) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hone.sub (hs y hy)
    have he (n : ℕ) : (μs n : Measure ℝ).real (Iic y) =
        1 - (μs n : Measure ℝ).real (Ioi y) := by
      rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    apply ((ENNReal.continuous_ofReal.tendsto (F y)).comp h).congr
    intro n
    change ENNReal.ofReal (1 - (μs n : Measure ℝ).real (Ioi y)) = (μs n : Measure ℝ) (Iic y)
    rw [← he n, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw (isClosed_Iic (a := x))
  rw [(hm x hx).limsup_eq] at hl
  have hu (y : ℝ) (hy : x < y) : (μ : Measure ℝ) (Iic x) ≤ ENNReal.ofReal (F y) := by
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw (isOpen_Iio (a := y))
    refine (measure_mono (Iic_subset_Iio.mpr hy)).trans (h.trans ?_)
    rw [← (hm y (hx.trans hy.le)).liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun _ => measure_mono Iio_subset_Iic_self)
  have hu' : (μ : Measure ℝ) (Iic x) ≤ ENNReal.ofReal (F x) := by
    have ht : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
      simpa only [add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
    have hf : Continuous (fun t => ENNReal.ofReal (F t)) :=
      ENNReal.continuous_ofReal.comp (show Continuous F by unfold F; fun_prop)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ((hf.tendsto x).comp ht)
      (fun n => hu _ (lt_add_of_pos_right _ (by positivity)))
  have hnn : 0 ≤ F x := by
    apply sub_nonneg.mpr
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  rw [measureReal_def, le_antisymm hu' hl, ENNReal.toReal_ofReal hnn]

/-- The Cayley pair limit and annealed marked convergence identify the ordinary distance
to a fresh probe, including from the original CRT root. -/
private theorem brownianDistanceToProbe_rayleigh_of_tendsto_cayleyRootedInputMatrix_law
    (hroot : ∀ m : ℕ, Tendsto (fun n : ℕ =>
      (cayleyMarkedInputLaw (Nat.zero_lt_succ n) m).map
        (cayleyRootedInputMatrix (Nat.zero_lt_succ n))) atTop
      (𝓝 (brownianMarkCoordinatesLaw.map (fun z => brownianRootedInputMatrix m z.1 z.2))))
    (i : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    AEMeasurable (brownianDistanceToProbe i) brownianProbeCoordinatesLaw.toMeasure ∧
      (brownianProbeCoordinatesLaw.toMeasure.map (brownianDistanceToProbe i)).real (Iic x) =
        1 - Real.exp (-x ^ 2 / 2) := by
  have hprobe := BrownianCutDistanceLaw.measurable_distanceToProbe i
  refine ⟨hprobe.aemeasurable, ?_⟩
  let ev := fun M : Fin (i + 2) → Fin (i + 2) → ℝ => M (retainedSlot i) (probeSlot i)
  have hev : Continuous ev :=
    (continuous_apply (probeSlot i)).comp (continuous_apply (retainedSlot i))
  have hmatrix := (hroot (i + 1)).comp (tendsto_add_atTop_nat 1)
  have hweak := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmatrix hev
  let μs := fun n : ℕ => (cayleyMarkedInputLaw (by omega : 0 < n + 2) (i + 2)).map
    (fun z => cayleyIIDInputMatrix z (retainedSlot i) (probeSlot i))
  let μ := brownianProbeCoordinatesLaw.map (brownianDistanceToProbe i)
  have hμ : (brownianMarkCoordinatesLaw.map (fun z =>
      brownianRootedInputMatrix (i + 1) z.1 z.2)).map ev = μ := by
    apply Subtype.ext
    change (brownianMarkCoordinatesLaw.toMeasure.map _).map ev =
      brownianProbeCoordinatesLaw.toMeasure.map _
    rw [Measure.map_map hev.measurable (measurable_brownianRootedInputMatrix (i + 1)),
      probe_map_rooted_entry i]
    rfl
  have hμs (n : ℕ) : ((cayleyMarkedInputLaw (by omega : 0 < n + 2) (i + 1)).map
      (cayleyRootedInputMatrix (by omega))).map ev = μs n := by
    rw [cayleyRootedInputMatrix_law_eq_iid]
    apply Subtype.ext
    let F : CayleyMarkedInput (n + 2) (i + 2) → Fin (i + 2) → Fin (i + 2) → ℝ :=
      cayleyIIDInputMatrix
    have hF : Measurable F := measurable_cayleyIIDInputMatrix (by omega) (i + 2)
    change ((cayleyMarkedInputMeasure (n + 2) (i + 2)).map F).map ev = _
    rw [Measure.map_map hev.measurable hF]
    rfl
  have hw : Tendsto μs atTop (𝓝 μ) := by
    simpa only [Function.comp_apply, hμ, hμs] using hweak
  exact cdf_of_weak_survival hw (tendsto_cayleyIID_pair_survival _ (slots_ne i)) x hx


private theorem restrict_positive_of_nonneg {S : Set ℝ} (hS : S ⊆ Ici (0 : ℝ)) :
    volume.restrict (S ∩ Ioi 0) = volume.restrict S := by
  apply Measure.restrict_congr_set
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with s hs
  exact propext (and_iff_left_of_imp (fun h => lt_of_le_of_ne (hS h) hs.symm))

private theorem tendsto_arcIntegral {f : ℝ → ℝ} {S : Set ℝ}
    (hS0 : S ⊆ Ici 0) (hf : IntegrableOn f S) :
    Tendsto (fun T : ℝ≥0 => ∫ s in S ∩ Ioc (0 : ℝ) T, f s) atTop
      (𝓝 (∫ s in S, f s)) := by
  have hc : AECover (volume.restrict (S ∩ Ioi 0)) atTop
      (fun T : ℝ≥0 => Iic (T : ℝ)) := by
    refine ⟨ae_of_all _ fun s => ?_, fun _ => measurableSet_Iic⟩
    exact (eventually_ge_atTop (Real.toNNReal s)).mono fun T hT =>
      (Real.le_coe_toNNReal s).trans (NNReal.coe_le_coe.mpr hT)
  have heq := restrict_positive_of_nonneg hS0
  have hi : Integrable f (volume.restrict (S ∩ Ioi 0)) := by rwa [heq]
  have h := hc.integral_tendsto_of_countably_generated hi
  simp only [Measure.restrict_restrict measurableSet_Iic] at h
  have hset (T : ℝ≥0) : Iic (T : ℝ) ∩ (S ∩ Ioi 0) = S ∩ Ioc 0 (T : ℝ) := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]
    tauto
  simpa only [hset, heq] using h

private theorem tendsto_matrix (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab)
    (hfin : ∀ i, IntegrableOn (brownianCutMass e v points i) (Ici 0)) (k : ℕ) :
    Tendsto (fun T : ℝ≥0 => brownianTruncatedCutMatrix k T e v points) atTop
      (𝓝 (brownianCutDistanceMatrix k e v points)) := by
  change Tendsto (fun T : ℝ≥0 => show Fin (k + 2) → Fin (k + 2) → ℝ from
    brownianTruncatedCutMatrix k T e v points) atTop (𝓝 (brownianCutDistanceMatrix k e v points))
  have hr (i : Fin (k + 1)) :
      Tendsto (fun T : ℝ≥0 =>
        ∫ s in Ioc (0 : ℝ) (T : ℝ), brownianCutMass e v points i.val s)
        atTop (𝓝 (∫ s in Ici 0, brownianCutMass e v points i.val s)) := by
    have hset (T : ℝ≥0) : Ici 0 ∩ Ioc (0 : ℝ) (T : ℝ) = Ioc 0 (T : ℝ) :=
      inter_eq_right.mpr fun _ h => h.1.le
    simpa only [hset] using tendsto_arcIntegral Subset.rfl (hfin i)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · simpa only [brownianTruncatedCutMatrix, brownianCutDistanceMatrix,
        brownianCutDistanceArray, Fin.cases_zero, sampledCutDistance] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => (0 : ℝ)) atTop (𝓝 0))
    · exact hr b
  · refine Fin.cases ?_ (fun b => ?_) j
    · exact hr a
    · let τ := firstSeparation (brownianCutLocations e v points)
        (codedMarks e v a.val) (codedMarks e v b.val)
      let S : Set ℝ := {s | 0 ≤ s ∧ τ ≤ ENNReal.ofReal s}
      have hS0 : S ⊆ Ici 0 := fun _ h => h.1
      have hS' (T : ℝ≥0) : S ∩ Ioc 0 (T : ℝ) =
          {s ∈ Ioc 0 (T : ℝ) | τ ≤ ENNReal.ofReal s} := by
        ext s
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1.le, h.2⟩, h.1⟩⟩
      have h := tendsto_arcIntegral hS0 (((hfin a).add (hfin b)).mono_set hS0)
      exact h.congr fun T => by
        simp only [hS', Pi.add_apply, brownianTruncatedCutMatrix, Fin.cases_succ, τ]

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

omit [StandardBorelSpace Ω] in
private theorem probeCoordinates_map (hP : IsBrownianCutRainSource P e v points ξ) :
    ((P : Measure Ω).prod (volume : Measure unitInterval)).map (fun z => ((e z.1, v z.1), z.2)) =
      brownianProbeCoordinatesLaw.toMeasure := by
  let Z := fun ω => (e ω, v ω)
  have hZ : Measurable Z := hP.measurable_excursion.prodMk hP.measurable_times
  change ((P : Measure Ω).prod (volume : Measure unitInterval)).map (Prod.map Z id) = _
  rw [← Measure.map_prod_map _ _ hZ measurable_id, Measure.map_id]
  have hZlaw : (P : Measure Ω).map Z = brownianMarkCoordinatesLaw.toMeasure := by
    change (P : Measure Ω).map (fun ω => (e ω, v ω)) = _
    rw [hP.independent_excursion_times.map_prod_eq_prod_map_map
      hP.measurable_excursion.aemeasurable hP.measurable_times.aemeasurable,
      hP.excursion_law, hP.time_law]
    rfl
  rw [hZlaw]
  rfl

private theorem lintegral_cutMass (hP : IsBrownianCutRainSource P e v points ξ)
    (i : ℕ) (s : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (brownianCutMass (e ω) (v ω) (points ω) i s)
      ∂(P : Measure Ω)) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-(s : ℝ) * brownianDistanceToProbe i z))
        ∂brownianProbeCoordinatesLaw.toMeasure := by
  let μ : Measure Ω := P
  let ν : Measure unitInterval := volume
  let F := fun z : Ω × unitInterval => ((e z.1, v z.1), z.2)
  let A := {z : Ω × unitInterval |
    arcCount (e z.1) (v z.1) (points z.1) (markTime (v z.1) i) z.2 s = 0}
  have hm := (measurable_markTime i).comp hP.measurable_times
  have hA : MeasurableSet A := measurableSet_eq_fun
    (measurable_arcCount (hP.measurable_excursion.comp measurable_fst)
      (hP.measurable_times.comp measurable_fst)
      (fun q => (hP.measurable_points q).comp measurable_fst)
      (hm.comp measurable_fst) measurable_snd measurable_const) measurable_const
  have hF : Measurable F :=
    ((hP.measurable_excursion.prodMk hP.measurable_times).comp measurable_fst).prodMk measurable_snd
  let G := fun z => ENNReal.ofReal (Real.exp (-(s : ℝ) * brownianDistanceToProbe i z))
  have hd := BrownianCutDistanceLaw.measurable_distanceToProbe i
  have hG : Measurable G := (measurable_const.mul hd).exp.ennreal_ofReal
  calc
    _ = ∫⁻ ω, ν (Prod.mk ω ⁻¹' A) ∂μ := by
      apply lintegral_congr
      intro ω
      rw [brownianCutMass_eq_probe, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
      rfl
    _ = (μ.prod ν) A := (Measure.prod_apply hA).symm
    _ = ∫⁻ u, μ ((fun ω => (ω, u)) ⁻¹' A) ∂ν := Measure.prod_apply_symm hA
    _ = ∫⁻ u, ∫⁻ ω, G (F (ω, u)) ∂μ ∂ν := by
      apply lintegral_congr
      intro u
      change μ {ω | arcCount (e ω) (v ω) (points ω) (markTime (v ω) i) u s = 0} =
        ∫⁻ ω, G (F (ω, u)) ∂μ
      simpa only [G, F, Function.comp_def, brownianDistanceToProbe, projection_markTime] using
        measure_arcCount_zero hP hm (measurable_const (a := u))
          (ae_kernel_markTime hP i) (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) s
    _ = ∫⁻ z, G (F z) ∂μ.prod ν := (lintegral_prod_symm _ (hG.comp hF).aemeasurable).symm
    _ = _ := by rw [← lintegral_map hG hF, probeCoordinates_map hP]

private theorem lintegral_exp_tail (d : ℝ) (hd : 0 < d) (T : ℝ≥0) :
    (∫⁻ s in Ioi (T : ℝ), ENNReal.ofReal (Real.exp (-s * d))) =
      ENNReal.ofReal (Real.exp (-(T : ℝ) * d) / d) := by
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) (T : ℝ)
  have he (s : ℝ) : -s * d = -d * s := by ring
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
    integral_exp_mul_Ioi (neg_neg_of_pos hd), div_neg, neg_div, neg_neg]

private theorem lintegral_cutMass_tail (hP : IsBrownianCutRainSource P e v points ξ)
    (i : ℕ)
    (hd : ∀ᵐ z ∂brownianProbeCoordinatesLaw.toMeasure, 0 < brownianDistanceToProbe i z)
    (T : ℝ≥0) :
    (∫⁻ z, ENNReal.ofReal (brownianCutMass (e z.1) (v z.1) (points z.1) i z.2)
      ∂(P : Measure Ω).prod (volume.restrict (Ioi (T : ℝ)))) =
      ∫⁻ z, ENNReal.ofReal (brownianInverseDistanceTail i T z)
        ∂brownianProbeCoordinatesLaw.toMeasure := by
  let μ : Measure Ω := P
  let ν := (volume : Measure ℝ).restrict (Ioi (T : ℝ))
  let ρ := brownianProbeCoordinatesLaw.toMeasure
  let G := fun (s : ℝ) z => ENNReal.ofReal (Real.exp (-s * brownianDistanceToProbe i z))
  have hG : Measurable (Function.uncurry G) :=
    ((measurable_fst.neg.mul ((BrownianCutDistanceLaw.measurable_distanceToProbe i).comp
      measurable_snd)).exp).ennreal_ofReal
  have hm := (measurable_brownianCutMass hP i).ennreal_ofReal
  calc
    _ = ∫⁻ s, ∫⁻ ω,
      ENNReal.ofReal (brownianCutMass (e ω) (v ω) (points ω) i s) ∂μ ∂ν :=
      lintegral_prod_symm _ hm.aemeasurable
    _ = ∫⁻ s, ∫⁻ z, G s z ∂ρ ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
      exact lintegral_cutMass hP i ⟨s, T.coe_nonneg.trans hs.le⟩
    _ = ∫⁻ z, ∫⁻ s, G s z ∂ν ∂ρ := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hd] with z hz
      exact lintegral_exp_tail (brownianDistanceToProbe i z) hz T

private theorem integrable_cutMass_prod (hP : IsBrownianCutRainSource P e v points ξ)
    (i : ℕ)
    (hd : ∀ᵐ z ∂brownianProbeCoordinatesLaw.toMeasure, 0 < brownianDistanceToProbe i z)
    (T : ℝ≥0) (hint : Integrable (brownianInverseDistanceTail i T)
      brownianProbeCoordinatesLaw.toMeasure) :
    Integrable (fun z : Ω × ℝ => brownianCutMass (e z.1) (v z.1) (points z.1) i z.2)
      ((P : Measure Ω).prod (volume.restrict (Ioi (T : ℝ)))) := by
  have hnn : ∀ᵐ z : Ω × ℝ ∂(P : Measure Ω).prod (volume.restrict (Ioi (T : ℝ))),
      0 ≤ brownianCutMass (e z.1) (v z.1) (points z.1) i z.2 :=
    ae_of_all _ fun _ => measureReal_nonneg
  refine ⟨(measurable_brownianCutMass hP i).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_cutMass_tail hP i hd T]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z =>
    div_nonneg (Real.exp_pos _).le (show 0 ≤ brownianDistanceToProbe i z from dist_nonneg))).mp
      hint.hasFiniteIntegral

private theorem ae_positive_of_rayleigh (i : ℕ)
    (hcdf : ∀ x : ℝ, 0 ≤ x →
      (brownianProbeCoordinatesLaw.toMeasure.map (brownianDistanceToProbe i)).real (Iic x) =
        1 - Real.exp (-x ^ 2 / 2)) :
    ∀ᵐ z ∂brownianProbeCoordinatesLaw.toMeasure, 0 < brownianDistanceToProbe i z :=
  ae_distanceToProbe_pos_of_cdf i (by simpa using hcdf 0 le_rfl)

section

omit [StandardBorelSpace Ω]

variable {k : ℕ}

private theorem ae_tendsto_matrix
    (hfin : ∀ i, ∀ᵐ ω ∂(P : Measure Ω),
      IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) i) (Ici 0)) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ k : ℕ,
      Tendsto (fun T : ℝ≥0 => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω)) atTop
        (𝓝 (brownianCutDistanceMatrix k (e ω) (v ω) (points ω))) := by
  filter_upwards [ae_all_iff.mpr hfin] with ω hω k
  exact tendsto_matrix (e ω) (v ω) (points ω) hω k

private theorem aemeasurable_full_matrix
    (hfin : ∀ i, ∀ᵐ ω ∂(P : Measure Ω),
      IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) i) (Ici 0))
    (hmeas : ∀ T : ℝ≥0,
      AEMeasurable (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω))
        (P : Measure Ω)) :
    AEMeasurable (fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω))
      (P : Measure Ω) := by
  change AEMeasurable (fun ω => show Fin (k + 2) → Fin (k + 2) → ℝ from
    brownianCutDistanceMatrix k (e ω) (v ω) (points ω)) (P : Measure Ω)
  apply AEMeasurable.of_eval
  intro i
  apply AEMeasurable.of_eval
  intro j
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun T => ((hmeas T).eval i).eval j) ?_
  filter_upwards [ae_tendsto_matrix hfin] with ω hω
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hω k) i) j

private theorem tendsto_matrix_law
    (hfin : ∀ i, ∀ᵐ ω ∂(P : Measure Ω),
      IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) i) (Ici 0))
    (hmeas : ∀ T : ℝ≥0,
      AEMeasurable (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω))
        (P : Measure Ω)) :
    Tendsto (fun T : ℝ≥0 =>
      P.map (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω))) atTop
      (𝓝 (P.map (fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω)))) :=
  (tendstoInDistribution_of_ae_tendsto hmeas (aemeasurable_full_matrix hfin hmeas)
    ((ae_tendsto_matrix hfin).mono fun _ h => h k)).tendsto


end

section BrownianTail

variable
    (hroot : ∀ m : ℕ, Tendsto (fun n : ℕ =>
      (cayleyMarkedInputLaw (Nat.zero_lt_succ n) m).map
        (cayleyRootedInputMatrix (Nat.zero_lt_succ n))) atTop
      (𝓝 (brownianMarkCoordinatesLaw.map (fun z => brownianRootedInputMatrix m z.1 z.2))))

include hroot in
/-- Sampled component masses are almost surely time-integrable. The proof extends the product
by fresh independent uniform probe times while fixing `v`, `points` and the geometric rain,
then uses the Rayleigh inverse-distance moment and the full-component arc criterion. -/
private theorem ae_integrableOn_brownianCutMass_of_tendsto_cayleyRootedInputMatrix_law
    (hP : IsBrownianCutRainSource P e v points ξ) (i : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) i) (Ici 0) := by
  have hCDF (x : ℝ) (hx : 0 ≤ x) :=
    (brownianDistanceToProbe_rayleigh_of_tendsto_cayleyRootedInputMatrix_law hroot i x hx).2
  have h := integrable_cutMass_prod hP i (ae_positive_of_rayleigh i hCDF) 0
    (integrable_inverseDistanceTail_of_cdf i hCDF 0)
  rw [NNReal.coe_zero, restrict_Ioi_eq_restrict_Ici] at h
  exact h.prod_right_ae

include hroot in
/-- The continuum late mass integral is the inverse-distance expectation by arc survival and
Tonelli. For arbitrary probe endpoints, use the intrinsic conditional Poisson random measure of
the Brownian rain and the full-component arc criterion. Joint measurability in outcome, probe
times and test horizons follows from countable slab-atom tests; Fubini then applies to the
fixed-test identities. Both sides are integrable at each horizon. -/
private theorem brownianCutMass_tail_of_tendsto_cayleyRootedInputMatrix_law
    (hP : IsBrownianCutRainSource P e v points ξ) (i : ℕ) :
    ∀ T : ℝ≥0,
      Integrable (brownianInverseDistanceTail i T) brownianProbeCoordinatesLaw.toMeasure ∧
      Integrable (fun ω => ∫ s in Ioi (T : ℝ),
        brownianCutMass (e ω) (v ω) (points ω) i s) (P : Measure Ω) ∧
      (∫ ω, (∫ s in Ioi (T : ℝ), brownianCutMass (e ω) (v ω) (points ω) i s)
        ∂(P : Measure Ω)) =
          ∫ z, brownianInverseDistanceTail i T z ∂brownianProbeCoordinatesLaw.toMeasure := by
  intro T
  have hCDF (x : ℝ) (hx : 0 ≤ x) :=
    (brownianDistanceToProbe_rayleigh_of_tendsto_cayleyRootedInputMatrix_law hroot i x hx).2
  have hd := ae_positive_of_rayleigh i hCDF
  have hi := integrable_inverseDistanceTail_of_cdf i hCDF T
  have hm := integrable_cutMass_prod hP i hd T hi
  refine ⟨hi, hm.integral_prod_left, ?_⟩
  have hnn : 0 ≤ᵐ[(P : Measure Ω).prod (volume.restrict (Ioi (T : ℝ)))]
      (fun z : Ω × ℝ => brownianCutMass (e z.1) (v z.1) (points z.1) i z.2) :=
    ae_of_all _ fun _ => measureReal_nonneg
  have hnn' : 0 ≤ᵐ[brownianProbeCoordinatesLaw.toMeasure] brownianInverseDistanceTail i T :=
    ae_of_all _ fun z => div_nonneg (Real.exp_pos _).le
      (show 0 ≤ brownianDistanceToProbe i z from dist_nonneg)
  rw [← integral_prod _ hm, integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn' hi.aestronglyMeasurable,
    lintegral_cutMass_tail hP i hd T]


include hroot in
/-- All finite truncated cut matrices converge to their full separation-time integrals on the
same coherent rain. Countability makes the convergence simultaneous in the prefix.
 -/
private theorem ae_tendsto_brownianTruncatedCutMatrix_of_tendsto_cayleyRootedInputMatrix_law
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ k : ℕ,
      Tendsto (fun T : ℝ≥0 => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω)) atTop
        (𝓝 (brownianCutDistanceMatrix k (e ω) (v ω) (points ω))) := by
  exact ae_tendsto_matrix
    (ae_integrableOn_brownianCutMass_of_tendsto_cayleyRootedInputMatrix_law hroot hP)

include hroot in
/-- The full finite cut matrix is an a.e. measurable limit of its bounded-horizon matrices. -/
private theorem aemeasurable_brownianCutDistanceMatrix_of_tendsto_cayleyRootedInputMatrix_law
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    AEMeasurable (fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω))
      (P : Measure Ω) := by
  exact aemeasurable_full_matrix
    (ae_integrableOn_brownianCutMass_of_tendsto_cayleyRootedInputMatrix_law hroot hP)
    (aemeasurable_brownianTruncatedCutMatrix hP k)

include hroot in
/-- The Brownian laws at finite horizons tend weakly to the full cut law on each prefix.
 -/
private theorem tendsto_brownianTruncatedCutMatrix_law_of_tendsto_cayleyRootedInputMatrix_law
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    Tendsto (fun T : ℝ≥0 =>
      P.map (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω))) atTop
      (𝓝 (P.map (fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω)))) := by
  exact tendsto_matrix_law
    (ae_integrableOn_brownianCutMass_of_tendsto_cayleyRootedInputMatrix_law hroot hP)
    (aemeasurable_brownianTruncatedCutMatrix hP k)

end BrownianTail

/-- The Cayley pair limit and annealed marked convergence identify the ordinary distance
to a fresh probe, including from the original CRT root. -/
theorem brownianDistanceToProbe_rayleigh (i : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    AEMeasurable (brownianDistanceToProbe i) brownianProbeCoordinatesLaw.toMeasure ∧
      (brownianProbeCoordinatesLaw.toMeasure.map (brownianDistanceToProbe i)).real (Iic x) =
        1 - Real.exp (-x ^ 2 / 2) := by
  exact brownianDistanceToProbe_rayleigh_of_tendsto_cayleyRootedInputMatrix_law
    tendsto_cayleyRootedInputMatrix_law i x hx

/-- Sampled component masses are almost surely time-integrable. The proof extends the product
by fresh independent uniform probe times while fixing `v`, `points` and the geometric rain,
then uses the Rayleigh inverse-distance moment and the full-component arc criterion. -/
theorem ae_integrableOn_brownianCutMass (hP : IsBrownianCutRainSource P e v points ξ) (i : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) i) (Ici 0) := by
  exact ae_integrableOn_brownianCutMass_of_tendsto_cayleyRootedInputMatrix_law
    tendsto_cayleyRootedInputMatrix_law hP i

/-- The continuum late mass integral is the inverse-distance expectation by arc survival and
Tonelli. For arbitrary probe endpoints, use the intrinsic conditional Poisson random measure of
the Brownian rain and the full-component arc criterion. Joint measurability in outcome, probe
times and test horizons follows from countable slab-atom tests; Fubini then applies to the
fixed-test identities. Both sides are integrable at each horizon. -/
theorem brownianCutMass_tail (hP : IsBrownianCutRainSource P e v points ξ) (i : ℕ) :
    ∀ T : ℝ≥0,
      Integrable (brownianInverseDistanceTail i T) brownianProbeCoordinatesLaw.toMeasure ∧
      Integrable (fun ω => ∫ s in Ioi (T : ℝ),
        brownianCutMass (e ω) (v ω) (points ω) i s) (P : Measure Ω) ∧
      (∫ ω, (∫ s in Ioi (T : ℝ), brownianCutMass (e ω) (v ω) (points ω) i s)
        ∂(P : Measure Ω)) =
          ∫ z, brownianInverseDistanceTail i T z ∂brownianProbeCoordinatesLaw.toMeasure := by
  exact brownianCutMass_tail_of_tendsto_cayleyRootedInputMatrix_law
    tendsto_cayleyRootedInputMatrix_law hP i

/-- All finite truncated cut matrices converge to their full separation-time integrals on the
same coherent rain. Countability makes the convergence simultaneous in the prefix.
 -/
theorem ae_tendsto_brownianTruncatedCutMatrix (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ k : ℕ,
      Tendsto (fun T : ℝ≥0 => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω)) atTop
        (𝓝 (brownianCutDistanceMatrix k (e ω) (v ω) (points ω))) := by
  exact ae_tendsto_brownianTruncatedCutMatrix_of_tendsto_cayleyRootedInputMatrix_law
    tendsto_cayleyRootedInputMatrix_law hP

/-- The full finite cut matrix is an a.e. measurable limit of its bounded-horizon matrices. -/
theorem aemeasurable_brownianCutDistanceMatrix
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    AEMeasurable (fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω))
      (P : Measure Ω) := by
  exact aemeasurable_brownianCutDistanceMatrix_of_tendsto_cayleyRootedInputMatrix_law
    tendsto_cayleyRootedInputMatrix_law hP k

/-- The Brownian laws at finite horizons tend weakly to the full cut law on each prefix.
 -/
theorem tendsto_brownianTruncatedCutMatrix_law
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    Tendsto (fun T : ℝ≥0 =>
      P.map (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω))) atTop
      (𝓝 (P.map (fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω)))) := by
  exact tendsto_brownianTruncatedCutMatrix_law_of_tendsto_cayleyRootedInputMatrix_law
    tendsto_cayleyRootedInputMatrix_law hP k

end

end BGW.Fragmentation
