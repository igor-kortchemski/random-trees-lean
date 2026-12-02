/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedCayley
public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedContour
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Rooted marked matrices from the coupled contour and vertex times
-/

@[expose] public section

namespace BGW.Fragmentation

open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.FiniteTree BGW.MetricMeasure BGW.Probability
open BGW.Fragmentation.BrownianCutDistanceLaw.Annealed
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

private local instance rootedPlaneMeasurableSpace : MeasurableSpace PlaneTree := ⊤
private local instance rootedPlaneMeasurableSingletonClass :
    MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

private def finiteTimeLaw (m : ℕ) : ProbabilityMeasure (Fin m → unitInterval) :=
  ⟨Measure.pi (fun _ => volume), inferInstance⟩

private def markTime {m k : ℕ} (a : Fin k → Option (Fin m)) (v : Fin m → unitInterval)
    (i : Fin k) : unitInterval :=
  (a i).elim 0 v

private def contourMatrix {m k : ℕ} (a : Fin k → Option (Fin m))
    (p : C(unitInterval, ℝ) × (Fin m → unitInterval)) : Fin k → Fin k → ℝ :=
  fun i j => Coding.codingDist p.1 (markTime a p.2 i) (markTime a p.2 j)

private theorem continuous_contourMatrix {m k : ℕ} (a : Fin k → Option (Fin m)) :
    Continuous (contourMatrix a) := by
  have h (i : Fin k) : Continuous (fun v => markTime a v i) := by
    unfold markTime
    cases a i with
    | none => exact continuous_const
    | some l => exact continuous_apply l
  exact continuous_pi fun i => continuous_pi fun j =>
    BrownianCutDistanceLaw.continuous_codingDistance.comp
      (continuous_fst.prodMk (((h i).comp continuous_snd).prodMk ((h j).comp continuous_snd)))

private theorem planeMarkedMatrix_dist_le {m k : ℕ} (a : Fin k → Option (Fin m))
    (n : ℕ) (p : PlaneTree × (Fin m → unitInterval)) (hn : 2 ≤ p.1.size)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ s t : unitInterval,
      |(s : ℝ) - (t : ℝ)| ≤
        ‖p.1.contourFunction‖ / (2 * ((p.1.size - 1 : ℕ) : ℝ)) + 2 / (p.1.size : ℝ) →
      |(cayleyContour n p.1) s - (cayleyContour n p.1) t| ≤ ε) :
    dist (planeMarkedMatrix (n + 1) a p)
      (contourMatrix a (cayleyContour n p.1, p.2)) ≤ 4 * ε := by
  let g := cayleyContour n p.1
  let q := Coding.projection g
  let u (i : Fin k) := sampleVertex p.1 (markTime a p.2 i)
  have hu (i : Fin k) :
      u i = (a i).elim (root p.1) (fun l => sampleVertex p.1 (p.2 l)) := by
    unfold u markTime
    cases a i with
    | none => exact sampleVertex_zero _
    | some _ => rfl
  have hnear (i : Fin k) : dist (q (vertexTime p.1 (u i))) (q (markTime a p.2 i)) ≤ 2 * ε := by
    rw [Coding.dist_projection]
    exact Coding.codingDist_le_of_oscillation g
      (abs_vertexTime_sampleVertex_sub_le p.1 hn _) hosc
  have hvertices (i j : Fin k) :
      planeMarkedMatrix (n + 1) a p i j = dist (q (vertexTime p.1 (u i)))
        (q (vertexTime p.1 (u j))) := by
    unfold planeMarkedMatrix
    rw [← hu, ← hu, Coding.dist_projection]
    change dist (u i) (u j) / cayleyDivisor n = _
    change _ = Coding.codingDist ((cayleyDivisor n)⁻¹ • p.1.contourFunction) _ _
    rw [Coding.codingDist_smul _ _ (inv_nonneg.mpr (cayleyDivisor_pos n).le)]
    have he := (isometry_vertexEmbedding p.1).dist_eq (u i) (u j)
    change Coding.codingDist p.1.contourFunction _ _ = dist (u i) (u j) at he
    rw [he, div_eq_mul_inv, mul_comm]
  have hnonneg : 0 ≤ 4 * ε := by positivity
  apply (dist_pi_le_iff hnonneg).2
  intro i
  apply (dist_pi_le_iff hnonneg).2
  intro j
  rw [hvertices]
  change dist (dist (q (vertexTime p.1 (u i))) (q (vertexTime p.1 (u j))))
    (Coding.codingDist g (markTime a p.2 i) (markTime a p.2 j)) ≤ _
  rw [← Coding.dist_projection]
  exact (dist_dist_dist_le _ _ _ _).trans (by linarith [hnear i, hnear j])

private theorem tendsto_planeMarkedMatrix {m k : ℕ} (a : Fin k → Option (Fin m)) :
    Tendsto (fun n => ((poissonPlaneLaw n).prod (finiteTimeLaw m)).map
      (planeMarkedMatrix (n + 1) a)) atTop
      (𝓝 (((VervaatBridge.law.map codedExcursion).prod (finiteTimeLaw m)).map
        (contourMatrix a))) := by
  let M := fun n => (poissonPlaneLaw n).prod (finiteTimeLaw m)
  let P := fun n => (poissonPlaneLaw n).map (cayleyContour n)
  let Q := VervaatBridge.law.map codedExcursion
  let R := fun n (p : PlaneTree × (Fin m → unitInterval)) => (cayleyContour n p.1, p.2)
  have hR (n : ℕ) : Measurable (R n) := by
    change Measurable (Prod.map (cayleyContour n) id)
    exact measurable_from_top.prodMap measurable_id
  have hlim : Tendsto (fun n => (P n).prod (finiteTimeLaw m)) atTop
      (𝓝 (Q.prod (finiteTimeLaw m))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (Q, finiteTimeLaw m)).comp
      (tendsto_poissonPlaneLaw_contour.prodMk_nhds tendsto_const_nhds)
  have hmaps (n : ℕ) : ((P n).prod (finiteTimeLaw m)).map (contourMatrix a) =
      (M n).map (contourMatrix a ∘ R n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((poissonPlaneLaw n).toMeasure.map (cayleyContour n)).prod
      (finiteTimeLaw m).toMeasure).map (contourMatrix a) = _
    rw [← Measure.map_id (μ := (finiteTimeLaw m).toMeasure),
      Measure.map_prod_map _ _ measurable_from_top measurable_id]
    exact Measure.map_map (continuous_contourMatrix a).measurable (hR n)
  have happrox : Tendsto (fun n => (M n).map (contourMatrix a ∘ R n)) atTop
      (𝓝 ((Q.prod (finiteTimeLaw m)).map (contourMatrix a))) := by
    exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      (continuous_contourMatrix a)).congr' (Eventually.of_forall hmaps)
  apply tendsto_probabilityMap_of_error_probability M
    (fun n => measurable_planeMarkedMatrix (n + 1) a)
    (fun n => (continuous_contourMatrix a).measurable.comp (hR n)) _ happrox
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  have hc : IsCompact (insert Q (range P)) := tendsto_poissonPlaneLaw_contour.isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure
    (S := insert Q (range P)) (by rw [hc.isClosed.closure_eq]; exact hc)
  obtain ⟨K, hK, hprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
    (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη))
  obtain ⟨B, hB, hnorm⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hosc⟩ := exists_uniform_oscillation_of_isCompact K hK
    (show 0 < ε / 4 by positivity)
  have hratio : ∀ᶠ n in atTop, cayleyDivisor n / (n + 1 : ℕ) ≤ δ / (B + 2) :=
    (tendsto_cayleyDivisor_ratio.eventually_lt_const (by positivity)).mono fun _ h => h.le
  have hb : ∀ᶠ n in atTop, 1 ≤ cayleyDivisor n :=
    tendsto_cayleyDivisor.eventually (eventually_ge_atTop _)
  filter_upwards [hratio, hb, eventually_ge_atTop 1] with n hnratio hbn hn
  have hsize : ∀ᵐ p ∂(M n).toMeasure, p.1.size = n + 1 :=
    (measurePreserving_fst (μ := (poissonPlaneLaw n).toMeasure)
      (ν := (finiteTimeLaw m).toMeasure)).quasiMeasurePreserving.ae (ae_poissonPlaneLaw_size n)
  have hsub : {p | ε < dist (planeMarkedMatrix (n + 1) a p) ((contourMatrix a ∘ R n) p)}
      ≤ᵐ[(M n).toMeasure] Prod.fst ⁻¹' ((cayleyContour n) ⁻¹' Kᶜ) := by
    filter_upwards [hsize] with p hp hbad
    by_contra hg
    have hgK : cayleyContour n p.1 ∈ K := by simpa using hg
    have hp2 : 2 ≤ p.1.size := by omega
    have htime : ‖p.1.contourFunction‖ / (2 * ((p.1.size - 1 : ℕ) : ℝ)) +
        2 / (p.1.size : ℝ) ≤ δ := by
      calc
        _ ≤ (‖cayleyContour n p.1‖ + 2) * (cayleyDivisor n / (p.1.size : ℝ)) :=
          contour_time_error_le p.1 hp2 _ hbn
        _ ≤ (B + 2) * (cayleyDivisor n / (n + 1 : ℕ)) := by
          rw [hp]
          exact mul_le_mul_of_nonneg_right (by linarith [hnorm _ hgK]) (by positivity)
        _ ≤ δ := by
          have := (le_div_iff₀ (show 0 < B + 2 by positivity)).mp hnratio
          simpa only [mul_comm] using this
    have hbound := planeMarkedMatrix_dist_le a n p hp2 (show 0 ≤ ε / 4 by positivity)
      (fun s t hst => hosc _ hgK _ _ (hst.trans htime))
    have hh : dist (planeMarkedMatrix (n + 1) a p) ((contourMatrix a ∘ R n) p) ≤ ε :=
      hbound.trans (by linarith)
    exact (not_lt_of_ge hh) hbad
  have hprobK := hprob (P n).toMeasure
    ⟨P n, mem_insert_of_mem _ (mem_range_self n), rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans_lt ?_
  rw [← measureReal_def]
  have he : (M n).toMeasure (Prod.fst ⁻¹' ((cayleyContour n) ⁻¹' Kᶜ)) =
      (P n).toMeasure Kᶜ := by
    change ((poissonPlaneLaw n).toMeasure.prod (finiteTimeLaw m).toMeasure)
      (Prod.fst ⁻¹' ((cayleyContour n) ⁻¹' Kᶜ)) = _
    rw [← Measure.map_apply measurable_fst (measurable_from_top hK.measurableSet.compl),
      Measure.map_fst_prod, measure_univ, one_smul,
      ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_from_top
        hK.measurableSet.compl]
  rw [measureReal_def, he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprobK).trans_lt
    (by simpa only [ENNReal.toReal_ofReal (half_pos hη).le] using half_lt_self hη)

private theorem rootedLimit_eq (m : ℕ) :
    (((VervaatBridge.law.map codedExcursion).prod (finiteTimeLaw m)).map
      (contourMatrix (Fin.cases none some))) =
      brownianMarkCoordinatesLaw.map (fun z => brownianRootedInputMatrix m z.1 z.2) := by
  let T (v : ℕ → unitInterval) (i : Fin m) := v i.val
  have hT : Measurable T := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hcode : Measurable codedExcursion := (continuous_const_smul (2 : ℝ)).measurable
  have hmap : (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))).map T =
      (finiteTimeLaw m).toMeasure := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin m => (i : ℕ))
      Fin.val_injective, Measure.infinitePi_eq_pi]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  change (((VervaatBridge.law : Measure C(unitInterval, ℝ)).map codedExcursion).prod
      (finiteTimeLaw m).toMeasure).map (contourMatrix (Fin.cases none some)) = _
  rw [← hmap, Measure.map_prod_map _ _ hcode hT,
    Measure.map_map (continuous_contourMatrix _).measurable (hcode.prodMap hT)]
  congr 1
  funext z i j
  have ht (l : Fin (m + 1)) :
      Coding.projection (codedExcursion z.1) (markTime (Fin.cases none some) (T z.2) l) =
        codedMarks z.1 z.2 l.val := by
    refine Fin.cases ?_ (fun u => ?_) l
    · exact (codedMarks_zero _ _).symm
    · exact (codedMarks_succ _ _ _).symm
  change Coding.codingDist (codedExcursion z.1) _ _ =
    dist (codedMarks z.1 z.2 i.val) (codedMarks z.1 z.2 j.val)
  rw [← Coding.dist_projection]
  change dist (Coding.projection (codedExcursion z.1)
    (markTime (Fin.cases none some) (T z.2) i))
    (Coding.projection (codedExcursion z.1) (markTime (Fin.cases none some) (T z.2) j)) = _
  rw [ht, ht]

private def rootedSelector (m : ℕ) : Fin (m + 1) → Option (Fin m) :=
  Fin.cases none some

private theorem rootedLabels_eq {n m : ℕ} (hn : 0 < n) (x : CayleyMarkedInput n m)
    (i : Fin (m + 1)) :
    (rootedSelector m i).elim ⟨0, hn⟩ x.2.1 = cayleyRootedMarks hn x i :=
  Fin.cases rfl (fun _ => rfl) i

private theorem rootedLaw_eq_plane (n m : ℕ) :
    (cayleyMarkedInputLaw (Nat.succ_pos n) m).map
      (fun x => show Fin (m + 1) → Fin (m + 1) → ℝ from
        cayleyRootedInputMatrix (Nat.succ_pos n) x) =
    ((poissonPlaneLaw n).prod (finiteTimeLaw m)).map
      (planeMarkedMatrix (n + 1) (rootedSelector m)) := by
  let hn := Nat.succ_pos n
  let F (x : CayleyMarkedInput (n + 1) m) : Fin (m + 1) → Fin (m + 1) → ℝ :=
    fun i j => scaledCayleyDistance x.1 ((rootedSelector m i).elim ⟨0, hn⟩ x.2.1)
      ((rootedSelector m j).elim ⟨0, hn⟩ x.2.1)
  have he (x : CayleyMarkedInput (n + 1) m) :
      F x = (show Fin (m + 1) → Fin (m + 1) → ℝ from cayleyRootedInputMatrix hn x) := by
    funext i j
    simp only [F, cayleyRootedInputMatrix, rootedLabels_eq]
  apply ProbabilityMeasure.toMeasure_injective
  change (cayleyMarkedInputLaw hn m).toMeasure.map
    (fun x => show Fin (m + 1) → Fin (m + 1) → ℝ from cayleyRootedInputMatrix hn x) =
      ((poissonPlaneLaw n).toMeasure.prod (finiteTimeLaw m).toMeasure).map
        (planeMarkedMatrix (n + 1) (rootedSelector m))
  rw [poissonPlaneLaw_toMeasure]
  exact (Measure.map_congr (Eventually.of_forall fun x => (he x).symm)).trans
    (cayleyMatrixLaw_eq_plane hn (rootedSelector m))

/-- The uniform Cayley contour limit (equivalently, size-conditioned Poisson(1)) retains the
root and all sampled vertices. The limit uses the Aldous metric `2e` and continuum mass.
The proof-local rooted adapter takes the library-clock contour marginal, doubles the code,
assigns time zero to the root, and applies the uniform first-visit estimate separately at
each endpoint; use `levyExcLaw_two` and `stableProcessLaw_two`. -/
theorem tendsto_cayleyRootedInputMatrix_law (m : ℕ) :
    Tendsto (fun n : ℕ =>
      (cayleyMarkedInputLaw (Nat.zero_lt_succ n) m).map
        (cayleyRootedInputMatrix (Nat.zero_lt_succ n))) atTop
      (𝓝 (brownianMarkCoordinatesLaw.map (fun z => brownianRootedInputMatrix m z.1 z.2))) := by
  have h := tendsto_planeMarkedMatrix (m := m) (k := m + 1) (Fin.cases none some)
  rw [rootedLimit_eq m] at h
  exact h.congr' (Eventually.of_forall fun n => (rootedLaw_eq_plane n m).symm)

end

end BGW.Fragmentation
