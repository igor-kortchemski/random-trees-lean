/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Looptrees.TailTreeMaximumAux4
import all BGW.Probability.RandomWalk.NegativeDriftPathLimit
import BGW.Probability.RandomWalk.NegativeDriftPathAux
import BGW.Probability.RandomWalk.NegativeDriftPathCouplingAux
import BGW.Probability.RandomWalk.FirstPassageSubexponential
import BGW.Probability.TotalVariation.Discrete
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Tree estimates along a single spliced path

The same suffix error controls competing jumps and all components after deleting the largest
degree vertex. The window extends to the actual first passage.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace BGW.Looptrees.TailTreeMaximumSplice

open BGW.Probability.RandomWalk
open BGW.Looptrees.TailTreeMaximumGeometry

private theorem eventually_suffix_bound {b : ℕ → ℤ} {γ M η : ℝ}
    (hM : 0 < M) (hη : 0 < η)
    (hb : Tendsto (fun i : ℕ => (walkPath b i : ℝ) / (i : ℝ)) atTop (𝓝 (-γ))) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, (i : ℝ) ≤ M * n →
      |(walkPath b i : ℝ) + γ * i| ≤ η * (n : ℝ) / 2 := by
  have hδ : 0 < η / (4 * M) := div_pos hη (by positivity)
  obtain ⟨C, _, hC⟩ := walk_error_bound hδ hb
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * C / η)] with n hn i hi
  have h₁ := mul_le_mul_of_nonneg_left hi hδ.le
  have h₂ := (div_le_iff₀ hη).mp hn
  have h₃ : η / (4 * M) * (M * (n : ℝ)) = η * (n : ℝ) / 4 := by
    field_simp
  rw [h₃] at h₁
  linarith [hC i]

private theorem splice_suffix_difference (k : ℕ) (a b : ℕ → ℤ) (x : ℤ)
    {γ E : ℝ} {H : ℕ} (hbound : ∀ i ≤ H, |(walkPath b i : ℝ) + γ * i| ≤ E / 2)
    {i j : ℕ} (hi : k < i) (hj : j ≤ H) (hij : i ≤ j) :
    (walkPath (spliceIncrements k a x b) j : ℝ) -
      (walkPath (spliceIncrements k a x b) i : ℝ) + γ * ((j : ℝ) - i) ≤ E := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ i by omega)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ j by omega)
  have hp := abs_le.mp (hbound p (by omega))
  have hq := abs_le.mp (hbound q (by omega))
  simp only [walkPath_splice_after, Int.cast_add, Nat.cast_add]
  linarith [hp.1, hq.2]

private theorem eventually_splice_tree_estimates
    (decode : (ℕ → ℤ) → PlaneTree)
    (hdecode : ∀ {ω : ℕ → ℤ} {l : ℕ}, walkHitting ω = l →
      (∀ i < l, -1 ≤ ω i) → (decode ω).increments = (List.range l).map ω)
    {γ J : ℝ} (hγ : 0 < γ) (hJ : 0 < J)
    (k : ℕ) {a b : ℕ → ℤ} (ha : a ∈ prefixEvent (k + 1))
    (haskip : ∀ i, -1 ≤ a i) (hbskip : ∀ i, -1 ≤ b i) (x : ℕ → ℤ)
    (hx : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop (𝓝 J))
    (hb : Tendsto (fun i : ℕ => (walkPath b i : ℝ) / (i : ℝ)) atTop (𝓝 (-γ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let ω := spliceIncrements k a (x n) b
      let t := decode ω
      t.maximalVertices.card = 1 ∧
      dist ((t.maxDegree : ℝ) / n) (γ * scaledHittingTime n ω) ≤ ε ∧
      (largestDetachedSize t ⟨t.maxDegreeVertex, t.maxDegreeVertex_isVertex⟩ : ℝ) / n ≤ ε := by
  let w (n : ℕ) := spliceIncrements k a (x n) b
  have hH := tendsto_scaledHittingTime_splice hγ hJ k ha x hx hb
  have hHpos := hH.eventually_const_lt (div_pos hJ hγ)
  let M := J / γ + 1
  have hM : 0 < M := add_pos (div_pos hJ hγ) one_pos
  let η := min (J / 4) (ε * γ / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηJ : η ≤ J / 4 := min_le_left _ _
  have hηε : η ≤ ε * γ / 2 := min_le_right _ _
  have hxpos := hx.eventually_const_lt (show J / 2 < J by linarith)
  have hpref : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range k, (a i : ℝ) / (n : ℝ) < J / 2 := by
    rw [eventually_all_finset]
    intro i _
    exact (tendsto_const_div_atTop_nhds_zero_nat (a i : ℝ)).eventually_lt_const (by positivity)
  have hdegree : Tendsto (fun n : ℕ => ((x n : ℝ) + 1) / n) atTop (𝓝 J) := by
    simpa only [← add_div, add_zero] using hx.add (tendsto_const_div_atTop_nhds_zero_nat 1)
  have hclose : ∀ᶠ n : ℕ in atTop,
      dist (((x n : ℝ) + 1) / n) (γ * scaledHittingTime n (w n)) < ε := by
    have h := hdegree.dist (hH.const_mul γ)
    rw [mul_div_cancel₀ _ hγ.ne', dist_self] at h
    exact h.eventually_lt_const hε
  have houtside : ∀ᶠ n : ℕ in atTop,
      (γ * (k : ℝ) + (walkPath a k : ℝ)) / (n : ℝ) < ε * γ / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_lt_const (by positivity)
  have hone : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) < ε * γ / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_lt_const (by positivity)
  have hwindow := hH.eventually_lt_const (show J / γ < M from lt_add_one _)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hHpos, hwindow, hxpos, hpref, hclose,
    houtside, hone, eventually_suffix_bound hM hη hb] with
    n hn hpos hwindow hjump hpref hclose hout hone hsuf
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hxgt : (J / 2) * (n : ℝ) < (x n : ℝ) := (lt_div_iff₀ hnR).mp hjump
  have hfin : walkHitting (w n) < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => ?_
    have hzero : scaledHittingTime n (w n) = 0 := by simp [scaledHittingTime, htop]
    exact hpos.ne' hzero
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have hsurv : w n ∈ prefixEvent (k + 1) := by
    intro i hi
    rw [walkPath_splice_before _ _ _ _ _ (by omega)]
    exact ha i hi
  rw [prefixEvent_eq_le_walkHitting] at hsurv
  change ((k + 1 : ℕ) : ℕ∞) ≤ walkHitting (w n) at hsurv
  rw [← hl] at hsurv
  have hk : k < l := ENat.natCast_le_natCast.mp hsurv
  have hskip (i : ℕ) (_ : i < l) : -1 ≤ w n i := by
    rcases lt_trichotomy i k with hi | rfl | hi
    · simpa [w, spliceIncrements_apply_of_lt hi] using haskip i
    · have hxnonneg : (0 : ℝ) ≤ (x n : ℝ) := (mul_nonneg (by positivity) hnR.le).trans hxgt.le
      have hxnonneg' : (0 : ℤ) ≤ x n := by exact_mod_cast hxnonneg
      simpa [w] using (show (-1 : ℤ) ≤ x n by omega)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ i by omega)
      simpa [w, show k + 1 + m = k + m + 1 by omega] using hbskip m
  let t := decode (w n)
  have hc := hdecode hl.symm hskip
  have hsize : t.size = l := by simpa [t] using congrArg List.length hc
  have hcode : (List.range t.size).map (w n) = t.increments := by
    rw [hsize]
    exact hc.symm
  have hscaled : scaledHittingTime n (w n) = (t.size : ℝ) / n := by
    simp [scaledHittingTime, ← hl, hsize]
  have hbound : (t.size : ℝ) ≤ M * n := by
    rw [hscaled] at hwindow
    exact ((div_lt_iff₀ hnR).mp hwindow).le
  have herr (i j : ℕ) (hi : k < i) (hj : j ≤ t.size) (hij : i ≤ j) :
      (walkPath (w n) j : ℝ) - (walkPath (w n) i : ℝ) +
        γ * ((j : ℝ) - i) ≤ η * (n : ℝ) := by
    apply splice_suffix_difference k a b (x n) (H := t.size) ?_ hi hj hij
    intro r hr
    exact hsuf r ((Nat.cast_le.mpr hr).trans hbound)
  have hmax (i : ℕ) (hi : i < t.size) (hne : i ≠ k) : w n i < w n k := by
    rw [show w n k = x n from spliceIncrements_apply_self k a (x n) b]
    suffices h : (w n i : ℝ) < (x n : ℝ) by exact_mod_cast h
    rcases lt_or_gt_of_ne hne with hik | hki
    · rw [show w n i = a i from spliceIncrements_apply_of_lt hik _ _ _]
      exact ((div_lt_iff₀ hnR).mp (hpref i (Finset.mem_range.mpr hik))).trans hxgt
    · have hbnd := herr i (i + 1) hki (by omega) (by omega)
      rw [walkPath_succ, Int.cast_add, Nat.cast_add, Nat.cast_one] at hbnd
      have hle := mul_le_mul_of_nonneg_right hηJ hnR.le
      nlinarith
  obtain ⟨u, hu, huniq, hv, hdeg⟩ :=
    maximalVertices_of_strict_step hcode (hsize ▸ hk) hmax
  refine ⟨by rw [huniq, Finset.card_singleton], ?_, ?_⟩
  · rw [show (t.maxDegree : ℝ) = (x n : ℝ) + 1 by
      exact_mod_cast (show (t.maxDegree : ℤ) = x n + 1 by simpa [w] using hdeg)]
    exact hclose.le
  · apply (div_le_iff₀ hnR).mpr
    have hdet := largestDetachedSize_of_suffix_bound hcode (hv.symm ▸ hu) hγ herr
    apply hdet.trans
    rw [max_le_iff, div_le_iff₀ hγ, div_le_iff₀ hγ]
    have hw : walkPath (w n) k = walkPath a k := walkPath_splice_before _ _ _ _ _ le_rfl
    rw [hw]
    have hηn := mul_le_mul_of_nonneg_right hηε hnR.le
    have ha := (div_lt_iff₀ hnR).mp hout
    have hb := (div_lt_iff₀ hnR).mp hone
    constructor <;> linarith

open BGW.Analysis.RegularVariation BGW.Probability.TotalVariation

private theorem ae_iid_steps (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hskip : ν {z : ℤ | z < -1} = 0) :
    ∀ᵐ b ∂(iidStepLaw ν).toMeasure, ∀ i, -1 ≤ b i := by
  apply ae_all_iff.mpr
  intro i
  rw [iidStepLaw_toMeasure]
  apply (ae_map_iff (measurable_pi_apply i).aemeasurable MeasurableSet.of_discrete).mp
  rw [Measure.infinitePi_map_eval]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hskip] with z hz
  exact le_of_not_gt hz

private theorem tendsto_splice_event_probability
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) (S : ℕ → Set (ℕ → ℤ))
    (hS : ∀ n, MeasurableSet (S n))
    (hevent : ∀ (k : ℕ) (a b : ℕ → ℤ) (x : ℕ → ℤ) (J : ℝ),
      a ∈ prefixEvent (k + 1) → (∀ i, -1 ≤ a i) → (∀ i, -1 ≤ b i) →
      γ ≤ J →
      Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop (𝓝 J) →
      Tendsto (fun i : ℕ => (walkPath b i : ℝ) / (i : ℝ)) atTop (𝓝 (-γ)) →
      ∀ᶠ n in atTop, spliceIncrements k a (x n) b ∈ S n) :
    Tendsto (fun n : ℕ => (conditionedPathLaw ν n).toMeasure.real (S n)) atTop (𝓝 1) := by
  let Q := paretoJumpLaw (zero_lt_one.trans hβ) hγ
  have htail (y : ℝ) (hy : γ ≤ y) :
      Q.toMeasure.real (Ici y) = (γ / y) ^ β :=
    paretoJumpLaw_real_Ici (zero_lt_one.trans hβ) hγ hy
  have hatom (y : ℝ) : Q.toMeasure {y} = 0 := by
    change paretoMeasure γ β {y} = 0
    rw [paretoMeasure, withDensity_apply _ (measurableSet_singleton y)]
    simp
  obtain ⟨X, J, hX, _, hXlaw, _, hconv⟩ :=
    exists_tailStep_coupling ν hγ hreg Q htail hatom
  let W := ℕ → ℤ
  let U := BGW.Probability.RealCoupling.unitProbability
  let B := (iidStepLaw ν).toMeasure
  have hcomp (k : ℕ) :
      Tendsto (fun n => (oneBigJumpAtLaw ν γ n k).toMeasure.real (S n)) atTop (𝓝 1) := by
    let A := (conditionedPathLaw ν (k + 1)).toMeasure
    let M := A.prod (U.prod B)
    let F (n : ℕ) (q : W × ℝ × W) := spliceIncrements k q.1 (X n q.2.1) q.2.2
    have hF (n : ℕ) : Measurable (F n) := (measurable_spliceIncrements k).comp <|
      measurable_fst.prodMk (((hX n).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    have hA : ∀ᵐ a ∂A, a ∈ prefixEvent (k + 1) ∧ ∀ i, -1 ≤ a i := by
      change ∀ᵐ a ∂(conditionedPathLaw ν (k + 1)).toMeasure, _
      rw [conditionedPathLaw_toMeasure ν (prefix_ne_zero ν hreg k)]
      exact Measure.ae_smul_measure ((ae_restrict_mem (measurableSet_prefixEvent _)).and
        (ae_restrict_of_ae (ae_iid_steps ν hskip))) _
    have h1 : MeasurePreserving Prod.fst M A := measurePreserving_fst
    have h2 : MeasurePreserving (fun q : W × ℝ × W => q.2.1) M U :=
      (measurePreserving_fst (μ := U) (ν := B)).comp (measurePreserving_snd (μ := A))
    have h3 : MeasurePreserving (fun q : W × ℝ × W => q.2.2) M B :=
      (measurePreserving_snd (μ := U) (ν := B)).comp (measurePreserving_snd (μ := A))
    have hB : ∀ᵐ b ∂B, (∀ i, -1 ≤ b i) ∧
        Tendsto (fun i : ℕ => (walkPath b i : ℝ) / (i : ℝ)) atTop (𝓝 (-γ)) :=
      (ae_iid_steps ν hskip).and (ae_walk_average ν hint hmean)
    have hgood : ∀ᵐ q ∂M, ∀ᶠ n in atTop, q ∈ F n ⁻¹' S n := by
      filter_upwards [h1.quasiMeasurePreserving.ae hA, h2.quasiMeasurePreserving.ae hconv,
        h3.quasiMeasurePreserving.ae hB] with q qa qj qb
      exact hevent k q.1 q.2.2 (fun n => X n q.2.1) (J q.2.1) qa.1 qa.2 qb.1 qj.1 qj.2 qb.2
    have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      (μ := M) (L := atTop) MeasurableSet.univ
      (fun n => hF n (hS n)) (by simpa only [mem_univ, iff_true] using hgood)
    have hlim : Tendsto (fun n => M.real (F n ⁻¹' S n)) atTop (𝓝 1) := by
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, Function.comp_def] using
        (ENNReal.tendsto_toReal (measure_ne_top M univ)).comp ht
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hsplit : M.map (Prod.map id (Prod.map (X n) id)) =
        A.prod ((tailStepLaw ν (γ * (n : ℝ))).toMeasure.prod B) := by
      change (A.prod (U.prod B)).map _ = _
      rw [← Measure.map_prod_map _ _ measurable_id ((hX n).prodMap measurable_id),
        ← Measure.map_prod_map _ _ (hX n) measurable_id]
      simp only [Measure.map_id]
      rw [show U.map (X n) = _ from hXlaw n hn]
    have hlaw : (oneBigJumpAtLaw ν γ n k).toMeasure = M.map (F n) := by
      rw [oneBigJumpAtLaw_toMeasure]
      change (A.prod ((tailStepLaw ν (γ * (n : ℝ))).toMeasure.prod B)).map _ = _
      rw [← hsplit, Measure.map_map (measurable_spliceIncrements k) (by fun_prop)]
      rfl
    rw [hlaw]
    simp only [measureReal_def, Measure.map_apply (hF n) (hS n)]
  have hs := summable_survivalTail_add_one ν hγ hint hmean hskip
  let w (k : ℕ) := survivalTail ν (k + 1) / expectedHittingTime ν
  have hE := zero_lt_one.trans_le (one_le_expectedHittingTime ν hs)
  have hw (k : ℕ) : 0 ≤ w k := div_nonneg ENNReal.toReal_nonneg hE.le
  have hws : Summable w := hs.div_const _
  have hsum : (∑' k, w k) = 1 := by
    rw [show (∑' k, w k) = _ from tsum_div_const, ← expectedHittingTime, div_self hE.ne']
  have hsumlaw (n : ℕ) : (oneBigJumpPathLaw ν γ n).toMeasure.real (S n) =
      ∑' k, w k * (oneBigJumpAtLaw ν γ n k).toMeasure.real (S n) := by
    let f (k : ℕ) := w k * (oneBigJumpAtLaw ν γ n k).toMeasure.real (S n)
    have hf (k : ℕ) : 0 ≤ f k := mul_nonneg (hw k) measureReal_nonneg
    have hfS : Summable f := hws.of_nonneg_of_le hf fun k =>
      mul_le_of_le_one_right (hw k) measureReal_le_one
    have hfENN (k : ℕ) :
        ENNReal.ofReal (f k) =
          ENNReal.ofReal (w k) * (oneBigJumpAtLaw ν γ n k).toMeasure (S n) := by
      rw [show f k = _ from rfl, ENNReal.ofReal_mul (hw k), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [measureReal_def, oneBigJumpPathLaw_toMeasure ν γ n hs,
      Measure.sum_apply _ (hS n)]
    simp only [Measure.smul_apply, smul_eq_mul]
    change (∑' k, ENNReal.ofReal (w k) * (oneBigJumpAtLaw ν γ n k).toMeasure (S n)).toReal =
      ∑' k, f k
    simp_rw [← hfENN]
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hfS, ENNReal.toReal_ofReal (tsum_nonneg hf)]
  have hlim : Tendsto (fun n => (oneBigJumpPathLaw ν γ n).toMeasure.real (S n)) atTop (𝓝 1) := by
    simp_rw [hsumlaw]
    rw [← hsum]
    exact tendsto_tsum_of_dominated_convergence hws
      (f := fun n k => w k * (oneBigJumpAtLaw ν γ n k).toMeasure.real (S n))
      (g := w)
      (fun k => by simpa only [mul_one] using (hcomp k).const_mul (w k))
      (Eventually.of_forall fun n k =>
        (Real.norm_of_nonneg (mul_nonneg (hw k) measureReal_nonneg)).trans_le
          (mul_le_of_le_one_right (hw k) measureReal_le_one))
  have hTV := tendsto_tvDist_conditionedPathLaw_oneBigJumpPathLaw ν hβ hγ hint hmean hskip hreg
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using hTV.add (tendsto_iff_dist_tendsto_zero.mp hlim))
  let P := (conditionedPathLaw ν n).toMeasure
  let R := (oneBigJumpPathLaw ν γ n).toMeasure
  let V := P.toSignedMeasure - R.toSignedMeasure
  have hv : ENNReal.ofReal |P.real (S n) - R.real (S n)| ≤ etvDist P R := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation univ
    rw [← Measure.toSignedMeasure_sub_apply (hS n), ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation (S n)).trans (measure_mono (subset_univ _))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P R) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist, ← Real.dist_eq] at hv'
  exact (dist_triangle (P.real (S n)) (R.real (S n)) 1).trans (add_le_add_left hv' _)

end BGW.Looptrees.TailTreeMaximumSplice
