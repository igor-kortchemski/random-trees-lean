/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.StableConvergence
public import BGW.Looptrees.CircleLimit
import BGW.MetricMeasure.ScaledGHDist
import BGW.StableTrees.SupremumCauchyDoob
import BGW.StableTrees.ExcursionMarkov
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Portmanteau
/-!
# Auxiliary estimates for the parameter-one looptree limit
This module reduces right-continuous suprema to countable suprema and gives the circle
distortion estimate, deterministic estimates for aligned excursions and Vervaat transforms, and
the drift and excursion lifetime-window estimates.
-/
@[expose] public section
noncomputable section
open Filter Set Topology
open scoped Topology
open BGW.Skorokhod
namespace BGW.Looptrees.ParameterOneAux

/-- A real lower cutoff preserves right continuity when it is applied to a right-continuous
observation and assigns zero below the cutoff. -/
theorem continuousWithinAt_ite_le_right (c : ℝ) (g : unitInterval → ℝ) (t : unitInterval)
    (hg : ContinuousWithinAt g (Ici t) t) :
    ContinuousWithinAt (fun (u : unitInterval) => if c ≤ (u : ℝ) then g u else 0)
    (Ici t) t := by
  by_cases ht : c ≤ (t : ℝ)
  · apply hg.congr
    · intro u hu
      simp [ht.trans hu]
    · simp [ht]
  · have htc : (t : ℝ) < c := lt_of_not_ge ht
    have hz : ContinuousWithinAt (fun _ : unitInterval => (0 : ℝ)) (Ici t) t :=
      continuousWithinAt_const
    apply hz.congr_of_eventuallyEq
    · have hnhd : {u : unitInterval | (u : ℝ) < c} ∈ 𝓝 t :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds htc
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnhd] with u hu
      simp [not_le_of_gt hu]
    · simp [ht]

private theorem excursionInf_le_any (f : D 1 ℝ) {r t u : unitInterval}
    (hu : u ∈ Icc r t) : excursionInf f r t ≤ f u := by
  apply csInf_le ((isBounded_range f).bddBelow.mono (image_subset_range _ _))
  exact ⟨u, hu, rfl⟩

private theorem le_excursionInf_any (f : D 1 ℝ) {r t : unitInterval} (hrt : r ≤ t)
    {c : ℝ} (hc : ∀ u ∈ Icc r t, c ≤ f u) : c ≤ excursionInf f r t := by
  have hne : (f '' Icc r t).Nonempty := ⟨f r, r, ⟨le_rfl, hrt⟩, rfl⟩
  apply le_csInf hne
  rintro _ ⟨u, hu, rfl⟩
  exact hc u hu

private theorem excursionInf_antitone_right_any (f : D 1 ℝ) {r s t : unitInterval}
    (hrs : r ≤ s) (hst : s ≤ t) : excursionInf f r t ≤ excursionInf f r s := by
  apply le_excursionInf_any f hrs
  intro u hu
  exact excursionInf_le_any f ⟨hu.1, hu.2.trans hst⟩

/-- The running infimum of any real càdlàg path is right-continuous in its right endpoint.
No nonnegative-jump hypothesis is needed because only the right-sided limit is asserted. -/
theorem continuousWithinAt_excursionInf_right (f : D 1 ℝ) (r t : unitInterval) :
    ContinuousWithinAt (excursionInf f r) (Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hright⟩ := exists_right_oscillation f t (half_pos hε)
  by_cases hrt : r ≤ t
  · refine ⟨δ, hδ, ?_⟩
    intro s hs hclose
    have hts : t ≤ s := hs
    rcases hts.eq_or_lt with heq | hlt
    · have : s = t := heq.symm
      subst s
      simpa only [dist_self] using hε
    · have hreal : (s : ℝ) - t < δ := by
        have hdist : |(s : ℝ) - t| < δ := by
          simpa [Real.dist_eq, Subtype.dist_eq] using hclose
        exact (abs_lt.mp hdist).2
      have hupper : excursionInf f r s ≤ excursionInf f r t :=
        excursionInf_antitone_right_any f hrt hlt.le
      have hlower : excursionInf f r t - ε / 2 ≤ excursionInf f r s := by
        apply le_excursionInf_any f (hrt.trans hlt.le)
        intro u hu
        by_cases hut : u ≤ t
        · have hmin := excursionInf_le_any f (r := r) (t := t) (u := u) ⟨hu.1, hut⟩
          linarith
        · have htu : t ≤ u := le_of_not_ge hut
          have hnut : (u : ℝ) < t + δ := by
            have hus : (u : ℝ) ≤ s := hu.2
            linarith
          have hdist := hright u htu hnut
          rw [Real.dist_eq] at hdist
          have hmin := excursionInf_le_any f (r := r) (t := t) (u := t) ⟨hrt, le_rfl⟩
          have habs := (abs_lt.mp hdist).1
          linarith
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper)]
      calc
        -(excursionInf f r s - excursionInf f r t) =
            excursionInf f r t - excursionInf f r s := by ring
        _ ≤ ε / 2 := by linarith only [hlower]
        _ < ε := by linarith
  · have htr : t < r := lt_of_not_ge hrt
    refine ⟨min δ ((r : ℝ) - t), lt_min hδ (sub_pos.mpr htr), ?_⟩
    intro s hs hclose
    have hsr : s < r := by
      have hdist' : |(s : ℝ) - t| < min δ ((r : ℝ) - t) := by
        simpa [Real.dist_eq, Subtype.dist_eq] using hclose
      have hdist : |(s : ℝ) - t| < (r : ℝ) - t :=
        hdist'.trans_le (min_le_right _ _)
      change (s : ℝ) < r
      have hlow := (abs_lt.mp hdist).2
      linarith
    have htEmpty : Icc r t = (∅ : Set unitInterval) := Icc_eq_empty_of_lt htr
    have hsEmpty : Icc r s = (∅ : Set unitInterval) := Icc_eq_empty_of_lt hsr
    simp [excursionInf, htEmpty, hsEmpty, hε]

/-- The truncated ancestral coordinate is right-continuous in its observation time for every
real càdlàg path, including paths with negative jumps. -/
theorem continuousWithinAt_excursionTotalCoord_right (f : D 1 ℝ) (r t : unitInterval) :
    ContinuousWithinAt (excursionTotalCoord f r) (Ici t) t := by
  let g : unitInterval → ℝ := fun u => max (excursionInf f r u - Function.leftLim f r) 0
  have hg : ContinuousWithinAt g (Ici t) t :=
    ((continuousWithinAt_excursionInf_right f r t).sub continuousWithinAt_const).max
      continuousWithinAt_const
  change ContinuousWithinAt (fun u => if r ≤ u then g u else 0) (Ici t) t
  exact continuousWithinAt_ite_le_right (r : ℝ) g t hg

private theorem iSup_rightContinuous_eq (F : unitInterval → ℝ) (S : Set unitInterval)
    (hSd : Dense S) (hright : ∀ t, ContinuousWithinAt F (Ici t) t)
    (hbound : BddAbove (range F)) :
    (⨆ t, F t) = ⨆ q : Option S, q.elim (F 1) (fun q => F q.1) := by
  have hb : BddAbove (range (fun q : Option S => q.elim (F 1) (fun q => F q.1))) := by
    apply hbound.mono
    rintro _ ⟨q, rfl⟩
    cases q with
    | none => exact ⟨1, rfl⟩
    | some q => exact ⟨q.1, rfl⟩
  apply le_antisymm
  · apply ciSup_le
    intro t
    by_cases ht : t = 1
    · subst t
      exact le_ciSup hb none
    · have ht' : t < 1 := lt_of_le_of_ne t.2.2 ht
      obtain ⟨v, _hvanti, hvwin, hvlim⟩ := hSd.exists_seq_strictAnti_tendsto_of_lt ht'
      have hlim : Tendsto (fun n => F (v n)) atTop (𝓝 (F t)) := by
        apply (hright t).tendsto.comp
        exact tendsto_nhdsWithin_iff.mpr
          ⟨hvlim, Eventually.of_forall fun n => (hvwin n).1.1.le⟩
      show F t ≤ ⨆ q : Option S, q.elim (F 1) (fun q => F q.1)
      apply le_of_tendsto hlim
      apply Eventually.of_forall
      intro n
      exact le_ciSup hb (some ⟨v n, (hvwin n).2⟩)
  · apply ciSup_le
    intro q
    cases q with
    | none => exact le_ciSup hbound 1
    | some q => exact le_ciSup hbound q.1

/-- A family measurable at each fixed time, bounded above on every path, and right-continuous in
its unit-interval argument has a measurable real supremum. The terminal time is added to a
countable dense family. -/
theorem measurable_iSup_rightContinuous {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → unitInterval → ℝ) (hmeas : ∀ t, Measurable fun ω => F ω t)
    (hright : ∀ ω t, ContinuousWithinAt (F ω) (Ici t) t)
    (hbound : ∀ ω, BddAbove (range (F ω))) :
    Measurable fun ω => ⨆ t, F ω t := by
  classical
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  let : Countable S := hSc
  have heq (ω : Ω) := iSup_rightContinuous_eq (F ω) S hSd (hright ω) (hbound ω)
  simp_rw [heq]
  apply Measurable.iSup
  intro q
  cases q with
  | none => exact hmeas 1
  | some q => exact hmeas q.1

/-- If two times have the same coordinate at `s`, their loop distance is bounded by the sum of
the residuals at those two times. Exhaustion identifies both residuals with coordinate sums. -/
theorem excursionLoopDist_le_residual_add_residual_of_coord_eq (f : D 1 ℝ)
    (hf : IsLoopExcursion f) (hex : ExcursionExhaustion f) (s t p : unitInterval)
    (hcoord : excursionTotalCoord f s p = excursionTotalCoord f s t) :
    excursionLoopDist f t p ≤
      (f t - excursionTotalCoord f s t) + (f p - excursionTotalCoord f s p) := by
  classical
  let rest (u r : unitInterval) := if r = s then 0 else excursionTotalCoord f r u
  have hrest (u : unitInterval) : HasSum (rest u) (f u - excursionTotalCoord f s u) := by
    exact hasSum_ite_sub_hasSum (hex u) s
  have hterm (r : unitInterval) : excursionLoopTerm f t p r ≤ rest t r + rest p r := by
    by_cases hr : r = s
    · subst r
      have ht := (excursionTotalCoord_spec f hf s t).1
      have hp := (excursionTotalCoord_spec f hf s p).1
      have hzero : excursionLoopTerm f t p s = 0 := by
        rw [excursionLoopTerm, hcoord]
        exact (loopCircleDist_laws (excursionJump f s)
          ((excursionJump_nonneg f hf).1 s) _ _ _ ht ht ht).2.1
      simp [rest, hzero]
    · have ht := (excursionTotalCoord_spec f hf r t).1
      have hp := (excursionTotalCoord_spec f hf r p).1
      simp only [rest, hr, ite_false]
      calc
        excursionLoopTerm f t p r ≤
            |excursionTotalCoord f r t - excursionTotalCoord f r p| :=
          (loopCircleDist_laws (excursionJump f r)
            ((excursionJump_nonneg f hf).1 r) _ _ _ ht hp hp).2.2.2.2
        _ ≤ excursionTotalCoord f r t + excursionTotalCoord f r p :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg ht.1, abs_of_nonneg hp.1])
  calc
    excursionLoopDist f t p = ∑' r, excursionLoopTerm f t p r := rfl
    _ ≤ ∑' r, (rest t r + rest p r) :=
      (summable_excursionLoopTerm f hf t p).tsum_le_tsum hterm
        ((hrest t).summable.add (hrest p).summable)
    _ = (f t - excursionTotalCoord f s t) + (f p - excursionTotalCoord f s p) := by
      rw [(hrest t).summable.tsum_add (hrest p).summable, (hrest t).tsum_eq,
        (hrest p).tsum_eq]

/-- The selected positive-jump circle is `2 R`-dense in the coded looptree, where `R` bounds
every residual `f t - p_s(t)`. -/
theorem ghDist_coded_addCircle_le_two_residual (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (hex : ExcursionExhaustion f) (s : unitInterval) [Fact (0 < excursionJump f s)]
    (R : ℝ) (hR : ∀ t, f t - excursionTotalCoord f s t ≤ R) :
    GromovHausdorff.ghDist (CodedLooptree ⟨f, hf⟩) (AddCircle (excursionJump f s)) ≤
      2 * R := by
  classical
  have hs : 0 < excursionJump f s := Fact.out
  let e : LoopExcursion := ⟨f, hf⟩
  obtain ⟨Φ, hΦiso, hΦ⟩ := exists_loop_isometry e s hs
  let E := hΦiso.isometryEquivOnRange
  let Ψ : Set.range Φ → AddCircle (excursionJump f s) := fun x => E.symm x
  have hpoint (x : CodedLooptree e) : ∃ y ∈ Set.range Φ, dist x y ≤ 2 * R := by
    obtain ⟨t, rfl⟩ := looptreeProjection_surjective e x
    let u := excursionTotalCoord f s t
    let v := excursionJump f s - u
    have hu : u ∈ Icc 0 (excursionJump f s) := (excursionTotalCoord_spec f hf s t).1
    have hv : v ∈ Icc 0 (excursionJump f s) := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
    have hp := loopPassageTime_spec e s hs v hv
    have hcoord : excursionTotalCoord f s (loopPassageTime f s v) = u := by
      rw [(excursionTotalCoord_spec f hf s _).2.1 hp.2.1, hp.2.2]
      dsimp [v]
      ring
    refine ⟨Φ (v : AddCircle (excursionJump f s)), ⟨v, rfl⟩, ?_⟩
    rw [hΦ v hv, dist_looptreeProjection]
    exact (excursionLoopDist_le_residual_add_residual_of_coord_eq f hf hex s t _ hcoord).trans
      ((add_le_add (hR t) (hR _)).trans_eq (by ring))
  have happrox : GromovHausdorff.ghDist (CodedLooptree e)
      (AddCircle (excursionJump f s)) ≤ 2 * R + (0 : ℝ) / 2 + 0 := by
    apply GromovHausdorff.ghDist_le_of_approx_subsets Ψ
    · exact hpoint
    · intro y
      refine ⟨E y, ?_⟩
      change dist y (E.symm (E y)) ≤ 0
      rw [E.symm_apply_apply, dist_self]
    · intro x y
      have hxy := E.symm.isometry.dist_eq x y
      change |dist x y - dist (E.symm x) (E.symm y)| ≤ 0
      rw [hxy, sub_self, abs_zero]
  simpa using happrox

/-- The GH class of the circle of positive circumference `L`, represented directly by
`AddCircle L`, agrees with `circleGH L`. -/
theorem toGHSpace_addCircle_eq_circleGH (L : ℝ) [Fact (0 < L)] :
    GromovHausdorff.toGHSpace (AddCircle L) = circleGH L := by
  have hL : 0 < L := Fact.out
  rw [circleGH_of_pos hL]
  let c : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let e₁ : AddCircle L ≃ᵢ BGW.MetricMeasure.ScaledMetric c (AddCircle L) :=
    { toEquiv := BGW.MetricMeasure.ScaledMetric.equiv c (AddCircle L)
      isometry_toFun := by
        apply Isometry.of_dist_eq
        intro x y
        change 1 * dist x y = dist x y
        rw [one_mul] }
  let d : Set.Ioi (0 : ℝ) := ⟨(c : ℝ) * L, mul_pos c.2 hL⟩
  have he : AddCircle L ≃ᵢ BGW.MetricMeasure.ScaledMetric d (AddCircle (1 : ℝ)) :=
    e₁.trans (scaledAddCircleUnitEquiv c hL)
  have hd : d = ⟨L, hL⟩ := Subtype.ext (by simp [d, c])
  rw [hd] at he
  exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨he⟩

/-- The unit additive circle has diameter at most one half. -/
theorem diam_addCircle_one_le_half :
    Metric.diam (Set.univ : Set (AddCircle (1 : ℝ))) ≤ 1 / 2 := by
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  intro x _ y _
  rw [dist_eq_norm]
  simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x - y)

/-- Circumference perturbation by `L - 1` changes the GH class by at most `|L - 1| / 4`. -/
theorem dist_circleGH_circleGH_one_le {L : ℝ} (hL : 0 < L) :
    dist (circleGH L) (circleGH (1 : ℝ)) ≤ |L - 1| / 4 := by
  rw [circleGH_of_pos hL, circleGH_of_pos zero_lt_one]
  have h := BGW.MetricMeasure.ghDist_scaledMetric_scaledMetric_le_half
    (X := AddCircle (1 : ℝ)) (⟨L, hL⟩ : Set.Ioi (0 : ℝ)) ⟨1, zero_lt_one⟩
  calc
    dist (GromovHausdorff.toGHSpace _) (GromovHausdorff.toGHSpace _) ≤
        |L - 1| * Metric.diam (Set.univ : Set (AddCircle (1 : ℝ))) / 2 := h
    _ ≤ |L - 1| / 4 := by
      have hd := diam_addCircle_one_le_half
      have ha := abs_nonneg (L - 1)
      nlinarith

/-- The geometric error bound: projection to the embedded circle gives error at most `2R`,
and circumference rescaling contributes at most `|L - 1| / 4`. -/
theorem dist_looptreeGH_addCircle_one_le (f : D 1 ℝ)
    (hf : f ∈ goodLoopExcursions) (s : unitInterval) (R : ℝ)
    (hR : ∀ t, f t - excursionTotalCoord f s t ≤ R)
    (hOne : circleGH (1 : ℝ) = GromovHausdorff.toGHSpace (AddCircle (1 : ℝ)))
    (hpos : 0 < excursionJump f s) :
    dist (looptreeGH f) (GromovHausdorff.toGHSpace (AddCircle (1 : ℝ))) ≤
      2 * R + |excursionJump f s - 1| / 4 := by
  let _ : Fact (0 < excursionJump f s) := ⟨hpos⟩
  have hgeom := ghDist_coded_addCircle_le_two_residual f hf.1 hf.2 s _ hR
  have hcircle := dist_circleGH_circleGH_one_le (L := excursionJump f s) hpos
  rw [hOne] at hcircle
  change dist (GromovHausdorff.toGHSpace (CodedLooptree ⟨f, hf.1⟩))
    (GromovHausdorff.toGHSpace (AddCircle (excursionJump f s))) ≤ _ at hgeom
  rw [toGHSpace_addCircle_eq_circleGH _] at hgeom
  simp only [looptreeGH, hf.1]
  calc
    dist (GromovHausdorff.toGHSpace (CodedLooptree ⟨f, hf.1⟩))
        (GromovHausdorff.toGHSpace (AddCircle (1 : ℝ))) ≤
        dist (GromovHausdorff.toGHSpace (CodedLooptree ⟨f, hf.1⟩))
          (GromovHausdorff.toGHSpace (AddCircle (excursionJump f s))) +
        dist (GromovHausdorff.toGHSpace (AddCircle (excursionJump f s)))
          (GromovHausdorff.toGHSpace (AddCircle (1 : ℝ))) := dist_triangle _ _ _
    _ ≤ 2 * R + |excursionJump f s - 1| / 4 := by
      rw [toGHSpace_addCircle_eq_circleGH _]
      exact add_le_add hgeom hcircle

private theorem abs_leftLim_sub_le_of_eventually (f : D 1 ℝ) (t : unitInterval)
    [NeBot (𝓝[<] t)] (c e : ℝ)
    (h : ∀ᶠ u in 𝓝[<] t, |f u - (c - (u : ℝ))| ≤ e) :
    |Function.leftLim f t - (c - (t : ℝ))| ≤ e := by
  have hc : Continuous (fun u : unitInterval => c - (u : ℝ)) :=
    continuous_const.sub continuous_subtype_val
  exact isClosed_Iic.mem_of_tendsto
    (((isCadlag f).tendsto_nhdsLT_leftLim t).sub
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).abs h

/-- Beyond the start of an affine approximation, positive jumps are at most twice its error. -/
theorem positiveJump_le_of_tail_error (f : D 1 ℝ) {a e : ℝ} (he : 0 ≤ e)
    (h : ∀ t : unitInterval, a ≤ (t : ℝ) → |f t - (1 - (t : ℝ))| ≤ e)
    (t : unitInterval) (ht : a < (t : ℝ)) (ht0 : 0 < (t : ℝ)) :
    max (f t - Function.leftLim f t) 0 ≤ 2 * e := by
  let _ : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  have hnear : ∀ᶠ (u : unitInterval) in 𝓝[<] t, a < (u : ℝ) :=
    (continuous_subtype_val.continuousAt.tendsto.eventually
      (Ioi_mem_nhds ht)).filter_mono nhdsWithin_le_nhds
  have hleft := abs_leftLim_sub_le_of_eventually f t 1 e
    (hnear.mono fun u hu => h u hu.le)
  exact max_le (by linarith [(abs_le.mp (h t ht.le)).2, (abs_le.mp hleft).1])
    (by positivity)

/-- Jump-size and residual bounds for an excursion aligned at a positive jump time,
including the terminal time one. -/
theorem jump_error_and_residual_le_of_aligned (f : D 1 ℝ) (s : unitInterval)
    (hs : 0 < (s : ℝ)) {e : ℝ}
    (h : ∀ t : unitInterval, |f t - ((if s ≤ t then 1 else 0) - (t : ℝ))| ≤ e) :
    |excursionJump f s - 1| ≤ 2 * e ∧
      (⨆ t, f t - excursionTotalCoord f s t) ≤ 3 * e := by
  have he := (abs_nonneg _).trans (h s)
  let _ : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hbefore : ∀ᶠ (u : unitInterval) in 𝓝[<] s, u < s := self_mem_nhdsWithin
  have hleft := abs_leftLim_sub_le_of_eventually f s 0 e
    (hbefore.mono fun u hu => by simpa only [ite_eq_right (not_le.mpr hu)] using h u)
  have hleftBounds := abs_le.mp hleft
  constructor
  · have hright := abs_le.mp (by simpa only [ite_eq_left le_rfl] using h s :
        |f s - (1 - (s : ℝ))| ≤ e)
    unfold excursionJump
    exact abs_le.mpr ⟨by linarith [hright.1, hleftBounds.2],
      by linarith [hright.2, hleftBounds.1]⟩
  · apply ciSup_le
    intro t
    by_cases hst : s ≤ t
    · have hft := (abs_le.mp (by simpa only [ite_eq_left hst] using h t :
          |f t - (1 - (t : ℝ))| ≤ e)).2
      have hi : 1 - (t : ℝ) - e ≤ excursionInf f s t := by
        unfold excursionInf
        have hne : (f '' Icc s t).Nonempty := ⟨f t, t, ⟨hst, le_rfl⟩, rfl⟩
        apply le_csInf hne
        rintro _ ⟨u, hu, rfl⟩
        have hu' : (u : ℝ) ≤ (t : ℝ) := hu.2
        have hb := (abs_le.mp (by simpa only [ite_eq_left hu.1] using h u :
          |f u - (1 - (u : ℝ))| ≤ e)).1
        linarith
      rw [excursionTotalCoord, ite_eq_left hst]
      have hcoord := le_max_left (excursionAncestorCoord f s t) 0
      unfold excursionAncestorCoord at hcoord ⊢
      linarith
    · rw [excursionTotalCoord, ite_eq_right hst]
      have ht := (abs_le.mp (by simpa only [ite_eq_right hst] using h t :
        |f t - (0 - (t : ℝ))| ≤ e)).2
      linarith [t.2.1]

/-- A sufficiently accurate aligned ramp has its unique largest positive jump at the alignment. -/
theorem maxJump_attainment_iff_of_aligned (f : D 1 ℝ) (s : unitInterval)
    (hs : 0 < (s : ℝ)) {e : ℝ} (he : e < 1 / 4)
    (h : ∀ t : unitInterval, |f t - ((if s ≤ t then 1 else 0) - (t : ℝ))| ≤ e)
    (t : unitInterval) :
    max (f t - Function.leftLim f t) 0 = maxJump f ↔ t = s := by
  have he0 := (abs_nonneg _).trans (h s)
  have hbig : 2 * e < excursionJump f s := by
    have hj := (jump_error_and_residual_le_of_aligned f s hs h).1
    linarith [(abs_le.mp hj).1]
  have hsmall (u : unitInterval) (hus : u ≠ s) :
      max (f u - Function.leftLim f u) 0 ≤ 2 * e := by
    obtain hu | hu := lt_or_gt_of_ne hus
    · rcases eq_or_neBot (𝓝[<] u) with hz | hn
      · rw [leftLim_eq_of_eq_bot _ hz, sub_self, max_self]
        positivity
      · let _ : NeBot (𝓝[<] u) := hn
        have ha (v : unitInterval) (hv : v < s) : |f v - (0 - (v : ℝ))| ≤ e := by
          simpa only [ite_eq_right (not_le.mpr hv)] using h v
        have hbefore : ∀ᶠ (v : unitInterval) in 𝓝[<] u, v < u := self_mem_nhdsWithin
        have hl := abs_leftLim_sub_le_of_eventually f u 0 e
          (hbefore.mono fun v hv => ha v (hv.trans hu))
        exact max_le (by linarith [(abs_le.mp (ha u hu)).2, (abs_le.mp hl).1])
          (by positivity)
    · exact positiveJump_le_of_tail_error f he0
        (fun v hv => by simpa only [ite_eq_left (show s ≤ v from hv)] using h v) u hu
        (lt_trans hs (show (s : ℝ) < u from hu))
  have hmax : maxJump f = excursionJump f s := by
    have hj : 0 ≤ excursionJump f s := by linarith
    refine le_antisymm (ciSup_le fun u => ?_) ?_
    · by_cases hu : u = s
      · subst u
        exact max_le (le_refl (excursionJump f s)) hj
      · exact (hsmall u hu).trans hbig.le
    · exact (le_max_left _ _).trans (le_ciSup (bddAbove_maxJump f) s)
  rw [hmax]
  constructor
  · intro ht
    by_contra hne
    exact hbig.not_ge (ht ▸ hsmall t hne)
  · rintro rfl
    exact max_eq_left (by change 0 ≤ excursionJump f t; linarith)

/-- Rotating and recentering a bridge close to an aligned ramp moves its jump near zero. -/
theorem exists_aligned_vervaat_error (b : D 1 ℝ) (s : unitInterval) {e : ℝ}
    (he : 0 ≤ e) (hs : 2 * e < (s : ℝ)) (hloop : b 1 = b 0)
    (hcont : Function.leftLim b (vervaatTime b) = b (vervaatTime b))
    (h : ∀ t : unitInterval, |b t - ((if s ≤ t then 1 else 0) - (t : ℝ))| ≤ e) :
    ∃ r : unitInterval, 0 < (r : ℝ) ∧ (r : ℝ) ≤ 2 * e ∧
      ∀ t : unitInterval,
        |vervaatD b t - ((if r ≤ t then 1 else 0) - (t : ℝ))| ≤ 2 * e := by
  let m := vervaatTime b
  have hmin : b m = ⨅ u, b u := by
    simpa only [m, hcont, min_self] using min_leftLim_vervaatTime b
  have hs0 : 0 < (s : ℝ) := by linarith
  let _ : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  have hbefore : ∀ᶠ (u : unitInterval) in 𝓝[<] s, u < s := self_mem_nhdsWithin
  have hsleft := abs_le.mp (abs_leftLim_sub_le_of_eventually b s 0 e
    (hbefore.mono fun u hu => by simpa only [ite_eq_right (not_le.mpr hu)] using h u))
  have hminLeft : b m ≤ Function.leftLim b s := by
    rw [hmin]
    exact isClosed_Ici.mem_of_tendsto ((isCadlag b).tendsto_nhdsLT_leftLim s)
      (Eventually.of_forall fun u => ciInf_le (isBounded_range b).bddBelow u)
  have hms : m < s := by
    by_contra! hsm
    have hm := (abs_le.mp (by simpa only [ite_eq_left hsm] using h m :
      |b m - (1 - (m : ℝ))| ≤ e)).1
    linarith [m.2.2, hsleft.2]
  have hm : |b m - (0 - (m : ℝ))| ≤ e := by
    simpa only [ite_eq_right (not_le.mpr hms)] using h m
  let r : unitInterval := ⟨(s : ℝ) - m, by exact sub_nonneg.mpr hms.le,
    by linarith [s.2.2, m.2.1]⟩
  have hr : 0 < (r : ℝ) := sub_pos.mpr hms
  have hrbound : (r : ℝ) ≤ 2 * e := by
    change (s : ℝ) - m ≤ 2 * e
    linarith [(abs_le.mp hm).1, hsleft.2]
  refine ⟨r, hr, hrbound, ?_⟩
  intro t
  change |(if (m : ℝ) + t ≤ 1 then _ else _) -
    ((if r ≤ t then 1 else 0) - (t : ℝ))| ≤ 2 * e
  by_cases ht : (m : ℝ) + t ≤ 1
  · have hmem : (m : ℝ) + t ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg m.2.1 t.2.1, ht⟩
    let u : unitInterval := ⟨(m : ℝ) + t, hmem⟩
    rw [ite_eq_left ht, projIcc_of_mem zero_le_one hmem, ← hmin]
    change |b u - b m - ((if r ≤ t then 1 else 0) - (t : ℝ))| ≤ 2 * e
    have hshift : s ≤ u ↔ r ≤ t := by
      change (s : ℝ) ≤ (m : ℝ) + t ↔ (s : ℝ) - m ≤ (t : ℝ)
      constructor <;> intro hineq <;> linarith
    have hj : (if s ≤ u then (1 : ℝ) else 0) = (if r ≤ t then 1 else 0) := by
      by_cases hrt : r ≤ t
      · rw [ite_eq_left hrt, ite_eq_left (hshift.mpr hrt)]
      · rw [ite_eq_right hrt, ite_eq_right (fun hsu => hrt (hshift.mp hsu))]
    have hb := h u
    rw [hj] at hb
    have hb' := abs_le.mp hb
    have hm' := abs_le.mp hm
    change -e ≤ b u - ((if r ≤ t then 1 else 0) - ((m : ℝ) + t)) ∧
      b u - ((if r ≤ t then 1 else 0) - ((m : ℝ) + t)) ≤ e at hb'
    exact abs_le.mpr ⟨by linarith [hb'.1, hm'.2], by linarith [hb'.2, hm'.1]⟩
  · have hmem : (m : ℝ) + t - 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [m.2.2, t.2.2]⟩
    let u : unitInterval := ⟨(m : ℝ) + t - 1, hmem⟩
    have hsu : ¬ s ≤ u := by
      change ¬ (s : ℝ) ≤ (m : ℝ) + t - 1
      have hms' : (m : ℝ) < s := hms
      linarith [t.2.2]
    have hrt : r ≤ t := by
      change (s : ℝ) - m ≤ (t : ℝ)
      linarith [s.2.2]
    rw [ite_eq_right ht, projIcc_of_mem zero_le_one hmem, ← hmin, ite_eq_left hrt]
    change |b u + b 1 - b m - b 0 - (1 - (t : ℝ))| ≤ 2 * e
    rw [hloop]
    have hb := abs_le.mp (by simpa only [ite_eq_right hsu] using h u :
      |b u - (0 - ((m : ℝ) + t - 1))| ≤ e)
    have hm' := abs_le.mp hm
    exact abs_le.mpr ⟨by linarith [hb.1, hm'.2], by linarith [hb.2, hm'.1]⟩

open MeasureTheory BGW.StableTrees
open scoped NNReal ENNReal

private theorem measurableSet_stableDriftError {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) :
    MeasurableSet {f : D T ℝ | ∃ t : Icc (0 : ℝ) T, δ < |f t + (t : ℝ)|} := by
  let F : ℝ≥0 → D T ℝ → ℝ := fun t f => f (projIcc 0 T hT t) + (t : ℝ)
  have hF (t : ℝ≥0) : Measurable (F t) := (measurable_eval _).add_const _
  have hr (f : D T ℝ) (t : ℝ≥0) :
      ContinuousWithinAt (fun u => F u f) (Ici t) t := by
    have hp : Continuous (fun u : ℝ≥0 => projIcc 0 T hT u) :=
      continuous_projIcc.comp NNReal.continuous_coe
    have hmono : Monotone (fun u : ℝ≥0 => projIcc 0 T hT u) :=
      (monotone_projIcc (h := hT)).comp (fun _ _ h => h)
    exact (((continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag f).isRightContinuous _)).comp
      hp.continuousAt.continuousWithinAt (fun _ hu => hmono hu))).add
      NNReal.continuous_coe.continuousWithinAt
  have heq : {f : D T ℝ | ∃ t : Icc (0 : ℝ) T, δ < |f t + (t : ℝ)|} =
      {f | ENNReal.ofReal δ < ⨆ t ∈ Icc (0 : ℝ≥0) T.toNNReal, ‖F t f‖ₑ} := by
    ext f
    simp only [mem_ofPred_eq, lt_iSup_iff]
    constructor
    · rintro ⟨t, ht⟩
      let u : ℝ≥0 := ⟨t, t.2.1⟩
      have hmem : u ∈ Icc 0 T.toNNReal := ⟨bot_le, NNReal.le_toNNReal_of_coe_le t.2.2⟩
      exact ⟨u, hmem, (by
        change ENNReal.ofReal δ < ‖f (projIcc 0 T hT t) + (t : ℝ)‖ₑ
        simpa [← ofReal_norm, Real.norm_eq_abs, projIcc_of_mem _ t.2,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ] using ht)⟩
    · rintro ⟨t, ht, hlt⟩
      have ht' : (t : ℝ) ∈ Icc (0 : ℝ) T :=
        ⟨t.2, (NNReal.coe_le_coe.mpr ht.2).trans_eq (Real.coe_toNNReal _ hT)⟩
      refine ⟨⟨t, ht'⟩, ?_⟩
      simpa [F, ← ofReal_norm, Real.norm_eq_abs, projIcc_of_mem _ ht',
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ] using hlt
  rw [heq]
  exact measurableSet_lt measurable_const (measurable_sup_Icc_enorm hF hr T.toNNReal)

private theorem integral_exp_stableLocalLaw_eq_one {θ u : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (hu : 0 ≤ u) (T : ℝ≥0) :
    (∫ f, Real.exp (-u * DLoc.eval T f - (T : ℝ) * u ^ θ)
      ∂(stableLocalLaw θ : Measure DLoc)) = 1 := by
  have hm := (martingale_exp_stableLocalLaw hθ hu).setIntegral_eq
    (show 0 ≤ T by positivity) (s := univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hm
  rw [← hm]
  have hae : (fun f : DLoc => Real.exp (-u * DLoc.eval 0 f - ((0 : ℝ≥0) : ℝ) * u ^ θ))
      =ᵐ[(stableLocalLaw θ : Measure DLoc)] fun _ => 1 := by
    filter_upwards [ae_eval_zero_stableLocalLaw hθ] with f hf
    simp [DLoc.eval, hf]
  simpa using integral_congr_ae hae

private theorem stableProcessLaw_drift_probability_le {θ δ : ℝ}
    (hθ : 1 < θ ∧ θ ≤ 2) (hδ : 0 < δ) (T : ℝ≥0) (hT : 0 < T) :
    (stableProcessLaw θ (T : ℝ) : Measure (D (T : ℝ) ℝ)).real
      {f | ∃ t : Icc (0 : ℝ) (T : ℝ), δ < |f t + (t : ℝ)|} ≤
        4 * (Real.exp ((T : ℝ) * ((2 : ℝ) ^ θ - 2)) - 1) /
          (min (1 - Real.exp (-δ)) (Real.exp δ - 1)) ^ 2 := by
  let P : Measure DLoc := stableLocalLaw θ
  let M : ℝ≥0 → DLoc → ℝ := fun t f => Real.exp (-DLoc.eval t f - (t : ℝ)) - 1
  have hm : Martingale M DLoc.filtration P := by
    have h := (martingale_exp_stableLocalLaw hθ (u := 1) zero_le_one).sub
      (martingale_const DLoc.filtration P (1 : ℝ))
    simpa only [Real.one_rpow, neg_mul, one_mul, mul_one, M, Pi.sub_def, P] using h
  have hr (f : DLoc) (t : ℝ≥0) : ContinuousWithinAt (fun u => M u f) (Ici t) t := by
    have hf : ContinuousWithinAt (fun u => DLoc.eval u f) (Ici t) t :=
      continuousWithinAt_Ioi_iff_Ici.mp (f.2.isRightContinuous t)
    exact (Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (hf.neg.sub NNReal.continuous_coe.continuousWithinAt)).sub_const 1
  let C := Real.exp ((T : ℝ) * ((2 : ℝ) ^ θ - 2))
  let E : DLoc → ℝ := fun f => Real.exp (-DLoc.eval T f - (T : ℝ))
  let G : DLoc → ℝ := fun f => Real.exp (-2 * DLoc.eval T f - (T : ℝ) * (2 : ℝ) ^ θ)
  have hE : Integrable E P := by
    simpa [E] using (martingale_exp_stableLocalLaw hθ (u := 1) zero_le_one).integrable T
  have hG : Integrable G P :=
    (martingale_exp_stableLocalLaw hθ (u := 2) (by norm_num)).integrable T
  have hsq : (fun f => M T f ^ 2) = fun f => C * G f - 2 * E f + 1 := by
    funext f
    have hCG : C * G f = E f ^ 2 := by
      dsimp [C, G, E]
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    dsimp only [M]
    change (E f - 1) ^ 2 = _
    rw [hCG]
    ring
  have h2 : Integrable (fun f => M T f ^ 2) P := by
    rw [hsq]
    exact ((hG.const_mul C).sub (hE.const_mul 2)).add (integrable_const 1)
  have hIE : (∫ f, E f ∂P) = 1 := by
    simpa [P, E] using integral_exp_stableLocalLaw_eq_one hθ (u := 1) zero_le_one T
  have hIG : (∫ f, G f ∂P) = 1 :=
    integral_exp_stableLocalLaw_eq_one hθ (u := 2) (by norm_num) T
  have hint : (∫ f, M T f ^ 2 ∂P) = C - 1 := by
    rw [hsq]
    change (∫ f, ((fun x => C * G x) - fun x => 2 * E x) f + (fun _ => (1 : ℝ)) f ∂P) = _
    rw [integral_add ((hG.const_mul C).sub (hE.const_mul 2)) (integrable_const _)]
    simp only [Pi.sub_apply]
    rw [integral_sub (hG.const_mul C) (hE.const_mul 2), integral_const_mul, integral_const_mul,
      hIG, hIE]
    simp [P]
    ring
  obtain ⟨hSupInt, hSupLe⟩ := integral_sq_sup_Iic_le_four_mul hm hr T h2
  let c := min (1 - Real.exp (-δ)) (Real.exp δ - 1)
  have hc : 0 < c := lt_min (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ))
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  rw [mul_comm, ← hint]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) hSupInt (c ^ 2)).trans hSupLe)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  let B : Set (D (T : ℝ) ℝ) := {f | ∃ t : Icc (0 : ℝ) (T : ℝ), δ < |f t + (t : ℝ)|}
  change (stableProcessLaw θ (T : ℝ) : Measure (D (T : ℝ) ℝ)).real B ≤ _
  rw [← map_restrict_stableLocalLaw hθ hT]
  have hmap : (P.map (DLoc.restrict T)).real B = P.real (DLoc.restrict T ⁻¹' B) := by
    simp only [measureReal_def, Measure.map_apply (DLoc.measurable_restrict T)
      (show MeasurableSet B from measurableSet_stableDriftError T.2 hδ.le)]
  rw [hmap]
  apply measureReal_mono (h₂ := measure_ne_top (stableLocalLaw θ : Measure DLoc) _)
  rintro f ⟨t, ht⟩
  let v : Iic T := ⟨⟨t, t.2.1⟩, NNReal.coe_le_coe.mp t.2.2⟩
  have hM : c ≤ |M v f| := by
    change δ < |DLoc.eval v f + (v.1 : ℝ)| at ht
    rw [lt_abs] at ht
    rcases ht with ht | ht
    · have hb := Real.exp_lt_exp.mpr (show -DLoc.eval v f - (v.1 : ℝ) < -δ by linarith)
      exact (min_le_left _ _).trans ((show 1 - Real.exp (-δ) ≤ -(M v f) by
        dsimp [M]; linarith).trans (neg_le_abs _))
    · have hb := Real.exp_lt_exp.mpr (show δ < -DLoc.eval v f - (v.1 : ℝ) by linarith)
      exact (min_le_right _ _).trans ((show Real.exp δ - 1 ≤ M v f by
        dsimp [M]; linarith).trans (le_abs_self _))
  have hbounded : BddAbove (range fun u : Iic T => |M u f|) := by
    obtain ⟨A, hA⟩ := (isBounded_range (DLoc.restrict T f)).bddBelow
    refine ⟨Real.exp (-A) + 1, ?_⟩
    rintro _ ⟨u, rfl⟩
    let w : Icc (0 : ℝ) (T : ℝ) := ⟨u.1, u.1.2, NNReal.coe_le_coe.mpr u.2⟩
    have ha : A ≤ DLoc.eval u f := hA ⟨w, rfl⟩
    have hle := Real.exp_le_exp.mpr
      (show -DLoc.eval u f - (u.1 : ℝ) ≤ -A by linarith [show 0 ≤ (u.1 : ℝ) from u.1.2])
    change |Real.exp (-DLoc.eval u f - (u.1 : ℝ)) - 1| ≤ _
    apply (abs_sub _ _).trans
    simp only [abs_of_pos (Real.exp_pos _), abs_one]
    exact add_le_add_left hle _
  have hle : c ≤ ⨆ u : Iic T, |M u f| := hM.trans (le_ciSup hbounded v)
  exact pow_le_pow_left₀ hc.le hle 2

/-- Truncated stable-process paths have asymptotically no drift error beyond any fixed
positive threshold as the parameter approaches one from above. -/
public theorem tendsto_stableProcessLaw_drift_at_one {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    Tendsto (fun θ => (stableProcessLaw θ T : Measure (D T ℝ)).real
      {f | ∃ t : Icc (0 : ℝ) T, δ < |f t + (t : ℝ)|})
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  lift T to ℝ≥0 using hT.le
  have hlim : Tendsto (fun θ => 4 * (Real.exp ((T : ℝ) * ((2 : ℝ) ^ θ - 2)) - 1) /
      (min (1 - Real.exp (-δ)) (Real.exp δ - 1)) ^ 2) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hp : ContinuousAt (fun θ : ℝ => (2 : ℝ) ^ θ) 1 :=
      Real.continuousAt_const_rpow (by norm_num)
    have hc : ContinuousAt (fun θ : ℝ => 4 * (Real.exp ((T : ℝ) * ((2 : ℝ) ^ θ - 2)) - 1) /
        (min (1 - Real.exp (-δ)) (Real.exp δ - 1)) ^ 2) 1 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with θ hθ hθ'
  exact stableProcessLaw_drift_probability_le ⟨hθ, hθ'.le⟩ hδ T (by exact_mod_cast hT)

private def lateLastPositiveTime (f : DLoc) : ℝ≥0 := (lastPositiveTime f).untopD 0

private def lateFutureValue (s : ℝ≥0) (f : DLoc) : ℝ :=
  f.1 s - max ((lateLastPositiveTime f : ℝ) - (s : ℝ)) 0

private def lateFuturePathError (δ : ℝ) : Set DLoc :=
  {f | lateLastPositiveTime f ≤ 2} ∩
    {f | ENNReal.ofReal (δ / 2) <
      ⨆ s ∈ Icc (0 : ℝ≥0) 2, ‖lateFutureValue s f‖ₑ}

private def lateDriftError (δ : ℝ) : Set DLoc :=
  DLoc.restrict 2 ⁻¹' {f : D 2 ℝ | ∃ t : Icc (0 : ℝ) 2, δ / 4 < |f t + (t : ℝ)|}

private theorem measurableSet_lateFuturePathError {δ : ℝ} :
    MeasurableSet (lateFuturePathError δ) := by
  have hl : Measurable lateLastPositiveTime := measurable_lastPositiveTime.untopD _
  have hF (s : ℝ≥0) : Measurable (lateFutureValue s) :=
    (DLoc.measurable_eval s).sub ((hl.coe_nnreal_real.sub_const _).max measurable_const)
  have hright (f : DLoc) (s : ℝ≥0) :
      ContinuousWithinAt (fun t => lateFutureValue t f) (Ici s) s := by
    apply (continuousWithinAt_Ioi_iff_Ici.mp (f.2.isRightContinuous s)).sub
    exact (show Continuous (fun t : ℝ≥0 =>
      max ((lateLastPositiveTime f : ℝ) - (t : ℝ)) 0) by fun_prop).continuousWithinAt
  exact (measurableSet_le hl measurable_const).inter
    (measurableSet_lt measurable_const (measurable_sup_Icc_enorm hF hright 2))

private theorem killedStableKernel_lateError_le {θ δ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (hδ : 0 < δ) (y : ℝ≥0) (hy : 0 < y) :
    killedStableKernel θ y (lateFuturePathError δ) ≤
      (stableLocalLaw θ : Measure DLoc) (lateDriftError δ) := by
  have hA : MeasurableSet (lateFuturePathError δ) := measurableSet_lateFuturePathError
  have hk : Measurable (killedPath y) :=
    measurable_killedPath_uncurry.comp (measurable_const.prodMk measurable_id)
  rw [killedStableKernel_apply, Measure.map_apply hk hA]
  apply measure_mono_ae
  filter_upwards [ae_lastPositiveTime_killedPath hθ y hy, ae_firstPassageBelow_spec hθ]
    with f hlast hf
  intro hmem
  have hpass := hf.2 y hy
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.mp hpass.1.ne
  have hlτ : lateLastPositiveTime (killedPath y f) = τ := by
    simp only [lateLastPositiveTime, hlast, ← hτ, WithTop.untopD_coe]
  have hτ2 : τ ≤ 2 := by
    have h := hmem.1
    change lateLastPositiveTime (killedPath y f) ≤ 2 at h
    simpa only [hlτ] using h
  have hyτ : f.1 τ = -(y : ℝ) := by
    simpa only [← hτ, WithTop.untopD_coe] using hpass.2.2
  by_contra hnot
  have hgood (s : ℝ≥0) (hs : s ≤ 2) : |f.1 s + (s : ℝ)| ≤ δ / 4 := by
    apply le_of_not_gt
    intro h
    apply hnot
    exact ⟨⟨s, s.2, by exact_mod_cast hs⟩, h⟩
  have hcent : |(y : ℝ) - (τ : ℝ)| ≤ δ / 4 := by
    simpa [hyτ, abs_sub_comm, neg_add_eq_sub] using hgood τ hτ2
  have hbound : (⨆ s ∈ Icc (0 : ℝ≥0) 2, ‖lateFutureValue s (killedPath y f)‖ₑ) ≤
      ENNReal.ofReal (δ / 2) := by
    apply iSup_le
    intro s
    apply iSup_le
    intro hs
    rw [← ofReal_norm, Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    dsimp [lateFutureValue]
    rw [hlτ, killedPath_apply_of_lt_top hτ.symm]
    rcases le_total s τ with hst | hts
    · have hreal : (s : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hst
      rw [min_eq_left hst, max_eq_left (sub_nonneg.mpr hreal)]
      rw [show (y : ℝ) + f.1 s - ((τ : ℝ) - (s : ℝ)) =
        ((y : ℝ) - (τ : ℝ)) + (f.1 s + (s : ℝ)) by ring]
      exact (abs_add_le _ _).trans (by linarith [hgood s hs.2])
    · have hreal : (τ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts
      rw [min_eq_right hts, max_eq_right (sub_nonpos.mpr hreal), hyτ]
      simpa only [add_neg_cancel, sub_zero, abs_zero] using (half_pos hδ).le
  exact (not_lt_of_ge hbound) hmem.2

private theorem lateLifetimeWindow_le {θ ε δ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (hε : ε ∈ Ioo 0 1) (hδ : 0 < δ) (B : Set (D 1 ℝ))
    (hbad : ∀ f ∈ B, ∃ t : unitInterval, ε ≤ (t : ℝ) ∧ δ < |f t - (1 - (t : ℝ))|) :
    excursionMeasure θ
        ({e | normalizeExc θ e ∈ excursionRestrict 1 ⁻¹' B} ∩
          ({e | (1 : ℝ) < e.lifetime} \
            {e | (1 : ℝ) + min (δ / 4) (1 / 2) < (e.lifetime : ℝ)})) ≤
      excursionMeasure θ ({e | (⟨ε / 2, (half_pos hε.1).le⟩ : ℝ≥0) < e.lifetime} ∩
        futureFrom ⟨ε / 2, (half_pos hε.1).le⟩ ⁻¹' lateFuturePathError δ) := by
  let a : ℝ≥0 := ⟨ε / 2, (half_pos hε.1).le⟩
  let κ := min (δ / 4) (1 / 2)
  let L := 1 + κ
  have ha : 0 < a := half_pos hε.1
  have ha1 : (a : ℝ) < 1 := by change ε / 2 < 1; linarith [hε.2]
  have hL1 : 1 < L := lt_add_of_pos_right _ (lt_min (by positivity) (by norm_num))
  have hL2 : L ≤ 2 := by dsimp [L]; linarith [min_le_right (δ / 4) (1 / 2)]
  let N := excursionMeasure θ
  let V : Set Excursion := {e | a < e.lifetime}
  have hV : MeasurableSet V := measurableSet_lt measurable_const measurable_excursion_lifetime
  let project : Excursion → D 1 ℝ := excursionRestrict 1
  apply measure_mono_ae
  have hAE := ae_lastPositiveTime_futureFrom hθ a ha
  rw [ae_restrict_iff' hV] at hAE
  filter_upwards [hAE] with e he
  intro hw
  have hζ1 : 1 < (e.lifetime : ℝ) := hw.2.1
  have hζL : (e.lifetime : ℝ) ≤ L := le_of_not_gt hw.2.2
  have heV : e ∈ V := NNReal.coe_lt_coe.mp (ha1.trans hζ1)
  refine ⟨heV, ?_⟩
  have hlast : lateLastPositiveTime (futureFrom a e) = e.lifetime - a := by
    simp only [lateLastPositiveTime, he heV, WithTop.untopD_coe]
  have hlastR : (lateLastPositiveTime (futureFrom a e) : ℝ) = (e.lifetime : ℝ) - (a : ℝ) := by
    rw [hlast, NNReal.coe_sub heV.le]
  have hζ2 := hζL.trans hL2
  constructor
  · change lateLastPositiveTime (futureFrom a e) ≤ 2
    apply NNReal.coe_le_coe.mp
    change (lateLastPositiveTime (futureFrom a e) : ℝ) ≤ 2
    rw [hlastR]
    exact (sub_le_self _ a.2).trans hζ2
  obtain ⟨t, htε, htbad⟩ := hbad _ hw.1
  let v : ℝ≥0 := ⟨(t : ℝ), t.2.1⟩
  let u := v * e.lifetime
  have hau : a ≤ u := by
    apply NNReal.coe_le_coe.mp
    change ε / 2 ≤ (t : ℝ) * (e.lifetime : ℝ)
    nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr hζ1.le)]
  have huζ : u ≤ e.lifetime := by
    exact mul_le_of_le_one_left (by positivity) (NNReal.coe_le_coe.mp t.2.2)
  let s := u - a
  have hs2 : s ≤ 2 := by
    apply NNReal.coe_le_coe.mp
    change ((u - a : ℝ≥0) : ℝ) ≤ 2
    rw [NNReal.coe_sub hau]
    exact (sub_le_self _ a.2).trans ((NNReal.coe_le_coe.mpr huζ).trans hζ2)
  have hsval : a + s = u := add_tsub_cancel_of_le hau
  have hnorm : project (normalizeExc θ e) t =
      (e.lifetime : ℝ) ^ (-(1 / θ)) * e.path.1 u := by
    change ((e.lifetime : ℝ)⁻¹) ^ (1 / θ) *
      e.path.1 (v / ((e.lifetime : ℝ)⁻¹).toNNReal) = _
    rw [← Real.rpow_neg_eq_inv_rpow]
    have hu : v / ((e.lifetime : ℝ)⁻¹).toNNReal = u := by
      apply NNReal.eq
      rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity), div_inv_eq_mul]
      rfl
    rw [hu]
  have hq0 : 0 ≤ 1 / θ := one_div_nonneg.mpr (zero_le_one.trans hθ.1.le)
  have hq1 : 1 / θ ≤ 1 := (div_le_one (by linarith [hθ.1])).mpr hθ.1.le
  let d := (e.lifetime : ℝ) ^ (-(1 / θ))
  have hd0 : 0 ≤ d := Real.rpow_nonneg e.lifetime.2 _
  have hd1 : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hζ1.le (neg_nonpos.mpr hq0)
  have hdζ : d * (e.lifetime : ℝ) = (e.lifetime : ℝ) ^ (1 - 1 / θ) := by
    have hpos : 0 < (e.lifetime : ℝ) := zero_lt_one.trans hζ1
    rw [show 1 - 1 / θ = -(1 / θ) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  have hscale0 : 1 ≤ d * (e.lifetime : ℝ) := by
    rw [hdζ]
    exact Real.one_le_rpow hζ1.le (sub_nonneg.mpr hq1)
  have hscale1 : d * (e.lifetime : ℝ) ≤ (e.lifetime : ℝ) := by
    nlinarith [mul_nonneg e.lifetime.2 (sub_nonneg.mpr hd1)]
  have hFs : lateFutureValue s (futureFrom a e) =
      e.path.1 u - ((e.lifetime : ℝ) - (u : ℝ)) := by
    dsimp only [lateFutureValue]
    rw [futureFrom_apply, hsval, hlastR, show (s : ℝ) = (u : ℝ) - (a : ℝ) from
      NNReal.coe_sub hau, show (e.lifetime : ℝ) - (a : ℝ) - ((u : ℝ) - (a : ℝ)) =
        (e.lifetime : ℝ) - (u : ℝ) by ring,
      max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huζ))]
  have hshift : |(d * (e.lifetime : ℝ) - 1) * (1 - (t : ℝ))| ≤ κ := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hscale0) (sub_nonneg.mpr t.2.2))]
    have h1 : d * (e.lifetime : ℝ) - 1 ≤ κ := by linarith [show L = 1 + κ from rfl]
    calc
      _ ≤ (d * (e.lifetime : ℝ) - 1) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [t.2.1]) (sub_nonneg.mpr hscale0)
      _ ≤ κ := by simpa using h1
  have ht' : δ / 2 < |lateFutureValue s (futureFrom a e)| := by
    by_contra! hle
    have hw' : project (normalizeExc θ e) t - (1 - (t : ℝ)) =
        d * lateFutureValue s (futureFrom a e) +
          (d * (e.lifetime : ℝ) - 1) * (1 - (t : ℝ)) := by
      rw [hnorm, hFs]
      change d * e.path.1 u - _ = _
      rw [show (u : ℝ) = (t : ℝ) * (e.lifetime : ℝ) from rfl]
      ring
    rw [hw'] at htbad
    have ha' := (abs_add_le (d * lateFutureValue s (futureFrom a e))
      ((d * (e.lifetime : ℝ) - 1) * (1 - (t : ℝ)))).trans
        (add_le_add (show |d * lateFutureValue s (futureFrom a e)| ≤ δ / 2 by
          rw [abs_mul, abs_of_nonneg hd0]
          exact (mul_le_mul_of_nonneg_left hle hd0).trans
            (by nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (show 0 ≤ δ / 2 by positivity)]))
          hshift)
    linarith [min_le_left (δ / 4) (1 / 2)]
  have hs : s ∈ Icc (0 : ℝ≥0) 2 := ⟨bot_le, hs2⟩
  have hlt : ENNReal.ofReal (δ / 2) < ‖lateFutureValue s (futureFrom a e)‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ht'
  exact (hlt.trans_le (le_iSup (fun _ : s ∈ Icc (0 : ℝ≥0) 2 =>
    ‖lateFutureValue s (futureFrom a e)‖ₑ) hs)).trans_le
    (le_iSup
      (fun u => ⨆ _ : u ∈ Icc (0 : ℝ≥0) 2, ‖lateFutureValue u (futureFrom a e)‖ₑ) s)

/-- Late-excursion errors are controlled by a truncated stable-process drift event.
The estimate combines two measure transports and a path rescaling. -/
public theorem lateExcursionError_le {θ ε δ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (hε : ε ∈ Ioo 0 1) (hδ : 0 < δ) (B : Set (D 1 ℝ)) (hB : MeasurableSet B)
    (hbad : ∀ f ∈ B, ∃ t : unitInterval, ε ≤ (t : ℝ) ∧ δ < |f t - (1 - (t : ℝ))|) :
    (levyExcLaw θ : Measure (D 1 ℝ)).real B ≤
      ((ε / 2) ^ (-(1 / θ)) / (1 - (1 + min (δ / 4) (1 / 2)) ^ (-(1 / θ)))) *
        (stableProcessLaw θ 2 : Measure (D 2 ℝ)).real
          {f | ∃ t : Icc (0 : ℝ) 2, δ / 4 < |f t + (t : ℝ)|} := by
  let a : ℝ≥0 := ⟨ε / 2, (half_pos hε.1).le⟩
  let κ := min (δ / 4) (1 / 2)
  let L := 1 + κ
  have ha : 0 < a := half_pos hε.1
  have ha1 : (a : ℝ) < 1 := by change ε / 2 < 1; linarith [hε.2]
  have hL1 : 1 < L := lt_add_of_pos_right _ (lt_min (by positivity) (by norm_num))
  have hL2 : L ≤ 2 := by dsimp [L]; linarith [min_le_right (δ / 4) (1 / 2)]
  let P : Measure DLoc := stableLocalLaw θ
  let H : Set (D 2 ℝ) := {f | ∃ t : Icc (0 : ℝ) 2, δ / 4 < |f t + (t : ℝ)|}
  let badDrift := lateDriftError δ
  have hH : MeasurableSet H :=
    measurableSet_stableDriftError (by norm_num) (div_nonneg hδ.le (by norm_num))
  let A := lateFuturePathError δ
  have hA : MeasurableSet A := measurableSet_lateFuturePathError
  have hkernel (y : ℝ≥0) (hy : 0 < y) : killedStableKernel θ y A ≤ P badDrift := by
    simpa only [A, P, badDrift] using killedStableKernel_lateError_le hθ hδ y hy
  let N := excursionMeasure θ
  have hsurv (x : ℝ) : MeasurableSet {e : Excursion | x < (e.lifetime : ℝ)} :=
    measurableSet_lt measurable_const measurable_excursion_lifetime.coe_nnreal_real
  let V : Set Excursion := {e | a < e.lifetime}
  have hV : MeasurableSet V := measurableSet_lt measurable_const measurable_excursion_lifetime
  have hmarkov : N (V ∩ futureFrom a ⁻¹' A) ≤ N V * P badDrift := by
    have h := excursion_markov_lintegral hθ a ha (fun _ => 1) measurable_const
      (A.indicator fun _ => 1) (measurable_const.indicator hA)
    have hleft : (fun e => A.indicator (fun _ => (1 : ℝ≥0∞)) (futureFrom a e)) =
        (futureFrom a ⁻¹' A).indicator (fun _ => 1) := rfl
    simp only [one_mul, hleft, lintegral_indicator_fun_one hA,
      lintegral_indicator_fun_one (hA.preimage (measurable_futureFrom a))] at h
    rw [inter_comm, ← Measure.restrict_apply (hA.preimage (measurable_futureFrom a)), h]
    calc
      _ ≤ ∫⁻ _ in V, P badDrift ∂N := by
        apply lintegral_mono_ae
        filter_upwards [ae_valueNN_pos hθ a ha] with e he
        exact hkernel _ he
      _ = N V * P badDrift := by simp [mul_comm]
  let project : Excursion → D 1 ℝ := excursionRestrict 1
  have hproject : Measurable project := measurable_excursionRestrict 1
  let E := project ⁻¹' B
  have hE : MeasurableSet E := hB.preimage hproject
  let W : Set Excursion := {e | normalizeExc θ e ∈ E} ∩
    ({e | (1 : ℝ) < e.lifetime} \ {e | L < (e.lifetime : ℝ)})
  have hsub : N W ≤ N (V ∩ futureFrom a ⁻¹' A) := by
    dsimp only [N, W, V, E, A, project, L, κ, a]
    convert lateLifetimeWindow_le hθ hε hδ B hbad using 1 <;> rfl
  have hP : P badDrift = (stableProcessLaw θ 2 : Measure (D 2 ℝ)) H := by
    change (stableLocalLaw θ : Measure DLoc) (DLoc.restrict 2 ⁻¹' H) = _
    rw [← Measure.map_apply (DLoc.measurable_restrict 2) hH]
    exact congrArg (fun μ : Measure (D 2 ℝ) => μ H)
      (map_restrict_stableLocalLaw hθ (by norm_num : (0 : ℝ≥0) < 2))
  have hBV : (unitExcursionLaw θ : Measure Excursion) E =
      (levyExcLaw θ : Measure (D 1 ℝ)) B := by
    change _ = ((unitExcursionLaw θ).map project : Measure (D 1 ℝ)) B
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hproject hB]
  have hG : 0 < Real.Gamma (1 - 1 / θ) := Real.Gamma_pos_of_pos
    (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hθ.1)).mpr hθ.1))
  let R := (1 + κ) ^ (-(1 / θ))
  have hR0 : 0 ≤ R := Real.rpow_nonneg (zero_le_one.trans hL1.le) _
  have hR1 : R < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL1
    (neg_lt_zero.mpr (one_div_pos.mpr (zero_lt_one.trans hθ.1)))
  have hWin : (N W).toReal = ((1 - R) / Real.Gamma (1 - 1 / θ)) *
      (levyExcLaw θ : Measure (D 1 ℝ)).real B := by
    have hpre : W =
        ({e | normalizeExc θ e ∈ E} ∩ {e | (1 : ℝ) < e.lifetime}) \
          ({e | normalizeExc θ e ∈ E} ∩ {e | L < (e.lifetime : ℝ)}) := by
      ext e
      change (_ ∧ _ ∧ ¬ _) ↔ (_ ∧ _) ∧ ¬ (_ ∧ _)
      tauto
    have hle :
        {e : Excursion | normalizeExc θ e ∈ E} ∩ {e | L < (e.lifetime : ℝ)} ⊆
          {e | normalizeExc θ e ∈ E} ∩ {e | (1 : ℝ) < e.lifetime} :=
      fun _ he => ⟨he.1, hL1.trans he.2⟩
    have hrect := excursionMeasure_shape_tail_rectangle hθ hE L (zero_lt_one.trans hL1)
    rw [hpre, measure_sdiff (μ := N) hle
      ((hE.preimage (measurable_normalizeExc θ)).inter (hsurv L)).nullMeasurableSet,
      excursionMeasure_shape_tail_rectangle hθ hE 1 one_pos, hrect, hBV]
    · have hfin := measure_ne_top (levyExcLaw θ : Measure (D 1 ℝ)) B
      rw [← ENNReal.sub_mul (fun _ _ => hfin), ENNReal.toReal_mul]
      congr 1
      rw [Real.one_rpow, ← ENNReal.ofReal_sub _ (div_nonneg hR0 hG.le),
        ← sub_div, ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hR1.le) hG.le)]
    · rw [hrect, hBV]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hmass : (N V * P badDrift).toReal =
      ((a : ℝ) ^ (-(1 / θ)) / Real.Gamma (1 - 1 / θ)) *
        (stableProcessLaw θ 2 : Measure (D 2 ℝ)).real H := by
    change (excursionMeasure θ {e | (a : ℝ) < (e.lifetime : ℝ)} * P badDrift).toReal = _
    rw [excursionMeasure_lifetime_tail hθ (a : ℝ) ha, hP, ENNReal.toReal_mul]
    exact congrArg (· * (stableProcessLaw θ 2 : Measure (D 2 ℝ)).real H)
      (ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg a.2 (-(1 / θ))) hG.le))
  have hfinite : N V ≠ ⊤ := by
    change excursionMeasure θ {e | (a : ℝ) < (e.lifetime : ℝ)} ≠ ⊤
    rw [excursionMeasure_lifetime_tail hθ (a : ℝ) ha]
    exact ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hfinite (measure_ne_top (stableLocalLaw θ : Measure DLoc) _))
    (hsub.trans hmarkov)
  rw [hWin, hmass] at hle
  simp only [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hG] at hle
  change _ ≤ (a : ℝ) ^ (-(1 / θ)) / (1 - R) *
    (stableProcessLaw θ 2 : Measure (D 2 ℝ)).real H
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hR1)).mpr (by simpa only [mul_comm (1 - R)] using hle)
end BGW.Looptrees.ParameterOneAux
