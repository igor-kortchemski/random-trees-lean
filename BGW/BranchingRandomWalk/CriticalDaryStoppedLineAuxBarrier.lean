/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryStoppedLineAuxBarrierBase
import all BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAuxDensity
import all BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAuxBarrierLimit
import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingale
import BGW.BranchingRandomWalk.CriticalBinaryStoppedLineAuxExplore
import all BGW.BranchingRandomWalk.CriticalBinaryStoppedLineAuxRational

/-!
# Removing the upper barrier from critical `d`-ary stopping lines

The renewal factor is affine in the endpoint on fields that stay strictly below the barrier.
On the first descending line the additive sum is bounded by the renewal sum divided by a
quantity growing linearly in the line threshold. On each finite exploration, the sum in
every sufficiently deep generation has the same set integral as the line mass.
-/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open CriticalDaryDerivativeMartingaleAux

section CriticalDary

variable {d : ℕ} {hd : 2 ≤ d}


set_option hygiene false in
local notation "μ" => fieldLaw (sharedShiftCriticalDaryLaw d hd)

set_option hygiene false in
local notation "ρ" => sharedShiftCriticalTilt d

set_option hygiene false in
local notation "c" => (1 - sharedShiftCriticalTilt d)

namespace CriticalDaryStoppedLine

open Function ProbabilityTheory
open scoped Classical
open CriticalBinaryStoppedLine

set_option hygiene false in
local notation "R" => barrierRenewal d

set_option hygiene false in
local notation "W" => upperVertex d

set_option hygiene false in
local notation "D" => upperDensity d

end CriticalDaryStoppedLine

private theorem present_take_stopped {T : Tree} {u : Address}
    (hu : Present T u) (k : ℕ) : Present T (u.take k) := by
  induction k generalizing T u with
  | zero => simp
  | succ k ih =>
      cases u with
      | nil => simp
      | cons j u =>
          change Present T (j :: u.take k)
          rw [present_cons] at hu ⊢
          exact ⟨hu.1, hu.2.1, ih hu.2.2⟩

/-- The affine renewal weight with a strict upper barrier, in the original spatial units. -/
private def stoppedBarrierWeight (d : ℕ) (a : ℝ) (ω : ReproductionField) (u : Address) : ℝ :=
  if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
    (1 + c * (a - position 0 ω u)) * Real.exp (ρ * position 0 ω u)
  else 0

private theorem stoppedBarrierWeight_of_cap (d : ℕ) (a : ℝ) (ω : ReproductionField)
    (hcap : ∀ u, Present (tree ω) u → position 0 ω u < a)
    {u : Address} (hu : Present (tree ω) u) :
    stoppedBarrierWeight d a ω u =
      (1 + c * a) * Real.exp (ρ * position 0 ω u) -
        c * (position 0 ω u * Real.exp (ρ * position 0 ω u)) := by
  rw [stoppedBarrierWeight, ite_eq_left (fun k _ => hcap _ (present_take_stopped hu k))]
  ring

private theorem stoppedBarrier_generation_limit (d : ℕ) (hd : 2 ≤ d) (a : ℝ)
    (ω : ReproductionField)
    (hcap : ∀ u, Present (tree ω) u → position 0 ω u < a)
    (hW : Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      Real.exp (ρ * position 0 ω u)) atTop (𝓝 0))
    (hD : Tendsto (fun n => criticalDaryDerivativeMartingale d hd n ω) atTop
      (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ω))) :
    Tendsto (fun n => ∑ u ∈ generation (tree ω) n, stoppedBarrierWeight d a ω u)
      atTop (𝓝 (c * criticalDaryDerivativeMartingaleLimit d hd ω)) := by
  have hlim := (hW.const_mul (1 + c * a)).add (hD.const_mul c)
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr fun n => ?_
  unfold criticalDaryDerivativeMartingale
  rw [mul_neg, ← sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u hu =>
    (stoppedBarrierWeight_of_cap d a ω hcap (((mem_generation _ _ _).mp hu).1)).symm

private theorem tendsto_stoppedDerivative_of_barrier (d : ℕ) (hd : 2 ≤ d)
    (line : ℝ → ReproductionField → Set Address)
    (hline : ∀ t ω u, u ∈ line t ω → Present (tree ω) u ∧ position 0 ω u < -t)
    (hbarrier : ∀ a : ℕ, 0 < a → ∀ᵐ ω ∂μ, ∃ Y : ℝ,
      Tendsto (fun n => ∑ u ∈ generation (tree ω) n, stoppedBarrierWeight d a ω u)
        atTop (𝓝 Y) ∧
      Tendsto (fun t : ℝ => ∑' u, (line t ω).indicator (stoppedBarrierWeight d a ω) u)
        atTop (𝓝 Y))
    (hfinite : ∀ᵐ ω ∂μ, ∀ t, (line t ω).Finite) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => -(∑' u, (line t ω).indicator
      (fun u => position 0 ω u * Real.exp (ρ * position 0 ω u)) u))
      atTop (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ω)) := by
  classical
  have hc : 0 < c := by
    exact sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))
  have hbar (a : ℕ) : ∀ᵐ ω ∂μ, 0 < a → ∃ Y : ℝ,
      Tendsto (fun n => ∑ u ∈ generation (tree ω) n, stoppedBarrierWeight d a ω u)
        atTop (𝓝 Y) ∧
      Tendsto (fun t : ℝ => ∑' u, (line t ω).indicator (stoppedBarrierWeight d a ω) u)
        atTop (𝓝 Y) := by
    by_cases ha : 0 < a
    · simpa only [ha, true_implies] using hbarrier a ha
    · simp only [ha, false_implies, eventually_true]
  have hall := ae_all_iff.mpr hbar
  filter_upwards [hall, hfinite, tilted_additive_zero_and_upper_bound hd,
    ae_tendsto_criticalDaryDerivativeMartingale d hd] with ω hbar hfin hgen hD
  obtain ⟨b, hb⟩ := hgen.2
  let a : ℕ := b + 1
  have ha : 0 < a := Nat.succ_pos _
  have hcap u (hu : Present (tree ω) u) : position 0 ω u < (a : ℝ) := by
    exact (hb u hu).trans_lt (by dsimp [a]; exact_mod_cast Nat.lt_succ_self b)
  obtain ⟨Y, hYgen, hYline⟩ := hbar a ha
  have hY : Y = c * criticalDaryDerivativeMartingaleLimit d hd ω :=
    tendsto_nhds_unique hYgen (stoppedBarrier_generation_limit d hd a ω hcap hgen.1 hD)
  let s (t : ℝ) := (hfin t).toFinset
  let W (t : ℝ) := ∑ u ∈ s t, Real.exp (ρ * position 0 ω u)
  let D (t : ℝ) := -(∑ u ∈ s t, position 0 ω u * Real.exp (ρ * position 0 ω u))
  let H (t : ℝ) := ∑ u ∈ s t, stoppedBarrierWeight d a ω u
  have hsum (t : ℝ) (f : Address → ℝ) :
      (∑' u, (line t ω).indicator f u) = ∑ u ∈ s t, f u := by
    rw [tsum_eq_sum (s := s t)]
    · exact Finset.sum_congr rfl fun u hu =>
        Set.indicator_of_mem ((hfin t).mem_toFinset.mp hu) _
    · exact fun u hu => Set.indicator_of_notMem (fun hm => hu ((hfin t).mem_toFinset.mpr hm)) _
  have hH : Tendsto H atTop (𝓝 (c * criticalDaryDerivativeMartingaleLimit d hd ω)) := by
    simpa only [hsum, ← hY, H] using hYline
  have hsplit (t : ℝ) : H t = (1 + c * a) * W t + c * D t := by
    dsimp only [H, W, D]
    rw [mul_neg, ← sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u hu =>
      stoppedBarrierWeight_of_cap d a ω hcap (hline t ω u ((hfin t).mem_toFinset.mp hu)).1
  have hW : Tendsto W atTop (𝓝 0) := by
    have hsmall : Tendsto (fun t : ℝ => (c * t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)
    apply squeeze_zero' (Eventually.of_forall fun t =>
      Finset.sum_nonneg fun u _ => (Real.exp_pos _).le)
      ?_ (by simpa only [mul_zero] using hH.mul hsmall)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hct : 0 < c * t := mul_pos hc (zero_lt_one.trans_le ht)
    rw [← div_eq_mul_inv, le_div_iff₀ hct, mul_comm, hsplit]
    have hDge : t * W t ≤ D t := by
      dsimp only [W, D]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro u hu
      have hu' := (hline t ω u ((hfin t).mem_toFinset.mp hu)).2
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hWnonneg : 0 ≤ W t := Finset.sum_nonneg fun u _ => (Real.exp_pos _).le
    have ha' : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
    calc
      c * t * W t = c * (t * W t) := mul_assoc _ _ _
      _ ≤ c * D t := mul_le_mul_of_nonneg_left hDge hc.le
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) hWnonneg)
  have hlim := (hH.sub (hW.const_mul (1 + c * a))).div_const c
  rw [mul_zero, sub_zero, mul_div_cancel_left₀ _ hc.ne'] at hlim
  refine hlim.congr fun t => ?_
  rw [hsum, hsplit, add_sub_cancel_left, mul_div_cancel_left₀ _ hc.ne']

private theorem CriticalDaryStoppedLine.exists_barrier_generation_limit (d : ℕ) (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) :
    ∃ Y : ReproductionField → ℝ, Integrable Y μ ∧
      StronglyMeasurable[⨆ n : ℕ, criticalGenerationMeasurableSpace n] Y ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
        stoppedBarrierWeight d a ω u) atTop (𝓝 (Y ω)) := by
  obtain ⟨Q, hQ, hden⟩ := upperDensity_law hd ha
  let _ := hQ
  let f : ℕ → ReproductionField → ℝ := fun n ω =>
    (upperDensity d a n ω).toReal
  let F := generationFiltration
  have hM : Martingale f F μ := density_martingale hd
    (measurable_upperDensity_gen hd ha) hden
  have hb (n : ℕ) : eLpNorm (f n) 1 μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hM.integrable n).1]
    calc
      _ ≤ ∫⁻ ω, upperDensity d a n ω ∂μ := by
        apply lintegral_mono
        intro ω
        change ‖(upperDensity d a n ω).toReal‖ₑ ≤
          upperDensity d a n ω
        rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      _ = 1 := density_lintegral hd hden n
  let y := F.limitProcess f μ
  have hy : Integrable y μ := (hM.submartingale.memLp_limitProcess hb).integrable le_rfl
  have hym : StronglyMeasurable[⨆ n : ℕ, F n] y := Filtration.stronglyMeasurable_limitProcess
  let R := barrierRenewal d a
  have hR : 0 < R := barrierRenewal_pos hd ha.le
  refine ⟨fun ω => R * y ω, hy.const_mul _, hym.const_mul _, ?_⟩
  filter_upwards [hM.submartingale.ae_tendsto_limitProcess hb] with ω hω
  refine (hω.const_mul R).congr fun n => ?_
  change R * (upperDensity d a n ω).toReal = _
  rw [upperDensity, ENNReal.toReal_ofReal
    (div_nonneg (upperTruncated_nonneg hd a n ω) hR.le),
    ← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
  rfl


private theorem CriticalDaryStoppedLine.barrier_common_limit_of_condExp (d : ℕ) (hd : 2 ≤ d) (a : ℝ)
    {Y : ReproductionField → ℝ}
    (hY : Integrable Y μ)
    (hYm : StronglyMeasurable[⨆ n : ℕ, criticalGenerationMeasurableSpace n] Y)
    (hgen : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      stoppedBarrierWeight d a ω u) atTop (𝓝 (Y ω)))
    (hline : ∀ q : ℚ, (fun ω => ∑' u, (CriticalBinaryStoppedLine.lowerLine q ω).indicator
      (stoppedBarrierWeight d a ω) u) =ᵐ[μ] μ[Y | CriticalBinaryStoppedLine.lowerFiltration q])
    (hfinite : ∀ᵐ ω ∂μ, ∀ t, (CriticalBinaryStoppedLine.lowerLine t ω).Finite) :
    ∀ᵐ ω ∂μ, ∃ y : ℝ,
      Tendsto (fun n => ∑ u ∈ generation (tree ω) n, stoppedBarrierWeight d a ω u)
        atTop (𝓝 y) ∧
      Tendsto (fun t : ℝ => ∑' u,
        (CriticalBinaryStoppedLine.lowerLine t ω).indicator (stoppedBarrierWeight d a ω) u)
        atTop (𝓝 y) := by
  let F : Filtration ℚ (inferInstance : MeasurableSpace ReproductionField) :=
    ⟨fun q => CriticalBinaryStoppedLine.lowerFiltration q,
      fun i j hij => CriticalBinaryStoppedLine.lowerFiltration.mono (by exact_mod_cast hij),
      fun q => CriticalBinaryStoppedLine.lowerFiltration.le _⟩
  have hm : StronglyMeasurable[⨆ n : ℕ, F (n : ℚ)] Y := by
    apply hYm.mono
    refine iSup_le fun n => ?_
    simpa only [F, Rat.cast_natCast] using CriticalBinaryStoppedLine.generation_le_iSup_lowerFiltration n
  have hrat := CriticalBinaryStoppedLine.ae_tendsto_rat_condExp F hY hm
  filter_upwards [hrat, ae_all_iff.mpr hline, hgen, hfinite] with ω hrat hline hgen hfinite
  refine ⟨Y ω, hgen, CriticalBinaryStoppedLine.tendsto_lowerLine_sum_of_rat ω _ hfinite ?_⟩
  exact hrat.congr fun q => (hline q).symm

private theorem stoppedBarrierWeight_eq_scaled_vertex (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (ω : ReproductionField) (u : Address) (hu : Present (tree ω) u) :
    stoppedBarrierWeight d a ω u =
      barrierRenewal d a * (upperVertex d a u.length ω u).toReal := by
  simp only [stoppedBarrierWeight, upperVertex, tiltedVertexWeight, hu,
    and_self, ite_true, sub_zero]
  split
  · rename_i h
    have hgap : 0 < a - position 0 ω u :=
      sub_pos.mpr (by simpa only [List.take_length] using h u.length le_rfl)
    have hR := barrierRenewal_pos hd ha.le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (div_nonneg (barrierRenewal_pos hd hgap.le).le hR.le)]
    change barrierRenewal d (a - position 0 ω u) * Real.exp (ρ * position 0 ω u) = _
    field_simp [hR.ne']
  · simp

private theorem stoppedBarrierSum_eq_scaled_lowerMass (hd : 2 ≤ d) {a : ℝ}
    (ha : 0 < a) (t : ℝ)
    (ω : ReproductionField) (hf : (CriticalBinaryStoppedLine.lowerLine t ω).Finite) :
    (∑' u : Address, (CriticalBinaryStoppedLine.lowerLine t ω).indicator (stoppedBarrierWeight d a ω) u) =
      barrierRenewal d a * (CriticalDaryStoppedLine.lowerMass d a t ω).toReal := by
  classical
  let s := hf.toFinset
  have hmem (u : Address) : u ∈ s ↔ u ∈ CriticalBinaryStoppedLine.lowerLine t ω := hf.mem_toFinset
  have hsum {E : Type} [AddCommMonoid E] [TopologicalSpace E] (f : Address → E) :
      (∑' u : Address, (CriticalBinaryStoppedLine.lowerLine t ω).indicator f u) = ∑ u ∈ s, f u := by
    rw [tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl fun u hu => Set.indicator_of_mem ((hmem u).mp hu) _
    · intro u hu
      exact Set.indicator_of_notMem (mt (hmem u).mpr hu) _
  rw [CriticalDaryStoppedLine.lowerMass, hsum (stoppedBarrierWeight d a ω),
    hsum (fun u => upperVertex d a u.length ω u), ENNReal.toReal_sum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun u hu =>
      stoppedBarrierWeight_eq_scaled_vertex hd ha ω u ((hmem u).mp hu).1
  · intro u _
    unfold upperVertex tiltedVertexWeight
    exact ENNReal.mul_ne_top (by split <;> simp) (by split <;> simp)

private theorem CriticalDaryStoppedLine.stoppedBarrier_project (d : ℕ) (hd : 2 ≤ d) (a : ℝ)
    (Y : ReproductionField → ℝ)
    (ha : 0 < a) (hY : Integrable Y μ)
    (hgen : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
        stoppedBarrierWeight d a ω u) atTop (𝓝 (Y ω)))
    (q : ℚ) (hfinite : ∀ᵐ ω ∂μ, (CriticalBinaryStoppedLine.lowerLine q ω).Finite) :
    (fun ω => ∑' u : Address, (CriticalBinaryStoppedLine.lowerLine q ω).indicator
      (stoppedBarrierWeight d a ω) u) =ᵐ[μ] μ[Y | CriticalBinaryStoppedLine.lowerFiltration q] := by
  obtain ⟨Q, hQ, hden⟩ := upperDensity_law hd ha
  let _ := hQ
  let f : ℕ → ReproductionField → ℝ := fun n ω =>
    (upperDensity d a n ω).toReal
  let Z := generationFiltration.limitProcess f μ
  let R := barrierRenewal d a
  have hR : 0 < R := barrierRenewal_pos hd ha.le
  have hM : Martingale f generationFiltration μ :=
    density_martingale hd
      (measurable_upperDensity_gen hd ha) hden
  have hui := upperDensity_uniformIntegrable hd ha
  have hlim := hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui
  have hZpos : 0 ≤ᵐ[μ] Z := by
    filter_upwards [hlim] with ω hω
    change 0 ≤ Z ω
    exact ge_of_tendsto' hω fun _ => ENNReal.toReal_nonneg
  have heq : (fun ω => R * Z ω) =ᵐ[μ] Y := by
    filter_upwards [hlim, hgen] with ω hω hYω
    refine tendsto_nhds_unique ((hω.const_mul R).congr fun n => ?_) hYω
    change R * (upperDensity d a n ω).toReal = _
    rw [upperDensity, ENNReal.toReal_ofReal
      (div_nonneg (upperTruncated_nonneg hd a n ω) hR.le),
      ← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
    rfl
  have hZi : Integrable Z μ := (hY.const_mul R⁻¹).congr (by
    filter_upwards [heq] with ω hω
    change R⁻¹ * Y ω = Z ω
    rw [← hω, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul])
  have hnorm := hM.submartingale.tendsto_eLpNorm_one_limitProcess hui
  have hset (s : Set ReproductionField) :
      Tendsto (fun n => ∫ ω in s, f n ω ∂μ) atTop (𝓝 (∫ ω in s, Z ω ∂μ)) := by
    apply tendsto_setIntegral_of_L1 Z hZi.1 (Eventually.of_forall hM.integrable) _ s
    refine hnorm.congr fun n => ?_
    exact eLpNorm_one_eq_lintegral_enorm ((hM.integrable n).1.sub hZi.1)
  have hp := CriticalDaryStoppedLine.lowerMass_toReal_eq_condExp d hd a (q : ℝ) ha hZi hZpos hset
  apply EventuallyEq.trans _ (condExp_congr_ae heq)
  have hsmul : μ[R • Z | CriticalBinaryStoppedLine.lowerFiltration q] =ᵐ[μ]
      R • μ[Z | CriticalBinaryStoppedLine.lowerFiltration q] :=
    condExp_smul R Z _
  apply EventuallyEq.trans _ hsmul.symm
  filter_upwards [hfinite, hp] with ω hf hp
  change _ = R * μ[Z | CriticalBinaryStoppedLine.lowerFiltration q] ω
  rw [stoppedBarrierSum_eq_scaled_lowerMass hd ha _ ω hf, hp]

private theorem CriticalDaryStoppedLine.stoppedDerivative_of_optional_projection (d : ℕ) (hd : 2 ≤ d)
    (hproject : ∀ (a : ℝ) (Y : ReproductionField → ℝ),
      0 < a → Integrable Y μ →
      (∀ᵐ ω ∂μ, Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
        stoppedBarrierWeight d a ω u) atTop (𝓝 (Y ω))) →
      ∀ q : ℚ, (fun ω => ∑' u : Address, (CriticalBinaryStoppedLine.lowerLine q ω).indicator
        (stoppedBarrierWeight d a ω) u) =ᵐ[μ] μ[Y | CriticalBinaryStoppedLine.lowerFiltration q])
    (hfinite : ∀ᵐ ω ∂μ, ∀ t : ℝ, (CriticalBinaryStoppedLine.lowerLine t ω).Finite) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => -(∑' u, (CriticalBinaryStoppedLine.lowerLine t ω).indicator
      (fun u => position 0 ω u * Real.exp (ρ * position 0 ω u)) u))
      atTop (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ω)) := by
  refine tendsto_stoppedDerivative_of_barrier d hd CriticalBinaryStoppedLine.lowerLine ?_ ?_ hfinite
  · exact fun _ _ _ hu => ⟨hu.1, hu.2.2⟩
  · intro a ha
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    obtain ⟨Y, hY, hYm, hgen⟩ := CriticalDaryStoppedLine.exists_barrier_generation_limit d hd ha'
    exact CriticalDaryStoppedLine.barrier_common_limit_of_condExp d hd a hY hYm hgen
      (hproject a Y ha' hY hgen) hfinite


end CriticalDary

end BGW.BranchingRandomWalk
