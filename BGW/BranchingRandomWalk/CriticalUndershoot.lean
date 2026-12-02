/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.KilledRenewal
import BGW.Probability.ExponentialResidual
import Mathlib.Data.Fin.Rev
import BGW.Probability.RealWalkRecurrence
import BGW.BranchingRandomWalk.CriticalUndershootMapAux
import BGW.BranchingRandomWalk.CriticalRenewalAux
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Critical undershoot and stopped renewal

The strict undershoot at the first negative position and its basic measurability properties for
critical shared-shift branching random walks. The tilted walk has an exponential undershoot law.
Prefix reversal identifies stopped occupations with descending records, whose renewal sum is
affine.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The strict undershoot at the first negative position, with value zero if there is no negative
entrance. The default of `ENat.toNat` at `⊤` is masked by the conditional. -/
@[expose] public noncomputable def firstNegativeUndershoot (S : ℕ → ℝ) : ℝ :=
  if firstNegative S = ⊤ then 0 else -S (firstNegative S).toNat

/-- On a finite strict-negative entrance, the undershoot is the negative of the stopped position. -/
public theorem firstNegativeUndershoot_of_ne_top {S : ℕ → ℝ} (h : firstNegative S ≠ ⊤) :
    firstNegativeUndershoot S = -S (firstNegative S).toNat := by
  simp [firstNegativeUndershoot, h]

/-- If there is no strict-negative entrance, the strict undershoot has the specified value zero. -/
public theorem firstNegativeUndershoot_eq_zero_of_eq_top {S : ℕ → ℝ}
    (h : firstNegative S = ⊤) : firstNegativeUndershoot S = 0 := by
  simp [firstNegativeUndershoot, h]

private theorem measurable_firstNegative_walkPositions (x : ℝ) :
    Measurable (fun ξ : ℕ → ℝ => firstNegative (walkPositions x ξ)) := by
  let f : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    Filtration.const ℕ inferInstance le_rfl
  have hτ : IsStoppingTime f (fun ξ : ℕ → ℝ => firstNegative (walkPositions x ξ)) := by
    apply MeasureTheory.Adapted.isStoppingTime_hittingAfter
      (s := Set.Iio (0 : ℝ)) (hu := fun n => measurable_walkPositions x n)
    exact measurableSet_Iio
  apply ENat.measurable_iff.mpr
  intro n
  exact hτ.measurableSet_eq n

private theorem measurable_stopped_value_default {Ω : Type*} [MeasurableSpace Ω]
    {u : ℕ → Ω → ℝ} (hu : ∀ n, Measurable (u n)) {τ : Ω → ℕ∞}
    (hτ : Measurable τ) :
    Measurable (fun ω => if τ ω = ⊤ then 0 else u (τ ω).toNat ω) := by
  intro s hs
  have heq : (fun ω => if τ ω = ⊤ then 0 else u (τ ω).toNat ω) ⁻¹' s =
      (τ ⁻¹' {⊤} ∩ (fun _ => (0 : ℝ)) ⁻¹' s) ∪
        ⋃ n : ℕ, τ ⁻¹' {(n : ℕ∞)} ∩ u n ⁻¹' s := by
    ext ω
    by_cases h : τ ω = ⊤
    · simp [h]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_singleton_iff]
      have hnat : (τ ω).toNat = n := by
        rw [← hn]
        exact ENat.toNat_natCast n
      simp only [h, ↓reduceIte, hnat]
      simp only [← hn, false_and, false_or]
      constructor
      · intro huω
        exact ⟨n, rfl, huω⟩
      · rintro ⟨i, hi, hui⟩
        have hni : n = i := by injection hi
        simpa [hni] using hui
  rw [heq]
  exact ((hτ (measurableSet_singleton _)).inter (measurable_const hs)).union
    (MeasurableSet.iUnion fun n => (hτ (measurableSet_singleton _)).inter (hu n hs))

/-- The undershoot of the walk with fixed real starting position is measurable in its increment
sequence, including the specified value on the no-entrance event. -/
public theorem measurable_firstNegativeUndershoot_walkPositions (x : ℝ) :
    Measurable (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions x ξ)) := by
  unfold firstNegativeUndershoot
  exact measurable_stopped_value_default
    (fun n => (measurable_walkPositions x n).neg)
    (measurable_firstNegative_walkPositions x)


private def stoppedOccupationEvent (j : ℕ) (x : ℝ) : Set (ℕ → ℝ) :=
  {ξ | (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ) ∧
    -x ≤ walkPositions 0 ξ j}

private def descendingRecordEvent (j : ℕ) (x : ℝ) : Set (ℕ → ℝ) :=
  {ξ | -x ≤ walkPositions 0 ξ j ∧
    ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i}

private theorem measurableSet_stoppedOccupationEvent (j : ℕ) (x : ℝ) :
    MeasurableSet (stoppedOccupationEvent j x) := by
  have hτ : MeasurableSet {ξ : ℕ → ℝ |
      (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ)} := by
    simp_rw [lt_firstNonnegative_iff]
    have hm : MeasurableSet (⋂ (k : ℕ), ⋂ (_ : 1 ≤ k), ⋂ (_ : k ≤ j),
        {ξ : ℕ → ℝ | walkPositions 0 ξ k < 0}) :=
      MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_walkPositions 0 k) measurable_const
    convert hm using 1
    ext ξ
    simp
  exact hτ.inter (measurableSet_le measurable_const (measurable_walkPositions 0 j))

private theorem measurableSet_descendingRecordEvent (j : ℕ) (x : ℝ) :
    MeasurableSet (descendingRecordEvent j x) := by
  have hm : MeasurableSet (⋂ (i : ℕ), ⋂ (_ : i < j),
      {ξ : ℕ → ℝ | walkPositions 0 ξ j < walkPositions 0 ξ i}) :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_walkPositions 0 j) (measurable_walkPositions 0 i)
  refine MeasurableSet.inter
    (measurableSet_le measurable_const (measurable_walkPositions 0 j)) ?_
  have heq : {ξ : ℕ → ℝ | ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i} =
      ⋂ (i : ℕ), ⋂ (_ : i < j),
        {ξ : ℕ → ℝ | walkPositions 0 ξ j < walkPositions 0 ξ i} := by
    ext ξ
    simp
  change MeasurableSet ({ξ : ℕ → ℝ |
    ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i} : Set (ℕ → ℝ))
  rw [heq]
  exact hm

private def prefixExtension (j : ℕ) (v : Fin j → ℝ) : ℕ → ℝ :=
  fun n => if h : n < j then v ⟨n, h⟩ else 0

private def reversedPrefix (j : ℕ) (w : ℕ → ℝ) : ℕ → ℝ :=
  fun n => if n < j then w (j - 1 - n) else 0

private theorem prefixExtension_rev (j : ℕ) (v : Fin j → ℝ) :
    prefixExtension j (v ∘ Fin.revPerm.symm) = reversedPrefix j (prefixExtension j v) := by
  funext n
  by_cases hn : n < j
  · have hrev : j - 1 - n < j := by omega
    simp only [prefixExtension, reversedPrefix, dite_eq_left hn, dite_eq_left hrev,
      Function.comp_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    rw [ite_eq_left hn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  · simp [prefixExtension, reversedPrefix, hn]

private theorem walkPositions_prefixExtension (j : ℕ) (ξ : ℕ → ℝ) {n : ℕ}
    (hn : n ≤ j) :
    walkPositions 0 (prefixExtension j (BGW.Probability.RealWalk.prefixVec j ξ)) n =
      walkPositions 0 ξ n := by
  simp only [walkPositions, BGW.Probability.RealWalk.partialSum, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i < j := (Finset.mem_range.mp hi).trans_le hn
  simp [prefixExtension, BGW.Probability.RealWalk.prefixVec, hij]

private theorem partialSum_reversedPrefix (j i : ℕ) (hij : i ≤ j) (w : ℕ → ℝ) :
    BGW.Probability.RealWalk.partialSum (reversedPrefix j w) i =
      BGW.Probability.RealWalk.blockSum w (j - i) i := by
  rw [BGW.Probability.RealWalk.partialSum, BGW.Probability.RealWalk.blockSum]
  rw [← Finset.sum_range_reflect (fun a => w (j - i + a)) i]
  apply Finset.sum_congr rfl
  intro a ha
  have hai : a < i := Finset.mem_range.mp ha
  have haj : a < j := by omega
  simp only [reversedPrefix, haj, ↓reduceIte]
  congr 2
  omega

private theorem walkPositions_reversedPrefix (j i : ℕ) (hij : i ≤ j) (w : ℕ → ℝ) :
    walkPositions 0 (reversedPrefix j w) i =
      walkPositions 0 w j - walkPositions 0 w (j - i) := by
  have hsum := BGW.Probability.RealWalk.partialSum_add w (j - i) i
  rw [Nat.sub_add_cancel hij] at hsum
  simp only [walkPositions, zero_add]
  rw [partialSum_reversedPrefix j i hij w, hsum]
  ring

private theorem stopped_iff_descendingRecord_reversed (j : ℕ) (x : ℝ) (w : ℕ → ℝ) :
    w ∈ stoppedOccupationEvent j x ↔ reversedPrefix j w ∈ descendingRecordEvent j x := by
  have hend : walkPositions 0 (reversedPrefix j w) j = walkPositions 0 w j := by
    rw [walkPositions_reversedPrefix j j le_rfl]
    simp
  constructor
  · rintro ⟨hstop, hbarrier⟩
    rw [lt_firstNonnegative_iff] at hstop
    refine ⟨hend ▸ hbarrier, ?_⟩
    intro i hij
    have hk : 1 ≤ j - i ∧ j - i ≤ j := by omega
    have hneg := hstop (j - i) hk.1 hk.2
    rw [hend, walkPositions_reversedPrefix j i hij.le]
    simp only [walkPositions, zero_add] at hneg ⊢
    linarith
  · rintro ⟨hbarrier, hrecord⟩
    rw [hend] at hbarrier hrecord
    refine ⟨(lt_firstNonnegative_iff (walkPositions 0 w) j).mpr ?_, hbarrier⟩
    intro k hk hkj
    have hij : j - k < j := by omega
    have hr := hrecord (j - k) hij
    rw [walkPositions_reversedPrefix j (j - k) (by omega : j - k ≤ j)] at hr
    have heq : j - (j - k) = k := by omega
    rw [heq] at hr
    simp only [walkPositions, zero_add] at hr ⊢
    linarith

private theorem infinitePi_map_prefix (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : ℕ) :
    Measure.map (BGW.Probability.RealWalk.prefixVec j)
      (Measure.infinitePi fun _ : ℕ => ν) = Measure.pi (fun _ : Fin j => ν) := by
  change Measure.map (fun ω (i : Fin j) => ω (i : ℕ))
    (Measure.infinitePi fun _ : ℕ => ν) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin j => (i : ℕ))
    Fin.val_injective, Measure.infinitePi_eq_pi]

private theorem measure_descendingRecord_eq_stopped (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (j : ℕ) (x : ℝ) :
    (Measure.infinitePi fun _ : ℕ => ν) (descendingRecordEvent j x) =
      (Measure.infinitePi fun _ : ℕ => ν) (stoppedOccupationEvent j x) := by
  let R : (Fin j → ℝ) ≃ᵐ (Fin j → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin j => ℝ) Fin.revPerm
  let B : Set (Fin j → ℝ) := {v | prefixExtension j v ∈ descendingRecordEvent j x}
  let A : Set (Fin j → ℝ) := {v | prefixExtension j v ∈ stoppedOccupationEvent j x}
  have hmext : Measurable (prefixExtension j) := by
    apply Measurable.of_eval
    intro n
    unfold prefixExtension
    by_cases hn : n < j
    · simpa [hn] using measurable_pi_apply (⟨n, hn⟩ : Fin j)
    · simp [hn]
  have hBm : MeasurableSet B := hmext (measurableSet_descendingRecordEvent j x)
  have hAm : MeasurableSet A := hmext (measurableSet_stoppedOccupationEvent j x)
  have hR : Measure.map R (Measure.pi fun _ : Fin j => ν) = Measure.pi (fun _ => ν) := by
    exact Measure.pi_map_piCongrLeft Fin.revPerm (fun _ : Fin j => ν)
  have hpre : R ⁻¹' B = A := by
    ext v
    change prefixExtension j (R v) ∈ descendingRecordEvent j x ↔
      prefixExtension j v ∈ stoppedOccupationEvent j x
    have hRv : R v = v ∘ Fin.revPerm.symm := by
      funext i
      have hi := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin j => ℝ)
        Fin.revPerm v (Fin.revPerm.symm i)
      simpa [R] using hi
    rw [hRv, prefixExtension_rev j v]
    exact (stopped_iff_descendingRecord_reversed j x (prefixExtension j v)).symm
  have hprefixB : BGW.Probability.RealWalk.prefixVec j ⁻¹' B =
      descendingRecordEvent j x := by
    ext ξ
    change prefixExtension j (BGW.Probability.RealWalk.prefixVec j ξ) ∈
      descendingRecordEvent j x ↔ ξ ∈ descendingRecordEvent j x
    simp only [descendingRecordEvent, Set.mem_ofPred_eq]
    rw [walkPositions_prefixExtension j ξ le_rfl]
    constructor
    · rintro ⟨hbar, hrec⟩
      refine ⟨hbar, ?_⟩
      intro i hij
      have hi := hrec i hij
      rwa [walkPositions_prefixExtension j ξ hij.le] at hi
    · rintro ⟨hbar, hrec⟩
      refine ⟨hbar, ?_⟩
      intro i hij
      rw [walkPositions_prefixExtension j ξ hij.le]
      exact hrec i hij
  have hprefixA : BGW.Probability.RealWalk.prefixVec j ⁻¹' A =
      stoppedOccupationEvent j x := by
    ext ξ
    change prefixExtension j (BGW.Probability.RealWalk.prefixVec j ξ) ∈
      stoppedOccupationEvent j x ↔ ξ ∈ stoppedOccupationEvent j x
    simp only [stoppedOccupationEvent, Set.mem_ofPred_eq, lt_firstNonnegative_iff]
    rw [walkPositions_prefixExtension j ξ le_rfl]
    constructor
    · rintro ⟨hstop, hbar⟩
      refine ⟨?_, hbar⟩
      intro k hk hkj
      have hneg := hstop k hk hkj
      rwa [walkPositions_prefixExtension j ξ hkj] at hneg
    · rintro ⟨hstop, hbar⟩
      refine ⟨?_, hbar⟩
      intro k hk hkj
      rw [walkPositions_prefixExtension j ξ hkj]
      exact hstop k hk hkj
  calc
    _ = (Measure.infinitePi fun _ : ℕ => ν)
        (BGW.Probability.RealWalk.prefixVec j ⁻¹' B) := by rw [hprefixB]
    _ = (Measure.map (BGW.Probability.RealWalk.prefixVec j)
        (Measure.infinitePi fun _ : ℕ => ν)) B :=
      (Measure.map_apply (BGW.Probability.RealWalk.measurable_prefixVec j) hBm).symm
    _ = (Measure.pi fun _ : Fin j => ν) B := by rw [infinitePi_map_prefix]
    _ = Measure.map R (Measure.pi fun _ : Fin j => ν) B := by rw [hR]
    _ = (Measure.pi fun _ : Fin j => ν) (R ⁻¹' B) := by
      rw [Measure.map_apply R.measurable hBm]
    _ = (Measure.pi fun _ : Fin j => ν) A := by rw [hpre]
    _ = (Measure.map (BGW.Probability.RealWalk.prefixVec j)
        (Measure.infinitePi fun _ : ℕ => ν)) A := by rw [infinitePi_map_prefix]
    _ = (Measure.infinitePi fun _ : ℕ => ν)
        (BGW.Probability.RealWalk.prefixVec j ⁻¹' A) :=
      Measure.map_apply (BGW.Probability.RealWalk.measurable_prefixVec j) hAm
    _ = _ := by rw [hprefixA]


/-- Reversing the increments identifies the stopped occupation sum with the descending
strict-record (ladder) renewal sum, for every probability step law and every real `x`. -/
public theorem stoppedRenewal_eq_tsum_descendingRecord
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    stoppedRenewal ν x = ∑' j : ℕ, (Measure.infinitePi fun _ : ℕ => ν)
      {ξ | -x ≤ walkPositions 0 ξ j ∧
        ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i} := by
  rw [stoppedRenewal]
  have hsummand (j : ℕ) (ξ : ℕ → ℝ) :
      (if (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ) then
        Set.indicator (Set.Ici (-x)) (fun _ => (1 : ℝ≥0∞)) (walkPositions 0 ξ j)
      else 0) = Set.indicator (stoppedOccupationEvent j x) (fun _ => (1 : ℝ≥0∞)) ξ := by
    by_cases hτ : (j : ℕ∞) < firstNonnegative (walkPositions 0 ξ)
    · by_cases hx : -x ≤ walkPositions 0 ξ j
      · simp [stoppedOccupationEvent, hτ, hx]
      · simp [stoppedOccupationEvent, hτ, hx]
    · simp [stoppedOccupationEvent, hτ]
  simp_rw [hsummand]
  rw [lintegral_tsum fun j => (measurable_const.indicator
    (measurableSet_stoppedOccupationEvent j x)).aemeasurable]
  congr 1
  funext j
  rw [lintegral_indicator_const (measurableSet_stoppedOccupationEvent j x), one_mul]
  exact (measure_descendingRecord_eq_stopped ν j x).symm


private theorem integrable_doubleExp (c a : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * (c * Real.exp (-a * |x|))) := by
  have hGamma : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Set.Ioi 0) := by
    convert Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity) using 1
    ext x
    simp [Real.rpow_natCast]
  have hGamma0 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Set.Ioi (a * 0)) := by
    simpa using hGamma
  have hScaled := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => Real.exp (-x) * x ^ n) 0 ha).mpr hGamma0
  have hIoi : IntegrableOn (fun x : ℝ => x ^ n * (c * Real.exp (-a * |x|))) (Set.Ioi 0) := by
    have hconst : IntegrableOn (fun x : ℝ => (c / a ^ n) *
        (Real.exp (-(a * x)) * (a * x) ^ n)) (Set.Ioi 0) := hScaled.const_mul (c / a ^ n)
    refine hconst.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
    field_simp [ha.ne', pow_ne_zero n ha.ne']
    ring
  have hIic : IntegrableOn (fun x : ℝ => x ^ n * (c * Real.exp (-a * |x|))) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iic, neg_zero]
    have hneg : IntegrableOn (fun x : ℝ => (-1 : ℝ) ^ n *
        (x ^ n * (c * Real.exp (-a * |x|)))) (Set.Ici 0) :=
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi).const_mul ((-1 : ℝ) ^ n)
    refine hneg.congr_fun (fun x _ => ?_) measurableSet_Ici
    rw [neg_pow]
    ring
  rw [← Measure.restrict_univ (μ := volume)]
  rw [← Set.Iic_union_Ioi]
  exact integrableOn_union.mpr ⟨hIic, hIoi⟩

private theorem integral_doubleExp_odd (c a : ℝ) :
    (∫ x : ℝ, x * (c * Real.exp (-a * |x|))) = 0 := by
  let f : ℝ → ℝ := fun x => x * (c * Real.exp (-a * |x|))
  have hsymm : (∫ x : ℝ, f (-x)) = ∫ x, f x := by
    nth_rewrite 2 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hfun : (fun x : ℝ => f (-x)) = fun x => -f x := by
    funext x
    simp [f]
  rw [hfun, integral_neg] at hsymm
  change (∫ x, f x) = 0
  linarith

private theorem doubleExp_memLp (c a : ℝ) (hc : 0 ≤ c) (ha : 0 < a) :
    MemLp id 2 (volume.withDensity fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_pos _).le), id_eq, smul_eq_mul]
  convert integrable_doubleExp c a ha 2 using 1
  ext x
  ring

private theorem doubleExp_mean (c a : ℝ) (hc : 0 ≤ c) :
    (∫ x, x ∂(volume.withDensity fun u : ℝ =>
      ENNReal.ofReal (c * Real.exp (-a * |u|)))) = 0 := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x : ℝ, x * (c * Real.exp (-a * |x|)) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_pos _).le), smul_eq_mul]
      ring
    _ = 0 := integral_doubleExp_odd c a

private theorem criticalStepLaw_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < (offspringMean μ).toReal) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
    tiltedStepLaw
        (sharedShiftLaw μ (expMeasure 1)
          (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
        (sharedShiftCriticalTilt (offspringMean μ)) =
      volume.withDensity (fun u => ENNReal.ofReal
        ((sharedShiftCriticalRate (offspringMean μ) * (offspringMean μ).toReal /
            (1 + sharedShiftCriticalRate (offspringMean μ))) *
          Real.exp (-((1 + sharedShiftCriticalRate (offspringMean μ)) / 2) * |u|))) := by
  rw [tiltedStepLaw_sharedShiftLaw_critical μ hm]
  congr 1
  funext u
  congr 2
  ring_nf

private theorem critical_memLp_mean_nondeg (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < (offspringMean μ).toReal) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
    let ν : Measure ℝ := tiltedStepLaw
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
      (sharedShiftCriticalTilt (offspringMean μ))
    MemLp id 2 ν ∧ (∫ x, x ∂ν) = 0 ∧ variance id ν ≠ 0 := by
  let lam := sharedShiftCriticalRate (offspringMean μ)
  let c := lam * (offspringMean μ).toReal / (1 + lam)
  let a := (1 + lam) / 2
  have hlam : 0 < lam := sharedShiftCriticalRate_pos hm
  have ha : 0 < a := by dsimp [a]; linarith
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure
      (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
  let _ : IsProbabilityMeasure (tiltedStepLaw
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
      (sharedShiftCriticalTilt (offspringMean μ))) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _
      (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm)
  have hlaw := criticalStepLaw_eq μ hm
  change MemLp id (2 : ℝ≥0∞) (tiltedStepLaw _ _) ∧ _ ∧ _
  rw [hlaw]
  have hmem : MemLp id 2
      (volume.withDensity fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))) := by
    simpa [c, a, lam] using doubleExp_memLp c a hc ha
  have hmean : (∫ x, x ∂(volume.withDensity
      fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|)))) = 0 := by
    simpa [c, a, lam] using doubleExp_mean c a hc
  dsimp [c, a, lam] at hmem hmean
  let _ : IsProbabilityMeasure (volume.withDensity fun u => ENNReal.ofReal
      (sharedShiftCriticalRate (offspringMean μ) * (offspringMean μ).toReal /
        (1 + sharedShiftCriticalRate (offspringMean μ)) *
        Real.exp (-((1 + sharedShiftCriticalRate (offspringMean μ)) / 2) * |u|))) :=
    hlaw ▸ inferInstance
  have hcpos : 0 < c := by
    dsimp [c, lam]
    positivity
  refine ⟨hmem, hmean, ?_⟩
  intro hvar
  have hae := ae_eq_integral_of_variance_eq_zero hmem hvar
  simp only [id_eq] at hae
  rw [hmean] at hae
  have haeVol : id =ᵐ[volume] (fun _ => 0 : ℝ → ℝ) := by
    have haeD := (ae_withDensity_iff (by fun_prop : Measurable (fun u : ℝ =>
      ENNReal.ofReal (c * Real.exp (-a * |u|))))).mp (by
        simpa [c, a, lam] using hae)
    filter_upwards [haeD] with u hu
    apply hu
    exact (ENNReal.ofReal_pos.mpr (mul_pos hcpos (Real.exp_pos _))).ne' 
  have hnull := ae_iff.mp haeVol
  have hpos : 0 < volume {a : ℝ | a ≠ 0} := by
    calc
      0 < volume (Set.Ioi (0 : ℝ)) := by simp
      _ ≤ volume {a : ℝ | a ≠ 0} := by
        apply measure_mono
        intro x hx
        simp only [Set.mem_Ioi, Set.mem_ofPred_eq] at hx ⊢
        linarith
  exact hpos.ne' hnull


/-- Under the critical tilted shared-shift step law, a walk started at any nonnegative position
enters the strictly negative half-line almost surely. The guard keeps the source's nonnegative
starting domain and excludes time-zero entrance; finiteness in fact holds for every real start. -/
@[nolint unusedArguments]
public theorem critical_firstNegative_ne_top_ae
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < (offspringMean μ).toReal) {x : ℝ} (_hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
    let ν : Measure ℝ := tiltedStepLaw
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
      (sharedShiftCriticalTilt (offspringMean μ))
    letI : IsProbabilityMeasure ν :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one _
        (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm)
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν),
      firstNegative (walkPositions x ξ) ≠ ⊤ := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
  let ν : Measure ℝ := tiltedStepLaw
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
      (sharedShiftCriticalTilt (offspringMean μ))
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one _
    (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm)
  let νp : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  obtain ⟨hmem, hmean, hnondeg⟩ := critical_memLp_mean_nondeg μ hm
  change MemLp id 2 ν at hmem
  change (∫ x, x ∂ν) = 0 at hmean
  change variance id ν ≠ 0 at hnondeg
  have hrec := BGW.Probability.RealWalk.ae_partialSum_unbounded νp hmem hmean hnondeg
  rw [BGW.Probability.RealWalk.coe_iidLaw] at hrec
  filter_upwards [hrec] with ξ hξ
  obtain ⟨n, hn⟩ := hξ.1 (-x)
  have hneg : walkPositions x ξ n < 0 := by
    simp only [walkPositions]
    linarith
  intro htop
  have htop' := (MeasureTheory.hittingAfter_eq_top_iff.mp htop) n (Nat.zero_le n)
  exact htop' hneg

/-- At every nonnegative starting position, the strict undershoot of the critical shared-shift
walk has exponential law with rate `(1 + λ_c) / 2` [Kortchemski2013, §2.2]. -/
public theorem map_firstNegativeUndershoot_sharedShiftCritical
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < (offspringMean μ).toReal) {x : ℝ} (hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
    let ν : Measure ℝ := tiltedStepLaw
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
      (sharedShiftCriticalTilt (offspringMean μ))
    letI : IsProbabilityMeasure ν :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one _
        (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm)
    (Measure.infinitePi (fun _ : ℕ => ν)).map
      (fun ξ => firstNegativeUndershoot (walkPositions x ξ)) =
        expMeasure ((1 + sharedShiftCriticalRate (offspringMean μ)) / 2) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
  let ν : Measure ℝ := tiltedStepLaw
    (sharedShiftLaw μ (expMeasure 1)
      (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
    (sharedShiftCriticalTilt (offspringMean μ))
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one _
    (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm)
  let νp : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  let c := sharedShiftCriticalRate (offspringMean μ) * (offspringMean μ).toReal /
    (1 + sharedShiftCriticalRate (offspringMean μ))
  let a := (1 + sharedShiftCriticalRate (offspringMean μ)) / 2
  have hlam := sharedShiftCriticalRate_pos hm
  have ha : 0 < a := by dsimp [a]; linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hν : (νp : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))) := by
    change ν = _
    simpa only [c, a] using criticalStepLaw_eq μ hm
  have hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw νp : Measure (ℕ → ℝ)),
      firstNegative (walkPositions x ξ) ≠ ⊤ := by
    rw [BGW.Probability.RealWalk.coe_iidLaw]
    exact critical_firstNegative_ne_top_ae μ hm hx
  have hmeas : Measurable (fun ξ => firstNegativeUndershoot (walkPositions x ξ)) :=
    measurable_firstNegativeUndershoot_walkPositions x
  have hmap := map_firstNegativeUndershoot_doubleExp_aux νp c a x hc ha hν hx hfin hmeas
  rw [BGW.Probability.RealWalk.coe_iidLaw] at hmap
  change (Measure.infinitePi fun _ : ℕ => ν).map
    (fun ξ => firstNegativeUndershoot (walkPositions x ξ)) = expMeasure a at hmap
  simpa only [a] using hmap

/-- The existing stopped occupation sum, identified with the descending ladder renewal function,
is affine for the critical shared-shift walk at every nonnegative barrier parameter
[Kortchemski2013, §2.3]. -/
public theorem stoppedRenewal_sharedShiftCritical_eq
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < (offspringMean μ).toReal) {x : ℝ} (hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
    let ν : Measure ℝ := tiltedStepLaw
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
      (sharedShiftCriticalTilt (offspringMean μ))
    letI : IsProbabilityMeasure ν :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one _
        (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm)
    stoppedRenewal ν x = ENNReal.ofReal
      (1 + (1 + sharedShiftCriticalRate (offspringMean μ)) * x / 2) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
  let ν : Measure ℝ := tiltedStepLaw
    (sharedShiftLaw μ (expMeasure 1)
      (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
    (sharedShiftCriticalTilt (offspringMean μ))
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one _
    (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm)
  let νp : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  let c := sharedShiftCriticalRate (offspringMean μ) * (offspringMean μ).toReal /
    (1 + sharedShiftCriticalRate (offspringMean μ))
  let a := (1 + sharedShiftCriticalRate (offspringMean μ)) / 2
  have hlam := sharedShiftCriticalRate_pos hm
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have hν : (νp : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal (c * Real.exp (-a * |u|))) :=
    criticalStepLaw_eq μ hm
  have hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw νp : Measure (ℕ → ℝ)),
      firstNegative (walkPositions 0 ξ) ≠ ⊤ := by
    rw [BGW.Probability.RealWalk.coe_iidLaw]
    exact critical_firstNegative_ne_top_ae μ hm (le_refl 0)
  change stoppedRenewal ν x = _
  rw [stoppedRenewal_eq_tsum_descendingRecord]
  have hRenewal := ladderRenewal_eq_affine νp c a x hc ha hν hx hfin
  change (∑' j : ℕ, (Measure.infinitePi fun _ : ℕ => ν)
    {ξ | -x ≤ walkPositions 0 ξ j ∧
      ∀ i < j, walkPositions 0 ξ j < walkPositions 0 ξ i}) =
    ENNReal.ofReal (1 + a * x) at hRenewal
  rw [hRenewal]
  congr 1
  dsimp [a]
  ring

/-- The critical tilt transform of the strict undershoot from zero is
`(1 + λ_c) / (2 * λ_c)` in extended-nonnegative form [Kortchemski2013, §2.2]. -/
public theorem lintegral_exp_sharedShiftCriticalTilt_mul_firstNegativeUndershoot
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm : 1 < (offspringMean μ).toReal) :
    letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    letI : IsProbabilityMeasure
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
      isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
    let ν : Measure ℝ := tiltedStepLaw
      (sharedShiftLaw μ (expMeasure 1)
        (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
      (sharedShiftCriticalTilt (offspringMean μ))
    letI : IsProbabilityMeasure ν :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one _
        (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm)
    (∫⁻ ξ, ENNReal.ofReal (Real.exp
      (sharedShiftCriticalTilt (offspringMean μ) *
        firstNegativeUndershoot (walkPositions 0 ξ)))
      ∂Measure.infinitePi (fun _ : ℕ => ν)) =
        ENNReal.ofReal ((1 + sharedShiftCriticalRate (offspringMean μ)) /
          (2 * sharedShiftCriticalRate (offspringMean μ))) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate (offspringMean μ))) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos hm)
  let ν : Measure ℝ := tiltedStepLaw
    (sharedShiftLaw μ (expMeasure 1)
      (expMeasure (sharedShiftCriticalRate (offspringMean μ))))
    (sharedShiftCriticalTilt (offspringMean μ))
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tiltedStepLaw_of_eq_one _
    (exponentialIntensity_sharedShiftLaw_criticalTilt μ hm)
  let lam := sharedShiftCriticalRate (offspringMean μ)
  let t := sharedShiftCriticalTilt (offspringMean μ)
  let a := (1 + lam) / 2
  have hlam : 0 < lam := sharedShiftCriticalRate_pos hm
  have ha : 0 < a := by dsimp [a]; linarith
  have ht : t = (1 - lam) / 2 := sharedShiftCriticalTilt_eq _
  have hsum : 0 < a + -t := by rw [ht]; dsimp [a]; linarith
  let _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  let _ : IsProbabilityMeasure (expMeasure (a + -t)) :=
    isProbabilityMeasure_expMeasure hsum
  have hw := BGW.Probability.exponential_weighted_law ha hsum
  change (∫⁻ ξ, ENNReal.ofReal (Real.exp
    (t * firstNegativeUndershoot (walkPositions 0 ξ)))
    ∂Measure.infinitePi (fun _ : ℕ => ν)) = _
  calc
    _ = ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂(Measure.infinitePi
        (fun _ : ℕ => ν)).map (fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)) :=
      (lintegral_map (by fun_prop)
        (measurable_firstNegativeUndershoot_walkPositions 0)).symm
    _ = ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂expMeasure a := by
      rw [map_firstNegativeUndershoot_sharedShiftCritical μ hm (le_refl 0)]
    _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-(-t * y))) * (1 : ℝ≥0∞) ∂expMeasure a := by
      apply lintegral_congr
      intro y
      simp
    _ = ∫⁻ y, (1 : ℝ≥0∞) ∂(expMeasure a).withDensity
        (fun s => ENNReal.ofReal (Real.exp (-(-t * s)))) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) measurable_const]
      apply lintegral_congr
      intro y
      simp
    _ = ∫⁻ y, (1 : ℝ≥0∞) ∂ENNReal.ofReal (a / (a + -t)) • expMeasure (a + -t) := by
      rw [hw]
    _ = ENNReal.ofReal (a / (a + -t)) := by
      rw [lintegral_smul_measure, lintegral_const, measure_univ, mul_one, smul_eq_mul,
        mul_one]
    _ = ENNReal.ofReal ((1 + lam) / (2 * lam)) := by
      have hat : a + -t = lam := by
        rw [ht]
        dsimp [a]
        ring
      rw [hat]
      congr 1
      dsimp [a]
      field_simp [hlam.ne']

end BGW.BranchingRandomWalk
