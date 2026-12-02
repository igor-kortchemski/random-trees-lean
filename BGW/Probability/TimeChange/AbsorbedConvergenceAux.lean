/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.StoppedClockConvergence
public import BGW.Probability.TimeChange.AbsorptionTail
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Supporting path and trajectory estimates for compact-horizon cap removal. -/

public section

open Filter MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace BGW.Probability.TimeChange.AbsorbedConvergenceAux

open BGW.Skorokhod

theorem isCadlag_absorbedExponentialTimeChange (x : DLoc) (γ : ℝ)
    (hdecay : Tendsto x.1 atTop atBot) (H : ℝ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) H => absorbedExponentialTimeChange γ x.1 t.1) := by
  let hloc : exponentialClockLocallyIntegrable γ x.1 :=
    exponentialClockLocallyIntegrable_of_isCadlag x.2
  let L := exponentialClockLifetime γ x.1
  have hmono (r s : ℝ) (hrs : r ≤ s) :
      exponentialClockInverse γ x.1 r ≤ exponentialClockInverse γ x.1 s :=
    monotone_exponentialClockInverse γ x.1 hrs
  have htoNN (r : ℝ) (hr : exponentialClockInverse γ x.1 r ≠ ⊤) :
      ContinuousAt (fun s : ℝ => (exponentialClockInverse γ x.1 s).toNNReal) r :=
    (ENNReal.tendsto_toNNReal hr).comp (continuous_exponentialClockInverse hloc).continuousAt
  have hstrictInv {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r < s)
      (hfr : exponentialClockInverse γ x.1 r ≠ ⊤)
      (hfs : exponentialClockInverse γ x.1 s ≠ ⊤) :
      (exponentialClockInverse γ x.1 r).toNNReal <
        (exponentialClockInverse γ x.1 s).toNNReal := by
    apply lt_of_le_of_ne (ENNReal.toNNReal_mono hfs (hmono r s hrs.le))
    intro heq
    have hEqInv : exponentialClockInverse γ x.1 r = exponentialClockInverse γ x.1 s := by
      rw [← ENNReal.coe_toNNReal hfr, ← ENNReal.coe_toNNReal hfs, heq]
    have hcR := exponentialClock_exponentialClockInverse hloc hr0 hfr
    have hcS := exponentialClock_exponentialClockInverse hloc (hr0.trans hrs.le) hfs
    rw [← hEqInv, hcR] at hcS
    exact hrs.ne hcS
  have hrightLive {r : ℝ} (hr0 : 0 ≤ r) (hr : ENNReal.ofReal r < L) :
      Tendsto (fun s : ℝ => absorbedExponentialTimeChange γ x.1 s) (𝓝[>] r)
        (𝓝 (absorbedExponentialTimeChange γ x.1 r)) := by
    have hfin := exponentialClockInverse_ne_top hr
    have hinv : Tendsto (fun s : ℝ => (exponentialClockInverse γ x.1 s).toNNReal)
        (𝓝[>] r) (𝓝[Ioi (exponentialClockInverse γ x.1 r).toNNReal]
          (exponentialClockInverse γ x.1 r).toNNReal) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(htoNN r hfin).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((ENNReal.continuous_ofReal.tendsto r).eventually (Iio_mem_nhds hr))] with s hsr hsL
      have hfs := exponentialClockInverse_ne_top hsL
      exact hstrictInv hr0 hsr hfin hfs
    have hpath := (x.2.isRightContinuous (exponentialClockInverse γ x.1 r).toNNReal)
    have hlim := (Real.continuous_exp.tendsto _).comp (hpath.tendsto.comp hinv)
    rw [absorbedExponentialTimeChange_eq_exp hr]
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        ((ENNReal.continuous_ofReal.tendsto r).eventually (Iio_mem_nhds hr))] with s _ hs
    rw [absorbedExponentialTimeChange_eq_exp hs]
    rfl
  have hleftLive {r : ℝ} (hr0 : 0 ≤ r) (hr : ENNReal.ofReal r < L) :
      ∃ l : ℝ, Tendsto (fun s : ℝ => absorbedExponentialTimeChange γ x.1 s)
        (𝓝[<] r) (𝓝 l) := by
    by_cases hrpos : 0 < r
    swap
    · refine ⟨Real.exp (x.1 0), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((ENNReal.continuous_ofReal.tendsto r).eventually (Iio_mem_nhds hr))] with s hsr hsL
      rw [absorbedExponentialTimeChange_eq_exp hsL,
        exponentialClockInverse_of_nonpos hloc (hsr.le.trans (le_of_not_gt hrpos))]
      simp
    obtain ⟨l, hl⟩ := x.2.tendsto_nhdsLT (exponentialClockInverse γ x.1 r).toNNReal
    refine ⟨Real.exp l, ?_⟩
    have hfin := exponentialClockInverse_ne_top hr
    have hinv : Tendsto (fun s : ℝ => (exponentialClockInverse γ x.1 s).toNNReal)
        (𝓝[<] r) (𝓝[<] (exponentialClockInverse γ x.1 r).toNNReal) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(htoNN r hfin).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((ENNReal.continuous_ofReal.tendsto r).eventually (Iio_mem_nhds hr)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrpos)] with s hsr hsL hs0
      have hfs := exponentialClockInverse_ne_top hsL
      exact hstrictInv hs0.le hsr hfs hfin
    have hlim := (Real.continuous_exp.tendsto l).comp (hl.comp hinv)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        ((ENNReal.continuous_ofReal.tendsto r).eventually (Iio_mem_nhds hr))] with s _ hs
    rw [absorbedExponentialTimeChange_eq_exp hs]
    rfl
  have mapGT (t : Set.Icc (0 : ℝ) H) :
      Tendsto (fun s : Set.Icc (0 : ℝ) H => (s : ℝ)) (𝓝[>] t) (𝓝[>] (t : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨continuousAt_subtype_val.tendsto.mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin⟩
  have mapLT (t : Set.Icc (0 : ℝ) H) :
      Tendsto (fun s : Set.Icc (0 : ℝ) H => (s : ℝ)) (𝓝[<] t) (𝓝[<] (t : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨continuousAt_subtype_val.tendsto.mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin⟩
  constructor
  · intro t
    have hraw : Tendsto (fun s : ℝ => absorbedExponentialTimeChange γ x.1 s) (𝓝[>] t.1)
        (𝓝 (absorbedExponentialTimeChange γ x.1 t.1)) := by
      by_cases ht : ENNReal.ofReal t.1 < L
      · exact hrightLive t.2.1 ht
      · have hdead : L ≤ ENNReal.ofReal t.1 := le_of_not_gt ht
        rw [absorbedExponentialTimeChange_eq_zero hdead]
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (absorbedExponentialTimeChange_eq_zero
          (hdead.trans (ENNReal.ofReal_le_ofReal hs.le))).symm
    exact hraw.comp (mapGT t)
  · intro t
    have hraw : ∃ l : ℝ, Tendsto (fun s : ℝ => absorbedExponentialTimeChange γ x.1 s)
        (𝓝[<] t.1) (𝓝 l) := by
      by_cases ht : ENNReal.ofReal t.1 < L
      · exact hleftLive t.2.1 ht
      · have hdead : L ≤ ENNReal.ofReal t.1 := le_of_not_gt ht
        by_cases hstrict : L < ENNReal.ofReal t.1
        · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds ((ENNReal.continuous_ofReal.tendsto t.1).eventually
              (Ioi_mem_nhds hstrict))] with s _ hs
          exact (absorbedExponentialTimeChange_eq_zero hs.le).symm
        · have heq : ENNReal.ofReal t.1 = L := le_antisymm (le_of_not_gt hstrict) hdead
          have htpos : 0 < t.1 := by
            have hLpos : 0 < L := exponentialClockLifetime_pos hloc
            rw [← heq] at hLpos
            exact ENNReal.ofReal_pos.mp hLpos
          have hInv : Tendsto (fun s : ℝ => exponentialClockInverse γ x.1 s)
              (𝓝[<] t.1) (𝓝 ⊤) := by
            apply ENNReal.tendsto_nhds_top_iff_nnreal.mpr
            intro u
            have hu : exponentialClock γ x.1 u < t.1 := by
              have hnext : exponentialClock γ x.1 u < exponentialClock γ x.1 (u + 1) :=
                strictMono_exponentialClock hloc (by simp)
              have hle : exponentialClock γ x.1 (u + 1) ≤ t.1 := by
                have hsup : ENNReal.ofReal (exponentialClock γ x.1 (u + 1)) ≤ L := by
                  exact le_iSup
                    (fun u : ℝ≥0 => ENNReal.ofReal (exponentialClock γ x.1 u)) (u + 1)
                rw [← heq] at hsup
                exact (ENNReal.ofReal_le_ofReal_iff t.2.1).mp hsup
              exact hnext.trans_le hle
            obtain ⟨r, hur, hrt⟩ := exists_between hu
            filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
              (Ioi_mem_nhds hrt)] with s _ hrs
            exact (coe_lt_exponentialClockInverse_iff hloc u s).mpr (hur.trans hrs)
          have hfinEv : ∀ᶠ s : ℝ in 𝓝[<] t.1,
              exponentialClockInverse γ x.1 s ≠ ⊤ := by
            filter_upwards [self_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htpos)] with s hst hs0
            apply exponentialClockInverse_ne_top
            change ENNReal.ofReal s < L
            rw [← heq]
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le).mpr hst
          have hInvNN : Tendsto (fun s : ℝ => (exponentialClockInverse γ x.1 s).toNNReal)
              (𝓝[<] t.1) atTop := by
            rw [← ENNReal.tendsto_coe_nhds_top]
            apply hInv.congr'
            filter_upwards [hfinEv] with s hs
            exact (ENNReal.coe_toNNReal hs).symm
          have hxzero := Real.tendsto_exp_atBot.comp (hdecay.comp hInvNN)
          refine ⟨0, hxzero.congr' ?_⟩
          filter_upwards [hfinEv, self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htpos)] with s _ hst hs0
          have hsL : ENNReal.ofReal s < L := by
            rw [← heq]
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le).mpr hst
          exact (absorbedExponentialTimeChange_eq_exp hsL).symm
    obtain ⟨l, hl⟩ := hraw
    exact ⟨l, hl.comp (mapLT t)⟩

theorem measurable_path_of_eval {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (f : Ω → D H ℝ) (hf : ∀ t : Set.Icc (0 : ℝ) H, Measurable (fun ω => f ω t)) :
    Measurable f := by
  by_cases hH : 0 ≤ H
  · rw [measurable_iff_comap_le]
    change MeasurableSpace.comap f (inferInstance : MeasurableSpace (D H ℝ)) ≤ _
    rw [BGW.Skorokhod.measurableSpace_eq_iSup_comap_eval (T := H) (E := ℝ)
      (S := Set.univ) dense_univ hH (by simp)]
    simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
      Function.comp_def]
    intro t _
    exact (hf t).comap_le
  · let _ : Subsingleton (D H ℝ) :=
      ⟨fun _ _ => by
        ext t
        exact (hH (t.2.1.trans t.2.2)).elim⟩
    exact measurable_of_subsingleton_codomain f

theorem hittingAfter_shift_of_notMem {Ω : Type*} (X : ℕ → Ω → ℕ)
    (s : Set ℕ) (k : ℕ) (ω : Ω) (hbefore : ∀ l < k, X l ω ∉ s) :
    hittingAfter X s 0 ω =
      hittingAfter (fun n ω => X (k + n) ω) s 0 ω + (k : WithTop ℕ) := by
  classical
  by_cases hs : hittingAfter (fun n ω => X (k + n) ω) s 0 ω = ⊤
  · have htop : hittingAfter X s 0 ω = ⊤ := by
      rw [hittingAfter_eq_top_iff]
      intro l _ hl
      by_cases hkl : k ≤ l
      · have hnot := hittingAfter_eq_top_iff.mp hs (l - k) (Nat.zero_le _)
        apply hnot
        convert hl using 2
        omega
      · exact hbefore l (lt_of_not_ge hkl) hl
    rw [hs, htop]
    simp
  · obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hs
    rw [← hq]
    apply le_antisymm
    · have hqmem : X (k + q) ω ∈ s := by
        have hmem := hittingAfter_mem_set_of_ne_top hs
        rw [← hq] at hmem
        exact hmem
      have hle := hittingAfter_le_of_mem (u := X) (i := k + q) (Nat.zero_le _) hqmem
      calc
        hittingAfter X s 0 ω ≤ ((k + q : ℕ) : WithTop ℕ) := hle
        _ = (q : WithTop ℕ) + (k : WithTop ℕ) := by
          norm_cast
          omega
    · by_cases htop : hittingAfter X s 0 ω = ⊤
      · simp [htop]
      · obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.mp htop
        rw [← hl]
        have hlmem : X l ω ∈ s := by
          have hmem := hittingAfter_mem_set_of_ne_top htop
          rw [← hl] at hmem
          exact hmem
        have hkl : k ≤ l := by
          by_contra h
          exact hbefore l (lt_of_not_ge h) hlmem
        have hqle : q ≤ l - k := by
          have hshift : X (k + (l - k)) ω ∈ s := by
            convert hlmem using 2
            omega
          have hle := hittingAfter_le_of_mem (u := fun n ω => X (k + n) ω)
            (Nat.zero_le (l - k)) hshift
          rw [← hq] at hle
          exact WithTop.coe_le_coe.mp hle
        calc
          (q : WithTop ℕ) + (k : WithTop ℕ) = ((q + k : ℕ) : WithTop ℕ) :=
            (WithTop.coe_add q k).symm
          _ ≤ (l : WithTop ℕ) :=
            WithTop.coe_le_coe.mpr (Nat.add_le_of_le_sub hkl hqle)

theorem abs_integral_map_sub_le_of_dist {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : ProbabilityMeasure Ω) (F G : Ω → E) (hF : Measurable F) (hG : Measurable G)
    (φ : E →ᵇ ℝ) (L : ℝ≥0) (hL : LipschitzWith L φ) {δ : ℝ} (hδ : 0 < δ) :
    |(∫ t, φ t ∂(μ.map F)) - ∫ t, φ t ∂(μ.map G)| ≤
      (L : ℝ) * δ + 2 * ‖φ‖ * (μ : Measure Ω).real {ω | δ < dist (F ω) (G ω)} := by
  let A := {ω | δ < dist (F ω) (G ω)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (hF.dist hG)
  have hIF : Integrable (fun ω => φ (F ω)) (μ : Measure Ω) :=
    (φ.integrable (μ.map F)).comp_measurable hF
  have hIG : Integrable (fun ω => φ (G ω)) (μ : Measure Ω) :=
    (φ.integrable (μ.map G)).comp_measurable hG
  have hbound (ω : Ω) : ‖φ (F ω) - φ (G ω)‖ ≤ (L : ℝ) * δ + A.indicator
      (fun _ => 2 * ‖φ‖) ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      calc
        ‖φ (F ω) - φ (G ω)‖ ≤ ‖φ (F ω)‖ + ‖φ (G ω)‖ := norm_sub_le _ _
        _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (φ.norm_coe_le_norm _) (φ.norm_coe_le_norm _)
        _ = 2 * ‖φ‖ := by ring
        _ ≤ (L : ℝ) * δ + 2 * ‖φ‖ :=
          le_add_of_nonneg_left (mul_nonneg L.coe_nonneg hδ.le)
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hd : dist (F ω) (G ω) ≤ δ := le_of_not_gt hω
      simpa only [dist_eq_norm] using
        (hL.dist_le_mul (F ω) (G ω)).trans
          (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map hF.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_map hG.aemeasurable φ.continuous.aestronglyMeasurable,
    ← integral_sub hIF hIG, ← Real.norm_eq_abs]
  calc
    ‖∫ ω, φ (F ω) - φ (G ω) ∂(μ : Measure Ω)‖ ≤
        ∫ ω, ‖φ (F ω) - φ (G ω)‖ ∂(μ : Measure Ω) := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (L : ℝ) * δ + A.indicator (fun _ => 2 * ‖φ‖) ω ∂(μ : Measure Ω) := by
      apply integral_mono (hIF.sub hIG).norm
        ((integrable_const _).add ((integrable_const (2 * ‖φ‖)).indicator hA)) hbound
    _ = (L : ℝ) * δ + 2 * ‖φ‖ * (μ : Measure Ω).real A := by
      rw [integral_add (integrable_const _) ((integrable_const (2 * ‖φ‖)).indicator hA),
        integral_indicator_const (2 * ‖φ‖) hA]
      simp [smul_eq_mul, mul_comm]

open scoped ProbabilityTheory

local notation "Hist" n:max => (Finset.Iic n → ℕ)

local notation "NatState" => (fun _ : ℕ => ℕ)
local notation "history" => frestrictLe (π := NatState)
local notation "traj" => Kernel.traj (X := NatState)
local notation "partialTraj" => Kernel.partialTraj (X := NatState)

section Trajectory

variable {κ : (n : ℕ) → Kernel (Hist n) ℕ} [∀ n, IsMarkovKernel (κ n)]

/-- The trajectory law restricted by an event on its prefix. -/
theorem restrict_traj {a b : ℕ} (hab : a ≤ b) (x : Hist a)
    {A : Set (Hist b)} (hA : MeasurableSet A) :
    (traj κ a x).restrict (history b ⁻¹' A) =
      traj κ b ∘ₘ ((partialTraj κ a b x).restrict A) := by
  ext B hB
  have hprod := congrArg (fun μ : Measure (Hist b × (ℕ → ℕ)) => μ (A ×ˢ B))
    (Kernel.partialTraj_compProd_traj (X := NatState) (κ := κ) hab x)
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply (by fun_prop) (hA.prod hB)] at hprod
  rw [Measure.restrict_apply hB, Measure.bind_apply hB (Kernel.aemeasurable _)]
  rw [Set.inter_comm]
  exact hprod.symm

private theorem measure_traj_prefix_succ {P : Kernel ℕ ℕ}
    (hκ : ∀ n (u : Hist n), κ n u = P (u ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
    {a b : ℕ} (hab : a ≤ b) (x : Hist a) {A : Set (Hist b)} {j l : ℕ}
    (hA : MeasurableSet A) (hj : ∀ u ∈ A, u ⟨b, Finset.mem_Iic.mpr le_rfl⟩ = j) :
    traj κ a x ((history b ⁻¹' A) ∩ {ω | ω (b + 1) = l}) =
      traj κ a x (history b ⁻¹' A) * P j {l} := by
  have hmap := congrArg (fun μ : Measure (Hist b × ℕ) => μ (A ×ˢ {l}))
    (Kernel.partialTraj_compProd_eq_map_traj (X := NatState) (κ := κ) hab (x₀ := x))
  have hl : MeasurableSet ({l} : Set ℕ) := MeasurableSet.singleton _
  rw [Measure.compProd_apply_prod hA hl, Measure.map_apply (by fun_prop) (hA.prod hl)] at hmap
  have hconst : (∫⁻ u in A, κ b u {l} ∂partialTraj κ a b x) =
      ∫⁻ _u in A, P j {l} ∂partialTraj κ a b x := by
    apply setLIntegral_congr_fun hA
    intro u hu
    change κ b u {l} = P j {l}
    rw [hκ b u, hj u hu]
  rw [hconst, lintegral_const, Measure.restrict_apply_univ, mul_comm,
    ← Kernel.traj_map_frestrictLe_apply, Measure.map_apply (by fun_prop) hA] at hmap
  exact hmap.symm

/-- Shifting past a fixed prefix leaves the same homogeneous trajectory law started at its
last state. The proof compares atoms of every finite prefix. -/
theorem map_shift_traj {P : Kernel ℕ ℕ}
    (hκ : ∀ n (u : Hist n), κ n u = P (u ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
    (k : ℕ) (x : Hist k) (y : Hist 0)
    (hy : y ⟨0, by simp⟩ = x ⟨k, by simp⟩) :
    (traj κ k x).map (fun ω n => ω (k + n)) = traj κ 0 y := by
  let shift (d : ℕ) (ω : ℕ → ℕ) (n : ℕ) := ω (d + n)
  have hshift (d : ℕ) : Measurable (shift d) := Measurable.of_eval fun n =>
    measurable_pi_apply (d + n)
  let cut (d n : ℕ) (u : Hist (d + n)) : Hist n :=
    fun l => u ⟨d + l, Finset.mem_Iic.mpr (Nat.add_le_add_left (Finset.mem_Iic.mp l.2) d)⟩
  have hcut (d n : ℕ) : Measurable (cut d n) := measurable_of_countable _
  let event (d n : ℕ) (v : Hist n) := (history n ∘ shift d) ⁻¹' {v}
  have hevent (d n : ℕ) (v : Hist n) :
      event d n v = history (d + n) ⁻¹' (cut d n ⁻¹' {v}) := rfl
  have hrec {a d : ℕ} (had : a ≤ d) (u : Hist a) (n : ℕ) (v : Hist (n + 1)) :
      traj κ a u (event d (n + 1) v) =
        traj κ a u (event d n (frestrictLe₂ (π := NatState) (Nat.le_succ n) v)) *
          P (v ⟨n, by simp⟩) {v ⟨n + 1, by simp⟩} := by
    let w := frestrictLe₂ (π := NatState) (Nat.le_succ n) v
    have hsplit : event d (n + 1) v = event d n w ∩
        {ω | ω (d + n + 1) = v ⟨n + 1, by simp⟩} := by
      ext ω
      simp only [event, mem_preimage, mem_singleton_iff, Function.comp_apply, funext_iff,
        mem_inter_iff, mem_ofPred_eq, frestrictLe_apply, shift]
      constructor
      · intro h
        exact ⟨fun l => h ⟨l, Finset.mem_Iic.mpr
            ((Finset.mem_Iic.mp l.2).trans (Nat.le_succ n))⟩,
          by simpa only [Nat.add_assoc] using h ⟨n + 1, by simp⟩⟩
      · rintro ⟨h, hl⟩ ⟨l, hln⟩
        by_cases hle : l ≤ n
        · exact h ⟨l, Finset.mem_Iic.mpr hle⟩
        · have : l = n + 1 := by have := Finset.mem_Iic.mp hln; omega
          subst l
          simpa only [Nat.add_assoc] using hl
    rw [hsplit, hevent]
    refine measure_traj_prefix_succ hκ (had.trans (Nat.le_add_right _ _)) u
      (hcut _ _ (MeasurableSet.singleton _)) ?_
    intro z hz
    exact congrFun (show cut d n z = w from hz) ⟨n, by simp⟩
  have hbase (d : ℕ) (u : Hist d) (v : Hist 0) :
      traj κ d u (event d 0 v) = if u ⟨d, by simp⟩ = v ⟨0, by simp⟩ then 1 else 0 := by
    have hmap : (traj κ d u).map (history (d + 0)) = Measure.dirac u := by
      change (traj κ d u).map (history d) = _
      rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
    rw [hevent, ← Measure.map_apply (measurable_frestrictLe _) (hcut _ _ (.singleton _)),
      hmap, Measure.dirac_apply u (cut d 0 ⁻¹' {v})]
    have heq : cut d 0 u = v ↔ u ⟨d, by simp⟩ = v ⟨0, by simp⟩ := by
      constructor
      · exact fun h => congrFun h ⟨0, by simp⟩
      · intro h
        ext ⟨l, hl⟩
        have : l = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hl)
        subst l
        exact h
    simp [Set.indicator, heq]
  have hatom (n : ℕ) (v : Hist n) :
      traj κ k x (event k n v) = traj κ 0 y (event 0 n v) := by
    induction n with
    | zero => rw [hbase, hbase, hy]
    | succ n ih => rw [hrec le_rfl, hrec le_rfl, ih]
  let F := inducedFamily (X := NatState) (fun n => partialTraj κ 0 n y)
  have hF (I : Finset ℕ) : IsFiniteMeasure (F I) := by
    dsimp only [F, inducedFamily]
    infer_instance
  symm
  refine @IsProjectiveLimit.unique ℕ NatState _ F _ _ hF
    (Kernel.isProjectiveLimit_trajFun (X := NatState) (κ := κ) 0 y) ?_
  dsimp only [F]
  rw [MeasureTheory.isProjectiveLimit_nat_iff
    (Kernel.isProjectiveMeasureFamily_partialTraj (X := NatState) (κ := κ) y)]
  intro n
  rw [inducedFamily_Iic, ← Kernel.traj_map_frestrictLe_apply]
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_map (measurable_frestrictLe _) (hshift k),
    Measure.map_apply ((measurable_frestrictLe _).comp (hshift k)) (.singleton _),
    Measure.map_apply (measurable_frestrictLe _) (.singleton _)]
  have hzero : shift 0 = id := funext fun ω => funext fun l => by simp [shift]
  simpa only [event, hzero, Function.comp_id] using hatom n v

end Trajectory

local notation "ChainFiltration" => Filtration.piLE (X := fun _ : ℕ => ℕ)

theorem stronglyAdapted_chain :
    StronglyAdapted ChainFiltration (fun k (ω : ℕ → ℕ) => ω k) := by
  intro k
  apply Measurable.stronglyMeasurable
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply (X := fun _ : Finset.Iic k => ℕ) ⟨k, by simp⟩).comp
    (comap_measurable _)

theorem isStoppingTime_chain_hit {B : Set ℕ} :
    IsStoppingTime ChainFiltration (hittingAfter (fun k (ω : ℕ → ℕ) => ω k) B 0) :=
  stronglyAdapted_chain.adapted.isStoppingTime_hittingAfter MeasurableSet.of_discrete

private theorem chain_crossing_iff (K N : ℕ) (ω : ℕ → ℕ) :
    hittingAfter (fun k ω => ω k) (Ici N) 0 ω <
      hittingAfter (fun k ω => ω k) (Iic K) 0 ω ↔
      ∃ k : ℕ, N ≤ ω k ∧ (k : WithTop ℕ) <
        hittingAfter (fun k ω => ω k) (Iic K) 0 ω := by
  constructor
  · intro h
    have htop : hittingAfter (fun k ω => ω k) (Ici N) 0 ω ≠ ⊤ := (h.trans_le le_top).ne
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    have hm := hittingAfter_mem_set_of_ne_top htop
    rw [← hk] at hm h
    exact ⟨k, hm, h⟩
  · rintro ⟨k, hk, hlt⟩
    exact (hittingAfter_le_of_mem (Nat.zero_le k) hk).trans_lt hlt

/-- High-before-low crossing is a measurable event of the coordinate process. -/
theorem measurableSet_chain_crossing (K N : ℕ) :
    MeasurableSet {ω : ℕ → ℕ |
      hittingAfter (fun k ω => ω k) (Ici N) 0 ω <
        hittingAfter (fun k ω => ω k) (Iic K) 0 ω} := by
  have heq : {ω : ℕ → ℕ |
      hittingAfter (fun k ω => ω k) (Ici N) 0 ω <
        hittingAfter (fun k ω => ω k) (Iic K) 0 ω} =
      ⋃ k : ℕ, {ω | N ≤ ω k} ∩ {ω | (k : WithTop ℕ) <
        hittingAfter (fun k ω => ω k) (Iic K) 0 ω} := by
    ext ω
    simpa only [mem_ofPred_eq, mem_iUnion, mem_inter_iff] using chain_crossing_iff K N ω
  rw [heq]
  refine MeasurableSet.iUnion fun k => ((measurable_pi_apply k) measurableSet_Ici).inter ?_
  have hs := (ChainFiltration).le k _ ((isStoppingTime_chain_hit (B := Iic K)).measurableSet_le k)
  have hcomp : {ω : ℕ → ℕ | (k : WithTop ℕ) <
      hittingAfter (fun l ω => ω l) (Iic K) 0 ω} =
      {ω : ℕ → ℕ | hittingAfter (fun l ω => ω l) (Iic K) 0 ω ≤ (k : WithTop ℕ)}ᶜ :=
    by
      apply Set.ext
      intro ω
      let τ := hittingAfter (fun l (ω : ℕ → ℕ) => ω l) (Iic K) 0 ω
      change (k : WithTop ℕ) < τ ↔ ¬ τ ≤ (k : WithTop ℕ)
      exact ⟨not_le_of_gt, lt_of_not_ge⟩
  rw [hcomp]
  exact hs.compl

/-- A finite low entrance almost surely forces the high-crossing probabilities to vanish as the
high threshold tends to infinity. -/
theorem tendsto_chain_crossing_measureReal
    {μ : Measure (ℕ → ℕ)} [IsFiniteMeasure μ] {K : ℕ}
    (hlow : ∀ᵐ ω ∂μ, hittingAfter (fun k ω => ω k) (Iic K) 0 ω ≠ ⊤) :
    Tendsto (fun N : ℕ => μ.real {ω |
      hittingAfter (fun k ω => ω k) (Ici N) 0 ω <
        hittingAfter (fun k ω => ω k) (Iic K) 0 ω}) atTop (𝓝 0) := by
  let B (N : ℕ) := {ω : ℕ → ℕ | hittingAfter (fun k ω => ω k) (Ici N) 0 ω <
    hittingAfter (fun k ω => ω k) (Iic K) 0 ω}
  have hanti : Antitone B := by
    intro a b hab ω hω
    obtain ⟨k, hk, ht⟩ := (chain_crossing_iff K b ω).mp hω
    exact (chain_crossing_iff K a ω).mpr ⟨k, hab.trans hk, ht⟩
  have hnull : μ (⋂ N, B N) = 0 := by
    have hnever : ∀ᵐ ω ∂μ, ω ∉ ⋂ N, B N := by
      filter_upwards [hlow] with ω hω
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hω
      let N := (Finset.Iic k).sup ω + 1
      intro h
      obtain ⟨l, hl, hlt⟩ := (chain_crossing_iff K N ω).mp (mem_iInter.mp h N)
      rw [← hk] at hlt
      have hlk := WithTop.coe_lt_coe.mp hlt
      have hsup : ω l ≤ (Finset.Iic k).sup ω :=
        Finset.le_sup (f := ω) (Finset.mem_Iic.mpr hlk.le)
      exact (Nat.not_succ_le_self _) (hl.trans hsup)
    simpa only [not_not, ofPred_mem_eq] using (ae_iff.mp hnever)
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun N => (measurableSet_chain_crossing K N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at hlim
  simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim

/-- Disjoint entrance-time events contribute at most the common restart probability. -/
theorem measure_iUnion_le_of_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℕ → Set Ω} {p : ℝ≥0∞}
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hA : ∀ k, MeasurableSet (A k))
    (hmul : ∀ k, μ (B k) = μ (A k) * p) :
    μ (⋃ k, B k) ≤ p := by
  calc
    μ (⋃ k, B k) ≤ ∑' k, μ (B k) := measure_iUnion_le _
    _ = μ (⋃ k, A k) * p := by
      simp_rw [hmul]
      rw [ENNReal.tsum_mul_right, measure_iUnion hdisj hA]
    _ ≤ p := by simpa only [one_mul] using mul_le_mul_left prob_le_one p

end BGW.Probability.TimeChange.AbsorbedConvergenceAux
