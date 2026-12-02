/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Basic
public import BGW.Probability.RealWalk
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.BorelCantelli
import all BGW.Probability.Feller.UniformizationAuxKernel
import all BGW.Probability.Feller.UniformizationAuxSemigroup
import all BGW.Probability.Feller.UniformizationAuxClock
import all BGW.Probability.Feller.UniformizationAuxCylinderFold

/-!
# Uniformization of a bounded Feller jump generator

A Markov kernel `K` preserving `C₀(ℝ, ℝ)` and a nonnegative rate determine the bounded
generator `rate • (K - I)`. Its exponential semigroup has a path law obtained by sampling an
independent `K`-chain and unit-rate Poisson clocks, scaling physical time by the rate. The same
statement covers rate zero, where the generator vanishes and the path law is almost surely the
constant path at the initial state.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Feller

open BGW.Skorokhod
open UniformizationAux

/-- Preservation of continuous real functions vanishing at infinity by a real kernel. The
witness `g` is the pointwise unique `C₀` representative; bounded continuous tests are integrable
against every Markov row. -/
def KernelPreservesC0 (K : Kernel ℝ ℝ) : Prop :=
  ∀ f : C₀(ℝ, ℝ), ∃ g : C₀(ℝ, ℝ), ∀ x, g x = ∫ y, f y ∂K x

/-- The trajectory law of the time-independent chain with kernel `K`, started at `x`. -/
noncomputable def uniformizedChainLaw (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (x : ℝ) : Measure (ℕ → ℝ) :=
  Kernel.trajMeasure (Measure.dirac x) (fun n =>
    K.comap (fun u : Π _i : Finset.Iic n, ℝ => u ⟨n, by simp⟩)
      (measurable_pi_apply _))

/-- The canonical `K`-chain law is a probability measure. -/
theorem isProbabilityMeasure_uniformizedChainLaw
    (K : Kernel ℝ ℝ) [IsMarkovKernel K] (x : ℝ) :
    IsProbabilityMeasure (uniformizedChainLaw K x) := by
  unfold uniformizedChainLaw
  infer_instance

/-- The initial coordinate of the canonical `K`-chain has the prescribed Dirac law. -/
theorem uniformizedChainLaw_map_zero (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (x : ℝ) :
    (uniformizedChainLaw K x).map (fun z => z 0) = Measure.dirac x := by
  let κ := fun n : ℕ => K.comap (fun u : Π _i : Finset.Iic n, ℝ => u ⟨n, by simp⟩)
    (measurable_pi_apply _)
  have hrestrict := Kernel.traj_map_frestrictLe_apply (X := fun _ : ℕ => ℝ) (κ := κ) 0 0
    (fun _ : Finset.Iic (0 : ℕ) => x)
  rw [Kernel.partialTraj_self, Kernel.id_apply] at hrestrict
  have heval : Measure.map (fun z : ℕ → ℝ => z 0)
      (Kernel.traj κ 0 (fun _ : Finset.Iic (0 : ℕ) => x)) = Measure.dirac x := by
    rw [show (fun z : ℕ → ℝ => z 0) =
      (fun u : Π _i : Finset.Iic 0, ℝ => u ⟨0, by simp⟩) ∘
        Preorder.frestrictLe 0 by rfl]
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hrestrict, Measure.map_dirac]
  unfold uniformizedChainLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (by fun_prop)]
  simp only [Measure.map_dirac]
  rw [Measure.dirac_bind (Kernel.measurable _), Kernel.map_apply]
  change Measure.map (fun z : ℕ → ℝ => z 0)
    (Kernel.traj κ 0 (fun _ : Finset.Iic (0 : ℕ) => x)) = Measure.dirac x
  exact heval
  all_goals fun_prop

/-- Independent unit-exponential holding clocks. -/
noncomputable def uniformizedClockLaw : Measure (ℕ → ℝ) :=
  (RealWalk.iidLaw
    ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ : Measure (ℕ → ℝ))

/-- The unit-exponential clock law is a probability measure. -/
theorem isProbabilityMeasure_uniformizedClockLaw :
    IsProbabilityMeasure uniformizedClockLaw := by
  unfold uniformizedClockLaw
  infer_instance

/-- The accumulated unit-rate holding time before jump `k`, obtained by clipping each clock gap
to its nonnegative part. -/
noncomputable def uniformizedJumpTime (clock : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (RealWalk.partialSum (fun i => max 0 (clock i)) k)

private theorem monotone_uniformizedJumpTime (clock : ℕ → ℝ) :
    Monotone (uniformizedJumpTime clock) := by
  apply monotone_nat_of_le_succ
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [RealWalk.partialSum, RealWalk.partialSum, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (le_max_left _ _)

/-- The unregularized chain value at any real time, with negative scaled times clipped and the
`chain 0` fallback used when no index witness exists. -/
noncomputable def uniformizedRawValue (chain clock : ℕ → ℝ) (rate : ℝ≥0)
    (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ k, ENNReal.ofReal ((rate : ℝ) * t) <
    uniformizedJumpTime clock (k + 1) then chain (Nat.find h) else chain 0

/-- On a clock interval including its lower endpoint and with strict upper inequality, the raw
value is the indexed chain state; at a jump time this selects the new chain state. -/
theorem uniformizedRawValue_eq_chain
    (chain clock : ℕ → ℝ) (rate : ℝ≥0) (t : ℝ) (k : ℕ)
    (hlower : uniformizedJumpTime clock k ≤
      ENNReal.ofReal ((rate : ℝ) * t))
    (hupper : ENNReal.ofReal ((rate : ℝ) * t) <
      uniformizedJumpTime clock (k + 1)) :
    uniformizedRawValue chain clock rate t = chain k := by
  classical
  unfold uniformizedRawValue
  let h : ∃ k, ENNReal.ofReal ((rate : ℝ) * t) <
    uniformizedJumpTime clock (k + 1) := ⟨k, hupper⟩
  rw [dite_eq_left h]
  congr 1
  apply le_antisymm (Nat.find_le hupper)
  by_contra hnot
  have hlt : Nat.find h < k := Nat.lt_of_not_ge hnot
  have hstep : Nat.find h + 1 ≤ k := hlt
  have hle := monotone_uniformizedJumpTime clock hstep
  have hspec : ENNReal.ofReal ((rate : ℝ) * t) <
      uniformizedJumpTime clock (Nat.find h + 1) := Nat.find_spec h
  exact (not_lt_of_ge (hle.trans hlower)) hspec

/-- Strictly positive clock gaps with unbounded accumulated unit-rate holding times. -/
private def uniformizedGoodClock (clock : ℕ → ℝ) : Prop :=
  (∀ i, 0 < clock i) ∧
    ∀ M : ℕ, ∃ k, (M : ℝ≥0∞) < uniformizedJumpTime clock k


private theorem uniformizedJumpTime_zero (clock : ℕ → ℝ) :
    uniformizedJumpTime clock 0 = 0 := by
  simp [uniformizedJumpTime, RealWalk.partialSum]

private theorem uniformizedJumpTime_lt_succ {clock : ℕ → ℝ}
    (hpos : ∀ i, 0 < clock i) (k : ℕ) :
    uniformizedJumpTime clock k < uniformizedJumpTime clock (k + 1) := by
  have hsum : 0 ≤ RealWalk.partialSum (fun i => max 0 (clock i)) k := by
    apply Finset.sum_nonneg
    intro i hi
    exact le_max_left _ _
  rw [uniformizedJumpTime, uniformizedJumpTime, RealWalk.partialSum,
    RealWalk.partialSum, Finset.sum_range_succ, max_eq_right (hpos k).le]
  apply ENNReal.ofReal_lt_ofReal_iff'.2
  change (∑ i ∈ Finset.range k, max 0 (clock i)) <
      (∑ i ∈ Finset.range k, max 0 (clock i)) + clock k ∧
    0 < (∑ i ∈ Finset.range k, max 0 (clock i)) + clock k
  change 0 ≤ RealWalk.partialSum (fun i => max 0 (clock i)) k at hsum
  rw [show (∑ i ∈ Finset.range k, max 0 (clock i)) =
    RealWalk.partialSum (fun i => max 0 (clock i)) k by rfl]
  constructor <;> linarith [hpos k]

private theorem exists_uniformizedRawIndex (clock : ℕ → ℝ)
    (hclock : uniformizedGoodClock clock) (rate : ℝ≥0) (t : ℝ) :
    ∃ k, ENNReal.ofReal ((rate : ℝ) * t) < uniformizedJumpTime clock (k + 1) := by
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.ofReal_ne_top :
    ENNReal.ofReal ((rate : ℝ) * t) ≠ ∞)
  obtain ⟨k, hk⟩ := hclock.2 M
  exact ⟨k, hM.trans (hk.trans_le
    (monotone_uniformizedJumpTime clock (Nat.le_succ k)))⟩

private theorem uniformizedJumpTime_find_le
    {clock : ℕ → ℝ} {rate : ℝ≥0} {t : ℝ}
    (h : ∃ k, ENNReal.ofReal ((rate : ℝ) * t) <
      uniformizedJumpTime clock (k + 1)) :
    uniformizedJumpTime clock (Nat.find h) ≤ ENNReal.ofReal ((rate : ℝ) * t) := by
  cases hn : Nat.find h with
  | zero => simp [uniformizedJumpTime_zero]
  | succ k =>
      apply le_of_not_gt
      have hm := Nat.find_min h (m := k) (by omega)
      simpa only [hn] using hm

private theorem uniformizedRawValue_find (chain : ℕ → ℝ)
    {clock : ℕ → ℝ} {rate : ℝ≥0} {t : ℝ}
    (h : ∃ k, ENNReal.ofReal ((rate : ℝ) * t) <
      uniformizedJumpTime clock (k + 1)) :
    uniformizedRawValue chain clock rate t = chain (Nat.find h) := by
  classical
  unfold uniformizedRawValue
  rw [dite_eq_left h]

/-- On a good clock, every raw clocked-chain path is càdlàg on every bounded horizon. -/
private theorem isCadlag_uniformizedRawValue
    (T : ℝ≥0) (chain clock : ℕ → ℝ) (rate : ℝ≥0)
    (hclock : uniformizedGoodClock clock) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) (T : ℝ) =>
      uniformizedRawValue chain clock rate t.1) := by
  classical
  let τ : Set.Icc (0 : ℝ) (T : ℝ) → ℝ≥0∞ := fun s =>
    ENNReal.ofReal ((rate : ℝ) * (s : ℝ))
  have hτ : Continuous τ := by
    exact ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)
  have hright (t : Set.Icc (0 : ℝ) (T : ℝ)) :
      ContinuousWithinAt (fun s : Set.Icc (0 : ℝ) (T : ℝ) =>
        uniformizedRawValue chain clock rate s.1) (Set.Ioi t) t := by
    let h := exists_uniformizedRawIndex clock hclock rate t.1
    let n := Nat.find h
    have hupper : τ t < uniformizedJumpTime clock (n + 1) := Nat.find_spec h
    have hlower : uniformizedJumpTime clock n ≤ τ t := uniformizedJumpTime_find_le h
    have hevent : ∀ᶠ s in 𝓝[>] t,
        uniformizedRawValue chain clock rate s.1 = chain n := by
      have hu : ∀ᶠ s in 𝓝[>] t, τ s < uniformizedJumpTime clock (n + 1) :=
      (hτ.continuousAt.eventually (gt_mem_nhds hupper)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hu, self_mem_nhdsWithin] with s hus hts
      apply uniformizedRawValue_eq_chain
      · exact hlower.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (le_of_lt hts) rate.coe_nonneg))
      · exact hus
    have ht : uniformizedRawValue chain clock rate t.1 = chain n :=
      uniformizedRawValue_find chain h
    change Tendsto (fun s : Set.Icc (0 : ℝ) (T : ℝ) =>
      uniformizedRawValue chain clock rate s.1) (𝓝[>] t)
        (𝓝 (uniformizedRawValue chain clock rate t.1))
    rw [ht]
    exact Tendsto.congr' (hevent.mono fun s hs => hs.symm) tendsto_const_nhds
  by_cases hrate : rate = 0
  · subst rate
    have heq : (fun t : Set.Icc (0 : ℝ) (T : ℝ) =>
        uniformizedRawValue chain clock 0 t.1) = fun _ => chain 0 := by
      funext t
      apply uniformizedRawValue_eq_chain _ _ _ _ 0
      · simp [uniformizedJumpTime_zero]
      · simpa [uniformizedJumpTime_zero] using uniformizedJumpTime_lt_succ hclock.1 0
    rw [heq]
    exact IsCadlag.const
  · have hratepos : 0 < (rate : ℝ) := lt_of_le_of_ne rate.coe_nonneg
      (Ne.symm (NNReal.coe_ne_zero.mpr hrate))
    refine ⟨hright, fun t => ?_⟩
    let h := exists_uniformizedRawIndex clock hclock rate t.1
    let n := Nat.find h
    have hupper : τ t < uniformizedJumpTime clock (n + 1) := Nat.find_spec h
    have hlower : uniformizedJumpTime clock n ≤ τ t := uniformizedJumpTime_find_le h
    cases hn : n with
    | zero =>
        refine ⟨chain 0, ?_⟩
        have hu : ∀ᶠ s in 𝓝[<] t, τ s < uniformizedJumpTime clock 1 := by
          simpa [hn] using (hτ.continuousAt.eventually (gt_mem_nhds hupper)).filter_mono
            (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)
        have hevent : ∀ᶠ s in 𝓝[<] t,
            uniformizedRawValue chain clock rate s.1 = chain 0 := by
          filter_upwards [hu] with s hus
          exact uniformizedRawValue_eq_chain _ _ _ _ 0
            (by simp [uniformizedJumpTime_zero]) hus
        exact Tendsto.congr' (hevent.mono fun s hs => hs.symm) tendsto_const_nhds
    | succ k =>
        have hkn : n = k + 1 := hn
        rw [hkn] at hlower hupper
        have hprev := uniformizedJumpTime_lt_succ hclock.1 k
        by_cases heq : uniformizedJumpTime clock (k + 1) = τ t
        · refine ⟨chain k, ?_⟩
          have hl : ∀ᶠ s in 𝓝[<] t, uniformizedJumpTime clock k ≤ τ s := by
            have hev : ∀ᶠ s in 𝓝[<] t, uniformizedJumpTime clock k < τ s :=
              (hτ.continuousAt.eventually
                (lt_mem_nhds (hprev.trans_le hlower))).filter_mono
                (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)
            exact hev.mono fun s hs => hs.le
          have hu : ∀ᶠ s in 𝓝[<] t, τ s < uniformizedJumpTime clock (k + 1) := by
            filter_upwards [self_mem_nhdsWithin] with s hst
            have hstau : τ s < τ t := by
              apply ENNReal.ofReal_lt_ofReal_iff'.2
              have hst' : (s : ℝ) < (t : ℝ) := hst
              have hmul : (rate : ℝ) * (s : ℝ) < (rate : ℝ) * (t : ℝ) :=
                mul_lt_mul_of_pos_left hst' hratepos
              refine ⟨hmul, ?_⟩
              apply ENNReal.ofReal_pos.mp
              change 0 < τ t
              rw [← heq]
              exact lt_of_le_of_lt (by simp) hprev
            exact hstau.trans_eq heq.symm
          have hevent : ∀ᶠ s in 𝓝[<] t,
              uniformizedRawValue chain clock rate s.1 = chain k := by
            filter_upwards [hl, hu] with s hsl hsu
            exact uniformizedRawValue_eq_chain _ _ _ _ k hsl hsu
          exact Tendsto.congr' (hevent.mono fun s hs => hs.symm) tendsto_const_nhds
        · refine ⟨chain (k + 1), ?_⟩
          have hstrict : uniformizedJumpTime clock (k + 1) < τ t :=
            lt_of_le_of_ne hlower heq
          have hl : ∀ᶠ s in 𝓝[<] t, uniformizedJumpTime clock (k + 1) ≤ τ s := by
            have hev : ∀ᶠ s in 𝓝[<] t, uniformizedJumpTime clock (k + 1) < τ s :=
              (hτ.continuousAt.eventually (lt_mem_nhds hstrict)).filter_mono
                (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)
            exact hev.mono fun s hs => hs.le
          have hu : ∀ᶠ s in 𝓝[<] t, τ s < uniformizedJumpTime clock (k + 1 + 1) :=
            (hτ.continuousAt.eventually (gt_mem_nhds hupper)).filter_mono
              (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t)
          have hevent : ∀ᶠ s in 𝓝[<] t,
              uniformizedRawValue chain clock rate s.1 = chain (k + 1) := by
            filter_upwards [hl, hu] with s hsl hsu
            exact uniformizedRawValue_eq_chain _ _ _ _ (k + 1) hsl hsu
          exact Tendsto.congr' (hevent.mono fun s hs => hs.symm) tendsto_const_nhds

/-- A regular càdlàg clocked-chain path. A good clock has strictly positive gaps and unbounded
accumulated jump times. If either condition fails, the path is constant at `chain 0`. -/
@[no_expose]
noncomputable def uniformizedPath (T : ℝ≥0) (chain clock : ℕ → ℝ) (rate : ℝ≥0) :
    D (T : ℝ) ℝ := by
  classical
  exact if h : uniformizedGoodClock clock then
      ⟨fun t => uniformizedRawValue chain clock rate t.1,
        isCadlag_uniformizedRawValue T chain clock rate h⟩
    else ⟨fun _ => chain 0, IsCadlag.const⟩

/-- With strictly positive gaps and unbounded accumulated times, the regularized path agrees
pointwise with the raw clocked-chain value, without exposing the private regularity guard. -/
theorem uniformizedPath_eval_of_pos_of_unbounded
    (T : ℝ≥0) (chain clock : ℕ → ℝ) (rate : ℝ≥0)
    (hpos : ∀ i, 0 < clock i)
    (hunbounded : ∀ M : ℕ, ∃ k, (M : ℝ≥0∞) < uniformizedJumpTime clock k)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    uniformizedPath T chain clock rate t = uniformizedRawValue chain clock rate t.1 := by
  classical
  unfold uniformizedPath
  rw [dite_eq_left ⟨hpos, hunbounded⟩]
  rfl


private theorem measurable_uniformizedJumpTime (k : ℕ) :
    Measurable (fun clock => uniformizedJumpTime clock k) := by
  apply Measurable.ennreal_ofReal
  exact (RealWalk.measurable_partialSum k).comp
    (Measurable.of_eval fun i => measurable_const.max (measurable_pi_apply i))

private theorem ae_clock_pos : ∀ᵐ clock ∂uniformizedClockLaw, ∀ i, 0 < clock i := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  rw [show {clock : ℕ → ℝ | ¬0 < clock i} =
    (fun clock => clock i) ⁻¹' Set.Iic 0 by ext clock; simp]
  rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic]
  change Measure.map (fun clock : ℕ → ℝ => clock i) (RealWalk.iidLaw ν : Measure _) _ = 0
  rw [RealWalk.map_coord]
  change expMeasure 1 (Set.Iic 0) = 0
  rw [← ofReal_cdf, cdf_expMeasure_eq one_pos]
  norm_num

private theorem uniformizedJumpTime_add_one_lt_succ {clock : ℕ → ℝ} {k : ℕ}
    (hk : 1 < clock k) :
    uniformizedJumpTime clock k + 1 < uniformizedJumpTime clock (k + 1) := by
  have hsum : 0 ≤ RealWalk.partialSum (fun i => max 0 (clock i)) k := by
    apply Finset.sum_nonneg
    intro i hi
    exact le_max_left _ _
  rw [uniformizedJumpTime, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hsum (by norm_num)]
  rw [uniformizedJumpTime, RealWalk.partialSum,
    RealWalk.partialSum, Finset.sum_range_succ,
    max_eq_right (le_trans (by norm_num) hk.le)]
  apply ENNReal.ofReal_lt_ofReal_iff'.2
  change (∑ i ∈ Finset.range k, max 0 (clock i)) + 1 <
      (∑ i ∈ Finset.range k, max 0 (clock i)) + clock k ∧
    0 < (∑ i ∈ Finset.range k, max 0 (clock i)) + clock k
  constructor
  · exact add_lt_add_right hk _
  · change 0 < RealWalk.partialSum (fun i => max 0 (clock i)) k + clock k
    linarith

private theorem ae_clock_unbounded : ∀ᵐ clock ∂uniformizedClockLaw,
    ∀ M : ℕ, ∃ k, (M : ℝ≥0∞) < uniformizedJumpTime clock k := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  let s : ℕ → Set (ℕ → ℝ) := fun n => {clock | 1 < clock n}
  have hsm (n : ℕ) : MeasurableSet (s n) := measurableSet_lt measurable_const
    (measurable_pi_apply n)
  have hs : iIndepSet s uniformizedClockLaw := by
    rw [iIndepSet_iff_iIndepSets_singleton hsm]
    intro u f hf
    have h := (RealWalk.iIndepFun_coord ν).iIndep.meas_biInter (S := u) (s := f) (by
      intro i hi
      have hfi : f i = s i := Set.mem_singleton_iff.mp (hf i hi)
      rw [hfi]
      change MeasurableSet[MeasurableSpace.comap (fun clock : ℕ → ℝ => clock i) inferInstance]
        ((fun clock : ℕ → ℝ => clock i) ⁻¹' Set.Ioi 1)
      exact ⟨Set.Ioi 1, measurableSet_Ioi, rfl⟩)
    simpa only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure,
      uniformizedClockLaw, ν] using h
  have hcoord (n : ℕ) : uniformizedClockLaw (s n) = expMeasure 1 (Set.Ioi 1) := by
    change (RealWalk.iidLaw ν : Measure (ℕ → ℝ)) (s n) = _
    change (RealWalk.iidLaw ν : Measure (ℕ → ℝ))
      ((fun clock => clock n) ⁻¹' Set.Ioi 1) = _
    rw [← Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi, RealWalk.map_coord]
    rfl
  have hIic : expMeasure 1 (Set.Iic 1) =
      ENNReal.ofReal (1 - Real.exp (-1)) := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [← ofReal_cdf, cdf_expMeasure_eq one_pos]
    norm_num
  have hpos : 0 < expMeasure 1 (Set.Ioi 1) := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [show Set.Ioi (1 : ℝ) = (Set.Iic 1)ᶜ by ext; simp]
    rw [measure_compl measurableSet_Iic (measure_ne_top _ _), hIic, measure_univ]
    apply tsub_pos_of_lt
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hexp := Real.exp_pos (-1 : ℝ)
    linarith
  have htop : ∑' n, uniformizedClockLaw (s n) = ∞ := by
    simp_rw [hcoord]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  have hlim := measure_limsup_eq_one hsm hs htop
  have hcomp := measure_compl (μ := uniformizedClockLaw)
    (MeasurableSet.measurableSet_limsup hsm) (measure_ne_top _ _)
  rw [hlim, measure_univ] at hcomp
  have hae : ∀ᵐ clock ∂uniformizedClockLaw, clock ∈ Filter.limsup s atTop := by
    apply ae_iff.2
    change uniformizedClockLaw (Filter.limsup s atTop)ᶜ = 0
    simpa only [tsub_self] using hcomp
  filter_upwards [hae] with clock hclock
  rw [mem_limsup_iff_frequently_mem] at hclock
  intro M
  induction M with
  | zero =>
      obtain ⟨n, hn, hcn⟩ := frequently_atTop.1 hclock 0
      refine ⟨n + 1, ?_⟩
      have hgt := uniformizedJumpTime_add_one_lt_succ hcn
      exact lt_of_le_of_lt (by simp) hgt
  | succ M ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨n, hkn, hcn⟩ := frequently_atTop.1 hclock k
      refine ⟨n + 1, ?_⟩
      have hgt := uniformizedJumpTime_add_one_lt_succ hcn
      have hle := monotone_uniformizedJumpTime clock hkn
      have hnext : (M : ℝ≥0∞) + 1 < uniformizedJumpTime clock n + 1 :=
        (ENNReal.add_lt_add_iff_right ENNReal.one_ne_top).2 (hk.trans_le hle)
      simpa only [Nat.cast_add, Nat.cast_one] using hnext.trans hgt

private theorem ae_goodClock : ∀ᵐ clock ∂uniformizedClockLaw, uniformizedGoodClock clock := by
  filter_upwards [ae_clock_pos, ae_clock_unbounded] with clock hpos hunbounded
  exact ⟨hpos, hunbounded⟩

private theorem measurableSet_goodClock :
    MeasurableSet {clock : ℕ → ℝ | uniformizedGoodClock clock} := by
  apply MeasurableSet.inter
  · have hm : MeasurableSet (⋂ i : ℕ, {clock : ℕ → ℝ | 0 < clock i}) :=
      MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    have heq : {clock : ℕ → ℝ | ∀ i, 0 < clock i} =
        ⋂ i : ℕ, {clock : ℕ → ℝ | 0 < clock i} := by
      ext clock
      simp
    rw [← heq] at hm
    exact hm
  · have hm : MeasurableSet (⋂ M : ℕ, ⋃ k : ℕ,
        {clock : ℕ → ℝ | (M : ℝ≥0∞) < uniformizedJumpTime clock k}) :=
      MeasurableSet.iInter fun M => MeasurableSet.iUnion fun k =>
        measurableSet_lt measurable_const (measurable_uniformizedJumpTime k)
    have heq : {clock : ℕ → ℝ | ∀ M : ℕ, ∃ k,
        (M : ℝ≥0∞) < uniformizedJumpTime clock k} = ⋂ M : ℕ, ⋃ k : ℕ,
        {clock : ℕ → ℝ | (M : ℝ≥0∞) < uniformizedJumpTime clock k} := by
      ext clock
      simp
    rw [← heq] at hm
    exact hm

private theorem measurable_uniformizedRawValue_eval (rate : ℝ≥0) (t : ℝ) :
    Measurable (fun w : (ℕ → ℝ) × (ℕ → ℝ) => uniformizedRawValue w.1 w.2 rate t) := by
  classical
  let P : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → Prop := fun k w =>
    (¬∃ k, ENNReal.ofReal ((rate : ℝ) * t) < uniformizedJumpTime w.2 (k + 1)) ∨
      ENNReal.ofReal ((rate : ℝ) * t) < uniformizedJumpTime w.2 (k + 1)
  have hP (w : (ℕ → ℝ) × (ℕ → ℝ)) : ∃ k, P k w := by
    by_cases h : ∃ k, ENNReal.ofReal ((rate : ℝ) * t) < uniformizedJumpTime w.2 (k + 1)
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, Or.inr hk⟩
    · exact ⟨0, Or.inl h⟩
  have hPm (k : ℕ) : MeasurableSet {w | P k w} := by
    apply MeasurableSet.union
    · apply MeasurableSet.compl
      have hm : MeasurableSet (⋃ k : ℕ, {w : (ℕ → ℝ) × (ℕ → ℝ) |
          ENNReal.ofReal ((rate : ℝ) * t) < uniformizedJumpTime w.2 (k + 1)}) :=
        MeasurableSet.iUnion fun k => measurableSet_lt measurable_const
          ((measurable_uniformizedJumpTime (k + 1)).comp measurable_snd)
      have heq : {w : (ℕ → ℝ) × (ℕ → ℝ) | ∃ k,
          ENNReal.ofReal ((rate : ℝ) * t) < uniformizedJumpTime w.2 (k + 1)} =
        ⋃ k : ℕ, {w : (ℕ → ℝ) × (ℕ → ℝ) |
          ENNReal.ofReal ((rate : ℝ) * t) < uniformizedJumpTime w.2 (k + 1)} := by
        ext w
        simp
      rw [← heq] at hm
      exact hm
    · exact measurableSet_lt measurable_const
        ((measurable_uniformizedJumpTime (k + 1)).comp measurable_snd)
  have hm := Measurable.find (f := fun k (w : (ℕ → ℝ) × (ℕ → ℝ)) => w.1 k)
    (p := P) (fun k => (measurable_pi_apply k).comp measurable_fst) hPm hP
  convert hm using 1
  funext w
  by_cases h : ∃ k, ENNReal.ofReal ((rate : ℝ) * t) < uniformizedJumpTime w.2 (k + 1)
  · have heq : Nat.find (hP w) = Nat.find h := Nat.find_congr' (by
      intro k
      simp only [P, h, not_true_eq_false, false_or])
    change uniformizedRawValue w.1 w.2 rate t = w.1 (Nat.find (hP w))
    unfold uniformizedRawValue
    rw [dite_eq_left h, heq]
  · have hz : Nat.find (hP w) = 0 := (Nat.find_eq_zero _).2 (Or.inl h)
    change uniformizedRawValue w.1 w.2 rate t = w.1 (Nat.find (hP w))
    unfold uniformizedRawValue
    rw [dite_eq_right h, hz]

private theorem measurable_uniformizedPath_eval (T rate : ℝ≥0)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    Measurable (fun w : (ℕ → ℝ) × (ℕ → ℝ) => uniformizedPath T w.1 w.2 rate t) := by
  classical
  have heq : (fun w : (ℕ → ℝ) × (ℕ → ℝ) => uniformizedPath T w.1 w.2 rate t) =
      fun w => if uniformizedGoodClock w.2 then uniformizedRawValue w.1 w.2 rate t.1
        else w.1 0 := by
    funext w
    unfold uniformizedPath
    by_cases h : uniformizedGoodClock w.2
    · simp [h]
    · simp [h]
  rw [heq]
  exact Measurable.ite (measurable_snd measurableSet_goodClock)
    (measurable_uniformizedRawValue_eval rate t.1) ((measurable_pi_apply 0).comp measurable_fst)

/-- The independent source law of the `K`-chain and unit-exponential clocks. -/
noncomputable def uniformizedSourceLaw (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (x : ℝ) : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
  (uniformizedChainLaw K x).prod uniformizedClockLaw

/-- The independent chain-and-clock source law is a probability measure. -/
theorem isProbabilityMeasure_uniformizedSourceLaw
    (K : Kernel ℝ ℝ) [IsMarkovKernel K] (x : ℝ) :
    IsProbabilityMeasure (uniformizedSourceLaw K x) := by
  let _ := isProbabilityMeasure_uniformizedChainLaw K x
  let _ := isProbabilityMeasure_uniformizedClockLaw
  unfold uniformizedSourceLaw
  infer_instance

/-- The fixed-horizon law of the independent Poisson-clocked `K`-chain. -/
noncomputable def uniformizedPathLaw (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (rate : ℝ≥0) (T : ℝ≥0) (x : ℝ) : Measure (D (T : ℝ) ℝ) :=
  (uniformizedSourceLaw K x).map
    (fun w => uniformizedPath T w.1 w.2 rate)

/-- Measurability of the regularized chain-and-clock path map. -/
theorem measurable_uniformizedPath (T : ℝ≥0) (rate : ℝ≥0) :
    Measurable (fun w : (ℕ → ℝ) × (ℕ → ℝ) => uniformizedPath T w.1 w.2 rate) := by
  apply Measurable.of_comap_le
  have hspace : (inferInstance : MeasurableSpace (D (T : ℝ) ℝ)) =
      ⨆ t ∈ (Set.univ : Set (Set.Icc (0 : ℝ) (T : ℝ))),
        MeasurableSpace.comap (fun f : D (T : ℝ) ℝ => f t) inferInstance :=
    measurableSpace_eq_iSup_comap_eval dense_univ T.coe_nonneg (Set.mem_univ _)
  calc
    MeasurableSpace.comap (fun w : (ℕ → ℝ) × (ℕ → ℝ) =>
        uniformizedPath T w.1 w.2 rate) (inferInstance : MeasurableSpace (D (T : ℝ) ℝ)) =
      MeasurableSpace.comap (fun w : (ℕ → ℝ) × (ℕ → ℝ) =>
        uniformizedPath T w.1 w.2 rate)
        (⨆ t ∈ (Set.univ : Set (Set.Icc (0 : ℝ) (T : ℝ))),
          MeasurableSpace.comap (fun f : D (T : ℝ) ℝ => f t) inferInstance) :=
      congrArg _ hspace
    _ ≤ _ := by
      simp only [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t ht
      rw [MeasurableSpace.comap_comp]
      exact (measurable_uniformizedPath_eval T rate t).comap_le

/-- The fixed-horizon uniformized path law is a probability measure. -/
theorem isProbabilityMeasure_uniformizedPathLaw (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (rate : ℝ≥0) (T : ℝ≥0) (x : ℝ) :
    IsProbabilityMeasure (uniformizedPathLaw K rate T x) := by
  let _ := isProbabilityMeasure_uniformizedSourceLaw K x
  unfold uniformizedPathLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_uniformizedPath T rate).aemeasurable).2 inferInstance

/-- Almost surely under the clock law, every regularized path agrees with its raw value at every
chain, horizon and path time. -/
theorem ae_uniformizedPath_eval_clock (rate : ℝ≥0) :
    ∀ᵐ clock ∂uniformizedClockLaw,
      ∀ (chain : ℕ → ℝ) (T : ℝ≥0) (t : Set.Icc (0 : ℝ) (T : ℝ)),
        uniformizedPath T chain clock rate t =
          uniformizedRawValue chain clock rate t.1 := by
  filter_upwards [ae_goodClock] with clock hclock
  intro chain T t
  exact uniformizedPath_eval_of_pos_of_unbounded T chain clock rate hclock.1 hclock.2 t

/-- Almost surely, the regularized path has the raw clocked-chain value at every time. -/
theorem ae_uniformizedPath_eval (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (rate : ℝ≥0) (T : ℝ≥0) (x : ℝ) :
    ∀ᵐ w ∂uniformizedSourceLaw K x, ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
      uniformizedPath T w.1 w.2 rate t = uniformizedRawValue w.1 w.2 rate t.1 := by
  unfold uniformizedSourceLaw
  exact (Measure.quasiMeasurePreserving_snd).ae (ae_uniformizedPath_eval_clock rate)
    |>.mono fun clock hclock => hclock clock.1 T


/-- The deterministic càdlàg path at `x`. -/
def uniformizedConstantPath (T : ℝ≥0) (x : ℝ) : D (T : ℝ) ℝ :=
  ⟨fun _ => x, IsCadlag.const⟩

/-- Evaluation of the constant càdlàg path. -/
@[simp] theorem uniformizedConstantPath_apply
    (T : ℝ≥0) (x : ℝ) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    uniformizedConstantPath T x t = x := rfl

private theorem uniformizedRawValue_eq_zero_of_good {chain clock : ℕ → ℝ}
    (hclock : uniformizedGoodClock clock) (rate : ℝ≥0) (t : ℝ)
    (ht : ENNReal.ofReal ((rate : ℝ) * t) = 0) :
    uniformizedRawValue chain clock rate t = chain 0 := by
  apply uniformizedRawValue_eq_chain _ _ _ _ 0
  · simp [uniformizedJumpTime_zero, ht]
  · rw [ht]
    simpa [uniformizedJumpTime_zero] using uniformizedJumpTime_lt_succ hclock.1 0

private theorem ae_chain_zero (K : Kernel ℝ ℝ) [IsMarkovKernel K] (x : ℝ) :
    ∀ᵐ chain ∂uniformizedChainLaw K x, chain 0 = x := by
  have hm : MeasurableSet {y : ℝ | y = x} := measurableSet_singleton x
  rw [← ae_map_iff (μ := uniformizedChainLaw K x) (f := fun chain : ℕ → ℝ => chain 0)
    (p := fun y : ℝ => y = x) (measurable_pi_apply 0).aemeasurable hm,
    uniformizedChainLaw_map_zero]
  simp

private theorem ae_source_chain_zero (K : Kernel ℝ ℝ) [IsMarkovKernel K] (x : ℝ) :
    ∀ᵐ w ∂uniformizedSourceLaw K x, w.1 0 = x := by
  exact Measure.quasiMeasurePreserving_fst.ae (ae_chain_zero K x)

private theorem map_uniformizedPath_const (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (rate : ℝ≥0) (T : ℝ≥0) (x : ℝ)
    (hpath : ∀ chain clock, uniformizedPath T chain clock rate =
      uniformizedConstantPath T (chain 0)) :
    uniformizedPathLaw K rate T x = Measure.dirac (uniformizedConstantPath T x) := by
  let _ := isProbabilityMeasure_uniformizedSourceLaw K x
  unfold uniformizedPathLaw
  have hcongr : (fun w : (ℕ → ℝ) × (ℕ → ℝ) => uniformizedPath T w.1 w.2 rate) =ᵐ[
      uniformizedSourceLaw K x] fun _ => uniformizedConstantPath T x := by
    filter_upwards [ae_source_chain_zero K x] with w hw
    rw [hpath, hw]
  rw [Measure.map_congr hcongr, Measure.map_const, measure_univ]
  simp

/-- At zero horizon the uniformized law is the constant path started at `x`. -/
theorem uniformizedPathLaw_horizon_zero (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (rate : ℝ≥0) (x : ℝ) :
    uniformizedPathLaw K rate 0 x = Measure.dirac (uniformizedConstantPath 0 x) := by
  apply map_uniformizedPath_const K rate 0 x
  intro chain clock
  apply BGW.Skorokhod.ext
  intro t
  have ht : (t : ℝ) = 0 := le_antisymm t.2.2 t.2.1
  by_cases hclock : uniformizedGoodClock clock
  · have heval := uniformizedPath_eval_of_pos_of_unbounded 0 chain clock rate
      hclock.1 hclock.2 t
    rw [heval, uniformizedConstantPath_apply]
    apply uniformizedRawValue_eq_zero_of_good hclock
    simp [ht]
  · classical
    unfold uniformizedPath
    rw [dite_eq_right hclock]
    rfl

/-- At zero rate the uniformized law is the constant path started at `x`. -/
theorem uniformizedPathLaw_zero (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (T : ℝ≥0) (x : ℝ) :
    uniformizedPathLaw K 0 T x = Measure.dirac (uniformizedConstantPath T x) := by
  apply map_uniformizedPath_const K 0 T x
  intro chain clock
  apply BGW.Skorokhod.ext
  intro t
  by_cases hclock : uniformizedGoodClock clock
  · have heval := uniformizedPath_eval_of_pos_of_unbounded T chain clock 0
      hclock.1 hclock.2 t
    rw [heval, uniformizedConstantPath_apply]
    apply uniformizedRawValue_eq_zero_of_good hclock
    simp
  · classical
    unfold uniformizedPath
    rw [dite_eq_right hclock]
    rfl


private theorem ae_chain_id (x : ℝ) (n : ℕ) :
    ∀ᵐ chain ∂uniformizedChainLaw (Kernel.id : Kernel ℝ ℝ) x, chain n = x := by
  let _ := isProbabilityMeasure_uniformizedChainLaw (Kernel.id : Kernel ℝ ℝ) x
  induction n with
  | zero => exact ae_chain_zero Kernel.id x
  | succ n ih =>
      let κ := fun m : ℕ => (Kernel.id : Kernel ℝ ℝ).comap
        (fun u : Π _i : Finset.Iic m, ℝ => u ⟨m, by simp⟩) (measurable_pi_apply _)
      let last : (Π _i : Finset.Iic n, ℝ) → ℝ := fun u => u ⟨n, by simp⟩
      let pair : (ℕ → ℝ) → ((Π _i : Finset.Iic n, ℝ) × ℝ) := fun z =>
        (Preorder.frestrictLe n z, z (n + 1))
      have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => ℝ) (μ₀ := Measure.dirac x) (κ := κ) (a := n)
      have hjoint : (uniformizedChainLaw (Kernel.id : Kernel ℝ ℝ) x).map pair =
          ((uniformizedChainLaw (Kernel.id : Kernel ℝ ℝ) x).map
            (Preorder.frestrictLe n)).map (fun u => (u, last u)) := by
        change Measure.map (fun z : ℕ → ℝ =>
          (Preorder.frestrictLe n z, z (n + 1))) (Kernel.trajMeasure (Measure.dirac x) κ) = _
        rw [← hcomp]
        change (((uniformizedChainLaw (Kernel.id : Kernel ℝ ℝ) x).map
          (Preorder.frestrictLe n)) ⊗ₘ κ n) = _
        rw [show κ n = Kernel.deterministic last (measurable_pi_apply _) by
          exact Kernel.id_comap (by fun_prop)]
        exact Measure.compProd_deterministic (measurable_pi_apply _)
      have hm : MeasurableSet {y : ℝ | y = x} := measurableSet_singleton x
      rw [← ae_map_iff (μ := uniformizedChainLaw (Kernel.id : Kernel ℝ ℝ) x)
        (f := pair) (p := fun y : ((Π _i : Finset.Iic n, ℝ) × ℝ) => y.2 = x)
        (by fun_prop) (measurable_snd hm)]
      rw [hjoint]
      apply (ae_map_iff (μ := (uniformizedChainLaw (Kernel.id : Kernel ℝ ℝ) x).map
        (Preorder.frestrictLe n)) (f := fun u : (Π _i : Finset.Iic n, ℝ) => (u, last u))
        (p := fun y : ((Π _i : Finset.Iic n, ℝ) × ℝ) => y.2 = x)
        (by fun_prop) (measurable_snd hm)).2
      apply (ae_map_iff (μ := uniformizedChainLaw (Kernel.id : Kernel ℝ ℝ) x)
        (f := Preorder.frestrictLe n) (p := fun u : (Π _i : Finset.Iic n, ℝ) => last u = x)
        (by fun_prop) (show MeasurableSet {u : (Π _i : Finset.Iic n, ℝ) | last u = x} from
          (show Measurable last by unfold last; fun_prop) hm)).2
      simpa only [last, Preorder.frestrictLe_apply] using ih

/-- The identity transition gives constant paths at every rate and horizon. -/
theorem uniformizedPathLaw_id (rate : ℝ≥0) (T : ℝ≥0) (x : ℝ) :
    uniformizedPathLaw (Kernel.id : Kernel ℝ ℝ) rate T x =
      Measure.dirac (uniformizedConstantPath T x) := by
  let _ := isProbabilityMeasure_uniformizedSourceLaw Kernel.id x
  unfold uniformizedPathLaw
  have hcongr : (fun w : (ℕ → ℝ) × (ℕ → ℝ) => uniformizedPath T w.1 w.2 rate) =ᵐ[
      uniformizedSourceLaw (Kernel.id : Kernel ℝ ℝ) x]
      fun _ => uniformizedConstantPath T x := by
    have hchain : ∀ᵐ chain ∂uniformizedChainLaw (Kernel.id : Kernel ℝ ℝ) x,
        ∀ n, chain n = x := ae_all_iff.2 (fun n => ae_chain_id x n)
    have hsource : ∀ᵐ w ∂uniformizedSourceLaw (Kernel.id : Kernel ℝ ℝ) x,
        ∀ n, w.1 n = x := by
      unfold uniformizedSourceLaw
      exact Measure.quasiMeasurePreserving_fst.ae hchain
    filter_upwards [hsource] with w hw
    apply BGW.Skorokhod.ext
    intro t
    by_cases hclock : uniformizedGoodClock w.2
    · have heval := uniformizedPath_eval_of_pos_of_unbounded T w.1 w.2 rate
        hclock.1 hclock.2 t
      rw [heval, uniformizedConstantPath_apply]
      classical
      unfold uniformizedRawValue
      split_ifs with h
      · exact hw (Nat.find h)
      · exact hw 0
    · classical
      unfold uniformizedPath
      rw [dite_eq_right hclock]
      exact hw 0
  rw [Measure.map_congr hcongr, Measure.map_const, measure_univ]
  simp


private theorem uniformizedRawValue_eq_chain_count (chain clock : ℕ → ℝ) (rate : ℝ≥0)
    (t : ℝ) :
    uniformizedRawValue chain clock rate t =
      chain (clockCount clock ((rate : ℝ) * t)) := by
  classical
  unfold uniformizedRawValue clockCount uniformizedJumpTime jumpTime
  split_ifs <;> simp_all

/-- Construct the exponential Feller semigroup of `rate • (K - I)` and identify all its path laws
with the independent Poisson-clocked `K`-chain. -/
theorem exists_uniformized_feller_model (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    (rate : ℝ≥0) (hK : KernelPreservesC0 K) :
    ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)),
      IsGeneratorOn S A ⊤ ∧
      (∀ f x, A f x = (rate : ℝ) * ((∫ y, f y ∂K x) - f x)) ∧
      ∀ T : ℝ≥0, ∃ P : HasFellerPathLaw S (T := (T : ℝ)), ∀ x : ℝ,
        (P.pathLaw x : Measure (D (T : ℝ) ℝ)) = uniformizedPathLaw K rate T x := by
  classical
  let F : C₀(ℝ, ℝ) → C₀(ℝ, ℝ) := fun f => Classical.choose (hK f)
  have hF : ∀ f x, F f x = ∫ y, f y ∂K x := fun f x => Classical.choose_spec (hK f) x
  let L := integralC0Map K F hF
  have hL : ‖L‖ ≤ 1 := integralC0Map_norm_le K F hF
  refine ⟨expSemigroup L hL rate, jumpGenerator L rate,
    expSemigroup_generator L hL rate, ?_, ?_⟩
  · intro f x
    change (rate : ℝ) * (L f x - f x) = _
    rw [integralC0Map_apply K F hF]
  · intro T
    let path : (ℕ → ℝ) × (ℕ → ℝ) → D (T : ℝ) ℝ :=
      fun w => uniformizedPath T w.1 w.2 rate
    let μ : ℝ → ProbabilityMeasure (D (T : ℝ) ℝ) := fun x =>
      ⟨uniformizedPathLaw K rate T x, isProbabilityMeasure_uniformizedPathLaw K rate T x⟩
    have hpath : Measurable path := measurable_uniformizedPath T rate
    refine ⟨⟨T.coe_nonneg, μ, ?_, ?_, ?_⟩, fun _ => rfl⟩
    · exact (measurable_map_chain_clock K path hpath).subtype_mk
    · intro x
      apply map_chainClock_eval_zero K x T path hpath
      have hg : ∀ᵐ w ∂uniformizedSourceLaw K x, uniformizedGoodClock w.2 :=
        Measure.quasiMeasurePreserving_snd.ae ae_goodClock
      filter_upwards [ae_uniformizedPath_eval K rate T x, ae_source_chain_zero K x, hg]
        with w he hx hw
      change uniformizedPath T w.1 w.2 rate ⟨0, le_rfl, T.coe_nonneg⟩ = x
      rw [he, uniformizedRawValue_eq_zero_of_good hw, hx]
      simp
    · apply markov_pathClock_cylinders K F hF rate T path hpath μ (fun _ => rfl)
      intro x
      filter_upwards [ae_uniformizedPath_eval K rate T x] with w hw
      intro t
      change uniformizedPath T w.1 w.2 rate t = _
      rw [hw, uniformizedRawValue_eq_chain_count]

end BGW.Probability.Feller
