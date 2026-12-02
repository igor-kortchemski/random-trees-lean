/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.Uniformization

/-!
# Narrow consumer for Feller uniformization

The consumer exercises the clock intervals, the exact path laws, and the generator and ordered
cylinders of the identity and successor kernels.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty
open BGW.Skorokhod BGW.Probability.Feller

private theorem unitJumpTime (n : ℕ) : uniformizedJumpTime (fun _ => 1) n = n := by
  simp [uniformizedJumpTime, BGW.Probability.RealWalk.partialSum]

example : uniformizedJumpTime (fun _ => 1) 0 = 0 := by
  simpa using unitJumpTime 0

example : uniformizedJumpTime (fun _ => 1) 3 = 3 := by
  simpa using unitJumpTime 3

example : uniformizedJumpTime (fun i => if i = 0 then -1 else 1) 2 = 1 := by
  norm_num [uniformizedJumpTime, BGW.Probability.RealWalk.partialSum, Finset.sum_range_succ]

private theorem unitRaw (rate : ℝ≥0) (t : ℝ) (n : ℕ)
    (hl : (n : ℝ) ≤ (rate : ℝ) * t) (hu : (rate : ℝ) * t < n + 1) :
    uniformizedRawValue (fun j => (j : ℝ)) (fun _ => 1) rate t = n := by
  apply uniformizedRawValue_eq_chain _ _ _ _ n
  · rw [unitJumpTime, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hl
  · rw [unitJumpTime, ← ENNReal.ofReal_natCast]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    exact_mod_cast hu

example : uniformizedRawValue (fun j => (j : ℝ)) (fun _ => 1) 1 0 = 0 := by
  simpa only [Nat.cast_zero] using unitRaw 1 0 0 (by norm_num) (by norm_num)
example : uniformizedRawValue (fun j => (j : ℝ)) (fun _ => 1) 1 (1 / 2) = 0 := by
  simpa only [Nat.cast_zero] using unitRaw 1 (1 / 2) 0 (by norm_num) (by norm_num)
example : uniformizedRawValue (fun j => (j : ℝ)) (fun _ => 1) 1 1 = 1 := by
  simpa only [Nat.cast_one] using unitRaw 1 1 1 (by norm_num) (by norm_num)
example : uniformizedRawValue (fun j => (j : ℝ)) (fun _ => 1) 1 (3 / 2) = 1 := by
  simpa only [Nat.cast_one] using unitRaw 1 (3 / 2) 1 (by norm_num) (by norm_num)
example : uniformizedRawValue (fun j => (j : ℝ)) (fun _ => 1) 1 2 = 2 :=
  unitRaw 1 2 2 (by norm_num) (by norm_num)
example : uniformizedRawValue (fun j => (j : ℝ)) (fun _ => 1) 2 (1 / 4) = 0 := by
  simpa only [Nat.cast_zero] using unitRaw 2 (1 / 4) 0 (by norm_num) (by norm_num)
example : uniformizedRawValue (fun j => (j : ℝ)) (fun _ => 1) 2 (1 / 2) = 1 := by
  simpa only [Nat.cast_one] using unitRaw 2 (1 / 2) 1 (by norm_num) (by norm_num)
example : uniformizedRawValue (fun j => (j : ℝ)) (fun _ => 1) (1 / 2) (3 / 2) = 0 := by
  simpa only [Nat.cast_zero] using unitRaw (1 / 2) (3 / 2) 0 (by norm_num) (by norm_num)

private theorem unitPath (t : Icc (0 : ℝ) ((2 : ℝ≥0) : ℝ)) (n : ℕ)
    (hl : (n : ℝ) ≤ t) (hu : (t : ℝ) < n + 1) :
    uniformizedPath 2 (fun j => (j : ℝ)) (fun _ => 1) 1 t = n := by
  have h (m : ℕ) : ∃ k, (m : ℝ≥0∞) < uniformizedJumpTime (fun _ => 1) k :=
    ⟨m + 1, by rw [unitJumpTime]; exact_mod_cast Nat.lt_succ_self m⟩
  rw [uniformizedPath_eval_of_pos_of_unbounded 2 (fun j => (j : ℝ)) (fun _ => 1) 1
    (fun _ => one_pos) h t]
  exact unitRaw 1 t n (by simpa using hl) (by simpa using hu)

example : uniformizedPath 2 (fun j => (j : ℝ)) (fun _ => 1) 1 ⟨1 / 2, by norm_num⟩ = 0 := by
  simpa only [Nat.cast_zero] using
    unitPath ⟨1 / 2, by norm_num⟩ 0 (by norm_num) (by norm_num)
example : uniformizedPath 2 (fun j => (j : ℝ)) (fun _ => 1) 1 ⟨1, by norm_num⟩ = 1 := by
  simpa only [Nat.cast_one] using
    unitPath ⟨1, by norm_num⟩ 1 (by norm_num) (by norm_num)
example : uniformizedPath 2 (fun j => (j : ℝ)) (fun _ => 1) 1 ⟨3 / 2, by norm_num⟩ = 1 := by
  simpa only [Nat.cast_one] using
    unitPath ⟨3 / 2, by norm_num⟩ 1 (by norm_num) (by norm_num)

private theorem idPreserves : KernelPreservesC0 (Kernel.id : Kernel ℝ ℝ) := by
  intro f
  exact ⟨f, fun x => by rw [Kernel.id_apply, integral_dirac]⟩

example (x : ℝ) :
    (uniformizedChainLaw Kernel.id x).map (fun z => z 0) = Measure.dirac x :=
  uniformizedChainLaw_map_zero _ _

example : Measurable (fun w : (ℕ → ℝ) × (ℕ → ℝ) => uniformizedPath 1 w.1 w.2 1) :=
  measurable_uniformizedPath _ _

example : IsProbabilityMeasure (uniformizedChainLaw (Kernel.id : Kernel ℝ ℝ) 0) :=
  isProbabilityMeasure_uniformizedChainLaw _ _
example : IsProbabilityMeasure uniformizedClockLaw := isProbabilityMeasure_uniformizedClockLaw
example : IsProbabilityMeasure (uniformizedSourceLaw (Kernel.id : Kernel ℝ ℝ) 0) :=
  isProbabilityMeasure_uniformizedSourceLaw _ _
example : IsProbabilityMeasure (uniformizedPathLaw (Kernel.id : Kernel ℝ ℝ) 1 1 0) :=
  isProbabilityMeasure_uniformizedPathLaw _ _ _ _

example : ∀ᵐ c ∂uniformizedClockLaw,
    uniformizedPath 1 (fun _ => 0) c 1 ⟨1, by norm_num⟩ =
      uniformizedRawValue (fun _ => 0) c 1 1 := by
  filter_upwards [ae_uniformizedPath_eval_clock 1] with c hc
  exact hc _ _ _

example : ∀ᵐ w ∂uniformizedSourceLaw (Kernel.id : Kernel ℝ ℝ) 0,
    uniformizedPath 1 w.1 w.2 1 ⟨1, by norm_num⟩ = uniformizedRawValue w.1 w.2 1 1 := by
  filter_upwards [ae_uniformizedPath_eval Kernel.id 1 1 0] with w hw
  exact hw _

example : uniformizedConstantPath 1 2 ⟨0, by norm_num⟩ = 2 :=
  uniformizedConstantPath_apply _ _ _

example (K : Kernel ℝ ℝ) [IsMarkovKernel K] (x : ℝ) :
    uniformizedPathLaw K 1 0 x = Measure.dirac (uniformizedConstantPath 0 x) :=
  uniformizedPathLaw_horizon_zero _ _ _
example (K : Kernel ℝ ℝ) [IsMarkovKernel K] (x : ℝ) :
    uniformizedPathLaw K 0 1 x = Measure.dirac (uniformizedConstantPath 1 x) :=
  uniformizedPathLaw_zero _ _ _
example (x : ℝ) :
    uniformizedPathLaw Kernel.id 1 1 x = Measure.dirac (uniformizedConstantPath 1 x) :=
  uniformizedPathLaw_id _ _ _

private theorem idModel (rate : ℝ≥0) :
    ∃ S : C0FellerSemigroup ℝ,
      IsGeneratorOn S (0 : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) ⊤ ∧
      ∀ T : ℝ≥0, ∃ P : HasFellerPathLaw S (T := (T : ℝ)), ∀ x,
        (P.pathLaw x : Measure (D (T : ℝ) ℝ)) =
          Measure.dirac (uniformizedConstantPath T x) := by
  obtain ⟨S, A, hGen, hA, hP⟩ := exists_uniformized_feller_model Kernel.id rate idPreserves
  have hzero : A = 0 := by
    ext f x
    rw [hA, Kernel.id_apply, integral_dirac]
    simp
  refine ⟨S, hzero ▸ hGen, fun T => ?_⟩
  obtain ⟨P, hP⟩ := hP T
  exact ⟨P, fun x => (hP x).trans (uniformizedPathLaw_id rate T x)⟩

private theorem idModelAtEndpoints (rate : ℝ≥0) :
    ∃ S : C0FellerSemigroup ℝ,
      IsGeneratorOn S (0 : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) ⊤ ∧
      (∃ P : HasFellerPathLaw S (T := (0 : ℝ)), ∀ x,
        (P.pathLaw x : Measure (D 0 ℝ)) = Measure.dirac (uniformizedConstantPath 0 x)) ∧
      (∃ P : HasFellerPathLaw S (T := (1 : ℝ)), ∀ x,
        (P.pathLaw x : Measure (D 1 ℝ)) = Measure.dirac (uniformizedConstantPath 1 x)) := by
  obtain ⟨S, hGen, hP⟩ := idModel rate
  exact ⟨S, hGen, hP 0, hP 1⟩

example := idModelAtEndpoints 0
example := idModelAtEndpoints 1

private noncomputable def successorKernel : Kernel ℝ ℝ :=
  Kernel.deterministic (fun x => x + 1) (by fun_prop)

private instance : IsMarkovKernel successorKernel := by unfold successorKernel; infer_instance

private theorem successorKernel_apply (x : ℝ) :
    successorKernel x = Measure.dirac (x + 1) := by
  rw [successorKernel, Kernel.deterministic_apply]

private theorem successorPreserves : KernelPreservesC0 successorKernel := by
  intro f
  refine ⟨f.comp (Homeomorph.addRight (1 : ℝ)).toCocompactMap, fun x => ?_⟩
  rw [successorKernel_apply, integral_dirac]
  rfl

private noncomputable def tent : C₀(ℝ, ℝ) where
  toFun x := max (1 - |x|) 0
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    apply HasCompactSupport.is_zero_at_infty
    apply HasCompactSupport.intro (K := Set.Icc (-1) 1) isCompact_Icc
    intro x hx
    apply max_eq_right
    have h : ¬(-1 ≤ x ∧ x ≤ 1) := hx
    rcases not_and_or.1 h with h | h
    · rw [abs_of_neg (by linarith : x < 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ x)]
      linarith

private theorem successorGenerator :
    ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)),
      IsGeneratorOn S A ⊤ ∧ (∀ f x, A f x = f (x + 1) - f x) ∧
      A tent 0 = -1 ∧ A ≠ 0 ∧
      ∃ P : HasFellerPathLaw S (T := (1 : ℝ)), ∀ x,
        (P.pathLaw x : Measure (D 1 ℝ)) = uniformizedPathLaw successorKernel 1 1 x := by
  obtain ⟨S, A, hg, hA, hP⟩ :=
    exists_uniformized_feller_model successorKernel 1 successorPreserves
  have heval (f : C₀(ℝ, ℝ)) (x : ℝ) : A f x = f (x + 1) - f x := by
    rw [hA, successorKernel_apply, integral_dirac]
    simp
  have ht : A tent 0 = -1 := by
    rw [heval]
    change max (1 - |(0 : ℝ) + 1|) 0 - max (1 - |(0 : ℝ)|) 0 = _
    norm_num
  refine ⟨S, A, hg, heval, ht, ?_, hP 1⟩
  intro h
  rw [h] at ht
  norm_num at ht

private theorem ae_successorChain (n : ℕ) :
    ∀ᵐ z ∂uniformizedChainLaw successorKernel 0, z n = (n : ℝ) := by
  let _ := isProbabilityMeasure_uniformizedChainLaw successorKernel 0
  induction n with
  | zero =>
      simp only [Nat.cast_zero]
      rw [← ae_map_iff (f := fun z : ℕ → ℝ => z 0) (p := fun y : ℝ => y = 0)
        (measurable_pi_apply 0).aemeasurable (measurableSet_singleton _),
        uniformizedChainLaw_map_zero]
      simp
  | succ n ih =>
      let κ := fun m : ℕ => successorKernel.comap
        (fun u : Finset.Iic m → ℝ => u ⟨m, by simp⟩) (measurable_pi_apply _)
      let pair : (ℕ → ℝ) → (Finset.Iic n → ℝ) × ℝ := fun z =>
        (Preorder.frestrictLe n z, z (n + 1))
      let next : (Finset.Iic n → ℝ) → ℝ := fun u => u ⟨n, by simp⟩ + 1
      have hp : Measurable pair :=
        (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
      have hnext : Measurable next := (measurable_pi_apply _).add_const _
      have hjoint : (uniformizedChainLaw successorKernel 0).map pair =
          ((uniformizedChainLaw successorKernel 0).map (Preorder.frestrictLe n)) ⊗ₘ κ n :=
        Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
      have hstep : ∀ᵐ z ∂uniformizedChainLaw successorKernel 0, z (n + 1) = z n + 1 := by
        apply ae_of_ae_map (f := pair) hp.aemeasurable (p := fun p => p.2 = next p.1)
        rw [hjoint]
        apply Measure.ae_compProd_of_ae_ae
          (measurableSet_eq_fun measurable_snd (hnext.comp measurable_fst))
        filter_upwards [] with u
        change ∀ᵐ y ∂successorKernel (u ⟨n, by simp⟩), y = next u
        rw [successorKernel_apply]
        exact (mem_ae_dirac_iff (measurableSet_singleton _)).mpr rfl
      filter_upwards [ih, hstep] with z hz h
      rw [h, hz, Nat.cast_succ]

private theorem expClockCDF :
    expMeasure 1 (Iic 1) = ENNReal.ofReal (1 - Real.exp (-1)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [← ofReal_cdf, cdf_expMeasure_eq one_pos]
  norm_num

private theorem ae_clockCrossesOne :
    ∀ᵐ c ∂uniformizedClockLaw, ∃ k, (1 : ℝ≥0∞) < uniformizedJumpTime c (k + 1) := by
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  let p := expMeasure 1 (Iic 1)
  have hp : p < 1 := by
    rw [show p = _ from expClockCDF, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith [Real.exp_pos (-1)])
  let E := {c : ℕ → ℝ | ∀ i, c i ≤ 1}
  have hbound (m : ℕ) : uniformizedClockLaw E ≤ p ^ m := by
    let B : Set (Fin m → ℝ) := Set.univ.pi (fun _ => Iic 1)
    have hsub : E ⊆ BGW.Probability.RealWalk.prefixVec m ⁻¹' B := by
      intro c hc
      change ∀ i, c i ≤ 1 at hc
      exact fun i _ => hc i
    calc
      _ ≤ uniformizedClockLaw (BGW.Probability.RealWalk.prefixVec m ⁻¹' B) :=
        measure_mono hsub
      _ = _ := by
        rw [← Measure.map_apply (BGW.Probability.RealWalk.measurable_prefixVec m)
          (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Iic))]
        change Measure.map _ (BGW.Probability.RealWalk.iidLaw ν).toMeasure B = _
        rw [BGW.Probability.RealWalk.iidLaw_map_prefix, Measure.pi_pi]
        simp [p, ν]
  have hnull : uniformizedClockLaw E = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) hbound) bot_le
  have hbig : ∀ᵐ c ∂uniformizedClockLaw, c ∉ E := by
    rw [ae_iff]
    rw [show {c | ¬c ∉ E} = E by ext c; simp, hnull]
  filter_upwards [hbig] with c hc
  obtain ⟨k, hk⟩ : ∃ k, (1 : ℝ) < c k := by
    simpa only [E, mem_ofPred_eq, not_forall, not_le] using hc
  refine ⟨k, ?_⟩
  rw [uniformizedJumpTime, BGW.Probability.RealWalk.partialSum, Finset.sum_range_succ,
    ← ENNReal.ofReal_one]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
  exact hk.trans_le (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    (le_max_right _ _))

private theorem successorPathMass {S : C0FellerSemigroup ℝ}
    (P : HasFellerPathLaw S (T := (1 : ℝ)))
    (hP : ∀ x, (P.pathLaw x : Measure (D 1 ℝ)) = uniformizedPathLaw successorKernel 1 1 x) :
    (P.pathLaw 0 : Measure (D 1 ℝ)) {p | p ⟨1, by norm_num⟩ = 0} =
      ENNReal.ofReal (Real.exp (-1)) := by
  let t : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨1, by norm_num⟩
  let _ := isProbabilityMeasure_uniformizedChainLaw successorKernel 0
  let _ := isProbabilityMeasure_uniformizedClockLaw
  rw [hP]
  change uniformizedPathLaw successorKernel 1 1 0
    ((fun p : D ((1 : ℝ≥0) : ℝ) ℝ => p t) ⁻¹' {0}) = _
  rw [uniformizedPathLaw, Measure.map_apply (measurable_uniformizedPath 1 1)
    (measurable_eval t (measurableSet_singleton 0))]
  have hchain : ∀ᵐ w ∂uniformizedSourceLaw successorKernel 0,
      ∀ n : ℕ, w.1 n = (n : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 ae_successorChain)
  have hclock : ∀ᵐ w ∂uniformizedSourceLaw successorKernel 0,
      ∃ k, (1 : ℝ≥0∞) < uniformizedJumpTime w.2 (k + 1) :=
    Measure.quasiMeasurePreserving_snd.ae ae_clockCrossesOne
  have hset : (fun w : (ℕ → ℝ) × (ℕ → ℝ) => uniformizedPath 1 w.1 w.2 1) ⁻¹'
      ((fun p : D ((1 : ℝ≥0) : ℝ) ℝ => p t) ⁻¹' {0}) =ᵐ[
        uniformizedSourceLaw successorKernel 0]
      (fun w => w.2 0) ⁻¹' Ioi 1 := by
    filter_upwards [ae_uniformizedPath_eval successorKernel 1 1 0, hchain, hclock]
      with w hw hz hc
    change (uniformizedPath 1 w.1 w.2 1 t = 0) = (1 < w.2 0)
    apply propext
    rw [hw t]
    have he : ∃ k, ENNReal.ofReal ((1 : ℝ≥0) * (t : ℝ)) <
        uniformizedJumpTime w.2 (k + 1) := by simpa [t] using hc
    classical
    rw [uniformizedRawValue, dite_eq_left he, hz]
    simp only [Nat.cast_eq_zero, Nat.find_eq_zero, t, NNReal.coe_one, one_mul,
      uniformizedJumpTime, BGW.Probability.RealWalk.partialSum, Nat.zero_add,
      Finset.sum_range_one]
    rw [ENNReal.ofReal_lt_ofReal_iff']
    constructor
    · intro hh
      exact lt_of_not_ge fun h => hh.1.not_ge (max_le (by norm_num) h)
    · intro h
      exact ⟨h.trans_le (le_max_right _ _), zero_lt_one.trans h |>.trans_le (le_max_right _ _)⟩
  rw [measure_congr hset]
  change uniformizedSourceLaw successorKernel 0
    (((fun c : ℕ → ℝ => c 0) ∘ Prod.snd) ⁻¹' Ioi 1) = _
  unfold uniformizedSourceLaw
  rw [← Measure.map_apply ((measurable_pi_apply 0).comp measurable_snd) measurableSet_Ioi,
    ← Measure.map_map (measurable_pi_apply 0) measurable_snd,
    (measurePreserving_snd (μ := uniformizedChainLaw successorKernel 0)
      (ν := uniformizedClockLaw)).map_eq]
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  have hcoord := congrArg (fun μ : Measure ℝ => μ (Ioi 1))
    (BGW.Probability.RealWalk.map_coord ν 0)
  refine hcoord.trans ?_
  change expMeasure 1 (Ioi 1) = _
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    expClockCDF, measure_univ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 (by simp [Real.exp_le_one_iff]))]
  congr 1
  ring

example :
    ∃ (S : C0FellerSemigroup ℝ) (P : HasFellerPathLaw S (T := (1 : ℝ))),
      (P.pathLaw 0 : Measure (D 1 ℝ)) {p | p ⟨1, by norm_num⟩ = 0} =
        ENNReal.ofReal (Real.exp (-1)) ∧
      (P.pathLaw 0 : Measure (D 1 ℝ)).map (fun p => p ⟨0, by norm_num⟩) = Measure.dirac 0 ∧
      (∫ p, tent (p ⟨1 / 2, by norm_num⟩) * tent (p ⟨1, by norm_num⟩)
        ∂(P.pathLaw 0 : Measure (D 1 ℝ))) = S.op (1 / 2) (tent * S.op (1 / 2) tent) 0 := by
  obtain ⟨S, _, _, _, _, _, P, hP⟩ := successorGenerator
  refine ⟨S, P, successorPathMass P hP, P.start_law 0, ?_⟩
  have h := (fellerMarkovCompatible_iff_cylinders S P.pathLaw).1 P.markov 0
    [⟨1 / 2, by norm_num⟩, ⟨1, by norm_num⟩] [tent, tent] rfl (by
      apply List.Pairwise.cons
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst b
        change (1 / 2 : ℝ) ≤ 1
        norm_num
      · exact List.pairwise_singleton _ _)
  have hhalf : (1 / 2 : ℝ).toNNReal = (1 / 2 : ℝ≥0) := by
    ext
    norm_num [Real.coe_toNNReal]
  have hgap : (1 : ℝ≥0) - (1 / 2 : ℝ≥0) = 1 / 2 := by
    apply NNReal.eq
    norm_num [NNReal.coe_sub (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)]
  convert h using 1 <;> norm_num [hhalf, hgap]
