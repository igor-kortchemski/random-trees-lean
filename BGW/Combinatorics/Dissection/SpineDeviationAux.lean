/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.MarkovAdditive.ExponentialDeviation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Internal path-law and moment tools for the [CurienHaasKortchemski2015] spinal deviations

A deterministic recursion driven by iid inputs, whose collapsed image has transition law depending
only on the collapsed state, has the canonical Markov-additive path law. From an absorbing `D`
state, the genuine rewards form an iid product. The last part computes the two row-reward series
of the [CurienHaasKortchemski2015] spinal kernel in terms of the offspring variance and the even
    mass.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace BGW.Combinatorics.Dissection.Internal

open BGW.Probability.MarkovAdditive

/-! ### The one-step Markov property of the canonical path -/

/-- Extend a finite history by a fixed dummy value. -/
def extendIic (n : ℕ) (h : Π _ : Finset.Iic n, MarkovDriver × ℝ) :
    ℕ → MarkovDriver × ℝ :=
  fun k => if hk : k ≤ n then h ⟨k, Finset.mem_Iic.mpr hk⟩ else (.D, 0)

theorem measurable_extendIic (n : ℕ) : Measurable (extendIic n) := by
  refine measurable_pi_iff.mpr fun k => ?_
  by_cases hk : k ≤ n
  · simp only [extendIic, hk, dite_true]
    exact measurable_pi_apply _
  · simp only [extendIic, hk, dite_false]
    exact measurable_const

theorem extendIic_frestrictLe (n : ℕ) (x : ℕ → MarkovDriver × ℝ) {k : ℕ}
    (hk : k ≤ n) : extendIic n (Preorder.frestrictLe n x) k = x k := by
  simp [extendIic, hk]

/-- One genuine transition of a canonical path, integrated against the past. -/
theorem lintegral_markovAdditivePath_succ
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K] (s : MarkovDriver) (n : ℕ)
    (G : (Π _ : Finset.Iic n, MarkovDriver × ℝ) × (MarkovDriver × ℝ) → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ x, G (Preorder.frestrictLe n x, x (n + 1)) ∂markovAdditivePathMeasure K s =
      ∫⁻ x, ∫⁻ y, G (Preorder.frestrictLe n x, y) ∂K (x n).1
        ∂markovAdditivePathMeasure K s := by
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => MarkovDriver × ℝ) (μ₀ := Measure.dirac ((s, 0) : MarkovDriver × ℝ))
    (κ := fun n => K.comap (fun x : Π _ : Finset.Iic n, MarkovDriver × ℝ =>
      (x ⟨n, by simp⟩).1) (by fun_prop)) (a := n)
  have hm : Measurable fun x : ℕ → MarkovDriver × ℝ =>
      (Preorder.frestrictLe n x, x (n + 1)) := by fun_prop
  calc ∫⁻ x, G (Preorder.frestrictLe n x, x (n + 1)) ∂markovAdditivePathMeasure K s
      = ∫⁻ p, G p ∂((markovAdditivePathMeasure K s).map
          fun x => (Preorder.frestrictLe n x, x (n + 1))) := (lintegral_map hG hm).symm
    _ = ∫⁻ p, G p ∂(((markovAdditivePathMeasure K s).map (Preorder.frestrictLe n)) ⊗ₘ
          (K.comap (fun x : Π _ : Finset.Iic n, MarkovDriver × ℝ =>
            (x ⟨n, by simp⟩).1) (by fun_prop))) := by
        rw [markovAdditivePathMeasure, ← hmap]
    _ = ∫⁻ h, ∫⁻ y, G (h, y) ∂K (h ⟨n, by simp⟩).1
          ∂((markovAdditivePathMeasure K s).map (Preorder.frestrictLe n)) := by
        rw [Measure.lintegral_compProd hG]
        rfl
    _ = _ := by
        rw [lintegral_map _ (Preorder.measurable_frestrictLe n)]
        · rfl
        · exact Measurable.lintegral_kernel_prod_right' (κ := K.comap
            (fun x : Π _ : Finset.Iic n, MarkovDriver × ℝ => (x ⟨n, by simp⟩).1)
            (by fun_prop)) hG

/-- The canonical next-point identity, as a measure on a finite history and a next point. -/
theorem map_markovAdditivePath_pair (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    [IsMarkovKernel K] (s : MarkovDriver) (n : ℕ) :
    (markovAdditivePathMeasure K s).map (fun x => (Preorder.frestrictLe n x, x (n + 1))) =
      (markovAdditivePathMeasure K s).map (Preorder.frestrictLe n) ⊗ₘ
        K.comap (fun h : Π _ : Finset.Iic n, MarkovDriver × ℝ => (h ⟨n, by simp⟩).1)
          (by fun_prop) :=
  (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => MarkovDriver × ℝ) (μ₀ := Measure.dirac ((s, 0) : MarkovDriver × ℝ))
    (κ := fun n => K.comap (fun x : Π _ : Finset.Iic n, MarkovDriver × ℝ =>
      (x ⟨n, by simp⟩).1) (by fun_prop)) (a := n)).symm

/-! ### Deterministic recursions driven by iid inputs -/

section IidRecursion

variable {S R : Type*}

/-- The deterministic recursion `r_{n+1}=F(r_n,ω_n)` started at `r₀`. -/
def iidRun (F : R → S → R) (r₀ : R) (ω : ℕ → S) : ℕ → R
  | 0 => r₀
  | n + 1 => F (iidRun F r₀ ω n) (ω n)

@[simp] theorem iidRun_zero (F : R → S → R) (r₀ : R) (ω : ℕ → S) :
    iidRun F r₀ ω 0 = r₀ := rfl

theorem iidRun_succ (F : R → S → R) (r₀ : R) (ω : ℕ → S) (n : ℕ) :
    iidRun F r₀ ω (n + 1) = F (iidRun F r₀ ω n) (ω n) := rfl

theorem iidRun_congr (F : R → S → R) (r₀ : R) {ω ω' : ℕ → S} {n : ℕ}
    (h : ∀ i < n, ω i = ω' i) : iidRun F r₀ ω n = iidRun F r₀ ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iidRun_succ, iidRun_succ, ih fun i hi => h i (by omega), h n (by omega)]

/-- Glue the first `n` inputs with a new input at time `n`. -/
def iidGlue (n : ℕ) (a : Π _ : Finset.range n, S) (z : S) : ℕ → S :=
  fun i => if hi : i < n then a ⟨i, Finset.mem_range.mpr hi⟩ else z

theorem iidGlue_of_lt (n : ℕ) (ω : ℕ → S) (z : S) {i : ℕ} (hi : i < n) :
    iidGlue n (fun j : Finset.range n => ω j) z i = ω i := by
  simp [iidGlue, hi]

theorem iidGlue_self (n : ℕ) (ω : ℕ → S) (z : S) :
    iidGlue n (fun j : Finset.range n => ω j) z n = z := by
  simp [iidGlue]

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

theorem measurable_iidRun_apply {Y : Type*} [MeasurableSpace Y] [Nonempty S]
    (F : R → S → R) (r₀ : R) (g : R → Y) (n : ℕ) :
    Measurable fun ω : ℕ → S => g (iidRun F r₀ ω n) := by
  have h : (fun ω : ℕ → S => g (iidRun F r₀ ω n)) =
      (fun a : Π _ : Finset.range n, S =>
        g (iidRun F r₀ (iidGlue n a (Classical.arbitrary S)) n)) ∘
        (fun ω (j : Finset.range n) => ω j) := by
    funext ω
    simp only [Function.comp_apply]
    rw [iidRun_congr F r₀ fun i hi => iidGlue_of_lt n ω _ hi]
  rw [h]
  exact (measurable_of_countable _).comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _)

/-- A finite history together with the next point. -/
def snocIic (n : ℕ) (p : (Π _ : Finset.Iic n, MarkovDriver × ℝ) × (MarkovDriver × ℝ)) :
    Π _ : Finset.Iic (n + 1), MarkovDriver × ℝ :=
  fun i => if hi : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr hi⟩ else p.2

theorem measurable_snocIic (n : ℕ) : Measurable (snocIic n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i.1 ≤ n
  · simp only [snocIic, hi, dite_true]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [snocIic, hi, dite_false]
    exact measurable_snd

theorem snocIic_frestrictLe (n : ℕ) (x : ℕ → MarkovDriver × ℝ) :
    snocIic n (Preorder.frestrictLe n x, x (n + 1)) = Preorder.frestrictLe (n + 1) x := by
  funext i
  rcases i with ⟨i, hi⟩
  have hi' := Finset.mem_Iic.mp hi
  by_cases h : i ≤ n
  · simp [snocIic, h]
  · have h' : i = n + 1 := by omega
    subst h'
    simp [snocIic]

/-- If one collapsed transition has a law depending only on the collapsed state, the collapsed
image of the iid-driven recursion has the canonical Markov-additive path law. -/
theorem map_iidRun_eq_markovAdditivePath [Nonempty S] (ν : Measure S) [IsProbabilityMeasure ν]
    (F : R → S → R) (r₀ : R) (c : R → MarkovDriver × ℝ)
    (K : Kernel MarkovDriver (MarkovDriver × ℝ)) [IsMarkovKernel K]
    (hK : ∀ r, ν.map (fun z => c (F r z)) = K (c r).1) (h0 : c r₀ = ((c r₀).1, 0)) :
    (Measure.infinitePi fun _ : ℕ => ν).map (fun ω n => c (iidRun F r₀ ω n)) =
      markovAdditivePathMeasure K (c r₀).1 := by
  set P := Measure.infinitePi fun _ : ℕ => ν with hP
  set Q := markovAdditivePathMeasure K (c r₀).1 with hQ
  set Coll : (ℕ → S) → ℕ → MarkovDriver × ℝ := fun ω n => c (iidRun F r₀ ω n)
    with hColl
  have hCm (n : ℕ) : Measurable fun ω => Coll ω n := measurable_iidRun_apply F r₀ c n
  have hCollm : Measurable Coll := measurable_pi_iff.mpr hCm
  have hr (n : ℕ) : Measurable fun (ω : ℕ → S) (j : Finset.range n) => ω j :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hglue (n : ℕ) (ω : ℕ → S) (z : S) :
      Preorder.frestrictLe n (Coll (iidGlue n (fun j : Finset.range n => ω j) z)) =
        Preorder.frestrictLe n (Coll ω) ∧
      Coll (iidGlue n (fun j : Finset.range n => ω j) z) (n + 1) =
        c (F (iidRun F r₀ ω n) z) := by
    constructor
    · funext i
      have hi := Finset.mem_Iic.mp i.2
      change c (iidRun F r₀ _ i.1) = c (iidRun F r₀ ω i.1)
      rw [iidRun_congr F r₀ fun m hm => iidGlue_of_lt n ω z (by omega)]
    · change c (F (iidRun F r₀ (iidGlue n (fun j : Finset.range n => ω j) z) n)
        (iidGlue n (fun j : Finset.range n => ω j) z n)) = _
      rw [iidRun_congr F r₀ fun m hm => iidGlue_of_lt n ω z hm, iidGlue_self]
  have hpairP (n : ℕ) : P.map (fun ω => (Preorder.frestrictLe n (Coll ω), Coll ω (n + 1))) =
      (P.map fun ω => Preorder.frestrictLe n (Coll ω)) ⊗ₘ
        K.comap (fun h : Π _ : Finset.Iic n, MarkovDriver × ℝ => (h ⟨n, by simp⟩).1)
          (by fun_prop) := by
    have hB : Measurable fun ω => Preorder.frestrictLe n (Coll ω) :=
      (Preorder.measurable_frestrictLe n).comp hCollm
    have hpair : Measurable fun ω => (Preorder.frestrictLe n (Coll ω), Coll ω (n + 1)) :=
      hB.prodMk (hCm (n + 1))
    have hindep : P.map (fun ω => ((fun j : Finset.range n => ω j), ω n)) =
        (P.map fun ω (j : Finset.range n) => ω j).prod ν := by
      have hi : iIndepFun (fun i (ω : ℕ → S) => ω i) P :=
        iIndepFun_infinitePi (fun _ => measurable_id)
      have h2 : IndepFun (fun ω (j : Finset.range n) => ω j) (fun ω => ω n) P :=
        (hi.indepFun_finset (Finset.range n) {n} (by simp)
          (fun _ => measurable_pi_apply _)).comp measurable_id
            (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hr n).aemeasurable
        (measurable_pi_apply n).aemeasurable).mp h2]
      congr 1
      exact Measure.infinitePi_map_eval _ n
    have hkey : ∀ G : (Π _ : Finset.Iic n, MarkovDriver × ℝ) × (MarkovDriver × ℝ) →
        ℝ≥0∞, Measurable G →
          ∫⁻ ω, G (Preorder.frestrictLe n (Coll ω), Coll ω (n + 1)) ∂P =
          ∫⁻ ω, ∫⁻ y, G (Preorder.frestrictLe n (Coll ω), y) ∂K (Coll ω n).1 ∂P := by
      intro G hG
      set H : (Π _ : Finset.range n, S) × S → ℝ≥0∞ :=
        fun q => G (Preorder.frestrictLe n (Coll (iidGlue n q.1 q.2)),
          Coll (iidGlue n q.1 q.2) (n + 1)) with hH
      have hHm : Measurable H := measurable_of_countable _
      calc ∫⁻ ω, G (Preorder.frestrictLe n (Coll ω), Coll ω (n + 1)) ∂P
          = ∫⁻ ω, H ((fun j : Finset.range n => ω j), ω n) ∂P := by
            refine lintegral_congr fun ω => ?_
            rw [hH]
            dsimp only
            rw [(hglue n ω (ω n)).1, (hglue n ω (ω n)).2]
            rfl
        _ = ∫⁻ q, H q ∂(P.map fun ω => ((fun j : Finset.range n => ω j), ω n)) :=
            (lintegral_map hHm ((hr n).prodMk (measurable_pi_apply n))).symm
        _ = ∫⁻ a, ∫⁻ z, H (a, z) ∂ν ∂(P.map fun ω (j : Finset.range n) => ω j) := by
            rw [hindep, lintegral_prod _ hHm.aemeasurable]
        _ = ∫⁻ ω, ∫⁻ z, H ((fun j : Finset.range n => ω j), z) ∂ν ∂P :=
            lintegral_map (measurable_of_countable _) (hr n)
        _ = ∫⁻ ω, ∫⁻ z, G (Preorder.frestrictLe n (Coll ω), c (F (iidRun F r₀ ω n) z))
              ∂ν ∂P := by
            refine lintegral_congr fun ω => lintegral_congr fun z => ?_
            rw [hH]
            dsimp only
            rw [(hglue n ω z).1, (hglue n ω z).2]
        _ = ∫⁻ ω, ∫⁻ y, G (Preorder.frestrictLe n (Coll ω), y) ∂K (Coll ω n).1
              ∂P := by
            refine lintegral_congr fun ω => ?_
            change _ = ∫⁻ y, G (Preorder.frestrictLe n (Coll ω), y)
              ∂K (c (iidRun F r₀ ω n)).1
            rw [← hK]
            exact (lintegral_map (f := fun y => G (Preorder.frestrictLe n (Coll ω), y))
              (hG.comp measurable_prodMk_left) (measurable_of_countable _)).symm
    ext T hT
    have h1 := hkey (T.indicator 1) (measurable_one.indicator hT)
    rw [Measure.map_apply hpair hT, Measure.compProd_apply hT,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hT) hB]
    calc P ((fun ω => (Preorder.frestrictLe n (Coll ω), Coll ω (n + 1))) ⁻¹' T)
        = ∫⁻ ω, T.indicator 1 (Preorder.frestrictLe n (Coll ω), Coll ω (n + 1)) ∂P := by
          rw [← lintegral_indicator_one (hpair hT)]
          rfl
      _ = _ := h1
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          exact lintegral_indicator_one (measurable_prodMk_left hT)
  have hmarg (n : ℕ) : P.map (fun ω => Preorder.frestrictLe n (Coll ω)) =
      Q.map (Preorder.frestrictLe n) := by
    induction n with
    | zero =>
        have hconst : ∀ x : ℕ → MarkovDriver × ℝ, x 0 = ((c r₀).1, 0) →
            Preorder.frestrictLe 0 x = fun _ => ((c r₀).1, (0 : ℝ)) := by
          intro x hx
          funext i
          rcases i with ⟨i, hi⟩
          have h0' : i = 0 := by simpa using hi
          subst h0'
          exact hx
        rw [show (fun ω => Preorder.frestrictLe 0 (Coll ω)) =
            fun _ => fun _ => ((c r₀).1, (0 : ℝ)) from
              funext fun ω => hconst _ (by simpa [hColl] using h0),
          Measure.map_congr ((markovAdditivePathMeasure_ae_zero _ _).mono fun x hx =>
            hconst x hx)]
        simp [Measure.map_const]
    | succ n ih =>
        have hB : Measurable fun ω => Preorder.frestrictLe n (Coll ω) :=
          (Preorder.measurable_frestrictLe n).comp hCollm
        have hpair : Measurable fun ω => (Preorder.frestrictLe n (Coll ω), Coll ω (n + 1)) :=
          hB.prodMk (hCm (n + 1))
        have h1 : (fun ω => Preorder.frestrictLe (n + 1) (Coll ω)) =
            snocIic n ∘ fun ω => (Preorder.frestrictLe n (Coll ω), Coll ω (n + 1)) :=
          funext fun ω => (snocIic_frestrictLe n _).symm
        have h2 : (Preorder.frestrictLe (n + 1) : (ℕ → MarkovDriver × ℝ) → _) =
            snocIic n ∘ fun x => (Preorder.frestrictLe n x, x (n + 1)) :=
          funext fun x => (snocIic_frestrictLe n x).symm
        rw [h1, h2, ← Measure.map_map (measurable_snocIic n) hpair,
          ← Measure.map_map (measurable_snocIic n) (by fun_prop), hpairP n, ih,
          map_markovAdditivePath_pair]
  have hproj : IsProjectiveMeasureFamily (fun I : Finset ℕ => Q.map I.restrict) := by
    intro I J hJI
    rw [Measure.map_map (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I),
      Finset.restrict₂_comp_restrict]
  have hQl : IsProjectiveLimit Q (fun I : Finset ℕ => Q.map I.restrict) := fun I => rfl
  have hPl : IsProjectiveLimit (P.map Coll) (fun I : Finset ℕ => Q.map I.restrict) := by
    rw [isProjectiveLimit_nat_iff hproj]
    intro n
    rw [Measure.map_map (Preorder.measurable_frestrictLe n) hCollm]
    exact hmarg n
  exact hPl.unique hQl

end IidRecursion

/-! ### Rewards from an absorbing `D` state -/

private theorem markovAdditivePath_absorbing_D (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    [IsMarkovKernel K] (hDU : K .D {y | y.1 = .U} = 0)
    (t : ℕ → Set ℝ) (ht : ∀ i, MeasurableSet (t i)) (N : ℕ) :
    markovAdditivePathMeasure K .D {x | (x N).1 = .U} = 0 ∧
      markovAdditivePathMeasure K .D {x | ∀ i < N, (x (i + 1)).2 ∈ t i} =
        ∏ i ∈ Finset.range N, (K .D).map Prod.snd (t i) := by
  set Q := markovAdditivePathMeasure K .D with hQ
  have hUm : MeasurableSet {y : MarkovDriver × ℝ | y.1 = .U} :=
    measurableSet_eq_fun measurable_fst measurable_const
  induction N with
  | zero =>
      refine ⟨?_, by simp⟩
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [markovAdditivePathMeasure_ae_zero K .D] with x hx
      simp [hx]
  | succ N ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hae : ∀ᵐ x ∂Q, (x N).1 = .D := by
        rw [measure_eq_zero_iff_ae_notMem] at ih0
        filter_upwards [ih0] with x hx
        cases h : (x N).1
        · rfl
        · exact absurd h hx
      have hTm : MeasurableSet {y : MarkovDriver × ℝ | y.2 ∈ t N} :=
        measurable_snd (ht N)
      set A := {x : ℕ → MarkovDriver × ℝ | ∀ i < N, (x (i + 1)).2 ∈ t i} with hA
      have hAm : MeasurableSet A := by
        rw [hA, Set.ofPred_forall]
        refine MeasurableSet.iInter fun i => ?_
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun _ =>
          (measurable_snd.comp (measurable_pi_apply (i + 1))) (ht i)
      have hAext : ∀ x, extendIic N (Preorder.frestrictLe N x) ∈ A ↔ x ∈ A := by
        intro x
        simp only [hA, Set.mem_ofPred_eq]
        constructor
        · intro h i hi
          have := h i hi
          rwa [extendIic_frestrictLe N x (by omega)] at this
        · intro h i hi
          rw [extendIic_frestrictLe N x (by omega)]
          exact h i hi
      constructor
      · have hG : Measurable fun p : (Π _ : Finset.Iic N, MarkovDriver × ℝ) ×
            (MarkovDriver × ℝ) =>
              {y : MarkovDriver × ℝ | y.1 = .U}.indicator
                (1 : MarkovDriver × ℝ → ℝ≥0∞) p.2 :=
          (measurable_one.indicator hUm).comp measurable_snd
        have hset : {x : ℕ → MarkovDriver × ℝ | (x (N + 1)).1 = .U} =
            (fun x => x (N + 1)) ⁻¹' {y | y.1 = .U} := rfl
        rw [hset, ← lintegral_indicator_one ((measurable_pi_apply (N + 1)) hUm)]
        have hstep := lintegral_markovAdditivePath_succ K .D N _ hG
        simp only at hstep
        calc ∫⁻ x, ((fun x : ℕ → MarkovDriver × ℝ => x (N + 1)) ⁻¹'
              {y | y.1 = .U}).indicator (1 : (ℕ → MarkovDriver × ℝ) → ℝ≥0∞) x ∂Q
            = ∫⁻ x, {y : MarkovDriver × ℝ | y.1 = .U}.indicator
                (1 : MarkovDriver × ℝ → ℝ≥0∞) (x (N + 1)) ∂Q := by
              rfl
          _ = ∫⁻ x, K (x N).1 {y | y.1 = .U} ∂Q := by
              rw [hstep]
              refine lintegral_congr fun x => ?_
              exact lintegral_indicator_one hUm
          _ = ∫⁻ _x, K .D {y | y.1 = .U} ∂Q := by
              refine lintegral_congr_ae ?_
              filter_upwards [hae] with x hx
              rw [hx]
          _ = 0 := by rw [hDU, lintegral_zero]
      · have hG : Measurable fun p : (Π _ : Finset.Iic N, MarkovDriver × ℝ) ×
            (MarkovDriver × ℝ) =>
              A.indicator (1 : (ℕ → MarkovDriver × ℝ) → ℝ≥0∞) (extendIic N p.1) *
              {y : MarkovDriver × ℝ | y.2 ∈ t N}.indicator
                (1 : MarkovDriver × ℝ → ℝ≥0∞) p.2 :=
          (((measurable_one.indicator hAm).comp (measurable_extendIic N)).comp
            measurable_fst).mul ((measurable_one.indicator hTm).comp measurable_snd)
        have hstep := lintegral_markovAdditivePath_succ K .D N _ hG
        simp only at hstep
        have hset : {x : ℕ → MarkovDriver × ℝ | ∀ i < N + 1, (x (i + 1)).2 ∈ t i} =
            A ∩ (fun x => x (N + 1)) ⁻¹' {y | y.2 ∈ t N} := by
          ext x
          simp only [hA, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
          constructor
          · intro h
            exact ⟨fun i hi => h i (by omega), h N (by omega)⟩
          · rintro ⟨h1, h2⟩ i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
            · exact h1 i hi
            · exact h2
        rw [hset, ← lintegral_indicator_one (hAm.inter ((measurable_pi_apply (N + 1)) hTm)),
          Finset.prod_range_succ, ← ih1]
        calc ∫⁻ x, (A ∩ (fun x => x (N + 1)) ⁻¹' {y | y.2 ∈ t N}).indicator
              (1 : (ℕ → MarkovDriver × ℝ) → ℝ≥0∞) x ∂Q
            = ∫⁻ x, A.indicator (1 : (ℕ → MarkovDriver × ℝ) → ℝ≥0∞)
                (extendIic N (Preorder.frestrictLe N x)) *
                {y : MarkovDriver × ℝ | y.2 ∈ t N}.indicator
                  (1 : MarkovDriver × ℝ → ℝ≥0∞) (x (N + 1)) ∂Q := by
              refine lintegral_congr fun x => ?_
              by_cases h1 : x ∈ A <;> by_cases h2 : (x (N + 1)).2 ∈ t N <;>
                simp [Set.indicator, h1, h2, hAext x]
          _ = ∫⁻ x, A.indicator (1 : (ℕ → MarkovDriver × ℝ) → ℝ≥0∞) x *
                K (x N).1 {y | y.2 ∈ t N} ∂Q := by
              rw [hstep]
              refine lintegral_congr fun x => ?_
              rw [lintegral_const_mul _ (measurable_one.indicator hTm),
                lintegral_indicator_one hTm]
              by_cases h1 : x ∈ A <;> simp [Set.indicator, h1, hAext x]
          _ = ∫⁻ x, A.indicator (1 : (ℕ → MarkovDriver × ℝ) → ℝ≥0∞) x *
                K .D {y | y.2 ∈ t N} ∂Q := by
              refine lintegral_congr_ae ?_
              filter_upwards [hae] with x hx
              rw [hx]
          _ = Q A * K .D {y | y.2 ∈ t N} := by
              rw [lintegral_mul_const _ (measurable_one.indicator hAm),
                lintegral_indicator_one hAm]
          _ = Q A * (K .D).map Prod.snd (t N) := by
              rw [Measure.map_apply measurable_snd (ht N)]
              rfl

/-- From an absorbing `D` state, the genuine rewards are iid with the `D` reward law. -/
theorem map_markovAdditivePath_rewards_of_absorbing (K : Kernel MarkovDriver (MarkovDriver × ℝ))
    [IsMarkovKernel K] (hDU : K .D {y | y.1 = .U} = 0) :
    (markovAdditivePathMeasure K .D).map (fun x n => (x (n + 1)).2) =
      Measure.infinitePi fun _ => (K .D).map Prod.snd := by
  have hF : Measurable fun (x : ℕ → MarkovDriver × ℝ) (n : ℕ) => (x (n + 1)).2 :=
    measurable_pi_iff.mpr fun n => measurable_snd.comp (measurable_pi_apply _)
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hF (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  classical
  set N := s.sup id + 1 with hN
  have hsN : s ⊆ Finset.range N := by
    intro i hi
    have := Finset.le_sup (f := id) hi
    simp only [id] at this
    exact Finset.mem_range.mpr (by omega)
  set t' : ℕ → Set ℝ := fun i => if i ∈ s then t i else Set.univ with ht'
  have ht'm : ∀ i, MeasurableSet (t' i) := by
    intro i
    by_cases h : i ∈ s <;> simp [ht', h, ht i]
  have hpre : (fun (x : ℕ → MarkovDriver × ℝ) (n : ℕ) => (x (n + 1)).2) ⁻¹' Set.pi s t =
      {x | ∀ i < N, (x (i + 1)).2 ∈ t' i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro h i _
      by_cases his : i ∈ s
      · simpa [ht', his] using h i his
      · simp [ht', his]
    · intro h i his
      have := h i (Finset.mem_range.mp (hsN his))
      simpa [ht', his] using this
  rw [hpre, (markovAdditivePath_absorbing_D K hDU t' ht'm N).2]
  have h1 : ∏ i ∈ s, (K .D).map Prod.snd (t i) = ∏ i ∈ s, (K .D).map Prod.snd (t' i) :=
    Finset.prod_congr rfl fun i hi => by simp [ht', hi]
  rw [h1]
  refine (Finset.prod_subset hsN fun i _ his => ?_).symm
  simp only [ht', his, ↓reduceIte]
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-! ### The [CurienHaasKortchemski2015] row-reward series -/

/-- `∑_{i<k} min(i,k-i)`, the `D`-row reward total at degree `k`. -/
def spinalRowSumD (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, min i (k - i)

/-- `∑_{i<k} min(i,k-1-i)`, the `U`-row reward total at degree `k`. -/
def spinalRowSumU (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, min i (k - (i + 1))

private theorem spinalRowSumD_add_two (k : ℕ) :
    spinalRowSumD (k + 2) = spinalRowSumD k + (k + 1) := by
  have h1 : ∀ i ∈ Finset.range (k + 1),
      min (i + 1) (k + 2 - (i + 1)) = min i (k - i) + 1 := by
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show k + 2 - (i + 1) = (k - i) + 1 by omega, Nat.add_min_add_right]
  unfold spinalRowSumD
  rw [Finset.sum_range_succ', Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_range_succ]
  simp

private theorem spinalRowSumD_spec (k : ℕ) : 4 * spinalRowSumD k + k % 2 = k * k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [spinalRowSumD]
    | 1 => simp [spinalRowSumD]
    | k + 2 =>
        have h := ih k (by omega)
        rw [spinalRowSumD_add_two, Nat.add_mod_right]
        nlinarith

private theorem spinalRowSumU_succ (k : ℕ) : spinalRowSumU (k + 1) = spinalRowSumD k := by
  unfold spinalRowSumU spinalRowSumD
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.min_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show k + 1 - (i + 1) = k - i by omega]

private theorem spinalRowSumD_real (k : ℕ) :
    ((4 * spinalRowSumD k + k % 2 + 1 : ℕ) : ℝ) = ((k : ℝ) - 1) ^ 2 + 2 * k := by
  have h : ((4 * spinalRowSumD k + k % 2 : ℕ) : ℝ) = ((k * k : ℕ) : ℝ) := by
    rw [spinalRowSumD_spec]
  rw [Nat.cast_add_one, h]
  push_cast
  ring

private theorem spinalRowSumU_real (k : ℕ) :
    ((4 * spinalRowSumU k + (k + 1) % 2 : ℕ) : ℝ) = ((k : ℝ) - 1) ^ 2 := by
  cases k with
  | zero => simp [spinalRowSumU]
  | succ k =>
      have h : ((4 * spinalRowSumD k + k % 2 : ℕ) : ℝ) = ((k * k : ℕ) : ℝ) := by
        rw [spinalRowSumD_spec]
      rw [spinalRowSumU_succ, show k + 1 + 1 = k + 2 by omega, Nat.add_mod_right, h]
      push_cast
      ring

/-- Under a unit mean and a positive exponential moment, the two [CurienHaasKortchemski2015]
    row-reward series are
`(σ²+e)/4` and `(σ²-e)/4`, where `e` is the even mass. -/
theorem spinalRowSums_toReal (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ = 1) {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun k : ℕ => Real.exp (t * k)) μ) :
    4 * (∑' k : ℕ, (spinalRowSumD k : ℝ≥0∞) * μ {k}).toReal =
        ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ +
          (∑' i : ℕ, μ {2 * i}).toReal ∧
      4 * (∑' k : ℕ, (spinalRowSumU k : ℝ≥0∞) * μ {k}).toReal =
        ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ -
          (∑' i : ℕ, μ {2 * i}).toReal := by
  have hone : ∑' k : ℕ, μ {k} = 1 := by
    have h := lintegral_countable' (μ := μ) (fun _ => (1 : ℝ≥0∞))
    simp only [lintegral_const, measure_univ, mul_one, one_mul] at h
    exact h.symm
  have hE1 : ∑' k : ℕ, (k : ℝ≥0∞) * μ {k} = 1 := by
    rw [← lintegral_countable']
    exact hmean
  have hmeanR : ∫ k, (k : ℝ) ∂μ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun k => Nat.cast_nonneg k)
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast]
    rw [hmean, ENNReal.toReal_one]
  have hsqint : Integrable (fun k : ℕ => ((k : ℝ) - 1) ^ 2) μ := by
    refine (hint.const_mul (4 / t ^ 2 * Real.exp t)).mono'
      (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun k => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ((k : ℝ) - 1) ^ 2 ≤ 4 / t ^ 2 * Real.exp (t * |(k : ℝ) - 1|) := by
      have ha := ht.ne'
      have hz : 0 ≤ t * |(k : ℝ) - 1| / 2 := by positivity
      have hb : t * |(k : ℝ) - 1| / 2 ≤ Real.exp (t * |(k : ℝ) - 1| / 2) := by
        linarith [Real.add_one_le_exp (t * |(k : ℝ) - 1| / 2)]
      have hc : (t * |(k : ℝ) - 1| / 2) ^ 2 ≤ Real.exp (t * |(k : ℝ) - 1|) := by
        calc (t * |(k : ℝ) - 1| / 2) ^ 2 ≤ Real.exp (t * |(k : ℝ) - 1| / 2) ^ 2 :=
              pow_le_pow_left₀ hz hb 2
          _ = Real.exp (t * |(k : ℝ) - 1|) := by rw [sq, ← Real.exp_add]; ring_nf
      have hd : ((k : ℝ) - 1) ^ 2 = 4 / t ^ 2 * (t * |(k : ℝ) - 1| / 2) ^ 2 := by
        rw [← sq_abs ((k : ℝ) - 1)]
        field_simp
        ring
      rw [hd]
      gcongr
    have h2 : Real.exp (t * |(k : ℝ) - 1|) ≤ Real.exp t * Real.exp (t * k) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : |(k : ℝ) - 1| ≤ k + 1 := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    calc ((k : ℝ) - 1) ^ 2 ≤ 4 / t ^ 2 * Real.exp (t * |(k : ℝ) - 1|) := h1
      _ ≤ 4 / t ^ 2 * (Real.exp t * Real.exp (t * k)) := by gcongr
      _ = 4 / t ^ 2 * Real.exp t * Real.exp (t * k) := by ring
  set V : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) - 1) ^ 2) * μ {k} with hV
  have hVeq : V = ENNReal.ofReal (∫ k, ((k : ℝ) - 1) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsqint (ae_of_all _ fun _ => sq_nonneg _),
      lintegral_countable']
  have hVfin : V ≠ ⊤ := by
    rw [hVeq]
    exact ENNReal.ofReal_ne_top
  have hvar : ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ = V.toReal := by
    rw [variance_eq_integral (measurable_of_countable _).aemeasurable, hmeanR, hVeq,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  set e : ℝ≥0∞ := ∑' i : ℕ, μ {2 * i} with he
  set o : ℝ≥0∞ := ∑' i : ℕ, μ {2 * i + 1} with ho
  have heo : e + o = 1 := by
    rw [he, ho, tsum_even_add_odd (f := fun k : ℕ => μ {k}) ENNReal.summable ENNReal.summable,
      hone]
  have hOdd : ∑' k : ℕ, ((k % 2 : ℕ) : ℝ≥0∞) * μ {k} = o := by
    rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable, ho]
    have h0 : ∀ i : ℕ, (((2 * i) % 2 : ℕ) : ℝ≥0∞) * μ {2 * i} = 0 := fun i => by
      simp [Nat.mul_mod_right]
    have h1 : ∀ i : ℕ, (((2 * i + 1) % 2 : ℕ) : ℝ≥0∞) * μ {2 * i + 1} =
        μ {2 * i + 1} := fun i => by rw [show (2 * i + 1) % 2 = 1 by omega]; simp
    simp only [h0, h1, tsum_zero, zero_add]
  have hEven : ∑' k : ℕ, (((k + 1) % 2 : ℕ) : ℝ≥0∞) * μ {k} = e := by
    rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable, he]
    have h0 : ∀ i : ℕ, (((2 * i + 1) % 2 : ℕ) : ℝ≥0∞) * μ {2 * i} = μ {2 * i} :=
      fun i => by rw [show (2 * i + 1) % 2 = 1 by omega]; simp
    have h1 : ∀ i : ℕ, (((2 * i + 1 + 1) % 2 : ℕ) : ℝ≥0∞) * μ {2 * i + 1} = 0 :=
      fun i => by rw [show (2 * i + 1 + 1) % 2 = 0 by omega]; simp
    simp only [h0, h1, tsum_zero, add_zero]
  set LD : ℝ≥0∞ := ∑' k : ℕ, (spinalRowSumD k : ℝ≥0∞) * μ {k} with hLD
  set LU : ℝ≥0∞ := ∑' k : ℕ, (spinalRowSumU k : ℝ≥0∞) * μ {k} with hLU
  have hIdD : 4 * LD + o + 1 = V + 2 := by
    calc 4 * LD + o + 1
        = ∑' k : ℕ, ((4 * spinalRowSumD k + k % 2 + 1 : ℕ) : ℝ≥0∞) * μ {k} := by
          rw [hLD, ← hOdd, ← hone, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add,
            ← ENNReal.tsum_add]
          refine tsum_congr fun k => ?_
          push_cast
          ring
      _ = ∑' k : ℕ, (ENNReal.ofReal (((k : ℝ) - 1) ^ 2) * μ {k} +
            2 * ((k : ℝ≥0∞) * μ {k})) := by
          refine tsum_congr fun k => ?_
          rw [← ENNReal.ofReal_natCast, spinalRowSumD_real, ENNReal.ofReal_add (sq_nonneg _)
            (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
            ENNReal.ofReal_ofNat]
          ring
      _ = V + 2 := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hE1, mul_one]
  have hIdU : 4 * LU + e = V := by
    calc 4 * LU + e
        = ∑' k : ℕ, ((4 * spinalRowSumU k + (k + 1) % 2 : ℕ) : ℝ≥0∞) * μ {k} := by
          rw [hLU, ← hEven, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun k => ?_
          push_cast
          ring
      _ = V := by
          refine tsum_congr fun k => ?_
          rw [← ENNReal.ofReal_natCast, spinalRowSumU_real]
  have hofin : o ≠ ⊤ := by
    intro h
    rw [h] at heo
    simp at heo
  have hefin : e ≠ ⊤ := by
    intro h
    rw [h] at heo
    simp at heo
  have hDfin : 4 * LD ≠ ⊤ := by
    intro h
    apply hVfin
    have : V + 2 = ⊤ := by rw [← hIdD, h]; simp
    simpa using this
  have hUfin : 4 * LU ≠ ⊤ := by
    intro h
    apply hVfin
    rw [← hIdU, h]
    simp
  have hDR : 4 * LD.toReal + o.toReal + 1 = V.toReal + 2 := by
    have := congrArg ENNReal.toReal hIdD
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hDfin, hofin⟩) ENNReal.one_ne_top,
      ENNReal.toReal_add hDfin hofin, ENNReal.toReal_mul,
      ENNReal.toReal_add hVfin (by simp)] at this
    simpa using this
  have hUR : 4 * LU.toReal + e.toReal = V.toReal := by
    have := congrArg ENNReal.toReal hIdU
    rw [ENNReal.toReal_add hUfin hefin, ENNReal.toReal_mul] at this
    simpa using this
  have heoR : e.toReal + o.toReal = 1 := by
    have := congrArg ENNReal.toReal heo
    rwa [ENNReal.toReal_add hefin hofin, ENNReal.toReal_one] at this
  rw [hvar]
  constructor <;> linarith

end BGW.Combinatorics.Dissection.Internal
