/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.StoppedClockConvergence
public import BGW.Probability.TimeChange.AbsorptionTail
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Defs
import BGW.Probability.TimeChange.AbsorbedConvergenceAux
import BGW.Probability.WeakConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Compact-horizon cap removal after exponential time change

The stopped-power supermartingale for a canonical discrete-time Markov chain gives a uniform
high-before-low estimate through the low-entrance restart decomposition. Absorbed exponential
paths on `D H ℝ` admit deterministic and probabilistic cap comparisons. Billingsley approximation
then gives conditional weak cap removal on each fixed compact horizon.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction ProbabilityTheory

namespace BGW.Probability.TimeChange

open BGW.Skorokhod AbsorbedConvergenceAux Preorder

/-- Strict first crossing of `Ici N` before first entrance into `Iic K`. A high hit with no low
hit satisfies the predicate; if neither set is hit, it is false. -/
def highBeforeLow {Ω : Type*} (X : ℕ → Ω → ℕ) (K N : ℕ) (ω : Ω) : Prop :=
  hittingAfter X (Ici N) 0 ω < hittingAfter X (Iic K) 0 ω
/-- The history-independent trajectory kernel associated to a one-step kernel on `ℕ`. -/
private noncomputable def canonicalChainKernel (P : Kernel ℕ ℕ) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, ℕ) ℕ :=
  P.comap (fun x : Π _i : Finset.Iic n, ℕ => x ⟨n, by simp⟩)
    (measurable_pi_apply (⟨n, by simp⟩ : Finset.Iic n))
private instance canonicalChainKernel_isMarkov (P : Kernel ℕ ℕ) [IsMarkovKernel P] (n : ℕ) :
    IsMarkovKernel (canonicalChainKernel P n) := by
  unfold canonicalChainKernel
  infer_instance
/-- The Ionescu--Tulcea law of the canonical chain started deterministically at `i`. -/
@[no_expose]
noncomputable def canonicalChainMeasure (P : Kernel ℕ ℕ) [IsMarkovKernel P] (i : ℕ) :
    Measure (ℕ → ℕ) :=
  Kernel.trajMeasure (X := fun _ : ℕ => ℕ) (Measure.dirac i) (canonicalChainKernel P)
instance canonicalChainMeasure_isProbability (P : Kernel ℕ ℕ) [IsMarkovKernel P] (i : ℕ) :
    IsProbabilityMeasure (canonicalChainMeasure P i) := by
  unfold canonicalChainMeasure
  infer_instance
private theorem canonicalChainMeasure_eq_traj (P : Kernel ℕ ℕ) [IsMarkovKernel P] (i : ℕ) :
    canonicalChainMeasure P i =
      Kernel.traj (X := fun _ : ℕ => ℕ) (canonicalChainKernel P) 0 (fun _ => i) := by
  rw [canonicalChainMeasure, Kernel.trajMeasure, Measure.map_dirac,
    Measure.dirac_bind (Kernel.measurable _)]
  rfl

/-- The canonical trajectory law starts almost surely at its prescribed initial state. -/
theorem ae_apply_zero_canonicalChainMeasure (P : Kernel ℕ ℕ) [IsMarkovKernel P] (i : ℕ) :
    ∀ᵐ ω ∂canonicalChainMeasure P i, ω 0 = i := by
  have htraj (a : Π _i : Finset.Iic 0, ℕ) :
      Measure.map (fun ω : ℕ → ℕ => ω 0)
        (Kernel.traj (X := fun _ : ℕ => ℕ) (canonicalChainKernel P) 0 a) =
      Measure.dirac (a ⟨0, by simp⟩) := by
    have hcomp : (fun ω : ℕ → ℕ => ω 0) =
        (fun x : Π _i : Finset.Iic 0, ℕ => x ⟨0, by simp⟩) ∘ Preorder.frestrictLe 0 := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self]
    exact Measure.map_dirac _
  have hmap : (canonicalChainMeasure P i).map (fun ω => ω 0) = Measure.dirac i := by
    rw [canonicalChainMeasure_eq_traj, htraj]
  have h : ∀ᵐ x ∂Measure.dirac i, x = i :=
    ae_dirac_iff (MeasurableSet.singleton i) |>.mpr rfl
  rw [← hmap] at h
  exact ae_map_iff (measurable_pi_apply 0).aemeasurable
    measurableSet_eq |>.mp h
/-- For positive `η` and `n`, the natural ceiling of `η * n` used for high crossing events.
The threshold is `1` when `n = 0` or `η ≤ 0`. -/
noncomputable def chainHighLevel (η : ℝ) (n : ℕ) : ℕ :=
  max 1 (Nat.ceil (η * n))
/-- Adapted integrability and one-step set-integral drift before entrance give the stopped-power
supermartingale. -/
theorem supermartingale_stoppedProcess_rpow_of_setIntegral_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℕ} {β : ℝ} {M : ℕ}
    (hadapted : StronglyAdapted ℱ X)
    (hint : ∀ k, Integrable
      (stoppedProcess (fun j ω => (X j ω : ℝ) ^ β) (hittingAfter X (Iic M) 0) k) μ)
    (hdrift : ∀ k s, MeasurableSet[ℱ k] s →
      s ⊆ {ω | (k : WithTop ℕ) < hittingAfter X (Iic M) 0 ω} →
        ∫ ω in s, (X (k + 1) ω : ℝ) ^ β ∂μ ≤ ∫ ω in s, (X k ω : ℝ) ^ β ∂μ) :
    Supermartingale
      (stoppedProcess (fun k ω => (X k ω : ℝ) ^ β) (hittingAfter X (Iic M) 0)) ℱ μ := by
  let Z := stoppedProcess (fun k ω => (X k ω : ℝ) ^ β) (hittingAfter X (Iic M) 0)
  have hτ : IsStoppingTime ℱ (hittingAfter X (Iic M) 0) :=
    hadapted.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hmeas (k : ℕ) : StronglyMeasurable[ℱ k] (fun ω => (X k ω : ℝ) ^ β) := by
    apply StronglyMeasurable.comp_measurable
      (measurable_of_countable (fun n : ℕ => (n : ℝ) ^ β)).stronglyMeasurable
    exact (hadapted k).measurable
  have hprog : IsStronglyProgressive ℱ (fun k ω => (X k ω : ℝ) ^ β) :=
    (show StronglyAdapted ℱ (fun k ω => (X k ω : ℝ) ^ β) from
      fun k => hmeas k).isStronglyProgressive_of_discrete
  have hadZ : StronglyAdapted ℱ Z := hprog.stronglyAdapted_stoppedProcess hτ
  suffices Submartingale (-Z) ℱ μ by
    have hneg := this.neg
    simpa only [neg_neg] using hneg
  apply submartingale_of_setIntegral_le hadZ.neg (fun k => (hint k).neg)
  intro k j hkj s hs
  obtain rfl | hkj := hkj.eq_or_lt
  · rfl
  have hj : j = k + (j - k) := by omega
  rw [hj]
  suffices ∀ d : ℕ, ∫ ω in s, -Z k ω ∂μ ≤ ∫ ω in s, -Z (k + d) ω ∂μ by
    simpa using this (j - k)
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
      apply ih.trans
      rw [integral_neg, integral_neg, neg_le_neg_iff]
      let a := {ω | (((k + d : ℕ) : WithTop ℕ)) < hittingAfter X (Iic M) 0 ω}
      have hs' : MeasurableSet[ℱ (k + d)] s := ℱ.mono (Nat.le_add_right k d) _ hs
      have ha : MeasurableSet[ℱ (k + d)] a := by
        have hset : a =
            {ω | hittingAfter X (Iic M) 0 ω ≤ ((k + d : ℕ) : WithTop ℕ)}ᶜ := by
          ext ω
          simp only [a, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, Nat.cast_add]
        rw [hset]
        exact (hτ (k + d)).compl
      have hmeasS : MeasurableSet (s ∩ a) := ℱ.le _ _ (hs'.inter ha)
      have hsplit (r : ℕ) :
          ∫ ω in s, Z r ω ∂μ =
            (∫ ω in s ∩ a, Z r ω ∂μ) + ∫ ω in s \ a, Z r ω ∂μ := by
        rw [← integral_inter_add_sdiff (ℱ.le _ _ ha) (hint r).integrableOn]
      rw [show k + (d + 1) = k + d + 1 by omega,
        hsplit (k + d), hsplit (k + d + 1)]
      apply add_le_add
      · calc
          ∫ ω in s ∩ a, Z (k + d + 1) ω ∂μ =
              ∫ ω in s ∩ a, (X (k + d + 1) ω : ℝ) ^ β ∂μ := by
            apply setIntegral_congr_ae hmeasS
            filter_upwards with ω
            intro hω
            apply stoppedProcess_eq_of_le
            have haω : (((k + d : ℕ) : WithTop ℕ)) < hittingAfter X (Iic M) 0 ω := hω.2
            cases hval : hittingAfter X (Iic M) 0 ω with
            | top => exact le_top
            | coe m =>
                rw [hval] at haω
                have hkm : k + d < m := WithTop.coe_lt_coe.mp
                  (show ((k + d : ℕ) : WithTop ℕ) < (m : WithTop ℕ) from haω)
                exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt hkm)
          _ ≤ ∫ ω in s ∩ a, (X (k + d) ω : ℝ) ^ β ∂μ :=
            hdrift (k + d) (s ∩ a) (hs'.inter ha) inter_subset_right
          _ = ∫ ω in s ∩ a, Z (k + d) ω ∂μ := by
            symm
            apply setIntegral_congr_ae hmeasS
            filter_upwards with ω
            intro hω
            have haω : (((k + d : ℕ) : WithTop ℕ)) < hittingAfter X (Iic M) 0 ω := hω.2
            exact stoppedProcess_eq_of_le haω.le
      · apply le_of_eq
        apply setIntegral_congr_ae (μ := μ)
          ((ℱ.le _ _ hs').diff (ℱ.le _ _ ha))
        filter_upwards with ω
        intro hω
        have hle : hittingAfter X (Iic M) 0 ω ≤ (k + d : ℕ) := by
          exact le_of_not_gt hω.2
        have hstep : hittingAfter X (Iic M) 0 ω ≤ (k + d + 1 : ℕ) :=
          hle.trans (by exact_mod_cast Nat.le_succ _)
        simp only [Z]
        have e1 := stoppedProcess_eq_of_ge
          (u := fun k ω => (X k ω : ℝ) ^ β) hstep
        have e2 := stoppedProcess_eq_of_ge
          (u := fun k ω => (X k ω : ℝ) ^ β) hle
        exact e1.trans e2.symm
local notation "history" => frestrictLe (π := fun _ : ℕ => ℕ)
local notation "ChainFiltration" => Filtration.piLE (X := fun _ : ℕ => ℕ)

private theorem restrict_canonicalChain {P : Kernel ℕ ℕ} [IsMarkovKernel P] (i k : ℕ)
    {A : Set (Π _ : Finset.Iic k, ℕ)} (hA : MeasurableSet A) :
    (canonicalChainMeasure P i).restrict (history k ⁻¹' A) =
      Kernel.traj (X := fun _ : ℕ => ℕ) (canonicalChainKernel P) k ∘ₘ
        (((canonicalChainMeasure P i).map (history k)).restrict A) := by
  rw [canonicalChainMeasure_eq_traj, Kernel.traj_map_frestrictLe_apply]
  exact restrict_traj (Nat.zero_le k) (fun _ => i) hA

private theorem setLIntegral_chain_succ_le {P : Kernel ℕ ℕ} [IsMarkovKernel P] {β : ℝ}
    {i M k : ℕ} {s : Set (ℕ → ℕ)} (hs : MeasurableSet[ChainFiltration k] s)
    (hstate : ∀ ω ∈ s, M < ω k)
    (hint : ∀ j, M < j → Integrable (fun z : ℕ => (z : ℝ) ^ β) (P j))
    (hdrift : ∀ j, M < j → ∫ z, (z : ℝ) ^ β ∂(P j) ≤ (j : ℝ) ^ β) :
    (∫⁻ ω in s, ENNReal.ofReal ((ω (k + 1) : ℝ) ^ β) ∂canonicalChainMeasure P i) ≤
      ∫⁻ ω in s, ENNReal.ofReal ((ω k : ℝ) ^ β) ∂canonicalChainMeasure P i := by
  rw [Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  let last := fun x : Π _ : Finset.Iic k, ℕ => x ⟨k, by simp⟩
  let f (z : ℕ) := ENNReal.ofReal ((z : ℝ) ^ β)
  have hf : Measurable f := measurable_of_countable _
  let next (ω : ℕ → ℕ) := ω (k + 1)
  have hnext : Measurable next := measurable_pi_apply _
  have hlast : Measurable last := measurable_pi_apply (X := fun _ : Finset.Iic k => ℕ) _
  change (∫⁻ ω in history k ⁻¹' A, (f ∘ next) ω ∂canonicalChainMeasure P i) ≤
    ∫⁻ ω in history k ⁻¹' A, (f ∘ last) (history k ω) ∂canonicalChainMeasure P i
  rw [← setLIntegral_map hA (hf.comp hlast) (measurable_frestrictLe (X := fun _ : ℕ => ℕ) k)]
  rw [restrict_canonicalChain i k hA,
    Measure.lintegral_bind (Kernel.aemeasurable _) (hf.comp hnext).aemeasurable]
  apply setLIntegral_mono' hA
  intro x hx
  change (∫⁻ ω, (f ∘ next) ω ∂
    Kernel.traj (X := fun _ : ℕ => ℕ) (canonicalChainKernel P) k x) ≤ f (last x)
  rw [lintegral_comp hf hnext, ← Kernel.map_apply _ hnext, Kernel.map_traj_succ_self]
  change (∫⁻ z, f z ∂P (last x)) ≤ f (last x)
  obtain ⟨ω, rfl⟩ := Subtype.surjective_restrict (β := fun _ : ℕ => ℕ)
    (fun l => l ∈ Finset.Iic k) x
  have hxM : M < ω k := hstate ω hx
  change (∫⁻ z, ENNReal.ofReal ((z : ℝ) ^ β) ∂P (ω k)) ≤
    ENNReal.ofReal ((ω k : ℝ) ^ β)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint _ hxM)
    (ae_of_all _ fun z => Real.rpow_nonneg (Nat.cast_nonneg z) β)]
  exact ENNReal.ofReal_le_ofReal (hdrift _ hxM)

/-- A finite one-step power moment and nonpositive drift above the entrance level give
a supermartingale stopped at entrance. -/
theorem supermartingale_stoppedProcess_rpow_of_kernel
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {β : ℝ} (M i : ℕ)
    (hint : ∀ j, M < j → Integrable (fun k : ℕ => (k : ℝ) ^ β) (P j))
    (hdrift : ∀ j, M < j → ∫ k, (k : ℝ) ^ β ∂(P j) ≤ (j : ℝ) ^ β) :
    Supermartingale
      (stoppedProcess (fun k ω => (ω k : ℝ) ^ β)
        (hittingAfter (fun k ω => ω k) (Iic M) 0))
      (Filtration.piLE (X := fun _ : ℕ => ℕ)) (canonicalChainMeasure P i) := by
  let μ := canonicalChainMeasure P i
  let τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0
  let f (k : ℕ) (ω : ℕ → ℕ) := (ω k : ℝ) ^ β
  let Z := stoppedProcess f τ
  have hτ : IsStoppingTime ChainFiltration τ := isStoppingTime_chain_hit
  have hf : ∀ k, Measurable (f k) := fun k =>
    (measurable_of_countable (fun j : ℕ => (j : ℝ) ^ β)).comp (measurable_pi_apply k)
  have hnonneg (k : ℕ) (ω : ℕ → ℕ) : 0 ≤ f k ω :=
    Real.rpow_nonneg (Nat.cast_nonneg _) β
  have hbefore (k : ℕ) {ω : ℕ → ℕ} (hω : (k : WithTop ℕ) < τ ω) : M < ω k :=
    lt_of_not_ge (notMem_of_lt_hittingAfter hω (Nat.zero_le k))
  have hstep {k : ℕ} {ω : ℕ → ℕ} (hω : (k : WithTop ℕ) < τ ω) :
      ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
    cases hval : τ ω with
    | top => exact le_top
    | coe l =>
        rw [hval] at hω
        exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hω))
  have hlocal {k : ℕ} {s : Set (ℕ → ℕ)} (hs : MeasurableSet[ChainFiltration k] s)
      (hsub : ∀ ω ∈ s, (k : WithTop ℕ) < τ ω) (hI : IntegrableOn (f k) s μ) :
      IntegrableOn (f (k + 1)) s μ ∧
        (∫ ω in s, f (k + 1) ω ∂μ) ≤ ∫ ω in s, f k ω ∂μ := by
    have hle := setLIntegral_chain_succ_le hs
      (fun ω hω => hbefore k (hsub ω hω)) hint hdrift (i := i)
    change (∫⁻ ω in s, ENNReal.ofReal (f (k + 1) ω) ∂μ) ≤
      ∫⁻ ω in s, ENNReal.ofReal (f k ω) ∂μ at hle
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (hnonneg k))] at hle
    have hIf : IntegrableOn (f (k + 1)) s μ :=
      (lintegral_ofReal_ne_top_iff_integrable (hf _).aestronglyMeasurable
        (ae_of_all _ (hnonneg _))).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
    rw [← ofReal_integral_eq_lintegral_ofReal hIf (ae_of_all _ (hnonneg _))] at hle
    exact ⟨hIf, (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg (hnonneg k))).mp hle⟩
  have hI : ∀ k, Integrable (Z k) μ := by
    intro k
    induction k with
    | zero =>
      have hzero : Z 0 = f 0 := funext fun ω =>
        stoppedProcess_eq_of_le (show ((0 : ℕ) : WithTop ℕ) ≤ τ ω from bot_le)
      rw [hzero]
      exact (integrable_const ((i : ℝ) ^ β)).congr (by
        filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with ω hω
        simp [f, hω])
    | succ k ih =>
      let s := {ω | (k : WithTop ℕ) < τ ω}
      have hs : MeasurableSet[ChainFiltration k] s := (hτ.measurableSet_le k).compl.congr
        (by ext ω; simp [s])
      have hsm := (ChainFiltration).le k _ hs
      have hnow : EqOn (Z k) (f k) s := fun _ h =>
        stoppedProcess_eq_of_le (show (k : WithTop ℕ) ≤ τ _ from le_of_lt h)
      have hnext : EqOn (f (k + 1)) (Z (k + 1)) s := fun _ h =>
        (stoppedProcess_eq_of_le (hstep h)).symm
      have hflat : EqOn (Z k) (Z (k + 1)) sᶜ := by
        intro ω hω
        have ht : τ ω ≤ (k : WithTop ℕ) := le_of_not_gt hω
        have hts : τ ω ≤ ((k + 1 : ℕ) : WithTop ℕ) :=
          ht.trans (WithTop.coe_le_coe.mpr (Nat.le_succ k))
        exact (stoppedProcess_eq_of_ge ht).trans (stoppedProcess_eq_of_ge hts).symm
      have hsI := (hlocal hs (fun _ h => h) (ih.integrableOn.congr_fun hnow hsm)).1
      rw [← integrableOn_univ, ← union_compl_self s, integrableOn_union]
      exact ⟨hsI.congr_fun hnext hsm, ih.integrableOn.congr_fun hflat hsm.compl⟩
  apply supermartingale_stoppedProcess_rpow_of_setIntegral_le stronglyAdapted_chain hI
  intro k s hs hsub
  apply (hlocal hs (fun _ h => hsub h) ?_).2
  refine (hI k).integrableOn.congr_fun ?_ ((ChainFiltration).le k _ hs)
  intro ω hω
  exact stoppedProcess_eq_of_le (show (k : WithTop ℕ) ≤ τ ω from le_of_lt (hsub hω))

/-- Package the uncapped absorbed exponential time change on a compact horizon. The path takes
the cemetery value zero at and after the exponential-clock lifetime. Decay of `x` to `-∞` gives
left limit zero at a finite lifetime. For `H < 0`, the time domain is empty. -/
noncomputable def absorbedExpPath (x : DLoc) (γ : ℝ)
    (hdecay : Tendsto x.1 atTop atBot) (H : ℝ) : D H ℝ where
  toFun t := absorbedExponentialTimeChange γ x.1 t.1
  isCadlag' := by
    exact isCadlag_absorbedExponentialTimeChange x γ hdecay H
/-- Evaluation of the packaged absorbed path. -/
theorem absorbedExpPath_apply (x : DLoc) (γ : ℝ)
    (hdecay : Tendsto x.1 atTop atBot) (H : ℝ) (t : Set.Icc (0 : ℝ) H) :
    absorbedExpPath x γ hdecay H t = absorbedExponentialTimeChange γ x.1 t.1 := by
  rfl
/-- Measurability of a random absorbed path for the Borel sigma-algebra of the `J₁` topology. -/
theorem measurable_absorbedExpPath {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → DLoc} (hx : Measurable x) (γ : ℝ)
    (hdecay : ∀ ω, Tendsto (x ω).1 atTop atBot) (H : ℝ) :
    Measurable (fun ω => absorbedExpPath (x ω) γ (hdecay ω) H) := by
  apply measurable_path_of_eval
  intro t
  have hev : Measurable (fun p : DLoc × ℝ≥0 => p.1.1 p.2) :=
    BGW.Skorokhod.DLoc.measurable_eval₂
  have hξ : Measurable (fun p : Ω × ℝ≥0 => (x p.1).1 p.2) := by
    simpa only [Function.comp_def] using hev.comp
      ((hx.comp measurable_fst).prodMk measurable_snd)
  simpa only [absorbedExpPath_apply] using measurable_absorbedExponentialTimeChange_apply hξ
    (fun ω => exponentialClockLocallyIntegrable_of_isCadlag (x ω).2) t.1
/-- Measurability of the existing stopped path, needed to feed capped laws to approximation. -/
theorem measurable_stoppedExpPath {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → DLoc} (hx : Measurable x) (γ : ℝ) (T : ℝ≥0) (H : ℝ) :
    Measurable (fun ω => stoppedExpPath (x ω) γ (x ω).1
      (exponentialClockLocallyIntegrable_of_isCadlag (x ω).2) T H) := by
  apply measurable_path_of_eval
  intro t
  have hev : Measurable (fun p : DLoc × ℝ≥0 => p.1.1 p.2) :=
    BGW.Skorokhod.DLoc.measurable_eval₂
  have hξ : Measurable (fun p : Ω × ℝ≥0 => (x p.1).1 p.2) := by
    simpa only [Function.comp_def] using hev.comp
      ((hx.comp measurable_fst).prodMk measurable_snd)
  simpa only [stoppedExpPath_self_apply] using measurable_stoppedExponentialTimeChange_apply hξ
    (fun ω => exponentialClockLocallyIntegrable_of_isCadlag (x ω).2) T t.1
/-- The uniform distance bounds the `D H ℝ` `J₁` distance through `dist_le_iSup_dist`.
Once every raw time after `T` has exponential value at most `η`, all differing values are
bounded by `η`.
At `T = 0`, the capped path is constant at its initial value. -/
theorem dist_absorbedExpPath_stoppedExpPath_le {H η : ℝ}
    (x : DLoc) (γ : ℝ) (hdecay : Tendsto x.1 atTop atBot) (T : ℝ≥0)
    (htail : ∀ u : ℝ≥0, T ≤ u → Real.exp (x.1 u) ≤ η) :
    dist (absorbedExpPath x γ hdecay H)
      (stoppedExpPath x γ x.1 (exponentialClockLocallyIntegrable_of_isCadlag x.2) T H) ≤
        η := by
  let hloc : exponentialClockLocallyIntegrable γ x.1 :=
    exponentialClockLocallyIntegrable_of_isCadlag x.2
  have hη : 0 ≤ η := (Real.exp_nonneg _).trans (htail T le_rfl)
  by_cases hH : 0 ≤ H
  swap
  · rw [dist_eq_j1Dist]
    simpa [j1Dist, lt_of_not_ge hH] using hη
  let _ : Nonempty (Set.Icc (0 : ℝ) H) := ⟨⟨0, le_rfl, hH⟩⟩
  apply (dist_le_iSup_dist _ _).trans
  apply ciSup_le
  intro t
  by_cases hlive : ENNReal.ofReal t.1 < exponentialClockLifetime γ x.1
  swap
  · have hdead : exponentialClockLifetime γ x.1 ≤ ENNReal.ofReal t.1 := le_of_not_gt hlive
    have htop : exponentialClockInverse γ x.1 t.1 = ⊤ := by
      by_contra hfin
      have hclock := exponentialClock_exponentialClockInverse hloc t.2.1 hfin
      have hlt : t.1 < exponentialClock γ x.1
          ((exponentialClockInverse γ x.1 t.1).toNNReal + 1) := by
        calc
          t.1 = exponentialClock γ x.1 (exponentialClockInverse γ x.1 t.1).toNNReal :=
            hclock.symm
          _ < _ := strictMono_exponentialClock hloc (lt_add_one _)
      have hle : exponentialClock γ x.1
          ((exponentialClockInverse γ x.1 t.1).toNNReal + 1) ≤ t.1 := by
        apply (ENNReal.ofReal_le_ofReal_iff t.2.1).mp
        exact (le_iSup
          (fun u : ℝ≥0 => ENNReal.ofReal (exponentialClock γ x.1 u)) _).trans hdead
      exact (not_lt_of_ge hle) hlt
    have hB : boundedExponentialClockInverse γ x.1 T t.1 = T := by
      rw [boundedExponentialClockInverse, htop]
      simp
    rw [absorbedExpPath_apply, stoppedExpPath_self_apply,
      absorbedExponentialTimeChange_eq_zero hdead, stoppedExponentialTimeChange, hB]
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Real.exp_nonneg _)] using
      htail T le_rfl
  · have hfin := exponentialClockInverse_ne_top hlive
    by_cases hAT : (exponentialClockInverse γ x.1 t.1).toNNReal ≤ T
    · have hA : exponentialClockInverse γ x.1 t.1 ≤ (T : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hfin]
        exact_mod_cast hAT
      have hB : boundedExponentialClockInverse γ x.1 T t.1 =
          (exponentialClockInverse γ x.1 t.1).toNNReal := by
        rw [boundedExponentialClockInverse, min_eq_left hA]
      rw [absorbedExpPath_apply, stoppedExpPath_self_apply,
        absorbedExponentialTimeChange_eq_exp hlive, stoppedExponentialTimeChange, hB,
        dist_self]
      exact hη
    · have hTA : T < (exponentialClockInverse γ x.1 t.1).toNNReal := lt_of_not_ge hAT
      have hA : (T : ℝ≥0∞) ≤ exponentialClockInverse γ x.1 t.1 := by
        rw [← ENNReal.coe_toNNReal hfin]
        exact_mod_cast hTA.le
      have hB : boundedExponentialClockInverse γ x.1 T t.1 = T := by
        rw [boundedExponentialClockInverse, min_eq_right hA, ENNReal.toNNReal_coe]
      rw [absorbedExpPath_apply, stoppedExpPath_self_apply,
        absorbedExponentialTimeChange_eq_exp hlive, stoppedExponentialTimeChange, hB,
        Real.dist_eq, abs_le]
      have h1 := htail (exponentialClockInverse γ x.1 t.1).toNNReal hTA.le
      have h2 := htail T le_rfl
      constructor <;> linarith [Real.exp_pos (x.1 (exponentialClockInverse γ x.1 t.1).toNNReal),
        Real.exp_pos (x.1 T)]
/-- Pathwise crossing decomposition at the first entrance into `Iic M`, for `K ≤ M < N`.
The restart interface of [BertoinKortchemski2016] retains `M < N` so the low and high sets
are disjoint. -/
@[nolint unusedArguments]
theorem restart_highBeforeLow {Ω : Type*} (X : ℕ → Ω → ℕ) {K M N : ℕ}
    (hKM : K ≤ M) (_hMN : M < N) (ω : Ω) :
    highBeforeLow X K N ω ↔
      highBeforeLow X M N ω ∨
        ∃ k : ℕ, hittingAfter X (Iic M) 0 ω = (k : WithTop ℕ) ∧
          ∃ j : ℕ, K < j ∧ j ≤ M ∧ X k ω = j ∧
            highBeforeLow (fun n ω => X (k + n) ω) K N ω := by
  have hKsub : Iic K ⊆ Iic M := Iic_subset_Iic.mpr hKM
  have hshiftLow (k : ℕ) (hk : hittingAfter X (Iic M) 0 ω = (k : WithTop ℕ)) :
      hittingAfter X (Iic K) 0 ω =
        hittingAfter (fun n ω => X (k + n) ω) (Iic K) 0 ω + (k : WithTop ℕ) := by
    apply hittingAfter_shift_of_notMem X (Iic K) k ω
    intro l hl hlmem
    have hlt : (l : WithTop ℕ) < hittingAfter X (Iic M) 0 ω := by rw [hk]; exact_mod_cast hl
    exact notMem_of_lt_hittingAfter hlt (Nat.zero_le l) (hKsub hlmem)
  have hshiftHigh (k : ℕ) (hk : hittingAfter X (Iic M) 0 ω = (k : WithTop ℕ))
      (hMle : hittingAfter X (Iic M) 0 ω ≤ hittingAfter X (Ici N) 0 ω) :
      hittingAfter X (Ici N) 0 ω =
        hittingAfter (fun n ω => X (k + n) ω) (Ici N) 0 ω + (k : WithTop ℕ) := by
    apply hittingAfter_shift_of_notMem X (Ici N) k ω
    intro l hl hlmem
    have hNle : hittingAfter X (Ici N) 0 ω ≤ (l : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le l) hlmem
    have hlt : (l : WithTop ℕ) < hittingAfter X (Iic M) 0 ω := by
      rw [hk]
      exact_mod_cast hl
    exact (not_le_of_gt hlt) (hMle.trans hNle)
  constructor
  · intro h
    by_cases hd : hittingAfter X (Ici N) 0 ω < hittingAfter X (Iic M) 0 ω
    · exact Or.inl hd
    · have hMle : hittingAfter X (Iic M) 0 ω ≤ hittingAfter X (Ici N) 0 ω := le_of_not_gt hd
      have hMtop : hittingAfter X (Iic M) 0 ω ≠ ⊤ := (hMle.trans_lt (h.trans_le le_top)).ne
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hMtop
      right
      refine ⟨k, hk.symm, X k ω, ?_, ?_, rfl, ?_⟩
      · have hkK : (k : WithTop ℕ) < hittingAfter X (Iic K) 0 ω :=
          hk.le.trans_lt (hMle.trans_lt h)
        have hnot := notMem_of_lt_hittingAfter hkK (Nat.zero_le k)
        exact lt_of_not_ge fun hle => hnot hle
      · have hmem := hittingAfter_mem_set_of_ne_top hMtop
        rw [← hk] at hmem
        exact hmem
      · change hittingAfter (fun n ω => X (k + n) ω) (Ici N) 0 ω <
          hittingAfter (fun n ω => X (k + n) ω) (Iic K) 0 ω
        have hNeq := hshiftHigh k hk.symm hMle
        have hKeq := hshiftLow k hk.symm
        change hittingAfter X (Ici N) 0 ω < hittingAfter X (Iic K) 0 ω at h
        rw [hNeq, hKeq] at h
        exact (WithTop.add_lt_add_iff_right WithTop.coe_ne_top).mp h
  · rintro (hd | ⟨k, hk, j, hKj, hjM, hj, hrestart⟩)
    · exact hd.trans_le (hittingAfter_apply_anti X 0 ω hKsub)
    · by_cases hd : hittingAfter X (Ici N) 0 ω < hittingAfter X (Iic M) 0 ω
      · exact hd.trans_le (hittingAfter_apply_anti X 0 ω hKsub)
      · have hMle : hittingAfter X (Iic M) 0 ω ≤ hittingAfter X (Ici N) 0 ω :=
          le_of_not_gt hd
        have hNeq := hshiftHigh k hk hMle
        have hKeq := hshiftLow k hk
        change hittingAfter X (Ici N) 0 ω < hittingAfter X (Iic K) 0 ω
        rw [hNeq, hKeq]
        exact (WithTop.add_lt_add_iff_right WithTop.coe_ne_top).mpr hrestart
private theorem canonicalChain_shift_inter {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    (i k j : ℕ) {s B : Set (ℕ → ℕ)} (hs : MeasurableSet[ChainFiltration k] s)
    (hj : ∀ ω ∈ s, ω k = j) (hB : MeasurableSet B) :
    canonicalChainMeasure P i (s ∩ (fun ω n => ω (k + n)) ⁻¹' B) =
      canonicalChainMeasure P i s * canonicalChainMeasure P j B := by
  rw [Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  have hshift : Measurable (fun (ω : ℕ → ℕ) n => ω (k + n)) :=
    Measurable.of_eval fun n => measurable_pi_apply (k + n)
  rw [Set.inter_comm, ← Measure.restrict_apply (hB.preimage hshift),
    restrict_canonicalChain i k hA, Measure.bind_apply (hB.preimage hshift) (Kernel.aemeasurable _)]
  calc
    _ = ∫⁻ _x in A, canonicalChainMeasure P j B ∂
        (canonicalChainMeasure P i).map (history k) := by
      apply setLIntegral_congr_fun hA
      intro x hx
      obtain ⟨ω, rfl⟩ := Subtype.surjective_restrict (β := fun _ : ℕ => ℕ)
        (fun l => l ∈ Finset.Iic k) x
      have hxj : ω k = j := hj ω hx
      change Kernel.traj (X := fun _ : ℕ => ℕ) (canonicalChainKernel P) k (history k ω)
        ((fun ω n => ω (k + n)) ⁻¹' B) = canonicalChainMeasure P j B
      rw [← Measure.map_apply hshift hB, canonicalChainMeasure_eq_traj]
      exact congrArg (fun μ : Measure (ℕ → ℕ) => μ B)
        (map_shift_traj (κ := canonicalChainKernel P) (P := P) (fun _ _ => rfl)
          k (history k ω) (fun _ => j) hxj.symm)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Measure.map_apply
        (measurable_frestrictLe (X := fun _ : ℕ => ℕ) k) hA, mul_comm]

private def entranceAt (M k j : ℕ) : Set (ℕ → ℕ) :=
  {ω | hittingAfter (fun l ω => ω l) (Iic M) 0 ω = (k : WithTop ℕ) ∧ ω k = j}

private theorem measureReal_restart_at_state_le {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    (i M j : ℕ) {B : Set (ℕ → ℕ)} (hB : MeasurableSet B) :
    (canonicalChainMeasure P i).real
        (⋃ k, entranceAt M k j ∩ (fun ω n => ω (k + n)) ⁻¹' B) ≤
      (canonicalChainMeasure P j).real B := by
  let μ := canonicalChainMeasure P i
  have hS (k : ℕ) : MeasurableSet[ChainFiltration k] (entranceAt M k j) :=
    (isStoppingTime_chain_hit (B := Iic M)).measurableSet_eq k |>.inter
      ((stronglyAdapted_chain k).measurable (MeasurableSet.singleton j))
  have hdisj : Pairwise (Function.onFun Disjoint (fun k => entranceAt M k j)) := by
    intro k l hkl
    refine Set.disjoint_left.mpr fun ω hk hl => hkl ?_
    exact WithTop.coe_injective (hk.1.symm.trans hl.1)
  have hterm (k : ℕ) :
      μ (entranceAt M k j ∩ (fun ω n => ω (k + n)) ⁻¹' B) =
        μ (entranceAt M k j) * canonicalChainMeasure P j B :=
    canonicalChain_shift_inter (P := P) i k j (hS k) (fun _ h => h.2) hB
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_iUnion_le_of_mul
    (μ := μ) hdisj (fun k => (ChainFiltration).le k _ (hS k)) hterm)

/-- Canonical strong-Markov form of the restart bound in Lemma 3.5 of
[BertoinKortchemski2016]. The direct crossing and the sum of crossing probabilities from
possible entrance states bound the full high-before-low probability. -/
theorem measureReal_highBeforeLow_le_of_markov
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K M N i : ℕ} (hKM : K ≤ M) (hMN : M < N) :
    (canonicalChainMeasure P i).real
        {ω | highBeforeLow (fun k ω => ω k) K N ω} ≤
      (canonicalChainMeasure P i).real
        {ω | highBeforeLow (fun k ω => ω k) M N ω} +
      ∑ j ∈ Finset.Icc (K + 1) M,
        (canonicalChainMeasure P j).real
          {ω | highBeforeLow (fun k ω => ω k) K N ω} := by
  let μ := canonicalChainMeasure P i
  let B (L : ℕ) := {ω : ℕ → ℕ | highBeforeLow (fun k ω => ω k) L N ω}
  let R (j : ℕ) := ⋃ k, entranceAt M k j ∩ (fun ω n => ω (k + n)) ⁻¹' B K
  have hR (j : ℕ) : μ.real (R j) ≤ (canonicalChainMeasure P j).real (B K) :=
    measureReal_restart_at_state_le (P := P) i M j (measurableSet_chain_crossing K N)
  have hsub : B K ⊆ B M ∪ ⋃ j ∈ Finset.Icc (K + 1) M, R j := by
    intro ω hω
    rcases (restart_highBeforeLow (fun k (ω : ℕ → ℕ) => ω k) hKM hMN ω).mp hω with
      h | ⟨k, hk, j, hjK, hjM, hj, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hjK, hjM⟩,
        mem_iUnion.mpr ⟨k, ⟨hk, hj⟩, h⟩⟩)
  change μ.real (B K) ≤ μ.real (B M) +
    ∑ j ∈ Finset.Icc (K + 1) M, (canonicalChainMeasure P j).real (B K)
  calc
    _ ≤ μ.real (B M ∪ ⋃ j ∈ Finset.Icc (K + 1) M, R j) := measureReal_mono hsub
    _ ≤ μ.real (B M) + μ.real (⋃ j ∈ Finset.Icc (K + 1) M, R j) :=
      measureReal_union_le _ _
    _ ≤ μ.real (B M) + ∑ j ∈ Finset.Icc (K + 1) M, μ.real (R j) :=
      add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun j _ => hR j)

/-- The crossing estimate is eventually uniform over initial states of size at most `η ^ 2 * n`.
The domain consists of positive initial states, so the statement retains `1 ≤ i`. -/
@[nolint unusedArguments]
theorem eventually_measureReal_highBeforeLow_le_two_rpow
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {β η : ℝ} {K M : ℕ}
    (hβ : 0 ≤ β) (hη : 0 < η) (hKM : K ≤ M)
    (hint : ∀ j, M < j → Integrable (fun k : ℕ => (k : ℝ) ^ β) (P j))
    (hdrift : ∀ j, M < j → ∫ k, (k : ℝ) ^ β ∂(P j) ≤ (j : ℝ) ^ β)
    (hlow : ∀ j, K < j → j ≤ M →
      ∀ᵐ ω ∂(canonicalChainMeasure P j),
        hittingAfter (fun k ω => ω k) (Iic K) 0 ω ≠ ⊤) :
    ∀ᶠ (n : ℕ) in atTop, ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ η ^ 2 * n →
      (canonicalChainMeasure P i).real
        {ω | highBeforeLow (fun k ω => ω k) K (chainHighLevel η n) ω} ≤
          2 * η ^ β := by
  have hceil (n : ℕ) : η * n ≤ (chainHighLevel η n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (η * n)))
  have hlevel : Tendsto (chainHighLevel η) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    have hreal : Tendsto (fun n : ℕ => η * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hη
    filter_upwards [hreal.eventually_ge_atTop (b : ℝ)] with n hn
    exact_mod_cast hn.trans (hceil n)
  let errors (j n : ℕ) := (canonicalChainMeasure P j).real
    {ω | highBeforeLow (fun k ω => ω k) K (chainHighLevel η n) ω}
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc (K + 1) M) :
      Tendsto (errors j) atTop (𝓝 0) := by
    have hj' := Finset.mem_Icc.mp hj
    exact (tendsto_chain_crossing_measureReal (hlow j hj'.1 hj'.2)).comp hlevel
  have hsum : Tendsto (fun n => ∑ j ∈ Finset.Icc (K + 1) M, errors j n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.Icc (K + 1) M) hterm
  have hsmall := hsum.eventually_le_const (Real.rpow_pos_of_pos hη β)
  filter_upwards [hlevel.eventually_ge_atTop (M + 1), hsmall] with n hn hsn i _ hi
  have hN : 0 < chainHighLevel η n := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have hN' : 0 < (chainHighLevel η n : ℝ) := by exact_mod_cast hN
  have hratio : (i : ℝ) / chainHighLevel η n ≤ η := by
    apply (div_le_iff₀ hN').mpr
    exact hi.trans (by
      calc
        η ^ 2 * n = η * (η * n) := by ring
        _ ≤ η * chainHighLevel η n := mul_le_mul_of_nonneg_left (hceil n) hη.le)
  have hdirect := (measureReal_hittingAfter_Ici_lt_hittingAfter_Iic_le hβ hN
    (supermartingale_stoppedProcess_rpow_of_kernel M i hint hdrift)
    (ae_apply_zero_canonicalChainMeasure P i)).trans
      (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hN'.le) hratio hβ)
  calc
    _ ≤ _ := measureReal_highBeforeLow_le_of_markov hKM (lt_of_lt_of_le (Nat.lt_succ_self M) hn)
    _ ≤ η ^ β + η ^ β := add_le_add hdirect hsn
    _ = _ := (two_mul _).symm

/-- For a finite measure, a distance error is bounded by the sum of two bad-event real measures
whenever distance at most `η` holds outside both. The events may be arbitrary sets because
`Measure.real` uses outer measure. Finiteness keeps their measures finite before conversion to
real values. -/
theorem measureReal_dist_gt_le_two_bad_events
    {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] (F G : Ω → E) {η : ℝ} {A B : Set Ω}
    (hdist : ∀ ω, ω ∉ A → ω ∉ B → dist (F ω) (G ω) ≤ η) :
    μ.real {ω | η < dist (F ω) (G ω)} ≤ μ.real A + μ.real B := by
  have hsub : {ω | η < dist (F ω) (G ω)} ⊆ A ∪ B := by
    intro ω hω
    by_contra h
    exact (not_le_of_gt hω) (hdist ω (fun ha => h (Or.inl ha)) (fun hb => h (Or.inr hb)))
  exact (measureReal_mono hsub).trans (measureReal_union_le A B)
/-- The one-cap form of Theorem 3.2 of [Billingsley1999] on a fixed second-countable
pseudo-metric carrier. One cap controls both distance errors for each tolerance. The proof uses
bounded Lipschitz test functions directly: their Lipschitz constants bound the integral error at
nearby points, and their sup norms bound the contribution of the distance error events. -/
theorem tendsto_probabilityMap_of_capped
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ ι E : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀)
    (F : (n : ℕ) → Ω n → E) (F₀ : Ω₀ → E)
    (G : (n : ℕ) → ι → Ω n → E) (G₀ : ι → Ω₀ → E)
    (hF : ∀ n, Measurable (F n)) (hF₀ : Measurable F₀)
    (hG : ∀ n T, Measurable (G n T)) (hG₀ : ∀ T, Measurable (G₀ T))
    (hcapped : ∀ T, Tendsto (fun n => (μ n).map (G n T)) atTop
      (𝓝 (ν.map (G₀ T))))
    (hcap : ∀ ε > 0, ∃ T : ι, (ν : Measure Ω₀).real
        {ω | ε < dist (F₀ ω) (G₀ T ω)} < ε ∧
      ∀ᶠ n in atTop, (μ n : Measure (Ω n)).real
        {ω | ε < dist (F n ω) (G n T ω)} < ε) :
    Tendsto (fun n => (μ n).map (F n)) atTop (𝓝 (ν.map F₀)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro φ hbounded hL
  obtain ⟨M, hM⟩ := hbounded
  obtain ⟨L, hL⟩ := hL
  let Φ : E →ᵇ ℝ :=
    { toFun := φ, continuous_toFun := hL.continuous, map_bounded' := ⟨M, hM⟩ }
  let iy : ℕ → ℝ := fun n => ∫ t, φ t ∂((μ n).map (F n))
  let iz : ℝ := ∫ t, φ t ∂(ν.map F₀)
  change Tendsto iy atTop (𝓝 iz)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε := min (δ / (12 * ((L : ℝ) + 1))) (δ / (12 * (2 * ‖Φ‖ + 1)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨T, hT₀, hTn⟩ := hcap ε hε
  have hεL : (L : ℝ) * ε + 2 * ‖Φ‖ * ε ≤ δ / 6 := by
    have hLδ : (L : ℝ) * ε ≤ δ / 12 := by
      calc
        (L : ℝ) * ε ≤ (L : ℝ) * (δ / (12 * ((L : ℝ) + 1))) := by
          gcongr
          exact min_le_left _ _
        _ ≤ δ / 12 := by
          rw [← mul_div_assoc,
            div_le_iff₀ (by positivity : 0 < 12 * ((L : ℝ) + 1))]
          nlinarith [L.coe_nonneg]
    have hBδ : 2 * ‖Φ‖ * ε ≤ δ / 12 := by
      calc
        2 * ‖Φ‖ * ε ≤ 2 * ‖Φ‖ * (δ / (12 * (2 * ‖Φ‖ + 1))) := by
          gcongr
          exact min_le_right _ _
        _ ≤ δ / 12 := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 12 * (2 * ‖Φ‖ + 1))]
          nlinarith [(norm_nonneg ‖Φ‖)]
    linarith
  have hError₀ := abs_integral_map_sub_le_of_dist ν F₀ (G₀ T) hF₀ (hG₀ T) Φ L hL hε
  change |iz - ∫ t, φ t ∂(ν.map (G₀ T))| ≤
    (L : ℝ) * ε + 2 * ‖Φ‖ * (ν : Measure Ω₀).real
      {ω | ε < dist (F₀ ω) (G₀ T ω)} at hError₀
  have hInt : Tendsto (fun n => ∫ t, φ t ∂((μ n).map (G n T))) atTop
      (𝓝 (∫ t, φ t ∂(ν.map (G₀ T)))) :=
    tendsto_iff_forall_lipschitz_integral_tendsto.mp (hcapped T) φ ⟨M, hM⟩ ⟨L, hL⟩
  have hmid := Metric.tendsto_nhds.mp hInt (δ / 3) (by positivity)
  have hlt₀ : |(∫ t, φ t ∂(ν.map (G₀ T))) - iz| < δ / 3 := by
    have he : |∫ t, φ t ∂(ν.map (G₀ T)) - iz| =
        |iz - ∫ t, φ t ∂(ν.map (G₀ T))| := abs_sub_comm _ _
    rw [he]
    apply hError₀.trans_lt
    have hmul : 2 * ‖Φ‖ * (ν : Measure Ω₀).real
        {ω | ε < dist (F₀ ω) (G₀ T ω)} ≤ 2 * ‖Φ‖ * ε :=
      mul_le_mul_of_nonneg_left hT₀.le (by positivity)
    linarith
  filter_upwards [hmid, hTn] with n hn hne
  have hError := abs_integral_map_sub_le_of_dist (μ n) (F n) (G n T)
    (hF n) (hG n T) Φ L hL hε
  have hltn : |iy n - ∫ t, φ t ∂((μ n).map (G n T))| < δ / 3 := by
    apply hError.trans_lt
    have hmul : 2 * ‖Φ‖ * (μ n : Measure (Ω n)).real
        {ω | ε < dist (F n ω) (G n T ω)} ≤ 2 * ‖Φ‖ * ε :=
      mul_le_mul_of_nonneg_left hne.le (by positivity)
    linarith
  have htri : |iy n - iz| ≤ |iy n - ∫ t, φ t ∂((μ n).map (G n T))| +
      |(∫ t, φ t ∂((μ n).map (G n T))) - ∫ t, φ t ∂(ν.map (G₀ T))| +
      |(∫ t, φ t ∂(ν.map (G₀ T))) - iz| := by
    have h1 := abs_sub_le (iy n) (∫ t, φ t ∂((μ n).map (G n T))) iz
    have h2 := abs_sub_le (∫ t, φ t ∂((μ n).map (G n T)))
      (∫ t, φ t ∂(ν.map (G₀ T))) iz
    linarith
  rw [Real.dist_eq] at hn
  exact htri.trans_lt (by linarith)

private theorem scaled_div_lt_of_lt_chainHighLevel {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : 1 ≤ n) {q : ℕ} (hq : q < chainHighLevel η n) : (q : ℝ) / n < η := by
  unfold chainHighLevel at hq
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn : 0 < n)
  apply (div_lt_iff₀ hnreal).mpr
  rcases lt_max_iff.mp hq with hq | hq
  · have hq0 : q = 0 := Nat.lt_one_iff.mp hq
    subst q
    simp only [Nat.cast_zero]
    exact mul_pos hη hnreal
  · have hqreal : (q : ℝ) < η * n := Nat.lt_ceil.mp hq
    simpa only [mul_comm] using hqreal

/-- Eventual stopped-chain estimate with one cap. Evaluation identifies `Y` with the scaled chain
stopped in `Iic K` and `Ycap` with that chain sampled at an index capped by `capIndex n ω`, the
chain reading at raw time `T`. Both events use that cap index. The stopped chain retains its
terminal value `j / n`, which can be positive. The supplied bound `hpost` controls a high crossing
after the cap from a small capped state still above `K`. In the application of
[BertoinKortchemski2016], a stopping-time argument or an equivalent restart law at the cap
index is needed before applying the uniform canonical crossing estimate. -/
theorem eventually_measureReal_absorbedPath_dist_gt_lt_three_rpow
    {β η H : ℝ} {T : ℝ≥0} {K : ℕ}
    {μ : ℕ → ProbabilityMeasure (ℕ → ℕ)} {sample : ℕ → ℝ → (ℕ → ℕ) → ℕ}
    {capIndex : ℕ → (ℕ → ℕ) → ℕ}
    {Y : ℕ → (ℕ → ℕ) → D H ℝ} {Ycap : ℕ → ℝ≥0 → (ℕ → ℕ) → D H ℝ}
    (hη : 0 < η)
    (heval : ∀ n ω t, Y n ω t =
      stoppedProcess (fun k ω => (ω k : ℝ) / n)
        (hittingAfter (fun k ω => ω k) (Iic K) 0) (sample n t.1 ω) ω)
    (hevalCap : ∀ n ω t, Ycap n T ω t =
      stoppedProcess (fun k ω => (ω k : ℝ) / n)
        (hittingAfter (fun k ω => ω k) (Iic K) 0)
        (min (sample n t.1 ω) (capIndex n ω)) ω)
    (hsmall : ∀ᶠ (n : ℕ) in atTop, (μ n : Measure (ℕ → ℕ)).real
      {ω | η ^ 2 ≤ stoppedProcess (fun k ω => (ω k : ℝ) / n)
        (hittingAfter (fun k ω => ω k) (Iic K) 0) (capIndex n ω) ω} < η ^ β)
    (hpost : ∀ᶠ (n : ℕ) in atTop, (μ n : Measure (ℕ → ℕ)).real
      {ω | stoppedProcess (fun k ω => (ω k : ℝ) / n)
            (hittingAfter (fun k ω => ω k) (Iic K) 0) (capIndex n ω) ω < η ^ 2 ∧
          (K : ℝ) < stoppedProcess (fun k ω => (ω k : ℝ))
            (hittingAfter (fun k ω => ω k) (Iic K) 0) (capIndex n ω) ω ∧
          highBeforeLow (fun k ω => ω (capIndex n ω + k)) K (chainHighLevel η n) ω} ≤
        2 * η ^ β) :
    ∀ᶠ (n : ℕ) in atTop, (μ n : Measure (ℕ → ℕ)).real
      {ω | η < dist (Y n ω) (Ycap n T ω)} < 3 * η ^ β := by
  let A (n : ℕ) := {ω | η ^ 2 ≤ stoppedProcess (fun k ω => (ω k : ℝ) / n)
    (hittingAfter (fun k ω => ω k) (Iic K) 0) (capIndex n ω) ω}
  let B (n : ℕ) := {ω | stoppedProcess (fun k ω => (ω k : ℝ) / n)
      (hittingAfter (fun k ω => ω k) (Iic K) 0) (capIndex n ω) ω < η ^ 2 ∧
    (K : ℝ) < stoppedProcess (fun k ω => (ω k : ℝ))
      (hittingAfter (fun k ω => ω k) (Iic K) 0) (capIndex n ω) ω ∧
    highBeforeLow (fun k ω => ω (capIndex n ω + k)) K (chainHighLevel η n) ω}
  have hstep (n : ℕ) (hn : 1 ≤ n) (ω : ℕ → ℕ) (hA : ω ∉ A n) (hB : ω ∉ B n) :
      dist (Y n ω) (Ycap n T ω) ≤ η := by
    have hdist : ∀ t : Set.Icc (0 : ℝ) H, dist (Y n ω t) (Ycap n T ω t) ≤ η := by
      intro t
      let C := capIndex n ω
      let s := sample n t.1 ω
      let τ := hittingAfter (fun k ω => ω k) (Iic K) 0 ω
      let N := chainHighLevel η n
      by_cases hsC : s ≤ C
      · rw [heval, hevalCap, min_eq_left hsC, dist_self]
        exact hη.le
      · have hCs : C < s := lt_of_not_ge hsC
        by_cases hτC : τ ≤ (C : WithTop ℕ)
        · dsimp only [τ, C] at hτC
          have hτs : τ ≤ (s : WithTop ℕ) := hτC.trans (by exact_mod_cast hCs.le)
          rw [heval, hevalCap, min_eq_right hCs.le]
          have eC := stoppedProcess_eq_of_ge
            (u := fun k ω => (ω k : ℝ) / n)
            (τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0) (i := C) hτC
          have eS := stoppedProcess_eq_of_ge
            (u := fun k ω => (ω k : ℝ) / n)
            (τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0) (i := s) hτs
          rw [eC, eS, dist_self]
          exact hη.le
        · have hCτ : (C : WithTop ℕ) < τ := lt_of_not_ge hτC
          dsimp only [τ] at hCτ
          have hrawA : (ω C : ℝ) / n < η ^ 2 := by
            apply lt_of_not_ge
            change ¬η ^ 2 ≤ stoppedProcess (fun k ω => (ω k : ℝ) / n)
              (hittingAfter (fun k ω => ω k) (Iic K) 0) C ω at hA
            have eC := stoppedProcess_eq_of_le
              (u := fun k ω => (ω k : ℝ) / n)
              (τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0) (i := C) hCτ.le
            rwa [eC] at hA
          have hrawK : (K : ℝ) < (ω C : ℝ) := by
            have hKNat : K < ω C := by
              exact lt_of_not_ge (notMem_of_lt_hittingAfter hCτ (Nat.zero_le C))
            exact_mod_cast hKNat
          have eC := stoppedProcess_eq_of_le
            (u := fun k ω => (ω k : ℝ) / n)
            (τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0) (i := C) hCτ.le
          have eN := stoppedProcess_eq_of_le
            (u := fun k ω => ω k)
            (τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0) (i := C) hCτ.le
          dsimp only [B, N] at hB
          have hcapN : ω C < N := by
            by_contra! hNC
            apply hB
            refine ⟨(by
                change stoppedProcess (fun k ω => (ω k : ℝ) / n)
                  (hittingAfter (fun k ω => ω k) (Iic K) 0) C ω < η ^ 2
                rwa [eC]), (by
                change (K : ℝ) < stoppedProcess (fun k ω => ω k)
                  (hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0) C ω
                rwa [eN]), ?_⟩
            have hhigh : hittingAfter (fun k ω => ω (C + k)) (Ici N) 0 ω ≤
              (0 : WithTop ℕ) := hittingAfter_le_of_mem (Nat.zero_le _) hNC
            have hlow : ¬hittingAfter (fun k ω => ω (C + k)) (Iic K) 0 ω ≤ 0 := by
              intro hzero
              obtain ⟨j, hj, hmem⟩ := hittingAfter_le_iff.mp hzero
              have hzero' : j = 0 := by simpa using hj.2
              subst j
              have hKNat : K < ω C := by
                apply lt_of_not_ge
                exact notMem_of_lt_hittingAfter hCτ (Nat.zero_le C)
              exact (not_le_of_gt hKNat) hmem
            exact hhigh.trans_lt (lt_of_not_ge hlow)
          have hNraw : ω (min (s : WithTop ℕ) τ).untopA < N := by
            by_cases hτs : τ ≤ (s : WithTop ℕ)
            · have hτne : τ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτs
              have hmem := hittingAfter_mem_set_of_ne_top
                (u := fun k ω => ω k) (s := Iic K) (n := 0) (ω := ω) hτne
              have hindex : (min (s : WithTop ℕ) τ).untopA = τ.untopA := by
                rw [min_eq_right hτs]
              rw [hindex]
              have hKN : K < N := by
                have hKNat : K < ω C := by
                  apply lt_of_not_ge
                  exact notMem_of_lt_hittingAfter hCτ (Nat.zero_le C)
                exact hKNat.trans hcapN
              exact hmem.trans_lt hKN
            · have hsτ : (s : WithTop ℕ) < τ := lt_of_not_ge hτs
              have hbefore : ∀ l < C, ω l ∉ Iic K := by
                intro l hl hmem
                have hlτ : (l : WithTop ℕ) < τ :=
                  (WithTop.coe_lt_coe.mpr hl).trans hCτ
                exact notMem_of_lt_hittingAfter hlτ (Nat.zero_le l) hmem
              have hshift : τ = hittingAfter (fun k ω => ω (C + k)) (Iic K) 0 ω +
                  (C : WithTop ℕ) := hittingAfter_shift_of_notMem _ _ _ _ hbefore
              rw [min_eq_left hsτ.le]
              change ω s < N
              by_contra! hN
              let v := s - C
              have hv : C + v = s := by dsimp [v]; omega
              have hhigh : hittingAfter (fun k ω => ω (C + k)) (Ici N) 0 ω ≤
                (v : WithTop ℕ) := hittingAfter_le_of_mem (Nat.zero_le _) (by simpa [hv] using hN)
              have hlow : ¬hittingAfter (fun k ω => ω (C + k)) (Iic K) 0 ω ≤ v := by
                intro hle
                rw [hshift] at hsτ
                have htotal : hittingAfter (fun k ω => ω (C + k)) (Iic K) 0 ω +
                    (C : WithTop ℕ) ≤ (s : WithTop ℕ) := by
                  calc
                    hittingAfter (fun k ω => ω (C + k)) (Iic K) 0 ω + (C : WithTop ℕ) ≤
                        (v : WithTop ℕ) + (C : WithTop ℕ) := add_le_add_left hle _
                    _ = ((C + v : ℕ) : WithTop ℕ) := by norm_cast; omega
                    _ = (s : WithTop ℕ) := by rw [hv]
                exact (not_le_of_gt hsτ) htotal
              apply hB
              exact ⟨(by
                change stoppedProcess (fun k ω => (ω k : ℝ) / n)
                  (hittingAfter (fun k ω => ω k) (Iic K) 0) C ω < η ^ 2
                rwa [eC]), (by
                change (K : ℝ) < stoppedProcess (fun k ω => ω k)
                  (hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0) C ω
                rwa [eN]),
                hhigh.trans_lt (lt_of_not_ge hlow)⟩
          have hcaplt : (ω C : ℝ) / n < η := scaled_div_lt_of_lt_chainHighLevel hη hn hcapN
          have hrawlt : (ω (min (s : WithTop ℕ) τ).untopA : ℝ) / n < η :=
            scaled_div_lt_of_lt_chainHighLevel hη hn hNraw
          rw [heval, hevalCap, min_eq_right hCs.le]
          have eC := stoppedProcess_eq_of_le
            (u := fun k ω => (ω k : ℝ) / n)
            (τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0) (i := C) hCτ.le
          rw [eC]
          change dist (ω (min (s : WithTop ℕ) τ).untopA / (n : ℝ)) (ω C / (n : ℝ)) ≤ η
          rw [Real.dist_eq, abs_le]
          have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn : 0 < n)
          have hp₁ : 0 ≤ (ω (min (s : WithTop ℕ) τ).untopA : ℝ) / n := by positivity
          have hp₂ : 0 ≤ (ω C : ℝ) / n := by positivity
          constructor <;> linarith
    by_cases hH : 0 ≤ H
    · let _ : Nonempty (Set.Icc (0 : ℝ) H) := ⟨⟨0, le_rfl, hH⟩⟩
      exact (dist_le_iSup_dist _ _).trans (ciSup_le fun t => hdist t)
    · rw [dist_eq_j1Dist]
      simpa [j1Dist, lt_of_not_ge hH] using hη.le
  have hβη : 0 < η ^ β := Real.rpow_pos_of_pos hη β
  filter_upwards [eventually_ge_atTop 1, hsmall, hpost] with n hn hsn hpn
  by_cases hlarge : 1 ≤ 2 * η ^ β
  · exact (measureReal_le_one).trans_lt (by linarith)
  · calc
      _ ≤ (μ n : Measure (ℕ → ℕ)).real (A n) + (μ n : Measure (ℕ → ℕ)).real (B n) :=
        measureReal_dist_gt_le_two_bad_events _ _ (hstep n hn)
      _ < η ^ β + 2 * η ^ β := add_lt_add_of_lt_of_le hsn hpn
      _ = 3 * η ^ β := by ring

/-- Continuous-path two-bad-events estimate with one cap. -/
theorem measureReal_absorbedPath_dist_gt_lt_two_rpow
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 m0} {x : Ω → DLoc} {γ β η H : ℝ} {T : ℝ≥0}
    (hβ : 0 ≤ β) (hη : 0 < η)
    (hdecay : ∀ ω, Tendsto (x ω).1 atTop atBot)
    (hsmall : μ.real {ω | η ^ 2 ≤ Real.exp ((x ω).1 T)} < η ^ β)
    (hsuper : Supermartingale
      (fun u ω => Real.exp (β * ((x ω).1 (T + u) - (x ω).1 T))) ℱ μ) :
    μ.real {ω | η < dist (absorbedExpPath (x ω) γ (hdecay ω) H)
      (stoppedExpPath (x ω) γ (x ω).1
        (exponentialClockLocallyIntegrable_of_isCadlag (x ω).2) T H)} <
        2 * η ^ β := by
  let ξ : ℝ≥0 → Ω → ℝ := fun u ω => (x ω).1 (T + u) - (x ω).1 T
  let A := {ω | η ^ 2 ≤ Real.exp ((x ω).1 T)}
  let B := {ω | ∃ u, η⁻¹ < Real.exp (ξ u ω)}
  have hξ0 : ∀ᵐ ω ∂μ, ξ 0 ω = 0 := by
    filter_upwards with ω
    simp [ξ]
  have hright : ∀ᵐ ω ∂μ, IsRightContinuous fun u => ξ u ω := by
    filter_upwards with ω
    intro u
    have hmap : Tendsto (fun v : ℝ≥0 => T + v) (𝓝[>] u) (𝓝[>] (T + u)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_const.add continuous_id).continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact add_lt_add_right hv T
    exact ((x ω).2.isRightContinuous (T + u)).tendsto.comp hmap |>.sub
      tendsto_const_nhds
  have hpost : μ.real B ≤ η ^ β :=
    measureReal_exists_inv_lt_exp_le_rpow hβ hη hsuper hξ0 hright
  have hdist (ω : Ω) (hA : ω ∉ A) (hB : ω ∉ B) :
      dist (absorbedExpPath (x ω) γ (hdecay ω) H)
        (stoppedExpPath (x ω) γ (x ω).1
          (exponentialClockLocallyIntegrable_of_isCadlag (x ω).2) T H) ≤ η := by
    apply dist_absorbedExpPath_stoppedExpPath_le
    intro u hu
    change ¬η ^ 2 ≤ Real.exp ((x ω).1 T) at hA
    have hstart : Real.exp ((x ω).1 T) < η ^ 2 := lt_of_not_ge hA
    by_contra! htail
    apply hB
    refine ⟨u - T, ?_⟩
    have htime : T + (u - T) = u := add_tsub_cancel_of_le hu
    dsimp only [ξ]
    rw [htime, Real.exp_sub]
    apply (lt_div_iff₀ (Real.exp_pos _)).mpr
    calc
      η⁻¹ * Real.exp ((x ω).1 T) < η⁻¹ * η ^ 2 :=
        mul_lt_mul_of_pos_left hstart (inv_pos.mpr hη)
      _ = η := by field_simp [hη.ne']
      _ < Real.exp ((x ω).1 u) := htail
  calc
    _ ≤ μ.real A + μ.real B := measureReal_dist_gt_le_two_bad_events _ _ hdist
    _ < η ^ β + η ^ β := add_lt_add_of_lt_of_le hsmall hpost
    _ = 2 * η ^ β := by ring

/-- Conditional cap removal in law on each fixed compact horizon `D H ℝ`. The domain consists of
nonnegative horizons, so the statement retains `0 ≤ H`. The totalized interval is empty for
`H < 0`. -/
@[nolint unusedArguments]
theorem tendsto_absorbedExpPath
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀)
    {γ H : ℝ} (_hH : 0 ≤ H)
    (Y : (n : ℕ) → Ω n → D H ℝ) (Ycap : (n : ℕ) → ℝ≥0 → Ω n → D H ℝ)
    {x₀ : Ω₀ → DLoc}
    (hY : ∀ n, Measurable (Y n)) (hYcap : ∀ n T, Measurable (Ycap n T))
    (hx₀ : Measurable x₀) (hdecay₀ : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    (hcapped : ∀ T : ℝ≥0, Tendsto (fun n => (μ n).map (Ycap n T)) atTop
      (𝓝 (ν.map (fun ω => stoppedExpPath (x₀ ω) γ (x₀ ω).1
        (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H))))
    (hcap : ∀ ε > 0, ∃ T : ℝ≥0,
      (ν : Measure Ω₀).real {ω | ε < dist (absorbedExpPath (x₀ ω) γ (hdecay₀ ω) H)
        (stoppedExpPath (x₀ ω) γ (x₀ ω).1
          (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H)} < ε ∧
      ∀ᶠ n in atTop, (μ n : Measure (Ω n)).real
        {ω | ε < dist (Y n ω) (Ycap n T ω)} < ε) :
    Tendsto (fun n => (μ n).map (Y n)) atTop
      (𝓝 (ν.map (fun ω => absorbedExpPath (x₀ ω) γ (hdecay₀ ω) H))) := by
  exact tendsto_probabilityMap_of_capped μ ν Y
    (fun ω => absorbedExpPath (x₀ ω) γ (hdecay₀ ω) H) Ycap
    (fun T ω => stoppedExpPath (x₀ ω) γ (x₀ ω).1
      (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H)
    hY (measurable_absorbedExpPath hx₀ γ hdecay₀ H) hYcap
    (fun T => measurable_stoppedExpPath hx₀ γ T H) hcapped hcap

end BGW.Probability.TimeChange
