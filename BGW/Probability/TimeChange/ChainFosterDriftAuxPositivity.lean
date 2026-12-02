/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.AbsorbedConvergence
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Process.Stopping
import BGW.Probability.TimeChange.LampertiAssembly
import BGW.Probability.TimeChange.AbsorbedConvergenceAux
import BGW.Probability.TimeChange.LampertiAssemblyAuxExtended

/-! Positivity of the stopped canonical chain for the [BertoinKortchemski2016] Foster estimates. -/

open MeasureTheory ProbabilityTheory Set

namespace BGW.Probability.TimeChange.FosterEstimates

/-- Almost surely, a jump from a state where zero is forbidden does not land at zero. -/
private theorem ae_chain_step_ne_zero (P : Kernel ℕ ℕ) [IsMarkovKernel P] (N i : ℕ)
    (hP0 : ∀ j, N < j → P j {0} = 0) :
    ∀ᵐ ω ∂canonicalChainMeasure P i, ∀ n : ℕ, N < ω n → ω (n + 1) ≠ 0 := by
  apply ae_all_iff.mpr
  intro n
  rw [ae_iff]
  simp only [not_imp, Classical.not_not]
  let A (j : {j : ℕ // N < j}) : Set (ℕ → ℕ) :=
    {ω | ω n = j.1} ∩ (fun ω k => ω (n + k)) ⁻¹' {ω | ω 1 = 0}
  have hcover : {ω | N < ω n ∧ ω (n + 1) = 0} = ⋃ j, A j := by
    ext ω
    constructor
    · intro hω
      exact mem_iUnion.mpr ⟨⟨ω n, hω.1⟩, rfl, hω.2⟩
    · intro hω
      obtain ⟨j, hj, hj0⟩ := mem_iUnion.mp hω
      exact ⟨hj ▸ j.2, hj0⟩
  rw [hcover]
  apply measure_iUnion_null
  intro j
  have hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) n] {ω | ω n = j.1} :=
    (AbsorbedConvergenceAux.stronglyAdapted_chain n).measurable (.singleton j.1)
  dsimp only [A]
  rw [Lamperti.canonicalChain_shift_inter_of_measurable (B := {ω | ω 1 = 0}) i n j.1 hs
    (fun _ hω => hω) ((measurable_pi_apply 1) (.singleton 0))]
  have hfuture : canonicalChainMeasure P j {ω | ω 1 = 0} = 0 := by
    have hm := congrArg (fun μ : Measure ℕ => μ {0}) (map_one_canonicalChainMeasure P j.1)
    rw [Measure.map_apply (measurable_pi_apply 1) (.singleton 0)] at hm
    exact hm.trans (hP0 j.1 j.2)
  rw [hfuture, mul_zero]

/-- The entrance time starts at time one as soon as the initial state lies outside its target. -/
private theorem hittingAfter_zero_eq_one_of_initial {M : ℕ} {ω : ℕ → ℕ}
    (hω : M < ω 0) :
    hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0 ω =
      hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 1 ω := by
  have hmem (j : ℕ) : (0 ≤ j ∧ ω j ∈ Iic M) ↔ (1 ≤ j ∧ ω j ∈ Iic M) := by
    constructor
    · intro hj
      have hj0 : j ≠ 0 := by
        intro h
        subst j
        exact (not_le_of_gt hω) hj.2
      exact ⟨Nat.one_le_iff_ne_zero.mpr hj0, hj.2⟩
    · intro hj
      exact ⟨Nat.zero_le _, hj.2⟩
  have hex : (∃ j, 0 ≤ j ∧ ω j ∈ Iic M) ↔ ∃ j, 1 ≤ j ∧ ω j ∈ Iic M := by
    simp only [hmem]
  by_cases h : ∃ j, 0 ≤ j ∧ ω j ∈ Iic M
  · have h' := hex.mp h
    simp only [hittingAfter_def, ite_eq_left h, ite_eq_left h', hmem]
  · have h' : ¬∃ j, 1 ≤ j ∧ ω j ∈ Iic M := fun hj => h (hex.mpr hj)
    simp only [hittingAfter_def, ite_eq_right h, ite_eq_right h']

private theorem stopped_state_ne_zero {M N s : ℕ} (hNM : N ≤ M) (hs : s ≤ 1)
    (ω : ℕ → ℕ) (hstart : N < ω 0)
    (hstep : ∀ n : ℕ, N < ω n → ω (n + 1) ≠ 0) :
    ∀ k : ℕ, 0 < stoppedProcess (fun k (ω : ℕ → ℕ) => ω k)
      (hittingAfter (fun k ω => ω k) (Iic M) s) k ω := by
  let τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) s
  have hentrance (n : ℕ) (hn : τ ω = (n : WithTop ℕ)) : ω n ≠ 0 := by
    cases n with
    | zero => exact Nat.ne_of_gt (Nat.zero_lt_of_lt hstart)
    | succ n =>
      cases n with
      | zero => simpa using hstep 0 hstart
      | succ n =>
        have hlt : ((n + 1 : ℕ) : WithTop ℕ) < τ ω := by
          rw [hn]
          exact_mod_cast Nat.lt_succ_self (n + 1)
        have hprev : N < ω (n + 1) :=
          (hNM.trans_lt (lt_of_not_ge (notMem_of_lt_hittingAfter hlt
          (by exact_mod_cast hs.trans (show 1 ≤ n + 1 by omega)))))
        simpa only [Nat.add_assoc, Nat.reduceAdd] using hstep (n + 1) hprev
  intro k
  change 0 < stoppedProcess (fun k (ω : ℕ → ℕ) => ω k) τ k ω
  by_cases hk : (k : WithTop ℕ) ≤ τ ω
  · rcases hk.eq_or_lt with heq | hlt
    · have hfin : τ ω ≠ ⊤ := by rw [← heq]; exact WithTop.coe_ne_top
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hstop : stoppedProcess (fun k (ω : ℕ → ℕ) => ω k) τ k ω =
          ω (τ ω).untopA := stoppedProcess_eq_of_ge heq.ge
      have hindex : (τ ω).untopA = n := by
        rw [WithTop.untopA_eq_untop hfin]
        exact (WithTop.untop_eq_iff hfin).2 hn.symm
      rw [hstop, hindex]
      exact Nat.pos_of_ne_zero (hentrance n hn.symm)
    · have hraw : stoppedProcess (fun k (ω : ℕ → ℕ) => ω k) τ k ω = ω k :=
        stoppedProcess_eq_of_le hlt.le
      rw [hraw]
      by_cases hks : k < s
      · have hk0 : k = 0 := by omega
        subst k
        exact Nat.zero_lt_of_lt hstart
      · exact Nat.zero_lt_of_lt (hNM.trans_lt (lt_of_not_ge
          (notMem_of_lt_hittingAfter hlt (by exact_mod_cast show s ≤ k by omega))))
  · have hτk : τ ω ≤ (k : WithTop ℕ) := le_of_not_ge hk
    have hfin : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτk
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hstop : stoppedProcess (fun k (ω : ℕ → ℕ) => ω k) τ k ω =
        ω (τ ω).untopA := stoppedProcess_eq_of_ge hτk
    have hindex : (τ ω).untopA = n := by
      rw [WithTop.untopA_eq_untop hfin]
      exact (WithTop.untop_eq_iff hfin).2 hn.symm
    rw [hstop, hindex]
    exact Nat.pos_of_ne_zero (hentrance n hn.symm)

/-- The high-start entrance times into the low-state set agree almost surely. -/
public theorem ae_hittingAfter_zero_eq_one (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    (M i : ℕ) (hi : M < i) :
    hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0
      =ᵐ[canonicalChainMeasure P i]
        hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 1 := by
  filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with ω hω
  exact hittingAfter_zero_eq_one_of_initial (hω ▸ hi)

/-- Stopped state powers are positive under support and initial-state hypotheses. -/
public theorem ae_stoppedProcess_rpow_pos (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    (β : ℝ) (M N s i : ℕ) (hNM : N ≤ M) (hs : s ≤ 1) (hi : N < i)
    (hP0 : ∀ j, N < j → P j {0} = 0) :
    ∀ᵐ ω ∂canonicalChainMeasure P i, ∀ k : ℕ,
      0 < stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) ^ β)
        (hittingAfter (fun k ω => ω k) (Iic M) s) k ω := by
  filter_upwards [ae_apply_zero_canonicalChainMeasure P i,
    ae_chain_step_ne_zero P N i hP0] with ω hω hstep
  have hpos := stopped_state_ne_zero hNM hs ω (hω ▸ hi) hstep
  intro k
  exact Real.rpow_pos_of_pos (by exact_mod_cast hpos k) β


/-- The strict-return stopped power process is a supermartingale under one-step power drift. -/
public theorem supermartingale_strictReturn_of_rpow (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    {β : ℝ} (hβ : 0 < β) (M : ℕ) (hM : 1 ≤ M)
    (hint : ∀ j, M ≤ j → Integrable (fun k : ℕ => (k : ℝ) ^ β) (P j))
    (hdrift : ∀ j, M ≤ j → ∫ k, (k : ℝ) ^ β ∂P j ≤ (j : ℝ) ^ β) :
    Supermartingale
      (stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) ^ β)
        (hittingAfter (fun k ω => ω k) (Iic M) 1))
      (Filtration.piLE (X := fun _ : ℕ => ℕ)) (canonicalChainMeasure P M) := by
  let X (k : ℕ) (ω : ℕ → ℕ) := ω k
  let f (k : ℕ) (ω : ℕ → ℕ) := (X k ω : ℝ) ^ β
  let τ := hittingAfter X (Iic M) 1
  let σ := hittingAfter X (Iic (M - 1)) 0
  have had := AbsorbedConvergenceAux.stronglyAdapted_chain
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ)) τ :=
    had.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  have hσ : Supermartingale (stoppedProcess f σ)
      (Filtration.piLE (X := fun _ : ℕ => ℕ)) (canonicalChainMeasure P M) :=
    supermartingale_stoppedProcess_rpow_of_kernel (M - 1) M
      (fun j hj => hint j (by omega)) (fun j hj => hdrift j (by omega))
  have hf : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ => ℕ)) f :=
    fun k => (Real.continuous_rpow_const hβ.le).stronglyMeasurable.comp_measurable
      ((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp (had k).measurable)
  have hstop : Supermartingale (stoppedProcess (stoppedProcess f σ) τ)
      (Filtration.piLE (X := fun _ : ℕ => ℕ)) (canonicalChainMeasure P M) := by
    simpa only [show stoppedProcess (-(stoppedProcess f σ)) τ =
      -(stoppedProcess (stoppedProcess f σ) τ) from rfl, neg_neg] using
      (hσ.neg.stoppedProcess hτ).neg
  apply hstop.congr (hf.stoppedProcess_of_discrete hτ)
  intro k
  filter_upwards [ae_apply_zero_canonicalChainMeasure P M] with ω hω
  have hle : τ ω ≤ σ ω := by
    by_contra! hlt
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hjM : X j ω ∈ Iic (M - 1) := by
      have hm := hittingAfter_mem_set_of_ne_top (ne_top_of_lt hlt)
      have hindex : (σ ω).untopA = j := by
        rw [← hj, WithTop.untopA_eq_untop WithTop.coe_ne_top]
        exact (WithTop.untop_eq_iff WithTop.coe_ne_top).mpr rfl
      exact hindex ▸ hm
    have hj1 : 1 ≤ j := by
      by_contra! hj0
      have hz : j = 0 := by omega
      have : M ≤ M - 1 := by simpa [X, hz, hω] using hjM
      omega
    exact (not_le_of_gt hlt) (hj ▸ hittingAfter_le_of_mem hj1
      (show X j ω ∈ Iic M from hjM.trans (Nat.sub_le _ _)))
  rw [stoppedProcess_stoppedProcess']
  simp only [stoppedProcess, min_eq_left hle]

end BGW.Probability.TimeChange.FosterEstimates
