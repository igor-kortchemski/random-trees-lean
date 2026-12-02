/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.ChainFosterDriftAuxEntrance
import BGW.Probability.TimeChange.AbsorbedConvergenceAux
import BGW.Probability.TimeChange.LampertiAssemblyAuxExtended

/-! Return from a finite band, and transfer from the weak to the strict entrance time. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.Probability.TimeChange.FosterEstimates

local notation "ℱ" => Filtration.piLE (X := fun _ : ℕ => ℕ)

private theorem ae_bounded_avoids_false {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K U : ℕ}
    (haccess : ∀ j, K < j → ∃ r : ℕ, 0 <
      (canonicalChainMeasure P j).real {x | ∃ k ≤ r, x k ∈ Iic K}) (i : ℕ) :
    ∀ᵐ x ∂canonicalChainMeasure P i, ¬ ∀ k, K < x k ∧ x k ≤ U := by
  let B : Set (ℕ → ℕ) := {x | ∀ k, x k ∈ Ioc K U}
  have hB : MeasurableSet B := by
    change MeasurableSet {x : ℕ → ℕ | ∀ k, x k ∈ Ioc K U}
    rw [show {x : ℕ → ℕ | ∀ k, x k ∈ Ioc K U} =
        ⋂ k : ℕ, (fun x : ℕ → ℕ => x k) ⁻¹' Ioc K U by ext x; simp]
    exact MeasurableSet.iInter fun k => measurable_pi_apply k MeasurableSet.of_discrete
  let p (j : ℕ) := canonicalChainMeasure P j B
  have hzero (j : ℕ) (hj : j ∉ Ioc K U) : p j = 0 := by
    apply compl_mem_ae_iff.mp
    filter_upwards [ae_apply_zero_canonicalChainMeasure P j] with x hx h
    exact hj (hx ▸ h 0)
  change ∀ᵐ x ∂canonicalChainMeasure P i, x ∉ B
  apply compl_mem_ae_iff.mpr
  change p i = 0
  by_cases hi : i ∈ Ioc K U
  swap
  · exact hzero i hi
  let S := Finset.Ioc K U
  have hS : S.Nonempty := ⟨i, Finset.mem_Ioc.mpr hi⟩
  obtain ⟨j, hj, hm⟩ := S.exists_mem_eq_sup hS p
  have hp (l : ℕ) : p l ≤ p j := by
    by_cases hl : l ∈ Ioc K U
    · rw [← hm]
      exact Finset.le_sup (f := p) (Finset.mem_Ioc.mpr hl)
    · simp [hzero l hl]
  obtain ⟨r, hr⟩ := haccess j (Finset.mem_Ioc.mp hj).1
  let G : Set (ℕ → ℕ) := {x | ∀ k ≤ r, K < x k}
  have hG : MeasurableSet[ℱ r] G := by
    rw [show G = ⋂ k : Fin (r + 1), (fun x : ℕ → ℕ => x k) ⁻¹' Ioi K by
      ext x
      simp only [G, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioi]
      exact ⟨fun h k => h k (by omega), fun h k hk => h ⟨k, by omega⟩⟩]
    exact MeasurableSet.iInter fun k => Filtration.mono ℱ (by omega : (k : ℕ) ≤ r) _
      ((AbsorbedConvergenceAux.stronglyAdapted_chain k).measurable MeasurableSet.of_discrete)
  let μ := canonicalChainMeasure P j
  let A (l : ℕ) := G ∩ {x : ℕ → ℕ | x r = l}
  let shift (x : ℕ → ℕ) (k : ℕ) := x (r + k)
  have hA (l : ℕ) : MeasurableSet[ℱ r] (A l) :=
    hG.inter ((AbsorbedConvergenceAux.stronglyAdapted_chain r).measurable (.singleton l))
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro l m hlm
    exact disjoint_left.mpr fun _ hl hx => hlm (hl.2.symm.trans hx.2)
  have hcover : (⋃ l, A l) = G := by
    ext x
    exact ⟨fun hx => (mem_iUnion.mp hx).choose_spec.1,
      fun hx => mem_iUnion.mpr ⟨x r, hx, rfl⟩⟩
  have hstep : p j ≤ μ G * p j := calc
    p j ≤ μ (⋃ l, A l ∩ shift ⁻¹' B) :=
      measure_mono fun x hx => mem_iUnion.mpr ⟨x r, ⟨fun k _ => (hx k).1, rfl⟩,
        fun k => hx (r + k)⟩
    _ ≤ ∑' l, μ (A l ∩ shift ⁻¹' B) := measure_iUnion_le _
    _ ≤ ∑' l, μ (A l) * p j := ENNReal.tsum_le_tsum fun l => by
      rw [Lamperti.canonicalChain_shift_inter_of_measurable j r l (hA l)
        (fun _ hx => hx.2) hB]
      exact mul_le_mul_right (hp l) _
    _ = μ G * p j := by
      rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisj (fun l => (ℱ).le r _ (hA l)), hcover]
  have hGlt : μ G < 1 := by
    have heq : Gᶜ = {x : ℕ → ℕ | ∃ k ≤ r, x k ∈ Iic K} := by
      ext x
      simp [G, not_lt]
    have hpos : 0 < μ Gᶜ := by
      rw [heq]
      exact (ENNReal.toReal_pos_iff.mp hr).1
    calc
      μ G < μ G + μ Gᶜ := ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
      _ = 1 := prob_add_prob_compl ((ℱ).le r _ hG)
  have hpj : p j = 0 := by
    by_contra hn
    exact hstep.not_gt (by simpa only [mul_comm (p j), one_mul] using
      ENNReal.mul_lt_mul_right hn (measure_ne_top _ _) hGlt)
  exact le_antisymm (hpj ▸ hp i) bot_le

private theorem ae_entrance_high {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K M i : ℕ} {β : ℝ}
    (hKM : K ≤ M) (hβ : 0 < β)
    (haccess : ∀ j, K < j → ∃ r : ℕ, 0 <
      (canonicalChainMeasure P j).real {x | ∃ k ≤ r, x k ∈ Iic K})
    (hsm : Supermartingale
      (stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) ^ β)
        (hittingAfter (fun k ω => ω k) (Iic M) 0)) ℱ (canonicalChainMeasure P i)) :
    ∀ᵐ x ∂canonicalChainMeasure P i,
      extendedAbsorptionTime (fun k ω => ω k) M x ≠ ⊤ := by
  let μ := canonicalChainMeasure P i
  have hb : ∀ᵐ x ∂μ, ∀ U : ℕ, ¬ ∀ k, K < x k ∧ x k ≤ U :=
    ae_all_iff.mpr fun U => ae_bounded_avoids_false (U := U) haccess i
  let E : Set (ℕ → ℕ) := {x | ∀ k, M < x k}
  let A (N : ℕ) : Set (ℕ → ℕ) :=
    {x | hittingAfter (fun k ω => ω k) (Ici N) 0 x <
      hittingAfter (fun k ω => ω k) (Iic M) 0 x}
  have hs (N : ℕ) : E ≤ᵐ[μ] A N := by
    filter_upwards [hb] with x hx hM
    have h : ∃ k, N < x k := by
      by_contra! hn
      exact hx N fun k => ⟨hKM.trans_lt (hM k), hn k⟩
    obtain ⟨k, hk⟩ := h
    change hittingAfter (fun k ω => ω k) (Ici N) 0 x <
      hittingAfter (fun k ω => ω k) (Iic M) 0 x
    have htop : hittingAfter (fun k (z : ℕ → ℕ) => z k) (Iic M) 0 x = ⊤ := by
      apply hittingAfter_eq_top_iff.mpr
      exact fun k _ => not_le_of_gt (hM k)
    rw [htop]
    exact (hittingAfter_le_of_mem (Nat.zero_le k) (show x k ∈ Ici N from hk.le)).trans_lt
      (WithTop.coe_lt_top k)
  have hlim : Tendsto (fun N : ℕ => ((i : ℝ) / N) ^ β) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N : ℕ => (i : ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun x : ℝ => x ^ β) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h := (Real.continuous_rpow_const hβ.le).continuousAt (x := (0 : ℝ))
      simpa only [Real.zero_rpow hβ.ne'] using h.tendsto
    exact hpow.comp hdiv
  have hE : μ.real E ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hm := measure_mono_ae (hs N)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hm).trans
      (measureReal_hittingAfter_Ici_lt_hittingAfter_Iic_le hβ.le
        (Nat.lt_of_succ_le hN) hsm (ae_apply_zero_canonicalChainMeasure P i))
  have hz : μ E = 0 := (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
    (le_antisymm hE ENNReal.toReal_nonneg)
  filter_upwards [compl_mem_ae_iff.mpr hz] with x hx h
  exact hx (extendedAbsorptionTime_eq_top_iff.mp h)

/-- The strict entrance time is finite from positive starts when high excursions have a power
supermartingale and the target set is accessible. -/
public theorem ae_strict_entrance {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K M i : ℕ} {β : ℝ}
    (hKM : K ≤ M) (hβ : 0 < β) (hP0 : P i {0} = 0)
    (haccess : ∀ j, K < j → ∃ r : ℕ, 0 <
      (canonicalChainMeasure P j).real {x | ∃ k ≤ r, x k ∈ Iic K})
    (hsm : ∀ j, M < j → Supermartingale
      (stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) ^ β)
        (hittingAfter (fun k ω => ω k) (Iic M) 0)) ℱ (canonicalChainMeasure P j)) :
    ∀ᵐ x ∂canonicalChainMeasure P i,
      ENat.toENNReal (hittingAfter (fun k ω => ω k) (Iic K) 1 x) ≠ ⊤ := by
  let X (k : ℕ) (x : ℕ → ℕ) := x k
  let T := extendedAbsorptionTime X K
  let B : Set (ℕ → ℕ) := T ⁻¹' {⊤}
  have hB : MeasurableSet B :=
    (measurable_extendedAbsorptionTime X measurable_pi_apply K) (.singleton _)
  have hret (j : ℕ) (hj : M < j) :=
    ae_entrance_high hKM hβ haccess (hsm j hj)
  have hmid (j : ℕ) (hj : j ≤ M) : ∀ᵐ x ∂canonicalChainMeasure P j, x ∉ B := by
    by_cases hjK : K < j
    · exact ae_extendedAbsorptionTime_ne_top_of_accessible
        (fun l hl _ => haccess l hl) hret j hjK hj
    · filter_upwards [ae_apply_zero_canonicalChainMeasure P j] with x hx h
      exact hjK (hx ▸ (extendedAbsorptionTime_eq_top_iff.mp h) 0)
  have hstay (j : ℕ) : canonicalChainMeasure P j B = 0 := by
    by_cases hjM : j ≤ M
    · exact compl_mem_ae_iff.mp (hmid j hjM)
    let μ := canonicalChainMeasure P j
    let τ := hittingAfter X (Iic M) 0
    have hτ : IsStoppingTime ℱ τ :=
      AbsorbedConvergenceAux.stronglyAdapted_chain.adapted.isStoppingTime_hittingAfter
        measurableSet_Iic
    let A (q : ℕ × ℕ) : Set (ℕ → ℕ) := {x | τ x = (q.1 : WithTop ℕ) ∧ x q.1 = q.2}
    let R (q : ℕ × ℕ) : Set (ℕ → ℕ) :=
      A q ∩ (fun (x : ℕ → ℕ) k => x (q.1 + k)) ⁻¹' B
    have hsub : B ≤ᵐ[μ] ⋃ q : ℕ × ℕ, if q.2 ≤ M then R q else ∅ := by
      filter_upwards [hret j (lt_of_not_ge hjM)] with x hx h
      have hfin : τ x ≠ ⊤ := ENat.toENNReal_ne_top.mp hx
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hindex : (τ x).untopA = k := by
        rw [← hk, WithTop.untopA_eq_untop WithTop.coe_ne_top]
        exact (WithTop.untop_eq_iff WithTop.coe_ne_top).mpr rfl
      have hkM : x k ≤ M := hindex ▸ hittingAfter_mem_set_of_ne_top hfin
      refine mem_iUnion.mpr ⟨(k, x k), ?_⟩
      rw [ite_eq_left hkM]
      exact ⟨⟨hk.symm, rfl⟩, extendedAbsorptionTime_eq_top_iff.mpr fun l =>
        (extendedAbsorptionTime_eq_top_iff.mp h) (k + l)⟩
    have hnull (q : ℕ × ℕ) : μ (if q.2 ≤ M then R q else ∅) = 0 := by
      split_ifs with hq
      · exact (Lamperti.canonicalChain_shift_inter_of_measurable j q.1 q.2
          ((hτ.measurableSet_eq q.1).inter
            ((AbsorbedConvergenceAux.stronglyAdapted_chain q.1).measurable (.singleton q.2)))
          (fun _ hx => hx.2) hB).trans (by rw [compl_mem_ae_iff.mp (hmid q.2 hq), mul_zero])
      · exact measure_empty
    exact le_antisymm ((measure_mono_ae hsub).trans_eq (measure_iUnion_null hnull)) bot_le
  have hstrict :
      canonicalChainMeasure P i ((fun (x : ℕ → ℕ) k => x (1 + k)) ⁻¹' B) = 0 := by
    rw [measure_shift_one P i hB]
    calc
      _ = ∑' _j : ℕ, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro j
        cases j with
        | zero => rw [hP0, zero_mul]
        | succ j => rw [hstay (j + 1), mul_zero]
      _ = 0 := tsum_zero
  filter_upwards [compl_mem_ae_iff.mpr hstrict] with x hx h
  apply hx
  apply extendedAbsorptionTime_eq_top_iff.mpr
  intro k
  have ht := ENat.toENNReal_eq_top.mp h
  exact lt_of_not_ge (hittingAfter_eq_top_iff.mp ht (1 + k) (by omega))

end BGW.Probability.TimeChange.FosterEstimates
