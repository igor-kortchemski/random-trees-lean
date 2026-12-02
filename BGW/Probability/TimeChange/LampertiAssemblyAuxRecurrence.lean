/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.AbsorbedConvergence
import BGW.Probability.TimeChange.AbsorbedConvergenceAux
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence

/-!
# Accessibility and repeated return

The maximal probability of avoiding the lower set is attained among the intermediate states.
Restarting after an accessibility trial forces that maximum to be zero.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BGW.Probability.TimeChange.Lamperti

open BGW.Probability.TimeChange.AbsorbedConvergenceAux

local notation "ChainFiltration" => Filtration.piLE (X := fun _ : ℕ => ℕ)

private def avoids (K : ℕ) : Set (ℕ → ℕ) := {x | ∀ k, K < x k}

private theorem measurableSet_avoids (K : ℕ) : MeasurableSet (avoids K) := by
  rw [show avoids K = ⋂ k : ℕ, (fun x : ℕ → ℕ => x k) ⁻¹' Ioi K by
    ext x
    simp [avoids]]
  exact MeasurableSet.iInter fun k => measurable_pi_apply k MeasurableSet.of_discrete

private theorem measure_avoids_le_at_restart {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    (i K : ℕ) {σ : (ℕ → ℕ) → WithTop ℕ} (hσ : IsStoppingTime ChainFiltration σ)
    {G : Set (ℕ → ℕ)} {S : ℕ → Set (ℕ → ℕ)}
    (hS : ∀ k, MeasurableSet[ChainFiltration k] (S k))
    (hG : ∀ k, S k ⊆ G) {b : ℝ≥0∞}
    (hb : ∀ k x, x ∈ S k → canonicalChainMeasure P (x k) (avoids K) ≤ b)
    (hreturn : ∀ᵐ x ∂canonicalChainMeasure P i, x ∈ avoids K →
      ∃ k : ℕ, σ x = k ∧ x ∈ S k) :
    canonicalChainMeasure P i (avoids K) ≤ canonicalChainMeasure P i G * b := by
  let μ := canonicalChainMeasure P i
  let A (q : ℕ × ℕ) : Set (ℕ → ℕ) := {x | σ x = q.1 ∧ x q.1 = q.2} ∩ S q.1
  let R (q : ℕ × ℕ) := A q ∩ (fun (x : ℕ → ℕ) n => x (q.1 + n)) ⁻¹' avoids K
  have hA (q : ℕ × ℕ) : MeasurableSet[ChainFiltration q.1] (A q) :=
    ((hσ.measurableSet_eq q.1).inter
      ((stronglyAdapted_chain q.1).measurable (measurableSet_singleton q.2))).inter (hS q.1)
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro q r hqr
    refine Set.disjoint_left.mpr fun x hx hy => hqr ?_
    have h := WithTop.coe_injective (hx.1.1.symm.trans hy.1.1)
    exact Prod.ext h (hx.1.2.symm.trans ((congrArg x h).trans hy.1.2))
  have hsub : ∀ᵐ x ∂μ, x ∈ avoids K → x ∈ ⋃ q, R q := by
    filter_upwards [hreturn] with x hx h
    obtain ⟨k, hk, hSk⟩ := hx h
    exact mem_iUnion.mpr ⟨(k, x k), ⟨⟨hk, rfl⟩, hSk⟩, fun l => h (k + l)⟩
  have hbound (q : ℕ × ℕ) : μ (R q) ≤ μ (A q) * b := by
    change μ (A q ∩ (fun x n => x (q.1 + n)) ⁻¹' avoids K) ≤ _
    rw [canonicalChain_shift_inter i q.1 q.2 (hA q) (fun _ hx => hx.1.2)
      (measurableSet_avoids K)]
    by_cases hne : (A q).Nonempty
    · obtain ⟨x, hx⟩ := hne
      exact mul_le_mul_right (hx.1.2 ▸ hb q.1 x hx.2) _
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  calc
    μ (avoids K) ≤ μ (⋃ q, R q) := measure_mono_ae hsub
    _ ≤ ∑' q, μ (R q) := measure_iUnion_le _
    _ ≤ ∑' q, μ (A q) * b := ENNReal.tsum_le_tsum hbound
    _ = μ (⋃ q, A q) * b := by
      rw [ENNReal.tsum_mul_right,
        measure_iUnion hdisj (fun q => Filtration.le ChainFiltration _ _ (hA q))]
    _ ≤ μ G * b := mul_le_mul_left (measure_mono (iUnion_subset fun q x hx => hG _ hx.2)) _

private theorem ae_finite_absorption_of_accessible
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K M : ℕ}
    (haccess : ∀ j, K < j → j ≤ M → ∃ r : ℕ, 0 <
      (canonicalChainMeasure P j).real {x | ∃ k ≤ r, x k ∈ Iic K})
    (hret : ∀ i, M < i → ∀ᵐ x ∂canonicalChainMeasure P i,
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x ≠ ⊤)
    (j : ℕ) (hKj : K < j) (hjM : j ≤ M) :
    ∀ᵐ x ∂canonicalChainMeasure P j,
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K x ≠ ⊤ := by
  let u (i : ℕ) := canonicalChainMeasure P i (avoids K)
  let I := Finset.Icc (K + 1) M
  have hjI : j ∈ I := Finset.mem_Icc.mpr ⟨by omega, hjM⟩
  let b := I.sup u
  obtain ⟨j₀, hj₀, hbj₀⟩ := I.exists_mem_eq_sup ⟨j, hjI⟩ u
  have hbj : b = u j₀ := hbj₀
  have hbfinite : b ≠ ⊤ := hbj ▸ measure_ne_top _ _
  have hzero (i : ℕ) (hi : i ≤ K) : u i = 0 := by
    apply compl_mem_ae_iff.mp
    filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with x hx
    intro hx'
    exact (not_lt_of_ge (hx ▸ hi)) (hx' 0)
  have hlow (i : ℕ) (hi : i ≤ M) : u i ≤ b := by
    by_cases hKi : K < i
    · exact Finset.le_sup (f := u) (Finset.mem_Icc.mpr ⟨by omega, hi⟩)
    · rw [hzero i (le_of_not_gt hKi)]
      exact bot_le
  have hall (i : ℕ) : u i ≤ b := by
    by_cases hi : i ≤ M
    · exact hlow i hi
    · let σ := hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0
      have hS (k : ℕ) : MeasurableSet[ChainFiltration k] {x : ℕ → ℕ | x k ≤ M} :=
        (stronglyAdapted_chain k).measurable
          (show MeasurableSet (Iic M) from MeasurableSet.of_discrete)
      have hR : ∀ᵐ x ∂canonicalChainMeasure P i, x ∈ avoids K →
          ∃ k : ℕ, σ x = k ∧ x k ≤ M := by
        filter_upwards [hret i (lt_of_not_ge hi)] with x hx _
        have hf : σ x ≠ ⊤ := ENat.toENNReal_ne_top.mp hx
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hf
        refine ⟨k, hk.symm, ?_⟩
        have he : (σ x).untopA = k := by
          rw [← hk, WithTop.untopA_eq_untop WithTop.coe_ne_top]
          exact (WithTop.untop_eq_iff WithTop.coe_ne_top).mpr rfl
        rw [← he]
        exact hittingAfter_mem_set_of_ne_top hf
      simpa only [u, measure_univ, one_mul] using
        (measure_avoids_le_at_restart (P := P) i K isStoppingTime_chain_hit
          (G := univ) hS (fun _ => subset_univ _) (fun k x hx => hlow (x k) hx) hR)
  have hj₀' := Finset.mem_Icc.mp hj₀
  obtain ⟨r, hr⟩ := haccess j₀ (by omega) hj₀'.2
  let G : Set (ℕ → ℕ) := {x | ∀ k ≤ r, K < x k}
  have hS (k : ℕ) : MeasurableSet[ChainFiltration k] (if k = r then G else ∅) := by
    split_ifs with h
    · subst k
      have heq : G = ⋂ k : Fin (r + 1), (fun x : ℕ → ℕ => x k) ⁻¹' Ioi K := by
        ext x
        simp only [G, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioi]
        exact ⟨fun h k => h k (by omega), fun h k hk => h ⟨k, by omega⟩⟩
      rw [heq]
      exact MeasurableSet.iInter fun k =>
        Filtration.mono ChainFiltration (by omega : (k : ℕ) ≤ r) _
          ((stronglyAdapted_chain k).measurable MeasurableSet.of_discrete)
    · exact @MeasurableSet.empty _ (ChainFiltration k)
  have hsub (k : ℕ) : (if k = r then G else ∅) ⊆ G := by split_ifs <;> simp
  have hR : ∀ᵐ x ∂canonicalChainMeasure P j₀, x ∈ avoids K →
      ∃ k : ℕ, (r : WithTop ℕ) = k ∧ x ∈ (if k = r then G else ∅) := by
    exact ae_of_all _ fun x hx => ⟨r, rfl, by simpa [G] using fun k (_ : k ≤ r) => hx k⟩
  have hstep : b ≤ canonicalChainMeasure P j₀ G * b := by
    calc
      b = u j₀ := hbj
      _ ≤ _ := measure_avoids_le_at_restart j₀ K (isStoppingTime_const _ r) hS hsub
        (fun k x _ => hall (x k)) hR
  have hg : canonicalChainMeasure P j₀ G < 1 := by
    have heq : Gᶜ = {x | ∃ k ≤ r, x k ∈ Iic K} := by ext x; simp [G, not_lt]
    have hG : MeasurableSet G := Filtration.le ChainFiltration _ _ (by simpa using hS r)
    have hpos : 0 < canonicalChainMeasure P j₀ Gᶜ := by
      rw [heq]
      exact ENNReal.toReal_pos_iff.mp hr |>.1
    have hsum := prob_add_prob_compl (μ := canonicalChainMeasure P j₀) hG
    calc
      canonicalChainMeasure P j₀ G < canonicalChainMeasure P j₀ G +
          canonicalChainMeasure P j₀ Gᶜ :=
        ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
      _ = 1 := hsum
  have hb : b = 0 := by
    by_contra hne
    exact hstep.not_gt (by simpa only [mul_comm b, one_mul] using
      ENNReal.mul_lt_mul_right hne hbfinite hg)
  have hmass : canonicalChainMeasure P j (avoids K) = 0 :=
    le_antisymm (hb ▸ hall j) bot_le
  filter_upwards [compl_mem_ae_iff.mpr hmass] with x hx
  exact fun h => hx (extendedAbsorptionTime_eq_top_iff.mp h)

/-- A high crossing followed by a conditional lifetime tail produces a lifetime tail of the
original chain. The estimate needs neither a drift inequality nor a Lyapunov function. -/
private theorem measure_high_mul_le_absorption_tail
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] (i M N : ℕ) (R q : ℝ≥0∞)
    (h : ∀ j ≥ N, q ≤ canonicalChainMeasure P j {x | R < chainAbsorption M x}) :
    canonicalChainMeasure P i {x | highBeforeLow chainCoord M N x} * q ≤
      canonicalChainMeasure P i {x | R < chainAbsorption M x} := by
  let μ := canonicalChainMeasure P i
  let σ := hittingAfter chainCoord (Ici N) 0
  let τ := hittingAfter chainCoord (Iic M) 0
  let B := {x | R < chainAbsorption M x}
  let E (k : ℕ) := {x | σ x = (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ x}
  let F (v : ℕ × ℕ) := E v.1 ∩ {x | x v.1 = v.2}
  let G (v : ℕ × ℕ) := F v ∩ (fun (x : ℕ → ℕ) l => x (v.1 + l)) ⁻¹' B
  have hB : MeasurableSet B := (measurable_chainAbsorption M) measurableSet_Ioi
  have hF (v : ℕ × ℕ) : MeasurableSet[ChainFiltration v.1] (F v) :=
    (((isStoppingTime_chain_hit (B := Ici N)).measurableSet_eq v.1).inter
        ((isStoppingTime_chain_hit (B := Iic M)).measurableSet_gt v.1)).inter
      ((stronglyAdapted_chain v.1).measurable (measurableSet_singleton v.2))
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro v w hvw
    apply disjoint_left.mpr
    rintro x ⟨⟨hv, _⟩, hxv⟩ ⟨⟨hw, _⟩, hxw⟩
    have he := WithTop.coe_injective (hv.symm.trans hw)
    exact hvw (Prod.ext he (hxv.symm.trans ((congrArg x he).trans hxw)))
  have hF_eq : (⋃ v, F v) = {x | highBeforeLow chainCoord M N x} := by
    ext x
    constructor
    · rintro hx
      obtain ⟨v, ⟨hv, ht⟩, _⟩ := mem_iUnion.mp hx
      exact hv.trans_lt ht
    · intro hx
      have hfin : σ x ≠ ⊤ := ne_top_of_lt hx
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
      exact mem_iUnion.mpr ⟨(k, x k), ⟨hk.symm, hk.trans_lt hx⟩, rfl⟩
  have hG (v : ℕ × ℕ) : MeasurableSet (G v) :=
    (Filtration.le _ _ _ (hF v)).inter (hB.preimage
      (Measurable.of_eval fun l => measurable_pi_apply (v.1 + l)))
  have hsub : (⋃ v, G v) ⊆ B := by
    intro x hx
    obtain ⟨v, ⟨⟨_, hxt⟩, _⟩, htail⟩ := mem_iUnion.mp hx
    change R < chainAbsorption M x
    rw [chainAbsorption_shift M v.1 x (fun l hl =>
      lt_of_not_ge (notMem_of_lt_hittingAfter
        ((WithTop.coe_lt_coe.mpr hl).trans hxt) (Nat.zero_le l)))]
    exact htail.trans_le (le_add_of_nonneg_left zero_le)
  have hle (v : ℕ × ℕ) : μ (F v) * q ≤ μ (G v) := by
    change _ ≤ μ (F v ∩ _)
    rw [canonicalChain_shift_inter i v.1 v.2 (hF v) (fun _ hx => hx.2) hB]
    by_cases hv : (F v).Nonempty
    · obtain ⟨x, ⟨hs, _⟩, hj⟩ := hv
      have hf : σ x ≠ ⊤ := hs.trans_ne WithTop.coe_ne_top
      have hm := hittingAfter_mem_set_of_ne_top hf
      change x (σ x).untopA ∈ Ici N at hm
      rw [hs, show (↑v.1 : WithTop ℕ).untopA = v.1 from rfl, hj] at hm
      exact mul_le_mul_right (h _ hm) _
    · rw [not_nonempty_iff_eq_empty.mp hv, measure_empty, zero_mul, zero_mul]
  calc
    _ = μ (⋃ v, F v) * q := by rw [hF_eq]
    _ = ∑' v, μ (F v) * q := by
      rw [measure_iUnion hdisj (fun v => Filtration.le _ _ _ (hF v)), ENNReal.tsum_mul_right]
    _ ≤ ∑' v, μ (G v) := ENNReal.tsum_le_tsum hle
    _ = μ (⋃ v, G v) := (measure_iUnion (fun v w hvw =>
      (hdisj hvw).mono inter_subset_left inter_subset_left) hG).symm
    _ ≤ μ B := measure_mono hsub

end BGW.Probability.TimeChange.Lamperti
