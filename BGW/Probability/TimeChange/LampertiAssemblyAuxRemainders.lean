/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LampertiAssemblyAuxCap
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCapLaw
import all BGW.Probability.TimeChange.LampertiAssemblyAuxPoisson
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import BGW.Probability.TimeChange.AbsorbedConvergenceAux

/-!
# Lifetime remainders on the chain and arrival product

The finite raw-cap representation satisfies the stopping, counting, and tightness conditions
for the product restart estimate.
-/

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

open BGW.Analysis.RegularVariation AbsorbedConvergenceAux

private noncomputable def positiveScale (r : ℝ) : ℝ := if 0 < r then r else 1

private theorem positiveScale_pos (r : ℝ) : 0 < positiveScale r := by
  unfold positiveScale
  split_ifs <;> positivity

private noncomputable def productEntrance (M q : ℕ) (r : ℝ)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) : ℝ :=
  arrivals p.2 ((chainHit M p.1).untopD q) / positiveScale r

private theorem measurable_productEntrance (M q : ℕ) (r : ℝ) :
    Measurable (productEntrance M q r) := by
  have hhit : Measurable (chainHit M) :=
    (isStoppingTime_chain_hit (B := Iic M)).measurable'
  have hm : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) => (chainHit M p.1).untopD q) :=
    (measurable_of_countable (fun k : WithTop ℕ => k.untopD q)).comp
      (hhit.comp measurable_fst)
  have hsum : Measurable (fun p : (ℕ → ℝ) × ℕ => arrivals p.1 p.2) :=
    measurable_from_prod_countable_left fun k =>
      (RealWalk.measurable_partialSum k).comp measurable_regularGaps
  exact (hsum.comp (measurable_snd.prodMk hm)).div_const _

private noncomputable abbrev productCap (a : ℕ → ℝ) (M q n : ℕ) (T : ℝ≥0)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) : ℝ :=
  capCountTime a M q T p / positiveScale (a n)

private theorem productCap_le_entrance {a : ℕ → ℝ} {M : ℕ} (ha : ∀ j, M < j → 0 < a j)
    (n q : ℕ) (T : ℝ≥0) (p : (ℕ → ℕ) × (ℕ → ℝ)) :
    productCap a M q n T p ≤ productEntrance M q (a n) p := by
  apply div_le_div_of_nonneg_right _ (positiveScale_pos _).le
  let j := capIndex a M q T p
  have hj := capIndex_le_hit a M q T p
  have hjq := capIndex_le a M q T p
  cases hh : chainHit M p.1 with
  | top =>
    change capCountTime a M q T p ≤ arrivals p.2 q
    by_cases he : j = q
    · simp only [capCountTime, ← show j = capIndex a M q T p from rfl, he,
        lt_self_iff_false, false_and, ite_false, add_zero, le_refl]
    · exact (capCountTime_bounds ha q T p).2.le.trans
        ((arrivals_strictMono _).monotone (Nat.succ_le_of_lt (lt_of_le_of_ne hjq he)))
  | coe k =>
    have hjk : j ≤ k := WithTop.coe_le_coe.mp (hj.trans_eq hh)
    change capCountTime a M q T p ≤ arrivals p.2 k
    by_cases he : j = k
    · have hmem := hittingAfter_mem_set_of_ne_top (hh.trans_ne WithTop.coe_ne_top)
      change p.1 (chainHit M p.1).untopA ≤ M at hmem
      rw [hh] at hmem
      change p.1 k ≤ M at hmem
      simp only [capCountTime, ← show j = capIndex a M q T p from rfl, he,
        hmem.not_gt, and_false, ite_false, add_zero, le_refl]
    · exact (capCountTime_bounds ha q T p).2.le.trans
        ((arrivals_strictMono _).monotone (Nat.succ_le_of_lt (lt_of_le_of_ne hjk he)))

private theorem capIndex_count {a : ℕ → ℝ} {M : ℕ} (ha : ∀ j, M < j → 0 < a j)
    (n q : ℕ) (T : ℝ≥0) (p : (ℕ → ℕ) × (ℕ → ℝ)) :
    expCount p.2 (positiveScale (a n) * productCap a M q n T p) = capIndex a M q T p := by
  rw [show positiveScale (a n) * productCap a M q n T p = capCountTime a M q T p from
    mul_div_cancel₀ _ (positiveScale_pos _).ne']
  exact expCount_arrival p.2 (capCountTime_bounds ha q T p).1 (capCountTime_bounds ha q T p).2

private theorem productEntrance_count {M : ℕ} {p : (ℕ → ℕ) × (ℕ → ℝ)}
    (q : ℕ) (r : ℝ) (hf : chainAbsorption M p.1 ≠ ⊤) :
    chainAbsorption M p.1 =
      ENNReal.ofReal (expCount p.2 (positiveScale r * productEntrance M q r p) : ℝ) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ENat.toENNReal_ne_top.mp hf)
  have h : chainAbsorption M p.1 = (k : ℝ≥0∞) :=
    (congrArg ENat.toENNReal hk.symm).trans (ENat.toENNReal_coe k)
  rw [h, productEntrance, mul_div_cancel₀ _ (positiveScale_pos _).ne',
    show chainHit M p.1 = (k : WithTop ℕ) from hk.symm]
  change (k : ℝ≥0∞) = ENNReal.ofReal (expCount p.2 (arrivals p.2 k) : ℝ)
  rw [expCount_at_arrival, ENNReal.ofReal_natCast]

private theorem productEntrance_tight {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} {M : ℕ} {β C₂ : ℝ} (hβ : 0 < β) (hC₂ : 0 < C₂)
    (hmoment : ∀ i, M < i → (∫⁻ x, chainAbsorption M x ^ β ∂canonicalChainMeasure P i) ≤
      ENNReal.ofReal (C₂ * a i ^ β))
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (q : ℕ → ℕ)
    (ν : ℕ → ProbabilityMeasure (ℕ → ℝ))
    (hclock : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n => (ν n : Measure (ℕ → ℝ)).real
      {z | ∃ t ∈ Icc 0 R, ε < |(expCount z (positiveScale (a n) * t) : ℝ) / a n - t|})
      atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ((canonicalChainMeasure P n).prod (ν n : Measure (ℕ → ℝ))).real
      {p | B < productEntrance M (q n) (a n) p} < ε := by
  have hsmall : Tendsto (fun t : ℝ => C₂ / t ^ β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hβ)
  obtain ⟨t, ht, hsmallt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hsmall.eventually_lt_const (half_pos hε))).exists
  let B := 2 * t
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (hclock B (t / 2) (half_pos ht)).eventually_lt_const (half_pos hε)] with n hn hc
  let A := {x | ENNReal.ofReal (t * a n) < chainAbsorption M x}
  let C := {z | ∃ u ∈ Icc 0 B, t / 2 <
    |(expCount z (positiveScale (a n) * u) : ℝ) / a n - u|}
  let μ := (canonicalChainMeasure P n).prod (ν n : Measure (ℕ → ℝ))
  have hA := (measureReal_absorption_tail_le hβ hC₂ hmoment (hpos n hn) ht).trans_lt hsmallt
  have hcount : ∀ᵐ p ∂μ, chainAbsorption M p.1 ≠ ⊤ :=
    (Measure.ae_prod_iff_ae_ae
      (((measurable_chainAbsorption M).comp measurable_fst)
        (measurableSet_singleton (⊤ : ℝ≥0∞))).compl).mpr
      ((ae_canonical_absorption_ne_top hβ hmoment n).mono fun x hx => ae_of_all _ fun _ => hx)
  have hsub : ∀ᵐ p ∂μ, B < productEntrance M (q n) (a n) p →
      p ∈ (A ×ˢ univ) ∪ (univ ×ˢ C) := by
    filter_upwards [hcount] with p hf hα
    by_cases hz : p.2 ∈ C
    · exact Or.inr ⟨mem_univ _, hz⟩
    left
    have hB₀ : 0 ≤ B := by dsimp [B]; positivity
    have hgood : |(expCount p.2 (positiveScale (a n) * B) : ℝ) / a n - B| ≤ t / 2 :=
      le_of_not_gt (fun h => hz ⟨B, ⟨hB₀, le_rfl⟩, h⟩)
    have hlt : t * a n < (expCount p.2 (positiveScale (a n) * B) : ℝ) := by
      apply (lt_div_iff₀ (hpos n hn)).mp
      dsimp only [B] at hgood
      linarith [(abs_le.mp hgood).1]
    have hcount' := monotone_expCount p.2 (mul_le_mul_of_nonneg_left hα.le
      (positiveScale_pos (a n)).le)
    have hle : (expCount p.2 (positiveScale (a n) * B) : ℝ) ≤
        expCount p.2 (positiveScale (a n) * productEntrance M (q n) (a n) p) := by
      exact_mod_cast hcount'
    have hlt' := hlt.trans_le hle
    refine ⟨?_, mem_univ _⟩
    change ENNReal.ofReal (t * a n) < chainAbsorption M p.1
    rw [productEntrance_count (q n) (a n) hf]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_pos ht (hpos n hn)).le).mpr hlt'
  refine ((measureReal_mono_ae hsub).trans (measureReal_union_le _ _)).trans_lt ?_
  change μ.real (A ×ˢ univ) + μ.real (univ ×ˢ C) < ε
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, mul_one, one_mul]
  exact (add_lt_add hA hc).trans_le (by linarith)

private theorem eventually_productCap_remainder {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} {M : ℕ} {β C₂ γ δ : ℝ} (hβ : 0 < β) (hC₂ : 0 < C₂)
    (hmoment : ∀ i, M < i → (∫⁻ x, chainAbsorption M x ^ β ∂canonicalChainMeasure P i) ≤
      ENNReal.ofReal (C₂ * a i ^ β))
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hδ : 0 < δ) (hδγ : δ < γ)
    (q : ℕ → ℕ) (ν : ℕ → ProbabilityMeasure (ℕ → ℝ))
    (hclock : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n => (ν n : Measure (ℕ → ℝ)).real
      {z | ∃ t ∈ Icc 0 R, ε < |(expCount z (positiveScale (a n) * t) : ℝ) / a n - t|})
      atTop (𝓝 0))
    (hstate : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      ((canonicalChainMeasure P n).prod (ν n : Measure (ℕ → ℝ))).real
        {p | (capIndex a M (q n) T p : ℝ≥0∞) < chainAbsorption M p.1 ∧
          η * n < (p.1 (capIndex a M (q n) T p) : ℝ)} < η) :
    ∀ ε > 0, ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      ((canonicalChainMeasure P n).prod (ν n : Measure (ℕ → ℝ))).real
        {p | ε < dist (productEntrance M (q n) (a n) p) (productCap a M (q n) n T p)} < ε := by
  let μ (n : ℕ) : ProbabilityMeasure ((ℕ → ℕ) × (ℕ → ℝ)) :=
    ⟨(canonicalChainMeasure P n).prod (ν n : Measure (ℕ → ℝ)), inferInstance⟩
  have ha (j : ℕ) (hj : M < j) := hpos j (by omega)
  refine eventually_measureReal_dist_absorptionTime_cap_lt μ ν
    (start := id) (fun _ => rfl) hβ hC₂ hmoment hrv hmono hpos hδ hδγ
    (N := fun n z t => (expCount z (positiveScale (a n) * t) : ℝ))
    (α := fun n => productEntrance M (q n) (a n))
    (Acap := fun n => productCap a M (q n) n) (σ := fun n => capIndex a M (q n))
    (fun n z _ _ h => Nat.cast_le.mpr (monotone_expCount z
      (mul_le_mul_of_nonneg_left h (positiveScale_pos _).le))) hclock ?_ ?_
    (fun n => productCap_le_entrance ha n (q n)) ?_
    (fun n => measurable_capIndex a M (q n))
    (fun n => capIndex_isStoppingTime a M (q n)) ?_ hstate
  · intro n
    have hfinite : ∀ᵐ p ∂(μ n : Measure ((ℕ → ℕ) × (ℕ → ℝ))), chainAbsorption M p.1 ≠ ⊤ :=
      (Measure.ae_prod_iff_ae_ae
        (((measurable_chainAbsorption M).comp measurable_fst)
          (measurableSet_singleton (⊤ : ℝ≥0∞))).compl).mpr
        ((ae_canonical_absorption_ne_top hβ hmoment n).mono fun x hx => ae_of_all _ fun _ => hx)
    filter_upwards [hfinite] with p hp
    exact productEntrance_count (q n) (a n) hp
  · intro n T p
    exact div_nonneg ((arrivals_nonneg _ _).trans (capCountTime_bounds ha _ _ _).1)
      (positiveScale_pos _).le
  · intro n T p
    exact_mod_cast (capIndex_count ha n (q n) T p).symm
  · intro T ε hε
    obtain ⟨B, hB⟩ := productEntrance_tight hβ hC₂ hmoment hpos q ν hclock ε hε
    exact ⟨B, hB.mono fun n hn =>
      (measureReal_mono (μ := (canonicalChainMeasure P n).prod (ν n : Measure (ℕ → ℝ)))
        (s₁ := {p | B < productCap a M (q n) n T p})
        (s₂ := {p | B < productEntrance M (q n) (a n) p})
        (fun p hp => hp.trans_le (productCap_le_entrance ha n (q n) T p))).trans_lt hn⟩

end BGW.Probability.TimeChange.Lamperti
