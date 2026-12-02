/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LampertiAssemblyAuxCompletion
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCap
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCapLaw
import all BGW.Probability.TimeChange.LampertiAssemblyAuxExcursion
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRemainders
import all BGW.Probability.TimeChange.LampertiAssemblyAuxPoisson
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence

/-!
# Transfer of product cap bounds

The product restart estimates transfer to the original carrier via the chain and gap map.
The only discrepancy is a small-probability event where absorption follows the finite
stopping-index cutoff.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

open BGW.Analysis.RegularVariation

private theorem cap_remainders_of_product
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) {M : ℕ} {β C₂ γ δ : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n)
    (hβ : 0 < β) (hC₂ : 0 < C₂) (hδ : 0 < δ) (hδγ : δ < γ)
    (hmoment : ∀ i, M < i → (∫⁻ x, chainAbsorption M x ^ β ∂canonicalChainMeasure P i) ≤
      ENNReal.ofReal (C₂ * a i ^ β))
    (chain : ∀ n, Ω n → ℕ → ℕ) (gap : ∀ n, Ω n → ℕ → ℝ)
    (hchain : ∀ n, Measurable (chain n)) (hgap : ∀ n, Measurable (gap n))
    (hlawChain : ∀ n, (μ n : Measure (Ω n)).map (chain n) = canonicalChainMeasure P n)
    (hlaw : ∀ n, (μ n : Measure (Ω n)).map (fun ω => (chain n ω, gap n ω)) =
      (canonicalChainMeasure P n).prod ((μ n).map (gap n) : Measure (ℕ → ℝ)))
    (hclock : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n =>
      ((μ n).map (gap n) : Measure (ℕ → ℝ)).real
        {z | ∃ t ∈ Icc 0 R, ε < |(expCount z (positiveScale (a n) * t) : ℝ) / a n - t|})
      atTop (𝓝 0))
    (α : ∀ n, Ω n → ℝ) (cap : ∀ n, ℝ≥0 → Ω n → ℝ)
    (index : ∀ n, ℝ≥0 → Ω n → ℕ) (rawExp : ∀ n, Ω n → ℝ≥0 → ℝ)
    (hmatch : ∀ n, 1 ≤ n → ∀ q : ℕ, ∀ᵐ ω ∂(μ n : Measure (Ω n)),
      chainAbsorption M (chain n ω) ≤ (q : ℝ≥0∞) →
        α n ω = productEntrance M q (a n) (chain n ω, gap n ω) ∧
        ∀ T, cap n T ω = productCap a M q n T (chain n ω, gap n ω) ∧
          capIndex a M q T (chain n ω, gap n ω) = index n T ω)
    (hsize : ∀ n, 1 ≤ n → ∀ ω T, (index n T ω : WithTop ℕ) < chainHit M (chain n ω) →
      (chain n ω (index n T ω) : ℝ) / n ≤ rawExp n ω T)
    (hcross : ∀ n : ℕ, 1 ≤ n → ∀ ω {ε : ℝ}, 0 < ε → ((M : ℝ) + 1) / n ≤ ε / 2 →
      ∀ {T u}, T ≤ u → ε < rawExp n ω u →
        (index n T ω : WithTop ℕ) < chainHit M (chain n ω) ∧
        highBeforeLow chainCoord M (chainHighLevel (ε / 2) n)
          (fun l => chain n ω (index n T ω + l)))
    (hsmall : ∀ η b : ℝ, 0 < η → 0 < b → ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      (μ n : Measure (Ω n)).real
        {ω | η < rawExp n ω T} < b)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hsurv : ∀ᶠ j in atTop, d ≤ (canonicalChainMeasure P j).real
      {x | ENNReal.ofReal (s * a j / 2) < chainAbsorption M x}) :
    (∀ ε > 0, ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop, (μ n : Measure (Ω n)).real
      {ω | ε < dist (α n ω)
        (cap n T ω)} < ε) ∧
    (∀ ε b : ℝ, 0 < ε → 0 < b → ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      (μ n : Measure (Ω n)).real
        {ω | ∃ u : ℝ≥0, T ≤ u ∧ ε < rawExp n ω u} < b) := by
  let ν (n : ℕ) := (μ n).map (gap n)
  let F (n : ℕ) (ω : Ω n) := (chain n ω, gap n ω)
  let m (n : ℕ) := (canonicalChainMeasure P n).prod (ν n : Measure (ℕ → ℝ))
  have hF (n : ℕ) : Measurable (F n) :=
    (hchain n).prodMk (hgap n)
  have hlaw' (n : ℕ) : (μ n : Measure (Ω n)).map (F n) = m n := hlaw n
  obtain ⟨q, hq⟩ := exists_absorption_truncation (ae_canonical_absorption_ne_top hβ hmoment)
  let B (n : ℕ) : Set (Ω n) := {ω | (q n : ℝ≥0∞) < chainAbsorption M (chain n ω)}
  have hB : Tendsto (fun n => (μ n : Measure (Ω n)).real (B n)) atTop (𝓝 0) := by
    apply hq.congr'
    apply Eventually.of_forall
    intro n
    change (canonicalChainMeasure P n).real {x | (q n : ℝ≥0∞) < chainAbsorption M x} =
      (μ n : Measure (Ω n)).real (B n)
    rw [← hlawChain n]
    have h : MeasurableSet {x | (q n : ℝ≥0∞) < chainAbsorption M x} :=
      (measurable_chainAbsorption M) measurableSet_Ioi
    exact measureReal_map_preimage (hchain n) h
  let i (n : ℕ) (T : ℝ≥0) := capIndex a M (q n) T
  have hmatch' (n : ℕ) (hn : 1 ≤ n) : ∀ᵐ ω ∂(μ n : Measure (Ω n)), ω ∉ B n →
      α n ω = productEntrance M (q n) (a n) (F n ω) ∧
        ∀ T, cap n T ω = productCap a M (q n) n T (F n ω) ∧
          i n T (F n ω) = index n T ω := by
    filter_upwards [hmatch n hn (q n)] with ω hω hBω
    exact hω (le_of_not_gt hBω)
  have hsize' (n : ℕ) (hn : 1 ≤ n) (ω : Ω n) (T : ℝ≥0)
      (he : i n T (F n ω) = index n T ω)
      (hlive : (i n T (F n ω) : WithTop ℕ) < chainHit M (chain n ω)) :
      (chain n ω (i n T (F n ω)) : ℝ) / n ≤ rawExp n ω T := by
    rw [he] at hlive ⊢
    exact hsize n hn ω T hlive
  have hpre (n : ℕ) (S : Set ((ℕ → ℕ) × (ℕ → ℝ))) :
      (μ n : Measure (Ω n)).real ((F n) ⁻¹' S) ≤ (m n).real S := by
    rw [← hlaw' n]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (Measure.le_map_apply (hF n).aemeasurable S)
  constructor
  · have hstate (η : ℝ) (hη : 0 < η) : ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
        (m n).real {p | (i n T p : ℝ≥0∞) < chainAbsorption M p.1 ∧
          η * n < (p.1 (i n T p) : ℝ)} < η := by
      filter_upwards [hsmall η (η / 2) hη (half_pos hη)] with T hT
      filter_upwards [hT, hB.eventually_lt_const (half_pos hη),
        eventually_ge_atTop (1 : ℕ)] with n hn hBn h₁
      let S := {p | (i n T p : ℝ≥0∞) < chainAbsorption M p.1 ∧
        η * n < (p.1 (i n T p) : ℝ)}
      let V := {ω | η < rawExp n ω T}
      have hidx := measurable_capIndex a M (q n) T
      have heval : Measurable (fun p : (ℕ → ℕ) × ℕ => p.1 p.2) :=
        measurable_from_prod_countable_left measurable_pi_apply
      have hS : MeasurableSet S :=
        (measurableSet_lt ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp hidx)
          ((measurable_chainAbsorption M).comp measurable_fst)).inter
          (measurableSet_lt measurable_const
            ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
              (heval.comp (measurable_fst.prodMk hidx))))
      change (m n).real S < η
      rw [← hlaw' n, measureReal_map_preimage (hF n) hS]
      refine ((measureReal_mono_ae (t := B n ∪ V) ?_).trans (measureReal_union_le _ _)).trans_lt
        (by change (μ n : Measure (Ω n)).real (B n) + (μ n : Measure (Ω n)).real V < η; linarith)
      filter_upwards [hmatch' n h₁] with ω hω hSω
      by_cases hBω : ω ∈ B n
      · exact Or.inl hBω
      have h := hSω.1
      have h' := hSω.2
      exact Or.inr ((lt_div_iff₀ (by exact_mod_cast h₁)).mpr h' |>.trans_le
        (hsize' n h₁ ω T ((hω hBω).2 T).2 (ENat.natCast_lt_toENNReal.mp h)))
    intro ε hε
    let d := ε / 2
    have hd : 0 < d := half_pos hε
    have hrem := eventually_productCap_remainder hβ hC₂ hmoment hrv hmono hpos hδ hδγ q ν
      hclock hstate d hd
    filter_upwards [hrem] with T hT
    filter_upwards [hT, hB.eventually_lt_const hd, eventually_ge_atTop (1 : ℕ)] with n hn hb hn₁
    let S := {p | d < dist (productEntrance M (q n) (a n) p) (productCap a M (q n) n T p)}
    have hle : (μ n : Measure (Ω n)).real {ω | ε < dist (α n ω)
        (cap n T ω)} ≤ (μ n : Measure (Ω n)).real (B n) + (m n).real S := by
      refine ((measureReal_mono_ae (t := B n ∪ (F n) ⁻¹' S) ?_).trans
        (measureReal_union_le _ _)).trans (add_le_add_right (hpre n S) _)
      filter_upwards [hmatch' n hn₁] with ω hω herr
      by_cases hBω : ω ∈ B n
      · exact Or.inl hBω
      right
      change d < dist (productEntrance M (q n) (a n) (F n ω)) (productCap a M (q n) n T (F n ω))
      rw [← (hω hBω).1, ← ((hω hBω).2 T).1]
      exact (half_lt_self hε).trans herr
    exact hle.trans_lt (by change (m n).real S < d at hn; dsimp [d] at hn hb; linarith)
  · intro ε b hε hb
    let r := b / 4
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨η, hη, hTail⟩ :=
      eventually_highBeforeLow_small hβ hC₂ hmoment hrv hmono hpos hδ hδγ
        hs hd hsurv (half_pos hε) hr
    have hMlim : Tendsto (fun n : ℕ => ((M : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hsmall η r hη hr] with T hT
    filter_upwards [hT, hB.eventually_lt_const hr, hTail, eventually_ge_atTop (1 : ℕ),
      hMlim.eventually_le_const (half_pos hε)] with n hn hBn hTailn hn₁ hM
    let V := {ω | η < rawExp n ω T}
    let S := {p : (ℕ → ℕ) × (ℕ → ℝ) | M < p.1 (i n T p) ∧ (p.1 (i n T p) : ℝ) ≤ η * n ∧
      highBeforeLow chainCoord M (chainHighLevel (ε / 2) n)
        (fun l => p.1 (i n T p + l))}
    have hS : (m n).real S ≤ r :=
      measureReal_product_after_cap_le (ν n) T η r hr.le hTailn
    refine lt_of_le_of_lt ((measureReal_mono_ae (t := (B n ∪ V) ∪ (F n) ⁻¹' S) ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (hpre n S)))) ?_
    swap
    · change (μ n : Measure (Ω n)).real V < r at hn
      dsimp [r] at hn hBn hS
      linarith
    filter_upwards [hmatch' n hn₁] with ω hω ⟨u, hTu, hlarge⟩
    by_cases hBω : ω ∈ B n
    · exact Or.inl (Or.inl hBω)
    by_cases hV : ω ∈ V
    · exact Or.inl (Or.inr hV)
    right
    have he := ((hω hBω).2 T).2
    have hcr := hcross n hn₁ ω hε hM hTu hlarge
    rw [← he] at hcr
    obtain ⟨hl, hc⟩ := hcr
    have hle := (hsize' n hn₁ ω T he hl).trans (le_of_not_gt hV)
    exact ⟨lt_of_not_ge (notMem_of_lt_hittingAfter hl (Nat.zero_le _)),
      (div_le_iff₀ (by exact_mod_cast hn₁)).mp hle, hc⟩

end BGW.Probability.TimeChange.Lamperti
