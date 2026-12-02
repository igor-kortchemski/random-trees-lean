/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.FiniteGeneration
public import BGW.StableTrees.Survival
import all BGW.Spine.SurvivedGenerationTailAuxBounds
import all BGW.Spine.SurvivedGenerationTailAuxSmallBall
import all BGW.Spine.SurvivedGenerationTailAuxPGF
import all BGW.Spine.SurvivedGenerationTailAuxDecay

/-!
# Survived-generation tails

Normalized generation sizes of the size-biased Kesten tree, their generating functions, and the
associated conditional Laplace and small-ball estimates.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open BGW BGW.LocallyFinite
open BGW.StableTrees BGW.StableTrees.Survival
open scoped ENNReal BigOperators Topology

namespace BGW.Spine

/-- The generation size normalized by the ordinary probability of surviving to that generation.
It vanishes when either factor vanishes. For the degenerate point mass at zero offspring this occurs
at every positive generation, while at generation zero `p₀Z₀ = 1`. -/
noncomputable def survivedGeneration (μ : PMF ℕ) (n : ℕ) (T : Tree) : ℝ :=
  survivalProb μ n * (generationSize T n : ℝ)

/-- One-step Kesten generation PGF recursion from root branching: one distinguished Kesten
child and the remaining ordinary children. This is a private proof-route helper for the small-ball
and reciprocal estimates. -/
private theorem survivedGeneration_pgf_succ (μ : PMF ℕ)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ T, s ^ generationSize T (n + 1) ∂treeLaw μ.toMeasure hm0 hmfin) =
      (∫ T, s ^ generationSize T n ∂treeLaw μ.toMeasure hm0 hmfin) *
        ∫ k : ℕ, (∫ U, s ^ generationSize U n ∂bienaymeLaw μ.toMeasure) ^ (k - 1)
          ∂(sizeBiased μ.toMeasure hm0 hmfin).toMeasure := by
  let Q : ℝ := ∫ U, s ^ generationSize U n ∂bienaymeLaw μ.toMeasure
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => pow_nonneg hs0 _
  have hQm : AEStronglyMeasurable (fun U : Tree => s ^ generationSize U n)
      (bienaymeLaw μ.toMeasure) :=
    ((measurable_of_countable _).comp (measurable_generationSize n)).aestronglyMeasurable
  have hQi : Integrable (fun U : Tree => s ^ generationSize U n)
      (bienaymeLaw μ.toMeasure) := by
    apply (integrable_const (1 : ℝ)).mono' hQm
    filter_upwards [] with U
    rw [Real.norm_of_nonneg (pow_nonneg hs0 _)]
    exact pow_le_one₀ hs0 hs1
  have hQ : ENNReal.ofReal Q = ∫⁻ U, (ENNReal.ofReal s) ^ generationSize U n
      ∂bienaymeLaw μ.toMeasure := by
    have hh := ofReal_integral_eq_lintegral_ofReal hQi
      (Filter.Eventually.of_forall fun _ => pow_nonneg hs0 _)
    simp_rw [ENNReal.ofReal_pow hs0] at hh
    exact hh
  have hL0 : 0 ≤ᵐ[treeLaw μ.toMeasure hm0 hmfin]
      fun T : Tree => s ^ generationSize T (n + 1) :=
    Filter.Eventually.of_forall fun _ => pow_nonneg hs0 _
  have hK0 : 0 ≤ᵐ[treeLaw μ.toMeasure hm0 hmfin] fun T : Tree => s ^ generationSize T n :=
    Filter.Eventually.of_forall fun _ => pow_nonneg hs0 _
  have hS0 : 0 ≤ᵐ[(sizeBiased μ.toMeasure hm0 hmfin).toMeasure] fun k : ℕ => Q ^ (k - 1) :=
    Filter.Eventually.of_forall fun _ => pow_nonneg hQ0 _
  have hLm : AEStronglyMeasurable (fun T : Tree => s ^ generationSize T (n + 1))
      (treeLaw μ.toMeasure hm0 hmfin) :=
    ((measurable_of_countable _).comp (measurable_generationSize (n + 1))).aestronglyMeasurable
  have hKm : AEStronglyMeasurable (fun T : Tree => s ^ generationSize T n)
      (treeLaw μ.toMeasure hm0 hmfin) :=
    ((measurable_of_countable _).comp (measurable_generationSize n)).aestronglyMeasurable
  have hSm : AEStronglyMeasurable (fun k : ℕ => Q ^ (k - 1))
      (sizeBiased μ.toMeasure hm0 hmfin).toMeasure :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hL0 hLm,
    integral_eq_lintegral_of_nonneg_ae hK0 hKm,
    integral_eq_lintegral_of_nonneg_ae hS0 hSm]
  have hpow (k : ℕ) : ENNReal.ofReal (Q ^ (k - 1)) = (ENNReal.ofReal Q) ^ (k - 1) :=
    ENNReal.ofReal_pow hQ0 _
  simp_rw [ENNReal.ofReal_pow hs0]
  simp_rw [hpow, hQ]
  rw [SurvivedGenerationTailPGF.lintegral_kesten_succ, ENNReal.toReal_mul]

/-- Product form of the Kesten generation PGF in [Kortchemski2017], `eq:sb`, with initial
factor `s` and one size-biased ordinary-PGF factor for each ancestral level below `n`. This is a
public supporting identity rather than an independent probabilistic interface. -/
theorem survivedGeneration_pgf_product (μ : PMF ℕ)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ T, s ^ generationSize T n ∂treeLaw μ.toMeasure hm0 hmfin) =
      s * ∏ i ∈ Finset.range n,
        ∫ k : ℕ, (∫ U, s ^ generationSize U i ∂bienaymeLaw μ.toMeasure) ^ (k - 1)
          ∂(sizeBiased μ.toMeasure hm0 hmfin).toMeasure := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [survivedGeneration_pgf_succ μ hm0 hmfin n hs0 hs1, ih]
      simp only [Finset.prod_range_succ]
      ring

/-- [Kortchemski2017], `eq:cvZ0`: Slack's Laplace limit for the **ordinary** generation
conditioned on `BGW.LocallyFinite.survivalEvent n`, pointwise for every nonnegative Laplace
parameter. Under `h.critical` and `h.nondegenerate`, `survivalProb_pos` makes the conditioning event
positive at every finite generation. -/
theorem tendsto_condGeneration_laplace {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun n : ℕ =>
      ∫ T, Real.exp (-lam * survivedGeneration μ n T)
        ∂((bienaymeLaw μ.toMeasure)[|BGW.LocallyFinite.survivalEvent n])) atTop
      (𝓝 (1 - lam / (1 + lam ^ (α - 1)) ^ (1 / (α - 1)))) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam'
  · have hprob (n : ℕ) :
        IsProbabilityMeasure ((bienaymeLaw μ.toMeasure)[|survivalEvent n]) := by
      apply cond_isProbabilityMeasure
      have hp := survivalProb_pos h.critical h.nondegenerate n
      rw [survivalProb, ← survivalEvent_eq_compl_extinctBy, measureReal_def] at hp
      exact (ENNReal.toReal_pos_iff.mp hp).1.ne'
    have hi (n : ℕ) :
        (∫ _T : Tree, (1 : ℝ) ∂((bienaymeLaw μ.toMeasure)[|survivalEvent n])) = 1 := by
      let _ := hprob n
      simp
    simp only [neg_zero, zero_mul, Real.exp_zero, hi, zero_div, sub_zero]
    exact tendsto_const_nhds
  · have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (SurvivedGenerationTailTime.tendsto_iterated_deficit_ratio h hlam')
    apply ht.congr
    intro n
    simp only [survivedGeneration]
    rw [SurvivedGenerationTailAux.cond_generation_laplace_eq_pgf μ n hlam
        (survivalProb_pos h.critical h.nondegenerate n)]
    have hp := (survivalProb_pos h.critical h.nondegenerate n).ne'
    field_simp
    ring

/-- [Kortchemski2017], `eq:lapl`: uniform polynomial decay of Kesten's normalized Laplace
transform on the source's range, starting at a uniform generation and positive lower endpoint.
This is a private proof-route helper for the small-ball estimate. -/
private theorem exists_survivedGeneration_laplace_decay {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    {β : ℝ} (hβ0 : 0 < β) (hβα : β < α) :
    ∃ C lam₀ : ℝ, 0 < C ∧ 0 < lam₀ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ lam : ℝ, lam₀ ≤ lam → lam ≤ (survivalProb μ n)⁻¹ →
        (∫ T, Real.exp (-lam * survivedGeneration μ n T)
          ∂treeLaw μ.toMeasure hm0 hmfin) ≤ C / lam ^ β := by
  obtain ⟨C, hC, hbound⟩ :=
    SurvivedGenerationTailDecay.kesten_laplace_le_of_product h hm0 hmfin hβ0 hβα
      (fun n s hs0 hs1 => survivedGeneration_pgf_product μ hm0 hmfin n (s := s) hs0 hs1)
  exact ⟨C, 1, hC, one_pos, 0, fun n _ lam hl hu => hbound n lam hl hu⟩

/-- [Kortchemski2017], `prop:Z`: the normalized Kesten-generation small-ball bound for every
positive exponent strictly below `α`, uniformly in generation and threshold. -/
theorem exists_survivedGeneration_smallBall {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    {β : ℝ} (hβ0 : 0 < β) (hβα : β < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      (treeLaw μ.toMeasure hm0 hmfin).real {T | survivedGeneration μ n T ≤ x} ≤
        C * x ^ β := by
  have hd := exists_survivedGeneration_laplace_decay h hm0 hmfin hβ0 hβα
  simpa only [survivedGeneration] using
    SurvivedGenerationTailSmallBall.smallBall_of_decay h hm0 hmfin hβ0 hd

/-- [Kortchemski2017], `eq:Z2`: the all-`x` truncated reciprocal bound, requiring `1 < β < α`
so that the displayed right side does not tend to zero at large `x`. The totalized reciprocal
vanishes at zero; under `treeLaw`, positive generation makes this only a junk-value convention. -/
theorem exists_survivedGeneration_inverse_smallBall {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    {β : ℝ} (hβ1 : 1 < β) (hβα : β < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      (∫ T, Set.indicator {T | survivedGeneration μ n T ≤ x}
        (fun U => (survivedGeneration μ n U)⁻¹) T
        ∂treeLaw μ.toMeasure hm0 hmfin) ≤ C * x ^ (β - 1) := by
  obtain ⟨B, hB, hsmall⟩ := exists_survivedGeneration_smallBall h hm0 hmfin
    (by linarith : 0 < β) hβα
  let K : ℝ := 2 * B / (1 - 2 ^ (1 - β))
  have hr : (2 : ℝ) ^ (1 - β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨K, div_pos (by positivity) (by linarith), fun n hn x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst x
    have hnonneg (T : Tree) : 0 ≤ survivedGeneration μ n T :=
      mul_nonneg (survivalProb_mem_Icc μ n).1 (Nat.cast_nonneg _)
    have hset : {T | survivedGeneration μ n T ≤ 0} =
        {T | survivedGeneration μ n T = 0} := by
      ext T
      constructor
      · exact fun hle => le_antisymm hle (hnonneg T)
      · exact fun heq => heq.le
    rw [hset]
    have hzero : (fun T => Set.indicator {T | survivedGeneration μ n T = 0}
        (fun U => (survivedGeneration μ n U)⁻¹) T) = fun _ => (0 : ℝ) := by
      funext T
      by_cases hT : survivedGeneration μ n T = 0
      · simp [hT]
      · simp [hT]
    rw [hzero, integral_zero]
    positivity
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  let Y : Tree → ℝ := survivedGeneration μ n
  have hY : Measurable Y := by
    exact measurable_const.mul
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_generationSize n))
  have hY0 : ∀ T, 0 ≤ Y T := fun T =>
    mul_nonneg (survivalProb_mem_Icc μ n).1 (Nat.cast_nonneg _)
  have hp := SurvivedGenerationTailBounds.integral_inverse_le_of_smallBall
    (treeLaw μ.toMeasure hm0 hmfin) hY hY0 hB hβ1 hxpos (hsmall n hn)
  exact hp.trans (by dsimp [K]; rfl)

end BGW.Spine
