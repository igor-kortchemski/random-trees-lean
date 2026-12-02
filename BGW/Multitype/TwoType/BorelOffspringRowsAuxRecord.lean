/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRowsAuxMoments
import all BGW.Multitype.TwoType.ExceptionalRootTransferWhiteTailAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferLadderMGFAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordDeviationAux

/-!
Private white reduced-tree tail estimate for [FerayKortchemski2018] rows.
-/

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.Multitype.TwoType
open scoped ENNReal NNReal Topology BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem pmf_outerMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

private theorem whiteReduced_tail_size
    (w : ℕ → VertexType → ℕ → ℝ≥0) (v : VertexType → ℕ → ℝ≥0)
    (m N A : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hA : ∃ C : ℕ, ∀ᶠ n in atTop, A n ≤ C * m n)
    (hw : ∀ c k, Tendsto (fun n => w n c k) atTop (𝓝 (v c k)))
    (hv : 0 < v .odd 0)
    (hprob : ∀ n c, (∑' k, (w n c k : ℝ≥0∞)) = 1)
    (hmean : ∀ n, (∑' k : ℕ, (k : ℝ) * (w n .odd k : ℝ)) *
      (∑' k : ℕ, (k : ℝ) * (w n .even k : ℝ)) = 1)
    (henv : ∃ M r : ℝ, 0 < M ∧ 0 < r ∧
      ∀ n c k, (w n c k : ℝ) ≤ M * Real.exp (-r * k))
    (ho : ∀ n, 0 < countNormalizer (w n) .odd (N n) (A n))
    (hlower : ∃ r : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c / (m n : ℝ) ^ r ≤ countNormalizer (w n) .odd (N n) (A n)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      ((countPMF (w n) .odd (N n) (A n) (ho n)).toOuterMeasure
        {t | δ ≤ (lukasiewiczMaximum (reduceEvenDepth t.1.tree) : ℝ) / m n ∨
          δ ≤ ((reduceEvenDepth t.1.tree).treeHeight : ℝ) / m n}).toReal)
      atTop (𝓝 0) := by
  intro δ hδ
  obtain ⟨M, r, hM, hr, henv⟩ := henv
  obtain ⟨t, ht, hpack⟩ := packet_envelope w M r hM hr hprob henv
  have hpacklim (z : ℕ × ℕ) : (packetMass v z : ℝ) ≤
      M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2) :=
    packetMass_limit_bound w v M r t hw hpack z
  have hprobLim (c : VertexType) : (∑' k, (v c k : ℝ≥0∞)) = 1 :=
    row_prob_of_real_tsum_eq_one _ (row_limit_real_tsum w v M r hr hw hprob henv c).1
      (row_limit_real_tsum w v M r hr hw hprob henv c).2
  have hmom1 := packet_moment_tendsto w v M r t hM hr ht hw hpack 1
  have hmom2 := packet_moment_tendsto w v M r t hM hr ht hw hpack 2
  have hmom1' : Tendsto (fun n => ∑' z : ℕ × ℕ, (packetMass (w n) z : ℝ) * z.2) atTop
      (𝓝 (∑' z : ℕ × ℕ, (packetMass v z : ℝ) * z.2)) := by
    simpa only [pow_one] using hmom1
  have hmom1val : (∑' z : ℕ × ℕ, (packetMass v z : ℝ) * z.2) = 1 := by
    have hto : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop
        (𝓝 (∑' z : ℕ × ℕ, (packetMass v z : ℝ) * z.2)) := by
      apply hmom1'.congr'
      filter_upwards with n
      rw [packet_mean _ (hprob n), hmean n]
    exact tendsto_nhds_unique hto tendsto_const_nhds
  have hmeanLim : (∑' k : ℕ, (k : ℝ) * (v .odd k : ℝ)) *
      (∑' k : ℕ, (k : ℝ) * (v .even k : ℝ)) = 1 := by
    rw [← packet_mean v hprobLim]
    exact hmom1val
  let Ω : ℕ → Type _ := fun _ => ℕ → ℕ × ℕ
  let μ : (n : ℕ) → Measure (Ω n) := fun n =>
    Measure.infinitePi (fun _ : ℕ => (packetPMF (w n) (hprob n)).toMeasure)
  let Z : (n : ℕ) → ℕ → Ω n → ℕ × ℕ := fun n k ω => ω k
  let X : (n : ℕ) → ℕ → Ω n → ℤ := fun n k ω => (Z n k ω).2 - 1
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := by
    dsimp [μ]
    infer_instance
  have hZmeas (n k : ℕ) : Measurable (Z n k) := measurable_pi_apply k
  have hXmeas (n k : ℕ) : Measurable (X n k) :=
    (measurable_of_countable fun z : ℕ × ℕ => (z.2 : ℤ) - 1).comp (hZmeas n k)
  have hZindep (n : ℕ) : iIndepFun (Z n) (μ n) := by
    exact iIndepFun_infinitePi (X := fun _ z => z) (fun _ => measurable_id)
  have hXindep (n : ℕ) : iIndepFun (X n) (μ n) := by
    simpa only [X, Function.comp_def] using
      (hZindep n).comp (fun (_ : ℕ) (z : ℕ × ℕ) => (z.2 : ℤ) - 1)
        (fun _ => measurable_of_countable _)
  have hXident (n k : ℕ) : IdentDistrib (X n k) (X n 0) (μ n) (μ n) := by
    have hZident : IdentDistrib (Z n k) (Z n 0) (μ n) (μ n) := by
      refine ⟨(hZmeas n k).aemeasurable, (hZmeas n 0).aemeasurable, ?_⟩
      exact (Measure.infinitePi_map_eval (fun _ : ℕ =>
        (packetPMF (w n) (hprob n)).toMeasure) k).trans
        (Measure.infinitePi_map_eval (fun _ : ℕ =>
          (packetPMF (w n) (hprob n)).toMeasure) 0).symm
    simpa only [X, Function.comp_def] using
      hZident.comp (measurable_of_countable fun z : ℕ × ℕ => (z.2 : ℤ) - 1)
  have hatom (n k : ℕ) (p : ℕ × ℕ) : μ n {ω | Z n k ω = p} =
      (twoCoordinateStepWeight
        (fun c => w n (if c = .even then .odd else .even)) p : ℝ≥0∞) := by
    calc
      μ n {ω | Z n k ω = p} = ((μ n).map (Z n k)) {p} := by
        rw [Measure.map_apply (hZmeas n k) (measurableSet_singleton p)]
        rfl
      _ = (packetPMF (w n) (hprob n)).toMeasure {p} := by
        exact congrArg (fun ν : Measure (ℕ × ℕ) => ν {p})
          (Measure.infinitePi_map_eval (fun _ : ℕ =>
            (packetPMF (w n) (hprob n)).toMeasure) k)
      _ = packetPMF (w n) (hprob n) p :=
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p)
      _ = _ := by rw [packetPMF_apply, packetMass_eq]; rfl
  have hBint (n : ℕ) : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ))
      (packetPMF (w n) (hprob n)).toMeasure := by
    convert integrable_packet_of_bound (w n) (hprob n) M r t
      (fun z : ℕ × ℕ => (z.2 : ℝ) ^ 1) (hpack n) (packet_bound_pow_summable M r t hM hr ht 1)
      using 1; simp
  have hB2int (n : ℕ) : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ) ^ 2)
      (packetPMF (w n) (hprob n)).toMeasure :=
    integrable_packet_of_bound (w n) (hprob n) M r t _ (hpack n)
      (packet_bound_pow_summable M r t hM hr ht 2)
  have hXint (n : ℕ) : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ) - 1)
      (packetPMF (w n) (hprob n)).toMeasure := (hBint n).sub (integrable_const _)
  have hX2int (n : ℕ) : Integrable (fun z : ℕ × ℕ => ((z.2 : ℝ) - 1) ^ 2)
      (packetPMF (w n) (hprob n)).toMeasure := by
    convert (hB2int n).sub ((hBint n).const_mul 2) |>.add (integrable_const (1 : ℝ)) using 1
    funext z
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hBintegral (n : ℕ) : (∫ z : ℕ × ℕ, (z.2 : ℝ)
      ∂(packetPMF (w n) (hprob n)).toMeasure) = 1 := by
    rw [(packetPMF (w n) (hprob n)).integral_eq_tsum _ (hBint n)]
    have hp := packet_mean (w n) (hprob n)
    rw [hmean n] at hp
    simpa only [smul_eq_mul, packetPMF_apply, ENNReal.coe_toReal] using hp
  have hB2integral (n : ℕ) : (∫ z : ℕ × ℕ, (z.2 : ℝ) ^ 2
      ∂(packetPMF (w n) (hprob n)).toMeasure) =
      ∑' z : ℕ × ℕ, (packetMass (w n) z : ℝ) * (z.2 : ℝ) ^ 2 := by
    rw [(packetPMF (w n) (hprob n)).integral_eq_tsum _ (hB2int n)]
    simp only [smul_eq_mul, packetPMF_apply, ENNReal.coe_toReal]
  have hX2packet (n : ℕ) : (∫ z : ℕ × ℕ, ((z.2 : ℝ) - 1) ^ 2
      ∂(packetPMF (w n) (hprob n)).toMeasure) =
      (∑' z : ℕ × ℕ, (packetMass (w n) z : ℝ) * (z.2 : ℝ) ^ 2) - 1 := by
    have heq : (fun z : ℕ × ℕ => ((z.2 : ℝ) - 1) ^ 2) =
        (fun z => (z.2 : ℝ) ^ 2) - (fun z => 2 * (z.2 : ℝ)) + fun _ => 1 := by
      funext z
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [heq]
    have hadd := integral_add ((hB2int n).sub ((hBint n).const_mul 2)) (integrable_const (1 : ℝ))
    have hrest := hadd
    simp only [Pi.sub_apply] at hrest ⊢
    rw [integral_sub (hB2int n) ((hBint n).const_mul 2), integral_const_mul,
      integral_const, hB2integral, hBintegral] at hrest
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hrest ⊢
    convert hrest using 1; ring
  have hmeanX (n : ℕ) : ∫ ω, (X n 0 ω : ℝ) ∂(μ n) = 0 := by
    simp only [X, Z, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [integral_infinitePi_eval _ _ (hXint n) 0,
      integral_sub (hBint n) (integrable_const _), hBintegral n]
    simp
  let S : ℕ → ℝ := fun n => ∫ ω, (X n 0 ω : ℝ) ^ 2 ∂(μ n)
  let S₀ : ℝ := (∑' z : ℕ × ℕ, (packetMass v z : ℝ) * (z.2 : ℝ) ^ 2) - 1
  let σ : ℕ → ℝ := fun n => Real.sqrt (S n)
  have hsecondX (n : ℕ) : S n =
      (∑' z : ℕ × ℕ, (packetMass (w n) z : ℝ) * (z.2 : ℝ) ^ 2) - 1 := by
    dsimp [S]
    simp only [X, Z, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [integral_infinitePi_eval _ _ (hX2int n) 0, hX2packet]
  have hS : Tendsto S atTop (𝓝 S₀) := by
    apply hmom2.sub_const 1 |>.congr'
    filter_upwards with n
    exact (hsecondX n).symm
  have hSnon (n : ℕ) : (packetMass (w n) (0, 0) : ℝ) ≤ S n := by
    have hh := setIntegral_le_integral (s := {((0, 0) : ℕ × ℕ)}) (hX2int n)
      (ae_of_all _ fun z => sq_nonneg ((z.2 : ℝ) - 1))
    rw [integral_singleton] at hh
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hh
    have hh' : (packetMass (w n) (0, 0) : ℝ) ≤
        ∫ z : ℕ × ℕ, ((z.2 : ℝ) - 1) ^ 2 ∂(packetPMF (w n) (hprob n)).toMeasure := by
      simpa [packetPMF_apply, measureReal_def] using hh
    rw [hsecondX n, ← hX2packet]
    exact hh'
  have hS₀pos : 0 < S₀ := by
    have hdiff := hS.sub (NNReal.tendsto_coe.mpr (packetMass_tendsto w v hw (0, 0)))
    have hnon : 0 ≤ S₀ - (packetMass v (0, 0) : ℝ) :=
      ge_of_tendsto hdiff (Eventually.of_forall fun n => sub_nonneg.mpr (hSnon n))
    have hmasspos : 0 < (packetMass v (0, 0) : ℝ) := by
      rw [packetMass_eq]
      simpa [BGW.Probability.WeightedBridge.normalizer,
        BGW.Probability.WeightedBridge.weight] using hv
    linarith
  have hσ : Tendsto σ atTop (𝓝 (Real.sqrt S₀)) :=
    (Real.continuous_sqrt.tendsto S₀).comp hS
  have hσlimit : 0 < Real.sqrt S₀ := Real.sqrt_pos.mpr hS₀pos
  have hvar (n : ℕ) : ∫ ω, (X n 0 ω : ℝ) ^ 2 ∂(μ n) = σ n ^ 2 := by
    change S n = Real.sqrt (S n) ^ 2
    exact (Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)).symm
  have hskip (n : ℕ) : ∀ᵐ ω ∂(μ n), -1 ≤ X n 0 ω :=
    Eventually.of_forall fun ω => by dsimp [X, Z]; omega
  let q : ℝ := t / 2
  let F : ℕ × ℕ → ℝ := fun z => Real.exp (q * |(z.2 : ℝ) - 1|)
  let G : ℕ × ℕ → ℝ := fun z =>
    (M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2)) * F z
  have hq : 0 < q := half_pos ht
  have hG : Summable G := by
    have hfa : Summable (fun a : ℕ => M * Real.exp (-(r / 2) * a)) := by
      simpa using (Real.summable_pow_mul_exp_neg_nat_mul 0 (half_pos hr)).mul_left M
    have hfb : Summable (fun b : ℕ => Real.exp q * Real.exp (-q * b)) := by
      simpa using (Real.summable_pow_mul_exp_neg_nat_mul 0 hq).mul_left (Real.exp q)
    apply Summable.of_nonneg_of_le (fun z => by dsimp [G, F]; positivity) (fun z => ?_)
      (hfa.mul_of_nonneg hfb (fun a => mul_nonneg hM.le (Real.exp_nonneg _))
      (fun b => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    have habs : |(z.2 : ℝ) - 1| ≤ (z.2 : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith [(Nat.cast_nonneg z.2 : (0 : ℝ) ≤ z.2)]
    have he : Real.exp (-t * z.2) * Real.exp (q * ((z.2 : ℝ) + 1)) =
        Real.exp q * Real.exp (-q * z.2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [q]
      ring
    dsimp [G, F]
    calc
      _ ≤ (M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2)) *
          Real.exp (q * ((z.2 : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left habs hq.le)) (by positivity : 0 ≤ M *
        Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2))
      _ = _ := by rw [mul_assoc, he]
  have hExpInt (n : ℕ) : Integrable F (packetPMF (w n) (hprob n)).toMeasure := by
    apply integrable_packet_of_bound (w n) (hprob n) M r t F (hpack n)
    apply hG.congr
    intro z
    change (M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2)) * F z = _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hExpBound (n : ℕ) :
      (∫ z, F z ∂(packetPMF (w n) (hprob n)).toMeasure) ≤ ∑' z, G z := by
    have hs : Summable (fun z : ℕ × ℕ => (packetMass (w n) z : ℝ) * F z) := by
      apply Summable.of_nonneg_of_le (fun z => by dsimp [F]; positivity) (fun z => ?_) hG
      change (packetMass (w n) z : ℝ) * Real.exp (q * |(z.2 : ℝ) - 1|) ≤
        (M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2)) *
          Real.exp (q * |(z.2 : ℝ) - 1|)
      exact mul_le_mul_of_nonneg_right (hpack n z) (Real.exp_nonneg _)
    rw [(packetPMF (w n) (hprob n)).integral_eq_tsum _ (hExpInt n)]
    simp only [smul_eq_mul, packetPMF_apply, ENNReal.coe_toReal]
    apply hs.tsum_le_tsum _ hG
    intro z
    change (packetMass (w n) z : ℝ) * Real.exp (q * |(z.2 : ℝ) - 1|) ≤
      (M * Real.exp (-(r / 2) * z.1) * Real.exp (-t * z.2)) *
        Real.exp (q * |(z.2 : ℝ) - 1|)
    exact mul_le_mul_of_nonneg_right (hpack n z) (Real.exp_nonneg _)
  have hexp : ∃ q M₀ : ℝ, 0 < q ∧ ∀ n,
      Integrable (fun ω => Real.exp (q * |(X n 0 ω : ℝ)|)) (μ n) ∧
      ∫ ω, Real.exp (q * |(X n 0 ω : ℝ)|) ∂(μ n) ≤ M₀ := by
    refine ⟨q, ∑' z, G z, hq, fun n => ?_⟩
    have hi := integrable_infinitePi_eval _ F (hExpInt n) 0
    have hb := hExpBound n
    simp only [X, Z, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    exact ⟨hi, (integral_infinitePi_eval _ F (hExpInt n) 0).trans_le hb⟩
  obtain ⟨C, r₀, hC, hr₀, hmgf⟩ := step_ladder_uniformMGF Ω μ X σ hXmeas hXindep
    hXident hskip hmeanX hvar hexp
  have hstep : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ n (lam : ℝ), |lam| ≤ r →
      Integrable (fun ω => Real.exp (lam * (X n 0 ω : ℝ))) (μ n) ∧
      ∫ ω, Real.exp (lam * (X n 0 ω : ℝ)) ∂(μ n) ≤ Real.exp (C * lam ^ 2) :=
    ⟨C, r₀, hC, hr₀, fun n lam hlam => (hmgf n lam hlam).1⟩
  have hladder : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ n (lam : ℝ), |lam| ≤ r →
      Integrable (fun ω => Real.exp
        (lam * ((firstLadderHeight (X n) ω : ℝ) - σ n ^ 2 / 2))) (μ n) ∧
      ∫ ω, Real.exp (lam * ((firstLadderHeight (X n) ω : ℝ) - σ n ^ 2 / 2)) ∂(μ n) ≤
        Real.exp (C * lam ^ 2) :=
    ⟨C, r₀, hC, hr₀, fun n lam hlam => (hmgf n lam hlam).2⟩
  have hdev := uniformRecord_max_deviation Ω μ X σ m A (Real.sqrt S₀) hm hA hXmeas hXindep
    hXident hσ hσlimit hstep hladder (ε := 1 / 8) (by norm_num) (by norm_num)
  have htail := ordinary_whiteReducedTail_tendsto Ω μ Z w m N A hm hA hZmeas hZindep hatom
    ho hlower (ε := 1 / 8) (by norm_num) (by
      obtain ⟨ρ, hρ, hd⟩ := hdev
      refine ⟨ρ, hρ, ?_⟩
      filter_upwards [hd] with n hn
      intro k hk
      simpa only [weakRecordPartialSum, X] using (hn k hk).2.2)
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hsmall : Tendsto (fun n => (m n : ℝ) ^ (-(3 / 8 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hmR
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ htail
  filter_upwards [hsmall.eventually_lt_const hδ, hmR.eventually_gt_atTop 0] with n hn hmpos
  refine ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outerMeasure_le_one _ _)) (measure_mono ?_)
  intro x hx
  have hscale : (m n : ℝ) ^ ((1 / 2 + 1 / 8 : ℝ)) ≤ δ * m n := by
    have heq : (m n : ℝ) * (m n : ℝ) ^ (-(3 / 8 : ℝ)) =
        (m n : ℝ) ^ ((1 / 2 + 1 / 8 : ℝ)) := by
      nth_rewrite 1 [← Real.rpow_one (m n : ℝ)]
      rw [← Real.rpow_add hmpos]
      congr 1
      norm_num
    rw [← heq]
    nlinarith [mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg (m n))]
  have hmpos' : (0 : ℝ) < m n := hmpos
  rcases hx with hx | hx
  · exact Or.inr (hscale.trans ((le_div_iff₀ hmpos').mp hx))
  · exact Or.inl (hscale.trans ((le_div_iff₀ hmpos').mp hx))

end BGW.Multitype.TwoType.LongCycleFactorization
