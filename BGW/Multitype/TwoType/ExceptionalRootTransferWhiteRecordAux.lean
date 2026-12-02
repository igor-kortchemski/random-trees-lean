/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.ExceptionalRootTransferWhitePacketAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPacketAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferLadderMGFAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordDeviationAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferWhiteTailAux

/-!
# White reduced height and maximum on the [FerayKortchemski2018] size scale

The packet envelope supplies uniform exponential moments and convergence of the
second moment. The unconditioned record estimate then transfers to positive
white-rooted count cells with a polynomial lower bound on their probability.
-/

open Filter MeasureTheory ProbabilityTheory
open BGW.Probability.WeightedBridge
open scoped Topology NNReal ENNReal BigOperators BGW.Multitype.TwoType

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem packetMass_tendsto {w : ℕ → VertexType → ℕ → ℝ≥0}
    {v : VertexType → ℕ → ℝ≥0} (hw : ∀ c k, Tendsto (fun n => w n c k) atTop (𝓝 (v c k)))
    (z : ℕ × ℕ) : Tendsto (fun n => (packetMass (w n) z : ℝ)) atTop
      (𝓝 (packetMass v z : ℝ)) := by
  apply NNReal.tendsto_coe.mpr
  simp only [packetMass_eq]
  apply (hw .odd z.1).mul
  unfold normalizer weight
  exact tendsto_finsetSum _ fun p _ => tendsto_finsetProd _ fun i _ => hw .even (p.1 i)

private theorem summable_pair_mul {f g : ℕ → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i) :
    Summable (fun z : ℕ × ℕ => f z.1 * g z.2) := by
  let F := fun z : ℕ × ℕ => f z.1 * g z.2
  have hF : 0 ≤ F := fun z => mul_nonneg (hf0 z.1) (hg0 z.2)
  refine (summable_prod_of_nonneg hF).2 ⟨fun a => hg.mul_left (f a), ?_⟩
  change Summable (fun a : ℕ => ∑' b : ℕ, f a * g b)
  have hsum (a : ℕ) : (∑' b : ℕ, f a * g b) = f a * ∑' b : ℕ, g b :=
    tsum_mul_left
  simp_rw [hsum]
  exact hf.mul_right (∑' b : ℕ, g b)

private theorem packet_integrable_of_bound (w : VertexType → ℕ → ℝ≥0)
    (hprob : ∀ c, (∑' k, (w c k : ℝ≥0∞)) = 1) (f G : ℕ × ℕ → ℝ)
    (hG : Summable G) (h : ∀ z, (packetMass w z : ℝ) * |f z| ≤ G z) :
    Integrable f (packetPMF w hprob).toMeasure := by
  rw [← Measure.sum_smul_dirac (packetPMF w hprob).toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  refine integrable_sum_dirac (fun _ => PMF.apply_ne_top _ _) ?_
  apply hG.of_nonneg_of_le (fun z => by positivity)
  simpa only [packetPMF_apply, ENNReal.coe_toReal, Real.norm_eq_abs] using h

private theorem packetExpectation (w : VertexType → ℕ → ℝ≥0)
    (hprob : ∀ c, (∑' k, (w c k : ℝ≥0∞)) = 1) (f : ℕ × ℕ → ℝ)
    (hf : Integrable f (packetPMF w hprob).toMeasure) :
    (∫ z, f z ∂(packetPMF w hprob).toMeasure) = ∑' z, (packetMass w z : ℝ) * f z := by
  rw [(packetPMF w hprob).integral_eq_tsum _ hf]
  simp only [packetPMF_apply, ENNReal.coe_toReal, smul_eq_mul]

private noncomputable def packetSecondMoment (w : VertexType → ℕ → ℝ≥0) : ℝ :=
  ∑' z : ℕ × ℕ, (packetMass w z : ℝ) * ((z.2 : ℝ) - 1) ^ 2

private theorem whiteReduced_tail_size
    (w : ℕ → VertexType → ℕ → ℝ≥0) (v : VertexType → ℕ → ℝ≥0) (m N A : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hA : ∃ C : ℕ, ∀ᶠ n in atTop, A n ≤ C * m n)
    (hw : ∀ c k, Tendsto (fun n => w n c k) atTop (𝓝 (v c k)))
    (hv : 0 < v .odd 0)
    (hprob : ∀ n c, (∑' k, (w n c k : ℝ≥0∞)) = 1)
    (hmean : ∀ n, (∑' k : ℕ, (k : ℝ) * w n .odd k) * ∑' k : ℕ, (k : ℝ) * w n .even k = 1)
    (henv : ∃ M r : ℝ, 0 < M ∧ 0 < r ∧
      ∀ n c k, (w n c k : ℝ) ≤ M * Real.exp (-r * k))
    (ho : ∀ n, 0 < countNormalizer (w n) .odd (N n) (A n))
    (hlower : ∃ r : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c / (m n : ℝ) ^ r ≤ countNormalizer (w n) .odd (N n) (A n))
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => ((countPMF (w n) .odd (N n) (A n) (ho n)).toOuterMeasure
      {t | δ ≤ (lukasiewiczMaximum (reduceEvenDepth t.1.tree) : ℝ) / m n ∨
        δ ≤ ((reduceEvenDepth t.1.tree).treeHeight : ℝ) / m n}).toReal) atTop (𝓝 0) := by
  obtain ⟨M, r, hM, hr, henv⟩ := henv
  obtain ⟨t, ht, hpack⟩ := packet_envelope w M r hM hr hprob henv
  let ν := fun n => packetPMF (w n) (hprob n)
  let μ := fun n => Measure.infinitePi (fun _ : ℕ => (ν n).toMeasure)
  let Z := fun (_n k : ℕ) (ω : ℕ → ℕ × ℕ) => ω k
  let X := fun n k ω => pairCode (Z n k ω)
  have hZmeas (n k : ℕ) : Measurable (Z n k) := measurable_pi_apply k
  have hZindep (n : ℕ) : iIndepFun (Z n) (μ n) :=
    iIndepFun_infinitePi (X := fun _ p => p) (fun _ => measurable_id)
  have hmap (n k : ℕ) : (μ n).map (Z n k) = (ν n).toMeasure :=
    Measure.infinitePi_map_eval _ _
  have hatom (n k : ℕ) (p : ℕ × ℕ) :
      μ n {ω | Z n k ω = p} =
        (twoCoordinateStepWeight (fun c => w n (if c = .even then .odd else .even)) p :
          ℝ≥0∞) := by
    change μ n ((Z n k) ⁻¹' {p}) = _
    rw [← Measure.map_apply (hZmeas n k) (measurableSet_singleton _), hmap,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  have hpmeas : Measurable pairCode := measurable_of_countable _
  have hXmeas (n k : ℕ) : Measurable (X n k) := hpmeas.comp (hZmeas n k)
  have hXindep (n : ℕ) : iIndepFun (X n) (μ n) :=
    (hZindep n).comp (fun _ => pairCode) (fun _ => hpmeas)
  have hXident (n k : ℕ) : IdentDistrib (X n k) (X n 0) (μ n) (μ n) := by
    refine ⟨(hXmeas n k).aemeasurable, (hXmeas n 0).aemeasurable, ?_⟩
    change (μ n).map (pairCode ∘ Z n k) = (μ n).map (pairCode ∘ Z n 0)
    rw [← Measure.map_map hpmeas (hZmeas n k), ← Measure.map_map hpmeas (hZmeas n 0),
      hmap, hmap]
  have hskip (n : ℕ) : ∀ᵐ ω ∂μ n, -1 ≤ X n 0 ω :=
    Eventually.of_forall fun ω => by
      dsimp [X, pairCode]
      omega
  have hint_map (n : ℕ) (f : ℕ × ℕ → ℝ) :
      (∫ ω, f (Z n 0 ω) ∂μ n) = ∫ z, f z ∂(ν n).toMeasure := by
    rw [← integral_map (hZmeas n 0).aemeasurable (measurable_of_countable f).aestronglyMeasurable,
      hmap]
  let F : ℕ → ℝ := fun a => M * Real.exp (-(r / 2) * a)
  have hF : Summable F := by
    have h := Real.summable_exp_nat_mul_iff.mpr (show -(r / 2) < 0 by linarith)
    simpa only [F, mul_comm (-(r / 2))] using h.mul_left M
  have hF0 (a : ℕ) : 0 ≤ F a := by unfold F; positivity
  let G : ℕ → ℝ := fun b => ((b : ℝ) + 1) ^ 2 * Real.exp (-t * b)
  have hG : Summable G := by
    have h₂ := Real.summable_pow_mul_exp_neg_nat_mul 2 ht
    have h₁ := Real.summable_pow_mul_exp_neg_nat_mul 1 ht
    have h₀ := Real.summable_pow_mul_exp_neg_nat_mul 0 ht
    refine ((h₂.add (h₁.mul_left 2)).add h₀).congr fun b => ?_
    simp only [G, pow_zero, pow_one, one_mul]
    ring
  have hG0 (b : ℕ) : 0 ≤ G b := by unfold G; positivity
  have hFG := summable_pair_mul hF hG hF0 hG0
  have hsq (n : ℕ) (z : ℕ × ℕ) :
      (packetMass (w n) z : ℝ) * ((z.2 : ℝ) - 1) ^ 2 ≤ F z.1 * G z.2 := by
    calc
      _ ≤ (F z.1 * Real.exp (-t * z.2)) * ((z.2 : ℝ) + 1) ^ 2 := by
        exact mul_le_mul (hpack n z) (by nlinarith [Nat.cast_nonneg (α := ℝ) z.2])
          (sq_nonneg _) (by positivity)
      _ = _ := by unfold G; ring
  have hsq_int (n : ℕ) : Integrable (fun z : ℕ × ℕ => ((z.2 : ℝ) - 1) ^ 2)
      (ν n).toMeasure := by
    apply packet_integrable_of_bound _ _ _ _ hFG
    intro z
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hsq _ _
  have hdegree (n : ℕ) : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ)) (ν n).toMeasure := by
    apply packet_integrable_of_bound _ _ _ _ hFG
    intro z
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (F z.1 * Real.exp (-t * z.2)) * ((z.2 : ℝ) + 1) ^ 2 := by
        gcongr
        · exact hpack n z
        · nlinarith [Nat.cast_nonneg (α := ℝ) z.2, sq_nonneg (z.2 : ℝ)]
      _ = _ := by unfold G; ring
  have hXmean (n : ℕ) : ∫ ω, (X n 0 ω : ℝ) ∂μ n = 0 := by
    simp only [X, pairCode, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [hint_map n (fun z => (z.2 : ℝ) - 1), integral_sub (hdegree n) (integrable_const _),
      integral_const, probReal_univ, one_smul,
      packetExpectation _ _ _ (hdegree n), packet_mean (w n) (hprob n), hmean n, sub_self]
  let σ := fun n => Real.sqrt (packetSecondMoment (w n))
  have hmoment0 (s : VertexType → ℕ → ℝ≥0) : 0 ≤ packetSecondMoment s :=
    tsum_nonneg fun _ => by positivity
  have hXvar (n : ℕ) : ∫ ω, (X n 0 ω : ℝ) ^ 2 ∂μ n = σ n ^ 2 := by
    simp only [X, pairCode, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [hint_map n (fun z => ((z.2 : ℝ) - 1) ^ 2),
      packetExpectation _ _ _ (hsq_int n), Real.sq_sqrt (hmoment0 (w n))]
    rfl
  have hlim : Tendsto (fun n => packetSecondMoment (w n)) atTop (𝓝 (packetSecondMoment v)) := by
    apply tendsto_tsum_of_dominated_convergence hFG
    · intro z
      exact (packetMass_tendsto hw z).mul_const _
    · exact Eventually.of_forall fun n z => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hsq n z
  have hσ : Tendsto σ atTop (𝓝 (Real.sqrt (packetSecondMoment v))) :=
    (Real.continuous_sqrt.tendsto _).comp hlim
  have hσpos : 0 < Real.sqrt (packetSecondMoment v) := by
    apply Real.sqrt_pos.2
    have hbound (z : ℕ × ℕ) : (packetMass v z : ℝ) * ((z.2 : ℝ) - 1) ^ 2 ≤
        F z.1 * G z.2 :=
      le_of_tendsto ((packetMass_tendsto hw z).mul_const _)
        (Eventually.of_forall fun n => hsq n z)
    have hs := hFG.of_nonneg_of_le (fun z => by positivity) hbound
    apply lt_of_lt_of_le _ (hs.le_tsum (0, 0) (fun _ _ => by positivity))
    simpa [packetMass_eq, normalizer_empty] using (show (0 : ℝ) < v .odd 0 from hv)
  have hexp : ∃ q B : ℝ, 0 < q ∧ ∀ n,
      Integrable (fun ω => Real.exp (q * |(X n 0 ω : ℝ)|)) (μ n) ∧
      (∫ ω, Real.exp (q * |(X n 0 ω : ℝ)|) ∂μ n) ≤ B := by
    let q := t / 2
    let H : ℕ → ℝ := fun b => Real.exp q * Real.exp (-q * b)
    have hH : Summable H := by
      have h := Real.summable_exp_nat_mul_iff.mpr (show -q < 0 by dsimp [q]; linarith)
      simpa only [H, mul_comm (-q)] using h.mul_left (Real.exp q)
    have hFH := summable_pair_mul hF hH hF0 (fun _ => by unfold H; positivity)
    let f : ℕ × ℕ → ℝ := fun z => Real.exp (q * |(z.2 : ℝ) - 1|)
    have hf (n : ℕ) (z : ℕ × ℕ) : (packetMass (w n) z : ℝ) * f z ≤ F z.1 * H z.2 := by
      have hz : |(z.2 : ℝ) - 1| ≤ (z.2 : ℝ) + 1 := by
        apply abs_le.2
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.2]
      calc
        _ ≤ (F z.1 * Real.exp (-t * z.2)) * Real.exp (q * ((z.2 : ℝ) + 1)) := by
          exact mul_le_mul (hpack n z) (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hz (half_pos ht).le)) (Real.exp_nonneg _) (by positivity)
        _ = _ := by
          simp only [H, mul_assoc, ← Real.exp_add]
          congr 2
          dsimp [q]
          ring
    refine ⟨q, ∑' z : ℕ × ℕ, F z.1 * H z.2, half_pos ht, fun n => ?_⟩
    have hi : Integrable f (ν n).toMeasure :=
      packet_integrable_of_bound _ _ _ _ hFH (fun z => by
        rw [abs_of_nonneg (Real.exp_pos _).le]
        exact hf n z)
    constructor
    · have hpres : MeasurePreserving (Z n 0) (μ n) (ν n).toMeasure :=
        ⟨hZmeas n 0, hmap n 0⟩
      simpa [X, pairCode, f, Function.comp_def] using hpres.integrable_comp_of_integrable hi
    · simp only [X, pairCode, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      rw [hint_map n f, packetExpectation _ _ _ hi]
      exact (hFH.of_nonneg_of_le (fun _ => by unfold f; positivity) (hf n)).tsum_le_tsum
        (hf n) hFH
  have hmgf := step_ladder_uniformMGF (fun _ => ℕ → ℕ × ℕ) μ X σ
    hXmeas hXindep hXident hskip hXmean hXvar hexp
  obtain ⟨D, q, hD, hq, hMGF⟩ := hmgf
  obtain ⟨ρ, hρ, hdev⟩ := uniformRecord_max_deviation (fun _ => ℕ → ℕ × ℕ) μ X σ m A _
    hm hA hXmeas hXindep hXident hσ hσpos
    ⟨D, q, hD, hq, fun n l hl => (hMGF n l hl).1⟩
    ⟨D, q, hD, hq, fun n l hl => (hMGF n l hl).2⟩
    (ε := 1 / 8) (by norm_num) (by norm_num)
  have htail := ordinary_whiteReducedTail_tendsto (fun _ => ℕ → ℕ × ℕ) μ Z w m N A
    hm hA hZmeas hZindep hatom ho hlower (ε := 1 / 8) (by norm_num) ⟨ρ, hρ, by
      filter_upwards [hdev] with n hn k hk
      exact ⟨(hn k hk).2.2.1, (hn k hk).2.2.2⟩⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ htail
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hpow : Tendsto (fun n => (m n : ℝ) ^ ((3 : ℝ) / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hmR
  filter_upwards [hpow.eventually_ge_atTop δ⁻¹, hmR.eventually_gt_atTop 0] with n hn hn0
  have hsmall : (m n : ℝ) ^ ((1 : ℝ) / 2 + 1 / 8) ≤ δ * m n := by
    have ha := (inv_le_iff_one_le_mul₀ hδ).1 hn
    calc
      _ ≤ ((m n : ℝ) ^ ((3 : ℝ) / 8) * δ) * (m n : ℝ) ^ ((1 : ℝ) / 2 + 1 / 8) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hn0.le (1 / 2 + 1 / 8))
      _ = δ * ((m n : ℝ) ^ ((3 : ℝ) / 8) * (m n : ℝ) ^ ((1 : ℝ) / 2 + 1 / 8)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hn0, show (3 : ℝ) / 8 + (1 / 2 + 1 / 8) = 1 by norm_num,
          Real.rpow_one]
  let : MeasurableSpace (CountCell .odd (N n) (A n)) := ⊤
  apply ENNReal.toReal_mono
    (ne_top_of_le_ne_top (measure_ne_top _ _) (PMF.toOuterMeasure_apply_le_toMeasure_apply _ _))
  apply measure_mono
  intro x hx
  rcases hx with hx | hx
  · exact Or.inr (hsmall.trans ((le_div_iff₀ hn0).mp hx))
  · exact Or.inl (hsmall.trans ((le_div_iff₀ hn0).mp hx))

end BGW.Multitype.TwoType.LongCycleFactorization
