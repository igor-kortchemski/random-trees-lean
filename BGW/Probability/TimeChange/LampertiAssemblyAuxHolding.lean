/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.FosterLifetime
import BGW.Probability.ExponentialSums
import BGW.Probability.RealWalk
import all BGW.Probability.TimeChange.LampertiAssemblyAuxPoisson
import all BGW.Probability.TimeChange.LampertiAssemblyAuxArrivals

/-!
# Raw holding times on the common carrier

Live holding times are obtained by dividing unit exponential gaps by the state-dependent rates.
After absorption the gaps can be continued at rate one, since the payload is then constant.
-/

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability
open scoped ENNReal NNReal Topology

namespace BGW.Probability.TimeChange.Lamperti

private theorem map_div_expMeasure {r : ℝ} (hr : 0 < r) :
    (expMeasure 1).map (fun t => t / r) = expMeasure r := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  apply Measure.ext_of_Iic
  intro b
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, Measure.map_apply (measurable_div_const r)
      measurableSet_Ioi]
  have hpre : (fun t : ℝ => t / r) ⁻¹' Ioi b = Ioi (r * b) := by
    ext t
    simp only [mem_preimage, mem_Ioi, lt_div_iff₀ hr, mul_comm b r]
  rw [hpre]
  by_cases h : 0 ≤ b
  · rw [expMeasure_Ioi_of_nonneg one_pos (mul_nonneg hr.le h),
      expMeasure_Ioi_of_nonneg hr h, one_mul]
  · have h₁ : ∀ᵐ x ∂expMeasure 1, x ∈ Ioi (r * b) := by
      filter_upwards [expMeasure_ae_nonneg one_pos] with x hx
      exact (mul_neg_of_pos_of_neg hr (lt_of_not_ge h)).trans_le hx
    have h₂ : ∀ᵐ x ∂expMeasure r, x ∈ Ioi b := by
      filter_upwards [expMeasure_ae_nonneg hr] with x hx
      exact (lt_of_not_ge h).trans_le hx
    rw [mem_ae_iff_prob_eq_one measurableSet_Ioi |>.mp h₁,
      mem_ae_iff_prob_eq_one measurableSet_Ioi |>.mp h₂]

private noncomputable abbrev chainAbs (M : ℕ) (x : ℕ → ℕ) : ℝ≥0∞ :=
  extendedAbsorptionTime (fun k (y : ℕ → ℕ) => y k) M x

private noncomputable def rawGap (a : ℕ → ℝ) (M : ℕ)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) (k : ℕ) : ℝ :=
  if (k : ℝ≥0∞) < chainAbs M p.1 then p.2 k / a (p.1 k) else p.2 k

private theorem measurable_rawGap (a : ℕ → ℝ) (M k : ℕ) :
    Measurable (fun p => rawGap a M p k) := by
  have hx : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) => a (p.1 k)) :=
    (measurable_of_countable a).comp ((measurable_pi_apply k).comp measurable_fst)
  have hz : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact (hz.div hx).ite (measurableSet_lt measurable_const
    ((measurable_extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k)
      measurable_pi_apply M).comp measurable_fst)) hz

private theorem rawGap_pos {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ j → 0 < a j) (M : ℕ)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) (hp : ∀ k, 0 < p.2 k) (k : ℕ) :
    0 < rawGap a M p k := by
  unfold rawGap
  split_ifs with h
  · have hk := ENat.natCast_lt_toENNReal.mp h
    have hj : M < p.1 k :=
      lt_of_not_ge (notMem_of_lt_hittingAfter hk (Nat.zero_le k))
    exact div_pos (hp k) (ha _ (by omega))
  · exact hp k

private theorem measurableSet_tendsto_partialSum_atTop
    {Ω : Type*} [MeasurableSpace Ω] {z : Ω → ℕ → ℝ}
    (hz : ∀ k, Measurable (fun ω => z ω k)) :
    MeasurableSet {ω | Tendsto (RealWalk.partialSum (z ω)) atTop atTop} := by
  let B (m n k : ℕ) : Set Ω := if n ≤ k then
    {ω | (m : ℝ) ≤ RealWalk.partialSum (z ω) k} else univ
  have hB (m n k : ℕ) : MeasurableSet (B m n k) := by
    dsimp [B]
    split_ifs
    · exact measurableSet_le measurable_const
        ((RealWalk.measurable_partialSum k).comp (Measurable.of_eval hz))
    · exact MeasurableSet.univ
  have he :
      {ω | Tendsto (RealWalk.partialSum (z ω)) atTop atTop} = ⋂ m, ⋃ n, ⋂ k, B m n k := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h m
      obtain ⟨n, hn⟩ := eventually_atTop.mp (tendsto_atTop.mp h (m : ℝ))
      refine ⟨n, fun k => ?_⟩
      by_cases hk : n ≤ k
      · simpa only [B, ite_eq_left hk, mem_ofPred_eq] using hn k hk
      · simp only [B, ite_eq_right hk, mem_univ]
    · intro h
      apply tendsto_atTop.mpr
      intro b
      obtain ⟨m, hm⟩ := exists_nat_ge b
      obtain ⟨n, hn⟩ := h m
      exact eventually_atTop.mpr ⟨n, fun k hk =>
        hm.trans (by simpa only [B, ite_eq_left hk, mem_ofPred_eq] using hn k)⟩
  rw [he]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun k => hB m n k

private theorem ae_tendsto_rawSum_atTop {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ j → 0 < a j) {M n : ℕ}
    (hnonexplosive : ∀ᵐ x ∂canonicalChainMeasure P n, chainAbs M x = ⊤ →
      ¬ Summable (fun k => (a (x k))⁻¹)) :
    ∀ᵐ p ∂(canonicalChainMeasure P n).prod iidExp,
      Tendsto (RealWalk.partialSum (rawGap a M p)) atTop atTop := by
  have := iidExp_isProbabilityMeasure
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_partialSum_atTop
    (fun k => measurable_rawGap a M k))).mpr
  filter_upwards [hnonexplosive] with x hx
  by_cases htop : chainAbs M x = ⊤
  · have hpos (k : ℕ) : 0 < a (x k) := ha _ (by
      have := extendedAbsorptionTime_eq_top_iff.mp htop k
      omega)
    let E (k : ℕ) (z : ℕ → ℝ) := z k / a (x k)
    have hE (k : ℕ) : Measurable (E k) := (measurable_pi_apply k).div_const _
    have hind : iIndepFun E iidExp := iidExp_indep.comp
      (fun k y => y / a (x k)) (fun k => measurable_div_const _)
    have hmap (k : ℕ) : iidExp.map (E k) = expMeasure (a (x k)) := by
      change iidExp.map ((fun y => y / a (x k)) ∘ fun z => z k) = _
      have hm : Measurable (fun y : ℝ => y / a (x k)) := measurable_div_const _
      rw [← Measure.map_map hm (measurable_pi_apply k), iidExp_map_eval,
        map_div_expMeasure (hpos k)]
    filter_upwards [ae_tendsto_sum_atTop_of_iIndepFun_exponential iidExp E
      (fun k => a (x k)) hE hind hmap hpos (hx htop)] with z hz
    have he : rawGap a M (x, z) = fun k => z k / a (x k) := by
      funext k
      rw [rawGap, show chainAbs M (x, z).1 = ⊤ from htop, ite_eq_left
        (ENNReal.natCast_lt_top k)]
    rwa [he]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ENat.toENNReal_ne_top.mp htop)
    have hk' : chainAbs M x = (k : ℝ≥0∞) := by
      change ENat.toENNReal
        (hittingAfter (fun j (y : ℕ → ℕ) => y j) (Iic M) 0 x) = _
      rw [← hk, ENat.toENNReal_coe]
    filter_upwards [ae_goodGaps] with z hz
    have he : ∀ j ≥ k, rawGap a M (x, z) j = z j := by
      intro j hj
      rw [rawGap, hk', ite_eq_right]
      exact not_lt_of_ge (by exact_mod_cast hj)
    have hdiff (m : ℕ) :
        RealWalk.partialSum (rawGap a M (x, z)) (k + m) =
          RealWalk.partialSum z (k + m) +
            (RealWalk.partialSum (rawGap a M (x, z)) k - RealWalk.partialSum z k) := by
      rw [RealWalk.partialSum_add, RealWalk.partialSum_add z]
      have heq : RealWalk.blockSum (rawGap a M (x, z)) k m =
          RealWalk.blockSum z k m := by
        apply Finset.sum_congr rfl
        intro j _
        exact he (k + j) (Nat.le_add_right _ _)
      rw [heq]
      ring
    have ht : Tendsto (fun m : ℕ => k + m) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_add_left m k) tendsto_id
    have hm : Monotone (RealWalk.partialSum (rawGap a M (x, z))) :=
      (strictMono_partialSum_of_pos (rawGap_pos ha M (x, z) hz.1)).monotone
    apply (tendsto_atTop_atTop_iff_of_monotone hm).mpr
    intro B
    have hlim := tendsto_atTop_add_const_right _
      (RealWalk.partialSum (rawGap a M (x, z)) k - RealWalk.partialSum z k) (hz.2.comp ht)
    obtain ⟨m, hm'⟩ := (hlim.eventually_ge_atTop B).exists
    exact ⟨k + m, (hdiff m).symm ▸ hm'⟩

private theorem intervalIntegrable_arrivalIndex {S : ℕ → ℝ} (hS : StrictMono S)
    (hdiv : Tendsto S atTop atTop) (w : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => w (arrivalIndex S t)) volume a b := by
  apply IntegrableOn.intervalIntegrable
  let J := arrivalIndex S (max a b)
  let M := ∑ k ∈ Finset.range (J + 1), |w k|
  have hm : Measurable (fun t : ℝ => w (arrivalIndex S t)) :=
    (measurable_of_countable w).comp (measurable_arrivalIndex
      (fun _ => measurable_const) measurable_id (fun _ => hS) (fun _ => hdiv))
  refine Measure.integrableOn_of_bounded isCompact_uIcc.measure_lt_top.ne hm.aestronglyMeasurable
    (M := M) ?_
  filter_upwards [ae_restrict_mem (measurableSet_uIcc : MeasurableSet (uIcc a b))]
    with t ht
  have hj : arrivalIndex S t ≤ J := monotone_arrivalIndex hS hdiv ht.2
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ => abs_nonneg (w k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private theorem integral_arrivalIndex {S : ℕ → ℝ} (hS : StrictMono S)
    (hdiv : Tendsto S atTop atTop) (h₀ : S 0 = 0) (w : ℕ → ℝ)
    {m : ℕ} {t : ℝ} (hl : S m ≤ t) (hr : t ≤ S (m + 1)) :
    (∫ v in 0..t, w (arrivalIndex S v)) =
      (∑ k ∈ Finset.range m, (S (k + 1) - S k) * w k) + (t - S m) * w m := by
  let f (v : ℝ) := w (arrivalIndex S v)
  have hsegment (m : ℕ) (t : ℝ) (hl : S m ≤ t) (hr : t ≤ S (m + 1)) :
      (∫ v in S m..t, f v) = (t - S m) * w m := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hl (g := fun _ => w m)]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
    · intro v hv
      change w (arrivalIndex S v) = w m
      rw [show arrivalIndex S v = m from (arrivalIndex_eq_iff hS hdiv v m).mpr
        ⟨Or.inr hv.1.le, hv.2.trans_le hr⟩]
  have hprefix (j : ℕ) : (∫ v in 0..S j, f v) =
      ∑ k ∈ Finset.range j, (S (k + 1) - S k) * w k := by
    induction j with
    | zero => simp [h₀]
    | succ j ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_arrivalIndex hS hdiv w 0 (S j))
        (intervalIntegrable_arrivalIndex hS hdiv w (S j) (S (j + 1))),
        ih, hsegment j _ (hS.monotone (Nat.le_succ _)) le_rfl, Finset.sum_range_succ]
  change (∫ v in 0..t, f v) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_arrivalIndex hS hdiv w 0 (S m))
    (intervalIntegrable_arrivalIndex hS hdiv w (S m) t), hprefix, hsegment m t hl hr]

private theorem partialSum_stopped_normalized {a : ℕ → ℝ} {M n : ℕ}
    {p : (ℕ → ℕ) × (ℕ → ℝ)} (ha : ∀ j, 1 ≤ j → 0 < a j)
    (han : 0 < a n) (m : ℕ) :
    let τ := (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0 p.1 : ℕ∞)
    let J := (min (m : WithTop ℕ) τ).untopA
    (∑ k ∈ Finset.range m, rawGap a M p k *
      (if (k : ℝ≥0∞) < chainAbs M p.1 then a (p.1 k) / a n else 0)) =
      RealWalk.partialSum p.2 J / a n := by
  intro τ J
  have hmin : (J : WithTop ℕ) = min (m : WithTop ℕ) τ := by
    have hfin : min (m : WithTop ℕ) τ ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
    have he : (k : WithTop ℕ).untopA = k :=
      (WithTop.untopA_eq_untop WithTop.coe_ne_top).trans
        ((WithTop.untop_eq_iff WithTop.coe_ne_top).mpr rfl)
    have hJ : J = k :=
      (congrArg WithTop.untopA hk.symm).trans he
    exact (congrArg (Nat.cast : ℕ → WithTop ℕ) hJ).trans hk
  have hJm : J ≤ m := WithTop.coe_le_coe.mp (hmin.trans_le (min_le_left _ _))
  have hterm (k : ℕ) (hk : k < m) :
      rawGap a M p k * (if (k : ℝ≥0∞) < chainAbs M p.1 then a (p.1 k) / a n else 0) =
        if k < J then p.2 k / a n else 0 := by
    have he : ((k : ℝ≥0∞) < chainAbs M p.1) ↔ k < J := by
      have hτ : ((k : ℝ≥0∞) < chainAbs M p.1) ↔ (k : WithTop ℕ) < τ :=
        ENat.natCast_lt_toENNReal
      rw [hτ]
      constructor
      · intro h
        apply WithTop.coe_lt_coe.mp
        change (k : WithTop ℕ) < (J : WithTop ℕ)
        exact (lt_min (WithTop.coe_lt_coe.mpr hk) h).trans_eq hmin.symm
      · intro h
        have h' : (k : WithTop ℕ) < (J : WithTop ℕ) := WithTop.coe_lt_coe.mpr h
        exact (h'.trans_eq hmin).trans_le (min_le_right _ _)
    by_cases h : (k : ℝ≥0∞) < chainAbs M p.1
    · have hj : M < p.1 k :=
        lt_of_not_ge (notMem_of_lt_hittingAfter (ENat.natCast_lt_toENNReal.mp h)
          (Nat.zero_le _))
      rw [rawGap, ite_eq_left h, ite_eq_left h, ite_eq_left (he.mp h)]
      have haj : 0 < a (p.1 k) := ha _ (by omega)
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero haj.ne' han.ne') han.ne']
      ring
    · simp only [ite_eq_right h, mul_zero, ite_eq_right (not_congr he |>.mp h)]
  rw [RealWalk.partialSum, Finset.sum_div]
  calc
    _ = ∑ k ∈ Finset.range m, if k < J then p.2 k / a n else 0 :=
      Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk)
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_iff_right_of_imp (fun h => h.trans_le hJm)

private noncomputable def rawTime (a : ℕ → ℝ) (M : ℕ)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) := RealWalk.partialSum (rawGap a M p)

private noncomputable def rawRateAtIndex (a : ℕ → ℝ) (M n : ℕ)
    (x : ℕ → ℕ) (k : ℕ) : ℝ :=
  if (k : ℝ≥0∞) < chainAbs M x then a (x k) / a n else 0

private theorem count_integral_rate {a : ℕ → ℝ} {M n : ℕ}
    {p : (ℕ → ℕ) × (ℕ → ℝ)} (ha : ∀ j, 1 ≤ j → 0 < a j)
    (han : 0 < a n) (hg : p.2 ∈ goodGaps) (hdiv : Tendsto (rawTime a M p) atTop atTop)
    {u : ℝ} (hu : 0 ≤ u) :
    let m := arrivalIndex (rawTime a M p) u
    let τ := hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0 p.1
    expCount p.2 (a n * ∫ v in 0..u,
        rawRateAtIndex a M n p.1 (arrivalIndex (rawTime a M p) v)) =
      (min (m : WithTop ℕ) τ).untopA := by
  classical
  intro m τ
  let S := rawTime a M p
  let A := RealWalk.partialSum p.2
  let w := rawRateAtIndex a M n p.1
  let J := (min (m : WithTop ℕ) τ).untopA
  have hS : StrictMono S := strictMono_partialSum_of_pos (rawGap_pos ha M p hg.1)
  have hA : StrictMono A := strictMono_partialSum_of_pos hg.1
  have hS₀ : S 0 = 0 := by simp [S, rawTime, RealWalk.partialSum]
  have hSstep (k : ℕ) : S (k + 1) - S k = rawGap a M p k := by
    change (∑ j ∈ Finset.range (k + 1), _) - (∑ j ∈ Finset.range k, _) = _
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hAstep (k : ℕ) : A (k + 1) = A k + p.2 k := Finset.sum_range_succ _ _
  have hm := (arrivalIndex_eq_iff hS hdiv u m).mp rfl
  have hSm : S m ≤ u := by
    rcases hm.1 with h | h
    · simpa only [h, hS₀] using hu
    · exact h
  have hI : (∫ v in 0..u, w (arrivalIndex S v)) =
      A J / a n + (u - S m) * w m := by
    rw [integral_arrivalIndex hS hdiv hS₀ w hSm hm.2.le]
    simp_rw [hSstep]
    have hsum := partialSum_stopped_normalized (M := M) (p := p) ha han m
    change (∑ k ∈ Finset.range m, rawGap a M p k * w k) = A J / a n at hsum
    rw [hsum]
  change expCount p.2 (a n * (∫ v in 0..u, w (arrivalIndex S v))) = J
  rw [hI, expCount, regularGaps, ite_eq_left hg]
  apply (arrivalIndex_eq_iff hA hg.2 _ J).mpr
  by_cases h : (m : ℝ≥0∞) < chainAbs M p.1
  · have hτ : (m : WithTop ℕ) < τ := ENat.natCast_lt_toENNReal.mp h
    have hJ : J = m := by
      have hc : (m : WithTop ℕ) ≠ ⊤ := WithTop.coe_ne_top
      dsimp only [J]
      exact (congrArg WithTop.untopA (min_eq_left hτ.le)).trans
        ((WithTop.untopA_eq_untop hc).trans ((WithTop.untop_eq_iff hc).mpr rfl))
    have hj : M < p.1 m := lt_of_not_ge (notMem_of_lt_hittingAfter hτ (Nat.zero_le _))
    have haj : 0 < a (p.1 m) := ha _ (by omega)
    have hw : w m = a (p.1 m) / a n := by simp only [w, rawRateAtIndex, ite_eq_left h]
    rw [hw, hJ, show a n * (A m / a n + (u - S m) * (a (p.1 m) / a n)) =
        A m + (u - S m) * a (p.1 m) by field_simp]
    refine ⟨Or.inr (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hSm) haj.le)), ?_⟩
    rw [hAstep, add_lt_add_iff_left]
    apply (lt_div_iff₀ haj).mp
    rw [← show rawGap a M p m = p.2 m / a (p.1 m) by simp only [rawGap, ite_eq_left h],
      ← hSstep, sub_lt_sub_iff_right]
    exact hm.2
  · have hw : w m = 0 := by simp only [w, rawRateAtIndex, ite_eq_right h]
    rw [hw, mul_zero, add_zero, mul_div_cancel₀ _ han.ne']
    exact ⟨Or.inr le_rfl, hA (Nat.lt_succ_self _)⟩

private def goodPair (a : ℕ → ℝ) : Set ((ℕ → ℕ) × (ℕ → ℝ)) :=
  {p | p.2 ∈ goodGaps ∧ ∀ M, Tendsto (rawTime a M p) atTop atTop}

private theorem measurableSet_goodPair (a : ℕ → ℝ) : MeasurableSet (goodPair a) := by
  have he : goodPair a = Prod.snd ⁻¹' goodGaps ∩
      ⋂ M : ℕ, {p | Tendsto (rawTime a M p) atTop atTop} := by
    ext p
    simp only [goodPair, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [he]
  refine (measurable_snd measurableSet_goodGaps).inter (MeasurableSet.iInter fun M => ?_)
  exact measurableSet_tendsto_partialSum_atTop (fun k => measurable_rawGap a M k)

private theorem const_mem_goodPair {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ j → 0 < a j) (n : ℕ) :
    (fun _ => n, fun _ => 1) ∈ goodPair a := by
  let z : ℕ → ℝ := fun _ => 1
  have hz : z ∈ goodGaps := by
    constructor
    · exact fun _ => one_pos
    · change Tendsto (fun k : ℕ => ∑ _j ∈ Finset.range k, (1 : ℝ)) atTop atTop
      simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)
  refine ⟨hz, fun M => ?_⟩
  by_cases h : M < n
  · have habs : chainAbs M (fun _ => n) = ⊤ :=
      extendedAbsorptionTime_eq_top_iff.mpr fun _ => h
    have ha' : 0 < a n := ha _ (by omega)
    have he (k : ℕ) : rawTime a M (fun _ => n, z) k = (k : ℝ) * (a n)⁻¹ := by
      simp [rawTime, RealWalk.partialSum, rawGap, habs, z]
    change Tendsto (rawTime a M (fun _ => n, z)) atTop atTop
    rw [show rawTime a M (fun _ => n, z) = _ from funext he]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (inv_pos.mpr ha')
  · have habs : chainAbs M (fun _ => n) = 0 :=
      extendedAbsorptionTime_eq_zero_iff.mpr (le_of_not_gt h)
    have he (k : ℕ) : rawTime a M (fun _ => n, z) k = RealWalk.partialSum z k := by
      simp [rawTime, RealWalk.partialSum, rawGap, habs]
    change Tendsto (rawTime a M (fun _ => n, z)) atTop atTop
    rw [show rawTime a M (fun _ => n, z) = _ from funext he]
    exact hz.2

private noncomputable def regularPair (a : ℕ → ℝ) (n : ℕ)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) : (ℕ → ℕ) × (ℕ → ℝ) := by
  classical
  exact if p ∈ goodPair a then p else (fun _ => n, fun _ => 1)

private theorem measurable_regularPair (a : ℕ → ℝ) (n : ℕ) :
    Measurable (regularPair a n) := by
  classical
  exact measurable_id.ite (measurableSet_goodPair a) measurable_const

private theorem regularPair_good {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ j → 0 < a j)
    (n : ℕ) (p : (ℕ → ℕ) × (ℕ → ℝ)) :
    regularPair a n p ∈ goodPair a := by
  classical
  by_cases h : p ∈ goodPair a
  · simpa only [regularPair, ite_eq_left h] using h
  · simpa only [regularPair, ite_eq_right h] using const_mem_goodPair ha n

private theorem map_regularPair {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} (ha : ∀ j, 1 ≤ j → 0 < a j) (n : ℕ)
    (hnonexplosive : ∀ M, ∀ᵐ x ∂canonicalChainMeasure P n, chainAbs M x = ⊤ →
      ¬ Summable (fun k => (a (x k))⁻¹)) :
    ((canonicalChainMeasure P n).prod iidExp).map (regularPair a n) =
      (canonicalChainMeasure P n).prod iidExp := by
  classical
  have := iidExp_isProbabilityMeasure
  have hpos : ∀ᵐ p ∂(canonicalChainMeasure P n).prod iidExp, p.2 ∈ goodGaps :=
    (measurePreserving_snd (μ := canonicalChainMeasure P n)
      (ν := iidExp)).quasiMeasurePreserving.ae ae_goodGaps
  have hdiv : ∀ᵐ p ∂(canonicalChainMeasure P n).prod iidExp,
      ∀ M, Tendsto (rawTime a M p) atTop atTop :=
    ae_all_iff.mpr fun M => ae_tendsto_rawSum_atTop ha (hnonexplosive M)
  conv_rhs => rw [← Measure.map_id (μ := (canonicalChainMeasure P n).prod iidExp)]
  apply Measure.map_congr
  filter_upwards [hpos, hdiv] with p hp hd
  simp only [regularPair, ite_eq_left (show p ∈ goodPair a from ⟨hp, hd⟩), id_eq]

end BGW.Probability.TimeChange.Lamperti
