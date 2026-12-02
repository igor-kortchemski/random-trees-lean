/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxMoments
public import BGW.BranchingRandomWalk.CriticalDaryAHZAuxWeights
public import BGW.Probability.ExponentialResidual

/-!
# The critical deterministic d-ary shared-shift law satisfies the two-barrier hypotheses

Implementation helpers for the critical deterministic d-ary progeny estimates. The critical
shared-shift law with exactly `d ≥ 2` children, one unit exponential clock `E` shared by the
litter and independent sibling clocks `I_i` of the critical rate `λ_d`, has unit exponential
intensity at the critical tilt `ρ_d`, its tilted step is the symmetric Laplace law of rate
`a_d = (1 + λ_d) / 2 = 1 - ρ_d`, and the sibling jump weights of two distinct children are
integrable because `2 ρ_d < 1`. This gives the uniform progeny tail of [Kortchemski2013],
Proposition 10 (i), for every `d`, from [AidekonHuZindy2013], Proposition 3 and Lemma 14.

The pair computation is copied from the private binary helpers `lintegral_root_clocks` and
`exists_sibling_weight_bound` of `CriticalProgenyMomentsAuxClock`, and the moment computation
`lintegral_expMeasure_exp` from `ExponentialMoments`, with the binary rate replaced by `λ_d` and
the pair `(0, 1)` by an arbitrary pair of distinct children.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

open BGW.LocallyFinite

/-! ## The law -/

/-- An integer at least two is greater than one in `ℝ≥0∞`, read back in `ℝ`. -/
theorem one_lt_toReal_natCast {d : ℕ} (hd : 2 ≤ d) : 1 < (d : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_natCast]
  exact_mod_cast (show 1 < d by omega)

/-- The critical shared-shift reproduction law with exactly `d` children. Downstream code
identifies it definitionally with `sharedShiftCriticalDaryLaw`. -/
def criticalDaryLaw (d : ℕ) (hd : 2 ≤ d) : Measure Reproduction :=
  letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd))
  sharedShiftLaw (Measure.dirac d) (expMeasure 1) (expMeasure (sharedShiftCriticalRate d))

/-- The critical d-ary law is a probability measure. -/
scoped instance criticalDaryLaw_probability (d : ℕ) (hd : 2 ≤ d) :
    IsProbabilityMeasure (criticalDaryLaw d hd) := by
  unfold criticalDaryLaw
  infer_instance

/-- Every litter of the critical d-ary law has size `d`. -/
theorem criticalDaryLaw_count (d : ℕ) (hd : 2 ≤ d) :
    (criticalDaryLaw d hd).map Prod.fst = Measure.dirac d := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd))
  unfold criticalDaryLaw
  exact sharedShiftLaw_map_fst _ _ _

/-- The offspring mean of a deterministic litter. -/
theorem offspringMean_dirac_natCast (d : ℕ) :
    offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
  simp [offspringMean]

/-- A deterministic litter of size at least two is supercritical. -/
theorem one_lt_offspringMean_dirac {d : ℕ} (hd : 2 ≤ d) :
    1 < (offspringMean (Measure.dirac d)).toReal := by
  rw [offspringMean_dirac_natCast]
  exact one_lt_toReal_natCast hd

/-- The critical tilt and the complementary rate satisfy the two-barrier parameter hypotheses. -/
theorem criticalDaryLaw_params (d : ℕ) (hd : 2 ≤ d) :
    TiltParams (sharedShiftCriticalTilt d) ((1 + sharedShiftCriticalRate d) / 2) where
  rho_pos := sharedShiftCriticalTilt_pos (one_lt_toReal_natCast hd)
  rho_lt_half := by
    rw [sharedShiftCriticalTilt_eq]
    linarith [sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd)]
  a_eq := by
    rw [sharedShiftCriticalTilt_eq]
    ring

/-- The critical d-ary law has unit exponential intensity at the critical tilt. -/
theorem criticalDaryLaw_intensity (d : ℕ) (hd : 2 ≤ d) :
    exponentialIntensity (criticalDaryLaw d hd) (sharedShiftCriticalTilt d) = 1 := by
  simpa only [criticalDaryLaw, offspringMean_dirac_natCast] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac d)
      (one_lt_offspringMean_dirac hd)

/-- The tilted step of the critical d-ary law is the symmetric Laplace law of rate
`(1 + λ_d) / 2` (the d-ary version of the binary `Q_eq_density`). -/
theorem criticalDaryLaw_tilted (d : ℕ) (hd : 2 ≤ d) :
    tiltedStepLaw (criticalDaryLaw d hd) (sharedShiftCriticalTilt d) =
      laplaceLaw ((1 + sharedShiftCriticalRate d) / 2) := by
  have h := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac d)
    (one_lt_offspringMean_dirac hd)
  simp only [offspringMean_dirac_natCast, ENNReal.toReal_natCast] at h
  change tiltedStepLaw (criticalDaryLaw d hd) (sharedShiftCriticalTilt d) = _ at h
  rw [h, laplaceLaw]
  congr 1
  funext u
  congr 1
  have hlam : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hp : 1 + sharedShiftCriticalRate d ≠ 0 := by linarith
  have h1 : 1 - sharedShiftCriticalTilt d = (1 + sharedShiftCriticalRate d) / 2 := by
    rw [sharedShiftCriticalTilt_eq]
    ring
  have h2 : sharedShiftCriticalRate d * d = (1 - sharedShiftCriticalTilt d) ^ 2 := by
    rw [CriticalDaryAHZAux.criticalDary_rate_eq d hd, div_mul_cancel₀ _ hd0]
  have hc : sharedShiftCriticalRate d * d / (1 + sharedShiftCriticalRate d) =
      (1 + sharedShiftCriticalRate d) / 2 / 2 := by
    rw [h2, h1]
    field_simp
  rw [hc]
  congr 2
  ring

/-! ## Sibling jump weights -/

/-- The joint law of two distinct displacements of a shared-shift reproduction (copied from the
binary `lintegral_root_clocks`, for an arbitrary pair of distinct children). -/
theorem lintegral_sharedShiftLaw_pair (μ : Measure ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    {i j : ℕ} (hij : i ≠ j) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f (r.2 i, r.2 j) ∂sharedShiftLaw μ η ξ) =
      ∫⁻ p, f (p.1 - p.2.1, p.1 - p.2.2) ∂η.prod (ξ.prod ξ) := by
  let J := Measure.infinitePi (fun _ : ℕ => ξ)
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun k => p.1.2 - p.2 k)
  let M : ((ℕ × ℝ) × (ℕ → ℝ)) → (ℝ × (ℝ × ℝ)) :=
    fun p => (p.1.2, p.2 i, p.2 j)
  have hm : Measurable M := by fun_prop
  have hJ : J.map (fun y : ℕ → ℝ => (y i, y j)) = ξ.prod ξ :=
    Measure.infinitePi_map_eval_prod hij
  have hM : ((μ.prod η).prod J).map M = η.prod (ξ.prod ξ) := by
    change Measure.map (Prod.map Prod.snd (fun y : ℕ → ℝ => (y i, y j))) _ = _
    rw [← Measure.map_prod_map _ _ measurable_snd (by fun_prop),
      Measure.map_snd_prod, measure_univ, one_smul, hJ]
  have h₁ : Measurable (fun r : Reproduction => f (r.2 i, r.2 j)) :=
    hf.comp (by fun_prop)
  have h₂ : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      f (p.1 - p.2.1, p.1 - p.2.2)) := hf.comp (by fun_prop)
  change (∫⁻ r, _ ∂((μ.prod η).prod J).map T) = _
  rw [lintegral_map h₁ (by fun_prop : Measurable T), ← hM, lintegral_map h₂ hm]

/-- Exponential moments of an exponential law (copied from the private
`lintegral_expMeasure_exp` of `ExponentialMoments`). -/
theorem lintegral_expMeasure_exp_mul {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂expMeasure r) =
      ENNReal.ofReal (r / (r - t)) := by
  let _ : IsProbabilityMeasure (expMeasure (r - t)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have h := congrArg (fun ν : Measure ℝ => ν Set.univ)
    (BGW.Probability.exponential_weighted_law (a := r) (b := -t) hr (by linarith))
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h
  simpa only [neg_mul, neg_neg, sub_eq_add_neg] using h

/-- A jump weight after a clock difference is dominated by exponentials of the clocks (copied
from the binary `jumpWeight_le_clock`). -/
theorem jumpWeight_le_clock {ρ a : ℝ} (hp : TiltParams ρ a) {t e y : ℝ} (ht : 0 < t)
    (he : 0 ≤ e) (hy : 0 ≤ y) :
    jumpWeight ρ a (e - y) ≤ (1 + a / t) * Real.exp ((ρ + t) * e + t * y) := by
  unfold jumpWeight
  have ha := hp.a_pos
  have hw : |e - y| ≤ e + y := abs_le.mpr ⟨by linarith, by linarith⟩
  have hM : max (e - y) 0 ≤ e := max_le (by linarith) he
  have h₁ : 1 + a * |e - y| ≤ 1 + a * (e + y) := by gcongr
  have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM hp.rho_pos.le)
  calc
    _ ≤ ((1 + a / t) * Real.exp (t * (e + y))) * Real.exp (ρ * e) :=
      mul_le_mul (h₁.trans (affine_le_exp_mul ha ht (add_nonneg he hy))) h₂
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The jump weights of two distinct children of the critical d-ary law have an integrable
product, with a bound independent of the pair (the d-ary version of the binary
`exists_sibling_weight_bound`). -/
theorem criticalDaryLaw_pair_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ i j : ℕ, i ≠ j →
      (∫⁻ r, ENNReal.ofReal
        (jumpWeight (sharedShiftCriticalTilt d) ((1 + sharedShiftCriticalRate d) / 2) (r.2 i) *
          jumpWeight (sharedShiftCriticalTilt d) ((1 + sharedShiftCriticalRate d) / 2) (r.2 j))
        ∂criticalDaryLaw d hd) ≤ ENNReal.ofReal K := by
  have hp := criticalDaryLaw_params d hd
  generalize hρdef : sharedShiftCriticalTilt d = ρ at hp ⊢
  generalize hadef : (1 + sharedShiftCriticalRate d) / 2 = a at hp ⊢
  let lam := sharedShiftCriticalRate d
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (one_lt_toReal_natCast hd)
  let t := min ((1 - 2 * ρ) / 4) (lam / 2)
  have ht : 0 < t := lt_min (by linarith [hp.rho_lt_half]) (by positivity)
  have htlam : t < lam := (min_le_right _ _).trans_lt (by linarith)
  have htE : 2 * (ρ + t) < 1 := by
    linarith [min_le_left ((1 - 2 * ρ) / 4) (lam / 2), hp.rho_lt_half]
  have hEden := sub_pos.mpr htE
  have hIden := sub_pos.mpr htlam
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have ha := hp.a_pos
  let K := (1 + a / t) ^ 2 * (1 / (1 - 2 * (ρ + t))) * (lam / (lam - t)) ^ 2
  refine ⟨K, by dsimp [K]; positivity, fun i j hij => ?_⟩
  let f := fun p : ℝ × ℝ => ENNReal.ofReal (jumpWeight ρ a p.1 * jumpWeight ρ a p.2)
  have hf : Measurable f :=
    (((measurable_jumpWeight ρ a).comp measurable_fst).mul
      ((measurable_jumpWeight ρ a).comp measurable_snd)).ennreal_ofReal
  change (∫⁻ r, f (r.2 i, r.2 j) ∂sharedShiftLaw (Measure.dirac d) (expMeasure 1)
    (expMeasure lam)) ≤ _
  rw [lintegral_sharedShiftLaw_pair (Measure.dirac d) (expMeasure 1) (expMeasure lam) hij hf]
  let M := (expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure lam))
  let W := fun p : ℝ × (ℝ × ℝ) =>
    ENNReal.ofReal (Real.exp (2 * (ρ + t) * p.1)) *
      (ENNReal.ofReal (Real.exp (t * p.2.1)) * ENNReal.ofReal (Real.exp (t * p.2.2)))
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hbound : (∫⁻ p, ENNReal.ofReal
      (jumpWeight ρ a (p.1 - p.2.1) * jumpWeight ρ a (p.1 - p.2.2)) ∂M) ≤
        ∫⁻ p, ENNReal.ofReal ((1 + a / t) ^ 2) * W p ∂M := by
    apply lintegral_mono_ae
    have hE : ∀ᵐ p ∂M, 0 ≤ p.1 := Measure.quasiMeasurePreserving_fst.ae
      (BGW.Probability.expMeasure_ae_nonneg zero_lt_one)
    have hI₀ : ∀ᵐ p ∂((expMeasure lam).prod (expMeasure lam)), 0 ≤ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (BGW.Probability.expMeasure_ae_nonneg hlam)
    have hI₁ : ∀ᵐ p ∂((expMeasure lam).prod (expMeasure lam)), 0 ≤ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (BGW.Probability.expMeasure_ae_nonneg hlam)
    have hI : ∀ᵐ p ∂M, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 :=
      Measure.quasiMeasurePreserving_snd.ae (hI₀.and hI₁)
    filter_upwards [hE, hI] with p he hy
    have h₀ := jumpWeight_le_clock hp ht he hy.1
    have h₁ := jumpWeight_le_clock hp ht he hy.2
    have hmul := mul_le_mul h₀ h₁ (le_trans zero_le_one (one_le_jumpWeight hp _))
      (by positivity : 0 ≤ (1 + a / t) * Real.exp ((ρ + t) * p.1 + t * p.2.1))
    apply (ENNReal.ofReal_le_ofReal hmul).trans_eq
    simp only [W, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, sq]
    congr 2
    ring
  refine hbound.trans_eq ?_
  rw [lintegral_const_mul _ hW]
  unfold M W
  have hE : AEMeasurable (fun e : ℝ => ENNReal.ofReal (Real.exp (2 * (ρ + t) * e)))
      (expMeasure 1) := by fun_prop
  have hI : AEMeasurable (fun y : ℝ => ENNReal.ofReal (Real.exp (t * y)))
      (expMeasure lam) := by fun_prop
  have hpair : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (t * p.1)) *
      ENNReal.ofReal (Real.exp (t * p.2))) ((expMeasure lam).prod (expMeasure lam)) := by
    fun_prop
  rw [lintegral_prod_mul hE hpair, lintegral_prod_mul hI hI,
    lintegral_expMeasure_exp_mul zero_lt_one htE, lintegral_expMeasure_exp_mul hlam htlam]
  simp only [K, sq]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤
      (1 + a / t) * (1 + a / t) * (1 / (1 - 2 * (ρ + t)))),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + a / t) * (1 + a / t)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ lam / (lam - t))]
  ac_rfl

/-- The sum over ordered pairs of distinct root children of the products of jump weights is
integrable under the critical d-ary law. -/
theorem criticalDaryLaw_sibling_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ (∫⁻ r, ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal
      (jumpWeight (sharedShiftCriticalTilt d) ((1 + sharedShiftCriticalRate d) / 2)
          (r.2 i.val) *
        jumpWeight (sharedShiftCriticalTilt d) ((1 + sharedShiftCriticalRate d) / 2)
          (r.2 j.val)) ∂criticalDaryLaw d hd) ≤ ENNReal.ofReal K := by
  obtain ⟨K₀, hK₀, hpair⟩ := criticalDaryLaw_pair_bound d hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨d * d * K₀, by positivity, ?_⟩
  have hj (k : ℕ) : Measurable (fun r : Reproduction => jumpWeight (sharedShiftCriticalTilt d)
      ((1 + sharedShiftCriticalRate d) / 2) (r.2 k)) :=
    (measurable_jumpWeight _ _).comp ((measurable_pi_apply k).comp measurable_snd)
  have hjj (k l : ℕ) : Measurable (fun r : Reproduction => ENNReal.ofReal
      (jumpWeight (sharedShiftCriticalTilt d) ((1 + sharedShiftCriticalRate d) / 2) (r.2 k) *
        jumpWeight (sharedShiftCriticalTilt d) ((1 + sharedShiftCriticalRate d) / 2) (r.2 l))) :=
    ((hj k).mul (hj l)).ennreal_ofReal
  rw [lintegral_finsetSum _ (fun (i : Fin d) _ =>
    Finset.measurable_fun_sum _ fun (j : Fin d) _ => hjj i j)]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ENNReal.ofReal K₀ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [lintegral_finsetSum _ (fun (j : Fin d) _ => hjj i j)]
      refine (Finset.sum_le_sum fun (j : Fin d) hj => hpair i j ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
      exact fun h => Finset.ne_of_mem_erase hj (Fin.ext h).symm
    _ = ENNReal.ofReal (d * d * K₀) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ d * d),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ d), ENNReal.ofReal_natCast, mul_assoc]

/-! ## The progeny tail -/

/-- An integer at least two minus one is at least one in `ℝ≥0∞`. -/
theorem one_le_natCast_sub_one {d : ℕ} (hd : 2 ≤ d) : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) - 1 := by
  have h : ((d - 1 : ℕ) : ℝ≥0∞) = (d : ℝ≥0∞) - 1 := by
    rw [ENNReal.natCast_sub, Nat.cast_one]
  rw [← h]
  exact_mod_cast (show 1 ≤ d - 1 by omega)

/-- The uniform progeny tail of the critical deterministic d-ary shared-shift law, given the
count identity `L = 1 + (d - 1) Z` almost surely ([AidekonHuZindy2013], Proposition 3 and
Lemmas 13--14, as used by [Kortchemski2013], Proposition 10 (i)). -/
theorem criticalDary_progeny_tail_le_aux (d : ℕ) (hd : 2 ≤ d)
    (hL : ∀ x : ℝ, ∀ᵐ ω ∂fieldLaw (criticalDaryLaw d hd),
      firstNegativeProgeny x ω = 1 + ((d : ℝ≥0∞) - 1) * totalSurvivingProgeny x ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      fieldLaw (criticalDaryLaw d hd) {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (sharedShiftCriticalTilt d * x) /
          (n * Real.log n ^ 2)) := by
  have hc : CriticalLaw (criticalDaryLaw d hd) d (sharedShiftCriticalTilt d)
      ((1 + sharedShiftCriticalRate d) / 2) :=
    ⟨criticalDaryLaw_count d hd, criticalDaryLaw_params d hd, criticalDaryLaw_intensity d hd,
      criticalDaryLaw_tilted d hd⟩
  obtain ⟨K, hK, hK'⟩ := criticalDaryLaw_sibling_bound d hd
  have h1 : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) - 1 := one_le_natCast_sub_one hd
  refine tail_le_of_criticalLaw hc hK hK' (fun x => ?_)
  filter_upwards [hL x] with ω hω
  rw [hω]
  exact (le_mul_of_one_le_left' h1).trans le_add_self

end BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
