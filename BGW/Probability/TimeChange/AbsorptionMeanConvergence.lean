/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LampertiAssembly
import BGW.Probability.TailMoments
import all BGW.Probability.TimeChange.AbsorbedConvergence
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import BGW.Analysis.RegularVariation.Consequences

/-!
# Absorption-time mean and real-moment convergence

This slice converts conditional absorption-time law convergence into convergence of real moments,
using a uniform higher Foster moment. Tonelli evaluates the limiting mean from an explicit
exponential marginal identity. A finite-state correction transfers the mean from `M` to `K`.
Higher moments are stated only at `M`; the mean theorem assumes `Ψ < 0` and finite intermediate
means.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Analysis.RegularVariation

private theorem absorptionMeanConvergence_shift_lintegral
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] (i k j : ℕ) {s : Set (ℕ → ℕ)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] s)
    (hj : ∀ ω ∈ s, ω k = j) {f : (ℕ → ℕ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω in s, f (fun n => ω (k + n)) ∂canonicalChainMeasure P i) =
      canonicalChainMeasure P i s * ∫⁻ ω, f ω ∂canonicalChainMeasure P j := by
  rw [Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  let shift := fun (ω : ℕ → ℕ) n => ω (k + n)
  have hshift : Measurable shift := Measurable.of_eval fun n => measurable_pi_apply (k + n)
  have hsection (x : Π _ : Finset.Iic k, ℕ) (hx : x ∈ A) :
      (∫⁻ ω, f (shift ω) ∂Kernel.traj (X := fun _ : ℕ => ℕ)
        (canonicalChainKernel P) k x) = ∫⁻ ω, f ω ∂canonicalChainMeasure P j := by
    obtain ⟨ω, rfl⟩ := Subtype.surjective_restrict (β := fun _ : ℕ => ℕ)
      (fun l => l ∈ Finset.Iic k) x
    have hxj : ω k = j := hj ω hx
    rw [← lintegral_map hf hshift, canonicalChainMeasure_eq_traj]
    exact congrArg (fun μ : Measure (ℕ → ℕ) => ∫⁻ z, f z ∂μ)
      (AbsorbedConvergenceAux.map_shift_traj (κ := canonicalChainKernel P) (P := P)
        (fun _ _ => rfl)
        k (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) k ω) (fun _ => j) hxj.symm)
  calc
    _ = ∫⁻ x in A, ∫⁻ ω, f (shift ω) ∂Kernel.traj (X := fun _ : ℕ => ℕ)
        (canonicalChainKernel P) k x ∂
        ((canonicalChainMeasure P i).map
          (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) k)) := by
      rw [restrict_canonicalChain i k hA]
      change (∫⁻ ω, (f ∘ shift) ω ∂_) = _
      rw [Measure.lintegral_bind (Kernel.aemeasurable _) (hf.comp hshift).aemeasurable]
      rfl
    _ = ∫⁻ _x in A, ∫⁻ ω, f ω ∂canonicalChainMeasure P j ∂
        ((canonicalChainMeasure P i).map
          (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) k)) := by
      apply setLIntegral_congr_fun hA
      exact hsection
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Measure.map_apply
        (by fun_prop) hA, mul_comm]


private theorem absorptionMeanConvergence_integrableOn_Ioi_rpow {r : ℝ} (hr : r < -1) :
    IntegrableOn (fun t : ℝ => t ^ r) (Ioi 1) :=
  (integrableOn_Ioi_rpow_iff zero_lt_one).mpr hr


private theorem absorptionMeanConvergence_lintegral_exp_mul_Ioi {Ψ : ℝ} (hΨ : Ψ < 0) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (s * Ψ))) =
      ENNReal.ofReal (-Ψ⁻¹) := by
  calc
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (Ψ * s)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change ENNReal.ofReal (Real.exp (s * Ψ)) = ENNReal.ofReal (Real.exp (Ψ * s))
      rw [mul_comm]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hΨ 0)
        (ae_of_all _ fun s => (Real.exp_pos _).le)]
      rw [integral_exp_mul_Ioi hΨ 0]
      simp only [mul_zero, Real.exp_zero, neg_div, one_div]


private theorem absorptionMeanConvergence_rv_tendsto_atTop {γ : ℝ} {a : ℕ → ℝ}
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ) : Tendsto a atTop atTop :=
  RegularlyVaryingSeq.tendsto_atTop hrv hmono hpos hγ

private theorem absorptionMeanConvergence_correction
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K M : ℕ} (hKM : K ≤ M) (n : ℕ) :
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
      ∂canonicalChainMeasure P n) ≤
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x
      ∂canonicalChainMeasure P n) +
      ∑ j ∈ Finset.Ioc K M,
        ∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
          ∂canonicalChainMeasure P j := by
  let A (L : ℕ) (x : ℕ → ℕ) := extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) L x
  let μ := canonicalChainMeasure P n
  let σ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0
  let E : ℕ × ℕ → Set (ℕ → ℕ) := fun q => {x | σ x = q.1 ∧ x q.1 = q.2}
  have hmeas (L : ℕ) : Measurable (A L) :=
    measurable_extendedAbsorptionTime _ measurable_pi_apply L
  have hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ)) σ :=
    AbsorbedConvergenceAux.isStoppingTime_chain_hit
  have hs (q : ℕ × ℕ) : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) q.1] (E q) :=
    (hσ.measurableSet_eq q.1).inter
      ((AbsorbedConvergenceAux.stronglyAdapted_chain q.1).measurable
        (MeasurableSet.singleton q.2))
  have hEm (q : ℕ × ℕ) : MeasurableSet (E q) := Filtration.le _ _ _ (hs q)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro q r hqr
    refine Set.disjoint_left.mpr fun x hq hr => hqr ?_
    have hk : q.1 = r.1 := WithTop.coe_injective (hq.1.symm.trans hr.1)
    exact Prod.ext hk (hq.2.symm.trans ((congrArg x hk).trans hr.2))
  by_cases htop : (∫⁻ x, A M x ∂μ) = ⊤
  · rw [htop]
    exact le_top
  have hfin : ∀ᵐ x ∂μ, A M x ≠ ⊤ :=
    (ae_lt_top' (hmeas M).aemeasurable htop).mono fun _ h => ne_of_lt h
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ q, E q := by
    filter_upwards [hfin] with x hx
    have hsigma : σ x ≠ ⊤ := ENat.toENNReal_ne_top.mp hx
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hsigma
    exact mem_iUnion.mpr ⟨(k, x k), hk.symm, rfl⟩
  have hdecomp (L : ℕ) : (∫⁻ x, A L x ∂μ) = ∑' q, ∫⁻ x in E q, A L x ∂μ := by
    calc
      _ = ∫⁻ x in ⋃ q, E q, A L x ∂μ := by
        rw [Measure.restrict_eq_self_of_ae_mem hcover]
      _ = _ := lintegral_iUnion hEm hdisj (A L)
  have hshift (q : ℕ × ℕ) (x : ℕ → ℕ) (hx : x ∈ E q) :
      A K x = (q.1 : ℝ≥0∞) + A K (fun l => x (q.1 + l)) := by
    apply chainAbsorption_shift
    intro l hl
    have hlt : (l : WithTop ℕ) < σ x := by
      rw [hx.1]
      exact_mod_cast hl
    exact lt_of_le_of_lt hKM
      (lt_of_not_ge (notMem_of_lt_hittingAfter hlt (Nat.zero_le l)))
  have hEvent (q : ℕ × ℕ) :
      (∫⁻ x in E q, A K x ∂μ) =
        (∫⁻ x in E q, A M x ∂μ) + μ (E q) *
          ∫⁻ x, A K x ∂canonicalChainMeasure P q.2 := by
    have hAK : (∫⁻ x in E q, A K x ∂μ) =
        (q.1 : ℝ≥0∞) * μ (E q) + μ (E q) *
          ∫⁻ x, A K x ∂canonicalChainMeasure P q.2 := by
      calc
        _ = ∫⁻ x in E q, (q.1 : ℝ≥0∞) + A K (fun l => x (q.1 + l)) ∂μ := by
          apply setLIntegral_congr_fun (hEm q)
          exact hshift q
        _ = _ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            absorptionMeanConvergence_shift_lintegral n q.1 q.2 (hs q)
              (fun x hx => hx.2) (hmeas K)]
    have hAM : (∫⁻ x in E q, A M x ∂μ) = (q.1 : ℝ≥0∞) * μ (E q) := by
      calc
        _ = ∫⁻ _x in E q, (q.1 : ℝ≥0∞) ∂μ := by
          apply setLIntegral_congr_fun (hEm q)
          intro x hx
          change ENat.toENNReal (σ x) = (q.1 : ℝ≥0∞)
          exact (congrArg (fun m : WithTop ℕ => ENat.toENNReal m) hx.1).trans
            (ENat.toENNReal_coe q.1)
        _ = _ := setLIntegral_const _ _
    rw [hAK, hAM]
  have hprob (j : ℕ) : (∑' k, μ (E (k, j))) ≤ 1 := by
    calc
      _ = μ (⋃ k, E (k, j)) := by
        symm
        apply measure_iUnion
        · intro k l hkl
          apply hdisj
          intro heq
          exact hkl (congrArg Prod.fst heq)
        · exact fun k => hEm (k, j)
      _ ≤ 1 := prob_le_one
  have hterm (j : ℕ) :
      (∑' k, μ (E (k, j)) * ∫⁻ x, A K x ∂canonicalChainMeasure P j) ≤
        if j ∈ Finset.Ioc K M then ∫⁻ x, A K x ∂canonicalChainMeasure P j else 0 := by
    by_cases hj : j ∈ Finset.Ioc K M
    · rw [ite_eq_left hj, ENNReal.tsum_mul_right]
      calc
        _ ≤ 1 * ∫⁻ x, A K x ∂canonicalChainMeasure P j :=
          mul_le_mul_left (hprob j) _
        _ = _ := one_mul _
    rw [Finset.mem_Ioc] at hj
    by_cases hK : K < j
    · have hM : M < j := by omega
      have hzero (k : ℕ) : E (k, j) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hhit : x (σ x).untopA ∈ Iic M := hittingAfter_mem_set_of_ne_top (by
          change σ x ≠ ⊤
          rw [hx.1]
          exact WithTop.coe_ne_top)
        have hk : (σ x).untopA = k := by
          rw [hx.1]
          change ((k : WithTop ℕ)).untopA = k
          have hk' : (↑k : WithTop ℕ) ≠ ⊤ := WithTop.coe_ne_top
          exact (WithTop.untopA_eq_untop hk').trans ((WithTop.untop_eq_iff hk').2 rfl)
        rw [hk, hx.2] at hhit
        exact (not_le_of_gt hM) hhit
      simp [hzero, hj]
    · have hzero : (∫⁻ x, A K x ∂canonicalChainMeasure P j) = 0 := by
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [ae_apply_zero_canonicalChainMeasure P j] with x hx
        exact extendedAbsorptionTime_eq_zero_of_mem (by simp [hx, le_of_not_gt hK])
      simp [hzero, hj]
  calc
    (∫⁻ x, A K x ∂μ) = ∑' q, ∫⁻ x in E q, A K x ∂μ := hdecomp K
    _ = ∑' q, ((∫⁻ x in E q, A M x ∂μ) +
        μ (E q) * ∫⁻ x, A K x ∂canonicalChainMeasure P q.2) := by
      apply tsum_congr
      exact hEvent
    _ = (∫⁻ x, A M x ∂μ) +
        ∑' q, μ (E q) * ∫⁻ x, A K x ∂canonicalChainMeasure P q.2 := by
      rw [ENNReal.tsum_add, ← hdecomp M]
    _ ≤ (∫⁻ x, A M x ∂μ) + ∑ j ∈ Finset.Ioc K M,
        ∫⁻ x, A K x ∂canonicalChainMeasure P j := by
      apply add_le_add_right
      calc
        _ = ∑' j, ∑' k, μ (E (k, j)) *
            ∫⁻ x, A K x ∂canonicalChainMeasure P j :=
          ENNReal.tsum_prod.trans ENNReal.tsum_comm
        _ ≤ ∑' j, if j ∈ Finset.Ioc K M then
          ∫⁻ x, A K x ∂canonicalChainMeasure P j else 0 :=
          ENNReal.tsum_le_tsum hterm
        _ = ∑ j ∈ Finset.Ioc K M, ∫⁻ x, A K x ∂canonicalChainMeasure P j := by
          rw [tsum_eq_sum (s := Finset.Ioc K M) (by
            intro j hj
            simp [hj])]
          apply Finset.sum_congr rfl
          intro j hj
          rw [ite_eq_left hj]


private noncomputable def momentTailMajorant (A r t : ℝ) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal (A ^ r) * (ENNReal.ofReal (max t 1) ^ r)⁻¹)

private theorem measurable_momentTailMajorant (A r : ℝ) :
    Measurable (momentTailMajorant A r) := by
  apply Measurable.min measurable_const
  have hm : Measurable (fun t => ENNReal.ofReal (max t 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.max measurable_const)
  exact measurable_const.mul (hm.pow_const r).inv

private theorem lintegral_momentTailMajorant_lt_top {A r : ℝ} (hr : 1 < r) :
    (∫⁻ t in Ioi (0 : ℝ), momentTailMajorant A r t) < ⊤ := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t
    simp only [mem_Ioi, mem_Ioc, mem_union]
    constructor <;> intro h
    · by_cases ht : t ≤ 1
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr (lt_of_not_ge ht)
    · rcases h with h | h
      · exact h.1
      · exact zero_lt_one.trans h
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    exact Set.disjoint_left.mpr fun t ht hu => (not_lt_of_ge ht.2) hu
  rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
  apply ENNReal.add_lt_top.mpr
  constructor
  · calc
      (∫⁻ t in Ioc (0 : ℝ) 1, momentTailMajorant A r t) ≤
          ∫⁻ _t in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
        apply lintegral_mono
        intro t
        exact min_le_left _ _
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  · have hint : IntegrableOn (fun t : ℝ => t ^ (-r)) (Ioi 1) := by
      have hr' : -r < -1 := by linarith
      exact (integrableOn_Ioi_rpow_iff zero_lt_one).mpr hr'
    have hpow : (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-r))) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint]
      · exact ENNReal.ofReal_lt_top
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (zero_le_one.trans ht.le) _
    calc
      (∫⁻ t in Ioi (1 : ℝ), momentTailMajorant A r t) ≤
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (A ^ r) * ENNReal.ofReal (t ^ (-r)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (min_le_right _ _).trans_eq (by
          rw [max_eq_left (le_of_lt ht), ENNReal.ofReal_rpow_of_nonneg
            (le_trans zero_le_one (le_of_lt ht)) (zero_lt_one.trans hr).le,
            ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _),
            ← Real.rpow_neg (zero_le_one.trans ht.le)])
      _ = ENNReal.ofReal (A ^ r) * ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-r)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpow

private theorem measure_abs_rpow_lt_le_momentTailMajorant
    {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (X : Ω → ℝ)
    (hX : Measurable X) {A β q : ℝ} (hA : 1 ≤ A) (hq : 0 < q) (hqβ : q < β)
    (hmoment : (∫⁻ x, ‖X x‖ₑ ^ β ∂(μ : Measure Ω)) ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : 0 ≤ t) :
    (μ : Measure Ω) {ω | t < |X ω| ^ q} ≤ momentTailMajorant A (β / q) t := by
  have hβ : 0 < β := hq.trans hqβ
  have hr : 1 < β / q := (one_lt_div hq).mpr hqβ
  by_cases ht₁ : t ≤ 1
  · have hone : 1 ≤ ENNReal.ofReal (A ^ (β / q)) := by
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hA (zero_lt_one.trans hr).le)
    rw [momentTailMajorant, max_eq_right ht₁, ENNReal.ofReal_one, ENNReal.one_rpow, inv_one,
      mul_one,
      min_eq_left hone]
    exact prob_le_one
  have htpos : 0 < t := zero_lt_one.trans (lt_of_not_ge ht₁)
  have hsub : {ω | t < |X ω| ^ q} ⊆
      {ω | ENNReal.ofReal (t ^ (β / q)) ≤ ‖X ω‖ₑ ^ β} := by
    intro ω hω
    change t < |X ω| ^ q at hω
    change ENNReal.ofReal (t ^ (β / q)) ≤ ‖X ω‖ₑ ^ β
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ.le]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : t ^ q⁻¹ < |X ω| := by
      have h := Real.rpow_lt_rpow ht hω (inv_pos.mpr hq)
      rwa [Real.rpow_rpow_inv (abs_nonneg _) hq.ne'] at h
    have h₂ := Real.rpow_lt_rpow (Real.rpow_nonneg ht _) h₁ hβ
    rw [← Real.rpow_mul ht] at h₂
    have hexp : q⁻¹ * β = β / q := by field_simp
    rw [hexp] at h₂
    exact h₂.le
  apply le_min prob_le_one
  calc
    (μ : Measure Ω) {ω | t < |X ω| ^ q} ≤
        (μ : Measure Ω) {ω | ENNReal.ofReal (t ^ (β / q)) ≤ ‖X ω‖ₑ ^ β} :=
      measure_mono hsub
    _ ≤ (∫⁻ x, ‖X x‖ₑ ^ β ∂(μ : Measure Ω)) / ENNReal.ofReal (t ^ (β / q)) := by
      exact meas_ge_le_lintegral_div (hX.enorm.pow_const β).aemeasurable
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos htpos _)).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (A ^ (β / q)) / ENNReal.ofReal (t ^ (β / q)) := by
      gcongr
      exact hmoment.trans (ENNReal.ofReal_le_ofReal
        (by simpa using Real.rpow_le_rpow_of_exponent_le hA hr.le))
    _ = ENNReal.ofReal (A ^ (β / q)) * (ENNReal.ofReal (max t 1) ^ (β / q))⁻¹ := by
      rw [div_eq_mul_inv, max_eq_left (le_of_lt (lt_of_not_ge ht₁)),
        ← ENNReal.ofReal_rpow_of_nonneg ht (le_of_lt (lt_trans zero_lt_one hr))]
    _ = ENNReal.ofReal (A ^ (β / q)) * (ENNReal.ofReal (max t 1) ^ (β / q))⁻¹ := by
      rw [max_eq_left (le_of_lt (lt_of_not_ge ht₁))]

/-- Weak convergence plus a finite uniform `ENNReal` moment of order `β` gives integrability and
convergence of every absolute real moment of order `0 < q < β`, including the limiting moment.
This is the real-exponent extension of `tendsto_integral_abs_pow_of_common_tail`. -/
theorem tendsto_integral_rpow_of_lintegral_rpow_le
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ) {β q C : ℝ}
    (hlaw : Tendsto μ atTop (𝓝 ν)) (hq : 0 < q) (hqβ : q < β)
    (hmoment : ∀ n, (∫⁻ x, ‖x‖ₑ ^ β ∂(μ n : Measure ℝ)) ≤ ENNReal.ofReal C) :
    (∀ n, Integrable (fun x : ℝ => |x| ^ q) (μ n : Measure ℝ)) ∧
      Integrable (fun x : ℝ => |x| ^ q) (ν : Measure ℝ) ∧
      Tendsto (fun n => ∫ x, |x| ^ q ∂(μ n : Measure ℝ)) atTop
        (𝓝 (∫ x, |x| ^ q ∂(ν : Measure ℝ))) := by
  have hr : 1 < β / q := (one_lt_div hq).mpr hqβ
  have hA : 1 ≤ max C 1 := le_max_right _ _
  let A := max C 1
  let F : ℕ → ℝ → ℝ := fun _ x => |x| ^ q
  have hF (n : ℕ) : Measurable (F n) := by
    exact (Real.continuous_rpow_const hq.le).comp continuous_abs |>.measurable
  have hmap : Tendsto (fun n => (μ n).map (F n)) atTop (𝓝 (ν.map (F 0))) := by
    simpa only [F, Function.comp_def] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hlaw
      ((Real.continuous_rpow_const hq.le).comp continuous_abs)
  have hnorm (x : ℝ) : |(|x| ^ q)| = |x| ^ q := abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hmain := BGW.Probability.tendsto_integral_abs_pow_of_common_tail μ ν F (F 0) hF (hF 0)
    hmap 1 zero_lt_one (momentTailMajorant A (β / q))
    (measurable_momentTailMajorant A (β / q) |>.aemeasurable)
    (by
      intro n t ht
      change (μ n : Measure ℝ) {ω | t < |(|ω| ^ q)|} ≤ momentTailMajorant A (β / q) t
      have hset : {ω : ℝ | t < |(|ω| ^ q)|} = {ω : ℝ | t < |ω| ^ q} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hnorm]
      rw [hset]
      exact measure_abs_rpow_lt_le_momentTailMajorant (μ n) id measurable_id hA hq hqβ
        ((hmoment n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) t ht)
    (by
      simpa only [Nat.cast_one, ENNReal.toReal_one, sub_self, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul]
        using lintegral_momentTailMajorant_lt_top (A := A) (r := β / q)
          hr)
  simpa [F, hnorm] using hmain

/-- Under the Foster drift assumptions, the extended `β`-moment of the normalized lifetime
`(A / ofReal (a n))` is bounded uniformly in `n`, including the immediately absorbed start `n = 0`.
The conclusion is extended-valued, so failed entrance cannot be hidden by real conversion. -/
theorem lintegral_absorptionTime_div_rpow_le
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {M : ℕ} {p β c : ℝ}
    (hpβ : BGW.Probability.IsFosterExponentPair p β) (hc : 0 < c)
    (ha0 : ∀ j, 0 ≤ a j) (hpos : ∀ n, 1 ≤ n → 0 < a n)
    (hintegrable : ∀ j, M < j → Integrable (fun k => a k ^ p) (P j))
    (hdrift : ∀ j, M < j →
      (∫ k, a k ^ p ∂P j) - a j ^ p ≤ -c * a j ^ (p - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      (∫⁻ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x /
        ENNReal.ofReal (a n)) ^ β ∂canonicalChainMeasure P n) ≤ ENNReal.ofReal C := by
  obtain ⟨C₂, hC₂, hmoment⟩ := exists_absorptionTime_rpow_bound hpβ hc
  have hβ : 0 < β := hpβ.2.1
  have hmeas (n : ℕ) : Measurable (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M) :=
    measurable_extendedAbsorptionTime _ measurable_pi_apply M
  refine ⟨max C₂ 1, lt_max_of_lt_right zero_lt_one, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    have hz : (∫⁻ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x /
        ENNReal.ofReal (a 0)) ^ β ∂canonicalChainMeasure P 0) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [ae_apply_zero_canonicalChainMeasure P 0] with x hx
      have hzero : extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x = 0 := by
        apply extendedAbsorptionTime_eq_zero_of_mem
        simp [hx]
      simp [hzero, ENNReal.zero_rpow_of_pos hβ]
    rw [hz]
    exact bot_le
  have hnpos : 0 < a n := hpos n (Nat.one_le_iff_ne_zero.mpr hn)
  have hm := hmoment ha0 (fun j hj => hpos j (by omega)) hintegrable hdrift n
  calc
    _ = (ENNReal.ofReal (a n))⁻¹ ^ β *
        ∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x ^ β
          ∂canonicalChainMeasure P n := by
      rw [← lintegral_const_mul _ ((hmeas n).pow_const β)]
      apply lintegral_congr
      intro x
      rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hβ.le, mul_comm]
    _ ≤ (ENNReal.ofReal (a n))⁻¹ ^ β * ENNReal.ofReal (C₂ * a n ^ β) :=
      mul_le_mul_right hm _
    _ = ENNReal.ofReal C₂ := by
      rw [ENNReal.ofReal_mul hC₂.le, ← ENNReal.ofReal_rpow_of_nonneg hnpos.le hβ.le]
      have hd0 : (ENNReal.ofReal (a n) ^ β) ≠ 0 :=
        (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hnpos) hβ.le).ne'
      have hdt : (ENNReal.ofReal (a n) ^ β) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hβ.le ENNReal.ofReal_ne_top
      calc
        _ = ENNReal.ofReal C₂ * ((ENNReal.ofReal (a n) ^ β)⁻¹ *
            ENNReal.ofReal (a n) ^ β) := by rw [ENNReal.inv_rpow]; ac_rfl
        _ = ENNReal.ofReal C₂ := by rw [ENNReal.inv_mul_cancel hd0 hdt, mul_one]
    _ ≤ ENNReal.ofReal (max C₂ 1) := by
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- Conditional `rem:moments` of [BertoinKortchemski2016] at level `M`: conditional law convergence
and the uniform higher Foster moment give every absolute real moment of order `0 < q < β`, with
integrability at every approximant and at the limit. Endpoint and cap conditions disappear at
`H = 0`; internally use `K := M` and `δ := γ / 2`. `toReal ⊤ = 0` is not used for failed
entrance: the Foster moment gives almost-sure entrance at every `n`. At `n = 0` the chain is
already absorbed and the real quotient is zero, including when `a 0 = 0`. -/
theorem tendsto_absorptionTime_rpow_div_integral
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) P a n) {M : ℕ} {β γ q : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ) {p c : ℝ}
    (hpβ : BGW.Probability.IsFosterExponentPair p β) (hc : 0 < c)
    (ha0 : ∀ j, 0 ≤ a j)
    (hintegrable : ∀ j, M < j → Integrable (fun k => a k ^ p) (P j))
    (hdrift : ∀ j, M < j →
      (∫ k, a k ^ p ∂P j) - a j ^ p ≤ -c * a j ^ (p - 1))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hdecay₀ : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    (hfin₀ : ∀ᵐ ω ∂(ν : Measure Ω₀), exponentialClockLifetime γ (x₀ ω).1 ≠ ⊤)
    (hrestricted : ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath M ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hq : 0 < q) (hqβ : q < β) :
    (∀ n, Integrable
      (fun x => ((extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x).toReal /
        a n) ^ q) (canonicalChainMeasure P n)) ∧
      Integrable (fun ω => ((exponentialClockLifetime γ (x₀ ω).1).toReal) ^ q)
        (ν : Measure Ω₀) ∧
      Tendsto (fun n => ∫ x,
        ((extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x).toReal /
          a n) ^ q ∂canonicalChainMeasure P n) atTop
        (𝓝 (∫ ω, ((exponentialClockLifetime γ (x₀ ω).1).toReal) ^ q
          ∂(ν : Measure Ω₀))) := by
  obtain ⟨C₂, hC₂, hbound⟩ := lintegral_absorptionTime_div_rpow_le hpβ hc ha0 hpos
    hintegrable hdrift
  obtain ⟨C₃, hC₃, hmoment₃⟩ := exists_absorptionTime_rpow_bound hpβ hc
  have hβ : 0 < β := hpβ.2.1
  have hξ : Measurable (fun p : Ω₀ × ℝ≥0 => (x₀ p.1).1 p.2) :=
    DLoc.measurable_eval₂.comp ((hx₀.comp measurable_fst).prodMk measurable_snd)
  have hloc (ω : Ω₀) : exponentialClockLocallyIntegrable γ (x₀ ω).1 :=
    exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2
  let Z : (n : ℕ) → Ω n → ℝ := fun n ω =>
    (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M ((C n).chain ω)).toReal / a n
  let Zc : (n : ℕ) → (ℕ → ℕ) → ℝ := fun n x =>
    (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x).toReal / a n
  let I₀ : Ω₀ → ℝ := fun ω => (exponentialClockLifetime γ (x₀ ω).1).toReal
  have hmeas : Measurable (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M) :=
    measurable_extendedAbsorptionTime _ measurable_pi_apply M
  have hZ (n : ℕ) : Measurable (Z n) := by
    exact ((hmeas.comp (C n).measurable_chain).ennreal_toReal).div_const _
  have hZc (n : ℕ) : Measurable (Zc n) := hmeas.ennreal_toReal.div_const _
  have hI₀ : Measurable I₀ :=
    (measurable_exponentialClockLifetime hξ hloc).ennreal_toReal
  have hjoint := tendsto_lamperti_path_and_absorptionTime C (K := M) (H := 0) (δ := γ / 2)
    le_rfl hrv hmono hpos hγ le_rfl (by linarith) (by linarith) hpβ hc ha0 hintegrable
    hdrift (fun j hj hjM => by omega) ν hx₀ hdecay₀ hfin₀ hrestricted
    (fun T => ae_of_all _ fun _ h => by simp at h)
    (fun T => ae_of_all _ fun _ h => by simp at h)
  have hlim : Tendsto (fun n => (C n).law.map (Z n)) atTop (𝓝 (ν.map I₀)) := by
    exact tendsto_absorptionTime_div (fun n => (C n).law) ν
      (fun n => (C n).measurable_floorPath M 0) hZ
      (measurable_absorbedExpPath hx₀ γ hdecay₀ 0) hI₀ hjoint
  have hfin (n : ℕ) : ∀ᵐ x ∂canonicalChainMeasure P n,
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x ≠ ⊤ := by
    apply ae_extendedAbsorptionTime_ne_top_of_lintegral_rpow_ne_top hmeas.aemeasurable hβ
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hmoment₃ ha0 (fun j hj => hpos j (by omega)) hintegrable hdrift n)
  have hfinC (n : ℕ) : ∀ᵐ ω ∂((C n).law : Measure (Ω n)),
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M ((C n).chain ω) ≠ ⊤ := by
    apply (ae_map_iff (C n).measurable_chain.aemeasurable
      (hmeas (measurableSet_singleton (⊤ : ℝ≥0∞)).compl)).mp
    rw [(C n).chain_law]
    exact hfin n
  have hnorm (n : ℕ) : ∀ᵐ ω ∂((C n).law : Measure (Ω n)),
      ‖Z n ω‖ₑ = extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M ((C n).chain ω) /
        ENNReal.ofReal (a n) := by
    by_cases hn : n = 0
    · subst n
      have hz : ∀ᵐ x ∂canonicalChainMeasure P 0,
          extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x = 0 := by
        filter_upwards [ae_apply_zero_canonicalChainMeasure P 0] with x hx
        exact extendedAbsorptionTime_eq_zero_of_mem (by simp [hx])
      have hzC : ∀ᵐ ω ∂((C 0).law : Measure (Ω 0)),
          extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M ((C 0).chain ω) = 0 := by
        apply (ae_map_iff (C 0).measurable_chain.aemeasurable
          (hmeas measurableSet_eq)).mp
        rw [(C 0).chain_law]
        exact hz
      filter_upwards [hzC] with ω hω
      simp [Z, hω]
    · filter_upwards [hfinC n] with ω hω
      rw [Real.enorm_eq_ofReal (div_nonneg ENNReal.toReal_nonneg (ha0 n)),
        ENNReal.ofReal_div_of_pos (hpos n (Nat.one_le_iff_ne_zero.mpr hn)),
        ENNReal.ofReal_toReal hω]
  have hmoment (n : ℕ) : (∫⁻ x, ‖x‖ₑ ^ β ∂((C n).law.map (Z n) : Measure ℝ)) ≤
      ENNReal.ofReal C₂ := by
    change (∫⁻ x, ‖x‖ₑ ^ β ∂Measure.map (Z n) ((C n).law : Measure (Ω n))) ≤ _
    rw [lintegral_map (measurable_enorm.pow_const β) (hZ n)]
    calc
      _ = ∫⁻ ω, (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M ((C n).chain ω) /
          ENNReal.ofReal (a n)) ^ β ∂((C n).law : Measure (Ω n)) := by
        apply lintegral_congr_ae
        filter_upwards [hnorm n] with ω hω
        rw [hω]
      _ = ∫⁻ x, (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x /
          ENNReal.ofReal (a n)) ^ β ∂canonicalChainMeasure P n := by
        rw [← (C n).chain_law]
        exact (lintegral_map ((hmeas.div_const _).pow_const β) (C n).measurable_chain).symm
      _ ≤ _ := hbound n
  obtain ⟨hint, hint₀, ht⟩ := tendsto_integral_rpow_of_lintegral_rpow_le
    (fun n => (C n).law.map (Z n)) (ν.map I₀) hlim hq hqβ hmoment
  have hF : Measurable (fun x : ℝ => |x| ^ q) := by
    exact (Real.continuous_rpow_const hq.le).comp continuous_abs |>.measurable
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hcan : Integrable ((fun x : ℝ => |x| ^ q) ∘ Zc n) (canonicalChainMeasure P n) := by
      rw [← (C n).chain_law]
      apply (integrable_map_measure (hF.comp (hZc n)).aestronglyMeasurable
        (C n).measurable_chain.aemeasurable).mpr
      simpa only [Function.comp_def, Z, Zc] using
        (integrable_map_measure hF.aestronglyMeasurable
          (hZ n).aemeasurable).mp (hint n)
    have hz : ((fun x : ℝ => |x| ^ q) ∘ Zc n) = fun x =>
        ((extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x).toReal / a n) ^ q := by
      funext x
      simp only [Function.comp_apply, Zc]
      rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (ha0 n))]
    rwa [hz] at hcan
  · have hi := hint₀.comp_measurable hI₀
    exact hi.congr (ae_of_all _ fun ω => by
      simp only [Function.comp_apply, I₀]
      rw [abs_of_nonneg ENNReal.toReal_nonneg])
  · have htint (n : ℕ) : (∫ x, |x| ^ q ∂(((C n).law.map (Z n)) : Measure ℝ)) =
        ∫ ω, |Z n ω| ^ q ∂((C n).law : Measure (Ω n)) :=
      integral_map (hZ n).aemeasurable hF.aestronglyMeasurable
    have hchainint (n : ℕ) : (∫ x, |Zc n x| ^ q ∂canonicalChainMeasure P n) =
        ∫ ω, |Z n ω| ^ q ∂((C n).law : Measure (Ω n)) := by
      rw [← (C n).chain_law]
      exact integral_map (C n).measurable_chain.aemeasurable
        (by
          simpa only [Real.norm_eq_abs, Function.comp_def] using
            (((Real.continuous_rpow_const hq.le).measurable.comp
              (hZc n).norm).aestronglyMeasurable))
    simp_rw [htint, ← hchainint] at ht
    have htlim : (∫ x, |x| ^ q ∂(ν.map I₀ : Measure ℝ)) =
        ∫ ω, |I₀ ω| ^ q ∂(ν : Measure Ω₀) := integral_map hI₀.aemeasurable
      (hF.aestronglyMeasurable)
    rw [htlim] at ht
    dsimp only [Zc, I₀] at ht
    have hnn (n : ℕ) (x : ℕ → ℕ) :
        |(extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x).toReal / a n| =
          (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x).toReal / a n :=
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (ha0 n))
    simp_rw [hnn, abs_of_nonneg ENNReal.toReal_nonneg] at ht
    exact ht

/-- The explicit marginal identity for `exp (γ ξ_s)`, together with `Ψ < 0`, evaluates the
extended mean exponential-clock lifetime by Tonelli as `-Ψ⁻¹`. Measurability of `x₀` permits
the exchange of path and time lintegrals. Finiteness follows from the finite right-hand side. -/
theorem lintegral_exponentialClockLifetime_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    {γ Ψ : ℝ} (hx₀ : Measurable x₀)
    (hexp : ∀ s : ℝ≥0, (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (x₀ ω).1 s))
      ∂(ν : Measure Ω₀)) = ENNReal.ofReal (Real.exp ((s : ℝ) * Ψ)))
    (hΨ : Ψ < 0) :
    (∫⁻ ω, exponentialClockLifetime γ (x₀ ω).1 ∂(ν : Measure Ω₀)) =
      ENNReal.ofReal (-Ψ⁻¹) := by
  have hξ : Measurable (fun p : Ω₀ × ℝ≥0 => (x₀ p.1).1 p.2) :=
    DLoc.measurable_eval₂.comp ((hx₀.comp measurable_fst).prodMk measurable_snd)
  have hloc (ω : Ω₀) : exponentialClockLocallyIntegrable γ (x₀ ω).1 :=
    exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2
  let f : Ω₀ × ℝ → ℝ≥0∞ := fun p => (Ioi (0 : ℝ)).indicator
    (fun s => ENNReal.ofReal (Real.exp (γ * (x₀ p.1).1 s.toNNReal))) p.2
  have hf : Measurable f := by
    apply Measurable.indicator _ (measurableSet_Ioi.preimage measurable_snd)
    exact (Real.measurable_exp.comp (measurable_const.mul
      (hξ.comp (measurable_fst.prodMk measurable_snd.real_toNNReal)))).ennreal_ofReal
  have hswap : (∫⁻ ω, exponentialClockLifetime γ (x₀ ω).1 ∂(ν : Measure Ω₀)) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ ω,
        ENNReal.ofReal (Real.exp (γ * (x₀ ω).1 s.toNNReal)) ∂(ν : Measure Ω₀) := by
    calc
      _ = ∫⁻ ω, ∫⁻ s, f (ω, s) ∂volume ∂(ν : Measure Ω₀) := by
        apply lintegral_congr
        intro ω
        rw [exponentialClockLifetime_eq_lintegral (hloc ω)]
        dsimp only [f]
        rw [lintegral_indicator measurableSet_Ioi]
      _ = ∫⁻ s, ∫⁻ ω, f (ω, s) ∂(ν : Measure Ω₀) ∂volume :=
        lintegral_lintegral_swap hf.aemeasurable
      _ = _ := by
        rw [← lintegral_indicator measurableSet_Ioi]
        apply lintegral_congr
        intro s
        by_cases hs : s ∈ Ioi (0 : ℝ)
        · simp only [f, Set.indicator_of_mem hs]
        · simp only [f, Set.indicator_of_notMem hs, lintegral_zero]
  rw [hswap]
  have hinner : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ ω,
        ENNReal.ofReal (Real.exp (γ * (x₀ ω).1 s.toNNReal)) ∂(ν : Measure Ω₀)) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (s * Ψ)) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s hs
    simpa only [Real.coe_toNNReal s (le_of_lt hs)] using hexp s.toNNReal
  rw [hinner]
  exact absorptionMeanConvergence_lintegral_exp_mul_Ioi hΨ

/-- Under the explicit exponential marginal identity and `Ψ < 0`, the limiting exponential-clock
lifetime is almost surely finite. Measurability of `x₀` permits Tonelli's exchange. This supplies
the limiting lifetime-finiteness premise `hfin₀` without using `toReal ⊤`. -/
theorem ae_exponentialClockLifetime_ne_top_of_exp
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    {γ Ψ : ℝ} (hx₀ : Measurable x₀)
    (hexp : ∀ s : ℝ≥0, (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (x₀ ω).1 s))
      ∂(ν : Measure Ω₀)) = ENNReal.ofReal (Real.exp ((s : ℝ) * Ψ)))
    (hΨ : Ψ < 0) :
    ∀ᵐ ω ∂(ν : Measure Ω₀), exponentialClockLifetime γ (x₀ ω).1 ≠ ⊤ := by
  have hξ : Measurable (fun p : Ω₀ × ℝ≥0 => (x₀ p.1).1 p.2) :=
    DLoc.measurable_eval₂.comp ((hx₀.comp measurable_fst).prodMk measurable_snd)
  have hloc (ω : Ω₀) : exponentialClockLocallyIntegrable γ (x₀ ω).1 :=
    exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2
  have hm : Measurable (fun ω => exponentialClockLifetime γ (x₀ ω).1) :=
    measurable_exponentialClockLifetime hξ hloc
  have hfin : (∫⁻ ω, exponentialClockLifetime γ (x₀ ω).1
      ∂(ν : Measure Ω₀)) ≠ ⊤ := by
    rw [lintegral_exponentialClockLifetime_eq ν hx₀ hexp hΨ]
    exact ENNReal.ofReal_ne_top
  exact (ae_lt_top' hm.aemeasurable hfin).mono fun _ h => ne_of_lt h

/-- The finite-state mean correction between absorbing levels `K ≤ M`: the mean at `K` is at most
the mean at `M` plus the sum of the `K`-level means from intermediate starts. This is the direct
sum form of the maximum bounds in [BertoinKortchemski2016]. Entrance is first entrance including
time zero. At `K = M` the correction sum is empty and the bound is equality; on a path with failed
entrance at `M`, the pathwise upper bound is `⊤`. No access or moment hypothesis is needed. -/
theorem lintegral_absorptionTime_le_add_sum
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K M : ℕ} (hKM : K ≤ M) (n : ℕ) :
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
      ∂canonicalChainMeasure P n) ≤
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x
      ∂canonicalChainMeasure P n) +
      ∑ j ∈ Finset.Ioc K M,
        ∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
          ∂canonicalChainMeasure P j := by
  exact absorptionMeanConvergence_correction hKM n

/-- Conditional Theorem 2.5(ii) of [BertoinKortchemski2016]: a Foster moment with `1 < β`,
conditional law convergence, the explicit negative-exponent marginal, and finite intermediate means
imply that the normalized absorption-time mean at accessible level `K` tends to `-Ψ⁻¹`. Uniform
integrability is derived from the Foster moment rather than assumed separately. The level-`M`
step internally uses `K := M`, `H := 0`, and `δ := γ / 2`. `hKmean` implies bounded-time
accessibility of `Iic K` from every intermediate start in `Finset.Ioc K M`. Foster finiteness at
`M` and `hKmean` with the finite-state correction give finite means at `K`, so `toReal ⊤ = 0` is
never used for failed entrance. Lean's time-zero first entrance agrees with the strict return in
[BertoinKortchemski2016] for the eventually relevant starts `n > M`. -/
theorem tendsto_absorptionTime_mean_div
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) P a n) {K M : ℕ} {β γ Ψ : ℝ}
    (hKM : K ≤ M) (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ) {p c : ℝ}
    (hpβ : BGW.Probability.IsFosterExponentPair p β) (hβ : 1 < β) (hc : 0 < c)
    (ha0 : ∀ j, 0 ≤ a j)
    (hintegrable : ∀ j, M < j → Integrable (fun k => a k ^ p) (P j))
    (hdrift : ∀ j, M < j →
      (∫ k, a k ^ p ∂P j) - a j ^ p ≤ -c * a j ^ (p - 1))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hdecay₀ : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    (hexp : ∀ s : ℝ≥0, (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (x₀ ω).1 s))
      ∂(ν : Measure Ω₀)) = ENNReal.ofReal (Real.exp ((s : ℝ) * Ψ)))
    (hΨ : Ψ < 0)
    (hrestricted : ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath M ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hKmean : ∀ j, K < j → j ≤ M →
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
        ∂canonicalChainMeasure P j) ≠ ⊤) :
    Tendsto (fun n => (∫ x,
      (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x).toReal
        ∂canonicalChainMeasure P n) / a n) atTop (𝓝 (-Ψ⁻¹)) := by
  have hξ : Measurable (fun p : Ω₀ × ℝ≥0 => (x₀ p.1).1 p.2) :=
    DLoc.measurable_eval₂.comp ((hx₀.comp measurable_fst).prodMk measurable_snd)
  have hloc (ω : Ω₀) : exponentialClockLocallyIntegrable γ (x₀ ω).1 :=
    exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2
  have hfin₀ := ae_exponentialClockLifetime_ne_top_of_exp ν hx₀ hexp hΨ
  have hmom := tendsto_absorptionTime_rpow_div_integral C hrv hmono hpos hγ hpβ hc ha0
    hintegrable hdrift ν hx₀ hdecay₀ hfin₀ hrestricted zero_lt_one hβ
  have hIL : (∫ ω, ((exponentialClockLifetime γ (x₀ ω).1).toReal) ^ (1 : ℝ)
      ∂(ν : Measure Ω₀)) = -Ψ⁻¹ := by
    simp only [Real.rpow_one]
    have hto := integral_toReal (f := fun ω => exponentialClockLifetime γ (x₀ ω).1)
      (μ := (ν : Measure Ω₀)) (measurable_exponentialClockLifetime hξ hloc).aemeasurable
      (hfin₀.mono fun _ h => (lt_top_iff_ne_top).mpr h)
    have hmean_pos : 0 ≤ -Ψ⁻¹ := by
      exact neg_nonneg.mpr (inv_nonpos.mpr hΨ.le)
    rw [hto, lintegral_exponentialClockLifetime_eq ν hx₀ hexp hΨ,
      ENNReal.toReal_ofReal hmean_pos]
  have hmeanM : Tendsto (fun n => (∫ x,
      (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x).toReal
        ∂canonicalChainMeasure P n) / a n) atTop (𝓝 (-Ψ⁻¹)) := by
    rw [← hIL]
    simpa only [Real.rpow_one, integral_div] using hmom.2.2
  obtain ⟨C₃, hC₃, hbound₃⟩ := exists_absorptionTime_rpow_bound hpβ hc
  have hmeas (L : ℕ) : Measurable (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) L) :=
    measurable_extendedAbsorptionTime _ measurable_pi_apply L
  have hMae (n : ℕ) : ∀ᵐ x ∂canonicalChainMeasure P n,
      extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x ≠ ⊤ := by
    apply ae_extendedAbsorptionTime_ne_top_of_lintegral_rpow_ne_top
      (hmeas M).aemeasurable (zero_lt_one.trans hβ)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hbound₃ ha0 (fun j hj => hpos j (by omega)) hintegrable hdrift n)
  have hmfin (n : ℕ) : (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x
      ∂canonicalChainMeasure P n) ≠ ⊤ := by
    by_cases hn : n = 0
    · subst n
      have hz : (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x
          ∂canonicalChainMeasure P 0) = 0 := by
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [ae_apply_zero_canonicalChainMeasure P 0] with x hx
        exact extendedAbsorptionTime_eq_zero_of_mem (by simp [hx])
      rw [hz]
      exact ENNReal.zero_ne_top
    have han : a n ≠ 0 := (hpos n (Nat.one_le_iff_ne_zero.mpr hn)).ne'
    have hi : Integrable (fun x =>
        (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x).toReal / a n * a n)
        (canonicalChainMeasure P n) := by
      simpa only [Real.rpow_one] using (hmom.1 n).mul_const (a n)
    have hi' : Integrable (fun x =>
        (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x).toReal)
        (canonicalChainMeasure P n) := by
      apply hi.congr
      filter_upwards with x
      exact div_mul_cancel₀ _ han
    have heq : (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x
        ∂canonicalChainMeasure P n) = ENNReal.ofReal (∫ x,
          (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x).toReal
          ∂canonicalChainMeasure P n) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi'
        (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      apply lintegral_congr_ae
      filter_upwards [hMae n] with x hx
      exact (ENNReal.ofReal_toReal hx).symm
    rw [heq]
    exact ENNReal.ofReal_ne_top
  have hsumfin : (∑ j ∈ Finset.Ioc K M,
      ∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
        ∂canonicalChainMeasure P j) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro j hj
    have hj' := Finset.mem_Ioc.mp hj
    exact hKmean j hj'.1 hj'.2
  have hkfin (n : ℕ) : (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
      ∂canonicalChainMeasure P n) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hmfin n, hsumfin⟩)
      (lintegral_absorptionTime_le_add_sum hKM n)
  have hrealK (n : ℕ) : (∫ x,
      (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x).toReal
        ∂canonicalChainMeasure P n) =
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
        ∂canonicalChainMeasure P n).toReal := by
    exact integral_toReal (hmeas K).aemeasurable
      ((ae_lt_top' (hmeas K).aemeasurable (hkfin n)).mono fun _ h => h)
  have hrealM (n : ℕ) : (∫ x,
      (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x).toReal
        ∂canonicalChainMeasure P n) =
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x
        ∂canonicalChainMeasure P n).toReal := by
    exact integral_toReal (hmeas M).aemeasurable
      ((ae_lt_top' (hmeas M).aemeasurable (hmfin n)).mono fun _ h => h)
  have hMK (n : ℕ) :
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x
        ∂canonicalChainMeasure P n) ≤
      ∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
        ∂canonicalChainMeasure P n := by
    apply lintegral_mono
    intro x
    exact ENat.toENNReal_mono
      (hittingAfter_apply_anti _ 0 x (Iic_subset_Iic.mpr hKM))
  let R : ℝ := (∑ j ∈ Finset.Ioc K M,
    ∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
      ∂canonicalChainMeasure P j).toReal
  have hupper (n : ℕ) : (∫ x,
      (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x).toReal
        ∂canonicalChainMeasure P n) ≤
      (∫ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x).toReal
        ∂canonicalChainMeasure P n) + R := by
    rw [hrealK, hrealM]
    have hc := (ENNReal.toReal_le_toReal (hkfin n)
      (ENNReal.add_ne_top.mpr ⟨hmfin n, hsumfin⟩)).2
      (lintegral_absorptionTime_le_add_sum hKM n)
    rwa [ENNReal.toReal_add (hmfin n) hsumfin] at hc
  have hnorm : Tendsto a atTop atTop :=
    absorptionMeanConvergence_rv_tendsto_atTop hrv hmono hpos hγ
  have hright : Tendsto (fun n => (∫ x,
      (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x).toReal
        ∂canonicalChainMeasure P n) / a n + R / a n) atTop (𝓝 (-Ψ⁻¹)) := by
    simpa using hmeanM.add (tendsto_const_nhds.div_atTop hnorm (a := R))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmeanM hright
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply (div_le_div_iff_of_pos_right (hpos n hn)).mpr
    rw [hrealM, hrealK]
    exact (ENNReal.toReal_le_toReal (hmfin n) (hkfin n)).2 (hMK n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have ha := hpos n hn
    calc
      _ ≤ ((∫ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x).toReal
          ∂canonicalChainMeasure P n) + R) / a n :=
        (div_le_div_iff_of_pos_right ha).mpr (hupper n)
      _ = _ := by rw [add_div]

end BGW.Probability.TimeChange
