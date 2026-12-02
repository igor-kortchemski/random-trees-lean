/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.MeasurableExtrema
public import BGW.Skorokhod.PolishTightness
public import BGW.Skorokhod.Prefix
public import BGW.Skorokhod.RestrictContinuity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure

import BGW.Skorokhod.MeasurableMaps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Generic prefix and terminal objects for bridge laws

Laws of path restrictions, terminal values and window exceedances, the canonical infinite product
law of a natural-valued probability mass function, and generic convergence criteria for bridge laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod

/-- Law of the restriction of a unit-interval path law to `[0,a]`. -/
noncomputable def prefixLaw (P : ProbabilityMeasure (D 1 ℝ)) (a : ℝ≥0) (ha : a ≤ 1) :
    ProbabilityMeasure (D (a : ℝ) ℝ) :=
  P.map (BGW.Skorokhod.restrict (E := ℝ) (show (a : ℝ) ≤ 1 by exact_mod_cast ha))

/-- Value at the right end of a path on `[0,a]`. -/
noncomputable def endValue (a : ℝ≥0) (x : D (a : ℝ) ℝ) : ℝ :=
  x ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩

/-- The open event that a path exceeds `r` in absolute value somewhere in `[c,T]`. -/
def windowExceed {T : ℝ} (c r : ℝ) : Set (D T ℝ) :=
  {x | ∃ t : Set.Icc (0 : ℝ) T, c ≤ (t : ℝ) ∧ r < |x t|}

/-- Open window exceedances are Borel for the evaluation sigma-algebra on Skorokhod space. -/
theorem measurableSet_windowExceed {T c r : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    MeasurableSet (windowExceed (T := T) c r) := by
  let J : Set (Set.Icc (0 : ℝ) T) := Ici ⟨c, hc0, hcT⟩
  have hJ : J.OrdConnected := ordConnected_Ici
  obtain ⟨K, hKc, hK⟩ := exists_countable_detecting_times hJ
  let KT := {q : J // q ∈ K}
  let _ : Countable KT := hKc.to_subtype
  have heq : windowExceed (T := T) c r = ⋃ q : KT, {x | r < |x q.val.val|} := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      have htJ : t ∈ J := ht
      obtain ⟨q, hq, hxq⟩ := hK ℝ x {z | r < |z|}
        (isOpen_lt continuous_const continuous_abs) ⟨t, htJ⟩ hx
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, hxq⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact ⟨q.val.val, q.val.property, hq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_eval (E := ℝ) q.val.val))

/-- **Generic RN-prefix bridge convergence.** An unconditioned functional limit, actual discrete
and limiting prefix density identities, local sequential convergence of endpoint-density ratios and
an eventual uniform bound imply weak convergence of the conditioned prefix laws. The extra `hQa`
hypothesis is necessary: restriction at `a` need not preserve weak convergence at paths jumping
there.
-/
theorem tendsto_prefixLaw_of_withDensity
    (U B : ℕ → ProbabilityMeasure (D 1 ℝ))
    (Q Qbr : ProbabilityMeasure (D 1 ℝ))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    (ρ : ℕ → D (a : ℝ) ℝ → ℝ) (rhoLimit : D (a : ℝ) ℝ → ℝ)
    (hU : Tendsto U atTop (𝓝 Q))
    (hQa : ∀ᵐ x : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      ContinuousAt x ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha.2.le⟩)
    (hBden : ∀ᶠ n in atTop,
      ((prefixLaw (B n) a ha.2.le : ProbabilityMeasure (D (a : ℝ) ℝ)) :
        Measure (D (a : ℝ) ℝ)) =
        ((prefixLaw (U n) a ha.2.le : ProbabilityMeasure (D (a : ℝ) ℝ)) :
          Measure (D (a : ℝ) ℝ)).withDensity (fun x => ENNReal.ofReal (ρ n x)))
    (hQden :
      ((prefixLaw Qbr a ha.2.le : ProbabilityMeasure (D (a : ℝ) ℝ)) :
        Measure (D (a : ℝ) ℝ)) =
        ((prefixLaw Q a ha.2.le : ProbabilityMeasure (D (a : ℝ) ℝ)) :
          Measure (D (a : ℝ) ℝ)).withDensity (fun x => ENNReal.ofReal (rhoLimit x)))
    (hρm : ∀ n, Measurable (ρ n)) (hrhoLimitMeasurable : Measurable rhoLimit)
    (hρ : ∀ {x : ℕ → D (a : ℝ) ℝ} {y : D (a : ℝ) ℝ},
      Tendsto x atTop (𝓝 y) → Tendsto (fun n => ρ n (x n)) atTop (𝓝 (rhoLimit y)))
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x, 0 ≤ ρ n x ∧ ρ n x ≤ C) :
    Tendsto (fun n => prefixLaw (B n) a ha.2.le) atTop (𝓝 (prefixLaw Qbr a ha.2.le)) := by
  let P := fun n => prefixLaw (U n) a ha.2.le
  let R := prefixLaw Q a ha.2.le
  have hconv : Tendsto P atTop (𝓝 R) := by
    apply BGW.Probability.tendsto_map_of_ae_continuousAt hU
      (fun _ => (measurable_restrict _).aemeasurable)
    filter_upwards [hQa] with x hx
    exact continuousAt_restrict a.coe_nonneg (by exact_mod_cast ha.2.le) hx
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hconv
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  let F := fun n ω => ρ n (X n ω) * φ (X n ω)
  let F₀ := fun ω => rhoLimit (Y ω) * φ (Y ω)
  have hFm (n : ℕ) : Measurable (F n) :=
    ((hρm n).comp (hXm n)).mul (φ.continuous.measurable.comp (hXm n))
  have hlim : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => F n ω) atTop (𝓝 (F₀ ω)) := by
    filter_upwards [hXY] with ω hω
    exact (hρ hω).mul (φ.continuous.tendsto _ |>.comp hω)
  obtain ⟨C, hC⟩ := hbound
  have hbound' : ∃ K : ℝ, ∀ᶠ n in atTop,
      ∀ᵐ ω ∂(volume : Measure unitInterval), ‖F n ω‖ ≤ K := by
    refine ⟨max C 0 * ‖φ‖, ?_⟩
    filter_upwards [hC] with n hn
    apply ae_of_all
    intro ω
    have hd := hn (X n ω)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hd.1]
    exact mul_le_mul (hd.2.trans (le_max_left _ _)) (φ.norm_coe_le_norm _)
      (norm_nonneg _) (le_max_right _ _)
  have hint := tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun n => (hFm n).aestronglyMeasurable) hbound' hlim
  have hsrc : ∀ᶠ n in atTop,
      (∫ x, φ x ∂(prefixLaw (B n) a ha.2.le)) = ∫ ω, F n ω ∂volume := by
    filter_upwards [hBden, hC] with n hn hCn
    rw [hn, integral_withDensity_eq_integral_toReal_smul
      (f := fun x => ENNReal.ofReal (ρ n x))
      (ENNReal.measurable_ofReal.comp (hρm n)) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hCn _).1, smul_eq_mul]
    change (∫ x, ρ n x * φ x ∂(P n : Measure _)) = _
    rw [← hXlaw n, integral_map (hXm n).aemeasurable]
    exact ((hρm n).mul φ.continuous.measurable).aestronglyMeasurable
  have hrhoLimitNonneg (x : D (a : ℝ) ℝ) : 0 ≤ rhoLimit x := by
    apply ge_of_tendsto (hρ (x := fun _ => x) tendsto_const_nhds)
    exact hC.mono fun n hn => (hn x).1
  have htgt : (∫ x, φ x ∂(prefixLaw Qbr a ha.2.le)) =
      ∫ ω, F₀ ω ∂(volume : Measure unitInterval) := by
    rw [hQden, integral_withDensity_eq_integral_toReal_smul
      (f := fun x => ENNReal.ofReal (rhoLimit x))
      (ENNReal.measurable_ofReal.comp hrhoLimitMeasurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hrhoLimitNonneg _), smul_eq_mul]
    change (∫ x, rhoLimit x * φ x ∂(R : Measure _)) = _
    rw [← hYlaw, integral_map hYm.aemeasurable]
    exact (hrhoLimitMeasurable.mul φ.continuous.measurable).aestronglyMeasurable
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hsrc) ?_
  simpa only [htgt] using hint

/-- **Generic promotion from strict prefixes to the whole bridge.** If every strict prefix converges
and both ends have uniformly negligible terminal windows, then the full unit-interval bridge laws
converge weakly. The terminal controls are eventual in `n`; `ε,η` are fixed before a common window
size `δ` is chosen. -/
theorem tendsto_of_prefixLaw_tendsto
    (B : ℕ → ProbabilityMeasure (D 1 ℝ)) (Q : ProbabilityMeasure (D 1 ℝ))
    (hprefix : ∀ (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1),
      Tendsto (fun n => prefixLaw (B n) a (by exact ha.2.le)) atTop
        (𝓝 (prefixLaw Q a (by exact ha.2.le))))
    (hBterminal : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        (B n : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η)
    (hQterminal : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1,
        (Q : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η) :
    Tendsto B atTop (𝓝 Q) := by
  have hnull (ε : ℝ) (hε : 0 < ε) :
      (Q : Measure (D 1 ℝ)) {x | ∀ δ > 0, ∃ t : Set.Icc (0 : ℝ) 1,
        1 - δ ≤ (t : ℝ) ∧ ε < |x t|} = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ENNReal.le_of_forall_pos_le_add
    intro η hη _
    have hηpos : 0 < (η : ℝ) := hη
    obtain ⟨δ, ⟨hδ, hδ1⟩, hsmall⟩ := hQterminal hε hηpos
    calc
      (Q : Measure (D 1 ℝ)) {x | ∀ δ > 0, ∃ t : Set.Icc (0 : ℝ) 1,
          1 - δ ≤ (t : ℝ) ∧ ε < |x t|} ≤
          (Q : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) := by
        apply measure_mono
        intro x hx
        obtain ⟨t, ht, hxt⟩ := hx δ hδ
        exact ⟨t, ht, hxt⟩
      _ ≤ ENNReal.ofReal (η : ℝ) := hsmall.le
      _ = 0 + η := by simp
  have hgood : ∀ᵐ x : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), ∀ m : ℕ,
      ∃ δ > 0, ∀ t : Set.Icc (0 : ℝ) 1,
        1 - δ ≤ (t : ℝ) → |x t| ≤ 1 / (m + 1 : ℝ) := by
    rw [ae_all_iff]
    intro m
    have hε : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have hx : ∀ᵐ x : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
        ¬ ∀ δ > 0, ∃ t : Set.Icc (0 : ℝ) 1,
          1 - δ ≤ (t : ℝ) ∧ 1 / (m + 1 : ℝ) < |x t| :=
      by
        rw [ae_iff]
        simpa only [not_not] using hnull _ hε
    filter_upwards [hx] with x hx
    push Not at hx
    exact hx
  have hcont : ∀ᵐ x : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      ContinuousAt x ⟨1, zero_le_one, le_rfl⟩ := by
    filter_upwards [hgood] with x hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨δ, hδ, htail⟩ := hx m
    refine ⟨δ, hδ, ?_⟩
    intro t ht
    rw [Subtype.dist_eq, Real.dist_eq] at ht
    have ht' : 1 - δ ≤ (t : ℝ) := by
      have ht'' := (abs_lt.mp ht).1
      linarith
    have h1 : 1 - δ ≤ (1 : ℝ) := by linarith
    have hv := htail t ht'
    have hv1 := htail ⟨1, zero_le_one, le_rfl⟩ h1
    rw [Real.dist_eq]
    calc
      |x t - x ⟨1, zero_le_one, le_rfl⟩| ≤
          |x t| + |x ⟨1, zero_le_one, le_rfl⟩| := by
        simpa using abs_sub_le (x t) 0 (x ⟨1, zero_le_one, le_rfl⟩)
      _ ≤ 1 / (m + 1 : ℝ) + 1 / (m + 1 : ℝ) := add_le_add hv hv1
      _ < ε := by linarith
  let a : ℕ → ℝ := fun k => 1 - 1 / (k + 2 : ℝ)
  have ha0 (k : ℕ) : 0 < a k := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk : (2 : ℝ) ≤ k + 2 := by linarith
    have hki : (0 : ℝ) < k + 2 := by positivity
    have hi : 1 / (k + 2 : ℝ) ≤ 1 / 2 := by
      exact (div_le_div_iff₀ hki (by norm_num)).mpr (by linarith)
    dsimp [a]
    linarith
  have haT (k : ℕ) : a k < 1 := by
    have hi : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
    dsimp [a]
    linarith
  have hlim : Tendsto a atTop (𝓝 1) := by
    have hi := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have hi' : Tendsto (fun k : ℕ => 1 / (k + 2 : ℝ)) atTop (𝓝 0) := by
      norm_num [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc] at hi
      simpa only [one_div] using hi
    simpa [a] using tendsto_const_nhds.sub hi'
  have hpre : ∀ k, Tendsto (fun n => (B n).map (restrict (haT k).le ∘ id)) atTop
      (𝓝 (Q.map (restrict (haT k).le))) := by
    intro k
    let ak : ℝ≥0 := ⟨a k, (ha0 k).le⟩
    have hak : ak ∈ Ioo (0 : ℝ≥0) 1 := by
      constructor
      · exact ha0 k
      · exact_mod_cast haT k
    change Tendsto (fun n => prefixLaw (B n) ak hak.2.le) atTop
      (𝓝 (prefixLaw Q ak hak.2.le))
    exact hprefix ak hak
  have hfinal := BGW.Skorokhod.tendsto_of_tendsto_restrict_of_oscillation
    B (Y := fun _ => id) (fun _ => measurable_id) zero_lt_one (fun k => (ha0 k).le)
    haT hlim hpre hcont (by
      intro ε hε
      rw [Metric.tendsto_nhds]
      intro η hη
      have hη2 : 0 < η / 2 := half_pos hη
      obtain ⟨δ, ⟨hδ, hδ1⟩, hsmall⟩ := hBterminal (half_pos hε) hη2
      have hk : ∀ᶠ k in atTop, 1 - δ < a k :=
        hlim.eventually (Ioi_mem_nhds (sub_lt_self 1 hδ))
      filter_upwards [hk] with k hk
      simp only [id_eq]
      have hnonneg : 0 ≤ limsup (fun n => (B n : Measure (D 1 ℝ)).real
          {x | ε < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // a k ≤ (s : ℝ)},
            dist (x s) (x ⟨a k, (ha0 k).le, (haT k).le⟩)}) atTop := by
        exact le_limsup_of_frequently_le
          (Frequently.of_forall fun _ => measureReal_nonneg)
          (isBoundedUnder_of ⟨1, fun _ => measureReal_le_one⟩)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      have hlimsup : limsup (fun n => (B n : Measure (D 1 ℝ)).real
          {x | ε < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // a k ≤ (s : ℝ)},
            dist (x s) (x ⟨a k, (ha0 k).le, (haT k).le⟩)}) atTop ≤ η / 2 := by
        apply limsup_le_of_le
          (Filter.isCoboundedUnder_le_of_le atTop fun _ => measureReal_nonneg)
        filter_upwards [hsmall] with n hn
        have hsub : {x : D 1 ℝ | ε < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // a k ≤ (s : ℝ)},
            dist (x s) (x ⟨a k, (ha0 k).le, (haT k).le⟩)} ⊆
            windowExceed (1 - δ) (ε / 2) := by
          intro x hx
          by_contra hnot
          change ¬ ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε / 2 < |x t| at hnot
          push Not at hnot
          have hupper : (⨆ s : {s : Set.Icc (0 : ℝ) 1 // a k ≤ (s : ℝ)},
              dist (x s) (x ⟨a k, (ha0 k).le, (haT k).le⟩)) ≤ ε := by
            let _ : Nonempty {s : Set.Icc (0 : ℝ) 1 // a k ≤ (s : ℝ)} :=
              ⟨⟨⟨a k, (ha0 k).le, (haT k).le⟩, le_rfl⟩⟩
            apply ciSup_le
            intro s
            have hs := hnot s.val (hk.le.trans s.property)
            have ha := hnot ⟨a k, (ha0 k).le, (haT k).le⟩ hk.le
            rw [Real.dist_eq]
            calc
              |x s - x ⟨a k, (ha0 k).le, (haT k).le⟩| ≤
                  |x s| + |x ⟨a k, (ha0 k).le, (haT k).le⟩| := by
                simpa using abs_sub_le (x s) 0 (x ⟨a k, (ha0 k).le, (haT k).le⟩)
              _ ≤ ε / 2 + ε / 2 := add_le_add hs ha
              _ = ε := by ring
          exact (not_lt_of_ge hupper) hx
        calc
          (B n : Measure (D 1 ℝ)).real {x | ε < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // a k ≤ (s : ℝ)},
              dist (x s) (x ⟨a k, (ha0 k).le, (haT k).le⟩)} ≤
              (B n : Measure (D 1 ℝ)).real (windowExceed (1 - δ) (ε / 2)) :=
            measureReal_mono hsub
          _ ≤ η / 2 := by
            have hr := (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hn).le
            simpa [measureReal_def, ENNReal.toReal_ofReal hη2.le] using hr
      linarith)
  have hBid (n : ℕ) : (B n).map id = B n := by
    apply Subtype.ext
    exact Measure.map_id
  simpa only [hBid] using hfinal

/-- Canonical iid sequence law for a natural-valued PMF. -/
noncomputable def natIidLaw (ν : PMF ℕ) : ProbabilityMeasure (ℕ → ℕ) :=
  ⟨Measure.infinitePi (fun _ : ℕ => ν.toMeasure), inferInstance⟩

end BGW.Probability.BridgeConvergence
