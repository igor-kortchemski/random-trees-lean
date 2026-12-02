/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.Martingale.Convergence

/-!
# Conditional expectations along rational thresholds

A maximal bound over finite sets of rational thresholds upgrades the integer-indexed
conditional-expectation limit to a limit along every rational threshold.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalBinaryStoppedLine

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

private def condExp_exceeds (F : Filtration ℚ m) (g : Ω → ℝ) (c : ℝ) (Q : Set ℚ) :
    Set Ω :=
  ⋃ q : Q, {ω | c ≤ μ[g | F q] ω}

private theorem condExp_maximal (F : Filtration ℚ m) {g : Ω → ℝ} (hg : Integrable g μ)
    (hg0 : 0 ≤ᵐ[μ] g) {c : ℝ} (hc : 0 ≤ c) (Q : Set ℚ) :
    ENNReal.ofReal c * μ (condExp_exceeds (μ := μ) F g c Q) ≤
      ENNReal.ofReal (∫ ω, g ω ∂μ) := by
  classical
  let B (q : ℚ) : Set Ω := {ω | c ≤ μ[g | F q] ω}
  have hB (q : ℚ) : MeasurableSet[F q] (B q) :=
    measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  have hfinite (s : Finset ℚ) :
      ENNReal.ofReal c * μ (⋃ q ∈ s, B q) ≤ ENNReal.ofReal (∫ ω in ⋃ q ∈ s, B q, g ω ∂μ) := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert q s hmax ih =>
      let S := ⋃ j ∈ s, B j
      let T := B q \ S
      have hS : MeasurableSet[F q] S := by
        refine MeasurableSet.biUnion s.countable_toSet fun j hj => ?_
        exact F.mono (hmax j hj).le _ (hB j)
      have hT : MeasurableSet[F q] T := (hB q).diff hS
      have hT' := F.le q _ hT
      have hd : Disjoint S T := disjoint_sdiff_right
      have hset : (⋃ j ∈ insert q s, B j) = S ∪ T := by
        ext ω
        simp only [Finset.mem_insert, mem_iUnion, S, T, mem_union, Set.mem_sdiff]
        constructor
        · rintro ⟨j, hj, hjω⟩
          rcases hj with rfl | hj
          · by_cases hω : ∃ k, ∃ (_ : k ∈ s), ω ∈ B k
            · exact Or.inl hω
            · exact Or.inr ⟨hjω, hω⟩
          · exact Or.inl ⟨j, hj, hjω⟩
        · rintro (⟨j, hj, hjω⟩ | ⟨hω, -⟩)
          · exact ⟨j, Or.inr hj, hjω⟩
          · exact ⟨q, Or.inl rfl, hω⟩
      rw [hset, measure_union hd hT', mul_add, setIntegral_union hd hT'
        hg.integrableOn hg.integrableOn, ENNReal.ofReal_add
          (setIntegral_nonneg_of_ae hg0) (setIntegral_nonneg_of_ae hg0)]
      apply add_le_add ih
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ T), ← ENNReal.ofReal_mul hc]
      apply ENNReal.ofReal_le_ofReal
      rw [← setIntegral_condExp (F.le q) hg hT]
      exact setIntegral_ge_of_const_le_real hT' (measure_ne_top μ T)
        (fun ω hω => hω.1) integrable_condExp.integrableOn
  change ENNReal.ofReal c * μ (⋃ q : Q, B q) ≤ _
  let S (s : Finset Q) : Set Ω := ⋃ q ∈ s, B q
  have he : (⋃ q : Q, B q) = ⋃ s : Finset Q, S s := by
    ext ω
    simp only [S, mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨{q}, q, Finset.mem_singleton_self _, hq⟩
    · rintro ⟨s, q, _, hq⟩
      exact ⟨q, hq⟩
  have hmono : Monotone S := by
    intro s t hst ω hω
    simp only [S, mem_iUnion] at hω ⊢
    obtain ⟨q, hq, hBq⟩ := hω
    exact ⟨q, hst hq, hBq⟩
  rw [he, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun s => ?_
  have hS : S s = ⋃ q ∈ s.image Subtype.val, B q := by
    ext ω
    simp only [S, mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, hBq⟩
      exact ⟨q, ⟨q, hq, rfl⟩, hBq⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, hBq⟩
      exact ⟨q, hq, hBq⟩
  rw [hS]
  exact (hfinite (s.image Subtype.val)).trans
    (ENNReal.ofReal_le_ofReal (setIntegral_le_integral hg hg0))

private theorem ae_tendsto_rat_condExp (F : Filtration ℚ m) {Y : Ω → ℝ}
    (hY : Integrable Y μ)
    (hYm : StronglyMeasurable[⨆ n : ℕ, F (n : ℚ)] Y) :
    ∀ᵐ ω ∂μ, Tendsto (fun q : ℚ => μ[Y | F q] ω) atTop (𝓝 (Y ω)) := by
  classical
  let N : Filtration ℕ m :=
    ⟨fun n => F (n : ℚ), fun i j hij => F.mono (by exact_mod_cast hij), fun n => F.le _⟩
  let z (q : ℚ) := μ[Y | F q]
  let g (n : ℕ) := z n - Y
  have hg (n : ℕ) : Integrable (g n) μ := integrable_condExp.sub hY
  have hNI : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => z n ω) atTop (𝓝 (Y ω)) :=
    hY.tendsto_ae_condExp (ℱ := N) hYm
  have hNL : Tendsto (fun n : ℕ => eLpNorm (g n) 1 μ) atTop (𝓝 0) :=
    hY.tendsto_eLpNorm_condExp (ℱ := N) hYm
  have hdom : ∀ᵐ ω ∂μ, ∀ (n : ℕ) (q : ℚ), (n : ℚ) ≤ q →
      |z n ω - z q ω| ≤ μ[|g n| | F q] ω := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun q => ?_
    by_cases h : (n : ℚ) ≤ q
    · have he : μ[z n | F q] = z n :=
        condExp_of_stronglyMeasurable (F.le q)
          (stronglyMeasurable_condExp.mono (F.mono h)) integrable_condExp
      filter_upwards [condExp_sub (m := F q) (f := z n) integrable_condExp hY,
        abs_condExp_ae_le_condExp_abs (m := F q) (g n)] with ω hsub habs
      intro _
      change μ[z n - Y | F q] ω = (μ[z n | F q] - μ[Y | F q]) ω at hsub
      change |μ[z n - Y | F q] ω| ≤ _ at habs
      rwa [hsub, Pi.sub_apply, he] at habs
    · exact ae_of_all _ fun _ hq => (h hq).elim
  have hsmall (c : ℚ) (hc : 0 < c) :
      ∀ᵐ ω ∂μ, ∃ n : ℕ, ∀ q : ℚ, (n : ℚ) ≤ q → |z q ω - Y ω| < 2 * (c : ℝ) := by
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    let E (n : ℕ) : Set Ω :=
      condExp_exceeds (μ := μ) F (fun ω => |g n ω|) c {q | (n : ℚ) ≤ q}
    have hE (n) : ENNReal.ofReal (c : ℝ) * μ (E n) ≤ eLpNorm (g n) 1 μ := by
      have h := condExp_maximal F (g := fun ω => |g n ω|) (hg n).abs
        (ae_of_all _ fun _ => abs_nonneg _) hc'.le {q | (n : ℚ) ≤ q}
      rw [eLpNorm_one_eq_lintegral_enorm (hg n).1,
        ← ofReal_integral_norm_eq_lintegral_enorm (hg n)]
      simpa only [Real.norm_eq_abs] using h
    let U : Set Ω := ⋃ j : ℕ, ⋂ n : ℕ, ⋂ (_ : j ≤ n), E n
    have hU : μ U = 0 := by
      refine measure_iUnion_null_iff.2 fun j => ?_
      let S : Set Ω := ⋂ n : ℕ, ⋂ (_ : j ≤ n), E n
      have hz : ENNReal.ofReal (c : ℝ) * μ S ≤ 0 := by
        apply ge_of_tendsto hNL
        filter_upwards [eventually_ge_atTop j] with n hn
        have hsub : S ⊆ E n := fun ω hω => (mem_iInter.mp (mem_iInter.mp hω n)) hn
        refine le_trans ?_ (hE n)
        gcongr
      exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hz)).resolve_left
        (ENNReal.ofReal_ne_zero_iff.mpr hc')
    filter_upwards [hNI, hdom, compl_mem_ae_iff.mpr hU] with ω hNI hdom hU
    by_contra! hbad
    obtain ⟨j, hj⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hNI (c : ℝ) hc')
    apply hU
    refine mem_iUnion.2 ⟨j, mem_iInter.2 fun n => mem_iInter.2 fun hn => ?_⟩
    obtain ⟨q, hq, hlarge⟩ := hbad n
    change ω ∈ ⋃ q : ({q : ℚ | (n : ℚ) ≤ q} : Set ℚ),
      {ω | (c : ℝ) ≤ μ[fun x => |g n x| | F q] ω}
    refine mem_iUnion.2 ⟨⟨q, hq⟩, ?_⟩
    have hdist : |z n ω - Y ω| < (c : ℝ) := by
      simpa only [Real.dist_eq] using hj n hn
    have htri := abs_sub_le (z q ω) (z n ω) (Y ω)
    rw [abs_sub_comm (z q ω) (z n ω)] at htri
    change (c : ℝ) ≤ μ[|g n| | F q] ω
    linarith [hdom n q hq]
  filter_upwards [ae_all_iff.2 fun c : ℚ => show
    ∀ᵐ ω ∂μ, 0 < c → ∃ n : ℕ, ∀ q : ℚ, (n : ℚ) ≤ q →
      |z q ω - Y ω| < 2 * (c : ℝ) from
    by by_cases hc : 0 < c
       · exact (hsmall c hc).mono fun _ h _ => h
       · exact ae_of_all _ fun _ h => (hc h).elim] with ω hω
  refine Metric.tendsto_nhds.2 fun r hr => ?_
  obtain ⟨c, hc, hcr⟩ := exists_rat_btwn (show 0 < r / 2 by linarith)
  obtain ⟨n, hn⟩ := hω c (by exact_mod_cast hc)
  filter_upwards [eventually_ge_atTop (n : ℚ)] with q hq
  rw [Real.dist_eq]
  exact (hn q hq).trans (by linarith)

end BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
