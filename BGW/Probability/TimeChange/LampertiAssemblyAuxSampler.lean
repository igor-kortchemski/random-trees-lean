/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LampertiAssemblyAuxArrivals
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCap
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCapIdentification
import all BGW.Probability.TimeChange.LampertiAssemblyAuxClockBounds
import all BGW.Probability.TimeChange.LampertiAssemblyAuxConstructor
import all BGW.Probability.TimeChange.LampertiAssemblyAuxIntegral
import all BGW.Probability.TimeChange.LampertiAssemblyAuxPoisson
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRestart
import all BGW.Probability.TimeChange.LampertiAssemblyAuxMoments
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRemainders
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCompletion
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRates
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import BGW.Probability.TimeChange.AbsorbedConvergenceAux

/-!
# Stopped sampler identities

These identities use the first entrance of a lattice path, its deterministic integrated rate,
and the values of its counting clock at the arrival times.
-/

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Skorokhod
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

private theorem encode_floor_rate {b : ℕ → ℝ} {M : ℕ}
    (hb : ∀ j ≤ M, b j = 0) (j : ℕ) :
    b ⌊if M = 0 ∧ (j : ℝ) = 0 then (1 / 2 : ℝ) else max 1 (j : ℝ)⌋₊ = b j := by
  by_cases hj : j = 0
  · subst j
    by_cases hM : M = 0
    · have hf : ⌊(1 / 2 : ℝ)⌋₊ = 0 := by norm_num
      simp only [hM, Nat.cast_zero, and_self, ite_true, hf]
    · have hM' : 1 ≤ M := Nat.pos_of_ne_zero hM
      simp [hM, hb _ hM', hb _ (Nat.zero_le _)]
  · have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    simp [show (j : ℝ) ≠ 0 by exact_mod_cast hj, max_eq_right hj']

private theorem div_le_encoded_and_dist_le {j n : ℕ} (hn : 0 < (n : ℝ)) {M : ℕ} {z : ℝ}
    (hz : (n : ℝ) * z = if M = 0 ∧ (j : ℝ) = 0 then 1 / 2 else max 1 (j : ℝ)) :
    0 ≤ (j : ℝ) / n ∧ (j : ℝ) / n ≤ z ∧ dist ((j : ℝ) / n) z ≤ 1 / (n : ℝ) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hq := (eq_div_iff hn.ne').mpr ((mul_comm z (n : ℝ)).trans hz)
  refine ⟨div_nonneg hj hn.le, ?_⟩
  rw [hq]
  constructor
  · apply div_le_div_of_nonneg_right _ hn.le
    split_ifs with h
    · rw [h.2]
      norm_num
    · exact le_max_right _ _
  · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn]
    split_ifs with h
    · rw [h.2]
      norm_num
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_max_right 1 (j : ℝ))),
        ← max_sub_sub_right, sub_self]
      exact max_le (by linarith) zero_le_one

private theorem iSup_cappedRate_eq_entrance {b : ℕ → ℝ} (M n : ℕ) (L : DLoc)
    {cap : ℝ≥0 → ℝ} {F : ℝ → ℝ} {D : ℝ≥0∞ → ℝ≥0∞}
    (x : ℕ → ℕ) (hFm : Monotone F) (hnat : ∀ t, ∃ k : ℕ, F t = k)
    (hD : Monotone D) (hDfin : ∀ {u}, u ≠ ⊤ → D u = ENNReal.ofReal (F u.toReal))
    (hb : ∀ j, 0 ≤ b j) (hb₀ : ∀ {j}, j ≤ M → b j = 0) (hbpos : ∀ j, M < j → 0 < b j)
    (hcap : ∀ U, cap U = ∫ s in Ioc 0 (U : ℝ), b ⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊)
    (hr : ∀ u : ℝ≥0, b ⌊(n : ℝ) * Real.exp (L.1 u)⌋₊ =
      b (x (stoppedIndex M ⌊F (cap u)⌋₊ x))) :
    (⨆ k : ℕ, ENNReal.ofReal (cap k)) =
      sInf {u | ∃ k : ℕ, (k : ℝ≥0∞) ≤ D u ∧ x k ∈ Iic M} := by
  let r (u : ℝ) := b ⌊(n : ℝ) * Real.exp (L.1 u.toNNReal)⌋₊
  let c (u : ℝ) := ∫ s in 0..u, r s
  have he (u : ℝ) (hu : 0 ≤ u) : cap u.toNNReal = c u := by
    rw [hcap, Real.coe_toNNReal _ hu]
    exact (intervalIntegral.integral_of_le hu).symm
  have hint (u v : ℝ) : IntervalIntegrable r volume u v :=
    ((locallyIntegrable_floor_exp L n b).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hc (k : ℕ) : cap k = c k := by simpa using he k (Nat.cast_nonneg k)
  simp_rw [hc]
  refine iSup_integral_eq_chain_entrance x hint (fun _ => hb _) hb₀ hbpos hFm hnat hD hDfin rfl ?_
  intro u hu
  have h := hr u.toNNReal
  rw [he u hu] at h
  exact h

private theorem count_eq_at_entrance {A : ℕ → ℝ} {F : ℝ → ℝ}
    {D : ℝ≥0∞ → ℝ≥0∞} (hD : Monotone D)
    (hDfin : ∀ {u}, u ≠ ⊤ → D u = ENNReal.ofReal (F u.toReal))
    (hA₀ : A 0 = 0) (hA : Monotone A) (hAc : ∀ k, F (A k) = k)
    (hnat : ∀ t, ∃ k : ℕ, F t = k)
    (hlevel : ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ F t ↔ A k ≤ t))
    (x : ℕ → ℕ) (M : ℕ) :
    extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x =
      D (sInf {t | ∃ k : ℕ, (k : ℝ≥0∞) ≤ D t ∧ x k ∈ Iic M}) := by
  let S := {t | ∃ k : ℕ, (k : ℝ≥0∞) ≤ D t ∧ x k ∈ Iic M}
  let τ := chainHit M x
  have hApos (k : ℕ) : 0 ≤ A k := hA₀ ▸ hA (Nat.zero_le _)
  have hDt (k : ℕ) : D (ENNReal.ofReal (A k)) = k := by
    rw [hDfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hApos k), hAc, ENNReal.ofReal_natCast]
  change ENat.toENNReal τ = D (sInf S)
  by_cases hτ : τ = ⊤
  · have hS : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨k, _, hk⟩
      exact WithTop.not_top_le_coe k (hτ ▸ hittingAfter_le_of_mem (Nat.zero_le _) hk)
    have he : ENat.toENNReal τ = ⊤ :=
      (congrArg (fun t : WithTop ℕ => ENat.toENNReal t) hτ).trans ENat.toENNReal_top
    rw [he, hS, sInf_empty]
    apply le_antisymm _ le_top
    conv_lhs => rw [← ENNReal.iSup_natCast]
    exact iSup_le fun k => (hDt k).symm.trans_le (hD le_top)
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hτ
    have hs : sInf S = ENNReal.ofReal (A k) :=
      chain_entrance_eq_of_hit hA₀ hA hAc hnat hlevel hDfin hk
    have he : ENat.toENNReal τ = (k : ℝ≥0∞) :=
      (congrArg (fun t : WithTop ℕ => ENat.toENNReal t) hk.symm).trans (ENat.toENNReal_coe k)
    rw [he, hs, hDt]

private theorem dist_clip_le {c : ℝ≥0 → ℝ} (hc : Continuous c) (hm : Monotone c)
    {v : ℝ → ℝ} (hv : ∀ t, 0 ≤ v t) {T : ℝ≥0} {η : ℝ}
    (hη : 0 ≤ η) (hpost : ∀ u ≥ T, v (c u) ≤ η)
    (hlive : ∀ t ≥ 0, η < v t → ENNReal.ofReal t < ⨆ k : ℕ, ENNReal.ofReal (c k))
    {t : ℝ} (ht : 0 ≤ t) : dist (v t) (v (min t (c T))) ≤ η := by
  by_cases ht' : t ≤ c T
  · simpa only [min_eq_left ht', dist_self] using hη
  rw [min_eq_right (le_of_not_ge ht'), Real.dist_eq, abs_le]
  have hbound : v t ≤ η := by
    by_contra! h
    obtain ⟨u, hu, he⟩ := exists_cap_eq_of_lt_iSup hc hm (lt_of_not_ge ht') (hlive t ht h)
    exact h.not_ge (he ▸ hpost u hu)
  constructor <;> linarith [hv t, hv (c T), hpost T le_rfl]

private theorem indepFun_count_of_preserving
    {μ : Measure (ℕ → ℕ)} [IsProbabilityMeasure μ]
    {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν]
    {r : Carrier → Carrier} (hr : MeasurePreserving r (μ.prod ν) (μ.prod ν)) :
    IndepFun (Prod.fst ∘ r) ((fun z t => (expCount z t : ℝ)) ∘ Prod.snd ∘ r) (μ.prod ν) := by
  let N (z : ℕ → ℝ) (t : ℝ) : ℝ := expCount z t
  have hN : Measurable N := Measurable.of_eval fun _ =>
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_expCount.comp (measurable_id.prodMk measurable_const))
  have hs := (measurePreserving_snd (μ := μ) (ν := ν)).comp hr
  have hf := (measurePreserving_fst (μ := μ) (ν := ν)).comp hr
  apply (indepFun_iff_map_prod_eq_prod_map_map hf.measurable.aemeasurable
    (hN.comp hs.measurable).aemeasurable).mpr
  change (μ.prod ν).map ((fun p : Carrier => (p.1, N p.2)) ∘ r) =
    ((μ.prod ν).map (Prod.fst ∘ r)).prod ((μ.prod ν).map (N ∘ Prod.snd ∘ r))
  have hmN : Measurable (fun p : Carrier => (p.1, N p.2)) :=
    measurable_fst.prodMk (hN.comp measurable_snd)
  rw [hf.map_eq, map_comp_of_preserving hs hN, map_comp_of_preserving hr hmN]
  have hm := Measure.map_prod_map μ ν (measurable_id : Measurable (id : (ℕ → ℕ) → _)) hN
  rw [Measure.map_id] at hm
  exact hm.symm

private theorem clockGaps_matches {N : ℝ → ℝ}
    (hmono : Monotone N) (hright : IsRightContinuous N)
    (hnat : ∀ t, ∃ k : ℕ, N t = k) (hzero : ∀ t ≤ 0, N t = 0)
    (hhit : ∀ k : ℕ, ∃ t ≥ 0, N t = k) :
    ∀ t : ℝ, (expCount (clockGaps N) t : ℝ) = N t := by
  obtain ⟨A, hA₀, hA, _, hlevel⟩ := exists_clock_arrivalTimes
    (hzero 0 le_rfl) (hmono.monotoneOn _) hright hhit
  have hdiv : Tendsto A atTop atTop := hA.monotone.tendsto_atTop_atTop fun b => by
    let t := max 0 b
    obtain ⟨k, hk⟩ := hnat t
    have hlt : t < A (k + 1) := by
      apply lt_of_not_ge
      intro h
      have hc := (hlevel (k + 1) t (le_max_left _ _)).mpr h
      rw [hk, Nat.cast_succ] at hc
      linarith
    exact ⟨k + 1, (le_max_right _ _).trans hlt.le⟩
  exact (clockGaps_recover hA₀ hA hdiv hnat hzero hlevel).2

private theorem tendsto_gap_clock_uniform {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hpos : ∀ n, 1 ≤ n → 0 < a n)
    (gap : ∀ n, Ω n → ℕ → ℝ) (hg : ∀ n, Measurable (gap n))
    (N : ∀ n, Ω n → ℝ → ℝ)
    (hm : ∀ n, ∀ᵐ ω ∂(μ n : Measure (Ω n)), ∀ t, (expCount (gap n ω) t : ℝ) = N n ω t)
    (hcount : ∀ n {t e : ℝ}, 0 ≤ t → 0 < e →
      (μ n : Measure (Ω n)).real {ω | e < |N n ω t - t|} ≤ t / e ^ 2)
    (R ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ((μ n).map (gap n) : Measure (ℕ → ℝ)).real
      {z | ∃ t ∈ Icc 0 R, ε < |(expCount z (positiveScale (a n) * t) : ℝ) / a n - t|})
      atTop (𝓝 0) := by
  let ν (n : ℕ) := (μ n).map (gap n)
  apply (tendsto_measureReal_clock_uniform_sub ν
    (fun _ z _ _ h => Nat.cast_le.mpr (monotone_expCount z h)) ?_ ha R ε hε).congr'
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [show positiveScale (a n) = a n from ite_eq_left (hpos n hn)]
  · intro n t e ht he
    have h : Measurable (fun z : ℕ → ℝ => (expCount z t : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_expCount.comp (measurable_id.prodMk measurable_const))
    have hs : MeasurableSet {z | e < |(expCount z t : ℝ) - t|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (h.sub_const t))
    change (Measure.map (gap n) (μ n : Measure (Ω n))).real _ ≤ _
    rw [measureReal_map_preimage (hg n) hs]
    refine (measureReal_mono_ae ?_).trans (hcount n ht he)
    filter_upwards [hm n] with ω hω h
    simpa only [mem_preimage, mem_ofPred_eq, hω t] using h

private theorem productMatch_of_integratedLog
    {a b : ℕ → ℝ} {M n q k : ℕ} (p : (ℕ → ℕ) × (ℕ → ℝ)) (han : 0 < a n)
    (ha : ∀ j, M < j → 0 < a j) (hb : ∀ j, 0 ≤ b j)
    (L : DLoc) {cap : ℝ≥0 → ℝ} (hm : Monotone cap)
    (hcap : ∀ U, cap U = ∫ s in Ioc 0 (U : ℝ), b ⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊ / a n)
    (hr : ∀ (j : ℕ) u, expCount p.2 (a n * cap u) = j →
        (j : WithTop ℕ) < chainHit M p.1 → b ⌊(n : ℝ) * Real.exp (L.1 u)⌋₊ = a (p.1 j))
    (hk : chainHit M p.1 = (k : WithTop ℕ)) (hq : k ≤ q)
    {D : ℝ≥0∞ → ℝ≥0∞} {α : ℝ≥0∞}
    (hD : ∀ {u}, u ≠ ⊤ → D u = ENNReal.ofReal (expCount p.2 (a n * u.toReal) : ℝ))
    (hentr : α = sInf {u | ∃ j : ℕ, (j : ℝ≥0∞) ≤ D u ∧ p.1 j ∈ Iic M})
    (hsup : α = ⨆ j : ℕ, ENNReal.ofReal (cap j)) :
    α.toReal = productEntrance M q (a n) p ∧ α ≠ ⊤ ∧ ∀ T : ℝ≥0,
      cap T = productCap a M q n T p ∧ capIndex a M q T p = expCount p.2 (a n * cap T) := by
  let A (j : ℕ) := arrivals p.2 j / a n
  have hA₀ : A 0 = 0 := by simp [A, arrivals_zero]
  have hA : Monotone A := fun _ _ h =>
    div_le_div_of_nonneg_right ((arrivals_strictMono p.2).monotone h) han.le
  have hAc (j : ℕ) : (expCount p.2 (a n * A j) : ℝ) = j := by
    rw [show a n * A j = arrivals p.2 j from mul_div_cancel₀ _ han.ne', expCount_at_arrival]
  have hlevel (j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      (j : ℝ) ≤ (expCount p.2 (a n * t) : ℝ) ↔ A j ≤ t := by
    change (j : ℝ) ≤ (expCount p.2 (a n * t) : ℝ) ↔ arrivals p.2 j / a n ≤ t
    rw [Nat.cast_le, le_expCount_iff (mul_nonneg han.le ht), div_le_iff₀ han, mul_comm t]
  have hα := hentr.trans (chain_entrance_eq_of_hit hA₀ hA hAc (fun t => ⟨_, rfl⟩)
    hlevel hD hk.symm)
  have hAk : 0 ≤ A k := div_nonneg (arrivals_nonneg _ _) han.le
  refine ⟨?_, hα.trans_ne ENNReal.ofReal_ne_top, fun T => ?_⟩
  · rw [hα, ENNReal.toReal_ofReal hAk, productEntrance, hk, positiveScale, ite_eq_left han]
    rfl
  let r (u : ℝ) := b ⌊(n : ℝ) * Real.exp (L.1 u.toNNReal)⌋₊
  have hint (u v : ℝ) : IntervalIntegrable r volume u v :=
    ((locallyIntegrable_floor_exp L n b).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  refine productCap_agrees p hk hq han ha r cap (fun _ => hb _) hint ?_ (fun j u _ => hr j _) ?_ T
  · intro u hu
    rw [intervalIntegral.integral_of_le hu, hcap, Real.coe_toNNReal _ hu, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc (fun v _ => (mul_div_cancel₀ _ han.ne').symm)
  · intro u
    obtain ⟨l, hl⟩ := exists_nat_ge u
    have hh := le_iSup (fun l : ℕ => ENNReal.ofReal (cap l)) l
    rw [← hsup, hα] at hh
    exact (hm hl).trans ((ENNReal.ofReal_le_ofReal_iff hAk).mp hh)

private theorem eventually_path_cap_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) {M : ℕ} {H : ℝ}
    (Y : ∀ n, Ω n → D H ℝ) (Z : ∀ n, ℝ≥0 → Ω n → D H ℝ)
    (L : ∀ n, Ω n → DLoc)
    (hpost : ∀ ε b : ℝ, 0 < ε → 0 < b → ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      (μ n : Measure (Ω n)).real {ω | ∃ u : ℝ≥0, T ≤ u ∧ ε < Real.exp ((L n ω).1 u)} < b)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ T η, 0 < η → (M : ℝ) / n ≤ η →
      ∀ᵐ ω ∂(μ n : Measure (Ω n)), (∀ u ≥ T, Real.exp ((L n ω).1 u) ≤ η) →
        dist (Y n ω) (Z n T ω) ≤ η) :
    ∀ ε > 0, ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop, (μ n : Measure (Ω n)).real
      {ω | ε < dist (Y n ω) (Z n T ω)} < ε := by
  intro ε hε
  let b := ε / 2
  have hb : 0 < b := half_pos hε
  have hMlim : Tendsto (fun n : ℕ => (M : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hpost b ε hb hε] with T hT
  filter_upwards [hT, eventually_ge_atTop (1 : ℕ), hMlim.eventually_le_const hb]
    with n hn hn₁ hM
  refine (measureReal_mono_ae ?_).trans_lt hn
  filter_upwards [hbound n hn₁ T b hb hM] with ω hω herr
  by_contra! h
  exact herr.not_ge ((hω h).trans (half_lt_self hε).le)

end BGW.Probability.TimeChange.Lamperti
