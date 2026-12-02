/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRenewal

/-!
# Evaluating a characteristic at a random age

Countable window bounds allow an independent characteristic to be evaluated at a
random age. At atoms of the age law the same bounds use the exact coordinate.
-/

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private def atAtom (D : Set ℝ) (a : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ d : D, if a = d then ENNReal.ofReal (f d) else 0

private theorem atAtom_eq {D : Set ℝ} {a : ℝ} (ha : a ∈ D) (f : ℝ → ℝ) :
    atAtom D a f = ENNReal.ofReal (f a) := by
  unfold atAtom
  apply le_antisymm
  · apply iSup_le
    intro d
    by_cases h : a = d
    · rw [ite_eq_left h, ← h]
    · rw [ite_eq_right h]
      exact zero_le
  · exact le_iSup_of_le ⟨a, ha⟩ (by simp)

private def windowUpper (s : Set ℝ) (a r : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ d : s, if dist (d : ℝ) a < r then ENNReal.ofReal (f d) else 0

private def windowLower (s : Set ℝ) (a r : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ d : s, if dist (d : ℝ) a < r then ENNReal.ofReal (f d) else ⊤

private def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def evaluationUpper (s D : Set ℝ) (a : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  if a ∈ D then atAtom D a f else ⨅ n : ℕ, windowUpper s a (radius n) f

private def evaluationLower (s D : Set ℝ) (a : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  if a ∈ D then atAtom D a f else ⨆ n : ℕ, windowLower s a (radius n) f

private theorem measurable_atAtom {D : Set ℝ} [Countable D] :
    Measurable (fun p : ℝ × (ℝ → ℝ) => atAtom D p.1 p.2) := by
  apply Measurable.iSup
  intro d
  exact ((measurable_pi_apply (d : ℝ)).comp measurable_snd).ennreal_ofReal.ite
    (measurableSet_eq_fun measurable_fst measurable_const) measurable_const

private theorem measurable_evaluationUpper {s D : Set ℝ} [Countable s] [Countable D]
    (hD : MeasurableSet D) :
    Measurable (fun p : ℝ × (ℝ → ℝ) => evaluationUpper s D p.1 p.2) := by
  refine measurable_atAtom.ite (hD.preimage measurable_fst) (Measurable.iInf fun n => ?_)
  apply Measurable.iSup
  intro d
  exact ((measurable_pi_apply (d : ℝ)).comp measurable_snd).ennreal_ofReal.ite
    (measurableSet_lt (measurable_const.dist measurable_fst) measurable_const) measurable_const

private theorem measurable_evaluationLower {s D : Set ℝ} [Countable s] [Countable D]
    (hD : MeasurableSet D) :
    Measurable (fun p : ℝ × (ℝ → ℝ) => evaluationLower s D p.1 p.2) := by
  refine measurable_atAtom.ite (hD.preimage measurable_fst) (Measurable.iSup fun n => ?_)
  apply Measurable.iInf
  intro d
  exact ((measurable_pi_apply (d : ℝ)).comp measurable_snd).ennreal_ofReal.ite
    (measurableSet_lt (measurable_const.dist measurable_fst) measurable_const) measurable_const

private theorem evaluation_sandwich {s D : Set ℝ} {f : ℝ → ℝ} (hsep : SeparableOn s f)
    (a : ℝ) :
    evaluationLower s D a f ≤ ENNReal.ofReal (f a) ∧
      ENNReal.ofReal (f a) ≤ evaluationUpper s D a f := by
  by_cases ha : a ∈ D
  · simp only [evaluationLower, evaluationUpper, ite_eq_left ha, atAtom_eq ha, le_refl, and_self]
  · simp only [evaluationLower, evaluationUpper, ite_eq_right ha, iSup_le_iff, le_iInf_iff]
    obtain ⟨b, hb, hba, hf⟩ := (separableOn_iff s f).mp hsep a
    have ht := (ENNReal.continuous_ofReal.tendsto (f a)).comp hf
    have hwin (n : ℕ) : ∀ᶠ j in atTop, dist (b j) a < radius n :=
      hba.eventually (Metric.ball_mem_nhds a (show 0 < radius n from by
        unfold radius
        positivity))
    constructor
    · intro n
      refine ge_of_tendsto ht ?_
      filter_upwards [hwin n] with j hj
      refine iInf_le_of_le (⟨b j, hb j⟩ : s) ?_
      rw [ite_eq_left hj]
      exact le_rfl
    · intro n
      refine le_of_tendsto ht ?_
      filter_upwards [hwin n] with j hj
      refine le_iSup_of_le (⟨b j, hb j⟩ : s) ?_
      rw [ite_eq_left hj]
      exact le_rfl

private theorem evaluation_eq {s D : Set ℝ} {f : ℝ → ℝ} (hsep : SeparableOn s f) {a : ℝ}
    (ha : a ∈ D ∨ ContinuousAt f a) :
    evaluationLower s D a f = ENNReal.ofReal (f a) ∧
      evaluationUpper s D a f = ENNReal.ofReal (f a) := by
  by_cases hD : a ∈ D
  · simp only [evaluationLower, evaluationUpper, ite_eq_left hD, atAtom_eq hD, and_self]
  obtain ⟨hl, hu⟩ := evaluation_sandwich (D := D) hsep a
  have hc : ContinuousAt (ENNReal.ofReal ∘ f) a :=
    ENNReal.continuous_ofReal.continuousAt.comp (ha.resolve_left hD)
  refine ⟨le_antisymm hl ?_, le_antisymm ?_ hu⟩
  · apply le_of_forall_lt_imp_le_of_dense
    intro c hca
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hc.tendsto.eventually (Ioi_mem_nhds hca))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    simp only [evaluationLower, ite_eq_right hD, windowLower]
    refine le_iSup_of_le n (le_iInf fun d => ?_)
    by_cases hd : dist (d : ℝ) a < radius n
    · rw [ite_eq_left hd]
      exact (hball (hd.trans hn)).le
    · simp [hd]
  · apply le_of_forall_gt_imp_ge_of_dense
    intro c hac
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hc.tendsto.eventually (Iio_mem_nhds hac))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    simp only [evaluationUpper, ite_eq_right hD, windowUpper]
    refine iInf_le_of_le n (iSup_le fun d => ?_)
    by_cases hd : dist (d : ℝ) a < radius n
    · rw [ite_eq_left hd]
      exact (hball (hd.trans hn)).le
    · simp [hd]

private theorem ae_mem_atoms_or_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a : Ω → ℝ) (f : ℝ → ℝ) (hD : DPath f) :
    ∀ᵐ ω ∂P, a ω ∈ {x | 0 < P {ω' | a ω' = x}} ∨ ContinuousAt f (a ω) := by
  let D : Set ℝ := {x | 0 < P {ω' | a ω' = x}}
  let bad : Set ℝ := {x | ¬ ContinuousAt f x} \ D
  have hb : bad.Countable := (countable_dPath_discontinuities hD).mono sdiff_subset
  have hnull : P (a ⁻¹' bad) = 0 := by
    rw [← biUnion_preimage_singleton, measure_biUnion_null_iff hb]
    intro x hx
    exact bot_unique (not_lt.mp hx.2)
  have hAE : ∀ᵐ ω ∂P, a ω ∉ bad := by
    rw [ae_iff]
    simpa only [not_not, preimage] using hnull
  filter_upwards [hAE] with ω hω
  by_cases h : a ω ∈ D
  · exact Or.inl h
  · exact Or.inr (not_not.mp (fun hbad => hω ⟨hbad, h⟩))

variable {Ω : Type*} [MeasurableSpace Ω]

private def badAt (S : Set ℝ) (ε x : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ d : S, dist (d : ℝ) x < radius n ∧ ε ≤ dist (f d) (f x)

private theorem measurableSet_badAt (S : Set ℝ) [Countable S] (ε x : ℝ) :
    MeasurableSet {f : ℝ → ℝ | badAt S ε x f} := by
  simp only [badAt, ofPred_forall, ofPred_exists, ofPred_and]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun d =>
    MeasurableSet.inter (MeasurableSet.const _) (measurableSet_le measurable_const
      ((measurable_pi_apply (d : ℝ)).dist (measurable_pi_apply x)))

private theorem not_badAt_of_small_oscillation {S : Set ℝ} {ε x : ℝ} {f : ℝ → ℝ}
    (h : ∀ᶠ z in 𝓝 x, dist (f z) (f x) < ε) : ¬ badAt S ε x f := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  rintro hbad
  obtain ⟨d, hd, hε⟩ := hbad n
  exact (hball (hd.trans hn)).not_ge hε

private theorem continuousAt_of_not_badAt {S : Set ℝ} {f : ℝ → ℝ} (hS : SeparableOn S f)
    (x : ℝ) (h : ∀ m : ℕ, ¬ badAt S (radius m) x f) : ContinuousAt f x := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ d : S,
      dist (d : ℝ) x < radius n → dist (f d) (f x) < radius m := by
    simpa only [badAt, not_forall, not_exists, not_and, not_le] using h m
  filter_upwards [Metric.ball_mem_nhds x (show 0 < radius n by unfold radius; positivity)]
    with y hy
  obtain ⟨a, ha, hay, hfa⟩ := (separableOn_iff S f).mp hS y
  have hd : Tendsto (fun k => dist (f (a k)) (f x)) atTop (𝓝 (dist (f y) (f x))) :=
    hfa.dist tendsto_const_nhds
  refine (le_of_tendsto hd ?_).trans_lt hm
  filter_upwards [hay.eventually ((Metric.isOpen_ball.mem_nhds hy))] with k hk
  exact (hn ⟨a k, ha k⟩ hk).le

private theorem countable_frequent_badAt (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → (ℝ → ℝ)) (hR : Measurable R)
    (S : Set ℝ) [Countable S] (hpath : ∀ᵐ ω ∂P, DPath (R ω)) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    {x | δ ≤ P {ω | badAt S ε x (R ω)}}.Countable := by
  let D := {x | δ ≤ P {ω | badAt S ε x (R ω)}}
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine isDiscrete_iff_nhdsNE.mpr fun x _ => (disjoint_principal_right.mpr ?_).eq_bot
  change ∀ᶠ y in 𝓝[≠] x, y ∉ D
  by_contra h
  have hf : ∃ᶠ y in 𝓝[≠] x, y ∈ D := by exact h
  obtain ⟨a, hlim, ha⟩ := exists_seq_forall_of_frequently hf
  let B (k : ℕ) := {ω | badAt S ε (a k) (R ω)}
  have hB (k : ℕ) : MeasurableSet (B k) := (measurableSet_badAt S ε (a k)).preimage hR
  have ht : Tendsto (fun k => P (B k)) atTop (𝓝 0) := by
    simpa only [lintegral_indicator (hB _), lintegral_const, one_mul, zero_mul,
      Measure.restrict_apply_univ] using
      (tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ => 1)
        (F := fun k => (B k).indicator fun _ => (1 : ℝ≥0∞)) (f := fun _ => 0)
        (fun k => measurable_const.indicator (hB k))
        (fun k => ae_of_all _ fun ω => by by_cases hω : ω ∈ B k <;> simp [hω])
        (by simp) (by
          filter_upwards [hpath] with ω hf
          apply tendsto_const_nhds.congr'
          filter_upwards [hlim.eventually (dPath_eventually_dist_lt hf x ε hε)] with k hk
          exact (indicator_of_notMem (not_badAt_of_small_oscillation hk) _).symm))
  exact (not_le_of_gt hδ) (ge_of_tendsto ht (Eventually.of_forall fun k => ha k))

private theorem countable_badAt_ages (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → (ℝ → ℝ)) (hR : Measurable R)
    (S : Set ℝ) [Countable S] (hd : ∀ᵐ ω ∂P, DPath (R ω)) :
    {x | ∃ m : ℕ, 0 < P {ω | badAt S (radius m) x (R ω)}}.Countable := by
  have h (m n : ℕ) := countable_frequent_badAt P R hR S hd (radius m) (by unfold radius; positivity)
    (ENNReal.ofReal (radius n)) (by unfold radius; positivity)
  refine (countable_iUnion fun m => countable_iUnion fun n => h m n).mono ?_
  rintro x ⟨m, hx⟩
  have hxreal : 0 < (P {ω | badAt S (radius m) x (R ω)}).toReal :=
    ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hxreal
  refine mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨n, ?_⟩⟩
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hn.le

/-- One measurable evaluator works at every independent age, including atoms. -/
public theorem exists_measurable_characteristic_eval (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law] (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) :
    ∃ E : ℝ × (ℝ → ℝ) → ℝ, Measurable E ∧ (∀ p, 0 ≤ E p) ∧
      ∀ (u : Address) (A : Ω → ℝ), Measurable A → IndepFun A (fun ω => χ ω u) M.law →
        ∀ᵐ ω ∂M.law, E (A ω, χ ω u) = χ ω u (A ω) := by
  have hreg := (regularCharacteristic_iff M χ).mp hχ
  obtain ⟨S, hS, _, hsep⟩ := (separable_iff χ).mp hreg.2.2.2.2.2.2.2.1
  let _ : Countable S := hS.to_subtype
  let R (ω : Ω) := χ ω []
  have hR : Measurable R := measurable_snd.comp (hreg.2.2.2.1 [])
  let P := M.law.map R
  let _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  -- The bad tests are measurable on path space. Use the D-path premise on realizations.
  let D := {x | ∃ m : ℕ, 0 < M.law {ω | badAt S (radius m) x (R ω)}}
  have hD : D.Countable := countable_badAt_ages M.law R hR S
    (hreg.2.2.2.2.2.2.1.mono fun _ h => h [])
  let _ : Countable D := hD.to_subtype
  let low (p : ℝ × (ℝ → ℝ)) := evaluationLower S D p.1 p.2
  let high (p : ℝ × (ℝ → ℝ)) := evaluationUpper S D p.1 p.2
  have hlow : Measurable low := measurable_evaluationLower hD.measurableSet
  have hhigh : Measurable high := measurable_evaluationUpper hD.measurableSet
  refine ⟨fun p => (high p).toReal, hhigh.ennreal_toReal, fun _ => ENNReal.toReal_nonneg,
    fun u A hA hi => ?_⟩
  have hm (v : Address) : Measurable (fun ω => χ ω v) :=
    measurable_snd.comp (hreg.2.2.2.1 v)
  have hsame : M.law.map (fun ω => χ ω u) = P := by
    have he := congrArg (fun Q : Measure (Reproduction × (ℝ → ℝ)) => Q.map Prod.snd)
      ((sameJointLaw_iff M χ).mp hreg.2.2.2.2.2.1 u)
    rw [Measure.map_map measurable_snd (hreg.2.2.2.1 u),
      Measure.map_map measurable_snd (hreg.2.2.2.1 [])] at he
    exact he
  let F (ω : Ω) := (A ω, χ ω u)
  let G (p : Ω × Ω) := (A p.1, R p.2)
  have hF : Measurable F := hA.prodMk (hm u)
  have hG : Measurable G := (hA.comp measurable_fst).prodMk (hR.comp measurable_snd)
  have hmap : M.law.map F = (M.law.prod M.law).map G := by
    rw [show M.law.map F = (M.law.map A).prod (M.law.map fun ω => χ ω u) from
      hi.map_prod_eq_prod_map_map hA.aemeasurable (hm u).aemeasurable,
      hsame, Measure.map_prod_map M.law M.law hA hR]
    rfl
  have hfixed (x : ℝ) : ∀ᵐ ω ∂M.law, low (x, R ω) = high (x, R ω) := by
    by_cases hx : x ∈ D
    · exact ae_of_all _ fun ω => by
        simp [low, high, evaluationLower, evaluationUpper, hx]
    have hgood (m : ℕ) : ∀ᵐ ω ∂M.law, ¬ badAt S (radius m) x (R ω) := by
      have hzero : M.law {ω | badAt S (radius m) x (R ω)} = 0 :=
        bot_unique (not_lt.mp fun h => hx ⟨m, h⟩)
      simpa only [ae_iff, not_not] using hzero
    filter_upwards [ae_all_iff.2 hgood, hsep] with ω hw hs
    obtain ⟨hl, hu⟩ := evaluation_eq (D := D) (hs []) (Or.inr
      (continuousAt_of_not_badAt (hs []) x hw))
    exact hl.trans hu.symm
  have hEq : MeasurableSet {p : ℝ × (ℝ → ℝ) | low p = high p} :=
    measurableSet_eq_fun hlow hhigh
  have hprod : ∀ᵐ p ∂M.law.prod M.law, low (G p) = high (G p) :=
    (Measure.ae_prod_iff_ae_ae (hEq.preimage hG)).2 (ae_of_all _ fun ω => hfixed (A ω))
  have h' : ∀ᵐ ω ∂M.law, low (F ω) = high (F ω) := by
    have hg := (ae_map_iff hG.aemeasurable hEq).2 hprod
    rw [← hmap] at hg
    exact (ae_map_iff hF.aemeasurable hEq).1 hg
  filter_upwards [h', hsep] with ω he hω
  obtain ⟨hl, hu⟩ := evaluation_sandwich (D := D) (hω u) (A ω)
  have hh : high (F ω) = ENNReal.ofReal (χ ω u (A ω)) :=
    le_antisymm (he ▸ hl) hu
  change (high (F ω)).toReal = _
  rw [hh, ENNReal.toReal_ofReal (hreg.1 _ _ _)]

/-- A nonnegative characteristic at a random age independent of its coordinate process has the
same extended expectation as an independent root copy, with a measurable presence flag. -/
public theorem lintegral_characteristic_at_indep_age (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law] (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) (u : Address) (A : Ω → Bool × ℝ) (hA : Measurable A)
    (hi : IndepFun A (fun ω => χ ω u) M.law) :
    (∫⁻ ω, if (A ω).1 then ENNReal.ofReal (χ ω u (A ω).2) else 0 ∂M.law) =
      ∫⁻ ω, if (A ω).1 then ENNReal.ofReal (∫ ξ, χ ξ [] (A ω).2 ∂M.law)
        else 0 ∂M.law := by
  have hreg := (regularCharacteristic_iff M χ).mp hχ
  obtain ⟨s, hs, _, hsep⟩ := (separable_iff χ).mp hreg.2.2.2.2.2.2.2.1
  let D : Set ℝ := {a | 0 < M.law {ω | (A ω).2 = a}}
  have hcount : D.Countable := Measure.countable_meas_level_set_pos hA.snd
  let _ : Countable s := hs.to_subtype
  let _ : Countable D := hcount.to_subtype
  let F := fun ω => (A ω, χ ω u)
  let G := fun p : Ω × Ω => (A p.1, χ p.2 [])
  have hm (v : Address) : Measurable (fun ω => χ ω v) :=
    measurable_snd.comp (hreg.2.2.2.1 v)
  have hF : Measurable F := hA.prodMk (hm u)
  have hG : Measurable G := (hA.comp measurable_fst).prodMk ((hm []).comp measurable_snd)
  have hsame : M.law.map (fun ω => χ ω u) = M.law.map (fun ω => χ ω []) := by
    have he := congrArg (fun P : Measure (Reproduction × (ℝ → ℝ)) => P.map Prod.snd)
      ((sameJointLaw_iff M χ).mp hreg.2.2.2.2.2.1 u)
    rw [Measure.map_map measurable_snd (hreg.2.2.2.1 u),
      Measure.map_map measurable_snd (hreg.2.2.2.1 [])] at he
    exact he
  have hmap : M.law.map F = (M.law.prod M.law).map G := by
    rw [show M.law.map F = (M.law.map A).prod (M.law.map fun ω => χ ω u) from
      hi.map_prod_eq_prod_map_map hA.aemeasurable (hm u).aemeasurable,
      hsame, Measure.map_prod_map M.law M.law hA (hm [])]
    rfl
  let low := fun p : (Bool × ℝ) × (ℝ → ℝ) =>
    if p.1.1 then evaluationLower s D p.1.2 p.2 else 0
  let high := fun p : (Bool × ℝ) × (ℝ → ℝ) =>
    if p.1.1 then evaluationUpper s D p.1.2 p.2 else 0
  have hlow : Measurable low := (measurable_evaluationLower hcount.measurableSet).comp
    (measurable_fst.snd.prodMk measurable_snd) |>.ite
      (measurableSet_eq_fun measurable_fst.fst measurable_const) measurable_const
  have hhigh : Measurable high := (measurable_evaluationUpper hcount.measurableSet).comp
    (measurable_fst.snd.prodMk measurable_snd) |>.ite
      (measurableSet_eq_fun measurable_fst.fst measurable_const) measurable_const
  let V := fun ω => if (A ω).1 then ENNReal.ofReal (χ ω u (A ω).2) else 0
  let W := fun p : Ω × Ω => if (A p.1).1 then ENNReal.ofReal (χ p.2 [] (A p.1).2) else 0
  have hW : Measurable W := ((hreg.2.2.1 []).comp
    (measurable_snd.prodMk (hA.snd.comp measurable_fst))).ennreal_ofReal.ite
      (measurableSet_eq_fun (hA.fst.comp measurable_fst) measurable_const) measurable_const
  have hsand : ∀ᵐ ω ∂M.law, low (F ω) ≤ V ω ∧ V ω ≤ high (F ω) := by
    filter_upwards [hsep] with ω hω
    by_cases h : (A ω).1 = true
    · simpa [low, high, V, F, h] using evaluation_sandwich (D := D) (hω u) (A ω).2
    · simp [low, high, V, F, h]
  have hWbounds : ∀ᵐ p ∂M.law.prod M.law, low (G p) = W p ∧ high (G p) = W p := by
    have hmeas : MeasurableSet {p : Ω × Ω | low (G p) = W p ∧ high (G p) = W p} :=
      (measurableSet_eq_fun (hlow.comp hG) hW).inter (measurableSet_eq_fun (hhigh.comp hG) hW)
    apply (Measure.ae_prod_iff_ae_ae hmeas).2
    apply (Measure.ae_ae_comm hmeas).2
    filter_upwards [hsep, hreg.2.2.2.2.2.2.1] with ξ hξ hξd
    filter_upwards [ae_mem_atoms_or_continuousAt M.law (fun ω => (A ω).2) _ (hξd [])]
      with ω hω
    by_cases h : (A ω).1 = true
    · simpa [low, high, G, W, h] using evaluation_eq (D := D) (hξ []) hω
    · simp [low, high, G, W, h]
  have he (g : (Bool × ℝ) × (ℝ → ℝ) → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ ω, g (F ω) ∂M.law) = ∫⁻ p, g (G p) ∂M.law.prod M.law := by
    rw [← lintegral_map hg hF, ← lintegral_map hg hG, hmap]
  have hv : (∫⁻ ω, V ω ∂M.law) = ∫⁻ p, W p ∂M.law.prod M.law := by
    apply le_antisymm
    · calc
        _ ≤ ∫⁻ ω, high (F ω) ∂M.law := lintegral_mono_ae (hsand.mono fun _ h => h.2)
        _ = _ := (he high hhigh).trans (lintegral_congr_ae (hWbounds.mono fun _ h => h.2))
    · calc
        _ = ∫⁻ ω, low (F ω) ∂M.law :=
          (lintegral_congr_ae (hWbounds.mono fun _ h => h.1)).symm.trans (he low hlow).symm
        _ ≤ _ := lintegral_mono_ae (hsand.mono fun _ h => h.1)
  rw [lintegral_prod W hW.aemeasurable] at hv
  refine hv.trans (lintegral_congr fun ω => ?_)
  by_cases h : (A ω).1
  · simp only [W, h, ite_true]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_rootValue M χ hχ (A ω).2)
      (Eventually.of_forall fun ξ => hreg.1 ξ [] _)).symm
  · simp [W, h]

private theorem lintegral_mul_present (M : AddressedReproduction Ω) (u : Address)
    (f : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ ω, if Present (M.tree ω) u then ENNReal.ofReal (c * f ω) else 0 ∂M.law) =
      ENNReal.ofReal c * ∫⁻ ω, if Present (M.tree ω) u then ENNReal.ofReal (f ω) else 0
        ∂M.law := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ω
  by_cases hu : Present (M.tree ω) u <;> simp [hu, ENNReal.ofReal_mul hc]

private theorem integral_discounted_characteristicSum_eq (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law] (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths)
    (hmalth : M.MalthusianOne) (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) (t : ℝ) :
    Real.exp (-t) * (∫ ω, M.characteristicSum χ t ω ∂M.law) =
      (∫⁻ ω, ∑' u : Address, if Present (M.tree ω) u then
        ENNReal.ofReal (Real.exp (-t) * ∫ ξ, χ ξ [] (t - M.birthTime ω u) ∂M.law)
      else 0 ∂M.law).toReal := by
  have hreg := (regularCharacteristic_iff M χ).mp hχ
  have hr (u : Address) : Measurable (M.reproduction u) :=
    measurable_fst.comp (hreg.2.2.2.1 u)
  have hrfield : Measurable (fun ω u => M.reproduction u ω) := Measurable.of_eval hr
  have hp (u : Address) : MeasurableSet {ω | Present (M.tree ω) u} := by
    simp_rw [M.tree_eq]
    exact ((measurableSet_present u).preimage measurable_tree).preimage hrfield
  have ha (u : Address) : Measurable (fun ω => t - M.birthTime ω u) := by
    simp_rw [M.birthTime_eq]
    exact measurable_const.sub ((measurable_position 0 u).comp hrfield)
  let mark (u : Address) (ω : Ω) : ℝ :=
    if Present (M.tree ω) u then χ ω u (t - M.birthTime ω u) else 0
  have hm (u : Address) : Measurable (mark u) :=
    ((hreg.2.2.1 u).comp (measurable_id.prodMk (ha u))).ite (hp u) measurable_const
  have hmn (ω : Ω) (u : Address) : 0 ≤ mark u ω := by
    unfold mark
    split_ifs <;> first | exact hreg.1 _ _ _ | exact le_rfl
  have heq : M.characteristicSum χ t = fun ω => ∑' u : Address, mark u ω :=
    funext fun ω => M.characteristicSum_eq χ t ω
  have hmSum : Measurable (M.characteristicSum χ t) := by
    rw [heq]
    exact Measurable.tsum hm
  have hnonneg : 0 ≤ᵐ[M.law] fun ω => Real.exp (-t) * M.characteristicSum χ t ω := by
    rw [heq]
    exact Eventually.of_forall fun ω => mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (hmn ω))
  have hreal := integral_eq_lintegral_of_nonneg_ae hnonneg (hmSum.const_mul _).aestronglyMeasurable
  rw [integral_const_mul] at hreal
  rw [hreal]
  congr 1
  have hsum : ∀ᵐ ω ∂M.law,
      ENNReal.ofReal (Real.exp (-t) * M.characteristicSum χ t ω) =
        ∑' u : Address, ENNReal.ofReal (Real.exp (-t) * mark u ω) := by
    filter_upwards [ae_finite_births_of_regular M hint hpos hmalth χ hχ] with ω hω
    have hf := finite_characteristic_support M χ t ω (hreg.2.1 ω) (hω t)
    have hs : Summable (fun u => mark u ω) := by
      apply summable_of_hasFiniteSupport
      refine hf.subset fun u hu => ?_
      by_cases h : Present (M.tree ω) u
      · exact ⟨h, by simpa [mark, h, Function.mem_support] using hu⟩
      · simp [mark, h, Function.mem_support] at hu
    rw [M.characteristicSum_eq]
    change ENNReal.ofReal (Real.exp (-t) * ∑' u, mark u ω) = _
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun u => mul_nonneg (Real.exp_nonneg _) (hmn ω u)) (hs.mul_left _)]
  rw [lintegral_congr_ae hsum, lintegral_tsum fun u =>
    ((hm u).const_mul (Real.exp (-t))).ennreal_ofReal.aemeasurable]
  let expected (x : ℝ) : ℝ := ∫ ξ, χ ξ [] x ∂M.law
  have hE : Measurable expected :=
    ((hreg.2.2.1 []).stronglyMeasurable.integral_prod_left' (μ := M.law)).measurable
  have hEf (u : Address) : Measurable (fun ω => if Present (M.tree ω) u then
      ENNReal.ofReal (Real.exp (-t) * expected (t - M.birthTime ω u)) else 0) :=
    ((hE.comp (ha u)).const_mul _).ennreal_ofReal.ite (hp u) measurable_const
  rw [lintegral_tsum fun u => (hEf u).aemeasurable]
  apply tsum_congr
  intro u
  let A (ω : Ω) : Bool × ℝ :=
    (if Present (M.tree ω) u then true else false, t - M.birthTime ω u)
  have hA : Measurable A := (measurable_const.ite (hp u) measurable_const).prodMk (ha u)
  have hAI : IndepFun A (fun ω => χ ω u) M.law :=
    (indepFun_birthData_characteristic M χ hχ u).comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd)) measurable_id
  have hidep := lintegral_characteristic_at_indep_age M χ hχ u A hA hAI
  have hmark : (∫⁻ ω, if Present (M.tree ω) u then
      ENNReal.ofReal (χ ω u (t - M.birthTime ω u)) else 0 ∂M.law) =
      ∫⁻ ω, if Present (M.tree ω) u then ENNReal.ofReal (expected (t - M.birthTime ω u))
        else 0 ∂M.law := by
    refine (lintegral_congr fun ω => ?_).trans (hidep.trans (lintegral_congr fun ω => ?_))
    all_goals by_cases h : Present (M.tree ω) u <;> simp [A, expected, h]
  simp only [mark, apply_ite (fun x => ENNReal.ofReal (Real.exp (-t) * x)), mul_zero,
    ENNReal.ofReal_zero]
  rw [lintegral_mul_present M u _ (Real.exp_nonneg _),
    lintegral_mul_present M u _ (Real.exp_nonneg _), hmark]

/-- Proposition 2.2 of Nerman: the mean discounted characteristic has the renewal limit. -/
public theorem tendsto_discounted_characteristicMean (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law] (hint : M.HasReproductionIntensity)
    (hpos : M.PositiveBirths) (hnl : M.NonLattice) (hmalth : M.MalthusianOne)
    (hmean : M.PositiveFiniteDiscountedMeanAge)
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    Tendsto (fun t : ℝ => Real.exp (-t) * ∫ ω, M.characteristicSum χ t ω ∂M.law)
      atTop (𝓝 ((∫ u, Real.exp (-u) * u ∂M.intensity)⁻¹ * M.discountedExpectation χ)) := by
  simpa only [integral_discounted_characteristicSum_eq M hint hpos hmalth χ hχ] using
    tendsto_discounted_rootMean_sum M hint hpos hnl hmalth hmean χ hχ

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
