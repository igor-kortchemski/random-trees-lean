/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimates

/-! Strict ordinary-import consumer checks for the `Lhut0` supplier. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical Topology

noncomputable section

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

#check @criticalMarkedHistory
#check @criticalMarkedSiblingWeight
#check @eventually_measure_criticalUpperSpineTime_gap_le
#check @exists_criticalMarkedOccupation_bound
#check @exists_criticalMarkedSiblingWeight_conditional_moment

example (x : ℝ) (k : ℕ) (m : CriticalMarkedField) :
    criticalMarkedHistory x k m =
      ((fun i : Fin k => criticalMarkedIncrements x m i),
        (fun i : Fin k => (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1))) := rfl

example := eventually_measure_criticalUpperSpineTime_gap_le
  (x := 0) (r := 1) (K := 0) (le_refl 0) zero_lt_one

example := eventually_measure_criticalUpperSpineTime_gap_le
  (x := 0) (r := 1) (K := 1) (le_refl 0) zero_lt_one

example := exists_criticalMarkedOccupation_bound (x := 0) (κ := 1)
  (le_refl 0) zero_lt_one

private theorem lhutStep_upperTail {r : ℝ} (hr : 0 ≤ r) :
    criticalBinaryStepLaw (Set.Ioi r) =
      ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt) * r) / 2) := by
  let lam := sharedShiftCriticalRate 2
  let a := (1 + lam) / 2
  let c := lam * (2 : ℝ) / (1 + lam)
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (by norm_num)
  have ha : 0 < a := by dsimp [a]; positivity
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate
      (offspringMean (Measure.dirac (2 : ℕ))))) :=
    isProbabilityMeasure_expMeasure (by simpa [offspringMean] using hlam)
  have hraw := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac (2 : ℕ))
    (by simp [offspringMean])
  have hlaw0 : criticalBinaryStepLaw = volume.withDensity
      (fun u => ENNReal.ofReal (c * Real.exp (-(1 + lam) * |u| / 2))) := by
    simpa [criticalBinaryStepLaw, sharedShiftCriticalBinaryLaw, offspringMean, lam, c] using hraw
  have hlaw : criticalBinaryStepLaw = volume.withDensity
      (fun u => ENNReal.ofReal (c * Real.exp (-a * |u|))) := by
    rw [hlaw0]
    congr 1
    funext u
    congr 3
    dsimp [a]
    ring
  rw [hlaw, withDensity_apply _ measurableSet_Ioi]
  have hrestrict : (∫⁻ u in Set.Ioi r,
      ENNReal.ofReal (c * Real.exp (-a * |u|)) ∂volume) =
      ∫⁻ u in Set.Ioi r, ENNReal.ofReal (c * Real.exp (-a * u)) ∂volume := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change ENNReal.ofReal (c * Real.exp (-a * |u|)) =
      ENNReal.ofReal (c * Real.exp (-a * u))
    rw [abs_of_pos (lt_of_le_of_lt hr hu)]
  rw [hrestrict]
  have hint : IntegrableOn (fun u : ℝ => c * Real.exp ((-a) * u))
      (Set.Ioi r) volume := by
    apply Integrable.const_mul
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) r
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · have heq : (∫ u in Set.Ioi r, c * Real.exp ((-a) * u) ∂volume) =
        c * Real.exp (-a * r) / a := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
      ring
    rw [heq]
    congr 1
    have ha_eq : a = 1 - criticalBinaryTilt := by
      change a = 1 - sharedShiftCriticalTilt 2
      rw [sharedShiftCriticalTilt_eq]
      dsimp [a, lam]
      ring
    rw [← ha_eq]
    have hc_eq : c = a / 2 := by
      dsimp [c, a, lam]
      have hcrit : (1 + sharedShiftCriticalRate 2) ^ 2 =
          8 * sharedShiftCriticalRate 2 := by
        unfold sharedShiftCriticalRate
        norm_num
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      nlinarith
    rw [hc_eq]
    field_simp [ha.ne']
  · exact ae_of_all _ fun u => by positivity

/-- The actual doubled survival probability at radius one and horizon one. -/
private theorem lhutRestart_one_doubled :
    letI : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
    2 * (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
      {ξ | ∀ n ≤ 1, walkPositions 0 ξ n ≤ 1} =
        ENNReal.ofReal (2 - Real.exp (-(1 - criticalBinaryTilt))) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw
  let S : Set (ℕ → ℝ) := {ξ | ∀ n ≤ 1, walkPositions 0 ξ n ≤ 1}
  let T : Set (ℕ → ℝ) := {ξ | 1 < walkPositions 0 ξ 1}
  have hset : S = {ξ | walkPositions 0 ξ 1 ≤ 1} := by
    ext ξ
    simp only [S, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h 1 le_rfl
    · intro h n hn
      interval_cases n
      · simp
      · exact h
  have hmap : P.map (fun ξ => walkPositions 0 ξ 1) = criticalBinaryStepLaw := by
    have he : (fun ξ : ℕ → ℝ => walkPositions 0 ξ 1) = fun ξ => ξ 0 := by
      funext ξ
      simp
    rw [he]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => criticalBinaryStepLaw) 0
  have htail : P T = ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt)) / 2) := by
    rw [show T = (fun ξ => walkPositions 0 ξ 1) ⁻¹' Set.Ioi 1 from rfl,
      ← Measure.map_apply (measurable_walkPositions 0 1) measurableSet_Ioi, hmap]
    simpa using lhutStep_upperTail zero_le_one
  have hcompl : T = Sᶜ := by
    rw [hset]
    ext ξ
    simp [T, not_le]
  have hadd : P S + ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt)) / 2) = 1 := by
    rw [← htail, hcompl, measure_compl (hset ▸
      measurableSet_le (measurable_walkPositions 0 1) measurable_const) (measure_ne_top P S),
      measure_univ]
    exact add_tsub_cancel_of_le ((measure_mono (Set.subset_univ S)).trans_eq measure_univ)
  change 2 * P S = _
  rw [ENNReal.ofReal_sub 2 (Real.exp_nonneg _)]
  apply ENNReal.eq_sub_of_add_eq (by finiteness)
  calc
    2 * P S + ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt))) =
        2 * (P S + ENNReal.ofReal (Real.exp (-(1 - criticalBinaryTilt)) / 2)) := by
      rw [mul_add]
      congr 1
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp only [ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    _ = ENNReal.ofReal 2 := by
      rw [hadd, mul_one]
      exact (ENNReal.ofReal_ofNat 2).symm

example :
    letI : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
    ∀ᶠ L : ℝ in atTop,
      criticalPositiveMarkedFieldLaw 0
        {m | criticalUpperSpineTime (L - 1) 0 m + 1 < criticalUpperSpineTime L 0 m} ≤
      ENNReal.ofReal (2 - Real.exp (-(1 - criticalBinaryTilt))) := by
  rw [← lhutRestart_one_doubled]
  exact eventually_measure_criticalUpperSpineTime_gap_le
    (x := 0) (r := 1) (K := 1) (le_refl 0) zero_lt_one

example : 1 < 2 - Real.exp (-(1 - criticalBinaryTilt)) := by
  have ht : criticalBinaryTilt < 1 := sharedShiftCriticalTilt_lt_one (by norm_num)
  have he : Real.exp (-(1 - criticalBinaryTilt)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  linarith

example : 0 < criticalBinaryTilt ^ 2 :=
  sq_pos_of_pos (sharedShiftCriticalTilt_pos (by norm_num))

/-- A proper, nonempty measurable increment event used by the depth-one moment fixture. -/
private def lhutDepthOneEvent : Set ((Fin 1 → ℝ) × (Fin 1 → Reproduction × ℕ)) :=
  {h | h.1 0 ∈ Set.Ioo 0 1}

example : MeasurableSet lhutDepthOneEvent := by
  exact measurableSet_Ioo.preimage ((measurable_pi_apply 0).comp measurable_fst)

example : lhutDepthOneEvent.Nonempty := by
  let h : (Fin 1 → ℝ) × (Fin 1 → Reproduction × ℕ) :=
    ((fun _ => (1 / 2 : ℝ)), (fun _ => ((0, fun _ => 0), 0)))
  refine ⟨h, ?_⟩
  norm_num [lhutDepthOneEvent, h]

example : lhutDepthOneEvent ≠ Set.univ := by
  let h : (Fin 1 → ℝ) × (Fin 1 → Reproduction × ℕ) :=
    ((fun _ => (2 : ℝ)), (fun _ => ((0, fun _ => 0), 0)))
  intro heq
  have hh : h ∈ lhutDepthOneEvent := by rw [heq]; exact Set.mem_univ h
  norm_num [lhutDepthOneEvent, h] at hh

private def lhutRootLitter (P : ℝ → Prop) : Set Reproduction :=
  {r | r.1 = 2 ∧ P (r.2 0) ∧ P (r.2 1)}

private theorem lhutRootLitter_measurable (P : ℝ → Prop)
    (hP : MeasurableSet {z | P z}) : MeasurableSet (lhutRootLitter P) :=
  ((measurableSet_singleton 2).preimage measurable_fst).inter
    ((hP.preimage ((measurable_pi_apply 0).comp measurable_snd)).inter
      (hP.preimage ((measurable_pi_apply 1).comp measurable_snd)))

private theorem lhutExp_interval_pos (r a b : ℝ) (hr : 0 < r) (ha : 0 ≤ a)
    (hab : a < b) : 0 < expMeasure r (Set.Ioc a b) := by
  have hpdf : Measurable (gammaPDF 1 r) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 r)
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioc, setLIntegral_pos_iff hpdf]
  have hsub : Set.Ioc a b ⊆ Function.support (gammaPDF 1 r) ∩ Set.Ioc a b := by
    intro t ht
    have ht0 : 0 < t := ha.trans_lt ht.1
    refine ⟨?_, ht⟩
    rw [Function.mem_support, gammaPDF, ENNReal.ofReal_ne_zero_iff]
    simp [gammaPDFReal, ht0.le, Real.Gamma_one, hr, Real.exp_pos]
  exact (by simpa [Real.volume_Ioc, ENNReal.ofReal_pos] using sub_pos.mpr hab :
    0 < volume (Set.Ioc a b)).trans_le (measure_mono hsub)

private theorem lhutRootLitter_positive (P : ℝ → Prop)
    (hP : MeasurableSet {z | P z}) (a b c d : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (hcd : c < d)
    (hbox : ∀ e ∈ Set.Ioc a b, ∀ y ∈ Set.Ioc c d, P (e - y)) :
    0 < sharedShiftCriticalBinaryLaw (lhutRootLitter P) := by
  let rate := sharedShiftCriticalRate 2
  have hr : 0 < rate := sharedShiftCriticalRate_pos (by norm_num)
  let _ := isProbabilityMeasure_expMeasure hr
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let μ := (Measure.dirac (2 : ℕ)).prod (expMeasure 1)
  let ν := Measure.infinitePi fun _ : ℕ => expMeasure rate
  let f (q : (ℕ × ℝ) × (ℕ → ℝ)) : Reproduction := (q.1.1, fun i => q.1.2 - q.2 i)
  have hf : Measurable f := by fun_prop
  change 0 < (μ.prod ν).map f (lhutRootLitter P)
  rw [Measure.map_apply hf (lhutRootLitter_measurable P hP)]
  let F : Finset ℕ := {0, 1}
  let B : Set (ℕ → ℝ) := Set.pi (F : Set ℕ) (fun _ => Set.Ioc c d)
  have hsub : ({2} ×ˢ Set.Ioc a b) ×ˢ B ⊆ f ⁻¹' lhutRootLitter P := by
    rintro ⟨⟨k, e⟩, y⟩ ⟨⟨hk, he⟩, hy⟩
    exact ⟨hk, hbox e he (y 0) (hy 0 (by simp [F])), hbox e he (y 1) (hy 1 (by simp [F]))⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply_of_mem (by simp), one_mul]
  unfold ν B
  rw [Measure.infinitePi_pi (fun _ : ℕ => expMeasure rate) (fun _ _ => measurableSet_Ioc)]
  simp only [F, Finset.prod_insert (by decide : (0 : ℕ) ∉ {1}), Finset.prod_singleton]
  exact ENNReal.mul_pos (lhutExp_interval_pos _ _ _ zero_lt_one ha hab).ne'
    (ENNReal.mul_pos (lhutExp_interval_pos _ _ _ hr hc hcd).ne'
      (lhutExp_interval_pos _ _ _ hr hc hcd).ne').ne'

private def lhutRootEvent (P : ℝ → Prop) : Set ReproductionField :=
  (fun ω => ω []) ⁻¹' lhutRootLitter P

private theorem lhutRootEvent_generation (P : ℝ → Prop) (hP : MeasurableSet {z | P z}) :
    MeasurableSet[criticalGenerationMeasurableSpace 1] (lhutRootEvent P) := by
  let B : Set CriticalObservedReproduction := Sum.inl '' lhutRootLitter P
  have hB : MeasurableSet B := (lhutRootLitter_measurable P hP).inl_image
  refine ⟨(fun o : Address → CriticalObservedReproduction => o []) ⁻¹' B,
    measurable_pi_apply [] hB, ?_⟩
  ext ω
  change criticalGenerationRestriction 1 ω [] ∈ B ↔ ω [] ∈ lhutRootLitter P
  simp only [criticalGenerationRestriction, List.length_nil, Nat.zero_lt_succ, and_true,
    present_nil, ite_true, B, Set.mem_image, Sum.inl.injEq, exists_eq_right]
  by_cases h : (ω []).1 = 2
  · simp [lhutRootLitter, restrictActive_count, restrictActive_displacement, h]
  · simp [lhutRootLitter, restrictActive_count, h]

private theorem lhutRootEvent_mass (P : ℝ → Prop) (hP : MeasurableSet {z | P z}) :
    fieldLaw sharedShiftCriticalBinaryLaw (lhutRootEvent P) =
      sharedShiftCriticalBinaryLaw (lhutRootLitter P) := by
  rw [lhutRootEvent, ← Measure.map_apply (measurable_pi_apply [])
    (lhutRootLitter_measurable P hP), fieldLaw_map_root]

private theorem lhutDepthOne_spine_mass {u : Address} (hu : u = [1]) :
    0 < criticalPositiveMarkedFieldLaw 0 {m |
      m.1 ∈ lhutRootEvent (fun z => z ∈ Set.Ioo 0 1) ∧ criticalSpineAddress m.2 1 = u} := by
  subst u
  let P : ℝ → Prop := fun z => z ∈ Set.Ioo 0 1
  let A := lhutRootEvent P
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  have hP : MeasurableSet {z | P z} := measurableSet_Ioo
  have hA : MeasurableSet[criticalGenerationMeasurableSpace 1] A := lhutRootEvent_generation P hP
  have hAmeas : MeasurableSet A := (lhutRootLitter_measurable P hP).preimage
    (measurable_pi_apply [])
  have hG : 0 < μ A := by
    rw [lhutRootEvent_mass P hP]
    refine lhutRootLitter_positive P hP 1 (9 / 8) (1 / 2) (5 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    intro e he y hy
    dsimp only [P]
    constructor <;> linarith [he.1, he.2, hy.1, hy.2]
  have hpresent (ω : ReproductionField) (hω : ω ∈ A) : Present (tree ω) [1] := by
    have hc : (ω []).1 = 2 := hω.1
    simp [present_cons, degree_tree, hc]
  have hsurvives (ω : ReproductionField) (hω : ω ∈ A) : SurvivesAt 0 ω [1] := by
    rintro ⟨i, hi⟩
    norm_num at hi
    interval_cases i
    · simp
    · have h : (ω []).2 0 ∈ Set.Ioo 0 1 := hω.2.1
      simpa [position_cons] using h.1.le
  have hnonneg (ω : ReproductionField) (hω : ω ∈ A) : 0 ≤ position 0 ω [1] := by
    have h : (ω []).2 0 ∈ Set.Ioo 0 1 := hω.2.1
    simpa [position_cons] using h.1.le
  let w : ReproductionField → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (criticalPositiveVertexWeight 0 ω [1])
  let F : ReproductionField → ℝ≥0∞ := fun ω => ENNReal.ofReal
    ((1 + (1 + sharedShiftCriticalRate 2) * position 0 ω [1] / 2) *
      Real.exp (sharedShiftCriticalTilt 2 * position 0 ω [1]))
  have hF : Measurable F := by
    have hp := measurable_position 0 [1]
    dsimp only [F]
    fun_prop (disch := assumption)
  have hwF : w =ᵐ[μ.restrict A] F := by
    filter_upwards [ae_restrict_mem hAmeas] with ω hω
    simp only [w, F, criticalPositiveVertexWeight, hpresent ω hω, hsurvives ω hω,
      and_self, ite_true]
    rw [criticalHighBarrierStartWeight_eq (hnonneg ω hω)]
  have hw : AEMeasurable w (μ.restrict A) := hF.aemeasurable.congr hwF.symm
  have hwpos (ω : ReproductionField) (hω : ω ∈ A) : 0 < w ω := by
    simp only [w, criticalPositiveVertexWeight, hpresent ω hω, hsurvives ω hω,
      and_self, ite_true]
    exact ENNReal.ofReal_pos.mpr (criticalHighBarrierStartWeight_pos (hnonneg ω hω))
  have hint : 0 < ∫⁻ ω in A, w ω ∂μ := by
    refine pos_iff_ne_zero.mpr fun hz => ?_
    have hnull := (setLIntegral_eq_zero_iff' hAmeas hw).mp hz
    have hempty : ∀ᵐ ω ∂μ, ω ∉ A := by
      filter_upwards [hnull] with ω hω
      exact fun hmem => (hwpos ω hmem).ne' (hω hmem)
    exact hG.ne' (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hempty)
  rw [criticalPositiveMarkedFieldLaw_generation_spine_selection (le_refl 0) 1 [1] A hA]
  simp only [List.length_singleton, ite_true, criticalHighBarrierStartWeight_zero,
    ENNReal.ofReal_one, inv_one, one_mul]
  exact hint

/-- The proper nonempty depth-one event has positive mass, not merely a named witness. -/
example : 0 < criticalPositiveMarkedFieldLaw 0 (criticalMarkedHistory 0 1 ⁻¹'
    lhutDepthOneEvent) := by
  have hpos := lhutDepthOne_spine_mass (u := [1]) rfl
  refine hpos.trans_le (measure_mono fun m hm => ?_)
  have hd : m.2 0 = 1 := by simpa [criticalSpineAddress] using hm.2
  change criticalMarkedPosition 0 m 1 - criticalMarkedPosition 0 m 0 ∈ Set.Ioo 0 1
  have hroot : (m.1 []).2 0 ∈ Set.Ioo 0 1 := hm.1.2.1
  simpa [criticalMarkedPosition, criticalSpineAddress, position_cons, hd] using hroot

example :
    ∃ δ : ℝ, ∃ C : ℝ≥0∞, 0 < δ ∧ C < ∞ ∧
      (∫⁻ m in criticalMarkedHistory 0 1 ⁻¹' lhutDepthOneEvent,
        criticalMarkedSiblingWeight m 1 ^ δ ∂criticalPositiveMarkedFieldLaw 0) ≤
      C * criticalPositiveMarkedFieldLaw 0 (criticalMarkedHistory 0 1 ⁻¹'
        lhutDepthOneEvent) := by
  obtain ⟨δ, C, hδ, hC, hmoment, _⟩ := exists_criticalMarkedSiblingWeight_conditional_moment
  have hA : MeasurableSet lhutDepthOneEvent := by
    exact measurableSet_Ioo.preimage ((measurable_pi_apply 0).comp measurable_fst)
  exact ⟨δ, C, hδ, hC, hmoment (x := 0) (le_refl 0) 1 lhutDepthOneEvent hA⟩

private def lhutFlatField : ReproductionField := fun _ => (2, fun _ => 0)

private def lhutFlatLevel : ℝ := 2 * Real.log 2 / criticalBinaryTilt

private def lhutFlatMarked (d : ℕ) : CriticalMarkedField := (lhutFlatField, fun _ => d)

private theorem lhutFlat_position (v : Address) : position 0 lhutFlatField v = 0 := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [position_cons]
    simp only [lhutFlatField, zero_add]
    rw [show subfield lhutFlatField i = lhutFlatField from rfl]
    exact ih

private theorem lhutFlat_threshold (v : Address) : Real.exp (criticalBinaryTilt *
    (lhutFlatLevel - position 0 lhutFlatField v) / 2) = 2 := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  rw [lhutFlat_position]
  rw [show criticalBinaryTilt * (lhutFlatLevel - 0) / 2 = Real.log 2 by
    dsimp [lhutFlatLevel]
    field_simp [hρ.ne']
    ring]
  exact Real.exp_log (by norm_num)

private theorem lhutFlat_good_step (d : ℕ) (v : Address) (hd : d = 1 ∨ d = 2) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (lhutFlatField v).1 => (i : ℕ) + 1 ≠ d),
      (1 + Real.exp (criticalBinaryTilt * active (lhutFlatField v) i))) ≤
    Real.exp (criticalBinaryTilt * (lhutFlatLevel - position 0 lhutFlatField v) / 2) := by
  rw [lhutFlat_threshold]
  rcases hd with rfl | rfl
  · change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 1),
      (1 + Real.exp (criticalBinaryTilt * 0))) ≤ 2
    rw [show Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 1) = {1} by decide]
    norm_num
  · change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 2),
      (1 + Real.exp (criticalBinaryTilt * 0))) ≤ 2
    rw [show Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 2) = {0} by decide]
    norm_num

private theorem lhutFlat_good : ∀ d : ℕ, d = 1 ∨ d = 2 →
    GoodSiblingPath criticalBinaryTilt lhutFlatLevel 0 lhutFlatField [d, d] := by
  intro d hd k
  fin_cases k
  · exact lhutFlat_good_step d [] hd
  · exact lhutFlat_good_step d [d] hd

private theorem lhutFlat_present (d : ℕ) (hd : d = 1 ∨ d = 2) :
    Present (tree lhutFlatField) [d] ∧ Present (tree lhutFlatField) [d, d] := by
  have hvalid : 1 ≤ d ∧ d ≤ (lhutFlatField []).1 := by
    rcases hd with rfl | rfl <;> norm_num [lhutFlatField]
  have hchild := child_tree_eq lhutFlatField hvalid
  rw [show subfield lhutFlatField d = lhutFlatField from rfl] at hchild
  rcases hd with rfl | rfl <;>
    simp [present_cons, degree_tree, hchild, lhutFlatField]

private theorem lhutFlat_fourth (d : ℕ) (hd : d = 1 ∨ d = 2) :
    let m := lhutFlatMarked d
    let u := criticalSpineAddress m.2 1
    let s := Finset.univ.filter (fun i : Fin (m.1 u).1 => (i : ℕ) + 1 ≠ m.2 1)
    Present (tree m.1) [d] ∧ Present (tree m.1) [d, d] ∧
      GoodSiblingPath criticalBinaryTilt lhutFlatLevel 0 m.1 [d, d] ∧
      (∑ i ∈ s, ENNReal.ofReal (Real.exp (criticalBinaryTilt * active (m.1 u) i))) ≤
        criticalMarkedSiblingWeight m 1 ∧
      (if (∑ i ∈ s, (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))) >
          Real.exp (criticalBinaryTilt *
            (lhutFlatLevel - criticalMarkedPosition 0 m 1) / 2) then 1 else 0) = 0 ∧
      (if (∑ i ∈ s, (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))) >
          Real.exp (criticalBinaryTilt *
            (lhutFlatLevel - criticalMarkedPosition 0 m 1) / 2) then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
          (criticalMarkedPosition 0 m 1 - lhutFlatLevel))) *
            criticalMarkedSiblingWeight m 1 := by
  dsimp only
  obtain ⟨δ, C, hδ, hC, hmoment, hdom⟩ :=
    exists_criticalMarkedSiblingWeight_conditional_moment
  clear δ C hδ hC hmoment
  have hgood := lhutFlat_good d hd
  have hnot : ¬ (∑ i ∈ Finset.univ.filter (fun i : Fin ((lhutFlatMarked d).1
      (criticalSpineAddress (lhutFlatMarked d).2 1)).1 =>
      (i : ℕ) + 1 ≠ (lhutFlatMarked d).2 1),
      (1 + Real.exp (criticalBinaryTilt * active ((lhutFlatMarked d).1
        (criticalSpineAddress (lhutFlatMarked d).2 1)) i))) >
      Real.exp (criticalBinaryTilt * (lhutFlatLevel -
        criticalMarkedPosition 0 (lhutFlatMarked d) 1) / 2) := by
    simp only [lhutFlatMarked, criticalSpineAddress, criticalMarkedPosition,
      List.nil_append, lhutFlat_threshold]
    rcases hd with rfl | rfl <;> norm_num [lhutFlatField, active] <;> decide
  have hb := hdom lhutFlatLevel 0 (lhutFlatMarked d) 1
  exact ⟨(lhutFlat_present d hd).1, (lhutFlat_present d hd).2, hgood,
    hb.1, ite_eq_right hnot, hb.2⟩

example := lhutFlat_fourth 1 (Or.inl rfl)
example := lhutFlat_fourth 2 (Or.inr rfl)

private def lhutFailureField : ReproductionField := fun v =>
  if v = [1] then (2, fun i => if i = 0 then 0 else Real.log 100 / criticalBinaryTilt)
  else (2, fun _ => 0)

private def lhutFailureMarked : CriticalMarkedField := (lhutFailureField, fun _ => 1)

private theorem lhutFailure_sibling_exp :
    Real.exp (criticalBinaryTilt * (Real.log 100 / criticalBinaryTilt)) = 100 := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hρ.ne', Real.exp_log (by norm_num)]

private theorem lhutFailure_position : position 0 lhutFailureField [1] = 0 := by
  norm_num [position_cons, lhutFailureField]

private theorem lhutFailure_strict :
    Real.exp (criticalBinaryTilt * (20 - position 0 lhutFailureField [1]) / 2) <
      1 + Real.exp (criticalBinaryTilt * (Real.log 100 / criticalBinaryTilt)) := by
  rw [lhutFailure_sibling_exp]
  rw [lhutFailure_position]
  have hρlt : criticalBinaryTilt < 5 / 12 := by
    change sharedShiftCriticalTilt 2 < 5 / 12
    unfold sharedShiftCriticalTilt
    norm_num
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), Real.sqrt_nonneg 2]
  have he1 : Real.exp 1 < 3 := by
    have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have he4 : Real.exp 4 < 81 := by
    rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
    calc
      (Real.exp 1) ^ 4 < 3 ^ 4 := by gcongr
      _ = 81 := by norm_num
  have hefrac : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := (1 / 6 : ℝ))
      (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hebig : Real.exp (25 / 6 : ℝ) < 100 := by
    rw [show (25 / 6 : ℝ) = 4 + 1 / 6 by norm_num, Real.exp_add]
    calc
      Real.exp 4 * Real.exp (1 / 6 : ℝ) < 81 * Real.exp (1 / 6 : ℝ) :=
        mul_lt_mul_of_pos_right he4 (Real.exp_pos _)
      _ ≤ 81 * (6 / 5 : ℝ) := mul_le_mul_of_nonneg_left hefrac (by norm_num)
      _ < 100 := by norm_num
  calc
    Real.exp (criticalBinaryTilt * (20 - 0) / 2) ≤ Real.exp (25 / 6 : ℝ) := by
      rw [Real.exp_le_exp]
      nlinarith
    _ < 1 + 100 := by linarith [hebig]

private theorem lhutFailure_bad :
    ¬ GoodSiblingPath criticalBinaryTilt 20 0 lhutFailureField [1, 1] := by
  intro hgood
  have h := hgood 1
  change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 1),
    (1 + Real.exp (criticalBinaryTilt * active (lhutFailureField [1]) i))) ≤
      Real.exp (criticalBinaryTilt * (20 - position 0 lhutFailureField [1]) / 2) at h
  rw [show Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 1) = {1} by decide] at h
  norm_num [lhutFailureField, active, position_cons] at h
  exact (not_le_of_gt (by
    simpa only [lhutFailure_position, sub_zero] using lhutFailure_strict)) h

/-- The large sibling at depth one fails strictly on the next edge. The amended fourth
conjunct supplies the bound, with exact right side approximately `4.71367`. -/
example : ¬ GoodSiblingPath criticalBinaryTilt 20 0 lhutFailureField [1, 1] ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin ((lhutFailureMarked).1
        (criticalSpineAddress (lhutFailureMarked).2 1)).1 =>
        (i : ℕ) + 1 ≠ (lhutFailureMarked).2 1),
      ENNReal.ofReal (Real.exp (criticalBinaryTilt * active ((lhutFailureMarked).1
        (criticalSpineAddress (lhutFailureMarked).2 1)) i))) ≤
      criticalMarkedSiblingWeight lhutFailureMarked 1 ∧
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
      (criticalMarkedPosition 0 lhutFailureMarked 1 - 20))) *
        criticalMarkedSiblingWeight lhutFailureMarked 1 := by
  obtain ⟨δ, C, hδ, hC, hmoment, hdom⟩ :=
    exists_criticalMarkedSiblingWeight_conditional_moment
  clear δ C hδ hC hmoment
  have hboth := hdom 20 0 lhutFailureMarked 1
  refine ⟨lhutFailure_bad, ?_, ?_⟩
  · exact hboth.1
  have hb := hboth.2
  have hstrict : (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 1),
      (1 + Real.exp (criticalBinaryTilt * active (lhutFailureField [1]) i))) >
      Real.exp (criticalBinaryTilt * (20 - position 0 lhutFailureField [1]) / 2) := by
    rw [show Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 1) = {1} by decide]
    norm_num [lhutFailureField, active, position_cons]
    simpa only [lhutFailure_position, sub_zero] using lhutFailure_strict
  change (if (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 1),
      (1 + Real.exp (criticalBinaryTilt * active (lhutFailureField [1]) i))) >
      Real.exp (criticalBinaryTilt * (20 - position 0 lhutFailureField [1]) / 2) then 1
    else 0) ≤ _ at hb
  simp only [hstrict, ite_true] at hb
  exact hb

private theorem measurable_fixtureMarkedPath :
    Measurable (fun m : CriticalMarkedField => criticalMarkedPosition 0 m) := by
  let : MeasurableSpace Address := ⊤
  let : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩
  have haddr (n : ℕ) : Measurable (fun d : ℕ → ℕ => criticalSpineAddress d n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have happend : Measurable (fun p : Address × ℕ => p.1 ++ [p.2]) :=
        measurable_of_countable _
      exact happend.comp (ih.prodMk (measurable_pi_apply n))
  have hpos : Measurable (fun p : ReproductionField × Address => position 0 p.1 p.2) :=
    measurable_from_prod_countable_left fun u => measurable_position 0 u
  exact Measurable.of_eval fun n =>
    hpos.comp (measurable_fst.prodMk ((haddr n).comp measurable_snd))

example :
    letI : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
    ∀ᶠ K : ℕ in atTop,
      2 * (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
        {ξ | ∀ n ≤ K, walkPositions 0 ξ n ≤ 1} < 1 ∧
      ∀ᶠ L : ℝ in atTop,
        criticalPositiveMarkedFieldLaw 0
          {m | criticalUpperSpineTime (L - 1) 0 m + K < criticalUpperSpineTime L 0 m} ≤
        2 * (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
          {ξ | ∀ n ≤ K, walkPositions 0 ξ n ≤ 1} := by
  let := criticalBinaryStepLaw_probability
  let P := Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw
  let A := fun K : ℕ => {ξ : ℕ → ℝ | ∀ n ≤ K, walkPositions 0 ξ n ≤ 1}
  have hA (K : ℕ) : MeasurableSet (A K) := by
    unfold A
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_walkPositions 0 n) measurable_const
  have hM : MeasurableSet {v : ℕ → ℝ | ∃ n : ℕ, 1 < v n} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (measurable_pi_apply n)
  have hcross : ∀ᵐ ξ ∂P, ∃ n : ℕ, 1 < walkPositions 0 ξ n := by
    have h := (ae_map_iff measurable_fixtureMarkedPath.aemeasurable hM).mpr
      (ae_criticalMarkedTiltedFieldLaw_crossing (x := 0) (L := 1) zero_le_one)
    rw [criticalMarkedTiltedFieldLaw_map_markedPosition] at h
    exact (ae_map_iff (Measurable.of_eval fun n =>
      measurable_walkPositions 0 n).aemeasurable hM).mp h
  have hzero : P (⋂ K, A K) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hcross] with ξ ⟨n, hn⟩ hmem
    exact (not_lt_of_ge ((Set.mem_iInter.mp hmem n) n le_rfl)) hn
  have hlim : Tendsto (fun K => P (A K)) atTop (𝓝 0) := by
    rw [← hzero]
    exact tendsto_measure_iInter_atTop (fun K => (hA K).nullMeasurableSet)
      (fun _ _ hnm _ hξ n hn => hξ n (hn.trans hnm)) ⟨0, measure_ne_top _ _⟩
  have hlim' := ENNReal.Tendsto.const_mul hlim (a := 2) (Or.inr (by norm_num))
  rw [mul_zero] at hlim'
  filter_upwards [hlim'.eventually_lt_const (show (0 : ℝ≥0∞) < 1 from zero_lt_one)]
    with K hK
  exact ⟨hK, eventually_measure_criticalUpperSpineTime_gap_le
    (x := 0) (r := 1) (le_refl 0) zero_lt_one K⟩


end BGW.BranchingRandomWalk
