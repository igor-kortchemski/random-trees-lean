/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/ module
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChange
/-!
# Narrow test for critical binary spinal changes
Fixtures for generation and upper-line observations, spine selection and off-spine extraction.
-/ noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace BGW.BranchingRandomWalk
open BGW BGW.Probability BGW.LocallyFinite
private local instance acceptanceNarrowAddressSpace : MeasurableSpace Address := ⊤
private local instance acceptanceNarrowAddressSingleton :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩
private theorem acceptance_upper_time_eq (m : CriticalMarkedField) (t : ℕ)
    (hhit : 1 < criticalMarkedPosition 0 m t)
    (hbefore : ∀ n < t, ¬ 1 < criticalMarkedPosition 0 m n) :
    criticalUpperSpineTime 1 0 m = t := by
  let E : Set ℕ := {n | 1 < criticalMarkedPosition 0 m n}
  have ht : t ∈ E := hhit
  change sInf E = t
  exact le_antisymm (Nat.sInf_le ht) (le_of_not_gt fun hlt => hbefore _ hlt (Nat.sInf_mem ⟨t, ht⟩))
private theorem acceptance_extract_depthTwo (ω : ReproductionField)
    (ht : criticalUpperSpineTime 1 0 (ω, fun _ => 1) = 2) (hc : (ω [1]).1 = 2)
    (u : Address) :
    criticalOffSpineFields 1 0 (ω, fun _ => 1) (1, 2) u = ω ([1, 2] ++ u) := by
  have hs : criticalOffSpineSibling (criticalStoppedSpineData 1 0 (ω, fun _ => 1)) (1, 2) := by
    norm_num [criticalOffSpineSibling, criticalStoppedSpineData, criticalSpineAddress,
      ht, restrictActive_count, hc]
  rw [criticalOffSpineFields, ite_eq_left hs, criticalDescendantField_apply]
  rfl
/-- Private depth-two test fixture for off-spine descendant extraction. -/
private theorem acceptance_depthTwo_offSpine_extraction :
    let ω : ReproductionField := fun u =>
      if u = [] then (2, fun j => if j = 0 then (1 / 2 : ℝ) else 0)
      else if u = [1] then (2, fun j => if j = 0 then (1 : ℝ) else 0)
      else if u = [2, 1] then (2, fun _ => (1 : ℝ))
      else (2, fun _ => (0 : ℝ))
    let m : CriticalMarkedField := (ω, fun _ => 1)
    let fields := criticalOffSpineFields 1 0 m
    criticalUpperSpineTime 1 0 m = 2 ∧ criticalMarkedPosition 0 m 0 = 0 ∧
      criticalMarkedPosition 0 m 1 = 1 / 2 ∧ criticalMarkedPosition 0 m 2 = 3 / 2 ∧
      ω [1, 2] ≠ ω [2, 1] ∧ ∀ u : Address, fields (1, 2) u = ω ([1, 2] ++ u) := by
  let ω : ReproductionField := fun u =>
    if u = [] then (2, fun j => if j = 0 then (1 / 2 : ℝ) else 0)
    else if u = [1] then (2, fun j => if j = 0 then (1 : ℝ) else 0)
    else if u = [2, 1] then (2, fun _ => (1 : ℝ)) else (2, fun _ => (0 : ℝ))
  let m : CriticalMarkedField := (ω, fun _ => 1)
  change criticalUpperSpineTime 1 0 m = 2 ∧ criticalMarkedPosition 0 m 0 = 0 ∧
    criticalMarkedPosition 0 m 1 = 1 / 2 ∧ criticalMarkedPosition 0 m 2 = 3 / 2 ∧
    ω [1, 2] ≠ ω [2, 1] ∧ ∀ u : Address, criticalOffSpineFields 1 0 m (1, 2) u = ω ([1, 2] ++ u)
  have hzero : criticalMarkedPosition 0 m 0 = 0 := rfl
  have hone : criticalMarkedPosition 0 m 1 = 1 / 2 := by
    norm_num [m, ω, criticalMarkedPosition, criticalSpineAddress, position]
  have htwo : criticalMarkedPosition 0 m 2 = 3 / 2 := by
    norm_num [m, ω, criticalMarkedPosition, criticalSpineAddress, position, subfield]
  have hcross : 1 < criticalMarkedPosition 0 m 2 := by rw [htwo]; norm_num
  have htime : criticalUpperSpineTime 1 0 m = 2 := by
    apply acceptance_upper_time_eq m 2 hcross
    intro n hn
    interval_cases n <;> norm_num [hzero, hone]
  refine ⟨htime, hzero, hone, htwo, ?_, ?_⟩
  · intro he
    have hd := congrArg (fun r : Reproduction => r.2 0) he
    norm_num [ω] at hd
  · intro u
    exact acceptance_extract_depthTwo ω htime (by norm_num [ω]) u
private def acceptanceExitField : ReproductionField := fun _ => (2, fun _ => 2)
private def acceptanceModifiedExitField : ReproductionField :=
  fun v => if v = [1] then (0, fun _ => 0) else acceptanceExitField v
private theorem acceptance_exitChild_litter_hidden :
    acceptanceExitField [1] ≠ acceptanceModifiedExitField [1] ∧
      criticalGenerationRestriction 1 acceptanceExitField =
        criticalGenerationRestriction 1 acceptanceModifiedExitField ∧
      criticalUpperLineRestriction 1 0 acceptanceExitField =
        criticalUpperLineRestriction 1 0 acceptanceModifiedExitField := by
  have hroot : acceptanceModifiedExitField [] = acceptanceExitField [] := by
    simp [acceptanceModifiedExitField]
  have hhidden (ω : ReproductionField) (hω : ω [] = acceptanceExitField []) (j : ℕ) (u : Address) :
      criticalUpperLineRestriction 1 0 ω (j :: u) = Sum.inr () := by
    unfold criticalUpperLineRestriction
    apply ite_eq_right
    intro h
    have hpos := h.2 1 (by simp)
    norm_num [List.take_succ_cons, position_cons, hω, acceptanceExitField] at hpos
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hcount := congrArg Prod.fst h
    norm_num [acceptanceExitField, acceptanceModifiedExitField] at hcount
  · funext u
    cases u with
    | nil => simp [criticalGenerationRestriction, hroot]
    | cons j u => simp [criticalGenerationRestriction]
  · funext u
    cases u with
    | nil => simp [criticalUpperLineRestriction, hroot]
    | cons j u => rw [hhidden _ rfl j u, hhidden _ hroot j u]
private def acceptanceDescendingField : ReproductionField := fun _ => (2, fun _ => -1)
private theorem acceptanceDescendingField_position (x : ℝ) (u : Address) :
    position x acceptanceDescendingField u = x - u.length := by
  induction u generalizing x with
  | nil => simp
  | cons j u ih =>
    rw [position_cons]
    change position (x + -1) acceptanceDescendingField u = _
    rw [ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring
private theorem criticalPositiveStoppedDensity_no_exit :
    criticalPositiveStoppedDensity 1 0 acceptanceDescendingField = 0 := by
  have hno (u : Address) : ¬ criticalUpperExit 1 0 acceptanceDescendingField u := by
    intro h
    have hp := h.2.2
    rw [acceptanceDescendingField_position] at hp
    have hlen : 0 ≤ (u.length : ℝ) := Nat.cast_nonneg _
    linarith
  simp [criticalPositiveStoppedDensity, hno]
private theorem acceptance_exp_interval_pos (r a b : ℝ) (hr : 0 < r) (ha : 0 ≤ a)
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
private def acceptanceRootLitter (P : ℝ → Prop) : Set Reproduction :=
  {r | r.1 = 2 ∧ P (r.2 0) ∧ P (r.2 1)}
private theorem acceptanceRootLitter_measurable (P : ℝ → Prop)
    (hP : MeasurableSet {z | P z}) : MeasurableSet (acceptanceRootLitter P) :=
  ((measurableSet_singleton 2).preimage measurable_fst).inter
    ((hP.preimage ((measurable_pi_apply 0).comp measurable_snd)).inter
      (hP.preimage ((measurable_pi_apply 1).comp measurable_snd)))
private theorem acceptanceRootLitter_positive (P : ℝ → Prop)
    (hP : MeasurableSet {z | P z}) (a b c d : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (hcd : c < d)
    (hbox : ∀ e ∈ Set.Ioc a b, ∀ y ∈ Set.Ioc c d, P (e - y)) :
    0 < sharedShiftCriticalBinaryLaw (acceptanceRootLitter P) := by
  let rate := sharedShiftCriticalRate 2
  have hr : 0 < rate := sharedShiftCriticalRate_pos (by norm_num)
  let _ := isProbabilityMeasure_expMeasure hr
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let μ := (Measure.dirac (2 : ℕ)).prod (expMeasure 1)
  let ν := Measure.infinitePi fun _ : ℕ => expMeasure rate
  let f (p : (ℕ × ℝ) × (ℕ → ℝ)) : Reproduction := (p.1.1, fun i => p.1.2 - p.2 i)
  have hf : Measurable f := by fun_prop
  change 0 < (μ.prod ν).map f (acceptanceRootLitter P)
  rw [Measure.map_apply hf (acceptanceRootLitter_measurable P hP)]
  let F : Finset ℕ := {0, 1}
  let B : Set (ℕ → ℝ) := Set.pi (F : Set ℕ) (fun _ => Set.Ioc c d)
  have hsub : ({2} ×ˢ Set.Ioc a b) ×ˢ B ⊆ f ⁻¹' acceptanceRootLitter P := by
    rintro ⟨⟨k, e⟩, y⟩ ⟨⟨hk, he⟩, hy⟩
    exact ⟨hk, hbox e he (y 0) (hy 0 (by simp [F])), hbox e he (y 1) (hy 1 (by simp [F]))⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply_of_mem (by simp), one_mul]
  unfold ν B
  rw [Measure.infinitePi_pi (fun _ : ℕ => expMeasure rate) (fun _ _ => measurableSet_Ioc)]
  simp only [F, Finset.prod_insert (by decide : (0 : ℕ) ∉ {1}), Finset.prod_singleton]
  exact ENNReal.mul_pos (acceptance_exp_interval_pos _ _ _ zero_lt_one ha hab).ne'
    (ENNReal.mul_pos (acceptance_exp_interval_pos _ _ _ hr hc hcd).ne'
      (acceptance_exp_interval_pos _ _ _ hr hc hcd).ne').ne'
private def acceptanceRootEvent (P : ℝ → Prop) : Set ReproductionField :=
  (fun ω => ω []) ⁻¹' acceptanceRootLitter P
private theorem acceptanceRootEvent_generation (P : ℝ → Prop) (hP : MeasurableSet {z | P z}) :
    MeasurableSet[criticalGenerationMeasurableSpace 1] (acceptanceRootEvent P) := by
  let B : Set CriticalObservedReproduction := Sum.inl '' acceptanceRootLitter P
  have hB : MeasurableSet B := (acceptanceRootLitter_measurable P hP).inl_image
  refine ⟨(fun o : Address → CriticalObservedReproduction => o []) ⁻¹' B,
    measurable_pi_apply [] hB, ?_⟩
  ext ω
  change criticalGenerationRestriction 1 ω [] ∈ B ↔ ω [] ∈ acceptanceRootLitter P
  simp only [criticalGenerationRestriction, List.length_nil, Nat.zero_lt_succ, and_true,
    present_nil, ite_true, B, Set.mem_image, Sum.inl.injEq, exists_eq_right]
  by_cases h : (ω []).1 = 2
  · simp [acceptanceRootLitter, restrictActive_count, restrictActive_displacement, h]
  · simp [acceptanceRootLitter, restrictActive_count, h]
private theorem acceptanceRootEvent_mass (P : ℝ → Prop) (hP : MeasurableSet {z | P z}) :
    fieldLaw sharedShiftCriticalBinaryLaw (acceptanceRootEvent P) =
      sharedShiftCriticalBinaryLaw (acceptanceRootLitter P) := by
  rw [acceptanceRootEvent, ← Measure.map_apply (measurable_pi_apply [])
    (acceptanceRootLitter_measurable P hP), fieldLaw_map_root]
private def acceptanceAddressEvent (u : Address) (P : ℝ → Prop) : Set ReproductionField :=
  {ω | Present (tree ω) u ∧ ω u ∈ acceptanceRootLitter P}
private theorem acceptanceAddressEvent_measurable (u : Address) (P : ℝ → Prop)
    (hP : MeasurableSet {z | P z}) : MeasurableSet (acceptanceAddressEvent u P) :=
  ((measurableSet_present u).preimage measurable_tree).inter
    ((acceptanceRootLitter_measurable P hP).preimage (measurable_pi_apply u))
private theorem acceptanceAddressEvent_generation {n : ℕ} {u : Address}
    (hu : u.length < n) (P : ℝ → Prop) (hP : MeasurableSet {z | P z}) :
    MeasurableSet[criticalGenerationMeasurableSpace n] (acceptanceAddressEvent u P) := by
  let B : Set CriticalObservedReproduction := Sum.inl '' acceptanceRootLitter P
  have hB : MeasurableSet B := (acceptanceRootLitter_measurable P hP).inl_image
  refine ⟨(fun o : Address → CriticalObservedReproduction => o u) ⁻¹' B,
    measurable_pi_apply u hB, ?_⟩
  ext ω
  change criticalGenerationRestriction n ω u ∈ B ↔ Present (tree ω) u ∧ ω u ∈ acceptanceRootLitter P
  by_cases hp : Present (tree ω) u
  · by_cases hc : (ω u).1 = 2
    · simp [criticalGenerationRestriction, hu, hp, hc, B, acceptanceRootLitter,
        restrictActive_count, restrictActive_displacement]
    · simp [criticalGenerationRestriction, hu, hp, hc, B, acceptanceRootLitter,
        restrictActive_count]
  · simp [criticalGenerationRestriction, hu, hp, B]
private theorem acceptance_generationOne_killed :
    let A := acceptanceRootEvent (· < 0)
    0 < fieldLaw sharedShiftCriticalBinaryLaw A ∧
      criticalPositiveMarkedFieldLaw 0 {m | m.1 ∈ A} = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [acceptanceRootEvent_mass _ (measurableSet_Iio (a := 0))]
    exact acceptanceRootLitter_positive _ measurableSet_Iio 0 1 2 3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) fun e he y hy => by
        have he' : e ≤ 1 := he.2
        have hy' : 2 < y := hy.1
        linarith
  · have hmissing : ∀ᵐ m ∂criticalPositiveMarkedFieldLaw 0,
        m ∉ {m | m.1 ∈ acceptanceRootEvent (· < 0)} := by
      filter_upwards [ae_criticalPositiveMarkedRay (le_refl (0 : ℝ))] with m hm
      intro h
      have hw : (m.1 []).1 = 2 ∧ (m.1 []).2 0 < 0 ∧ (m.1 []).2 1 < 0 := h
      have hpres := hm.1 1
      have hpos := hm.2 1
      simp only [criticalSpineAddress, List.nil_append, present_cons, degree_tree] at hpres
      have hdir : m.2 0 = 1 ∨ m.2 0 = 2 := by omega
      rcases hdir with hd | hd
      · have : 0 ≤ (m.1 []).2 0 := by
          simpa [criticalMarkedPosition, criticalSpineAddress, position_cons, hd] using hpos
        linarith
      · have : 0 ≤ (m.1 []).2 1 := by
          simpa [criticalMarkedPosition, criticalSpineAddress, position_cons, hd] using hpos
        linarith
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hmissing
private theorem acceptance_generationOne_tilted :
    let A := acceptanceRootEvent (1 < ·)
    0 < fieldLaw sharedShiftCriticalBinaryLaw A ∧ fieldLaw sharedShiftCriticalBinaryLaw A <
        criticalMarkedTiltedFieldLaw 0 {m | m.1 ∈ A ∧ criticalSpineAddress m.2 1 = [1]} := by
  intro A
  have hA : MeasurableSet[criticalGenerationMeasurableSpace 1] A :=
    acceptanceRootEvent_generation _ measurableSet_Ioi
  have hp : 0 < fieldLaw sharedShiftCriticalBinaryLaw A := by
    rw [acceptanceRootEvent_mass _ measurableSet_Ioi]
    exact acceptanceRootLitter_positive _ measurableSet_Ioi 3 4 0 1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) fun e he y hy => by
        have he' : 3 < e := he.1
        have hy' : y ≤ 1 := hy.2
        linarith
  refine ⟨hp, ?_⟩
  rw [criticalMarkedTiltedFieldLaw_generation_spine_selection 0 1 [1] A hA]
  have ht : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  have hmass : μ A < ENNReal.ofReal (Real.exp criticalBinaryTilt) * μ A := by
    have he := ENNReal.one_lt_ofReal.mpr (Real.one_lt_exp_iff.mpr ht)
    simpa only [mul_comm (ENNReal.ofReal (Real.exp criticalBinaryTilt)), mul_one] using
      ENNReal.mul_lt_mul_right hp.ne' (measure_ne_top μ A) he
  refine hmass.trans_le ?_
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (criticalGenerationMeasurableSpace_le 1 A hA)] with ω hω
  have hh : (ω []).1 = 2 ∧ 1 < (ω []).2 0 ∧ 1 < (ω []).2 1 := hω
  have hpr : Present (tree ω) [1] := by
    simp [present_cons, degree_tree, hh.1]
  rw [criticalTiltedVertexWeight, ite_eq_left ⟨rfl, hpr⟩]
  simp only [position_cons, position_nil, Nat.sub_self, zero_add, sub_zero]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hh.2.1]))
private theorem acceptance_first_step_exit : 0 < criticalMarkedTiltedFieldLaw 0
      {m | criticalUpperSpineTime 1 0 m = 1 ∧ m.2 0 = 1 ∧ (m.1 []).1 = 2} := by
  refine lt_of_lt_of_le
    (acceptance_generationOne_tilted.1.trans acceptance_generationOne_tilted.2) ?_
  apply measure_mono
  rintro m ⟨hm, hdir⟩
  have hd : m.2 0 = 1 := by simpa [criticalSpineAddress] using hdir
  have hw : (m.1 []).1 = 2 ∧ 1 < (m.1 []).2 0 ∧ 1 < (m.1 []).2 1 := hm
  have hpos : 1 < criticalMarkedPosition 0 m 1 := by
    simpa [criticalMarkedPosition, criticalSpineAddress, hd, position_cons] using hw.2.1
  refine ⟨?_, hd, hw.1⟩
  apply acceptance_upper_time_eq m 1 hpos
  intro n hn
  have hzero : n = 0 := Nat.lt_one_iff.mp hn
  simp [hzero, criticalMarkedPosition, criticalSpineAddress]
private theorem acceptance_first_step_sibling_marginals (m : CriticalMarkedField)
    (ht : criticalUpperSpineTime 1 0 m = 1) (hdir : m.2 0 = 1) (hc : (m.1 []).1 = 2) :
    let d := criticalStoppedSpineData 1 0 m
    (∀ k j, criticalOffSpineSibling d (k, j) ↔ k = 0 ∧ j = 2) ∧
      (criticalOffSpineProductLaw d).map (fun fields => fields (0, 2)) =
        fieldLaw sharedShiftCriticalBinaryLaw ∧
      (criticalStoppedOffSpineProductLaw 1 0 d).map (fun fields => fields (0, 2)) =
        (fieldLaw sharedShiftCriticalBinaryLaw).map
          (criticalUpperLineRestriction (1 - criticalStoppedSiblingPosition 0 d (0, 2)) 0) ∧
      (∀ u, criticalStoppedOffSpineFields 1 0 m (0, 3) u = Sum.inr ()) := by
  classical
  intro d
  have hs (k j : ℕ) : criticalOffSpineSibling d (k, j) ↔ k = 0 ∧ j = 2 := by
    by_cases hk : k = 0
    · subst k
      simp [d, criticalOffSpineSibling, criticalStoppedSpineData, ht, hdir,
        criticalSpineAddress, hc, restrictActive_count]
      omega
    · simp [d, criticalOffSpineSibling, criticalStoppedSpineData, ht, hk]
  have ha : criticalOffSpineSibling d (0, 2) := (hs _ _).mpr ⟨rfl, rfl⟩
  refine ⟨hs, ?_, ?_, ?_⟩
  · unfold criticalOffSpineProductLaw
    rw [Measure.infinitePi_map_eval, ite_eq_left ha]
  · unfold criticalStoppedOffSpineProductLaw
    rw [Measure.infinitePi_map_eval, ite_eq_left ha]
  · intro u
    have h : ¬ criticalOffSpineSibling d (0, 3) := by rw [hs]; decide
    simp [criticalStoppedOffSpineFields, ← show d = criticalStoppedSpineData 1 0 m from rfl, h]
private def depthTwoS : Finset Address := {[], [1], [1, 2], [2, 1]}
private def depthTwoP (u : Address) (z : ℝ) : Prop := if u = [] then z ∈ Set.Ioo (1 / 4) (3 / 4)
    else if u = [1] then z ∈ Set.Ioo (7 / 8) (5 / 4)
    else if u = [1, 2] then z < 0 else 1 < z
private theorem depthTwoPmeas (u : Address) : MeasurableSet {z | depthTwoP u z} := by
    by_cases h₀ : u = [] <;> by_cases h₁ : u = [1] <;> by_cases h₁₂ : u = [1, 2] <;>
      simp only [depthTwoP, h₀, h₁, h₁₂, ite_true, ite_false] <;>
      first | exact measurableSet_Ioo | exact measurableSet_Iio | exact measurableSet_Ioi
private theorem depthTwoLitterPos (u : Address) : 0 < sharedShiftCriticalBinaryLaw
  (acceptanceRootLitter (depthTwoP u)) := by
    have hbox (a b c d : ℝ) (ha : 0 ≤ a) (hab : a < b) (depthTwoChild : 0 ≤ c) (hcd : c < d)
        (h : ∀ e ∈ Set.Ioc a b, ∀ y ∈ Set.Ioc c d, depthTwoP u (e - y)) :
        0 < sharedShiftCriticalBinaryLaw (acceptanceRootLitter (depthTwoP u)) :=
      acceptanceRootLitter_positive (depthTwoP u) (depthTwoPmeas u) a b c d ha hab depthTwoChild
        hcd h
    by_cases h₀ : u = []
    · refine hbox 1 (9 / 8) (1 / 2) (5 / 8) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) ?_
      intro e he y hy
      simp [depthTwoP, *, Set.mem_Ioo]
      constructor <;> linarith [he.1, he.2, hy.1, hy.2]
    by_cases h₁ : u = [1]
    · refine hbox 2 (17 / 8) 1 (9 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      intro e he y hy
      simp [depthTwoP, *, Set.mem_Ioo]
      constructor <;> linarith [he.1, he.2, hy.1, hy.2]
    by_cases h₁₂ : u = [1, 2]
    · refine hbox 0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      intro e he y hy
      simp [depthTwoP, *]
      linarith [he.2, hy.1]
    · refine hbox 3 4 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      intro e he y hy
      simp [depthTwoP, *]
      linarith [he.1, hy.2]
private def depthTwoG := Set.pi (depthTwoS : Set Address) (fun u => acceptanceRootLitter
  (depthTwoP u))
private theorem depthTwoGpos : 0 < fieldLaw sharedShiftCriticalBinaryLaw depthTwoG := by
    change 0 < (Measure.infinitePi fun _ : Address => sharedShiftCriticalBinaryLaw) depthTwoG
    rw [show depthTwoG = Set.pi (depthTwoS : Set Address) (fun u => acceptanceRootLitter
      (depthTwoP u)) from rfl,
      Measure.infinitePi_pi (fun _ : Address => sharedShiftCriticalBinaryLaw) (s := depthTwoS)
        (fun u _ => acceptanceRootLitter_measurable (depthTwoP u) (depthTwoPmeas u))]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun u _ => (depthTwoLitterPos u).ne')
private theorem depthTwoRoot (ω : ReproductionField) (hω : ω ∈ depthTwoG) : (ω []).1 = 2 ∧ (ω
  []).2 0 ∈ Set.Ioo (1 / 4) (3 / 4) := by
    have h : ω [] ∈ acceptanceRootLitter (depthTwoP []) := hω [] (by simp [depthTwoS])
    exact ⟨h.1, by simpa [depthTwoP] using h.2.1⟩
private theorem depthTwoChild (ω : ReproductionField) (hω : ω ∈ depthTwoG) : (ω [1]).1 = 2 ∧ (ω
  [1]).2 0 ∈ Set.Ioo (7 / 8) (5 / 4) := by
    have h : ω [1] ∈ acceptanceRootLitter (depthTwoP [1]) := hω [1] (by simp [depthTwoS])
    exact ⟨h.1, by simpa [depthTwoP] using h.2.1⟩
private theorem depthTwoGmeas : MeasurableSet depthTwoG :=
  MeasurableSet.pi depthTwoS.countable_toSet fun u _ =>
    acceptanceRootLitter_measurable (depthTwoP u) (depthTwoPmeas u)
private theorem acceptance_depthTwo_positive_mass : 0 < fieldLaw sharedShiftCriticalBinaryLaw {ω |
      let m : CriticalMarkedField := (ω, fun _ => 1)
      criticalMarkedPosition 0 m 1 ∈ Set.Ioo (1 / 4) (3 / 4) ∧
      criticalMarkedPosition 0 m 2 ∈ Set.Ioo (9 / 8) 2 ∧ criticalUpperSpineTime 1 0 m = 2 ∧
      ω [1, 2] ≠ ω [2, 1] ∧ ∀ u, criticalOffSpineFields 1 0 m (1, 2) u = ω ([1, 2] ++ u)} := by
  classical
  refine depthTwoGpos.trans_le (measure_mono ?_)
  intro ω hω
  let m : CriticalMarkedField := (ω, fun _ => 1)
  have h₁ : criticalMarkedPosition 0 m 1 = (ω []).2 0 := by
    simp [m, criticalMarkedPosition, criticalSpineAddress, position_cons]
  have h₂ : criticalMarkedPosition 0 m 2 = (ω []).2 0 + (ω [1]).2 0 := by
    simp [m, criticalMarkedPosition, criticalSpineAddress, position_cons, subfield]
  have h₂mem : criticalMarkedPosition 0 m 2 ∈ Set.Ioo (9 / 8) 2 := by
    rw [h₂]
    exact ⟨by linarith [(depthTwoRoot ω hω).2.1, (depthTwoChild ω hω).2.1], by linarith
      [(depthTwoRoot ω hω).2.2, (depthTwoChild ω hω).2.2]⟩
  have hcross : 1 < criticalMarkedPosition 0 m 2 := by linarith [h₂mem.1]
  have ht : criticalUpperSpineTime 1 0 m = 2 := by
    apply acceptance_upper_time_eq m 2 hcross
    intro n hn
    interval_cases n
    · simp [criticalMarkedPosition, criticalSpineAddress]
    · rw [h₁]
      linarith [(depthTwoRoot ω hω).2.2]
  refine ⟨h₁.symm ▸ (depthTwoRoot ω hω).2, h₂mem, ht, ?_, ?_⟩
  · have hs : ω [1, 2] ∈ acceptanceRootLitter (depthTwoP [1, 2]) := hω [1, 2] (by simp [depthTwoS])
    have hj : ω [2, 1] ∈ acceptanceRootLitter (depthTwoP [2, 1]) := hω [2, 1] (by simp [depthTwoS])
    have hneg : (ω [1, 2]).2 0 < 0 := by simpa [depthTwoP] using hs.2.1
    have hgt : 1 < (ω [2, 1]).2 0 := by simpa [depthTwoP] using hj.2.1
    intro he
    rw [he] at hneg
    linarith
  · intro u
    exact acceptance_extract_depthTwo ω ht (depthTwoChild ω hω).1 u
private theorem depthTwoPresent (ω : ReproductionField) (hω : ω ∈ depthTwoG) : Present (tree ω)
  [1, 1] := by
    have hj : 1 ≤ 1 ∧ 1 ≤ (ω []).1 := by simp [(depthTwoRoot ω hω).1]
    rw [present_cons, child_tree_eq ω hj]
    exact ⟨hj.1, hj.2, by simp [present_cons, degree_tree, subfield, (depthTwoChild ω hω).1]⟩
private theorem depthTwoPosition (ω : ReproductionField) :
      position 0 ω [1, 1] = (ω []).2 0 + (ω [1]).2 0 := by simp [position_cons, subfield]
private theorem depthTwoSurvives (ω : ReproductionField) (hω : ω ∈ depthTwoG) : SurvivesAt 0 ω
  [1, 1] := by
    rintro ⟨i, hi⟩
    norm_num at hi
    interval_cases i
    · simp
    · simpa [position_cons] using show 0 ≤ (ω []).2 0 by linarith [(depthTwoRoot ω hω).2.1]
    · rw [show ([1, 1] : Address).take 2 = [1, 1] from rfl, depthTwoPosition]
      linarith [(depthTwoRoot ω hω).2.1, (depthTwoChild ω hω).2.1]
private theorem acceptance_spine_mass (n : ℕ) (u : Address)
    (A G : Set ReproductionField) (hu : u.length = n)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) (hGA : G ⊆ A)
    (hGmeas : MeasurableSet G) (hG : 0 < fieldLaw sharedShiftCriticalBinaryLaw G)
    (hpresent : ∀ ω ∈ G, Present (tree ω) u) (hsurvives : ∀ ω ∈ G, SurvivesAt 0 ω u)
    (hnonneg : ∀ ω ∈ G, 0 ≤ position 0 ω u) :
    0 < criticalPositiveMarkedFieldLaw 0 {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} := by
  let μ := fieldLaw sharedShiftCriticalBinaryLaw
  let w : ReproductionField → ℝ≥0∞ := fun ω => ENNReal.ofReal (criticalPositiveVertexWeight 0 ω u)
  let F : ReproductionField → ℝ≥0∞ := fun ω => ENNReal.ofReal
    ((1 + (1 + sharedShiftCriticalRate 2) * position 0 ω u / 2) *
      Real.exp (sharedShiftCriticalTilt 2 * position 0 ω u))
  have hF : Measurable F := by
    have hp := measurable_position 0 u
    dsimp only [F]
    fun_prop (disch := assumption)
  have hwF : w =ᵐ[μ.restrict G] F := by
    filter_upwards [ae_restrict_mem hGmeas] with ω hω
    simp only [w, F, criticalPositiveVertexWeight, hpresent ω hω, hsurvives ω hω, and_self,
      ite_true]
    rw [criticalHighBarrierStartWeight_eq (hnonneg ω hω)]
  have hw : AEMeasurable w (μ.restrict G) := hF.aemeasurable.congr hwF.symm
  have hwpos (ω : ReproductionField) (hω : ω ∈ G) : 0 < w ω := by
    simp only [w, criticalPositiveVertexWeight, hpresent ω hω, hsurvives ω hω, and_self, ite_true]
    exact ENNReal.ofReal_pos.mpr (criticalHighBarrierStartWeight_pos (hnonneg ω hω))
  have hint : 0 < ∫⁻ ω in G, w ω ∂μ := by
    refine pos_iff_ne_zero.mpr fun hz => ?_
    have hnull := (setLIntegral_eq_zero_iff' hGmeas hw).mp hz
    have hempty : ∀ᵐ ω ∂μ, ω ∉ G := by
      filter_upwards [hnull] with ω hω
      exact fun hmem => (hwpos ω hmem).ne' (hω hmem)
    exact hG.ne' (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hempty)
  rw [criticalPositiveMarkedFieldLaw_generation_spine_selection (le_refl 0) n u A hA]
  simp only [hu, ite_true, criticalHighBarrierStartWeight_zero, ENNReal.ofReal_one, inv_one,
    one_mul]
  exact hint.trans_le (lintegral_mono_set hGA)
private theorem acceptance_prefix_two :
    let A := acceptanceAddressEvent [] (fun z => z ∈ Set.Ioo (1 / 4) (3 / 4)) ∩
      acceptanceAddressEvent [1] (fun z => z ∈ Set.Ioo (7 / 8) (5 / 4))
    0 < criticalPositiveMarkedFieldLaw 0 {m | m.1 ∈ A ∧ criticalSpineAddress m.2 2 = [1, 1]} := by
  dsimp only
  let A := acceptanceAddressEvent [] (depthTwoP []) ∩ acceptanceAddressEvent [1] (depthTwoP [1])
  have hA : MeasurableSet[criticalGenerationMeasurableSpace 2] A :=
    (acceptanceAddressEvent_generation (n := 2) (by simp) _ (depthTwoPmeas [])).inter
      (acceptanceAddressEvent_generation (n := 2) (by simp) _ (depthTwoPmeas [1]))
  have hGA : depthTwoG ⊆ A := by
    intro ω hω
    exact ⟨⟨by simp, hω [] (by simp [depthTwoS])⟩,
      ⟨by simp [present_cons, degree_tree, (depthTwoRoot ω hω).1], hω [1] (by simp [depthTwoS])⟩⟩
  exact acceptance_spine_mass 2 [1, 1] A depthTwoG rfl hA hGA
    depthTwoGmeas depthTwoGpos depthTwoPresent
    depthTwoSurvives fun ω hω => by
      rw [depthTwoPosition]
      linarith [(depthTwoRoot ω hω).2.1, (depthTwoChild ω hω).2.1]
private theorem acceptance_depthTwo_positive_law_mass : 0 < criticalPositiveMarkedFieldLaw 0 {m |
      criticalUpperSpineTime 1 0 m = 2 ∧ criticalSpineAddress m.2 2 = [1, 1] ∧
      m.1 [1, 2] ≠ m.1 [2, 1] ∧
      ∀ u, criticalOffSpineFields 1 0 m (1, 2) u = m.1 ([1, 2] ++ u)} := by
  classical
  let A := acceptanceAddressEvent [] (depthTwoP []) ∩ acceptanceAddressEvent [1] (depthTwoP [1])
  let Q := criticalPositiveMarkedFieldLaw 0
  let d := criticalStoppedSpineData 1 0
  let f := criticalOffSpineFields 1 0
  let B := {m : CriticalMarkedField | m.1 ∈ A ∧ criticalSpineAddress m.2 2 = [1, 1]}
  have hB : 0 < Q B := by
    change 0 < criticalPositiveMarkedFieldLaw 0 {m |
      m.1 ∈ (acceptanceAddressEvent [] (fun z => z ∈ Set.Ioo (1 / 4) (3 / 4)) ∩
        acceptanceAddressEvent [1] (fun z => z ∈ Set.Ioo (7 / 8) (5 / 4))) ∧
      criticalSpineAddress m.2 2 = [1, 1]}
    exact acceptance_prefix_two
  let L₀ : Set CriticalObservedReproduction := Sum.inl '' acceptanceRootLitter (depthTwoP [])
  let L₁ : Set CriticalObservedReproduction := Sum.inl '' acceptanceRootLitter (depthTwoP [1])
  let D : Set CriticalStoppedSpineData := {d |
    d.1 = 2 ∧ d.2.1 0 = 1 ∧ d.2.1 1 = 1 ∧ d.2.2 0 ∈ L₀ ∧ d.2.2 1 ∈ L₁}
  have hL₀ : MeasurableSet L₀ := (acceptanceRootLitter_measurable _ (depthTwoPmeas [])).inl_image
  have hL₁ : MeasurableSet L₁ := (acceptanceRootLitter_measurable _ (depthTwoPmeas [1])).inl_image
  have hD : MeasurableSet D := by
    dsimp only [D]
    have hd₁ : Measurable (fun d : CriticalStoppedSpineData => d.2.1) :=
      measurable_fst.comp measurable_snd
    have hd₂ : Measurable (fun d : CriticalStoppedSpineData => d.2.2) :=
      measurable_snd.comp measurable_snd
    have ht : MeasurableSet {d : CriticalStoppedSpineData | d.1 = 2} :=
      measurableSet_eq_fun measurable_fst measurable_const
    have hd₀ : MeasurableSet {d : CriticalStoppedSpineData | d.2.1 0 = 1} :=
      measurableSet_eq_fun ((measurable_pi_apply 0).comp hd₁) measurable_const
    have hd₁' : MeasurableSet {d : CriticalStoppedSpineData | d.2.1 1 = 1} :=
      measurableSet_eq_fun ((measurable_pi_apply 1).comp hd₁) measurable_const
    have hset : {d : CriticalStoppedSpineData |
        d.1 = 2 ∧ d.2.1 0 = 1 ∧ d.2.1 1 = 1 ∧ d.2.2 0 ∈ L₀ ∧ d.2.2 1 ∈ L₁} =
        ({d : CriticalStoppedSpineData | d.1 = 2} ∩ {d | d.2.1 0 = 1} ∩
          {d | d.2.1 1 = 1} ∩ ((fun f => f 0) ∘ fun d => d.2.2) ⁻¹' L₀ ∩
        ((fun f => f 1) ∘ fun d => d.2.2) ⁻¹' L₁) := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Function.comp_apply, and_assoc]
    rw [hset]
    exact ((((ht.inter hd₀).inter hd₁').inter
      (hL₀.preimage ((measurable_pi_apply 0).comp hd₂))).inter
      (hL₁.preimage ((measurable_pi_apply 1).comp hd₂)))
  have hBD (m : CriticalMarkedField) (hm : m ∈ B) : d m ∈ D := by
    have hdirs : m.2 0 = 1 ∧ m.2 1 = 1 := by
      simpa [criticalSpineAddress] using hm.2
    have h₁ : criticalMarkedPosition 0 m 1 = (m.1 []).2 0 := by
      simp [criticalMarkedPosition, criticalSpineAddress, hdirs.1, position_cons]
    have h₂' : criticalMarkedPosition 0 m 2 = (m.1 []).2 0 + (m.1 [1]).2 0 := by
      simp [criticalMarkedPosition, criticalSpineAddress, hdirs.1, hdirs.2, position_cons, subfield]
    have depthTwoRoot' : (m.1 []).1 = 2 ∧ (m.1 []).2 0 ∈ Set.Ioo (1 / 4) (3 / 4) := by
      have h := hm.1.1.2
      exact ⟨h.1, by simpa [depthTwoP] using h.2.1⟩
    have depthTwoChild' : (m.1 [1]).1 = 2 ∧ (m.1 [1]).2 0 ∈ Set.Ioo (7 / 8) (5 / 4) := by
      have h := hm.1.2.2
      exact ⟨h.1, by simpa [depthTwoP] using h.2.1⟩
    have hcross : 1 < criticalMarkedPosition 0 m 2 := by
      rw [h₂']
      linarith [depthTwoRoot'.2.1, depthTwoChild'.2.1]
    have ht : criticalUpperSpineTime 1 0 m = 2 := by
      apply acceptance_upper_time_eq m 2 hcross
      intro n hn
      interval_cases n
      · simp [criticalMarkedPosition, criticalSpineAddress]
      · rw [h₁]
        linarith [depthTwoRoot'.2.2]
    have hdir₀ : (d m).2.1 0 = m.2 0 := by simp [d, criticalStoppedSpineData, ht]
    have hdir₁ : (d m).2.1 1 = m.2 1 := by simp [d, criticalStoppedSpineData, ht]
    have hobs₀ : (d m).2.2 0 = Sum.inl (restrictActive (m.1 (criticalSpineAddress m.2 0))) := by
      simp [d, criticalStoppedSpineData, ht]
    have hobs₁ : (d m).2.2 1 = Sum.inl (restrictActive (m.1 (criticalSpineAddress m.2 1))) := by
      simp [d, criticalStoppedSpineData, ht]
    refine ⟨ht, hdir₀.trans hdirs.1, hdir₁.trans hdirs.2, ?_, ?_⟩
    · rw [hobs₀, show criticalSpineAddress m.2 0 = [] from rfl]
      exact ⟨restrictActive (m.1 []), by simpa [acceptanceRootLitter, restrictActive_count,
        restrictActive_displacement, depthTwoRoot'.1] using hm.1.1.2, rfl⟩
    · rw [hobs₁, show criticalSpineAddress m.2 1 = [1] by
        simp [criticalSpineAddress, hdirs.1]]
      exact ⟨restrictActive (m.1 [1]), by simpa [acceptanceRootLitter, restrictActive_count,
        restrictActive_displacement, depthTwoChild'.1] using hm.1.2.2, rfl⟩
  have hDmass : 0 < (Q.map d) D := by
    rw [Measure.map_apply (measurable_criticalStoppedSpineData 1 0) hD]
    exact hB.trans_le (measure_mono hBD)
  let E₀ := acceptanceAddressEvent [] (depthTwoP [1, 2])
  let E₁ := acceptanceAddressEvent [1] (depthTwoP [2, 1])
  have hE₀ : MeasurableSet E₀ := acceptanceAddressEvent_measurable _ _ (depthTwoPmeas _)
  have hE₁ : MeasurableSet E₁ := acceptanceAddressEvent_measurable _ _ (depthTwoPmeas _)
  have hE₀pos : 0 < fieldLaw sharedShiftCriticalBinaryLaw E₀ := by
    have hp : 0 < fieldLaw sharedShiftCriticalBinaryLaw (acceptanceRootEvent (depthTwoP [1, 2]))
      := by
      rw [acceptanceRootEvent_mass _ (depthTwoPmeas [1, 2])]
      exact depthTwoLitterPos [1, 2]
    exact hp.trans_le (measure_mono fun ω hω => ⟨by simp, hω⟩)
  have hE₁pos : 0 < fieldLaw sharedShiftCriticalBinaryLaw E₁ := by
    let T : Finset Address := {[], [1]}
    let H := Set.pi (T : Set Address) fun u =>
      if u = [] then acceptanceRootLitter (depthTwoP []) else acceptanceRootLitter (depthTwoP
        [2, 1])
    have hH : 0 < fieldLaw sharedShiftCriticalBinaryLaw H := by
      change 0 < (Measure.infinitePi fun _ : Address => sharedShiftCriticalBinaryLaw) H
      rw [Measure.infinitePi_pi (fun _ : Address => sharedShiftCriticalBinaryLaw) (s := T)
        (fun u _ => by
          by_cases hu : u = [] <;> simp only [hu, ite_true, ite_false] <;>
          exact acceptanceRootLitter_measurable _ (depthTwoPmeas _))]
      simpa [T] using ENNReal.mul_pos (depthTwoLitterPos []).ne' (depthTwoLitterPos [2, 1]).ne'
    refine hH.trans_le (measure_mono fun ω hω => ?_)
    have depthTwoRoot' := hω [] (by simp [T])
    have h₁ := hω [1] (by simp [T])
    exact ⟨by simp [present_cons, degree_tree, depthTwoRoot'.1], h₁⟩
  let C : Set ((ℕ × ℕ) → ReproductionField) := {fields |
    (fields (1, 2) []).2 0 < 0 ∧ 1 < (fields (0, 2) [1]).2 0}
  have hC : MeasurableSet C := by
    have he (kj : ℕ × ℕ) (u : Address) :
        Measurable (fun fields : (ℕ × ℕ) → ReproductionField => fields kj u) :=
      (measurable_pi_apply u).comp (measurable_pi_apply kj)
    exact (measurableSet_lt
      (((measurable_pi_apply 0).comp measurable_snd).comp (he (1, 2) [])) measurable_const).inter
      (measurableSet_lt measurable_const
        (((measurable_pi_apply 0).comp measurable_snd).comp (he (0, 2) [1])))
  have hactive (d : CriticalStoppedSpineData) (hd : d ∈ D) :
      criticalOffSpineSibling d (1, 2) ∧ criticalOffSpineSibling d (0, 2) := by
    rcases hd with ⟨ht, hd₀, hd₁, ho₀, ho₁⟩
    rcases ho₀ with ⟨r₀, hr₀, he₀⟩
    rcases ho₁ with ⟨r₁, hr₁, he₁⟩
    exact ⟨by simp [criticalOffSpineSibling, ht, hd₁, ← he₁, hr₁.1],
      by simp [criticalOffSpineSibling, ht, hd₀, ← he₀, hr₀.1]⟩
  have hcond (d : CriticalStoppedSpineData) (hd : d ∈ D) :
      0 < criticalOffSpineAttachLaw d (D ×ˢ C) := by
    let T : Finset (ℕ × ℕ) := {(1, 2), (0, 2)}
    let K := Set.pi (T : Set (ℕ × ℕ)) fun kj => if kj = (1, 2) then E₀ else E₁
    have hK : 0 < criticalOffSpineProductLaw d K := by
      unfold criticalOffSpineProductLaw
      rw [show K = Set.pi (T : Set (ℕ × ℕ)) (fun kj => if kj = (1, 2) then E₀ else E₁) from rfl,
        Measure.infinitePi_pi _ (s := T) (fun kj _ => by
          by_cases hkj : kj = (1, 2) <;> simp [hkj, hE₀, hE₁])]
      have ha := hactive d hd
      simpa [T, ha.1, ha.2] using ENNReal.mul_pos hE₀pos.ne' hE₁pos.ne'
    have hKC : K ⊆ C := by
      intro fields hf
      have h₀ := hf (1, 2) (by simp [T])
      have h₁ := hf (0, 2) (by simp [T])
      exact ⟨by simpa [depthTwoP] using h₀.2.2.1, by simpa [depthTwoP] using h₁.2.2.1⟩
    have hmap : (fun fields => (d, fields)) ⁻¹' (D ×ˢ C) = C := by
      ext fields
      simp [hd]
    have hp : Measurable (fun fields : (ℕ × ℕ) → ReproductionField => (d, fields)) :=
      measurable_const.prodMk measurable_id
    unfold criticalOffSpineAttachLaw
    rw [Measure.map_apply hp (hD.prod hC), hmap]
    exact hK.trans_le (measure_mono hKC)
  have hjoint : 0 < (Q.map d).bind criticalOffSpineAttachLaw (D ×ˢ C) := by
    rw [Measure.bind_apply (hD.prod hC) measurable_criticalOffSpineAttachLaw.aemeasurable]
    have hmeas : Measurable (fun d => criticalOffSpineAttachLaw d (D ×ˢ C)) :=
      (Measure.measurable_coe (hD.prod hC)).comp measurable_criticalOffSpineAttachLaw
    rw [lintegral_pos_iff_support hmeas]
    exact hDmass.trans_le (measure_mono fun d hd => (hcond d hd).ne')
  have hpre : 0 < Q {m | d m ∈ D ∧ f m ∈ C} := by
    have hset : {m | d m ∈ D ∧ f m ∈ C} = (fun m => (d m, f m)) ⁻¹' (D ×ˢ C) := rfl
    rw [hset, ← Measure.map_apply
      ((measurable_criticalStoppedSpineData 1 0).prodMk (measurable_criticalOffSpineFields 1 0))
      (hD.prod hC), criticalPositiveMarkedFieldLaw_offSpine_independence (le_refl 0) zero_lt_one]
    exact hjoint
  refine hpre.trans_le (measure_mono fun m hm => ?_)
  have ha := hactive (d m) hm.1
  have ht : (d m).1 = 2 := hm.1.1
  have ht' : criticalUpperSpineTime 1 0 m = 2 := ht
  have hd₀ : m.2 0 = 1 := by
    have h := hm.1.2.1
    have heq : (d m).2.1 0 = m.2 0 := by
      change (if 0 < criticalUpperSpineTime 1 0 m then m.2 0 else 0) = m.2 0
      rw [ht']
      norm_num
    rwa [heq] at h
  have hd₁ : m.2 1 = 1 := by
    have h := hm.1.2.2.1
    have heq : (d m).2.1 1 = m.2 1 := by
      change (if 1 < criticalUpperSpineTime 1 0 m then m.2 1 else 0) = m.2 1
      rw [ht']
      norm_num
    rwa [heq] at h
  have hspine : criticalSpineAddress m.2 2 = [1, 1] := by
    simpa [criticalSpineAddress] using And.intro hd₀ hd₁
  have he₁₂ : f m (1, 2) = criticalDescendantField m.1 [1, 2] := by
    dsimp only [f]
    rw [criticalOffSpineFields, ite_eq_left ha.1, show criticalSpineAddress m.2 1 ++ [2] = [1, 2] by
        simp [criticalSpineAddress, hd₀]]
  have he₀₂ : f m (0, 2) = criticalDescendantField m.1 [2] := by
    dsimp only [f]
    rw [criticalOffSpineFields, ite_eq_left ha.2]
    rfl
  have hneg : (m.1 [1, 2]).2 0 < 0 := by
    have h := hm.2.1
    rw [he₁₂, criticalDescendantField_apply] at h
    exact h
  have hgt : 1 < (m.1 [2, 1]).2 0 := by
    have h := hm.2.2
    rw [he₀₂, criticalDescendantField_apply] at h
    exact h
  refine ⟨hm.1.1, hspine, ?_, ?_⟩
  · intro he
    have hv := congrArg (fun r : Reproduction => r.2 0) he
    linarith
  · intro u
    change f m (1, 2) u = m.1 ([1, 2] ++ u)
    rw [he₁₂, criticalDescendantField_apply]
/-! ## Marked finite-prefix test -/
private theorem acceptance_spineAddress_meas (n : ℕ) :
    Measurable (fun s : ℕ → ℕ => criticalSpineAddress s n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    rw [show (fun s : ℕ → ℕ => criticalSpineAddress s (n + 1)) =
      (fun p : Address × ℕ => p.1 ++ [p.2]) ∘
        (fun s : ℕ → ℕ => (criticalSpineAddress s n, s n)) by funext s; rfl]
    exact (measurable_of_countable (f := fun p : Address × ℕ => p.1 ++ [p.2])).comp
      (ih.prodMk (measurable_pi_apply n))
private theorem acceptance_position_meas (x : ℝ) (n : ℕ) :
    Measurable (fun m : CriticalMarkedField => criticalMarkedPosition x m n) := by
  have hp : Measurable (fun p : ReproductionField × Address => position x p.1 p.2) :=
    measurable_from_prod_countable_left (fun u => measurable_position x u)
  exact hp.comp (measurable_fst.prodMk ((acceptance_spineAddress_meas n).comp measurable_snd))
private theorem acceptance_pair_meas (x : ℝ) (n : ℕ) : Measurable (fun m : CriticalMarkedField =>
      ((fun i : Fin n => criticalMarkedIncrements x m i), (fun i : Fin n =>
        (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))) := by
  have hfield (i : ℕ) : Measurable (fun m : CriticalMarkedField =>
      m.1 (criticalSpineAddress m.2 i)) := by
    exact measurable_from_prod_countable_left (f := fun p : ReproductionField × Address =>
      p.1 p.2) (fun u => measurable_pi_apply u) |>.comp
        (measurable_fst.prodMk ((acceptance_spineAddress_meas i).comp measurable_snd))
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i =>
      (acceptance_position_meas x (i.1 + 1)).sub (acceptance_position_meas x i.1)
  · exact Measurable.of_eval fun i => (measurable_restrictActive.comp (hfield i.1)).prodMk
      ((measurable_pi_apply i.1).comp measurable_snd)
private theorem acceptance_prefixMarginal_meas (x : ℝ) (n : ℕ) :
    Measurable (fun m : CriticalMarkedField => fun i : Fin n => criticalMarkedIncrements x m i) :=
  Measurable.of_eval fun i => (acceptance_position_meas x (i.1 + 1)).sub
    (acceptance_position_meas x i.1)
private theorem acceptance_infinitePi_meas {α ι X : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace X] (μ : α → ι → Measure X)
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a => μ a i) :
    Measurable (fun a => Measure.infinitePi (μ a)) := by
  classical
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  change Measurable (fun a => Measure.infinitePi (μ a) (Set.pi Set.univ s))
  have hprod (a : α) : Measure.infinitePi (μ a) (Set.pi Set.univ s) = ∏ i, μ a i (s i) := by
    convert Measure.infinitePi_pi (μ a) (fun i _ => hs i (Set.mem_univ i)) using 1; simp
  simp_rw [hprod]
  exact Finset.measurable_fun_prod _ fun i _ => (Measure.measurable_measure.1 (hμ i) _
    (by simpa only [Set.mem_ofPred_eq] using hs i (Set.mem_univ i)))
private theorem acceptance_row_meas (n : ℕ) :
    Measurable (fun d : Fin n → ℝ => (Measure.infinitePi fun i : Fin n =>
      criticalSelectedIncrementSiblingKernel (d i)).map (fun a => (d, a))) := by
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    unfold criticalSelectedIncrementSiblingKernel
    infer_instance
  let K : Kernel (Fin n → ℝ) (Fin n → Reproduction × ℕ) :=
    ⟨fun d => Measure.infinitePi fun i => criticalSelectedIncrementSiblingKernel (d i),
      acceptance_infinitePi_meas _ fun i =>
        criticalSelectedIncrementSiblingKernel.measurable.comp (measurable_pi_apply i)⟩
  let _ : IsMarkovKernel K := ⟨fun d => by
    change IsProbabilityMeasure (Measure.infinitePi fun i : Fin n =>
      criticalSelectedIncrementSiblingKernel (d i))
    infer_instance⟩
  change Measurable (fun d => (K d).map (fun a => (d, a)))
  apply Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp_rw [Measure.map_apply measurable_prodMk_left hE]
  exact Kernel.measurable_kernel_prodMk_left hE
private theorem acceptance_prefix_empty {x : ℝ} (hx : 0 ≤ x) :
    let Q := criticalPositiveMarkedFieldLaw x
    let d₀ : Fin 0 → ℝ := fun i => Fin.elim0 i
    let a₀ : Fin 0 → Reproduction × ℕ := fun i => Fin.elim0 i
    Q.map (fun m => ((fun i : Fin 0 => criticalMarkedIncrements x m i), (fun i : Fin 0 =>
      (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))) = Measure.dirac (d₀, a₀) ∧
      (Q.map (fun m => fun i : Fin 0 => criticalMarkedIncrements x m i)).bind (fun d =>
        (Measure.infinitePi fun i : Fin 0 => criticalSelectedIncrementSiblingKernel (d i)).map
          (fun a => (d, a))) = Measure.dirac (d₀, a₀) := by
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    unfold criticalSelectedIncrementSiblingKernel
    infer_instance
  let _ := criticalPositiveMarkedFieldLaw_probability hx
  dsimp only
  let d₀ : Fin 0 → ℝ := fun i => Fin.elim0 i
  let a₀ : Fin 0 → Reproduction × ℕ := fun i => Fin.elim0 i
  have hJ : (fun m : CriticalMarkedField =>
      ((fun i : Fin 0 => criticalMarkedIncrements x m i), (fun i : Fin 0 =>
        (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))) =
      fun _ => (d₀, a₀) := by funext m; apply Prod.ext <;> funext i <;> exact Fin.elim0 i
  have hD : (fun m : CriticalMarkedField => fun i : Fin 0 => criticalMarkedIncrements x m i) =
      fun _ => d₀ := by funext m i; exact Fin.elim0 i
  rw [hJ, hD]
  simp only [Measure.map_const, measure_univ, one_smul]
  refine ⟨rfl, ?_⟩
  rw [Measure.dirac_bind (acceptance_row_meas 0)]
  rw [show (fun a : Fin 0 → Reproduction × ℕ => (d₀, a)) = fun _ => (d₀, a₀) by
    funext a; rw [Subsingleton.elim a a₀]]
  rw [Measure.map_const, measure_univ, one_smul]
private theorem acceptance_prefix_oneStep :
    let Q := criticalPositiveMarkedFieldLaw 0
    let D := Q.map (fun m => fun i : Fin 1 => criticalMarkedIncrements 0 m i)
    IsProbabilityMeasure (D.bind (fun d => (Measure.infinitePi fun i : Fin 1 =>
      criticalSelectedIncrementSiblingKernel (d i)).map (fun a => (d, a)))) ∧
      (Q.map (criticalMarkedIncrements 0)).map
        (fun ξ => (fun i : Fin 1 => walkPositions 0 ξ i.val, walkPositions 0 ξ 1)) =
      ((Q.map (criticalMarkedIncrements 0)).map
        (fun ξ (i : Fin 1) => walkPositions 0 ξ i.val)).bind fun V =>
          (criticalPositiveWalkKernel (V (Fin.last 0))).map (fun z => (V, V (Fin.last 0) + z)) := by
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    unfold criticalSelectedIncrementSiblingKernel
    infer_instance
  let _ := criticalPositiveMarkedFieldLaw_probability (le_refl 0)
  let _ : IsProbabilityMeasure ((criticalPositiveMarkedFieldLaw 0).map
      (fun m => fun i : Fin 1 => criticalMarkedIncrements 0 m i)) :=
    (Measure.isProbabilityMeasure_map_iff
      (acceptance_prefixMarginal_meas 0 1).aemeasurable).2 inferInstance
  constructor
  · apply MeasureTheory.isProbabilityMeasure_bind (acceptance_row_meas 1).aemeasurable
    exact Filter.Eventually.of_forall fun d => inferInstance
  · exact (criticalPositiveMarkedFieldLaw_walkTransition (le_refl 0)).2.2 0
private theorem acceptance_prefix_oneStep_increment :
    let D := (criticalPositiveMarkedFieldLaw 0).map (criticalMarkedIncrements 0)
    (D.map (fun ξ => fun i : Fin 1 => ξ i.val)).map (fun d => d 0) =
      criticalPositiveWalkKernel 0 := by
  let D := (criticalPositiveMarkedFieldLaw 0).map (criticalMarkedIncrements 0)
  let V : (ℕ → ℝ) → Fin 1 → ℝ := fun ξ i => walkPositions 0 ξ i.val
  let P : (ℕ → ℝ) → (Fin 1 → ℝ) × ℝ := fun ξ => (V ξ, walkPositions 0 ξ 1)
  let G : (Fin 1 → ℝ) × ℝ → (Fin 1 → ℝ) × ℝ :=
    fun p => (p.1, p.1 (Fin.last 0) + p.2)
  let κ : Kernel (Fin 1 → ℝ) ℝ :=
    ⟨fun d => criticalPositiveWalkKernel (d (Fin.last 0)),
      measurable_criticalPositiveWalkKernel.comp (measurable_pi_apply _)⟩
  let K : (Fin 1 → ℝ) → Measure ((Fin 1 → ℝ) × ℝ) := fun d =>
    (criticalPositiveWalkKernel (d (Fin.last 0))).map (fun z => G (d, z))
  have hDinc : Measurable (criticalMarkedIncrements 0) := Measurable.of_eval fun n =>
    (acceptance_position_meas 0 (n + 1)).sub (acceptance_position_meas 0 n)
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff hDinc.aemeasurable).2
      (criticalPositiveMarkedFieldLaw_probability (le_refl 0))
  let _ : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun d => by
    change criticalPositiveWalkKernel (d (Fin.last 0)) Set.univ ≤ 1
    by_cases hd : 0 ≤ d (Fin.last 0)
    · let _ := criticalPositiveWalkKernel_probability hd
      rw [measure_univ]
    · have hd' : ¬0 ≤ d 0 := by simpa using hd
      simp [criticalPositiveWalkKernel, Fin.last_zero, hd']⟩⟩
  have hV : Measurable V := Measurable.of_eval fun i => measurable_walkPositions 0 i.val
  have hP : Measurable P := hV.prodMk (measurable_walkPositions 0 1)
  have hG : Measurable G :=
    measurable_fst.prodMk (((measurable_pi_apply _).comp measurable_fst).add measurable_snd)
  have hK : Measurable K := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have happly (d : Fin 1 → ℝ) : K d B = κ d (Prod.mk d ⁻¹' (G ⁻¹' B)) :=
      Measure.map_apply (hG.comp measurable_prodMk_left) hB
    simp_rw [happly]
    exact Kernel.measurable_kernel_prodMk_left (hG hB)
  have htrans : D.map P = (D.map V).bind K := by
    simpa only [D, P, V, K, G] using acceptance_prefix_oneStep.2
  have hleft : (D.map P).map Prod.snd = D.map (fun ξ => ξ 0) := by
    rw [Measure.map_map measurable_snd hP]
    apply Measure.map_congr
    filter_upwards with ξ
    simp [P, V, walkPositions_succ]
  have hzero : V = fun _ => (fun _ : Fin 1 => 0) := by
    funext ξ i
    simp [V]
  change (D.map (fun m => fun i : Fin 1 => m i.val)).map
    (fun d => d 0) = criticalPositiveWalkKernel 0
  calc
    _ = D.map (fun ξ => ξ 0) := by
      rw [Measure.map_map (μ := D) (f := fun m : ℕ → ℝ => fun i : Fin 1 => m i.val)
        (g := fun d : Fin 1 → ℝ => d 0) (measurable_pi_apply 0)
        (Measurable.of_eval fun i : Fin 1 => measurable_pi_apply i.val)]
      apply Measure.map_congr
      filter_upwards with m
      rfl
    _ = (D.map P).map Prod.snd := hleft.symm
    _ = ((D.map V).bind K).map Prod.snd := congrArg (Measure.map Prod.snd) htrans
    _ = (D.map V).bind (fun d => (K d).map Prod.snd) :=
      Measure.map_bind hK.aemeasurable measurable_snd.aemeasurable
    _ = D.bind (fun ξ => (K (V ξ)).map Prod.snd) :=
      Measure.bind_map hV.aemeasurable
        ((Measure.measurable_map _ measurable_snd).comp hK).aemeasurable
    _ = D.bind (fun _ => (K (fun _ : Fin 1 => 0)).map Prod.snd) := by rw [hzero]
    _ = (K (fun _ : Fin 1 => 0)).map Prod.snd := by
      rw [Measure.bind_const, measure_univ, one_smul]
    _ = (criticalPositiveWalkKernel 0).map (fun z => 0 + z) := by
      change ((criticalPositiveWalkKernel 0).map
        (fun z => G ((fun _ : Fin 1 => 0), z))).map Prod.snd = _
      rw [Measure.map_map (μ := criticalPositiveWalkKernel 0)
        (f := fun z => G ((fun _ : Fin 1 => 0), z)) (g := Prod.snd)
        measurable_snd (hG.comp measurable_prodMk_left)]
      apply Measure.map_congr
      filter_upwards with z
      rfl
    _ = criticalPositiveWalkKernel 0 := by
      rw [show (fun z : ℝ => 0 + z) = id from funext zero_add, Measure.map_id]

private theorem acceptance_prefix_oneStep_stepDensity :
    let R := criticalPositiveWalkWeight
    criticalPositiveWalkKernel 0 = criticalBinaryStepLaw.withDensity (fun z =>
      if 0 ≤ z then ENNReal.ofReal (R z / R 0) else 0) :=
  binarySpinal_positiveWalkKernel_zero_density

private theorem acceptance_prefix_second :
    0 < criticalPositiveMarkedFieldLaw 0 {m | m.2 0 = 2} := by
  let P (z : ℝ) : Prop := z ∈ Set.Ioo (1 / 4) (3 / 4)
  have hP : MeasurableSet {z | P z} := measurableSet_Ioo
  let A := acceptanceRootEvent P
  have hA : MeasurableSet[criticalGenerationMeasurableSpace 1] A :=
    acceptanceRootEvent_generation P hP
  have hAmeas : MeasurableSet A := (acceptanceRootLitter_measurable P hP).preimage
    (measurable_pi_apply [])
  have hroot : 0 < fieldLaw sharedShiftCriticalBinaryLaw A := by
    rw [acceptanceRootEvent_mass P hP]
    refine acceptanceRootLitter_positive P hP 1 (9 / 8) (1 / 2) (5 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    intro e he y hy
    dsimp only [P]
    constructor <;> linarith [he.1, he.2, hy.1, hy.2]
  have hpresent (ω : ReproductionField) (hω : ω ∈ A) : Present (tree ω) [2] := by
    have hc : (ω []).1 = 2 := hω.1
    simp [present_cons, degree_tree, hc]
  have hsurvives (ω : ReproductionField) (hω : ω ∈ A) : SurvivesAt 0 ω [2] := by
    rintro ⟨i, hi⟩
    norm_num at hi
    interval_cases i
    · simp
    · have h : (ω []).2 1 ∈ Set.Ioo (1 / 4) (3 / 4) := by simpa [P] using hω.2.2
      simpa [position_cons] using show 0 ≤ (ω []).2 1 by linarith [h.1]
  have hnonneg (ω : ReproductionField) (hω : ω ∈ A) : 0 ≤ position 0 ω [2] := by
    have h : (ω []).2 1 ∈ Set.Ioo (1 / 4) (3 / 4) := by simpa [P] using hω.2.2
    simp only [position_cons, position_nil, zero_add]
    linarith [h.1]
  have hselection : 0 < criticalPositiveMarkedFieldLaw 0
      {m | m.1 ∈ A ∧ criticalSpineAddress m.2 1 = [2]} :=
    acceptance_spine_mass 1 [2] A A rfl hA (fun _ h => h) hAmeas hroot hpresent hsurvives hnonneg
  exact hselection.trans_le (measure_mono fun m hm => by simpa [criticalSpineAddress] using hm.2)
private def acceptanceEvent : Set ((Fin 2 → ℝ) × (Fin 2 → Reproduction × ℕ)) :=
  {p | 0 < p.1 0 ∧ 0 < p.1 1 ∧ (p.2 0).2 = 1}
private theorem acceptanceEvent_measurable : MeasurableSet acceptanceEvent := by
  have h₀ : Measurable (fun p : (Fin 2 → ℝ) × (Fin 2 → Reproduction × ℕ) => p.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have h₁ : Measurable (fun p : (Fin 2 → ℝ) × (Fin 2 → Reproduction × ℕ) => p.1 1) :=
    (measurable_pi_apply 1).comp measurable_fst
  have hs : Measurable (fun p : (Fin 2 → ℝ) × (Fin 2 → Reproduction × ℕ) => (p.2 0).2) :=
    measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd)
  exact (measurableSet_lt measurable_const h₀).inter
    ((measurableSet_lt measurable_const h₁).inter (measurableSet_eq_fun hs measurable_const))
private theorem acceptance_prefix_nonjunk :
    let Q := criticalPositiveMarkedFieldLaw 0
    let μ := Q.map (fun m => ((fun i : Fin 2 => criticalMarkedIncrements 0 m i),
      (fun i : Fin 2 => (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1))))
    0 < μ acceptanceEvent ∧ μ acceptanceEvent < 1 ∧
      μ acceptanceEvent = ∫⁻ d, (Measure.infinitePi fun i : Fin 2 =>
        criticalSelectedIncrementSiblingKernel (d i)).map (fun a => (d, a))
          acceptanceEvent ∂Q.map (fun m => fun i : Fin 2 => criticalMarkedIncrements 0 m i) := by
  let Q := criticalPositiveMarkedFieldLaw 0
  let F := fun m : CriticalMarkedField => ((fun i : Fin 2 => criticalMarkedIncrements 0 m i),
    (fun i : Fin 2 => (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))
  let μ := Q.map F
  let _ := criticalPositiveMarkedFieldLaw_probability (le_refl 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (acceptance_pair_meas 0 2).aemeasurable).2 inferInstance
  have heval : μ acceptanceEvent = ∫⁻ d, (Measure.infinitePi fun i : Fin 2 =>
      criticalSelectedIncrementSiblingKernel (d i)).map (fun a => (d, a))
        acceptanceEvent ∂Q.map (fun m => fun i : Fin 2 => criticalMarkedIncrements 0 m i) := by
    dsimp only [μ, F]
    rw [criticalPositiveMarkedFieldLaw_prefix_jointLaw (le_refl 0) 2,
      Measure.bind_apply acceptanceEvent_measurable (acceptance_row_meas 2).aemeasurable]
  have hlow : 0 < μ acceptanceEvent := by
    dsimp only [μ]
    rw [Measure.map_apply (acceptance_pair_meas 0 2) acceptanceEvent_measurable]
    apply acceptance_prefix_two.trans_le (measure_mono fun m hm => ?_)
    have hs : ([m.2 0, m.2 1] : Address) = [1, 1] := hm.2
    have hi := List.cons.inj hs
    have hd₀ : m.2 0 = 1 := hi.1
    have hd₁ : m.2 1 = 1 := (List.cons.inj hi.2).1
    have hr : (m.1 []).2 0 ∈ Set.Ioo (1 / 4) (3 / 4) := hm.1.1.2.2.1
    have hc : (m.1 [1]).2 0 ∈ Set.Ioo (7 / 8) (5 / 4) := hm.1.2.2.2.1
    have h₀ : criticalMarkedIncrements 0 m 0 = (m.1 []).2 0 := by
      simp [criticalMarkedIncrements, criticalMarkedPosition, criticalSpineAddress, hd₀,
        position_cons]
    have h₁ : criticalMarkedIncrements 0 m 1 = (m.1 [1]).2 0 := by
      simp [criticalMarkedIncrements, criticalMarkedPosition, criticalSpineAddress, hd₀, hd₁,
        position_cons, subfield]
    exact ⟨by change 0 < criticalMarkedIncrements 0 m 0; rw [h₀]; linarith [hr.1],
      by change 0 < criticalMarkedIncrements 0 m 1; rw [h₁]; linarith [hc.1], hd₀⟩
  have hcomp : 0 < μ acceptanceEventᶜ := by
    dsimp only [μ]
    rw [Measure.map_apply (acceptance_pair_meas 0 2) acceptanceEvent_measurable.compl]
    apply acceptance_prefix_second.trans_le (measure_mono fun m hm => ?_)
    intro h
    have heq : m.2 0 = 1 := h.2.2
    rw [hm] at heq
    norm_num at heq
  refine ⟨hlow, ?_, heval⟩
  calc
    μ acceptanceEvent < μ acceptanceEvent + μ acceptanceEventᶜ :=
      ENNReal.lt_add_right (measure_ne_top _ _) hcomp.ne'
    _ = 1 := prob_add_prob_compl acceptanceEvent_measurable
private theorem acceptance_positive_first_transition {x : ℝ} (hx : 0 < x) :
    let Q := (criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x)
    Q.map (fun ξ => (fun i : Fin 1 => walkPositions x ξ i.val, walkPositions x ξ 1)) =
      (Q.map (fun ξ (i : Fin 1) => walkPositions x ξ i.val)).bind fun V =>
        (criticalPositiveWalkKernel (V (Fin.last 0))).map (fun z => (V, V (Fin.last 0) + z)) :=
  (criticalPositiveMarkedFieldLaw_walkTransition hx.le).2.2 0
private theorem acceptance_positive_one_history {x : ℝ} (hx : 0 < x) :
    let Q := (criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x)
    Q.map (fun ξ => (fun i : Fin 2 => walkPositions x ξ i.val, walkPositions x ξ 2)) =
      (Q.map (fun ξ (i : Fin 2) => walkPositions x ξ i.val)).bind fun V =>
        (criticalPositiveWalkKernel (V (Fin.last 1))).map (fun z => (V, V (Fin.last 1) + z)) :=
  (criticalPositiveMarkedFieldLaw_walkTransition hx.le).2.2 1
private theorem acceptance_positive_history_support {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ξ ∂(criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x),
      0 ≤ walkPositions x ξ 1 ∧ 0 ≤ walkPositions x ξ 2 := by
  have hinc : Measurable (criticalMarkedIncrements x) := Measurable.of_eval fun n =>
    (acceptance_position_meas x (n + 1)).sub (acceptance_position_meas x n)
  have hset : MeasurableSet {ξ : ℕ → ℝ | 0 ≤ walkPositions x ξ 1 ∧ 0 ≤ walkPositions x ξ 2} :=
    (measurableSet_le measurable_const (measurable_walkPositions x 1)).inter
      (measurableSet_le measurable_const (measurable_walkPositions x 2))
  rw [ae_map_iff hinc.aemeasurable hset]
  filter_upwards [ae_criticalPositiveMarkedRay hx.le] with m hm
  have hpos (n : ℕ) :
      walkPositions x (criticalMarkedIncrements x m) n = criticalMarkedPosition x m n := by
    induction n with
    | zero => simp [criticalMarkedPosition, criticalSpineAddress]
    | succ n ih => rw [walkPositions_succ, ih, criticalMarkedIncrements]; ring
  exact ⟨(hpos 1).symm ▸ hm.2 1, (hpos 2).symm ▸ hm.2 2⟩
private theorem acceptance_expected_exit_count {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    (∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∫⁻ m, ENNReal.ofReal (criticalHighBarrierStartWeight x) *
        (ENNReal.ofReal (criticalHighBarrierStartWeight
          (criticalMarkedPosition x m (criticalUpperSpineTime L x m))))⁻¹
        ∂criticalPositiveMarkedFieldLaw x := by
  classical
  have h := criticalPositiveStopped_manyToOne_univ hx hxL (fun _ => 1) measurable_const
  simp only [mul_one] at h
  refine Eq.trans (lintegral_congr fun ω => ?_) h
  rw [← highBarrierOvershootMeasure_univ]
  have hgen (n : ℕ) : ∑ u ∈ (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u), (1 : ℝ≥0∞) =
      ∑' u : Address, if u.length = n ∧ criticalUpperExit L x ω u then 1 else 0 := by
    rw [tsum_eq_sum (s := (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u))]
    · apply Finset.sum_congr rfl
      intro u hu
      have hf := Finset.mem_filter.mp hu
      have hg := (mem_generation (tree ω) n u).mp hf.1
      simp [hg.2, show criticalUpperExit L x ω u from ⟨hg.1, hf.2⟩]
    · intro u hu
      by_cases hc : u.length = n ∧ criticalUpperExit L x ω u
      · exact (hu (Finset.mem_filter.mpr
          ⟨(mem_generation (tree ω) n u).mpr ⟨hc.2.1, hc.1⟩, hc.2.2⟩)).elim
      · simp [hc]
  simp only [highBarrierOvershootMeasure, Measure.sum_apply _ MeasurableSet.univ,
    Measure.finsetSum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), hgen]
  rw [ENNReal.tsum_comm]
  exact tsum_congr (fun u => by
    rw [tsum_eq_single u.length]
    · simp
    · intro n hn
      simp [Ne.symm hn])
private theorem acceptance_zero_padding (ω : ReproductionField) :
    criticalAddressPath 7 ω [] 1 = 0 := by simp [criticalAddressPath]
private theorem acceptance_root_selection_zero (x : ℝ) :
    criticalMarkedTiltedFieldLaw x {m | criticalSpineAddress m.2 0 = [1]} = 0 := by
  simp [criticalSpineAddress]
private theorem acceptance_time_zero {x : ℝ} (hx : 0 ≤ x) :
    ((criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x)).map
      (fun ξ => walkPositions x ξ 0) = Measure.dirac x :=
  (criticalPositiveMarkedFieldLaw_walkTransition hx).2.1
private theorem acceptance_simp (ω : ReproductionField) :
    criticalTiltedGenerationDensity 0 0 ω = 1 ∧ criticalPositiveGenerationDensity 0 0 ω = 1 ∧
    criticalHighBarrierStartWeight 0 = 1 ∧ criticalPositiveStoppedDensity (-1) 0 ω = 1 := by simp
private theorem acceptance_instances (L x : ℝ) (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (criticalOffSpineProductLaw d) ∧
    IsProbabilityMeasure (criticalOffSpineAttachLaw d) ∧
    IsProbabilityMeasure (criticalStoppedOffSpineProductLaw L x d) ∧
    IsProbabilityMeasure (criticalStoppedOffSpineAttachLaw L x d) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
private theorem acceptance_observation_spaces (n : ℕ) (L x : ℝ) :
    Measurable[criticalGenerationMeasurableSpace n] (criticalGenerationRestriction n) ∧
    Measurable[criticalUpperLineMeasurableSpace L x] (criticalUpperLineRestriction L x) ∧
    Measurable[criticalMarkedObservationMeasurableSpace] criticalMarkedObservation :=
  ⟨measurable_iff_comap_le.mpr le_rfl, measurable_iff_comap_le.mpr le_rfl,
    measurable_iff_comap_le.mpr le_rfl⟩
end BGW.BranchingRandomWalk
