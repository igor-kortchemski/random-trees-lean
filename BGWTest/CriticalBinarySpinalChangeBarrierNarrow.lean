/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
/-!
# Narrow test for strict upper-barrier selection
Private root, strict/non-strict, cross-and-return and address-marginal calculations.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace BGW.BranchingRandomWalk
open BGW BGW.Probability BGW.LocallyFinite
private local instance acceptanceBarrierAddressSpace : MeasurableSpace Address := ⊤
private local instance acceptanceBarrierAddressSingleton :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private def acceptanceR : ℝ → ℝ := fun x => 1 + (1 + sharedShiftCriticalRate 2) / 2 * x

private theorem acceptanceR_pos {x : ℝ} (hx : 0 < x) : 0 < acceptanceR x := by
  have hr := sharedShiftCriticalRate_pos (d := 2) (by norm_num [offspringMean])
  dsimp [acceptanceR]
  positivity

example :
    ∀ a : ℝ, 0 < a →
      let R : ℝ → ℝ := fun x => 1 + (1 + sharedShiftCriticalRate 2) / 2 * x
      ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
        ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
          MeasurableSet[criticalGenerationMeasurableSpace n] A →
          Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
            ∫⁻ ω in A, criticalTiltedVertexWeight 0 n ω u *
              (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
                ENNReal.ofReal (R (a - position 0 ω u) / R a)
              else 0) ∂fieldLaw sharedShiftCriticalBinaryLaw :=
  exists_criticalStrictUpperMarkedFieldLaw

private theorem acceptance_root (a : ℝ) (ha : 0 < a)
    (A : Set ReproductionField) (hA : MeasurableSet[criticalGenerationMeasurableSpace 0] A) :
    ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
      (Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 0 = []} =
        fieldLaw sharedShiftCriticalBinaryLaw A) ∧ Q Set.univ = 1 := by
  obtain ⟨Q, hQ, hsel⟩ := exists_criticalStrictUpperMarkedFieldLaw a ha
  have hset (B : Set ReproductionField) :
      {m : CriticalMarkedField | m.1 ∈ B ∧ criticalSpineAddress m.2 0 = []} =
        {m | m.1 ∈ B} := by
    ext m
    simp [criticalSpineAddress]
  have hroot (B : Set ReproductionField)
      (hB : MeasurableSet[criticalGenerationMeasurableSpace 0] B) :
      Q {m | m.1 ∈ B} = fieldLaw sharedShiftCriticalBinaryLaw B := by
    rw [← hset, hsel 0 [] B hB]
    simp [criticalTiltedVertexWeight, ha]
    change ENNReal.ofReal (acceptanceR a / acceptanceR a) *
      fieldLaw sharedShiftCriticalBinaryLaw B = fieldLaw sharedShiftCriticalBinaryLaw B
    rw [div_self (acceptanceR_pos ha).ne', ENNReal.ofReal_one, one_mul]
  refine ⟨Q, hQ, ?_, ?_⟩
  · rw [hset]
    exact hroot A hA
  · have hsetUniv : {m : CriticalMarkedField |
        m.1 ∈ Set.univ ∧ criticalSpineAddress m.2 0 = []} = Set.univ := by
      ext m
      simp [criticalSpineAddress]
    rw [← hsetUniv, hsetUniv]
    have h := hroot Set.univ MeasurableSet.univ
    exact h.trans measure_univ

private def acceptancePointField : ReproductionField := fun u =>
  if u = [] then (2, fun _ => 1) else if u = [1] then (2, fun _ => -1 / 2) else (2, fun _ => 0)

private theorem acceptancePoint_positions :
    position 0 acceptancePointField [] = 0 ∧
      position 0 acceptancePointField [1] = 1 ∧
      position 0 acceptancePointField [1, 1] = 1 / 2 := by
  norm_num [acceptancePointField, position_cons, subfield]

private theorem acceptancePoint_present_grand : Present (tree acceptancePointField) [1, 1] := by
  have hroot : (acceptancePointField []).1 = 2 := rfl
  have hchild : (acceptancePointField [1]).1 = 2 := rfl
  have hj : 1 ≤ 1 ∧ 1 ≤ (acceptancePointField []).1 := by norm_num [hroot]
  rw [present_cons, child_tree_eq acceptancePointField hj]
  refine ⟨hj.1, hj.2, ?_⟩
  have hj' : 1 ≤ 1 ∧ 1 ≤ (acceptancePointField [1]).1 := by norm_num [hchild]
  rw [present_cons]
  simp [degree_tree, subfield, hchild]

private theorem acceptancePoint_tilt_pos :
    0 < criticalTiltedVertexWeight 0 2 acceptancePointField [1, 1] := by
  rw [criticalTiltedVertexWeight, ite_eq_left ⟨rfl, acceptancePoint_present_grand⟩]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private def acceptanceStrictDensity (a : ℝ) (n : ℕ)
    (ω : ReproductionField) (u : Address) : ℝ≥0∞ :=
  criticalTiltedVertexWeight 0 n ω u *
    (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
      ENNReal.ofReal (acceptanceR (a - position 0 ω u) / acceptanceR a) else 0)

private def acceptanceNonstrictDensity (a : ℝ) (n : ℕ)
    (ω : ReproductionField) (u : Address) : ℝ≥0∞ :=
  criticalTiltedVertexWeight 0 n ω u *
    (if ∀ k ≤ u.length, position 0 ω (u.take k) ≤ a then
      ENNReal.ofReal (acceptanceR (a - position 0 ω u) / acceptanceR a) else 0)

private theorem acceptancePoint_equality_killed : acceptanceStrictDensity 1 2
    acceptancePointField [1, 1] = 0 := by
  have hkill : ¬∀ k ≤ ([1, 1] : Address).length,
      position 0 acceptancePointField (([1, 1] : Address).take k) < 1 := by
    intro h
    have hp := h 1 (by norm_num)
    rw [show ([1, 1] : Address).take 1 = [1] from rfl,
      acceptancePoint_positions.2.1] at hp
    exact lt_irrefl 1 hp
  unfold acceptanceStrictDensity
  rw [ite_eq_right hkill, mul_zero]

private theorem acceptancePoint_equality_nonstrict_pos : 0 < acceptanceNonstrictDensity 1 2
    acceptancePointField [1, 1] := by
  have hkeep : ∀ k ≤ ([1, 1] : Address).length,
      position 0 acceptancePointField (([1, 1] : Address).take k) ≤ 1 := by
    intro k hk
    have hk' : k ≤ 2 := by simpa using hk
    interval_cases k
    · simp
    · rw [show ([1, 1] : Address).take 1 = [1] from rfl,
        acceptancePoint_positions.2.1]
    · rw [show ([1, 1] : Address).take 2 = [1, 1] from rfl,
        acceptancePoint_positions.2.2]
      norm_num
  unfold acceptanceNonstrictDensity
  rw [ite_eq_left hkeep]
  have hgap : 0 < 1 - position 0 acceptancePointField [1, 1] := by
    rw [acceptancePoint_positions.2.2]
    norm_num
  exact ENNReal.mul_pos acceptancePoint_tilt_pos.ne' (ENNReal.ofReal_pos.mpr
    (div_pos (acceptanceR_pos hgap) (acceptanceR_pos zero_lt_one))).ne'

private theorem acceptancePoint_fully_strict_pos : 0 < acceptanceStrictDensity 2 2
    acceptancePointField [1, 1] := by
  have hkeep : ∀ k ≤ ([1, 1] : Address).length,
      position 0 acceptancePointField (([1, 1] : Address).take k) < 2 := by
    intro k hk
    have hk' : k ≤ 2 := by simpa using hk
    interval_cases k
    · simp
    · rw [show ([1, 1] : Address).take 1 = [1] from rfl,
        acceptancePoint_positions.2.1]
      norm_num
    · rw [show ([1, 1] : Address).take 2 = [1, 1] from rfl,
        acceptancePoint_positions.2.2]
      norm_num
  unfold acceptanceStrictDensity
  rw [ite_eq_left hkeep]
  have hgap : 0 < 2 - position 0 acceptancePointField [1, 1] := by
    rw [acceptancePoint_positions.2.2]
    norm_num
  exact ENNReal.mul_pos acceptancePoint_tilt_pos.ne' (ENNReal.ofReal_pos.mpr
    (div_pos (acceptanceR_pos hgap) (acceptanceR_pos (by norm_num : (0 : ℝ) < 2)))).ne'

private theorem acceptance_crossReturn_increment_fixture (a : ℝ) :
    ∃ z₁ z₂ : ℝ, z₁ ∈ Set.Ioo (a + 1) (a + 2) ∧ z₂ ∈ Set.Ioo (-4) (-3) ∧
      a < z₁ ∧ z₁ + z₂ < a := by
  refine ⟨a + 3 / 2, -7 / 2, ?_, ?_, ?_, ?_⟩ <;> norm_num [Set.mem_Ioo]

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
  change criticalGenerationRestriction n ω u ∈ B ↔
    Present (tree ω) u ∧ ω u ∈ acceptanceRootLitter P
  by_cases hp : Present (tree ω) u
  · by_cases hc : (ω u).1 = 2
    · simp [criticalGenerationRestriction, hu, hp, hc, B, acceptanceRootLitter,
        restrictActive_count, restrictActive_displacement]
    · simp [criticalGenerationRestriction, hu, hp, hc, B, acceptanceRootLitter,
        restrictActive_count]
  · simp [criticalGenerationRestriction, hu, hp, B]

private def acceptanceCrossP (a : ℝ) (u : Address) (z : ℝ) : Prop :=
  if u = [] then z ∈ Set.Ioo (a + 5 / 4) (a + 7 / 4)
    else if u = [1] then z ∈ Set.Ioo (-15 / 4) (-13 / 4) else True

private theorem acceptanceCrossP_measurable (a : ℝ) (u : Address) :
    MeasurableSet {z | acceptanceCrossP a u z} := by
  by_cases h0 : u = [] <;> by_cases h1 : u = [1] <;>
    simp only [acceptanceCrossP, h0, h1, ite_true, ite_false] <;>
    first | exact measurableSet_Ioo | exact MeasurableSet.univ

private theorem acceptanceCrossLitter_pos (a : ℝ) (ha : 0 < a) (u : Address) :
    0 < sharedShiftCriticalBinaryLaw (acceptanceRootLitter (acceptanceCrossP a u)) := by
  by_cases h0 : u = []
  · subst u
    apply acceptanceRootLitter_positive _ (acceptanceCrossP_measurable a [])
      (a + 2) (a + 9 / 4) (1 / 2) (3 / 4) (by positivity) (by norm_num)
      (by norm_num) (by norm_num)
    intro e he y hy
    simp only [acceptanceCrossP, ite_true, Set.mem_Ioo]
    constructor <;> linarith [he.1, he.2, hy.1, hy.2]
  by_cases h1 : u = [1]
  · subst u
    apply acceptanceRootLitter_positive _ (acceptanceCrossP_measurable a [1])
      0 (1 / 4) (7 / 2) (15 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro e he y hy
    simp only [acceptanceCrossP, h0, ite_false, ite_true, Set.mem_Ioo]
    constructor <;> linarith [he.1, he.2, hy.1, hy.2]
  · apply acceptanceRootLitter_positive _ (acceptanceCrossP_measurable a u)
      0 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro e he y hy
    simp [acceptanceCrossP, h0, h1]

private def acceptanceCrossG (a : ℝ) : Set ReproductionField :=
  Set.pi ({[], [1]} : Finset Address) (fun u => acceptanceRootLitter (acceptanceCrossP a u))

private theorem acceptanceCrossG_measurable (a : ℝ) : MeasurableSet (acceptanceCrossG a) :=
  MeasurableSet.pi (by simp) fun u _ =>
    acceptanceRootLitter_measurable _ (acceptanceCrossP_measurable a u)

private theorem acceptanceCrossG_pos {a : ℝ} (ha : 0 < a) :
    0 < fieldLaw sharedShiftCriticalBinaryLaw (acceptanceCrossG a) := by
  change 0 < (Measure.infinitePi fun _ : Address => sharedShiftCriticalBinaryLaw)
    (acceptanceCrossG a)
  rw [acceptanceCrossG, Measure.infinitePi_pi (fun _ : Address => sharedShiftCriticalBinaryLaw)
    (fun u _ => acceptanceRootLitter_measurable _ (acceptanceCrossP_measurable a u))]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun u _ =>
    (acceptanceCrossLitter_pos a ha u).ne')

private def acceptanceCrossA (a : ℝ) : Set ReproductionField :=
  {ω | Present (tree ω) [1, 1] ∧ a < position 0 ω [1] ∧ position 0 ω [1, 1] < a}

private def acceptanceObservedDisplacement : CriticalObservedReproduction → ℕ → ℝ
  | Sum.inl r, j => r.2 j
  | Sum.inr (), _ => 0

private theorem acceptance_degree_child_one (ω : ReproductionField)
    (hp : Present (tree ω) [1]) : degree (child (tree ω) 1) = (ω [1]).1 := by
  rw [child_tree_eq ω ⟨hp.1, hp.2.1⟩]
  rfl

private theorem acceptance_cross_generation (a : ℝ) :
    MeasurableSet[criticalGenerationMeasurableSpace 2] (acceptanceCrossA a) := by
  let D := acceptanceObservedDisplacement
  have hD (j : ℕ) : Measurable (fun o => D o j) := by
    unfold D acceptanceObservedDisplacement
    apply Measurable.sumElim
    · exact ((measurable_pi_apply j).comp measurable_snd :
        Measurable (fun r : Reproduction => r.2 j))
    · exact (measurable_const : Measurable (fun _ : Unit => (0 : ℝ)))
  let B0 : Set (Address → CriticalObservedReproduction) := {o | a < D (o []) 0}
  let B1 : Set (Address → CriticalObservedReproduction) :=
    {o | D (o []) 0 + D (o [1]) 0 < a}
  have hB0 : MeasurableSet B0 := measurableSet_lt measurable_const
    (hD 0 |>.comp (measurable_pi_apply []))
  have hB1 : MeasurableSet B1 := measurableSet_lt
    ((hD 0 |>.comp (measurable_pi_apply [])).add
      (hD 0 |>.comp (measurable_pi_apply [1]))) measurable_const
  let Sp : Set Reproduction := {r | 1 ≤ r.1}
  let Bp : Set (Address → CriticalObservedReproduction) :=
    {o | (o [1]) ∈ Sum.inl '' Sp}
  have hSp : MeasurableSet Sp := measurableSet_le measurable_const measurable_fst
  have hBp : MeasurableSet Bp := measurable_pi_apply [1] hSp.inl_image
  have hpres (ω : ReproductionField) :
      (criticalGenerationRestriction 2 ω) ∈ Bp ↔ Present (tree ω) [1, 1] := by
    change criticalGenerationRestriction 2 ω [1] ∈ Sum.inl '' Sp ↔ Present (tree ω) [1, 1]
    by_cases hp : Present (tree ω) [1]
    · have hs : criticalGenerationRestriction 2 ω [1] =
          Sum.inl (restrictActive (ω [1])) := by simp [criticalGenerationRestriction, hp]
      rw [hs]
      simp only [Set.mem_image, Sum.inl.injEq, exists_eq_right, Sp, Set.mem_ofPred_eq,
        restrictActive_count, present_cons]
      constructor
      · intro hc
        refine ⟨hp.1, hp.2.1, hp.1, ?_, trivial⟩
        rwa [acceptance_degree_child_one ω hp]
      · rintro ⟨-, -, -, hc, -⟩
        rwa [acceptance_degree_child_one ω hp] at hc
    · rw [show criticalGenerationRestriction 2 ω [1] = Sum.inr () by
        simp [criticalGenerationRestriction, hp]]
      constructor
      · rintro ⟨x, hx, hEq⟩
        cases hEq
      · rintro ⟨h1, hr, -, hchild, -⟩
        exact (hp ⟨h1, hr, trivial⟩).elim
  have hE : acceptanceCrossA a = criticalGenerationRestriction 2 ⁻¹' Bp ∩
      (criticalGenerationRestriction 2 ⁻¹' B0 ∩
        criticalGenerationRestriction 2 ⁻¹' B1) := by
    ext ω
    by_cases hp : Present (tree ω) [1, 1]
    · have hp0 := hp
      obtain ⟨h1, hroot, hp⟩ := hp
      obtain ⟨-, hchild, -⟩ := hp
      have hp' : Present (tree ω) [1] := ⟨h1, hroot, trivial⟩
      have hr0 : 0 < (ω []).1 := by
        have h : 1 ≤ (ω []).1 := by simpa [degree_tree] using hroot
        omega
      have hc0 : 0 < (ω [1]).1 := by
        rw [acceptance_degree_child_one ω hp'] at hchild
        omega
      have hs0 : criticalGenerationRestriction 2 ω [] =
          Sum.inl (restrictActive (ω [])) := by simp [criticalGenerationRestriction]
      have hs1 : criticalGenerationRestriction 2 ω [1] =
          Sum.inl (restrictActive (ω [1])) := by
        simp [criticalGenerationRestriction, hp']
      have hp0 : position 0 ω [1] = (ω []).2 0 := by simp [position_cons]
      have hp1 : position 0 ω [1, 1] = (ω []).2 0 + (ω [1]).2 0 := by
        simp [position_cons, subfield]
      change (Present (tree ω) [1, 1] ∧
          a < position 0 ω [1] ∧ position 0 ω [1, 1] < a) ↔
        ((criticalGenerationRestriction 2 ω) ∈ Bp ∧
          (a < D (criticalGenerationRestriction 2 ω []) 0 ∧
            D (criticalGenerationRestriction 2 ω []) 0 +
              D (criticalGenerationRestriction 2 ω [1]) 0 < a))
      rw [hs0, hs1, hp0, hp1, hpres]
      simp [D, acceptanceObservedDisplacement, restrictActive_displacement, hr0, hc0]
    · change (Present (tree ω) [1, 1] ∧ _) ↔
        ((criticalGenerationRestriction 2 ω) ∈ Bp ∧ _)
      rw [hpres]
      exact iff_of_false (fun h => hp h.1) (fun h => hp h.1)
  rw [hE]
  exact MeasurableSet.inter ⟨Bp, hBp, rfl⟩
    (MeasurableSet.inter ⟨B0, hB0, rfl⟩ ⟨B1, hB1, rfl⟩)

private theorem acceptanceCrossG_subset (a : ℝ) : acceptanceCrossG a ⊆ acceptanceCrossA a := by
  intro ω hω
  have hr := hω [] (by simp)
  have hc := hω [1] (by simp)
  have hp0 : position 0 ω [1] = (ω []).2 0 := by simp [position_cons]
  have hp1 : position 0 ω [1, 1] = (ω []).2 0 + (ω [1]).2 0 := by
    simp [position_cons, subfield]
  have hr1 := hr.2.1
  have hc1 := hc.2.1
  simp only [acceptanceCrossP, ite_true, Set.mem_Ioo] at hr1
  simp only [acceptanceCrossP, Set.mem_Ioo] at hc1
  have hj : 1 ≤ 1 ∧ 1 ≤ (ω []).1 := by rw [hr.1]; norm_num
  have hp : Present (tree ω) [1] := ⟨hj.1, hj.2, trivial⟩
  have hgrand : Present (tree ω) [1, 1] := by
    obtain ⟨h1, hroot, -⟩ := hp
    refine ⟨h1, hroot, h1, ?_, trivial⟩
    rw [acceptance_degree_child_one ω ⟨h1, hroot, trivial⟩, hc.1]
    norm_num
  refine ⟨hgrand, ?_, ?_⟩
  · rw [hp0]
    linarith [hr1.1]
  · rw [hp1]
    linarith [hr1.1, hc1.2]

private theorem acceptance_measurable_tilt (n : ℕ) (u : Address) :
    Measurable (fun ω => criticalTiltedVertexWeight 0 n ω u) := by
  by_cases hu : u.length = n
  · subst n
    unfold criticalTiltedVertexWeight
    apply Measurable.ite
    · simpa using (measurableSet_present u).preimage measurable_tree
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_position 0 u).sub_const 0)))
    · exact measurable_const
  · simp [criticalTiltedVertexWeight, hu]

private theorem acceptanceMeasurable_strictDensity (a : ℝ) (n : ℕ) (u : Address) :
    Measurable (acceptanceStrictDensity a n · u) := by
  apply (acceptance_measurable_tilt n u).mul
  apply Measurable.ite
  · rw [show {ω | ∀ k ≤ u.length, position 0 ω (u.take k) < a} =
      ⋂ k : Fin (u.length + 1), {ω | position 0 ω (u.take k.val) < a} by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h i
          exact h i.val (Nat.le_of_lt_succ i.isLt)
        · intro h k hk
          exact h ⟨k, Nat.lt_succ_of_le hk⟩]
    exact MeasurableSet.iInter fun k => measurableSet_lt (measurable_position 0 _) measurable_const
  · apply ENNReal.measurable_ofReal.comp
    have hR : Measurable acceptanceR := by
      unfold acceptanceR
      fun_prop
    exact ((hR.comp (measurable_const.sub (measurable_position 0 u))).div
      (hR.comp measurable_const))
  · exact measurable_const

private theorem acceptance_spineAddress_measurable (n : ℕ) :
    Measurable (fun spine : ℕ → ℕ => criticalSpineAddress spine n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (f := fun p : Address × ℕ => p.1 ++ [p.2])).comp
      (ih.prodMk (measurable_pi_apply n))

private theorem acceptance_generation_mono {n k : ℕ} (hnk : n ≤ k) :
    criticalGenerationMeasurableSpace n ≤ criticalGenerationMeasurableSpace k := by
  let f : (Address → CriticalObservedReproduction) → Address → CriticalObservedReproduction :=
    fun obs u => if u.length < n then obs u else Sum.inr ()
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro u
    by_cases hu : u.length < n
    · simpa only [f, hu, ite_true] using (measurable_pi_apply u)
    · simp [f, hu]
  have hcomp : f ∘ criticalGenerationRestriction k = criticalGenerationRestriction n := by
    funext ω u
    by_cases hu : u.length < n
    · have huk : u.length < k := hu.trans_le hnk
      by_cases hp : Present (tree ω) u <;>
        simp [f, criticalGenerationRestriction, hu, huk, hp]
    · simp [f, criticalGenerationRestriction, hu]
  unfold criticalGenerationMeasurableSpace
  rw [← hcomp]
  exact (hf.comp (measurable_iff_comap_le.mpr le_rfl)).comap_le

private def acceptanceStrictMarginalDensity (a : ℝ) (n : ℕ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, acceptanceStrictDensity a n ω u

private theorem acceptanceMeasurable_strictMarginalDensity (a : ℝ) (n : ℕ) :
    Measurable (acceptanceStrictMarginalDensity a n) :=
  Measurable.tsum fun u => acceptanceMeasurable_strictDensity a n u

private theorem acceptanceStrictMarginalDensity_eq_generation_sum (a : ℝ) (n : ℕ)
    (ω : ReproductionField) :
    acceptanceStrictMarginalDensity a n ω =
      ∑ u ∈ generation (tree ω) n, acceptanceStrictDensity a n ω u := by
  classical
  unfold acceptanceStrictMarginalDensity
  rw [tsum_eq_sum (s := generation (tree ω) n)]
  intro u hu
  have hnot : ¬(u.length = n ∧ Present (tree ω) u) := by
    intro h
    exact hu ((mem_generation (tree ω) n u).mpr ⟨h.2, h.1⟩)
  simp [acceptanceStrictDensity, criticalTiltedVertexWeight, hnot]

private theorem acceptance_addressSum_marginal {a : ℝ} (_ha : 0 < a)
    (Q : Measure CriticalMarkedField)
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, criticalTiltedVertexWeight 0 n ω u *
          (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
            ENNReal.ofReal (acceptanceR (a - position 0 ω u) / acceptanceR a)
          else 0) ∂fieldLaw sharedShiftCriticalBinaryLaw)
    (n : ℕ) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    Q (Prod.fst ⁻¹' A) = ∫⁻ ω in A, acceptanceStrictMarginalDensity a n ω
      ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  let E : Address → Set CriticalMarkedField := fun u =>
    {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u}
  have hA' : MeasurableSet A := criticalGenerationMeasurableSpace_le n A hA
  have hE (u : Address) : MeasurableSet (E u) :=
    (measurable_fst hA').inter (measurableSet_eq_fun
      ((acceptance_spineAddress_measurable n).comp measurable_snd) measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun m hu hv => huv (hu.2.symm.trans hv.2)
  have hcover : Prod.fst ⁻¹' A = ⋃ u, E u := by
    ext m
    simp [E]
  calc
    Q (Prod.fst ⁻¹' A) = ∑' u, Q (E u) := by rw [hcover, measure_iUnion hdis hE]
    _ = ∑' u : Address, ∫⁻ ω in A, acceptanceStrictDensity a n ω u
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
      apply tsum_congr
      intro u
      simpa only [E, acceptanceStrictDensity] using hsel n u A hA
    _ = ∫⁻ ω in A, ∑' u : Address, acceptanceStrictDensity a n ω u
        ∂fieldLaw sharedShiftCriticalBinaryLaw :=
      (lintegral_tsum fun u => (acceptanceMeasurable_strictDensity a n u).aemeasurable).symm
    _ = ∫⁻ ω in A, acceptanceStrictMarginalDensity a n ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := rfl

private theorem acceptance_addressSum_marginal_exists {a : ℝ} (ha : 0 < a)
    (n : ℕ) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
      Q (Prod.fst ⁻¹' A) = ∫⁻ ω in A, acceptanceStrictMarginalDensity a n ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  obtain ⟨Q, hQ, hsel⟩ := exists_criticalStrictUpperMarkedFieldLaw a ha
  exact ⟨Q, hQ, acceptance_addressSum_marginal ha Q hsel n A hA⟩

private theorem acceptance_addressSum_univ {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫⁻ ω, acceptanceStrictMarginalDensity a n ω ∂fieldLaw sharedShiftCriticalBinaryLaw =
      1 := by
  obtain ⟨Q, hQ, hmarginal⟩ := acceptance_addressSum_marginal_exists ha n Set.univ
    MeasurableSet.univ
  let _ : IsProbabilityMeasure Q := hQ
  simpa only [Measure.restrict_univ, Set.preimage_univ, measure_univ] using hmarginal.symm

private theorem acceptance_generation_consistency {a : ℝ} (ha : 0 < a)
    (n : ℕ) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    (∫⁻ ω in A, acceptanceStrictMarginalDensity a n ω
      ∂fieldLaw sharedShiftCriticalBinaryLaw) =
    ∫⁻ ω in A, acceptanceStrictMarginalDensity a (n + 1) ω
      ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  obtain ⟨Q, hQ, hsel⟩ := exists_criticalStrictUpperMarkedFieldLaw a ha
  have hA' : MeasurableSet[criticalGenerationMeasurableSpace (n + 1)] A :=
    acceptance_generation_mono (Nat.le_succ n) A hA
  exact (acceptance_addressSum_marginal ha Q hsel n A hA).symm.trans
    (acceptance_addressSum_marginal ha Q hsel (n + 1) A hA')

private theorem acceptance_cross_and_return {a : ℝ} (ha : 0 < a) :
    0 < fieldLaw sharedShiftCriticalBinaryLaw (acceptanceCrossA a) ∧
      ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
        Q {m | m.1 ∈ acceptanceCrossA a ∧ criticalSpineAddress m.2 2 = [1, 1]} = 0 ∧
        0 < criticalMarkedTiltedFieldLaw 0
          {m | m.1 ∈ acceptanceCrossA a ∧ criticalSpineAddress m.2 2 = [1, 1]} := by
  have hA := acceptance_cross_generation a
  have hμA : 0 < fieldLaw sharedShiftCriticalBinaryLaw (acceptanceCrossA a) :=
    (acceptanceCrossG_pos ha).trans_le (measure_mono (acceptanceCrossG_subset a))
  obtain ⟨Q, hQ, hsel⟩ := exists_criticalStrictUpperMarkedFieldLaw a ha
  refine ⟨hμA, Q, hQ, ?_, ?_⟩
  · rw [hsel 2 [1, 1] (acceptanceCrossA a) hA]
    change (∫⁻ ω in acceptanceCrossA a, acceptanceStrictDensity a 2 ω [1, 1]
      ∂fieldLaw sharedShiftCriticalBinaryLaw) = 0
    rw [setLIntegral_eq_zero_iff' (criticalGenerationMeasurableSpace_le 2 _ hA)
      (acceptanceMeasurable_strictDensity a 2 [1, 1]).aemeasurable]
    filter_upwards with ω
    intro hω
    have hkill : ¬∀ k ≤ ([1, 1] : Address).length,
        position 0 ω (([1, 1] : Address).take k) < a := by
      intro h
      exact (not_lt_of_ge (le_of_lt hω.2.1)) (by
        simpa using h 1 (by norm_num))
    unfold acceptanceStrictDensity
    rw [ite_eq_right hkill, mul_zero]
  · rw [criticalMarkedTiltedFieldLaw_generation_spine_selection 0 2 [1, 1] (acceptanceCrossA a) hA]
    let μ := fieldLaw sharedShiftCriticalBinaryLaw
    let G := acceptanceCrossG a
    let w : ReproductionField → ℝ≥0∞ := fun ω => criticalTiltedVertexWeight 0 2 ω [1, 1]
    have hGmeas : MeasurableSet G := acceptanceCrossG_measurable a
    have hw : AEMeasurable w (μ.restrict G) := (acceptance_measurable_tilt 2 [1, 1]).aemeasurable
    have hwpos (ω : ReproductionField) (hω : ω ∈ G) : 0 < w ω := by
      have hp : Present (tree ω) [1, 1] := (acceptanceCrossG_subset a hω).1
      change 0 < criticalTiltedVertexWeight 0 2 ω [1, 1]
      rw [criticalTiltedVertexWeight, ite_eq_left ⟨rfl, hp⟩]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hint : 0 < ∫⁻ ω in G, w ω ∂μ := by
      refine pos_iff_ne_zero.mpr fun hz => ?_
      have hnull := (setLIntegral_eq_zero_iff' hGmeas hw).mp hz
      have hempty : ∀ᵐ ω ∂μ, ω ∉ G := by
        filter_upwards [hnull] with ω hω
        exact fun hmem => (hwpos ω hmem).ne' (hω hmem)
      exact (acceptanceCrossG_pos ha).ne'
        (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hempty)
    exact hint.trans_le (lintegral_mono_set (acceptanceCrossG_subset a))

